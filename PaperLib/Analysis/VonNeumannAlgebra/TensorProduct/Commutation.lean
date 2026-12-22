module

public import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.Lyapunov

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tomita's Commutation Theorem for Spatial Tensor Products of von Neumann Algebras

This module proves Tomita's commutation theorem `(M₁.tensor M₂).commutant =
M₁.commutant.tensor M₂.commutant` for arbitrary concrete von Neumann algebras `M₁` and `M₂` on
complex Hilbert spaces `H₁` and `H₂`, together with separating-vector and cyclic-vector
reductions, generating-set/intersection/center/factor corollaries, and a concrete non-abelian
factor witness. All results are proved under standard Lean axioms.

## Main declarations

- `VonNeumannAlgebra.commutant_tensor_of_isSeparatingVector`,
  `VonNeumannAlgebra.commutant_tensor_of_isCyclicVector`: separating-vector and cyclic-vector
  reductions via `ℂ²` amplification, cyclic corners, and complex slice polarization.
- `VonNeumannAlgebra.commutant_tensor`, `VonNeumannAlgebra.tensor_commutant`: general Tomita
  commutation theorem `(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant`.
- `VonNeumannAlgebra.adjoin_commutant_tensor`, `VonNeumannAlgebra.inf_tensor_inf`,
  `VonNeumannAlgebra.center_tensor`, `VonNeumannAlgebra.IsFactor.tensor`,
  `VonNeumannAlgebra.isFactor_tensor_iff`,
  `VonNeumannAlgebra.isFactor_and_noncommutative_commutant_tensor_fin_two`: structural
  consequences for generating sets, intersections, centers, factors, and a concrete non-abelian
  factor witness.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Pointwise TensorProduct
open Filter Topology

universe u₁ u₂

namespace VonNeumannAlgebra

section GeneralCommutation

variable {H₁ : Type u₁} {H₂ : Type u₂}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma clm_inner_eq_zero_of_diag_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (L : E →L[ℂ] E) (hdiag : ∀ z : E, ⟪z, L z⟫_ℂ = 0) (x y : E) :
    ⟪x, L y⟫_ℂ = 0 := by
  have h1 : ⟪x, L y⟫_ℂ + ⟪y, L x⟫_ℂ = 0 := by
    calc ⟪x, L y⟫_ℂ + ⟪y, L x⟫_ℂ = ⟪x + y, L (x + y)⟫_ℂ := by
          simp only [map_add, inner_add_left, inner_add_right, hdiag x, hdiag y]; ring
      _ = 0 := hdiag (x + y)
  have hI0 : Complex.I * (⟪x, L y⟫_ℂ - ⟪y, L x⟫_ℂ) = 0 := by
    calc Complex.I * (⟪x, L y⟫_ℂ - ⟪y, L x⟫_ℂ) = ⟪x + Complex.I • y, L (x + Complex.I • y)⟫_ℂ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, Complex.conj_I, hdiag x, hdiag y]; ring
      _ = 0 := hdiag (x + Complex.I • y)
  have h2 := (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
  exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪x, L y⟫_ℂ = 0 by
    linear_combination h1 + h2)).resolve_left two_ne_zero

private lemma eq_zero_of_inner_tmul_diag_eq_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {D : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    (hdiag : ∀ (ξ₁ : E₁) (ξ₂ : E₂),
      ⟪HilbertTensor.tmul ℂ ξ₁ ξ₂, D (HilbertTensor.tmul ℂ ξ₁ ξ₂)⟫_ℂ = 0) : D = 0 := by
  refine HilbertTensor.hom_ext fun η₁ η₂ ↦ HilbertTensor.ext_inner_tmul_left fun ξ₁ ξ₂ ↦ ?_
  rw [zero_apply, inner_zero_right, ← HilbertTensor.inner_leftSlice_apply]
  refine clm_inner_eq_zero_of_diag_eq_zero _ (fun z₂ ↦ ?_) ξ₂ η₂
  rw [HilbertTensor.inner_leftSlice_apply, ← HilbertTensor.inner_rightSlice_apply]
  exact clm_inner_eq_zero_of_diag_eq_zero _
    (fun z₁ ↦ by rw [HilbertTensor.inner_rightSlice_apply]; exact hdiag z₁ z₂) ξ₁ η₁

private lemma corner_proj_subtype {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {p' : E →L[ℂ] E} (hp : IsStarProjection p') :
    (cornerSubspace p').orthogonalProjectionOnto.comp (cornerSubspace p').subtypeL = .id ℂ _ ∧
      (cornerSubspace p').subtypeL.comp (cornerSubspace p').orthogonalProjectionOnto = p' := by
  refine ⟨ContinuousLinearMap.ext fun x ↦
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_cornerSubspace_eq hp]

private lemma inner_single_one_fin2 (i j : Fin 2) :
    ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single j (1 : ℂ)⟫_ℂ = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, PiLp.single_apply]

private lemma corner_one_mem_compressOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : VonNeumannAlgebra E) {p : E →L[ℂ] E} (hp : IsStarProjection p) :
    (1 : cornerSubspace p →L[ℂ] cornerSubspace p) ∈ compressOp p '' (A : Set (E →L[ℂ] E)) :=
  ⟨1, one_mem A, (corner_proj_subtype hp).1⟩

private lemma corner_star_compressOp_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : VonNeumannAlgebra E) (p : E →L[ℂ] E) :
    star (compressOp p '' (A : Set (E →L[ℂ] E))) ⊆ compressOp p '' (A : Set (E →L[ℂ] E)) := by
  rintro x hx; rcases Set.mem_star.mp hx with ⟨a, ha, hEq⟩
  refine ⟨star a, star_mem ha, ?_⟩
  calc compressOp p (star a)
      = star (compressOp p a) := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
            compressOp_def, compressOp_def, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
            Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]
    _ = star (star x) := by rw [hEq]
    _ = x := star_star x

private lemma corner_intertwine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : VonNeumannAlgebra E} {p' a : E →L[ℂ] E}
    (hp' : p' ∈ A.commutant) (hp : IsStarProjection p') (ha : a ∈ A) :
    (cornerSubspace p').subtypeL.comp (compressOp p' a) = a.comp (cornerSubspace p').subtypeL ∧
      (compressOp p' a).comp (cornerSubspace p').orthogonalProjectionOnto =
        (cornerSubspace p').orthogonalProjectionOnto.comp a := by
  have ha_comm : p' * a = a * p' := (mem_commutant_iff.mp hp' a ha).symm
  obtain ⟨hpr, hsub⟩ := corner_proj_subtype hp
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.subtypeL_apply, compressOp_apply]
    calc ((cornerSubspace p').orthogonalProjectionOnto (a ↑x) : E)
        = ((cornerSubspace p').subtypeL.comp (cornerSubspace p').orthogonalProjectionOnto)
            (a ↑x) := rfl
      _ = p' (a ↑x) := DFunLike.congr_fun hsub (a ↑x)
      _ = a (p' ↑x) := by rw [← mul_apply_eq_comp p' a, ha_comm, mul_apply_eq_comp]
      _ = a ↑x := by rw [mem_cornerSubspace_iff.mp x.property]
  · rw [compressOp_def, ContinuousLinearMap.comp_assoc]
    calc (cornerSubspace p').orthogonalProjectionOnto.comp
            (a.comp ((cornerSubspace p').subtypeL.comp
              (cornerSubspace p').orthogonalProjectionOnto))
        = (cornerSubspace p').orthogonalProjectionOnto.comp (a * p') := by
            rw [hsub, ContinuousLinearMap.mul_def]
      _ = ((cornerSubspace p').orthogonalProjectionOnto.comp p').comp a := by
            rw [← ha_comm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (cornerSubspace p').orthogonalProjectionOnto.comp a := by
            have hL : (cornerSubspace p').orthogonalProjectionOnto.comp p' =
                (cornerSubspace p').orthogonalProjectionOnto := by
              conv_lhs => rhs; rw [← hsub]
              rw [← ContinuousLinearMap.comp_assoc, hpr, ContinuousLinearMap.id_comp]
            rw [hL]

private lemma corner_S₀_comm {E₁ E₂ K₁ K₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {U : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    {U_adj : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ K₁ K₂}
    (hU_adjU : U_adj.comp U = .id ℂ _)
    {S Lc : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    {M : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂}
    (hLc : Lc = U.comp (M.comp U_adj)) (hSLc : Lc.comp S = S.comp Lc) :
    Commute (U_adj.comp (S.comp U)) M := by
  have hUc : U.comp M = Lc.comp U := by
    rw [hLc]; simp only [ContinuousLinearMap.comp_assoc, hU_adjU, ContinuousLinearMap.comp_id]
  have hUadjc : M.comp U_adj = U_adj.comp Lc := by
    rw [hLc, ← ContinuousLinearMap.comp_assoc U_adj U _, hU_adjU, ContinuousLinearMap.id_comp]
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  calc (U_adj.comp (S.comp U)).comp M
      = U_adj.comp (S.comp (U.comp M)) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = U_adj.comp ((S.comp Lc).comp U) := by rw [hUc]; simp only [ContinuousLinearMap.comp_assoc]
    _ = U_adj.comp ((Lc.comp S).comp U) := by rw [hSLc]
    _ = ((U_adj.comp Lc).comp S).comp U := by simp only [ContinuousLinearMap.comp_assoc]
    _ = M.comp (U_adj.comp (S.comp U)) := by
          rw [← hUadjc]; simp only [ContinuousLinearMap.comp_assoc]

private lemma corner_PTSP_eq_PSPTP {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {P T S : E →L[ℂ] E} {U : K →L[ℂ] E} {U_adj : E →L[ℂ] K}
    (hU_adjU : U_adj.comp U = .id ℂ K) (hUU_adj : U.comp U_adj = P)
    (hSP : S.comp P = P.comp S) (hPP : P.comp P = P)
    (hT₀S₀ : (U_adj.comp (T.comp U)).comp (U_adj.comp (S.comp U)) =
      (U_adj.comp (S.comp U)).comp (U_adj.comp (T.comp U))) :
    P * (T * S) * P = P * (S * T) * P := by
  let T₀ := U_adj.comp (T.comp U)
  let S₀ := U_adj.comp (S.comp U)
  have hSPm : S * P = P * S := by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hSP]
  have hPPm : P * P = P := by rw [ContinuousLinearMap.mul_def, hPP]
  have hPSP_eq : P * S * P = P * S := by
    calc P * S * P = P * (S * P) := mul_assoc _ _ _
      _ = P * (P * S) := by rw [hSPm]
      _ = (P * P) * S := (mul_assoc _ _ _).symm
      _ = P * S := by rw [hPPm]
  have hPTP : P * T * P = U.comp (T₀.comp U_adj) := by
    dsimp only [T₀]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hUU_adj]
    simp only [ContinuousLinearMap.comp_assoc]
  have hPSP : P * S * P = U.comp (S₀.comp U_adj) := by
    dsimp only [S₀]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hUU_adj]
    simp only [ContinuousLinearMap.comp_assoc]
  have h1 : P * (T * S) * P = (P * T * P) * (P * S * P) := by
    rw [hPSP_eq]
    calc P * (T * S) * P = (P * T) * (S * P) := by simp only [mul_assoc]
      _ = (P * T) * (P * S) := by rw [hSPm]
      _ = (P * T) * ((P * P) * S) := by rw [hPPm]
      _ = (P * T * P) * (P * S) := by simp only [mul_assoc]
  have h2 : P * (S * T) * P = (P * S * P) * (P * T * P) := by
    rw [hPSP_eq]
    calc P * (S * T) * P = (P * S) * (T * P) := by simp only [mul_assoc]
      _ = (S * P) * (T * P) := by rw [hSPm]
      _ = S * (P * (T * P)) := mul_assoc _ _ _
      _ = S * ((P * P) * (T * P)) := by rw [hPPm]
      _ = (S * P) * (P * T * P) := by simp only [mul_assoc]
      _ = (P * S) * (P * T * P) := by rw [hSPm]
  have hcomm : (P * T * P) * (P * S * P) = (P * S * P) * (P * T * P) := by
    rw [hPTP, hPSP, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    calc (U.comp (T₀.comp U_adj)).comp (U.comp (S₀.comp U_adj))
        = U.comp (((T₀.comp (U_adj.comp U)).comp S₀).comp U_adj) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = U.comp (((T₀.comp S₀)).comp U_adj) := by
            rw [hU_adjU, ContinuousLinearMap.comp_id]
      _ = U.comp ((S₀.comp T₀).comp U_adj) := by rw [hT₀S₀]
      _ = (U.comp (S₀.comp U_adj)).comp (U.comp (T₀.comp U_adj)) := by
            conv_rhs => simp only [ContinuousLinearMap.comp_assoc]
            rw [← ContinuousLinearMap.comp_assoc U_adj U _, hU_adjU,
              ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
  rw [h1, h2, hcomm]

private lemma inner_tmul_commutator_eq_zero_of_corner_commutant {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {A₁ : VonNeumannAlgebra E₁} {A₂ : VonNeumannAlgebra E₂} (v₁ : E₁) (v₂ : E₂)
    {T S : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    (hT : T ∈ (A₁.tensor A₂).commutant)
    (hS : S ∈ (A₁.commutant.tensor A₂.commutant).commutant)
    (hN : ((VonNeumannAlgebra.adjoin
        (compressOp (A₁.cyclicSubspace v₁).starProjection '' (A₁ : Set (E₁ →L[ℂ] E₁)))).tensor
      (VonNeumannAlgebra.adjoin
        (compressOp (A₂.cyclicSubspace v₂).starProjection ''
          (A₂ : Set (E₂ →L[ℂ] E₂))))).commutant ≤
      (VonNeumannAlgebra.adjoin
        (compressOp (A₁.cyclicSubspace v₁).starProjection ''
          (A₁ : Set (E₁ →L[ℂ] E₁)))).commutant.tensor
      (VonNeumannAlgebra.adjoin
        (compressOp (A₂.cyclicSubspace v₂).starProjection ''
          (A₂ : Set (E₂ →L[ℂ] E₂)))).commutant) :
    ⟪HilbertTensor.tmul ℂ v₁ v₂, (T * S - S * T) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ = 0 := by
  let p₁' := (A₁.cyclicSubspace v₁).starProjection
  let p₂' := (A₂.cyclicSubspace v₂).starProjection
  have hp₁' : p₁' ∈ A₁.commutant := A₁.starProjection_cyclicSubspace_mem_commutant v₁
  have hp₂' : p₂' ∈ A₂.commutant := A₂.starProjection_cyclicSubspace_mem_commutant v₂
  have hp₁ : IsStarProjection p₁' :=
    ⟨Submodule.isIdempotentElem_starProjection _, (isPositive_starProjection _).isSelfAdjoint⟩
  have hp₂ : IsStarProjection p₂' :=
    ⟨Submodule.isIdempotentElem_starProjection _, (isPositive_starProjection _).isSelfAdjoint⟩
  let K₁ := cornerSubspace p₁'; let K₂ := cornerSubspace p₂'
  let N₁ := VonNeumannAlgebra.adjoin (compressOp p₁' '' (A₁ : Set (E₁ →L[ℂ] E₁)))
  let N₂ := VonNeumannAlgebra.adjoin (compressOp p₂' '' (A₂ : Set (E₂ →L[ℂ] E₂)))
  let U : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ E₁ E₂ :=
    HilbertTensor.mapL K₁.subtypeL K₂.subtypeL
  let U_adj : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ K₁ K₂ :=
    HilbertTensor.mapL K₁.orthogonalProjectionOnto K₂.orthogonalProjectionOnto
  let P : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂ := HilbertTensor.mapL p₁' p₂'
  obtain ⟨hpr₁, hsub₁⟩ := corner_proj_subtype hp₁
  obtain ⟨hpr₂, hsub₂⟩ := corner_proj_subtype hp₂
  have hU_adjU : U_adj.comp U = .id ℂ _ := by
    dsimp only [U, U_adj]; rw [← HilbertTensor.mapL_comp, hpr₁, hpr₂, HilbertTensor.mapL_id_id]
  have hUU_adj : U.comp U_adj = P := by
    dsimp only [U, U_adj, P]; rw [← HilbertTensor.mapL_comp, hsub₁, hsub₂]
  let T₀ : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂ := U_adj.comp (T.comp U)
  let S₀ : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂ := U_adj.comp (S.comp U)
  have hT₀_mem : T₀ ∈ (N₁.tensor N₂).commutant := by
    let s₁ := compressOp p₁' '' (A₁ : Set (E₁ →L[ℂ] E₁))
    let s₂ := compressOp p₂' '' (A₂ : Set (E₂ →L[ℂ] E₂))
    have hcomm_gen : T₀ ∈ (VonNeumannAlgebra.adjoin
        {X | ∃ b₁ ∈ s₁, ∃ b₂ ∈ s₂, HilbertTensor.mapL b₁ b₂ = X}).commutant := by
      have hG_star : star {X : HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂ |
            ∃ b₁ ∈ s₁, ∃ b₂ ∈ s₂, HilbertTensor.mapL b₁ b₂ = X} ⊆
          {X | ∃ b₁ ∈ s₁, ∃ b₂ ∈ s₂, HilbertTensor.mapL b₁ b₂ = X} := by
        rintro x hx; rcases Set.mem_star.mp hx with ⟨b₁, hb₁, b₂, hb₂, hEq⟩
        exact ⟨star b₁,
          corner_star_compressOp_subset A₁ p₁' (by rw [Set.mem_star, star_star]; exact hb₁),
          star b₂,
          corner_star_compressOp_subset A₂ p₂' (by rw [Set.mem_star, star_star]; exact hb₂),
          by rw [← HilbertTensor.star_mapL, hEq, star_star]⟩
      rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.union_eq_left.mpr hG_star,
        Set.mem_centralizer_iff]
      rintro _ ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      obtain ⟨hsub_a₁, hpr_a₁⟩ := corner_intertwine hp₁' hp₁ ha₁
      obtain ⟨hsub_a₂, hpr_a₂⟩ := corner_intertwine hp₂' hp₂ ha₂
      have hUM : U.comp (HilbertTensor.mapL (compressOp p₁' a₁) (compressOp p₂' a₂)) =
          (HilbertTensor.mapL a₁ a₂).comp U := by
        dsimp only [U]; rw [← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp, hsub_a₁, hsub_a₂]
      have hMU : (HilbertTensor.mapL (compressOp p₁' a₁) (compressOp p₂' a₂)).comp U_adj =
          U_adj.comp (HilbertTensor.mapL a₁ a₂) := by
        dsimp only [U_adj]
        rw [← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp, hpr_a₁, hpr_a₂]
      have hTab : (HilbertTensor.mapL a₁ a₂).comp T = T.comp (HilbertTensor.mapL a₁ a₂) := by
        rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
        exact mem_commutant_iff.mp hT _ (mapL_mem_tensor ha₁ ha₂)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      calc HilbertTensor.mapL (compressOp p₁' a₁) (compressOp p₂' a₂) ∘L T₀
          = (HilbertTensor.mapL (compressOp p₁' a₁) (compressOp p₂' a₂) ∘L U_adj) ∘L
              (T ∘L U) := by dsimp only [T₀]; simp only [ContinuousLinearMap.comp_assoc]
        _ = U_adj ∘L ((HilbertTensor.mapL a₁ a₂ ∘L T) ∘L U) := by
              rw [hMU]; simp only [ContinuousLinearMap.comp_assoc]
        _ = U_adj ∘L (T ∘L (HilbertTensor.mapL a₁ a₂ ∘L U)) := by
              rw [hTab]; simp only [ContinuousLinearMap.comp_assoc]
        _ = T₀ ∘L HilbertTensor.mapL (compressOp p₁' a₁) (compressOp p₂' a₂) := by
              rw [← hUM]; dsimp only [T₀]; simp only [ContinuousLinearMap.comp_assoc]
    have hN_eq : N₁.tensor N₂ =
        VonNeumannAlgebra.adjoin {X | ∃ b₁ ∈ s₁, ∃ b₂ ∈ s₂, HilbertTensor.mapL b₁ b₂ = X} := by
      dsimp only [N₁, N₂, s₁, s₂]
      exact (adjoin_mapL_eq_tensor_adjoin (corner_one_mem_compressOp A₁ hp₁)
        (corner_one_mem_compressOp A₂ hp₂) (corner_star_compressOp_subset A₁ p₁')
        (corner_star_compressOp_subset A₂ p₂')).symm
    rw [hN_eq]; exact hcomm_gen
  have hT₀_comm : T₀ ∈ N₁.commutant.tensor N₂.commutant := hN hT₀_mem
  have hS₀_mem : S₀ ∈ (N₁.commutant.tensor N₂.commutant).commutant := by
    rw [mem_commutant_tensor_iff]; intro c₁ hc₁ c₂ hc₂
    rw [commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra A₁ hp₁' hp₁,
      mem_cornerVonNeumannAlgebra_iff] at hc₁
    rw [commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra A₂ hp₂' hp₂,
      mem_cornerVonNeumannAlgebra_iff] at hc₂
    let Lc := HilbertTensor.mapL (liftCornerOp p₁' c₁) (liftCornerOp p₂' c₂)
    have hLc_eq : Lc = U.comp ((HilbertTensor.mapL c₁ c₂).comp U_adj) := by
      dsimp only [Lc, U, U_adj]
      rw [liftCornerOp_def, liftCornerOp_def, ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp]
    have hSLc : Lc.comp S = S.comp Lc := by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact mem_commutant_iff.mp hS Lc (mapL_mem_tensor hc₁ hc₂)
    exact corner_S₀_comm hU_adjU hLc_eq hSLc
  have hT₀S₀ : T₀.comp S₀ = S₀.comp T₀ := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    exact mem_commutant_iff.mp hS₀_mem T₀ hT₀_comm
  have hSP : S.comp P = P.comp S := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    exact (mem_commutant_iff.mp hS P (mapL_mem_tensor hp₁' hp₂')).symm
  have hPP : P.comp P = P := by
    dsimp only [P]
    rw [← HilbertTensor.mapL_comp, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      hp₁.isIdempotentElem.eq, hp₂.isIdempotentElem.eq]
  have hPTSP : P * (T * S) * P = P * (S * T) * P :=
    corner_PTSP_eq_PSPTP hU_adjU hUU_adj hSP hPP hT₀S₀
  have hP_sa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hp₁.isSelfAdjoint.star_eq,
      hp₂.isSelfAdjoint.star_eq]
  have hPv : P (HilbertTensor.tmul ℂ v₁ v₂) = HilbertTensor.tmul ℂ v₁ v₂ := by
    dsimp only [P]
    rw [HilbertTensor.mapL_tmul,
      Submodule.starProjection_eq_self_iff.mpr (A₁.self_mem_cyclicSubspace v₁),
      Submodule.starProjection_eq_self_iff.mpr (A₂.self_mem_cyclicSubspace v₂)]
  have hconj (M : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
      ⟪P (HilbertTensor.tmul ℂ v₁ v₂), M (P (HilbertTensor.tmul ℂ v₁ v₂))⟫_ℂ =
        ⟪HilbertTensor.tmul ℂ v₁ v₂, (P * M * P) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ := by
    change ⟪P _, M (P _)⟫_ℂ = ⟪_, P (M (P _))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hP_sa.star_eq]
  rw [sub_apply, inner_sub_right, sub_eq_zero]
  calc ⟪HilbertTensor.tmul ℂ v₁ v₂, (T * S) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ
      = ⟪P (HilbertTensor.tmul ℂ v₁ v₂), (T * S) (P (HilbertTensor.tmul ℂ v₁ v₂))⟫_ℂ := by
          rw [hPv]
    _ = ⟪HilbertTensor.tmul ℂ v₁ v₂, (P * (T * S) * P) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ :=
          hconj (T * S)
    _ = ⟪HilbertTensor.tmul ℂ v₁ v₂, (P * (S * T) * P) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ := by
          rw [hPTSP]
    _ = ⟪P (HilbertTensor.tmul ℂ v₁ v₂), (S * T) (P (HilbertTensor.tmul ℂ v₁ v₂))⟫_ℂ :=
          (hconj (S * T)).symm
    _ = ⟪HilbertTensor.tmul ℂ v₁ v₂, (S * T) (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ := by rw [hPv]

private noncomputable def tensorFourShuffle (E₁ F₁ E₂ F₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] :
    HilbertTensor ℂ (HilbertTensor ℂ E₁ F₁) (HilbertTensor ℂ E₂ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂) :=
  let swap23 : HilbertTensor ℂ F₁ (HilbertTensor ℂ E₂ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ E₂ (HilbertTensor ℂ F₁ F₂) :=
    ((HilbertTensor.assocIsometry ℂ F₁ E₂ F₂).symm.trans
      (HilbertTensor.congrIsometry (HilbertTensor.commIsometry ℂ F₁ E₂) (.refl ℂ F₂))).trans
      (HilbertTensor.assocIsometry ℂ E₂ F₁ F₂)
  ((HilbertTensor.assocIsometry ℂ E₁ F₁ (HilbertTensor ℂ E₂ F₂)).trans
    (HilbertTensor.congrIsometry (.refl ℂ E₁) swap23)).trans
    (HilbertTensor.assocIsometry ℂ E₁ E₂ (HilbertTensor ℂ F₁ F₂)).symm

private lemma tensorFourShuffle_tmul {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (x₁ : E₁) (y₁ : F₁) (x₂ : E₂) (y₂ : F₂) :
    tensorFourShuffle E₁ F₁ E₂ F₂
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂) := by
  dsimp only [tensorFourShuffle]
  simp only [LinearIsometryEquiv.trans_apply, HilbertTensor.assocIsometry_tmul,
    HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
    HilbertTensor.assocIsometry_symm_tmul, HilbertTensor.commIsometry_tmul]

private lemma conj_iso_mul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (M₁ M₂ : F →L[ℂ] F) :
    (e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (M₁.comp e.toLinearIsometry.toContinuousLinearMap)) *
      (e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (M₂.comp e.toLinearIsometry.toContinuousLinearMap)) =
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((M₁ * M₂).comp e.toLinearIsometry.toContinuousLinearMap) := by
  ext x
  change e.symm (M₁ (e (e.symm (M₂ (e x))))) = e.symm ((M₁ * M₂) (e x))
  rw [e.apply_symm_apply]; rfl

private lemma conj_iso_sub {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (M₁ M₂ : F →L[ℂ] F) :
    (e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (M₁.comp e.toLinearIsometry.toContinuousLinearMap)) -
      (e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (M₂.comp e.toLinearIsometry.toContinuousLinearMap)) =
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((M₁ - M₂).comp e.toLinearIsometry.toContinuousLinearMap) := by
  ext x
  change e.symm (M₁ (e x)) - e.symm (M₂ (e x)) = e.symm ((M₁ - M₂) (e x))
  rw [sub_apply, map_sub]

private lemma hom_ext_four {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f g : HilbertTensor ℂ (HilbertTensor ℂ E₁ F₁) (HilbertTensor ℂ E₂ F₂) →L[ℂ] G}
    (h : ∀ x₁ y₁ x₂ y₂,
      f (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)) =
        g (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂))) :
    f = g := by
  refine HilbertTensor.hom_ext fun u v ↦ ?_
  have h1 (x₂ : E₂) (y₂ : F₂) :
      f.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ x₂ y₂)) =
        g.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ x₂ y₂)) :=
    HilbertTensor.hom_ext fun x₁ y₁ ↦ by simpa [HilbertTensor.tmulLeft_apply] using h x₁ y₁ x₂ y₂
  have h2 : f.comp (HilbertTensor.tmulRight ℂ u) = g.comp (HilbertTensor.tmulRight ℂ u) :=
    HilbertTensor.hom_ext fun x₂ y₂ ↦ by
      simpa [HilbertTensor.tmulRight_apply, HilbertTensor.tmulLeft_apply] using
        DFunLike.congr_fun (h1 x₂ y₂) u
  simpa [HilbertTensor.tmulRight_apply] using DFunLike.congr_fun h2 v

private lemma conj_iso_mapL_of_tmul {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e : HilbertTensor ℂ (HilbertTensor ℂ E₁ F₁) (HilbertTensor ℂ E₂ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂))
    (he : ∀ x₁ y₁ x₂ y₂,
      e (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)) =
        HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂))
    (a₁ : E₁ →L[ℂ] E₁) (b₁ : F₁ →L[ℂ] F₁) (a₂ : E₂ →L[ℂ] E₂) (b₂ : F₂ →L[ℂ] F₂) :
    e.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂)).comp
        e.toLinearIsometry.toContinuousLinearMap) =
      HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂) := by
  have hnat : e.toLinearIsometry.toContinuousLinearMap.comp
      (HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂)) =
      (HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂)).comp
        e.toLinearIsometry.toContinuousLinearMap := by
    refine hom_ext_four fun x₁ y₁ x₂ y₂ ↦ ?_
    change e (HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂)
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂))) =
      HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂)
        (e (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)))
    rw [HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, he, he,
      HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h : e (HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂) x) =
      HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂) (e x) :=
    DFunLike.congr_fun hnat x
  change e.symm (HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂) (e x)) =
    HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂) x
  rw [← h, e.symm_apply_apply]

private lemma conj_tensorFourShuffle_mapL {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (a₁ : E₁ →L[ℂ] E₁) (b₁ : F₁ →L[ℂ] F₁) (a₂ : E₂ →L[ℂ] E₂) (b₂ : F₂ →L[ℂ] F₂) :
    let V := tensorFourShuffle E₁ F₁ E₂ F₂
    V.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.mapL (HilbertTensor.mapL a₁ a₂) (HilbertTensor.mapL b₁ b₂)).comp
        V.toLinearIsometry.toContinuousLinearMap) =
      HilbertTensor.mapL (HilbertTensor.mapL a₁ b₁) (HilbertTensor.mapL a₂ b₂) :=
  conj_iso_mapL_of_tmul (tensorFourShuffle E₁ F₁ E₂ F₂) tensorFourShuffle_tmul a₁ b₁ a₂ b₂

private lemma mem_tensor_bot_iff_exists_mapL_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : VonNeumannAlgebra E} {X : HilbertTensor ℂ E F →L[ℂ] HilbertTensor ℂ E F}
    {e₀ : F} (he₀ : ⟪e₀, e₀⟫_ℂ = 1) (hX : X ∈ M.tensor (⊥ : VonNeumannAlgebra F)) :
    ∃ A ∈ M, X = HilbertTensor.mapL A 1 := by
  let A : E →L[ℂ] E := HilbertTensor.rightSlice e₀ e₀ X
  refine ⟨A, rightSlice_mem_of_mem_tensor hX e₀ e₀, ?_⟩
  rw [← sub_eq_zero, HilbertTensor.eq_zero_iff_forall_leftSlice_eq_zero]
  intro u v
  rcases VonNeumannAlgebra.mem_bot.mp (leftSlice_mem_of_mem_tensor hX u v) with ⟨c, hc⟩
  have hAu : ⟪u, A v⟫_ℂ = c := by
    calc ⟪u, A v⟫_ℂ = ⟪HilbertTensor.tmul ℂ u e₀, X (HilbertTensor.tmul ℂ v e₀)⟫_ℂ :=
          HilbertTensor.inner_rightSlice_apply e₀ e₀ X u v
      _ = ⟪e₀, HilbertTensor.leftSlice u v X e₀⟫_ℂ :=
          (HilbertTensor.inner_leftSlice_apply u v X e₀ e₀).symm
      _ = c := by rw [← hc, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          inner_smul_right, he₀, mul_one]
  rw [sub_eq_add_neg, HilbertTensor.leftSlice_add, ← neg_one_smul ℂ (HilbertTensor.mapL A 1),
    HilbertTensor.leftSlice_smul, HilbertTensor.leftSlice_mapL, hAu, ← hc,
    Algebra.algebraMap_eq_smul_one, neg_one_smul, add_neg_cancel]

private lemma isSeparatingVector_tmul_add_smul_tensor_bot {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} (hsep : M.IsSeparatingVector Ω) (ξ : E) (α : ℂ) :
    let K := EuclideanSpace ℂ (Fin 2)
    (M.tensor (⊥ : VonNeumannAlgebra K)).IsSeparatingVector
      (HilbertTensor.tmul ℂ Ω (EuclideanSpace.single 0 1) +
        α • HilbertTensor.tmul ℂ ξ (EuclideanSpace.single 1 1)) := by
  intro K
  let e₀ : K := EuclideanSpace.single 0 1; let e₁ : K := EuclideanSpace.single 1 1
  have he₀ : ⟪e₀, e₀⟫_ℂ = 1 := inner_single_one_fin2 0 0
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := inner_single_one_fin2 0 1
  rw [isSeparatingVector_iff]; intro X hX hX0
  obtain ⟨A, hA, rfl⟩ := mem_tensor_bot_iff_exists_mapL_one he₀ hX
  rw [map_add, map_smul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
    one_apply_eq_self, one_apply_eq_self] at hX0
  have hinner : ⟪HilbertTensor.tmul ℂ (A Ω) e₀,
      HilbertTensor.tmul ℂ (A Ω) e₀ + α • HilbertTensor.tmul ℂ (A ξ) e₁⟫_ℂ = 0 := by
    rw [hX0, inner_zero_right]
  rw [inner_add_right, inner_smul_right, HilbertTensor.inner_tmul, HilbertTensor.inner_tmul,
    he₀, he₀₁, mul_one, mul_zero, mul_zero, add_zero, inner_self_eq_zero] at hinner
  rw [(isSeparatingVector_iff.mp hsep) hA hinner, HilbertTensor.mapL_zero_left]

private noncomputable def shuffleLift {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (R : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
    HilbertTensor ℂ (HilbertTensor ℂ E₁ K) (HilbertTensor ℂ E₂ K) →L[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ K) (HilbertTensor ℂ E₂ K) :=
  (tensorFourShuffle E₁ K E₂ K).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((HilbertTensor.mapL R (1 : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K)).comp
      (tensorFourShuffle E₁ K E₂ K).toLinearIsometry.toContinuousLinearMap)

private lemma shuffleLift_mul {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (R₁ R₂ : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
    shuffleLift (K := K) R₁ * shuffleLift (K := K) R₂ = shuffleLift (K := K) (R₁ * R₂) := by
  dsimp only [shuffleLift]
  rw [conj_iso_mul, ← HilbertTensor.mapL_mul, mul_one]

private lemma shuffleLift_sub {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (R₁ R₂ : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
    shuffleLift (K := K) R₁ - shuffleLift (K := K) R₂ = shuffleLift (K := K) (R₁ - R₂) := by
  dsimp only [shuffleLift]
  rw [conj_iso_sub, sub_eq_add_neg R₁ R₂, ← neg_one_smul ℂ R₂,
    HilbertTensor.mapL_add_left, HilbertTensor.mapL_smul_left, neg_one_smul, ← sub_eq_add_neg]

private lemma shuffleLift_mem_commutant_tensor {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A₁ : VonNeumannAlgebra E₁} {A₂ : VonNeumannAlgebra E₂} {e₀ : K} (he₀ : ⟪e₀, e₀⟫_ℂ = 1)
    {T : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂} (hT : T ∈ (A₁.tensor A₂).commutant) :
    shuffleLift (K := K) T ∈
      ((A₁.tensor (⊥ : VonNeumannAlgebra K)).tensor
        (A₂.tensor (⊥ : VonNeumannAlgebra K))).commutant := by
  rw [mem_commutant_tensor_iff]; intro X hX Y hY
  obtain ⟨A, hA, rfl⟩ := mem_tensor_bot_iff_exists_mapL_one he₀ hX
  obtain ⟨B, hB, rfl⟩ := mem_tensor_bot_iff_exists_mapL_one he₀ hY
  have hconj : HilbertTensor.mapL (HilbertTensor.mapL A 1) (HilbertTensor.mapL B 1) =
      shuffleLift (K := K) (HilbertTensor.mapL A B) := by
    have h := (conj_tensorFourShuffle_mapL A (1 : K →L[ℂ] K) B (1 : K →L[ℂ] K)).symm
    rwa [HilbertTensor.mapL_one_one] at h
  have hTAB : T * HilbertTensor.mapL A B = HilbertTensor.mapL A B * T :=
    (mem_commutant_iff.mp hT _ (mapL_mem_tensor hA hB)).symm
  rw [commute_iff_eq, hconj, shuffleLift_mul, shuffleLift_mul, hTAB]

private lemma shuffleLift_mem_commutant_tensor_commutant {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A₁ : VonNeumannAlgebra E₁} {A₂ : VonNeumannAlgebra E₂}
    {S : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    (hS : S ∈ (A₁.commutant.tensor A₂.commutant).commutant) :
    shuffleLift (K := K) S ∈
      ((A₁.tensor (⊥ : VonNeumannAlgebra K)).commutant.tensor
        (A₂.tensor (⊥ : VonNeumannAlgebra K)).commutant).commutant := by
  let s₁ : Set (HilbertTensor ℂ E₁ K →L[ℂ] HilbertTensor ℂ E₁ K) :=
    {X | ∃ a₁' ∈ A₁.commutant, ∃ b₁ : K →L[ℂ] K, HilbertTensor.mapL a₁' b₁ = X}
  let s₂ : Set (HilbertTensor ℂ E₂ K →L[ℂ] HilbertTensor ℂ E₂ K) :=
    {Y | ∃ a₂' ∈ A₂.commutant, ∃ b₂ : K →L[ℂ] K, HilbertTensor.mapL a₂' b₂ = Y}
  have hs₁_one : (1 : HilbertTensor ℂ E₁ K →L[ℂ] HilbertTensor ℂ E₁ K) ∈ s₁ :=
    ⟨1, one_mem _, 1, HilbertTensor.mapL_one_one⟩
  have hs₂_one : (1 : HilbertTensor ℂ E₂ K →L[ℂ] HilbertTensor ℂ E₂ K) ∈ s₂ :=
    ⟨1, one_mem _, 1, HilbertTensor.mapL_one_one⟩
  have hs₁_star : star s₁ ⊆ s₁ := by
    rintro x hx; rcases Set.mem_star.mp hx with ⟨a₁', ha₁', b₁, hEq⟩
    exact ⟨star a₁', star_mem ha₁', star b₁, by rw [← HilbertTensor.star_mapL, hEq, star_star]⟩
  have hs₂_star : star s₂ ⊆ s₂ := by
    rintro x hx; rcases Set.mem_star.mp hx with ⟨a₂', ha₂', b₂, hEq⟩
    exact ⟨star a₂', star_mem ha₂', star b₂, by rw [← HilbertTensor.star_mapL, hEq, star_star]⟩
  have hM1t_comm :
      (A₁.tensor (⊥ : VonNeumannAlgebra K)).commutant = VonNeumannAlgebra.adjoin s₁ := by
    rw [commutant_tensor_bot, tensor_def]; congr 1; ext X
    exact ⟨fun ⟨a, ha, b, _, h⟩ ↦ ⟨a, ha, b, h⟩, fun ⟨a, ha, b, h⟩ ↦ ⟨a, ha, b, mem_top, h⟩⟩
  have hM2t_comm :
      (A₂.tensor (⊥ : VonNeumannAlgebra K)).commutant = VonNeumannAlgebra.adjoin s₂ := by
    rw [commutant_tensor_bot, tensor_def]; congr 1; ext Y
    exact ⟨fun ⟨a, ha, b, _, h⟩ ↦ ⟨a, ha, b, h⟩, fun ⟨a, ha, b, h⟩ ↦ ⟨a, ha, b, mem_top, h⟩⟩
  let G : Set (HilbertTensor ℂ (HilbertTensor ℂ E₁ K) (HilbertTensor ℂ E₂ K) →L[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ K) (HilbertTensor ℂ E₂ K)) :=
    {W | ∃ X ∈ s₁, ∃ Y ∈ s₂, HilbertTensor.mapL X Y = W}
  have hG_star : star G ⊆ G := by
    rintro x hx; rcases Set.mem_star.mp hx with ⟨X, hX, Y, hY, hEq⟩
    exact ⟨star X, hs₁_star (Set.mem_star.mpr (by simpa using hX)),
      star Y, hs₂_star (Set.mem_star.mpr (by simpa using hY)),
      by rw [← HilbertTensor.star_mapL, hEq, star_star]⟩
  rw [hM1t_comm, hM2t_comm, ← adjoin_mapL_eq_tensor_adjoin hs₁_one hs₂_one hs₁_star hs₂_star,
    ← SetLike.mem_coe, coe_commutant_adjoin, Set.union_eq_left.mpr hG_star,
    Set.mem_centralizer_iff]
  rintro _ ⟨_, ⟨a₁', ha₁', b₁, rfl⟩, _, ⟨a₂', ha₂', b₂, rfl⟩, rfl⟩
  let V := tensorFourShuffle E₁ K E₂ K
  let L₀ := HilbertTensor.mapL (HilbertTensor.mapL a₁' a₂') (HilbertTensor.mapL b₁ b₂)
  let S₁ := HilbertTensor.mapL S (1 : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K)
  have hSa := mem_commutant_iff.mp hS _ (mapL_mem_tensor ha₁' ha₂')
  have hmid : L₀ * S₁ = S₁ * L₀ := by
    dsimp only [L₀, S₁]
    rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hSa, mul_one, one_mul]
  rw [← conj_tensorFourShuffle_mapL a₁' b₁ a₂' b₂]
  dsimp only [shuffleLift, V]
  rw [conj_iso_mul, conj_iso_mul, hmid]

private lemma inner_four_ortho_expand {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {e₀ e₁ : K} (he₀ : ⟪e₀, e₀⟫_ℂ = 1) (he₁ : ⟪e₁, e₁⟫_ℂ = 1)
    (he₀₁ : ⟪e₀, e₁⟫_ℂ = 0) (he₁₀ : ⟪e₁, e₀⟫_ℂ = 0)
    (D : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂)
    (Ω₁ ξ₁ : E₁) (Ω₂ ξ₂ : E₂) (α γ : ℂ) :
    let v₀₀ := HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω₁ Ω₂) (HilbertTensor.tmul ℂ e₀ e₀)
    let v₀₁ := HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω₁ ξ₂) (HilbertTensor.tmul ℂ e₀ e₁)
    let v₁₀ := HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ξ₁ Ω₂) (HilbertTensor.tmul ℂ e₁ e₀)
    let v₁₁ := HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ξ₁ ξ₂) (HilbertTensor.tmul ℂ e₁ e₁)
    ⟪v₀₀ + γ • v₀₁ + α • v₁₀ + (α * γ) • v₁₁,
      (HilbertTensor.mapL D (1 : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K))
        (v₀₀ + γ • v₀₁ + α • v₁₀ + (α * γ) • v₁₁)⟫_ℂ =
      ⟪HilbertTensor.tmul ℂ Ω₁ Ω₂, D (HilbertTensor.tmul ℂ Ω₁ Ω₂)⟫_ℂ +
        (star γ * γ) * ⟪HilbertTensor.tmul ℂ Ω₁ ξ₂, D (HilbertTensor.tmul ℂ Ω₁ ξ₂)⟫_ℂ +
        (star α * α) * ⟪HilbertTensor.tmul ℂ ξ₁ Ω₂, D (HilbertTensor.tmul ℂ ξ₁ Ω₂)⟫_ℂ +
        (star α * α * (star γ * γ)) *
          ⟪HilbertTensor.tmul ℂ ξ₁ ξ₂, D (HilbertTensor.tmul ℂ ξ₁ ξ₂)⟫_ℂ := by
  intro v₀₀ v₀₁ v₁₀ v₁₁
  have hterm (u₁ u₂ v₁ v₂ : K) (x₁ y₁ : E₁) (x₂ y₂ : E₂) :
      ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ u₁ u₂),
        (HilbertTensor.mapL D (1 : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K))
          (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ y₁ y₂) (HilbertTensor.tmul ℂ v₁ v₂))⟫_ℂ =
      ⟪HilbertTensor.tmul ℂ x₁ x₂, D (HilbertTensor.tmul ℂ y₁ y₂)⟫_ℂ *
        (⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ) := by
    rw [HilbertTensor.mapL_tmul, one_apply_eq_self, HilbertTensor.inner_tmul,
      HilbertTensor.inner_tmul]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  dsimp only [v₀₀, v₀₁, v₁₀, v₁₁]
  simp only [hterm, he₀, he₁, he₀₁, he₁₀, mul_zero, mul_one, add_zero, zero_add,
    starRingEnd_apply, star_mul']
  ring

private lemma shuffle_tmul_add_smul {E₁ E₂ K : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ω₁ ξ₁ : E₁) (Ω₂ ξ₂ : E₂) (e₀ e₁ : K) (α γ : ℂ) :
    tensorFourShuffle E₁ K E₂ K
      (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω₁ e₀ + α • HilbertTensor.tmul ℂ ξ₁ e₁)
        (HilbertTensor.tmul ℂ Ω₂ e₀ + γ • HilbertTensor.tmul ℂ ξ₂ e₁)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω₁ Ω₂) (HilbertTensor.tmul ℂ e₀ e₀) +
        γ • HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω₁ ξ₂) (HilbertTensor.tmul ℂ e₀ e₁) +
        α • HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ξ₁ Ω₂) (HilbertTensor.tmul ℂ e₁ e₀) +
        (α * γ) • HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ξ₁ ξ₂)
          (HilbertTensor.tmul ℂ e₁ e₁) := by
  rw [HilbertTensor.add_tmul, HilbertTensor.tmul_add, HilbertTensor.tmul_add,
    HilbertTensor.smul_tmul', HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
    HilbertTensor.tmul_smul, smul_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    tensorFourShuffle_tmul, tensorFourShuffle_tmul, tensorFourShuffle_tmul, tensorFourShuffle_tmul]
  abel

private lemma separating_polarization_poly {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {A₁ : VonNeumannAlgebra E₁} {A₂ : VonNeumannAlgebra E₂} {Ω₁ : E₁} {Ω₂ : E₂}
    (hsep₁ : A₁.IsSeparatingVector Ω₁) (hsep₂ : A₂.IsSeparatingVector Ω₂)
    (ξ₁ : E₁) (ξ₂ : E₂) {T S : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂}
    (hT : T ∈ (A₁.tensor A₂).commutant) (hS : S ∈ (A₁.commutant.tensor A₂.commutant).commutant)
    (hcyc_sep : ∀ {F₁ : Type u₁} {F₂ : Type u₂}
      [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
      [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
      {M₁' : VonNeumannAlgebra F₁} {M₂' : VonNeumannAlgebra F₂} {Φ₁ : F₁} {Φ₂ : F₂},
      M₁'.IsCyclicVector Φ₁ → M₁'.IsSeparatingVector Φ₁ →
      M₂'.IsCyclicVector Φ₂ → M₂'.IsSeparatingVector Φ₂ →
      (M₁'.tensor M₂').commutant = M₁'.commutant.tensor M₂'.commutant)
    (α γ : ℂ) :
    let D := T * S - S * T
    ⟪HilbertTensor.tmul ℂ Ω₁ Ω₂, D (HilbertTensor.tmul ℂ Ω₁ Ω₂)⟫_ℂ +
      (star γ * γ) * ⟪HilbertTensor.tmul ℂ Ω₁ ξ₂, D (HilbertTensor.tmul ℂ Ω₁ ξ₂)⟫_ℂ +
      (star α * α) * ⟪HilbertTensor.tmul ℂ ξ₁ Ω₂, D (HilbertTensor.tmul ℂ ξ₁ Ω₂)⟫_ℂ +
      (star α * α * (star γ * γ)) * ⟪HilbertTensor.tmul ℂ ξ₁ ξ₂,
        D (HilbertTensor.tmul ℂ ξ₁ ξ₂)⟫_ℂ = 0 := by
  intro D
  let K := EuclideanSpace ℂ (Fin 2)
  let e₀ : K := EuclideanSpace.single 0 1; let e₁ : K := EuclideanSpace.single 1 1
  have he₀ : ⟪e₀, e₀⟫_ℂ = 1 := inner_single_one_fin2 0 0
  have he₁ : ⟪e₁, e₁⟫_ℂ = 1 := inner_single_one_fin2 1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := inner_single_one_fin2 0 1
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := inner_single_one_fin2 1 0
  let Φ₁ := HilbertTensor.tmul ℂ Ω₁ e₀ + α • HilbertTensor.tmul ℂ ξ₁ e₁
  let Φ₂ := HilbertTensor.tmul ℂ Ω₂ e₀ + γ • HilbertTensor.tmul ℂ ξ₂ e₁
  have hdiag : ⟪HilbertTensor.tmul ℂ Φ₁ Φ₂,
      (shuffleLift (K := K) T * shuffleLift (K := K) S -
        shuffleLift (K := K) S * shuffleLift (K := K) T) (HilbertTensor.tmul ℂ Φ₁ Φ₂)⟫_ℂ = 0 :=
    inner_tmul_commutator_eq_zero_of_corner_commutant Φ₁ Φ₂
      (shuffleLift_mem_commutant_tensor he₀ hT) (shuffleLift_mem_commutant_tensor_commutant hS)
      (le_of_eq (hcyc_sep
        (isCyclicVector_adjoin_compressOp_cyclicSubspace (A₁.tensor (⊥ : VonNeumannAlgebra K)) Φ₁)
        (isSeparatingVector_adjoin_compressOp_cyclicSubspace
          (isSeparatingVector_tmul_add_smul_tensor_bot hsep₁ ξ₁ α))
        (isCyclicVector_adjoin_compressOp_cyclicSubspace (A₂.tensor (⊥ : VonNeumannAlgebra K)) Φ₂)
        (isSeparatingVector_adjoin_compressOp_cyclicSubspace
          (isSeparatingVector_tmul_add_smul_tensor_bot hsep₂ ξ₂ γ))))
  have hI_adj : ⟪HilbertTensor.tmul ℂ Φ₁ Φ₂,
      shuffleLift (K := K) D (HilbertTensor.tmul ℂ Φ₁ Φ₂)⟫_ℂ =
      ⟪tensorFourShuffle E₁ K E₂ K (HilbertTensor.tmul ℂ Φ₁ Φ₂),
        (HilbertTensor.mapL D (1 : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K))
          (tensorFourShuffle E₁ K E₂ K (HilbertTensor.tmul ℂ Φ₁ Φ₂))⟫_ℂ := by
    let V := tensorFourShuffle E₁ K E₂ K
    change ⟪HilbertTensor.tmul ℂ Φ₁ Φ₂, V.symm (HilbertTensor.mapL D 1 (V _))⟫_ℂ = _
    rw [← V.inner_map_map (HilbertTensor.tmul ℂ Φ₁ Φ₂) (V.symm _), V.apply_symm_apply]
  rw [shuffleLift_mul, shuffleLift_mul, shuffleLift_sub] at hdiag
  rw [hI_adj, shuffle_tmul_add_smul Ω₁ ξ₁ Ω₂ ξ₂ e₀ e₁ α γ,
    inner_four_ortho_expand he₀ he₁ he₀₁ he₁₀] at hdiag
  exact hdiag

/-- **Tomita's commutation theorem (separating-vector case):** if `M₁` and `M₂` each admit a
separating vector, then `(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant`. -/
theorem commutant_tensor_of_isSeparatingVector {M₁ : VonNeumannAlgebra H₁}
    {M₂ : VonNeumannAlgebra H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    (hsep₁ : M₁.IsSeparatingVector Ω₁) (hsep₂ : M₂.IsSeparatingVector Ω₂) :
    (M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant := by
  refine le_antisymm ?_ (commutant_tensor_le M₁ M₂)
  intro T hT
  rw [← (M₁.commutant.tensor M₂.commutant).commutant_commutant, mem_commutant_iff]
  intro S hS
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_tmul_diag_eq_zero fun ξ₁ ξ₂ ↦ ?_
  have hpoly (α γ : ℂ) := separating_polarization_poly hsep₁ hsep₂ ξ₁ ξ₂ hT hS
    (fun hc₁ hs₁ hc₂ hs₂ ↦
      commutant_tensor_of_isCyclicVector_of_isSeparatingVector hc₁ hs₁ hc₂ hs₂) α γ
  have h00 := hpoly 0 0; have h01 := hpoly 0 1; have h10 := hpoly 1 0; have h11 := hpoly 1 1
  simp only [star_zero, mul_zero, zero_mul, add_zero, star_one, mul_one, one_mul]
    at h00 h01 h10 h11
  have hD : ⟪HilbertTensor.tmul ℂ ξ₁ ξ₂, (T * S - S * T) (HilbertTensor.tmul ℂ ξ₁ ξ₂)⟫_ℂ = 0 := by
    linear_combination h11 - h01 - h10 + h00
  rw [show S * T - T * S = -(T * S - S * T) from (neg_sub _ _).symm, neg_apply, inner_neg_right,
    hD, neg_zero]

/-- **Tomita's commutation theorem (cyclic-vector case):** if `M₁` and `M₂` each admit a cyclic
vector, then `(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant`. -/
theorem commutant_tensor_of_isCyclicVector {M₁ : VonNeumannAlgebra H₁}
    {M₂ : VonNeumannAlgebra H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    (hcyc₁ : M₁.IsCyclicVector Ω₁) (hcyc₂ : M₂.IsCyclicVector Ω₂) :
    (M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant := by
  have h := commutant_tensor_of_isSeparatingVector
    (isCyclicVector_iff_isSeparatingVector_commutant.mp hcyc₁)
    (isCyclicVector_iff_isSeparatingVector_commutant.mp hcyc₂)
  rw [M₁.commutant_commutant, M₂.commutant_commutant] at h
  have h' := congrArg VonNeumannAlgebra.commutant h
  rw [VonNeumannAlgebra.commutant_commutant] at h'
  exact h'.symm

/-- **Tomita's commutation theorem:** for arbitrary concrete von Neumann algebras `M₁` on `H₁` and
`M₂` on `H₂`, the commutant of the spatial tensor product equals the spatial tensor product of the
commutants:
`(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant`. -/
theorem commutant_tensor (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    (M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant := by
  refine le_antisymm ?_ (commutant_tensor_le M₁ M₂)
  intro T hT
  rw [← (M₁.commutant.tensor M₂.commutant).commutant_commutant, mem_commutant_iff]
  intro S hS
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_tmul_diag_eq_zero fun ξ₁ ξ₂ ↦ ?_
  have hD := inner_tmul_commutator_eq_zero_of_corner_commutant (A₁ := M₁) (A₂ := M₂) ξ₁ ξ₂ hT hS
    (le_of_eq (commutant_tensor_of_isCyclicVector
      (isCyclicVector_adjoin_compressOp_cyclicSubspace M₁ ξ₁)
      (isCyclicVector_adjoin_compressOp_cyclicSubspace M₂ ξ₂)))
  rw [show S * T - T * S = -(T * S - S * T) from (neg_sub _ _).symm, neg_apply, inner_neg_right,
    hD, neg_zero]

/-- Symmetric form of Tomita's commutation theorem:
`M₁.commutant.tensor M₂.commutant = (M₁.tensor M₂).commutant`. -/
theorem tensor_commutant (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    M₁.commutant.tensor M₂.commutant = (M₁.tensor M₂).commutant :=
  (commutant_tensor M₁ M₂).symm

end GeneralCommutation

section Corollaries

variable {H₁ : Type u₁} {H₂ : Type u₂}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Generating-set form of Tomita's commutation theorem: for unital `star`-closed sets
`s₁ ⊆ B(H₁)` and `s₂ ⊆ B(H₂)`, the commutant of the von Neumann algebra generated by
`{HilbertTensor.mapL a b | a ∈ s₁, b ∈ s₂}` equals
`(VonNeumannAlgebra.adjoin s₁).commutant.tensor (VonNeumannAlgebra.adjoin s₂).commutant`. -/
theorem adjoin_commutant_tensor {s₁ : Set (H₁ →L[ℂ] H₁)} {s₂ : Set (H₂ →L[ℂ] H₂)}
    (hs₁ : (1 : H₁ →L[ℂ] H₁) ∈ s₁) (hs₂ : (1 : H₂ →L[ℂ] H₂) ∈ s₂)
    (hstar₁ : star s₁ ⊆ s₁) (hstar₂ : star s₂ ⊆ s₂) :
    (VonNeumannAlgebra.adjoin {T | ∃ a ∈ s₁, ∃ b ∈ s₂, HilbertTensor.mapL a b = T}).commutant =
      (VonNeumannAlgebra.adjoin s₁).commutant.tensor (VonNeumannAlgebra.adjoin s₂).commutant := by
  rw [commutant_adjoin_mapL_eq hs₁ hs₂ hstar₁ hstar₂, commutant_tensor]

/-- Spatial tensor products of concrete von Neumann algebras distribute over intersections:
`(M₁ ⊓ N₁).tensor (M₂ ⊓ N₂) = M₁.tensor M₂ ⊓ N₁.tensor N₂`. -/
theorem inf_tensor_inf (M₁ N₁ : VonNeumannAlgebra H₁) (M₂ N₂ : VonNeumannAlgebra H₂) :
    (M₁ ⊓ N₁).tensor (M₂ ⊓ N₂) = M₁.tensor M₂ ⊓ N₁.tensor N₂ := by
  have hfactor (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂) :
      A₁.tensor A₂ = A₁.tensor ⊤ ⊓ (⊤ : VonNeumannAlgebra H₁).tensor A₂ := by
    refine le_antisymm (le_inf (tensor_mono le_rfl le_top) (tensor_mono le_top le_rfl)) ?_
    rw [← (A₁.tensor A₂).commutant_commutant, commutant_tensor]
    intro T hT; rw [mem_commutant_tensor_iff_factors]; rw [mem_inf] at hT
    refine ⟨fun a₁ ha₁ ↦ ?_, fun a₂ ha₂ ↦ ?_⟩
    · have h1 : HilbertTensor.mapL a₁ (1 : H₂ →L[ℂ] H₂) ∈
          (A₁.tensor (⊤ : VonNeumannAlgebra H₂)).commutant := by
        rw [commutant_tensor_top]; exact mapL_mem_tensor ha₁ (one_mem _)
      exact mem_commutant_iff.mp h1 T hT.1
    · have h2 : HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) a₂ ∈
          ((⊤ : VonNeumannAlgebra H₁).tensor A₂).commutant := by
        rw [commutant_top_tensor]; exact mapL_mem_tensor (one_mem _) ha₂
      exact mem_commutant_iff.mp h2 T hT.2
  have hleft : (M₁ ⊓ N₁).tensor (⊤ : VonNeumannAlgebra H₂) = M₁.tensor ⊤ ⊓ N₁.tensor ⊤ := by
    apply VonNeumannAlgebra.commutant_involutive.injective
    rw [commutant_tensor_top, commutant_inf, commutant_inf, commutant_tensor_top,
      commutant_tensor_top, VonNeumannAlgebra.sup_eq_adjoin]
    have hstar₁ : star ((M₁.commutant : Set (H₁ →L[ℂ] H₁)) ∪ N₁.commutant) ⊆
        (M₁.commutant : Set (H₁ →L[ℂ] H₁)) ∪ N₁.commutant := by
      rintro x (hx | hx)
      · exact Or.inl (star_star x ▸ star_mem hx)
      · exact Or.inr (star_star x ▸ star_mem hx)
    have h1 := adjoin_mapL_eq_tensor_adjoin
      (s₁ := (M₁.commutant : Set (H₁ →L[ℂ] H₁)) ∪ N₁.commutant)
      (s₂ := ((⊥ : VonNeumannAlgebra H₂) : Set (H₂ →L[ℂ] H₂)))
      (Or.inl (one_mem _)) (one_mem _) hstar₁
      (StarMemClass.star_coe_eq (⊥ : VonNeumannAlgebra H₂)).subset
    rw [VonNeumannAlgebra.adjoin_eq] at h1
    have hunion : {T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ |
        ∃ a ∈ (M₁.commutant : Set (H₁ →L[ℂ] H₁)) ∪ N₁.commutant,
          ∃ b ∈ ((⊥ : VonNeumannAlgebra H₂) : Set (H₂ →L[ℂ] H₂)), HilbertTensor.mapL a b = T} =
        {T | ∃ a ∈ M₁.commutant, ∃ b ∈ (⊥ : VonNeumannAlgebra H₂), HilbertTensor.mapL a b = T} ∪
        {T | ∃ a ∈ N₁.commutant, ∃ b ∈ (⊥ : VonNeumannAlgebra H₂), HilbertTensor.mapL a b = T} := by
      ext T; constructor
      · rintro ⟨a, ha | ha, b, hb, rfl⟩
        · exact Or.inl ⟨a, ha, b, hb, rfl⟩
        · exact Or.inr ⟨a, ha, b, hb, rfl⟩
      · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
        · exact ⟨a, Or.inl ha, b, hb, rfl⟩
        · exact ⟨a, Or.inr ha, b, hb, rfl⟩
    rw [← h1, hunion, VonNeumannAlgebra.adjoin_union, ← tensor_def, ← tensor_def]
  have hright : (⊤ : VonNeumannAlgebra H₁).tensor (M₂ ⊓ N₂) =
      (⊤ : VonNeumannAlgebra H₁).tensor M₂ ⊓ (⊤ : VonNeumannAlgebra H₁).tensor N₂ := by
    apply VonNeumannAlgebra.commutant_involutive.injective
    rw [commutant_top_tensor, commutant_inf, commutant_inf, commutant_top_tensor,
      commutant_top_tensor, VonNeumannAlgebra.sup_eq_adjoin]
    have hstar₂ : star ((M₂.commutant : Set (H₂ →L[ℂ] H₂)) ∪ N₂.commutant) ⊆
        (M₂.commutant : Set (H₂ →L[ℂ] H₂)) ∪ N₂.commutant := by
      rintro x (hx | hx)
      · exact Or.inl (star_star x ▸ star_mem hx)
      · exact Or.inr (star_star x ▸ star_mem hx)
    have h2 := adjoin_mapL_eq_tensor_adjoin
      (s₁ := ((⊥ : VonNeumannAlgebra H₁) : Set (H₁ →L[ℂ] H₁)))
      (s₂ := (M₂.commutant : Set (H₂ →L[ℂ] H₂)) ∪ N₂.commutant)
      (one_mem _) (Or.inl (one_mem _))
      (StarMemClass.star_coe_eq (⊥ : VonNeumannAlgebra H₁)).subset hstar₂
    rw [VonNeumannAlgebra.adjoin_eq] at h2
    have hunion : {T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ |
        ∃ a ∈ ((⊥ : VonNeumannAlgebra H₁) : Set (H₁ →L[ℂ] H₁)),
          ∃ b ∈ (M₂.commutant : Set (H₂ →L[ℂ] H₂)) ∪ N₂.commutant,
            HilbertTensor.mapL a b = T} =
        {T | ∃ a ∈ (⊥ : VonNeumannAlgebra H₁), ∃ b ∈ M₂.commutant, HilbertTensor.mapL a b = T} ∪
        {T | ∃ a ∈ (⊥ : VonNeumannAlgebra H₁), ∃ b ∈ N₂.commutant, HilbertTensor.mapL a b = T} := by
      ext T; constructor
      · rintro ⟨a, ha, b, hb | hb, rfl⟩
        · exact Or.inl ⟨a, ha, b, hb, rfl⟩
        · exact Or.inr ⟨a, ha, b, hb, rfl⟩
      · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
        · exact ⟨a, ha, b, Or.inl hb, rfl⟩
        · exact ⟨a, ha, b, Or.inr hb, rfl⟩
    rw [← h2, hunion, VonNeumannAlgebra.adjoin_union, ← tensor_def, ← tensor_def]
  rw [hfactor (M₁ ⊓ N₁) (M₂ ⊓ N₂), hleft, hright, hfactor M₁ M₂, hfactor N₁ N₂]; ac_rfl

/-- The center of a spatial tensor product equals the spatial tensor product of the centers:
`M₁.center.tensor M₂.center = (M₁.tensor M₂).center`. -/
theorem center_tensor (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    M₁.center.tensor M₂.center = (M₁.tensor M₂).center := by
  rw [center_def, center_def, center_def, inf_tensor_inf, commutant_tensor]

/-- The spatial tensor product of two factors is a factor. -/
theorem IsFactor.tensor {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsFactor) (h₂ : M₂.IsFactor) : (M₁.tensor M₂).IsFactor := by
  rw [isFactor_iff] at h₁ h₂ ⊢; rw [← center_tensor, h₁, h₂, bot_tensor_bot]

/-- When `H₁` and `H₂` are nontrivial, `M₁.tensor M₂` is a factor if and only if both `M₁` and
`M₂` are factors. -/
theorem isFactor_tensor_iff [Nontrivial H₁] [Nontrivial H₂]
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    (M₁.tensor M₂).IsFactor ↔ M₁.IsFactor ∧ M₂.IsFactor := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.tensor h₂⟩
  rw [isFactor_iff, ← center_tensor] at h; rw [isFactor_iff, isFactor_iff]
  refine ⟨le_antisymm (fun a ha ↦ ?_) bot_le, le_antisymm (fun b hb ↦ ?_) bot_le⟩
  · have hmem : HilbertTensor.mapL a 1 ∈ (⊥ : VonNeumannAlgebra (HilbertTensor ℂ H₁ H₂)) := by
      rw [← h]; exact mapL_mem_tensor ha (one_mem _)
    rwa [← bot_tensor_bot, mapL_one_right_mem_tensor_iff] at hmem
  · have hmem : HilbertTensor.mapL 1 b ∈ (⊥ : VonNeumannAlgebra (HilbertTensor ℂ H₁ H₂)) := by
      rw [← h]; exact mapL_mem_tensor (one_mem _) hb
    rwa [← bot_tensor_bot, mapL_one_left_mem_tensor_iff] at hmem

end Corollaries

section Witness

/-- Concrete non-abelian factor witness on `EuclideanSpace ℂ (Fin 2)`: for
`M := (⊤ : VonNeumannAlgebra K).tensor (⊥ : VonNeumannAlgebra K)` (`K = ℂ²`), both `M.tensor M`
and `(M.tensor M).commutant = M.commutant.tensor M.commutant` are non-commutative factors. -/
theorem isFactor_and_noncommutative_commutant_tensor_fin_two :
    let K := EuclideanSpace ℂ (Fin 2)
    let M : VonNeumannAlgebra (HilbertTensor ℂ K K) :=
      (⊤ : VonNeumannAlgebra K).tensor (⊥ : VonNeumannAlgebra K)
    (M.tensor M).IsFactor ∧ (M.tensor M).commutant.IsFactor ∧
      (M.tensor M).commutant = M.commutant.tensor M.commutant ∧
      (∃ x ∈ M.tensor M, ∃ y ∈ M.tensor M, x * y ≠ y * x) ∧
      (∃ x' ∈ (M.tensor M).commutant, ∃ y' ∈ (M.tensor M).commutant, x' * y' ≠ y' * x') := by
  intro K M
  have hM_fac : M.IsFactor := isFactor_top.tensor isFactor_bot
  have hMM_fac : (M.tensor M).IsFactor := hM_fac.tensor hM_fac
  have hMM'_fac : (M.tensor M).commutant.IsFactor := isFactor_commutant_iff.mpr hMM_fac
  let e₀ : K := EuclideanSpace.single 0 1; let e₁ : K := EuclideanSpace.single 1 1
  let d : K →L[ℂ] K := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight e₀
  let w : K →L[ℂ] K :=
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight e₀ +
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight e₁
  have h00 : (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) e₀ = 1 := by
    dsimp only [e₀]; rw [EuclideanSpace.coe_proj]; simp
  have h01 : (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) e₁ = 0 := by
    dsimp only [e₁]; rw [EuclideanSpace.coe_proj]; simp
  have h10 : (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)) e₀ = 0 := by
    dsimp only [e₀]; rw [EuclideanSpace.coe_proj]; simp
  have hw0 : w e₀ = e₁ := by
    dsimp only [w]
    rw [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      h10, h00, zero_smul, one_smul, zero_add]
  have hd0 : d e₀ = e₀ := by
    dsimp only [d]; rw [ContinuousLinearMap.smulRight_apply, h00, one_smul]
  have hd1 : d e₁ = 0 := by
    dsimp only [d]; rw [ContinuousLinearMap.smulRight_apply, h01, zero_smul]
  have he₀ : ⟪e₀, e₀⟫_ℂ = 1 := inner_single_one_fin2 0 0
  have he₁ : ⟪e₁, e₁⟫_ℂ = 1 := inner_single_one_fin2 1 1
  let I₂ : HilbertTensor ℂ K K →L[ℂ] HilbertTensor ℂ K K := 1
  let z₀ := HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₀ e₀) (HilbertTensor.tmul ℂ e₀ e₀)
  let x := HilbertTensor.mapL (HilbertTensor.mapL d (1 : K →L[ℂ] K)) I₂
  let y := HilbertTensor.mapL (HilbertTensor.mapL w (1 : K →L[ℂ] K)) I₂
  have hxy : x * y ≠ y * x := by
    intro hEq
    have h1 := congrArg (fun T ↦ ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₁ e₀)
      (HilbertTensor.tmul ℂ e₀ e₀), T z₀⟫_ℂ) hEq
    change ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₁ e₀) (HilbertTensor.tmul ℂ e₀ e₀),
      x (y z₀)⟫_ℂ = ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₁ e₀)
      (HilbertTensor.tmul ℂ e₀ e₀), y (x z₀)⟫_ℂ at h1
    dsimp only [x, y, z₀, I₂] at h1
    simp only [HilbertTensor.mapL_tmul, one_apply_eq_self, hw0, hd0, hd1,
      HilbertTensor.zero_tmul, inner_zero_right, HilbertTensor.inner_tmul, he₀, he₁, mul_one]
      at h1
    exact zero_ne_one h1
  let x' := HilbertTensor.mapL (HilbertTensor.mapL (1 : K →L[ℂ] K) d) I₂
  let y' := HilbertTensor.mapL (HilbertTensor.mapL (1 : K →L[ℂ] K) w) I₂
  have hx' : x' ∈ (M.tensor M).commutant := by
    rw [commutant_tensor, commutant_tensor_bot, commutant_top]
    exact mapL_mem_tensor (mapL_mem_tensor (one_mem _) mem_top) (one_mem _)
  have hy' : y' ∈ (M.tensor M).commutant := by
    rw [commutant_tensor, commutant_tensor_bot, commutant_top]
    exact mapL_mem_tensor (mapL_mem_tensor (one_mem _) mem_top) (one_mem _)
  have hx'y' : x' * y' ≠ y' * x' := by
    intro hEq
    have h1 := congrArg (fun T ↦ ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₀ e₁)
      (HilbertTensor.tmul ℂ e₀ e₀), T z₀⟫_ℂ) hEq
    change ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₀ e₁) (HilbertTensor.tmul ℂ e₀ e₀),
      x' (y' z₀)⟫_ℂ = ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ e₀ e₁)
      (HilbertTensor.tmul ℂ e₀ e₀), y' (x' z₀)⟫_ℂ at h1
    dsimp only [x', y', z₀, I₂] at h1
    simp only [HilbertTensor.mapL_tmul, one_apply_eq_self, hw0, hd0, hd1,
      HilbertTensor.tmul_zero, HilbertTensor.zero_tmul, inner_zero_right,
      HilbertTensor.inner_tmul, he₀, he₁, mul_one] at h1
    exact zero_ne_one h1
  exact ⟨hMM_fac, hMM'_fac, commutant_tensor M M,
    ⟨x, mapL_mem_tensor (mapL_mem_tensor mem_top (one_mem _)) (one_mem _),
     y, mapL_mem_tensor (mapL_mem_tensor mem_top (one_mem _)) (one_mem _), hxy⟩,
    ⟨x', hx', y', hy', hx'y'⟩⟩

end Witness

end VonNeumannAlgebra
