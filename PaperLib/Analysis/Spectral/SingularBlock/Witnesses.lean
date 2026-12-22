module

public import PaperLib.Analysis.Spectral.SingularBlock.ProjectionGap

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Permutation Transfer and Concrete Benchmarks for Singular Block Families

This module provides:

1. **General permutation transfer (`Matrix.unboundedRieszSubspace`):** for any bijection
   `e : (Fin m ⊕ Fin n) ≃ ι` reordering the $m$ cut cells and $n$ regular cells in an arbitrary
   index type `ι`, the unbounded Riesz subspace `Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))`
   has eventual dimension `m` and satisfies the $O(\alpha^p)$ subspace gap and orthogonal
   projection convergence estimates to `Matrix.cutCellSubspacePerm m n e`.
2. **Concrete diagonalizable benchmark (`Matrix.SingularBlockFamily.diagWitnessFin12`):** an
   explicit $(1 + 2) \times (1 + 2)$ family with $p = 1$ and $\Gamma = (2)$, verifying
   `IsAsymptoticCutCell`, `Matrix.IsDiagonalizable`, $O(1)$ eigenvalue branch remainder, and
   $O(\alpha)$ projection gap convergence.
3. **Defective Jordan sharpness benchmark (`Matrix.SingularBlockFamily.jordanWitnessFin22`):** an
   explicit $(2 + 2) \times (2 + 2)$ family with $p = 1$ and non-diagonalizable Jordan block
   $\Gamma = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$, verifying `IsAsymptoticCutCell`,
   unbounded eigenvalue convergence, $O(\alpha)$ projection gap convergence, and showing that
   $O(\alpha^{-1/2})$ Puiseux branch splitting prevents any $O(1)$ eigenvalue remainder without
   diagonalizability of $\Gamma$.

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.L2Operator InnerProductSpace Real

namespace Submodule

section ProjectionGapMap

private lemma projectionGap_congr {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {U U' V V' : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] [V'.HasOrthogonalProjection]
    (hU : U = U') (hV : V = V') :
    U.projectionGap V = U'.projectionGap V' := by
  subst hU hV
  congr 2

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma projectionGap_map_linearIsometryEquiv_le (Φ : F ≃ₗᵢ[𝕜] E) (U V : Submodule 𝕜 F)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [(U.map Φ.toLinearIsometry.toLinearMap).HasOrthogonalProjection]
    [(V.map Φ.toLinearIsometry.toLinearMap).HasOrthogonalProjection] :
    (U.map Φ.toLinearIsometry.toLinearMap).projectionGap
        (V.map Φ.toLinearIsometry.toLinearMap) ≤ U.projectionGap V := by
  let L : F →L[𝕜] E := Φ.toLinearIsometry.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp [L, Φ.norm_map]
  have hL_adj : ‖ContinuousLinearMap.adjoint L‖ ≤ 1 := by
    rw [show ContinuousLinearMap.adjoint L = Φ.symm.toLinearIsometry.toContinuousLinearMap from
      Φ.adjoint_eq_symm]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Φ.symm.norm_map]
  rw [projectionGap_def, projectionGap_def,
    starProjection_map_linearIsometry Φ.toLinearIsometry U,
    starProjection_map_linearIsometry Φ.toLinearIsometry V]
  have hdiff : L ∘L U.starProjection ∘L ContinuousLinearMap.adjoint L -
        L ∘L V.starProjection ∘L ContinuousLinearMap.adjoint L =
      L ∘L (U.starProjection - V.starProjection) ∘L ContinuousLinearMap.adjoint L := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hdiff]
  calc ‖L ∘L (U.starProjection - V.starProjection) ∘L ContinuousLinearMap.adjoint L‖
      ≤ ‖L‖ * ‖(U.starProjection - V.starProjection) ∘L ContinuousLinearMap.adjoint L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * (‖U.starProjection - V.starProjection‖ * ‖ContinuousLinearMap.adjoint L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖U.starProjection - V.starProjection‖ * 1) :=
        mul_le_mul hL (mul_le_mul_of_nonneg_left hL_adj (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖U.starProjection - V.starProjection‖ := by ring

/-- Orthogonal projection gap is invariant under linear isometric equivalences. -/
theorem projectionGap_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[𝕜] E) (U V : Submodule 𝕜 F)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [(U.map Φ.toLinearIsometry.toLinearMap).HasOrthogonalProjection]
    [(V.map Φ.toLinearIsometry.toLinearMap).HasOrthogonalProjection] :
    (U.map Φ.toLinearIsometry.toLinearMap).projectionGap
        (V.map Φ.toLinearIsometry.toLinearMap) = U.projectionGap V := by
  have hU_back : (U.map Φ.toLinearIsometry.toLinearMap).map
      Φ.symm.toLinearIsometry.toLinearMap = U := by
    ext x
    simp only [Submodule.mem_map, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨fun ⟨y, ⟨u, hu, hy⟩, hx⟩ ↦ hx ▸ hy ▸ (by simpa using hu),
      fun hx ↦ ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩⟩
  have hV_back : (V.map Φ.toLinearIsometry.toLinearMap).map
      Φ.symm.toLinearIsometry.toLinearMap = V := by
    ext x
    simp only [Submodule.mem_map, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨fun ⟨y, ⟨v, hv, hy⟩, hx⟩ ↦ hx ▸ hy ▸ (by simpa using hv),
      fun hx ↦ ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩⟩
  have : ((U.map Φ.toLinearIsometry.toLinearMap).map
      Φ.symm.toLinearIsometry.toLinearMap).HasOrthogonalProjection :=
    hU_back.symm ▸ inferInstance
  have : ((V.map Φ.toLinearIsometry.toLinearMap).map
      Φ.symm.toLinearIsometry.toLinearMap).HasOrthogonalProjection :=
    hV_back.symm ▸ inferInstance
  have hle1 := projectionGap_map_linearIsometryEquiv_le Φ U V
  have hle2 := projectionGap_map_linearIsometryEquiv_le Φ.symm
    (U.map Φ.toLinearIsometry.toLinearMap) (V.map Φ.toLinearIsometry.toLinearMap)
  rw [projectionGap_congr hU_back hV_back] at hle2
  exact le_antisymm hle1 hle2

end ProjectionGapMap

end Submodule

namespace Matrix

section UnboundedRieszSubspace

/-- The invariant subspace complementary to the disk `‖z‖ < R` for a complex square matrix `A`,
defined as the range of `1 - P_R` where `P_R` is the circle Riesz projection on `C(0, R)`. -/
def unboundedRieszSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (R : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range
    (1 - ContinuousLinearMap.circleRieszProjection
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) 0 R).toLinearMap

/-- Definitional expansion of `Matrix.unboundedRieszSubspace`. -/
@[simp]
theorem unboundedRieszSubspace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (R : ℝ) :
    Matrix.unboundedRieszSubspace A R =
      LinearMap.range
        (1 - ContinuousLinearMap.circleRieszProjection
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) 0 R).toLinearMap :=
  rfl

private lemma circleRieszProjection_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (Φ : F ≃ₗᵢ[ℂ] E) (T : F →L[ℂ] F) (c : ℂ) (R : ℝ) :
    ContinuousLinearMap.circleRieszProjection
        (Φ.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          Φ.symm.toLinearIsometry.toContinuousLinearMap) c R =
      Φ.toLinearIsometry.toContinuousLinearMap ∘L
        ContinuousLinearMap.circleRieszProjection T c R ∘L
        Φ.symm.toLinearIsometry.toContinuousLinearMap := by
  let U : F →L[ℂ] E := Φ.toLinearIsometry.toContinuousLinearMap
  let Uinv : E →L[ℂ] F := Φ.symm.toLinearIsometry.toContinuousLinearMap
  have hres_conj : ∀ z : ℂ, _root_.resolvent (U ∘L T ∘L Uinv) z =
      U ∘L _root_.resolvent T z ∘L Uinv := fun z ↦ by
    let B : F →L[ℂ] F := algebraMap ℂ (F →L[ℂ] F) z - T
    have hB_eq : algebraMap ℂ (E →L[ℂ] E) z - U ∘L T ∘L Uinv = U ∘L B ∘L Uinv := by
      ext x
      simp [B, U, Uinv]
    rw [_root_.resolvent, _root_.resolvent, hB_eq]
    by_cases hu : IsUnit B
    · let invB : F →L[ℂ] F := ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : F →L[ℂ] F)
      have hB_mul : B * invB = 1 := hu.unit.mul_inv
      have hB_inv_mul : invB * B = 1 := hu.unit.inv_mul
      have h1 : (U ∘L B ∘L Uinv) * (U ∘L invB ∘L Uinv) = 1 := by
        ext x
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
        have hUinvU_y : Uinv (U (invB (Uinv x))) = invB (Uinv x) := by simp [U, Uinv]
        change U (B (Uinv (U (invB (Uinv x))))) = x
        rw [hUinvU_y]
        have hBx : B (invB (Uinv x)) = Uinv x := DFunLike.congr_fun hB_mul (Uinv x)
        rw [hBx]
        simp [U, Uinv]
      have h2 : (U ∘L invB ∘L Uinv) * (U ∘L B ∘L Uinv) = 1 := by
        ext x
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
        have hUinvU_y : Uinv (U (B (Uinv x))) = B (Uinv x) := by simp [U, Uinv]
        change U (invB (Uinv (U (B (Uinv x))))) = x
        rw [hUinvU_y]
        have hBx : invB (B (Uinv x)) = Uinv x := DFunLike.congr_fun hB_inv_mul (Uinv x)
        rw [hBx]
        simp [U, Uinv]
      let uE : (E →L[ℂ] E)ˣ := ⟨U ∘L B ∘L Uinv, U ∘L invB ∘L Uinv, h1, h2⟩
      have hres1 : Ring.inverse (U ∘L B ∘L Uinv) = (uE⁻¹ : (E →L[ℂ] E)ˣ) := by
        change Ring.inverse (uE : E →L[ℂ] E) = (uE⁻¹ : (E →L[ℂ] E)ˣ)
        exact Ring.inverse_unit uE
      have hres2 : Ring.inverse B = invB := by
        change Ring.inverse (hu.unit : F →L[ℂ] F) = (hu.unit⁻¹ : (F →L[ℂ] F)ˣ)
        exact Ring.inverse_unit hu.unit
      rw [hres1, hres2]
      rfl
    · have hu' : ¬ IsUnit (U ∘L B ∘L Uinv) := by
        intro h
        let invE : E →L[ℂ] E := ((h.unit⁻¹ : (_ →L[ℂ] _)ˣ) : E →L[ℂ] E)
        have hE_mul : (U ∘L B ∘L Uinv) * invE = 1 := h.unit.mul_inv
        have hE_inv_mul : invE * (U ∘L B ∘L Uinv) = 1 := h.unit.inv_mul
        have h1 : B * (Uinv ∘L invE ∘L U) = 1 := by
          ext y
          apply Φ.injective
          change U (B (Uinv (invE (U y)))) = U y
          have hE1 : (U ∘L B ∘L Uinv) (invE (U y)) = U y := DFunLike.congr_fun hE_mul (U y)
          exact hE1
        have h2 : (Uinv ∘L invE ∘L U) * B = 1 := by
          ext y
          change Uinv (invE (U (B y))) = y
          have hE2 : invE ((U ∘L B ∘L Uinv) (U y)) = U y := DFunLike.congr_fun hE_inv_mul (U y)
          have hUinvU_y : Uinv (U y) = y := by simp [U, Uinv]
          change invE (U (B (Uinv (U y)))) = U y at hE2
          rw [hUinvU_y] at hE2
          have hE2' := congrArg Uinv hE2
          rw [hE2', hUinvU_y]
        exact hu ⟨⟨B, Uinv ∘L invE ∘L U, h1, h2⟩, rfl⟩
      rw [Ring.inverse_non_unit _ hu', Ring.inverse_non_unit _ hu]
      ext x; simp
  have hU1 : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [U]
  have hU2 : ‖Uinv‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Uinv]
  let Ψₗ : (F →L[ℂ] F) →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun A ↦ U ∘L A ∘L Uinv
      map_add' := fun A₁ A₂ ↦ by ext x; simp
      map_smul' := fun a A ↦ by ext x; simp }
  let Ψ : (F →L[ℂ] F) →L[ℂ] (E →L[ℂ] E) :=
    Ψₗ.mkContinuous 1 fun A ↦ by
      calc ‖U ∘L A ∘L Uinv‖
          ≤ ‖U‖ * ‖A ∘L Uinv‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖U‖ * (‖A‖ * ‖Uinv‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ 1 * (‖A‖ * 1) :=
            mul_le_mul hU1 (mul_le_mul_of_nonneg_left hU2 (norm_nonneg A)) (by positivity)
              zero_le_one
        _ = 1 * ‖A‖ := by ring
  let Ψinvₗ : (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F) :=
    { toFun := fun B ↦ Uinv ∘L B ∘L U
      map_add' := fun B₁ B₂ ↦ by ext y; simp
      map_smul' := fun a B ↦ by ext y; simp }
  let Ψinv : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
    Ψinvₗ.mkContinuous 1 fun B ↦ by
      calc ‖Uinv ∘L B ∘L U‖
          ≤ ‖Uinv‖ * ‖B ∘L U‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Uinv‖ * (‖B‖ * ‖U‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ 1 * (‖B‖ * 1) :=
            mul_le_mul hU2 (mul_le_mul_of_nonneg_left hU1 (norm_nonneg B)) (by positivity)
              zero_le_one
        _ = 1 * ‖B‖ := by ring
  have hint_iff : CircleIntegrable (fun z : ℂ ↦ U ∘L _root_.resolvent T z ∘L Uinv) c R ↔
      CircleIntegrable (fun z : ℂ ↦ _root_.resolvent T z) c R := by
    constructor <;> intro hi
    · have h1 : (fun z : ℂ ↦ _root_.resolvent T z) =
          fun z : ℂ ↦ Ψinv (U ∘L _root_.resolvent T z ∘L Uinv) := by
        ext z y; simp [Ψinv, Ψinvₗ, U, Uinv]
      rw [h1]
      exact SingularBlockFamily.circleIntegrable_comp_clm Ψinv hi
    · exact SingularBlockFamily.circleIntegrable_comp_clm Ψ hi
  rw [ContinuousLinearMap.circleRieszProjection_def (U ∘L T ∘L Uinv) c R,
    ContinuousLinearMap.circleRieszProjection_def T c R]
  simp_rw [hres_conj]
  by_cases hi : CircleIntegrable (fun z ↦ _root_.resolvent T z) c R
  · have hcomm : Ψ (∮ z in C(c, R), _root_.resolvent T z) =
        ∮ z in C(c, R), Ψ (_root_.resolvent T z) :=
      SingularBlockFamily.circleIntegral_comp_clm Ψ hi
    change (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), Ψ (_root_.resolvent T z) =
      Ψ ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), _root_.resolvent T z)
    rw [← hcomm]
    exact (Ψ.map_smul _ _).symm
  · have hi' : ¬ CircleIntegrable (fun z ↦ U ∘L _root_.resolvent T z ∘L Uinv) c R := by
      rwa [hint_iff]
    rw [circleIntegral.integral_undef hi', circleIntegral.integral_undef hi, smul_zero, smul_zero]
    ext x; simp

/-- Reindexing a matrix by `e : (Fin m ⊕ Fin n) ≃ ι` maps `Matrix.unboundedRieszSubspace M R`
by `LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e`. -/
theorem unboundedRieszSubspace_reindex {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (e : (Fin m ⊕ Fin n) ≃ ι) (R : ℝ) :
    Matrix.unboundedRieszSubspace (M.reindex e e) R =
      (Matrix.unboundedRieszSubspace M R).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let U : EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ ι :=
    Φ.toLinearIsometry.toContinuousLinearMap
  let Uinv : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap
  let P := ContinuousLinearMap.circleRieszProjection
    (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) 0 R
  have hP_conj : ContinuousLinearMap.circleRieszProjection
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M.reindex e e)) 0 R = U ∘L P ∘L Uinv := by
    rw [toEuclideanCLM_reindex M e]
    exact circleRieszProjection_conj Φ
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M) 0 R
  have hQ_conj : 1 - ContinuousLinearMap.circleRieszProjection
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M.reindex e e)) 0 R = U ∘L (1 - P) ∘L Uinv := by
    rw [hP_conj]
    ext x
    simp [U, Uinv]
  rw [unboundedRieszSubspace_def, unboundedRieszSubspace_def, hQ_conj]
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(1 - P) (Uinv y), ⟨Uinv y, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    refine ⟨U w, ?_⟩
    have hUUinv : Uinv (U w) = w := by simp [U, Uinv]
    change (U ∘L (1 - P) ∘L Uinv) (U w) = U ((1 - P) w)
    simp only [ContinuousLinearMap.comp_apply, hUUinv]

end UnboundedRieszSubspace

namespace SingularBlockFamily

section PermutationTransfer

variable {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p)

/-- **Permutation-invariant unbounded subspace dimension and projection gap convergence.**
If `A : ℝ → Matrix ι ι ℂ` agrees with `S.matrix` after reindexing by `e : (Fin m ⊕ Fin n) ≃ ι`,
where `S.IsAsymptoticCutCell` and `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, then eventually as `α → 0⁺`:
1. `Module.finrank ℂ (Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))) = m`,
2. the subspace gap to `Matrix.cutCellSubspacePerm m n e` is `O(α ^ p)`, and
3. the orthogonal projection norm difference to `Matrix.cutCellSubspacePerm m n e` is `O(α ^ p)`. -/
theorem exists_perm_unboundedRieszSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (Fin m ⊕ Fin n) ≃ ι) (A : ℝ → Matrix ι ι ℂ)
    (hA : ∀ α, (A α).reindex e.symm e.symm = S.matrix α)
    (hS : S.IsAsymptoticCutCell) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (∀ᶠ α in 𝓝[>] 0,
      Module.finrank ℂ (Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))) = m) ∧
    ((fun α : ℝ ↦
      (Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))).projectionGap
        (cutCellSubspacePerm m n e)) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ p)) ∧
    ((fun α : ℝ ↦
      ‖(Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))).starProjection -
        (cutCellSubspacePerm m n e).starProjection‖) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ p)) := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hA_eq : ∀ α, Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p)) =
      (S.unboundedSubspace α r).map Φ.toLinearMap := fun α ↦ by
    have hmat : A α = (S.matrix α).reindex e e := by
      rw [← hA α]
      ext i j
      simp
    rw [hmat, unboundedRieszSubspace_reindex]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [S.finrank_unboundedSubspace_eventually_eq hS hr_pos hr_lt] with α hfin
    rw [hA_eq α]
    have hmap : (S.unboundedSubspace α r).map Φ.toLinearMap =
        (S.unboundedSubspace α r).map Φ.toLinearEquiv.toLinearMap := rfl
    rw [hmap, LinearEquiv.finrank_map_eq Φ.toLinearEquiv, hfin]
  · have hgap_eq : (fun α : ℝ ↦
        (Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))).projectionGap
          (cutCellSubspacePerm m n e)) =
        (fun α : ℝ ↦ (S.unboundedSubspace α r).projectionGap (cutCellSubspace m n)) := by
      ext α
      rw [hA_eq α, cutCellSubspacePerm_def]
      exact Submodule.projectionGap_map_linearIsometryEquiv Φ (S.unboundedSubspace α r)
        (cutCellSubspace m n)
    rw [hgap_eq]
    exact S.projectionGap_unboundedSubspace_isBigO hS hr_pos hr_lt
  · have hgap_eq : (fun α : ℝ ↦
        ‖(Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))).starProjection -
          (cutCellSubspacePerm m n e).starProjection‖) =
        (fun α : ℝ ↦ (S.unboundedSubspace α r).projectionGap (cutCellSubspace m n)) := by
      ext α
      rw [← Submodule.projectionGap_def, hA_eq α, cutCellSubspacePerm_def]
      exact Submodule.projectionGap_map_linearIsometryEquiv Φ (S.unboundedSubspace α r)
        (cutCellSubspace m n)
    rw [hgap_eq]
    exact S.projectionGap_unboundedSubspace_isBigO hS hr_pos hr_lt

end PermutationTransfer

section ConcreteWitnesses

private lemma isBigO_const_nhdsGT_one (c : ℂ) :
    (fun _ : ℝ ↦ c) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero

private lemma isBigO_zero_nhdsGT_rpow (r : ℝ) :
    (fun _ : ℝ ↦ (0 : ℂ)) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ r) :=
  Asymptotics.isBigO_zero _ _

/-- Concrete diagonalizable $(1 + 2) \times (1 + 2)$ singular cut-cell block family with scaling
exponent $p = 1$, leading block $\Gamma = (2)$, remainder $R_\alpha = (1)$,
$B_\alpha = (\alpha^{-1}, 0)$, $C_\alpha = (1, 0)^T$, and $Q_\alpha = \mathrm{diag}(1, -1)$. -/
def diagWitnessFin12 : SingularBlockFamily 1 2 1 where
  Gamma := !![(2 : ℂ)]
  R := fun _ ↦ !![(1 : ℂ)]
  B := fun α ↦ !![((α⁻¹ : ℝ) : ℂ), 0]
  C := fun _ ↦ !![(1 : ℂ); 0]
  Q := fun _ ↦ !![(1 : ℂ), 0; 0, -1]

/-- `diagWitnessFin12` satisfies `IsAsymptoticCutCell`. -/
theorem diagWitnessFin12_isAsymptoticCutCell : diagWitnessFin12.IsAsymptoticCutCell := by
  refine IsAsymptoticCutCell.of_entrywise diagWitnessFin12 zero_lt_one ?_ ?_ ?_ ?_ ?_
  · simp [diagWitnessFin12]
  · intro i j
    fin_cases i; fin_cases j
    have ht : Filter.Tendsto (fun α : ℝ ↦ ((α ^ (1 : ℝ) : ℝ) : ℂ) * (1 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [diagWitnessFin12] using ht
  · intro i j
    fin_cases i
    fin_cases j
    · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp [diagWitnessFin12, Real.rpow_neg_one, abs_of_pos hα]
    · simp only [diagWitnessFin12]
      exact isBigO_zero_nhdsGT_rpow _
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [diagWitnessFin12] <;>
      exact isBigO_const_nhdsGT_one _
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [diagWitnessFin12] <;>
      exact isBigO_const_nhdsGT_one _

/-- The leading block `diagWitnessFin12.Gamma` is diagonalizable. -/
theorem diagWitnessFin12_isDiagonalizable : Matrix.IsDiagonalizable diagWitnessFin12.Gamma := by
  rw [Matrix.isDiagonalizable_iff]
  refine ⟨1, fun _ ↦ 2, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [diagWitnessFin12]

/-- Non-vacuity benchmark: `exists_unboundedEigenvalues_sub_isBigO` and
`projectionGap_unboundedSubspace_isBigO` hold on `diagWitnessFin12`. -/
theorem diagWitnessFin12_spectral_and_gap_witness :
    (∃ (M₀ : ℝ) (μ : ℝ → Fin 1 → ℂ), 0 < M₀ ∧
      (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        (diagWitnessFin12.matrix α).charpoly.roots =
          Multiset.ofList (List.ofFn (μ α)) + ρ_rem ∧ ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      (fun α : ℝ ↦ μ α 0 + ((α ^ (-1 : ℝ) : ℝ) : ℂ) * (2 : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ))) ∧
    ((fun α : ℝ ↦ (diagWitnessFin12.unboundedSubspace α 1).projectionGap
      (cutCellSubspace 1 2)) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ (1 : ℝ))) := by
  have hγ : Multiset.ofList (List.ofFn (fun _ : Fin 1 ↦ (2 : ℂ))) =
      diagWitnessFin12.Gamma.charpoly.roots := by
    have hcp : diagWitnessFin12.Gamma.charpoly = Polynomial.X - Polynomial.C (2 : ℂ) := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [diagWitnessFin12]
    rw [hcp, Polynomial.roots_X_sub_C]
    rfl
  have hR : (fun α : ℝ ↦ ‖diagWitnessFin12.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_of_tendsto (y := ‖(!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ)‖)
      tendsto_const_nhds one_ne_zero
  obtain ⟨M₀, μ, hM₀, hsplit, hO⟩ :=
    diagWitnessFin12.exists_unboundedEigenvalues_sub_isBigO
      diagWitnessFin12_isAsymptoticCutCell diagWitnessFin12_isDiagonalizable hR hγ
  have hr_lt : ∀ γ ∈ diagWitnessFin12.Gamma.charpoly.roots, (1 : ℝ) < ‖γ‖ := by
    intro γ hmem
    rw [← hγ, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨_, rfl⟩ := hmem
    norm_num
  exact ⟨⟨M₀, μ, hM₀, hsplit, hO 0⟩,
    diagWitnessFin12.projectionGap_unboundedSubspace_isBigO
      diagWitnessFin12_isAsymptoticCutCell zero_lt_one hr_lt⟩

/-- Defective $(2 + 2) \times (2 + 2)$ Jordan-block singular family with $p = 1$,
non-diagonalizable $\Gamma = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$, $R_\alpha = 0$,
$B_\alpha = \begin{pmatrix} 0 & 0 \\ -\alpha^{-1} & 0 \end{pmatrix}$,
$C_\alpha = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, and
$Q_\alpha = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def jordanWitnessFin22 : SingularBlockFamily 2 2 1 where
  Gamma := !![(2 : ℂ), 1; 0, 2]
  R := fun _ ↦ 0
  B := fun α ↦ !![(0 : ℂ), 0; -((α⁻¹ : ℝ) : ℂ), 0]
  C := fun _ ↦ !![(1 : ℂ), 0; 0, 0]
  Q := fun _ ↦ !![(1 : ℂ), 0; 0, -1]

/-- `jordanWitnessFin22` satisfies `IsAsymptoticCutCell`. -/
theorem jordanWitnessFin22_isAsymptoticCutCell : jordanWitnessFin22.IsAsymptoticCutCell := by
  refine IsAsymptoticCutCell.of_entrywise jordanWitnessFin22 zero_lt_one ?_ ?_ ?_ ?_ ?_
  · rw [Matrix.det_fin_two]
    norm_num [jordanWitnessFin22]
  · intro i j
    simp [jordanWitnessFin22]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [jordanWitnessFin22]
    · exact isBigO_zero_nhdsGT_rpow _
    · exact isBigO_zero_nhdsGT_rpow _
    · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp [Real.rpow_neg_one, abs_of_pos hα]
    · exact isBigO_zero_nhdsGT_rpow _
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [jordanWitnessFin22] <;>
      exact isBigO_const_nhdsGT_one _
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [jordanWitnessFin22] <;>
      exact isBigO_const_nhdsGT_one _

/-- `jordanWitnessFin22.Gamma` is a defective Jordan block and hence not diagonalizable. -/
theorem jordanWitnessFin22_not_isDiagonalizable :
    ¬ Matrix.IsDiagonalizable jordanWitnessFin22.Gamma := by
  rw [Matrix.isDiagonalizable_iff]
  rintro ⟨u, d, hu⟩
  have hcp : jordanWitnessFin22.Gamma.charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hu, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) * ((u⁻¹ : GL (Fin 2) ℂ) : _) = 1 := Units.mul_inv u
    rw [h1, Matrix.one_mul]
  have hGamma_cp : jordanWitnessFin22.Gamma.charpoly =
      (Polynomial.X - Polynomial.C (2 : ℂ)) ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [jordanWitnessFin22]
    ring
  have hd_eq : ∀ i : Fin 2, d i = 2 := fun i ↦ by
    have hroot : (Matrix.diagonal d).charpoly.IsRoot (d i) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      have hsub : Matrix.scalar (Fin 2) (d i) - Matrix.diagonal d =
          Matrix.diagonal (fun j ↦ d i - d j) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hsub, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (d i))
    rw [← hcp, hGamma_cp, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero] at hroot
    exact hroot
  have hdiag2 : Matrix.diagonal d = Matrix.scalar (Fin 2) (2 : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hd_eq, hij]
  have h2eq : Matrix.scalar (Fin 2) (2 : ℂ) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hGamma_eq2 : jordanWitnessFin22.Gamma = Matrix.scalar (Fin 2) (2 : ℂ) := by
    calc jordanWitnessFin22.Gamma
        = (u : Matrix (Fin 2) (Fin 2) ℂ) * ((u⁻¹ : GL (Fin 2) ℂ) : _) *
            jordanWitnessFin22.Gamma := by simp
      _ = (u : Matrix (Fin 2) (Fin 2) ℂ) * (((u⁻¹ : GL (Fin 2) ℂ) : _) *
            jordanWitnessFin22.Gamma * (u : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((u⁻¹ : GL (Fin 2) ℂ) : _) := by
          simp only [Matrix.mul_assoc]
          have h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) * ((u⁻¹ : GL (Fin 2) ℂ) : _) = 1 :=
            Units.mul_inv u
          rw [h1, Matrix.mul_one]
      _ = (u : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) (2 : ℂ) *
            ((u⁻¹ : GL (Fin 2) ℂ) : _) := by rw [hu, hdiag2]
      _ = Matrix.scalar (Fin 2) (2 : ℂ) := by
          rw [h2eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hGamma_eq2
  norm_num [jordanWitnessFin22] at h01

/-- Non-vacuity and sharpness benchmark for defective Jordan blocks:
1. `jordanWitnessFin22` still satisfies both `exists_unboundedEigenvalues_tendsto` and
   `projectionGap_unboundedSubspace_isBigO` (`O(α)` subspace convergence);
2. however, because `(z + 2 α⁻¹)² (z - 1) = α⁻²`, any unbounded eigenvalue branch `μ α` with
   `α * μ α → -2` fails `μ α + 2 α⁻¹ = O(1)` (splitting at rate `O(α⁻¹/²)`), showing that
   diagonalizability of `S.Gamma` in `exists_unboundedEigenvalues_sub_isBigO` cannot be dropped. -/
theorem jordanWitnessFin22_subspace_and_sharpness :
    ((fun α : ℝ ↦ (jordanWitnessFin22.unboundedSubspace α 1).projectionGap
      (cutCellSubspace 2 2)) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ (1 : ℝ))) ∧
    ∀ μ : ℝ → ℂ,
      (∀ᶠ α in 𝓝[>] 0, μ α ∈ (jordanWitnessFin22.matrix α).charpoly.roots) →
      Filter.Tendsto (fun α : ℝ ↦ ((α ^ (1 : ℝ) : ℝ) : ℂ) * μ α) (𝓝[>] 0) (𝓝 (-2)) →
      ¬ ((fun α : ℝ ↦ μ α + ((α ^ (-1 : ℝ) : ℝ) : ℂ) * (2 : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ))) := by
  have hγ : Multiset.ofList (List.ofFn (fun _ : Fin 2 ↦ (2 : ℂ))) =
      jordanWitnessFin22.Gamma.charpoly.roots := by
    have hcp : jordanWitnessFin22.Gamma.charpoly =
        (Polynomial.X - Polynomial.C (2 : ℂ)) ^ 2 := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [jordanWitnessFin22]
      ring
    rw [hcp, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    rfl
  have hr_lt : ∀ γ ∈ jordanWitnessFin22.Gamma.charpoly.roots, (1 : ℝ) < ‖γ‖ := by
    intro γ hmem
    rw [← hγ, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨_, rfl⟩ := hmem
    norm_num
  refine ⟨jordanWitnessFin22.projectionGap_unboundedSubspace_isBigO
    jordanWitnessFin22_isAsymptoticCutCell zero_lt_one hr_lt, ?_⟩
  intro μ hmem htend hO
  obtain ⟨C, hC⟩ := hO.bound
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hclose : ∀ᶠ α in 𝓝[>] 0, ‖((α ^ (1 : ℝ) : ℝ) : ℂ) * μ α - (-2)‖ < 1 / 2 := by
    simpa only [dist_eq_norm] using htend.eventually (Metric.ball_mem_nhds (-2) (by norm_num))
  have hsmall : ∀ᶠ α in 𝓝[>] 0, α < min (1 / 4) (1 / (C₀ ^ 2 * (C₀ + 3) + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hpos : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α := eventually_nhdsWithin_of_forall fun _ h ↦ h
  obtain ⟨α, hα_pos, hα_mem, hα_C, hα_cl, hα_sm⟩ :=
    (hpos.and (hmem.and (hC.and (hclose.and hsmall)))).exists
  have hα_lt_quarter : α < 1 / 4 := hα_sm.trans_le (min_le_left _ _)
  have hα_lt_C : α < 1 / (C₀ ^ 2 * (C₀ + 3) + 1) := hα_sm.trans_le (min_le_right _ _)
  have hroot : (jordanWitnessFin22.matrix α).charpoly.IsRoot (μ α) :=
    (Polynomial.mem_roots (jordanWitnessFin22.matrix α).charpoly_monic.ne_zero).mp hα_mem
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  have hrow : ∀ x, ((Matrix.scalar (Fin 2 ⊕ Fin 2) (μ α) - jordanWitnessFin22.matrix α) *ᵥ v) x =
      0 :=
    fun x ↦ congrFun hv_eq x
  have h0 : (μ α + 2 * (α⁻¹ : ℂ)) * v (Sum.inl 0) + (α⁻¹ : ℂ) * v (Sum.inl 1) = 0 := by
    have hr := hrow (Sum.inl 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SingularBlockFamily.matrix_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, jordanWitnessFin22, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one,
      Complex.ofReal_inv, Sum.inl.injEq, Fin.reduceEq, ↓reduceIte, reduceCtorEq, zero_sub,
      add_zero] at hr
    linear_combination hr
  have h1 : (μ α + 2 * (α⁻¹ : ℂ)) * v (Sum.inl 1) + (α⁻¹ : ℂ) * v (Sum.inr 0) = 0 := by
    have hr := hrow (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SingularBlockFamily.matrix_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, jordanWitnessFin22, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one,
      Complex.ofReal_inv, Sum.inl.injEq, Fin.reduceEq, ↓reduceIte, reduceCtorEq, zero_sub,
      add_zero] at hr
    linear_combination hr
  have h2 : -v (Sum.inl 0) + (μ α - 1) * v (Sum.inr 0) = 0 := by
    have hr := hrow (Sum.inr 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SingularBlockFamily.matrix_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, jordanWitnessFin22, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Sum.inr.injEq, Fin.reduceEq, ↓reduceIte,
      reduceCtorEq, zero_sub, add_zero] at hr
    linear_combination hr
  have h3 : (μ α + 1) * v (Sum.inr 1) = 0 := by
    have hr := hrow (Sum.inr 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SingularBlockFamily.matrix_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, jordanWitnessFin22, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Sum.inr.injEq, Fin.reduceEq, ↓reduceIte,
      reduceCtorEq, zero_sub, add_zero] at hr
    linear_combination hr
  have hv_inr0 : v (Sum.inr 0) ≠ 0 := by
    intro h0_inr0
    rw [h0_inr0, mul_zero, add_zero, neg_eq_zero] at h2
    rw [h2, mul_zero, zero_add, mul_eq_zero] at h0
    have h1_inl1 : v (Sum.inl 1) = 0 :=
      h0.resolve_left (by simp [hα_pos.ne'])
    have hv_inr1 : v (Sum.inr 1) ≠ 0 := by
      intro h0_inr1
      apply hv_ne
      ext x
      rcases x with i | j
      · fin_cases i
        · exact h2
        · exact h1_inl1
      · fin_cases j
        · exact h0_inr0
        · exact h0_inr1
    have hμ_neg1 : μ α = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_right hv_inr1)
    rw [hμ_neg1, Real.rpow_one] at hα_cl
    have h2' : (α : ℂ) * (-1) - (-2) = ((2 - α : ℝ) : ℂ) := by push_cast; ring
    rw [h2', Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hα_cl
    linarith
  have hcomb : ((α⁻¹ : ℂ) * ((α⁻¹ : ℂ) ^ 2 -
      (μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * (μ α - 1))) * v (Sum.inr 0) = 0 := by
    linear_combination -(α⁻¹ : ℂ) * (μ α + 2 * (α⁻¹ : ℂ)) * h0 + (α⁻¹ : ℂ) ^ 2 * h1 -
      (α⁻¹ : ℂ) * (μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * h2
  have hfactor : (α⁻¹ : ℂ) * ((α⁻¹ : ℂ) ^ 2 - (μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * (μ α - 1)) = 0 :=
    (mul_eq_zero.mp hcomb).resolve_right hv_inr0
  have hdiff : (α⁻¹ : ℂ) ^ 2 - (μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * (μ α - 1) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (by simp [hα_pos.ne'])
  have hpuiseux : (μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * (μ α - 1) = (α⁻¹ : ℂ) ^ 2 :=
    (sub_eq_zero.mp hdiff).symm
  have hnorm_add : ‖μ α + 2 * (α⁻¹ : ℂ)‖ ≤ C₀ := by
    simp only [norm_one, mul_one, Real.rpow_neg_one] at hα_C
    have h1 : μ α + ((α⁻¹ : ℝ) : ℂ) * 2 = μ α + 2 * (α⁻¹ : ℂ) := by push_cast; ring
    rw [← h1]
    exact hα_C.trans (le_max_left _ _)
  have hnorm_sub : ‖μ α - 1‖ ≤ (C₀ + 3) * α⁻¹ := by
    have htri : ‖μ α - 1‖ ≤ ‖μ α + 2 * (α⁻¹ : ℂ)‖ + ‖(2 : ℂ) * (α⁻¹ : ℂ) + 1‖ := by
      have heq : μ α - 1 = (μ α + 2 * (α⁻¹ : ℂ)) - ((2 : ℂ) * (α⁻¹ : ℂ) + 1) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have h2 : ‖(2 : ℂ) * (α⁻¹ : ℂ) + 1‖ = 2 * α⁻¹ + 1 := by
      have heq : (2 : ℂ) * (α⁻¹ : ℂ) + 1 = ((2 * α⁻¹ + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1_le : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr (by linarith)
    calc ‖μ α - 1‖ ≤ C₀ + (2 * α⁻¹ + 1) := by linarith
      _ ≤ C₀ * α⁻¹ + (2 * α⁻¹ + α⁻¹) := by nlinarith
      _ = (C₀ + 3) * α⁻¹ := by ring
  have hnorm_sq : α⁻¹ ^ 2 ≤ C₀ ^ 2 * ((C₀ + 3) * α⁻¹) := by
    have hL : ‖(μ α + 2 * (α⁻¹ : ℂ)) ^ 2 * (μ α - 1)‖ =
        ‖μ α + 2 * (α⁻¹ : ℂ)‖ ^ 2 * ‖μ α - 1‖ := by
      rw [norm_mul, norm_pow]
    have hR : ‖(α⁻¹ : ℂ) ^ 2‖ = α⁻¹ ^ 2 := by
      rw [norm_pow, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    rw [hpuiseux, hR] at hL
    have hle1 : ‖μ α + 2 * (α⁻¹ : ℂ)‖ ^ 2 ≤ C₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_add 2
    calc α⁻¹ ^ 2 = ‖μ α + 2 * (α⁻¹ : ℂ)‖ ^ 2 * ‖μ α - 1‖ := hL
      _ ≤ C₀ ^ 2 * ((C₀ + 3) * α⁻¹) :=
          mul_le_mul hle1 hnorm_sub (norm_nonneg _) (sq_nonneg C₀)
  have hinv_le : α⁻¹ ≤ C₀ ^ 2 * (C₀ + 3) := by
    have hpos : 0 < α⁻¹ := inv_pos.mpr hα_pos
    nlinarith
  have hden_pos : 0 < C₀ ^ 2 * (C₀ + 3) + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hinv_gt : C₀ ^ 2 * (C₀ + 3) + 1 < α⁻¹ :=
    (lt_inv_comm₀ hden_pos hα_pos).mpr (by simpa [one_div] using hα_lt_C)
  linarith

end ConcreteWitnesses

end SingularBlockFamily

end Matrix
