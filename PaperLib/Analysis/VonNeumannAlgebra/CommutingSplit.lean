module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Basic

import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Spatial Tensor Decomposition of Commuting Finite-Dimensional Subalgebras

This module establishes the finite-dimensional Scholz–Werner / Tsirelson spatial decomposition for
mutually commuting unital `⋆`-subalgebras of bounded operators on a finite-dimensional complex
Hilbert space, constructs the canonical unital `⋆`-algebra homomorphism transporting the spatial
tensor product of two finite-dimensional `⋆`-subalgebras along unital `⋆`-representations (with
injectivity and order-embedding properties for injective representations), and proves sharpness of
the adjoint placement via the three-dimensional diagonal counterexample on
`EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- `VonNeumannAlgebra.exists_commuting_starSubalgebra_tensor_embedding`,
  `VonNeumannAlgebra.exists_commuting_vonNeumannAlgebra_tensor_embedding`: any two mutually
  commuting unital `⋆`-subalgebras (or concrete von Neumann algebras) on a finite-dimensional
  complex Hilbert space `H` embed simultaneously via a linear isometry
  `W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG))` and
  injective unital `⋆`-homomorphisms `πF`, `πG` into left and right tensor factors.
- `VonNeumannAlgebra.mem_adjoin_mapL`, `VonNeumannAlgebra.exists_spatialTensor_starAlgHom`,
  `VonNeumannAlgebra.spatialTensorStarAlgHom`, `VonNeumannAlgebra.spatialTensorStarAlgHom_eq_iff`,
  `VonNeumannAlgebra.existsUnique_spatialTensor_starAlgHom`,
  `VonNeumannAlgebra.spatialTensorStarAlgHom_injective`,
  `VonNeumannAlgebra.spatialTensorStarAlgHom_nonneg`,
  `VonNeumannAlgebra.spatialTensorStarAlgHom_nonneg_iff`,
  `VonNeumannAlgebra.comp_adjoin_mapL_eq_of_forall_mapL`: canonical `⋆`-algebra transport from
  `StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}` along representations
  `π₁`, `π₂`, with uniqueness, injectivity, positivity preservation, and operator intertwining.
- `VonNeumannAlgebra.diagThreeStarAlgHom`, `VonNeumannAlgebra.diagThreeStarSubalgebra`,
  `VonNeumannAlgebra.commute_of_mem_diagThreeStarSubalgebra`,
  `VonNeumannAlgebra.finrank_diagThreeStarSubalgebra`,
  `VonNeumannAlgebra.not_exists_reversed_conj_tensor_embedding_fin_three`,
  `VonNeumannAlgebra.exists_commuting_tensor_embedding_diagThreeStarSubalgebra`: the abelian
  three-dimensional diagonal `⋆`-subalgebra, disproof of the reversed-conjugation embedding
  `W ∘L f ∘L W.adjoint = mapL f' 1`, and positive contrast witness.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

/-! ### Section 1: Spatial Tensor Decomposition of Commuting Finite-Dimensional Subalgebras -/

section CommutingSplitHelpers

private lemma finiteDimensional_starSubalgebra_clm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (S : StarSubalgebra ℂ (E →L[ℂ] E)) : FiniteDimensional ℂ S := by
  have : FiniteDimensional ℂ (E →L[ℂ] E) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E))
  exact FiniteDimensional.of_injective S.toSubalgebra.toSubmodule.subtype Subtype.val_injective

private lemma orthonormalBasis_inner_eq_ite {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (i j : ι) :
    ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
  · simp [hij, b.orthonormal.2 hij]

private lemma adjoint_comp_self_of_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : E →ₗᵢ[ℂ] F) :
    W.toContinuousLinearMap.adjoint ∘L W.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, W.inner_map_map, one_apply_eq_self]

private lemma adjoint_apply_of_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : E →ₗᵢ[ℂ] F) (x : E) :
    W.toContinuousLinearMap.adjoint (W x) = x :=
  DFunLike.congr_fun (adjoint_comp_self_of_linearIsometry W) x

private noncomputable def orthoFamilyMatrixStarAlgHom {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StarSubalgebra ℂ (H →L[ℂ] H)} {N : ℕ} (w : Fin N → H)
    (hw_orth : ∀ a b, ⟪w a, w b⟫_ℂ = if a = b then 1 else 0)
    (hw_exp : ∀ (s : S) (b : Fin N), s.val (w b) = ∑ a, ⟪w a, s.val (w b)⟫_ℂ • w a) :
    S →⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun s := Matrix.of fun a b ↦ ⟪w a, s.val (w b)⟫_ℂ
  map_one' := by ext a b; simp [hw_orth, Matrix.one_apply]
  map_mul' s₁ s₂ := by
    ext a c; simp only [Matrix.of_apply, Matrix.mul_apply]
    change ⟪w a, s₁.val (s₂.val (w c))⟫_ℂ = ∑ b, ⟪w a, s₁.val (w b)⟫_ℂ * ⟪w b, s₂.val (w c)⟫_ℂ
    conv_lhs => rw [hw_exp s₂ c]
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  map_zero' := by ext a b; simp
  map_add' s₁ s₂ := by
    ext a b; change ⟪w a, (s₁.val + s₂.val) (w b)⟫_ℂ = ⟪w a, s₁.val (w b)⟫_ℂ + ⟪w a, s₂.val (w b)⟫_ℂ
    rw [add_apply, inner_add_right]
  commutes' c := by
    ext a b
    change ⟪w a, (c • (1 : H →L[ℂ] H)) (w b)⟫_ℂ =
      (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) c) a b
    simp [Algebra.algebraMap_eq_smul_one, inner_smul_right, hw_orth, Matrix.one_apply]
  map_star' s := by
    ext a b; simp only [Matrix.of_apply, Matrix.star_apply, RCLike.star_def]
    rw [show (star s : S).val = s.val.adjoint from ContinuousLinearMap.star_eq_adjoint s.val,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

private noncomputable def blockMatrixRankOneFun {A : Type*}
    [Semiring A] [StarRing A] [Algebra ℂ A] {r : ℕ} {n : Fin r → ℕ}
    (Φ : ∀ k : Fin r, A →⋆ₐ[ℂ] Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {d : ℕ} (e : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (x : A) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  let b_e := (EuclideanSpace.basisFun (Fin d) ℂ).reindex e.symm
  ∑ k, ∑ a, ∑ b, (Φ k x a b) • InnerProductSpace.rankOne ℂ (b_e ⟨k, a⟩) (b_e ⟨k, b⟩)

private noncomputable def blockMatrixRankOneStarAlgHom {A : Type*}
    [Semiring A] [StarRing A] [Algebra ℂ A] {r : ℕ} {n : Fin r → ℕ}
    (Φ : ∀ k : Fin r, A →⋆ₐ[ℂ] Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {d : ℕ} (e : (Σ k : Fin r, Fin (n k)) ≃ Fin d) :
    A →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) := by
  let b_e := (EuclideanSpace.basisFun (Fin d) ℂ).reindex e.symm
  let ε : ∀ k : Fin r, Fin (n k) → EuclideanSpace ℂ (Fin d) := fun k i ↦ b_e ⟨k, i⟩
  have hε_inner : ∀ k i l j, ⟪ε k i, ε l j⟫_ℂ =
      if (⟨k, i⟩ : Σ k, Fin (n k)) = ⟨l, j⟩ then 1 else 0 :=
    fun k i l j ↦ orthonormalBasis_inner_eq_ite b_e ⟨k, i⟩ ⟨l, j⟩
  have hε_id : (∑ k, ∑ i, InnerProductSpace.rankOne ℂ (ε k i) (ε k i)) = 1 := by
    have hsum : (∑ k, ∑ i, InnerProductSpace.rankOne ℂ (ε k i) (ε k i)) =
        ∑ p : Σ k, Fin (n k), InnerProductSpace.rankOne ℂ (b_e p) (b_e p) :=
      (Fintype.sum_sigma' _).symm
    exact hsum.trans b_e.sum_rankOne_eq_id
  refine { toFun := blockMatrixRankOneFun Φ e, map_one' := ?_, map_mul' := fun x y ↦ ?_,
           map_zero' := by simp [blockMatrixRankOneFun], map_add' := fun x y ↦ ?_,
           commutes' := fun c ↦ ?_, map_star' := fun x ↦ ?_ }
  · change (∑ k, ∑ a, ∑ b, (Φ k 1) a b • InnerProductSpace.rankOne ℂ (ε k a) (ε k b)) = 1
    simp_rw [map_one]; rw [← hε_id]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [Matrix.one_apply_ne (Ne.symm hba), zero_smul])
      (fun h ↦ (h (Finset.mem_univ a)).elim), Matrix.one_apply_eq, one_smul]
  · simp only [blockMatrixRankOneFun, map_mul]
    change (∑ k, ∑ a, ∑ b', (Φ k x * Φ k y) a b' • InnerProductSpace.rankOne ℂ (ε k a) (ε k b')) =
      (∑ k, ∑ a, ∑ b, (Φ k x a b) • InnerProductSpace.rankOne ℂ (ε k a) (ε k b)) *
        (∑ l, ∑ c, ∑ b', (Φ l y c b') • InnerProductSpace.rankOne ℂ (ε l c) (ε l b'))
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    have hrhs : (∑ b, ((Φ k x a b) • InnerProductSpace.rankOne ℂ (ε k a) (ε k b)) *
          ∑ l, ∑ c, ∑ b', (Φ l y c b') • InnerProductSpace.rankOne ℂ (ε l c) (ε l b')) =
        ∑ b, ∑ b', (Φ k x a b * Φ k y b b') • InnerProductSpace.rankOne ℂ (ε k a) (ε k b') := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · rw [Finset.mul_sum, Finset.sum_eq_single b]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, ContinuousLinearMap.mul_def,
            InnerProductSpace.rankOne_comp_rankOne, hε_inner k b k b]; simp [smul_smul]
        · intro c _ hcb; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun b' _ ↦ ?_
          have hne : (⟨k, b⟩ : Σ k, Fin (n k)) ≠ ⟨k, c⟩ := fun h ↦ by cases h; exact hcb rfl
          rw [smul_mul_assoc, mul_smul_comm, ContinuousLinearMap.mul_def,
            InnerProductSpace.rankOne_comp_rankOne, hε_inner k b k c]; simp [hne]
        · exact fun h ↦ (h (Finset.mem_univ b)).elim
      · intro l _ hlk; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun b' _ ↦ ?_
        have hne : (⟨k, b⟩ : Σ k, Fin (n k)) ≠ ⟨l, c⟩ := fun h ↦ by cases h; exact hlk rfl
        rw [smul_mul_assoc, mul_smul_comm, ContinuousLinearMap.mul_def,
          InnerProductSpace.rankOne_comp_rankOne, hε_inner k b l c]; simp [hne]
      · exact fun h ↦ (h (Finset.mem_univ k)).elim
    rw [hrhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
  · simp only [blockMatrixRankOneFun, map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  · have hc : ∀ k, Φ k (algebraMap ℂ A c) = c • 1 := fun k ↦
      (AlgHomClass.commutes (Φ k) c).trans (Algebra.algebraMap_eq_smul_one c)
    change (∑ k, ∑ a, ∑ b, (Φ k (algebraMap ℂ A c)) a b •
        InnerProductSpace.rankOne ℂ (ε k a) (ε k b)) =
      algebraMap ℂ (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) c
    simp_rw [hc]; rw [Algebra.algebraMap_eq_smul_one, ← hε_id, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ by rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hba),
        smul_zero, zero_smul])
      (fun h ↦ (h (Finset.mem_univ a)).elim),
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · simp only [blockMatrixRankOneFun, map_star]
    change (∑ k, ∑ a, ∑ b, (star (Φ k x)) a b • InnerProductSpace.rankOne ℂ (ε k a) (ε k b)) =
      star (∑ k, ∑ a, ∑ b, (Φ k x a b) • InnerProductSpace.rankOne ℂ (ε k a) (ε k b))
    simp only [star_sum, star_smul, Matrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

private lemma blockMatrixRankOneStarAlgHom_apply_basis {A : Type*}
    [Semiring A] [StarRing A] [Algebra ℂ A] {r : ℕ} {n : Fin r → ℕ}
    (Φ : ∀ k : Fin r, A →⋆ₐ[ℂ] Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {d : ℕ} (e : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (x : A) (k : Fin r) (i : Fin (n k)) :
    let b_e := (EuclideanSpace.basisFun (Fin d) ℂ).reindex e.symm
    blockMatrixRankOneStarAlgHom Φ e x (b_e ⟨k, i⟩) = ∑ a, (Φ k x a i) • b_e ⟨k, a⟩ := by
  intro b_e
  have hε_inner : ∀ l j, ⟪b_e ⟨l, j⟩, b_e ⟨k, i⟩⟫_ℂ =
      if (⟨l, j⟩ : Σ l, Fin (n l)) = ⟨k, i⟩ then 1 else 0 :=
    fun l j ↦ orthonormalBasis_inner_eq_ite b_e ⟨l, j⟩ ⟨k, i⟩
  change (∑ l, ∑ a, ∑ b, (Φ l x a b) •
    InnerProductSpace.rankOne ℂ (b_e ⟨l, a⟩) (b_e ⟨l, b⟩)) (b_e ⟨k, i⟩) =
    ∑ a, (Φ k x a i) • b_e ⟨k, a⟩
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hε_inner k i]; simp
    · intro b _ hbi
      have hne : (⟨k, b⟩ : Σ l, Fin (n l)) ≠ ⟨k, i⟩ := fun h ↦ by cases h; exact hbi rfl
      rw [hε_inner k b]; simp [hne]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  · intro l _ hlk; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (⟨l, b⟩ : Σ l, Fin (n l)) ≠ ⟨k, i⟩ := fun h ↦ by cases h; exact hlk rfl
    rw [hε_inner l b]; simp [hne]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

private lemma mul_init_of_star_mul_self_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v e₀ : H →L[ℂ] H} (he₀ : IsStarProjection e₀) (hinit : star v * v = e₀) :
    v * e₀ = v := by
  have h : star (v * (1 - e₀)) * (v * (1 - e₀)) = 0 := by
    simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (star v), hinit, mul_sub, mul_one, he₀.isIdempotentElem.eq, sub_self, mul_zero]
  have hn := CStarRing.norm_star_mul_self (x := v * (1 - e₀))
  rw [h, norm_zero, ← sq] at hn
  exact (sub_eq_zero.mp (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm

private lemma exists_commuting_orthonormal_frame {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (F G : StarSubalgebra ℂ (H →L[ℂ] H)) (hcomm : ∀ f ∈ F, ∀ g ∈ G, Commute f g) :
    ∃ (r : ℕ) (n m : Fin r → ℕ) (ψ : ∀ k, Fin (n k) → Fin (m k) → H)
      (ΦF : ∀ k : Fin r, F →⋆ₐ[ℂ] Matrix (Fin (n k)) (Fin (n k)) ℂ)
      (ΦG : ∀ k : Fin r, G →⋆ₐ[ℂ] Matrix (Fin (m k)) (Fin (m k)) ℂ),
      (∀ k i α l j β, ⟪ψ k i α, ψ l j β⟫_ℂ =
        if (⟨k, i⟩ : Σ k, Fin (n k)) = ⟨l, j⟩ ∧ (⟨k, α⟩ : Σ k, Fin (m k)) = ⟨l, β⟩
        then 1 else 0) ∧
      (∀ ξ : H, ξ = ∑ k, ∑ i, ∑ α, ⟪ψ k i α, ξ⟫_ℂ • ψ k i α) ∧
      (∀ k (f : F) i α, f.val (ψ k i α) = ∑ a, (ΦF k f a i) • ψ k a α) ∧
      (∀ k (g : G) i β, g.val (ψ k i β) = ∑ α, (ΦG k g α β) • ψ k i α) := by
  classical
  have : FiniteDimensional ℂ F := finiteDimensional_starSubalgebra_clm F
  let M : VonNeumannAlgebra H := F.toVonNeumannAlgebraOfFiniteDimensional
  have : FiniteDimensional ℂ M := finiteDimensional_starSubalgebra_clm M.toStarSubalgebra
  have hG_comm : ∀ g ∈ G, ∀ x ∈ M, x * g = g * x := fun g hg x hx ↦ (hcomm x hx g hg).eq
  obtain ⟨r, z, hz_min, hz_orth, hz_sum⟩ := M.exists_central_decomp_of_finiteDimensional
  choose n hn v hvM he₀_min hv_init hv_orth hv_sum hv_exp using
    fun k ↦ exists_matrixUnits_of_isMinimalProj_center (hz_min k)
  let e₀ : Fin r → H →L[ℂ] H := fun k ↦ star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩
  have he₀_proj : ∀ k, IsStarProjection (e₀ k) := fun k ↦ (he₀_min k).2.1
  have hv_right : ∀ k i, v k i * e₀ k = v k i := fun k i ↦
    mul_init_of_star_mul_self_proj (he₀_proj k) (hv_init k i)
  have he₀_star_v : ∀ k i, e₀ k * star (v k i) = star (v k i) := fun k i ↦ by
    simpa [star_mul, (he₀_proj k).isSelfAdjoint.star_eq] using congrArg star (hv_right k i)
  have hzv : ∀ k i, z k * v k i = v k i := fun k i ↦ by
    rw [← hv_sum k, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, hv_init k i, hv_right k i]
    · exact fun j _ hji ↦ by rw [mul_assoc, hv_orth k j i hji, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have hv_cross : ∀ k i l j, (⟨k, i⟩ : Σ k, Fin (n k)) ≠ ⟨l, j⟩ →
      star (v k i) * v l j = 0 := fun k i l j hne ↦ by
    by_cases hkl : k = l
    · subst hkl; exact hv_orth k i j fun hij ↦ hne (congrArg _ hij)
    · have hstar : star (v k i) * z k = star (v k i) := by
        simpa [star_mul, (hz_min k).2.1.isSelfAdjoint.star_eq] using congrArg star (hzv k i)
      rw [← hstar, ← hzv l j, mul_assoc (star (v k i)), ← mul_assoc (z k), hz_orth k l hkl,
        zero_mul, mul_zero]
  let K₀ : Fin r → Submodule ℂ H := fun k ↦ LinearMap.range (e₀ k : H →ₗ[ℂ] H)
  let m : Fin r → ℕ := fun k ↦ Module.finrank ℂ (K₀ k)
  have hm_pos : ∀ k, 0 < m k := fun k ↦ by
    have hne : ∃ x : H, e₀ k x ≠ 0 := by
      by_contra hall; push Not at hall; exact (he₀_min k).2.2.1 (ContinuousLinearMap.ext hall)
    obtain ⟨x, hx⟩ := hne
    have : Nontrivial (K₀ k) := ⟨⟨⟨e₀ k x, ⟨x, rfl⟩⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  let b : ∀ k, OrthonormalBasis (Fin (m k)) ℂ (K₀ k) := fun k ↦ stdOrthonormalBasis ℂ (K₀ k)
  let u : ∀ k, Fin (m k) → H := fun k α ↦ (b k α : H)
  have hu_e₀ : ∀ k α, e₀ k (u k α) = u k α := fun k α ↦ by
    obtain ⟨y, hy⟩ := (b k α).property; change e₀ k y = u k α at hy
    rw [← hy, ← mul_apply_eq_comp, (he₀_proj k).isIdempotentElem.eq, hy]
  have hu_orth : ∀ k α β, ⟪u k α, u k β⟫_ℂ = if α = β then 1 else 0 := fun k α β ↦ by
    change ⟪(b k α : H), (b k β : H)⟫_ℂ = _
    rw [← Submodule.coe_inner, orthonormalBasis_inner_eq_ite (b k)]
  have hu_exp : ∀ k (y : H), e₀ k y = y → y = ∑ α, ⟪u k α, y⟫_ℂ • u k α := fun k y hy ↦ by
    simpa [u, Submodule.coe_inner] using
      congrArg (Subtype.val : K₀ k → H) ((b k).sum_repr' ⟨y, ⟨y, hy⟩⟩).symm
  let ψ : ∀ k, Fin (n k) → Fin (m k) → H := fun k i α ↦ v k i (u k α)
  have hψ_orth : ∀ k i α l j β, ⟪ψ k i α, ψ l j β⟫_ℂ =
      if (⟨k, i⟩ : Σ k, Fin (n k)) = ⟨l, j⟩ ∧ (⟨k, α⟩ : Σ k, Fin (m k)) = ⟨l, β⟩
      then 1 else 0 := fun k i α l j β ↦ by
    have hin : ⟪ψ k i α, ψ l j β⟫_ℂ = ⟪u k α, (star (v k i) * v l j) (u l β)⟫_ℂ := by
      simp [ψ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hin]
    by_cases hki : (⟨k, i⟩ : Σ k, Fin (n k)) = ⟨l, j⟩
    · cases hki; rw [hv_init k i, hu_e₀ k β, hu_orth k α β]; by_cases hαβ : α = β <;> simp [hαβ]
    · rw [hv_cross k i l j hki]; simp [hki]
  have hψ_span : ∀ ξ : H, ξ = ∑ k, ∑ i, ∑ α, ⟪ψ k i α, ξ⟫_ℂ • ψ k i α := fun ξ ↦ by
    have h1 : ξ = ∑ k, ∑ i, v k i ((star (v k i)) ξ) := by
      calc ξ = (∑ k, ∑ i, v k i * star (v k i)) ξ := by simp_rw [hv_sum, hz_sum]; rfl
        _ = ∑ k, ∑ i, v k i ((star (v k i)) ξ) := by simp [sum_apply]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have he₀_sv : e₀ k ((star (v k i)) ξ) = (star (v k i)) ξ := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (he₀_star_v k i) ξ
    rw [hu_exp k _ he₀_sv, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [map_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hF_act : ∀ (k : Fin r) (f : F) (i : Fin (n k)) (α : Fin (m k)),
      f.val (ψ k i α) =
        ∑ a, ⟪ψ k a ⟨0, hm_pos k⟩, f.val (ψ k i ⟨0, hm_pos k⟩)⟫_ℂ • ψ k a α := fun k f i α ↦ by
    obtain ⟨C, hC, -⟩ := hv_exp k f.val f.property
    have hfz : f.val * z k = z k * f.val := (mul_comm_of_mem_center (hz_min k).1 f.property).symm
    have hexp_all : ∀ β, f.val (ψ k i β) = ∑ a, C a i • ψ k a β := fun β ↦ by
      calc f.val (ψ k i β) = (f.val * (z k * v k i)) (u k β) := by rw [hzv k i]; rfl
        _ = ((z k * f.val) * v k i) (u k β) := by rw [← mul_assoc, hfz]
        _ = ∑ a, C a i • ψ k a β := by
            rw [hC, Finset.sum_mul, sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul, sum_apply, Finset.sum_eq_single i]
            · simp only [smul_mul_assoc, smul_apply, mul_apply_eq_comp]
              rw [← mul_apply_eq_comp (star (v k i)), hv_init k i, hu_e₀ k β]
            · intro d _ hdi; simp only [smul_mul_assoc, smul_apply, mul_apply_eq_comp]
              rw [← mul_apply_eq_comp (star (v k d)), hv_orth k d i hdi]; simp
            · exact fun h ↦ (h (Finset.mem_univ i)).elim
    rw [hexp_all α]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcoeff : ⟪ψ k a ⟨0, hm_pos k⟩, f.val (ψ k i ⟨0, hm_pos k⟩)⟫_ℂ = C a i := by
      rw [hexp_all ⟨0, hm_pos k⟩, inner_sum, Finset.sum_eq_single a]
      · rw [inner_smul_right, hψ_orth]; simp
      · intro c _ hca
        have hne : (⟨k, a⟩ : Σ k, Fin (n k)) ≠ ⟨k, c⟩ := fun h ↦ by cases h; exact hca rfl
        rw [inner_smul_right, hψ_orth]; simp [hne]
      · exact fun h ↦ (h (Finset.mem_univ a)).elim
    rw [hcoeff]
  have hge₀ : ∀ k (g : G) β, e₀ k (g.val (u k β)) = g.val (u k β) := fun k g β ↦ by
    calc e₀ k (g.val (u k β)) = (e₀ k * g.val) (u k β) := rfl
      _ = (g.val * e₀ k) (u k β) := by rw [hG_comm g.val g.property (e₀ k) (he₀_min k).1]
      _ = g.val (u k β) := by rw [mul_apply_eq_comp, hu_e₀ k β]
  let ΦF : ∀ k : Fin r, F →⋆ₐ[ℂ] Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦
    orthoFamilyMatrixStarAlgHom (fun a ↦ ψ k a ⟨0, hm_pos k⟩)
      (fun a c ↦ by rw [hψ_orth]; by_cases hac : a = c <;> simp [hac])
      (fun f c ↦ hF_act k f c ⟨0, hm_pos k⟩)
  let ΦG : ∀ k : Fin r, G →⋆ₐ[ℂ] Matrix (Fin (m k)) (Fin (m k)) ℂ := fun k ↦
    orthoFamilyMatrixStarAlgHom (u k) (hu_orth k) (fun g β ↦ hu_exp k _ (hge₀ k g β))
  refine ⟨r, n, m, ψ, ΦF, ΦG, hψ_orth, hψ_span, hF_act, fun k g i β ↦ ?_⟩
  have hgv : g.val (ψ k i β) = v k i (g.val (u k β)) := by
    change (g.val * v k i) (u k β) = (v k i * g.val) (u k β)
    rw [hG_comm g.val g.property (v k i) (hvM k i)]
  rw [hgv, hu_exp k _ (hge₀ k g β), map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ map_smul (v k i) _ _

end CommutingSplitHelpers

section CommutingSplitMain

/-- **Scholz–Werner / Tsirelson finite-dimensional commuting-subalgebra spatial decomposition.**
For any finite-dimensional complex Hilbert space `H` and any two mutually commuting unital
`⋆`-subalgebras `F, G : StarSubalgebra ℂ (H →L[ℂ] H)`, there exist dimensions `dF, dG : ℕ`, a
linear isometry `W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF))
(EuclideanSpace ℂ (Fin dG))`, and injective unital `⋆`-algebra homomorphisms `πF` and `πG` such
that `W` intertwines every `f ∈ F` with `HilbertTensor.mapL (πF f) 1` and every `g ∈ G` with
`HilbertTensor.mapL 1 (πG g)`. -/
theorem exists_commuting_starSubalgebra_tensor_embedding
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (F G : StarSubalgebra ℂ (H →L[ℂ] H))
    (hcomm : ∀ f ∈ F, ∀ g ∈ G, Commute f g) :
    ∃ (dF dG : ℕ)
      (W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)))
      (πF : F →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dF) →L[ℂ] EuclideanSpace ℂ (Fin dF)))
      (πG : G →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dG) →L[ℂ] EuclideanSpace ℂ (Fin dG))),
      Function.Injective πF ∧ Function.Injective πG ∧
      (∀ (f : F) (ξ : H), W (f.val ξ) = HilbertTensor.mapL (πF f) 1 (W ξ)) ∧
      (∀ (g : G) (ξ : H), W (g.val ξ) = HilbertTensor.mapL 1 (πG g) (W ξ)) ∧
      (∀ f : F, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL (πF f) 1 ∘L W.toContinuousLinearMap = f.val) ∧
      (∀ g : G, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL 1 (πG g) ∘L W.toContinuousLinearMap = g.val) ∧
      (Nontrivial H → 0 < dF ∧ 0 < dG) := by
  classical
  obtain ⟨r, n, m, ψ, ΦF, ΦG, hψ_orth, hψ_span, hF_act, hG_act⟩ :=
    exists_commuting_orthonormal_frame F G hcomm
  let dF : ℕ := Fintype.card (Σ k : Fin r, Fin (n k))
  let dG : ℕ := Fintype.card (Σ k : Fin r, Fin (m k))
  let eF : (Σ k : Fin r, Fin (n k)) ≃ Fin dF := Fintype.equivFin _
  let eG : (Σ k : Fin r, Fin (m k)) ≃ Fin dG := Fintype.equivFin _
  let bF := (EuclideanSpace.basisFun (Fin dF) ℂ).reindex eF.symm
  let bG := (EuclideanSpace.basisFun (Fin dG) ℂ).reindex eG.symm
  let ε : ∀ k, Fin (n k) → EuclideanSpace ℂ (Fin dF) := fun k i ↦ bF ⟨k, i⟩
  let η : ∀ k, Fin (m k) → EuclideanSpace ℂ (Fin dG) := fun k α ↦ bG ⟨k, α⟩
  let πF := blockMatrixRankOneStarAlgHom ΦF eF
  let πG := blockMatrixRankOneStarAlgHom ΦG eG
  let W_lin : H →ₗ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)) :=
    ∑ k, ∑ i, ∑ α,
      LinearMap.toSpanSingleton ℂ _ (HilbertTensor.tmul ℂ (ε k i) (η k α)) ∘ₗ
        (innerSL ℂ (ψ k i α)).toLinearMap
  have hW_apply : ∀ ξ : H, W_lin ξ =
      ∑ k, ∑ i, ∑ α, ⟪ψ k i α, ξ⟫_ℂ • HilbertTensor.tmul ℂ (ε k i) (η k α) := fun ξ ↦ by
    simp [W_lin]
  have htmul_orth : ∀ k i α l j β,
      ⟪HilbertTensor.tmul ℂ (ε k i) (η k α), HilbertTensor.tmul ℂ (ε l j) (η l β)⟫_ℂ =
        ⟪ψ k i α, ψ l j β⟫_ℂ := fun k i α l j β ↦ by
    rw [HilbertTensor.inner_tmul, hψ_orth, orthonormalBasis_inner_eq_ite bF,
      orthonormalBasis_inner_eq_ite bG]
    by_cases h1 : (⟨k, i⟩ : Σ k, Fin (n k)) = ⟨l, j⟩ <;>
      by_cases h2 : (⟨k, α⟩ : Σ k, Fin (m k)) = ⟨l, β⟩ <;> simp [h1, h2]
  have hW_inner : ∀ x y : H, ⟪W_lin x, W_lin y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    conv_rhs => rw [hψ_span x, hψ_span y]
    rw [hW_apply x, hW_apply y]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, htmul_orth]
  let W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)) :=
    { W_lin with
      norm_map' := fun x ↦ by
        have hsq := hW_inner x x
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hsq
        have hsqR : ‖W_lin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR }
  have hW_ψ : ∀ k i α, W (ψ k i α) = HilbertTensor.tmul ℂ (ε k i) (η k α) := fun k i α ↦ by
    change W_lin (ψ k i α) = _
    rw [hW_apply, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single α]
        · rw [hψ_orth]; simp
        · intro β _ hβα
          have hne : (⟨k, β⟩ : Σ k, Fin (m k)) ≠ ⟨k, α⟩ := fun h ↦ by cases h; exact hβα rfl
          rw [hψ_orth]; simp [hne]
        · exact fun h ↦ (h (Finset.mem_univ α)).elim
      · intro j _ hji; refine Finset.sum_eq_zero fun β _ ↦ ?_
        have hne : (⟨k, j⟩ : Σ k, Fin (n k)) ≠ ⟨k, i⟩ := fun h ↦ by cases h; exact hji rfl
        rw [hψ_orth]; simp [hne]
      · exact fun h ↦ (h (Finset.mem_univ i)).elim
    · intro l _ hlk; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
      have hne : (⟨l, j⟩ : Σ k, Fin (n k)) ≠ ⟨k, i⟩ := fun h ↦ by cases h; exact hlk rfl
      rw [hψ_orth]; simp [hne]
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  have hW_F : ∀ (f : F) (ξ : H), W (f.val ξ) = HilbertTensor.mapL (πF f) 1 (W ξ) := fun f ξ ↦ by
    conv_lhs => rw [hψ_span ξ]
    conv_rhs => rw [hψ_span ξ]
    simp only [map_sum, map_smul, hW_ψ, HilbertTensor.mapL_tmul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun α _ ↦ congrArg (⟪ψ k i α, ξ⟫_ℂ • ·) ?_
    have hε_eq : πF f (ε k i) = ∑ a, (ΦF k f a i) • ε k a :=
      blockMatrixRankOneStarAlgHom_apply_basis ΦF eF f k i
    rw [hF_act k f i α, map_sum, hε_eq, ← HilbertTensor.tmulLeft_apply (η k α), map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_smul, hW_ψ, HilbertTensor.tmulLeft_apply, HilbertTensor.smul_tmul']
  have hW_G : ∀ (g : G) (ξ : H), W (g.val ξ) = HilbertTensor.mapL 1 (πG g) (W ξ) := fun g ξ ↦ by
    conv_lhs => rw [hψ_span ξ]
    conv_rhs => rw [hψ_span ξ]
    simp only [map_sum, map_smul, hW_ψ, HilbertTensor.mapL_tmul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun β _ ↦ congrArg (⟪ψ k i β, ξ⟫_ℂ • ·) ?_
    have hη_eq : πG g (η k β) = ∑ α, (ΦG k g α β) • η k α :=
      blockMatrixRankOneStarAlgHom_apply_basis ΦG eG g k β
    rw [hG_act k g i β, map_sum, hη_eq, ← HilbertTensor.tmulRight_apply (ε k i), map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [map_smul, hW_ψ, HilbertTensor.tmulRight_apply, HilbertTensor.tmul_smul]
  have hadj_F : ∀ f : F, W.toContinuousLinearMap.adjoint ∘L
      HilbertTensor.mapL (πF f) 1 ∘L W.toContinuousLinearMap = f.val := fun f ↦ by
    ext ξ; simp [← hW_F f ξ, adjoint_apply_of_linearIsometry]
  have hadj_G : ∀ g : G, W.toContinuousLinearMap.adjoint ∘L
      HilbertTensor.mapL 1 (πG g) ∘L W.toContinuousLinearMap = g.val := fun g ↦ by
    ext ξ; simp [← hW_G g ξ, adjoint_apply_of_linearIsometry]
  have hinj_F : Function.Injective πF := fun f₁ f₂ h12 ↦
    Subtype.ext (by rw [← hadj_F f₁, ← hadj_F f₂, h12])
  have hinj_G : Function.Injective πG := fun g₁ g₂ h12 ↦
    Subtype.ext (by rw [← hadj_G g₁, ← hadj_G g₂, h12])
  refine ⟨dF, dG, W, πF, πG, hinj_F, hinj_G, hW_F, hW_G, hadj_F, hadj_G, fun hnt ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have hWξ : W ξ ≠ 0 := fun h0 ↦ hξ (W.injective (h0.trans (map_zero W).symm))
  refine ⟨Nat.pos_of_ne_zero fun hdF ↦ hWξ ?_, Nat.pos_of_ne_zero fun hdG ↦ hWξ ?_⟩
  · have hzero : ContinuousLinearMap.id ℂ
        (HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG))) = 0 :=
      HilbertTensor.hom_ext fun x y ↦ by
        have hx0 : x = 0 := by ext i; exact Fin.elim0 (hdF ▸ i)
        simp [hx0]
    exact DFunLike.congr_fun hzero (W ξ)
  · have hzero : ContinuousLinearMap.id ℂ
        (HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG))) = 0 :=
      HilbertTensor.hom_ext fun x y ↦ by
        have hy0 : y = 0 := by ext j; exact Fin.elim0 (hdG ▸ j)
        simp [hy0]
    exact DFunLike.congr_fun hzero (W ξ)

/-- Specialization of `exists_commuting_starSubalgebra_tensor_embedding` to two mutually commuting
concrete von Neumann algebras `M, N : VonNeumannAlgebra H` on a finite-dimensional complex Hilbert
space `H`. -/
theorem exists_commuting_vonNeumannAlgebra_tensor_embedding
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (M N : VonNeumannAlgebra H) (hcomm : ∀ f ∈ M, ∀ g ∈ N, Commute f g) :
    ∃ (dF dG : ℕ)
      (W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)))
      (πM : M →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dF) →L[ℂ] EuclideanSpace ℂ (Fin dF)))
      (πN : N →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dG) →L[ℂ] EuclideanSpace ℂ (Fin dG))),
      Function.Injective πM ∧ Function.Injective πN ∧
      (∀ (f : M) (ξ : H), W (f.val ξ) = HilbertTensor.mapL (πM f) 1 (W ξ)) ∧
      (∀ (g : N) (ξ : H), W (g.val ξ) = HilbertTensor.mapL 1 (πN g) (W ξ)) ∧
      (∀ f : M, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL (πM f) 1 ∘L W.toContinuousLinearMap = f.val) ∧
      (∀ g : N, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL 1 (πN g) ∘L W.toContinuousLinearMap = g.val) ∧
      (Nontrivial H → 0 < dF ∧ 0 < dG) :=
  exists_commuting_starSubalgebra_tensor_embedding M.toStarSubalgebra N.toStarSubalgebra hcomm

end CommutingSplitMain

/-! ### Section 2: Spatial Tensor-Product `⋆`-Homomorphism Transport -/

section AbstractAdjoinHelpers

private lemma starAlgHom_adjoin_ext {A B : Type*}
    [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] {G : Set A}
    {Ψ Φ : StarAlgebra.adjoin ℂ G →⋆ₐ[ℂ] B}
    (h : ∀ (g : A) (hg : g ∈ G),
      Ψ ⟨g, StarAlgebra.subset_adjoin ℂ G hg⟩ = Φ ⟨g, StarAlgebra.subset_adjoin ℂ G hg⟩) :
    Ψ = Φ := by
  ext x
  exact StarAlgebra.adjoin_induction_subtype (p := fun y ↦ Ψ y = Φ y) x
    (fun g hg ↦ h g hg) (fun r ↦ (AlgHomClass.commutes Ψ r).trans (AlgHomClass.commutes Φ r).symm)
    (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun a b ha hb ↦ by rw [map_mul, map_mul, ha, hb])
    (fun a ha ↦ by rw [map_star, map_star, ha])

private lemma exists_starAlgHom_adjoin_of_linearIndependent {A B ι : Type*} [Fintype ι]
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]
    (halg_star : ∀ c : ℂ, star (algebraMap ℂ B c) = algebraMap ℂ B (star c))
    {G : Set A} (S : StarSubalgebra ℂ A) (hS : S = StarAlgebra.adjoin ℂ G)
    (w : ι → A) (hwG : ∀ p, w p ∈ G)
    (hw_li : ∀ c : ι → ℂ, ∑ p, algebraMap ℂ A (c p) * w p = 0 → ∀ p, c p = 0)
    (hG_exp : ∀ g ∈ G, ∃ c : ι → ℂ, g = ∑ p, algebraMap ℂ A (c p) * w p)
    (f : ι → B)
    (c_one : ι → ℂ) (hw_one : (1 : A) = ∑ p, algebraMap ℂ A (c_one p) * w p)
    (hf_one : (1 : B) = ∑ p, algebraMap ℂ B (c_one p) * f p)
    (c_mul : ι → ι → ι → ℂ) (hw_mul : ∀ p q, w p * w q = ∑ r, algebraMap ℂ A (c_mul p q r) * w r)
    (hf_mul : ∀ p q, f p * f q = ∑ r, algebraMap ℂ B (c_mul p q r) * f r)
    (c_star : ι → ι → ℂ) (hw_star : ∀ p, star (w p) = ∑ r, algebraMap ℂ A (c_star p r) * w r)
    (hf_star : ∀ p, star (f p) = ∑ r, algebraMap ℂ B (c_star p r) * f r) :
    ∃ Φ : S →⋆ₐ[ℂ] B,
      (∀ (g : A) (hg : g ∈ S) (c : ι → ℂ),
        g = ∑ p, algebraMap ℂ A (c p) * w p →
          Φ ⟨g, hg⟩ = ∑ p, algebraMap ℂ B (c p) * f p) ∧
      ((∀ c : ι → ℂ, ∑ p, algebraMap ℂ B (c p) * f p = 0 → ∀ p, c p = 0) →
        Function.Injective Φ) ∧
      (S : Set A) =
        {a : A | ∃ c : ι → ℂ, a = ∑ p, algebraMap ℂ A (c p) * w p} := by
  classical
  subst hS
  let v : ι → StarAlgebra.adjoin ℂ G := fun p ↦ ⟨w p, StarAlgebra.subset_adjoin ℂ G (hwG p)⟩
  let S := StarAlgebra.adjoin ℂ G
  have hcoe_sum : ∀ c : ι → ℂ,
      ((∑ p, c p • v p : S) : A) = ∑ p, algebraMap ℂ A (c p) * w p := fun c ↦ by
    let L := S.subtype.toAlgHom.toLinearMap
    change L (∑ p, c p • v p) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      (map_smul L (c p) (v p)).trans (Algebra.smul_def (c p) (w p))
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc p₀
    exact hw_li c ((hcoe_sum c).symm.trans (congrArg Subtype.val hc)) p₀
  have hmem_of_eq : ∀ (x : S) (c : ι → ℂ), (x : A) = ∑ p, algebraMap ℂ A (c p) * w p →
      x ∈ Submodule.span ℂ (Set.range v) := fun x c hx ↦ by
    have hxeq : x = ∑ p, c p • v p := Subtype.ext (hx.trans (hcoe_sum c).symm)
    rw [hxeq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hv_span : (⊤ : Submodule ℂ S) ≤ Submodule.span ℂ (Set.range v) := by
    let W := Submodule.span ℂ (Set.range v)
    refine fun x _ ↦ StarAlgebra.adjoin_induction_subtype (p := fun y ↦ y ∈ W) x
      (fun g hg ↦ by obtain ⟨c, hc⟩ := hG_exp g hg; exact hmem_of_eq _ c hc)
      (fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem r (hmem_of_eq 1 c_one hw_one))
      (fun _ _ hx hy ↦ W.add_mem hx hy)
      (fun x₀ y₀ hx hy ↦ Submodule.span_induction (p := fun x _ ↦ x * y₀ ∈ W)
        (fun _ hx₁ ↦ by
          rcases hx₁ with ⟨p, rfl⟩
          exact Submodule.span_induction (p := fun y _ ↦ v p * y ∈ W)
            (fun _ hy₁ ↦ by rcases hy₁ with ⟨q, rfl⟩; exact hmem_of_eq _ (c_mul p q) (hw_mul p q))
            (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact W.add_mem ha hb)
            (fun c a _ ha ↦ by rw [mul_smul_comm]; exact W.smul_mem c ha) hy)
        (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W.smul_mem c ha) hx)
      (fun _ hx ↦ Submodule.span_induction (p := fun x _ ↦ star x ∈ W)
        (fun _ hx₁ ↦ by rcases hx₁ with ⟨p, rfl⟩; exact hmem_of_eq _ (c_star p) (hw_star p))
        (by simp) (fun a b _ _ ha hb ↦ by rw [star_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [star_smul]; exact W.smul_mem _ ha) hx)
  let bS : Module.Basis ι ℂ S := Module.Basis.mk hv_li hv_span
  have hbS : ∀ p, bS p = v p := Module.Basis.mk_apply hv_li hv_span
  let L : S →ₗ[ℂ] B := ∑ p, LinearMap.toSpanSingleton ℂ B (f p) ∘ₗ bS.coord p
  have hL_bas : ∀ q, L (bS q) = f q := fun q ↦ by
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, Module.Basis.coord_apply,
      LinearMap.toSpanSingleton_apply]
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ by simp [Ne.symm hpq])
      (fun h ↦ (h (Finset.mem_univ q)).elim)]; simp
  have hL_sum : ∀ (x : S) (c : ι → ℂ), (x : A) = ∑ p, algebraMap ℂ A (c p) * w p →
      L x = ∑ p, algebraMap ℂ B (c p) * f p := fun x c hx ↦ by
    have hxeq : x = ∑ p, c p • bS p := by
      apply Subtype.ext
      have hb : ((∑ p, c p • bS p : S) : A) = ∑ p, algebraMap ℂ A (c p) * w p := by
        simp_rw [hbS]; exact hcoe_sum c
      exact hx.trans hb.symm
    rw [hxeq, map_sum L]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul L, hL_bas, Algebra.smul_def]
  have hL_mul : ∀ x y : S, L (x * y) = L x * L y := fun x y ↦ by
    conv_lhs => rw [← bS.sum_repr x, ← bS.sum_repr y]
    conv_rhs => rw [← bS.sum_repr x, ← bS.sum_repr y]
    have hbm : ∀ p q, L (bS p * bS q) = f p * f q := fun p q ↦ by
      rw [hbS, hbS]; exact (hL_sum _ (c_mul p q) (hw_mul p q)).trans (hf_mul p q).symm
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      hL_bas, hbm]
  have hL_star : ∀ x : S, L (star x) = star (L x) := fun x ↦ by
    conv_lhs => rw [← bS.sum_repr x]
    conv_rhs => rw [← bS.sum_repr x]
    have hbs : ∀ p, L (star (bS p)) = star (f p) := fun p ↦ by
      rw [hbS]; exact (hL_sum _ (c_star p) (hw_star p)).trans (hf_star p).symm
    have hsmul_st : ∀ (c : ℂ) (y : B), star (c • y) = star c • star y := fun c y ↦ by
      rw [Algebra.smul_def, star_mul, halg_star, ← Algebra.commutes, ← Algebra.smul_def]
    simp only [star_sum, star_smul, map_sum, map_smul, hL_bas, hbs, hsmul_st]
  have hL_one : L 1 = 1 := (hL_sum 1 c_one hw_one).trans hf_one.symm
  let S := StarAlgebra.adjoin ℂ G
  let Φ : S →⋆ₐ[ℂ] B :=
    { toFun := L, map_one' := hL_one, map_mul' := hL_mul, map_zero' := map_zero L,
      map_add' := map_add L, map_star' := hL_star,
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hL_one, Algebra.algebraMap_eq_smul_one] }
  refine ⟨Φ, fun g hg c hc ↦ hL_sum ⟨g, hg⟩ c hc, fun hli ↦ ?_, ?_⟩
  · change Function.Injective L
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    have hLx : L x = 0 := hx
    have hL0 : L (∑ i, bS.repr x i • bS i) = 0 := by rwa [bS.sum_repr x]
    rw [map_sum L] at hL0
    have h0 : ∑ i, algebraMap ℂ B (bS.repr x i) * f i = 0 :=
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul L, hL_bas, Algebra.smul_def]).symm.trans hL0
    rw [← bS.sum_repr x]
    simp [hli (bS.repr x) h0]
  · ext a
    refine ⟨fun ha ↦ ⟨bS.repr ⟨a, ha⟩, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hrepr := (bS.sum_repr ⟨a, ha⟩).symm
      have hval := congrArg (Subtype.val : S → A) hrepr
      simp_rw [hbS] at hval
      exact hval.trans (hcoe_sum _)
    · rw [hc]
      exact sum_mem fun p _ ↦
        mul_mem (S.algebraMap_mem (c p)) (StarAlgebra.subset_adjoin ℂ G (hwG p))

private lemma isClosed_of_iff_smul_sum {A ι : Type*} [Fintype ι]
    [NormedAddCommGroup A] [NormedSpace ℂ A] {s : Set A} {w : ι → A}
    (hs : ∀ a : A, a ∈ s ↔ ∃ c : ι → ℂ, a = ∑ p, c p • w p) :
    IsClosed s := by
  classical
  let W : Submodule ℂ A := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have hsW : s = (W : Set A) := by
    ext a; rw [hs]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rw [hc]
      exact W.sum_mem fun p _ ↦ W.smul_mem (c p) (Submodule.subset_span ⟨p, rfl⟩)
    · exact Submodule.span_induction (p := fun x _ ↦ ∃ c : ι → ℂ, x = ∑ p, c p • w p)
        (fun x hx ↦ by
          rcases hx with ⟨p₀, rfl⟩
          refine ⟨fun p ↦ if p = p₀ then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by simp [hp])
            (fun h ↦ (h (Finset.mem_univ p₀)).elim)]
          simp)
        ⟨0, by simp⟩
        (fun x y _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by
          have hxy : x + y = (∑ p, c₁ p • w p) + ∑ p, c₂ p • w p := congrArg₂ (· + ·) hc₁ hc₂
          rw [hxy, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ (add_smul (c₁ p) (c₂ p) (w p)).symm⟩)
        (fun r x _ ⟨c, hc⟩ ↦ ⟨r • c, by
          have hrx : r • x = r • ∑ p, c p • w p := congrArg (r • ·) hc
          rw [hrx, Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ smul_smul r (c p) (w p)⟩)
        ha
  exact hsW ▸ W.isClosed_of_finiteDimensional

private lemma comp_adjoin_eq_of_star_closed {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {G : Set (E →L[ℂ] E)} (V : E →L[ℂ] X)
    (ρ : StarAlgebra.adjoin ℂ G →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hG : ∀ (g : E →L[ℂ] E) (hg : g ∈ G),
      V ∘L g = ρ ⟨g, StarAlgebra.subset_adjoin ℂ G hg⟩ ∘L V ∧
      V ∘L star g = ρ (star ⟨g, StarAlgebra.subset_adjoin ℂ G hg⟩) ∘L V)
    (T : StarAlgebra.adjoin ℂ G) :
    V ∘L T.val = ρ T ∘L V := by
  suffices hboth : V ∘L T.val = ρ T ∘L V ∧ V ∘L (star T).val = ρ (star T) ∘L V from hboth.1
  exact StarAlgebra.adjoin_induction_subtype
    (p := fun T ↦ V ∘L T.val = ρ T ∘L V ∧ V ∘L (star T).val = ρ (star T) ∘L V) T
    (fun g hg ↦ hG g hg)
    (fun c ↦ ⟨by ext ξ; simp [Algebra.algebraMap_eq_smul_one],
              by ext ξ; simp [Algebra.algebraMap_eq_smul_one]⟩)
    (fun x y hx hy ↦
      ⟨by change V ∘L (x.val + y.val) = ρ (x + y) ∘L V
          rw [ContinuousLinearMap.comp_add, hx.1, hy.1, map_add, ContinuousLinearMap.add_comp],
       by rw [star_add]; change V ∘L ((star x).val + (star y).val) = ρ (star x + star y) ∘L V
          rw [ContinuousLinearMap.comp_add, hx.2, hy.2, map_add, ContinuousLinearMap.add_comp]⟩)
    (fun x y hx hy ↦
      ⟨by change V ∘L (x.val ∘L y.val) = ρ (x * y) ∘L V
          rw [← ContinuousLinearMap.comp_assoc, hx.1, ContinuousLinearMap.comp_assoc, hy.1,
            ← ContinuousLinearMap.comp_assoc, map_mul]; rfl,
       by rw [star_mul]; change V ∘L ((star y).val ∘L (star x).val) = ρ (star y * star x) ∘L V
          rw [← ContinuousLinearMap.comp_assoc, hy.2, ContinuousLinearMap.comp_assoc, hx.2,
            ← ContinuousLinearMap.comp_assoc, map_mul]; rfl⟩)
    (fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩)

private lemma starSubalgebra_starAlgHom_nonneg {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) (Φ : S →⋆ₐ[ℂ] B) {T : S}
    (hT : 0 ≤ (T : A)) : 0 ≤ Φ T := by
  have : IsClosed (S : Set A) := hS
  have hT_sub : (0 : S) ≤ T :=
    (NonUnitalStarAlgHom.map_le_map_iff S.subtype Subtype.val_injective).mp hT
  simpa using OrderHomClass.mono Φ hT_sub

private lemma starSubalgebra_starAlgHom_nonneg_iff {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) {Φ : S →⋆ₐ[ℂ] B}
    (hΦ : Function.Injective Φ) (T : S) : 0 ≤ Φ T ↔ 0 ≤ (T : A) := by
  have : IsClosed (S : Set A) := hS
  calc 0 ≤ Φ T ↔ Φ 0 ≤ Φ T := by simp
    _ ↔ (0 : S) ≤ T := NonUnitalStarAlgHom.map_le_map_iff Φ hΦ
    _ ↔ S.subtype 0 ≤ S.subtype T :=
          (NonUnitalStarAlgHom.map_le_map_iff S.subtype Subtype.val_injective).symm
    _ ↔ 0 ≤ (T : A) := Iff.rfl

end AbstractAdjoinHelpers

section SpatialTensorMembership

variable {H₁ H₂ X : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- Every pure tensor operator `HilbertTensor.mapL b₁ b₂` with `b₁ ∈ B₁` and `b₂ ∈ B₂` belongs to
`StarAlgebra.adjoin ℂ {HilbertTensor.mapL x₁ x₂ | (x₁ ∈ B₁) (x₂ ∈ B₂)}`. -/
theorem mem_adjoin_mapL {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)} {b₁ : H₁ →L[ℂ] H₁} {b₂ : H₂ →L[ℂ] H₂}
    (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂) :
    HilbertTensor.mapL b₁ b₂ ∈
      StarAlgebra.adjoin ℂ {HilbertTensor.mapL x₁ x₂ | (x₁ ∈ B₁) (x₂ ∈ B₂)} :=
  StarAlgebra.subset_adjoin ℂ _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩

/-- **Operator intertwining on the spatial tensor-product `⋆`-subalgebra.** If a bounded linear map
`V : HilbertTensor ℂ H₁ H₂ →L[ℂ] X` intertwines every pure tensor generator
`HilbertTensor.mapL b₁ b₂` (`b₁ ∈ B₁`, `b₂ ∈ B₂`) with a unital `⋆`-representation `ρ` of
`StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}`, then `V` intertwines every
element `T` of the adjoined `⋆`-subalgebra with `ρ T`. -/
theorem comp_adjoin_mapL_eq_of_forall_mapL {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)} (V : HilbertTensor ℂ H₁ H₂ →L[ℂ] X)
    (ρ : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hgen : ∀ (b₁ : H₁ →L[ℂ] H₁) (hb₁ : b₁ ∈ B₁) (b₂ : H₂ →L[ℂ] H₂) (hb₂ : b₂ ∈ B₂),
      V ∘L HilbertTensor.mapL b₁ b₂ =
        ρ ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ ∘L V)
    (T : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}) :
    V ∘L T.val = ρ T ∘L V := by
  refine comp_adjoin_eq_of_star_closed V ρ (fun g ⟨b₁, hb₁, b₂, hb₂, hg⟩ ↦ ?_) T
  subst hg
  refine ⟨hgen b₁ hb₁ b₂ hb₂, ?_⟩
  have hst : (star ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ :
      StarAlgebra.adjoin ℂ {HilbertTensor.mapL x₁ x₂ | (x₁ ∈ B₁) (x₂ ∈ B₂)}) =
      ⟨HilbertTensor.mapL (star b₁) (star b₂), mem_adjoin_mapL (star_mem hb₁) (star_mem hb₂)⟩ :=
    Subtype.ext (HilbertTensor.star_mapL b₁ b₂)
  rw [HilbertTensor.star_mapL, hst, hgen (star b₁) (star_mem hb₁) (star b₂) (star_mem hb₂)]

end SpatialTensorMembership

section SpatialTensorTransport

private lemma leftSlice_finset_sum {E F α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ξ η : E) (s : Finset α) (g : α → HilbertTensor ℂ E F →L[ℂ] HilbertTensor ℂ E F) :
    HilbertTensor.leftSlice ξ η (∑ a ∈ s, g a) = ∑ a ∈ s, HilbertTensor.leftSlice ξ η (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, HilbertTensor.leftSlice_add, ih, Finset.sum_insert ha]

private lemma eq_zero_of_sum_mapL_eq_zero {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Fintype ι] [Fintype κ] (e : ι → E →L[ℂ] E) (f : κ → F →L[ℂ] F)
    (he : ∀ c : ι → ℂ, ∑ i, c i • e i = 0 → ∀ i, c i = 0)
    (hf : ∀ c : κ → ℂ, ∑ j, c j • f j = 0 → ∀ j, c j = 0)
    (c : ι × κ → ℂ)
    (hc : ∑ p, algebraMap ℂ (HilbertTensor ℂ E F →L[ℂ] HilbertTensor ℂ E F) (c p) *
        HilbertTensor.mapL (e p.1) (f p.2) = 0)
    (p₀ : ι × κ) :
    c p₀ = 0 := by
  rcases p₀ with ⟨i₀, j₀⟩
  have hsum : (∑ i, ∑ j, c (i, j) • HilbertTensor.mapL (e i) (f j)) = 0 := by
    have hc' : (∑ p : ι × κ, c p • HilbertTensor.mapL (e p.1) (f p.2)) = 0 :=
      (Finset.sum_congr rfl fun p _ ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]).symm.trans hc
    simpa [Fintype.sum_prod_type] using hc'
  have hslice : ∀ (ξ η : E) (j : κ), ∑ i, c (i, j) * ⟪ξ, e i η⟫_ℂ = 0 := fun ξ η j ↦ by
    have h0 : HilbertTensor.leftSlice ξ η
        (∑ i, ∑ j', c (i, j') • HilbertTensor.mapL (e i) (f j')) = 0 := by
      rw [hsum, HilbertTensor.leftSlice_zero]
    rw [leftSlice_finset_sum] at h0
    simp_rw [leftSlice_finset_sum, HilbertTensor.leftSlice_smul, HilbertTensor.leftSlice_mapL,
      smul_smul] at h0
    rw [Finset.sum_comm] at h0
    have h0' : ∑ j', (∑ i, c (i, j') * ⟪ξ, e i η⟫_ℂ) • f j' = 0 :=
      (Finset.sum_congr rfl fun j' _ ↦ Finset.sum_smul).trans h0
    exact hf _ h0' j
  have hop : ∑ i, c (i, j₀) • e i = 0 := by
    ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
    simpa [sum_apply, inner_sum, inner_smul_right] using hslice ξ η j₀
  exact he _ hop i₀

private lemma mapL_finset_sum_left {E F α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset α) (f : α → E →L[ℂ] E) (T : F →L[ℂ] F) :
    HilbertTensor.mapL (∑ a ∈ s, f a) T = ∑ a ∈ s, HilbertTensor.mapL (f a) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, HilbertTensor.mapL_add_left, ih, Finset.sum_insert ha]

private lemma mapL_finset_sum_right {E F α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : E →L[ℂ] E) (s : Finset α) (g : α → F →L[ℂ] F) :
    HilbertTensor.mapL S (∑ a ∈ s, g a) = ∑ a ∈ s, HilbertTensor.mapL S (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, HilbertTensor.mapL_add_right, ih, Finset.sum_insert ha]

private lemma mapL_starAlgHom_basis_expand {E₁ E₂ Y₁ Y₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    {B₁ : StarSubalgebra ℂ (E₁ →L[ℂ] E₁)} {B₂ : StarSubalgebra ℂ (E₂ →L[ℂ] E₂)}
    (e₁ : Module.Basis ι₁ ℂ B₁) (e₂ : Module.Basis ι₂ ℂ B₂)
    (ρ₁ : B₁ →⋆ₐ[ℂ] (Y₁ →L[ℂ] Y₁)) (ρ₂ : B₂ →⋆ₐ[ℂ] (Y₂ →L[ℂ] Y₂))
    (x₁ : B₁) (x₂ : B₂) :
    HilbertTensor.mapL (ρ₁ x₁) (ρ₂ x₂) =
      ∑ p : ι₁ × ι₂,
        algebraMap ℂ (HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂)
          (e₁.repr x₁ p.1 * e₂.repr x₂ p.2) *
        HilbertTensor.mapL (ρ₁ (e₁ p.1)) (ρ₂ (e₂ p.2)) := by
  have hx₁ : ρ₁ x₁ = ∑ i, e₁.repr x₁ i • ρ₁ (e₁ i) := by
    conv_lhs => rw [← e₁.sum_repr x₁]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul ρ₁ _ _
  have hx₂ : ρ₂ x₂ = ∑ j, e₂.repr x₂ j • ρ₂ (e₂ j) := by
    conv_lhs => rw [← e₂.sum_repr x₂]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul ρ₂ _ _
  rw [hx₁, hx₂, mapL_finset_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HilbertTensor.mapL_smul_left, mapL_finset_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [HilbertTensor.mapL_smul_right, smul_smul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

private lemma mapL_one_basis_expand {E₁ E₂ Y₁ Y₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    {B₁ : StarSubalgebra ℂ (E₁ →L[ℂ] E₁)} {B₂ : StarSubalgebra ℂ (E₂ →L[ℂ] E₂)}
    (e₁ : Module.Basis ι₁ ℂ B₁) (e₂ : Module.Basis ι₂ ℂ B₂)
    (ρ₁ : B₁ →⋆ₐ[ℂ] (Y₁ →L[ℂ] Y₁)) (ρ₂ : B₂ →⋆ₐ[ℂ] (Y₂ →L[ℂ] Y₂)) :
    (1 : HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂) =
      ∑ p : ι₁ × ι₂,
        algebraMap ℂ (HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂)
          (e₁.repr 1 p.1 * e₂.repr 1 p.2) *
        HilbertTensor.mapL (ρ₁ (e₁ p.1)) (ρ₂ (e₂ p.2)) :=
  (HilbertTensor.mapL_one_one.symm.trans
    (congrArg₂ HilbertTensor.mapL (map_one ρ₁).symm (map_one ρ₂).symm)).trans
    (mapL_starAlgHom_basis_expand e₁ e₂ ρ₁ ρ₂ 1 1)

private lemma mapL_mul_basis_expand {E₁ E₂ Y₁ Y₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    {B₁ : StarSubalgebra ℂ (E₁ →L[ℂ] E₁)} {B₂ : StarSubalgebra ℂ (E₂ →L[ℂ] E₂)}
    (e₁ : Module.Basis ι₁ ℂ B₁) (e₂ : Module.Basis ι₂ ℂ B₂)
    (ρ₁ : B₁ →⋆ₐ[ℂ] (Y₁ →L[ℂ] Y₁)) (ρ₂ : B₂ →⋆ₐ[ℂ] (Y₂ →L[ℂ] Y₂)) (p q : ι₁ × ι₂) :
    HilbertTensor.mapL (ρ₁ (e₁ p.1)) (ρ₂ (e₂ p.2)) *
        HilbertTensor.mapL (ρ₁ (e₁ q.1)) (ρ₂ (e₂ q.2)) =
      ∑ r : ι₁ × ι₂,
        algebraMap ℂ (HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂)
          (e₁.repr (e₁ p.1 * e₁ q.1) r.1 * e₂.repr (e₂ p.2 * e₂ q.2) r.2) *
        HilbertTensor.mapL (ρ₁ (e₁ r.1)) (ρ₂ (e₂ r.2)) :=
  ((HilbertTensor.mapL_mul (ρ₁ (e₁ p.1)) (ρ₁ (e₁ q.1)) (ρ₂ (e₂ p.2)) (ρ₂ (e₂ q.2))).symm.trans
    (congrArg₂ HilbertTensor.mapL
      (map_mul ρ₁ (e₁ p.1) (e₁ q.1)).symm (map_mul ρ₂ (e₂ p.2) (e₂ q.2)).symm)).trans
    (mapL_starAlgHom_basis_expand e₁ e₂ ρ₁ ρ₂ (e₁ p.1 * e₁ q.1) (e₂ p.2 * e₂ q.2))

private lemma mapL_star_basis_expand {E₁ E₂ Y₁ Y₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    {B₁ : StarSubalgebra ℂ (E₁ →L[ℂ] E₁)} {B₂ : StarSubalgebra ℂ (E₂ →L[ℂ] E₂)}
    (e₁ : Module.Basis ι₁ ℂ B₁) (e₂ : Module.Basis ι₂ ℂ B₂)
    (ρ₁ : B₁ →⋆ₐ[ℂ] (Y₁ →L[ℂ] Y₁)) (ρ₂ : B₂ →⋆ₐ[ℂ] (Y₂ →L[ℂ] Y₂)) (p : ι₁ × ι₂) :
    star (HilbertTensor.mapL (ρ₁ (e₁ p.1)) (ρ₂ (e₂ p.2))) =
      ∑ r : ι₁ × ι₂,
        algebraMap ℂ (HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂)
          (e₁.repr (star (e₁ p.1)) r.1 * e₂.repr (star (e₂ p.2)) r.2) *
        HilbertTensor.mapL (ρ₁ (e₁ r.1)) (ρ₂ (e₂ r.2)) :=
  ((HilbertTensor.star_mapL (ρ₁ (e₁ p.1)) (ρ₂ (e₂ p.2))).trans
    (congrArg₂ HilbertTensor.mapL
      (map_star ρ₁ (e₁ p.1)).symm (map_star ρ₂ (e₂ p.2)).symm)).trans
    (mapL_starAlgHom_basis_expand e₁ e₂ ρ₁ ρ₂ (star (e₁ p.1)) (star (e₂ p.2)))

private lemma eq_zero_of_sum_starAlgHom_basis_eq_zero {E Y ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {B : StarSubalgebra ℂ (E →L[ℂ] E)} (e : Module.Basis ι ℂ B)
    (ρ : B →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hρ : Function.Injective ρ)
    (c : ι → ℂ) (hc : ∑ i, c i • ρ (e i) = 0) (i₀ : ι) : c i₀ = 0 := by
  have hmap : ρ (∑ i, c i • e i) = 0 := by
    rw [map_sum]; exact (Finset.sum_congr rfl fun i _ ↦ map_smul ρ (c i) (e i)).trans hc
  have h0 : ∑ i, c i • e i = 0 := hρ (hmap.trans (map_zero ρ).symm)
  exact Fintype.linearIndependent_iff.mp e.linearIndependent c h0 i₀

private lemma exists_spatialTensor_starAlgHom_aux {E₁ E₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    {B₁ : StarSubalgebra ℂ (E₁ →L[ℂ] E₁)} {B₂ : StarSubalgebra ℂ (E₂ →L[ℂ] E₂)}
    [FiniteDimensional ℂ B₁] [FiniteDimensional ℂ B₂]
    (π₁ : B₁ →⋆ₐ[ℂ] (Y₁ →L[ℂ] Y₁)) (π₂ : B₂ →⋆ₐ[ℂ] (Y₂ →L[ℂ] Y₂)) :
    ∃ Φ : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ]
        (HilbertTensor ℂ Y₁ Y₂ →L[ℂ] HilbertTensor ℂ Y₁ Y₂),
      (∀ (b₁ : E₁ →L[ℂ] E₁) (hb₁ : b₁ ∈ B₁) (b₂ : E₂ →L[ℂ] E₂) (hb₂ : b₂ ∈ B₂),
        Φ ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ =
          HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩)) ∧
      (Function.Injective π₁ → Function.Injective π₂ → Function.Injective Φ) ∧
      IsClosed (StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} :
        Set (HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂)) := by
  obtain ⟨e₁⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ B₁)) ℂ B₁) := ⟨Module.finBasis ℂ B₁⟩
  obtain ⟨e₂⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ B₂)) ℂ B₂) := ⟨Module.finBasis ℂ B₂⟩
  let Idx := Fin (Module.finrank ℂ B₁) × Fin (Module.finrank ℂ B₂)
  let coeff : B₁ → B₂ → Idx → ℂ := fun x₁ x₂ p ↦ e₁.repr x₁ p.1 * e₂.repr x₂ p.2
  obtain ⟨Φ, hΦ, hΦ_inj, hcl⟩ := exists_starAlgHom_adjoin_of_linearIndependent
    (ι := Idx)
    (fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one,
      Algebra.algebraMap_eq_smul_one])
    (StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}) rfl
    (fun p : Idx ↦ HilbertTensor.mapL (B₁.subtype (e₁ p.1)) (B₂.subtype (e₂ p.2)))
    (fun p : Idx ↦ ⟨(e₁ p.1).val, (e₁ p.1).property, (e₂ p.2).val, (e₂ p.2).property, rfl⟩)
    (fun c hc p₀ ↦ eq_zero_of_sum_mapL_eq_zero
      (fun i ↦ B₁.subtype (e₁ i)) (fun j ↦ B₂.subtype (e₂ j))
      (eq_zero_of_sum_starAlgHom_basis_eq_zero e₁ B₁.subtype Subtype.val_injective)
      (eq_zero_of_sum_starAlgHom_basis_eq_zero e₂ B₂.subtype Subtype.val_injective) c hc p₀)
    (fun g ⟨b₁, hb₁, b₂, hb₂, hg⟩ ↦
      ⟨coeff ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩,
        hg ▸ mapL_starAlgHom_basis_expand e₁ e₂ B₁.subtype B₂.subtype ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩⟩)
    (f := fun p : Idx ↦ HilbertTensor.mapL (π₁ (e₁ p.1)) (π₂ (e₂ p.2)))
    (coeff 1 1)
    (mapL_one_basis_expand e₁ e₂ B₁.subtype B₂.subtype)
    (mapL_one_basis_expand e₁ e₂ π₁ π₂)
    (fun p q ↦ coeff (e₁ p.1 * e₁ q.1) (e₂ p.2 * e₂ q.2))
    (mapL_mul_basis_expand e₁ e₂ B₁.subtype B₂.subtype)
    (mapL_mul_basis_expand e₁ e₂ π₁ π₂)
    (fun p ↦ coeff (star (e₁ p.1)) (star (e₂ p.2)))
    (mapL_star_basis_expand e₁ e₂ B₁.subtype B₂.subtype)
    (mapL_star_basis_expand e₁ e₂ π₁ π₂)
  refine ⟨Φ, fun b₁ hb₁ b₂ hb₂ ↦ ?_, fun hπ₁ hπ₂ ↦ hΦ_inj (fun c hc p₀ ↦
    eq_zero_of_sum_mapL_eq_zero
      (fun i ↦ π₁ (e₁ i)) (fun j ↦ π₂ (e₂ j))
      (eq_zero_of_sum_starAlgHom_basis_eq_zero e₁ π₁ hπ₁)
      (eq_zero_of_sum_starAlgHom_basis_eq_zero e₂ π₂ hπ₂) c hc p₀),
    isClosed_of_iff_smul_sum fun a ↦ (Set.ext_iff.mp hcl a).trans <| exists_congr fun c ↦ by
      have heq : (∑ p : Idx, algebraMap ℂ _ (c p) *
          HilbertTensor.mapL (B₁.subtype (e₁ p.1)) (B₂.subtype (e₂ p.2))) =
          ∑ p : Idx, c p • HilbertTensor.mapL (B₁.subtype (e₁ p.1)) (B₂.subtype (e₂ p.2)) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change a = _ ↔ a = _
      rw [heq]⟩
  exact (hΦ _ (mem_adjoin_mapL hb₁ hb₂) (coeff ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩)
    (mapL_starAlgHom_basis_expand e₁ e₂ B₁.subtype B₂.subtype ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩)).trans
    (mapL_starAlgHom_basis_expand e₁ e₂ π₁ π₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).symm

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Existence, norm-closedness of the domain, and faithfulness transfer of the spatial
tensor-product `⋆`-algebra homomorphism from
`StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}` into
`HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂`. -/
theorem exists_spatialTensor_starAlgHom {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) :
    ∃ Φ : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ]
        (HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂),
      (∀ (b₁ : H₁ →L[ℂ] H₁) (hb₁ : b₁ ∈ B₁) (b₂ : H₂ →L[ℂ] H₂) (hb₂ : b₂ ∈ B₂),
        Φ ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ =
          HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩)) ∧
      (Function.Injective π₁ → Function.Injective π₂ → Function.Injective Φ) ∧
      IsClosed (StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} :
        Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) := by
  have : FiniteDimensional ℂ B₁ := finiteDimensional_starSubalgebra_clm B₁
  have : FiniteDimensional ℂ B₂ := finiteDimensional_starSubalgebra_clm B₂
  exact exists_spatialTensor_starAlgHom_aux π₁ π₂

/-- Canonical unital `⋆`-algebra homomorphism transporting the spatial tensor product
`StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}` of two unital
`⋆`-subalgebras on finite-dimensional Hilbert spaces `H₁`, `H₂` along unital `⋆`-representations
`π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)` and `π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)`. -/
@[expose] noncomputable def spatialTensorStarAlgHom {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) :
    StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ]
      (HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂) :=
  (exists_spatialTensor_starAlgHom π₁ π₂).choose

/-- Definitional unfolding of `spatialTensorStarAlgHom π₁ π₂`. -/
theorem spatialTensorStarAlgHom_def {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) :
    spatialTensorStarAlgHom π₁ π₂ = (exists_spatialTensor_starAlgHom π₁ π₂).choose := rfl

@[simp, grind =] theorem spatialTensorStarAlgHom_apply_mapL {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂))
    {b₁ : H₁ →L[ℂ] H₁} {b₂ : H₂ →L[ℂ] H₂} (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂)
    (h : HilbertTensor.mapL b₁ b₂ ∈
      StarAlgebra.adjoin ℂ {HilbertTensor.mapL x₁ x₂ | (x₁ ∈ B₁) (x₂ ∈ B₂)}) :
    spatialTensorStarAlgHom π₁ π₂ ⟨HilbertTensor.mapL b₁ b₂, h⟩ =
      HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩) :=
  (exists_spatialTensor_starAlgHom π₁ π₂).choose_spec.1 b₁ hb₁ b₂ hb₂

/-- Characterization of `spatialTensorStarAlgHom π₁ π₂` by its values on pure tensor generators. -/
theorem spatialTensorStarAlgHom_eq_iff {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂))
    (Ψ : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ]
      (HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂)) :
    Ψ = spatialTensorStarAlgHom π₁ π₂ ↔
      ∀ (b₁ : H₁ →L[ℂ] H₁) (hb₁ : b₁ ∈ B₁) (b₂ : H₂ →L[ℂ] H₂) (hb₂ : b₂ ∈ B₂),
        Ψ ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ =
          HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩) :=
  ⟨fun h b₁ hb₁ b₂ hb₂ ↦ by rw [h, spatialTensorStarAlgHom_apply_mapL],
   fun h ↦ starAlgHom_adjoin_ext fun z ⟨b₁, hb₁, b₂, hb₂, hz⟩ ↦ by
     subst hz; rw [h b₁ hb₁ b₂ hb₂, spatialTensorStarAlgHom_apply_mapL]⟩

/-- **Existence and uniqueness of the spatial tensor-product `⋆`-homomorphism.** For any two unital
`⋆`-subalgebras `B₁`, `B₂` on finite-dimensional complex Hilbert spaces `H₁`, `H₂` and any unital
`⋆`-representations `π₁`, `π₂` on complete complex Hilbert spaces `K₁`, `K₂`, there exists a unique
unital `⋆`-algebra homomorphism `Φ` on `StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | ...}`
sending every `HilbertTensor.mapL b₁ b₂` to `HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩)`. -/
theorem existsUnique_spatialTensor_starAlgHom {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) :
    ∃! Φ : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} →⋆ₐ[ℂ]
        (HilbertTensor ℂ K₁ K₂ →L[ℂ] HilbertTensor ℂ K₁ K₂),
      ∀ (b₁ : H₁ →L[ℂ] H₁) (hb₁ : b₁ ∈ B₁) (b₂ : H₂ →L[ℂ] H₂) (hb₂ : b₂ ∈ B₂),
        Φ ⟨HilbertTensor.mapL b₁ b₂, mem_adjoin_mapL hb₁ hb₂⟩ =
          HilbertTensor.mapL (π₁ ⟨b₁, hb₁⟩) (π₂ ⟨b₂, hb₂⟩) :=
  ⟨spatialTensorStarAlgHom π₁ π₂,
    fun _ hb₁ _ hb₂ ↦ spatialTensorStarAlgHom_apply_mapL π₁ π₂ hb₁ hb₂ _,
    fun Ψ hΨ ↦ (spatialTensorStarAlgHom_eq_iff π₁ π₂ Ψ).mpr hΨ⟩

/-- When `π₁` and `π₂` are injective unital `⋆`-representations, the induced spatial tensor-product
homomorphism `spatialTensorStarAlgHom π₁ π₂` is injective. -/
theorem spatialTensorStarAlgHom_injective {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    {π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)}
    (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂) :
    Function.Injective (spatialTensorStarAlgHom π₁ π₂) :=
  (exists_spatialTensor_starAlgHom π₁ π₂).choose_spec.2.1 hπ₁ hπ₂

/-- Positivity preservation of `spatialTensorStarAlgHom π₁ π₂`: every positive operator `0 ≤ T.1`
in `StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}` maps to a positive
operator on `HilbertTensor ℂ K₁ K₂`. -/
theorem spatialTensorStarAlgHom_nonneg {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂))
    {T : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}}
    (hT : 0 ≤ T.val) :
    0 ≤ spatialTensorStarAlgHom π₁ π₂ T :=
  starSubalgebra_starAlgHom_nonneg (exists_spatialTensor_starAlgHom π₁ π₂).choose_spec.2.2
    (spatialTensorStarAlgHom π₁ π₂) hT

@[simp, grind =] theorem spatialTensorStarAlgHom_nonneg_iff {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    {π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)}
    (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂)
    (T : StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)}) :
    0 ≤ spatialTensorStarAlgHom π₁ π₂ T ↔ 0 ≤ T.val :=
  starSubalgebra_starAlgHom_nonneg_iff (exists_spatialTensor_starAlgHom π₁ π₂).choose_spec.2.2
    (spatialTensorStarAlgHom_injective hπ₁ hπ₂) T

end SpatialTensorTransport

/-! ### Section 3: Diagonal Three-Dimensional Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitnesses

/-- Unital `⋆`-algebra homomorphism embedding `Fin 3 → ℂ` as coordinatewise diagonal operators on
`EuclideanSpace ℂ (Fin 3)`. -/
@[expose] noncomputable def diagThreeStarAlgHom :
    (Fin 3 → ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun d := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap (fun i ↦ d i • ContinuousLinearMap.id ℂ ℂ) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).toContinuousLinearMap
  map_one' := by ext v i; simp
  map_mul' d₁ d₂ := by ext v i; simp [mul_assoc]
  map_zero' := by ext v i; simp
  map_add' d₁ d₂ := by ext v i; simp [add_mul]
  commutes' c := by ext v i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' d := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.eq_adjoint_iff]; intro v w
    have hfun (d' : Fin 3 → ℂ) (u : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
        ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.piMap (fun j ↦ d' j • ContinuousLinearMap.id ℂ ℂ) ∘L
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).toContinuousLinearMap) u i =
          d' i * u i := rfl
    simp only [PiLp.inner_apply, Fin.sum_univ_three, hfun, Pi.star_apply, RCLike.inner_apply,
      RCLike.star_def, map_mul, starRingEnd_self_apply]
    ring

/-- Definitional unfolding of `diagThreeStarAlgHom` on `d : Fin 3 → ℂ`. -/
theorem diagThreeStarAlgHom_def (d : Fin 3 → ℂ) :
    diagThreeStarAlgHom d =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.piMap (fun i ↦ d i • ContinuousLinearMap.id ℂ ℂ) ∘L
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).toContinuousLinearMap := rfl

@[simp, grind =] theorem diagThreeStarAlgHom_apply (d : Fin 3 → ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    diagThreeStarAlgHom d v i = d i * v i := rfl

/-- `diagThreeStarAlgHom` is injective. -/
theorem diagThreeStarAlgHom_injective : Function.Injective diagThreeStarAlgHom := by
  intro d₁ d₂ h; ext i
  have hi := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w i)
    (DFunLike.congr_fun h (EuclideanSpace.single i 1))
  simpa [EuclideanSpace.single, PiLp.single_apply] using hi

/-- The three-dimensional commutative unital `⋆`-subalgebra of diagonal bounded operators on
`EuclideanSpace ℂ (Fin 3)`. -/
@[expose] noncomputable def diagThreeStarSubalgebra :
    StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  diagThreeStarAlgHom.range

/-- Definitional unfolding of `diagThreeStarSubalgebra` as `diagThreeStarAlgHom.range`. -/
theorem diagThreeStarSubalgebra_def :
    diagThreeStarSubalgebra = diagThreeStarAlgHom.range := rfl

@[simp, grind =] theorem mem_diagThreeStarSubalgebra_iff
    {T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} :
    T ∈ diagThreeStarSubalgebra ↔
      ∃ d : Fin 3 → ℂ, ∀ (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3), T v i = d i * v i := by
  change T ∈ Set.range diagThreeStarAlgHom ↔ _
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, fun v i ↦ hd ▸ rfl⟩, fun ⟨d, hd⟩ ↦ ⟨d, ?_⟩⟩
  ext v i; exact (diagThreeStarAlgHom_apply d v i).trans (hd v i).symm

/-- Any two operators in `diagThreeStarSubalgebra` commute. -/
theorem commute_of_mem_diagThreeStarSubalgebra
    {f g : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hf : f ∈ diagThreeStarSubalgebra) (hg : g ∈ diagThreeStarSubalgebra) :
    Commute f g := by
  obtain ⟨d₁, rfl⟩ : ∃ d₁, diagThreeStarAlgHom d₁ = f := hf
  obtain ⟨d₂, rfl⟩ : ∃ d₂, diagThreeStarAlgHom d₂ = g := hg
  change diagThreeStarAlgHom d₁ * diagThreeStarAlgHom d₂ =
    diagThreeStarAlgHom d₂ * diagThreeStarAlgHom d₁
  rw [← map_mul, ← map_mul, mul_comm]

/-- `diagThreeStarSubalgebra` has complex vector-space dimension `3`. -/
theorem finrank_diagThreeStarSubalgebra : Module.finrank ℂ diagThreeStarSubalgebra = 3 := by
  let φ := diagThreeStarAlgHom.codRestrict diagThreeStarSubalgebra fun d ↦ ⟨d, rfl⟩
  let e : (Fin 3 → ℂ) ≃ₗ[ℂ] diagThreeStarSubalgebra :=
    LinearEquiv.ofBijective φ.toAlgHom.toLinearMap
      ⟨fun d₁ d₂ h ↦ diagThreeStarAlgHom_injective (congrArg Subtype.val h),
       fun ⟨T, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
  rw [← e.finrank_eq, Module.finrank_pi]; simp

/-- **Sharpness counterexample for reversed-adjoint conjugation.** On `EuclideanSpace ℂ (Fin 3)`,
the commuting pair `F = G = diagThreeStarSubalgebra` admits **no** inner product space `H_F`,
complete Hilbert space `H_G` (in particular, no finite-dimensional Hilbert spaces `H_F`, `H_G`),
and linear isometry `W : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] HilbertTensor ℂ H_F H_G` sending every
`f ∈ diagThreeStarSubalgebra` via `W ∘L f ∘L W.adjoint` into `B(H_F) ⊗ 1` and every
`g ∈ diagThreeStarSubalgebra` via `W ∘L g ∘L W.adjoint` into `1 ⊗ B(H_G)`. -/
theorem not_exists_reversed_conj_tensor_embedding_fin_three
    {H_F H_G : Type*}
    [NormedAddCommGroup H_F] [InnerProductSpace ℂ H_F]
    [NormedAddCommGroup H_G] [InnerProductSpace ℂ H_G] [CompleteSpace H_G] :
    ¬ ∃ W : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] HilbertTensor ℂ H_F H_G,
      (∀ f ∈ diagThreeStarSubalgebra, ∃ f' : H_F →L[ℂ] H_F,
        W.toContinuousLinearMap ∘L f ∘L W.toContinuousLinearMap.adjoint =
          HilbertTensor.mapL f' 1) ∧
      (∀ g ∈ diagThreeStarSubalgebra, ∃ g' : H_G →L[ℂ] H_G,
        W.toContinuousLinearMap ∘L g ∘L W.toContinuousLinearMap.adjoint =
          HilbertTensor.mapL 1 g') := by
  rintro ⟨W, hF, hG⟩
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀, EuclideanSpace.single, PiLp.single_apply] using
      congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
  have hWe₀_ne : W e₀ ≠ 0 := fun h ↦ he₀_ne (W.injective (h.trans (map_zero W).symm))
  have hx₀ : ∃ x₀ : H_F, x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hid : ContinuousLinearMap.id ℂ (HilbertTensor ℂ H_F H_G) = 0 :=
      HilbertTensor.hom_ext fun x y ↦ by simp [hall x]
    exact hWe₀_ne (DFunLike.congr_fun hid (W e₀))
  obtain ⟨x₀, hx₀_ne⟩ := hx₀
  have hinner_x₀ : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx₀_ne
  let p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    diagThreeStarAlgHom ![1, 0, 0]
  have hp_mem : p ∈ diagThreeStarSubalgebra := ⟨![1, 0, 0], rfl⟩
  obtain ⟨f', hf'⟩ := hF p hp_mem
  obtain ⟨g', hg'⟩ := hG p hp_mem
  have hslice := congrArg (HilbertTensor.leftSlice x₀ x₀) (hf'.symm.trans hg')
  rw [HilbertTensor.leftSlice_mapL, HilbertTensor.leftSlice_mapL, one_apply_eq_self] at hslice
  let c : ℂ := (⟪x₀, x₀⟫_ℂ)⁻¹ * ⟪x₀, f' x₀⟫_ℂ
  have hg'_eq : g' = c • (1 : H_G →L[ℂ] H_G) := by
    calc g' = ((⟪x₀, x₀⟫_ℂ)⁻¹ * ⟪x₀, x₀⟫_ℂ) • g' := by rw [inv_mul_cancel₀ hinner_x₀, one_smul]
      _ = (⟪x₀, x₀⟫_ℂ)⁻¹ • (⟪x₀, x₀⟫_ℂ • g') := mul_smul _ _ _
      _ = c • 1 := by rw [← hslice, smul_smul]
  have hWpW : W.toContinuousLinearMap ∘L p ∘L W.toContinuousLinearMap.adjoint = c • 1 := by
    rw [hg', hg'_eq, HilbertTensor.mapL_smul_right, HilbertTensor.mapL_one_one]
  have hp_apply : ∀ v : EuclideanSpace ℂ (Fin 3), p v = c • v := fun v ↦ by
    calc p v = W.toContinuousLinearMap.adjoint
            (W (p (W.toContinuousLinearMap.adjoint (W v)))) := by
          rw [adjoint_apply_of_linearIsometry, adjoint_apply_of_linearIsometry]
      _ = W.toContinuousLinearMap.adjoint
            ((W.toContinuousLinearMap ∘L p ∘L W.toContinuousLinearMap.adjoint) (W v)) := rfl
      _ = c • v := by
          rw [hWpW, smul_apply, one_apply_eq_self, map_smul, adjoint_apply_of_linearIsometry]
  have hc1 : (1 : ℂ) = c := by
    simpa [p, e₀, EuclideanSpace.single, PiLp.single_apply] using
      congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 0) (hp_apply e₀)
  have hc0 : (0 : ℂ) = c := by
    simpa [p, e₁, EuclideanSpace.single, PiLp.single_apply] using
      congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 1) (hp_apply e₁)
  exact one_ne_zero (hc1.trans hc0.symm)

/-- Positive contrast to `not_exists_reversed_conj_tensor_embedding_fin_three`: with the true
intertwining orientation `W^* ∘L (πF f ⊗ 1) ∘L W = f` and `W^* ∘L (1 ⊗ πG g) ∘L W = g`, the pair
`F = G = diagThreeStarSubalgebra` on `EuclideanSpace ℂ (Fin 3)` embeds via injective representations
on positive-dimensional Euclidean factors. -/
theorem exists_commuting_tensor_embedding_diagThreeStarSubalgebra :
    ∃ (dF dG : ℕ)
      (W : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)))
      (πF : diagThreeStarSubalgebra →⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin dF) →L[ℂ] EuclideanSpace ℂ (Fin dF)))
      (πG : diagThreeStarSubalgebra →⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin dG) →L[ℂ] EuclideanSpace ℂ (Fin dG))),
      0 < dF ∧ 0 < dG ∧ Function.Injective πF ∧ Function.Injective πG ∧
      (∀ f : diagThreeStarSubalgebra, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL (πF f) 1 ∘L W.toContinuousLinearMap = f.val) ∧
      (∀ g : diagThreeStarSubalgebra, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL 1 (πG g) ∘L W.toContinuousLinearMap = g.val) := by
  obtain ⟨dF, dG, W, πF, πG, hinjF, hinjG, -, -, hadjF, hadjG, hpos⟩ :=
    exists_commuting_starSubalgebra_tensor_embedding
      diagThreeStarSubalgebra diagThreeStarSubalgebra
      fun _ hf _ hg ↦ commute_of_mem_diagThreeStarSubalgebra hf hg
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 3)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      simpa [EuclideanSpace.single, PiLp.single_apply] using
        congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h⟩⟩
  obtain ⟨hdF, hdG⟩ := hpos hnt
  exact ⟨dF, dG, W, πF, πG, hdF, hdG, hinjF, hinjG, hadjF, hadjG⟩

end CounterexampleAndWitnesses

end VonNeumannAlgebra
