module

public import PaperLib.Analysis.InnerProductSpace.SchmidtDecomposition.OperatorVector

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Schmidt Decomposition, Uniqueness of Schmidt Coefficients, and Full Schmidt Rank

Singular-value Schmidt decomposition, uniqueness of positive Schmidt coefficients and Schmidt rank,
Schmidt supports, and operator/marginal characterizations of full Schmidt rank for
finite-dimensional bipartite vectors in `EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)`:

1. **Existence and uniqueness**: `exists_schmidt_decomposition` constructs
   `ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)` with `r ≤ min dA dB`, orthonormal `ξ`, `η`, and
   `α l > 0`; `schmidt_coefficients_unique`, `schmidt_coefficients_multiset_eq`, and
   `schmidt_rank_unique` prove uniqueness of `r` and of `α` up to index permutation.
2. **Schmidt supports and full Schmidt rank**: `IsFullSchmidtRank`, `supportLeft`, and
   `supportRight`, their equivalences with invertibility of `D = (opVec dA dB).symm ψ` and
   `reducedDensityLeft`/`Right`, definiteness of left/right state seminorms, and full supports,
   plus `isFullSchmidtRank_maxEntangledState`.

## Main declarations

* `InnerProductSpace.exists_schmidt_decomposition`, `InnerProductSpace.schmidt_coefficients_unique`,
  `InnerProductSpace.schmidt_coefficients_multiset_eq`, `InnerProductSpace.schmidt_rank_unique`.
* `InnerProductSpace.IsFullSchmidtRank`, `InnerProductSpace.isFullSchmidtRank_def`,
  `InnerProductSpace.isFullSchmidtRank_iff_isUnit`,
  `InnerProductSpace.isFullSchmidtRank_iff_isUnit_reducedDensityLeft_and_right`,
  `InnerProductSpace.isFullSchmidtRank_iff_isUnit_reducedDensityLeft`,
  `InnerProductSpace.isFullSchmidtRank_iff_isUnit_reducedDensityRight`,
  `InnerProductSpace.isFullSchmidtRank_iff_forall_norm_tensor_eq_zero`,
  `InnerProductSpace.isFullSchmidtRank_iff_norm_tensorLeft_eq_zero_iff`,
  `InnerProductSpace.isFullSchmidtRank_iff_tensorLeft_eq_zero_iff`.
* `InnerProductSpace.supportLeft`, `InnerProductSpace.supportRight`,
  `InnerProductSpace.supportLeft_def`, `InnerProductSpace.supportRight_def`,
  `InnerProductSpace.supportLeft_zero`, `InnerProductSpace.supportRight_zero`,
  `InnerProductSpace.mem_supportLeft_iff`, `InnerProductSpace.mem_supportRight_iff`,
  `InnerProductSpace.isFullSchmidtRank_iff_support_eq_top`,
  `InnerProductSpace.isFullSchmidtRank_maxEntangledState`.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius TensorProduct

namespace InnerProductSpace

section SchmidtDecomposition

private def conjVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (star v.ofLp)

private theorem orthonormal_conjVec {ι : Type*} {d : ℕ}
    {v : ι → EuclideanSpace ℂ (Fin d)} (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun i ↦ conjVec (v i)) := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  have hij := hv i j
  have hinner : ⟪conjVec (v i), conjVec (v j)⟫_ℂ = star ⟪v i, v j⟫_ℂ := by
    simp only [conjVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul]
    simp [mul_comm]
  rw [hinner, hij]
  split_ifs <;> simp

/-- **Schmidt decomposition** of a finite-dimensional bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}`:
there exist `r ≤ min dA dB`, orthonormal families `ξ : Fin r → EuclideanSpace ℂ (Fin dA)` and
`η : Fin r → EuclideanSpace ℂ (Fin dB)`, and strictly positive real numbers `α : Fin r → ℝ`
such that `ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)`. -/
theorem exists_schmidt_decomposition {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ∃ (r : ℕ), r ≤ min dA dB ∧
      ∃ (ξ : Fin r → EuclideanSpace ℂ (Fin dA))
        (η : Fin r → EuclideanSpace ℂ (Fin dB))
        (α : Fin r → ℝ),
        Orthonormal ℂ ξ ∧ Orthonormal ℂ η ∧ (∀ l, 0 < α l) ∧
        ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l) := by
  classical
  set D := (opVec dA dB).symm ψ
  set T : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA) := D.toEuclideanLin
  have hfinB : Module.finrank ℂ (EuclideanSpace ℂ (Fin dB)) = dB := finrank_euclideanSpace_fin
  have hfinA : Module.finrank ℂ (EuclideanSpace ℂ (Fin dA)) = dA := finrank_euclideanSpace_fin
  let s : Finset (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB)))) :=
    Finset.univ.filter fun i ↦ T.singularValues i ≠ 0
  set r := s.card
  have hr_le_B : r ≤ dB := by
    calc r = s.card := rfl
      _ ≤ Fintype.card (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB)))) :=
          Finset.card_le_univ s
      _ = dB := by simp [hfinB]
  let e : Fin r ≃ s := (s.orderIsoOfFin rfl).toEquiv
  let ξ : Fin r → EuclideanSpace ℂ (Fin dA) := fun l ↦ T.leftSingularVector (e l).val
  let η : Fin r → EuclideanSpace ℂ (Fin dB) := fun l ↦ conjVec (T.rightSingularBasis (e l).val)
  let α : Fin r → ℝ := fun l ↦ T.singularValues (e l).val
  have hξ : Orthonormal ℂ ξ := by
    have hcomp : ξ = (fun i : {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))) //
        T.singularValues i ≠ 0} ↦ T.leftSingularVector i) ∘
        fun l ↦ ⟨(e l).val, (Finset.mem_filter.mp (e l).property).2⟩ := rfl
    rw [hcomp]
    refine T.orthonormal_leftSingularVector.comp _ fun l₁ l₂ h ↦ ?_
    exact e.injective (Subtype.ext (by simpa [Subtype.ext_iff] using h))
  have hr_le_A : r ≤ dA := by
    simpa [hfinA] using hξ.linearIndependent.fintype_card_le_finrank
  refine ⟨r, le_min hr_le_A hr_le_B, ξ, η, α, hξ, ?_, ?_, ?_⟩
  · have hcomp : η = (fun i ↦ conjVec (T.rightSingularBasis i)) ∘ fun l ↦ (e l).val := rfl
    rw [hcomp]
    exact (orthonormal_conjVec T.rightSingularBasis.orthonormal).comp _
      (Subtype.coe_injective.comp e.injective)
  · intro l
    exact lt_of_le_of_ne (T.singularValues_nonneg _)
      (Finset.mem_filter.mp (e l).property).2.symm
  · have hT : T = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))),
        ((T.singularValues i : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (T.leftSingularVector i)
            (T.rightSingularBasis i)).toLinearMap :=
      T.eq_sum_singularValues_smul_rankOne
    have hD : D = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))),
        ((T.singularValues i : ℝ) : ℂ) •
          Matrix.vecMulVec (T.leftSingularVector i) (conjVec (T.rightSingularBasis i)) := by
      have hsymm := congrArg Matrix.toEuclideanLin.symm hT
      have hsymmT : Matrix.toEuclideanLin.symm T = D :=
        Matrix.toEuclideanLin.symm_apply_apply D
      rw [hsymmT, map_sum] at hsymm
      rw [hsymm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne]
      rfl
    have hψ : ψ = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))),
        ((T.singularValues i : ℝ) : ℂ) •
          (T.leftSingularVector i ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i)) := by
      have happ := congrArg (opVec dA dB) hD
      rw [LinearIsometryEquiv.apply_symm_apply, map_sum] at happ
      rw [happ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, opVec_vecMulVec]
    rw [hψ]
    symm
    calc ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)
        = ∑ i : s, ((T.singularValues i.val : ℝ) : ℂ) •
            (T.leftSingularVector i.val ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i.val)) :=
          Fintype.sum_equiv e _ _ fun l ↦ by simp [ξ, η, α]
      _ = ∑ i ∈ s, ((T.singularValues i : ℝ) : ℂ) •
            (T.leftSingularVector i ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i)) :=
          Finset.sum_coe_sort s fun i ↦ ((T.singularValues i : ℝ) : ℂ) •
            (T.leftSingularVector i ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i))
      _ = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))),
            if T.singularValues i ≠ 0 then ((T.singularValues i : ℝ) : ℂ) •
              (T.leftSingularVector i ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i)) else 0 :=
          Finset.sum_filter _ _
      _ = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin dB))),
            ((T.singularValues i : ℝ) : ℂ) •
              (T.leftSingularVector i ⊗ₜ[ℂ] conjVec (T.rightSingularBasis i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : T.singularValues i = 0 <;> simp [hi]

private theorem mul_conjTranspose_opVec_symm_tmul {dA dB : ℕ}
    (u₁ u₂ : EuclideanSpace ℂ (Fin dA)) (w₁ w₂ : EuclideanSpace ℂ (Fin dB)) :
    (opVec dA dB).symm (u₁ ⊗ₜ[ℂ] w₁) * ((opVec dA dB).symm (u₂ ⊗ₜ[ℂ] w₂))ᴴ =
      ⟪w₂, w₁⟫_ℂ • Matrix.of fun i k ↦ u₁ i * star (u₂ k) := by
  rw [opVec_symm_tmul, opVec_symm_tmul]
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul,
    Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem toEuclideanLin_outer_conj_apply {dA : ℕ}
    (u v : EuclideanSpace ℂ (Fin dA)) :
    (Matrix.of fun i k ↦ u i * star (u k)).toEuclideanLin v = ⟪u, v⟫_ℂ • u := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem toEuclideanLin_reducedDensityLeft_of_schmidt {dA dB r : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ : Fin r → EuclideanSpace ℂ (Fin dA)} {η : Fin r → EuclideanSpace ℂ (Fin dB)}
    {α : Fin r → ℝ}
    (hη : Orthonormal ℂ η)
    (hψ : ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l))
    (v : EuclideanSpace ℂ (Fin dA)) :
    (reducedDensityLeft ψ).toEuclideanLin v =
      ∑ l : Fin r, ((α l ^ 2 : ℝ) : ℂ) • ⟪ξ l, v⟫_ℂ • ξ l := by
  have hD : (opVec dA dB).symm ψ =
      ∑ l : Fin r, (α l : ℂ) • (opVec dA dB).symm (ξ l ⊗ₜ[ℂ] η l) := by
    rw [hψ, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _
  have hρ : reducedDensityLeft ψ =
      ∑ l : Fin r, ((α l ^ 2 : ℝ) : ℂ) • Matrix.of fun i k ↦ ξ l i * star (ξ l k) := by
    rw [reducedDensityLeft_def, hD, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        mul_conjTranspose_opVec_symm_tmul, orthonormal_iff_ite.mp hη l l]
      ext i k
      simp [sq, mul_assoc]
    · intro l' _ hl'
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        mul_conjTranspose_opVec_symm_tmul, orthonormal_iff_ite.mp hη l' l,
        ite_eq_right_iff.mpr (fun h ↦ (hl' h).elim), zero_smul, smul_zero, smul_zero]
    · simp
  rw [hρ, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outer_conj_apply]

private theorem schmidt_filter_norm_sq_sum {dA dB r₁ r₂ : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ₁ : Fin r₁ → EuclideanSpace ℂ (Fin dA)} {η₁ : Fin r₁ → EuclideanSpace ℂ (Fin dB)}
    {α₁ : Fin r₁ → ℝ}
    {ξ₂ : Fin r₂ → EuclideanSpace ℂ (Fin dA)} {η₂ : Fin r₂ → EuclideanSpace ℂ (Fin dB)}
    {α₂ : Fin r₂ → ℝ}
    (hξ₁ : Orthonormal ℂ ξ₁) (hη₁ : Orthonormal ℂ η₁)
    (hψ₁ : ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l))
    (hξ₂ : Orthonormal ℂ ξ₂) (hη₂ : Orthonormal ℂ η₂) (hα₂ : ∀ m, 0 < α₂ m)
    (hψ₂ : ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m))
    {t : ℝ} (ht : 0 < t) {l₀ : Fin r₁} (hl₀ : α₁ l₀ = t) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t), ‖⟪ξ₂ m, ξ₁ l₀⟫_ℂ‖ ^ 2 = 1 := by
  have heig₁ : (reducedDensityLeft ψ).toEuclideanLin (ξ₁ l₀) = ((t ^ 2 : ℝ) : ℂ) • ξ₁ l₀ := by
    rw [toEuclideanLin_reducedDensityLeft_of_schmidt hη₁ hψ₁, Finset.sum_eq_single l₀]
    · rw [orthonormal_iff_ite.mp hξ₁ l₀ l₀, hl₀]
      simp
    · intro l _ hl
      rw [orthonormal_iff_ite.mp hξ₁ l l₀,
        ite_eq_right_iff.mpr (fun h ↦ (hl h).elim), zero_smul, smul_zero]
    · simp
  have heig : ∑ m : Fin r₂, ((α₂ m ^ 2 : ℝ) : ℂ) • ⟪ξ₂ m, ξ₁ l₀⟫_ℂ • ξ₂ m =
      ((t ^ 2 : ℝ) : ℂ) • ξ₁ l₀ := by
    rw [← toEuclideanLin_reducedDensityLeft_of_schmidt hη₂ hψ₂, heig₁]
  have horth : ∀ m : Fin r₂, α₂ m ≠ t → ⟪ξ₂ m, ξ₁ l₀⟫_ℂ = 0 := by
    intro m hm
    have hproj := congrArg (fun w ↦ ⟪ξ₂ m, w⟫_ℂ) heig
    rw [inner_sum, Finset.sum_eq_single m] at hproj
    · rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp hξ₂ m m,
        inner_smul_right] at hproj
      simp only [↓reduceIte, mul_one] at hproj
      have hsub : (((α₂ m ^ 2 : ℝ) : ℂ) - ((t ^ 2 : ℝ) : ℂ)) * ⟪ξ₂ m, ξ₁ l₀⟫_ℂ = 0 := by
        linear_combination hproj
      have hsq_ne : α₂ m ^ 2 ≠ t ^ 2 := fun hsq ↦ hm <| by
        have hsqrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (hα₂ m).le, Real.sqrt_sq ht.le] at hsqrt
      exact (mul_eq_zero.mp hsub).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hsq_ne))
    · intro m' _ hm'
      rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp hξ₂ m m',
        ite_eq_right_iff.mpr (fun h ↦ (hm' h.symm).elim), mul_zero, mul_zero]
    · simp
  have hfilter : ((t ^ 2 : ℝ) : ℂ) •
      ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t), ⟪ξ₂ m, ξ₁ l₀⟫_ℂ • ξ₂ m =
      ((t ^ 2 : ℝ) : ℂ) • ξ₁ l₀ := by
    rw [Finset.smul_sum, ← heig, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : α₂ m = t
    · simp [hm]
    · simp [hm, horth m hm]
  have hexp : ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t), ⟪ξ₂ m, ξ₁ l₀⟫_ℂ • ξ₂ m =
      ξ₁ l₀ :=
    smul_right_injective _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ht.ne')) hfilter
  have hnormC : ((∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t),
      ‖⟪ξ₂ m, ξ₁ l₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h1 := congrArg (fun w ↦ ⟪ξ₁ l₀, w⟫_ℂ) hexp
    rw [orthonormal_iff_ite.mp hξ₁ l₀ l₀, inner_sum] at h1
    simp only [↓reduceIte] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (ξ₁ l₀) (ξ₂ m), mul_comm,
      Complex.normSq_eq_conj_mul_self.symm, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective hnormC

private theorem schmidt_card_filter_eq {dA dB r₁ r₂ : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ₁ : Fin r₁ → EuclideanSpace ℂ (Fin dA)} {η₁ : Fin r₁ → EuclideanSpace ℂ (Fin dB)}
    {α₁ : Fin r₁ → ℝ}
    {ξ₂ : Fin r₂ → EuclideanSpace ℂ (Fin dA)} {η₂ : Fin r₂ → EuclideanSpace ℂ (Fin dB)}
    {α₂ : Fin r₂ → ℝ}
    (hξ₁ : Orthonormal ℂ ξ₁) (hη₁ : Orthonormal ℂ η₁) (hα₁ : ∀ l, 0 < α₁ l)
    (hψ₁ : ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l))
    (hξ₂ : Orthonormal ℂ ξ₂) (hη₂ : Orthonormal ℂ η₂) (hα₂ : ∀ m, 0 < α₂ m)
    (hψ₂ : ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m)) (t : ℝ) :
    (Finset.univ.filter fun l : Fin r₁ ↦ α₁ l = t).card =
      (Finset.univ.filter fun m : Fin r₂ ↦ α₂ m = t).card := by
  by_cases ht : 0 < t
  · have hsum : (((Finset.univ.filter fun l : Fin r₁ ↦ α₁ l = t).card : ℕ) : ℝ) =
        (((Finset.univ.filter fun m : Fin r₂ ↦ α₂ m = t).card : ℕ) : ℝ) := by
      calc (((Finset.univ.filter fun l : Fin r₁ ↦ α₁ l = t).card : ℕ) : ℝ)
          = ∑ l ∈ Finset.univ.filter (fun l : Fin r₁ ↦ α₁ l = t), (1 : ℝ) := by simp
        _ = ∑ l ∈ Finset.univ.filter (fun l : Fin r₁ ↦ α₁ l = t),
              ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t), ‖⟪ξ₂ m, ξ₁ l⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun l hl ↦ (schmidt_filter_norm_sq_sum hξ₁ hη₁ hψ₁ hξ₂ hη₂ hα₂
              hψ₂ ht (Finset.mem_filter.mp hl).2).symm
        _ = ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t),
              ∑ l ∈ Finset.univ.filter (fun l : Fin r₁ ↦ α₁ l = t), ‖⟪ξ₁ l, ξ₂ m⟫_ℂ‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦
              Finset.sum_congr rfl fun l _ ↦ by rw [norm_inner_symm]
        _ = ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ ↦ α₂ m = t), (1 : ℝ) :=
            Finset.sum_congr rfl fun m hm ↦ schmidt_filter_norm_sq_sum hξ₂ hη₂ hψ₂ hξ₁ hη₁ hα₁
              hψ₁ ht (Finset.mem_filter.mp hm).2
        _ = (((Finset.univ.filter fun m : Fin r₂ ↦ α₂ m = t).card : ℕ) : ℝ) := by simp
    exact Nat.cast_injective hsum
  · rw [Finset.filter_eq_empty_iff.mpr fun l _ hl ↦ ht (by rw [← hl]; exact hα₁ l),
      Finset.filter_eq_empty_iff.mpr fun m _ hm ↦ ht (by rw [← hm]; exact hα₂ m)]
    rfl

/-- **Uniqueness of positive Schmidt coefficients up to permutation**: any two positive Schmidt
decompositions of the same bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}` have the same positive
coefficients up to an index equivalence `σ : Fin r₁ ≃ Fin r₂`. -/
theorem schmidt_coefficients_unique {dA dB r₁ r₂ : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ₁ : Fin r₁ → EuclideanSpace ℂ (Fin dA)} {η₁ : Fin r₁ → EuclideanSpace ℂ (Fin dB)}
    {α₁ : Fin r₁ → ℝ}
    {ξ₂ : Fin r₂ → EuclideanSpace ℂ (Fin dA)} {η₂ : Fin r₂ → EuclideanSpace ℂ (Fin dB)}
    {α₂ : Fin r₂ → ℝ}
    (hξ₁ : Orthonormal ℂ ξ₁) (hη₁ : Orthonormal ℂ η₁) (hα₁ : ∀ l, 0 < α₁ l)
    (hψ₁ : ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l))
    (hξ₂ : Orthonormal ℂ ξ₂) (hη₂ : Orthonormal ℂ η₂) (hα₂ : ∀ m, 0 < α₂ m)
    (hψ₂ : ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m)) :
    ∃ σ : Fin r₁ ≃ Fin r₂, ∀ l, α₂ (σ l) = α₁ l := by
  classical
  have hcard : ∀ t : ℝ, Fintype.card {l : Fin r₁ // α₁ l = t} =
      Fintype.card {m : Fin r₂ // α₂ m = t} := fun t ↦ by
    simp only [Fintype.card_subtype]
    exact schmidt_card_filter_eq hξ₁ hη₁ hα₁ hψ₁ hξ₂ hη₂ hα₂ hψ₂ t
  let e : ∀ t : ℝ, {l : Fin r₁ // α₁ l = t} ≃ {m : Fin r₂ // α₂ m = t} :=
    fun t ↦ Fintype.equivOfCardEq (hcard t)
  exact ⟨(Equiv.sigmaFiberEquiv α₁).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv α₂)), fun l ↦ (e (α₁ l) ⟨l,
      rfl⟩).property⟩

/-- **Multiset uniqueness of positive Schmidt coefficients**: any two positive Schmidt
decompositions of `ψ` yield identical multisets of Schmidt coefficients. -/
theorem schmidt_coefficients_multiset_eq {dA dB r₁ r₂ : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ₁ : Fin r₁ → EuclideanSpace ℂ (Fin dA)} {η₁ : Fin r₁ → EuclideanSpace ℂ (Fin dB)}
    {α₁ : Fin r₁ → ℝ}
    {ξ₂ : Fin r₂ → EuclideanSpace ℂ (Fin dA)} {η₂ : Fin r₂ → EuclideanSpace ℂ (Fin dB)}
    {α₂ : Fin r₂ → ℝ}
    (hξ₁ : Orthonormal ℂ ξ₁) (hη₁ : Orthonormal ℂ η₁) (hα₁ : ∀ l, 0 < α₁ l)
    (hψ₁ : ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l))
    (hξ₂ : Orthonormal ℂ ξ₂) (hη₂ : Orthonormal ℂ η₂) (hα₂ : ∀ m, 0 < α₂ m)
    (hψ₂ : ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m)) :
    Multiset.map α₁ Finset.univ.val = Multiset.map α₂ Finset.univ.val := by
  obtain ⟨σ, hσ⟩ := schmidt_coefficients_unique hξ₁ hη₁ hα₁ hψ₁ hξ₂ hη₂ hα₂ hψ₂
  have huniv : Finset.univ.val.map σ = (Finset.univ : Finset (Fin r₂)).val := by
    simp
  rw [← huniv, Multiset.map_map]
  congr 1
  exact funext fun l ↦ (hσ l).symm

/-- **Uniqueness of Schmidt rank**: any two positive Schmidt decompositions of `ψ` have equal
index cardinality `r₁ = r₂`. -/
theorem schmidt_rank_unique {dA dB r₁ r₂ : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)}
    {ξ₁ : Fin r₁ → EuclideanSpace ℂ (Fin dA)} {η₁ : Fin r₁ → EuclideanSpace ℂ (Fin dB)}
    {α₁ : Fin r₁ → ℝ}
    {ξ₂ : Fin r₂ → EuclideanSpace ℂ (Fin dA)} {η₂ : Fin r₂ → EuclideanSpace ℂ (Fin dB)}
    {α₂ : Fin r₂ → ℝ}
    (hξ₁ : Orthonormal ℂ ξ₁) (hη₁ : Orthonormal ℂ η₁) (hα₁ : ∀ l, 0 < α₁ l)
    (hψ₁ : ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l))
    (hξ₂ : Orthonormal ℂ ξ₂) (hη₂ : Orthonormal ℂ η₂) (hα₂ : ∀ m, 0 < α₂ m)
    (hψ₂ : ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m)) :
    r₁ = r₂ := by
  obtain ⟨σ, _⟩ := schmidt_coefficients_unique hξ₁ hη₁ hα₁ hψ₁ hξ₂ hη₂ hα₂ hψ₂
  simpa using Fintype.card_congr σ

/-- Predicate asserting that a bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}` has **full Schmidt rank**,
meaning `dA = dB` and the matrix `(opVec dA dB).symm ψ` induces a linear map of full rank `dA`. -/
def IsFullSchmidtRank {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) : Prop :=
  dA = dB ∧ LinearMap.rank ((opVec dA dB).symm ψ).toEuclideanLin = dA

/-- Definitional unfolding of `IsFullSchmidtRank`. -/
theorem isFullSchmidtRank_def {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    IsFullSchmidtRank ψ =
      (dA = dB ∧ LinearMap.rank ((opVec dA dB).symm ψ).toEuclideanLin = dA) := by
  rfl

private theorem isUnit_matrix_iff_bijective_toEuclideanLin {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℂ) :
    IsUnit D ↔ Function.Bijective D.toEuclideanLin := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Function.RightInverse (u.inv : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin
        (u : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin := fun y ↦ by
      have h := LinearMap.congr_fun
        (Matrix.toLpLin_mul_same 2 (u : Matrix (Fin d) (Fin d) ℂ) u.inv) y
      simpa [u.val_inv] using h.symm
    have h2 : Function.LeftInverse (u.inv : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin
        (u : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin := fun x ↦ by
      have h := LinearMap.congr_fun
        (Matrix.toLpLin_mul_same 2 u.inv (u : Matrix (Fin d) (Fin d) ℂ)) x
      simpa [u.inv_val] using h.symm
    exact ⟨h2.injective, h1.surjective⟩
  · intro hbij
    let e := LinearEquiv.ofBijective D.toEuclideanLin hbij
    let E := Matrix.toEuclideanLin.symm e.symm.toLinearMap
    have hDE : D * E = 1 := Matrix.toEuclideanLin.injective <| by
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
      refine LinearMap.ext fun x ↦ ?_
      change D.toEuclideanLin (Matrix.toEuclideanLin E x) = x
      rw [Matrix.toEuclideanLin.apply_symm_apply]; exact e.apply_symm_apply x
    have hED : E * D = 1 := Matrix.toEuclideanLin.injective <| by
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
      refine LinearMap.ext fun x ↦ ?_
      change Matrix.toEuclideanLin E (D.toEuclideanLin x) = x
      rw [Matrix.toEuclideanLin.apply_symm_apply]; exact e.symm_apply_apply x
    exact ⟨⟨D, E, hDE, hED⟩, rfl⟩

private theorem bijective_toEuclideanLin_iff {dA dB : ℕ}
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    Function.Bijective D.toEuclideanLin ↔
      dA = dB ∧ LinearMap.rank D.toEuclideanLin = dA := by
  have hfinB : Module.finrank ℂ (EuclideanSpace ℂ (Fin dB)) = dB := finrank_euclideanSpace_fin
  have hfinA : Module.finrank ℂ (EuclideanSpace ℂ (Fin dA)) = dA := finrank_euclideanSpace_fin
  constructor
  · intro hbij
    have heq : dB = dA := by
      simpa [hfinA, hfinB] using (LinearEquiv.ofBijective D.toEuclideanLin hbij).finrank_eq
    refine ⟨heq.symm, ?_⟩
    rw [LinearMap.rank, LinearMap.range_eq_top.mpr hbij.2, rank_top, ← Module.finrank_eq_rank,
      hfinA]
  · rintro ⟨rfl, hrank⟩
    have hcard : (Module.finrank ℂ (LinearMap.range D.toEuclideanLin) : Cardinal) = dA :=
      (Module.finrank_eq_rank _ _).trans hrank
    have hsurj : Function.Surjective D.toEuclideanLin :=
      LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <|
        (Nat.cast_injective hcard).trans hfinA.symm
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfinB.trans hfinA.symm)).mpr hsurj, hsurj⟩

/-- For square dimension `d`, `ψ` has full Schmidt rank iff `(opVec d d).symm ψ` is an
invertible matrix. -/
theorem isFullSchmidtRank_iff_isUnit {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFullSchmidtRank ψ ↔ IsUnit ((opVec d d).symm ψ) := by
  rw [isFullSchmidtRank_def, isUnit_matrix_iff_bijective_toEuclideanLin,
    bijective_toEuclideanLin_iff]

private theorem isUnit_mul_conjTranspose_self_iff_surjective {dA dB : ℕ}
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    IsUnit (D * Dᴴ) ↔ Function.Surjective D.toEuclideanLin := by
  rw [isUnit_matrix_iff_bijective_toEuclideanLin]
  have hcomp : (D * Dᴴ).toEuclideanLin = D.toEuclideanLin ∘ₗ Dᴴ.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 D Dᴴ
  have hbij_inj : Function.Bijective (D.toEuclideanLin ∘ₗ Dᴴ.toEuclideanLin) ↔
      Function.Injective (D.toEuclideanLin ∘ₗ Dᴴ.toEuclideanLin) :=
    ⟨fun h ↦ h.1, fun hinj ↦
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩⟩
  rw [hcomp, hbij_inj]
  have hadj : Dᴴ.toEuclideanLin = D.toEuclideanLin.adjoint :=
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint D
  have hinj_iff : Function.Injective (D.toEuclideanLin ∘ₗ Dᴴ.toEuclideanLin) ↔
      Function.Injective Dᴴ.toEuclideanLin := by
    refine ⟨fun hinj x y hxy ↦ hinj (by simp [hxy]), fun hinj ↦ ?_⟩
    rw [injective_iff_map_eq_zero] at hinj ⊢
    intro x hx; apply hinj
    rw [← inner_self_eq_zero (𝕜 := ℂ), hadj, LinearMap.adjoint_inner_right, ← hadj,
      ← LinearMap.comp_apply, hx, inner_zero_left]
  have hker : (LinearMap.adjoint D.toEuclideanLin).ker =
      (LinearMap.range D.toEuclideanLin)ᗮ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun h y ↦ (LinearMap.adjoint_inner_right D.toEuclideanLin y x).symm.trans
      (by rw [h, inner_zero_right]), fun h ↦
      ext_inner_left ℂ fun y ↦ by rw [LinearMap.adjoint_inner_right, h y, inner_zero_right]⟩
  rw [hinj_iff, hadj, ← LinearMap.ker_eq_bot, hker,
    Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]

private theorem surjective_adjoint_iff_injective {dA dB : ℕ}
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    Function.Surjective Dᴴ.toEuclideanLin ↔ Function.Injective D.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.range_eq_top,
    ← Submodule.orthogonal_eq_bot_iff]
  have hker : (LinearMap.range D.toEuclideanLin.adjoint)ᗮ = LinearMap.ker D.toEuclideanLin := by
    ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.adjoint_inner_left, LinearMap.mem_ker]
    exact ⟨fun h ↦ ext_inner_left ℂ fun y ↦ (h y).trans (inner_zero_right y).symm,
      fun h y ↦ by rw [h, inner_zero_right]⟩
  rw [hker, LinearMap.ker_eq_bot]

private theorem isUnit_transpose_mul_map_conj_self_iff_injective {dA dB : ℕ}
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    IsUnit (Dᵀ * D.map (starRingEnd ℂ)) ↔ Function.Injective D.toEuclideanLin := by
  have hT : Dᵀ * D.map (starRingEnd ℂ) = (Dᴴ * D)ᵀ := by rw [Matrix.transpose_mul]; rfl
  have htr : ∀ {M : Matrix (Fin dB) (Fin dB) ℂ}, IsUnit M → IsUnit Mᵀ := by
    rintro M ⟨u, rfl⟩
    exact ⟨⟨(u : Matrix (Fin dB) (Fin dB) ℂ)ᵀ, (u.inv)ᵀ,
      by rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]⟩, rfl⟩
  have hunitT : IsUnit ((Dᴴ * D)ᵀ) ↔ IsUnit (Dᴴ * D) :=
    ⟨fun h ↦ Matrix.transpose_transpose (Dᴴ * D) ▸ htr h, htr⟩
  have hsurj := isUnit_mul_conjTranspose_self_iff_surjective Dᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hsurj
  rw [hT, hunitT, hsurj, surjective_adjoint_iff_injective]

/-- A bipartite vector `ψ` has full Schmidt rank iff both `reducedDensityLeft ψ` and
`reducedDensityRight ψ` are invertible matrices. -/
theorem isFullSchmidtRank_iff_isUnit_reducedDensityLeft_and_right {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    IsFullSchmidtRank ψ ↔
      IsUnit (reducedDensityLeft ψ) ∧ IsUnit (reducedDensityRight ψ) := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff, reducedDensityLeft_def,
    reducedDensityRight_def, isUnit_mul_conjTranspose_self_iff_surjective,
    isUnit_transpose_mul_map_conj_self_iff_injective]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- For square dimension `d`, `ψ` has full Schmidt rank iff `reducedDensityLeft ψ` is
invertible. -/
theorem isFullSchmidtRank_iff_isUnit_reducedDensityLeft {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFullSchmidtRank ψ ↔ IsUnit (reducedDensityLeft ψ) := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff, reducedDensityLeft_def,
    isUnit_mul_conjTranspose_self_iff_surjective]
  exact ⟨fun h ↦ h.2, fun hsurj ↦
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩⟩

/-- For square dimension `d`, `ψ` has full Schmidt rank iff `reducedDensityRight ψ` is
invertible. -/
theorem isFullSchmidtRank_iff_isUnit_reducedDensityRight {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFullSchmidtRank ψ ↔ IsUnit (reducedDensityRight ψ) := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff, reducedDensityRight_def,
    isUnit_transpose_mul_map_conj_self_iff_injective]
  exact ⟨fun h ↦ h.1, fun hinj ↦
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩⟩

private theorem forall_comp_eq_zero_iff_surjective {m n : ℕ}
    (T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.toEuclideanLin ∘ₗ T = 0 → X = 0) ↔
      Function.Surjective T := by
  constructor
  · intro h
    by_contra hnsurj
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff] at hnsurj
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnsurj
    let X : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ v v).toLinearMap
    have hXT : X.toEuclideanLin ∘ₗ T = 0 := by
      apply LinearMap.ext fun y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Matrix.toEuclideanLin.apply_symm_apply]
      change ⟪v, T y⟫_ℂ • v = 0
      rw [← inner_conj_symm, hv_mem _ ⟨y, rfl⟩, map_zero, zero_smul]
    have hXv : X.toEuclideanLin v = 0 := by simp [h X hXT]
    rw [Matrix.toEuclideanLin.apply_symm_apply] at hXv
    change ⟪v, v⟫_ℂ • v = 0 at hXv
    rcases smul_eq_zero.mp hXv with hvv | hv
    · exact hv0 (inner_self_eq_zero.mp hvv)
    · exact hv0 hv
  · intro hsurj X hXT
    apply Matrix.toEuclideanLin.injective
    rw [map_zero]
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact LinearMap.congr_fun hXT x

private theorem surjective_transpose_iff_injective {dA dB : ℕ}
    (D : Matrix (Fin dA) (Fin dB) ℂ) :
    Function.Surjective Dᵀ.toEuclideanLin ↔ Function.Injective D.toEuclideanLin := by
  rw [← surjective_adjoint_iff_injective]
  constructor <;> intro hsurj y <;> obtain ⟨x, hx⟩ := hsurj (conjVec y) <;>
    refine ⟨conjVec x, ?_⟩ <;> ext i <;>
    simpa [conjVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrArg (fun v : EuclideanSpace ℂ (Fin dB) ↦ star (v i)) hx

private theorem forall_tensorLeft_eq_zero_iff_surjective {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (∀ X : Matrix (Fin dA) (Fin dA) ℂ,
      ‖(TensorProduct.map X.toEuclideanLin LinearMap.id) ψ‖ = 0 → X = 0) ↔
      Function.Surjective ((opVec dA dB).symm ψ).toEuclideanLin := by
  set D := (opVec dA dB).symm ψ
  have hid : (LinearMap.id : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dB)) =
      (1 : Matrix (Fin dB) (Fin dB) ℂ).toEuclideanLin := by simp [Matrix.toEuclideanLin]
  have hzero (X : Matrix (Fin dA) (Fin dA) ℂ) :
      ‖(TensorProduct.map X.toEuclideanLin LinearMap.id) ψ‖ = 0 ↔
        X.toEuclideanLin ∘ₗ D.toEuclideanLin = 0 := by
    rw [norm_eq_zero, hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp only [Matrix.transpose_one, Matrix.mul_one]
    rw [LinearIsometryEquiv.map_eq_zero_iff, ← Matrix.toEuclideanLin.map_eq_zero_iff,
      Matrix.toLpLin_mul 2 2 2]
  simp_rw [hzero]
  exact forall_comp_eq_zero_iff_surjective D.toEuclideanLin

private theorem forall_tensorRight_eq_zero_iff_injective {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    (∀ Y : Matrix (Fin dB) (Fin dB) ℂ,
      ‖(TensorProduct.map LinearMap.id Y.toEuclideanLin) ψ‖ = 0 → Y = 0) ↔
      Function.Injective ((opVec dA dB).symm ψ).toEuclideanLin := by
  set D := (opVec dA dB).symm ψ
  have hid : (LinearMap.id : EuclideanSpace ℂ (Fin dA) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA)) =
      (1 : Matrix (Fin dA) (Fin dA) ℂ).toEuclideanLin := by simp [Matrix.toEuclideanLin]
  have hzero (Y : Matrix (Fin dB) (Fin dB) ℂ) :
      ‖(TensorProduct.map LinearMap.id Y.toEuclideanLin) ψ‖ = 0 ↔
        Y.toEuclideanLin ∘ₗ Dᵀ.toEuclideanLin = 0 := by
    rw [norm_eq_zero, hid, ← (opVec dA dB).apply_symm_apply ψ, tensor_opVec]
    simp only [Matrix.one_mul]
    rw [LinearIsometryEquiv.map_eq_zero_iff]
    have hT : (opVec dA dB).symm ψ * Yᵀ = 0 ↔ Y * Dᵀ = 0 :=
      ⟨fun h ↦ by simpa [D] using congrArg Matrix.transpose h,
       fun h ↦ by simpa [D] using congrArg Matrix.transpose h⟩
    rw [hT, ← Matrix.toEuclideanLin.map_eq_zero_iff, Matrix.toLpLin_mul 2 2 2]
  simp_rw [hzero]
  rw [forall_comp_eq_zero_iff_surjective Dᵀ.toEuclideanLin, surjective_transpose_iff_injective]

/-- A bipartite vector `ψ` has full Schmidt rank iff both left and right state seminorms
`X ↦ ‖(X ⊗ 1) ψ‖` and `Y ↦ ‖(1 ⊗ Y) ψ‖` are definite. -/
theorem isFullSchmidtRank_iff_forall_norm_tensor_eq_zero {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    IsFullSchmidtRank ψ ↔
      (∀ X : Matrix (Fin dA) (Fin dA) ℂ,
        ‖(TensorProduct.map X.toEuclideanLin LinearMap.id) ψ‖ = 0 → X = 0) ∧
      (∀ Y : Matrix (Fin dB) (Fin dB) ℂ,
        ‖(TensorProduct.map LinearMap.id Y.toEuclideanLin) ψ‖ = 0 → Y = 0) := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff,
    forall_tensorLeft_eq_zero_iff_surjective, forall_tensorRight_eq_zero_iff_injective]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- For square dimension `d`, `ψ` has full Schmidt rank iff `X ↦ ‖(X ⊗ 1) ψ‖` is definite. -/
theorem isFullSchmidtRank_iff_norm_tensorLeft_eq_zero_iff {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFullSchmidtRank ψ ↔
      ∀ X : Matrix (Fin d) (Fin d) ℂ,
        ‖(TensorProduct.map X.toEuclideanLin LinearMap.id) ψ‖ = 0 → X = 0 := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff,
    forall_tensorLeft_eq_zero_iff_surjective]
  exact ⟨fun h ↦ h.2, fun hsurj ↦
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩⟩

/-- Continuous-linear-map definiteness characterization of full Schmidt rank for square
dimension `d`. -/
theorem isFullSchmidtRank_iff_tensorLeft_eq_zero_iff {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFullSchmidtRank ψ ↔
      ∀ X : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d),
        TensorProduct.mapL X (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) ψ = 0 →
          X = 0 := by
  rw [isFullSchmidtRank_iff_norm_tensorLeft_eq_zero_iff]
  constructor
  · intro h X hX
    let XM := Matrix.toEuclideanLin.symm X.toLinearMap
    have hXM : XM.toEuclideanLin.toContinuousLinearMap = X := by ext x i; simp [XM]
    have hnorm : ‖(TensorProduct.map XM.toEuclideanLin LinearMap.id) ψ‖ = 0 := by
      rw [norm_eq_zero, ← hX, TensorProduct.mapL_apply, ← hXM]
      rfl
    rw [← hXM, h XM hnorm, map_zero, map_zero]
  · intro h X hX
    have hCLM : TensorProduct.mapL X.toEuclideanLin.toContinuousLinearMap
        (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) ψ = 0 := by
      rw [TensorProduct.mapL_apply]
      exact norm_eq_zero.mp hX
    have h0 := h X.toEuclideanLin.toContinuousLinearMap hCLM
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    have h0x := DFunLike.congr_fun h0 x
    simp only [LinearMap.coe_toContinuousLinearMap', zero_apply] at h0x
    rw [h0x, map_zero, LinearMap.zero_apply]

/-- Left Schmidt support `supp_A(ψ)`: the column space of `(opVec dA dB).symm ψ`. -/
def supportLeft {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin dA)) :=
  LinearMap.range ((opVec dA dB).symm ψ).toEuclideanLin

/-- Right Schmidt support `supp_B(ψ)`: the column space of `((opVec dA dB).symm ψ)ᵀ`. -/
def supportRight {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin dB)) :=
  LinearMap.range ((opVec dA dB).symm ψ)ᵀ.toEuclideanLin

/-- Definitional unfolding of `supportLeft`. -/
theorem supportLeft_def {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    supportLeft ψ = LinearMap.range ((opVec dA dB).symm ψ).toEuclideanLin := by
  rfl

/-- Definitional unfolding of `supportRight`. -/
theorem supportRight_def {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    supportRight ψ = LinearMap.range ((opVec dA dB).symm ψ)ᵀ.toEuclideanLin := by
  rfl

/-- The left Schmidt support of the zero vector is `⊥`. -/
@[simp]
theorem supportLeft_zero (dA dB : ℕ) :
    supportLeft (0 : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) = ⊥ := by
  rw [supportLeft_def, map_zero, map_zero, LinearMap.range_zero]

/-- The right Schmidt support of the zero vector is `⊥`. -/
@[simp]
theorem supportRight_zero (dA dB : ℕ) :
    supportRight (0 : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) = ⊥ := by
  rw [supportRight_def, map_zero, Matrix.transpose_zero, map_zero, LinearMap.range_zero]

/-- Membership criterion for `supportLeft ψ`. -/
theorem mem_supportLeft_iff {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB))
    (v : EuclideanSpace ℂ (Fin dA)) :
    v ∈ supportLeft ψ ↔
      ∃ w : EuclideanSpace ℂ (Fin dB), ((opVec dA dB).symm ψ).toEuclideanLin w = v := by
  rw [supportLeft_def, LinearMap.mem_range]

/-- Membership criterion for `supportRight ψ`. -/
theorem mem_supportRight_iff {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB))
    (w : EuclideanSpace ℂ (Fin dB)) :
    w ∈ supportRight ψ ↔
      ∃ v : EuclideanSpace ℂ (Fin dA), ((opVec dA dB).symm ψ)ᵀ.toEuclideanLin v = w := by
  rw [supportRight_def, LinearMap.mem_range]

/-- A bipartite vector `ψ` has full Schmidt rank iff both `supportLeft ψ` and `supportRight ψ`
are the whole space. -/
theorem isFullSchmidtRank_iff_support_eq_top {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin dB)) :
    IsFullSchmidtRank ψ ↔ supportLeft ψ = ⊤ ∧ supportRight ψ = ⊤ := by
  rw [isFullSchmidtRank_def, ← bijective_toEuclideanLin_iff, supportLeft_def, supportRight_def,
    LinearMap.range_eq_top, LinearMap.range_eq_top, surjective_transpose_iff_injective]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- `maxEntangledState d` has full Schmidt rank for every `d : ℕ`. -/
@[simp]
theorem isFullSchmidtRank_maxEntangledState (d : ℕ) :
    IsFullSchmidtRank (maxEntangledState d) := by
  rw [isFullSchmidtRank_iff_isUnit, opVec_symm_maxEntangledState]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨⟨0, 0, ?_, ?_⟩, ?_⟩ <;> ext i <;> exact Fin.elim0 i
  · have hsqrt : (Real.sqrt d : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    refine ⟨⟨(1 / (Real.sqrt d : ℂ)) • 1, (Real.sqrt d : ℂ) • 1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, one_div_mul_cancel hsqrt,
        one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_one_div_cancel hsqrt,
        one_smul]

end SchmidtDecomposition

end InnerProductSpace
