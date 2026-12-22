module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Orthogonal Eigenspace Projections and Spectral Exponential Expansion

For a Hermitian matrix `A : Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) on a finite index type
`n`, this module constructs the finite set of distinct real eigenvalues `hA.eigenvalueFinset` and
the family of pairwise orthogonal eigenspace projections `hA.eigenvalueProj μ` (`μ : ℝ`) obtained
by summing rank-one outer products `vecMulVec vᵢ (star vᵢ)` over the orthonormal eigenbasis
vectors `vᵢ = (hA.eigenvectorBasis i).ofLp` with `hA.eigenvalues i = μ`.

Grouping the unitary diagonalization `A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ`
fiberwise over `hA.eigenvalueFinset` yields the projection-valued resolution of the identity
`∑ μ ∈ hA.eigenvalueFinset, hA.eigenvalueProj μ = 1`, the spectral decomposition
`∑ μ ∈ hA.eigenvalueFinset, (μ : 𝕜) • hA.eigenvalueProj μ = A`, and the spectral expansion of the
scaled matrix exponential `NormedSpace.exp (c • A)` as
`∑ μ ∈ hA.eigenvalueFinset, NormedSpace.exp (c * (μ : 𝕜)) • hA.eigenvalueProj μ` under standard
Lean axioms.

## Main declarations

- **Distinct-eigenvalue finset**: `Matrix.IsHermitian.eigenvalueFinset`,
  `Matrix.IsHermitian.eigenvalueFinset_def`, `Matrix.IsHermitian.mem_eigenvalueFinset_iff`,
  `Matrix.IsHermitian.eigenvalues_mem_eigenvalueFinset`,
  `Matrix.IsHermitian.eigenvalueFinset_nonempty`, `Matrix.IsHermitian.card_eigenvalueFinset_pos`,
  `Matrix.IsHermitian.card_eigenvalueFinset_le_card`,
  `Matrix.IsHermitian.mem_eigenvalueFinset_iff_exists_eigenvector`,
  `Matrix.IsHermitian.eigenvalueFinset_congr`.
- **Orthogonal eigenspace projections**: `Matrix.IsHermitian.eigenvalueProj`,
  `Matrix.IsHermitian.eigenvalueProj_def`, `Matrix.IsHermitian.isStarProjection_eigenvalueProj`,
  `Matrix.IsHermitian.isHermitian_eigenvalueProj`, `Matrix.IsHermitian.posSemidef_eigenvalueProj`,
  `Matrix.IsHermitian.eigenvalueProj_conjTranspose`, `Matrix.IsHermitian.eigenvalueProj_mul_self`,
  `Matrix.IsHermitian.eigenvalueProj_mul_eigenvalueProj_of_ne`,
  `Matrix.IsHermitian.eigenvalueProj_eq_zero_of_notMem`,
  `Matrix.IsHermitian.eigenvalueProj_ne_zero_iff`, `Matrix.IsHermitian.sum_eigenvalueProj`,
  `Matrix.IsHermitian.sum_smul_eigenvalueProj`, `Matrix.IsHermitian.mul_eigenvalueProj`,
  `Matrix.IsHermitian.eigenvalueProj_mul`.
- **Matrix exponential expansion and `Fin 3` examples**:
  `Matrix.IsHermitian.exp_smul_eq_sum_eigenvalueProj`,
  `Matrix.IsHermitian.exp_complex_smul_eq_sum_eigenvalueProj`,
  `Matrix.exists_diagonal_hermitian_card_eigenvalueFinset_fin_three`,
  `Matrix.exists_nondiagonal_hermitian_card_eigenvalueFinset_fin_three`.

## References

* Shun Umekawa, Jaeha Lee, Naomichi Hatano, *Advantages of the Kirkwood-Dirac distribution among
  general quasi-probabilities for finite-state quantum systems*, arXiv:2309.06836 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Distinct-Eigenvalue Finset of a Hermitian Matrix -/

section EigenvalueFinset

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {A : Matrix n n 𝕜}

/-- The finite set of distinct real eigenvalues of a Hermitian matrix `A : Matrix n n 𝕜`. -/
def IsHermitian.eigenvalueFinset (hA : A.IsHermitian) : Finset ℝ := by
  classical exact Finset.univ.image hA.eigenvalues

/-- Definitional formula for `Matrix.IsHermitian.eigenvalueFinset` as the image of
`hA.eigenvalues` over `Finset.univ`. -/
theorem IsHermitian.eigenvalueFinset_def [DecidableEq n] [DecidableEq ℝ] (hA : A.IsHermitian) :
    hA.eigenvalueFinset = Finset.univ.image hA.eigenvalues := by
  unfold IsHermitian.eigenvalueFinset; congr!

/-- Membership in `hA.eigenvalueFinset` holds iff `μ` occurs among `hA.eigenvalues`. -/
theorem IsHermitian.mem_eigenvalueFinset_iff [DecidableEq n] (hA : A.IsHermitian) {μ : ℝ} :
    μ ∈ hA.eigenvalueFinset ↔ ∃ i : n, hA.eigenvalues i = μ := by
  classical rw [hA.eigenvalueFinset_def, Finset.mem_image]; simp

/-- Every indexed eigenvalue `hA.eigenvalues i` belongs to `hA.eigenvalueFinset`. -/
theorem IsHermitian.eigenvalues_mem_eigenvalueFinset [DecidableEq n] (hA : A.IsHermitian)
    (i : n) : hA.eigenvalues i ∈ hA.eigenvalueFinset :=
  hA.mem_eigenvalueFinset_iff.mpr ⟨i, rfl⟩

/-- On a nonempty finite index type, a Hermitian matrix has at least one real eigenvalue. -/
theorem IsHermitian.eigenvalueFinset_nonempty [Nonempty n] (hA : A.IsHermitian) :
    hA.eigenvalueFinset.Nonempty := by
  classical rw [hA.eigenvalueFinset_def]; exact Finset.univ_nonempty.image hA.eigenvalues

/-- On a nonempty finite index type, `hA.eigenvalueFinset` has strictly positive cardinality. -/
theorem IsHermitian.card_eigenvalueFinset_pos [Nonempty n] (hA : A.IsHermitian) :
    0 < hA.eigenvalueFinset.card :=
  Finset.card_pos.mpr hA.eigenvalueFinset_nonempty

/-- The number of distinct eigenvalues of `A` does not exceed the matrix size `Fintype.card n`. -/
theorem IsHermitian.card_eigenvalueFinset_le_card (hA : A.IsHermitian) :
    hA.eigenvalueFinset.card ≤ Fintype.card n := by
  classical rw [hA.eigenvalueFinset_def, ← Finset.card_univ]; exact Finset.card_image_le

private lemma unitary_conjTranspose_mul_self [DecidableEq n] (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma unitary_self_mul_conjTranspose [DecidableEq n] (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n 𝕜) * (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma spectral_eq_conj_diagonal [DecidableEq n] (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

/-- Intrinsic eigenvector characterization of `hA.eigenvalueFinset`: a real scalar `μ` belongs to
`hA.eigenvalueFinset` if and only if `A` admits a nonzero eigenvector `v : n → 𝕜` with eigenvalue
`(μ : 𝕜)`. -/
theorem IsHermitian.mem_eigenvalueFinset_iff_exists_eigenvector (hA : A.IsHermitian) {μ : ℝ} :
    μ ∈ hA.eigenvalueFinset ↔ ∃ v : n → 𝕜, v ≠ 0 ∧ A *ᵥ v = (μ : 𝕜) • v := by
  classical
  rw [hA.mem_eigenvalueFinset_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(hA.eigenvectorBasis i).ofLp,
      (WithLp.ofLp_eq_zero 2).ne.mpr (hA.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hA.mulVec_eigenvectorBasis i
  · rintro ⟨v, hv, hAv⟩
    let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
    let w : n → 𝕜 := Uᴴ *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
      calc v = (1 : Matrix n n 𝕜) *ᵥ v := (one_mulVec v).symm
        _ = (U * Uᴴ) *ᵥ v := by rw [unitary_self_mul_conjTranspose hA]
        _ = U *ᵥ w := (mulVec_mulVec v U Uᴴ).symm
        _ = 0 := by rw [hw0, mulVec_zero]
    obtain ⟨i, hwi⟩ := Function.ne_iff.mp hw_ne
    have hconj : Uᴴ * A * U = diagonal (fun j ↦ (hA.eigenvalues j : 𝕜)) := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def, Matrix.mul_assoc] using hA.conjStarAlgAut_star_eigenvectorUnitary
    have hdiag_w : diagonal (fun j ↦ (hA.eigenvalues j : 𝕜)) *ᵥ w = (μ : 𝕜) • w := by
      calc diagonal (fun j ↦ (hA.eigenvalues j : 𝕜)) *ᵥ w
          = (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ v) := by rw [hconj]
        _ = Uᴴ *ᵥ (A *ᵥ ((U * Uᴴ) *ᵥ v)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (A *ᵥ v) := by rw [unitary_self_mul_conjTranspose hA, one_mulVec]
        _ = Uᴴ *ᵥ ((μ : 𝕜) • v) := by rw [hAv]
        _ = (μ : 𝕜) • w := mulVec_smul Uᴴ (μ : 𝕜) v
    have hi := congrFun hdiag_w i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨i, RCLike.ofReal_inj.mp (mul_right_cancel₀ hwi hi)⟩

/-- `IsHermitian.eigenvalueFinset` depends only on the underlying matrix `A`. -/
theorem IsHermitian.eigenvalueFinset_congr (hA : A.IsHermitian) {B : Matrix n n 𝕜}
    (hAB : A = B) (hB : B.IsHermitian) :
    hA.eigenvalueFinset = hB.eigenvalueFinset := by
  subst hAB; rfl

end EigenvalueFinset

/-! ### 2. Orthogonal Eigenspace Projections and Spectral Resolution -/

section EigenvalueProj

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- The orthogonal projection onto the `μ`-eigenspace of a Hermitian matrix `A`, formed as the sum
of rank-one outer products `vecMulVec vᵢ (star vᵢ)` over the orthonormal eigenbasis indices with
`hA.eigenvalues i = μ`. -/
def IsHermitian.eigenvalueProj (hA : A.IsHermitian) (μ : ℝ) : Matrix n n 𝕜 := by
  classical exact ∑ i ∈ Finset.univ.filter (fun i : n ↦ hA.eigenvalues i = μ),
    vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp)

/-- Definitional expansion of `Matrix.IsHermitian.eigenvalueProj` as a filtered sum of rank-one
outer products over `hA.eigenvectorBasis`. -/
theorem IsHermitian.eigenvalueProj_def [DecidableEq ℝ] (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenvalueProj μ =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hA.eigenvalues i = μ),
        vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) := by
  unfold IsHermitian.eigenvalueProj; congr!

private lemma eigenvalueProj_eq_conj_diagonal (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenvalueProj μ =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if hA.eigenvalues i = μ then (1 : 𝕜) else 0) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  classical
  rw [hA.eigenvalueProj_def]
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
    vecMulVec_apply, Pi.star_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_filter]

private lemma conj_diagonal_mul_conj_diagonal (hA : A.IsHermitian) (d₁ d₂ : n → 𝕜) :
    ((hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal d₁ *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
      ((hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal d₂ *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (fun i ↦ d₁ i * d₂ i) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  calc (U * diagonal d₁ * Uᴴ) * (U * diagonal d₂ * Uᴴ)
      = U * (diagonal d₁ * ((Uᴴ * U) * (diagonal d₂ * Uᴴ))) := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal d₁ * diagonal d₂) * Uᴴ := by
        rw [unitary_conjTranspose_mul_self hA, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ := by rw [diagonal_mul_diagonal]

private lemma conj_diagonal_eq_sum_eigenvalueProj (hA : A.IsHermitian) (f : ℝ → 𝕜) :
    (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ f (hA.eigenvalues i)) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ =
      ∑ μ ∈ hA.eigenvalueFinset, f μ • hA.eigenvalueProj μ := by
  classical
  have hentry :
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ f (hA.eigenvalues i)) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ =
        ∑ i : n, f (hA.eigenvalues i) •
          vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) := by
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply]
    rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; ring
  rw [hentry]
  have hmaps : ∀ i ∈ (Finset.univ : Finset n), hA.eigenvalues i ∈ hA.eigenvalueFinset :=
    fun i _ ↦ hA.eigenvalues_mem_eigenvalueFinset i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hA.eigenvalueProj_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- The conjugate transpose of `hA.eigenvalueProj μ` equals itself. -/
@[simp]
theorem IsHermitian.eigenvalueProj_conjTranspose (hA : A.IsHermitian) (μ : ℝ) :
    (hA.eigenvalueProj μ)ᴴ = hA.eigenvalueProj μ := by
  classical
  rw [eigenvalueProj_eq_conj_diagonal hA μ]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hμ : hA.eigenvalues i = μ <;> simp [hμ]
  · simp [hij, Ne.symm hij]

/-- Each eigenspace projection `hA.eigenvalueProj μ` is Hermitian. -/
theorem IsHermitian.isHermitian_eigenvalueProj (hA : A.IsHermitian) (μ : ℝ) :
    (hA.eigenvalueProj μ).IsHermitian :=
  hA.eigenvalueProj_conjTranspose μ

/-- Each eigenspace projection `hA.eigenvalueProj μ` is idempotent. -/
@[simp]
theorem IsHermitian.eigenvalueProj_mul_self (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenvalueProj μ * hA.eigenvalueProj μ = hA.eigenvalueProj μ := by
  classical
  rw [eigenvalueProj_eq_conj_diagonal hA μ, conj_diagonal_mul_conj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hμ : hA.eigenvalues i = μ <;> simp [hμ]
  · simp [hij]

/-- Each eigenspace projection `hA.eigenvalueProj μ` is a self-adjoint idempotent
(`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_eigenvalueProj (hA : A.IsHermitian) (μ : ℝ) :
    IsStarProjection (hA.eigenvalueProj μ) := by
  rw [isStarProjection_iff', Matrix.star_eq_conjTranspose]
  exact ⟨hA.eigenvalueProj_mul_self μ, hA.eigenvalueProj_conjTranspose μ⟩

/-- Each eigenspace projection `hA.eigenvalueProj μ` is positive semidefinite. -/
theorem IsHermitian.posSemidef_eigenvalueProj (hA : A.IsHermitian) (μ : ℝ) :
    (hA.eigenvalueProj μ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (hA.eigenvalueProj μ)
  rwa [hA.eigenvalueProj_conjTranspose, hA.eigenvalueProj_mul_self] at h

/-- Eigenspace projections associated with distinct scalars `μ ≠ ν` are mutually orthogonal:
`hA.eigenvalueProj μ * hA.eigenvalueProj ν = 0`. -/
theorem IsHermitian.eigenvalueProj_mul_eigenvalueProj_of_ne (hA : A.IsHermitian) {μ ν : ℝ}
    (h : μ ≠ ν) : hA.eigenvalueProj μ * hA.eigenvalueProj ν = 0 := by
  classical
  have hdiag :
      diagonal (fun i : n ↦
        (if hA.eigenvalues i = μ then (1 : 𝕜) else 0) *
          (if hA.eigenvalues i = ν then (1 : 𝕜) else 0)) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hμ : hA.eigenvalues i = μ <;> simp [hμ, h]
    · simp [hij]
  rw [eigenvalueProj_eq_conj_diagonal hA μ, eigenvalueProj_eq_conj_diagonal hA ν,
    conj_diagonal_mul_conj_diagonal, hdiag, Matrix.mul_zero, Matrix.zero_mul]

/-- If `μ` is not an eigenvalue of `A`, then `hA.eigenvalueProj μ = 0`. -/
theorem IsHermitian.eigenvalueProj_eq_zero_of_notMem (hA : A.IsHermitian) {μ : ℝ}
    (h : μ ∉ hA.eigenvalueFinset) : hA.eigenvalueProj μ = 0 := by
  classical
  rw [hA.eigenvalueProj_def]
  exact Finset.sum_eq_zero fun i hi ↦
    False.elim (h (hA.mem_eigenvalueFinset_iff.mpr ⟨i, (Finset.mem_filter.mp hi).2⟩))

/-- The eigenspace projection `hA.eigenvalueProj μ` is nonzero if and only if
`μ ∈ hA.eigenvalueFinset`. -/
theorem IsHermitian.eigenvalueProj_ne_zero_iff (hA : A.IsHermitian) {μ : ℝ} :
    hA.eigenvalueProj μ ≠ 0 ↔ μ ∈ hA.eigenvalueFinset := by
  classical
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (hA.eigenvalueProj_eq_zero_of_notMem hnot),
    fun hmem hzero ↦ ?_⟩
  obtain ⟨i, hi⟩ := hA.mem_eigenvalueFinset_iff.mp hmem
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  have hdiag :
      Uᴴ * hA.eigenvalueProj μ * U =
        diagonal (fun j ↦ if hA.eigenvalues j = μ then (1 : 𝕜) else 0) := by
    rw [eigenvalueProj_eq_conj_diagonal hA μ]
    calc Uᴴ * (U * diagonal (fun j ↦ if hA.eigenvalues j = μ then (1 : 𝕜) else 0) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun j ↦ if hA.eigenvalues j = μ then (1 : 𝕜) else 0) *
            (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun j ↦ if hA.eigenvalues j = μ then (1 : 𝕜) else 0) := by
          rw [unitary_conjTranspose_mul_self hA, Matrix.one_mul, Matrix.mul_one]
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at hdiag
  have hii := congrFun (congrFun hdiag.symm i) i
  simp [hi] at hii

/-- Projection-valued resolution of the identity: summing `hA.eigenvalueProj μ` over all distinct
eigenvalues `μ ∈ hA.eigenvalueFinset` yields `1`. -/
@[simp]
theorem IsHermitian.sum_eigenvalueProj (hA : A.IsHermitian) :
    ∑ μ ∈ hA.eigenvalueFinset, hA.eigenvalueProj μ = 1 := by
  have h := (conj_diagonal_eq_sum_eigenvalueProj hA (fun _ ↦ (1 : 𝕜))).symm
  simpa [diagonal_one, unitary_self_mul_conjTranspose hA] using h

/-- Spectral decomposition of a Hermitian matrix as a real-eigenvalue linear combination of its
orthogonal eigenspace projections. -/
theorem IsHermitian.sum_smul_eigenvalueProj (hA : A.IsHermitian) :
    ∑ μ ∈ hA.eigenvalueFinset, (μ : 𝕜) • hA.eigenvalueProj μ = A := by
  rw [← conj_diagonal_eq_sum_eigenvalueProj hA (fun μ ↦ (μ : 𝕜)), ← spectral_eq_conj_diagonal hA]

/-- Left multiplication of `hA.eigenvalueProj μ` by `A` acts as scalar multiplication by `μ`. -/
theorem IsHermitian.mul_eigenvalueProj (hA : A.IsHermitian) (μ : ℝ) :
    A * hA.eigenvalueProj μ = (μ : 𝕜) • hA.eigenvalueProj μ := by
  classical
  conv_lhs => lhs; rw [spectral_eq_conj_diagonal hA]
  rw [eigenvalueProj_eq_conj_diagonal hA μ, conj_diagonal_mul_conj_diagonal,
    ← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hμ : hA.eigenvalues i = μ <;> simp [hμ]
  · simp [hij]

/-- Right multiplication of `hA.eigenvalueProj μ` by `A` acts as scalar multiplication by `μ`. -/
theorem IsHermitian.eigenvalueProj_mul (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenvalueProj μ * A = (μ : 𝕜) • hA.eigenvalueProj μ := by
  have h := congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) (hA.mul_eigenvalueProj μ)
  rwa [conjTranspose_mul, conjTranspose_smul, hA.eigenvalueProj_conjTranspose, hA.eq,
    RCLike.star_def, RCLike.conj_ofReal] at h

/-! ### 3. Spectral Expansion of the Scaled Matrix Exponential -/

/-- Spectral expansion of the scaled matrix exponential `NormedSpace.exp (c • A)` of a Hermitian
matrix `A` over `𝕜` (`ℝ` or `ℂ`) along its distinct-eigenvalue projections. -/
theorem IsHermitian.exp_smul_eq_sum_eigenvalueProj (hA : A.IsHermitian) (c : 𝕜) :
    NormedSpace.exp (c • A) =
      ∑ μ ∈ hA.eigenvalueFinset, NormedSpace.exp (c * (μ : 𝕜)) • hA.eigenvalueProj μ := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := unitary_self_mul_conjTranspose hA
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul, unitary_conjTranspose_mul_self hA⟩, rfl⟩
  have hsmul : c • A = U * diagonal (fun i ↦ c * (hA.eigenvalues i : 𝕜)) * U⁻¹ := by
    calc c • A
        = c • (U * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * Uᴴ) := by
            rw [← spectral_eq_conj_diagonal hA]
      _ = U * (c • diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) * Uᴴ := by
            rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = U * diagonal (fun i ↦ c * (hA.eigenvalues i : 𝕜)) * U⁻¹ := by
            rw [← diagonal_smul, hU_inv]; rfl
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, Pi.exp_def, hU_inv]
  exact conj_diagonal_eq_sum_eigenvalueProj hA (fun μ ↦ NormedSpace.exp (c * (μ : 𝕜)))

/-- Specialized spectral expansion of the scaled complex matrix exponential
`NormedSpace.exp (c • A)` in terms of `Complex.exp`. -/
theorem IsHermitian.exp_complex_smul_eq_sum_eigenvalueProj {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • A) =
      ∑ μ ∈ hA.eigenvalueFinset, Complex.exp (c * (μ : ℂ)) • hA.eigenvalueProj μ := by
  rw [hA.exp_smul_eq_sum_eigenvalueProj c]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [Complex.exp_eq_exp_ℂ]; rfl

end EigenvalueProj

/-! ### 4. Concrete `Fin 3` Degenerate-Spectrum Examples -/

section Examples

/-- A `3 × 3` complex diagonal Hermitian matrix `diag(2, 2, -1)` with a repeated eigenvalue `2`
and a simple eigenvalue `-1`, witnessing `hA.eigenvalueFinset = {2, -1}`,
`hA.eigenvalueFinset.card = 2 < 3`, nonzero orthogonal eigenspace projections, and explicit
matrix exponential evaluation. -/
theorem exists_diagonal_hermitian_card_eigenvalueFinset_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian),
      hA.eigenvalueFinset = {2, -1} ∧ hA.eigenvalueFinset.card = 2 ∧
      hA.eigenvalueFinset.card < Fintype.card (Fin 3) ∧
      hA.eigenvalueProj 2 ≠ 0 ∧ hA.eigenvalueProj (-1) ≠ 0 ∧ hA.eigenvalueProj 0 = 0 ∧
      NormedSpace.exp A =
        Complex.exp 2 • hA.eigenvalueProj 2 + Complex.exp (-1) • hA.eigenvalueProj (-1) := by
  let d : Fin 3 → ℂ := ![2, 2, -1]
  let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal d
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, d]
  have h2 : (2 : ℝ) ∈ hA.eigenvalueFinset := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mpr
    ⟨![1, 0, 0], fun h0 ↦ one_ne_zero (congrFun h0 0),
      by ext i; fin_cases i <;> simp [A, d, mulVec_diagonal]⟩
  have hm1 : (-1 : ℝ) ∈ hA.eigenvalueFinset := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mpr
    ⟨![0, 0, 1], fun h0 ↦ one_ne_zero (congrFun h0 2),
      by ext i; fin_cases i <;> simp [A, d, mulVec_diagonal]⟩
  have hfin : hA.eigenvalueFinset = {2, -1} := by
    ext μ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hμ ↦ ?_, fun h ↦ h.elim (· ▸ h2) (· ▸ hm1)⟩
    obtain ⟨v, hv, hAv⟩ := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mp hμ
    by_contra hne
    push Not at hne
    apply hv
    have eq0 : (2 : ℂ) * v 0 = (μ : ℂ) * v 0 := by
      simpa [A, d, mulVec_diagonal] using congrFun hAv 0
    have eq1 : (2 : ℂ) * v 1 = (μ : ℂ) * v 1 := by
      simpa [A, d, mulVec_diagonal] using congrFun hAv 1
    have eq2 : (-1 : ℂ) * v 2 = (μ : ℂ) * v 2 := by
      simpa [A, d, mulVec_diagonal] using congrFun hAv 2
    have hne2 : (2 : ℂ) - (μ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.1.symm)
    have hnem1 : (-1 : ℂ) - (μ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.2.symm)
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (show ((2 : ℂ) - μ) * v 0 = 0 by
      linear_combination eq0)).resolve_left hne2
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (show ((2 : ℂ) - μ) * v 1 = 0 by
      linear_combination eq1)).resolve_left hne2
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (show ((-1 : ℂ) - μ) * v 2 = 0 by
      linear_combination eq2)).resolve_left hnem1
    ext i; fin_cases i <;> assumption
  have hcard : hA.eigenvalueFinset.card = 2 := by rw [hfin, Finset.card_pair (by norm_num)]
  have hexp : NormedSpace.exp A =
      Complex.exp 2 • hA.eigenvalueProj 2 + Complex.exp (-1) • hA.eigenvalueProj (-1) := by
    have h1 := hA.exp_complex_smul_eq_sum_eigenvalueProj 1
    rw [one_smul, hfin, Finset.sum_pair (by norm_num)] at h1
    simpa using h1
  exact ⟨A, hA, hfin, hcard, by simp [hcard], hA.eigenvalueProj_ne_zero_iff.mpr h2,
    hA.eigenvalueProj_ne_zero_iff.mpr hm1,
    hA.eigenvalueProj_eq_zero_of_notMem (by rw [hfin]; norm_num), hexp⟩

/-- A non-diagonal complex Hermitian `3 × 3` matrix with off-diagonal `±I` entries (`Aᵀ ≠ A`),
repeated eigenvalue `2`, and simple eigenvalue `0`, witnessing `hA.eigenvalueFinset = {2, 0}` and
`hA.eigenvalueFinset.card = 2 < 3`. -/
theorem exists_nondiagonal_hermitian_card_eigenvalueFinset_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian),
      Aᵀ ≠ A ∧ hA.eigenvalueFinset = {2, 0} ∧
      hA.eigenvalueFinset.card = 2 ∧ hA.eigenvalueFinset.card < Fintype.card (Fin 3) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, Complex.I, 0], ![-Complex.I, 1, 0], ![0, 0, 2]]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAT : Aᵀ ≠ A := fun h ↦ by
    have h01 : -Complex.I = Complex.I := by simpa [A] using congrFun (congrFun h 0) 1
    have hI := congrArg Complex.im h01; norm_num at hI
  have h2 : (2 : ℝ) ∈ hA.eigenvalueFinset := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mpr
    ⟨![0, 0, 1], fun h0 ↦ one_ne_zero (congrFun h0 2),
      by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have h0 : (0 : ℝ) ∈ hA.eigenvalueFinset := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mpr
    ⟨![1, Complex.I, 0], fun hz ↦ one_ne_zero (congrFun hz 0),
      by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hfin : hA.eigenvalueFinset = {2, 0} := by
    ext μ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hμ ↦ ?_, fun h ↦ h.elim (· ▸ h2) (· ▸ h0)⟩
    obtain ⟨v, hv, hAv⟩ := hA.mem_eigenvalueFinset_iff_exists_eigenvector.mp hμ
    by_contra hne
    push Not at hne
    apply hv
    have eq0 : v 0 + Complex.I * v 1 = (μ : ℂ) * v 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 0
    have eq1 : -Complex.I * v 0 + v 1 = (μ : ℂ) * v 1 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 1
    have eq2 : (2 : ℂ) * v 2 = (μ : ℂ) * v 2 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 2
    have hμ2 : (μ : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.1)
    have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne.2
    have hv0 : v 0 = 0 := by
      have hcomb : (μ : ℂ) * ((μ : ℂ) - 2) * v 0 = 0 := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination ((1 : ℂ) - (μ : ℂ)) * eq0 - Complex.I * eq1 - v 0 * hI2
      exact (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hμ0 hμ2)
    have hv1 : v 1 = 0 := by
      rw [hv0, zero_add, mul_zero] at eq0
      exact (mul_eq_zero.mp eq0).resolve_left Complex.I_ne_zero
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (show ((μ : ℂ) - 2) * v 2 = 0 by
      linear_combination -eq2)).resolve_left hμ2
    ext i; fin_cases i <;> assumption
  have hcard : hA.eigenvalueFinset.card = 2 := by rw [hfin, Finset.card_pair (by norm_num)]
  exact ⟨A, hA, hAT, hfin, hcard, by simp [hcard]⟩

end Examples

end Matrix

end
