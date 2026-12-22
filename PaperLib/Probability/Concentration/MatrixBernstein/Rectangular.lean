module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.RandomMatrix.Hermitization

import PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Rectangular Matrix Bernstein Inequalities via Girko Hermitization

For real rectangular random matrices `Matrix p q ℝ` under `Matrix.Norms.L2Operator` and
`MatrixOrder`, this module pairs block-diagonal Loewner order, Girko hermitization spectral
identities (`PaperLib.Matrix.hermitize`), and rectangular Gram positivity lemmas with the
canonical real rectangular Matrix Bernstein tail and quantile bounds from
`PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt`:

1. **Block-diagonal Loewner order, hermitization spectrum, and Gram positivity**:
   * `posSemidef_fromBlocks_zero` and `fromBlocks_zero_le_fromBlocks_zero` transfer positive
     semidefiniteness and the Loewner partial order to block-diagonal matrices.
   * `lambdaMax_neg_hermitize` and `lambdaMax_hermitize_eq_l2_opNorm` combine
     `charpoly_neg_hermitize`, `IsSymm.l2_opNorm_eq_max_lambdaMax`, and `l2_opNorm_hermitize` to
     prove `(hermitize A).lambdaMax = ‖A‖`, eliminating the factor-of-2 union bound.
   * `posSemidef_integral_mul_transpose`, `posSemidef_integral_transpose_mul`,
     `posSemidef_sum_integral_mul_transpose`, and `posSemidef_sum_integral_transpose_mul` establish
     positive semidefiniteness of Bochner-integrated rectangular Gram matrices via
     `posSemidef_sum_integral_sq` and `integral_blockDilation_sq`.
2. **Rectangular Matrix Bernstein tail and confidence bounds** (delegating to `RectangularExt`):
   * `rectangular_matrix_bernstein_norm` proves the rectangular exponential tail bound with
     prefactor `(Fintype.card p + Fintype.card q : ℕ) : ℝ` and variance parameter
     `max ‖V₁‖ ‖V₂‖`.
   * `rectangular_matrix_bernstein_norm_eq` specializes to the exact Gram variance matrices
     `V₁ = ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` and `V₂ = ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ`.
   * `rectangular_matrix_bernstein_norm_of_pos` provides the empty-dimension-safe `0 < t` version.
   * `rectangular_matrix_bernstein_probReal_norm_le` proves the high-probability quantile form
     `1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ √(2 * v * u) + 2 / 3 * M * u}` for `0 < δ ≤ 1` and
     `max ‖V₁‖ ‖V₂‖ ≤ v` without assuming `[Nonempty (p ⊕ q)]`.
3. **Sharpness and concrete witnesses**:
   * `not_rectangular_matrix_bernstein_isEmpty_zero_threshold` gives a `Fin 0 × Fin 0` sharpness
     witness at `t = 0` showing necessity of `[Nonempty (p ⊕ q)]` or `0 < t`, alongside a private
     `Fin 1 × Fin 2` rectangular Rademacher witness.

## Main declarations

* `Matrix.posSemidef_fromBlocks_zero`, `Matrix.fromBlocks_zero_le_fromBlocks_zero`
* `Matrix.lambdaMax_neg_hermitize`, `Matrix.lambdaMax_hermitize_eq_l2_opNorm`
* `Matrix.posSemidef_integral_mul_transpose`, `Matrix.posSemidef_integral_transpose_mul`,
  `Matrix.posSemidef_sum_integral_mul_transpose`, `Matrix.posSemidef_sum_integral_transpose_mul`
* `Matrix.rectangular_matrix_bernstein_norm`, `Matrix.rectangular_matrix_bernstein_norm_eq`,
  `Matrix.rectangular_matrix_bernstein_norm_of_pos`,
  `Matrix.rectangular_matrix_bernstein_probReal_norm_le`
* `Matrix.not_rectangular_matrix_bernstein_isEmpty_zero_threshold`

## References

* Maxim V. Churilov, *Predictive Holonomy and Minimal Completion of Coarse Dynamics*,
  arXiv:2610.13951 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace PaperLib.Matrix ProbabilityTheory Set WithLp
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Block-Diagonal Loewner Positivity, Hermitization Spectrum, and Gram Positivity -/

section BlockPositivity

/-- A block-diagonal matrix `Matrix.fromBlocks V₁ 0 0 V₂` is positive semidefinite whenever both
diagonal blocks `V₁` and `V₂` are positive semidefinite. -/
theorem posSemidef_fromBlocks_zero {p q R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {V₁ : Matrix p p R} {V₂ : Matrix q q R}
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    (Matrix.fromBlocks V₁ 0 0 V₂).PosSemidef :=
  Matrix.PosSemidef.fromBlocks_zero_zero hV₁ hV₂

/-- Block-diagonal monotonicity in the Loewner partial order `MatrixOrder`: if `A₁ ≤ V₁` and
`A₂ ≤ V₂`, then `Matrix.fromBlocks A₁ 0 0 A₂ ≤ Matrix.fromBlocks V₁ 0 0 V₂`. -/
theorem fromBlocks_zero_le_fromBlocks_zero {p q 𝕜 : Type*} [RCLike 𝕜]
    {A₁ V₁ : Matrix p p 𝕜} {A₂ V₂ : Matrix q q 𝕜} (h₁ : A₁ ≤ V₁) (h₂ : A₂ ≤ V₂) :
    Matrix.fromBlocks A₁ 0 0 A₂ ≤ Matrix.fromBlocks V₁ 0 0 V₂ :=
  Matrix.fromBlocks_le_fromBlocks_iff.mpr ⟨h₁, h₂⟩

end BlockPositivity

section HermitizeSpectral

/-- Negating the Girko hermitization of a real rectangular matrix preserves `lambdaMax`, as a
consequence of chiral spectral symmetry (`charpoly_neg_hermitize`). -/
@[simp]
theorem lambdaMax_neg_hermitize {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    (-hermitize A).lambdaMax = (hermitize A).lambdaMax := by
  by_cases hne : Nonempty (p ⊕ q)
  · have hH : (hermitize A).IsHermitian := isHermitian_hermitize A
    have hHn : (-hermitize A).IsHermitian := hH.neg
    have hroots : Finset.univ.val.map hHn.eigenvalues = Finset.univ.val.map hH.eigenvalues := by
      simpa only [pow_zero, one_mul, Multiset.replicate_zero, zero_add] using
        hHn.map_eigenvalues_of_charpoly_eq_X_pow_mul hH (k := 0)
          (by simpa only [pow_zero, one_mul] using charpoly_neg_hermitize A)
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := hHn.exists_eigenvalues_eq_lambdaMax
      have hj_mem : hHn.eigenvalues j ∈ Finset.univ.val.map hH.eigenvalues := by
        rw [← hroots]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hj_mem
      rw [← hj, ← hi]
      exact hH.le_lambdaMax_eigenvalues i
    · obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMax
      have hi_mem : hH.eigenvalues i ∈ Finset.univ.val.map hHn.eigenvalues := by
        rw [hroots]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi_mem
      rw [← hi, ← hj]
      exact hHn.le_lambdaMax_eigenvalues j
  · have : IsEmpty (p ⊕ q) := not_nonempty_iff.mp hne
    simp [lambdaMax_empty]

/-- For every real rectangular matrix `A : Matrix p q ℝ` (including empty dimensions), the largest
eigenvalue of its Girko hermitization equals its Euclidean operator norm:
`(hermitize A).lambdaMax = ‖A‖`. -/
@[simp]
theorem lambdaMax_hermitize_eq_l2_opNorm {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    (hermitize A).lambdaMax = ‖A‖ := by
  have hsymm : (hermitize A).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_hermitize A)
  rw [← l2_opNorm_hermitize A, hsymm.l2_opNorm_eq_max_lambdaMax, lambdaMax_neg_hermitize A,
    max_self]

end HermitizeSpectral

section GramIntegralPositivity

private lemma posSemidef_fromBlocks_sum_integral_gram {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ).PosSemidef ∧
      (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ).PosSemidef := by
  let D : Matrix p q ℝ →L[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℝ := LinearMap.toContinuousLinearMap
    { toFun := blockDilation, map_add' := blockDilation_add, map_smul' := blockDilation_smul }
  have hpsd : (∑ i ∈ s, ∫ ω, (blockDilation (X i ω)) ^ 2 ∂μ).PosSemidef :=
    posSemidef_sum_integral_sq s
      (fun i hi ↦ D.continuous.measurable.comp_aemeasurable (hX_meas i hi))
      (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ isSymm_blockDilation_real (X _ ω))
      (fun i hi ↦ by
        filter_upwards [hX_bdd i hi] with ω hω
        simpa only [l2_opNorm_blockDilation] using hω)
  have hsum : ∑ i ∈ s, ∫ ω, (blockDilation (X i ω)) ^ 2 ∂μ =
      Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
    rw [sum_congr rfl fun i hi ↦ integral_blockDilation_sq (hX_meas i hi) (hX_bdd i hi)]
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  rwa [hsum, Matrix.posSemidef_fromBlocks_zero₁₂_zero₂₁_iff] at hpsd

/-- A finite sum of Bochner-integrated rectangular Gram matrices
`∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` under a finite measure is positive semidefinite. -/
theorem posSemidef_sum_integral_mul_transpose {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ).PosSemidef :=
  (posSemidef_fromBlocks_sum_integral_gram s hX_meas hX_bdd).1

/-- A finite sum of Bochner-integrated rectangular Gram matrices
`∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ` under a finite measure is positive semidefinite. -/
theorem posSemidef_sum_integral_transpose_mul {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ).PosSemidef := by
  classical
  exact (posSemidef_fromBlocks_sum_integral_gram s hX_meas hX_bdd).2

/-- The Bochner expectation `∫ ω, X ω * (X ω)ᵀ ∂μ` of a bounded measurable rectangular random
matrix under a finite measure is positive semidefinite. -/
theorem posSemidef_integral_mul_transpose {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    (∫ ω, X ω * (X ω)ᵀ ∂μ).PosSemidef := by
  simpa using posSemidef_sum_integral_mul_transpose (p := p) (q := q)
    (Finset.univ : Finset Unit) (X := fun _ ↦ X) (fun _ _ ↦ hX_meas) (fun _ _ ↦ hX_bdd)

/-- The Bochner expectation `∫ ω, (X ω)ᵀ * X ω ∂μ` of a bounded measurable rectangular random
matrix under a finite measure is positive semidefinite. -/
theorem posSemidef_integral_transpose_mul {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    (∫ ω, (X ω)ᵀ * X ω ∂μ).PosSemidef := by
  simpa using posSemidef_sum_integral_transpose_mul (p := p) (q := q)
    (Finset.univ : Finset Unit) (X := fun _ ↦ X) (fun _ _ ↦ hX_meas) (fun _ _ ↦ hX_bdd)

end GramIntegralPositivity

/-! ### 2. Rectangular Matrix Bernstein Tail and Quantile Inequalities -/

section RectangularBernstein

variable {p q ι Ω : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Matrix p q ℝ}

/-- **Rectangular Matrix Bernstein inequality (Tropp 2012, Theorem 1.6)**: for independent centered
bounded real rectangular random matrices `X i : Ω → Matrix p q ℝ` (`i ∈ s`) with `Nonempty (p ⊕ q)`
and Gram variance proxies `∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁` and
`∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂`, every `t ≥ 0` satisfies
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤`
`(card p + card q) * exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3))`. -/
theorem rectangular_matrix_bernstein_norm [Nonempty (p ⊕ q)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  simpa only [Nat.cast_add] using
    matrix_bernstein_rectangular_norm hX_ind hX_meas hM hX_mean hX_bdd hV₁ hV₂ ht

/-- Direct specialization of `rectangular_matrix_bernstein_norm` taking the exact variance
matrices `V₁ = ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` and `V₂ = ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ`. -/
theorem rectangular_matrix_bernstein_norm_eq [Nonempty (p ⊕ q)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) /
          (max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖
            ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ + M * t / 3)) :=
  rectangular_matrix_bernstein_norm hX_ind hX_meas hM hX_mean hX_bdd le_rfl le_rfl ht

/-- Empty-dimension-safe rectangular Matrix Bernstein inequality assuming `0 < t`. -/
theorem rectangular_matrix_bernstein_norm_of_pos
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  simpa only [Nat.cast_add] using
    matrix_bernstein_rectangular_norm_of_pos hX_ind hX_meas hM hX_mean hX_bdd hV₁ hV₂ ht

/-- **High-probability quantile form of Rectangular Matrix Bernstein**: without assuming
`[Nonempty (p ⊕ q)]`, for any `0 < δ ≤ 1` and any scalar variance upper bound `max ‖V₁‖ ‖V₂‖ ≤ v`,
letting `u = Real.log ((Fintype.card p + Fintype.card q : ℕ) / δ)`,
`1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ √(2 * v * u) + 2 / 3 * M * u}`. -/
theorem rectangular_matrix_bernstein_probReal_norm_le
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {v : ℝ} (hv : max ‖V₁‖ ‖V₂‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤
      Real.sqrt (2 * v * Real.log (((Fintype.card p + Fintype.card q : ℕ) : ℝ) / δ)) +
        2 / 3 * M * Real.log (((Fintype.card p + Fintype.card q : ℕ) : ℝ) / δ)} := by
  simpa only [Nat.cast_add] using
    matrix_bernstein_rectangular_probReal_norm_le hX_ind hX_meas hM hX_mean hX_bdd
      hV₁ hV₂ hv hδ0 hδ1

end RectangularBernstein

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma iIndepFun_fin_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → α) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hS1 : S = {0} := by
      ext i
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by
        obtain ⟨j, hj⟩ := hSne
        rwa [hi, ← Fin.eq_zero j]⟩
    subst hS1
    simp

/-- Positive `Fin 1 × Fin 2` rectangular Rademacher witness: verifies every hypothesis of
`rectangular_matrix_bernstein_norm` with `M = 1`, `V₁ = 1`, `V₂ = diagonal ![1, 0]`,
`max ‖V₁‖ ‖V₂‖ = 1`, exact tail probability `1` at `t = 1`, and strict prefactor improvement
`1 + 2 = 3 < 2 * (1 + 2) = 6`. -/
private theorem rectangular_matrix_bernstein_witness_fin_one_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      let V₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
      let V₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ ∧
        max ‖V₁‖ ‖V₂‖ = 1 ∧
        ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 3 ∧
        2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} ≤
          ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} <
          ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) ∧
        ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) <
          2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.single 0 0 1
  let X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ω ↦ (![1, -1] ω : ℝ) • A
  let V₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hμ_prob : IsProbabilityMeasure μ :=
    (isUniformFintype_iff.mpr
      ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩).isProbabilityMeasure
  have hAT_mul : Aᵀ * A = V₂ := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [A, V₂, Matrix.mul_apply, Matrix.single]
  have hA_mul_T : A * Aᵀ = V₁ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, V₁, Matrix.mul_apply, Matrix.single]
  have hV₁_norm : ‖V₁‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hV₂_norm : ‖V₂‖ = 1 := by
    rw [l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hA_norm : ‖A‖ = 1 := by
    have hsq : ‖A‖ * ‖A‖ = 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hAT_mul,
        hV₂_norm]
    nlinarith [norm_nonneg A]
  have hmax : max ‖V₁‖ ‖V₂‖ = 1 := by simp [hV₁_norm, hV₂_norm]
  have hind : iIndepFun X μ := iIndepFun_fin_one X
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0 := by
    intro i _
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
    simp [X, μ]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases ω <;> simp [X, hA_norm]
  have hvar1 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ := by
    have hconst (ω : Fin 2) : X 0 ω * (X 0 ω)ᵀ = V₁ := by
      fin_cases ω <;> simp [X, hA_mul_T]
    simp [hconst]
  have hvar2 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ := by
    have hconst (ω : Fin 2) : (X 0 ω)ᵀ * X 0 ω = V₂ := by
      fin_cases ω <;> simp [X, hAT_mul]
    simp [hconst]
  have hbound := rectangular_matrix_bernstein_norm hind hmeas zero_le_one hmean hbdd
    hvar1 hvar2 zero_le_one
  have hprob : μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    rw [show {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      fin_cases ω <;> simp [X, hA_norm], probReal_univ]
  have hexp_gt : 1 < 3 * Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
    rw [hmax, show -((1 : ℝ) ^ 2 / 2) / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 8 : ℝ) by norm_num]
    linarith [Real.add_one_le_exp (-(3 / 8 : ℝ))]
  have hcard3 : ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 3 := by norm_num
  have hcard6 : 2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 := by norm_num
  have hlt_two :
      ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
          Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) <
        2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
          Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
    have hexp_pos :
        0 < Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := Real.exp_pos _
    rw [hcard3]
    nlinarith
  refine ⟨μ, X, hμ_prob, hind, hmeas, hmean, hbdd, hvar1, hvar2, hmax, hcard3, hcard6,
    hprob, hbound, ?_, hlt_two⟩
  rw [hprob, hcard3]
  exact hexp_gt

/-- Negative sharpness witness on `Fin 0 × Fin 0` (`IsEmpty (p ⊕ q)`) at `t = 0`: every hypothesis
of `rectangular_matrix_bernstein_norm` except `[Nonempty (p ⊕ q)]` (or `0 < t`) holds, yet the
LHS probability equals `1` while the RHS bound equals `0`. -/
theorem not_rectangular_matrix_bernstein_isEmpty_zero_threshold :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
    let V₁ : Matrix (Fin 0) (Fin 0) ℝ := 0
    let V₂ : Matrix (Fin 0) (Fin 0) ℝ := 0
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (0 : ℝ)) ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 ∧
      ((Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℕ) : ℝ) *
        Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} ≤
        ((Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℕ) : ℝ) *
          Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3))) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
  let V₁ : Matrix (Fin 0) (Fin 0) ℝ := 0
  let V₂ : Matrix (Fin 0) (Fin 0) ℝ := 0
  have hind : iIndepFun X μ := iIndepFun_fin_one X
  have hlhs : μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    simp [probReal_univ]
  refine ⟨inferInstance, hind, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ by simp, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    by simp, by simp, hlhs, by simp, by rw [hlhs]; simp⟩

end Witnesses

end Matrix
