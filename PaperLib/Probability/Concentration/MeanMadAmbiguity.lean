module

public import PaperLib.Probability.PopoviciuVariance

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Mean–MAD Ambiguity Sets, Two-Point Extremal Laws, and Upper-Tail Expectation Bounds

This module formalizes distributionally robust ambiguity sets of nonnegative real random variables
with prescribed mean $\mu$ and mean absolute deviation (MAD) $d = \mathbb{E}[|X - \mu|]$
(`ProbabilityTheory.meanMadAmbiguitySet` and `ProbabilityTheory.meanMadUpperAmbiguitySet`),
an explicit two-point extremal probability family (`ProbabilityTheory.twoPointMeanMadMeasure`) built
via `ProbabilityTheory.finsetWeightMeasure`, exact feasibility characterization $(0 \le d < 2\mu)$,
and sharp upper-tail partial expectation bounds.

## Main declarations

- `ProbabilityTheory.meanMadAmbiguitySet`, `ProbabilityTheory.meanMadUpperAmbiguitySet`,
  `ProbabilityTheory.mem_meanMadAmbiguitySet_iff`,
  `ProbabilityTheory.mem_meanMadUpperAmbiguitySet_iff`,
  `ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet`,
  `ProbabilityTheory.meanMadUpperAmbiguitySet_mono`: exact and upper-bounded mean–MAD ambiguity
  sets of nonnegative Borel probability measures on $\mathbb{R}$, membership characterizations, and
  monotonicity.
- `ProbabilityTheory.nonneg_mean_of_mem_meanMadUpper`,
  `ProbabilityTheory.nonneg_mad_of_mem_meanMad`,
  `ProbabilityTheory.dirac_mem_meanMadAmbiguitySet`,
  `ProbabilityTheory.eq_dirac_of_mem_meanMad_zero`,
  `ProbabilityTheory.mad_lt_two_mul_mean_of_mem_meanMadUpper`: nonnegativity of moments, Dirac
  uniqueness at zero MAD, and the strict dispersion bound $\mathbb{E}[|X - \mu|] < 2\mu$ for
  $\mu > 0$.
- `ProbabilityTheory.twoPointMeanMadMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_twoPointMeanMadMeasure`,
  `ProbabilityTheory.integral_twoPointMeanMadMeasure`,
  `ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet`,
  `ProbabilityTheory.variance_id_twoPointMeanMadMeasure`,
  `ProbabilityTheory.twoPointMeanMadMeasure_real_Ici`,
  `ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff`: two-point extremal probability measures on
  $\{\mu - d/(2\alpha), \mu + d/(2(1 - \alpha))\}$ with weights $(\alpha, 1 - \alpha)$, exact
  variance formula $d^2/(4\alpha) + d^2/(4(1 - \alpha))$, upper-tail probabilities, and necessary
  and sufficient nonemptiness condition $0 \le d < 2\mu$ for $\mu > 0$.
- `ProbabilityTheory.setIntegral_id_Ici_le_of_mem_meanMadUpper`,
  `ProbabilityTheory.integral_mul_indicator_Ici_le_of_mem_meanMadUpper`,
  `ProbabilityTheory.measureReal_Ici_le_of_mem_meanMadUpper`,
  `ProbabilityTheory.exists_twoPointMeanMadMeasure_setIntegral_id_Ici_eq`: sharp upper-tail partial
  expectation bound $\int_{[t, \infty)} x \, dP(x) \le \frac{d}{2(t - \mu)} \mu + \frac{d}{2}$ for
  $t > \mu$, tail probability bound, and two-point tightness witness.

## References

* Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden, *Robust Optimality of Bundling
  Goods Beyond Finite Variance*, arXiv:2510.04343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### Mean–MAD Ambiguity Sets and Dispersion Bounds -/

section AmbiguitySets

/-- Ambiguity set of nonnegative Borel probability measures on `ℝ` with exact mean `μ` and exact
mean absolute deviation `d = ∫ x, |x - μ| ∂P`. -/
def meanMadAmbiguitySet (μ d : ℝ) : Set (Measure ℝ) :=
  {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧
    (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P = d}

/-- Ambiguity set of nonnegative Borel probability measures on `ℝ` with exact mean `μ` and mean
absolute deviation `∫ x, |x - μ| ∂P ≤ d`. -/
def meanMadUpperAmbiguitySet (μ d : ℝ) : Set (Measure ℝ) :=
  {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧
    (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P ≤ d}

/-- Unfolding formula for `ProbabilityTheory.meanMadAmbiguitySet`. -/
lemma meanMadAmbiguitySet_def (μ d : ℝ) :
    meanMadAmbiguitySet μ d =
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧
        (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P = d} :=
  rfl

/-- Unfolding formula for `ProbabilityTheory.meanMadUpperAmbiguitySet`. -/
lemma meanMadUpperAmbiguitySet_def (μ d : ℝ) :
    meanMadUpperAmbiguitySet μ d =
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧
        (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P ≤ d} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.meanMadAmbiguitySet`. -/
@[simp, grind =]
theorem mem_meanMadAmbiguitySet_iff {P : Measure ℝ} {μ d : ℝ} :
    P ∈ meanMadAmbiguitySet μ d ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧
        (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P = d :=
  Iff.rfl

/-- Membership characterization for `ProbabilityTheory.meanMadUpperAmbiguitySet`. -/
@[simp, grind =]
theorem mem_meanMadUpperAmbiguitySet_iff {P : Measure ℝ} {μ d : ℝ} :
    P ∈ meanMadUpperAmbiguitySet μ d ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧
        (∀ᵐ x ∂P, 0 ≤ x) ∧ ∫ x, x ∂P = μ ∧ ∫ x, |x - μ| ∂P ≤ d :=
  Iff.rfl

/-- Exact mean–MAD ambiguity sets are contained in upper-bounded mean–MAD ambiguity sets. -/
theorem meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet (μ d : ℝ) :
    meanMadAmbiguitySet μ d ⊆ meanMadUpperAmbiguitySet μ d := by
  rintro P ⟨hprob, hint, hnn, hmean, hmad⟩
  exact ⟨hprob, hint, hnn, hmean, hmad.le⟩

/-- Monotonicity of `ProbabilityTheory.meanMadUpperAmbiguitySet` in the MAD upper bound `d`. -/
theorem meanMadUpperAmbiguitySet_mono {μ d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    meanMadUpperAmbiguitySet μ d₁ ⊆ meanMadUpperAmbiguitySet μ d₂ := by
  rintro P ⟨hprob, hint, hnn, hmean, hmad⟩
  exact ⟨hprob, hint, hnn, hmean, hmad.trans hd⟩

/-- Every measure in `ProbabilityTheory.meanMadUpperAmbiguitySet μ d` has nonnegative mean `0 ≤ μ`.
-/
theorem nonneg_mean_of_mem_meanMadUpper {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) : 0 ≤ μ := by
  rcases hP with ⟨_, _, hnn, hmean, _⟩
  rw [← hmean]
  exact integral_nonneg_of_ae hnn

/-- Every measure in `ProbabilityTheory.meanMadAmbiguitySet μ d` has nonnegative mean `0 ≤ μ`. -/
theorem nonneg_mean_of_mem_meanMad {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadAmbiguitySet μ d) : 0 ≤ μ :=
  nonneg_mean_of_mem_meanMadUpper (meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)

/-- Every measure in `ProbabilityTheory.meanMadAmbiguitySet μ d` has nonnegative MAD `0 ≤ d`. -/
theorem nonneg_mad_of_mem_meanMad {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadAmbiguitySet μ d) : 0 ≤ d := by
  rcases hP with ⟨_, _, _, _, hmad⟩
  rw [← hmad]
  exact integral_nonneg fun x ↦ abs_nonneg (x - μ)

/-- Every measure in `ProbabilityTheory.meanMadUpperAmbiguitySet μ d` has nonnegative MAD bound
`0 ≤ d`. -/
theorem nonneg_mad_of_mem_meanMadUpper {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) : 0 ≤ d := by
  rcases hP with ⟨_, _, _, _, hmad⟩
  exact (integral_nonneg fun x ↦ abs_nonneg (x - μ)).trans hmad

/-- For `0 ≤ μ`, the Dirac measure `Measure.dirac μ` belongs to `meanMadAmbiguitySet μ 0`. -/
theorem dirac_mem_meanMadAmbiguitySet {μ : ℝ} (hμ : 0 ≤ μ) :
    Measure.dirac μ ∈ meanMadAmbiguitySet μ 0 := by
  refine ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac eNorm_lt_top, ?_, ?_, ?_⟩
  · rw [ae_dirac_iff measurableSet_Ici]
    exact hμ
  · simp
  · simp

/-- For `0 ≤ μ` and `0 ≤ d`, `Measure.dirac μ` belongs to `meanMadUpperAmbiguitySet μ d`. -/
theorem dirac_mem_meanMadUpperAmbiguitySet {μ d : ℝ} (hμ : 0 ≤ μ) (hd : 0 ≤ d) :
    Measure.dirac μ ∈ meanMadUpperAmbiguitySet μ d :=
  meanMadUpperAmbiguitySet_mono hd
    (meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ 0 (dirac_mem_meanMadAmbiguitySet hμ))

private lemma integrable_sub_const {P : Measure ℝ} [IsProbabilityMeasure P]
    (hInt : Integrable id P) (μ : ℝ) : Integrable (fun x : ℝ ↦ x - μ) P :=
  hInt.sub (integrable_const μ)

private lemma integrable_abs_sub_const {P : Measure ℝ} [IsProbabilityMeasure P]
    (hInt : Integrable id P) (μ : ℝ) : Integrable (fun x : ℝ ↦ |x - μ|) P :=
  (integrable_sub_const hInt μ).abs

/-- Any measure in `meanMadUpperAmbiguitySet μ 0` coincides with `Measure.dirac μ`. -/
theorem eq_dirac_of_mem_meanMadUpper_zero {P : Measure ℝ} {μ : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ 0) : P = Measure.dirac μ := by
  rcases hP with ⟨_, hInt, _, _, hmad⟩
  have hint_abs : Integrable (fun x : ℝ ↦ |x - μ|) P := integrable_abs_sub_const hInt μ
  have hzero : ∫ x, |x - μ| ∂P = 0 :=
    le_antisymm hmad (integral_nonneg fun x ↦ abs_nonneg (x - μ))
  have hae_abs : (fun x : ℝ ↦ |x - μ|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun x ↦ abs_nonneg (x - μ)) hint_abs).mp hzero
  have hae_eq : ∀ᵐ x ∂P, x = μ := by
    filter_upwards [hae_abs] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  ext s hs
  by_cases hμs : μ ∈ s
  · rw [Measure.dirac_apply_of_mem hμs]
    have hae_mem : ∀ᵐ x ∂P, x ∈ s := by
      filter_upwards [hae_eq] with x hx
      rwa [hx]
    have hcompl : P sᶜ = 0 := ae_iff.mp hae_mem
    have huniv : P s + P sᶜ = 1 := by
      rw [measure_add_measure_compl hs, measure_univ]
    rw [hcompl, add_zero] at huniv
    exact huniv
  · rw [Measure.dirac_apply, Set.indicator_of_notMem hμs]
    have hae_nmem : ∀ᵐ x ∂P, x ∉ s := by
      filter_upwards [hae_eq] with x hx
      rwa [hx]
    simpa using ae_iff.mp hae_nmem

/-- Any measure in `meanMadAmbiguitySet μ 0` coincides with `Measure.dirac μ`. -/
theorem eq_dirac_of_mem_meanMad_zero {P : Measure ℝ} {μ : ℝ}
    (hP : P ∈ meanMadAmbiguitySet μ 0) : P = Measure.dirac μ :=
  eq_dirac_of_mem_meanMadUpper_zero (meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ 0 hP)

/-- Strict dispersion bound: for `0 < μ`, every measure `P ∈ meanMadUpperAmbiguitySet μ d` satisfies
`∫ x, |x - μ| ∂P < 2 * μ`. -/
theorem mad_lt_two_mul_mean_of_mem_meanMadUpper {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (hμ : 0 < μ) :
    ∫ x, |x - μ| ∂P < 2 * μ := by
  rcases hP with ⟨_, hInt, hnn, hmean, _⟩
  have hint_abs : Integrable (fun x : ℝ ↦ |x - μ|) P := integrable_abs_sub_const hInt μ
  have hint_add : Integrable (fun x : ℝ ↦ x + μ) P := hInt.add (integrable_const μ)
  have hint_diff : Integrable (fun x : ℝ ↦ (x + μ) - |x - μ|) P := hint_add.sub hint_abs
  have hle_ae : ∀ᵐ x ∂P, |x - μ| ≤ x + μ := by
    filter_upwards [hnn] with x hx
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hint_add_val : ∫ x, (x + μ) ∂P = 2 * μ := by
    rw [integral_add (f := fun x : ℝ ↦ x) (g := fun _ ↦ μ) hInt (integrable_const μ),
      integral_const, probReal_univ, one_smul, hmean]
    ring
  have hle : ∫ x, |x - μ| ∂P ≤ 2 * μ := by
    calc
      ∫ x, |x - μ| ∂P ≤ ∫ x, (x + μ) ∂P := integral_mono_ae hint_abs hint_add hle_ae
      _ = 2 * μ := hint_add_val
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff_zero : ∫ x, ((x + μ) - |x - μ|) ∂P = 0 := by
    rw [integral_sub hint_add hint_abs, hint_add_val, heq, sub_self]
  have hdiff_nn : 0 ≤ᵐ[P] fun x : ℝ ↦ (x + μ) - |x - μ| := by
    filter_upwards [hle_ae] with x hx
    exact sub_nonneg.mpr hx
  have hdiff_ae : (fun x : ℝ ↦ (x + μ) - |x - μ|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hint_diff).mp hdiff_zero
  have hx_zero : (fun x : ℝ ↦ x) =ᵐ[P] 0 := by
    filter_upwards [hnn, hdiff_ae] with x hx hdx
    simp only [Pi.zero_apply] at hdx ⊢
    have habs : |x - μ| = x + μ := (sub_eq_zero.mp hdx).symm
    rcases le_total x μ with hxm | hmx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxm)] at habs
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hmx)] at habs
      linarith
  have hmean_zero : ∫ x, x ∂P = 0 := by
    rw [integral_congr_ae hx_zero]
    simp
  linarith

/-- For `0 < μ`, every measure in `meanMadAmbiguitySet μ d` satisfies `d < 2 * μ`. -/
theorem lt_two_mul_mean_of_mem_meanMad {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ meanMadAmbiguitySet μ d) (hμ : 0 < μ) : d < 2 * μ := by
  have hlt := mad_lt_two_mul_mean_of_mem_meanMadUpper
    (meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP) hμ
  rwa [hP.2.2.2.2] at hlt

end AmbiguitySets

/-! ### Two-Point Extremal Family and Nonemptiness Characterization -/

section TwoPointExtremal

private lemma clampedWeight_eq_self {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    max 0 (min α 1) = α := by
  rw [min_eq_left hα₁, max_eq_right hα₀]

private lemma map_top_apply {α β : Type*} [MeasurableSpace β]
    (ν : @Measure α ⊤) (f : α → β) {s : Set β} (hs : MeasurableSet s) :
    @Measure.map α β ⊤ _ f ν s = ν (f ⁻¹' s) :=
  @Measure.map_apply α β ⊤ _ ν f (fun _ _ ↦ trivial) s hs

private lemma integrable_map_top {α β E : Type*} [NormedAddCommGroup E] [MeasurableSpace β]
    (ν : @Measure α ⊤) (φ : α → β) (f : β → E)
    (hfm : AEStronglyMeasurable f (@Measure.map α β ⊤ _ φ ν)) :
    Integrable f (@Measure.map α β ⊤ _ φ ν) ↔ Integrable (f ∘ φ) ν :=
  integrable_map_measure (m := ⊤) hfm (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial))

private lemma integral_map_top {α β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace β] (ν : @Measure α ⊤) (φ : α → β) (f : β → E)
    (hfm : AEStronglyMeasurable f (@Measure.map α β ⊤ _ φ ν)) :
    ∫ y, f y ∂(@Measure.map α β ⊤ _ φ ν) = ∫ x, f (φ x) ∂ν :=
  integral_map (m := ⊤) (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial)) hfm

private lemma ae_map_top_iff {α β : Type*} [MeasurableSpace β]
    (ν : @Measure α ⊤) (φ : α → β) {p : β → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ y ∂(@Measure.map α β ⊤ _ φ ν), p y) ↔ ∀ᵐ x ∂ν, p (φ x) :=
  ae_map_iff (mα := ⊤) (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial)) hp

private noncomputable def twoPointBaseMeasure (α : ℝ) :
    @Measure (Finset.univ : Finset (Fin 2)) ⊤ :=
  let w : ℝ := max 0 (min α 1)
  let p : Fin 2 → ℝ := binaryPrior w
  let hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ p i :=
    fun i _ ↦ (isProbDist_binaryPrior (le_max_left 0 _)
      (max_le zero_le_one (min_le_right α 1))).nonneg i
  let hp_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), p i = 1 := sum_binaryPrior w
  finsetWeightMeasure Finset.univ p hp_nn hp_sum

/-- Two-point probability measure on `ℝ` constructed via `ProbabilityTheory.finsetWeightMeasure`
on `Fin 2`, placing mass `α` at `μ - d / (2 * α)` and mass `1 - α` at `μ + d / (2 * (1 - α))`
for `α ∈ [0, 1]` (clamping `α` outside `[0, 1]`). -/
noncomputable def twoPointMeanMadMeasure (μ d α : ℝ) : Measure ℝ :=
  let w : ℝ := max 0 (min α 1)
  let p : Fin 2 → ℝ := binaryPrior w
  let hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ p i :=
    fun i _ ↦ (isProbDist_binaryPrior (le_max_left 0 _)
      (max_le zero_le_one (min_le_right α 1))).nonneg i
  let hp_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), p i = 1 := sum_binaryPrior w
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then μ - d / (2 * α) else μ + d / (2 * (1 - α))
  @Measure.map (Finset.univ : Finset (Fin 2)) ℝ ⊤ Real.measurableSpace
    (fun i ↦ x i.val) (finsetWeightMeasure Finset.univ p hp_nn hp_sum)

/-- Unfolding formula for `ProbabilityTheory.twoPointMeanMadMeasure`. -/
lemma twoPointMeanMadMeasure_def (μ d α : ℝ) :
    twoPointMeanMadMeasure μ d α =
      let w : ℝ := max 0 (min α 1)
      let p : Fin 2 → ℝ := binaryPrior w
      let hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ p i :=
        fun i _ ↦ (isProbDist_binaryPrior (le_max_left 0 _)
          (max_le zero_le_one (min_le_right α 1))).nonneg i
      let hp_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), p i = 1 := sum_binaryPrior w
      let x : Fin 2 → ℝ := fun i ↦ if i = 0 then μ - d / (2 * α) else μ + d / (2 * (1 - α))
      @Measure.map (Finset.univ : Finset (Fin 2)) ℝ ⊤ Real.measurableSpace
        (fun i ↦ x i.val) (finsetWeightMeasure Finset.univ p hp_nn hp_sum) :=
  rfl

private lemma twoPointMeanMadMeasure_eq_map_base (μ d α : ℝ) :
    twoPointMeanMadMeasure μ d α =
      @Measure.map (Finset.univ : Finset (Fin 2)) ℝ ⊤ Real.measurableSpace
        (fun i ↦ if i.val = 0 then μ - d / (2 * α) else μ + d / (2 * (1 - α)))
        (twoPointBaseMeasure α) :=
  rfl

/-- `ProbabilityTheory.twoPointMeanMadMeasure μ d α` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointMeanMadMeasure (μ d α : ℝ) :
    IsProbabilityMeasure (twoPointMeanMadMeasure μ d α) := by
  refine ⟨?_⟩
  rw [twoPointMeanMadMeasure_def]
  dsimp only
  rw [map_top_apply _ _ MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ (m0 := ⊤)

/-- Canonical `IsProbabilityMeasure` instance for `ProbabilityTheory.twoPointMeanMadMeasure`. -/
instance instIsProbabilityMeasureTwoPointMeanMadMeasure (μ d α : ℝ) :
    IsProbabilityMeasure (twoPointMeanMadMeasure μ d α) :=
  isProbabilityMeasure_twoPointMeanMadMeasure μ d α

private lemma aestronglyMeasurable_twoPointMeanMadMeasure {E : Type*} [NormedAddCommGroup E]
    (μ d α : ℝ) (f : ℝ → E) :
    AEStronglyMeasurable f (twoPointMeanMadMeasure μ d α) := by
  let x₀ : ℝ := μ - d / (2 * α)
  let x₁ : ℝ := μ + d / (2 * (1 - α))
  let g : ℝ → E := fun x ↦ if x = x₀ then f x₀ else if x = x₁ then f x₁ else 0
  have hg : StronglyMeasurable g :=
    StronglyMeasurable.ite (measurableSet_singleton x₀) stronglyMeasurable_const
      (StronglyMeasurable.ite (measurableSet_singleton x₁) stronglyMeasurable_const
        stronglyMeasurable_const)
  have hS : MeasurableSet ({x₀, x₁} : Set ℝ) := (measurableSet_singleton x₁).insert x₀
  have hnull : twoPointMeanMadMeasure μ d α ({x₀, x₁} : Set ℝ)ᶜ = 0 := by
    rw [twoPointMeanMadMeasure_def]
    dsimp only
    rw [map_top_apply _ _ hS.compl]
    have hempty :
        ((fun i : (Finset.univ : Finset (Fin 2)) ↦
          if i.val = 0 then x₀ else x₁) ⁻¹' ({x₀, x₁} : Set ℝ)ᶜ) = ∅ := by
      ext i
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_not]
      rcases i with ⟨i, _⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hempty, measure_empty]
  have hae : f =ᵐ[twoPointMeanMadMeasure μ d α] g := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{x₀, x₁}, mem_ae_iff.mpr hnull, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · simp [g]
    · by_cases h : x₁ = x₀
      · simp [g, h]
      · simp [g, h]
  exact hg.aestronglyMeasurable.congr hae.symm

/-- Every function `f : ℝ → E` into a normed group is integrable with respect to
`ProbabilityTheory.twoPointMeanMadMeasure μ d α`. -/
theorem integrable_twoPointMeanMadMeasure {E : Type*} [NormedAddCommGroup E]
    (μ d α : ℝ) (f : ℝ → E) :
    Integrable f (twoPointMeanMadMeasure μ d α) := by
  have hfm := aestronglyMeasurable_twoPointMeanMadMeasure μ d α f
  rw [twoPointMeanMadMeasure_eq_map_base] at hfm ⊢
  rw [integrable_map_top _ _ f hfm]
  have _ : @IsFiniteMeasure (Finset.univ : Finset (Fin 2)) (⊤ : MeasurableSpace _)
      (twoPointBaseMeasure α) :=
    ⟨by rw [twoPointBaseMeasure, measure_univ (m0 := ⊤)]; exact ENNReal.one_lt_top⟩
  exact Integrable.of_finite (m := ⊤) (μ := twoPointBaseMeasure α)

/-- The coordinate identity `id : ℝ → ℝ` belongs to `L²(twoPointMeanMadMeasure μ d α)`. -/
theorem memLp_id_twoPointMeanMadMeasure (μ d α : ℝ) :
    MemLp id 2 (twoPointMeanMadMeasure μ d α) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_twoPointMeanMadMeasure μ d α fun x ↦ x ^ 2)

/-- Explicit two-point integration formula under `ProbabilityTheory.twoPointMeanMadMeasure` for
`0 ≤ α ≤ 1`. -/
theorem integral_twoPointMeanMadMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ d α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : ℝ → E) :
    ∫ x, f x ∂twoPointMeanMadMeasure μ d α =
      α • f (μ - d / (2 * α)) + (1 - α) • f (μ + d / (2 * (1 - α))) := by
  rw [twoPointMeanMadMeasure_def]
  dsimp only
  rw [integral_map_top _ _ f (aestronglyMeasurable_twoPointMeanMadMeasure μ d α f),
    finsetWeightMeasure_def,
    @PMF.integral_eq_sum (Finset.univ : Finset (Fin 2))
      (⊤ : MeasurableSpace (Finset.univ : Finset (Fin 2))) _ E _ _ _ _
      (finsetWeightPMF Finset.univ _ _ _) _]
  dsimp only
  simp_rw [finsetWeightPMF_apply]
  let w : ℝ := max 0 (min α 1)
  let p : Fin 2 → ℝ := binaryPrior w
  let g : Fin 2 → E := fun i ↦
    (ENNReal.ofReal (p i)).toReal •
      f (if i = 0 then μ - d / (2 * α) else μ + d / (2 * (1 - α)))
  have hsum : (∑ a : (Finset.univ : Finset (Fin 2)), g a.val) = ∑ i : Fin 2, g i :=
    Fintype.sum_bijective Subtype.val
      ⟨Subtype.val_injective, fun i ↦ ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
      (fun a ↦ g a.val) g (fun _ ↦ rfl)
  refine hsum.trans ?_
  rw [Fin.sum_univ_two]
  simp only [g, p, binaryPrior_zero, binaryPrior_one, w,
    clampedWeight_eq_self hα₀ hα₁, Fin.isValue, ↓reduceIte,
    ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right h10]

/-- For `0 ≤ d`, `d / (2 * μ) ≤ α`, `α < 1`, and `0 < μ`,
`ProbabilityTheory.twoPointMeanMadMeasure μ d α` belongs to `meanMadAmbiguitySet μ d`. -/
theorem twoPointMeanMadMeasure_mem_meanMadAmbiguitySet {μ d α : ℝ}
    (hd : 0 ≤ d) (hα_low : d / (2 * μ) ≤ α) (hα_high : α < 1) (hμ : 0 < μ) :
    twoPointMeanMadMeasure μ d α ∈ meanMadAmbiguitySet μ d := by
  have hα₀ : 0 ≤ α := (div_nonneg hd (by positivity)).trans hα_low
  have hα₁ : α ≤ 1 := hα_high.le
  have h1α : 0 < 1 - α := sub_pos.mpr hα_high
  have hleft_nn : 0 ≤ d / (2 * α) := div_nonneg hd (mul_nonneg two_pos.le hα₀)
  have hright_nn : 0 ≤ d / (2 * (1 - α)) := div_nonneg hd (mul_nonneg two_pos.le h1α.le)
  have hα_mul : α * (d / (2 * α)) = d / 2 := by
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · have hd0 : d = 0 := by
        have hnonpos : d / (2 * μ) ≤ 0 := hα_low
        have hle0 : d ≤ 0 := (div_nonpos_iff.mp hnonpos).elim
          (fun ⟨_, h⟩ ↦ absurd h (not_le_of_gt (mul_pos two_pos hμ))) And.left
        exact le_antisymm hle0 hd
      simp [hd0]
    · field_simp [hα_pos.ne']
  have h1α_mul : (1 - α) * (d / (2 * (1 - α))) = d / 2 := by
    field_simp [h1α.ne']
  refine ⟨isProbabilityMeasure_twoPointMeanMadMeasure μ d α,
    integrable_twoPointMeanMadMeasure μ d α id, ?_, ?_, ?_⟩
  · rw [twoPointMeanMadMeasure_def]
    dsimp only
    rw [ae_map_top_iff _ _ measurableSet_Ici]
    refine ae_of_all _ fun i ↦ ?_
    rcases i with ⟨i, _⟩
    fin_cases i
    · split_ifs with h
      · rw [sub_nonneg]
        rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
        · simpa using hμ.le
        · rw [div_le_iff₀ (by positivity)]
          have hd_le : d ≤ α * (2 * μ) := (div_le_iff₀ (by positivity)).mp hα_low
          linarith
      · exact absurd rfl h
    · split_ifs with h
      · have h01 : (1 : Fin 2) ≠ 0 := by decide
        exact absurd h h01
      · exact add_nonneg hμ.le hright_nn
  · rw [integral_twoPointMeanMadMeasure hα₀ hα₁ (fun x : ℝ ↦ x)]
    simp only [smul_eq_mul]
    linarith
  · rw [integral_twoPointMeanMadMeasure hα₀ hα₁ (fun x ↦ |x - μ|)]
    have habs0 : |(μ - d / (2 * α)) - μ| = d / (2 * α) := by
      rw [show (μ - d / (2 * α)) - μ = -(d / (2 * α)) by ring, abs_neg, abs_of_nonneg hleft_nn]
    have habs1 : |(μ + d / (2 * (1 - α))) - μ| = d / (2 * (1 - α)) := by
      rw [show (μ + d / (2 * (1 - α))) - μ = d / (2 * (1 - α)) by ring, abs_of_nonneg hright_nn]
    simp only [smul_eq_mul, habs0, habs1]
    linarith

/-- Variance of the coordinate identity under `ProbabilityTheory.twoPointMeanMadMeasure μ d α`
for `0 < α < 1`: `Var[id; twoPointMeanMadMeasure μ d α] = d ^ 2 / (4 * α) + d ^ 2 / (4 * (1 - α))`.
-/
theorem variance_id_twoPointMeanMadMeasure {μ d α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Var[id; twoPointMeanMadMeasure μ d α] = d ^ 2 / (4 * α) + d ^ 2 / (4 * (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hmean : ∫ x, x ∂twoPointMeanMadMeasure μ d α = μ := by
    rw [integral_twoPointMeanMadMeasure hα₀.le hα₁.le (fun x : ℝ ↦ x)]
    simp only [smul_eq_mul]
    field_simp [hα₀.ne', h1α.ne']
    ring
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, hmean]
  rw [integral_twoPointMeanMadMeasure hα₀.le hα₁.le (fun x ↦ (x - μ) ^ 2)]
  simp only [smul_eq_mul]
  field_simp [hα₀.ne', h1α.ne']
  ring

/-- Real-valued measure of a measurable set `s : Set ℝ` under
`ProbabilityTheory.twoPointMeanMadMeasure μ d α` for `0 ≤ α ≤ 1`. -/
theorem twoPointMeanMadMeasure_real_apply {μ d α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (twoPointMeanMadMeasure μ d α).real s =
      s.indicator (fun _ ↦ α) (μ - d / (2 * α)) +
        s.indicator (fun _ ↦ 1 - α) (μ + d / (2 * (1 - α))) := by
  classical
  rw [← integral_indicator_one hs,
    integral_twoPointMeanMadMeasure hα₀ hα₁ (s.indicator 1)]
  simp only [smul_eq_mul, Set.indicator, Pi.one_apply]
  split_ifs <;> ring

/-- Real-valued upper-tail probability `(twoPointMeanMadMeasure μ d α).real (Set.Ici t)` for
`0 ≤ α ≤ 1` and `t : ℝ`. -/
theorem twoPointMeanMadMeasure_real_Ici {μ d α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t : ℝ) :
    (twoPointMeanMadMeasure μ d α).real (Set.Ici t) =
      (if t ≤ μ - d / (2 * α) then α else 0) +
        (if t ≤ μ + d / (2 * (1 - α)) then 1 - α else 0) := by
  rw [twoPointMeanMadMeasure_real_apply hα₀ hα₁ measurableSet_Ici]
  simp [Set.indicator_apply]

/-- Between the two support atoms `μ - d / (2 * α) < t ≤ μ + d / (2 * (1 - α))`, the upper-tail
probability of `twoPointMeanMadMeasure μ d α` equals `1 - α`. -/
theorem twoPointMeanMadMeasure_real_Ici_of_lt_of_le {μ d α t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (ht_low : μ - d / (2 * α) < t) (ht_high : t ≤ μ + d / (2 * (1 - α))) :
    (twoPointMeanMadMeasure μ d α).real (Set.Ici t) = 1 - α := by
  rw [twoPointMeanMadMeasure_real_Ici hα₀ hα₁ t]
  split_ifs <;> linarith

/-- Below the left support atom `t ≤ μ - d / (2 * α)` (with `0 ≤ d`), the upper-tail probability
of `twoPointMeanMadMeasure μ d α` equals `1`. -/
theorem twoPointMeanMadMeasure_real_Ici_of_le {μ d α t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hd : 0 ≤ d) (ht : t ≤ μ - d / (2 * α)) :
    (twoPointMeanMadMeasure μ d α).real (Set.Ici t) = 1 := by
  have h1 : 0 ≤ d / (2 * α) := div_nonneg hd (mul_nonneg two_pos.le hα₀)
  have h2 : 0 ≤ d / (2 * (1 - α)) := div_nonneg hd (mul_nonneg two_pos.le (sub_nonneg.mpr hα₁))
  rw [twoPointMeanMadMeasure_real_Ici hα₀ hα₁ t]
  split_ifs <;> linarith

/-- Strictly above the right support atom `μ + d / (2 * (1 - α)) < t` (with `0 ≤ d`), the
upper-tail probability of `twoPointMeanMadMeasure μ d α` equals `0`. -/
theorem twoPointMeanMadMeasure_real_Ici_of_gt {μ d α t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hd : 0 ≤ d) (ht : μ + d / (2 * (1 - α)) < t) :
    (twoPointMeanMadMeasure μ d α).real (Set.Ici t) = 0 := by
  have h1 : 0 ≤ d / (2 * α) := div_nonneg hd (mul_nonneg two_pos.le hα₀)
  have h2 : 0 ≤ d / (2 * (1 - α)) := div_nonneg hd (mul_nonneg two_pos.le (sub_nonneg.mpr hα₁))
  rw [twoPointMeanMadMeasure_real_Ici hα₀ hα₁ t]
  split_ifs <;> linarith

/-- Feasibility characterization for exact mean–MAD ambiguity sets: for `0 < μ`,
`meanMadAmbiguitySet μ d` is nonempty if and only if `0 ≤ d ∧ d < 2 * μ`. -/
theorem nonempty_meanMadAmbiguitySet_iff {μ d : ℝ} (hμ : 0 < μ) :
    (meanMadAmbiguitySet μ d).Nonempty ↔ 0 ≤ d ∧ d < 2 * μ := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨nonneg_mad_of_mem_meanMad hP, lt_two_mul_mean_of_mem_meanMad hP hμ⟩
  · rintro ⟨hd, hd_lt⟩
    have hα_high : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
    exact ⟨twoPointMeanMadMeasure μ d (d / (2 * μ)),
      twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd le_rfl hα_high hμ⟩

/-- Feasibility characterization for upper-bounded mean–MAD ambiguity sets: for `0 ≤ μ`,
`meanMadUpperAmbiguitySet μ d` is nonempty if and only if `0 ≤ d`. -/
theorem nonempty_meanMadUpperAmbiguitySet_iff {μ d : ℝ} (hμ : 0 ≤ μ) :
    (meanMadUpperAmbiguitySet μ d).Nonempty ↔ 0 ≤ d :=
  ⟨fun ⟨_, hP⟩ ↦ nonneg_mad_of_mem_meanMadUpper hP,
    fun hd ↦ ⟨Measure.dirac μ, dirac_mem_meanMadUpperAmbiguitySet hμ hd⟩⟩

end TwoPointExtremal

/-! ### Upper-Tail Partial Expectation and Tail Probability Bounds -/

section UpperTailBounds

private lemma indicator_Ici_id_le {μ t : ℝ} (hμ : 0 ≤ μ) (ht : μ < t) (x : ℝ) :
    Set.indicator (Set.Ici t) id x ≤ (t / (2 * (t - μ))) * ((x - μ) + |x - μ|) := by
  have htμ : 0 < t - μ := sub_pos.mpr ht
  have ht_pos : 0 < t := hμ.trans_lt ht
  by_cases hx : t ≤ x
  · have hmem : x ∈ Set.Ici t := hx
    have hxμ : 0 ≤ x - μ := sub_nonneg.mpr (ht.le.trans hx)
    rw [Set.indicator_of_mem hmem, id_eq, abs_of_nonneg hxμ,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have hnmem : x ∉ Set.Ici t := hx
    rw [Set.indicator_of_notMem hnmem]
    have hcoeff : 0 ≤ t / (2 * (t - μ)) := div_nonneg ht_pos.le (by positivity)
    have hhinge : 0 ≤ (x - μ) + |x - μ| := by linarith [neg_abs_le (x - μ)]
    exact mul_nonneg hcoeff hhinge

private lemma indicator_Ici_one_le {μ t : ℝ} (ht : μ < t) (x : ℝ) :
    Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ≤ ((x - μ) + |x - μ|) / (2 * (t - μ)) := by
  have htμ : 0 < t - μ := sub_pos.mpr ht
  by_cases hx : t ≤ x
  · have hmem : x ∈ Set.Ici t := hx
    have hxμ : 0 ≤ x - μ := sub_nonneg.mpr (ht.le.trans hx)
    rw [Set.indicator_of_mem hmem, abs_of_nonneg hxμ, le_div_iff₀ (by positivity)]
    linarith
  · have hnmem : x ∉ Set.Ici t := hx
    rw [Set.indicator_of_notMem hnmem]
    exact div_nonneg (by linarith [neg_abs_le (x - μ)]) (by positivity)

private lemma integral_sub_add_abs_le {P : Measure ℝ} [IsProbabilityMeasure P] {μ d : ℝ}
    (hInt : Integrable id P) (hmean : ∫ x, x ∂P = μ) (hmad : ∫ x, |x - μ| ∂P ≤ d) :
    ∫ x, ((x - μ) + |x - μ|) ∂P ≤ d := by
  have hint_sub : Integrable (fun x : ℝ ↦ x - μ) P := integrable_sub_const hInt μ
  have hint_abs : Integrable (fun x : ℝ ↦ |x - μ|) P := integrable_abs_sub_const hInt μ
  rw [integral_add hint_sub hint_abs,
    integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ μ) hInt (integrable_const μ),
    integral_const, probReal_univ, one_smul, hmean]
  linarith

/-- Sharp upper-tail partial expectation bound over `ProbabilityTheory.meanMadUpperAmbiguitySet`:
for any `P ∈ meanMadUpperAmbiguitySet μ d` and threshold `μ < t`,
`∫ x in Set.Ici t, x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2`. -/
theorem setIntegral_id_Ici_le_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    ∫ x in Set.Ici t, x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2 := by
  have hμ : 0 ≤ μ := nonneg_mean_of_mem_meanMadUpper hP
  rcases hP with ⟨_, hInt, _, hmean, hmad⟩
  have htμ : 0 < t - μ := sub_pos.mpr ht
  have ht_pos : 0 < t := hμ.trans_lt ht
  have hint_ind : Integrable (Set.indicator (Set.Ici t) id) P :=
    hInt.indicator measurableSet_Ici
  have hint_hinge : Integrable (fun x : ℝ ↦ (x - μ) + |x - μ|) P :=
    (integrable_sub_const hInt μ).add (integrable_abs_sub_const hInt μ)
  have hint_rhs : Integrable (fun x : ℝ ↦ (t / (2 * (t - μ))) * ((x - μ) + |x - μ|)) P :=
    hint_hinge.const_mul _
  rw [← integral_indicator measurableSet_Ici]
  calc
    ∫ x, Set.indicator (Set.Ici t) id x ∂P
        ≤ ∫ x, (t / (2 * (t - μ))) * ((x - μ) + |x - μ|) ∂P :=
          integral_mono hint_ind hint_rhs (indicator_Ici_id_le hμ ht)
    _ = (t / (2 * (t - μ))) * ∫ x, ((x - μ) + |x - μ|) ∂P :=
          integral_const_mul _ _
    _ ≤ (t / (2 * (t - μ))) * d :=
          mul_le_mul_of_nonneg_left (integral_sub_add_abs_le hInt hmean hmad)
            (div_nonneg ht_pos.le (by positivity))
    _ = d / (2 * (t - μ)) * μ + d / 2 := by
          field_simp [htμ.ne']
          ring

/-- Multiplicative indicator form of `ProbabilityTheory.setIntegral_id_Ici_le_of_mem_meanMadUpper`:
for any `P ∈ meanMadUpperAmbiguitySet μ d` and threshold `μ < t`,
`∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2`. -/
theorem integral_mul_indicator_Ici_le_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2 := by
  have heq : (fun x : ℝ ↦ x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x) =
      Set.indicator (Set.Ici t) id := by
    ext x
    by_cases hx : x ∈ Set.Ici t <;> simp [hx]
  rw [heq, integral_indicator measurableSet_Ici]
  exact setIntegral_id_Ici_le_of_mem_meanMadUpper hP ht

/-- Indicator-function form of `ProbabilityTheory.setIntegral_id_Ici_le_of_mem_meanMadUpper`:
for any `P ∈ meanMadUpperAmbiguitySet μ d` and threshold `μ < t`,
`∫ x, Set.indicator (Set.Ici t) id x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2`. -/
theorem integral_indicator_Ici_id_le_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    ∫ x, Set.indicator (Set.Ici t) id x ∂P ≤ d / (2 * (t - μ)) * μ + d / 2 := by
  rw [integral_indicator measurableSet_Ici]
  exact setIntegral_id_Ici_le_of_mem_meanMadUpper hP ht

/-- Upper-tail probability bound over `ProbabilityTheory.meanMadUpperAmbiguitySet`:
for any `P ∈ meanMadUpperAmbiguitySet μ d` and threshold `μ < t`,
`P.real (Set.Ici t) ≤ d / (2 * (t - μ))`. -/
theorem measureReal_Ici_le_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    P.real (Set.Ici t) ≤ d / (2 * (t - μ)) := by
  rcases hP with ⟨_, hInt, _, hmean, hmad⟩
  have htμ : 0 < t - μ := sub_pos.mpr ht
  have hint_ind : Integrable (Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hint_hinge : Integrable (fun x : ℝ ↦ (x - μ) + |x - μ|) P :=
    (integrable_sub_const hInt μ).add (integrable_abs_sub_const hInt μ)
  have hint_rhs : Integrable (fun x : ℝ ↦ ((x - μ) + |x - μ|) / (2 * (t - μ))) P :=
    hint_hinge.div_const _
  rw [← integral_indicator_one measurableSet_Ici]
  calc
    ∫ x, Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P
        ≤ ∫ x, ((x - μ) + |x - μ|) / (2 * (t - μ)) ∂P :=
          integral_mono hint_ind hint_rhs (indicator_Ici_one_le ht)
    _ = (∫ x, ((x - μ) + |x - μ|) ∂P) / (2 * (t - μ)) :=
          integral_div _ _
    _ ≤ d / (2 * (t - μ)) :=
          div_le_div_of_nonneg_right (integral_sub_add_abs_le hInt hmean hmad) (by positivity)

/-- Two-point sharpness witness for `ProbabilityTheory.setIntegral_id_Ici_le_of_mem_meanMadUpper`:
for `0 < μ`, `0 ≤ d < 2 * μ`, `μ < t`, and `μ + d / (2 * (1 - d / (2 * μ))) ≤ t`, there exists
`P ∈ meanMadAmbiguitySet μ d` attaining `∫ x in Set.Ici t, x ∂P = d / (2 * (t - μ)) * μ + d / 2`.
-/
theorem exists_twoPointMeanMadMeasure_setIntegral_id_Ici_eq {μ d t : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (ht_gt : μ < t)
    (ht : μ + d / (2 * (1 - d / (2 * μ))) ≤ t) :
    ∃ P ∈ meanMadAmbiguitySet μ d,
      ∫ x in Set.Ici t, x ∂P = d / (2 * (t - μ)) * μ + d / 2 := by
  have htμ : 0 < t - μ := sub_pos.mpr ht_gt
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · refine ⟨twoPointMeanMadMeasure μ 0 (1 / 2),
      twoPointMeanMadMeasure_mem_meanMadAmbiguitySet le_rfl (by simp) (by norm_num) hμ, ?_⟩
    rw [← integral_indicator measurableSet_Ici,
      integral_twoPointMeanMadMeasure (by norm_num) (by norm_num)
        (Set.indicator (Set.Ici t) (fun x : ℝ ↦ x))]
    have hnmem : μ ∉ Set.Ici t := ht_gt.not_ge
    simp [hnmem]
  · let α : ℝ := 1 - d / (2 * (t - μ))
    have h1α_pos : 0 < 1 - α := by
      dsimp [α]
      rw [sub_sub_cancel]
      exact div_pos hd_pos (mul_pos two_pos htμ)
    have hα_high : α < 1 := sub_lt_self 1 (div_pos hd_pos (mul_pos two_pos htμ))
    have h1_sub_pos : 0 < 1 - d / (2 * μ) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr hd_lt)
    have hα_low : d / (2 * μ) ≤ α := by
      have h1 : d / (2 * (1 - d / (2 * μ))) ≤ t - μ := by linarith
      have h2 : d ≤ (t - μ) * (2 * (1 - d / (2 * μ))) :=
        (div_le_iff₀ (by positivity)).mp h1
      have h3 : d / (2 * (t - μ)) ≤ 1 - d / (2 * μ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      dsimp [α]
      linarith
    have hα₀ : 0 ≤ α := (div_nonneg hd (by positivity)).trans hα_low
    refine ⟨twoPointMeanMadMeasure μ d α,
      twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd hα_low hα_high hμ, ?_⟩
    rw [← integral_indicator measurableSet_Ici,
      integral_twoPointMeanMadMeasure hα₀ hα_high.le (Set.indicator (Set.Ici t) (fun x : ℝ ↦ x))]
    have hleft_nmem : μ - d / (2 * α) ∉ Set.Ici t := by
      simp only [Set.mem_Ici, not_le]
      have hnonneg : 0 ≤ d / (2 * α) := div_nonneg hd (mul_nonneg two_pos.le hα₀)
      linarith
    have hright_eq : μ + d / (2 * (1 - α)) = t := by
      have h1α_eq : 1 - α = d / (2 * (t - μ)) := by
        dsimp [α]
        ring
      rw [h1α_eq]
      field_simp [hd_pos.ne', htμ.ne']
      ring
    have hright_mem : μ + d / (2 * (1 - α)) ∈ Set.Ici t := by
      rw [hright_eq]
      exact le_rfl
    rw [Set.indicator_of_notMem hleft_nmem, Set.indicator_of_mem hright_mem]
    simp only [smul_eq_mul, mul_zero, zero_add, hright_eq]
    have h1α_eq : 1 - α = d / (2 * (t - μ)) := by
      dsimp [α]
      ring
    rw [h1α_eq]
    field_simp [htμ.ne']
    ring

end UpperTailBounds

end ProbabilityTheory
