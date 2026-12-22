module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Popoviciu and Bhatia–Davis Variance Equality Characterizations

This module complements Mathlib's `ProbabilityTheory.variance_le_sub_mul_sub` (Bhatia–Davis) and
`ProbabilityTheory.variance_le_sq_of_bounded` (Popoviciu) with exact algebraic defect identities,
necessary and sufficient equality characterizations on general probability spaces, a `PMF` and
`Finset`-weighted probability space bridge without extraneous `[DecidableEq]` assumptions, and
sharpness and boundary witnesses.

## Main declarations

- `ProbabilityTheory.sub_mul_sub_sub_variance_eq_integral`,
  `ProbabilityTheory.sq_sub_variance_eq_integral_add`: exact variance defect identities relating
  `(b - μ[X]) * (μ[X] - a) - Var[X; μ]` and `((b - a) / 2) ^ 2 - Var[X; μ]` to
  `∫ ω, (b - X ω) * (X ω - a) ∂μ` and `(μ[X] - (a + b) / 2) ^ 2`.
- `ProbabilityTheory.variance_eq_sub_mul_sub_iff`: Bhatia–Davis equality characterization,
  `Var[X; μ] = (b - μ[X]) * (μ[X] - a) ↔ ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b`.
- `ProbabilityTheory.variance_eq_sq_of_bounded_iff_ae_and_integral`,
  `ProbabilityTheory.variance_eq_sq_of_bounded_iff`,
  `ProbabilityTheory.variance_eq_sq_of_bounded_iff_measureReal`: Popoviciu equality
  characterizations in almost-everywhere plus mean form (all `a ≤ b`) and exact half-mass endpoint
  forms (for `a < b`).
- `ProbabilityTheory.finsetWeightPMF`, `ProbabilityTheory.finsetWeightMeasure`,
  `ProbabilityTheory.integral_finsetWeightMeasure`,
  `ProbabilityTheory.variance_finsetWeightMeasure`,
  `ProbabilityTheory.finsetWeightMeasure_real_setOf`: `PMF` and discrete `Measure` bridge for
  nonnegative unit-sum weights on an arbitrary `Finset ι`, reusing `IsProbDist.toPMF`.
- `ProbabilityTheory.finset_variance_le_sub_mul_sub`,
  `ProbabilityTheory.finset_variance_eq_sub_mul_sub_iff`,
  `ProbabilityTheory.finset_variance_le_sq_of_bounded`,
  `ProbabilityTheory.finset_variance_eq_sq_of_bounded_iff`,
  `ProbabilityTheory.finset_mem_pair_of_variance_eq_sq`: `Finset`-weighted Bhatia–Davis and
  Popoviciu bounds, equality characterizations, and full-support endpoint membership.
- `ProbabilityTheory.exists_finTwo_popoviciu_eq_witness`,
  `ProbabilityTheory.exists_finTwo_bhatia_davis_eq_witness`,
  `ProbabilityTheory.const_variance_eq_sq_and_measure_ne_half`: two-point symmetric and asymmetric
  extremal witnesses on `Fin 2` and degenerate `a = b` boundary counterexample.

## References

* Marc Stephan, *Sharpness characterizes Hill functions*, arXiv:2606.11426 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### Exact Variance Defect Identities and Equality Characterizations -/

section BoundedVarianceEquality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : ℝ} {X : Ω → ℝ}

private lemma integrable_sub_mul_sub (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ (b - X ω) * (X ω - a)) μ := by
  have hmem : MemLp X 2 μ := memLp_of_bounded h hX.aestronglyMeasurable 2
  have hX1 : Integrable X μ := hmem.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hmem.integrable_sq
  have h_eq : (fun ω ↦ (b - X ω) * (X ω - a)) =
      fun ω ↦ -(X ω ^ 2) + (a + b) * X ω - a * b := by
    ext ω
    ring
  rw [h_eq]
  exact ((hX2.neg).add (hX1.const_mul (a + b))).sub (integrable_const (a * b))

/-- Exact Bhatia–Davis variance defect identity: for an a.e.-measurable random variable `X`
bounded a.e. in `[a, b]` under a probability measure `μ`,
`(b - μ[X]) * (μ[X] - a) - Var[X; μ] = ∫ ω, (b - X ω) * (X ω - a) ∂μ`. -/
theorem sub_mul_sub_sub_variance_eq_integral
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    (b - μ[X]) * (μ[X] - a) - Var[X; μ] = ∫ ω, (b - X ω) * (X ω - a) ∂μ := by
  have hmem : MemLp X 2 μ := memLp_of_bounded h hX.aestronglyMeasurable 2
  have hX1 : Integrable X μ := hmem.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hmem.integrable_sq
  have hvar : Var[X; μ] = μ[X ^ 2] - μ[X] ^ 2 := variance_eq_sub hmem
  have hint : ∫ ω, (b - X ω) * (X ω - a) ∂μ = -μ[X ^ 2] + (a + b) * μ[X] - a * b := by
    have h_eq : (fun ω ↦ (b - X ω) * (X ω - a)) =
        fun ω ↦ -(X ω ^ 2) + (a + b) * X ω - a * b := by
      ext ω
      ring
    rw [h_eq, integral_sub (f := fun ω ↦ -X ω ^ 2 + (a + b) * X ω) (g := fun _ ↦ a * b)
      (hX2.neg.add (hX1.const_mul (a + b))) (integrable_const (a * b)),
      integral_add (f := fun ω ↦ -X ω ^ 2) (g := fun ω ↦ (a + b) * X ω)
        hX2.neg (hX1.const_mul (a + b)),
      integral_neg, integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  rw [hvar, hint]
  ring

/-- Exact Popoviciu variance defect identity: for an a.e.-measurable random variable `X` bounded
a.e. in `[a, b]` under a probability measure `μ`,
`((b - a) / 2) ^ 2 - Var[X; μ] = ∫ ω, (b - X ω) * (X ω - a) ∂μ + (μ[X] - (a + b) / 2) ^ 2`. -/
theorem sq_sub_variance_eq_integral_add
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    ((b - a) / 2) ^ 2 - Var[X; μ] =
      ∫ ω, (b - X ω) * (X ω - a) ∂μ + (μ[X] - (a + b) / 2) ^ 2 := by
  have hbd := sub_mul_sub_sub_variance_eq_integral h hX
  linarith [show ((b - a) / 2) ^ 2 - (b - μ[X]) * (μ[X] - a) =
    (μ[X] - (a + b) / 2) ^ 2 by ring]

omit [IsProbabilityMeasure μ] in
private lemma nonneg_ae_sub_mul_sub (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    0 ≤ᵐ[μ] fun ω ↦ (b - X ω) * (X ω - a) := by
  filter_upwards [h] with ω hω
  exact mul_nonneg (sub_nonneg.mpr hω.2) (sub_nonneg.mpr hω.1)

/-- **Bhatia–Davis equality characterization**: for an a.e.-measurable random variable `X` bounded
a.e. in `[a, b]` under a probability measure `μ`, equality holds in `variance_le_sub_mul_sub` if
and only if `X ω = a ∨ X ω = b` for `μ`-almost every `ω`. -/
theorem variance_eq_sub_mul_sub_iff
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    Var[X; μ] = (b - μ[X]) * (μ[X] - a) ↔ ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b := by
  have hdef := sub_mul_sub_sub_variance_eq_integral h hX
  have hint := integrable_sub_mul_sub h hX
  have hnn := nonneg_ae_sub_mul_sub h
  constructor
  · intro hvar
    have hzero : ∫ ω, (b - X ω) * (X ω - a) ∂μ = 0 := by linarith
    rw [integral_eq_zero_iff_of_nonneg_ae hnn hint] at hzero
    filter_upwards [hzero] with ω hω
    change (b - X ω) * (X ω - a) = 0 at hω
    rcases mul_eq_zero.mp hω with hb | ha
    · exact Or.inr (sub_eq_zero.mp hb).symm
    · exact Or.inl (sub_eq_zero.mp ha)
  · intro hae
    have hzero_ae : (fun ω ↦ (b - X ω) * (X ω - a)) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      rcases hω with rfl | rfl <;> simp
    have hzero : ∫ ω, (b - X ω) * (X ω - a) ∂μ = 0 := by
      simp [integral_congr_ae hzero_ae]
    linarith

/-- **Popoviciu equality characterization (almost-everywhere and mean form)**: for an
a.e.-measurable random variable `X` bounded a.e. in `[a, b]` under a probability measure `μ`,
`Var[X; μ] = ((b - a) / 2) ^ 2` if and only if `X ω = a ∨ X ω = b` `μ`-a.e. and
`μ[X] = (a + b) / 2`. -/
theorem variance_eq_sq_of_bounded_iff_ae_and_integral
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    Var[X; μ] = ((b - a) / 2) ^ 2 ↔
      (∀ᵐ ω ∂μ, X ω = a ∨ X ω = b) ∧ μ[X] = (a + b) / 2 := by
  have hdef := sq_sub_variance_eq_integral_add h hX
  have hint_nn : 0 ≤ ∫ ω, (b - X ω) * (X ω - a) ∂μ :=
    integral_nonneg_of_ae (nonneg_ae_sub_mul_sub h)
  have hsq_nn : 0 ≤ (μ[X] - (a + b) / 2) ^ 2 := sq_nonneg _
  have hbd_iff := variance_eq_sub_mul_sub_iff h hX
  have hsub := sub_mul_sub_sub_variance_eq_integral h hX
  constructor
  · intro hvar
    have hsum : ∫ ω, (b - X ω) * (X ω - a) ∂μ + (μ[X] - (a + b) / 2) ^ 2 = 0 := by linarith
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hint_nn hsq_nn).mp hsum
    have hmean : μ[X] = (a + b) / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hae : ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b := by
      rw [← hbd_iff]
      linarith
    exact ⟨hae, hmean⟩
  · rintro ⟨hae, hmean⟩
    have hbd : Var[X; μ] = (b - μ[X]) * (μ[X] - a) := hbd_iff.mpr hae
    have h1 : ∫ ω, (b - X ω) * (X ω - a) ∂μ = 0 := by linarith
    have h2 : (μ[X] - (a + b) / 2) ^ 2 = 0 := by simp [hmean]
    linarith

private lemma integral_eq_of_ae_mem_pair (hab : a < b) (hX : AEMeasurable X μ)
    (hae : ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b) :
    μ.real {ω | X ω = a} + μ.real {ω | X ω = b} = 1 ∧
      μ[X] = a * μ.real {ω | X ω = a} + b * μ.real {ω | X ω = b} := by
  let A : Set Ω := {ω | X ω = a}
  let B : Set Ω := {ω | X ω = b}
  have hA_nm : NullMeasurableSet A μ := hX.nullMeasurable (measurableSet_singleton a)
  have hB_nm : NullMeasurableSet B μ := hX.nullMeasurable (measurableSet_singleton b)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hωA hωB ↦
    hab.ne (hωA.symm.trans hωB)
  have hcompl_null : μ (A ∪ B)ᶜ = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext ω
    simp [A, B, not_or]
  have hunion_one : μ (A ∪ B) = 1 := by
    have hprob := prob_compl_eq_one_sub₀ (hA_nm.union hB_nm)
    rw [hcompl_null] at hprob
    exact le_antisymm prob_le_one (by
      have h1 : (1 : ℝ≥0∞) ≤ μ (A ∪ B) := by
        have hzero : 1 - μ (A ∪ B) = 0 := hprob.symm
        exact tsub_eq_zero_iff_le.mp hzero
      exact h1)
  have hunion_real : μ.real (A ∪ B) = 1 := by
    rw [measureReal_def, hunion_one, ENNReal.toReal_one]
  have hsum_real : μ.real A + μ.real B = 1 := by
    rw [← measureReal_union₀ hB_nm hdisj.aedisjoint (measure_ne_top μ A) (measure_ne_top μ B),
      hunion_real]
  have hX_ae : X =ᵐ[μ] fun ω ↦ A.indicator (fun _ ↦ a) ω + B.indicator (fun _ ↦ b) ω := by
    filter_upwards [hae] with ω hω
    rcases hω with hωa | hωb
    · have hmemA : ω ∈ A := hωa
      have hnotB : ω ∉ B := fun hmemB ↦ hab.ne (hωa.symm.trans hmemB)
      rw [Set.indicator_of_mem hmemA, Set.indicator_of_notMem hnotB, add_zero]
      exact hωa
    · have hmemB : ω ∈ B := hωb
      have hnotA : ω ∉ A := fun hmemA ↦ hab.ne (hmemA.symm.trans hωb)
      rw [Set.indicator_of_notMem hnotA, Set.indicator_of_mem hmemB, zero_add]
      exact hωb
  have hintA : Integrable (A.indicator fun _ ↦ a) μ := (integrable_const a).indicator₀ hA_nm
  have hintB : Integrable (B.indicator fun _ ↦ b) μ := (integrable_const b).indicator₀ hB_nm
  have hmean : μ[X] = a * μ.real A + b * μ.real B := by
    rw [integral_congr_ae hX_ae, integral_add hintA hintB,
      integral_indicator₀ hA_nm, integral_indicator₀ hB_nm,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  exact ⟨hsum_real, hmean⟩

/-- **Popoviciu equality characterization (real-valued half-mass form)**: for `a < b` and an
a.e.-measurable random variable `X` bounded a.e. in `[a, b]` under a probability measure `μ`,
`Var[X; μ] = ((b - a) / 2) ^ 2` if and only if `μ.real {ω | X ω = a} = 1 / 2` and
`μ.real {ω | X ω = b} = 1 / 2`. -/
theorem variance_eq_sq_of_bounded_iff_measureReal (hab : a < b)
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    Var[X; μ] = ((b - a) / 2) ^ 2 ↔
      μ.real {ω | X ω = a} = 1 / 2 ∧ μ.real {ω | X ω = b} = 1 / 2 := by
  rw [variance_eq_sq_of_bounded_iff_ae_and_integral h hX]
  let A : Set Ω := {ω | X ω = a}
  let B : Set Ω := {ω | X ω = b}
  have hA_nm : NullMeasurableSet A μ := hX.nullMeasurable (measurableSet_singleton a)
  have hB_nm : NullMeasurableSet B μ := hX.nullMeasurable (measurableSet_singleton b)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hωA hωB ↦
    hab.ne (hωA.symm.trans hωB)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  constructor
  · rintro ⟨hae, hmean⟩
    obtain ⟨hsum_real, hmean_eq⟩ := integral_eq_of_ae_mem_pair hab hX hae
    have hmulB : (b - a) * μ.real B = (b - a) * (1 / 2) := by
      calc
        (b - a) * μ.real B
            = a * μ.real {ω | X ω = a} + b * μ.real {ω | X ω = b} -
                a * (μ.real {ω | X ω = a} + μ.real {ω | X ω = b}) := by
              dsimp [B]
              ring
        _ = (a + b) / 2 - a * 1 := by rw [← hmean_eq, hmean, hsum_real]
        _ = (b - a) * (1 / 2) := by ring
    have hB_half : μ.real B = 1 / 2 := mul_left_cancel₀ hne hmulB
    have hA_half : μ.real A = 1 / 2 := by
      change μ.real {ω | X ω = a} = 1 / 2
      have hB_half' : μ.real {ω | X ω = b} = 1 / 2 := hB_half
      linarith
    exact ⟨hA_half, hB_half⟩
  · rintro ⟨hA_half, hB_half⟩
    have hunion_real : μ.real (A ∪ B) = 1 := by
      rw [measureReal_union₀ hB_nm hdisj.aedisjoint (measure_ne_top μ A) (measure_ne_top μ B)]
      linarith
    have hunion_one : μ (A ∪ B) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A ∪ B)), ← measureReal_def, hunion_real,
        ENNReal.ofReal_one]
    have hcompl_null : μ (A ∪ B)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub₀ (hA_nm.union hB_nm), hunion_one, tsub_self]
    have hae : ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b := by
      rw [ae_iff]
      convert hcompl_null using 2
      ext ω
      simp [A, B, not_or]
    obtain ⟨_, hmean_eq⟩ := integral_eq_of_ae_mem_pair hab hX hae
    have hmean : μ[X] = (a + b) / 2 := by
      rw [hmean_eq]
      change a * μ.real A + b * μ.real B = (a + b) / 2
      rw [hA_half, hB_half]
      ring
    exact ⟨hae, hmean⟩

/-- **Popoviciu equality characterization (`ℝ≥0∞`-valued half-mass form)**: for `a < b` and an
a.e.-measurable random variable `X` bounded a.e. in `[a, b]` under a probability measure `μ`,
`Var[X; μ] = ((b - a) / 2) ^ 2` if and only if `μ {ω | X ω = a} = 1 / 2` and
`μ {ω | X ω = b} = 1 / 2`. -/
theorem variance_eq_sq_of_bounded_iff (hab : a < b)
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    Var[X; μ] = ((b - a) / 2) ^ 2 ↔
      μ {ω | X ω = a} = 1 / 2 ∧ μ {ω | X ω = b} = 1 / 2 := by
  rw [variance_eq_sq_of_bounded_iff_measureReal hab h hX]
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hhalf_ofReal : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hiff (s : Set Ω) : μ.real s = 1 / 2 ↔ μ s = 1 / 2 := by
    constructor
    · intro hs
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ s), ← measureReal_def, hs, hhalf_ofReal]
    · intro hs
      rw [measureReal_def, hs, hhalf_toReal]
  exact and_congr (hiff _) (hiff _)

end BoundedVarianceEquality

/-! ### Finite-Set Weighted Probability Space (`PMF` & `Finset`) Bridge -/

section FinsetWeight

/-- Probability mass function on the subtype `s` induced by nonnegative weights `p : ι → ℝ`
summing to `1` over `s : Finset ι`, constructed via `ProbabilityTheory.IsProbDist.toPMF`. -/
noncomputable def finsetWeightPMF {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) : PMF s :=
  (isProbDist_iff.mpr ⟨fun i ↦ hp_nn i.val i.property,
    (Finset.sum_coe_sort s p).trans hp_sum⟩).toPMF

/-- Unfolding formula for `ProbabilityTheory.finsetWeightPMF`. -/
lemma finsetWeightPMF_def {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    finsetWeightPMF s p hp_nn hp_sum =
      (isProbDist_iff.mpr ⟨fun i ↦ hp_nn i.val i.property,
        (Finset.sum_coe_sort s p).trans hp_sum⟩).toPMF :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.finsetWeightPMF`. -/
@[simp, grind =]
lemma finsetWeightPMF_apply {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (i : s) :
    finsetWeightPMF s p hp_nn hp_sum i = ENNReal.ofReal (p i.val) :=
  rfl

/-- Converting `ProbabilityTheory.finsetWeightPMF` back to a real-valued probability distribution
via `PMF.toProbDist` recovers the restricted weights `fun i : s ↦ p i.1`. -/
lemma toProbDist_finsetWeightPMF {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    (finsetWeightPMF s p hp_nn hp_sum).toProbDist = fun i : s ↦ p i.val :=
  IsProbDist.toProbDist_toPMF _

/-- Discrete probability measure on `s` (equipped with the discrete `σ`-algebra `⊤`) induced by
`ProbabilityTheory.finsetWeightPMF`. -/
noncomputable def finsetWeightMeasure {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) : @Measure s ⊤ :=
  @PMF.toMeasure s ⊤ (finsetWeightPMF s p hp_nn hp_sum)

/-- Unfolding formula for `ProbabilityTheory.finsetWeightMeasure`. -/
lemma finsetWeightMeasure_def {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    finsetWeightMeasure s p hp_nn hp_sum =
      @PMF.toMeasure s ⊤ (finsetWeightPMF s p hp_nn hp_sum) :=
  rfl

/-- `ProbabilityTheory.finsetWeightMeasure` is a probability measure on `(s, ⊤)`. -/
instance instIsProbabilityMeasureFinsetWeightMeasure {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    @IsProbabilityMeasure s ⊤ (finsetWeightMeasure s p hp_nn hp_sum) :=
  @PMF.toMeasure.isProbabilityMeasure s ⊤ (finsetWeightPMF s p hp_nn hp_sum)

/-- Singleton evaluation of `ProbabilityTheory.finsetWeightMeasure`. -/
@[simp, grind =]
lemma finsetWeightMeasure_apply_singleton {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (i : s) :
    finsetWeightMeasure s p hp_nn hp_sum {i} = ENNReal.ofReal (p i.val) := by
  rw [finsetWeightMeasure_def, @PMF.toMeasure_apply_singleton s ⊤ _ i trivial,
    finsetWeightPMF_apply]

/-- Expectation of `fun i : s ↦ X i.1` with respect to `ProbabilityTheory.finsetWeightMeasure`. -/
theorem integral_finsetWeightMeasure {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (X : ι → ℝ) :
    ∫ i, X i.val ∂(finsetWeightMeasure s p hp_nn hp_sum) = ∑ i ∈ s, p i * X i := by
  rw [finsetWeightMeasure_def,
    @PMF.integral_eq_sum s (⊤ : MeasurableSpace s) _ ℝ _ _ _ _
      (finsetWeightPMF s p hp_nn hp_sum) (fun i ↦ X i.val)]
  rw [← Finset.sum_coe_sort s (fun i ↦ p i * X i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsetWeightPMF_apply, ENNReal.toReal_ofReal (hp_nn i.val i.property), smul_eq_mul]

/-- Variance of `fun i : s ↦ X i.1` with respect to `ProbabilityTheory.finsetWeightMeasure`. -/
theorem variance_finsetWeightMeasure {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (X : ι → ℝ) :
    Var[fun i ↦ X i.val; finsetWeightMeasure s p hp_nn hp_sum] =
      ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 := by
  have hmeas : AEMeasurable (fun i : s ↦ X i.val) (finsetWeightMeasure s p hp_nn hp_sum) :=
    AEMeasurable.of_discrete (μ := finsetWeightMeasure s p hp_nn hp_sum)
  rw [variance_eq_integral hmeas, integral_finsetWeightMeasure]
  exact integral_finsetWeightMeasure s p hp_nn hp_sum (fun i ↦ (X i - ∑ j ∈ s, p j * X j) ^ 2)

/-- Real-valued measure of `{i : s | P i.1}` under `ProbabilityTheory.finsetWeightMeasure`
for nonnegative weights `p : ι → ℝ` summing to `1` on `s : Finset ι`, equal to the weighted
indicator sum `∑ i ∈ s, Set.indicator {j | P j} p i`. -/
theorem finsetWeightMeasure_real_setOf {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (P : ι → Prop) :
    (finsetWeightMeasure s p hp_nn hp_sum).real {i : s | P i.val} =
      ∑ i ∈ s, Set.indicator {j | P j} p i := by
  let A : Set s := {i : s | P i.val}
  have hm : @MeasurableSet s (⊤ : MeasurableSpace s) A := trivial
  have hind : (finsetWeightMeasure s p hp_nn hp_sum).real A =
      ∫ i, A.indicator (fun _ ↦ (1 : ℝ)) i ∂(finsetWeightMeasure s p hp_nn hp_sum) := by
    rw [integral_indicator (μ := finsetWeightMeasure s p hp_nn hp_sum) hm,
      setIntegral_const (μ := finsetWeightMeasure s p hp_nn hp_sum), smul_eq_mul, mul_one]
  have hind_eq : (A.indicator fun _ ↦ (1 : ℝ)) =
      fun i : s ↦ ({j : ι | P j}.indicator fun _ ↦ (1 : ℝ)) i.val := by
    ext i
    by_cases hi : P i.val <;> simp [A, hi]
  rw [hind, hind_eq, integral_finsetWeightMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i <;> simp [hi]

private lemma ae_finsetWeightMeasure_iff {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (Q : ι → Prop) :
    (∀ᵐ i : s ∂(finsetWeightMeasure s p hp_nn hp_sum), Q i.val) ↔
      ∀ i ∈ s, 0 < p i → Q i := by
  have hae : (∀ᵐ i : s ∂(finsetWeightMeasure s p hp_nn hp_sum), Q i.val) ↔
      finsetWeightMeasure s p hp_nn hp_sum {i : s | ¬ Q i.val} = 0 := by
    rw [ae_iff]
  rw [hae, finsetWeightMeasure_def,
    @PMF.toMeasure_apply_eq_zero_iff s (⊤ : MeasurableSpace s)
      (finsetWeightPMF s p hp_nn hp_sum) {i : s | ¬ Q i.val} trivial,
    Set.disjoint_iff]
  constructor
  · intro h i hi hpi
    by_contra hqi
    have hmem : (⟨i, hi⟩ : s) ∈
        (finsetWeightPMF s p hp_nn hp_sum).support ∩ {j : s | ¬ Q j.val} := by
      refine ⟨?_, hqi⟩
      rw [PMF.mem_support_iff, finsetWeightPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hpi
    exact h hmem
  · intro h i hi
    rcases hi with ⟨hsupp, hnQ⟩
    rw [PMF.mem_support_iff, finsetWeightPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hsupp
    exact hnQ (h i.val i.property hsupp)

private lemma finsetWeightMeasure_ae_mem_Icc {ι : Type*} {s : Finset ι} {p X : ι → ℝ}
    {a b : ℝ} (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    (∀ᵐ i : s ∂(finsetWeightMeasure s p hp_nn hp_sum), X i.val ∈ Set.Icc a b) ∧
      AEMeasurable (fun i : s ↦ X i.val) (finsetWeightMeasure s p hp_nn hp_sum) :=
  ⟨ae_of_all _ fun i ↦ hX i.val i.property,
    AEMeasurable.of_discrete (μ := finsetWeightMeasure s p hp_nn hp_sum)⟩

/-- **Bhatia–Davis inequality for finite-set weighted averages**: for `p, X : ι → ℝ` and
`s : Finset ι` with `∀ i ∈ s, 0 ≤ p i`, `∑ i ∈ s, p i = 1`, and `∀ i ∈ s, X i ∈ Set.Icc a b`, the
weighted variance `∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2` is at most
`(b - ∑ j ∈ s, p j * X j) * (∑ j ∈ s, p j * X j - a)`. -/
theorem finset_variance_le_sub_mul_sub {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 ≤
      (b - ∑ j ∈ s, p j * X j) * (∑ j ∈ s, p j * X j - a) := by
  obtain ⟨hmem, hmeas⟩ := finsetWeightMeasure_ae_mem_Icc hp_nn hp_sum hX
  have hbd := @variance_le_sub_mul_sub s (⊤ : MeasurableSpace s)
    (finsetWeightMeasure s p hp_nn hp_sum)
    (instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum)
    a b (fun i ↦ X i.val) hmem hmeas
  rwa [variance_finsetWeightMeasure, integral_finsetWeightMeasure] at hbd

/-- **Bhatia–Davis equality characterization for finite-set weighted averages**: equality holds in
`ProbabilityTheory.finset_variance_le_sub_mul_sub` if and only if every `i ∈ s` with `0 < p i`
satisfies `X i = a ∨ X i = b`. -/
theorem finset_variance_eq_sub_mul_sub_iff {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 =
        (b - ∑ j ∈ s, p j * X j) * (∑ j ∈ s, p j * X j - a) ↔
      ∀ i ∈ s, 0 < p i → X i = a ∨ X i = b := by
  obtain ⟨hmem, hmeas⟩ := finsetWeightMeasure_ae_mem_Icc hp_nn hp_sum hX
  have hiff := @variance_eq_sub_mul_sub_iff s (⊤ : MeasurableSpace s)
    (finsetWeightMeasure s p hp_nn hp_sum)
    (instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum)
    a b (fun i ↦ X i.val) hmem hmeas
  rw [variance_finsetWeightMeasure, integral_finsetWeightMeasure] at hiff
  exact hiff.trans (ae_finsetWeightMeasure_iff s p hp_nn hp_sum fun i ↦ X i = a ∨ X i = b)

/-- **Popoviciu inequality for finite-set weighted averages**: for `p, X : ι → ℝ` and
`s : Finset ι` with `∀ i ∈ s, 0 ≤ p i`, `∑ i ∈ s, p i = 1`, and `∀ i ∈ s, X i ∈ Set.Icc a b`,
`∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 ≤ ((b - a) / 2) ^ 2`. -/
theorem finset_variance_le_sq_of_bounded {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
  obtain ⟨hmem, hmeas⟩ := finsetWeightMeasure_ae_mem_Icc hp_nn hp_sum hX
  have hbd := @variance_le_sq_of_bounded s (⊤ : MeasurableSpace s)
    (finsetWeightMeasure s p hp_nn hp_sum)
    (instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum)
    a b (fun i ↦ X i.val) hmem hmeas
  rwa [variance_finsetWeightMeasure] at hbd

/-- **Popoviciu equality characterization for finite-set weighted averages**: for `a < b`,
`∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 = ((b - a) / 2) ^ 2` if and only if the
`p`-weighted indicator sums on `{j | X j = a}` and `{j | X j = b}` each equal `1 / 2`. -/
theorem finset_variance_eq_sq_of_bounded_iff {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hab : a < b) (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 = ((b - a) / 2) ^ 2 ↔
      (∑ i ∈ s, Set.indicator {j | X j = a} p i = 1 / 2) ∧
        (∑ i ∈ s, Set.indicator {j | X j = b} p i = 1 / 2) := by
  obtain ⟨hmem, hmeas⟩ := finsetWeightMeasure_ae_mem_Icc hp_nn hp_sum hX
  have hiff := @variance_eq_sq_of_bounded_iff_measureReal s (⊤ : MeasurableSpace s)
    (finsetWeightMeasure s p hp_nn hp_sum)
    (instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum)
    a b (fun i ↦ X i.val) hab hmem hmeas
  rwa [variance_finsetWeightMeasure,
    finsetWeightMeasure_real_setOf s p hp_nn hp_sum (fun j ↦ X j = a),
    finsetWeightMeasure_real_setOf s p hp_nn hp_sum (fun j ↦ X j = b)] at hiff

/-- Under strict positivity of all weights `p i` on `s` (`∀ i ∈ s, 0 < p i`) and `a < b`,
attaining the Popoviciu variance maximum `((b - a) / 2) ^ 2` forces every element of `s` to take
value `a` or `b` and forces both endpoints `a` and `b` to be attained on `s`. -/
theorem finset_mem_pair_of_variance_eq_sq {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hab : a < b) (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b)
    (hvar : ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 = ((b - a) / 2) ^ 2) :
    (∀ i ∈ s, X i = a ∨ X i = b) ∧ (∃ i ∈ s, X i = a) ∧ (∃ i ∈ s, X i = b) := by
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ (hp_pos i hi).le
  have h_half := (finset_variance_eq_sq_of_bounded_iff hab hp_nn hp_sum hX).mp hvar
  obtain ⟨hmem, hmeas⟩ := finsetWeightMeasure_ae_mem_Icc hp_nn hp_sum hX
  have hae : ∀ᵐ i : s ∂(finsetWeightMeasure s p hp_nn hp_sum), X i.val = a ∨ X i.val = b := by
    have h1 := (@variance_eq_sq_of_bounded_iff_ae_and_integral s (⊤ : MeasurableSpace s)
      (finsetWeightMeasure s p hp_nn hp_sum)
      (instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum)
      a b (fun i ↦ X i.val) hmem hmeas).mp (by rwa [variance_finsetWeightMeasure])
    exact h1.1
  have hpair : ∀ i ∈ s, X i = a ∨ X i = b := fun i hi ↦
    ((ae_finsetWeightMeasure_iff s p hp_nn hp_sum fun j ↦ X j = a ∨ X j = b).mp hae)
      i hi (hp_pos i hi)
  have hex_a : ∃ i ∈ s, X i = a := by
    by_contra! hno
    have hzero : ∑ i ∈ s, Set.indicator {j | X j = a} p i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hno i hi) p
    linarith [h_half.1]
  have hex_b : ∃ i ∈ s, X i = b := by
    by_contra! hno
    have hzero : ∑ i ∈ s, Set.indicator {j | X j = b} p i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hno i hi) p
    linarith [h_half.2]
  exact ⟨hpair, hex_a, hex_b⟩

end FinsetWeight

/-! ### Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Symmetric two-point witness on `Fin 2`: for every `a < b`, the uniform `{a, b}` distribution
assigning weight `1 / 2` to each endpoint attains Popoviciu equality `Var[X; μ] = ((b - a) / 2) ^ 2`
with mean `(a + b) / 2` and `μ {ω | X ω = a} = 1 / 2`, `μ {ω | X ω = b} = 1 / 2`. -/
theorem exists_finTwo_popoviciu_eq_witness {a b : ℝ} (hab : a < b) :
    ∃ (μ : Measure (Fin 2)) (X : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧
      (∀ ω, X ω ∈ Set.Icc a b) ∧ μ[X] = (a + b) / 2 ∧
      Var[X; μ] = ((b - a) / 2) ^ 2 ∧
      μ {ω | X ω = a} = 1 / 2 ∧ μ {ω | X ω = b} = 1 / 2 := by
  let hp : IsProbDist (binaryPrior (1 / 2 : ℝ)) :=
    isProbDist_binaryPrior (by norm_num) (by norm_num)
  let μ : Measure (Fin 2) := hp.toPMF.toMeasure
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hmeas : AEMeasurable X μ := AEMeasurable.of_discrete
  have hmem : ∀ ω, X ω ∈ Set.Icc a b := by
    intro ω
    fin_cases ω <;> simp [X, hab.le]
  have hint (g : Fin 2 → ℝ) : ∫ i, g i ∂μ = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_two]
    simp only [hp.toPMF_apply, binaryPrior_zero, binaryPrior_one, smul_eq_mul]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmean : μ[X] = (a + b) / 2 := by
    rw [hint]
    simp [X]
    ring
  have hvar : Var[X; μ] = ((b - a) / 2) ^ 2 := by
    rw [variance_eq_sq_of_bounded_iff_ae_and_integral (ae_of_all μ hmem) hmeas]
    refine ⟨ae_of_all μ fun ω ↦ ?_, hmean⟩
    fin_cases ω <;> simp [X]
  have hsetA : {ω : Fin 2 | X ω = a} = {0} := by
    ext ω
    fin_cases ω <;> simp [X, hab.ne']
  have hsetB : {ω : Fin 2 | X ω = b} = {1} := by
    ext ω
    fin_cases ω <;> simp [X, hab.ne]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hmeasA : μ {ω | X ω = a} = 1 / 2 := by
    rw [hsetA, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), hp.toPMF_apply,
      binaryPrior_zero, hhalf]
  have hmeasB : μ {ω | X ω = b} = 1 / 2 := by
    rw [hsetB, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1), hp.toPMF_apply,
      binaryPrior_one]
    norm_num [hhalf]
  exact ⟨μ, X, hprob, hmeas, hmem, hmean, hvar, hmeasA, hmeasB⟩

/-- Asymmetric `(1 / 3, 2 / 3)` two-point witness on `Fin 2`: for every `a < b`, assigning weight
`1 / 3` to `a` and `2 / 3` to `b` attains Bhatia–Davis equality
`Var[X; μ] = (b - μ[X]) * (μ[X] - a) = 2 / 9 * (b - a) ^ 2 < ((b - a) / 2) ^ 2`, separating
Bhatia–Davis equality from Popoviciu equality. -/
theorem exists_finTwo_bhatia_davis_eq_witness {a b : ℝ} (hab : a < b) :
    ∃ (μ : Measure (Fin 2)) (X : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧
      (∀ ω, X ω ∈ Set.Icc a b) ∧ μ[X] = (a + 2 * b) / 3 ∧
      Var[X; μ] = (b - μ[X]) * (μ[X] - a) ∧
      Var[X; μ] = 2 / 9 * (b - a) ^ 2 ∧
      Var[X; μ] < ((b - a) / 2) ^ 2 := by
  let hp : IsProbDist (binaryPrior (1 / 3 : ℝ)) :=
    isProbDist_binaryPrior (by norm_num) (by norm_num)
  let μ : Measure (Fin 2) := hp.toPMF.toMeasure
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hmeas : AEMeasurable X μ := AEMeasurable.of_discrete
  have hmem : ∀ ω, X ω ∈ Set.Icc a b := by
    intro ω
    fin_cases ω <;> simp [X, hab.le]
  have hmean : μ[X] = (a + 2 * b) / 3 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_two]
    simp only [hp.toPMF_apply, binaryPrior_zero, binaryPrior_one,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 3), smul_eq_mul, X]
    norm_num
    ring
  have hbd : Var[X; μ] = (b - μ[X]) * (μ[X] - a) := by
    rw [variance_eq_sub_mul_sub_iff (ae_of_all μ hmem) hmeas]
    exact ae_of_all μ fun ω ↦ by fin_cases ω <;> simp [X]
  have hval : Var[X; μ] = 2 / 9 * (b - a) ^ 2 := by
    rw [hbd, hmean]
    ring
  have hstrict : Var[X; μ] < ((b - a) / 2) ^ 2 := by
    have hsq : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
    rw [hval]
    nlinarith
  exact ⟨μ, X, hprob, hmeas, hmem, hmean, hbd, hval, hstrict⟩

/-- Degenerate `a = b` boundary counterexample: on every probability space `(Ω, μ)`, the constant
random variable `Function.const Ω a` takes values in `[a, a]` and attains Popoviciu equality
`Var[Function.const Ω a; μ] = ((a - a) / 2) ^ 2 = 0`, while
`μ {ω | Function.const Ω a ω = a} = 1 ≠ 1 / 2`, showing that the strict inequality `a < b` cannot be
dropped in `ProbabilityTheory.variance_eq_sq_of_bounded_iff`. -/
theorem const_variance_eq_sq_and_measure_ne_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    (∀ ω : Ω, Function.const Ω a ω ∈ Set.Icc a a) ∧
      AEMeasurable (Function.const Ω a) μ ∧
      Var[Function.const Ω a; μ] = ((a - a) / 2) ^ 2 ∧
      μ {ω : Ω | Function.const Ω a ω = a} = 1 ∧
      μ {ω : Ω | Function.const Ω a ω = a} ≠ 1 / 2 := by
  have hmem : ∀ ω : Ω, Function.const Ω a ω ∈ Set.Icc a a := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hmeas : AEMeasurable (Function.const Ω a) μ := aemeasurable_const
  have hvar : Var[Function.const Ω a; μ] = ((a - a) / 2) ^ 2 := by
    rw [variance_eq_integral hmeas]
    simp [Function.const]
  have hset : {ω : Ω | Function.const Ω a ω = a} = Set.univ := by
    ext ω
    simp
  have hmu : μ {ω : Ω | Function.const Ω a ω = a} = 1 := by
    rw [hset, measure_univ]
  have hne : (1 : ℝ≥0∞) ≠ 1 / 2 := by
    intro h
    have hreal : ((1 : ℝ≥0∞)).toReal = ((1 / 2 : ℝ≥0∞)).toReal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hreal
    norm_num at hreal
  exact ⟨hmem, hmeas, hvar, hmu, by rwa [hmu]⟩

end Witnesses

end ProbabilityTheory
