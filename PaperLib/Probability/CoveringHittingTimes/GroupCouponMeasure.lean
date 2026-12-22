module

public import PaperLib.Probability.CoveringHittingTimes.GroupCouponCollector
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Data.Nat.Choose.Sum

/-!
# Group-Drawing Product Measure, Exact Mass Function, and Bridge to Stadje's Distribution

This module develops the product-measure framework for uniform fixed-size group drawings from a
finite population, following Wolfgang Stadje, *"The Collector's Problem with Group Drawings"*,
Advances in Applied Probability 22(4):866–882, 1990, and bridges directly to
`PaperLib.Probability.CoveringHittingTimes.GroupCouponCollector`:

1. **Sample finset, product measure, and uniform/PMF bridges**:
   `ProbabilityTheory.groupCouponDraws V y z` enumerates `y`-tuples of `z`-element subsets of `V`
   (`(V.card.choose z) ^ y` total), and `ProbabilityTheory.groupCouponMeasure V y z` coincides
   both unconditionally with `MeasureTheory.Measure.uniformOfFinset (groupCouponDraws V y z)` and,
   when `z ≤ V.card`, with the `PMF.pi` pushforward measure.
2. **Collected union, subset-occupancy count, and containment events**:
   `ProbabilityTheory.groupCouponUnion y ω` and `ProbabilityTheory.groupCouponCount W y ω` give
   closed-form union containment, single-draw containment, and disjointness probabilities.
3. **Expectation, exact PMF, and strict CDF via `stadjeGroupProb`**:
   `ProbabilityTheory.integral_groupCouponCount`,
   `ProbabilityTheory.groupCouponMeasure_real_count_eq`,
   `ProbabilityTheory.groupCouponMeasure_real_count_lt` (derived directly from
   `ProbabilityTheory.stadjeGroupProb_eq_prob`), and
   `ProbabilityTheory.groupCouponMeasure_real_count_lt_eq_sum`.
4. **Four-element benchmark**: `ProbabilityTheory.groupCoupon_fin4_benchmark`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.groupCouponDraws`, `ProbabilityTheory.groupCouponMeasure`,
  `ProbabilityTheory.groupCouponMeasure_eq_uniformOfFinset`,
  `ProbabilityTheory.groupCouponMeasure_eq_pmfToMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_groupCouponMeasure`,
  `ProbabilityTheory.iIndepFun_groupCouponMeasure`,
  `ProbabilityTheory.hasLaw_eval_groupCouponMeasure`,
  `ProbabilityTheory.groupCouponMeasure_real_apply_of_measurableSet`,
  `ProbabilityTheory.groupCouponMeasure_real_apply`.
- `ProbabilityTheory.groupCouponUnion`, `ProbabilityTheory.groupCouponCount`,
  `ProbabilityTheory.measurable_groupCouponCount`,
  `ProbabilityTheory.groupCouponMeasure_real_union_subset`,
  `ProbabilityTheory.groupCouponMeasure_real_exists_subset`,
  `ProbabilityTheory.groupCouponMeasure_real_union_disjoint`,
  `ProbabilityTheory.groupCouponMeasure_real_exists_disjoint`,
  `ProbabilityTheory.integral_groupCouponCount`,
  `ProbabilityTheory.groupCouponMeasure_real_count_eq`,
  `ProbabilityTheory.groupCouponMeasure_real_count_eq_zero_of_gt`,
  `ProbabilityTheory.groupCouponMeasure_real_subset_union`,
  `ProbabilityTheory.groupCouponMeasure_real_union_eq_self`,
  `ProbabilityTheory.stadjeGroupProb_pred_eq_sum`,
  `ProbabilityTheory.groupCouponMeasure_real_count_lt`,
  `ProbabilityTheory.groupCouponMeasure_real_count_lt_eq_sum`,
  `ProbabilityTheory.groupCouponMeasure_real_count_lt_of_gt`,
  `ProbabilityTheory.groupCouponMeasure_real_le_count`,
  `ProbabilityTheory.groupCoupon_fin4_benchmark`.

## References

* Paolo Santini, Giulia Rafaiani, Massimo Battaglioni, Franco Chiaraluce, Marco Baldi,
  *Optimization of a Reed-Solomon code-based protocol against blockchain data availability
  attacks*, arXiv:2201.08261 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### 1. Sample finset, product measure, and uniform/PMF bridges -/

section Model

/-- All `y`-tuples of `z`-element subsets drawn from a finite population `V`. -/
def groupCouponDraws {α : Type*} (V : Finset α) (y z : ℕ) : Finset (Fin y → Finset α) :=
  Fintype.piFinset fun _ : Fin y ↦ V.powersetCard z

/-- Unapplied definitional unfolding of `groupCouponDraws`. -/
theorem groupCouponDraws_def {α : Type*} (V : Finset α) (y z : ℕ) :
    groupCouponDraws V y z = Fintype.piFinset fun _ : Fin y ↦ V.powersetCard z := by
  rw [groupCouponDraws]

/-- Membership in `groupCouponDraws V y z` means each draw `ω i` is a `z`-subset of `V`. -/
theorem mem_groupCouponDraws {α : Type*} {V : Finset α} {y z : ℕ} {ω : Fin y → Finset α} :
    ω ∈ groupCouponDraws V y z ↔ ∀ i : Fin y, ω i ⊆ V ∧ (ω i).card = z := by
  simp [groupCouponDraws]

/-- The number of `y`-tuples of `z`-element subsets of `V` equals `(V.card.choose z) ^ y`. -/
@[simp]
theorem card_groupCouponDraws {α : Type*} (V : Finset α) (y z : ℕ) :
    (groupCouponDraws V y z).card = (V.card.choose z) ^ y := by
  simp [groupCouponDraws, Fintype.card_piFinset]

/-- Whenever `z ≤ V.card`, the sample finset `groupCouponDraws V y z` is nonempty. -/
theorem groupCouponDraws_nonempty {α : Type*} {V : Finset α} {y z : ℕ} (hz : z ≤ V.card) :
    (groupCouponDraws V y z).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ ↦ Finset.powersetCard_nonempty.mpr hz

/-- Product probability law of `y` independent uniform draws of `z`-element subsets of `V`. -/
def groupCouponMeasure {α : Type*} (V : Finset α) (y z : ℕ) : Measure (Fin y → Finset α) :=
  Measure.pi fun _ : Fin y ↦ Measure.uniformOfFinset (V.powersetCard z)

/-- Unapplied definitional unfolding of `groupCouponMeasure`. -/
theorem groupCouponMeasure_def {α : Type*} (V : Finset α) (y z : ℕ) :
    groupCouponMeasure V y z =
      Measure.pi fun _ : Fin y ↦ Measure.uniformOfFinset (V.powersetCard z) := by
  rw [groupCouponMeasure]

private lemma uniformOfFinset_apply_of_sep {β : Type*} [MeasurableSpace β] (F : Finset β)
    (S : Set β) [DecidablePred (· ∈ S)]
    (hsep : ∀ x ∈ F, x ∉ S → ∃ U, MeasurableSet U ∧ S ⊆ U ∧ x ∉ U) :
    Measure.uniformOfFinset F S = #{x ∈ F | x ∈ S} / #F := by
  rw [Measure.uniformOfFinset, sum_apply]
  have hterm : ∀ x ∈ F, ((#F : ℝ≥0∞)⁻¹ • Measure.dirac x) S =
      if x ∈ S then (#F : ℝ≥0∞)⁻¹ else 0 := fun x hx ↦ by
    simp only [smul_apply, smul_eq_mul]
    by_cases hxS : x ∈ S
    · simp [Measure.dirac_apply_of_mem hxS, hxS]
    · obtain ⟨U, hU, hSU, hxU⟩ := hsep x hx hxS
      have hz : Measure.dirac x S = 0 := nonpos_iff_eq_zero.mp
        ((measure_mono hSU).trans_eq (by simp [Measure.dirac_apply' x hU, hxU]))
      simp [hz, hxS]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  simp [div_eq_mul_inv, nsmul_eq_mul]

private lemma uniformOfFinset_apply_of_measurableSet {β : Type*} [MeasurableSpace β]
    (F : Finset β) {S : Set β} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    Measure.uniformOfFinset F S = #{x ∈ F | x ∈ S} / #F :=
  uniformOfFinset_apply_of_sep F S fun _ _ hxS ↦ ⟨S, hS, Set.Subset.rfl, hxS⟩

private lemma isProbabilityMeasure_uniformOfFinset_of_nonempty {β : Type*} [MeasurableSpace β]
    {F : Finset β} (hF : F.Nonempty) : IsProbabilityMeasure (Measure.uniformOfFinset F) := by
  refine ⟨?_⟩
  rw [uniformOfFinset_apply_of_measurableSet F MeasurableSet.univ]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hF.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma isFiniteMeasure_uniformOfFinset {β : Type*} [MeasurableSpace β] (F : Finset β) :
    IsFiniteMeasure (Measure.uniformOfFinset F) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [Measure.uniformOfFinset, Finset.sum_empty]; infer_instance
  · have := isProbabilityMeasure_uniformOfFinset_of_nonempty hF; infer_instance

/-- The `y`-fold product of uniform measures on `V.powersetCard z` coincides unconditionally with
the uniform distribution on the sample finset `groupCouponDraws V y z`. -/
theorem groupCouponMeasure_eq_uniformOfFinset {α : Type*} (V : Finset α) (y z : ℕ) :
    groupCouponMeasure V y z = Measure.uniformOfFinset (groupCouponDraws V y z) := by
  classical
  have : SigmaFinite (Measure.uniformOfFinset (V.powersetCard z)) := by
    have := isFiniteMeasure_uniformOfFinset (V.powersetCard z); infer_instance
  rw [groupCouponMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [uniformOfFinset_apply_of_measurableSet (groupCouponDraws V y z) (MeasurableSet.univ_pi hs)]
  have hfilter : {ω ∈ groupCouponDraws V y z | ω ∈ Set.univ.pi s} =
      Fintype.piFinset fun i : Fin y ↦ {J ∈ V.powersetCard z | J ∈ s i} := by
    ext ω; simp [groupCouponDraws, forall_and]
  rw [hfilter, Fintype.card_piFinset, card_groupCouponDraws]
  simp_rw [uniformOfFinset_apply_of_measurableSet (V.powersetCard z) (hs _),
    Finset.card_powersetCard]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · by_cases hz : z ≤ V.card
    · simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_prod, Nat.cast_pow, ENNReal.inv_pow]
    · have hcz : V.card.choose z = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hz)
      have hsub : ∀ i : Fin y, #{J ∈ V.powersetCard z | J ∈ s i} = 0 := fun i ↦
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun J hJ ↦
          (hz ((Finset.mem_powersetCard.mp hJ).2 ▸
            Finset.card_le_card (Finset.mem_powersetCard.mp hJ).1)).elim)
      have : Nonempty (Fin y) := Fin.pos_iff_nonempty.mp hy
      simp [hcz, hsub, hy.ne']

/-- Whenever `z ≤ V.card`, `groupCouponMeasure V y z` equals the `PMF.toMeasure` pushforward of
the `y`-fold product PMF of uniform `z`-subset draws from `V`. -/
theorem groupCouponMeasure_eq_pmfToMeasure {α : Type*} {V : Finset α} {y z : ℕ}
    (hz : z ≤ V.card) :
    groupCouponMeasure V y z =
      (PMF.pi (fun _ : Fin y ↦ PaperLib.PMF.uniformOfFinset (V.powersetCard z)
        (Finset.powersetCard_nonempty.mpr hz))).toMeasure := by
  classical
  let μDraw : PMF (Finset α) :=
    PaperLib.PMF.uniformOfFinset (V.powersetCard z) (Finset.powersetCard_nonempty.mpr hz)
  let μSeq : PMF (Fin y → Finset α) := PMF.pi (fun _ : Fin y ↦ μDraw)
  refine Measure.ext fun E hE ↦ ?_
  rw [groupCouponMeasure_eq_uniformOfFinset,
    uniformOfFinset_apply_of_measurableSet (groupCouponDraws V y z) hE,
    card_groupCouponDraws, div_eq_mul_inv, PMF.toMeasure_apply μSeq hE]
  have htsum : ∑' ω, E.indicator μSeq ω =
      ∑ ω ∈ groupCouponDraws V y z, if ω ∈ E then ((V.card.choose z : ℝ≥0∞) ^ y)⁻¹ else 0 := by
    rw [tsum_eq_sum (s := groupCouponDraws V y z)]
    · refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hdraw : ∀ i : Fin y, μDraw (ω i) = (V.card.choose z : ℝ≥0∞)⁻¹ := fun i ↦ by
        simp [μDraw, PaperLib.PMF.apply_uniformOfFinset,
          Finset.mem_powersetCard.mpr (mem_groupCouponDraws.mp hω i)]
      have hμ : μSeq ω = ((V.card.choose z : ℝ≥0∞) ^ y)⁻¹ := by
        simp [μSeq, PMF.pi_apply, hdraw, ENNReal.inv_pow]
      by_cases hωE : ω ∈ E <;> simp [hωE, hμ]
    · intro ω hω
      obtain ⟨i, hi⟩ : ∃ i : Fin y, ω i ∉ V.powersetCard z := by
        by_contra! hall
        exact hω (mem_groupCouponDraws.mpr fun i ↦ Finset.mem_powersetCard.mp (hall i))
      have hμ0 : μSeq ω = 0 := by
        simp only [μSeq, PMF.pi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [μDraw, PaperLib.PMF.apply_uniformOfFinset, hi])
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hμ0
  rw [htsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_pow]

/-- Whenever `z ≤ V.card`, `groupCouponMeasure V y z` is a probability measure. -/
theorem isProbabilityMeasure_groupCouponMeasure {α : Type*} {V : Finset α} {y z : ℕ}
    (hz : z ≤ V.card) : IsProbabilityMeasure (groupCouponMeasure V y z) := by
  rw [groupCouponMeasure_eq_uniformOfFinset]
  exact isProbabilityMeasure_uniformOfFinset_of_nonempty (groupCouponDraws_nonempty hz)

/-- Whenever `z ≤ V.card`, the `y` coordinate projections `ω ↦ ω i` are mutually independent. -/
theorem iIndepFun_groupCouponMeasure {α : Type*} {V : Finset α} {y z : ℕ} (hz : z ≤ V.card) :
    iIndepFun (fun (i : Fin y) (ω : Fin y → Finset α) ↦ ω i) (groupCouponMeasure V y z) := by
  have := isProbabilityMeasure_uniformOfFinset_of_nonempty (Finset.powersetCard_nonempty.mpr hz)
  rw [groupCouponMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Whenever `z ≤ V.card`, each coordinate `ω ↦ ω i` has marginal law
`Measure.uniformOfFinset (V.powersetCard z)` under `groupCouponMeasure V y z`. -/
theorem hasLaw_eval_groupCouponMeasure {α : Type*} {V : Finset α} {y z : ℕ} (hz : z ≤ V.card)
    (i : Fin y) : HasLaw (fun ω : Fin y → Finset α ↦ ω i)
      (Measure.uniformOfFinset (V.powersetCard z)) (groupCouponMeasure V y z) := by
  have := isProbabilityMeasure_uniformOfFinset_of_nonempty (Finset.powersetCard_nonempty.mpr hz)
  rw [groupCouponMeasure_def]
  exact ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval _ i).map_eq⟩

private lemma groupCouponMeasure_real_eq_card_filter_div {α : Type*} (V : Finset α) (y z : ℕ)
    (S : Set (Fin y → Finset α)) [DecidablePred (· ∈ S)]
    (hsep : ∀ ω ∈ groupCouponDraws V y z, ω ∉ S → ∃ U, MeasurableSet U ∧ S ⊆ U ∧ ω ∉ U) :
    (groupCouponMeasure V y z).real S =
      (#{ω ∈ groupCouponDraws V y z | ω ∈ S} : ℝ) / ((V.card.choose z : ℝ) ^ y) := by
  rw [groupCouponMeasure_eq_uniformOfFinset, measureReal_def,
    uniformOfFinset_apply_of_sep (groupCouponDraws V y z) S hsep, card_groupCouponDraws,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

private lemma groupCouponMeasure_real_congr_on_draws {α : Type*} (V : Finset α) (y z : ℕ)
    {S T : Set (Fin y → Finset α)}
    (hS : ∀ ω ∈ groupCouponDraws V y z, ω ∉ S → ∃ U, MeasurableSet U ∧ S ⊆ U ∧ ω ∉ U)
    (hT : ∀ ω ∈ groupCouponDraws V y z, ω ∉ T → ∃ U, MeasurableSet U ∧ T ⊆ U ∧ ω ∉ U)
    (hST : ∀ ω ∈ groupCouponDraws V y z, ω ∈ S ↔ ω ∈ T) :
    (groupCouponMeasure V y z).real S = (groupCouponMeasure V y z).real T := by
  classical
  rw [groupCouponMeasure_real_eq_card_filter_div V y z S hS,
    groupCouponMeasure_real_eq_card_filter_div V y z T hT]
  exact congrArg (fun n : ℕ ↦ (n : ℝ) / ((V.card.choose z : ℝ) ^ y))
    (congrArg Finset.card (Finset.filter_congr hST))

/-- Finite-counting evaluation formula for any measurable event `S`. -/
theorem groupCouponMeasure_real_apply_of_measurableSet {α : Type*} (V : Finset α) (y z : ℕ)
    {S : Set (Fin y → Finset α)} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (groupCouponMeasure V y z).real S =
      (((groupCouponDraws V y z).filter (· ∈ S)).card : ℝ) / ((V.card.choose z : ℝ) ^ y) :=
  groupCouponMeasure_real_eq_card_filter_div V y z S fun _ _ hxS ↦ ⟨S, hS, Set.Subset.rfl, hxS⟩

/-- Over a countable population universe `α`, the real measure of any subset `S` equals the
proportion of configurations in `groupCouponDraws V y z` belonging to `S`. -/
theorem groupCouponMeasure_real_apply {α : Type*} [Countable α] (V : Finset α) (y z : ℕ)
    (S : Set (Fin y → Finset α)) [DecidablePred (· ∈ S)] :
    (groupCouponMeasure V y z).real S =
      (((groupCouponDraws V y z).filter (· ∈ S)).card : ℝ) / ((V.card.choose z : ℝ) ^ y) :=
  groupCouponMeasure_real_eq_card_filter_div V y z S fun ω _ hωS ↦
    ⟨{ω}ᶜ, (measurableSet_singleton ω).compl, Set.subset_compl_singleton_iff.mpr hωS, by simp⟩

end Model

/-! ### 2. Collected union, subset-intersection count, and containment events -/

section Observables

/-- Union `⋃ i : Fin y, ω i` of all items collected across `y` group drawings. -/
def groupCouponUnion {α : Type*} [DecidableEq α] (y : ℕ) (ω : Fin y → Finset α) : Finset α :=
  Finset.univ.biUnion ω

/-- Unapplied definitional unfolding of `groupCouponUnion`. -/
theorem groupCouponUnion_def {α : Type*} [DecidableEq α] (y : ℕ) (ω : Fin y → Finset α) :
    groupCouponUnion y ω = Finset.univ.biUnion ω := by rw [groupCouponUnion]

/-- An element belongs to `groupCouponUnion y ω` iff it belongs to at least one draw `ω i`. -/
theorem mem_groupCouponUnion {α : Type*} [DecidableEq α] {y : ℕ} {ω : Fin y → Finset α} {a : α} :
    a ∈ groupCouponUnion y ω ↔ ∃ i : Fin y, a ∈ ω i := by simp [groupCouponUnion]

/-- With zero draws, the collected union is empty. -/
@[simp]
theorem groupCouponUnion_zero {α : Type*} [DecidableEq α] (ω : Fin 0 → Finset α) :
    groupCouponUnion 0 ω = ∅ := by simp [groupCouponUnion]

/-- Every individual group draw `ω i` is contained in `groupCouponUnion y ω`. -/
theorem subset_groupCouponUnion {α : Type*} [DecidableEq α] {y : ℕ} (ω : Fin y → Finset α)
    (i : Fin y) : ω i ⊆ groupCouponUnion y ω :=
  Finset.subset_biUnion_of_mem ω (Finset.mem_univ i)

/-- `groupCouponUnion y ω ⊆ S` holds iff `ω i ⊆ S` for every draw `i`. -/
theorem groupCouponUnion_subset_iff {α : Type*} [DecidableEq α] {y : ℕ} {ω : Fin y → Finset α}
    {S : Finset α} : groupCouponUnion y ω ⊆ S ↔ ∀ i : Fin y, ω i ⊆ S := by
  simp [groupCouponUnion]

/-- For every `ω ∈ groupCouponDraws V y z`, the collected union is contained in `V`. -/
theorem groupCouponUnion_subset_of_mem_draws {α : Type*} [DecidableEq α] {V : Finset α} {y z : ℕ}
    {ω : Fin y → Finset α} (hω : ω ∈ groupCouponDraws V y z) : groupCouponUnion y ω ⊆ V :=
  groupCouponUnion_subset_iff.mpr fun i ↦ (mem_groupCouponDraws.mp hω i).1

/-- Number of elements of a target subset `W` collected across `y` group drawings. -/
def groupCouponCount {α : Type*} [DecidableEq α] (W : Finset α) (y : ℕ)
    (ω : Fin y → Finset α) : ℕ :=
  (W ∩ groupCouponUnion y ω).card

/-- Unapplied definitional unfolding of `groupCouponCount`. -/
theorem groupCouponCount_def {α : Type*} [DecidableEq α] (W : Finset α) (y : ℕ)
    (ω : Fin y → Finset α) : groupCouponCount W y ω = (W ∩ groupCouponUnion y ω).card := by
  rw [groupCouponCount]

/-- Against an empty target set, the collected count is identically zero. -/
@[simp]
theorem groupCouponCount_empty {α : Type*} [DecidableEq α] (y : ℕ) (ω : Fin y → Finset α) :
    groupCouponCount ∅ y ω = 0 := by simp [groupCouponCount]

/-- With zero draws, the collected count in any target set `W` is zero. -/
@[simp]
theorem groupCouponCount_zero {α : Type*} [DecidableEq α] (W : Finset α) (ω : Fin 0 → Finset α) :
    groupCouponCount W 0 ω = 0 := by simp [groupCouponCount]

/-- The number of collected elements in `W` never exceeds `W.card`. -/
theorem groupCouponCount_le_card {α : Type*} [DecidableEq α] (W : Finset α) (y : ℕ)
    (ω : Fin y → Finset α) : groupCouponCount W y ω ≤ W.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- When `W = V` and `ω ∈ groupCouponDraws V y z`, `groupCouponCount V y ω` equals
`(groupCouponUnion y ω).card`. -/
theorem groupCouponCount_self_of_mem_draws {α : Type*} [DecidableEq α] {V : Finset α} {y z : ℕ}
    {ω : Fin y → Finset α} (hω : ω ∈ groupCouponDraws V y z) :
    groupCouponCount V y ω = (groupCouponUnion y ω).card := by
  rw [groupCouponCount_def, Finset.inter_eq_right.mpr (groupCouponUnion_subset_of_mem_draws hω)]

private lemma measurableSet_mem_groupCouponUnion {α : Type*} [DecidableEq α] (y : ℕ) (a : α) :
    MeasurableSet {ω : Fin y → Finset α | a ∈ groupCouponUnion y ω} := by
  have h : {ω : Fin y → Finset α | a ∈ groupCouponUnion y ω} =
      ⋃ i : Fin y, (fun ω : Fin y → Finset α ↦ ω i) ⁻¹' {J : Finset α | a ∈ J} := by
    ext ω
    simp [mem_groupCouponUnion]
  rw [h]; exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) (measurableSet_mem_finset a)

/-- For any finite target subset `W` and draw count `y`, `groupCouponCount W y` is measurable. -/
@[fun_prop]
theorem measurable_groupCouponCount {α : Type*} [DecidableEq α] (W : Finset α) (y : ℕ) :
    Measurable (groupCouponCount W y) := by
  have heq : groupCouponCount W y =
      fun ω : Fin y → Finset α ↦ ∑ a ∈ W, if a ∈ groupCouponUnion y ω then 1 else 0 := by
    ext ω; rw [groupCouponCount_def, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum W fun a _ ↦
    Measurable.ite (measurableSet_mem_groupCouponUnion y a) measurable_const measurable_const

private lemma sep_union_subset {α : Type*} [DecidableEq α] {V S : Finset α} {y z : ℕ} :
    ∀ ω ∈ groupCouponDraws V y z, ω ∉ {ω' : Fin y → Finset α | groupCouponUnion y ω' ⊆ S} →
      ∃ U, MeasurableSet U ∧ {ω' : Fin y → Finset α | groupCouponUnion y ω' ⊆ S} ⊆ U ∧ ω ∉ U := by
  intro ω _ hωS
  obtain ⟨a, haU, haS⟩ := Finset.not_subset.mp hωS
  exact ⟨{ω' | a ∈ groupCouponUnion y ω'}ᶜ, (measurableSet_mem_groupCouponUnion y a).compl,
    fun ω' hω' ha' ↦ haS (hω' ha'), fun h ↦ h haU⟩

private lemma sep_exists_subset {α : Type*} {V S : Finset α} {y z : ℕ} :
    ∀ ω ∈ groupCouponDraws V y z, ω ∉ {ω' : Fin y → Finset α | ∃ i : Fin y, ω' i ⊆ S} →
      ∃ U, MeasurableSet U ∧ {ω' : Fin y → Finset α | ∃ i : Fin y, ω' i ⊆ S} ⊆ U ∧ ω ∉ U := by
  intro ω _ hωS
  simp only [Set.mem_ofPred_eq, not_exists, Finset.not_subset] at hωS
  choose f hf_mem hf_notMem using hωS
  refine ⟨⋃ i : Fin y, (fun ω' : Fin y → Finset α ↦ ω' i) ⁻¹' {J : Finset α | f i ∉ J},
    MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) (measurableSet_notMem_finset (f i)),
    fun ω' ⟨i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, fun hfi ↦ hf_notMem i (hi hfi)⟩, ?_⟩
  simp [hf_mem]

/-- For `S ⊆ V` and `z ≤ V.card`, the probability that all `y` drawn groups lie inside `S` equals
`((S.card.choose z) / (V.card.choose z)) ^ y`. -/
theorem groupCouponMeasure_real_union_subset {α : Type*} [DecidableEq α] {V S : Finset α}
    {y z : ℕ} (hSV : S ⊆ V) (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | groupCouponUnion y ω ⊆ S} =
      ((S.card.choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  classical
  have hc0 : (V.card.choose z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hz).ne'
  rw [groupCouponMeasure_real_eq_card_filter_div V y z _ sep_union_subset,
    div_eq_iff (pow_ne_zero y hc0)]
  have hcard : #{ω ∈ groupCouponDraws V y z | ω ∈ {ω' | groupCouponUnion y ω' ⊆ S}} =
      (S.card.choose z) ^ y := by
    rw [← card_groupCouponDraws S y z]; congr 1; ext ω
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, mem_groupCouponDraws,
      groupCouponUnion_subset_iff]
    exact ⟨fun ⟨hV, hS⟩ i ↦ ⟨hS i, (hV i).2⟩,
      fun hS ↦ ⟨fun i ↦ ⟨(hS i).1.trans hSV, (hS i).2⟩, fun i ↦ (hS i).1⟩⟩
  rw [hcard, Nat.cast_pow, ← mul_pow, div_mul_cancel₀ _ hc0]

/-- For `S ⊆ V` and `z ≤ V.card`, the probability that at least one of the `y` drawn groups lies
inside `S` equals `1 - (1 - (S.card.choose z) / (V.card.choose z)) ^ y`. -/
theorem groupCouponMeasure_real_exists_subset {α : Type*} {V S : Finset α} {y z : ℕ}
    (hSV : S ⊆ V) (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | ∃ i : Fin y, ω i ⊆ S} =
      1 - (1 - (S.card.choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  classical
  have hc0 : (V.card.choose z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hz).ne'
  rw [groupCouponMeasure_real_eq_card_filter_div V y z _ sep_exists_subset]
  have hcompl_card : #{ω ∈ groupCouponDraws V y z | ¬ ∃ i : Fin y, ω i ⊆ S} =
      (V.card.choose z - S.card.choose z) ^ y := by
    have hpi : {ω ∈ groupCouponDraws V y z | ¬ ∃ i : Fin y, ω i ⊆ S} =
        Fintype.piFinset fun _ : Fin y ↦ {J ∈ V.powersetCard z | ¬ J ⊆ S} := by
      ext ω; simp [groupCouponDraws, forall_and]
    have hsub : {J ∈ V.powersetCard z | J ⊆ S} = S.powersetCard z := by
      ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hJS⟩ ↦ ⟨hJS, hc⟩, fun ⟨hJS, hc⟩ ↦ ⟨⟨hJS.trans hSV, hc⟩, hJS⟩⟩
    have hsingle : #{J ∈ V.powersetCard z | ¬ J ⊆ S} = V.card.choose z - S.card.choose z := by
      have hadd := Finset.card_filter_add_card_filter_not (s := V.powersetCard z) (· ⊆ S)
      rw [hsub, Finset.card_powersetCard, Finset.card_powersetCard] at hadd; omega
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsingle]
  have hpos_card : #{ω ∈ groupCouponDraws V y z | ω ∈ {ω' | ∃ i : Fin y, ω' i ⊆ S}} =
      (V.card.choose z) ^ y - (V.card.choose z - S.card.choose z) ^ y := by
    have hadd := Finset.card_filter_add_card_filter_not (s := groupCouponDraws V y z)
      (fun ω : Fin y → Finset α ↦ ∃ i : Fin y, ω i ⊆ S)
    simp only [Set.mem_ofPred_eq]; rw [hcompl_card, card_groupCouponDraws] at hadd; omega
  have hle : S.card.choose z ≤ V.card.choose z :=
    Nat.choose_le_choose z (Finset.card_le_card hSV)
  have hle_pow : (V.card.choose z - S.card.choose z) ^ y ≤ (V.card.choose z) ^ y :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) y
  rw [hpos_card, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hle, sub_div,
    div_self (pow_ne_zero y hc0), ← div_pow, sub_div, div_self hc0]

/-- For `D ⊆ V` and `z ≤ V.card`, the probability that the collected union is disjoint from `D`
equals `(((V.card - D.card).choose z) / (V.card.choose z)) ^ y`. -/
theorem groupCouponMeasure_real_union_disjoint {α : Type*} [DecidableEq α] {V D : Finset α}
    {y z : ℕ} (hDV : D ⊆ V) (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | Disjoint (groupCouponUnion y ω) D} =
      (((V.card - D.card).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  have hmeas : MeasurableSet {ω : Fin y → Finset α | Disjoint (groupCouponUnion y ω) D} := by
    have heq : {ω : Fin y → Finset α | Disjoint (groupCouponUnion y ω) D} =
        ⋂ a ∈ D, {ω : Fin y → Finset α | a ∈ groupCouponUnion y ω}ᶜ := by
      ext ω; simp [Finset.disjoint_right]
    rw [heq]
    exact Finset.measurableSet_biInter D fun a _ ↦ (measurableSet_mem_groupCouponUnion y a).compl
  have hcongr : (groupCouponMeasure V y z).real {ω | Disjoint (groupCouponUnion y ω) D} =
      (groupCouponMeasure V y z).real {ω | groupCouponUnion y ω ⊆ V \ D} :=
    groupCouponMeasure_real_congr_on_draws V y z
      (fun _ _ hxS ↦ ⟨_, hmeas, Set.Subset.rfl, hxS⟩) sep_union_subset fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Finset.subset_sdiff]
        exact ⟨fun hd ↦ ⟨groupCouponUnion_subset_of_mem_draws hω, hd⟩, fun ⟨_, hd⟩ ↦ hd⟩
  rw [hcongr, groupCouponMeasure_real_union_subset Finset.sdiff_subset hz,
    Finset.card_sdiff_of_subset hDV]

/-- For `D ⊆ V` and `z ≤ V.card`, the probability that at least one drawn group is disjoint from
`D` equals `1 - (1 - ((V.card - D.card).choose z) / (V.card.choose z)) ^ y`. -/
theorem groupCouponMeasure_real_exists_disjoint {α : Type*} {V D : Finset α} {y z : ℕ}
    (hDV : D ⊆ V) (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | ∃ i : Fin y, Disjoint (ω i) D} =
      1 - (1 - ((V.card - D.card).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  classical
  have hmeas : MeasurableSet {ω : Fin y → Finset α | ∃ i : Fin y, Disjoint (ω i) D} := by
    have heq : {ω : Fin y → Finset α | ∃ i : Fin y, Disjoint (ω i) D} =
        ⋃ i : Fin y, ⋂ a ∈ D, (fun ω : Fin y → Finset α ↦ ω i) ⁻¹' {J : Finset α | a ∉ J} := by
      ext ω; simp [Finset.disjoint_right]
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biInter D fun a _ ↦
      (measurable_pi_apply i) (measurableSet_notMem_finset a)
  have hcongr : (groupCouponMeasure V y z).real {ω | ∃ i : Fin y, Disjoint (ω i) D} =
      (groupCouponMeasure V y z).real {ω | ∃ i : Fin y, ω i ⊆ V \ D} :=
    groupCouponMeasure_real_congr_on_draws V y z
      (fun _ _ hxS ↦ ⟨_, hmeas, Set.Subset.rfl, hxS⟩) sep_exists_subset fun ω hω ↦
        exists_congr fun i ↦ by
          rw [Finset.subset_sdiff]
          exact ⟨fun hd ↦ ⟨(mem_groupCouponDraws.mp hω i).1, hd⟩, fun ⟨_, hd⟩ ↦ hd⟩
  rw [hcongr, groupCouponMeasure_real_exists_subset Finset.sdiff_subset hz,
    Finset.card_sdiff_of_subset hDV]

end Observables

/-! ### 3. Expectation, exact probability mass function, and cumulative distribution -/

section Distribution

private lemma mul_choose_pred_eq (n z : ℕ) : n * (n - 1).choose z = (n - z) * n.choose z := by
  rcases n with _ | m; · simp
  rcases z with _ | k; · simp
  rcases lt_or_ge m k with hmk | hkm
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmk), show m + 1 - (k + 1) = 0 by omega]
  · have hsum : (m + 1) * m.choose (k + 1) + (k + 1) * (m + 1).choose (k + 1) =
        (m + 1 - (k + 1)) * (m + 1).choose (k + 1) + (k + 1) * (m + 1).choose (k + 1) := by
      calc
        (m + 1) * m.choose (k + 1) + (k + 1) * (m + 1).choose (k + 1)
            = (m + 1) * (m.choose k + m.choose (k + 1)) := by
                rw [mul_comm (k + 1), ← Nat.add_one_mul_choose_eq m k]; ring
        _ = (m + 1 - (k + 1) + (k + 1)) * (m + 1).choose (k + 1) := by
            rw [← Nat.choose_succ_succ m k]; congr 1; omega
        _ = (m + 1 - (k + 1)) * (m + 1).choose (k + 1) + (k + 1) * (m + 1).choose (k + 1) := by
            ring
    exact Nat.add_right_cancel hsum

/-- **Stadje's group-drawing expectation formula** (Stadje 1990): for `W ⊆ V` with `0 < V.card`
and `z ≤ V.card`, the expected collected count in `W` equals `W.card * (1 - (1 - z / V.card) ^ y)`.
-/
theorem integral_groupCouponCount {α : Type*} [DecidableEq α] {V W : Finset α} {y z : ℕ}
    (hWV : W ⊆ V) (hV : 0 < V.card) (hz : z ≤ V.card) :
    ∫ ω, (groupCouponCount W y ω : ℝ) ∂groupCouponMeasure V y z =
      (W.card : ℝ) * (1 - (1 - (z : ℝ) / (V.card : ℝ)) ^ y) := by
  set μ := groupCouponMeasure V y z
  have : IsProbabilityMeasure μ := isProbabilityMeasure_groupCouponMeasure hz
  let ind (a : α) : (Fin y → Finset α) → ℝ := {ω | a ∈ groupCouponUnion y ω}.indicator 1
  have hind_meas (a : α) : MeasurableSet {ω : Fin y → Finset α | a ∈ groupCouponUnion y ω} :=
    measurableSet_mem_groupCouponUnion y a
  have hind_int (a : α) : Integrable (ind a) μ :=
    (integrable_indicator_iff (hind_meas a)).mpr integrableOn_const
  have hfun : (fun ω : Fin y → Finset α ↦ (groupCouponCount W y ω : ℝ)) =
      fun ω ↦ ∑ a ∈ W, ind a ω := by
    ext ω; simp only [ind, groupCouponCount_def, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Nat.cast_sum, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [hfun, integral_finsetSum W fun a _ ↦ hind_int a]
  have hterm : ∀ a ∈ W, ∫ ω, ind a ω ∂μ = 1 - (1 - (z : ℝ) / (V.card : ℝ)) ^ y := by
    intro a haW
    dsimp only [ind]
    rw [MeasureTheory.integral_indicator_one (hind_meas a)]
    have hprob : μ.real {ω | a ∈ groupCouponUnion y ω} =
        1 - μ.real {ω | a ∈ groupCouponUnion y ω}ᶜ := by
      linarith [probReal_compl_eq_one_sub (μ := μ) (hind_meas a)]
    have hcompl : μ.real {ω | a ∈ groupCouponUnion y ω}ᶜ =
        μ.real {ω | groupCouponUnion y ω ⊆ V.erase a} :=
      groupCouponMeasure_real_congr_on_draws V y z
        (fun _ _ hxS ↦ ⟨_, (hind_meas a).compl, Set.Subset.rfl, hxS⟩) sep_union_subset fun ω hω ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.subset_erase]
          exact ⟨fun hna ↦ ⟨groupCouponUnion_subset_of_mem_draws hω, hna⟩, fun ⟨_, hna⟩ ↦ hna⟩
    rw [hprob, hcompl, groupCouponMeasure_real_union_subset (Finset.erase_subset a V) hz,
      Finset.card_erase_of_mem (hWV haW)]
    have hnat : (V.card : ℝ) * ((V.card - 1).choose z : ℝ) =
        ((V.card - z : ℕ) : ℝ) * (V.card.choose z : ℝ) := by
      exact_mod_cast mul_choose_pred_eq V.card z
    rw [Nat.cast_sub hz] at hnat
    have hident : ((V.card - 1).choose z : ℝ) / (V.card.choose z : ℝ) =
        1 - (z : ℝ) / (V.card : ℝ) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hz).ne', Nat.cast_ne_zero.mpr hV.ne']
      linarith
    rw [hident]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma sum_powerset_neg_one_pow_sub_card {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ B ∈ s.powerset, (-1 : ℝ) ^ (s.card - B.card)) = if s = ∅ then 1 else 0 := by
  have hbij : ∑ B ∈ s.powerset, (-1 : ℝ) ^ (s.card - B.card) =
      ∑ C ∈ s.powerset, (-1 : ℝ) ^ C.card :=
    Finset.sum_bij (fun B _ ↦ s \ B)
      (fun B _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun B₁ h₁ B₂ h₂ heq ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₁),
          ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h₂), heq])
      (fun C hC ↦ ⟨s \ C, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hC)⟩)
      (fun B hB ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB)])
  have hcast : (∑ C ∈ s.powerset, (-1 : ℝ) ^ C.card) =
      ((∑ C ∈ s.powerset, (-1 : ℤ) ^ C.card : ℤ) : ℝ) := by push_cast; rfl
  rw [hbij, hcast, Finset.sum_powerset_neg_one_pow_card]
  split_ifs <;> simp

private lemma sum_powerset_indicator_subset {α : Type*} [DecidableEq α] {V W K U : Finset α}
    (hKW : K ⊆ W) :
    (∑ J ∈ K.powerset, (-1 : ℝ) ^ (K.card - J.card) *
        if U ⊆ (V \ W) ∪ J then (1 : ℝ) else 0) =
      if K ⊆ U ∧ U ⊆ (V \ W) ∪ K then (1 : ℝ) else 0 := by
  by_cases hUK : U ⊆ (V \ W) ∪ K
  · have hiff : ∀ J ∈ K.powerset, (U ⊆ (V \ W) ∪ J ↔ U ∩ K ⊆ J) := fun J _ ↦
      ⟨fun hUJ x hx ↦ (Finset.mem_union.mp (hUJ (Finset.mem_inter.mp hx).1)).elim
        (fun hVW ↦ ((Finset.mem_sdiff.mp hVW).2 (hKW (Finset.mem_inter.mp hx).2)).elim) id,
      fun hAK x hxU ↦ (Finset.mem_union.mp (hUK hxU)).elim (Finset.mem_union_left _)
        (fun hxK ↦ Finset.mem_union_right _ (hAK (Finset.mem_inter.mpr ⟨hxU, hxK⟩)))⟩
    have hcongr : (∑ J ∈ K.powerset, (-1 : ℝ) ^ (K.card - J.card) *
          if U ⊆ (V \ W) ∪ J then (1 : ℝ) else 0) =
        ∑ J ∈ K.powerset with U ∩ K ⊆ J, (-1 : ℝ) ^ (K.card - J.card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      by_cases h : U ∩ K ⊆ J
      · simp [h, (hiff J hJ).mpr h]
      · simp [h, mt (hiff J hJ).mp h]
    let A := U ∩ K
    have hAK : A ⊆ K := Finset.inter_subset_right
    have hbij : (∑ J ∈ K.powerset with A ⊆ J, (-1 : ℝ) ^ (K.card - J.card)) =
        ∑ B ∈ (K \ A).powerset, (-1 : ℝ) ^ ((K \ A).card - B.card) := by
      refine Finset.sum_bij (fun J _ ↦ J \ A) ?_ ?_ ?_ ?_
      · exact fun J hJ ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) Finset.Subset.rfl)
      · exact fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hJ₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hJ₂).2, heq]
      · intro B hB; have hBsub := Finset.mem_powerset.mp hB
        exact ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hAK (hBsub.trans Finset.sdiff_subset)), Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left (Disjoint.mono_right hBsub disjoint_sdiff_self_right)⟩
      · intro J hJ
        have hAJ := (Finset.mem_filter.mp hJ).2
        have hJK := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        congr 1; rw [Finset.card_sdiff_of_subset hAK, Finset.card_sdiff_of_subset hAJ]
        have := Finset.card_le_card hAJ; have := Finset.card_le_card hJK; omega
    rw [hcongr, hbij, sum_powerset_neg_one_pow_sub_card]
    have hKe : K \ A = ∅ ↔ K ⊆ U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hsub ↦ hsub.trans Finset.inter_subset_left,
        fun hKU ↦ Finset.subset_inter hKU Finset.Subset.rfl⟩
    simp only [hKe, hUK, and_true]
  · have hzero : ∀ J ∈ K.powerset, ¬ U ⊆ (V \ W) ∪ J := fun J hJ hUJ ↦
      hUK (hUJ.trans (Finset.union_subset_union Finset.Subset.rfl (Finset.mem_powerset.mp hJ)))
    rw [Finset.sum_eq_zero fun J hJ ↦ by simp [hzero J hJ],
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hUK]

private lemma measurableSet_inter_groupCouponUnion_eq {α : Type*} [DecidableEq α]
    {W K : Finset α} (y : ℕ) (hKW : K ⊆ W) :
    MeasurableSet {ω : Fin y → Finset α | W ∩ groupCouponUnion y ω = K} := by
  have heq : {ω : Fin y → Finset α | W ∩ groupCouponUnion y ω = K} =
      (⋂ a ∈ K, {ω | a ∈ groupCouponUnion y ω}) ∩
        (⋂ a ∈ W \ K, {ω | a ∈ groupCouponUnion y ω}ᶜ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.ext_iff, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨fun a haK ↦ ((h a).mpr haK).2,
      fun a ⟨haW, haK⟩ haU ↦ haK ((h a).mp ⟨haW, haU⟩)⟩,
      fun ⟨h1, h2⟩ a ↦ ⟨fun ⟨haW, haU⟩ ↦ by_contra fun haK ↦ h2 a ⟨haW, haK⟩ haU,
        fun haK ↦ ⟨hKW haK, h1 a haK⟩⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter K fun a _ ↦ measurableSet_mem_groupCouponUnion y a).inter
    (Finset.measurableSet_biInter (W \ K) fun a _ ↦ (measurableSet_mem_groupCouponUnion y a).compl)

private lemma groupCouponMeasure_real_inter_eq_subset {α : Type*} [DecidableEq α]
    {V W K : Finset α} {y z : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) (hKW : K ⊆ W) :
    (groupCouponMeasure V y z).real {ω | W ∩ groupCouponUnion y ω = K} =
      ∑ j ∈ Finset.range (K.card + 1), (-1 : ℝ) ^ j * (K.card.choose j : ℝ) *
        (((V.card - W.card + K.card - j).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  classical
  rw [groupCouponMeasure_real_apply_of_measurableSet V y z
    (measurableSet_inter_groupCouponUnion_eq y hKW)]
  set D := groupCouponDraws V y z
  set N : ℝ := (V.card.choose z : ℝ) ^ y
  have hpoint : ∀ ω ∈ D, (if W ∩ groupCouponUnion y ω = K then (1 : ℝ) else 0) =
      ∑ J ∈ K.powerset, (-1 : ℝ) ^ (K.card - J.card) *
        if groupCouponUnion y ω ⊆ (V \ W) ∪ J then (1 : ℝ) else 0 := by
    intro ω hω
    have hUV := groupCouponUnion_subset_of_mem_draws hω
    rw [sum_powerset_indicator_subset hKW]
    have hiff : (W ∩ groupCouponUnion y ω = K) ↔
        (K ⊆ groupCouponUnion y ω ∧ groupCouponUnion y ω ⊆ (V \ W) ∪ K) := by
      refine ⟨fun h ↦ ⟨h ▸ Finset.inter_subset_right, fun x hxU ↦ ?_⟩, fun ⟨hKU, hUK⟩ ↦ ?_⟩
      · by_cases hxW : x ∈ W
        · exact Finset.mem_union_right _ (h ▸ Finset.mem_inter.mpr ⟨hxW, hxU⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hUV hxU, hxW⟩)
      · ext x; simp only [Finset.mem_inter]
        exact ⟨fun ⟨hxW, hxU⟩ ↦ (Finset.mem_union.mp (hUK hxU)).elim
          (fun hVW ↦ ((Finset.mem_sdiff.mp hVW).2 hxW).elim) id, fun hxK ↦ ⟨hKW hxK, hKU hxK⟩⟩
    simp only [hiff]
  have hcard_sum : ((D.filter (· ∈ {ω | W ∩ groupCouponUnion y ω = K})).card : ℝ) / N =
      ∑ J ∈ K.powerset, (-1 : ℝ) ^ (K.card - J.card) *
        (((D.filter (fun ω ↦ groupCouponUnion y ω ⊆ (V \ W) ∪ J)).card : ℝ) / N) := by
    simp only [Finset.card_filter, Set.mem_ofPred_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
  rw [hcard_sum]
  have hJval : ∀ J ∈ K.powerset,
      ((D.filter (fun ω ↦ groupCouponUnion y ω ⊆ (V \ W) ∪ J)).card : ℝ) / N =
        (((V.card - W.card + J.card).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
    intro J hJ
    have hJW : J ⊆ W := (Finset.mem_powerset.mp hJ).trans hKW
    have hsubV : (V \ W) ∪ J ⊆ V := Finset.union_subset Finset.sdiff_subset (hJW.trans hWV)
    have hu := groupCouponMeasure_real_union_subset hsubV hz (y := y)
    rw [groupCouponMeasure_real_eq_card_filter_div V y z _ sep_union_subset] at hu
    have hcu : ((V \ W) ∪ J).card = V.card - W.card + J.card := by
      rw [Finset.card_union_of_disjoint (Disjoint.mono_right hJW disjoint_sdiff_self_left),
        Finset.card_sdiff_of_subset hWV]
    simpa [D, N, hcu] using hu
  rw [Finset.sum_congr rfl fun J hJ ↦ by rw [hJval J hJ], Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_powersetCard_of_ne hij K K]
  have hslice : ∀ s ∈ Finset.range (K.card + 1),
      (∑ J ∈ K.powersetCard s, (-1 : ℝ) ^ (K.card - J.card) *
          (((V.card - W.card + J.card).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y) =
        (K.card.choose s : ℝ) * ((-1 : ℝ) ^ (K.card - s) *
          (((V.card - W.card + s).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y) := fun s _ ↦ by
    rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2],
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hslice, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ K.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjk, Nat.choose_symm hjk, Nat.add_sub_assoc hjk]; ring

/-- **Stadje's group-drawing probability mass function** (Stadje 1990): for `W ⊆ V`, `z ≤ V.card`,
and `k ≤ W.card`, the exact probability that `k` elements of `W` are collected in `y` draws. -/
theorem groupCouponMeasure_real_count_eq {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z k : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) (hk : k ≤ W.card) :
    (groupCouponMeasure V y z).real {ω | groupCouponCount W y ω = k} =
      (W.card.choose k : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) *
          (((V.card - W.card + k - j).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  obtain ⟨K₀, hK₀⟩ := Finset.powersetCard_nonempty.mpr hk
  have hK₀W : K₀ ⊆ W := (Finset.mem_powersetCard.mp hK₀).1
  have hK₀card : K₀.card = k := (Finset.mem_powersetCard.mp hK₀).2
  have hpart : {ω : Fin y → Finset α | groupCouponCount W y ω = k} =
      ⋃ K ∈ W.powersetCard k, {ω : Fin y → Finset α | W ∩ groupCouponUnion y ω = K} := by
    ext ω; simp [groupCouponCount_def, Finset.mem_powersetCard]
  have hdisj : (W.powersetCard k : Set (Finset α)).PairwiseDisjoint
      (fun K ↦ {ω : Fin y → Finset α | W ∩ groupCouponUnion y ω = K}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have : IsProbabilityMeasure (groupCouponMeasure V y z) :=
    isProbabilityMeasure_groupCouponMeasure hz
  rw [hpart, measureReal_biUnion_finset hdisj fun _ hK ↦
    measurableSet_inter_groupCouponUnion_eq y (Finset.mem_powersetCard.mp hK).1]
  have hsymm : ∀ K ∈ W.powersetCard k,
      (groupCouponMeasure V y z).real {ω | W ∩ groupCouponUnion y ω = K} =
        (groupCouponMeasure V y z).real {ω | W ∩ groupCouponUnion y ω = K₀} := fun K hK ↦ by
    rw [groupCouponMeasure_real_inter_eq_subset hWV hz (Finset.mem_powersetCard.mp hK).1,
      groupCouponMeasure_real_inter_eq_subset hWV hz hK₀W,
      (Finset.mem_powersetCard.mp hK).2, hK₀card]
  rw [Finset.sum_congr rfl hsymm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    groupCouponMeasure_real_inter_eq_subset hWV hz hK₀W, hK₀card]

/-- Above `W.card`, the probability that `groupCouponCount W y ω = k` vanishes. -/
theorem groupCouponMeasure_real_count_eq_zero_of_gt {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z k : ℕ} (hk : W.card < k) :
    (groupCouponMeasure V y z).real {ω | groupCouponCount W y ω = k} = 0 := by
  have hempty : {ω : Fin y → Finset α | groupCouponCount W y ω = k} = ∅ := by
    ext ω; simp [((groupCouponCount_le_card W y ω).trans_lt hk).ne]
  simp [hempty]

/-- Full-subset collection probability (Stadje 1990): for `W ⊆ V` and `z ≤ V.card`, the
probability that `y` uniform draws of size `z` cover all of `W`. -/
theorem groupCouponMeasure_real_subset_union {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | W ⊆ groupCouponUnion y ω} =
      ∑ j ∈ Finset.range (W.card + 1),
        (-1 : ℝ) ^ j * (W.card.choose j : ℝ) *
          (((V.card - j).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  have hevent : {ω : Fin y → Finset α | W ⊆ groupCouponUnion y ω} =
      {ω : Fin y → Finset α | groupCouponCount W y ω = W.card} := by
    ext ω; simp only [Set.mem_ofPred_eq, groupCouponCount_def]
    exact ⟨fun h ↦ by rw [Finset.inter_eq_left.mpr h],
      fun h ↦ Finset.inter_eq_left.mp
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge)⟩
  rw [hevent, groupCouponMeasure_real_count_eq hWV hz le_rfl, Nat.choose_self, Nat.cast_one,
    one_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.sub_add_cancel (Finset.card_le_card hWV)]

/-- Classical full-population group-collector probability (Stadje 1990): for `z ≤ V.card`, the
probability that `y` independent uniform draws of size `z` cover the entire population `V`. -/
theorem groupCouponMeasure_real_union_eq_self {α : Type*} [DecidableEq α] {V : Finset α}
    {y z : ℕ} (hz : z ≤ V.card) :
    (groupCouponMeasure V y z).real {ω | groupCouponUnion y ω = V} =
      ∑ j ∈ Finset.range (V.card + 1),
        (-1 : ℝ) ^ j * (V.card.choose j : ℝ) *
          (((V.card - j).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  have hsep_eq : ∀ ω ∈ groupCouponDraws V y z,
      ω ∉ {ω' : Fin y → Finset α | groupCouponUnion y ω' = V} →
        ∃ U, MeasurableSet U ∧
          {ω' : Fin y → Finset α | groupCouponUnion y ω' = V} ⊆ U ∧ ω ∉ U := by
    intro ω hω hne
    obtain ⟨a, haV, haU⟩ := Finset.not_subset.mp
      (fun hVsub ↦ hne (Finset.Subset.antisymm (groupCouponUnion_subset_of_mem_draws hω) hVsub))
    refine ⟨{ω' | a ∈ groupCouponUnion y ω'}, measurableSet_mem_groupCouponUnion y a,
      fun ω' hω' ↦ ?_, haU⟩
    change a ∈ groupCouponUnion y ω'; rw [show groupCouponUnion y ω' = V from hω']; exact haV
  have hmeas_sub : MeasurableSet {ω : Fin y → Finset α | V ⊆ groupCouponUnion y ω} := by
    have heq : {ω : Fin y → Finset α | V ⊆ groupCouponUnion y ω} =
        ⋂ a ∈ V, {ω : Fin y → Finset α | a ∈ groupCouponUnion y ω} := by
      ext ω; simp [Finset.subset_iff]
    rw [heq]; exact Finset.measurableSet_biInter V fun a _ ↦ measurableSet_mem_groupCouponUnion y a
  have hcongr : (groupCouponMeasure V y z).real {ω | groupCouponUnion y ω = V} =
      (groupCouponMeasure V y z).real {ω | V ⊆ groupCouponUnion y ω} :=
    groupCouponMeasure_real_congr_on_draws V y z hsep_eq
      (fun _ _ hxS ↦ ⟨_, hmeas_sub, Set.Subset.rfl, hxS⟩) fun ω hω ↦
        ⟨fun h ↦ h.symm.le,
          fun h ↦ Finset.Subset.antisymm (groupCouponUnion_subset_of_mem_draws hω) h⟩
  rw [hcongr, groupCouponMeasure_real_subset_union Finset.Subset.rfl hz]

/-- Shifted-index summation form of `stadjeGroupProb (x - 1) l s T m` for `1 ≤ x`. -/
theorem stadjeGroupProb_pred_eq_sum {x l s T m : ℕ} (hx : 1 ≤ x) :
    stadjeGroupProb (x - 1) l s T m =
      ∑ i ∈ Finset.range x,
        (-1 : ℝ) ^ (x - i + 1) * (l.choose i : ℝ) * ((l - i - 1).choose (l - x) : ℝ) *
          (((s - l + i).choose m : ℝ) / (s.choose m : ℝ)) ^ T := by
  rw [stadjeGroupProb_def, show x - 1 + 1 = x by omega, show l - (x - 1) - 1 = l - x by omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hix : i < x := Finset.mem_range.mp hi
  have hsign : (-1 : ℝ) ^ (x - 1 - i) = (-1 : ℝ) ^ (x - i + 1) := by
    rw [show x - i + 1 = (x - 1 - i) + 2 by omega, pow_add]; norm_num
  rw [hsign]

/-- **Stadje's strict cumulative distribution formula** (Stadje 1990): for `W ⊆ V`, `z ≤ V.card`,
and `x ≤ W.card`, `P(groupCouponCount W y ω < x)` equals `0` if `x = 0` and
`stadjeGroupProb (x - 1) W.card V.card y z` otherwise, derived from `stadjeGroupProb_eq_prob`. -/
theorem groupCouponMeasure_real_count_lt {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z x : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) (hx : x ≤ W.card) :
    (groupCouponMeasure V y z).real {ω | groupCouponCount W y ω < x} =
      if x = 0 then 0 else stadjeGroupProb (x - 1) W.card V.card y z := by
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne']
  rcases Nat.eq_zero_or_pos y with rfl | hy_pos
  · have : IsProbabilityMeasure (groupCouponMeasure V 0 z) :=
      isProbabilityMeasure_groupCouponMeasure hz
    have huniv : {ω : Fin 0 → Finset α | groupCouponCount W 0 ω < x} = Set.univ := by
      ext ω; simp [hx_pos]
    rw [huniv, probReal_univ, stadjeGroupProb_def, show x - 1 + 1 = x by omega,
      show W.card - (x - 1) - 1 = W.card - x by omega]
    have hsum := sum_negOnePow_choose_card_inter_eq_ite (A := W) rfl (by omega : x - 1 < W.card) ∅
    simp only [Finset.empty_inter, Finset.card_empty, Nat.zero_le, ite_true, Finset.empty_subset,
      Finset.filter_true, Finset.card_powersetCard, show x - 1 + 1 = x by omega,
      show W.card - (x - 1) - 1 = W.card - x by omega] at hsum
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_zero, mul_one]; ring
  · have hevent : {ω : Fin y → Finset α | groupCouponCount W y ω < x} =
        {ω : Fin y → Finset α | (W ∩ Finset.univ.biUnion ω).card ≤ x - 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, groupCouponCount_def, groupCouponUnion_def]; omega
    rw [groupCouponMeasure_eq_pmfToMeasure hz, hevent, measureReal_def]
    exact stadjeGroupProb_eq_prob rfl hWV rfl hy_pos hz (by omega)

/-- Single-sum alternating binomial form of `P(groupCouponCount W y ω < x)` for `x ≤ W.card`. -/
theorem groupCouponMeasure_real_count_lt_eq_sum {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z x : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) (hx : x ≤ W.card) :
    (groupCouponMeasure V y z).real {ω | groupCouponCount W y ω < x} =
      ∑ i ∈ Finset.range x,
        (-1 : ℝ) ^ (x - i + 1) * (W.card.choose i : ℝ) *
          ((W.card - i - 1).choose (W.card - x) : ℝ) *
          (((V.card - W.card + i).choose z : ℝ) / (V.card.choose z : ℝ)) ^ y := by
  rw [groupCouponMeasure_real_count_lt hWV hz hx]
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne']
    exact stadjeGroupProb_pred_eq_sum hx_pos

/-- Whenever `W.card < x` and `z ≤ V.card`, `P(groupCouponCount W y ω < x) = 1`. -/
theorem groupCouponMeasure_real_count_lt_of_gt {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z x : ℕ} (hz : z ≤ V.card) (hx : W.card < x) :
    (groupCouponMeasure V y z).real {ω | groupCouponCount W y ω < x} = 1 := by
  have : IsProbabilityMeasure (groupCouponMeasure V y z) :=
    isProbabilityMeasure_groupCouponMeasure hz
  have huniv : {ω : Fin y → Finset α | groupCouponCount W y ω < x} = Set.univ := by
    ext ω; simp [(groupCouponCount_le_card W y ω).trans_lt hx]
  rw [huniv, probReal_univ]

/-- Upper-tail probability `P(x ≤ groupCouponCount W y ω)` via strict-CDF complementation. -/
theorem groupCouponMeasure_real_le_count {α : Type*} [DecidableEq α] {V W : Finset α}
    {y z x : ℕ} (hWV : W ⊆ V) (hz : z ≤ V.card) (hx : x ≤ W.card) :
    (groupCouponMeasure V y z).real {ω | x ≤ groupCouponCount W y ω} =
      1 - if x = 0 then 0 else stadjeGroupProb (x - 1) W.card V.card y z := by
  have : IsProbabilityMeasure (groupCouponMeasure V y z) :=
    isProbabilityMeasure_groupCouponMeasure hz
  have hmeas : MeasurableSet {ω : Fin y → Finset α | groupCouponCount W y ω < x} :=
    measurable_groupCouponCount W y (MeasurableSet.of_discrete (s := Set.Iio x))
  have hcompl : {ω : Fin y → Finset α | x ≤ groupCouponCount W y ω} =
      {ω : Fin y → Finset α | groupCouponCount W y ω < x}ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas, groupCouponMeasure_real_count_lt hWV hz hx]

end Distribution

/-! ### 4. Concrete four-element group-drawing benchmark -/

section Benchmark

/-- Non-degenerate benchmark on `V = Finset.univ : Finset (Fin 4)` with `W = {0, 1}`, `y = 2`,
and `z = 2`: 36 sample configurations, mean `3 / 2`, point masses `1 / 36`, `4 / 9`, `19 / 36` at
`k = 0, 1, 2`, and strict cumulative probability `17 / 36` at `x = 2`. -/
theorem groupCoupon_fin4_benchmark :
    let V : Finset (Fin 4) := Finset.univ
    let W : Finset (Fin 4) := {0, 1}
    (groupCouponDraws V 2 2).card = 36 ∧
      ∫ ω, (groupCouponCount W 2 ω : ℝ) ∂groupCouponMeasure V 2 2 = 3 / 2 ∧
      (groupCouponMeasure V 2 2).real {ω | groupCouponCount W 2 ω = 0} = 1 / 36 ∧
      (groupCouponMeasure V 2 2).real {ω | groupCouponCount W 2 ω = 1} = 4 / 9 ∧
      (groupCouponMeasure V 2 2).real {ω | groupCouponCount W 2 ω = 2} = 19 / 36 ∧
      (groupCouponMeasure V 2 2).real {ω | groupCouponCount W 2 ω < 2} = 17 / 36 := by
  dsimp only
  have hWV : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  have hVcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have hWcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hVpos : 0 < (Finset.univ : Finset (Fin 4)).card := by omega
  have hz : 2 ≤ (Finset.univ : Finset (Fin 4)).card := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_groupCouponDraws, hVcard]; decide
  · rw [integral_groupCouponCount hWV hVpos hz, hVcard, hWcard]; norm_num
  · rw [groupCouponMeasure_real_count_eq hWV hz (by omega), hVcard, hWcard]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num
  · rw [groupCouponMeasure_real_count_eq hWV hz (by omega), hVcard, hWcard]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num
  · rw [groupCouponMeasure_real_count_eq hWV hz (by omega), hVcard, hWcard]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num
  · rw [groupCouponMeasure_real_count_lt_eq_sum hWV hz (by omega), hVcard, hWcard]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num

end Benchmark

end ProbabilityTheory
