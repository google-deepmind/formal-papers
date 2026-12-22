module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Process.HittingTime
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting

import PaperLib.Probability.CoveringHittingTimes.PartialCouponCollector
import TauCeti.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hitting Times of Monotone Set Families under Uniform I.I.D. Sampling

This module develops the exact distribution and expectation theory of the first hitting time of an
upward-closed family of finite subsets under independent uniform sampling with replacement on a
finite nonempty state space.

Given a discrete-time coordinate trajectory `ω : ℕ → α`, `MeasureTheory.prefixFinset ω m` collects
the finite set of distinct states visited during the first `m` steps `{0, …, m - 1}`, and
`MeasureTheory.familyHittingTime ℱ ω` records the earliest step `m : WithTop ℕ` at which
`prefixFinset ω m ∈ ℱ`. Under the i.i.d. uniform product measure `MeasureTheory.iidUniformMeasure α`
on `ℕ → α`:

1. We compute the exact prefix-inclusion probability
   `(iidUniformMeasure α).real {ω | prefixFinset ω k ⊆ T} = (T.card / Fintype.card α) ^ k`,
   derive the alternating powerset inclusion–exclusion formula for `{ω | prefixFinset ω k = S}`,
   and sum the resulting geometric series via an elementary discrete Beta alternating binomial sum
   to obtain `∑' k, (iidUniformMeasure α).real {ω | prefixFinset ω k = S} = ((n - 1).choose |S|)⁻¹`
   for every proper subset `S` (`S.card < n`).
2. When `ℱ` is upward-closed (`IsUpperSet ℱ`) and contains `Finset.univ`, the tail event
   `{ω | k + 1 ≤ familyHittingTime ℱ ω}` coincides with `{ω | prefixFinset ω k ∉ ℱ}`, yielding
   finiteness of the Lebesgue expectation and four equivalent closed-form representations:
   - sum of `((n - 1).choose S.card)⁻¹` over all non-recovering subsets `S ∉ ℱ`,
   - cardinality-stratified sum of non-recovery counts divided by `(n - 1).choose s`,
   - `1` plus the positive-size (`1 ≤ s < n`) non-recovery sum when `∅ ∉ ℱ`, and
   - coupon-collector baseline `n * H_n` minus the positive-size recovery sum when `∅ ∉ ℱ`.
3. We provide concrete witnesses on `Fin 2` (singleton hitting with mean `2`, full-space coupon
   collection with mean `3`, and immediate hitting of `Set.univ` with mean `0`).

## Main declarations

* `MeasureTheory.prefixFinset`, `MeasureTheory.prefixFinset_def`,
  `MeasureTheory.prefixFinset_zero`, `MeasureTheory.prefixFinset_mono`,
  `MeasureTheory.prefixFinset_subset_univ`, `MeasureTheory.measurable_prefixFinset`:
  prefix collected set of the first `m` coordinates and its basic and measurability properties.
* `MeasureTheory.familyHittingTime`, `MeasureTheory.familyHittingTime_def`,
  `MeasureTheory.coe_succ_le_familyHittingTime_iff`,
  `MeasureTheory.familyHittingTime_eq_zero_of_empty_mem`,
  `MeasureTheory.measurable_familyHittingTime`:
  first hitting time of a family `ℱ : Set (Finset α)`, upward-closed tail characterization,
  zero-time boundary law when `∅ ∈ ℱ`, and measurability.
* `MeasureTheory.iidUniformMeasure`, `MeasureTheory.iidUniformMeasure_def`,
  `MeasureTheory.isProbabilityMeasure_iidUniformMeasure`,
  `MeasureTheory.iidUniformMeasure_prefixFinset_subset`,
  `MeasureTheory.iidUniformMeasureReal_prefixFinset_eq`,
  `MeasureTheory.tsum_iidUniformMeasureReal_prefixFinset_eq`:
  i.i.d. uniform product measure on `ℕ → α`, prefix-subset power law, inclusion–exclusion formula
  for exact prefix sets, and reciprocal-binomial geometric series identity.
* `MeasureTheory.lintegral_familyHittingTime_ne_top`,
  `MeasureTheory.toReal_lintegral_familyHittingTime_eq_sum_filter`,
  `MeasureTheory.toReal_lintegral_familyHittingTime_eq_sum_nonRecovery`,
  `MeasureTheory.toReal_lintegral_familyHittingTime_eq_one_add_sum_nonRecovery`,
  `MeasureTheory.toReal_lintegral_familyHittingTime_eq_harmonic_sub_sum_recovery`:
  finiteness and exact real expectation identities for hitting times of upward-closed families
  containing `Finset.univ`.
* `MeasureTheory.toReal_lintegral_familyHittingTime_fin_two_mem_zero`,
  `MeasureTheory.toReal_lintegral_familyHittingTime_fin_two_singleton_univ`,
  `MeasureTheory.lintegral_familyHittingTime_univ_eq_zero`:
  concrete non-vacuity and `∅ ∈ ℱ` boundary witnesses under standard Lean axioms.

## References

* Avital Boruchovsky, Ohad Elishco, Ryan Gabrys, Anina Gruica, Itzhak Tamo, et al., *Making It
  to First: The Random Access Problem in DNA Storage*, arXiv:2501.12274 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace MeasureTheory

open ProbabilityTheory
open scoped ENNReal

/-! ### Prefix collected sets and family hitting times -/

section PrefixAndHitting

/-- The finite set of distinct states collected during the first `m` steps `{0, …, m - 1}` of a
discrete-time sample path `ω : ℕ → α`. -/
def prefixFinset {α : Type*} [DecidableEq α] (ω : ℕ → α) (m : ℕ) : Finset α :=
  (Finset.range m).image ω

/-- Definitional expansion of `MeasureTheory.prefixFinset`. -/
theorem prefixFinset_def {α : Type*} [DecidableEq α] (ω : ℕ → α) (m : ℕ) :
    prefixFinset ω m = (Finset.range m).image ω := by
  rfl

/-- Before any sample is drawn (`m = 0`), the prefix collected set is empty. -/
@[simp, grind =]
theorem prefixFinset_zero {α : Type*} [DecidableEq α] (ω : ℕ → α) :
    prefixFinset ω 0 = ∅ := by
  simp [prefixFinset_def]

/-- The prefix collected set `prefixFinset ω m` grows monotonically with the horizon `m`. -/
theorem prefixFinset_mono {α : Type*} [DecidableEq α] (ω : ℕ → α) :
    Monotone (prefixFinset ω) :=
  fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)

/-- On a finite state space `α`, every prefix collected set is contained in `Finset.univ`. -/
theorem prefixFinset_subset_univ {α : Type*} [Fintype α] [DecidableEq α] (ω : ℕ → α) (m : ℕ) :
    prefixFinset ω m ⊆ Finset.univ :=
  Finset.subset_univ _

/-- On a discrete measurable space `α`, the map `ω ↦ prefixFinset ω m` is measurable on `ℕ → α`
for every horizon `m : ℕ`. -/
@[fun_prop]
theorem measurable_prefixFinset {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (m : ℕ) :
    Measurable fun ω : ℕ → α ↦ prefixFinset ω m := by
  rw [measurable_finset_iff]
  intro a
  have heq : (fun ω : ℕ → α ↦ a ∈ prefixFinset ω m) =
      fun ω ↦ ∃ j ∈ Finset.range m, ω j = a := by
    ext ω
    simp [prefixFinset_def, eq_comm]
  rw [heq]
  refine Measurable.exists fun j ↦ ?_
  by_cases hj : j ∈ Finset.range m
  · simp only [hj, true_and]
    exact (Measurable.of_discrete (f := fun x : α ↦ x = a)).comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ α) j)
  · simp [hj]

/-- The first hitting time (in `WithTop ℕ`) at which the prefix collected set `prefixFinset ω m`
enters a target family `ℱ : Set (Finset α)`, starting from step `0`. -/
noncomputable def familyHittingTime {α : Type*} [DecidableEq α] (ℱ : Set (Finset α))
    (ω : ℕ → α) : WithTop ℕ :=
  Function.hittingAfter (prefixFinset ω) ℱ 0

/-- Definitional expansion of `MeasureTheory.familyHittingTime`. -/
theorem familyHittingTime_def {α : Type*} [DecidableEq α] (ℱ : Set (Finset α)) (ω : ℕ → α) :
    familyHittingTime ℱ ω = Function.hittingAfter (prefixFinset ω) ℱ 0 := by
  rfl

/-- For an upward-closed family `ℱ : Set (Finset α)`, the hitting time `familyHittingTime ℱ ω` is
at least `k + 1` if and only if the `k`-step prefix set `prefixFinset ω k` has not yet entered
`ℱ`. -/
theorem coe_succ_le_familyHittingTime_iff {α : Type*} [DecidableEq α] {ℱ : Set (Finset α)}
    (hUp : IsUpperSet ℱ) (ω : ℕ → α) (k : ℕ) :
    ((k + 1 : ℕ) : WithTop ℕ) ≤ familyHittingTime ℱ ω ↔ prefixFinset ω k ∉ ℱ := by
  rw [familyHittingTime_def]
  have hle : (((k + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter (prefixFinset ω) ℱ 0) ↔
      ¬ (Function.hittingAfter (prefixFinset ω) ℱ 0 ≤ (WithTop.some k)) := by
    cases Function.hittingAfter (prefixFinset ω) ℱ 0 with
    | top => simp
    | coe n =>
      exact WithTop.coe_le_coe.trans
        ((show k + 1 ≤ n ↔ ¬ n ≤ k by omega).trans WithTop.coe_le_coe.not.symm)
  rw [hle, Function.hittingAfter_le_iff]
  constructor
  · intro h hk
    exact h ⟨k, ⟨Nat.zero_le k, le_rfl⟩, hk⟩
  · rintro hk ⟨j, ⟨_, hjk⟩, hj⟩
    exact hk (hUp (prefixFinset_mono ω hjk) hj)

/-- If the empty set belongs to `ℱ`, the family hitting time vanishes identically because
`prefixFinset ω 0 = ∅ ∈ ℱ`. -/
theorem familyHittingTime_eq_zero_of_empty_mem {α : Type*} [DecidableEq α] {ℱ : Set (Finset α)}
    (hEmpty : ∅ ∈ ℱ) (ω : ℕ → α) :
    familyHittingTime ℱ ω = 0 := by
  rw [familyHittingTime_def]
  exact Function.hittingAfter_eq_start (by simpa using hEmpty)

/-- On a finite discrete measurable state space `α`, `familyHittingTime ℱ` is measurable on
`ℕ → α` for every family `ℱ : Set (Finset α)`. -/
@[fun_prop]
theorem measurable_familyHittingTime {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ℱ : Set (Finset α)) :
    Measurable (familyHittingTime ℱ) := by
  have hℱ : MeasurableSet ℱ := Set.Countable.measurableSet (Set.to_countable ℱ)
  have hadapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ α)) (fun m ω ↦ prefixFinset ω m) := by
    intro m
    let g : (∀ _i : Finset.Iic m, α) → Finset α := fun y ↦
      (Finset.range m).attach.image fun j ↦
        y ⟨j.val, Finset.mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp j.property))⟩
    have hg : Measurable g := measurable_of_countable g
    have heq : (fun ω : ℕ → α ↦ prefixFinset ω m) =
        g ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ α) m := by
      ext ω a
      simp [prefixFinset_def, g, Preorder.frestrictLe_apply]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    change @Measurable (ℕ → α) (Finset α)
      (MeasurableSpace.pi.comap (Preorder.frestrictLe (π := fun _ : ℕ ↦ α) m)) _
      (fun ω ↦ prefixFinset ω m)
    rw [heq]
    exact hg.comp (comap_measurable _)
  exact (hadapt.isStoppingTime_hittingAfter (n := 0) hℱ).measurable'

end PrefixAndHitting

/-! ### I.i.d. uniform product measure and subset-hit series -/

section IidUniform

/-- The infinite i.i.d. uniform product probability measure on `ℕ → α` for a finite nonempty
measurable state space `α`, factored onto `ProbabilityTheory.uniformOnSeqMeasure`. -/
@[nolint unusedArguments]
noncomputable def iidUniformMeasure (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure (ℕ → α) :=
  uniformOnSeqMeasure α

/-- Definitional expansion of `MeasureTheory.iidUniformMeasure`. -/
theorem iidUniformMeasure_def (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    iidUniformMeasure α = Measure.infinitePiNat fun _ ↦ uniformOn (Set.univ : Set α) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set α)) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  change uniformOnSeqMeasure α = _
  rw [uniformOnSeqMeasure_def]
  exact IsProjectiveLimit.unique (Measure.isProjectiveLimit_infinitePi _)
    (Measure.isProjectiveLimit_infinitePiNat _)

/-- For a finite nonempty measurable state space `α`, `iidUniformMeasure α` is a probability
measure on `ℕ → α`. -/
instance isProbabilityMeasure_iidUniformMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (iidUniformMeasure α) := by
  change IsProbabilityMeasure (uniformOnSeqMeasure α)
  infer_instance

/-- Under `iidUniformMeasure α`, the real probability that the first `k` samples all fall inside a
subset `T : Finset α` equals `(T.card / Fintype.card α) ^ k`. -/
theorem iidUniformMeasure_prefixFinset_subset {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (T : Finset α) (k : ℕ) :
    (iidUniformMeasure α).real {ω | prefixFinset ω k ⊆ T} =
      ((T.card : ℝ) / Fintype.card α) ^ k := by
  have hset : {ω : ℕ → α | prefixFinset ω k ⊆ T} = {ω : ℕ → α | ∀ j < k, ω j ∉ Tᶜ} := by
    ext ω
    simp [prefixFinset_def, Finset.image_subset_iff]
  rw [show iidUniformMeasure α = uniformOnSeqMeasure α from rfl, hset,
    uniformOnSeqMeasure_forall_lt_not_mem_real Tᶜ k, Finset.card_compl,
    Nat.cast_sub (Finset.card_le_univ T)]
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  field_simp [hn0]
  ring

private lemma sum_powerset_neg_one_pow_card_sub_indicator {α : Type*} [DecidableEq α]
    (R S : Finset α) :
    (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (S.card - T.card) else 0) =
      if R = S then 1 else 0 := by
  by_cases hRS : R ⊆ S
  · let D : Finset α := S \ R
    have hbij : (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (S.card - T.card) else 0) =
        ∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hT).2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
        calc T₁ = S \ (S \ T₁) := (Finset.sdiff_sdiff_eq_self h1).symm
          _ = S \ (S \ T₂) := by rw [heq]
          _ = T₂ := Finset.sdiff_sdiff_eq_self h2
      · intro U hU
        have hUD : U ⊆ S \ R := Finset.mem_powerset.mp hU
        have hUS : U ⊆ S := hUD.trans Finset.sdiff_subset
        refine ⟨S \ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
          Finset.sdiff_sdiff_eq_self hUS⟩
        intro x hxR
        rw [Finset.mem_sdiff]
        exact ⟨hRS hxR, fun hxU ↦ (Finset.mem_sdiff.mp (hUD hxU)).2 hxR⟩
      · intro T hT
        have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        rw [Finset.card_sdiff_of_subset hTS]
    rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
    have hiff : D = ∅ ↔ R = S := by
      simp only [D, Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hSR ↦ Finset.Subset.antisymm hRS hSR, fun hEq ↦ hEq ▸ Finset.Subset.rfl⟩
    by_cases hEq : R = S
    · simp [hiff.mpr hEq, hEq]
    · simp [mt hiff.mp hEq, hEq]
  · rw [Finset.sum_eq_zero, ite_eq_right_iff.mpr]
    · rintro rfl
      exact absurd Finset.Subset.rfl hRS
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      exact ite_eq_right_iff.mpr fun hRT ↦ absurd (hRT.trans hTS) hRS

/-- **Inclusion–exclusion for exact prefix sets.** Under `iidUniformMeasure α`, the real
probability that `prefixFinset ω k = S` equals the alternating powerset sum
`∑ T ∈ S.powerset, (-1) ^ (S.card - T.card) * (T.card / Fintype.card α) ^ k`. -/
theorem iidUniformMeasureReal_prefixFinset_eq {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α) (k : ℕ) :
    (iidUniformMeasure α).real {ω | prefixFinset ω k = S} =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * ((T.card : ℝ) / Fintype.card α) ^ k := by
  have hmeas_eq : MeasurableSet {ω : ℕ → α | prefixFinset ω k = S} :=
    (measurableSet_singleton S).preimage (measurable_prefixFinset k)
  have hmeas_sub : ∀ T : Finset α, MeasurableSet {ω : ℕ → α | prefixFinset ω k ⊆ T} := fun T ↦
    (Set.Countable.measurableSet (Set.to_countable {R : Finset α | R ⊆ T})).preimage
      (measurable_prefixFinset k)
  rw [← integral_indicator_one hmeas_eq]
  have hpoint : ∀ ω : ℕ → α,
      ({ω' : ℕ → α | prefixFinset ω' k = S}.indicator (1 : (ℕ → α) → ℝ)) ω =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
          ({ω' : ℕ → α | prefixFinset ω' k ⊆ T}.indicator (1 : (ℕ → α) → ℝ)) ω := fun ω ↦ by
    have hsum := sum_powerset_neg_one_pow_card_sub_indicator (prefixFinset ω k) S
    have hL : ({ω' : ℕ → α | prefixFinset ω' k = S}.indicator (1 : (ℕ → α) → ℝ)) ω =
        if prefixFinset ω k = S then (1 : ℝ) else 0 := by
      by_cases h : prefixFinset ω k = S <;> simp [h]
    rw [hL, ← hsum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : prefixFinset ω k ⊆ T <;> simp [h]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_finsetSum S.powerset fun T _ ↦
      ((integrable_indicator_iff (hmeas_sub T)).mpr integrableOn_const).const_mul _]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hmeas_sub T),
    iidUniformMeasure_prefixFinset_subset]

private lemma beta_alternating_sum (a b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.range (a + 1), (-1 : ℝ) ^ i * (a.choose i : ℝ) / ((b + i : ℕ) : ℝ) =
      ((a + b : ℕ) * ((a + b - 1).choose a : ℝ))⁻¹ := by
  have hfact : ∀ (m c : ℕ), 1 ≤ c →
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / ((c + i : ℕ) : ℝ) =
        ((m.factorial : ℝ) * ((c - 1).factorial : ℝ)) / ((m + c).factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro c hc
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, add_zero, Nat.factorial_zero, one_mul, zero_add]
      have hcfact : (c.factorial : ℝ) = (c : ℝ) * ((c - 1).factorial : ℝ) := by
        cases c with
        | zero => omega
        | succ d => simp [Nat.factorial_succ]
      have hfac0 : ((c - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcfact]
      field_simp [hfac0, hc0]
    | succ m ih =>
      intro c hc
      have hpascal : ∀ i, ((m + 1).choose (i + 1) : ℝ) =
          (m.choose (i + 1) : ℝ) + (m.choose i : ℝ) := fun i ↦ by
        have hp := Nat.choose_succ_succ m i
        exact_mod_cast hp.trans (Nat.add_comm _ _)
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      have hsplit : ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) / ((c + (i + 1) : ℕ) : ℝ) =
          (∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) / ((c + (i + 1) : ℕ) : ℝ)) -
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ i * (m.choose i : ℝ) / (((c + 1) + i : ℕ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : ((c + (i + 1) : ℕ) : ℝ) = (((c + 1) + i : ℕ) : ℝ) :=
          congrArg Nat.cast (by omega)
        rw [hpascal, pow_succ, hcast]
        ring
      rw [hsplit]
      have hfirst : (∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) / ((c + (i + 1) : ℕ) : ℝ)) +
            1 / (c : ℝ) =
          ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) / ((c + j : ℕ) : ℝ) := by
        have hlast : (-1 : ℝ) ^ (m + 1) * (m.choose (m + 1) : ℝ) / ((c + (m + 1) : ℕ) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
          simp
        have h0term : (1 : ℝ) / (c : ℝ) =
            (-1 : ℝ) ^ 0 * (m.choose 0 : ℝ) / ((c + 0 : ℕ) : ℝ) := by
          simp
        rw [Finset.sum_range_succ, hlast, add_zero, h0term]
        exact (Finset.sum_range_succ'
          (fun j ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) / ((c + j : ℕ) : ℝ)) m).symm
      calc (∑ i ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) / ((c + (i + 1) : ℕ) : ℝ) -
            ∑ i ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ i * (m.choose i : ℝ) / (((c + 1) + i : ℕ) : ℝ)) + 1 / (c : ℝ)
          = ((∑ i ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) / ((c + (i + 1) : ℕ) : ℝ)) +
              1 / (c : ℝ)) -
            ∑ i ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ i * (m.choose i : ℝ) / (((c + 1) + i : ℕ) : ℝ) := by ring
        _ = ((m.factorial : ℝ) * ((c - 1).factorial : ℝ)) / ((m + c).factorial : ℝ) -
            ((m.factorial : ℝ) * (c.factorial : ℝ)) / ((m + (c + 1)).factorial : ℝ) := by
            rw [hfirst, ih c hc, ih (c + 1) (by omega), Nat.add_sub_cancel]
        _ = (((m + 1).factorial : ℝ) * ((c - 1).factorial : ℝ)) /
            (((m + 1) + c).factorial : ℝ) := by
            have hcf : (c.factorial : ℝ) = (c : ℝ) * ((c - 1).factorial : ℝ) := by
              cases c with
              | zero => omega
              | succ d => simp [Nat.factorial_succ]
            have hmc1 : m + (c + 1) = m + c + 1 := by omega
            have hmc2 : (m + 1) + c = m + c + 1 := by omega
            have hmcf0 : ((m + c).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hmc1f0 : (((m + c + 1) : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (by omega)
            rw [hmc1, hmc2, Nat.factorial_succ (m + c), Nat.factorial_succ m, hcf]
            push_cast
            field_simp [hmcf0, hmc1f0]
            ring
  rw [hfact a b hb]
  have hab_id : ((a + b) * (a + b - 1).choose a) * (a.factorial * (b - 1).factorial) =
      (a + b).factorial := by
    have hchoose := Nat.choose_mul_factorial_mul_factorial (n := a + b - 1) (k := a) (by omega)
    have hsub : a + b - 1 - a = b - 1 := by omega
    rw [hsub] at hchoose
    calc ((a + b) * (a + b - 1).choose a) * (a.factorial * (b - 1).factorial)
        = (a + b) * ((a + b - 1).choose a * a.factorial * (b - 1).factorial) := by ring
      _ = (a + b) * (a + b - 1).factorial := by rw [hchoose]
      _ = (a + b).factorial := by
          cases h : a + b with
          | zero => omega
          | succ d => simp [Nat.factorial_succ]
  have hab_real : (((a + b : ℕ) * ((a + b - 1).choose a : ℝ)) : ℝ) *
      ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) = ((a + b).factorial : ℝ) := by
    exact_mod_cast hab_id
  have hden0 : ((a + b).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod0 : (((a + b : ℕ) * ((a + b - 1).choose a : ℝ)) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hab_real
    exact hden0 hab_real.symm
  rw [div_eq_iff hden0, ← hab_real, inv_mul_cancel_left₀ hprod0]

private lemma real_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k : ℕ, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k : ℕ, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Summable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : Summable (fun k : ℕ ↦ ∑ i ∈ s, f i k) := summable_sum hf_s
    simp_rw [Finset.sum_insert ha]
    rw [hf_a.tsum_add hsum_s, ih hf_s]

/-- **Geometric series of exact prefix-set probabilities.** For any proper subset `S : Finset α`
(`S.card < Fintype.card α`), summing the probability that the `k`-step prefix set equals `S` over
all `k : ℕ` yields `(((Fintype.card α - 1).choose S.card : ℝ))⁻¹`. -/
theorem tsum_iidUniformMeasureReal_prefixFinset_eq {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {S : Finset α}
    (hS : S.card < Fintype.card α) :
    ∑' k : ℕ, (iidUniformMeasure α).real {ω | prefixFinset ω k = S} =
      (((Fintype.card α - 1).choose S.card : ℝ))⁻¹ := by
  set n := Fintype.card α
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsummable : ∀ T ∈ S.powerset,
      Summable (fun k : ℕ ↦
        (-1 : ℝ) ^ (S.card - T.card) * ((T.card : ℝ) / (n : ℝ)) ^ k) := by
    intro T hT
    have hT_lt : T.card < n := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans_lt hS
    refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
    exact (div_lt_one hn_real_pos).mpr (Nat.cast_lt.mpr hT_lt)
  simp_rw [iidUniformMeasureReal_prefixFinset_eq]
  rw [real_tsum_finset_sum S.powerset _ hsummable]
  have hgeom : ∀ T ∈ S.powerset,
      (∑' k : ℕ, (-1 : ℝ) ^ (S.card - T.card) * ((T.card : ℝ) / (n : ℝ)) ^ k) =
        (n : ℝ) * ((-1 : ℝ) ^ (S.card - T.card) / ((n - T.card : ℕ) : ℝ)) := by
    intro T hT
    have hT_lt : T.card < n := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans_lt hS
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one hn_real_pos).mpr (Nat.cast_lt.mpr hT_lt))]
    have hsub : 1 - (T.card : ℝ) / (n : ℝ) = ((n - T.card : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hT_lt.le, sub_div, div_self hn_real_pos.ne']
    have hdiff0 : ((n - T.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub, inv_div]
    field_simp [hn_real_pos.ne', hdiff0]
  rw [Finset.sum_congr rfl hgeom, ← Finset.mul_sum,
    Finset.sum_powerset_apply_card (fun t ↦ (-1 : ℝ) ^ (S.card - t) / ((n - t : ℕ) : ℝ))]
  have hlayer : ∀ t ∈ Finset.range (S.card + 1),
      S.card.choose t • ((-1 : ℝ) ^ (S.card - t) / ((n - t : ℕ) : ℝ)) =
        (S.card.choose t : ℝ) * ((-1 : ℝ) ^ (S.card - t) / ((n - t : ℕ) : ℝ)) :=
    fun _ _ ↦ nsmul_eq_mul _ _
  rw [Finset.sum_congr rfl hlayer, ← Finset.sum_range_reflect]
  have hreflect : ∑ i ∈ Finset.range (S.card + 1),
        (S.card.choose (S.card + 1 - 1 - i) : ℝ) *
          ((-1 : ℝ) ^ (S.card - (S.card + 1 - 1 - i)) /
            ((n - (S.card + 1 - 1 - i) : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ i * (S.card.choose i : ℝ) / (((n - S.card) + i : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : S.card + 1 - 1 - i = S.card - i := by omega
    have h2 : S.card - (S.card - i) = i := by omega
    have h3 : n - (S.card - i) = (n - S.card) + i := by omega
    rw [h1, h2, h3, Nat.choose_symm hi_le]
    ring
  rw [hreflect, beta_alternating_sum S.card (n - S.card) (by omega)]
  have hab : S.card + (n - S.card) = n := Nat.add_sub_of_le hS.le
  rw [hab, mul_inv, mul_inv_cancel_left₀ hn_real_pos.ne']

end IidUniform

/-! ### Expectation formulas for upward-closed families -/

section ExpectationFormulas

private lemma ennreal_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞) :
    (∑' k : ℕ, ∑ i ∈ s, f k i) = ∑ i ∈ s, ∑' k : ℕ, f k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

private lemma tsum_iidUniformMeasure_prefixFinset_eq {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {S : Finset α}
    (hS : S.card < Fintype.card α) :
    ∑' k : ℕ, iidUniformMeasure α {ω | prefixFinset ω k = S} =
      ENNReal.ofReal ((((Fintype.card α - 1).choose S.card : ℝ))⁻¹) := by
  let μ := iidUniformMeasure α
  have hreal := tsum_iidUniformMeasureReal_prefixFinset_eq (α := α) hS
  have hterm : ∀ k : ℕ, μ {ω | prefixFinset ω k = S} =
      ENNReal.ofReal (μ.real {ω | prefixFinset ω k = S}) := fun k ↦
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hsum_real : Summable (fun k : ℕ ↦ μ.real {ω | prefixFinset ω k = S}) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hreal
    have hpos : (0 : ℝ) < (((Fintype.card α - 1).choose S.card : ℝ))⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_pred_of_lt hS)))
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ μ.real {ω | prefixFinset ω k = S} := fun _ ↦ measureReal_nonneg
  calc (∑' k : ℕ, μ {ω | prefixFinset ω k = S})
      = ∑' k : ℕ, ENNReal.ofReal (μ.real {ω | prefixFinset ω k = S}) :=
        tsum_congr hterm
    _ = ENNReal.ofReal (∑' k : ℕ, μ.real {ω | prefixFinset ω k = S}) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hsum_real).symm
    _ = ENNReal.ofReal ((((Fintype.card α - 1).choose S.card : ℝ))⁻¹) := by
        rw [hreal]

private lemma lintegral_familyHittingTime_eq_sum_filter {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {ℱ : Set (Finset α)}
    [DecidablePred (· ∈ ℱ)] (hUp : IsUpperSet ℱ) (hUniv : Finset.univ ∈ ℱ) :
    ∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S ∉ ℱ),
        ENNReal.ofReal ((((Fintype.card α - 1).choose S.card : ℝ))⁻¹) := by
  let μ := iidUniformMeasure α
  let 𝒢 : Finset (Finset α) := Finset.univ.filter fun S : Finset α ↦ S ∉ ℱ
  rw [lintegral_toENNReal_eq_tsum_measure_ge_succ μ (measurable_familyHittingTime ℱ)]
  have htail : ∀ k : ℕ, μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ familyHittingTime ℱ ω} =
      ∑ S ∈ 𝒢, μ {ω | prefixFinset ω k = S} := by
    intro k
    have hev : {ω : ℕ → α | ((k + 1 : ℕ) : WithTop ℕ) ≤ familyHittingTime ℱ ω} =
        ⋃ S ∈ 𝒢, {ω : ℕ → α | prefixFinset ω k = S} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [coe_succ_le_familyHittingTime_iff hUp ω k]
      constructor
      · intro hk
        exact ⟨prefixFinset ω k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · rintro ⟨S, hS, hEq⟩
        exact hEq ▸ (Finset.mem_filter.mp hS).2
    rw [hev, measure_biUnion_finset]
    · intro S _ T _ hST
      exact Set.disjoint_left.mpr fun ω hωS hωT ↦ hST (hωS.symm.trans hωT)
    · intro S _
      exact (measurableSet_singleton S).preimage (measurable_prefixFinset k)
  simp_rw [htail]
  rw [ennreal_tsum_finset_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_notMem : S ∉ ℱ := (Finset.mem_filter.mp hS).2
  have hS_ne_univ : S ≠ Finset.univ := fun hEq ↦ hS_notMem (hEq ▸ hUniv)
  have hS_lt : S.card < Fintype.card α := by
    have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
    exact lt_of_le_of_ne hle fun hcard ↦
      hS_ne_univ (Finset.eq_univ_of_card S hcard)
  exact tsum_iidUniformMeasure_prefixFinset_eq hS_lt

/-- **Finiteness of expected hitting time.** For any upward-closed family `ℱ : Set (Finset α)`
containing `Finset.univ` on a finite nonempty discrete measurable state space `α`, the Lebesgue
integral of `familyHittingTime ℱ` under `iidUniformMeasure α` is finite (`≠ ⊤`). -/
theorem lintegral_familyHittingTime_ne_top {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {ℱ : Set (Finset α)} (hUp : IsUpperSet ℱ)
    (hUniv : Finset.univ ∈ ℱ) :
    ∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α ≠ ⊤ := by
  classical
  rw [lintegral_familyHittingTime_eq_sum_filter hUp hUniv]
  exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- **Subset-level expectation formula for upward-closed family hitting times.** Under
`iidUniformMeasure α`, the expected hitting time of an upward-closed family `ℱ` containing
`Finset.univ` equals `∑ S ∉ ℱ, ((n - 1).choose |S|)⁻¹`. -/
theorem toReal_lintegral_familyHittingTime_eq_sum_filter {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {ℱ : Set (Finset α)}
    [DecidablePred (· ∈ ℱ)] (hUp : IsUpperSet ℱ) (hUniv : Finset.univ ∈ ℱ) :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α).toReal =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S ∉ ℱ),
        (((Fintype.card α - 1).choose S.card : ℝ))⁻¹ := by
  rw [lintegral_familyHittingTime_eq_sum_filter hUp hUniv,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  exact ENNReal.toReal_ofReal (by positivity)

/-- **Cardinality-stratified non-recovery expectation formula.** Grouping subsets outside `ℱ` by
cardinality `0 ≤ s < Fintype.card α` expresses the expected hitting time as
`∑ s < n, #{S : |S| = s, S ∉ ℱ} / (n - 1).choose s`. -/
theorem toReal_lintegral_familyHittingTime_eq_sum_nonRecovery {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {ℱ : Set (Finset α)}
    [DecidablePred (· ∈ ℱ)] (hUp : IsUpperSet ℱ) (hUniv : Finset.univ ∈ ℱ) :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α).toReal =
      ∑ s ∈ Finset.range (Fintype.card α),
        ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ).card : ℝ) /
          ((Fintype.card α - 1).choose s : ℝ) := by
  rw [toReal_lintegral_familyHittingTime_eq_sum_filter hUp hUniv]
  have hmaps : ∀ S ∈ Finset.univ.filter (fun S : Finset α ↦ S ∉ ℱ),
      S.card ∈ Finset.range (Fintype.card α) := by
    intro S hS
    rw [Finset.mem_range]
    have hnot : S ∉ ℱ := (Finset.mem_filter.mp hS).2
    exact lt_of_le_of_ne (Finset.card_le_univ S) fun hcard ↦
      hnot ((Finset.eq_univ_of_card S hcard) ▸ hUniv)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfib : (Finset.univ.filter (fun S : Finset α ↦ S ∉ ℱ)).filter (fun S ↦ S.card = s) =
      Finset.univ.filter (fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ) := by
    ext S
    simp [and_comm]
  have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ),
      (((Fintype.card α - 1).choose S.card : ℝ))⁻¹ =
        (((Fintype.card α - 1).choose s : ℝ))⁻¹ := by
    intro S hS
    rw [(Finset.mem_filter.mp hS).2.1]
  rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Positive-cardinality non-recovery expectation formula.** When `∅ ∉ ℱ`, separating the `s = 0`
term `1` yields `1 + ∑ s ∈ Ico 1 n, #{S : |S| = s, S ∉ ℱ} / (n - 1).choose s`. -/
theorem toReal_lintegral_familyHittingTime_eq_one_add_sum_nonRecovery {α : Type*} [Fintype α]
    [Nonempty α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ℱ : Set (Finset α)} [DecidablePred (· ∈ ℱ)] (hUp : IsUpperSet ℱ) (hUniv : Finset.univ ∈ ℱ)
    (hEmpty : ∅ ∉ ℱ) :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α).toReal =
      1 + ∑ s ∈ Finset.Ico 1 (Fintype.card α),
        ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ).card : ℝ) /
          ((Fintype.card α - 1).choose s : ℝ) := by
  rw [toReal_lintegral_familyHittingTime_eq_sum_nonRecovery hUp hUniv]
  have hn_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hrange : Finset.range (Fintype.card α) = insert 0 (Finset.Ico 1 (Fintype.card α)) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  congr 1
  have hzero_set : (Finset.univ.filter fun S : Finset α ↦ S.card = 0 ∧ S ∉ ℱ) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hEmpty⟩⟩
  rw [hzero_set]
  simp

private lemma sum_choose_div_choose_pred (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) := by
  have hterm : ∀ s ∈ Finset.range n,
      (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) * (((n - s : ℕ) : ℝ))⁻¹ := by
    intro s hs
    have hs_lt : s < n := Finset.mem_range.mp hs
    have hid_nat : (n - s) * n.choose s = n * (n - 1).choose s := by
      cases n with
      | zero => omega
      | succ m =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.choose_mul_succ_eq m s).symm
    have hid : ((n - s : ℕ) : ℝ) * (n.choose s : ℝ) = (n : ℝ) * ((n - 1).choose s : ℝ) := by
      exact_mod_cast hid_nat
    have hch0 : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Nat.choose_pos (by omega)).ne')
    have hns0 : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_iff hch0]
    exact (inv_mul_cancel_left₀ hns0 (n.choose s : ℝ)).symm.trans
      (by rw [hid]; ring)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ n - s) ?_ ?_ ?_ ?_
  · intro s hs
    have hs_lt : s < n := Finset.mem_range.mp hs
    rw [Finset.mem_Icc]
    omega
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 : s₁ < n := Finset.mem_range.mp hs₁
    have h2 : s₂ < n := Finset.mem_range.mp hs₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro s _
    simp

/-- **Coupon-collector harmonic subtraction formula.** When `∅ ∉ ℱ`, complementing non-recovery
counts against `n.choose s` expresses the expected hitting time as the coupon-collector baseline
`n * harmonic n` minus the positive-size recovery sum
`∑ s ∈ Ico 1 n, #{S : |S| = s, S ∈ ℱ} / (n - 1).choose s`. -/
theorem toReal_lintegral_familyHittingTime_eq_harmonic_sub_sum_recovery {α : Type*} [Fintype α]
    [Nonempty α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ℱ : Set (Finset α)} [DecidablePred (· ∈ ℱ)] (hUp : IsUpperSet ℱ) (hUniv : Finset.univ ∈ ℱ)
    (hEmpty : ∅ ∉ ℱ) :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime ℱ ω) ∂iidUniformMeasure α).toReal =
      (Fintype.card α : ℝ) * (harmonic (Fintype.card α) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Fintype.card α),
          ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∈ ℱ).card : ℝ) /
            ((Fintype.card α - 1).choose s : ℝ) := by
  set n := Fintype.card α
  have hn : 1 ≤ n := Fintype.card_pos
  rw [toReal_lintegral_familyHittingTime_eq_sum_nonRecovery hUp hUniv,
    ← sum_choose_div_choose_pred n hn]
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hzero_nonrec : (Finset.univ.filter fun S : Finset α ↦ S.card = 0 ∧ S ∉ ℱ) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hEmpty⟩⟩
  have h0_eq : ((Finset.univ.filter fun S : Finset α ↦ S.card = 0 ∧ S ∉ ℱ).card : ℝ) /
        ((n - 1).choose 0 : ℝ) = (n.choose 0 : ℝ) / ((n - 1).choose 0 : ℝ) := by
    rw [hzero_nonrec]
    simp
  rw [h0_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpart : (Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ).card +
      (Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∈ ℱ).card = n.choose s := by
    have hcard_all : (Finset.univ.filter fun S : Finset α ↦ S.card = s).card = n.choose s := by
      have heq : (Finset.univ.filter fun S : Finset α ↦ S.card = s) =
          (Finset.univ : Finset α).powersetCard s := by
        ext S
        simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ]
    have hfilter_add := Finset.card_filter_add_card_filter_not (fun S : Finset α ↦ S ∈ ℱ)
      (s := Finset.univ.filter fun S : Finset α ↦ S.card = s)
    simpa only [Finset.filter_filter, add_comm, hcard_all] using hfilter_add
  have hsub : (n.choose s : ℝ) -
      ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∈ ℱ).card : ℝ) =
        ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ).card : ℝ) := by
    have hpart_real : ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∉ ℱ).card : ℝ) +
        ((Finset.univ.filter fun S : Finset α ↦ S.card = s ∧ S ∈ ℱ).card : ℝ) =
          (n.choose s : ℝ) := by exact_mod_cast hpart
    linarith
  rw [← sub_div, hsub]

end ExpectationFormulas

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Singleton-target witness on `Fin 2`.** For the upward-closed family
`ℱ = {S : Finset (Fin 2) | 0 ∈ S}` (which satisfies `Finset.univ ∈ ℱ` and `∅ ∉ ℱ`), the expected
hitting time under `iidUniformMeasure (Fin 2)` equals `2`. -/
theorem toReal_lintegral_familyHittingTime_fin_two_mem_zero :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime {S : Finset (Fin 2) | (0 : Fin 2) ∈ S} ω)
        ∂iidUniformMeasure (Fin 2)).toReal = 2 := by
  have hUp : IsUpperSet {S : Finset (Fin 2) | (0 : Fin 2) ∈ S} :=
    fun _ _ hST h0 ↦ hST h0
  have hUniv : (Finset.univ : Finset (Fin 2)) ∈ {S : Finset (Fin 2) | (0 : Fin 2) ∈ S} := by simp
  have hEmpty : (∅ : Finset (Fin 2)) ∉ {S : Finset (Fin 2) | (0 : Fin 2) ∈ S} := by simp
  rw [toReal_lintegral_familyHittingTime_eq_one_add_sum_nonRecovery hUp hUniv hEmpty]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  have hfil : (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = 1 ∧ S ∉ {S : Finset (Fin 2) | (0 : Fin 2) ∈ S}).card = 1 := by
    change (Finset.univ.filter fun S : Finset (Fin 2) ↦ S.card = 1 ∧ (0 : Fin 2) ∉ S).card = 1
    decide
  rw [hfil]
  norm_num

/-- **Full-cover witness on `Fin 2`.** For the all-covering family `ℱ = {Finset.univ}` on `Fin 2`
(`IsUpperSet`, `Finset.univ ∈ ℱ`, `∅ ∉ ℱ`), the expected hitting time under
`iidUniformMeasure (Fin 2)` equals `3 = 2 * H_2`. -/
theorem toReal_lintegral_familyHittingTime_fin_two_singleton_univ :
    (∫⁻ ω, ENat.toENNReal (familyHittingTime ({Finset.univ} : Set (Finset (Fin 2))) ω)
        ∂iidUniformMeasure (Fin 2)).toReal = 3 := by
  have hUp : IsUpperSet ({Finset.univ} : Set (Finset (Fin 2))) := by
    intro S T hST hS
    rw [Set.mem_singleton_iff] at hS ⊢
    exact Finset.eq_univ_of_forall fun x ↦ hST (hS ▸ Finset.mem_univ x)
  have hUniv : (Finset.univ : Finset (Fin 2)) ∈ ({Finset.univ} : Set (Finset (Fin 2))) :=
    Set.mem_singleton _
  have hEmpty : (∅ : Finset (Fin 2)) ∉ ({Finset.univ} : Set (Finset (Fin 2))) := by
    simp only [Set.mem_singleton_iff]
    decide
  rw [toReal_lintegral_familyHittingTime_eq_harmonic_sub_sum_recovery hUp hUniv hEmpty]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  have hfil : (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = 1 ∧ S ∈ ({Finset.univ} : Set (Finset (Fin 2)))).card = 0 := by
    change (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = 1 ∧ S = (Finset.univ : Finset (Fin 2))).card = 0
    decide
  have hH2_rat : harmonic 2 = 3 / 2 := by
    calc harmonic 2 = harmonic (1 + 1) := rfl
      _ = harmonic (0 + 1) + ((1 + 1 : ℕ) : ℚ)⁻¹ := harmonic_succ 1
      _ = harmonic 0 + ((0 + 1 : ℕ) : ℚ)⁻¹ + ((1 + 1 : ℕ) : ℚ)⁻¹ := by rw [harmonic_succ 0]
      _ = 3 / 2 := by rw [harmonic_zero]; norm_num
  have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [hH2_rat]
    norm_num
  rw [hfil, hH2]
  norm_num

/-- **Sharpness of `∅ ∉ ℱ`.** When `∅ ∈ ℱ` (for instance `ℱ = Set.univ`), the hitting time
vanishes identically and has expected value `0` rather than `1 + … ≥ 1`. -/
@[simp, grind =]
theorem lintegral_familyHittingTime_univ_eq_zero {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] :
    ∫⁻ ω, ENat.toENNReal (familyHittingTime (Set.univ : Set (Finset α)) ω)
        ∂iidUniformMeasure α = 0 := by
  have hzero : ∀ ω : ℕ → α,
      ENat.toENNReal (familyHittingTime (Set.univ : Set (Finset α)) ω) = 0 := fun ω ↦ by
    rw [familyHittingTime_eq_zero_of_empty_mem (Set.mem_univ _) ω]
    exact ENat.toENNReal_zero
  simp [hzero]

end Witnesses

end MeasureTheory
