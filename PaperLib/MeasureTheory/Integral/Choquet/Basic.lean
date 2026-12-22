module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.MeasureTheory.Capacity.SetCapacity

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Asymmetric Choquet Integral with Respect to Set Capacities

This module develops the asymmetric Choquet integral (`MeasureTheory.choquetIntegral`) of
real-valued functions `h : Ω → ℝ` with respect to real-valued set capacities `ν : Set Ω → ℝ` on
measurable spaces `[MeasurableSpace Ω]`, together with its upper and lower tail profiles,
Choquet integrability predicates, and general unbounded integration theory.

Beyond profile regularity, equivalence with `choquetUpperProfile`/`choquetLowerProfile` integrals
for monotone capacities, and elementary calculus (constants, indicators, sign-definite reductions,
lower Markov inequality, unbounded monotonicity, bounded integrability, and general nonnegative
scalar homogeneity), we establish:
1. almost-everywhere agreement of strict and non-strict tail profiles via a general antitone
   sandwich countability lemma on `ℝ`, yielding conjugate-capacity negation duality
   `choquetIntegral ν (-h) = -choquetIntegral (SetCapacity.conjugate ν) h`;
2. constant translation `choquetIntegral ν (fun ω ↦ h ω + c) = choquetIntegral ν h + c * ν Set.univ`
   and positive-negative part decomposition into `max (h ω) 0` and `min (h ω) 0`;
3. invariance of profiles, integrability, and Choquet integrals under modifications on hereditarily
   null sets for null-additive capacities;
4. invariance under `SetCapacity.outerExtension`, exact equivalence with Bochner integration for
   finite measures `μ.real` via the layer-cake formula, and a concrete counterexample on `Bool`
   showing that integrating `E.indicator h` against `ν` need not agree with integrating the
   restriction of `h` to `E` against `SetCapacity.restrict ν E`.

## Main declarations

- `MeasureTheory.choquetUpperProfile`, `MeasureTheory.choquetLowerProfile`,
  `MeasureTheory.IsChoquetIntegrable`, `MeasureTheory.IsChoquetIntegrableOn`,
  `MeasureTheory.choquetIntegral_eq_add_profiles`: tail profiles, Choquet integrability, and
  equivalence with `MeasureTheory.choquetIntegral` for monotone capacities.
- `MeasureTheory.antitone_choquetUpperProfile`, `MeasureTheory.measurable_choquetUpperProfile`,
  `MeasureTheory.SetCapacity.IsCapacity.choquetIntegral_zero`,
  `MeasureTheory.SetCapacity.IsMonotone.choquetIntegral_const`,
  `MeasureTheory.SetCapacity.IsMonotone.choquetIntegral_nonneg`,
  `MeasureTheory.choquetIntegral_indicator_const_of_nonneg`,
  `MeasureTheory.choquetIntegral_indicator_const_of_nonpos`,
  `MeasureTheory.mul_le_choquetIntegral_of_nonneg`,
  `MeasureTheory.IsChoquetIntegrable.choquetIntegral_mono`,
  `MeasureTheory.isChoquetIntegrable_of_bdd`,
  `MeasureTheory.SetCapacity.IsCapacity.choquetIntegral_smul_of_nonneg`:
  profile regularity and elementary properties.
- `MeasureTheory.ae_eq_volume_of_antitone_sandwich`,
  `MeasureTheory.choquetUpperProfile_ae_eq_level_le`,
  `MeasureTheory.isChoquetIntegrable_neg_iff`, `MeasureTheory.choquetIntegral_neg`,
  `MeasureTheory.IsChoquetIntegrable.add_const`,
  `MeasureTheory.IsChoquetIntegrable.choquetIntegral_add_const`,
  `MeasureTheory.choquetIntegral_eq_add_max_zero_min_zero`,
  `MeasureTheory.choquetIntegral_congr_of_isNull`: conjugate duality, constant translation,
  positive-negative decomposition, and null-set invariance.
- `MeasureTheory.choquetIntegral_outerExtension_eq`,
  `MeasureTheory.isChoquetIntegrable_measureReal_iff`,
  `MeasureTheory.choquetIntegral_measureReal_eq_integral`,
  `MeasureTheory.SetCapacity.restrict`,
  `MeasureTheory.choquetIntegral_indicator_ne_restrict_unanimityBoolCapacity`: outer extension
  invariance, finite-measure equivalence, and restricted-capacity vs indicator counterexample.

## References

* Youcef Askoura, *The Dunford-Choquet integral*, arXiv:2606.15170 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

/-! ### Profiles and Integrability -/

section Defs
variable {Ω : Type*}

/-- Upper tail profile `t ↦ ν {ω | t < h ω}` of a real-valued function `h` with respect to a set
function `ν`. -/
@[expose] def choquetUpperProfile (ν : Set Ω → ℝ) (h : Ω → ℝ) (t : ℝ) : ℝ := ν {ω | t < h ω}

theorem choquetUpperProfile_def (ν : Set Ω → ℝ) (h : Ω → ℝ) :
    choquetUpperProfile ν h = fun t ↦ ν {ω | t < h ω} := rfl

@[simp, grind =] theorem choquetUpperProfile_apply (ν : Set Ω → ℝ) (h : Ω → ℝ) (t : ℝ) :
    choquetUpperProfile ν h t = ν {ω | t < h ω} := rfl

/-- Lower tail profile `t ↦ ν {ω | t < h ω} - ν Set.univ` of a real-valued function `h` with
respect to a set function `ν`. -/
@[expose] def choquetLowerProfile (ν : Set Ω → ℝ) (h : Ω → ℝ) (t : ℝ) : ℝ :=
  ν {ω | t < h ω} - ν Set.univ

theorem choquetLowerProfile_def (ν : Set Ω → ℝ) (h : Ω → ℝ) :
    choquetLowerProfile ν h = fun t ↦ ν {ω | t < h ω} - ν Set.univ := rfl

@[simp, grind =] theorem choquetLowerProfile_apply (ν : Set Ω → ℝ) (h : Ω → ℝ) (t : ℝ) :
    choquetLowerProfile ν h t = ν {ω | t < h ω} - ν Set.univ := rfl
end Defs

section IntegrabilityDefs
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h : Ω → ℝ} {E : Set Ω}

/-- A function `h : Ω → ℝ` is *Choquet integrable* with respect to `ν` if `h` is measurable, its
upper tail profile is Lebesgue integrable on `(0, ∞)`, and its lower tail profile is Lebesgue
integrable on `(-∞, 0)`. -/
@[expose] def IsChoquetIntegrable (ν : Set Ω → ℝ) (h : Ω → ℝ) : Prop :=
  Measurable h ∧ IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume ∧
    IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume

theorem isChoquetIntegrable_def (ν : Set Ω → ℝ) (h : Ω → ℝ) :
    IsChoquetIntegrable ν h ↔ Measurable h ∧
      IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume ∧
      IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume := Iff.rfl

@[simp, grind =] theorem isChoquetIntegrable_iff :
    IsChoquetIntegrable ν h ↔ Measurable h ∧
      IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume ∧
      IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume := Iff.rfl

/-- Measurability of a Choquet integrable function. -/
theorem IsChoquetIntegrable.measurable (hh : IsChoquetIntegrable ν h) : Measurable h := hh.1

/-- Lebesgue integrability on `(0, ∞)` of the upper profile of a Choquet integrable function. -/
theorem IsChoquetIntegrable.integrableOn_upper (hh : IsChoquetIntegrable ν h) :
    IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume := hh.2.1

/-- Lebesgue integrability on `(-∞, 0)` of the lower profile of a Choquet integrable function. -/
theorem IsChoquetIntegrable.integrableOn_lower (hh : IsChoquetIntegrable ν h) :
    IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume := hh.2.2

/-- A function `h : Ω → ℝ` is *Choquet integrable on `E`* with respect to `ν` if its indicator
`E.indicator h` is Choquet integrable on `Ω`. -/
@[expose] def IsChoquetIntegrableOn (ν : Set Ω → ℝ) (h : Ω → ℝ) (E : Set Ω) : Prop :=
  IsChoquetIntegrable ν (E.indicator h)

theorem isChoquetIntegrableOn_def (ν : Set Ω → ℝ) (h : Ω → ℝ) (E : Set Ω) :
    IsChoquetIntegrableOn ν h E ↔ IsChoquetIntegrable ν (E.indicator h) := Iff.rfl

@[simp, grind =] theorem isChoquetIntegrableOn_iff :
    IsChoquetIntegrableOn ν h E ↔ IsChoquetIntegrable ν (E.indicator h) := Iff.rfl

/-- Choquet integrability on `Set.univ` coincides with global Choquet integrability. -/
theorem isChoquetIntegrableOn_univ_iff :
    IsChoquetIntegrableOn ν h Set.univ ↔ IsChoquetIntegrable ν h := by simp
end IntegrabilityDefs

/-! ### Change-of-Variables and Profile Helpers -/

section RealHelpers

private lemma indicator_Ioi_comp_neg (f : ℝ → ℝ) :
    (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-t)) =
      (Set.Iio (0 : ℝ)).indicator (fun t ↦ f (-t)) := by
  ext t; by_cases ht : t < 0 <;> simp [ht]

private lemma setIntegral_Iio_comp_neg (f : ℝ → ℝ) :
    (∫ t in Set.Iio (0 : ℝ), f (-t)) = ∫ t in Set.Ioi (0 : ℝ), f t := by
  rw [← integral_indicator measurableSet_Iio, ← indicator_Ioi_comp_neg,
    integral_neg_eq_self _ volume, integral_indicator measurableSet_Ioi]

private lemma setIntegral_Ioi_comp_neg (f : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), f (-t)) = ∫ t in Set.Iio (0 : ℝ), f t := by
  simpa only [neg_neg] using (setIntegral_Iio_comp_neg fun t ↦ f (-t)).symm

private lemma integrableOn_Iio_comp_neg_iff (f : ℝ → ℝ) :
    IntegrableOn (fun t ↦ f (-t)) (Set.Iio (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Iio, ← indicator_Ioi_comp_neg,
    ← integrable_indicator_iff measurableSet_Ioi]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.comp_neg, fun h ↦ h.comp_neg⟩

private lemma integrableOn_Ioi_comp_neg_iff (f : ℝ → ℝ) :
    IntegrableOn (fun t ↦ f (-t)) (Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Iio (0 : ℝ)) volume := by
  simpa only [neg_neg] using (integrableOn_Iio_comp_neg_iff fun t ↦ f (-t)).symm

private lemma indicator_Ioi_sub_right (f : ℝ → ℝ) (c : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ f (t - c)) =
      fun t ↦ (Set.Ioi (-c)).indicator f (t - c) := by
  ext t; by_cases ht : 0 < t <;> simp [ht, neg_lt_sub_iff_lt_add]

private lemma indicator_Iio_sub_right (f : ℝ → ℝ) (c : ℝ) :
    (Set.Iio (0 : ℝ)).indicator (fun t ↦ f (t - c)) =
      fun t ↦ (Set.Iio (-c)).indicator f (t - c) := by
  ext t; by_cases ht : t < 0
  · have ht' : t - c ∈ Set.Iio (-c) := by simp only [mem_Iio]; linarith
    rw [indicator_of_mem ht, indicator_of_mem ht']
  · have ht' : t - c ∉ Set.Iio (-c) := by simp only [mem_Iio]; linarith
    rw [indicator_of_notMem ht, indicator_of_notMem ht']

private lemma integrableOn_Ioi_sub_right_iff (f : ℝ → ℝ) (c : ℝ) :
    IntegrableOn (fun t ↦ f (t - c)) (Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Ioi (-c)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, indicator_Ioi_sub_right,
    ← integrable_indicator_iff measurableSet_Ioi]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.comp_add_right c,
    fun h ↦ h.comp_sub_right c⟩

private lemma integrableOn_Iio_sub_right_iff (f : ℝ → ℝ) (c : ℝ) :
    IntegrableOn (fun t ↦ f (t - c)) (Set.Iio (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Iio (-c)) volume := by
  rw [← integrable_indicator_iff measurableSet_Iio, indicator_Iio_sub_right,
    ← integrable_indicator_iff measurableSet_Iio]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.comp_add_right c,
    fun h ↦ h.comp_sub_right c⟩

private lemma setIntegral_Ioi_sub_right (f : ℝ → ℝ) (c : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), f (t - c)) = ∫ s in Set.Ioi (-c), f s := by
  rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_sub_right,
    integral_sub_right_eq_self _ c, integral_indicator measurableSet_Ioi]

private lemma setIntegral_Iio_sub_right (f : ℝ → ℝ) (c : ℝ) :
    (∫ t in Set.Iio (0 : ℝ), f (t - c)) = ∫ s in Set.Iio (-c), f s := by
  rw [← integral_indicator measurableSet_Iio, indicator_Iio_sub_right,
    integral_sub_right_eq_self _ c, integral_indicator measurableSet_Iio]
end RealHelpers

section ProfileHelpers
variable {Ω : Type*} {ν : Set Ω → ℝ} {h : Ω → ℝ} {E : Set Ω}
private lemma choquetLowerProfile_eq_zero_of_nonneg (hh : ∀ ω, 0 ≤ h ω) {t : ℝ} (ht : t < 0) :
    choquetLowerProfile ν h t = 0 := by
  have huniv : {ω | t < h ω} = Set.univ := eq_univ_of_forall fun ω ↦ ht.trans_le (hh ω)
  simp [huniv]

private lemma choquetUpperProfile_eq_zero_of_nonpos (h0 : ν ∅ = 0) (hh : ∀ ω, h ω ≤ 0) {t : ℝ}
    (ht : 0 < t) : choquetUpperProfile ν h t = 0 := by
  have hempty : {ω | t < h ω} = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ (ht.trans hω).not_ge (hh ω)
  simp [hempty, h0]

private lemma choquetUpperProfile_indicator_const_of_nonneg (h0 : ν ∅ = 0) {c t : ℝ} (ht : 0 < t) :
    choquetUpperProfile ν (E.indicator fun _ ↦ c) t = (Set.Ioo 0 c).indicator (fun _ ↦ ν E) t := by
  by_cases htc : t < c
  · have hmem : t ∈ Set.Ioo 0 c := ⟨ht, htc⟩
    rw [indicator_of_mem hmem, choquetUpperProfile_apply]
    congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht.not_gt, htc]
  · have hnot : t ∉ Set.Ioo 0 c := fun h ↦ htc h.2
    have hempty : {ω | t < E.indicator (fun _ ↦ c) ω} = ∅ := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht.not_gt, htc]
    rw [indicator_of_notMem hnot, choquetUpperProfile_apply, hempty, h0]

private lemma choquetLowerProfile_indicator_const_of_nonpos {c t : ℝ} (ht : t < 0) :
    choquetLowerProfile ν (E.indicator fun _ ↦ c) t =
      (Set.Ico c 0).indicator (fun _ ↦ -SetCapacity.conjugate ν E) t := by
  by_cases hct : c ≤ t
  · have hmem : t ∈ Set.Ico c 0 := ⟨hct, ht⟩
    have hcompl : {ω | t < E.indicator (fun _ ↦ c) ω} = Eᶜ := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht, not_lt.mpr hct]
    rw [indicator_of_mem hmem, choquetLowerProfile_apply, SetCapacity.conjugate_apply, hcompl]; ring
  · have hnot : t ∉ Set.Ico c 0 := fun h ↦ hct h.1
    have huniv : {ω | t < E.indicator (fun _ ↦ c) ω} = Set.univ := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht, lt_of_not_ge hct]
    simp [indicator_of_notMem hnot, huniv]

private lemma choquetUpperProfile_smul_of_pos {c : ℝ} (hc : 0 < c) (ν : Set Ω → ℝ) (h : Ω → ℝ) :
    choquetUpperProfile ν (c • h) = fun t ↦ choquetUpperProfile ν h (c⁻¹ * t) := by
  ext t; simp only [choquetUpperProfile_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, inv_mul_lt_iff₀ hc]

private lemma choquetLowerProfile_smul_of_pos {c : ℝ} (hc : 0 < c) (ν : Set Ω → ℝ) (h : Ω → ℝ) :
    choquetLowerProfile ν (c • h) = fun t ↦ choquetLowerProfile ν h (c⁻¹ * t) := by
  ext t; simp only [choquetLowerProfile_apply, Pi.smul_apply, smul_eq_mul]
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, inv_mul_lt_iff₀ hc]

private lemma min_zero_eq_neg_max_neg (h : Ω → ℝ) :
    (fun ω ↦ min (h ω) 0) = -fun ω ↦ max (-h ω) 0 := by
  ext ω; simp only [Pi.neg_apply, ← min_neg_neg, neg_neg, neg_zero]

private lemma eq_max_zero_sub_max_neg_zero (h : Ω → ℝ) :
    h = fun ω ↦ max (h ω) 0 - max (-h ω) 0 := by
  ext ω; rcases le_total 0 (h ω) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]

private lemma diff_indicator_union_subset {Z : Set Ω} :
    {ω | (E ∪ Z).indicator h ω ≠ E.indicator h ω} ⊆ Z := fun ω hω ↦ by
  by_contra hnot; apply hω
  by_cases hωE : ω ∈ E
  · rw [indicator_of_mem (Or.inl hωE), indicator_of_mem hωE]
  · rw [indicator_of_notMem (by simp [hωE, hnot]), indicator_of_notMem hωE]

end ProfileHelpers

/-! ### Antitone Sandwich and Equivalence of Strict and Non-Strict Tail Profiles -/

section AntitoneSandwich

/-- If `φ, ψ : ℝ → ℝ` satisfy the antitone sandwich inequalities `ψ t ≤ φ s` and `φ t ≤ ψ s`
whenever `s < t`, then `{t | φ t ≠ ψ t}` is countable. -/
theorem countable_ne_of_antitone_sandwich {φ ψ : ℝ → ℝ}
    (h₁ : ∀ ⦃s t : ℝ⦄, s < t → ψ t ≤ φ s) (h₂ : ∀ ⦃s t : ℝ⦄, s < t → φ t ≤ ψ s) :
    {t : ℝ | φ t ≠ ψ t}.Countable := by
  refine ((countable_image_gt_image_Ioi ψ).union (countable_image_gt_image_Ioi φ)).mono
    fun t ht ↦ ?_
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact Or.inl ⟨φ t, hlt, fun y hty ↦ h₁ hty⟩
  · exact Or.inr ⟨ψ t, hgt, fun y hty ↦ h₂ hty⟩

/-- If `φ, ψ : ℝ → ℝ` satisfy the antitone sandwich inequalities `ψ t ≤ φ s` and `φ t ≤ ψ s`
whenever `s < t`, then `φ =ᵐ[volume] ψ`. -/
theorem ae_eq_volume_of_antitone_sandwich {φ ψ : ℝ → ℝ}
    (h₁ : ∀ ⦃s t : ℝ⦄, s < t → ψ t ≤ φ s) (h₂ : ∀ ⦃s t : ℝ⦄, s < t → φ t ≤ ψ s) :
    φ =ᵐ[volume] ψ :=
  ae_iff.mpr ((countable_ne_of_antitone_sandwich h₁ h₂).measure_zero volume)

end AntitoneSandwich

section ProfileEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h : Ω → ℝ}

/-- For a monotone capacity `ν` and measurable `h`, the strict upper profile `t ↦ ν {ω | t < h ω}`
agrees `volume`-almost everywhere with `t ↦ ν {ω | t ≤ h ω}`. -/
theorem choquetUpperProfile_ae_eq_level_le (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetUpperProfile ν h =ᵐ[volume] fun t ↦ ν {ω | t ≤ h ω} :=
  ae_eq_volume_of_antitone_sandwich
    (fun _ _ hst ↦ hν.mono (measurableSet_le measurable_const hh)
      (measurableSet_lt measurable_const hh) fun _ hω ↦ hst.trans_le hω)
    (fun _ _ hst ↦ hν.mono (measurableSet_lt measurable_const hh)
      (measurableSet_le measurable_const hh) fun _ hω ↦ (hst.trans hω).le)

/-- For a monotone capacity `ν` and measurable `h`, the strict lower profile agrees `volume`-almost
everywhere with `t ↦ ν {ω | t ≤ h ω} - ν Set.univ`. -/
theorem choquetLowerProfile_ae_eq_level_le (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetLowerProfile ν h =ᵐ[volume] fun t ↦ ν {ω | t ≤ h ω} - ν Set.univ := by
  filter_upwards [choquetUpperProfile_ae_eq_level_le hν hh] with t ht
  rw [choquetLowerProfile_apply, ← choquetUpperProfile_apply ν h t, ht]

/-- For a monotone capacity `ν` and measurable `h`, `choquetIntegral ν h` coincides with the sum of
Lebesgue integrals of `choquetUpperProfile ν h` over `(0, ∞)` and `choquetLowerProfile ν h` over
`(-∞, 0)`. -/
theorem choquetIntegral_eq_add_profiles (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetIntegral ν h =
      (∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t) +
        ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t := by
  rw [choquetIntegral_def]
  have hup : (∫ t in Set.Ioi (0 : ℝ), ν {x | t ≤ h x}) =
      ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t :=
    setIntegral_congr_ae measurableSet_Ioi
      ((choquetUpperProfile_ae_eq_level_le hν hh).mono fun _ ht _ ↦ ht.symm)
  have hlow : (∫ t in Set.Iic (0 : ℝ), (ν {x | t ≤ h x} - ν Set.univ)) =
      ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    exact setIntegral_congr_ae measurableSet_Iio
      ((choquetLowerProfile_ae_eq_level_le hν hh).mono fun _ ht _ ↦ ht.symm)
  rw [hup, hlow]

end ProfileEquivalence

/-! ### Profile Regularity and Elementary Properties -/

section Elementary

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h h₁ h₂ g : Ω → ℝ} {E A : Set Ω}

/-- For a monotone capacity `ν` and measurable `h`, `choquetUpperProfile ν h` is antitone. -/
theorem antitone_choquetUpperProfile (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    Antitone (choquetUpperProfile ν h) := fun _ _ hst ↦
  hν.mono (measurableSet_lt measurable_const hh) (measurableSet_lt measurable_const hh)
    fun _ hω ↦ hst.trans_lt hω

/-- For a monotone capacity `ν` and measurable `h`, `choquetLowerProfile ν h` is antitone. -/
theorem antitone_choquetLowerProfile (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    Antitone (choquetLowerProfile ν h) := fun _ _ hst ↦
  sub_le_sub_right (antitone_choquetUpperProfile hν hh hst) _

/-- For a monotone capacity `ν` and measurable `h`, `choquetUpperProfile ν h` is Borel
measurable. -/
theorem measurable_choquetUpperProfile (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    Measurable (choquetUpperProfile ν h) := (antitone_choquetUpperProfile hν hh).measurable

/-- For a monotone capacity `ν` and measurable `h`, `choquetLowerProfile ν h` is Borel
measurable. -/
theorem measurable_choquetLowerProfile (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    Measurable (choquetLowerProfile ν h) := (antitone_choquetLowerProfile hν hh).measurable

/-- Nonnegativity of `choquetUpperProfile ν h` for a monotone capacity `ν` and measurable `h`. -/
theorem choquetUpperProfile_nonneg (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) (t : ℝ) :
    0 ≤ choquetUpperProfile ν h t := hν.nonneg (measurableSet_lt measurable_const hh)

/-- Upper bound `choquetUpperProfile ν h t ≤ ν Set.univ` for a monotone capacity `ν` and measurable
`h`. -/
theorem choquetUpperProfile_le_univ (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) (t : ℝ) :
    choquetUpperProfile ν h t ≤ ν Set.univ :=
  hν.mono (measurableSet_lt measurable_const hh) MeasurableSet.univ (subset_univ _)

/-- Nonpositivity of `choquetLowerProfile ν h` for a monotone capacity `ν` and measurable `h`. -/
theorem choquetLowerProfile_nonpos (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) (t : ℝ) :
    choquetLowerProfile ν h t ≤ 0 := sub_nonpos.mpr (choquetUpperProfile_le_univ hν hh t)

/-- Lower bound `-ν Set.univ ≤ choquetLowerProfile ν h t` for a monotone capacity `ν` and measurable
`h`. -/
theorem neg_univ_le_choquetLowerProfile (hν : SetCapacity.IsMonotone ν) (hh : Measurable h)
    (t : ℝ) : -ν Set.univ ≤ choquetLowerProfile ν h t := by
  have h0 := choquetUpperProfile_nonneg hν hh t
  simp only [choquetUpperProfile_apply, choquetLowerProfile_apply] at h0 ⊢; linarith

/-- For a nonnegative measurable function `h` and monotone capacity `ν`, the Choquet integral
reduces to the upper tail integral `∫ t in Ioi 0, choquetUpperProfile ν h t`. -/
theorem choquetIntegral_of_nonneg (hν : SetCapacity.IsMonotone ν) (hh_meas : Measurable h)
    (hh : ∀ ω, 0 ≤ h ω) :
    choquetIntegral ν h = ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t := by
  rw [choquetIntegral_eq_add_profiles hν hh_meas, setIntegral_congr_fun measurableSet_Iio
    fun t ht ↦ choquetLowerProfile_eq_zero_of_nonneg hh ht]; simp

/-- Choquet integral of `fun ω ↦ max (h ω) 0` equals the upper tail integral of `h`. -/
theorem choquetIntegral_max_zero (hν : SetCapacity.IsMonotone ν) (hh_meas : Measurable h) :
    choquetIntegral ν (fun ω ↦ max (h ω) 0) =
      ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t := by
  rw [choquetIntegral_of_nonneg hν (hh_meas.max measurable_const) fun ω ↦ le_max_right (h ω) 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [choquetUpperProfile_apply]; congr 1; ext ω; simp [lt_max_iff, ht.not_gt]

/-- Characterization of Choquet integrability for a nonnegative function `h`. -/
theorem isChoquetIntegrable_iff_of_nonneg (hh : ∀ ω, 0 ≤ h ω) :
    IsChoquetIntegrable ν h ↔
      Measurable h ∧ IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume := by
  have hlow : IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume :=
    integrableOn_zero.congr_fun
      (fun _ ht ↦ (choquetLowerProfile_eq_zero_of_nonneg hh ht).symm) measurableSet_Iio
  rw [isChoquetIntegrable_iff]; exact and_congr_right fun _ ↦ and_iff_left hlow

/-- Nonnegativity of the Choquet integral of a nonnegative measurable function with respect to a
monotone capacity. -/
theorem SetCapacity.IsMonotone.choquetIntegral_nonneg (hν : SetCapacity.IsMonotone ν)
    (hh_meas : Measurable h) (hh : ∀ ω, 0 ≤ h ω) : 0 ≤ choquetIntegral ν h :=
  MeasureTheory.choquetIntegral_nonneg hν.isMonotoneCapacity hh_meas hh

/-- For a nonpositive measurable function `h` and a monotone capacity `ν`, the Choquet integral
reduces to the lower tail integral `∫ t in Iio 0, choquetLowerProfile ν h t`. -/
theorem choquetIntegral_of_nonpos (hν : SetCapacity.IsMonotone ν) (hh_meas : Measurable h)
    (hh : ∀ ω, h ω ≤ 0) :
    choquetIntegral ν h = ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t := by
  rw [choquetIntegral_eq_add_profiles hν hh_meas, setIntegral_congr_fun measurableSet_Ioi
    fun t ht ↦ choquetUpperProfile_eq_zero_of_nonpos hν.empty hh ht]; simp

/-- Characterization of Choquet integrability for a nonpositive function `h` and a capacity `ν`. -/
theorem isChoquetIntegrable_iff_of_nonpos (hν : SetCapacity.IsCapacity ν) (hh : ∀ ω, h ω ≤ 0) :
    IsChoquetIntegrable ν h ↔
      Measurable h ∧ IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume := by
  have hup : IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_zero.congr_fun
      (fun _ ht ↦ (choquetUpperProfile_eq_zero_of_nonpos hν.empty hh ht).symm) measurableSet_Ioi
  rw [isChoquetIntegrable_iff]; exact and_congr_right fun _ ↦ and_iff_right hup

/-- Nonpositivity of the Choquet integral of a nonpositive measurable function with respect to a
monotone capacity. -/
theorem choquetIntegral_nonpos (hν : SetCapacity.IsMonotone ν) (hh_meas : Measurable h)
    (hh : ∀ ω, h ω ≤ 0) : choquetIntegral ν h ≤ 0 := by
  rw [choquetIntegral_of_nonpos hν hh_meas hh]
  exact setIntegral_nonpos measurableSet_Iio fun t _ ↦ choquetLowerProfile_nonpos hν hh_meas t

/-- The zero function is Choquet integrable with respect to any capacity. -/
theorem isChoquetIntegrable_zero (hν : SetCapacity.IsCapacity ν) : IsChoquetIntegrable ν 0 := by
  have h0 : ∀ ω : Ω, 0 ≤ (0 : Ω → ℝ) ω := fun _ ↦ le_rfl
  rw [isChoquetIntegrable_iff_of_nonneg h0]
  exact ⟨measurable_const, integrableOn_zero.congr_fun
    (fun _ ht ↦ (choquetUpperProfile_eq_zero_of_nonpos hν.empty (fun _ ↦ le_rfl) ht).symm)
    measurableSet_Ioi⟩

/-- Choquet integrability of any function on `∅` with respect to a capacity. -/
theorem isChoquetIntegrableOn_empty (hν : SetCapacity.IsCapacity ν) :
    IsChoquetIntegrableOn ν h ∅ := by
  rw [isChoquetIntegrableOn_iff, indicator_empty]; exact isChoquetIntegrable_zero hν

/-- The Choquet integral of the zero function vanishes with respect to any capacity. -/
theorem SetCapacity.IsCapacity.choquetIntegral_zero (hν : SetCapacity.IsCapacity ν) :
    choquetIntegral ν 0 = 0 := by
  rw [choquetIntegral_eq_integral_of_nonneg (f := (0 : Ω → ℝ)) fun _ ↦ le_rfl]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hemp : {ω : Ω | t ≤ (0 : Ω → ℝ) ω} = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ (mem_Ioi.mp ht).not_ge hω
  rw [hemp, hν.empty]

/-- Constant multiples of measurable indicator functions are Choquet integrable with respect to any
monotone capacity. -/
theorem isChoquetIntegrable_indicator_const (hν : SetCapacity.IsMonotone ν) (hE : MeasurableSet E)
    (c : ℝ) : IsChoquetIntegrable ν (E.indicator fun _ ↦ c) := by
  rcases le_total 0 c with hc | hc
  · rw [isChoquetIntegrable_iff_of_nonneg fun ω ↦ indicator_nonneg (fun _ _ ↦ hc) ω]
    have hint : IntegrableOn (fun _ : ℝ ↦ ν E) (Set.Ioo 0 c) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
    exact ⟨measurable_const.indicator hE,
      (hint.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun
        (fun _ ht ↦ (choquetUpperProfile_indicator_const_of_nonneg hν.empty ht).symm)
        measurableSet_Ioi⟩
  · rw [isChoquetIntegrable_iff_of_nonpos hν.isCapacity fun ω ↦ indicator_nonpos (fun _ _ ↦ hc) ω]
    have hint : IntegrableOn (fun _ : ℝ ↦ -SetCapacity.conjugate ν E) (Set.Ico c 0) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ico]
    exact ⟨measurable_const.indicator hE,
      (hint.integrable_indicator measurableSet_Ico).integrableOn.congr_fun
        (fun _ ht ↦ (choquetLowerProfile_indicator_const_of_nonpos ht).symm) measurableSet_Iio⟩

/-- Choquet integral of `E.indicator (fun _ ↦ c)` for `0 ≤ c` equals `c * ν E`. -/
theorem choquetIntegral_indicator_const_of_nonneg (hν : SetCapacity.IsMonotone ν) {c : ℝ}
    (hc : 0 ≤ c) : choquetIntegral ν (E.indicator fun _ ↦ c) = c * ν E := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : (E.indicator fun _ ↦ (0 : ℝ)) = 0 := by ext ω; simp
    rw [h0, hν.isCapacity.choquetIntegral_zero, zero_mul]
  · rw [choquetIntegral_eq_integral_of_nonneg fun ω ↦ indicator_nonneg (fun _ _ ↦ hc) ω]
    have hprof : ∀ t ∈ Set.Ioi (0 : ℝ),
        ν {ω | t ≤ E.indicator (fun _ ↦ c) ω} = (Set.Ioc 0 c).indicator (fun _ ↦ ν E) t := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      by_cases htc : t ≤ c
      · have hmem : t ∈ Set.Ioc 0 c := ⟨ht0, htc⟩
        have hE : {ω | t ≤ E.indicator (fun _ ↦ c) ω} = E := by
          ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht0.not_ge, htc]
        rw [indicator_of_mem hmem, hE]
      · have hnot : t ∉ Set.Ioc 0 c := fun h ↦ htc h.2
        have hemp : {ω | t ≤ E.indicator (fun _ ↦ c) ω} = ∅ := by
          ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht0.not_ge, htc]
        rw [indicator_of_notMem hnot, hemp, hν.empty]
    rw [setIntegral_congr_fun measurableSet_Ioi hprof,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc,
      smul_eq_mul]

/-- Choquet integral of `E.indicator (fun _ ↦ c)` for `c ≤ 0` equals
`c * SetCapacity.conjugate ν E`. -/
theorem choquetIntegral_indicator_const_of_nonpos (hν : SetCapacity.IsMonotone ν) {c : ℝ}
    (hc : c ≤ 0) : choquetIntegral ν (E.indicator fun _ ↦ c) = c * SetCapacity.conjugate ν E := by
  rcases eq_or_lt_of_le hc with rfl | _hc_neg
  · have h0 : (E.indicator fun _ ↦ (0 : ℝ)) = 0 := by ext ω; simp
    rw [h0, hν.isCapacity.choquetIntegral_zero, zero_mul]
  · rw [choquetIntegral_def]
    have hup : (∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ E.indicator (fun _ ↦ c) ω}) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hemp : {ω | t ≤ E.indicator (fun _ ↦ c) ω} = ∅ := eq_empty_of_forall_notMem
        fun ω hω ↦ ((indicator_nonpos (fun _ _ ↦ hc) ω).trans_lt (mem_Ioi.mp ht)).not_ge hω
      rw [hemp, hν.empty]
    have hprof : ∀ t ∈ Set.Iic (0 : ℝ),
        (ν {ω | t ≤ E.indicator (fun _ ↦ c) ω} - ν Set.univ) =
          (Set.Ioc c 0).indicator (fun _ ↦ -SetCapacity.conjugate ν E) t := by
      intro t ht
      have ht0 : t ≤ 0 := mem_Iic.mp ht
      by_cases hct : c < t
      · have hmem : t ∈ Set.Ioc c 0 := ⟨hct, ht0⟩
        have hcompl : {ω | t ≤ E.indicator (fun _ ↦ c) ω} = Eᶜ := by
          ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht0, not_le.mpr hct]
        rw [indicator_of_mem hmem, SetCapacity.conjugate_apply, hcompl]; ring
      · have hnot : t ∉ Set.Ioc c 0 := fun h ↦ hct h.1
        have huniv : {ω | t ≤ E.indicator (fun _ ↦ c) ω} = Set.univ := by
          ext ω; by_cases hω : ω ∈ E <;> simp [hω, ht0, le_of_not_gt hct]
        rw [indicator_of_notMem hnot, huniv, sub_self]
    rw [hup, zero_add, setIntegral_congr_fun measurableSet_Iic hprof,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Iic_self,
      setIntegral_const, Measure.real, Real.volume_Ioc, zero_sub,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hc), smul_eq_mul]; ring

/-- Choquet integral of the characteristic function `E.indicator 1` equals `ν E`. -/
theorem choquetIntegral_indicator_one (hν : SetCapacity.IsMonotone ν) :
    choquetIntegral ν (E.indicator 1) = ν E := by
  simpa only [Pi.one_def, one_mul] using
    choquetIntegral_indicator_const_of_nonneg (E := E) hν zero_le_one

/-- Every constant function is Choquet integrable with respect to a monotone capacity. -/
theorem isChoquetIntegrable_const (hν : SetCapacity.IsMonotone ν) (c : ℝ) :
    IsChoquetIntegrable ν (fun _ ↦ c) := by
  simpa only [indicator_univ] using isChoquetIntegrable_indicator_const hν MeasurableSet.univ c

/-- Choquet integral of a constant function `fun _ ↦ c` equals `c * ν Set.univ`. -/
theorem SetCapacity.IsMonotone.choquetIntegral_const (hν : SetCapacity.IsMonotone ν) (c : ℝ) :
    choquetIntegral ν (fun _ ↦ c) = c * ν Set.univ :=
  MeasureTheory.choquetIntegral_const hν.isMonotoneCapacity c

/-- Monotonicity of the Choquet integral for unbounded Choquet-integrable functions with respect
to a monotone capacity. -/
theorem IsChoquetIntegrable.choquetIntegral_mono (hh₁ : IsChoquetIntegrable ν h₁)
    (hν : SetCapacity.IsMonotone ν) (hh₂ : IsChoquetIntegrable ν h₂) (hle : h₁ ≤ h₂) :
    choquetIntegral ν h₁ ≤ choquetIntegral ν h₂ := by
  rw [choquetIntegral_eq_add_profiles hν hh₁.measurable,
    choquetIntegral_eq_add_profiles hν hh₂.measurable]
  have hup : ∀ t, choquetUpperProfile ν h₁ t ≤ choquetUpperProfile ν h₂ t := fun t ↦
    hν.mono (measurableSet_lt measurable_const hh₁.measurable)
      (measurableSet_lt measurable_const hh₂.measurable) fun ω hω ↦ hω.trans_le (hle ω)
  exact add_le_add (setIntegral_mono hh₁.integrableOn_upper hh₂.integrableOn_upper hup)
    (setIntegral_mono hh₁.integrableOn_lower hh₂.integrableOn_lower fun t ↦
      sub_le_sub_right (hup t) _)

/-- Lower Markov/Chebyshev inequality for the Choquet integral of a nonnegative function. -/
theorem mul_le_choquetIntegral_of_nonneg (hν : SetCapacity.IsMonotone ν)
    (hg : IsChoquetIntegrable ν g) (hg0 : ∀ ω, 0 ≤ g ω) (hA : MeasurableSet A) {α : ℝ}
    (hα : 0 ≤ α) (hαg : ∀ ω ∈ A, α ≤ g ω) : α * ν A ≤ choquetIntegral ν g := by
  rw [← choquetIntegral_indicator_const_of_nonneg (E := A) hν hα]
  refine (isChoquetIntegrable_indicator_const hν hA α).choquetIntegral_mono hν hg fun ω ↦ ?_
  by_cases hω : ω ∈ A <;> simp [hω, hαg ω, hg0 ω]

/-- Every bounded measurable function is Choquet integrable with respect to a monotone capacity. -/
theorem isChoquetIntegrable_of_bdd (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) {M : ℝ}
    (hbdd : ∀ ω, |h ω| ≤ M) : IsChoquetIntegrable ν h := by
  refine ⟨hh,
    Integrable.mono (isChoquetIntegrable_const hν M).integrableOn_upper
      (measurable_choquetUpperProfile hν hh).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_),
    Integrable.mono (isChoquetIntegrable_const hν (-M)).integrableOn_lower
      (measurable_choquetLowerProfile hν hh).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν hh t),
      Real.norm_of_nonneg (choquetUpperProfile_nonneg hν measurable_const t)]
    exact hν.mono (measurableSet_lt measurable_const hh)
      (measurableSet_lt measurable_const measurable_const)
      fun ω hω ↦ hω.trans_le (le_of_abs_le (hbdd ω))
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (choquetLowerProfile_nonpos hν hh t),
      abs_of_nonpos (choquetLowerProfile_nonpos hν measurable_const t), neg_le_neg_iff]
    exact sub_le_sub_right (hν.mono (measurableSet_lt measurable_const measurable_const)
      (measurableSet_lt measurable_const hh)
      fun ω hω ↦ hω.trans_le (neg_le_of_abs_le (hbdd ω))) _

/-- Uniform bound on `|choquetIntegral ν h|` for a bounded measurable function `h`. -/
theorem abs_choquetIntegral_le_of_bdd (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) {M : ℝ}
    (hbdd : ∀ ω, |h ω| ≤ M) : |choquetIntegral ν h| ≤ M * ν Set.univ := by
  have hint := isChoquetIntegrable_of_bdd hν hh hbdd
  refine abs_le.mpr ⟨?_, (hint.choquetIntegral_mono hν (isChoquetIntegrable_const hν M)
      fun ω ↦ le_of_abs_le (hbdd ω)).trans_eq (hν.choquetIntegral_const M)⟩
  have hlow := (isChoquetIntegrable_const hν (-M)).choquetIntegral_mono hν hint
    fun ω ↦ neg_le_of_abs_le (hbdd ω)
  rwa [hν.choquetIntegral_const (-M), neg_mul] at hlow

/-- Choquet integrability is preserved under nonnegative scalar multiplication. -/
theorem IsChoquetIntegrable.smul_of_nonneg (hh : IsChoquetIntegrable ν h)
    (hν : SetCapacity.IsCapacity ν) {c : ℝ} (hc : 0 ≤ c) : IsChoquetIntegrable ν (c • h) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_smul] using isChoquetIntegrable_zero hν
  · have hcinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    refine ⟨hh.measurable.const_smul c, ?_, ?_⟩
    · rw [choquetUpperProfile_smul_of_pos hc_pos, integrableOn_Ioi_comp_mul_left_iff _ 0 hcinv,
        mul_zero]
      exact hh.integrableOn_upper
    · rw [choquetLowerProfile_smul_of_pos hc_pos, ← integrableOn_Ioi_comp_neg_iff]
      have hneg : (fun t ↦ choquetLowerProfile ν h (c⁻¹ * -t)) =
          fun t ↦ choquetLowerProfile ν h (-(c⁻¹ * t)) := by ext t; rw [mul_neg]
      rw [hneg, integrableOn_Ioi_comp_mul_left_iff (fun s ↦ choquetLowerProfile ν h (-s)) 0 hcinv,
        mul_zero, integrableOn_Ioi_comp_neg_iff]
      exact hh.integrableOn_lower

/-- Positive homogeneity of the Choquet integral under nonnegative scalar multiplication, without
measurability or boundedness assumptions on `h`. -/
theorem SetCapacity.IsCapacity.choquetIntegral_smul_of_nonneg (hν : SetCapacity.IsCapacity ν)
    {c : ℝ} (hc : 0 ≤ c) (h : Ω → ℝ) :
    choquetIntegral ν (c • h) = c * choquetIntegral ν h := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [hν.choquetIntegral_zero]
  · have hcinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    have hset : ∀ t : ℝ, {ω | t ≤ (c • h) ω} = {ω | c⁻¹ * t ≤ h ω} := fun t ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc_pos]
    have hup_int : (∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ (c • h) ω}) =
        c * ∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ h ω} := by
      simp_rw [hset]
      rw [integral_comp_mul_left_Ioi (fun s ↦ ν {ω | s ≤ h ω}) 0 hcinv, mul_zero, inv_inv,
        smul_eq_mul]
    have hlow_int : (∫ t in Set.Iic (0 : ℝ), (ν {ω | t ≤ (c • h) ω} - ν Set.univ)) =
        c * ∫ t in Set.Iic (0 : ℝ), (ν {ω | t ≤ h ω} - ν Set.univ) := by
      simp_rw [hset]
      rw [← setIntegral_congr_set Iio_ae_eq_Iic,
        ← setIntegral_Ioi_comp_neg (fun t ↦ ν {ω | c⁻¹ * t ≤ h ω} - ν Set.univ)]
      have hneg : (fun t ↦ ν {ω | c⁻¹ * -t ≤ h ω} - ν Set.univ) =
          fun t ↦ (fun s ↦ ν {ω | -s ≤ h ω} - ν Set.univ) (c⁻¹ * t) := by
        ext t; simp [mul_neg]
      rw [hneg, integral_comp_mul_left_Ioi (fun s ↦ ν {ω | -s ≤ h ω} - ν Set.univ) 0 hcinv,
        mul_zero, inv_inv, smul_eq_mul,
        setIntegral_Ioi_comp_neg (fun s ↦ ν {ω | s ≤ h ω} - ν Set.univ),
        setIntegral_congr_set Iio_ae_eq_Iic]
    rw [choquetIntegral_def, choquetIntegral_def, hup_int, hlow_int, mul_add]

end Elementary

/-! ### Conjugate Duality, Translation, Positive-Negative Decomposition, and Null Sets -/

section DualityAndTranslation

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h h₁ h₂ : Ω → ℝ} {E Z : Set Ω}

private lemma level_lt_neg_ae_eq_level_le_neg (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    (fun t : ℝ ↦ ν {ω | h ω < -t}) =ᵐ[volume] fun t : ℝ ↦ ν {ω | h ω ≤ -t} :=
  ae_eq_volume_of_antitone_sandwich
    (fun _ _ hst ↦ hν.mono (measurableSet_le hh measurable_const)
      (measurableSet_lt hh measurable_const) fun _ hω ↦ hω.trans_lt (neg_lt_neg hst))
    (fun _ _ hst ↦ hν.mono (measurableSet_lt hh measurable_const)
      (measurableSet_le hh measurable_const) fun _ hω ↦ (hω.trans (neg_lt_neg hst)).le)

private lemma choquetUpperProfile_neg_ae_eq (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetUpperProfile ν (-h) =ᵐ[volume]
      fun t ↦ -choquetLowerProfile (SetCapacity.conjugate ν) h (-t) := by
  filter_upwards [level_lt_neg_ae_eq_level_le_neg hν hh] with t ht
  have hlt : {ω | t < (-h) ω} = {ω | h ω < -t} := by ext ω; simp [lt_neg]
  have hcompl : {ω | -t < h ω}ᶜ = {ω | h ω ≤ -t} := by ext ω; simp
  rw [choquetUpperProfile_apply, hlt, ht, choquetLowerProfile_apply,
    SetCapacity.conjugate_univ_of_empty hν.empty, SetCapacity.conjugate_apply, hcompl]; ring

private lemma choquetLowerProfile_neg_ae_eq (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetLowerProfile ν (-h) =ᵐ[volume]
      fun t ↦ -choquetUpperProfile (SetCapacity.conjugate ν) h (-t) := by
  filter_upwards [choquetUpperProfile_neg_ae_eq hν hh] with t ht
  rw [choquetLowerProfile_apply, ← choquetUpperProfile_apply ν (-h) t, ht,
    choquetLowerProfile_apply, choquetUpperProfile_apply,
    SetCapacity.conjugate_univ_of_empty hν.empty]; ring

/-- Conjugate negation duality for Choquet integrability: `-h` is Choquet integrable with respect to
`ν` if and only if `h` is Choquet integrable with respect to `SetCapacity.conjugate ν`. -/
theorem isChoquetIntegrable_neg_iff (hν : SetCapacity.IsMonotone ν) :
    IsChoquetIntegrable ν (-h) ↔ IsChoquetIntegrable (SetCapacity.conjugate ν) h := by
  by_cases hh : Measurable h
  · have hup_iff : IntegrableOn (choquetUpperProfile ν (-h)) (Set.Ioi 0) volume ↔
        IntegrableOn (choquetLowerProfile (SetCapacity.conjugate ν) h) (Set.Iio 0) volume := by
      rw [integrableOn_congr_fun_ae (ae_restrict_of_ae (choquetUpperProfile_neg_ae_eq hν hh)),
        ← integrableOn_Ioi_comp_neg_iff]; exact integrable_neg_iff
    have hlow_iff : IntegrableOn (choquetLowerProfile ν (-h)) (Set.Iio 0) volume ↔
        IntegrableOn (choquetUpperProfile (SetCapacity.conjugate ν) h) (Set.Ioi 0) volume := by
      rw [integrableOn_congr_fun_ae (ae_restrict_of_ae (choquetLowerProfile_neg_ae_eq hν hh)),
        ← integrableOn_Iio_comp_neg_iff]; exact integrable_neg_iff
    simp only [isChoquetIntegrable_iff, hh, hh.neg, true_and, hup_iff, hlow_iff, and_comm]
  · exact ⟨fun hI ↦ False.elim (hh (neg_neg h ▸ hI.measurable.neg)),
      fun hI ↦ False.elim (hh hI.measurable)⟩

/-- Conjugate negation duality for the Choquet integral of a measurable function `h`. -/
theorem choquetIntegral_neg (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetIntegral ν (-h) = -choquetIntegral (SetCapacity.conjugate ν) h := by
  have hup : (∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν (-h) t) =
      -∫ t in Set.Iio (0 : ℝ), choquetLowerProfile (SetCapacity.conjugate ν) h t := by
    rw [integral_congr_ae (ae_restrict_of_ae (choquetUpperProfile_neg_ae_eq hν hh)),
      integral_neg, setIntegral_Ioi_comp_neg]
  have hlow : (∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν (-h) t) =
      -∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile (SetCapacity.conjugate ν) h t := by
    rw [integral_congr_ae (ae_restrict_of_ae (choquetLowerProfile_neg_ae_eq hν hh)),
      integral_neg, setIntegral_Iio_comp_neg]
  rw [choquetIntegral_eq_add_profiles hν hh.neg,
    choquetIntegral_eq_add_profiles hν.conjugate hh, hup, hlow]; ring

private lemma add_const_nonneg_aux (hν : SetCapacity.IsMonotone ν) (hh : IsChoquetIntegrable ν h)
    {c : ℝ} (hc : 0 ≤ c) :
    IsChoquetIntegrable ν (fun ω ↦ h ω + c) ∧
      choquetIntegral ν (fun ω ↦ h ω + c) = choquetIntegral ν h + c * ν Set.univ := by
  have hnc : -c ≤ 0 := neg_nonpos.mpr hc
  have hset : ∀ t : ℝ, {ω | t < h ω + c} = {ω | t - c < h ω} := fun t ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, sub_lt_iff_lt_add]
  have hup_eq : choquetUpperProfile ν (fun ω ↦ h ω + c) =
      fun t ↦ choquetUpperProfile ν h (t - c) := by
    ext t; simp only [choquetUpperProfile_apply, hset]
  have hlow_eq : choquetLowerProfile ν (fun ω ↦ h ω + c) =
      fun t ↦ choquetLowerProfile ν h (t - c) := by
    ext t; simp only [choquetLowerProfile_apply, hset]
  have hlow_sub := hh.integrableOn_lower.mono_set (Iio_subset_Iio hnc)
  have hlow_Ioo : IntegrableOn (choquetLowerProfile ν h) (Set.Ioo (-c) 0) volume :=
    hh.integrableOn_lower.mono_set Ioo_subset_Iio_self
  have hlow_Ico := (integrableOn_congr_set_ae Ioo_ae_eq_Ico).mp hlow_Ioo
  have hconst_Ioo : IntegrableOn (fun _ : ℝ ↦ ν Set.univ) (Set.Ioo (-c) 0) volume := by
    rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
  have hup_eq_add : choquetUpperProfile ν h = fun s ↦ choquetLowerProfile ν h s + ν Set.univ := by
    ext s; simp
  have hup_Ioo : IntegrableOn (choquetUpperProfile ν h) (Set.Ioo (-c) 0) volume := by
    rw [hup_eq_add]; exact hlow_Ioo.add hconst_Ioo
  have hup_Ioc := (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hup_Ioo
  have hup_Ioi_neg : IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (-c)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hnc]; exact hup_Ioc.union hh.integrableOn_upper
  refine ⟨⟨hh.measurable.add_const c, ?_, ?_⟩, ?_⟩
  · rw [hup_eq]; exact (integrableOn_Ioi_sub_right_iff _ c).mpr hup_Ioi_neg
  · rw [hlow_eq]; exact (integrableOn_Iio_sub_right_iff _ c).mpr hlow_sub
  · have hint_Ioc : (∫ s in Set.Ioc (-c) 0, choquetUpperProfile ν h s) =
        (∫ s in Set.Ico (-c) 0, choquetLowerProfile ν h s) + c * ν Set.univ := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, hup_eq_add, integral_add hlow_Ioo hconst_Ioo,
        setIntegral_congr_set Ioo_ae_eq_Ico, setIntegral_const, Measure.real, Real.volume_Ioo,
        zero_sub, neg_neg, ENNReal.toReal_ofReal hc, smul_eq_mul]
    have hsplit_up : (∫ s in Set.Ioi (-c), choquetUpperProfile ν h s) =
        (∫ s in Set.Ioc (-c) 0, choquetUpperProfile ν h s) +
          ∫ s in Set.Ioi 0, choquetUpperProfile ν h s := by
      rw [← Ioc_union_Ioi_eq_Ioi hnc,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hup_Ioc hh.integrableOn_upper]
    have hdisj : Disjoint (Set.Iio (-c)) (Set.Ico (-c) 0) :=
      disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_Iio.mp h₁).not_ge h₂.1
    have hsplit_low : (∫ s in Set.Iio 0, choquetLowerProfile ν h s) =
        (∫ s in Set.Iio (-c), choquetLowerProfile ν h s) +
          ∫ s in Set.Ico (-c) 0, choquetLowerProfile ν h s := by
      rw [← Iio_union_Ico_eq_Iio hnc, setIntegral_union hdisj measurableSet_Ico hlow_sub hlow_Ico]
    rw [choquetIntegral_eq_add_profiles hν (hh.measurable.add_const c),
      choquetIntegral_eq_add_profiles hν hh.measurable, hup_eq, hlow_eq, setIntegral_Ioi_sub_right,
      setIntegral_Iio_sub_right, hsplit_up, hint_Ioc, hsplit_low]; ring

/-- Choquet integrability is preserved under adding any real constant when `ν` is monotone. -/
theorem IsChoquetIntegrable.add_const (hh : IsChoquetIntegrable ν h)
    (hν : SetCapacity.IsMonotone ν) (c : ℝ) : IsChoquetIntegrable ν (fun ω ↦ h ω + c) := by
  rcases le_total 0 c with hc | hc
  · exact (add_const_nonneg_aux hν hh hc).1
  · have hconj : IsChoquetIntegrable (SetCapacity.conjugate ν) (-h) := by
      rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hh
    have hshift := (isChoquetIntegrable_neg_iff hν).mpr
      (add_const_nonneg_aux hν.conjugate hconj (neg_nonneg.mpr hc)).1
    have heq : -(fun ω ↦ (-h) ω + -c) = fun ω ↦ h ω + c := by ext ω; simp; ring
    rwa [heq] at hshift

/-- Constant translation identity for the Choquet integral of a Choquet integrable function. -/
theorem IsChoquetIntegrable.choquetIntegral_add_const (hh : IsChoquetIntegrable ν h)
    (hν : SetCapacity.IsMonotone ν) (c : ℝ) :
    choquetIntegral ν (fun ω ↦ h ω + c) = choquetIntegral ν h + c * ν Set.univ := by
  rcases le_total 0 c with hc | hc
  · exact (add_const_nonneg_aux hν hh hc).2
  · have hback := (add_const_nonneg_aux hν (hh.add_const hν c) (neg_nonneg.mpr hc)).2
    have heq : (fun ω ↦ h ω + c + -c) = h := by ext ω; ring
    rw [heq] at hback; linarith

/-- Choquet integrability is preserved under subtracting any real constant when `ν` is monotone. -/
theorem IsChoquetIntegrable.sub_const (hh : IsChoquetIntegrable ν h)
    (hν : SetCapacity.IsMonotone ν) (c : ℝ) : IsChoquetIntegrable ν (fun ω ↦ h ω - c) := by
  simpa only [sub_eq_add_neg] using hh.add_const hν (-c)

/-- Constant subtraction identity for the Choquet integral of a Choquet integrable function. -/
theorem choquetIntegral_sub_const (hν : SetCapacity.IsMonotone ν) (hh : IsChoquetIntegrable ν h)
    (c : ℝ) : choquetIntegral ν (fun ω ↦ h ω - c) = choquetIntegral ν h - c * ν Set.univ := by
  simpa only [sub_eq_add_neg, neg_mul] using hh.choquetIntegral_add_const hν (-c)

/-- Positive part `fun ω ↦ max (h ω) 0` of a Choquet integrable function is Choquet integrable. -/
theorem IsChoquetIntegrable.max_zero (hh : IsChoquetIntegrable ν h) :
    IsChoquetIntegrable ν (fun ω ↦ max (h ω) 0) := by
  rw [isChoquetIntegrable_iff_of_nonneg fun ω ↦ le_max_right (h ω) 0]
  refine ⟨hh.measurable.max measurable_const, hh.integrableOn_upper.congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi⟩
  simp only [choquetUpperProfile_apply]; congr 1; ext ω; simp [lt_max_iff, ht.not_gt]

/-- Negative part `fun ω ↦ min (h ω) 0` of a Choquet integrable function is Choquet integrable. -/
theorem IsChoquetIntegrable.min_zero (hh : IsChoquetIntegrable ν h)
    (hν : SetCapacity.IsCapacity ν) : IsChoquetIntegrable ν (fun ω ↦ min (h ω) 0) := by
  rw [isChoquetIntegrable_iff_of_nonpos hν fun ω ↦ min_le_right (h ω) 0]
  refine ⟨hh.measurable.min measurable_const, hh.integrableOn_lower.congr_fun (fun t ht ↦ ?_)
    measurableSet_Iio⟩
  rw [mem_Iio] at ht; simp only [choquetLowerProfile_apply]
  congr 2; ext ω; simp [lt_min_iff, ht]

/-- Choquet integral of `fun ω ↦ min (h ω) 0` equals the lower tail integral of `h`. -/
theorem choquetIntegral_min_zero (hν : SetCapacity.IsMonotone ν) (hh_meas : Measurable h) :
    choquetIntegral ν (fun ω ↦ min (h ω) 0) =
      ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t := by
  rw [choquetIntegral_of_nonpos hν (hh_meas.min measurable_const) fun ω ↦ min_le_right (h ω) 0]
  refine setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
  rw [mem_Iio] at ht; simp only [choquetLowerProfile_apply]
  congr 2; ext ω; simp [lt_min_iff, ht]

/-- Decomposition of `choquetIntegral ν h` into its positive and negative parts `max (h ω) 0` and
`min (h ω) 0`. -/
theorem choquetIntegral_eq_add_max_zero_min_zero (hν : SetCapacity.IsCapacity ν) (h : Ω → ℝ) :
    choquetIntegral ν h =
      choquetIntegral ν (fun ω ↦ max (h ω) 0) + choquetIntegral ν (fun ω ↦ min (h ω) 0) := by
  have hmax_up : (∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ max (h ω) 0}) =
      ∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ h ω} := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; ext ω; simp [le_max_iff, (mem_Ioi.mp ht).not_ge]
  have hmax_low : (∫ t in Set.Iic (0 : ℝ), (ν {ω | t ≤ max (h ω) 0} - ν Set.univ)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have huniv : {ω | t ≤ max (h ω) 0} = Set.univ :=
      eq_univ_of_forall fun ω ↦ (mem_Iic.mp ht).trans (le_max_right _ _)
    rw [huniv, sub_self]
  have hmin_up : (∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ min (h ω) 0}) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hemp : {ω | t ≤ min (h ω) 0} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ (mem_Ioi.mp ht).not_ge (hω.trans (min_le_right _ _))
    rw [hemp, hν.empty]
  have hmin_low : (∫ t in Set.Iic (0 : ℝ), (ν {ω | t ≤ min (h ω) 0} - ν Set.univ)) =
      ∫ t in Set.Iic (0 : ℝ), (ν {ω | t ≤ h ω} - ν Set.univ) := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
    congr 2; ext ω; simp [le_min_iff, mem_Iic.mp ht]
  rw [choquetIntegral_def, choquetIntegral_def, choquetIntegral_def, hmax_up, hmax_low,
    hmin_up, hmin_low, add_zero, zero_add]

/-! ### Null-Additive Set Invariance -/

private lemma apply_eq_of_symmDiff_subset_isNull (hna : SetCapacity.IsNullAdditive ν)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hZ : SetCapacity.IsNull ν Z)
    (hAB : ∀ ω, ω ∉ Z → (ω ∈ A ↔ ω ∈ B)) : ν A = ν B := by
  have hunion : A ∪ Z = B ∪ Z := by ext ω; by_cases hω : ω ∈ Z <;> simp [hω, hAB ω]
  rw [← hna.union_eq hA hZ, hunion, hna.union_eq hB hZ]

/-- Under null-additivity of `ν`, two measurable functions agreeing outside a hereditarily `ν`-null
set have identical upper profiles. -/
theorem choquetUpperProfile_congr_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hZ : SetCapacity.IsNull ν Z)
    (hsub : {ω | h₁ ω ≠ h₂ ω} ⊆ Z) : choquetUpperProfile ν h₁ = choquetUpperProfile ν h₂ := by
  ext t; exact apply_eq_of_symmDiff_subset_isNull hna (measurableSet_lt measurable_const hh₁)
    (measurableSet_lt measurable_const hh₂) hZ fun ω hω ↦ by
      have heq : h₁ ω = h₂ ω := not_not.mp fun hne ↦ hω (hsub hne)
      simp [heq]

/-- Under null-additivity of `ν`, two measurable functions agreeing outside a hereditarily `ν`-null
set have identical lower profiles. -/
theorem choquetLowerProfile_congr_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hZ : SetCapacity.IsNull ν Z)
    (hsub : {ω | h₁ ω ≠ h₂ ω} ⊆ Z) : choquetLowerProfile ν h₁ = choquetLowerProfile ν h₂ := by
  ext t; have hup := congrFun (choquetUpperProfile_congr_of_isNull hna hh₁ hh₂ hZ hsub) t
  simp only [choquetUpperProfile_apply, choquetLowerProfile_apply] at hup ⊢; rw [hup]

/-- Under null-additivity of `ν`, Choquet integrability is invariant under modifying a measurable
function on a hereditarily `ν`-null set. -/
theorem isChoquetIntegrable_congr_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hZ : SetCapacity.IsNull ν Z)
    (hsub : {ω | h₁ ω ≠ h₂ ω} ⊆ Z) : IsChoquetIntegrable ν h₁ ↔ IsChoquetIntegrable ν h₂ := by
  simp only [isChoquetIntegrable_iff, hh₁, hh₂, true_and,
    choquetUpperProfile_congr_of_isNull hna hh₁ hh₂ hZ hsub,
    choquetLowerProfile_congr_of_isNull hna hh₁ hh₂ hZ hsub]

/-- Under null-additivity of `ν`, the Choquet integral is invariant under modifying a measurable
function on a hereditarily `ν`-null set. -/
theorem choquetIntegral_congr_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hZ : SetCapacity.IsNull ν Z)
    (hsub : {ω | h₁ ω ≠ h₂ ω} ⊆ Z) : choquetIntegral ν h₁ = choquetIntegral ν h₂ := by
  have hle : ∀ t : ℝ, ν {ω | t ≤ h₁ ω} = ν {ω | t ≤ h₂ ω} := fun t ↦
    apply_eq_of_symmDiff_subset_isNull hna (measurableSet_le measurable_const hh₁)
      (measurableSet_le measurable_const hh₂) hZ fun ω hω ↦ by
        have heq : h₁ ω = h₂ ω := not_not.mp fun hne ↦ hω (hsub hne)
        simp [heq]
  simp only [choquetIntegral_def, hle]

/-- On a hereditarily `ν`-null set `E` of a null-additive capacity, every measurable function is
Choquet integrable on `E`. -/
theorem isChoquetIntegrableOn_of_isNull (hν : SetCapacity.IsCapacity ν)
    (hna : SetCapacity.IsNullAdditive ν) (hE : SetCapacity.IsNull ν E) (hh : Measurable h) :
    IsChoquetIntegrableOn ν h E := by
  rw [isChoquetIntegrableOn_iff, isChoquetIntegrable_congr_of_isNull (h₂ := 0) hna
    (hh.indicator hE.measurableSet) measurable_const hE
    (fun ω hω ↦ by by_contra hnot; exact hω (indicator_of_notMem hnot h))]
  exact isChoquetIntegrable_zero hν

/-- On a hereditarily `ν`-null set `E` of a null-additive capacity, the Choquet integral of
`E.indicator h` vanishes for every measurable `h`. -/
theorem choquetIntegral_indicator_of_isNull (hν : SetCapacity.IsCapacity ν)
    (hna : SetCapacity.IsNullAdditive ν) (hE : SetCapacity.IsNull ν E) (hh : Measurable h) :
    choquetIntegral ν (E.indicator h) = 0 := by
  rw [choquetIntegral_congr_of_isNull (h₂ := 0) hna (hh.indicator hE.measurableSet)
    measurable_const hE (fun ω hω ↦ by by_contra hnot; exact hω (indicator_of_notMem hnot h)),
    hν.choquetIntegral_zero]

/-- Adjoining a hereditarily `ν`-null set `Z` to a measurable set `E` preserves Choquet
integrability on `E` when `ν` is null-additive. -/
theorem isChoquetIntegrableOn_union_iff_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hE : MeasurableSet E) (hZ : SetCapacity.IsNull ν Z) (hh : Measurable h) :
    IsChoquetIntegrableOn ν h (E ∪ Z) ↔ IsChoquetIntegrableOn ν h E :=
  isChoquetIntegrable_congr_of_isNull hna (hh.indicator (hE.union hZ.measurableSet))
    (hh.indicator hE) hZ diff_indicator_union_subset

/-- Adjoining a hereditarily `ν`-null set `Z` to a measurable set `E` leaves the Choquet integral of
the indicator unchanged when `ν` is null-additive. -/
theorem choquetIntegral_indicator_union_of_isNull (hna : SetCapacity.IsNullAdditive ν)
    (hE : MeasurableSet E) (hZ : SetCapacity.IsNull ν Z) (hh : Measurable h) :
    choquetIntegral ν ((E ∪ Z).indicator h) = choquetIntegral ν (E.indicator h) :=
  choquetIntegral_congr_of_isNull hna (hh.indicator (hE.union hZ.measurableSet))
    (hh.indicator hE) hZ diff_indicator_union_subset

end DualityAndTranslation

/-! ### Outer Extension Invariance, Finite Measures, and Benchmark Witness -/

section OuterExtensionAndMeasures

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h : Ω → ℝ}

/-- For a monotone capacity `ν` and measurable `h`, the upper profile with respect to
`SetCapacity.outerExtension ν` agrees with `choquetUpperProfile ν h`. -/
theorem choquetUpperProfile_outerExtension (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetUpperProfile (SetCapacity.outerExtension ν) h = choquetUpperProfile ν h := by
  ext t; exact SetCapacity.outerExtension_eq_of_measurableSet hν
    (measurableSet_lt measurable_const hh)

/-- For a monotone capacity `ν` and measurable `h`, the lower profile with respect to
`SetCapacity.outerExtension ν` agrees with `choquetLowerProfile ν h`. -/
theorem choquetLowerProfile_outerExtension (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetLowerProfile (SetCapacity.outerExtension ν) h = choquetLowerProfile ν h := by
  ext t; simp only [choquetLowerProfile_apply,
    SetCapacity.outerExtension_eq_of_measurableSet hν (measurableSet_lt measurable_const hh),
    SetCapacity.outerExtension_univ hν]

/-- Choquet integrability with respect to `SetCapacity.outerExtension ν` coincides with Choquet
integrability with respect to `ν` when `ν` is monotone. -/
theorem isChoquetIntegrable_outerExtension_iff (hν : SetCapacity.IsMonotone ν) :
    IsChoquetIntegrable (SetCapacity.outerExtension ν) h ↔ IsChoquetIntegrable ν h := by
  by_cases hh : Measurable h
  · simp only [isChoquetIntegrable_iff, hh, true_and,
      choquetUpperProfile_outerExtension hν hh, choquetLowerProfile_outerExtension hν hh]
  · simp [isChoquetIntegrable_iff, hh]

/-- For a monotone capacity `ν` and measurable `h`, the Choquet integral with respect to
`SetCapacity.outerExtension ν` equals `choquetIntegral ν h`. -/
theorem choquetIntegral_outerExtension_eq (hν : SetCapacity.IsMonotone ν) (hh : Measurable h) :
    choquetIntegral (SetCapacity.outerExtension ν) h = choquetIntegral ν h := by
  have hle : ∀ t : ℝ, SetCapacity.outerExtension ν {ω | t ≤ h ω} = ν {ω | t ≤ h ω} := fun t ↦
    SetCapacity.outerExtension_eq_of_measurableSet hν (measurableSet_le measurable_const hh)
  simp only [choquetIntegral_def, hle, SetCapacity.outerExtension_univ hν]

private lemma isChoquetIntegrable_measureReal_iff_of_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) :
    IsChoquetIntegrable μ.real g ↔ Integrable g μ := by
  rw [isChoquetIntegrable_iff_of_nonneg hg0]
  have hup_meas := measurable_choquetUpperProfile (SetCapacity.isMonotone_measureReal μ) hg
  have hlayer := lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg0) hg.aemeasurable
  have hg_enorm : (∫⁻ ω, ‖g ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
    lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hg0 ω)
  have hprof_enorm : (∫⁻ t in Set.Ioi (0 : ℝ), ‖choquetUpperProfile μ.real g t‖ₑ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < g ω} :=
    setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [choquetUpperProfile_apply, Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨fun ⟨_, hI⟩ ↦ ⟨hg.aestronglyMeasurable, ?_⟩,
    fun hI ↦ ⟨hg, ⟨hup_meas.aestronglyMeasurable, ?_⟩⟩⟩
  · have hfin : (∫⁻ t in Set.Ioi (0 : ℝ), ‖choquetUpperProfile μ.real g t‖ₑ) < ∞ := hI.2
    rwa [HasFiniteIntegral, hg_enorm, hlayer, ← hprof_enorm]
  · have hfin : (∫⁻ ω, ‖g ω‖ₑ ∂μ) < ∞ := hI.2
    rwa [HasFiniteIntegral, hprof_enorm, ← hlayer, ← hg_enorm]

private lemma conjugate_measureReal_eq_of_measurableSet (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) : SetCapacity.conjugate μ.real A = μ.real A := by
  have hunion : μ.real (A ∪ Aᶜ) = μ.real A + μ.real Aᶜ :=
    measureReal_union disjoint_compl_right hA.compl
  rw [union_compl_self] at hunion; rw [SetCapacity.conjugate_apply, hunion]; ring

private lemma choquetUpperProfile_conjugate_measureReal (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) :
    choquetUpperProfile (SetCapacity.conjugate μ.real) g = choquetUpperProfile μ.real g := by
  ext t; exact conjugate_measureReal_eq_of_measurableSet μ (measurableSet_lt measurable_const hg)

private lemma choquetLowerProfile_conjugate_measureReal (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) :
    choquetLowerProfile (SetCapacity.conjugate μ.real) g = choquetLowerProfile μ.real g := by
  ext t; simp only [choquetLowerProfile_apply,
    conjugate_measureReal_eq_of_measurableSet μ (measurableSet_lt measurable_const hg),
    conjugate_measureReal_eq_of_measurableSet μ MeasurableSet.univ]

/-- For a finite measure `μ` and measurable `h : Ω → ℝ`, Choquet integrability with respect to
`μ.real` is equivalent to Bochner integrability `Integrable h μ`. -/
theorem isChoquetIntegrable_measureReal_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    (hh : Measurable h) : IsChoquetIntegrable μ.real h ↔ Integrable h μ := by
  have hhpos_m : Measurable (fun ω ↦ max (h ω) 0) := hh.max measurable_const
  have hhneg_m : Measurable (fun ω ↦ max (-h ω) 0) := hh.neg.max measurable_const
  have hconj_iff : IsChoquetIntegrable (SetCapacity.conjugate μ.real) (fun ω ↦ max (-h ω) 0) ↔
      IsChoquetIntegrable μ.real (fun ω ↦ max (-h ω) 0) := by
    simp only [isChoquetIntegrable_iff, hhneg_m, true_and,
      choquetUpperProfile_conjugate_measureReal μ hhneg_m,
      choquetLowerProfile_conjugate_measureReal μ hhneg_m]
  refine ⟨fun hC ↦ ?_, fun hI ↦ ?_⟩
  · have hC_min : IsChoquetIntegrable μ.real (-fun ω ↦ max (-h ω) 0) :=
      min_zero_eq_neg_max_neg h ▸ hC.min_zero (SetCapacity.isCapacity_measureReal μ)
    have hC_neg :=
      hconj_iff.mp ((isChoquetIntegrable_neg_iff (SetCapacity.isMonotone_measureReal μ)).mp hC_min)
    have hI_pos := (isChoquetIntegrable_measureReal_iff_of_nonneg μ hhpos_m
      fun ω ↦ le_max_right (h ω) 0).mp hC.max_zero
    have hI_neg := (isChoquetIntegrable_measureReal_iff_of_nonneg μ hhneg_m
      fun ω ↦ le_max_right (-h ω) 0).mp hC_neg
    rw [eq_max_zero_sub_max_neg_zero h]; exact hI_pos.sub hI_neg
  · have hC_pos := (isChoquetIntegrable_measureReal_iff_of_nonneg μ hhpos_m
      fun ω ↦ le_max_right (h ω) 0).mpr hI.pos_part
    have hC_min : IsChoquetIntegrable μ.real (fun ω ↦ min (h ω) 0) := by
      rw [min_zero_eq_neg_max_neg h, isChoquetIntegrable_neg_iff
        (SetCapacity.isMonotone_measureReal μ)]
      exact hconj_iff.mpr ((isChoquetIntegrable_measureReal_iff_of_nonneg μ hhneg_m
        fun ω ↦ le_max_right (-h ω) 0).mpr hI.neg_part)
    refine ⟨hh, hC_pos.integrableOn_upper.congr_fun (fun _ ht ↦ ?_) measurableSet_Ioi,
      hC_min.integrableOn_lower.congr_fun (fun t ht ↦ ?_) measurableSet_Iio⟩
    · simp only [choquetUpperProfile_apply]; congr 1; ext ω; simp [lt_max_iff, ht.not_gt]
    · rw [mem_Iio] at ht; simp only [choquetLowerProfile_apply]
      congr 2; ext ω; simp [lt_min_iff, ht]

/-- For a finite measure `μ` and Bochner integrable `h : Ω → ℝ`, the Choquet integral with respect
to `μ.real` coincides with the Bochner integral `∫ ω, h ω ∂μ`. -/
theorem choquetIntegral_measureReal_eq_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    (hh : Integrable h μ) : choquetIntegral μ.real h = ∫ ω, h ω ∂μ := by
  let g : Ω → ℝ := hh.aemeasurable.mk h
  have hg_meas : Measurable g := hh.aemeasurable.measurable_mk
  have hg_ae : h =ᵐ[μ] g := hh.aemeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hh.congr hg_ae
  have hprof_eq : ∀ t : ℝ, μ.real {ω | t ≤ h ω} = μ.real {ω | t ≤ g ω} := fun t ↦ by
    refine measureReal_congr ?_; filter_upwards [hg_ae] with ω hω; simp [hω]
  have hchoq_congr : choquetIntegral μ.real h = choquetIntegral μ.real g := by
    simp only [choquetIntegral_def, hprof_eq]
  rw [hchoq_congr, integral_congr_ae hg_ae]
  have hgneg_m : Measurable (fun ω ↦ max (-g ω) 0) := hg_meas.neg.max measurable_const
  have hconj_int : choquetIntegral (SetCapacity.conjugate μ.real) (fun ω ↦ max (-g ω) 0) =
      choquetIntegral μ.real (fun ω ↦ max (-g ω) 0) := by
    have hle : ∀ t : ℝ, SetCapacity.conjugate μ.real {ω | t ≤ max (-g ω) 0} =
        μ.real {ω | t ≤ max (-g ω) 0} := fun t ↦
      conjugate_measureReal_eq_of_measurableSet μ (measurableSet_le measurable_const hgneg_m)
    simp only [choquetIntegral_def, hle,
      conjugate_measureReal_eq_of_measurableSet μ MeasurableSet.univ]
  have hpos_val : choquetIntegral μ.real (fun ω ↦ max (g ω) 0) = ∫ ω, max (g ω) 0 ∂μ := by
    rw [choquetIntegral_of_nonneg (SetCapacity.isMonotone_measureReal μ)
        (hg_meas.max measurable_const) fun ω ↦ le_max_right (g ω) 0,
      hg_int.pos_part.integral_eq_integral_meas_lt
        (Eventually.of_forall fun ω ↦ le_max_right (g ω) 0)]; rfl
  have hneg_val : choquetIntegral μ.real (fun ω ↦ max (-g ω) 0) = ∫ ω, max (-g ω) 0 ∂μ := by
    rw [choquetIntegral_of_nonneg (SetCapacity.isMonotone_measureReal μ) hgneg_m
        fun ω ↦ le_max_right (-g ω) 0,
      hg_int.neg_part.integral_eq_integral_meas_lt
        (Eventually.of_forall fun ω ↦ le_max_right (-g ω) 0)]; rfl
  rw [choquetIntegral_eq_add_max_zero_min_zero (SetCapacity.isCapacity_measureReal μ) g,
    min_zero_eq_neg_max_neg g, choquetIntegral_neg (SetCapacity.isMonotone_measureReal μ) hgneg_m,
    hconj_int, hpos_val, hneg_val]
  conv_rhs => rw [eq_max_zero_sub_max_neg_zero g]
  rw [integral_sub hg_int.pos_part hg_int.neg_part]; ring

end OuterExtensionAndMeasures

/-! ### Restricted Capacities and Indicator Separation Witness -/

namespace SetCapacity
section Restrict
variable {Ω : Type*}

/-- Restriction of a set function `ν : Set Ω → ℝ` to a subset `E : Set Ω`, sending `A : Set E` to
`ν ((↑) '' A)`. -/
@[expose] def restrict (ν : Set Ω → ℝ) (E : Set Ω) (A : Set E) : ℝ := ν ((↑) '' A)

theorem restrict_def (ν : Set Ω → ℝ) (E : Set Ω) :
    restrict ν E = fun A : Set E ↦ ν ((↑) '' A) := rfl

@[simp, grind =] theorem restrict_apply (ν : Set Ω → ℝ) (E : Set Ω) (A : Set E) :
    restrict ν E A = ν ((↑) '' A) := rfl

/-- Restricting a monotone capacity `ν` to a measurable set `E` yields a monotone capacity on the
subtype `E`. -/
theorem IsMonotone.restrict [MeasurableSpace Ω] {ν : Set Ω → ℝ} {E : Set Ω} (hν : IsMonotone ν)
    (hE : MeasurableSet E) : IsMonotone (SetCapacity.restrict ν E) :=
  ⟨⟨fun _ hA ↦ hν.nonneg (hE.subtype_image hA), by simp [hν.empty]⟩,
    fun _ _ hA hB hAB ↦ hν.mono (hE.subtype_image hA) (hE.subtype_image hB) (image_mono hAB)⟩
end Restrict
end SetCapacity

section BenchmarkWitness
/-- On `Bool` with `SetCapacity.unanimityBoolCapacity`, the Choquet integral of
`({true} : Set Bool).indicator (fun _ ↦ -1)` equals `-1`. -/
theorem choquetIntegral_indicator_neg_one_unanimityBoolCapacity :
    choquetIntegral SetCapacity.unanimityBoolCapacity
      (({true} : Set Bool).indicator fun _ ↦ (-1 : ℝ)) = -1 := by
  rw [choquetIntegral_indicator_const_of_nonpos
    SetCapacity.isMonotone_unanimityBoolCapacity (by norm_num : (-1 : ℝ) ≤ 0)]
  have hcompl_ne : ({true} : Set Bool)ᶜ ≠ Set.univ := fun h ↦ by
    have ht : true ∈ ({true} : Set Bool)ᶜ := h ▸ mem_univ true; simp at ht
  rw [SetCapacity.conjugate_apply, SetCapacity.unanimityBoolCapacity_univ,
    SetCapacity.unanimityBoolCapacity_of_ne_univ hcompl_ne]; norm_num

/-- On the subtype `({true} : Set Bool)` equipped with
`SetCapacity.restrict SetCapacity.unanimityBoolCapacity {true}`, the Choquet integral of the
constant `-1` function equals `0`. -/
theorem choquetIntegral_restrict_neg_one_unanimityBoolCapacity :
    choquetIntegral (SetCapacity.restrict SetCapacity.unanimityBoolCapacity {true})
      (fun _ : ({true} : Set Bool) ↦ (-1 : ℝ)) = 0 := by
  have ht_ne : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
    have hf : false ∈ ({true} : Set Bool) := h ▸ mem_univ false; simp at hf
  rw [(SetCapacity.isMonotone_unanimityBoolCapacity.restrict trivial).choquetIntegral_const (-1),
    SetCapacity.restrict_apply, Subtype.coe_image_univ,
    SetCapacity.unanimityBoolCapacity_of_ne_univ ht_ne, mul_zero]

/-- Concrete witness on `Bool` showing that integrating `E.indicator h` with respect to `ν` does
not generally agree with integrating `x ↦ h x` on `E` with respect to `SetCapacity.restrict ν E`. -/
theorem choquetIntegral_indicator_ne_restrict_unanimityBoolCapacity :
    choquetIntegral SetCapacity.unanimityBoolCapacity
      (({true} : Set Bool).indicator fun _ ↦ (-1 : ℝ)) ≠
    choquetIntegral (SetCapacity.restrict SetCapacity.unanimityBoolCapacity {true})
      (fun _ : ({true} : Set Bool) ↦ (-1 : ℝ)) := by
  rw [choquetIntegral_indicator_neg_one_unanimityBoolCapacity,
    choquetIntegral_restrict_neg_one_unanimityBoolCapacity]; norm_num
end BenchmarkWitness

end MeasureTheory
