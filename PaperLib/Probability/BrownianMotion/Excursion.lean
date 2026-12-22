module

public import PaperLib.Probability.BrownianMotion.ExcursionRegularity

/-!
# Brownian Excursion Regularity, Uniform Interiority, and Canonical Minimizer Index

This module establishes full almost-sure sample-path regularity of `vervaatExcursionMeasure`
on `C(unitInterval, ℝ)`, uniform-interval interior uniqueness, and injectivity of the
Borel-measurable canonical rational-interval minimizer index:

1. **Good excursion paths (`ProbabilityTheory.ae_isGoodExcursionPath_stdBrownianExcursion`)**:
   `vervaatExcursionMeasure`-almost every path satisfies `IsGoodExcursionPath`, vanishing at
   `0` and `1`, staying strictly positive on `(0, 1)`, failing monotonicity and antitonicity on
   every nondegenerate rational subinterval, and taking distinct infima on disjoint closed rational
   intervals in `(0, 1)`.
2. **Uniform-interval interior uniqueness
   (`ProbabilityTheory.ae_interior_min_stdBrownianExcursion`)**:
   for `vervaatExcursionMeasure`-almost every excursion `e` and
   `(unitUniformMeasure.prod unitUniformMeasure)`-almost every `(x, y)`, `min x y < max x y` and
   the infimum on `[min x y, max x y]` is uniquely attained at the interior point
   `intervalArgmin e (min x y) (max x y) ∈ Set.Ioo (min x y) (max x y)`.
3. **Canonical measurable minimizer index (`ProbabilityTheory.ratIntervalPair`,
   `ProbabilityTheory.excursionMinIdx`, `ProbabilityTheory.measurable_excursionMinIdx`,
   `ProbabilityTheory.excursionMinIdx_ne_of_ne`,
   `ProbabilityTheory.excursionMinIdx_injOn_disjoint`,
   `ProbabilityTheory.excursionMinIdx_injOn_strictMono`,
   `ProbabilityTheory.exists_stdBrownianExcursionMeasure_witness`)**:
   Borel-measurable countable rational-interval index separating disjoint-interior intervals with
   strictly interior minimizers, together with a nondegeneracy witness proving
   `vervaatExcursionMeasure ≠ stdBrownianBridgeMeasure`.

## Main declarations

* `ProbabilityTheory.ae_isGoodExcursionPath_stdBrownianExcursion`,
  `ProbabilityTheory.ae_interior_min_stdBrownianExcursion`.
* `ProbabilityTheory.ratIntervalPair`, `ProbabilityTheory.ratIntervalPair_def`,
  `ProbabilityTheory.ratIntervalPair_lt`, `ProbabilityTheory.exists_ratIntervalPair_eq`,
  `ProbabilityTheory.exists_ratIntervalPair_btwn`.
* `ProbabilityTheory.excursionMinIdx`, `ProbabilityTheory.excursionMinIdx_def`,
  `ProbabilityTheory.measurable_excursionMinIdx`, `ProbabilityTheory.excursionMinIdx_ne_of_ne`,
  `ProbabilityTheory.excursionMinIdx_injOn_disjoint`,
  `ProbabilityTheory.excursionMinIdx_injOn_strictMono`,
  `ProbabilityTheory.exists_stdBrownianExcursionMeasure_witness`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section ExcursionRegularityAndIndex

private lemma isCompact_image_Icc (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsCompact (γ '' Set.Icc a b) :=
  isCompact_Icc.image γ.continuous

private lemma sInf_image_Icc_mem (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    sInf (γ '' Set.Icc a b) ∈ γ '' Set.Icc a b :=
  (isCompact_image_Icc γ a b).sInf_mem ((nonempty_Icc.mpr hab).image γ)

private lemma sInf_Icc_eq_of_subset_mem {e : C(unitInterval, ℝ)} {a b u v z : unitInterval}
    (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hzu : u ≤ z) (hzv : z ≤ v)
    (hz_min : e z = sInf (e '' Set.Icc a b)) :
    sInf (e '' Set.Icc u v) = sInf (e '' Set.Icc a b) := by
  refine le_antisymm ?_ ?_
  · rw [← hz_min]
    exact csInf_le (isCompact_image_Icc e u v).bddBelow ⟨z, ⟨hzu, hzv⟩, rfl⟩
  · exact csInf_le_csInf (isCompact_image_Icc e a b).bddBelow
      ((nonempty_Icc.mpr huv).image e) (Set.image_mono (Set.Icc_subset_Icc hau hvb))

private def projRat (q : ℚ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (q : ℝ)

private lemma coe_projRat {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (projRat q : ℝ) = (q : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ) = (q : ℝ)
  rw [Set.coe_projIcc, min_eq_right (by exact_mod_cast hq1), max_eq_right (by exact_mod_cast hq0)]

private lemma projRat_le {p q : ℚ} (hpq : p ≤ q) : projRat p ≤ projRat q :=
  Set.monotone_projIcc zero_le_one (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq)

private lemma projRat_lt {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    projRat p < projRat q := by
  rw [← Subtype.coe_lt_coe, coe_projRat hp0 (hpq.le.trans hq1),
    coe_projRat (hp0.trans hpq.le) hq1]
  exact_mod_cast hpq

private lemma projRat_lt_one {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    projRat q < (1 : unitInterval) :=
  Subtype.coe_lt_coe.mp (by rw [coe_projRat hq0 hq1.le]; change (q : ℝ) < 1; exact_mod_cast hq1)

private lemma symm_projRat_one_sub {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitInterval.symm (projRat (1 - r)) = projRat r := by
  ext
  rw [unitInterval.coe_symm_eq, coe_projRat (sub_nonneg.mpr hr1) (sub_le_self 1 hr0),
    coe_projRat hr0 hr1]
  push_cast; ring

private lemma image_bridgeReverse_Icc (e : C(unitInterval, ℝ)) {p q : ℚ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (bridgeReverse e) '' Set.Icc (projRat (1 - q)) (projRat (1 - p)) =
      e '' Set.Icc (projRat p) (projRat q) := by
  have hsp : unitInterval.symm (projRat (1 - p)) = projRat p :=
    symm_projRat_one_sub hp0 (hpq.trans hq1)
  have hsq : unitInterval.symm (projRat (1 - q)) = projRat q :=
    symm_projRat_one_sub (hp0.trans hpq) hq1
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitInterval.symm t,
      ⟨hsp ▸ unitInterval.symm_le_symm.mpr ht.2, hsq ▸ unitInterval.symm_le_symm.mpr ht.1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, by simp⟩
    · exact unitInterval.symm_symm (projRat (1 - q)) ▸ unitInterval.symm_le_symm.mpr
        (hsq.symm ▸ ht.2)
    · exact unitInterval.symm_symm (projRat (1 - p)) ▸ unitInterval.symm_le_symm.mpr
        (hsp.symm ▸ ht.1)

private lemma isClosed_monotoneOn_Icc (a b : unitInterval) :
    IsClosed {γ : C(unitInterval, ℝ) | MonotoneOn γ (Set.Icc a b)} := by
  have heq : {γ : C(unitInterval, ℝ) | MonotoneOn γ (Set.Icc a b)} =
      ⋂ u ∈ Set.Icc a b, ⋂ v ∈ Set.Icc a b, ⋂ _ : u ≤ v,
        {γ : C(unitInterval, ℝ) | γ u ≤ γ v} := by
    ext γ; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ hu _ hv huv ↦ h hu hv huv, fun h _ hu _ hv huv ↦ h _ hu _ hv huv⟩
  rw [heq]
  exact isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval_const u) (continuous_eval_const v)

private lemma isClosed_antitoneOn_Icc (a b : unitInterval) :
    IsClosed {γ : C(unitInterval, ℝ) | AntitoneOn γ (Set.Icc a b)} := by
  have heq : {γ : C(unitInterval, ℝ) | AntitoneOn γ (Set.Icc a b)} =
      ⋂ u ∈ Set.Icc a b, ⋂ v ∈ Set.Icc a b, ⋂ _ : u ≤ v,
        {γ : C(unitInterval, ℝ) | γ v ≤ γ u} := by
    ext γ; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ hu _ hv huv ↦ h hu hv huv, fun h _ hu _ hv huv ↦ h _ hu _ hv huv⟩
  rw [heq]
  exact isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval_const v) (continuous_eval_const u)

private lemma vervaatTransform_eq_sub_of_le {γ : C(unitInterval, ℝ)} (h0 : γ 0 = 0)
    (h1 : γ 1 = 0) {t w : unitInterval} (hle : (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1)
    (hw : (w : ℝ) = (unitIntervalArgmin γ : ℝ) + (t : ℝ)) :
    vervaatTransform γ t = γ w - γ (unitIntervalArgmin γ) := by
  have hpin : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
  have hτ : unitIntervalArgmin (vervaatPin γ) = unitIntervalArgmin γ :=
    congrArg unitIntervalArgmin hpin
  have hp_app : ∀ u, vervaatPin γ u = γ u := fun u ↦ congrArg (fun f ↦ f u) hpin
  have hle' : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by simpa only [hτ] using hle
  rw [vervaatTransform_apply, dite_eq_left_of_eq_true (eq_true hle'), hp_app, hp_app]
  have harg : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
      add_nonneg (unitIntervalArgmin
          (vervaatPin γ)).property.1 t.property.1, hle'⟩ : unitInterval) = w := by
    ext; simpa only [hτ] using hw.symm
  rw [harg, hτ]

private lemma vervaatTransform_eq_sub_of_gt {γ : C(unitInterval, ℝ)} (h0 : γ 0 = 0)
    (h1 : γ 1 = 0) {t w : unitInterval} (hgt : ¬ (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1)
    (hw : (w : ℝ) = (unitIntervalArgmin γ : ℝ) + (t : ℝ) - 1) :
    vervaatTransform γ t = γ w - γ (unitIntervalArgmin γ) := by
  have hpin : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
  have hτ : unitIntervalArgmin (vervaatPin γ) = unitIntervalArgmin γ :=
    congrArg unitIntervalArgmin hpin
  have hp_app : ∀ u, vervaatPin γ u = γ u := fun u ↦ congrArg (fun f ↦ f u) hpin
  have hgt' : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by
    simpa only [hτ] using hgt
  rw [vervaatTransform_apply, dite_eq_right_of_eq_false (eq_false hgt'), hp_app, hp_app]
  have harg : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
      sub_nonneg.mpr (not_le.mp hgt').le,
      by linarith [(unitIntervalArgmin
          (vervaatPin γ)).property.2, t.property.2]⟩ : unitInterval) = w := by
    ext; simpa only [hτ] using hw.symm
  rw [harg, hτ]

private lemma ae_pos_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      e 0 = 0 ∧ e 1 = 0 ∧ ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t := by
  let aN : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one (1 / ((n : ℝ) + 3))
  let bN : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one (1 - 1 / ((n : ℝ) + 3))
  have haN_le (n : ℕ) : aN n ≤ bN n := Set.monotone_projIcc zero_le_one (by
    have h : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    linarith)
  have hmeas_pos : MeasurableSet {e : C(unitInterval, ℝ) |
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t} := by
    have heq : {e : C(unitInterval, ℝ) | ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t} =
        ⋂ n : ℕ, {e : C(unitInterval, ℝ) | 0 < sInf (e '' Set.Icc (aN n) (bN n))} := by
      ext e; simp only [mem_ofPred_eq, mem_iInter]; constructor
      · intro h n
        obtain ⟨t, ht, hmin⟩ := sInf_image_Icc_mem e (haN_le n)
        have h13 : 1 / ((n : ℝ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        have ha_pos : (0 : ℝ) < (aN n : ℝ) := by
          change (0 : ℝ) < (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ)
          rw [Set.coe_projIcc, min_eq_right h13, max_eq_right (by positivity)]; positivity
        have hb_lt : (bN n : ℝ) < 1 := by
          change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) < 1
          rw [Set.coe_projIcc,
            min_eq_right (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]),
            max_eq_right (by linarith)]
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
        rw [← hmin]; exact h t ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt⟩
      · intro h t ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.mpr ht.2))
        have hn' : 1 / ((n : ℝ) + 3) < min (t : ℝ) (1 - (t : ℝ)) :=
          (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
        have h13 : 1 / ((n : ℝ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        have ha_le : (aN n : ℝ) ≤ (t : ℝ) := by
          change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) ≤ (t : ℝ)
          rw [Set.coe_projIcc, min_eq_right h13, max_eq_right (by positivity)]
          exact (hn'.trans_le (min_le_left _ _)).le
        have hb_ge : (t : ℝ) ≤ (bN n : ℝ) := by
          change (t : ℝ) ≤ (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ)
          rw [Set.coe_projIcc,
            min_eq_right (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]),
            max_eq_right (by linarith)]
          linarith [hn'.trans_le (min_le_right _ _)]
        exact (h n).trans_le (csInf_le (isCompact_image_Icc e _ _).bddBelow
          ⟨t, ⟨ha_le, hb_ge⟩, rfl⟩)
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (isOpen_lt continuous_const (sInf_Icc_continuousOn.comp_continuous
        (continuous_id.prodMk (continuous_const : Continuous fun _ : C(unitInterval, ℝ) ↦
          (aN n, bN n))) fun _ ↦ haN_le n)).measurableSet
  have hmeas_all : MeasurableSet {e : C(unitInterval, ℝ) |
      e 0 = 0 ∧ e 1 = 0 ∧ ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet.inter
      ((isClosed_eq (continuous_eval_const 1) continuous_const).measurableSet.inter hmeas_pos)
  rw [coe_vervaatExcursionMeasure,
    ae_map_iff measurable_vervaatTransform.aemeasurable hmeas_all]
  filter_upwards [ae_eval_zero_one_stdBrownianBridge,
    ae_unique_globalArgmin_stdBrownianBridge] with γ ⟨h0, h1⟩ ⟨_, huniq⟩
  refine ⟨vervaatTransform_zero γ, vervaatTransform_one γ, fun t ht ↦ ?_⟩
  refine vervaatTransform_pos_of_unique_globalArgmin (fun u hu ↦ ?_) ht
  rw [vervaatPin_eq_self h0 h1, apply_globalArgmin_eq_sInf γ] at hu
  rw [vervaatPin_eq_self h0 h1]
  exact huniq u hu

private lemma ae_nowhere_monotone_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ (p q : ℚ), 0 ≤ p → p < q → q ≤ 1 →
        ¬ MonotoneOn e (Set.Icc (projRat p) (projRat q)) ∧
        ¬ AntitoneOn e (Set.Icc (projRat p) (projRat q)) := by
  let Q := {r : ℚ × ℚ // 0 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ 1}
  have hsingle : ∀ r : Q, ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ¬ MonotoneOn e (Set.Icc (projRat r.val.1) (projRat r.val.2)) ∧
      ¬ AntitoneOn e (Set.Icc (projRat r.val.1) (projRat r.val.2)) :=
          fun ⟨⟨p, q⟩, hp0, hpq, hq1⟩ ↦ by
    dsimp only at hp0 hpq hq1 ⊢
    have hmeas_pq : MeasurableSet {e : C(unitInterval, ℝ) |
        ¬ MonotoneOn e (Set.Icc (projRat p) (projRat q)) ∧
        ¬ AntitoneOn e (Set.Icc (projRat p) (projRat q))} :=
      (isClosed_monotoneOn_Icc _ _).measurableSet.compl.inter
        (isClosed_antitoneOn_Icc _ _).measurableSet.compl
    rw [coe_vervaatExcursionMeasure,
      ae_map_iff measurable_vervaatTransform.aemeasurable hmeas_pq]
    filter_upwards [ae_eval_zero_one_stdBrownianBridge,
      ae_unique_globalArgmin_stdBrownianBridge,
      ae_nowhere_monotone_stdBrownianBridge] with γ ⟨h0, h1⟩ ⟨hτ_Ioo, _⟩ hnowhere
    have hp_coe : (projRat p : ℝ) = (p : ℝ) := coe_projRat hp0 (hpq.le.trans hq1)
    have hq_coe : (projRat q : ℝ) = (q : ℝ) := coe_projRat (hp0.trans hpq.le) hq1
    let τ : ℝ := (unitIntervalArgmin γ : ℝ)
    have hτ_pos : 0 < τ := hτ_Ioo.1
    have hτ_lt1 : τ < 1 := hτ_Ioo.2
    have hfrom_sub : ∀ (u₁ v₁ : ℚ), 0 ≤ u₁ → u₁ < v₁ → v₁ ≤ 1 → (shift : ℝ) →
        (∀ w ∈ Set.Icc (projRat u₁) (projRat v₁),
          ∃ t ∈ Set.Icc (projRat p) (projRat q),
            (t : ℝ) = (w : ℝ) - shift ∧ vervaatTransform γ t = γ w - γ (unitIntervalArgmin γ)) →
        ¬ MonotoneOn (vervaatTransform γ) (Set.Icc (projRat p) (projRat q)) ∧
        ¬ AntitoneOn (vervaatTransform γ) (Set.Icc (projRat p) (projRat q)) :=
      fun u₁ v₁ hu₁ huv₁ hv₁ shift hmap ↦ by
        obtain ⟨hnm, hna⟩ := hnowhere u₁ v₁ hu₁ huv₁ hv₁
        refine ⟨fun hm ↦ hnm fun x hx y hy hxy ↦ ?_, fun ha ↦ hna fun x hx y hy hxy ↦ ?_⟩
        · obtain ⟨tx, htx, htxR, hvx⟩ := hmap x hx
          obtain ⟨ty, hty, htyR, hvy⟩ := hmap y hy
          have hle := hm htx hty (Subtype.coe_le_coe.mp (by linarith [Subtype.coe_le_coe.mpr hxy]))
          linarith
        · obtain ⟨tx, htx, htxR, hvx⟩ := hmap x hx
          obtain ⟨ty, hty, htyR, hvy⟩ := hmap y hy
          have hle := ha htx hty (Subtype.coe_le_coe.mp (by linarith [Subtype.coe_le_coe.mpr hxy]))
          linarith
    have hpR0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    have hqR1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
    have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    rcases lt_or_ge (p : ℝ) (1 - τ) with hlt | hge
    · obtain ⟨s, hps, hs_lt⟩ := exists_rat_btwn (lt_min hpqR hlt)
      have hs_q : (s : ℝ) < (q : ℝ) := hs_lt.trans_le (min_le_left _ _)
      have hs_1τ : (s : ℝ) < 1 - τ := hs_lt.trans_le (min_le_right _ _)
      obtain ⟨u₁, hu_gt, hu_lt⟩ := exists_rat_btwn (show τ + (p : ℝ) < τ + (s : ℝ) by linarith)
      obtain ⟨v₁, hv_gt, hv_lt⟩ := exists_rat_btwn hu_lt
      have hu0 : 0 ≤ u₁ := (Rat.cast_nonneg (K := ℝ)).mp (by linarith)
      have hv1 : v₁ ≤ 1 := (Rat.cast_le (K := ℝ)).mp
        ((show (v₁ : ℝ) ≤ 1 by linarith).trans_eq Rat.cast_one.symm)
      have huv1 : u₁ < v₁ := (Rat.cast_lt (K := ℝ)).mp hv_gt
      refine hfrom_sub u₁ v₁ hu0 huv1 hv1 τ fun w hw ↦ ?_
      have hw_coe : (u₁ : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (v₁ : ℝ) := by
        rw [← coe_projRat hu0 (huv1.le.trans hv1), ← coe_projRat (hu0.trans huv1.le) hv1]
        exact ⟨hw.1, hw.2⟩
      let t : unitInterval := ⟨(w : ℝ) - τ, by linarith, by linarith⟩
      have ht_mem : t ∈ Set.Icc (projRat p) (projRat q) :=
        ⟨Subtype.coe_le_coe.mp (by rw [hp_coe]; change (p : ℝ) ≤ (w : ℝ) - τ; linarith),
         Subtype.coe_le_coe.mp (by rw [hq_coe]; change (w : ℝ) - τ ≤ (q : ℝ); linarith)⟩
      have hle1 : (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1 := by
        change τ + ((w : ℝ) - τ) ≤ 1; linarith [w.property.2]
      exact ⟨t, ht_mem, rfl,
        vervaatTransform_eq_sub_of_le h0 h1 hle1 (by change (w : ℝ) = τ + ((w : ℝ) - τ); ring)⟩
    · obtain ⟨u₁, hu_gt, hu_lt⟩ := exists_rat_btwn
        (show τ + (p : ℝ) - 1 < τ + (q : ℝ) - 1 by linarith)
      obtain ⟨v₁, hv_gt, hv_lt⟩ := exists_rat_btwn hu_lt
      have hu0 : 0 ≤ u₁ := (Rat.cast_nonneg (K := ℝ)).mp (by linarith)
      have hv1 : v₁ ≤ 1 := (Rat.cast_le (K := ℝ)).mp
        ((show (v₁ : ℝ) ≤ 1 by linarith).trans_eq Rat.cast_one.symm)
      have huv1 : u₁ < v₁ := (Rat.cast_lt (K := ℝ)).mp hv_gt
      refine hfrom_sub u₁ v₁ hu0 huv1 hv1 (τ - 1) fun w hw ↦ ?_
      have hw_coe : (u₁ : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (v₁ : ℝ) := by
        rw [← coe_projRat hu0 (huv1.le.trans hv1), ← coe_projRat (hu0.trans huv1.le) hv1]
        exact ⟨hw.1, hw.2⟩
      let t : unitInterval := ⟨(w : ℝ) - (τ - 1), by linarith, by linarith⟩
      have ht_mem : t ∈ Set.Icc (projRat p) (projRat q) :=
        ⟨Subtype.coe_le_coe.mp (by rw [hp_coe]; change (p : ℝ) ≤ (w : ℝ) - (τ - 1); linarith),
         Subtype.coe_le_coe.mp (by rw [hq_coe]; change (w : ℝ) - (τ - 1) ≤ (q : ℝ); linarith)⟩
      have hnot : ¬ (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1 := by
        change ¬ τ + ((w : ℝ) - (τ - 1)) ≤ 1; linarith [w.property.1]
      exact ⟨t, ht_mem, rfl,
        vervaatTransform_eq_sub_of_gt h0 h1 hnot
          (by change (w : ℝ) = τ + ((w : ℝ) - (τ - 1)) - 1; ring)⟩
  filter_upwards [ae_all_iff.mpr hsingle] with e he p q hp0 hpq hq1
  exact he ⟨(p, q), hp0, hpq, hq1⟩

private lemma ae_interior_rat_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ (p q : ℚ), 0 < p → p < q → q < 1 →
        sInf (e '' Set.Icc (projRat p) (projRat q)) < e (projRat p) ∧
        sInf (e '' Set.Icc (projRat p) (projRat q)) < e (projRat q) := by
  let Q := {r : ℚ × ℚ // 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < 1}
  have hsingle : ∀ r : Q, ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      sInf (e '' Set.Icc (projRat r.val.1) (projRat r.val.2)) < e (projRat r.val.1) ∧
      sInf (e '' Set.Icc (projRat r.val.1) (projRat r.val.2)) < e (projRat r.val.2) :=
    fun ⟨⟨p, q⟩, hp0, hpq, hq1⟩ ↦ by
      dsimp only at hp0 hpq hq1 ⊢
      have hL := ae_not_min_at_rat_left_stdBrownianExcursion hp0 hpq hq1
      have hR_rev : ∀ᵐ (e : C(unitInterval, ℝ))
          ∂((vervaatExcursionMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse),
          sInf (e '' Set.Icc (projRat (1 - q)) (projRat (1 - p))) < e (projRat (1 - q)) := by
        rw [stdBrownianExcursionMeasure_map_bridgeReverse]
        exact ae_not_min_at_rat_left_stdBrownianExcursion (sub_pos.mpr hq1)
          (sub_lt_sub_left hpq 1) (sub_lt_self 1 hp0)
      filter_upwards [hL, ae_of_ae_map continuous_bridgeReverse.measurable.aemeasurable hR_rev]
        with e heL heR
      rw [image_bridgeReverse_Icc e hp0.le hpq.le hq1.le, bridgeReverse_apply,
        symm_projRat_one_sub (hp0.le.trans hpq.le) hq1.le] at heR
      exact ⟨heL, heR⟩
  filter_upwards [ae_all_iff.mpr hsingle] with e he p q hp0 hpq hq1
  exact he ⟨(p, q), hp0, hpq, hq1⟩

private lemma ae_distinct_rat_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ (p₁ q₁ p₂ q₂ : ℚ), 0 < p₁ → p₁ ≤ q₁ → q₁ < p₂ → p₂ ≤ q₂ → q₂ < 1 →
        sInf (e '' Set.Icc (projRat p₁) (projRat q₁)) ≠
          sInf (e '' Set.Icc (projRat p₂) (projRat q₂)) := by
  let Q := {q : (ℚ × ℚ) × (ℚ × ℚ) // 0 < q.1.1 ∧ q.1.1 ≤ q.1.2 ∧ q.1.2 < q.2.1 ∧
    q.2.1 ≤ q.2.2 ∧ q.2.2 < 1}
  have hsingle_b : ∀ r : Q, ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      sInf (γ '' Set.Icc (projRat r.val.1.1) (projRat r.val.1.2)) ≠
        sInf (γ '' Set.Icc (projRat r.val.2.1) (projRat r.val.2.2)) :=
    fun ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, hu₁, huv₁, h12, huv₂, hv₂⟩ ↦ by
      dsimp only at hu₁ huv₁ h12 huv₂ hv₂ ⊢
      exact ae_distinct_interval_min_stdBrownianBridge
        (Subtype.coe_lt_coe.mp (by
          rw [coe_projRat hu₁.le (huv₁.trans (h12.le.trans (huv₂.trans hv₂.le)))]
          change (0 : ℝ) < (u₁ : ℝ); exact_mod_cast hu₁))
        (projRat_le huv₁)
        (projRat_lt (hu₁.le.trans huv₁) h12 (huv₂.trans hv₂.le))
        (projRat_le huv₂)
        (projRat_lt_one (hu₁.le.trans (huv₁.trans (h12.le.trans huv₂))) hv₂)
  have hae_bridge_dist : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ (u₁ v₁ u₂ v₂ : ℚ), 0 < u₁ → u₁ ≤ v₁ → v₁ < u₂ → u₂ ≤ v₂ → v₂ < 1 →
        sInf (γ '' Set.Icc (projRat u₁) (projRat v₁)) ≠
          sInf (γ '' Set.Icc (projRat u₂) (projRat v₂)) := by
    filter_upwards [ae_all_iff.mpr hsingle_b] with γ hγ u₁ v₁ u₂ v₂ hu₁ huv₁ h12 huv₂ hv₂
    exact hγ ⟨((u₁, v₁), (u₂, v₂)), hu₁, huv₁, h12, huv₂, hv₂⟩
  have hsingle : ∀ r : Q, ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      sInf (e '' Set.Icc (projRat r.val.1.1) (projRat r.val.1.2)) ≠
        sInf (e '' Set.Icc (projRat r.val.2.1) (projRat r.val.2.2)) :=
    fun ⟨⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩, hp₁, hpq₁, h12, hpq₂, hq₂⟩ ↦ by
      dsimp only at hp₁ hpq₁ h12 hpq₂ hq₂ ⊢
      rcases eq_or_lt_of_le hpq₁ with rfl | hpq₁'
      · have he := ae_singleton_ne_interval_min_stdBrownianExcursion hp₁ h12 hpq₂ hq₂
        change ∀ᵐ (e : C(unitInterval, ℝ))
          ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
          e (projRat p₁) ≠ sInf (e '' Set.Icc (projRat p₂) (projRat q₂)) at he
        simpa only [Set.Icc_self, Set.image_singleton, csInf_singleton] using he
      · rcases eq_or_lt_of_le hpq₂ with rfl | hpq₂'
        · have hrev : ∀ᵐ (e : C(unitInterval, ℝ))
              ∂((vervaatExcursionMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse),
              e (projRat (1 - p₂)) ≠
                sInf (e '' Set.Icc (projRat (1 - q₁)) (projRat (1 - p₁))) := by
            rw [stdBrownianExcursionMeasure_map_bridgeReverse]
            exact ae_singleton_ne_interval_min_stdBrownianExcursion (sub_pos.mpr hq₂)
              (sub_lt_sub_left h12 1) (sub_le_sub_left hpq₁'.le 1) (sub_lt_self 1 hp₁)
          filter_upwards [ae_of_ae_map continuous_bridgeReverse.measurable.aemeasurable hrev]
            with e he
          rw [image_bridgeReverse_Icc e hp₁.le hpq₁'.le (h12.le.trans hq₂.le), bridgeReverse_apply,
            symm_projRat_one_sub (hp₁.le.trans (hpq₁'.le.trans h12.le)) hq₂.le] at he
          simpa only [Set.Icc_self, Set.image_singleton, csInf_singleton] using he.symm
        · have hle1 : projRat p₁ ≤ projRat q₁ :=
            (projRat_lt hp₁.le hpq₁' (h12.le.trans (hpq₂'.le.trans hq₂.le))).le
          have hle2 : projRat p₂ ≤ projRat q₂ :=
            (projRat_lt (hp₁.le.trans (hpq₁'.le.trans h12.le)) hpq₂' hq₂.le).le
          have hc1 : Continuous (fun e : C(unitInterval, ℝ) ↦
              sInf (e '' Set.Icc (projRat p₁) (projRat q₁))) :=
            sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
              Continuous fun _ : C(unitInterval, ℝ) ↦ (projRat p₁, projRat q₁))) fun _ ↦ hle1
          have hc2 : Continuous (fun e : C(unitInterval, ℝ) ↦
              sInf (e '' Set.Icc (projRat p₂) (projRat q₂))) :=
            sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
              Continuous fun _ : C(unitInterval, ℝ) ↦ (projRat p₂, projRat q₂))) fun _ ↦ hle2
          have hmeas_ne : MeasurableSet {e : C(unitInterval, ℝ) |
              sInf (e '' Set.Icc (projRat p₁) (projRat q₁)) ≠
                sInf (e '' Set.Icc (projRat p₂) (projRat q₂))} :=
            (isClosed_eq hc1 hc2).measurableSet.compl
          rw [coe_vervaatExcursionMeasure,
            ae_map_iff measurable_vervaatTransform.aemeasurable hmeas_ne]
          have hae_int_pull := ae_of_ae_map measurable_vervaatTransform.aemeasurable
            ae_interior_rat_stdBrownianExcursion
          filter_upwards [ae_eval_zero_one_stdBrownianBridge,
            ae_unique_globalArgmin_stdBrownianBridge,
            ae_near_zero_and_one_neg_stdBrownianBridge, hae_bridge_dist, hae_int_pull] with
            γ ⟨h0, h1⟩ ⟨hτ_Ioo, _⟩ hnear hdist_γ hint_e
          let e := vervaatTransform γ
          obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := sInf_image_Icc_mem e hle1
          obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := sInf_image_Icc_mem e hle2
          obtain ⟨hL1, hR1⟩ := hint_e p₁ q₁ hp₁ hpq₁' (h12.trans (hpq₂'.trans hq₂))
          obtain ⟨hL2, hR2⟩ := hint_e p₂ q₂ (hp₁.trans (hpq₁'.trans h12)) hpq₂' hq₂
          have hm₁_Ioo : m₁ ∈ Set.Ioo (projRat p₁) (projRat q₁) :=
            ⟨lt_of_le_of_ne hm₁_mem.1 fun heq ↦ (hm₁_min ▸ hL1).ne (congrArg e heq.symm),
             lt_of_le_of_ne hm₁_mem.2 fun heq ↦ (hm₁_min ▸ hR1).ne (congrArg e heq)⟩
          have hm₂_Ioo : m₂ ∈ Set.Ioo (projRat p₂) (projRat q₂) :=
            ⟨lt_of_le_of_ne hm₂_mem.1 fun heq ↦ (hm₂_min ▸ hL2).ne (congrArg e heq.symm),
             lt_of_le_of_ne hm₂_mem.2 fun heq ↦ (hm₂_min ▸ hR2).ne (congrArg e heq)⟩
          obtain ⟨h_right, _⟩ := exists_vervaatTransform_lt_symm_globalArgmin h0 h1 hnear
          have hm₁_ne : m₁ ≠ unitInterval.symm (unitIntervalArgmin γ) := fun heq ↦ by
            obtain ⟨t, ht, hlt⟩ := h_right (projRat q₁) (heq ▸ hm₁_Ioo.2)
            have hmem : t ∈ Set.Icc (projRat p₁) (projRat q₁) :=
              ⟨(heq ▸ hm₁_mem.1).trans ht.1.le, ht.2⟩
            exact hlt.not_ge (heq ▸ hm₁_min ▸
              csInf_le (isCompact_image_Icc e _ _).bddBelow ⟨t, hmem, rfl⟩)
          have hm₂_ne : m₂ ≠ unitInterval.symm (unitIntervalArgmin γ) := fun heq ↦ by
            obtain ⟨t, ht, hlt⟩ := h_right (projRat q₂) (heq ▸ hm₂_Ioo.2)
            have hmem : t ∈ Set.Icc (projRat p₂) (projRat q₂) :=
              ⟨(heq ▸ hm₂_mem.1).trans ht.1.le, ht.2⟩
            exact hlt.not_ge (heq ▸ hm₂_min ▸
              csInf_le (isCompact_image_Icc e _ _).bddBelow ⟨t, hmem, rfl⟩)
          let τ : ℝ := (unitIntervalArgmin γ : ℝ)
          have hτ_posR : 0 < τ := Subtype.coe_lt_coe.mpr hτ_Ioo.1
          have hτ_lt1R : τ < 1 := Subtype.coe_lt_coe.mpr hτ_Ioo.2
          let θ (m : unitInterval) : ℝ :=
            if τ + (m : ℝ) ≤ 1 then τ + (m : ℝ) else τ + (m : ℝ) - 1
          have hpick_sub : ∀ {A B c : ℝ}, 0 ≤ A → A < c → c < B → B ≤ 1 →
              ∃ u v : ℚ, 0 < u ∧ u < v ∧ v < 1 ∧ c ∈ Set.Ioo (u : ℝ) v ∧
                A < (u : ℝ) ∧ (v : ℝ) < B := fun {A B c} hA hAc hcB hB ↦ by
            obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn hAc
            obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn hcB
            exact ⟨u, v, (Rat.cast_pos (K := ℝ)).mp (hA.trans_lt hu1),
              (Rat.cast_lt (K := ℝ)).mp (hu2.trans hv1),
              (Rat.cast_lt (K := ℝ)).mp ((hv2.trans_le hB).trans_eq Rat.cast_one.symm),
              ⟨hu2, hv1⟩, hu1, hv2⟩
          have hθ_mem : ∀ {m a b : unitInterval}, m ∈ Set.Ioo a b →
              m ≠ unitInterval.symm (unitIntervalArgmin γ) →
              ∃ u v : ℚ, 0 < u ∧ u < v ∧ v < 1 ∧ θ m ∈ Set.Ioo (u : ℝ) v ∧
                (∀ w ∈ Set.Icc (projRat u) (projRat v),
                  ∃ t ∈ Set.Icc a b, e t = γ w - γ (unitIntervalArgmin γ)) ∧
                (∃ w₀ ∈ Set.Icc (projRat u) (projRat v),
                  (w₀ : ℝ) = θ m ∧ e m = γ w₀ - γ (unitIntervalArgmin γ)) := by
            intro m a b hm hne
            have hm_neR : (m : ℝ) ≠ 1 - τ := fun heq ↦
              hne (Subtype.ext (by rw [unitInterval.coe_symm_eq]; exact heq))
            rcases lt_or_gt_of_ne hm_neR with hm_lt | hm_gt
            · have hθ_eq : θ m = τ + (m : ℝ) := by
                simp only [θ, show τ + (m : ℝ) ≤ 1 by linarith, ↓reduceIte]
              have hA : max (τ + (a : ℝ)) 0 < θ m := by
                rw [hθ_eq]; exact max_lt (by linarith [show (a : ℝ) < m from hm.1])
                  (by linarith [hτ_posR, m.property.1])
              have hB : θ m < min (τ + (b : ℝ)) 1 := by
                rw [hθ_eq]; exact lt_min (by linarith [show (m : ℝ) < b from hm.2]) (by linarith)
              obtain ⟨u, v, hu0, huv, hv1', hθuv, hu1, hv2⟩ :=
                hpick_sub (le_max_right _ _) hA hB (min_le_right _ _)
              refine ⟨u, v, hu0, huv, hv1', hθuv, fun w hw ↦ ?_,
                ⟨⟨θ m, (le_max_right _ _).trans hA.le, hB.le.trans (min_le_right _ _)⟩, ?_⟩⟩
              · have hw_coe : (u : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (v : ℝ) := by
                  rw [← coe_projRat hu0.le (huv.le.trans hv1'.le),
                    ← coe_projRat (hu0.le.trans huv.le) hv1'.le]
                  exact ⟨hw.1, hw.2⟩
                let t : unitInterval := ⟨(w : ℝ) - τ,
                  by linarith [(le_max_left (τ + (a : ℝ)) 0).trans_lt hu1, a.property.1],
                  by linarith [hv2.trans_le (min_le_left (τ + (b : ℝ)) 1), b.property.2]⟩
                have ht_mem : t ∈ Set.Icc a b :=
                  ⟨Subtype.coe_le_coe.mp (by
                    change (a : ℝ) ≤ (w : ℝ) - τ
                    linarith [(le_max_left (τ + (a : ℝ)) 0).trans_lt hu1]),
                   Subtype.coe_le_coe.mp (by
                    change (w : ℝ) - τ ≤ (b : ℝ)
                    linarith [hv2.trans_le (min_le_left (τ + (b : ℝ)) 1)])⟩
                have hle_t : (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1 := by
                  change τ + ((w : ℝ) - τ) ≤ 1; linarith [w.property.2]
                exact ⟨t, ht_mem, vervaatTransform_eq_sub_of_le h0 h1 hle_t
                  (by change (w : ℝ) = τ + ((w : ℝ) - τ); ring)⟩
              · refine ⟨⟨Subtype.coe_le_coe.mp (by
                    rw [coe_projRat hu0.le (huv.le.trans hv1'.le)]; exact hθuv.1.le),
                  Subtype.coe_le_coe.mp (by
                    rw [coe_projRat (hu0.le.trans huv.le) hv1'.le]; exact hθuv.2.le)⟩, rfl, ?_⟩
                exact vervaatTransform_eq_sub_of_le h0 h1 (by change τ + (m : ℝ) ≤ 1; linarith)
                  (by dsimp only [τ]; rw [hθ_eq])
            · have hnot : ¬ τ + (m : ℝ) ≤ 1 := by linarith
              have hθ_eq : θ m = τ + (m : ℝ) - 1 := by simp only [θ, hnot, ↓reduceIte]
              have hA : max (τ + (a : ℝ) - 1) 0 < θ m := by
                rw [hθ_eq]; exact max_lt (by linarith [show (a : ℝ) < m from hm.1]) (by linarith)
              have hB : θ m < min (τ + (b : ℝ) - 1) 1 := by
                rw [hθ_eq]; exact lt_min (by linarith [show (m : ℝ) < b from hm.2])
                  (by linarith [hτ_lt1R, m.property.2])
              obtain ⟨u, v, hu0, huv, hv1', hθuv, hu1, hv2⟩ :=
                hpick_sub (le_max_right _ _) hA hB (min_le_right _ _)
              refine ⟨u, v, hu0, huv, hv1', hθuv, fun w hw ↦ ?_,
                ⟨⟨θ m, (le_max_right _ _).trans hA.le, hB.le.trans (min_le_right _ _)⟩, ?_⟩⟩
              · have hw_coe : (u : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (v : ℝ) := by
                  rw [← coe_projRat hu0.le (huv.le.trans hv1'.le),
                    ← coe_projRat (hu0.le.trans huv.le) hv1'.le]
                  exact ⟨hw.1, hw.2⟩
                let t : unitInterval := ⟨(w : ℝ) + 1 - τ,
                  by linarith [(le_max_left (τ + (a : ℝ) - 1) 0).trans_lt hu1, a.property.1],
                  by linarith [hv2.trans_le (min_le_left (τ + (b : ℝ) - 1) 1), b.property.2]⟩
                have ht_mem : t ∈ Set.Icc a b :=
                  ⟨Subtype.coe_le_coe.mp (by
                    change (a : ℝ) ≤ (w : ℝ) + 1 - τ
                    linarith [(le_max_left (τ + (a : ℝ) - 1) 0).trans_lt hu1]),
                   Subtype.coe_le_coe.mp (by
                    change (w : ℝ) + 1 - τ ≤ (b : ℝ)
                    linarith [hv2.trans_le (min_le_left (τ + (b : ℝ) - 1) 1)])⟩
                have hnot_t : ¬ (unitIntervalArgmin γ : ℝ) + (t : ℝ) ≤ 1 := by
                  change ¬ τ + ((w : ℝ) + 1 - τ) ≤ 1
                  linarith [(le_max_right (τ + (a : ℝ) - 1) 0).trans_lt hu1]
                exact ⟨t, ht_mem, vervaatTransform_eq_sub_of_gt h0 h1 hnot_t
                  (by change (w : ℝ) = τ + ((w : ℝ) + 1 - τ) - 1; ring)⟩
              · refine ⟨⟨Subtype.coe_le_coe.mp (by
                    rw [coe_projRat hu0.le (huv.le.trans hv1'.le)]; exact hθuv.1.le),
                  Subtype.coe_le_coe.mp (by
                    rw [coe_projRat (hu0.le.trans huv.le) hv1'.le]; exact hθuv.2.le)⟩, rfl, ?_⟩
                exact vervaatTransform_eq_sub_of_gt h0 h1 hnot (by dsimp only [τ]; rw [hθ_eq])
          obtain ⟨u₁, v₁, hu₁, huv₁, hv₁, hθ₁, hmap₁, w₁₀, hw₁₀, hw₁₀_coe, hew₁⟩ :=
            hθ_mem hm₁_Ioo hm₁_ne
          obtain ⟨u₂, v₂, hu₂, huv₂, hv₂, hθ₂, hmap₂, w₂₀, hw₂₀, hw₂₀_coe, hew₂⟩ :=
            hθ_mem hm₂_Ioo hm₂_ne
          have hθ_ne : θ m₁ ≠ θ m₂ := fun heq ↦ by
            have hm12 : (m₁ : ℝ) < (m₂ : ℝ) :=
              hm₁_mem.2.trans_lt (lt_of_lt_of_le (projRat_lt (hp₁.le.trans hpq₁'.le) h12
                (hpq₂'.le.trans hq₂.le)) hm₂_mem.1)
            have hm1_pos : (0 : ℝ) < (m₁ : ℝ) :=
              lt_of_lt_of_le (by
                rw [coe_projRat hp₁.le (hpq₁'.le.trans (h12.le.trans (hpq₂'.le.trans hq₂.le)))]
                exact_mod_cast hp₁) hm₁_mem.1
            have hm2_lt1 : (m₂ : ℝ) < 1 :=
              lt_of_le_of_lt hm₂_mem.2 (by
                rw [coe_projRat (hp₁.le.trans (hpq₁'.le.trans (h12.le.trans hpq₂'.le))) hq₂.le]
                exact_mod_cast hq₂)
            simp only [θ] at heq
            split_ifs at heq <;> linarith
          have hshrink : ∀ {u v : ℚ} {c d : ℝ}, 0 < u → u < v → v < 1 → c ∈ Set.Ioo (u : ℝ) v →
              c ≠ d → ∃ u' v' : ℚ, u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧ c ∈ Set.Ioo (u' : ℝ) v' ∧
                (v' : ℝ) - u' < |c - d| / 2 := fun {u v c d} hu huv hv hc hcd ↦ by
            have hpos : 0 < |c - d| / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hcd)) (by norm_num)
            obtain ⟨u', hu'1, hu'2⟩ := exists_rat_btwn (max_lt hc.1 (sub_lt_self c hpos))
            obtain ⟨v', hv'1, hv'2⟩ := exists_rat_btwn (lt_min hc.2 (lt_add_of_pos_right c hpos))
            exact ⟨u', v', (Rat.cast_le (K := ℝ)).mp ((le_max_left _ _).trans hu'1.le),
              (Rat.cast_lt (K := ℝ)).mp (hu'2.trans hv'1),
              (Rat.cast_le (K := ℝ)).mp (hv'2.le.trans (min_le_left _ _)), ⟨hu'2, hv'1⟩,
              by linarith [hu'1.trans_le' (le_max_right _ _), hv'2.trans_le (min_le_right _ _)]⟩
          obtain ⟨u₁', v₁', hu₁'le, huv₁', hv₁'le, hθ₁', hd₁⟩ := hshrink hu₁ huv₁ hv₁ hθ₁ hθ_ne
          obtain ⟨u₂', v₂', hu₂'le, huv₂', hv₂'le, hθ₂', hd₂⟩ := hshrink hu₂ huv₂ hv₂ hθ₂ hθ_ne.symm
          have hinf_eq : ∀ {a b : unitInterval} {u v u' v' : ℚ} {m : unitInterval},
              0 < u → u ≤ u' → u' < v' → v' ≤ v → v < 1 →
              m ∈ Set.Icc a b → e m = sInf (e '' Set.Icc a b) → θ m ∈ Set.Ioo (u' : ℝ) v' →
              (∀ w ∈ Set.Icc (projRat u) (projRat v),
                ∃ t ∈ Set.Icc a b, e t = γ w - γ (unitIntervalArgmin γ)) →
              (∃ w₀ ∈ Set.Icc (projRat u) (projRat v),
                (w₀ : ℝ) = θ m ∧ e m = γ w₀ - γ (unitIntervalArgmin γ)) →
              sInf (e '' Set.Icc a b) =
                sInf (γ '' Set.Icc (projRat u') (projRat v')) - γ (unitIntervalArgmin γ) := by
            intro a b u v u' v' m hu huu' huv' hv'v hv hm_ab hm_min hθ' hmap
              ⟨w₀, _, hw₀_coe, hew₀⟩
            have hu'0 : 0 < u' := hu.trans_le huu'
            have hv'1 : v' < 1 := hv'v.trans_lt hv
            have hw₀_sub : w₀ ∈ Set.Icc (projRat u') (projRat v') :=
              ⟨Subtype.coe_le_coe.mp (by
                  rw [coe_projRat hu'0.le (huv'.le.trans hv'1.le), hw₀_coe]; exact hθ'.1.le),
               Subtype.coe_le_coe.mp (by
                  rw [coe_projRat (hu'0.le.trans huv'.le) hv'1.le, hw₀_coe]; exact hθ'.2.le)⟩
            have hsub : Set.Icc (projRat u') (projRat v') ⊆ Set.Icc (projRat u) (projRat v) :=
              Set.Icc_subset_Icc (Set.monotone_projIcc zero_le_one (by exact_mod_cast huu'))
                (Set.monotone_projIcc zero_le_one (by exact_mod_cast hv'v))
            rw [← hm_min, hew₀]; congr 1
            refine le_antisymm ?_
              (csInf_le (isCompact_image_Icc γ _ _).bddBelow ⟨w₀, hw₀_sub, rfl⟩)
            refine le_csInf ((nonempty_Icc.mpr (projRat_lt hu'0.le huv' hv'1.le).le).image γ) ?_
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨t, ht, hwt⟩ := hmap w (hsub hw)
            have hle := hm_min ▸ csInf_le (isCompact_image_Icc e _ _).bddBelow ⟨t, ht, rfl⟩
            linarith
          have hsub_disj : v₁' < u₂' ∨ v₂' < u₁' := by
            rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
            · have habs1 : |θ m₁ - θ m₂| = θ m₂ - θ m₁ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
              have habs2 : |θ m₂ - θ m₁| = θ m₂ - θ m₁ := abs_sub_comm (θ m₂) (θ m₁) ▸ habs1
              exact Or.inl ((Rat.cast_lt (K := ℝ)).mp (by
                linarith [hθ₁'.1, hθ₂'.2, hd₁, hd₂, habs1, habs2]))
            · have habs1 : |θ m₂ - θ m₁| = θ m₁ - θ m₂ := by rw [abs_of_neg (sub_neg.mpr hgt)]; ring
              have habs2 : |θ m₁ - θ m₂| = θ m₁ - θ m₂ := abs_sub_comm (θ m₁) (θ m₂) ▸ habs1
              exact Or.inr ((Rat.cast_lt (K := ℝ)).mp (by
                linarith [hθ₂'.1, hθ₁'.2, hd₁, hd₂, habs1, habs2]))
          have heq₁ : sInf (e '' Set.Icc (projRat p₁) (projRat q₁)) =
              sInf (γ '' Set.Icc (projRat u₁') (projRat v₁')) - γ (unitIntervalArgmin γ) :=
            hinf_eq hu₁ hu₁'le huv₁' hv₁'le hv₁ hm₁_mem hm₁_min hθ₁' hmap₁
              ⟨w₁₀, hw₁₀, hw₁₀_coe, hew₁⟩
          have heq₂ : sInf (e '' Set.Icc (projRat p₂) (projRat q₂)) =
              sInf (γ '' Set.Icc (projRat u₂') (projRat v₂')) - γ (unitIntervalArgmin γ) :=
            hinf_eq hu₂ hu₂'le huv₂' hv₂'le hv₂ hm₂_mem hm₂_min hθ₂' hmap₂
              ⟨w₂₀, hw₂₀, hw₂₀_coe, hew₂⟩
          rw [heq₁, heq₂, ne_eq, sub_left_inj]
          rcases hsub_disj with h12' | h21'
          · exact hdist_γ u₁' v₁' u₂' v₂' (hu₁.trans_le hu₁'le) huv₁'.le h12' huv₂'.le
              (hv₂'le.trans_lt hv₂)
          · exact (hdist_γ u₂' v₂' u₁' v₁' (hu₂.trans_le hu₂'le) huv₂'.le h21' huv₁'.le
              (hv₁'le.trans_lt hv₁)).symm
  filter_upwards [ae_all_iff.mpr hsingle] with e he p₁ q₁ p₂ q₂ hp₁ hpq₁ h12 hpq₂ hq₂
  exact he ⟨((p₁, q₁), (p₂, q₂)), hp₁, hpq₁, h12, hpq₂, hq₂⟩

/-- **Almost-sure excursion path regularity**: `vervaatExcursionMeasure`-almost every path
satisfies `IsGoodExcursionPath`. -/
theorem ae_isGoodExcursionPath_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      IsGoodExcursionPath e := by
  filter_upwards [ae_pos_stdBrownianExcursion, ae_nowhere_monotone_stdBrownianExcursion,
    ae_distinct_rat_stdBrownianExcursion] with e ⟨h0, h1, hpos⟩ hnow hdist
  exact (isGoodExcursionPath_iff e).mpr ⟨h0, h1, hpos, hnow, hdist⟩

private lemma measurePreserving_cyclicShiftReal {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving (fun x : ℝ ↦ if τ + x ≤ 1 then τ + x else τ + x - 1)
      unitUniformMeasure unitUniformMeasure := by
  let f : ℝ → ℝ := fun x ↦ if τ + x ≤ 1 then τ + x else τ + x - 1
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
      (measurable_const.add measurable_id)
      ((measurable_const.add measurable_id).sub measurable_const)
  have : IsProbabilityMeasure (unitUniformMeasure.map f) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hf_meas, Measure.ext_of_Iic _ _ fun c ↦ ?_⟩
  rw [Measure.map_apply hf_meas measurableSet_Iic, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply (measurableSet_Iic.preimage hf_meas),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hemp1 : f ⁻¹' Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      intro hx hx0 hx1; dsimp only [f] at hx; split_ifs at hx <;> linarith [hτ.1, hτ.2]
    have hemp2 : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro hxc hx0 _; linarith
    rw [hemp1, hemp2]
  · rcases le_or_gt 1 c with hc1 | hc1
    · have huniv1 : f ⁻¹' Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨hx0, hx1⟩; dsimp only [f]; split_ifs with h <;> linarith [hτ.1, hτ.2]
      have huniv2 : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨_, hx1⟩; linarith
      rw [huniv1, huniv2]
    · have hvol_rhs : volume (Set.Iic c ∩ Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal c := by
        have heq : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) c := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
          exact ⟨fun ⟨hxc, hx0, _⟩ ↦ ⟨hx0, hxc⟩, fun ⟨hx0, hxc⟩ ↦ ⟨hxc, hx0, hxc.trans_lt hc1⟩⟩
        rw [heq, Real.volume_Ioc, sub_zero]
      rw [hvol_rhs]
      rcases lt_or_ge c τ with hct | htc
      · have heq : f ⁻¹' Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (1 - τ) (1 - τ + c) := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc, f]
          constructor
          · rintro ⟨hx, hx0, hx1⟩
            split_ifs at hx with h
            · exfalso; linarith
            · exact ⟨by linarith, by linarith⟩
          · rintro ⟨h1, h2⟩
            have hnot : ¬ τ + x ≤ 1 := by linarith
            refine ⟨by simp [hnot]; linarith, by linarith [hτ.2], by linarith⟩
        rw [heq, Real.volume_Ioc]; ring_nf
      · have heq : f ⁻¹' Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 =
            Set.Ioc (0 : ℝ) (c - τ) ∪ Set.Ioo (1 - τ) 1 := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_union, mem_Ioc, f]
          constructor
          · rintro ⟨hx, hx0, hx1⟩
            split_ifs at hx with h
            · exact Or.inl ⟨hx0, by linarith⟩
            · exact Or.inr ⟨by linarith, hx1⟩
          · rintro (⟨hx0, hxc⟩ | ⟨h1x, hx1⟩)
            · have hle : τ + x ≤ 1 := by linarith
              exact ⟨by simp [hle]; linarith, hx0, by linarith [hτ.1]⟩
            · have hnot : ¬ τ + x ≤ 1 := by linarith
              exact ⟨by simp [hnot]; linarith, by linarith [hτ.2], hx1⟩
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (c - τ)) (Set.Ioo (1 - τ) 1) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [heq, measure_union hdisj measurableSet_Ioo, Real.volume_Ioc, Real.volume_Ioo,
          sub_zero, sub_sub_cancel, ← ENNReal.ofReal_add (sub_nonneg.mpr htc) hτ.1.le]
        ring_nf

private lemma ae_interior_endpoint_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
        let x := Set.projIcc 0 1 zero_le_one (min p.1 p.2)
        let y := Set.projIcc 0 1 zero_le_one (max p.1 p.2)
        x < y ∧ sInf (e '' Set.Icc x y) < e x ∧ sInf (e '' Set.Icc x y) < e y := by
  let xFn : ℝ × ℝ → unitInterval := fun p ↦ Set.projIcc 0 1 zero_le_one (min p.1 p.2)
  let yFn : ℝ × ℝ → unitInterval := fun p ↦ Set.projIcc 0 1 zero_le_one (max p.1 p.2)
  have hxFn_cont : Continuous xFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp (continuous_fst.min continuous_snd)
  have hyFn_cont : Continuous yFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp (continuous_fst.max continuous_snd)
  have hxy_le : ∀ p : ℝ × ℝ, xFn p ≤ yFn p := fun p ↦
    Set.monotone_projIcc zero_le_one (min_le_max (a := p.1) (b := p.2))
  let Bad : Set (C(unitInterval, ℝ) × (ℝ × ℝ)) :=
    {q | ¬ (q.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2.1 ≠ q.2.2 ∧
      sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2)) < q.1 (xFn q.2) ∧
      sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2)) < q.1 (yFn q.2))}
  have hBad_meas : MeasurableSet Bad := by
    have h1 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.1 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).measurableSet
    have h2 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).measurableSet
    have h3 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.1 ≠ q.2.2} :=
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet.compl
    have hsInf_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦
        sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2))) :=
      sInf_Icc_continuousOn.comp_continuous
        (continuous_fst.prodMk ((hxFn_cont.comp continuous_snd).prodMk
          (hyFn_cont.comp continuous_snd))) fun q ↦ hxy_le q.2
    have hqx_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦ q.1 (xFn q.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (hxFn_cont.comp continuous_snd))
    have hqy_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦ q.1 (yFn q.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (hyFn_cont.comp continuous_snd))
    exact (h1.inter (h2.inter (h3.inter ((isOpen_lt hsInf_cont hqx_cont).measurableSet.inter
      (isOpen_lt hsInf_cont hqy_cont).measurableSet)))).compl
  let μEx : Measure C(unitInterval, ℝ) := vervaatExcursionMeasure
  let μB : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let μU₂ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hae_bridge_slice : ∀ᵐ γ ∂μB, μU₂ (Prod.mk (vervaatTransform γ) ⁻¹' Bad) = 0 := by
    filter_upwards [ae_eval_zero_one_stdBrownianBridge,
      ae_unique_globalArgmin_stdBrownianBridge, ae_near_zero_and_one_neg_stdBrownianBridge,
      ae_interior_min_stdBrownianBridge, ae_one_sided_min_stdBrownianBridge] with
      γ ⟨h0, h1⟩ ⟨hτ_Ioo, _⟩ hnear hint_γ honesided
    let e := vervaatTransform γ
    let τ : ℝ := (unitIntervalArgmin γ : ℝ)
    let θ : ℝ → ℝ := fun z ↦ if τ + z ≤ 1 then τ + z else τ + z - 1
    have hmp1 : MeasurePreserving θ unitUniformMeasure unitUniformMeasure :=
      measurePreserving_cyclicShiftReal hτ_Ioo
    have hmp2 : MeasurePreserving (Prod.map θ θ) μU₂ μU₂ := hmp1.prod hmp1
    have hae_shift := hmp2.quasiMeasurePreserving.ae hint_γ
    have hae_one1 : ∀ᵐ p : ℝ × ℝ ∂μU₂,
        let u₀ := Set.projIcc 0 1 zero_le_one (θ p.1)
        sInf (γ '' Set.Icc u₀ 1) < γ u₀ ∧ sInf (γ '' Set.Icc 0 u₀) < γ u₀ :=
      (hmp1.quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_fst (μ := unitUniformMeasure)
          (ν := unitUniformMeasure))).ae honesided
    have hae_one2 : ∀ᵐ p : ℝ × ℝ ∂μU₂,
        let u₀ := Set.projIcc 0 1 zero_le_one (θ p.2)
        sInf (γ '' Set.Icc u₀ 1) < γ u₀ ∧ sInf (γ '' Set.Icc 0 u₀) < γ u₀ :=
      (hmp1.quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_snd (μ := unitUniformMeasure)
          (ν := unitUniformMeasure))).ae honesided
    have hae_ne_τ : ∀ᵐ z : ℝ ∂unitUniformMeasure, z ≠ 1 - τ :=
      ae_iff.mpr (by simp [measure_singleton (μ := unitUniformMeasure) (1 - τ)])
    have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μU₂, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1 ≠ 1 - τ :=
      ((Measure.quasiMeasurePreserving_fst (μ := unitUniformMeasure)
        (ν := unitUniformMeasure)).ae ae_mem_Ioo_unitUniformMeasure).and
        ((Measure.quasiMeasurePreserving_fst (μ := unitUniformMeasure)
          (ν := unitUniformMeasure)).ae hae_ne_τ)
    have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μU₂, p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ≠ 1 - τ :=
      ((Measure.quasiMeasurePreserving_snd (μ := unitUniformMeasure)
        (ν := unitUniformMeasure)).ae ae_mem_Ioo_unitUniformMeasure).and
        ((Measure.quasiMeasurePreserving_snd (μ := unitUniformMeasure)
          (ν := unitUniformMeasure)).ae hae_ne_τ)
    have hae_ne : ∀ᵐ p : ℝ × ℝ ∂μU₂, p.1 ≠ p.2 := by
      have hdiag : μU₂ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
        dsimp only [μU₂]
        rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        simp
      rw [ae_iff]; simpa only [not_not] using hdiag
    have hτ_posR : 0 < τ := Subtype.coe_lt_coe.mpr hτ_Ioo.1
    have hτ_lt1R : τ < 1 := Subtype.coe_lt_coe.mpr hτ_Ioo.2
    refine ae_iff.mp ?_
    filter_upwards [hae_shift, hae_one1, hae_one2, hae_p1, hae_p2, hae_ne] with
      p hγ_int hone1 hone2 ⟨hp1_Ioo, hp1_ne⟩ ⟨hp2_Ioo, hp2_ne⟩ hne
    let x := xFn p
    let y := yFn p
    have hx_coe : (x : ℝ) = min p.1 p.2 := by
      change (Set.projIcc (0 : ℝ) 1 zero_le_one (min p.1 p.2) : ℝ) = _
      rw [Set.coe_projIcc, min_eq_right ((min_le_left _ _).trans hp1_Ioo.2.le),
        max_eq_right (le_min hp1_Ioo.1.le hp2_Ioo.1.le)]
    have hy_coe : (y : ℝ) = max p.1 p.2 := by
      change (Set.projIcc (0 : ℝ) 1 zero_le_one (max p.1 p.2) : ℝ) = _
      rw [Set.coe_projIcc, min_eq_right (max_le hp1_Ioo.2.le hp2_Ioo.2.le),
        max_eq_right (hp1_Ioo.1.le.trans (le_max_left _ _))]
    have hxy : x < y := Subtype.coe_lt_coe.mp (by rw [hx_coe, hy_coe]; exact min_lt_max.mpr hne)
    have hx_ne : (x : ℝ) ≠ 1 - τ := by
      rw [hx_coe]; rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> assumption
    have hy_ne : (y : ℝ) ≠ 1 - τ := by
      rw [hy_coe]; rcases max_choice p.1 p.2 with h | h <;> rw [h] <;> assumption
    have hθ_mem_Ioo (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hz_ne : z ≠ 1 - τ) :
        θ z ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [θ]; split_ifs with h
      · exact ⟨by linarith [hτ_posR, hz.1], lt_of_le_of_ne h (fun heq ↦ hz_ne (by linarith))⟩
      · exact ⟨by linarith, by linarith [hτ_lt1R, hz.2]⟩
    have hθx_Ioo : θ (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      hθ_mem_Ioo x ⟨by rw [hx_coe]; exact lt_min hp1_Ioo.1 hp2_Ioo.1,
        by rw [hx_coe]; exact (min_le_left _ _).trans_lt hp1_Ioo.2⟩ hx_ne
    have hθy_Ioo : θ (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      hθ_mem_Ioo y ⟨by rw [hy_coe]; exact hp1_Ioo.1.trans_le (le_max_left _ _),
        by rw [hy_coe]; exact max_lt hp1_Ioo.2 hp2_Ioo.2⟩ hy_ne
    have hpair : sInf (e '' Set.Icc x y) < e x ∧ sInf (e '' Set.Icc x y) < e y := by
      by_cases hwrap : (x : ℝ) < 1 - τ ∧ 1 - τ < (y : ℝ)
      · have h_one_x : sInf (γ '' Set.Icc (Set.projIcc 0 1 zero_le_one (θ x)) 1) <
            γ (Set.projIcc 0 1 zero_le_one (θ x)) := by
          rw [hx_coe]; rcases min_choice p.1 p.2 with h | h <;> rw [h]
          · exact hone1.1
          · exact hone2.1
        have h_one_y : sInf (γ '' Set.Icc 0 (Set.projIcc 0 1 zero_le_one (θ y))) <
            γ (Set.projIcc 0 1 zero_le_one (θ y)) := by
          rw [hy_coe]; rcases max_choice p.1 p.2 with h | h <;> rw [h]
          · exact hone1.2
          · exact hone2.2
        constructor
        · have hθx_eq : θ (x : ℝ) = τ + (x : ℝ) := by
            simp only [θ, show τ + (x : ℝ) ≤ 1 by linarith [hwrap.1], ↓reduceIte]
          let u₀ : unitInterval := Set.projIcc 0 1 zero_le_one (θ x)
          have hu₀_coe : (u₀ : ℝ) = τ + (x : ℝ) := by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (θ x) : ℝ) = _
            rw [Set.coe_projIcc, min_eq_right (hθx_eq ▸ hθx_Ioo.2.le),
              max_eq_right (hθx_eq ▸ hθx_Ioo.1.le), hθx_eq]
          obtain ⟨w, hw, hmin_w⟩ := sInf_image_Icc_mem γ (show u₀ ≤ 1 from u₀.property.2)
          have hw_lt1 : ∃ w' ∈ Set.Ico u₀ 1, γ w' < γ u₀ := by
            rcases eq_or_lt_of_le hw.2 with hw1 | hw1
            · obtain ⟨w', hw'_ge, hw'_1, hneg⟩ :=
                hnear.2 (1 - (u₀ : ℝ)) (by linarith [hθx_Ioo.2, hu₀_coe, hθx_eq])
              refine ⟨w', ⟨Subtype.coe_le_coe.mp (by linarith), Subtype.coe_lt_coe.mp hw'_1⟩, ?_⟩
              linarith [show γ w = 0 by rw [hw1, h1], hmin_w ▸ h_one_x]
            · exact ⟨w, ⟨hw.1, hw1⟩, hmin_w ▸ h_one_x⟩
          obtain ⟨w', hw', hlt'⟩ := hw_lt1
          let s : unitInterval := ⟨(w' : ℝ) - τ,
            by linarith [show (u₀ : ℝ) ≤ w' from hw'.1, hu₀_coe, x.property.1],
            by linarith [show (w' : ℝ) < 1 from hw'.2, hwrap.2, y.property.2]⟩
          have hs_mem : s ∈ Set.Icc x y :=
            ⟨Subtype.coe_le_coe.mp (by
              change (x : ℝ) ≤ (w' : ℝ) - τ; linarith [show (u₀ : ℝ) ≤ w' from hw'.1, hu₀_coe]),
             Subtype.coe_le_coe.mp (by
              change (w' : ℝ) - τ ≤ (y : ℝ); linarith [show (w' : ℝ) < 1 from hw'.2, hwrap.2])⟩
          have hes : e s = γ w' - γ (unitIntervalArgmin γ) :=
            vervaatTransform_eq_sub_of_le h0 h1
              (by change τ + ((w' : ℝ) - τ) ≤ 1; linarith [w'.property.2])
              (by change (w' : ℝ) = τ + ((w' : ℝ) - τ); ring)
          have hex : e x = γ u₀ - γ (unitIntervalArgmin γ) :=
            vervaatTransform_eq_sub_of_le h0 h1 (by linarith [hwrap.1]) hu₀_coe
          exact lt_of_le_of_lt
            (csInf_le (isCompact_image_Icc e x y).bddBelow ⟨s, hs_mem, rfl⟩)
            (by rw [hes, hex]; linarith)
        · have hθy_eq : θ (y : ℝ) = τ + (y : ℝ) - 1 := by
            have hnot : ¬ τ + (y : ℝ) ≤ 1 := by linarith [hwrap.2]
            simp only [θ, hnot, ↓reduceIte]
          let u₀ : unitInterval := Set.projIcc 0 1 zero_le_one (θ y)
          have hu₀_coe : (u₀ : ℝ) = τ + (y : ℝ) - 1 := by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (θ y) : ℝ) = _
            rw [Set.coe_projIcc, min_eq_right (hθy_eq ▸ hθy_Ioo.2.le),
              max_eq_right (hθy_eq ▸ hθy_Ioo.1.le), hθy_eq]
          obtain ⟨w, hw, hmin_w⟩ :=
              sInf_image_Icc_mem γ (show (0 : unitInterval) ≤ u₀ from u₀.property.1)
          have hw_gt0 : ∃ w' ∈ Set.Ioc 0 u₀, γ w' < γ u₀ := by
            rcases eq_or_lt_of_le hw.1 with hw0 | hw0
            · obtain ⟨w', hw'_0, hw'_le, hneg⟩ :=
                hnear.1 (u₀ : ℝ) (by linarith [hθy_Ioo.1, hu₀_coe, hθy_eq])
              refine ⟨w', ⟨Subtype.coe_lt_coe.mp hw'_0, Subtype.coe_le_coe.mp hw'_le⟩, ?_⟩
              linarith [show γ w = 0 by rw [← hw0, h0], hmin_w ▸ h_one_y]
            · exact ⟨w, ⟨hw0, hw.2⟩, hmin_w ▸ h_one_y⟩
          obtain ⟨w', hw', hlt'⟩ := hw_gt0
          let s : unitInterval := ⟨(w' : ℝ) + 1 - τ,
            by linarith [show (0 : ℝ) < w' from hw'.1, hwrap.1, x.property.1],
            by linarith [show (w' : ℝ) ≤ u₀ from hw'.2, hu₀_coe, y.property.2]⟩
          have hs_mem : s ∈ Set.Icc x y :=
            ⟨Subtype.coe_le_coe.mp (by
              change (x : ℝ) ≤ (w' : ℝ) + 1 - τ; linarith [show (0 : ℝ) < w' from hw'.1, hwrap.1]),
             Subtype.coe_le_coe.mp (by
              change (w' : ℝ) + 1 - τ ≤ (y : ℝ)
              linarith [show (w' : ℝ) ≤ u₀ from hw'.2, hu₀_coe])⟩
          have hes : e s = γ w' - γ (unitIntervalArgmin γ) :=
            vervaatTransform_eq_sub_of_gt h0 h1
              (by change ¬ τ + ((w' : ℝ) + 1 - τ) ≤ 1; linarith [show (0 : ℝ) < w' from hw'.1])
              (by change (w' : ℝ) = τ + ((w' : ℝ) + 1 - τ) - 1; ring)
          have hey : e y = γ u₀ - γ (unitIntervalArgmin γ) :=
            vervaatTransform_eq_sub_of_gt h0 h1 (by linarith [hwrap.2]) hu₀_coe
          exact lt_of_le_of_lt
            (csInf_le (isCompact_image_Icc e x y).bddBelow ⟨s, hs_mem, rfl⟩)
            (by rw [hes, hey]; linarith)
      · have hsame : (y : ℝ) < 1 - τ ∨ 1 - τ < (x : ℝ) := by
          rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
          · exact Or.inl hy_lt
          · rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
            · exact absurd ⟨hx_lt, hy_gt⟩ hwrap
            · exact Or.inr hx_gt
        let u₁ := xFn (θ p.1, θ p.2)
        let v₁ := yFn (θ p.1, θ p.2)
        have h_nowrap (shift : ℝ) (hθ1 : θ p.1 = p.1 + shift) (hθ2 : θ p.2 = p.2 + shift)
            (hshift_pos : 0 < (x : ℝ) + shift) (hshift_lt1 : (y : ℝ) + shift < 1)
            (he_val : ∀ u ∈ Set.Icc x y, ∀ w : unitInterval, (w : ℝ) = (u : ℝ) + shift →
              e u = γ w - γ (unitIntervalArgmin γ)) :
            sInf (e '' Set.Icc x y) < e x ∧ sInf (e '' Set.Icc x y) < e y := by
          have hu₁_coe : (u₁ : ℝ) = (x : ℝ) + shift := by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (min (θ p.1) (θ p.2)) : ℝ) = _
            rw [hθ1, hθ2, min_add_add_right, ← hx_coe, Set.coe_projIcc,
              min_eq_right (by linarith [show (x : ℝ) ≤ y from hxy.le]),
              max_eq_right hshift_pos.le]
          have hv₁_coe : (v₁ : ℝ) = (y : ℝ) + shift := by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (max (θ p.1) (θ p.2)) : ℝ) = _
            rw [hθ1, hθ2, max_add_add_right, ← hy_coe, Set.coe_projIcc,
              min_eq_right hshift_lt1.le,
              max_eq_right (by linarith [show (x : ℝ) ≤ y from hxy.le])]
          obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := sInf_image_Icc_mem γ hγ_int.1.le
          have hlt_u : γ w₀ < γ u₁ := lt_of_le_of_ne
            (hw₀_min ▸ csInf_le (isCompact_image_Icc γ u₁ v₁).bddBelow
              ⟨u₁, ⟨le_rfl, hγ_int.1.le⟩, rfl⟩)
            fun heq ↦ (hγ_int.2 u₁ ⟨le_rfl, hγ_int.1.le⟩ (heq.symm.trans hw₀_min)).1.false
          have hlt_v : γ w₀ < γ v₁ := lt_of_le_of_ne
            (hw₀_min ▸ csInf_le (isCompact_image_Icc γ u₁ v₁).bddBelow
              ⟨v₁, ⟨hγ_int.1.le, le_rfl⟩, rfl⟩)
            fun heq ↦ (hγ_int.2 v₁ ⟨hγ_int.1.le, le_rfl⟩ (heq.symm.trans hw₀_min)).2.false
          let s₀ : unitInterval := ⟨(w₀ : ℝ) - shift,
            by linarith [show (u₁ : ℝ) ≤ w₀ from hw₀_mem.1, hu₁_coe, x.property.1],
            by linarith [show (w₀ : ℝ) ≤ v₁ from hw₀_mem.2, hv₁_coe, y.property.2]⟩
          have hs₀_mem : s₀ ∈ Set.Icc x y :=
            ⟨Subtype.coe_le_coe.mp (by
              change (x : ℝ) ≤ (w₀ : ℝ) - shift
              linarith [show (u₁ : ℝ) ≤ w₀ from hw₀_mem.1, hu₁_coe]),
             Subtype.coe_le_coe.mp (by
              change (w₀ : ℝ) - shift ≤ (y : ℝ)
              linarith [show (w₀ : ℝ) ≤ v₁ from hw₀_mem.2, hv₁_coe])⟩
          have hes₀ := he_val s₀ hs₀_mem w₀ (by change (w₀ : ℝ) = ((w₀ : ℝ) - shift) + shift; ring)
          have hex := he_val x ⟨le_rfl, hxy.le⟩ u₁ hu₁_coe
          have hey := he_val y ⟨hxy.le, le_rfl⟩ v₁ hv₁_coe
          exact ⟨lt_of_le_of_lt (csInf_le (isCompact_image_Icc e x y).bddBelow ⟨s₀, hs₀_mem, rfl⟩)
              (by linarith),
            lt_of_le_of_lt (csInf_le (isCompact_image_Icc e x y).bddBelow ⟨s₀, hs₀_mem, rfl⟩)
              (by linarith)⟩
        rcases hsame with hy_lt | hx_gt
        · have hp1_le : τ + p.1 ≤ 1 := by linarith [hy_coe ▸ le_max_left p.1 p.2]
          have hp2_le : τ + p.2 ≤ 1 := by linarith [hy_coe ▸ le_max_right p.1 p.2]
          refine h_nowrap τ (by simp only [θ, hp1_le, ↓reduceIte]; ring)
            (by simp only [θ, hp2_le, ↓reduceIte]; ring)
            (by linarith [hτ_posR, x.property.1]) (by linarith) fun u hu w hw ↦ ?_
          exact vervaatTransform_eq_sub_of_le h0 h1
            (by linarith [show (u : ℝ) ≤ y from hu.2]) (by linarith)
        · have hp1_gt : ¬ τ + p.1 ≤ 1 := by linarith [hx_coe ▸ min_le_left p.1 p.2]
          have hp2_gt : ¬ τ + p.2 ≤ 1 := by linarith [hx_coe ▸ min_le_right p.1 p.2]
          refine h_nowrap (τ - 1) (by simp only [θ, hp1_gt, ↓reduceIte]; ring)
            (by simp only [θ, hp2_gt, ↓reduceIte]; ring)
            (by linarith) (by linarith [hτ_lt1R, y.property.2]) fun u hu w hw ↦ ?_
          exact vervaatTransform_eq_sub_of_gt h0 h1
            (by linarith [show (x : ℝ) ≤ u from hu.1]) (by linarith)
    exact ⟨hp1_Ioo, hp2_Ioo, hne, hpair.1, hpair.2⟩
  have hprod_zero : (μEx.prod μU₂) Bad = 0 := by
    rw [Measure.prod_apply hBad_meas]
    dsimp only [μEx]
    rw [coe_vervaatExcursionMeasure,
      lintegral_map (measurable_measure_prodMk_left hBad_meas) measurable_vervaatTransform]
    exact (lintegral_eq_zero_iff ((measurable_measure_prodMk_left hBad_meas).comp
      measurable_vervaatTransform)).mpr hae_bridge_slice
  rw [Measure.prod_apply hBad_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas)] at hprod_zero
  filter_upwards [hprod_zero] with e he_null
  have hae_e : ∀ᵐ p ∂μU₂, (e, p) ∉ Bad := by
    rw [ae_iff]; simp only [not_not]; exact he_null
  filter_upwards [hae_e] with p hp
  simp only [mem_ofPred_eq, not_not, Bad] at hp
  rcases hp with ⟨hp1, hp2, hne, hlt1, hlt2⟩
  have hxy : xFn p < yFn p := by
    rw [← Subtype.coe_lt_coe]
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (min p.1 p.2) : ℝ) <
      (Set.projIcc (0 : ℝ) 1 zero_le_one (max p.1 p.2) : ℝ)
    rw [Set.coe_projIcc, Set.coe_projIcc,
      min_eq_right ((min_le_left _ _).trans hp1.2.le), max_eq_right (le_min hp1.1.le hp2.1.le),
      min_eq_right (max_le hp1.2.le hp2.2.le), max_eq_right (hp1.1.le.trans (le_max_left _ _))]
    exact min_lt_max.mpr hne
  exact ⟨hxy, hlt1, hlt2⟩

/-- **Almost-everywhere interior uniqueness for Brownian excursions**: for
`vervaatExcursionMeasure`-almost every excursion `e`, for
`(unitUniformMeasure.prod unitUniformMeasure)`-almost every `(x, y)`, `min x y < max x y` and
the infimum on `[min x y, max x y]` is uniquely attained at the interior point
`intervalArgmin e (min x y) (max x y) ∈ Set.Ioo (min x y) (max x y)`. -/
theorem ae_interior_min_stdBrownianExcursion :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
        let x := Set.projIcc 0 1 zero_le_one (min p.1 p.2)
        let y := Set.projIcc 0 1 zero_le_one (max p.1 p.2)
        x < y ∧ intervalArgmin e x y ∈ Set.Ioo x y ∧
          ∀ t ∈ Set.Icc x y, e t = sInf (e '' Set.Icc x y) → t = intervalArgmin e x y := by
  filter_upwards [ae_isGoodExcursionPath_stdBrownianExcursion,
    ae_interior_endpoint_stdBrownianExcursion] with e he hp
  have hdist := ((isGoodExcursionPath_iff e).mp he).2.2.2.2
  filter_upwards [hp] with p ⟨hxy, hlt_x, hlt_y⟩
  let x := Set.projIcc (0 : ℝ) 1 zero_le_one (min p.1 p.2)
  let y := Set.projIcc (0 : ℝ) 1 zero_le_one (max p.1 p.2)
  have hmem_Ioo : ∀ t ∈ Set.Icc x y, e t = sInf (e '' Set.Icc x y) → t ∈ Set.Ioo x y := by
    intro t ht hmin
    exact ⟨lt_of_le_of_ne ht.1 fun heq ↦ (hmin ▸ hlt_x).ne.symm (congrArg e heq),
      lt_of_le_of_ne ht.2 fun heq ↦ (hmin ▸ hlt_y).ne (congrArg e heq)⟩
  have hm_Ioo : intervalArgmin e x y ∈ Set.Ioo x y :=
    hmem_Ioo _ (intervalArgmin_mem_Icc e hxy.le) (apply_intervalArgmin_eq_sInf e hxy.le)
  refine ⟨hxy, hm_Ioo, fun t ht hmin ↦ ?_⟩
  by_contra hne_m
  have ht_Ioo := hmem_Ioo t ht hmin
  have hsep : ∀ {u v : unitInterval}, u < v → u ∈ Set.Ioo x y → v ∈ Set.Ioo x y →
      e u = sInf (e '' Set.Icc x y) → e v = sInf (e '' Set.Icc x y) → False := by
    intro u v huv hu_Ioo hv_Ioo hu_min hv_min
    obtain ⟨r₁, hr₁x, hr₁u⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hu_Ioo.1)
    obtain ⟨s₁, hs₁u, hs₁v⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr huv)
    obtain ⟨r₂, hr₂s, hr₂v⟩ := exists_rat_btwn hs₁v
    obtain ⟨s₂, hs₂v, hs₂y⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hv_Ioo.2)
    have hr₁0 : 0 < r₁ := (Rat.cast_pos (K := ℝ)).mp (x.property.1.trans_lt hr₁x)
    have hr₁s₁ : r₁ ≤ s₁ := (Rat.cast_le (K := ℝ)).mp (hr₁u.le.trans hs₁u.le)
    have hs₁r₂ : s₁ < r₂ := (Rat.cast_lt (K := ℝ)).mp hr₂s
    have hr₂s₂ : r₂ ≤ s₂ := (Rat.cast_le (K := ℝ)).mp (hr₂v.le.trans hs₂v.le)
    have hs₂1 : s₂ < 1 :=
      (Rat.cast_lt (K := ℝ)).mp ((hs₂y.trans_le y.property.2).trans_eq Rat.cast_one.symm)
    have hr₁_coe : (projRat r₁ : ℝ) = (r₁ : ℝ) :=
      coe_projRat hr₁0.le (hr₁s₁.trans (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le)))
    have hs₁_coe : (projRat s₁ : ℝ) = (s₁ : ℝ) :=
      coe_projRat (hr₁0.le.trans hr₁s₁) (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le))
    have hr₂_coe : (projRat r₂ : ℝ) = (r₂ : ℝ) :=
      coe_projRat (hr₁0.le.trans (hr₁s₁.trans hs₁r₂.le)) (hr₂s₂.trans hs₂1.le)
    have hs₂_coe : (projRat s₂ : ℝ) = (s₂ : ℝ) :=
      coe_projRat (hr₁0.le.trans (hr₁s₁.trans (hs₁r₂.le.trans hr₂s₂))) hs₂1.le
    have h1 := sInf_Icc_eq_of_subset_mem (projRat_le hr₁s₁)
      (Subtype.coe_le_coe.mp (hr₁_coe ▸ hr₁x.le))
      (Subtype.coe_le_coe.mp (hs₁_coe ▸ (hs₁v.trans (hs₂v.trans hs₂y)).le))
      (Subtype.coe_le_coe.mp (hr₁_coe ▸ hr₁u.le))
      (Subtype.coe_le_coe.mp (hs₁_coe ▸ hs₁u.le)) hu_min
    have h2 := sInf_Icc_eq_of_subset_mem (projRat_le hr₂s₂)
      (Subtype.coe_le_coe.mp (hr₂_coe ▸ (hr₁x.trans (hr₁u.trans (hs₁u.trans hr₂s))).le))
      (Subtype.coe_le_coe.mp (hs₂_coe ▸ hs₂y.le))
      (Subtype.coe_le_coe.mp (hr₂_coe ▸ hr₂v.le))
      (Subtype.coe_le_coe.mp (hs₂_coe ▸ hs₂v.le)) hv_min
    exact hdist r₁ s₁ r₂ s₂ hr₁0 hr₁s₁ hs₁r₂ hr₂s₂ hs₂1 (h1.trans h2.symm)
  rcases lt_or_gt_of_ne hne_m with hlt | hgt
  · exact hsep hlt ht_Ioo hm_Ioo hmin (apply_intervalArgmin_eq_sInf e hxy.le)
  · exact hsep hgt hm_Ioo ht_Ioo (apply_intervalArgmin_eq_sInf e hxy.le) hmin

/-- Countable enumeration of all nondegenerate closed rational subintervals `[p, q] ⊆ [0, 1]`
with `p < q` (defaulting to `(0, 1)` off the valid index range). -/
def ratIntervalPair (k : ℕ) : unitInterval × unitInterval :=
  match Encodable.decode (α := ℚ × ℚ) k with
  | some (p, q) =>
    if 0 ≤ p ∧ p < q ∧ q ≤ 1 then
      (Set.projIcc 0 1 zero_le_one (p : ℝ), Set.projIcc 0 1 zero_le_one (q : ℝ))
    else (0, 1)
  | none => (0, 1)

/-- Definitional unfolding of `ratIntervalPair`. -/
theorem ratIntervalPair_def (k : ℕ) :
    ratIntervalPair k =
      match Encodable.decode (α := ℚ × ℚ) k with
      | some (p, q) =>
        if 0 ≤ p ∧ p < q ∧ q ≤ 1 then
          (Set.projIcc 0 1 zero_le_one (p : ℝ), Set.projIcc 0 1 zero_le_one (q : ℝ))
        else (0, 1)
      | none => (0, 1) := rfl

/-- Every enumerated interval `ratIntervalPair k` satisfies
`(ratIntervalPair k).1 < (ratIntervalPair k).2`. -/
theorem ratIntervalPair_lt (k : ℕ) : (ratIntervalPair k).1 < (ratIntervalPair k).2 := by
  rw [ratIntervalPair_def]
  cases h : Encodable.decode (α := ℚ × ℚ) k with
  | none => exact zero_lt_one
  | some pq =>
    dsimp only; split_ifs with hpq
    · exact projRat_lt hpq.1 hpq.2.1 hpq.2.2
    · exact zero_lt_one

/-- Surjectivity of `ratIntervalPair` onto all closed rational intervals `[p, q] ⊆ [0, 1]` with
`p < q`. -/
theorem exists_ratIntervalPair_eq {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    ∃ k : ℕ, ratIntervalPair k =
      (Set.projIcc 0 1 zero_le_one (p : ℝ), Set.projIcc 0 1 zero_le_one (q : ℝ)) := by
  refine ⟨Encodable.encode (p, q), ?_⟩
  rw [ratIntervalPair_def, Encodable.encodek]
  simp [hp0, hpq, hq1]

/-- For any `a < m < b` in `unitInterval`, there exists `k : ℕ` with
`a < (ratIntervalPair k).1 < m < (ratIntervalPair k).2 < b`. -/
theorem exists_ratIntervalPair_btwn {a m b : unitInterval} (ham : a < m) (hmb : m < b) :
    ∃ k : ℕ, a < (ratIntervalPair k).1 ∧ (ratIntervalPair k).1 < m ∧
      m < (ratIntervalPair k).2 ∧ (ratIntervalPair k).2 < b := by
  obtain ⟨p, hap, hpm⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr ham)
  obtain ⟨q, hmq, hqb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hmb)
  have hp0 : 0 ≤ p := (Rat.cast_nonneg (K := ℝ)).mp (a.property.1.trans hap.le)
  have hpq : p < q := (Rat.cast_lt (K := ℝ)).mp (hpm.trans hmq)
  have hq1 : q ≤ 1 := (Rat.cast_le (K :=
      ℝ)).mp ((hqb.le.trans b.property.2).trans_eq Rat.cast_one.symm)
  obtain ⟨k, hk⟩ := exists_ratIntervalPair_eq hp0 hpq hq1
  refine ⟨k, ?_⟩
  rw [hk]
  change a < projRat p ∧ projRat p < m ∧ m < projRat q ∧ projRat q < b
  have hp_coe : (projRat p : ℝ) = (p : ℝ) := coe_projRat hp0 (hpq.le.trans hq1)
  have hq_coe : (projRat q : ℝ) = (q : ℝ) := coe_projRat (hp0.trans hpq.le) hq1
  exact ⟨Subtype.coe_lt_coe.mp (hp_coe ▸ hap), Subtype.coe_lt_coe.mp (hp_coe ▸ hpm),
    Subtype.coe_lt_coe.mp (hq_coe ▸ hmq), Subtype.coe_lt_coe.mp (hq_coe ▸ hqb)⟩

/-- **Canonical excursion minimizer index**: the least `k : ℕ` whose rational interval
`(ratIntervalPair k).1 < m < (ratIntervalPair k).2` strictly contains
`m := intervalArgmin e (min x y) (max x y)` and realizes
`e m = sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)` (defaulting to `0` if
empty). -/
def excursionMinIdx (e : C(unitInterval, ℝ)) (x y : unitInterval) : ℕ :=
  let m := intervalArgmin e (min x y) (max x y)
  sInf {k : ℕ | (ratIntervalPair k).1 < m ∧ m < (ratIntervalPair k).2 ∧
    e m = sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)}

/-- Definitional unfolding of `excursionMinIdx`. -/
theorem excursionMinIdx_def (e : C(unitInterval, ℝ)) (x y : unitInterval) :
    excursionMinIdx e x y =
      let m := intervalArgmin e (min x y) (max x y)
      sInf {k : ℕ | (ratIntervalPair k).1 < m ∧ m < (ratIntervalPair k).2 ∧
        e m = sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)} := rfl

/-- Joint Borel measurability of `(e, x, y) ↦ excursionMinIdx e x y`. -/
@[fun_prop]
theorem measurable_excursionMinIdx :
    Measurable (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      excursionMinIdx p.1 p.2.1 p.2.2) := by
  let mFn : C(unitInterval, ℝ) × unitInterval × unitInterval → unitInterval :=
    fun p ↦ intervalArgmin p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2)
  have hm_meas : Measurable mFn := measurable_intervalArgmin.comp
    (measurable_fst.prodMk ((continuous_fst.min continuous_snd).measurable.comp measurable_snd
      |>.prodMk ((continuous_fst.max continuous_snd).measurable.comp measurable_snd)))
  let A : ℕ → Set (C(unitInterval, ℝ) × unitInterval × unitInterval) := fun k ↦
    {p | (ratIntervalPair k).1 < mFn p ∧ mFn p < (ratIntervalPair k).2 ∧
      p.1 (mFn p) = sInf (p.1 '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)}
  have hA_meas (k : ℕ) : MeasurableSet (A k) := by
    have h1 : MeasurableSet {p | (ratIntervalPair k).1 < mFn p} :=
      measurableSet_lt measurable_const hm_meas
    have h2 : MeasurableSet {p | mFn p < (ratIntervalPair k).2} :=
      measurableSet_lt hm_meas measurable_const
    have hm_ev : Measurable (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
        p.1 (mFn p)) :=
      continuous_eval.measurable.comp (measurable_fst.prodMk hm_meas)
    have hm_inf : Measurable (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
        sInf (p.1 '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)) :=
      (sInf_Icc_continuousOn.comp_continuous (continuous_fst.prodMk (continuous_const :
        Continuous fun _ : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
          ratIntervalPair k)) fun _ ↦ (ratIntervalPair_lt k).le).measurable
    exact h1.inter (h2.inter (measurableSet_eq_fun hm_ev hm_inf))
  intro s _
  rw [show (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      excursionMinIdx p.1 p.2.1 p.2.2) ⁻¹' s =
      ⋃ n ∈ s, (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
        excursionMinIdx p.1 p.2.1 p.2.2) ⁻¹' {n} by ext p; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have hpre : (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      excursionMinIdx p.1 p.2.1 p.2.2) ⁻¹' {n} =
      if n = 0 then A 0 ∪ (⋂ k : ℕ, (A k)ᶜ) else A n ∩ (⋂ k ∈ Finset.range n, (A k)ᶜ) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, excursionMinIdx_def]
    split_ifs with hn0
    · subst hn0
      simp only [mem_union, mem_iInter, mem_compl_iff]
      constructor
      · intro h
        by_cases hne : {k : ℕ | p ∈ A k}.Nonempty
        · left; exact h ▸ Nat.sInf_mem hne
        · right; exact fun k hk ↦ hne ⟨k, hk⟩
      · rintro (h0 | hemp)
        · exact le_antisymm (Nat.sInf_le h0) (Nat.zero_le _)
        · have : {k : ℕ | p ∈ A k} = ∅ := Set.eq_empty_of_forall_notMem hemp
          change sInf {k : ℕ | p ∈ A k} = 0
          rw [this, Nat.sInf_empty]
    · simp only [mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_range]
      constructor
      · intro h
        have hne : {k : ℕ | p ∈ A k}.Nonempty := by
          by_contra hemp
          change sInf {k : ℕ | p ∈ A k} = n at h
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at h
          exact hn0 h.symm
        exact ⟨h ▸ Nat.sInf_mem hne, fun k hk hmem ↦ (Nat.sInf_le hmem).not_gt (h ▸ hk)⟩
      · rintro ⟨hn, hlt⟩
        exact le_antisymm (Nat.sInf_le hn) (le_csInf ⟨n, hn⟩ fun k hk ↦ by
          by_contra hk_lt; exact hlt k (not_le.mp hk_lt) hk)
  rw [hpre]
  split_ifs
  · exact (hA_meas 0).union (MeasurableSet.iInter fun k ↦ (hA_meas k).compl)
  · exact (hA_meas n).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hA_meas k).compl)

/-- Distinct strictly interior minimizers on a good excursion path yield distinct canonical
indices `excursionMinIdx`. -/
theorem excursionMinIdx_ne_of_ne {e : C(unitInterval, ℝ)} (he : IsGoodExcursionPath e)
    {a₁ b₁ a₂ b₂ : unitInterval}
    (hm₁ : intervalArgmin e (min a₁ b₁) (max a₁ b₁) ∈ Set.Ioo (min a₁ b₁) (max a₁ b₁))
    (hm₂ : intervalArgmin e (min a₂ b₂) (max a₂ b₂) ∈ Set.Ioo (min a₂ b₂) (max a₂ b₂))
    (hne : intervalArgmin e (min a₁ b₁) (max a₁ b₁) ≠
      intervalArgmin e (min a₂ b₂) (max a₂ b₂)) :
    excursionMinIdx e a₁ b₁ ≠ excursionMinIdx e a₂ b₂ := by
  intro heq
  have hdist := ((isGoodExcursionPath_iff e).mp he).2.2.2.2
  have hmem_of : ∀ {a b : unitInterval},
      intervalArgmin e (min a b) (max a b) ∈ Set.Ioo (min a b) (max a b) →
      excursionMinIdx e a b ∈ {k : ℕ |
        (ratIntervalPair k).1 < intervalArgmin e (min a b) (max a b) ∧
        intervalArgmin e (min a b) (max a b) < (ratIntervalPair k).2 ∧
        e (intervalArgmin e (min a b) (max a b)) =
          sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2)} := by
    intro a b hm
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_ratIntervalPair_btwn hm.1 hm.2
    have hinf_j : e (intervalArgmin e (min a b) (max a b)) =
        sInf (e '' Set.Icc (ratIntervalPair j).1 (ratIntervalPair j).2) := by
      refine le_antisymm ?_
        (csInf_le (isCompact_image_Icc e _ _).bddBelow ⟨_, ⟨hj2.le, hj3.le⟩, rfl⟩)
      refine le_csInf ((nonempty_Icc.mpr (ratIntervalPair_lt j).le).image e) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact apply_intervalArgmin_le e min_le_max ⟨hj1.le.trans ht.1, ht.2.trans hj4.le⟩
    exact Nat.sInf_mem ⟨j, hj2, hj3, hinf_j⟩
  obtain ⟨h1L, h1R, h1inf⟩ := hmem_of hm₁
  obtain ⟨h2L, h2R, h2inf⟩ := heq ▸ hmem_of hm₂
  let k := excursionMinIdx e a₁ b₁
  have hsep : ∀ {x y : unitInterval}, x < y →
      (ratIntervalPair k).1 < x → y < (ratIntervalPair k).2 →
      e x = sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2) →
      e y = sInf (e '' Set.Icc (ratIntervalPair k).1 (ratIntervalPair k).2) → False := by
    intro x y hxy hxL hyR hx_min hy_min
    obtain ⟨r₁, hr₁1, hr₁2⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hxL)
    obtain ⟨s₁, hs₁x, hs₁y⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hxy)
    obtain ⟨r₂, hr₂s, hr₂y⟩ := exists_rat_btwn hs₁y
    obtain ⟨s₂, hs₂y, hs₂R⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hyR)
    have hr₁0 : 0 < r₁ := (Rat.cast_pos (K :=
        ℝ)).mp ((ratIntervalPair k).1.property.1.trans_lt hr₁1)
    have hs₂1 : s₂ < 1 := (Rat.cast_lt (K := ℝ)).mp
      ((hs₂R.trans_le (ratIntervalPair k).2.property.2).trans_eq Rat.cast_one.symm)
    have hr₁s₁ : r₁ ≤ s₁ := (Rat.cast_le (K := ℝ)).mp (hr₁2.le.trans hs₁x.le)
    have hs₁r₂ : s₁ < r₂ := (Rat.cast_lt (K := ℝ)).mp hr₂s
    have hr₂s₂ : r₂ ≤ s₂ := (Rat.cast_le (K := ℝ)).mp (hr₂y.le.trans hs₂y.le)
    have hr₁_coe : (projRat r₁ : ℝ) = (r₁ : ℝ) :=
      coe_projRat hr₁0.le (hr₁s₁.trans (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le)))
    have hs₁_coe : (projRat s₁ : ℝ) = (s₁ : ℝ) :=
      coe_projRat (hr₁0.le.trans hr₁s₁) (hs₁r₂.le.trans (hr₂s₂.trans hs₂1.le))
    have hr₂_coe : (projRat r₂ : ℝ) = (r₂ : ℝ) :=
      coe_projRat (hr₁0.le.trans (hr₁s₁.trans hs₁r₂.le)) (hr₂s₂.trans hs₂1.le)
    have hs₂_coe : (projRat s₂ : ℝ) = (s₂ : ℝ) :=
      coe_projRat (hr₁0.le.trans (hr₁s₁.trans (hs₁r₂.le.trans hr₂s₂))) hs₂1.le
    have h1 := sInf_Icc_eq_of_subset_mem (projRat_le hr₁s₁)
      (Subtype.coe_le_coe.mp (hr₁_coe ▸ hr₁1.le))
      (Subtype.coe_le_coe.mp (hs₁_coe ▸ (hs₁y.trans (hs₂y.trans hs₂R)).le))
      (Subtype.coe_le_coe.mp (hr₁_coe ▸ hr₁2.le))
      (Subtype.coe_le_coe.mp (hs₁_coe ▸ hs₁x.le)) hx_min
    have h2 := sInf_Icc_eq_of_subset_mem (projRat_le hr₂s₂)
      (Subtype.coe_le_coe.mp
        (hr₂_coe ▸ (hr₁1.trans (hr₁2.trans (hs₁x.trans hr₂s))).le))
      (Subtype.coe_le_coe.mp (hs₂_coe ▸ hs₂R.le))
      (Subtype.coe_le_coe.mp (hr₂_coe ▸ hr₂y.le))
      (Subtype.coe_le_coe.mp (hs₂_coe ▸ hs₂y.le)) hy_min
    exact hdist r₁ s₁ r₂ s₂ hr₁0 hr₁s₁ hs₁r₂ hr₂s₂ hs₂1 (h1.trans h2.symm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsep hlt h1L h2R h1inf h2inf
  · exact hsep hgt h2L h1R h2inf h1inf

/-- Intervals with disjoint interiors and strictly interior minimizers on a good excursion path
receive distinct canonical indices `excursionMinIdx`. -/
theorem excursionMinIdx_injOn_disjoint {e : C(unitInterval, ℝ)} (he : IsGoodExcursionPath e)
    {a₁ b₁ a₂ b₂ : unitInterval}
    (hdisj : Disjoint (Set.Ioo (min a₁ b₁) (max a₁ b₁)) (Set.Ioo (min a₂ b₂) (max a₂ b₂)))
    (hm₁ : intervalArgmin e (min a₁ b₁) (max a₁ b₁) ∈ Set.Ioo (min a₁ b₁) (max a₁ b₁))
    (hm₂ : intervalArgmin e (min a₂ b₂) (max a₂ b₂) ∈ Set.Ioo (min a₂ b₂) (max a₂ b₂)) :
    excursionMinIdx e a₁ b₁ ≠ excursionMinIdx e a₂ b₂ :=
  excursionMinIdx_ne_of_ne he hm₁ hm₂ fun heq ↦ Set.disjoint_left.mp hdisj hm₁ (heq ▸ hm₂)

/-- `excursionMinIdx` is injective across adjacent intervals `[X j.castSucc, X j.succ]` of any
strictly monotone grid `X : Fin (n + 1) → unitInterval` with interior minimizers. -/
theorem excursionMinIdx_injOn_strictMono {n : ℕ} {e : C(unitInterval, ℝ)}
    (he : IsGoodExcursionPath e) {X : Fin (n + 1) → unitInterval} (hX : StrictMono X)
    (hm : ∀ j : Fin n, intervalArgmin e (X j.castSucc) (X j.succ) ∈
      Set.Ioo (X j.castSucc) (X j.succ)) :
    Function.Injective fun j : Fin n ↦ excursionMinIdx e (X j.castSucc) (X j.succ) := by
  intro i j hij
  by_contra hne
  have hm_i : intervalArgmin e (min (X i.castSucc) (X i.succ))
      (max (X i.castSucc) (X i.succ)) ∈
      Set.Ioo (min (X i.castSucc) (X i.succ)) (max (X i.castSucc) (X i.succ)) := by
    have hle := (hX (Fin.castSucc_lt_succ (i := i))).le
    simpa only [min_eq_left hle, max_eq_right hle] using hm i
  have hm_j : intervalArgmin e (min (X j.castSucc) (X j.succ))
      (max (X j.castSucc) (X j.succ)) ∈
      Set.Ioo (min (X j.castSucc) (X j.succ)) (max (X j.castSucc) (X j.succ)) := by
    have hle := (hX (Fin.castSucc_lt_succ (i := j))).le
    simpa only [min_eq_left hle, max_eq_right hle] using hm j
  have hdisj : Disjoint (Set.Ioo (min (X i.castSucc) (X i.succ)) (max (X i.castSucc) (X i.succ)))
      (Set.Ioo (min (X j.castSucc) (X j.succ)) (max (X j.castSucc) (X j.succ))) := by
    have hle_i := (hX (Fin.castSucc_lt_succ (i := i))).le
    have hle_j := (hX (Fin.castSucc_lt_succ (i := j))).le
    rw [min_eq_left hle_i, max_eq_right hle_i, min_eq_left hle_j, max_eq_right hle_j]
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · exact Set.disjoint_left.mpr fun t hti htj ↦ (hti.2.trans_le (hX.monotone
        (show i.succ ≤ j.castSucc from Fin.succ_le_castSucc_iff.mpr hij'))).not_gt htj.1
    · exact Set.disjoint_left.mpr fun t hti htj ↦ (htj.2.trans_le (hX.monotone
        (show j.succ ≤ i.castSucc from Fin.succ_le_castSucc_iff.mpr hji'))).not_gt hti.1
  exact excursionMinIdx_injOn_disjoint he hdisj hm_i hm_j hij

/-- Nondegeneracy witness: `C(unitInterval, ℝ)` is nontrivial and `vervaatExcursionMeasure`
is distinct from `stdBrownianBridgeMeasure`. -/
theorem exists_stdBrownianExcursionMeasure_witness :
    Nontrivial C(unitInterval, ℝ) ∧
      vervaatExcursionMeasure ≠ stdBrownianBridgeMeasure := by
  refine ⟨⟨⟨0, ContinuousMap.const unitInterval 1, fun h ↦
    one_ne_zero (DFunLike.congr_fun h 0).symm⟩⟩, fun heq ↦ ?_⟩
  have hneg : ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)), ∃ t : unitInterval, e t < 0 := by
    rw [heq]; exact ae_min_neg_stdBrownianBridge
  have hnonneg : ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ t : unitInterval, 0 ≤ e t := by
    refine ae_isGoodExcursionPath_stdBrownianExcursion.mono fun e he t ↦ ?_
    obtain ⟨h0, h1, hpos, _⟩ := (isGoodExcursionPath_iff e).mp he
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
    · rw [show t = 0 from Subtype.ext ht0.symm, h0]
    · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
      · rw [show t = 1 from Subtype.ext ht1, h1]
      · exact (hpos t ⟨ht0, ht1⟩).le
  have hbot : ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)), False := by
    filter_upwards [hneg, hnonneg] with e ⟨t, ht⟩ hnn
    exact ht.not_ge (hnn t)
  exact absurd (ae_iff.mp hbot) (by simp)

end ExcursionRegularityAndIndex

end ProbabilityTheory
