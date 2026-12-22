module

public import PaperLib.Probability.BrownianMotion.SubBridge

/-!
# Excursion Time Reversal and Rational-Endpoint Sample-Path Regularity

This module proves time-reversal invariance of `vervaatExcursionMeasure` and establishes the
local rational-interval regularity properties of standard Brownian excursions needed for
`IsGoodExcursionPath`:

1. **Time-reversal invariance (`ProbabilityTheory.stdBrownianExcursionMeasure_map_bridgeReverse`)**:
   Vervaat shifts commute with `bridgeReverse` almost surely under `stdBrownianBridgeMeasure`,
   yielding invariance of `vervaatExcursionMeasure` under `bridgeReverse`.
2. **Good excursion paths (`ProbabilityTheory.IsGoodExcursionPath`)**:
   paths vanishing at `0` and `1`, strictly positive on `(0, 1)`, nowhere monotone and nowhere
   antitone on every nondegenerate rational subinterval, and attaining distinct infima on disjoint
   closed rational intervals in `(0, 1)`.
3. **Rational-endpoint and singleton separation
   (`ProbabilityTheory.ae_not_min_at_rat_left_stdBrownianExcursion`,
   `ProbabilityTheory.ae_singleton_ne_interval_min_stdBrownianExcursion`)**:
   orthogonal sub-bridge decoupling (`subBridge` / `outsideBridge`) combined with running-maximum
   folded-normal bounds rules out rational left-endpoint minima and singleton-vs-interval ties.

## Main declarations

* `ProbabilityTheory.stdBrownianExcursionMeasure_map_bridgeReverse`.
* `ProbabilityTheory.IsGoodExcursionPath`, `ProbabilityTheory.isGoodExcursionPath_def`,
  `ProbabilityTheory.isGoodExcursionPath_iff`.
* `ProbabilityTheory.exists_vervaatTransform_lt_symm_globalArgmin`,
  `ProbabilityTheory.ae_not_min_at_rat_left_stdBrownianExcursion`,
  `ProbabilityTheory.ae_singleton_ne_interval_min_stdBrownianExcursion`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

private lemma isCompact_image_Icc (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsCompact (γ '' Set.Icc a b) :=
  isCompact_Icc.image γ.continuous

private lemma sInf_image_Icc_mem (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    sInf (γ '' Set.Icc a b) ∈ γ '' Set.Icc a b :=
  (isCompact_image_Icc γ a b).sInf_mem ((nonempty_Icc.mpr hab).image γ)

private def projRat (q : ℚ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (q : ℝ)

private lemma coe_projRat {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (projRat q : ℝ) = (q : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ) = (q : ℝ)
  rw [Set.coe_projIcc, min_eq_right (by exact_mod_cast hq1), max_eq_right (by exact_mod_cast hq0)]

private lemma projRat_lt {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    projRat p < projRat q := by
  rw [← Subtype.coe_lt_coe, coe_projRat hp0 (hpq.le.trans hq1),
    coe_projRat (hp0.trans hpq.le) hq1]
  exact_mod_cast hpq

private lemma projRat_lt_one {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    projRat q < (1 : unitInterval) :=
  Subtype.coe_lt_coe.mp (by rw [coe_projRat hq0 hq1.le]; change (q : ℝ) < 1; exact_mod_cast hq1)

/-- **Time-reversal invariance of `vervaatExcursionMeasure`** under `bridgeReverse`. -/
theorem stdBrownianExcursionMeasure_map_bridgeReverse :
    (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse =
      vervaatExcursionMeasure := by
  rw [coe_vervaatExcursionMeasure,
    Measure.map_map continuous_bridgeReverse.measurable measurable_vervaatTransform]
  have hcomm : (bridgeReverse ∘ vervaatTransform) =ᵐ[(stdBrownianBridgeMeasure :
      Measure C(unitInterval, ℝ))] (vervaatTransform ∘ bridgeReverse) := by
    filter_upwards [ae_eval_zero_one_stdBrownianBridge,
      ae_unique_globalArgmin_stdBrownianBridge] with γ ⟨h0, h1⟩ ⟨hτ_Ioo, huniq⟩
    simp only [Function.comp_apply]
    have hpin1 : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
    have hrev0 : bridgeReverse γ 0 = 0 := by simpa [bridgeReverse_apply] using h1
    have hrev1 : bridgeReverse γ 1 = 0 := by simpa [bridgeReverse_apply] using h0
    have hpin2 : vervaatPin (bridgeReverse γ) = bridgeReverse γ :=
      vervaatPin_eq_self hrev0 hrev1
    have hrange : Set.range (bridgeReverse γ) = Set.range γ := by
      ext z; constructor <;> rintro ⟨t, rfl⟩
      · exact ⟨unitInterval.symm t, rfl⟩
      · exact ⟨unitInterval.symm t, by simp [bridgeReverse_apply]⟩
    have hτ_rev : unitIntervalArgmin (bridgeReverse γ) =
      unitInterval.symm (unitIntervalArgmin γ) := by
      apply le_antisymm
      · refine globalArgmin_le_of_eq_sInf (bridgeReverse γ) ?_
        rw [hrange, ← apply_globalArgmin_eq_sInf γ, bridgeReverse_apply, unitInterval.symm_symm]
      · have hmem : bridgeReverse γ (unitIntervalArgmin (bridgeReverse γ)) =
        sInf (Set.range γ) := by
          rw [← hrange]; exact apply_globalArgmin_eq_sInf (bridgeReverse γ)
        rw [bridgeReverse_apply] at hmem
        have heq := huniq (unitInterval.symm (unitIntervalArgmin (bridgeReverse γ))) hmem
        have := congrArg unitInterval.symm heq
        simpa using this.ge
    let τ := unitIntervalArgmin γ
    have hτ1 : unitIntervalArgmin (vervaatPin γ) = τ := congrArg unitIntervalArgmin hpin1
    have hτ2 : unitIntervalArgmin (vervaatPin (bridgeReverse γ)) = unitInterval.symm τ :=
      (congrArg unitIntervalArgmin hpin2).trans hτ_rev
    have hp1_app : ∀ u : unitInterval, vervaatPin γ u = γ u := fun u ↦ congrArg (fun f ↦ f u) hpin1
    have hp2_app : ∀ u : unitInterval, vervaatPin (bridgeReverse γ) u = γ (unitInterval.symm u) :=
      fun u ↦ congrArg (fun f ↦ f u) hpin2
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ_Ioo.1
    have hτ_lt1 : (τ : ℝ) < 1 := hτ_Ioo.2
    ext t
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
    · have ht_eq : t = 0 := Subtype.ext ht0.symm
      rw [ht_eq, bridgeReverse_apply, unitInterval.symm_zero, vervaatTransform_one,
        vervaatTransform_zero]
    · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
      · have ht_eq : t = 1 := Subtype.ext ht1
        rw [ht_eq, bridgeReverse_apply, unitInterval.symm_one, vervaatTransform_zero,
          vervaatTransform_one]
      · rw [bridgeReverse_apply, vervaatTransform_apply, vervaatTransform_apply]
        have hsub_τ : γ (unitIntervalArgmin (vervaatPin γ)) =
            γ (unitInterval.symm (unitIntervalArgmin (vervaatPin (bridgeReverse γ)))) := by
          rw [hτ1, hτ2, unitInterval.symm_symm]
        rcases lt_trichotomy (t : ℝ) (τ : ℝ) with htt | htt | htt
        · have hb1 : ¬ ((unitIntervalArgmin (vervaatPin γ) : ℝ) +
              (unitInterval.symm t : ℝ) ≤ 1) := by
            rw [hτ1, unitInterval.coe_symm_eq]; linarith
          have hb2 : (unitIntervalArgmin (vervaatPin (bridgeReverse γ)) : ℝ) + (t : ℝ) ≤ 1 := by
            rw [hτ2, unitInterval.coe_symm_eq]; linarith
          rw [dite_eq_right_of_eq_false (eq_false hb1), dite_eq_left_of_eq_true (eq_true hb2),
            hp1_app, hp1_app, hp2_app, hp2_app, hsub_τ]
          congr 2
          exact Subtype.ext (by simp [hτ1, hτ2, unitInterval.coe_symm_eq]; ring)
        · have hb1 : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (unitInterval.symm t : ℝ) ≤ 1 := by
            rw [hτ1, unitInterval.coe_symm_eq, htt]; linarith
          have hb2 : (unitIntervalArgmin (vervaatPin (bridgeReverse γ)) : ℝ) + (t : ℝ) ≤ 1 := by
            rw [hτ2, unitInterval.coe_symm_eq, htt]; linarith
          rw [dite_eq_left_of_eq_true (eq_true hb1), dite_eq_left_of_eq_true (eq_true hb2),
            hp1_app, hp1_app, hp2_app, hp2_app, hsub_τ]
          have he1 : γ ⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (unitInterval.symm t : ℝ),
              add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1
                  (unitInterval.symm t).property.1, hb1⟩ =
              γ 1 :=
            congrArg γ (Subtype.ext (by simp [hτ1, unitInterval.coe_symm_eq, htt]))
          have he2 : γ (unitInterval.symm ⟨(unitIntervalArgmin (vervaatPin (bridgeReverse γ)) : ℝ) +
              (t : ℝ), add_nonneg (unitIntervalArgmin (vervaatPin
                  (bridgeReverse γ))).property.1 t.property.1,
              hb2⟩) = γ (unitInterval.symm 1) :=
            congrArg (fun u ↦ γ (unitInterval.symm u))
              (Subtype.ext (by simp [hτ2, unitInterval.coe_symm_eq, htt]))
          rw [he1, he2, h1, unitInterval.symm_one, h0]
        · have hb1 : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (unitInterval.symm t : ℝ) ≤ 1 := by
            rw [hτ1, unitInterval.coe_symm_eq]; linarith
          have hb2 : ¬ ((unitIntervalArgmin (vervaatPin (bridgeReverse γ)) : ℝ) + (t : ℝ) ≤ 1) := by
            rw [hτ2, unitInterval.coe_symm_eq]; linarith
          rw [dite_eq_left_of_eq_true (eq_true hb1), dite_eq_right_of_eq_false (eq_false hb2),
            hp1_app, hp1_app, hp2_app, hp2_app, hsub_τ]
          congr 2
          exact Subtype.ext (by simp [hτ1, hτ2, unitInterval.coe_symm_eq]; ring)
  rw [Measure.map_congr hcomm,
    ← Measure.map_map measurable_vervaatTransform continuous_bridgeReverse.measurable,
    stdBrownianBridgeMeasure_map_bridgeReverse]

/-- **Good Brownian excursion path**: vanishes at `0` and `1`, stays strictly positive on `(0, 1)`,
is nowhere monotone and nowhere antitone on every rational subinterval `[p, q] ⊆ [0, 1]`, and
takes distinct infima on every pair of disjoint closed rational intervals in `(0, 1)`. -/
def IsGoodExcursionPath (e : C(unitInterval, ℝ)) : Prop :=
  e 0 = 0 ∧ e 1 = 0 ∧
    (∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t) ∧
    (∀ (p q : ℚ), 0 ≤ p → p < q → q ≤ 1 →
      ¬ MonotoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
          (Set.projIcc 0 1 zero_le_one (q : ℝ))) ∧
      ¬ AntitoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
          (Set.projIcc 0 1 zero_le_one (q : ℝ)))) ∧
    (∀ (p₁ q₁ p₂ q₂ : ℚ), 0 < p₁ → p₁ ≤ q₁ → q₁ < p₂ → p₂ ≤ q₂ → q₂ < 1 →
      sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₁ : ℝ))
          (Set.projIcc 0 1 zero_le_one (q₁ : ℝ))) ≠
      sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₂ : ℝ))
          (Set.projIcc 0 1 zero_le_one (q₂ : ℝ))))

/-- Definitional unfolding of `IsGoodExcursionPath`. -/
theorem isGoodExcursionPath_def (e : C(unitInterval, ℝ)) :
    IsGoodExcursionPath e ↔
      e 0 = 0 ∧ e 1 = 0 ∧
        (∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t) ∧
        (∀ (p q : ℚ), 0 ≤ p → p < q → q ≤ 1 →
          ¬ MonotoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
              (Set.projIcc 0 1 zero_le_one (q : ℝ))) ∧
          ¬ AntitoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
              (Set.projIcc 0 1 zero_le_one (q : ℝ)))) ∧
        (∀ (p₁ q₁ p₂ q₂ : ℚ), 0 < p₁ → p₁ ≤ q₁ → q₁ < p₂ → p₂ ≤ q₂ → q₂ < 1 →
          sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₁ : ℝ))
              (Set.projIcc 0 1 zero_le_one (q₁ : ℝ))) ≠
          sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₂ : ℝ))
              (Set.projIcc 0 1 zero_le_one (q₂ : ℝ)))) := Iff.rfl

/-- Simp equivalence for `IsGoodExcursionPath`. -/
@[simp, grind =]
theorem isGoodExcursionPath_iff (e : C(unitInterval, ℝ)) :
    IsGoodExcursionPath e ↔
      e 0 = 0 ∧ e 1 = 0 ∧
        (∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t) ∧
        (∀ (p q : ℚ), 0 ≤ p → p < q → q ≤ 1 →
          ¬ MonotoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
              (Set.projIcc 0 1 zero_le_one (q : ℝ))) ∧
          ¬ AntitoneOn e (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
              (Set.projIcc 0 1 zero_le_one (q : ℝ)))) ∧
        (∀ (p₁ q₁ p₂ q₂ : ℚ), 0 < p₁ → p₁ ≤ q₁ → q₁ < p₂ → p₂ ≤ q₂ → q₂ < 1 →
          sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₁ : ℝ))
              (Set.projIcc 0 1 zero_le_one (q₁ : ℝ))) ≠
          sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₂ : ℝ))
              (Set.projIcc 0 1 zero_le_one (q₂ : ℝ)))) := Iff.rfl

/-- For a bridge path `γ` vanishing at `0` and `1` and taking negative values arbitrarily near `0`
and `1`, `vervaatTransform γ` takes strictly smaller values on both sides of the wrap point
`unitInterval.symm (unitIntervalArgmin γ)`. -/
theorem exists_vervaatTransform_lt_symm_globalArgmin
    {γ : C(unitInterval, ℝ)} (h0 : γ 0 = 0) (h1 : γ 1 = 0)
    (hnear : (∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) ≤ ε ∧ γ t < 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 1 - ε ≤ (t : ℝ) ∧ (t : ℝ) < 1 ∧ γ t < 0)) :
    (∀ b : unitInterval, unitInterval.symm (unitIntervalArgmin γ) < b →
      ∃ t ∈ Set.Ioc (unitInterval.symm (unitIntervalArgmin γ)) b,
        vervaatTransform γ t < vervaatTransform γ (unitInterval.symm (unitIntervalArgmin γ))) ∧
    (∀ a : unitInterval, a < unitInterval.symm (unitIntervalArgmin γ) →
      ∃ t ∈ Set.Ico a (unitInterval.symm (unitIntervalArgmin γ)),
        vervaatTransform γ t < vervaatTransform γ (unitInterval.symm (unitIntervalArgmin γ))) := by
  let τ := unitIntervalArgmin γ
  let u₀ := unitInterval.symm τ
  have hpin : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
  have hτ_pin : unitIntervalArgmin (vervaatPin γ) = τ := congrArg unitIntervalArgmin hpin
  have hp_app : ∀ u, vervaatPin γ u = γ u := fun u ↦ congrArg (fun f ↦ f u) hpin
  have hu₀_val : vervaatTransform γ u₀ = -γ τ := by
    have hle1 : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (u₀ : ℝ) ≤ 1 := by
      rw [hτ_pin]; simp [u₀, unitInterval.coe_symm_eq]
    rw [vervaatTransform_apply, dite_eq_left_of_eq_true (eq_true hle1), hp_app, hp_app]
    have h1u : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (u₀ : ℝ),
        add_nonneg (unitIntervalArgmin
            (vervaatPin γ)).property.1 u₀.property.1, hle1⟩ : unitInterval) = 1 := by
      ext; simp [hτ_pin, u₀, unitInterval.coe_symm_eq]
    rw [h1u, h1, hτ_pin]; ring
  constructor
  · intro b hlt
    obtain ⟨s, hs0, hs_le, hγs⟩ := hnear.1 ((b : ℝ) - (u₀ : ℝ))
      (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))
    let t : unitInterval :=
        ⟨(u₀ : ℝ) + (s : ℝ), add_nonneg u₀.property.1 s.property.1, by linarith [b.property.2]⟩
    have hnot : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by
      rw [hτ_pin]; change ¬ (τ : ℝ) + ((u₀ : ℝ) + (s : ℝ)) ≤ 1
      simp only [u₀, unitInterval.coe_symm_eq]; linarith
    refine ⟨t, ⟨Subtype.coe_lt_coe.mp (by change (u₀ : ℝ) < (u₀ : ℝ) + (s : ℝ); linarith),
        Subtype.coe_le_coe.mp (by change (u₀ : ℝ) + (s : ℝ) ≤ (b : ℝ); linarith)⟩, ?_⟩
    rw [vervaatTransform_apply, dite_eq_right_of_eq_false (eq_false hnot), hp_app, hp_app, hu₀_val]
    have harg : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
        sub_nonneg.mpr (not_le.mp hnot).le,
        by linarith [(unitIntervalArgmin
            (vervaatPin γ)).property.2, t.property.2]⟩ : unitInterval) = s := by
      ext; simp [hτ_pin, t, u₀, unitInterval.coe_symm_eq]; ring
    rw [harg, hτ_pin]; linarith
  · intro a hlt
    obtain ⟨s, hs_ge, hs1, hγs⟩ := hnear.2 ((u₀ : ℝ) - (a : ℝ))
      (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))
    let t : unitInterval :=
        ⟨(s : ℝ) + (u₀ : ℝ) - 1, by linarith [a.property.1], by linarith [u₀.property.2]⟩
    have hle : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by
      rw [hτ_pin]; change (τ : ℝ) + ((s : ℝ) + (u₀ : ℝ) - 1) ≤ 1
      simp only [u₀, unitInterval.coe_symm_eq]; linarith
    refine ⟨t, ⟨Subtype.coe_le_coe.mp (by change (a : ℝ) ≤ (s : ℝ) + (u₀ : ℝ) - 1; linarith),
        Subtype.coe_lt_coe.mp (by change (s : ℝ) + (u₀ : ℝ) - 1 < (u₀ : ℝ); linarith)⟩, ?_⟩
    rw [vervaatTransform_apply, dite_eq_left_of_eq_true (eq_true hle), hp_app, hp_app, hu₀_val]
    have harg : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
        add_nonneg (unitIntervalArgmin
            (vervaatPin γ)).property.1 t.property.1, hle⟩ : unitInterval) = s := by
      ext; simp [hτ_pin, t, u₀, unitInterval.coe_symm_eq]; ring
    rw [harg, hτ_pin]; linarith

private lemma globalArgmin_eq_intervalArgmin_outsideBridge
    {a b c d : unitInterval} (hab : a ≤ b) (hdisj : b ≤ c ∨ d ≤ a)
    {γ : C(unitInterval, ℝ)} (hmem : unitIntervalArgmin γ ∈ Set.Icc a b) :
    intervalArgmin (outsideBridge c d γ) a b = unitIntervalArgmin γ := by
  have heq_on : ∀ t ∈ Set.Icc a b, outsideBridge c d γ t = γ t := fun t ht ↦
    outsideBridge_apply_of_not_mem_Ioo
      (hdisj.imp (fun h ↦ ht.2.trans h) (fun h ↦ h.trans ht.1)) γ
  have hmin_out : outsideBridge c d γ (unitIntervalArgmin γ) =
      sInf (outsideBridge c d γ '' Set.Icc a b) := by
    refine le_antisymm ?_ (csInf_le (isCompact_image_Icc _ a b).bddBelow ⟨_, hmem, rfl⟩)
    refine le_csInf ((nonempty_Icc.mpr hab).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [heq_on _ hmem, heq_on t ht]
    exact apply_globalArgmin_le γ t
  refine le_antisymm (intervalArgmin_le_of_eq_sInf _ hab hmem hmin_out) ?_
  have hσ_mem := intervalArgmin_mem_Icc (outsideBridge c d γ) hab
  refine globalArgmin_le_of_eq_sInf γ ?_
  refine le_antisymm ?_ (csInf_le (isCompact_range γ.continuous).bddBelow (Set.mem_range_self _))
  rw [← apply_globalArgmin_eq_sInf γ, ← heq_on _ hσ_mem, ← heq_on _ hmem]
  exact apply_intervalArgmin_le _ hab hmem

private lemma measure_globalArgmin_eq_zero {t₀ : unitInterval} (ht0 : 0 < t₀) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {γ | unitIntervalArgmin γ = t₀} =
      0 := by
  have hae := ae_interior_min_at_stdBrownianBridge ht0
  rw [ae_iff] at hae
  refine measure_mono_null (fun γ hγ ↦ ?_) hae
  simp only [mem_ofPred_eq] at hγ
  intro ⟨_, hlt⟩
  have hle : γ t₀ ≤ sInf (γ '' Set.Icc (0 : unitInterval) t₀) := by
    conv_lhs => rw [← hγ, apply_globalArgmin_eq_sInf γ]
    exact csInf_le_csInf (isCompact_range γ.continuous).bddBelow
      ((nonempty_Icc.mpr ht0.le).image γ) (Set.image_subset_range _ _)
  exact hlt.not_ge hle

private lemma measure_preimage_subBridge_outsideBridge_eq_zero
    {c₀ d₀ : unitInterval} (hcd : c₀ < d₀)
    {B : Set (C(unitInterval, ℝ) × C(unitInterval, ℝ))} (hB : MeasurableSet B)
    (hslice : ∀ η : C(unitInterval, ℝ),
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {ξ | (ξ, η) ∈ B} = 0) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ((fun γ ↦ (rescaleSubBridge c₀ d₀ γ, outsideBridge c₀ d₀ γ)) ⁻¹' B) = 0 := by
  let μB : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have hm_res : Measurable (rescaleSubBridge c₀ d₀) :=
    (continuous_rescaleSubBridge c₀ d₀).measurable
  have hm_out : Measurable (outsideBridge c₀ d₀) :=
    (continuous_outsideBridge c₀ d₀).measurable
  have hprod_eq :
      μB.map (fun γ ↦ (rescaleSubBridge c₀ d₀ γ, outsideBridge c₀ d₀ γ)) =
        μB.prod (μB.map (outsideBridge c₀ d₀)) := by
    rw [(indepFun_rescaleSubBridge_outsideBridge hcd).map_prod_eq_prod_map_map
      hm_res.aemeasurable hm_out.aemeasurable, (hasLaw_rescale_subBridge hcd).map_eq]
  rw [← Measure.map_apply (hm_res.prodMk hm_out) hB, hprod_eq, ← Measure.prod_swap,
    Measure.map_apply measurable_swap hB, Measure.prod_apply (measurable_swap hB)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_swap hB))).mpr ?_
  exact Eventually.of_forall hslice

private lemma subBridge_add_outsideBridge_rescaled {c₀ d₀ : unitInterval} (hcd : c₀ < d₀)
    (γ : C(unitInterval, ℝ)) (w : unitInterval) :
    let s := Set.projIcc (0 : ℝ) 1 zero_le_one ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ))
    let L := Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
      ((outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) / ((d₀ : ℝ) - (c₀ : ℝ)))
    γ s = Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * (rescaleSubBridge c₀ d₀ γ w + L * (w : ℝ)) +
      outsideBridge c₀ d₀ γ c₀ := by
  intro s L
  have hΔ : 0 < (d₀ : ℝ) - (c₀ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)
  have h0 : 0 ≤ (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) :=
    add_nonneg c₀.property.1 (mul_nonneg hΔ.le w.property.1)
  have h1 : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) ≤ 1 := by
    nlinarith [hΔ.le, w.property.2, d₀.property.2]
  have hs_coe : (s : ℝ) = (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) := by
    change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]
  have hs_mem : s ∈ Set.Icc c₀ d₀ :=
    ⟨Subtype.coe_le_coe.mp (by rw [hs_coe]; nlinarith [w.property.1, hΔ.le]),
      Subtype.coe_le_coe.mp (by rw [hs_coe]; nlinarith [w.property.2, hΔ.le])⟩
  have hsplit : γ s = subBridge c₀ d₀ γ s + outsideBridge c₀ d₀ γ s :=
    congrArg (fun f : C(unitInterval, ℝ) ↦ f s) (subBridge_add_outsideBridge c₀ d₀ γ).symm
  have hsub_eq : Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * rescaleSubBridge c₀ d₀ γ w =
      subBridge c₀ d₀ γ s := by
    rw [rescaleSubBridge_apply hcd, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hΔ).ne', one_mul]
  have hout_c : outsideBridge c₀ d₀ γ c₀ = γ c₀ :=
    outsideBridge_apply_of_not_mem_Ioo (Or.inl le_rfl) γ
  have hout_d : outsideBridge c₀ d₀ γ d₀ = γ d₀ :=
    outsideBridge_apply_of_not_mem_Ioo (Or.inr le_rfl) γ
  have hout_s : outsideBridge c₀ d₀ γ s =
      (1 - (w : ℝ)) * outsideBridge c₀ d₀ γ c₀ + (w : ℝ) * outsideBridge c₀ d₀ γ d₀ := by
    rw [outsideBridge_apply_of_mem_Icc hcd hs_mem, hout_c, hout_d, hs_coe]
    have hd1 : ((d₀ : ℝ) - ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ))) /
        ((d₀ : ℝ) - (c₀ : ℝ)) = 1 - (w : ℝ) := by field_simp [hΔ.ne']; ring
    have hd2 : ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) - (c₀ : ℝ)) /
        ((d₀ : ℝ) - (c₀ : ℝ)) = (w : ℝ) := by field_simp [hΔ.ne']; ring
    rw [hd1, hd2]
  have hsq : Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) =
      (d₀ : ℝ) - (c₀ : ℝ) := Real.mul_self_sqrt hΔ.le
  have hL : Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * (L * (w : ℝ)) =
      (w : ℝ) * (outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) := by
    dsimp only [L]
    calc Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
          (Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
            ((outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) /
              ((d₀ : ℝ) - (c₀ : ℝ))) * (w : ℝ))
        = (Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ))) *
            ((outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) /
              ((d₀ : ℝ) - (c₀ : ℝ))) * (w : ℝ) := by ring
      _ = ((d₀ : ℝ) - (c₀ : ℝ)) *
            ((outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) /
              ((d₀ : ℝ) - (c₀ : ℝ))) * (w : ℝ) := by rw [hsq]
      _ = (w : ℝ) * (outsideBridge c₀ d₀ γ d₀ - outsideBridge c₀ d₀ γ c₀) := by
            field_simp [hΔ.ne']
  rw [hsplit, mul_add, hsub_eq, hL, hout_s]; ring

private lemma ae_not_min_at_rat_left_piece
    {p q a b c d δ : ℚ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    (ha0 : 0 < a) (hab_rat : a < b) (hb1 : b < 1)
    (hc0 : 0 < c) (hcd_rat : c < d) (hd1 : d < 1)
    (hdisj_rat : b < c ∨ d < a) (hδ0 : 0 < δ) (hδqp : δ ≤ q - p)
    (hcase : (b + p < 1 ∧ c < a + p ∧ b + p + δ < d) ∨
      (1 < a + p ∧ c < a + p - 1 ∧ b + p - 1 + δ < d)) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ({γ : C(unitInterval, ℝ) | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Icc (projRat a) (projRat b)} ∩
        (vervaatTransform ⁻¹'
          {e : C(unitInterval, ℝ) | sInf (e '' Set.Icc (projRat p) (projRat q)) =
            e (projRat p)})) = 0 := by
  let p₀ := projRat p
  let q₀ := projRat q
  let a₀ := projRat a; let b₀ := projRat b; let c₀ := projRat c; let d₀ := projRat d
  have hab : a₀ ≤ b₀ := (projRat_lt ha0.le hab_rat hb1.le).le
  have hcd : c₀ < d₀ := projRat_lt hc0.le hcd_rat hd1.le
  have hdisj : b₀ ≤ c₀ ∨ d₀ ≤ a₀ := hdisj_rat.imp
    (fun h ↦ (projRat_lt (ha0.le.trans hab_rat.le) h (hcd_rat.le.trans hd1.le)).le)
    (fun h ↦ (projRat_lt (hc0.le.trans hcd_rat.le) h (hab_rat.le.trans hb1.le)).le)
  have hΔ : 0 < (d₀ : ℝ) - (c₀ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)
  have ha_coe : (a₀ : ℝ) = (a : ℝ) := coe_projRat ha0.le (hab_rat.le.trans hb1.le)
  have hb_coe : (b₀ : ℝ) = (b : ℝ) := coe_projRat (ha0.le.trans hab_rat.le) hb1.le
  have hc_coe : (c₀ : ℝ) = (c : ℝ) := coe_projRat hc0.le (hcd_rat.le.trans hd1.le)
  have hd_coe : (d₀ : ℝ) = (d : ℝ) := coe_projRat (hc0.le.trans hcd_rat.le) hd1.le
  have hp_coe : (p₀ : ℝ) = (p : ℝ) := coe_projRat hp0.le (hpq.le.trans hq1.le)
  have hq_coe : (q₀ : ℝ) = (q : ℝ) := coe_projRat (hp0.le.trans hpq.le) hq1.le
  let σFn : C(unitInterval, ℝ) → unitInterval := fun η ↦ intervalArgmin η a₀ b₀
  have hσ_meas : Measurable σFn :=
    measurable_intervalArgmin.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  let sShift : unitInterval → ℝ := fun σ₀ ↦
    if b + p < 1 then (σ₀ : ℝ) + (p : ℝ) else (σ₀ : ℝ) + (p : ℝ) - 1
  have hsShift_cont : Continuous sShift := by
    by_cases hb : b + p < 1
    · simp only [sShift, hb, ↓reduceIte]; exact continuous_subtypeVal.add continuous_const
    · simp only [sShift, hb, ↓reduceIte]
      exact (continuous_subtypeVal.add continuous_const).sub continuous_const
  let uFn : C(unitInterval, ℝ) → unitInterval := fun η ↦
    Set.projIcc 0 1 zero_le_one ((sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)))
  let vFn : C(unitInterval, ℝ) → unitInterval := fun η ↦
    Set.projIcc 0 1 zero_le_one ((sShift (σFn η) + (δ : ℝ) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)))
  have hu_meas : Measurable uFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
      (((hsShift_cont.measurable.comp hσ_meas).sub_const _).div_const _)
  have hv_meas : Measurable vFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
      ((((hsShift_cont.measurable.comp hσ_meas).add_const _).sub_const _).div_const _)
  have hs_bounds : ∀ η : C(unitInterval, ℝ),
      (c₀ : ℝ) < sShift (σFn η) ∧ sShift (σFn η) + (δ : ℝ) < (d₀ : ℝ) := fun η ↦ by
    have hmem := intervalArgmin_mem_Icc η hab
    have hσ_ge : (a : ℝ) ≤ (σFn η : ℝ) := ha_coe ▸ hmem.1
    have hσ_le : (σFn η : ℝ) ≤ (b : ℝ) := hb_coe ▸ hmem.2
    rcases hcase with ⟨hb1', hca, hbd⟩ | ⟨_, hca, hbd⟩
    · simp only [sShift, hb1', ↓reduceIte, hc_coe, hd_coe]
      have h1' : (c : ℝ) < (a : ℝ) + (p : ℝ) := by exact_mod_cast hca
      have h2' : (b : ℝ) + (p : ℝ) + (δ : ℝ) < (d : ℝ) := by exact_mod_cast hbd
      exact ⟨by linarith, by linarith⟩
    · have hnot : ¬ b + p < 1 := by linarith
      simp only [sShift, hnot, ↓reduceIte, hc_coe, hd_coe]
      have h1' : (c : ℝ) < (a : ℝ) + (p : ℝ) - 1 := by exact_mod_cast hca
      have h2' : (b : ℝ) + (p : ℝ) - 1 + (δ : ℝ) < (d : ℝ) := by exact_mod_cast hbd
      exact ⟨by linarith, by linarith⟩
  have hu_coe (η : C(unitInterval, ℝ)) :
      (uFn η : ℝ) = (sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)) := by
    obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [Set.coe_projIcc, min_eq_right ((div_le_one hΔ).mpr (by linarith)),
      max_eq_right (div_nonneg (sub_nonneg.mpr hc_lt.le) hΔ.le)]
  have hv_coe (η : C(unitInterval, ℝ)) :
      (vFn η : ℝ) = (sShift (σFn η) + (δ : ℝ) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)) := by
    obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [Set.coe_projIcc, min_eq_right ((div_le_one hΔ).mpr (by linarith)),
      max_eq_right (div_nonneg (by linarith) hΔ.le)]
  have huv_lt : ∀ η : C(unitInterval, ℝ), uFn η < vFn η := fun η ↦ by
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    rw [← Subtype.coe_lt_coe, hu_coe η, hv_coe η, div_lt_div_iff_of_pos_right hΔ]
    linarith
  let L : C(unitInterval, ℝ) → ℝ := fun η ↦ Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
    ((η d₀ - η c₀) / ((d₀ : ℝ) - (c₀ : ℝ)))
  have hL_cont : Continuous L := continuous_const.mul
    (((continuous_eval_const d₀).sub (continuous_eval_const c₀)).div_const _)
  let shiftAffine : C(unitInterval, ℝ) × ℝ → C(unitInterval, ℝ) := fun q ↦
    ⟨fun w ↦ q.1 w + q.2 * (w : ℝ),
      q.1.continuous.add (continuous_const.mul continuous_subtypeVal)⟩
  have hshift_cont : Continuous shiftAffine := by
    refine ContinuousMap.continuous_of_continuous_uncurry shiftAffine ?_
    exact (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
      ((continuous_snd.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))
  let Bad : Set (C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
    {q | q.1 (uFn q.2) + L q.2 * (uFn q.2 : ℝ) ≤
      sInf (shiftAffine (q.1, L q.2) '' Set.Icc (uFn q.2) (vFn q.2))}
  have hBad_meas : MeasurableSet Bad := by
    have hm1 : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
        q.1 (uFn q.2) + L q.2 * (uFn q.2 : ℝ)) :=
      (continuous_eval.measurable.comp (measurable_fst.prodMk (hu_meas.comp measurable_snd))).add
        ((hL_cont.measurable.comp measurable_snd).mul
          (continuous_subtypeVal.measurable.comp (hu_meas.comp measurable_snd)))
    have hm_trip : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
        (shiftAffine (q.1, L q.2), uFn q.2, vFn q.2)) :=
      (hshift_cont.measurable.comp
        (measurable_fst.prodMk (hL_cont.measurable.comp measurable_snd))).prodMk
        ((hu_meas.comp measurable_snd).prodMk (hv_meas.comp measurable_snd))
    have hm_sub : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
        (⟨(shiftAffine (q.1, L q.2), uFn q.2, vFn q.2), (huv_lt q.2).le⟩ :
          {p : C(unitInterval, ℝ) × unitInterval × unitInterval | p.2.1 ≤ p.2.2})) :=
      hm_trip.subtype_mk
    have hm2 : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
        sInf (shiftAffine (q.1, L q.2) '' Set.Icc (uFn q.2) (vFn q.2))) :=
      (continuousOn_iff_continuous_domRestrict.mp sInf_Icc_continuousOn).measurable.comp hm_sub
    exact measurableSet_le hm1 hm2
  have hBad_null : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ((fun γ ↦ (rescaleSubBridge c₀ d₀ γ, outsideBridge c₀ d₀ γ)) ⁻¹' Bad) = 0 := by
    refine measure_preimage_subBridge_outsideBridge_eq_zero hcd hBad_meas fun η ↦ ?_
    refine measure_mono_null (fun ξ (hξ : (ξ, η) ∈ Bad) ↦ ?_)
      (ae_not_min_at_left_of_bridge_drift (huv_lt η) (L η))
    intro w hw
    exact hξ.trans (csInf_le (isCompact_image_Icc _ _ _).bddBelow ⟨w, hw, rfl⟩)
  refine measure_mono_null (fun γ ⟨⟨h0, h1, hτ_mem⟩, hS_mem⟩ ↦ ?_) hBad_null
  let η := outsideBridge c₀ d₀ γ
  have hσ_eq : σFn η = unitIntervalArgmin γ :=
    globalArgmin_eq_intervalArgmin_outsideBridge hab hdisj hτ_mem
  have hpin : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
  have hτ_pin : unitIntervalArgmin (vervaatPin γ) = unitIntervalArgmin γ :=
    congrArg unitIntervalArgmin hpin
  have hp_app : ∀ u : unitInterval, vervaatPin γ u = γ u := fun u ↦ congrArg (fun f ↦ f u) hpin
  have hsu_coe : (Set.projIcc (0 : ℝ) 1 zero_le_one
      ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (uFn η : ℝ)) : ℝ) = sShift (σFn η) := by
    obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
    have h0' : 0 ≤ sShift (σFn η) := (c₀.property.1).trans hc_lt.le
    have h1' : sShift (σFn η) ≤ 1 := by
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
      exact (by linarith : sShift (σFn η) ≤ (d₀ : ℝ)).trans d₀.property.2
    have heq : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (uFn η : ℝ) = sShift (σFn η) := by
      rw [hu_coe η]; field_simp [hΔ.ne']; ring
    rw [heq, Set.coe_projIcc, min_eq_right h1', max_eq_right h0']
  have hS_min : ∀ t ∈ Set.Icc p₀ q₀, vervaatTransform γ p₀ ≤ vervaatTransform γ t :=
    fun t ht ↦ by
      rw [← (show sInf (vervaatTransform γ '' Set.Icc p₀ q₀) = vervaatTransform γ p₀ from hS_mem)]
      exact csInf_le (isCompact_image_Icc _ _ _).bddBelow ⟨t, ht, rfl⟩
  have hres_le : ∀ w ∈ Set.Icc (uFn η) (vFn η),
      rescaleSubBridge c₀ d₀ γ (uFn η) + L η * (uFn η : ℝ) ≤
        rescaleSubBridge c₀ d₀ γ w + L η * (w : ℝ) := fun w hw ↦ by
    have hw1 : (uFn η : ℝ) ≤ (w : ℝ) := hw.1
    have hw2 : (w : ℝ) ≤ (vFn η : ℝ) := hw.2
    rw [hu_coe η] at hw1; rw [hv_coe η] at hw2
    have hw_coe : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) ∈
        Set.Icc (sShift (σFn η)) (sShift (σFn η) + (δ : ℝ)) :=
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hw1 hΔ.le,
          show ((d₀ : ℝ) - (c₀ : ℝ)) * ((sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ))) =
            sShift (σFn η) - (c₀ : ℝ) by field_simp [hΔ.ne']],
        by nlinarith [mul_le_mul_of_nonneg_left hw2 hΔ.le,
          show ((d₀ : ℝ) - (c₀ : ℝ)) * ((sShift (σFn η) + (δ : ℝ) - (c₀ : ℝ)) /
            ((d₀ : ℝ) - (c₀ : ℝ))) = sShift (σFn η) + (δ : ℝ) - (c₀ : ℝ) by
            field_simp [hΔ.ne']]⟩
    obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    have hs_coe : (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ)) : ℝ) =
        (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) := by
      have h0' : 0 ≤ (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) :=
        add_nonneg c₀.property.1 (mul_nonneg hΔ.le w.property.1)
      have h1' : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) ≤ 1 := by
        have : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ) ≤ (d₀ : ℝ) := by linarith [hw_coe.2]
        exact this.trans d₀.property.2
      rw [Set.coe_projIcc, min_eq_right h1', max_eq_right h0']
    let s : unitInterval :=
      Set.projIcc 0 1 zero_le_one ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (w : ℝ))
    let su : unitInterval :=
      Set.projIcc 0 1 zero_le_one ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (uFn η : ℝ))
    have hδ_qp' : (δ : ℝ) ≤ (q : ℝ) - (p : ℝ) := by exact_mod_cast hδqp
    have hp_pos' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hq_le1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
    have hγ_le : γ su ≤ γ s := by
      rcases hcase with ⟨hbp1, _, hbd⟩ | ⟨ha1, _, _⟩
      · have hs_shift : sShift (σFn η) = (unitIntervalArgmin γ : ℝ) + (p : ℝ) := by
          simp only [sShift, hbp1, ↓reduceIte, hσ_eq]
        let t : unitInterval := ⟨(s : ℝ) - (unitIntervalArgmin γ : ℝ),
          by rw [hs_coe]; linarith [hw_coe.1, hs_shift],
          by rw [hs_coe]; linarith [hw_coe.2, hs_shift]⟩
        have ht_mem : t ∈ Set.Icc p₀ q₀ :=
          ⟨Subtype.coe_le_coe.mp (by
            rw [hp_coe]; change (p : ℝ) ≤ (s : ℝ) - _; rw [hs_coe]; linarith [hw_coe.1, hs_shift]),
           Subtype.coe_le_coe.mp (by
            rw [hq_coe]; change (s : ℝ) - _ ≤ (q : ℝ); rw [hs_coe]; linarith [hw_coe.2, hs_shift])⟩
        have hle_t : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by
          rw [hτ_pin]; change (unitIntervalArgmin γ : ℝ) + ((s : ℝ) - (unitIntervalArgmin γ : ℝ)) ≤
            1
          linarith [s.property.2]
        have hle_p : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (p₀ : ℝ) ≤ 1 := by
          rw [hτ_pin, hp_coe]
          have : (unitIntervalArgmin γ : ℝ) ≤ (b : ℝ) := hb_coe ▸ hτ_mem.2
          exact_mod_cast (show (unitIntervalArgmin γ : ℝ) + (p : ℝ) ≤ 1 by
            linarith [show (b : ℝ) + (p : ℝ) < 1 by exact_mod_cast hbp1])
        have hvt := hS_min t ht_mem
        rw [vervaatTransform_apply, vervaatTransform_apply,
          dite_eq_left_of_eq_true (eq_true hle_p),
          dite_eq_left_of_eq_true (eq_true hle_t)] at hvt
        simp only [hp_app] at hvt
        have h1s : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
            add_nonneg (unitIntervalArgmin
                (vervaatPin γ)).property.1 t.property.1, hle_t⟩ : unitInterval) =
              s := by
          ext; simp [hτ_pin, t]
        have h1su : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (p₀ : ℝ),
            add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1 p₀.property.1, hle_p⟩ :
            unitInterval) = su := by
          ext; simp [hτ_pin, hp_coe, su, hsu_coe, hs_shift]
        rw [h1s, h1su] at hvt; linarith
      · have hnot : ¬ b + p < 1 := by linarith
        have hs_shift : sShift (σFn η) = (unitIntervalArgmin γ : ℝ) + (p : ℝ) - 1 := by
          simp only [sShift, hnot, ↓reduceIte, hσ_eq]
        let t : unitInterval := ⟨(s : ℝ) + 1 - (unitIntervalArgmin γ : ℝ),
          by rw [hs_coe]; linarith [hw_coe.1, hs_shift],
          by rw [hs_coe]; linarith [hw_coe.2, hs_shift]⟩
        have ht_mem : t ∈ Set.Icc p₀ q₀ :=
          ⟨Subtype.coe_le_coe.mp (by
            rw [hp_coe]; change (p : ℝ) ≤ (s : ℝ) + 1 - _; rw [hs_coe]
            linarith [hw_coe.1, hs_shift]),
           Subtype.coe_le_coe.mp (by
            rw [hq_coe]; change (s : ℝ) + 1 - _ ≤ (q : ℝ); rw [hs_coe]
            linarith [hw_coe.2, hs_shift])⟩
        have hc_pos : (0 : ℝ) < (c₀ : ℝ) := by rw [hc_coe]; exact_mod_cast hc0
        have hs_pos : (0 : ℝ) < (s : ℝ) := by rw [hs_coe]; linarith [hw_coe.1, hc_lt]
        have hnot_t : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := by
          rw [hτ_pin]; change ¬ (unitIntervalArgmin γ : ℝ) + ((s : ℝ) +
            1 - (unitIntervalArgmin γ : ℝ)) ≤ 1
          linarith
        have hnot_p : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + (p₀ : ℝ) ≤ 1 := by
          rw [hτ_pin, hp_coe]
          have : (a : ℝ) ≤ (unitIntervalArgmin γ : ℝ) := ha_coe ▸ hτ_mem.1
          have : (1 : ℝ) < (a : ℝ) + (p : ℝ) := by exact_mod_cast ha1
          linarith
        have hvt := hS_min t ht_mem
        rw [vervaatTransform_apply, vervaatTransform_apply,
          dite_eq_right_of_eq_false (eq_false hnot_p),
          dite_eq_right_of_eq_false (eq_false hnot_t)] at hvt
        simp only [hp_app] at hvt
        have h1s : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
            sub_nonneg.mpr (not_le.mp hnot_t).le,
            by linarith [(unitIntervalArgmin
                (vervaatPin γ)).property.2, t.property.2]⟩ : unitInterval) = s := by
          ext; simp [hτ_pin, t]
        have h1su : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (p₀ : ℝ) - 1,
            sub_nonneg.mpr (not_le.mp hnot_p).le,
            by linarith [(unitIntervalArgmin (vervaatPin γ)).property.2, p₀.property.2]⟩ :
            unitInterval) = su := by
          ext; simp [hτ_pin, hp_coe, su, hsu_coe, hs_shift]
        rw [h1s, h1su] at hvt; linarith
    have heq1 := subBridge_add_outsideBridge_rescaled hcd γ (uFn η)
    have heq2 := subBridge_add_outsideBridge_rescaled hcd γ w
    change γ su = Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
        (rescaleSubBridge c₀ d₀ γ (uFn η) + L η * (uFn η : ℝ)) + η c₀ at heq1
    change γ s = Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) *
        (rescaleSubBridge c₀ d₀ γ w + L η * (w : ℝ)) + η c₀ at heq2
    rw [heq1, heq2] at hγ_le
    nlinarith [Real.sqrt_pos.mpr hΔ]
  change rescaleSubBridge c₀ d₀ γ (uFn η) + L η * (uFn η : ℝ) ≤
    sInf (shiftAffine (rescaleSubBridge c₀ d₀ γ, L η) '' Set.Icc (uFn η) (vFn η))
  exact le_csInf ((nonempty_Icc.mpr (huv_lt η).le).image _)
    (fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hres_le w hw)

/-- For rational `0 < p < q < 1`, almost every excursion path under
`vervaatExcursionMeasure` attains a strictly smaller value on `[p, q]` than at `p`. -/
theorem ae_not_min_at_rat_left_stdBrownianExcursion
    {p q : ℚ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
        (Set.projIcc 0 1 zero_le_one (q : ℝ))) <
        e (Set.projIcc 0 1 zero_le_one (p : ℝ)) := by
  let p₀ := projRat p
  let q₀ := projRat q
  have hpq₀ : p₀ < q₀ := projRat_lt hp0.le hpq hq1.le
  have h_le : ∀ (e : C(unitInterval, ℝ)), sInf (e '' Set.Icc p₀ q₀) ≤ e p₀ := fun e ↦
    csInf_le (isCompact_image_Icc e p₀ q₀).bddBelow ⟨p₀, ⟨le_rfl, hpq₀.le⟩, rfl⟩
  let S : Set C(unitInterval, ℝ) := {e | sInf (e '' Set.Icc p₀ q₀) = e p₀}
  have hS_closed : IsClosed S :=
    isClosed_eq (sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
      Continuous fun _ : C(unitInterval, ℝ) ↦ (p₀, q₀))) fun _ ↦ hpq₀.le)
      (continuous_eval_const p₀)
  suffices hnull : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      (vervaatTransform ⁻¹' S) = 0 by
    have hae : (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)) S = 0 := by
      rw [coe_vervaatExcursionMeasure, Measure.map_apply measurable_vervaatTransform
        hS_closed.measurableSet]
      exact hnull
    rw [ae_iff]
    refine measure_mono_null (fun (e : C(unitInterval, ℝ)) he ↦ ?_) hae
    simp only [mem_ofPred_eq, not_lt] at he
    exact le_antisymm (h_le e) he
  let R := {r : ((ℚ × ℚ) × (ℚ × ℚ)) × ℚ //
    0 < r.1.1.1 ∧ r.1.1.1 < r.1.1.2 ∧ r.1.1.2 < 1 ∧
    0 < r.1.2.1 ∧ r.1.2.1 < r.1.2.2 ∧ r.1.2.2 < 1 ∧
    (r.1.1.2 < r.1.2.1 ∨ r.1.2.2 < r.1.1.1) ∧ 0 < r.2 ∧ r.2 ≤ q - p ∧
    ((r.1.1.2 + p < 1 ∧ r.1.2.1 < r.1.1.1 + p ∧ r.1.1.2 + p + r.2 < r.1.2.2) ∨
     (1 < r.1.1.1 + p ∧ r.1.2.1 < r.1.1.1 + p - 1 ∧ r.1.1.2 + p - 1 + r.2 < r.1.2.2))}
  have hr_null : ∀ r : R, (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ({γ : C(unitInterval, ℝ) | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Icc (projRat r.val.1.1.1) (projRat r.val.1.1.2)} ∩
        (vervaatTransform ⁻¹' S)) = 0 :=
    fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ae_not_min_at_rat_left_piece hp0 hpq hq1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hcover_null : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      (⋃ r : R, {γ : C(unitInterval, ℝ) | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Icc (projRat r.val.1.1.1) (projRat r.val.1.1.2)} ∩
        (vervaatTransform ⁻¹' S)) = 0 :=
    measure_iUnion_null hr_null
  have hp_symm_pos : (0 : unitInterval) < unitInterval.symm p₀ :=
    Subtype.coe_lt_coe.mp (by
      rw [unitInterval.coe_symm_eq]
      exact sub_pos.mpr (Subtype.coe_lt_coe.mpr (projRat_lt_one hp0.le (hpq.trans hq1))))
  have hae_good : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₀ := by
    have hae_ne : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        unitIntervalArgmin γ ≠ unitInterval.symm p₀ :=
      ae_iff.mpr (by simpa using measure_globalArgmin_eq_zero hp_symm_pos)
    filter_upwards [ae_eval_zero_one_stdBrownianBridge,
      ae_unique_globalArgmin_stdBrownianBridge, hae_ne] with γ ⟨h0, h1⟩ ⟨hτ_Ioo, _⟩ hne
    exact ⟨h0, h1, hτ_Ioo, hne⟩
  have hp_coe : (p₀ : ℝ) = (p : ℝ) := coe_projRat hp0.le (hpq.le.trans hq1.le)
  have hdiff : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ((vervaatTransform ⁻¹' S) ∩ {γ | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₀}) = 0 := by
    refine measure_mono_null (fun γ ⟨hS_mem, h0, h1, hτ_Ioo, hτ_ne⟩ ↦ ?_) hcover_null
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    let τ : ℝ := (unitIntervalArgmin γ : ℝ)
    have hτ_pos : 0 < τ := hτ_Ioo.1
    have hτ_lt1 : τ < 1 := hτ_Ioo.2
    have hτ_neR : τ ≠ 1 - (p : ℝ) := fun heq ↦ hτ_ne (Subtype.ext (by
      rw [unitInterval.coe_symm_eq, hp_coe]; exact heq))
    have hpick : ∀ {g : ℝ}, 0 < g →
        ∃ (η a b : ℚ), (0 : ℝ) < η ∧ (η : ℝ) < g ∧ (a : ℝ) < τ ∧ τ < (b : ℝ) ∧
          τ - (η : ℝ) < a ∧ (b : ℝ) < τ + (η : ℝ) := fun {g} hg ↦ by
      obtain ⟨η, hη0, hη_lt⟩ := exists_rat_btwn hg
      obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn (sub_lt_self τ hη0)
      obtain ⟨b, hb_gt, hb_lt⟩ := exists_rat_btwn (lt_add_of_pos_right τ hη0)
      exact ⟨η, a, b, hη0, hη_lt, ha_lt, hb_gt, ha_gt, hb_lt⟩
    rcases lt_or_gt_of_ne hτ_neR with hlt | hgt
    · have hp_posR : (0 : ℝ) < p := by exact_mod_cast hp0
      have hqp_posR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast sub_pos.mpr hpq
      have hgap : (0 : ℝ) < min (τ / 2) (min ((1 - (τ + (p : ℝ))) / 4)
          (min ((p : ℝ) / 4) (((q : ℝ) - (p : ℝ)) / 4))) :=
        lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      obtain ⟨η, a, b, hη_posR, hη_lt, ha_lt, hb_gt, ha_gt, hb_lt⟩ := hpick hgap
      have hη1 : (η : ℝ) < τ / 2 := hη_lt.trans_le (min_le_left _ _)
      have hη2 : (η : ℝ) < (1 - (τ + (p : ℝ))) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hη3 : (η : ℝ) < (p : ℝ) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hη4 : (η : ℝ) < ((q : ℝ) - (p : ℝ)) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hp_lt1R : (p : ℝ) < 1 := by exact_mod_cast (hpq.trans hq1)
      have hη_posQ : 0 < η := (Rat.cast_pos (K := ℝ)).mp hη_posR
      have ha_posQ : 0 < a := (Rat.cast_pos (K := ℝ)).mp (by linarith only [ha_gt, hη1, hτ_pos])
      have hab_Q : a < b := (Rat.cast_lt (K := ℝ)).mp (ha_lt.trans hb_gt)
      have hb_lt1Q : b < 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hb_lt, hη2, hη_posR, hp_posR])
      have hc_posQ : 0 < a + p - η := (Rat.cast_pos (K := ℝ)).mp (by
        push_cast; linarith only [ha_gt, hη1, hη3, hp_posR, hτ_pos])
      have hcd_Q : a + p - η < b + p + 2 * η := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [ha_lt, hb_gt, hη_posR])
      have hd_lt1Q : b + p + 2 * η < 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hb_lt, hη2, hη_posR])
      have hdisj_Q : b < a + p - η ∨ b + p + 2 * η < a := Or.inl ((Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [ha_gt, hb_lt, hη3, hη_posR]))
      have hδ_qpQ : η ≤ q - p := (Rat.cast_le (K := ℝ)).mp (by
        push_cast; linarith only [hη4, hqp_posR])
      have hbp_lt1Q : b + p < 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hb_lt, hη2, hη_posR])
      have hca_Q : a + p - η < a + p := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hη_posR])
      have hbd_Q : b + p + η < b + p + 2 * η := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hη_posR])
      have ha_le : projRat a ≤ unitIntervalArgmin γ := Subtype.coe_le_coe.mp (by
        rw [coe_projRat ha_posQ.le (hab_Q.le.trans hb_lt1Q.le)]; exact ha_lt.le)
      have hb_ge : unitIntervalArgmin γ ≤ projRat b := Subtype.coe_le_coe.mp (by
        rw [coe_projRat (ha_posQ.le.trans hab_Q.le) hb_lt1Q.le]; exact hb_gt.le)
      exact ⟨⟨(((a, b), (a + p - η, b + p + 2 * η)), η), ha_posQ, hab_Q, hb_lt1Q, hc_posQ, hcd_Q,
        hd_lt1Q, hdisj_Q, hη_posQ, hδ_qpQ, Or.inl ⟨hbp_lt1Q, hca_Q, hbd_Q⟩⟩,
        ⟨h0, h1, ha_le, hb_ge⟩, hS_mem⟩
    · have h1p_posR : (0 : ℝ) < 1 - (p : ℝ) := by exact_mod_cast sub_pos.mpr (hpq.trans hq1)
      have hqp_posR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast sub_pos.mpr hpq
      have hgap : (0 : ℝ) < min ((τ + (p : ℝ) - 1) / 4) (min ((1 - τ) / 4)
          (min ((1 - (p : ℝ)) / 4) (((q : ℝ) - (p : ℝ)) / 4))) :=
        lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      obtain ⟨η, a, b, hη_posR, hη_lt, ha_lt, hb_gt, ha_gt, hb_lt⟩ := hpick hgap
      have hη1 : (η : ℝ) < (τ + (p : ℝ) - 1) / 4 := hη_lt.trans_le (min_le_left _ _)
      have hη2 : (η : ℝ) < (1 - τ) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hη3 : (η : ℝ) < (1 - (p : ℝ)) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hη4 : (η : ℝ) < ((q : ℝ) - (p : ℝ)) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hη_posQ : 0 < η := (Rat.cast_pos (K := ℝ)).mp hη_posR
      have ha_posQ : 0 < a := (Rat.cast_pos (K := ℝ)).mp (by
        linarith only [ha_gt, hη3, hgt, h1p_posR])
      have hab_Q : a < b := (Rat.cast_lt (K := ℝ)).mp (ha_lt.trans hb_gt)
      have hb_lt1Q : b < 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hb_lt, hη2, hτ_lt1])
      have hc_posQ : 0 < a + p - 1 - η := (Rat.cast_pos (K := ℝ)).mp (by
        push_cast; linarith only [ha_gt, hη1, hη_posR])
      have hcd_Q : a + p - 1 - η < b + p - 1 + 2 * η := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [ha_lt, hb_gt, hη_posR])
      have hd_lt1Q : b + p - 1 + 2 * η < 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hb_lt, hη2, hη_posR, h1p_posR])
      have hdisj_Q : b < a + p - 1 - η ∨ b + p - 1 + 2 * η < a :=
        Or.inr ((Rat.cast_lt (K := ℝ)).mp (by push_cast; linarith only [ha_gt, hb_lt, hη3]))
      have hδ_qpQ : η ≤ q - p := (Rat.cast_le (K := ℝ)).mp (by
        push_cast; linarith only [hη4, hqp_posR])
      have h1ap_Q : 1 < a + p := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [ha_gt, hη1, hη_posR])
      have hca_Q : a + p - 1 - η < a + p - 1 := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hη_posR])
      have hbd_Q : b + p - 1 + η < b + p - 1 + 2 * η := (Rat.cast_lt (K := ℝ)).mp (by
        push_cast; linarith only [hη_posR])
      have ha_le : projRat a ≤ unitIntervalArgmin γ := Subtype.coe_le_coe.mp (by
        rw [coe_projRat ha_posQ.le (hab_Q.le.trans hb_lt1Q.le)]; exact ha_lt.le)
      have hb_ge : unitIntervalArgmin γ ≤ projRat b := Subtype.coe_le_coe.mp (by
        rw [coe_projRat (ha_posQ.le.trans hab_Q.le) hb_lt1Q.le]; exact hb_gt.le)
      exact ⟨⟨(((a, b), (a + p - 1 - η, b + p - 1 + 2 * η)), η), ha_posQ, hab_Q, hb_lt1Q,
        hc_posQ, hcd_Q, hd_lt1Q, hdisj_Q, hη_posQ, hδ_qpQ, Or.inr ⟨h1ap_Q, hca_Q, hbd_Q⟩⟩,
        ⟨h0, h1, ha_le, hb_ge⟩, hS_mem⟩
  have hcompl : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ | ¬ (γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₀)} = 0 := ae_iff.mp hae_good
  refine measure_mono_null ?_ (measure_union_null hdiff hcompl)
  intro γ hγ
  by_cases hg : γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
      unitIntervalArgmin γ ≠ unitInterval.symm p₀
  · exact Or.inl ⟨hγ, hg⟩
  · exact Or.inr hg

/-- For rational `0 < p₁ < p₂ ≤ q₂ < 1`, almost every excursion path under
`vervaatExcursionMeasure` satisfies `e p₁ ≠ sInf (e '' Set.Icc p₂ q₂)`. -/
theorem ae_singleton_ne_interval_min_stdBrownianExcursion
    {p₁ p₂ q₂ : ℚ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hpq₂ : p₂ ≤ q₂) (hq₂ : q₂ < 1) :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(vervaatExcursionMeasure : Measure C(unitInterval, ℝ)),
      e (Set.projIcc 0 1 zero_le_one (p₁ : ℝ)) ≠
        sInf (e '' Set.Icc (Set.projIcc 0 1 zero_le_one (p₂ : ℝ))
          (Set.projIcc 0 1 zero_le_one (q₂ : ℝ))) := by
  let p₁₀ := projRat p₁; let p₂₀ := projRat p₂; let q₂₀ := projRat q₂
  have hpq₂₀ : p₂₀ ≤ q₂₀ := Set.monotone_projIcc zero_le_one (by exact_mod_cast hpq₂)
  let S : Set C(unitInterval, ℝ) := {e | e p₁₀ = sInf (e '' Set.Icc p₂₀ q₂₀)}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_eval_const p₁₀)
      (sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
        Continuous fun _ : C(unitInterval, ℝ) ↦ (p₂₀, q₂₀))) fun _ ↦ hpq₂₀)
  suffices hnull : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      (vervaatTransform ⁻¹' S) = 0 by
    have hae : (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)) S = 0 := by
      rw [coe_vervaatExcursionMeasure, Measure.map_apply measurable_vervaatTransform
        hS_closed.measurableSet]
      exact hnull
    rw [ae_iff]; simpa [S, p₁₀, p₂₀, q₂₀, projRat] using hae
  let R := {r : (ℚ × ℚ) × (ℚ × ℚ) //
    0 < r.1.1 ∧ r.1.1 < r.1.2 ∧ r.1.2 < 1 ∧
    0 < r.2.1 ∧ r.2.1 < r.2.2 ∧ r.2.2 < 1 ∧
    (r.1.2 < r.2.1 ∨ r.2.2 < r.1.1) ∧
    ((r.1.2 + p₁ < 1 ∧ r.2.1 < r.1.1 + p₁ ∧ r.1.2 + p₁ < r.2.2) ∨
     (1 < r.1.1 + p₁ ∧ r.2.1 < r.1.1 + p₁ - 1 ∧ r.1.2 + p₁ - 1 < r.2.2)) ∧
    ((r.1.2 + q₂ ≤ 1 ∧ (r.2.2 ≤ r.1.1 + p₂ ∨ r.1.2 + q₂ ≤ r.2.1)) ∨
     (1 ≤ r.1.1 + p₂ ∧ (r.2.2 ≤ r.1.1 + p₂ - 1 ∨ r.1.2 + q₂ - 1 ≤ r.2.1)) ∨
     (r.1.1 + p₂ < 1 ∧ 1 < r.1.2 + q₂ ∧ r.1.2 + q₂ - 1 ≤ r.2.1 ∧ r.2.2 ≤ r.1.1 + p₂))}
  have hr_null : ∀ r : R, (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ({γ : C(unitInterval, ℝ) | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Icc (projRat r.val.1.1) (projRat r.val.1.2)} ∩
        (vervaatTransform ⁻¹' S)) = 0 := by
    rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ha0, hab_rat, hb1, hc0, hcd_rat, hd1, hdisj_rat,
      hshift_in, hblock_out⟩
    let a₀ := projRat a; let b₀ := projRat b; let c₀ := projRat c; let d₀ := projRat d
    have hab : a₀ ≤ b₀ := (projRat_lt ha0.le hab_rat hb1.le).le
    have hcd : c₀ < d₀ := projRat_lt hc0.le hcd_rat hd1.le
    have hdisj : b₀ ≤ c₀ ∨ d₀ ≤ a₀ := hdisj_rat.imp
      (fun h ↦ (projRat_lt (ha0.le.trans hab_rat.le) h (hcd_rat.le.trans hd1.le)).le)
      (fun h ↦ (projRat_lt (hc0.le.trans hcd_rat.le) h (hab_rat.le.trans hb1.le)).le)
    have hΔ : 0 < (d₀ : ℝ) - (c₀ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)
    have ha_coe : (a₀ : ℝ) = (a : ℝ) := coe_projRat ha0.le (hab_rat.le.trans hb1.le)
    have hb_coe : (b₀ : ℝ) = (b : ℝ) := coe_projRat (ha0.le.trans hab_rat.le) hb1.le
    have hc_coe : (c₀ : ℝ) = (c : ℝ) := coe_projRat hc0.le (hcd_rat.le.trans hd1.le)
    have hd_coe : (d₀ : ℝ) = (d : ℝ) := coe_projRat (hc0.le.trans hcd_rat.le) hd1.le
    have hp₁_coe : (p₁₀ : ℝ) = (p₁ : ℝ) := coe_projRat hp₁.le (hp₁₂.le.trans (hpq₂.trans hq₂.le))
    have hp₂_coe : (p₂₀ : ℝ) = (p₂ : ℝ) := coe_projRat (hp₁.le.trans hp₁₂.le) (hpq₂.trans hq₂.le)
    have hq₂_coe : (q₂₀ : ℝ) = (q₂ : ℝ) :=
      coe_projRat (hp₁.le.trans (hp₁₂.le.trans hpq₂)) hq₂.le
    let σFn : C(unitInterval, ℝ) → unitInterval := fun η ↦ intervalArgmin η a₀ b₀
    have hσ_meas : Measurable σFn :=
      measurable_intervalArgmin.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    let sShift : unitInterval → ℝ := fun σ₀ ↦
      if b + p₁ < 1 then (σ₀ : ℝ) + (p₁ : ℝ) else (σ₀ : ℝ) + (p₁ : ℝ) - 1
    have hsShift_cont : Continuous sShift := by
      by_cases hb : b + p₁ < 1
      · simp only [sShift, hb, ↓reduceIte]; exact continuous_subtypeVal.add continuous_const
      · simp only [sShift, hb, ↓reduceIte]
        exact (continuous_subtypeVal.add continuous_const).sub continuous_const
    let wFn : C(unitInterval, ℝ) → unitInterval := fun η ↦
      Set.projIcc 0 1 zero_le_one ((sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)))
    have hw_meas : Measurable wFn :=
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
        (((hsShift_cont.measurable.comp hσ_meas).sub_const _).div_const _)
    have hs_bounds : ∀ η : C(unitInterval, ℝ),
        (c₀ : ℝ) < sShift (σFn η) ∧ sShift (σFn η) < (d₀ : ℝ) := fun η ↦ by
      have hmem := intervalArgmin_mem_Icc η hab
      have hσ_ge : (a : ℝ) ≤ (σFn η : ℝ) := ha_coe ▸ hmem.1
      have hσ_le : (σFn η : ℝ) ≤ (b : ℝ) := hb_coe ▸ hmem.2
      rcases hshift_in with ⟨hb1', hca, hbd⟩ | ⟨_, hca, hbd⟩
      · simp only [sShift, hb1', ↓reduceIte, hc_coe, hd_coe]
        have h1' : (c : ℝ) < (a : ℝ) + (p₁ : ℝ) := by exact_mod_cast hca
        have h2' : (b : ℝ) + (p₁ : ℝ) < (d : ℝ) := by exact_mod_cast hbd
        exact ⟨by linarith, by linarith⟩
      · have hnot : ¬ b + p₁ < 1 := by linarith
        simp only [sShift, hnot, ↓reduceIte, hc_coe, hd_coe]
        have h1' : (c : ℝ) < (a : ℝ) + (p₁ : ℝ) - 1 := by exact_mod_cast hca
        have h2' : (b : ℝ) + (p₁ : ℝ) - 1 < (d : ℝ) := by exact_mod_cast hbd
        exact ⟨by linarith, by linarith⟩
    have hw_Ioo : ∀ η : C(unitInterval, ℝ), wFn η ∈ Set.Ioo (0 : unitInterval) 1 := fun η ↦ by
      obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
      have hcoe : (wFn η : ℝ) = (sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)) := by
        change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
        rw [Set.coe_projIcc, min_eq_right ((div_le_one hΔ).mpr (by linarith)),
          max_eq_right (div_nonneg (sub_nonneg.mpr hc_lt.le) hΔ.le)]
      refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩ <;> rw [hcoe]
      · exact div_pos (sub_pos.mpr hc_lt) hΔ
      · change (sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)) < 1
        rw [div_lt_one hΔ]; linarith
    let Bad : Set (C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
      {q | Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * q.1 (wFn q.2) +
          vervaatCyclicShift (σFn q.2) q.2 p₁₀ =
        sInf (vervaatCyclicShift (σFn q.2) q.2 '' Set.Icc p₂₀ q₂₀)}
    have hBad_meas : MeasurableSet Bad := by
      have hm_cyc : Measurable (fun η : C(unitInterval, ℝ) ↦ vervaatCyclicShift (σFn η) η) :=
        continuous_vervaatCyclicShift.measurable.comp (hσ_meas.prodMk measurable_id)
      have hm1 : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
          Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * q.1 (wFn q.2) +
            vervaatCyclicShift (σFn q.2) q.2 p₁₀) :=
        (measurable_const.mul (continuous_eval.measurable.comp
          (measurable_fst.prodMk (hw_meas.comp measurable_snd)))).add
          ((continuous_eval_const p₁₀).measurable.comp (hm_cyc.comp measurable_snd))
      have hm2 : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
          sInf (vervaatCyclicShift (σFn q.2) q.2 '' Set.Icc p₂₀ q₂₀)) :=
        (sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
          Continuous fun _ : C(unitInterval, ℝ) ↦ (p₂₀, q₂₀))) fun _ ↦ hpq₂₀).measurable.comp
          (hm_cyc.comp measurable_snd)
      exact measurableSet_eq_fun hm1 hm2
    have hBad_null : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
        ((fun γ ↦ (rescaleSubBridge c₀ d₀ γ, outsideBridge c₀ d₀ γ)) ⁻¹' Bad) = 0 := by
      refine measure_preimage_subBridge_outsideBridge_eq_zero hcd hBad_meas fun η ↦ ?_
      have hvar_pos : 0 < (wFn η : ℝ) * (1 - (wFn η : ℝ)) :=
        mul_pos (hw_Ioo η).1 (sub_pos.mpr (hw_Ioo η).2)
      have hns : NullSingletonClass ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
          (fun ξ ↦ ξ (wFn η))) := by
        rw [(hasLaw_eval_stdBrownianBridgeMeasure (wFn η)).map_eq]
        exact nullSingletonClass_gaussianReal (fun h ↦ hvar_pos.ne' (congrArg NNReal.toReal h))
      have hsqrt_ne : Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
      let target := (sInf (vervaatCyclicShift (σFn η) η '' Set.Icc p₂₀ q₂₀) -
          vervaatCyclicShift (σFn η) η p₁₀) / Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ))
      have hpre : {ξ : C(unitInterval, ℝ) | (ξ, η) ∈ Bad} =
          (fun ξ : C(unitInterval, ℝ) ↦ ξ (wFn η)) ⁻¹' {target} := by
        ext ξ
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Bad, target]
        constructor
        · intro h; rw [← h]; field_simp [hsqrt_ne]; ring
        · intro h; rw [h]; field_simp [hsqrt_ne]; ring
      rw [hpre, ← Measure.map_apply (continuous_eval_const (wFn η)).measurable
        (measurableSet_singleton target)]
      exact @measure_singleton _ _ _ hns target
    refine measure_mono_null (fun γ ⟨⟨h0, h1, hτ_mem⟩, hS_mem⟩ ↦ ?_) hBad_null
    let η := outsideBridge c₀ d₀ γ
    have hσ_eq : σFn η = unitIntervalArgmin γ :=
      globalArgmin_eq_intervalArgmin_outsideBridge hab hdisj hτ_mem
    have hpin_γ : vervaatPin γ = γ := vervaatPin_eq_self h0 h1
    have hτ_pin : unitIntervalArgmin (vervaatPin γ) = unitIntervalArgmin γ :=
      congrArg unitIntervalArgmin hpin_γ
    have hc_pos : (0 : unitInterval) < c₀ :=
      Subtype.coe_lt_coe.mp (by rw [hc_coe]; change (0 : ℝ) < (c : ℝ); exact_mod_cast hc0)
    have hd_lt1 : d₀ < (1 : unitInterval) :=
      Subtype.coe_lt_coe.mp (by rw [hd_coe]; change (d : ℝ) < 1; exact_mod_cast hd1)
    have hη0 : η 0 = 0 := by rw [outsideBridge_apply_of_not_mem_Ioo (Or.inl hc_pos.le), h0]
    have hη1 : η 1 = 0 := by rw [outsideBridge_apply_of_not_mem_Ioo (Or.inr hd_lt1.le), h1]
    have hpin_η : vervaatPin η = η := vervaatPin_eq_self hη0 hη1
    have hτ_out : unitIntervalArgmin γ ≤ c₀ ∨ d₀ ≤ unitIntervalArgmin γ :=
      hdisj.imp (fun h ↦ hτ_mem.2.trans h) (fun h ↦ h.trans hτ_mem.1)
    have hη_τ : η (unitIntervalArgmin γ) = γ (unitIntervalArgmin γ) :=
      outsideBridge_apply_of_not_mem_Ioo hτ_out γ
    have hcyc_eq : ∀ u : unitInterval, u ≤ c₀ ∨ d₀ ≤ u →
         vervaatPin η u = vervaatPin γ u := fun u hu ↦ by
      rw [hpin_η, hpin_γ]; exact outsideBridge_apply_of_not_mem_Ioo hu γ
    have himg_eq : ∀ t ∈ Set.Icc p₂₀ q₂₀,
        vervaatTransform γ t = vervaatCyclicShift (σFn η) η t := by
      intro t ht
      have ht_ge : (p₂ : ℝ) ≤ (t : ℝ) := hp₂_coe ▸ ht.1
      have ht_le : (t : ℝ) ≤ (q₂ : ℝ) := hq₂_coe ▸ ht.2
      have hσ_ge : (a : ℝ) ≤ (σFn η : ℝ) := ha_coe ▸ (hσ_eq.symm ▸ hτ_mem).1
      have hσ_le : (σFn η : ℝ) ≤ (b : ℝ) := hb_coe ▸ (hσ_eq.symm ▸ hτ_mem).2
      have hsub_τ : vervaatPin γ (unitIntervalArgmin (vervaatPin γ)) = vervaatPin η (σFn η) := by
        rw [hτ_pin, hσ_eq, hpin_γ, hpin_η, hη_τ]
      have hsum_eq : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) = (σFn η : ℝ) + (t : ℝ) := by
        rw [hτ_pin, hσ_eq]
      rw [vervaatTransform_def, vervaatCyclicShift_def, vervaatCyclicShift_def]
      by_cases hsum : (σFn η : ℝ) + (t : ℝ) ≤ 1
      · have hsum' : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := hsum_eq ▸ hsum
        rw [dite_eq_left_of_eq_true (eq_true hsum'), dite_eq_left_of_eq_true (eq_true hsum), hsub_τ]
        let u : unitInterval :=
            ⟨(σFn η : ℝ) + (t : ℝ), add_nonneg (σFn η).property.1 t.property.1, hsum⟩
        have hu_eq : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
            add_nonneg (unitIntervalArgmin
                (vervaatPin γ)).property.1 t.property.1, hsum'⟩ : unitInterval) = u :=
          Subtype.ext hsum_eq
        rw [hu_eq]; congr 1
        refine (hcyc_eq u ?_).symm
        rcases hblock_out with ⟨_, hcases⟩ | ⟨h1ap, _⟩ | ⟨_, _, _, hd_le⟩
        · rcases hcases with h | h
          · exact Or.inr (Subtype.coe_le_coe.mp (by
              rw [hd_coe]
              have h' : (d : ℝ) ≤ (a : ℝ) + (p₂ : ℝ) := by exact_mod_cast h
              change (d : ℝ) ≤ (σFn η : ℝ) + (t : ℝ); linarith))
          · exact Or.inl (Subtype.coe_le_coe.mp (by
              rw [hc_coe]
              have h' : (b : ℝ) + (q₂ : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
              change (σFn η : ℝ) + (t : ℝ) ≤ (c : ℝ); linarith))
        · have heq1 : (σFn η : ℝ) + (t : ℝ) = 1 := by
            have : (1 : ℝ) ≤ (a : ℝ) + (p₂ : ℝ) := by exact_mod_cast h1ap
            linarith
          exact Or.inr (Subtype.coe_le_coe.mp (by
            change (d₀ : ℝ) ≤ (σFn η : ℝ) + (t : ℝ); rw [heq1]; exact d₀.property.2))
        · exact Or.inr (Subtype.coe_le_coe.mp (by
            rw [hd_coe]
            have h' : (d : ℝ) ≤ (a : ℝ) + (p₂ : ℝ) := by exact_mod_cast hd_le
            change (d : ℝ) ≤ (σFn η : ℝ) + (t : ℝ); linarith))
      · have hsum' : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 := hsum_eq ▸ hsum
        rw [dite_eq_right_of_eq_false (eq_false hsum'),
          dite_eq_right_of_eq_false (eq_false hsum), hsub_τ]
        let u : unitInterval := ⟨(σFn η : ℝ) + (t : ℝ) - 1, sub_nonneg.mpr (not_le.mp hsum).le,
          by linarith [(σFn η).property.2, t.property.2]⟩
        have hu_eq : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
            sub_nonneg.mpr (not_le.mp hsum').le,
            by linarith [(unitIntervalArgmin
                (vervaatPin γ)).property.2, t.property.2]⟩ : unitInterval) = u :=
          Subtype.ext (by simp [u, hsum_eq])
        rw [hu_eq]; congr 1
        refine (hcyc_eq u ?_).symm
        rcases hblock_out with ⟨hbq, _⟩ | ⟨_, hcases⟩ | ⟨_, _, hbq_le, _⟩
        · exfalso; have : (b : ℝ) + (q₂ : ℝ) ≤ 1 := by exact_mod_cast hbq
          linarith
        · rcases hcases with h | h
          · exact Or.inr (Subtype.coe_le_coe.mp (by
              rw [hd_coe]
              have h' : (d : ℝ) ≤ (a : ℝ) + (p₂ : ℝ) - 1 := by exact_mod_cast h
              change (d : ℝ) ≤ (σFn η : ℝ) + (t : ℝ) - 1; linarith))
          · exact Or.inl (Subtype.coe_le_coe.mp (by
              rw [hc_coe]
              have h' : (b : ℝ) + (q₂ : ℝ) - 1 ≤ (c : ℝ) := by exact_mod_cast h
              change (σFn η : ℝ) + (t : ℝ) - 1 ≤ (c : ℝ); linarith))
        · exact Or.inl (Subtype.coe_le_coe.mp (by
            rw [hc_coe]
            have h' : (b : ℝ) + (q₂ : ℝ) - 1 ≤ (c : ℝ) := by exact_mod_cast hbq_le
            change (σFn η : ℝ) + (t : ℝ) - 1 ≤ (c : ℝ); linarith))
    have hinf_eq : sInf (vervaatTransform γ '' Set.Icc p₂₀ q₂₀) =
        sInf (vervaatCyclicShift (σFn η) η '' Set.Icc p₂₀ q₂₀) := by
      congr 1; exact Set.image_congr himg_eq
    have hp1_eq : vervaatTransform γ p₁₀ =
        Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * rescaleSubBridge c₀ d₀ γ (wFn η) +
          vervaatCyclicShift (σFn η) η p₁₀ := by
      let s : unitInterval :=
        Set.projIcc 0 1 zero_le_one ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (wFn η : ℝ))
      obtain ⟨hc_lt, hd_lt⟩ := hs_bounds η
      have hs_coe : (s : ℝ) = sShift (σFn η) := by
        have hcoe_w : (wFn η : ℝ) = (sShift (σFn η) - (c₀ : ℝ)) / ((d₀ : ℝ) - (c₀ : ℝ)) := by
          change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
          rw [Set.coe_projIcc, min_eq_right ((div_le_one hΔ).mpr (by linarith)),
            max_eq_right (div_nonneg (sub_nonneg.mpr hc_lt.le) hΔ.le)]
        have heq : (c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (wFn η : ℝ) = sShift (σFn η) := by
          rw [hcoe_w]; field_simp [hΔ.ne']; ring
        change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
        rw [heq, Set.coe_projIcc, min_eq_right (hd_lt.le.trans d₀.property.2),
          max_eq_right (c₀.property.1.trans hc_lt.le)]
      have hsplit : γ s = subBridge c₀ d₀ γ s + η s :=
        congrArg (fun f : C(unitInterval, ℝ) ↦ f s) (subBridge_add_outsideBridge c₀ d₀ γ).symm
      have hsub_eq : Real.sqrt ((d₀ : ℝ) - (c₀ : ℝ)) * rescaleSubBridge c₀ d₀ γ (wFn η) =
          subBridge c₀ d₀ γ s := by
        rw [rescaleSubBridge_apply hcd, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hΔ).ne', one_mul]
      rw [vervaatTransform_def, hτ_pin, ← hσ_eq, vervaatCyclicShift_def, vervaatCyclicShift_def]
      rcases hshift_in with ⟨hbp1, _, _⟩ | ⟨ha1, _, _⟩
      · have hle1 : (σFn η : ℝ) + (p₁₀ : ℝ) ≤ 1 := by
          rw [hσ_eq, hp₁_coe]; have : (unitIntervalArgmin γ : ℝ) ≤ (b : ℝ) := hb_coe ▸ hτ_mem.2
          exact_mod_cast (by linarith [show (b : ℝ) + (p₁ : ℝ) < 1 by exact_mod_cast hbp1])
        rw [dite_eq_left_of_eq_true (eq_true hle1), dite_eq_left_of_eq_true (eq_true hle1)]
        have harg : (⟨(σFn η : ℝ) + (p₁₀ : ℝ),
            add_nonneg (σFn η).property.1 p₁₀.property.1, hle1⟩ : unitInterval) = s := by
          ext; simp [hs_coe, sShift, hbp1, hp₁_coe]
        rw [harg, hpin_γ, hpin_η, hσ_eq, hη_τ, hsplit, hsub_eq]; ring
      · have hnotb : ¬ b + p₁ < 1 := by linarith
        have hnot1 : ¬ (σFn η : ℝ) + (p₁₀ : ℝ) ≤ 1 := by
          rw [hσ_eq, hp₁_coe]; have : (a : ℝ) ≤ (unitIntervalArgmin γ : ℝ) := ha_coe ▸ hτ_mem.1
          exact_mod_cast (by linarith [show (1 : ℝ) < (a : ℝ) + (p₁ : ℝ) by exact_mod_cast ha1])
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot1)]
        have harg : (⟨(σFn η : ℝ) + (p₁₀ : ℝ) - 1, sub_nonneg.mpr (not_le.mp hnot1).le,
            by linarith [(σFn η).property.2, p₁₀.property.2]⟩ : unitInterval) = s := by
          ext; simp [hs_coe, sShift, hnotb, hp₁_coe]
        rw [harg, hpin_γ, hpin_η, hσ_eq, hη_τ, hsplit, hsub_eq]; ring
    change vervaatTransform γ p₁₀ = sInf (vervaatTransform γ '' Set.Icc p₂₀ q₂₀) at hS_mem
    rw [hp1_eq, hinf_eq] at hS_mem; exact hS_mem
  have hcover_null : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      (⋃ r : R, {γ : C(unitInterval, ℝ) | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Icc (projRat r.val.1.1) (projRat r.val.1.2)} ∩
        (vervaatTransform ⁻¹' S)) = 0 :=
    measure_iUnion_null hr_null
  have hp1_symm_pos : (0 : unitInterval) < unitInterval.symm p₁₀ :=
    Subtype.coe_lt_coe.mp (by
      rw [unitInterval.coe_symm_eq]
      exact sub_pos.mpr (Subtype.coe_lt_coe.mpr
        (projRat_lt_one hp₁.le (hp₁₂.trans (hpq₂.trans_lt hq₂)))))
  have hae_good : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₁₀ := by
    have hae_ne : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        unitIntervalArgmin γ ≠ unitInterval.symm p₁₀ :=
      ae_iff.mpr (by simpa using measure_globalArgmin_eq_zero hp1_symm_pos)
    filter_upwards [ae_eval_zero_one_stdBrownianBridge,
      ae_unique_globalArgmin_stdBrownianBridge, hae_ne] with γ ⟨h0, h1⟩ ⟨hτ_Ioo, _⟩ hne
    exact ⟨h0, h1, hτ_Ioo, hne⟩
  have hp₁_coe : (p₁₀ : ℝ) = (p₁ : ℝ) := coe_projRat hp₁.le (hp₁₂.le.trans (hpq₂.trans hq₂.le))
  have hdiff : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      ((vervaatTransform ⁻¹' S) ∩ {γ | γ 0 = 0 ∧ γ 1 = 0 ∧
        unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₁₀}) = 0 := by
    refine measure_mono_null (fun γ ⟨hS_mem, h0, h1, hτ_Ioo, hτ_ne⟩ ↦ ?_) hcover_null
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    let τ : ℝ := (unitIntervalArgmin γ : ℝ)
    have hτ_pos : 0 < τ := hτ_Ioo.1
    have hτ_lt1 : τ < 1 := hτ_Ioo.2
    have hτ_neR : τ ≠ 1 - (p₁ : ℝ) := fun heq ↦ hτ_ne (Subtype.ext (by
      rw [unitInterval.coe_symm_eq, hp₁_coe]; exact heq))
    have hp1R : (0 : ℝ) < p₁ := by exact_mod_cast hp₁
    have hp12R : (p₁ : ℝ) < p₂ := by exact_mod_cast hp₁₂
    have hpq2R : (p₂ : ℝ) ≤ q₂ := by exact_mod_cast hpq₂
    have hq2R : (q₂ : ℝ) < 1 := by exact_mod_cast hq₂
    have hmk_mem : ∀ (a b c d : ℚ), (0 : ℝ) < a → (a : ℝ) < τ → τ < (b : ℝ) → (b : ℝ) < 1 →
        (0 : ℝ) < c → (c : ℝ) < (d : ℝ) → (d : ℝ) < 1 → ((b : ℝ) < c ∨ (d : ℝ) < a) →
        (((b : ℝ) + p₁ < 1 ∧ (c : ℝ) < a + p₁ ∧ (b : ℝ) + p₁ < d) ∨
         (1 < (a : ℝ) + p₁ ∧ (c : ℝ) < a + p₁ - 1 ∧ (b : ℝ) + p₁ - 1 < d)) →
        (((b : ℝ) + q₂ ≤ 1 ∧ ((d : ℝ) ≤ a + p₂ ∨ (b : ℝ) + q₂ ≤ c)) ∨
         (1 ≤ (a : ℝ) + p₂ ∧ ((d : ℝ) ≤ a + p₂ - 1 ∨ (b : ℝ) + q₂ - 1 ≤ c)) ∨
         ((a : ℝ) + p₂ < 1 ∧ 1 < (b : ℝ) + q₂ ∧ (b : ℝ) + q₂ - 1 ≤ c ∧ (d : ℝ) ≤ a + p₂)) →
        ∃ r : R,
          (γ 0 = 0 ∧ γ 1 = 0 ∧
              unitIntervalArgmin γ ∈ Set.Icc (projRat r.val.1.1) (projRat r.val.1.2)) ∧
            vervaatTransform γ ∈ S := by
      intro a b c d ha0 hat htb hb1 hc0 hcd hd1 hdisj hs_in hb_out
      exact ⟨⟨((a, b), (c, d)),
        ⟨(by exact_mod_cast ha0 : 0 < a),
         (by exact_mod_cast (hat.trans htb) : a < b),
         (by exact_mod_cast hb1 : b < 1),
         (by exact_mod_cast hc0 : 0 < c),
         (by exact_mod_cast hcd : c < d),
         (by exact_mod_cast hd1 : d < 1),
         hdisj.imp (fun h ↦ (by exact_mod_cast h : b < c))
           (fun h ↦ (by exact_mod_cast h : d < a)),
         hs_in.imp
           (fun ⟨h1', h2', h3'⟩ ↦ ⟨(by exact_mod_cast h1' : b + p₁ < 1),
             (by exact_mod_cast h2' : c < a + p₁),
             (by exact_mod_cast h3' : b + p₁ < d)⟩)
           (fun ⟨h1', h2', h3'⟩ ↦ ⟨(by exact_mod_cast h1' : 1 < a + p₁),
             (by exact_mod_cast h2' : c < a + p₁ - 1),
             (by exact_mod_cast h3' : b + p₁ - 1 < d)⟩),
         hb_out.imp
           (fun ⟨h1', h2'⟩ ↦ ⟨(by exact_mod_cast h1' : b + q₂ ≤ 1),
             h2'.imp (fun h ↦ (by exact_mod_cast h : d ≤ a + p₂))
               (fun h ↦ (by exact_mod_cast h : b + q₂ ≤ c))⟩)
           (fun h' ↦ h'.imp
             (fun ⟨h1', h2'⟩ ↦ ⟨(by exact_mod_cast h1' : 1 ≤ a + p₂),
               h2'.imp (fun h ↦ (by exact_mod_cast h : d ≤ a + p₂ - 1))
                 (fun h ↦ (by exact_mod_cast h : b + q₂ - 1 ≤ c))⟩)
             (fun ⟨h1', h2', h3', h4'⟩ ↦ ⟨(by exact_mod_cast h1' : a + p₂ < 1),
               (by exact_mod_cast h2' : 1 < b + q₂),
               (by exact_mod_cast h3' : b + q₂ - 1 ≤ c),
               (by exact_mod_cast h4' : d ≤ a + p₂)⟩))⟩⟩,
        ⟨h0, h1, ⟨Subtype.coe_le_coe.mp (by
            rw [coe_projRat (by exact_mod_cast ha0.le)
              (by exact_mod_cast (hat.trans htb |>.trans hb1).le)];
            exact hat.le),
          Subtype.coe_le_coe.mp (by
            rw [coe_projRat (by exact_mod_cast (ha0.le.trans (hat.trans htb).le))
              (by exact_mod_cast hb1.le)];
            exact htb.le)⟩⟩,
        hS_mem⟩
    have hpick : ∀ {g : ℝ}, 0 < g →
        ∃ (η a b : ℚ), (0 : ℝ) < η ∧ (η : ℝ) < g ∧ (a : ℝ) < τ ∧ τ < (b : ℝ) ∧
          τ - (η : ℝ) < a ∧ (b : ℝ) < τ + (η : ℝ) := fun {g} hg ↦ by
      obtain ⟨η, hη0, hη_lt⟩ := exists_rat_btwn hg
      obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn (sub_lt_self τ hη0)
      obtain ⟨b, hb_gt, hb_lt⟩ := exists_rat_btwn (lt_add_of_pos_right τ hη0)
      exact ⟨η, a, b, hη0, hη_lt, ha_lt, hb_gt, ha_gt, hb_lt⟩
    rcases lt_or_ge τ (1 - (q₂ : ℝ)) with hsub1 | hge1
    · have hgap : (0 : ℝ) < min (τ / 4) (min ((1 - (τ + (q₂ : ℝ))) / 4)
          (min (p₁ / 4) ((p₂ - p₁ : ℝ) / 4))) :=
        lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      obtain ⟨η, a, b, hηR, hη_lt, ha_lt, hb_gt, hta, hbt⟩ := hpick hgap
      have hη1 : (η : ℝ) < τ / 4 := hη_lt.trans_le (min_le_left _ _)
      have hη2 : (η : ℝ) < (1 - (τ + q₂)) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hη3 : (η : ℝ) < p₁ / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hη4 : (η : ℝ) < (p₂ - p₁) / 4 :=
        hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact hmk_mem a b (a + p₁ - η) (b + p₁ + η)
        (by linarith) ha_lt hb_gt (by linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (Or.inl (by push_cast; linarith))
        (Or.inl ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩)
        (Or.inl ⟨by linarith, Or.inl (by push_cast; linarith)⟩)
    · rcases le_or_gt τ (1 - (p₂ : ℝ)) with hsub4 | hgt2
      · have hgap : (0 : ℝ) < min (τ / 4) (min ((1 - (τ + p₁)) / 4)
            (min (p₁ / 4) (min ((p₂ - p₁ : ℝ) / 4) ((1 - (q₂ - p₁ : ℝ)) / 4)))) :=
          lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
            (lt_min (by linarith) (by linarith))))
        obtain ⟨η, a, b, hηR, hη_lt, ha_lt, hb_gt, hta, hbt⟩ := hpick hgap
        have hη1 : (η : ℝ) < τ / 4 := hη_lt.trans_le (min_le_left _ _)
        have hη2 : (η : ℝ) < (1 - (τ + p₁)) / 4 :=
          hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hη3 : (η : ℝ) < p₁ / 4 :=
          hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hη4 : (η : ℝ) < (p₂ - p₁) / 4 :=
          hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        have hη5 : (η : ℝ) < (1 - (q₂ - p₁)) / 4 :=
          hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
        exact hmk_mem a b (a + p₁ - η) (b + p₁ + η)
          (by linarith) ha_lt hb_gt (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (Or.inl (by push_cast; linarith))
          (Or.inl ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩)
          (Or.inr (Or.inr ⟨by linarith, by linarith,
            by push_cast; linarith, by push_cast; linarith⟩))
      · rcases lt_or_gt_of_ne hτ_neR with hsub2 | hsub3
        · have hgap : (0 : ℝ) < min ((1 - (q₂ - p₁ : ℝ)) / 4) (min ((1 - (τ + p₁)) / 4)
              (min ((τ + p₂ - 1) / 4) (min (p₁ / 4) ((1 - τ) / 4)))) :=
            lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
              (lt_min (by linarith) (by linarith))))
          obtain ⟨η, a, b, hηR, hη_lt, ha_lt, hb_gt, hta, hbt⟩ := hpick hgap
          have hη1 : (η : ℝ) < (1 - (q₂ - p₁)) / 4 := hη_lt.trans_le (min_le_left _ _)
          have hη2 : (η : ℝ) < (1 - (τ + p₁)) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hη3 : (η : ℝ) < (τ + p₂ - 1) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hη4 : (η : ℝ) < p₁ / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))))
          have hη5 : (η : ℝ) < (1 - τ) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))
          exact hmk_mem a b (a + p₁ - η) (b + p₁ + η)
            (by linarith) ha_lt hb_gt (by linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (Or.inl (by push_cast; linarith))
            (Or.inl ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩)
            (Or.inr (Or.inl ⟨by linarith, Or.inr (by push_cast; linarith)⟩))
        · have hgap : (0 : ℝ) < min ((τ + p₁ - 1) / 4) (min ((1 - τ) / 4)
              (min ((1 - p₁ : ℝ) / 4) ((p₂ - p₁ : ℝ) / 4))) :=
            lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
          obtain ⟨η, a, b, hηR, hη_lt, ha_lt, hb_gt, hta, hbt⟩ := hpick hgap
          have hη1 : (η : ℝ) < (τ + p₁ - 1) / 4 := hη_lt.trans_le (min_le_left _ _)
          have hη2 : (η : ℝ) < (1 - τ) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hη3 : (η : ℝ) < (1 - p₁) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hη4 : (η : ℝ) < (p₂ - p₁) / 4 :=
            hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          exact hmk_mem a b (a + p₁ - 1 - η) (b + p₁ - 1 + η)
            (by linarith) ha_lt hb_gt (by linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (Or.inr (by push_cast; linarith))
            (Or.inr ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩)
            (Or.inr (Or.inl ⟨by linarith, Or.inl (by push_cast; linarith)⟩))
  have hcompl : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ | ¬ (γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        unitIntervalArgmin γ ≠ unitInterval.symm p₁₀)} = 0 := ae_iff.mp hae_good
  refine measure_mono_null ?_ (measure_union_null hdiff hcompl)
  intro γ hγ
  by_cases hg : γ 0 = 0 ∧ γ 1 = 0 ∧ unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
      unitIntervalArgmin γ ≠ unitInterval.symm p₁₀
  · exact Or.inl ⟨hγ, hg⟩
  · exact Or.inr hg

end ProbabilityTheory
