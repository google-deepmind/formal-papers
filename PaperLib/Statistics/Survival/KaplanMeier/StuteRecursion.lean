module

public import PaperLib.Statistics.Survival.KaplanMeier.StuteWeights

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sub-Distribution Measures and Exact Expectation Recursion for Stute Prefix Weights

Sub-distribution decomposition of the observed minimum time $\min(X, Y)$ under independent
censoring (`stuteUncensoredSubMeasure`, `stuteCensoredSubMeasure`), the recursive weighting
measure `stuteWeightMeasure`, the recursive envelope function `stuteEnvelopeU`, and Stute's
(1994) exact identity equating the expectation of `kaplanMeierPrefixWeight` to `stuteEnvelopeU`.

## Main declarations

- `ProbabilityTheory.stuteCensoredSubMeasure`,
  `ProbabilityTheory.stuteUncensoredSubMeasure`,
  `ProbabilityTheory.stuteWeightMeasure`: sub-distribution measures $\tilde{H}^0$,
  $\tilde{H}^1$, and Stute's weighted transition measure $(m + 1) H + \tilde{H}^0$, with
  finiteness theorems and `map_min_prod_eq_add_stuteSubMeasures` ($H = \tilde{H}^1 + \tilde{H}^0$).
- `ProbabilityTheory.integral_subMeasures_eq_stuteWeight`: transition identity expressing the
  expectation of the leave-one-out integrand over `(a, t)` as an integral against
  `stuteWeightMeasure`.
- `ProbabilityTheory.stuteEnvelopeU`: recursive envelope $U_m(t, a)$ satisfying
  `stuteEnvelopeU_zero`, `stuteEnvelopeU_succ`, nonnegativity, boundedness, antitonicity, and
  measurability.
- `ProbabilityTheory.integral_kaplanMeierPrefixWeight_eq_stuteEnvelopeU`: exact equality between
  $\mathbb{E}[\gamma_m(a, t; \mathbf{X})]$ and `stuteEnvelopeU μX μY m t a` for $a \le t$.

## References

* Taiki Miyagawa, Akinori F. Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
  Non-parametric Survival Analysis*, arXiv:2605.18798 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Sub-distribution decomposition and Stute weight measure -/

section SubMeasures

private lemma isProbabilityMeasure_map_min (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
    inferInstance

private lemma measurable_measure_Ici (μ : Measure ℝ) :
    Measurable fun y : ℝ ↦ μ (Set.Ici y) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ici_subset_Ici.mpr h)

private lemma measurable_measure_Ioi (μ : Measure ℝ) :
    Measurable fun x : ℝ ↦ μ (Set.Ioi x) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)

/-- Censored sub-distribution measure $\tilde{H}^0(\mathrm{d}y) = P(X \ge y)\,\mathrm{d}G(y)$
under independent censoring with event law `μX` and censoring law `μY`. -/
noncomputable def stuteCensoredSubMeasure (μX μY : Measure ℝ) : Measure ℝ :=
  μY.withDensity (fun y ↦ μX (Set.Ici y))

/-- Definitional expansion of `stuteCensoredSubMeasure`. -/
theorem stuteCensoredSubMeasure_def (μX μY : Measure ℝ) :
    stuteCensoredSubMeasure μX μY = μY.withDensity (fun y ↦ μX (Set.Ici y)) := by
  rfl

/-- Uncensored sub-distribution measure $\tilde{H}^1(\mathrm{d}x) = P(Y > x)\,\mathrm{d}F(x)$
under independent censoring with event law `μX` and censoring law `μY`. -/
noncomputable def stuteUncensoredSubMeasure (μX μY : Measure ℝ) : Measure ℝ :=
  μX.withDensity (fun x ↦ μY (Set.Ioi x))

/-- Definitional expansion of `stuteUncensoredSubMeasure`. -/
theorem stuteUncensoredSubMeasure_def (μX μY : Measure ℝ) :
    stuteUncensoredSubMeasure μX μY = μX.withDensity (fun x ↦ μY (Set.Ioi x)) := by
  rfl

/-- Stute's recursive transition measure $(m + 1)\,H + \tilde{H}^0$ governing the step from
sample size `m` to `m + 1`. -/
noncomputable def stuteWeightMeasure (μX μY : Measure ℝ) (m : ℕ) : Measure ℝ :=
  ((m + 1 : ℕ) : ℝ≥0∞) • ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) +
    stuteCensoredSubMeasure μX μY

/-- Definitional expansion of `stuteWeightMeasure`. -/
theorem stuteWeightMeasure_def (μX μY : Measure ℝ) (m : ℕ) :
    stuteWeightMeasure μX μY m =
      ((m + 1 : ℕ) : ℝ≥0∞) • ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) +
        stuteCensoredSubMeasure μX μY := by
  rfl

/-- Finiteness of `stuteCensoredSubMeasure` for probability measures `μX, μY`. -/
theorem isFiniteMeasure_stuteCensoredSubMeasure (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    IsFiniteMeasure (stuteCensoredSubMeasure μX μY) := by
  rw [stuteCensoredSubMeasure_def]
  exact isFiniteMeasure_withDensity (ne_of_lt ((lintegral_mono (μ := μY) fun _ ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_lt (by simp)))

/-- Finiteness of `stuteUncensoredSubMeasure` for probability measures `μX, μY`. -/
theorem isFiniteMeasure_stuteUncensoredSubMeasure (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    IsFiniteMeasure (stuteUncensoredSubMeasure μX μY) := by
  rw [stuteUncensoredSubMeasure_def]
  exact isFiniteMeasure_withDensity (ne_of_lt ((lintegral_mono (μ := μX) fun _ ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_lt (by simp)))

/-- Finiteness of `stuteWeightMeasure` for probability measures `μX, μY`. -/
theorem isFiniteMeasure_stuteWeightMeasure (μX μY : Measure ℝ) (m : ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    IsFiniteMeasure (stuteWeightMeasure μX μY m) := by
  rw [stuteWeightMeasure_def]
  have _ := isProbabilityMeasure_map_min μX μY
  have _ := isFiniteMeasure_stuteCensoredSubMeasure μX μY
  have _ : IsFiniteMeasure
      (((m + 1 : ℕ) : ℝ≥0∞) • ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)) := ⟨by simp⟩
  infer_instance

/-- Sub-distribution decomposition of the law of `min X Y`:
`(μX.prod μY).map min = stuteUncensoredSubMeasure μX μY + stuteCensoredSubMeasure μX μY`. -/
theorem map_min_prod_eq_add_stuteSubMeasures (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    (μX.prod μY).map (fun p : ℝ × ℝ ↦ min p.1 p.2) =
      stuteUncensoredSubMeasure μX μY + stuteCensoredSubMeasure μX μY := by
  ext s hs; classical
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  rw [Measure.map_apply hmin hs, add_apply, stuteUncensoredSubMeasure_def,
    stuteCensoredSubMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs]
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hAm : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  let pre := (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' s
  have hprem : MeasurableSet pre := hmin hs
  change (μX.prod μY) pre = _
  have hdisj_pre : Disjoint (pre ∩ A) (pre ∩ Aᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_compl_iff _ _ |>.mp h2.2) h1.2
  rw [show pre = (pre ∩ A) ∪ (pre ∩ Aᶜ) by ext p; simp [pre, A],
    measure_union hdisj_pre (hprem.inter hAm.compl)]
  have h1 : (μX.prod μY) (pre ∩ A) = ∫⁻ x in s, μY (Set.Ioi x) ∂μX := by
    rw [Measure.prod_apply (hprem.inter hAm), ← lintegral_indicator hs]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hxs : x ∈ s
    · rw [show Prod.mk x ⁻¹' (pre ∩ A) = Set.Ioi x by
        ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, pre, A,
          Set.mem_Ioi]
        exact ⟨fun ⟨_, hxy⟩ ↦ hxy, fun hxy ↦ ⟨by rwa [min_eq_left hxy.le], hxy⟩⟩,
        Set.indicator_of_mem hxs]
    · rw [show Prod.mk x ⁻¹' (pre ∩ A) = ∅ by
        ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, pre, A,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hxy; rw [min_eq_left hxy.le] at hm; exact hxs hm,
        measure_empty, Set.indicator_of_notMem hxs]
  have h2 : (μX.prod μY) (pre ∩ Aᶜ) = ∫⁻ y in s, μX (Set.Ici y) ∂μY := by
    rw [Measure.prod_apply_symm (hprem.inter hAm.compl), ← lintegral_indicator hs]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    by_cases hys : y ∈ s
    · rw [show (fun x ↦ (x, y)) ⁻¹' (pre ∩ Aᶜ) = Set.Ici y by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_lt, pre, A, Set.mem_Ici]
        exact ⟨fun ⟨_, hyx⟩ ↦ hyx, fun hyx ↦ ⟨by rwa [min_eq_right hyx], hyx⟩⟩,
        Set.indicator_of_mem hys]
    · rw [show (fun x ↦ (x, y)) ⁻¹' (pre ∩ Aᶜ) = ∅ by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_lt, pre, A, Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hyx; rw [min_eq_right hyx] at hm; exact hys hm,
        measure_empty, Set.indicator_of_notMem hys]
  rw [h1, h2]

/-- Expresses `(m + 1)` times the weighted leave-one-out integral on `a < min p.1 p.2 < t` as the
set integral of `f` over `Set.Ioo a t` with respect to `stuteWeightMeasure μX μY m`. -/
theorem integral_subMeasures_eq_stuteWeight {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (m : ℕ) (t a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hf_le : ∀ z, |f z| ≤ (m + 1 : ℝ)) :
    (m + 1 : ℝ) * (∫ p in {p : ℝ × ℝ | a < min p.1 p.2 ∧ min p.1 p.2 < t},
      (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2)
        ∂(μX.prod μY)) =
      ∫ z in Set.Ioo a t, f z ∂stuteWeightMeasure μX μY m := by
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ := isProbabilityMeasure_map_min μX μY
  have _ := isFiniteMeasure_stuteCensoredSubMeasure μX μY
  have _ := isFiniteMeasure_stuteUncensoredSubMeasure μX μY
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < min p.1 p.2 ∧ min p.1 p.2 < t}
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const hmin).inter (measurableSet_lt hmin measurable_const)
  have hAm : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hBm : MeasurableSet B := measurableSet_le measurable_snd measurable_fst
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2))
      S (μX.prod μY) := by
    refine (Integrable.of_bound ((Measurable.ite hAm measurable_const measurable_const).mul
        (hf.comp hmin)).aestronglyMeasurable (((m + 2 : ℝ) / (m + 1 : ℝ)) * (m + 1 : ℝ))
      (Filter.Eventually.of_forall fun p ↦ ?_)).integrableOn
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hf_le _) (abs_nonneg _) (by positivity)
    split_ifs
    · rw [abs_one, one_le_div (by positivity)]; linarith
    · rw [abs_of_nonneg (by positivity)]
  have hsplit : ∫ p in S,
      (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2) ∂(μX.prod μY) =
      (∫ p in S ∩ A, f p.1 ∂(μX.prod μY)) +
      ((m + 2 : ℝ) / (m + 1 : ℝ)) * (∫ p in S ∩ B, f p.2 ∂(μX.prod μY)) := by
    have hSA : S = (S ∩ A) ∪ (S ∩ B) := by
      ext p; simp only [S, A, B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun h ↦ (lt_or_ge p.1 p.2).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hle ↦ ⟨h, hle⟩),
        fun h ↦ h.elim And.left And.left⟩
    calc ∫ p in S,
          (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2)
            ∂(μX.prod μY)
        = (∫ p in S ∩ A,
            (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2)
              ∂(μX.prod μY)) +
          ∫ p in S ∩ B,
            (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) * f (min p.1 p.2)
              ∂(μX.prod μY) := by
          conv_lhs => rw [hSA]
          exact setIntegral_union (Set.disjoint_left.mpr fun p h1 h2 ↦
            not_lt.mpr (show p.2 ≤ p.1 from h2.2) (show p.1 < p.2 from h1.2))
            (hSm.inter hBm) (hint_prod.mono_set Set.inter_subset_left)
            (hint_prod.mono_set Set.inter_subset_left)
      _ = (∫ p in S ∩ A, f p.1 ∂(μX.prod μY)) +
          ((m + 2 : ℝ) / (m + 1 : ℝ)) * (∫ p in S ∩ B, f p.2 ∂(μX.prod μY)) := by
          congr 1
          · refine setIntegral_congr_fun (hSm.inter hAm) fun p hp ↦ ?_
            rw [ite_eq_left (show p.1 < p.2 from hp.2), one_mul, min_eq_left hp.2.le]
          · rw [← integral_const_mul]
            refine setIntegral_congr_fun (hSm.inter hBm) fun p hp ↦ ?_
            rw [ite_eq_right (show p.2 ≤ p.1 from hp.2).not_gt, min_eq_right hp.2]
  have hI1 : ∫ p in S ∩ A, f p.1 ∂(μX.prod μY) =
      ∫ x in Set.Ioo a t, f x ∂stuteUncensoredSubMeasure μX μY := by
    have hmem_iff : ∀ x y, (x, y) ∈ S ∩ A ↔ x ∈ Set.Ioo a t ∧ y ∈ Set.Ioi x := fun x y ↦ by
      simp only [S, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨hm, hlt⟩ ↦ ⟨by rwa [min_eq_left hlt.le] at hm, hlt⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨by rwa [min_eq_left hlt.le], hlt⟩⟩
    rw [stuteUncensoredSubMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_measure_Ioi μY) (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _) f
      measurableSet_Ioo, ← integral_indicator (hSm.inter hAm)]
    have hF1 : (S ∩ A).indicator (fun p : ℝ × ℝ ↦ f p.1) = (S ∩ A).indicator (f ∘ Prod.fst) := rfl
    rw [hF1, integral_prod _ ((Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable
        (m + 1 : ℝ) (Filter.Eventually.of_forall fun p ↦ hf_le p.1)).indicator (hSm.inter hAm)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a t)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hsec : ∫ y, (S ∩ A).indicator (f ∘ Prod.fst) (x, y) ∂μY = ∫ _ in Set.Ioi x, f x ∂μY := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change (S ∩ A).indicator (f ∘ Prod.fst) (x, y) = (Set.Ioi x).indicator (fun _ ↦ f x) y
        by_cases hy : y ∈ Set.Ioi x
        · rw [Set.indicator_of_mem ((hmem_iff x y).mpr ⟨hx, hy⟩), Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem (fun h ↦ hy ((hmem_iff x y).mp h).2),
            Set.indicator_of_notMem hy]
      rw [hsec, setIntegral_const, smul_eq_mul, measureReal_def, smul_eq_mul, mul_comm]
    · intro x hx
      simp [Set.indicator_of_notMem (fun h ↦ hx ((hmem_iff x _).mp h).1)]
  have hI2 : ∫ p in S ∩ B, f p.2 ∂(μX.prod μY) =
      ∫ y in Set.Ioo a t, f y ∂stuteCensoredSubMeasure μX μY := by
    have hmem_iff : ∀ x y, (x, y) ∈ S ∩ B ↔ y ∈ Set.Ioo a t ∧ x ∈ Set.Ici y := fun x y ↦ by
      simp only [S, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun ⟨hm, hle⟩ ↦ ⟨by rwa [min_eq_right hle] at hm, hle⟩,
        fun ⟨hy, hle⟩ ↦ ⟨by rwa [min_eq_right hle], hle⟩⟩
    rw [stuteCensoredSubMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_measure_Ici μX) (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _) f
      measurableSet_Ioo, ← integral_indicator (hSm.inter hBm), ← integral_prod_swap,
      ← Measure.prod_swap]
    have hint_swap : Integrable (fun q : ℝ × ℝ ↦
        (S ∩ B).indicator (fun p : ℝ × ℝ ↦ f p.2) q.swap) (μY.prod μX) :=
      Measure.measurePreserving_swap.integrable_comp_of_integrable
        ((Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable (m + 1 : ℝ)
          (Filter.Eventually.of_forall fun p ↦ hf_le p.2)).indicator (hSm.inter hBm))
    rw [Measure.prod_swap, integral_prod _ hint_swap,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a t)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hsec : ∫ x, (S ∩ B).indicator (fun p : ℝ × ℝ ↦ f p.2) (y, x).swap ∂μX =
          ∫ _ in Set.Ici y, f y ∂μX := by
        rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change (S ∩ B).indicator (fun p : ℝ × ℝ ↦ f p.2) (y, x).swap =
          (Set.Ici y).indicator (fun _ ↦ f y) x
        by_cases hx : x ∈ Set.Ici y
        · simp only [Prod.swap_prod_mk]
          rw [Set.indicator_of_mem ((hmem_iff x y).mpr ⟨hy, hx⟩), Set.indicator_of_mem hx]
        · simp only [Prod.swap_prod_mk]
          rw [Set.indicator_of_notMem (fun h ↦ hx ((hmem_iff x y).mp h).2),
            Set.indicator_of_notMem hx]
      rw [hsec, setIntegral_const, smul_eq_mul, measureReal_def, smul_eq_mul, mul_comm]
    · intro y hy
      have hsec : ∀ x, (S ∩ B).indicator (fun p : ℝ × ℝ ↦ f p.2) (y, x).swap = 0 := fun x ↦
        Set.indicator_of_notMem (fun h ↦ hy ((hmem_iff x y).mp h).1) _
      simp only [Prod.swap_prod_mk] at hsec; simp [hsec]
  have hf_int : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], IntegrableOn f (Set.Ioo a t) ν :=
    fun ν _ ↦ (Integrable.of_bound hf.aestronglyMeasurable (m + 1 : ℝ)
      (Filter.Eventually.of_forall fun z ↦ hf_le z)).integrableOn
  rw [hsplit, hI1, hI2]
  have hrhs_expand : ∫ z in Set.Ioo a t, f z ∂stuteWeightMeasure μX μY m =
      (m + 1 : ℝ) * (∫ z in Set.Ioo a t, f z ∂μZ) +
      ∫ z in Set.Ioo a t, f z ∂stuteCensoredSubMeasure μX μY := by
    rw [stuteWeightMeasure_def, Measure.restrict_add, Measure.restrict_smul, integral_add_measure
        (((hf_int μZ).integrable).smul_measure (ENNReal.natCast_ne_top _))
        (hf_int (stuteCensoredSubMeasure μX μY)).integrable,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]
    norm_cast
  have hZ_split : ∫ z in Set.Ioo a t, f z ∂μZ =
      (∫ z in Set.Ioo a t, f z ∂stuteUncensoredSubMeasure μX μY) +
      (∫ z in Set.Ioo a t, f z ∂stuteCensoredSubMeasure μX μY) := by
    change ∫ z in Set.Ioo a t, f z ∂((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) = _
    rw [map_min_prod_eq_add_stuteSubMeasures, Measure.restrict_add,
      integral_add_measure (hf_int (stuteUncensoredSubMeasure μX μY)).integrable
        (hf_int (stuteCensoredSubMeasure μX μY)).integrable]
  rw [hrhs_expand, hZ_split]
  field_simp [hm_ne]; ring

end SubMeasures

/-! ### Recursive envelope `U_m(t, a)` and exact prefix-weight expectation -/

section EnvelopeRecursion

/-- Stute's recursive envelope $U_m(t, a)$ defined inductively by $U_0(t, a) = 1$ and
$U_{m+1}(t, a) = S_{\mu_{\min}}(t)^{m+1} + \int_{(a, t)} U_m(t, z)\,\mathrm{d}\nu_m(z)$ where
$\nu_m = (m + 1) H + \tilde{H}^0$. -/
noncomputable def stuteEnvelopeU (μX μY : Measure ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | m + 1, t, a =>
    survivalFun ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (m + 1) +
      ∫ z in Set.Ioo a t, stuteEnvelopeU μX μY m t z ∂stuteWeightMeasure μX μY m

/-- Base case `stuteEnvelopeU μX μY 0 t a = 1`. -/
@[simp]
theorem stuteEnvelopeU_zero (μX μY : Measure ℝ) (t a : ℝ) : stuteEnvelopeU μX μY 0 t a = 1 := by
  rfl

/-- Recursive step equation for `stuteEnvelopeU`. -/
theorem stuteEnvelopeU_succ (μX μY : Measure ℝ) (m : ℕ) (t a : ℝ) :
    stuteEnvelopeU μX μY (m + 1) t a =
      survivalFun ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (m + 1) +
        ∫ z in Set.Ioo a t, stuteEnvelopeU μX μY m t z ∂stuteWeightMeasure μX μY m := by
  rfl

private lemma stuteEnvelopeU_props (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (m : ℕ) (t : ℝ) :
    (∀ a, 0 ≤ stuteEnvelopeU μX μY m t a) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ a, stuteEnvelopeU μX μY m t a ≤ C) ∧
    Antitone (fun a ↦ stuteEnvelopeU μX μY m t a) := by
  induction m with
  | zero =>
    exact ⟨fun _ ↦ by simp, ⟨1, zero_le_one, fun _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨hnn, ⟨C, hC_nn, hC⟩, hanti⟩ := ih
    have _ := isFiniteMeasure_stuteWeightMeasure μX μY m
    have h_int_m : Integrable (fun z ↦ stuteEnvelopeU μX μY m t z)
        (stuteWeightMeasure μX μY m) :=
      Integrable.of_bound hanti.measurable.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hnn z)]; exact hC z)
    let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
    have hsurv_nn : 0 ≤ survivalFun μZ t := survivalFun_nonneg _ _
    refine ⟨fun a ↦ add_nonneg (pow_nonneg hsurv_nn _)
        (setIntegral_nonneg measurableSet_Ioo fun z _ ↦ hnn z),
      ⟨1 + C * (stuteWeightMeasure μX μY m).real Set.univ, by positivity, fun a ↦ by
        rw [stuteEnvelopeU_succ]
        refine add_le_add (pow_le_one₀ hsurv_nn (survivalFun_le_one μZ t)) ?_
        calc ∫ z in Set.Ioo a t, stuteEnvelopeU μX μY m t z ∂stuteWeightMeasure μX μY m
            ≤ ∫ _ in Set.Ioo a t, C ∂stuteWeightMeasure μX μY m :=
              setIntegral_mono_on h_int_m.integrableOn integrableOn_const measurableSet_Ioo
                fun z _ ↦ hC z
          _ = C * (stuteWeightMeasure μX μY m).real (Set.Ioo a t) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ C * (stuteWeightMeasure μX μY m).real Set.univ :=
              mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hC_nn⟩,
      fun a₁ a₂ ha ↦ add_le_add le_rfl (setIntegral_mono_set h_int_m.integrableOn
        (Filter.Eventually.of_forall hnn)
        (Filter.Eventually.of_forall fun _ hz ↦ Set.Ioo_subset_Ioo_left ha hz))⟩

/-- Nonnegativity of `stuteEnvelopeU μX μY m t a`. -/
theorem stuteEnvelopeU_nonneg (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (m : ℕ) (t a : ℝ) : 0 ≤ stuteEnvelopeU μX μY m t a :=
  (stuteEnvelopeU_props μX μY m t).1 a

/-- Existence of a global uniform upper bound for `a ↦ stuteEnvelopeU μX μY m t a`. -/
theorem stuteEnvelopeU_bdd (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (m : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, stuteEnvelopeU μX μY m t a ≤ C :=
  (stuteEnvelopeU_props μX μY m t).2.1

/-- Antitonicity of `a ↦ stuteEnvelopeU μX μY m t a`. -/
theorem antitone_stuteEnvelopeU (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (m : ℕ) (t : ℝ) :
    Antitone (fun a ↦ stuteEnvelopeU μX μY m t a) :=
  (stuteEnvelopeU_props μX μY m t).2.2

/-- Measurability of `a ↦ stuteEnvelopeU μX μY m t a`. -/
theorem measurable_stuteEnvelopeU (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (m : ℕ) (t : ℝ) :
    Measurable (fun a ↦ stuteEnvelopeU μX μY m t a) :=
  (antitone_stuteEnvelopeU μX μY m t).measurable

/-- Exact expectation identity: for any `a ≤ t`, under continuous minimum CDF `hZ`,
`∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeight m a t x δFn = stuteEnvelopeU μX μY m t a`. -/
theorem integral_kaplanMeierPrefixWeight_eq_stuteEnvelopeU {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_ae : ∀ᵐ p ∂(μX.prod μY), δFn p.1 p.2 = decide (p.1 < p.2)) :
    ∀ (m : ℕ) (t a : ℝ), a ≤ t →
      ∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeight m a t x δFn
        ∂(Measure.pi fun _ : Fin m ↦ μX.prod μY) =
      stuteEnvelopeU μX μY m t a := by
  intro m; induction m with
  | zero => intro t a _; simp [kaplanMeierPrefixWeight_def, kaplanMeierPrefixWeightFull_def]
  | succ m ih =>
    intro t a hat
    let ν := μX.prod μY
    let μZ := ν.map fun p : ℝ × ℝ ↦ min p.1 p.2
    have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
    have _ := isProbabilityMeasure_map_min μX μY
    have hcongr : (fun x : Fin (m + 1) → ℝ × ℝ ↦ kaplanMeierPrefixWeight (m + 1) a t x δFn) =ᵐ[
        Measure.pi fun _ ↦ ν]
        fun x ↦ (if ∀ i : Fin (m + 1), t < min (x i).1 (x i).2 then 1 else 0) +
          ∑ i : Fin (m + 1),
            (if a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t then
              (if (x i).1 < (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
                kaplanMeierPrefixWeight m (min (x i).1 (x i).2) t (fun j ↦ x (i.succAbove j)) δFn
             else 0) := by
      filter_upwards [ae_injective_pi_min hZ (m + 1), ae_forall_min_pair_ne hZ (m + 1) t,
        ae_forall_delta_eq δFn hδ_ae (m + 1)] with x hx_inj hx_net hx_δ
      rw [kaplanMeierPrefixWeight_succ_eq m a t hat x δFn hx_inj hx_net]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t
      · simp only [h1, hx_δ i, decide_eq_true_eq]
      · simp only [h1, ite_false]
    rw [integral_congr_ae hcongr]
    have h_int_surv : Integrable (fun x : Fin (m + 1) → ℝ × ℝ ↦
        if ∀ i : Fin (m + 1), t < min (x i).1 (x i).2 then (1 : ℝ) else 0)
        (Measure.pi fun _ ↦ ν) := by
      refine Integrable.of_bound
        (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (by fun_prop)
    have h_term_int : ∀ i : Fin (m + 1), Integrable (fun x : Fin (m + 1) → ℝ × ℝ ↦
        if a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t then
          (if (x i).1 < (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
            kaplanMeierPrefixWeight m (min (x i).1 (x i).2) t (fun j ↦ x (i.succAbove j)) δFn
        else 0) (Measure.pi fun _ ↦ ν) := fun i ↦ by
      have hZi : Measurable (fun x : Fin (m + 1) → ℝ × ℝ ↦ min (x i).1 (x i).2) := by fun_prop
      refine Integrable.of_bound (Measurable.ite
          ((measurableSet_lt measurable_const hZi).inter (measurableSet_lt hZi measurable_const))
          ((Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
            measurable_const).mul ((measurable_kaplanMeierPrefixWeight_uncurry m t δFn hδm).comp
              (hZi.prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)))))
          measurable_const).aestronglyMeasurable
        (((m + 2 : ℝ) / (m + 1 : ℝ)) * (m + 1 : ℝ)) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_one, one_mul,
          abs_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
        exact (kaplanMeierPrefixWeight_le_succ _ _ _ _ _).trans
          (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr (by linarith)))
      · rw [abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
        exact mul_le_mul_of_nonneg_left
          (kaplanMeierPrefixWeight_le_succ _ _ _ _ _) (by positivity)
      · rw [abs_zero]; positivity
    rw [integral_add h_int_surv (integrable_finsetSum Finset.univ fun i _ ↦ h_term_int i),
      integral_finsetSum Finset.univ fun i _ ↦ h_term_int i]
    have h_surv_eq : (∫ x : Fin (m + 1) → ℝ × ℝ,
        (if ∀ i : Fin (m + 1), t < min (x i).1 (x i).2 then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ ↦ ν)) = survivalFun μZ t ^ (m + 1) := by
      let S_all : Set (Fin (m + 1) → ℝ × ℝ) := Set.univ.pi fun _ ↦ {p : ℝ × ℝ | t < min p.1 p.2}
      rw [show (fun x : Fin (m + 1) → ℝ × ℝ ↦
            if ∀ i : Fin (m + 1), t < min (x i).1 (x i).2 then (1 : ℝ) else 0) =
          S_all.indicator 1 by
          funext x
          by_cases hx : ∀ i : Fin (m + 1), t < min (x i).1 (x i).2
          · have hx' : x ∈ S_all := Set.mem_univ_pi.mpr fun i ↦ hx i
            rw [ite_eq_left hx, Set.indicator_of_mem hx', Pi.one_apply]
          · have hx' : x ∉ S_all := fun hm ↦ hx fun i ↦ Set.mem_univ_pi.mp hm i
            rw [ite_eq_right hx, Set.indicator_of_notMem hx'],
        integral_indicator_one (MeasurableSet.univ_pi fun _ ↦
          measurableSet_lt measurable_const hmin),
        Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]
      congr 1
      rw [survivalFun_eq_measureReal_Ioi, Measure.real, Measure.map_apply hmin measurableSet_Ioi]
      rfl
    have h_term_eq : ∀ i : Fin (m + 1),
        (∫ x : Fin (m + 1) → ℝ × ℝ,
          (if a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t then
            (if (x i).1 < (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
              kaplanMeierPrefixWeight m (min (x i).1 (x i).2) t
                (fun j ↦ x (i.succAbove j)) δFn
          else 0) ∂(Measure.pi fun _ ↦ ν)) =
        ∫ p in {p : ℝ × ℝ | a < min p.1 p.2 ∧ min p.1 p.2 < t},
          (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
            stuteEnvelopeU μX μY m t (min p.1 p.2) ∂ν := fun i ↦ by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) i
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) i
      let F : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun q ↦
        if a < min q.1.1 q.1.2 ∧ min q.1.1 q.1.2 < t then
          (if q.1.1 < q.1.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
            kaplanMeierPrefixWeight m (min q.1.1 q.1.2) t q.2 δFn else 0
      have hF_int : Integrable F (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) := by
        refine Integrable.of_bound (Measurable.ite
            ((measurableSet_lt measurable_const (hmin.comp measurable_fst)).inter
              (measurableSet_lt (hmin.comp measurable_fst) measurable_const))
            ((Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
              measurable_const).mul ((measurable_kaplanMeierPrefixWeight_uncurry m t δFn hδm).comp
                ((hmin.comp measurable_fst).prodMk measurable_snd)))
            measurable_const).aestronglyMeasurable
          (((m + 2 : ℝ) / (m + 1 : ℝ)) * (m + 1 : ℝ)) (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [F]
        split_ifs
        · rw [abs_mul, abs_one, one_mul,
            abs_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
          exact (kaplanMeierPrefixWeight_le_succ _ _ _ _ _).trans
            (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr (by linarith)))
        · rw [abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
          exact mul_le_mul_of_nonneg_left
            (kaplanMeierPrefixWeight_le_succ _ _ _ _ _) (by positivity)
        · rw [abs_zero]; positivity
      rw [show (fun x : Fin (m + 1) → ℝ × ℝ ↦
          if a < min (x i).1 (x i).2 ∧ min (x i).1 (x i).2 < t then
            (if (x i).1 < (x i).2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
              kaplanMeierPrefixWeight m (min (x i).1 (x i).2) t
                (fun j ↦ x (i.succAbove j)) δFn
          else 0) = fun x ↦ F (e x) from rfl, hmp.integral_comp' F, integral_prod F hF_int,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
          {p : ℝ × ℝ | a < min p.1 p.2 ∧ min p.1 p.2 < t})]
      · refine setIntegral_congr_fun ((measurableSet_lt measurable_const hmin).inter
            (measurableSet_lt hmin measurable_const)) fun p hp ↦ ?_
        have hsec : (fun q : Fin m → ℝ × ℝ ↦ F (p, q)) = fun q ↦
            (if p.1 < p.2 then (1 : ℝ) else ((m + 2 : ℝ) / (m + 1 : ℝ))) *
              kaplanMeierPrefixWeight m (min p.1 p.2) t q δFn := by
          ext q; dsimp only [F]; exact ite_eq_left hp
        rw [hsec, integral_const_mul, ih t (min p.1 p.2) hp.2.le]
      · intro p hp
        have hsec : ∀ q : Fin m → ℝ × ℝ, F (p, q) = 0 := fun q ↦ by
          dsimp only [F]; exact ite_eq_right hp
        simp [hsec]
    simp_rw [h_surv_eq, h_term_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    rw [show ((m : ℝ) + 1) = (m + 1 : ℝ) from rfl,
      integral_subMeasures_eq_stuteWeight m t a (measurable_stuteEnvelopeU μX μY m t) (fun z ↦ ?_),
      stuteEnvelopeU_succ]
    have hnn := stuteEnvelopeU_nonneg μX μY m t z
    have h_le : stuteEnvelopeU μX μY m t z ≤ (m + 1 : ℝ) := by
      by_cases hzt : z ≤ t
      · rw [← ih t z hzt]
        calc ∫ x : Fin m → ℝ × ℝ,
              kaplanMeierPrefixWeight m z t x δFn ∂(Measure.pi fun _ : Fin m ↦ ν)
            ≤ ∫ _ : Fin m → ℝ × ℝ, (m + 1 : ℝ) ∂(Measure.pi fun _ : Fin m ↦ ν) :=
              integral_mono (Integrable.of_bound
                (measurable_kaplanMeierPrefixWeight m z t δFn hδm).aestronglyMeasurable
                (m + 1 : ℝ)
                (Filter.Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
                  exact kaplanMeierPrefixWeight_le_succ _ _ _ _ _))
                (integrable_const _) fun x ↦ kaplanMeierPrefixWeight_le_succ _ _ _ _ _
          _ = (m + 1 : ℝ) := by simp
      · rcases m with _ | m'
        · simp
        · rw [stuteEnvelopeU_succ, Set.Ioo_eq_empty_of_le (lt_of_not_ge hzt).le,
            setIntegral_empty, add_zero]
          exact (pow_le_one₀ (survivalFun_nonneg _ _) (survivalFun_le_one μZ t)).trans
            (by exact_mod_cast (by omega : 1 ≤ m' + 1 + 1))
    rw [abs_of_nonneg hnn]
    exact h_le

end EnvelopeRecursion

end ProbabilityTheory
