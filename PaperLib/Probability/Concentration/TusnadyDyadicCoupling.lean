module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.Concentration.TusnadyPathTail
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Randomization

/-!
# Tusnády Dyadic Coupling and Global Empirical-Bridge Assembly

Establishes the fixed-`n` KMT exponential tail coupling via Tusnády's dyadic tree and conditional
randomization, and assembles a single global probability space carrying an i.i.d. uniform `[0, 1]`
sequence `U` and standard real Brownian motions `W n` satisfying the universal `O(log n / √n)`
empirical-bridge tail bound over rationals in `[0, 1]`.

## Main declarations

* `natCons`, `natCons_zero`, `natCons_succ`: sequence cons helper for gluing independent Wiener
  increments on `[1, ∞)`.
* `tusnady_empirical_bridge_coupling`: global KMT empirical-bridge coupling over rationals in
  `[0, 1]` with universal constants `C = 2301`, `K = 4 + exp 3 + 6 * exp (1 / 2)`, and
  `lam = 1 / 1152`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Fixed-`n` dyadic KMT coupling and functional randomization -/

section FixedNCoupling

private abbrev RatUnit : Type := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

private instance : Nonempty RatUnit := ⟨⟨0, by norm_num⟩⟩

private noncomputable def finiteRatDev (n : ℕ) (p : (Fin n → ℝ) × C(unitInterval, ℝ)) : ℝ :=
  ⨆ q : RatUnit,
    |Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
          (q.val : ℝ)) -
      ((p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0))|

private lemma bddAbove_finiteRatDev (n : ℕ) (p : (Fin n → ℝ) × C(unitInterval, ℝ)) :
    BddAbove (Set.range fun q : RatUnit ↦
      |Real.sqrt (n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
            (q.val : ℝ)) -
        ((p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0))|) := by
  refine ⟨Real.sqrt (n : ℝ) * 2 + 4 * ‖p.2‖, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hind_nn : 0 ≤ ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i) :=
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hind_le : ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            by_cases h : p.1 i ∈ Iic (q.val : ℝ) <;> simp [h]
      _ = (n : ℝ) := by simp
  have havg_nn :
      0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i) :=
    mul_nonneg (by positivity) hind_nn
  have havg_le :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hind_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hemp : |((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
      (q.val : ℝ)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [q.property.1, q.property.2]
  have hpt : ∀ t : unitInterval, |p.2 t| ≤ ‖p.2‖ := fun t ↦ by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm p.2 t
  have hbr : |(p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0)| ≤
      4 * ‖p.2‖ := by
    have h1 : |p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0| ≤ 2 * ‖p.2‖ := by
      linarith [abs_sub (p.2 ⟨(q.val : ℝ), q.property⟩)
          (p.2 0), hpt ⟨(q.val : ℝ), q.property⟩, hpt 0]
    have h2 : |(q.val : ℝ) * (p.2 1 - p.2 0)| ≤ 2 * ‖p.2‖ := by
      rw [abs_mul, abs_of_nonneg q.property.1]
      have hdiff : |p.2 1 - p.2 0| ≤ 2 * ‖p.2‖ := by
        linarith [abs_sub (p.2 1) (p.2 0), hpt 1, hpt 0]
      exact (mul_le_of_le_one_left (abs_nonneg _) q.property.2).trans hdiff
    linarith [abs_sub (p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) ((q.val : ℝ) * (p.2 1 - p.2 0))]
  calc |Real.sqrt (n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
            (q.val : ℝ)) -
        ((p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0))|
      ≤ |Real.sqrt (n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
            (q.val : ℝ))| +
        |(p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0)| := abs_sub _ _
    _ ≤ Real.sqrt (n : ℝ) * 2 + 4 * ‖p.2‖ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_le_add (mul_le_mul_of_nonneg_left hemp (Real.sqrt_nonneg _)) hbr

private lemma measurable_finiteRatDev (n : ℕ) : Measurable (finiteRatDev n) := by
  let g : RatUnit → ((Fin n → ℝ) × C(unitInterval, ℝ)) → ℝ := fun q p ↦
    |Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) -
          (q.val : ℝ)) -
      ((p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0))|
  have hg_meas : ∀ q : RatUnit, Measurable (g q) := fun q ↦ by
    have hsum : Measurable (fun p : (Fin n → ℝ) × C(unitInterval, ℝ) ↦
        ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) :=
      Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator measurableSet_Iic).comp
          ((measurable_pi_apply i).comp measurable_fst)
    have hbr : Measurable (fun p : (Fin n → ℝ) × C(unitInterval, ℝ) ↦
        (p.2 ⟨(q.val : ℝ), q.property⟩ - p.2 0) - (q.val : ℝ) * (p.2 1 - p.2 0)) := by
      have hm : ∀ t : unitInterval,
          Measurable (fun p : (Fin n → ℝ) × C(unitInterval, ℝ) ↦ p.2 t) := fun t ↦
        (ContinuousMap.measurable_eval t).comp measurable_snd
      exact ((hm ⟨(q.val : ℝ), q.property⟩).sub (hm 0)).sub (measurable_const.mul ((hm 1).sub
          (hm 0)))
    exact continuous_abs.measurable.comp
      ((measurable_const.mul ((measurable_const.mul hsum).sub measurable_const)).sub hbr)
  have heq : finiteRatDev n = fun p ↦ (⨆ q : RatUnit, ENNReal.ofReal (g q p)).toReal := by
    ext p
    have hbdd := bddAbove_finiteRatDev n p
    have htop : (⨆ q : RatUnit, ENNReal.ofReal (g q p)) ≤ ENNReal.ofReal (⨆ q : RatUnit, g q p) :=
      iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd q)
    refine le_antisymm (ciSup_le fun q ↦ ?_)
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htop).trans_eq
        (ENNReal.toReal_ofReal (le_ciSup_of_le hbdd ⟨0, by norm_num⟩ (abs_nonneg _))))
    have hle := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop)
      (le_iSup (fun r : RatUnit ↦ ENNReal.ofReal (g r p)) q)
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iSup fun q ↦ ENNReal.measurable_ofReal.comp (hg_meas q))

private lemma gaussianReal_abs_ge_le_std {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hpos : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) u hu
      (integrable_exp_mul_gaussianReal u)
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    rw [hm, ← Real.exp_add] at h
    simpa only [id_eq, show -u * u + u ^ 2 / 2 = -u ^ 2 / 2 by ring] using h
  have hlaw_neg : HasLaw (-id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    simpa only [neg_zero] using
      gaussianReal_neg (μ := 0) (v := 1) (HasLaw.id (μ := gaussianReal 0 1))
  have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
      (gaussianReal 0 1).real {x : ℝ | u ≤ x} :=
    hlaw_neg.measureReal_eq (p := fun y : ℝ ↦ u ≤ y) measurableSet_Ici
  have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := fun x hx ↦
    (le_total 0 x).imp (fun h ↦ by simpa [abs_of_nonneg h] using hx)
      (fun h ↦ by simpa [abs_of_nonpos h] using hx)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by rw [hneg]; linarith)

private lemma gaussianReal_abs_ge_le_var {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real {y : ℝ | a ≤ |y|} ≤ 2 * Real.exp (-a ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  let σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
    congr 1; exact NNReal.eq (Real.sq_sqrt hv_pos.le)
  have hmeas : MeasurableSet {y : ℝ | a ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [← hmap, measureReal_def, Measure.map_apply (measurable_const_mul σ) hmeas, ← measureReal_def]
  have hpre : (σ * ·) ⁻¹' {y : ℝ | a ≤ |y|} = {x : ℝ | a / σ ≤ |x|} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hσ_pos]
    rw [div_le_iff₀ hσ_pos, mul_comm]
  rw [hpre]
  refine (gaussianReal_abs_ge_le_std (div_nonneg ha hσ_pos.le)).trans_eq ?_
  congr 2
  rw [div_pow, Real.sq_sqrt hv_pos.le]; ring

private lemma gluedWienerProcess_unit_eq (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    gluedWienerProcess ⟨t.val, t.property.1⟩ ω = ω 0 t - ω 0 0 := by
  let t0 : ℝ≥0 := ⟨t.val, t.property.1⟩
  have hle : t0 ≤ (1 : ℝ≥0) := t.property.2
  have hgl := gluedWienerProcess_eq_on_Icc 0 (t := t0)
    ⟨by simp, by simpa using hle⟩ ω
  change gluedWienerProcess t0 ω = ω 0 t - ω 0 0
  rw [hgl, Finset.range_zero, Finset.sum_empty, zero_add]
  congr 1
  exact congrArg (ω 0) (Subtype.ext (by simp [t0]; rfl))

private lemma wiener_rat_interval_osc_tail (s : unitInterval) {h : ℝ} (hh : 0 < h)
    (hsh : (s : ℝ) + h ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
        (⋃ q : {q : ℚ // (s : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ) + h},
          {γ : C(unitInterval, ℝ) |
            a < |γ ⟨(q.val : ℝ), ⟨s.property.1.trans q.property.1, q.property.2.trans hsh⟩⟩ -
                γ s|}) ≤
      4 * Real.exp (-a ^ 2 / (2 * h)) := by
  let Q := {q : ℚ // (s : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ) + h}
  let qPt : Q → unitInterval :=
      fun q ↦ ⟨(q.val : ℝ), ⟨s.property.1.trans q.property.1, q.property.2.trans hsh⟩⟩
  let E : Set C(unitInterval, ℝ) := ⋃ q : Q, {γ | a < |γ (qPt q) - γ s|}
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun q ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((ContinuousMap.measurable_eval (qPt q)).sub (ContinuousMap.measurable_eval s)))
  have hmp0 : MeasurePreserving (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0)
      stdWienerInfinitePi (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    rw [stdWienerInfinitePi_def]
    exact measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) 0
  rw [← hmp0.measureReal_preimage hE_meas.nullMeasurableSet]
  let s0 : ℝ≥0 := ⟨s.val, s.property.1⟩
  let h0 : ℝ≥0 := ⟨h, hh.le⟩
  have hh0_pos : (0 : ℝ≥0) < h0 := NNReal.coe_lt_coe.mp hh
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun u ω ↦ gluedWienerProcess (s0 + u) ω - gluedWienerProcess s0 ω
  have hB_pre : IsPreBrownianReal B stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.shift s0
  have hB_sm : ∀ u, StronglyMeasurable (B u) := fun u ↦
    ((measurable_gluedWienerProcess (s0 + u)).sub
      (measurable_gluedWienerProcess s0)).stronglyMeasurable
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦
    ((continuous_gluedWienerProcess ω).comp
      (continuous_const.add continuous_id)).sub continuous_const
  have hB_zero : ∀ ω, B 0 ω = 0 := fun ω ↦ by simp [B]
  have hsub : (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0) ⁻¹' E ⊆
      {ω | a ≤ processRunningMax B h0 ω} ∪ {ω | a ≤ processRunningMax (-B) h0 ω} := by
    intro ω hω
    simp only [Set.mem_preimage, E, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
    rcases hω with ⟨q, hq⟩
    let u : ℝ≥0 := ⟨(q.val : ℝ) - (s : ℝ), sub_nonneg.mpr q.property.1⟩
    have hu_mem : u ∈ Set.Icc (0 : ℝ≥0) h0 :=
      ⟨bot_le, NNReal.coe_le_coe.mp (sub_le_iff_le_add'.mpr q.property.2)⟩
    have hBu : B u ω = ω 0 (qPt q) - ω 0 s := by
      dsimp only [B]
      have hsu_eq : s0 + u = ⟨(qPt q : ℝ), (qPt q).property.1⟩ := NNReal.eq (by
        change (s : ℝ) + ((q.val : ℝ) - (s : ℝ)) = (q.val : ℝ); ring)
      have hs_eq : s0 = ⟨(s : ℝ), s.property.1⟩ := rfl
      rw [hsu_eq, hs_eq, gluedWienerProcess_unit_eq, gluedWienerProcess_unit_eq]; ring
    rw [← hBu] at hq
    rcases le_total 0 (B u ω) with hnn | hnp
    · left
      rw [abs_of_nonneg hnn] at hq
      have hbdd : BddAbove ((fun t ↦ B t ω) '' Set.Icc 0 h0) :=
        (isCompact_Icc.image (hB_cont ω)).bddAbove
      exact hq.le.trans (le_csSup hbdd ⟨u, hu_mem, rfl⟩)
    · right
      rw [abs_of_nonpos hnp] at hq
      have hbdd : BddAbove ((fun t ↦ (-B) t ω) '' Set.Icc 0 h0) :=
        (isCompact_Icc.image (hB_cont ω).neg).bddAbove
      exact hq.le.trans (le_csSup hbdd ⟨u, hu_mem, rfl⟩)
  have hmeas_abs : MeasurableSet {y : ℝ | a ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have href1 : stdWienerInfinitePi.real {ω | a ≤ processRunningMax B h0 ω} =
      (gaussianReal 0 h0).real {y : ℝ | a ≤ |y|} := by
    rw [measureReal_def,
      (hB_pre.isFilteredPreBrownianReal_natural hB_sm).measure_le_processRunningMax_eq_abs
        hB_cont hB_zero hh0_pos ha,
      ← measureReal_def,
      (hB_pre.hasLaw_eval h0).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|) hmeas_abs]
  have href2 : stdWienerInfinitePi.real {ω | a ≤ processRunningMax (-B) h0 ω} =
      (gaussianReal 0 h0).real {y : ℝ | a ≤ |y|} := by
    have hfilt := hB_pre.neg.isFilteredPreBrownianReal_natural (fun u ↦ (hB_sm u).neg)
    rw [measureReal_def,
      hfilt.measure_le_processRunningMax_eq_abs
        (fun ω ↦ (hB_cont ω).neg) (fun ω ↦ by simp [hB_zero ω]) hh0_pos ha,
      ← measureReal_def,
      (hB_pre.neg.hasLaw_eval h0).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|) hmeas_abs]
  have hvar_bd : (gaussianReal 0 h0).real {y : ℝ | a ≤ |y|} ≤ 2 * Real.exp (-a ^ 2 / (2 * h)) :=
    gaussianReal_abs_ge_le_var hh0_pos ha
  calc stdWienerInfinitePi.real ((fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0) ⁻¹' E)
      ≤ stdWienerInfinitePi.real {ω | a ≤ processRunningMax B h0 ω} +
        stdWienerInfinitePi.real {ω | a ≤ processRunningMax (-B) h0 ω} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * (gaussianReal 0 h0).real {y : ℝ | a ≤ |y|} := by rw [href1, href2]; ring
    _ ≤ 4 * Real.exp (-a ^ 2 / (2 * h)) := by linarith

private lemma dyadic_grid_identity (n L : ℕ) (hn : 1 ≤ n)
    (γ : C(unitInterval, ℝ)) (hγ0 : γ 0 = 0)
    (p : Fin (n.factorial)) {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : m < 2 ^ L) :
    Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n,
            (Iic ((m : ℝ) / (2 ^ L : ℝ))).indicator (fun _ ↦ (1 : ℝ))
              (dyadicUniforms n L ((haarZ L γ, p), v) i)) -
          (m : ℝ) / (2 ^ L : ℝ)) -
      (γ (dyadicUnitPt L m hm.le) - ((m : ℝ) / (2 ^ L : ℝ)) * γ 1) =
    (∑ j : Fin L, schauderWeight L j.val m *
      ((dyadicSplit (dyadicTreeCount n (haarZ L γ) j.val (m / 2 ^ (L - j.val)))
          (pathProj L hm (haarZ L γ) j) : ℝ) -
        (dyadicTreeCount n (haarZ L γ) j.val (m / 2 ^ (L - j.val)) : ℝ) / 2 -
        Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm (haarZ L γ) j)) /
      Real.sqrt (n : ℝ) := by
  let z := haarZ L γ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let E : ℕ → ℝ := fun r ↦
    (∑ k ∈ Finset.range r, (dyadicTreeCount n z L k : ℝ)) -
      (n : ℝ) * ((r : ℝ) / (2 ^ L : ℝ))
  let G : ℕ → ℝ := fun r ↦
    if hr : r ≤ 2 ^ L then
      Real.sqrt (n : ℝ) * (γ (dyadicUnitPt L r hr) - ((r : ℝ) / (2 ^ L : ℝ)) * γ 1)
    else 0
  have hE0 : E 0 = 0 := by simp [E]
  have hE1 : E (2 ^ L) = 0 := by
    dsimp only [E]
    have hsum : ∑ k ∈ Finset.range (2 ^ L), dyadicTreeCount n z L k = n := by
      rw [← Nat.Ico_zero_eq_range]
      simpa using dyadicTreeCount_sum_block n z L 0 0 (by omega) (by norm_num)
    rw [← Nat.cast_sum, hsum]
    push_cast
    rw [div_self (by positivity), mul_one, sub_self]
  have hG0 : G 0 = 0 := by
    have h0 : dyadicUnitPt L 0 (Nat.zero_le _) = 0 := by
      apply Subtype.ext; simp [dyadicUnitPt_coe]
    simp [G, h0, hγ0]
  have hG1 : G (2 ^ L) = 0 := by
    have h1 : dyadicUnitPt L (2 ^ L) le_rfl = 1 := by
      apply Subtype.ext; simp [dyadicUnitPt_coe]
    simp [G, h1]
  have hresE : ∀ j : Fin L,
      dyadicMidResidual L E j.val (m / 2 ^ (L - j.val)) =
        (dyadicSplit (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)))
          (pathProj L hm z j) : ℝ) -
        (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)) : ℝ) / 2 := by
    intro j
    set k := m / 2 ^ (L - j.val)
    have hk : k < 2 ^ j.val := Nat.div_lt_of_lt_mul (by
      rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact hm)
    let F : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range r, (dyadicTreeCount n z L i : ℝ)
    have hE_eq : E = fun r ↦ F r - ((n : ℝ) / (2 ^ L : ℝ)) * (r : ℝ) := by
      ext r; dsimp only [E, F]; ring
    rw [hE_eq, dyadicMidResidual_sub, dyadicMidResidual_linear L _ j.isLt k, sub_zero,
      dyadicMidResidual_def]
    have hpow : 2 ^ (L - j.val) = 2 * 2 ^ (L - (j.val + 1)) := by
      rw [show L - j.val = (L - (j.val + 1)) + 1 by omega, pow_succ]; ring
    have hlo_le_mid : k * 2 ^ (L - j.val) ≤ (2 * k + 1) * 2 ^ (L - (j.val + 1)) := by
      rw [hpow, ← mul_assoc, mul_comm k 2]
      exact Nat.mul_le_mul_right _ (Nat.le_succ (2 * k))
    have hlo_le_hi : k * 2 ^ (L - j.val) ≤ (k + 1) * 2 ^ (L - j.val) :=
      Nat.mul_le_mul_right _ (Nat.le_succ k)
    have hdiff1 : F ((2 * k + 1) * 2 ^ (L - (j.val + 1))) - F (k * 2 ^ (L - j.val)) =
        (dyadicTreeCount n z (j.val + 1) (2 * k) : ℝ) := by
      dsimp only [F]
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hlo_le_mid, add_sub_cancel_left]
      have hleft_eq : k * 2 ^ (L - j.val) = (2 * k) * 2 ^ (L - (j.val + 1)) := by rw [hpow]; ring
      rw [hleft_eq, ← Nat.cast_sum]
      have hbl := dyadicTreeCount_sum_block n z (L - (j.val + 1)) (j.val + 1) (2 * k) (by omega)
        (by rw [pow_succ]; omega)
      rw [show j.val + 1 + (L - (j.val + 1)) = L by omega] at hbl
      exact_mod_cast hbl
    have hdiff2 : F ((k + 1) * 2 ^ (L - j.val)) - F (k * 2 ^ (L - j.val)) =
        (dyadicTreeCount n z j.val k : ℝ) := by
      dsimp only [F]
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hlo_le_hi, add_sub_cancel_left,
        ← Nat.cast_sum]
      have hbl := dyadicTreeCount_sum_block n z (L - j.val) j.val k (by omega) hk
      rw [show j.val + (L - j.val) = L by omega] at hbl
      exact_mod_cast hbl
    have halg : F ((2 * k + 1) * 2 ^ (L - (j.val + 1))) -
          (F (k * 2 ^ (L - j.val)) + F ((k + 1) * 2 ^ (L - j.val))) / 2 =
        (F ((2 * k + 1) * 2 ^ (L - (j.val + 1))) - F (k * 2 ^ (L - j.val))) -
          (F ((k + 1) * 2 ^ (L - j.val)) - F (k * 2 ^ (L - j.val))) / 2 := by ring
    rw [halg, hdiff1, hdiff2, dyadicTreeCount_left n j.isLt hk z, pathProj_apply]
  have hresG : ∀ j : Fin L,
      dyadicMidResidual L G j.val (m / 2 ^ (L - j.val)) =
        Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm z j := by
    intro j
    set k := m / 2 ^ (L - j.val)
    have hk : k < 2 ^ j.val := Nat.div_lt_of_lt_mul (by
      rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact hm)
    have hle_m : (2 * k + 1) * 2 ^ (L - (j.val + 1)) ≤ 2 ^ L := calc
      (2 * k + 1) * 2 ^ (L - (j.val + 1)) ≤ 2 ^ (j.val + 1) * 2 ^ (L - (j.val + 1)) :=
        Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le j.isLt]
    have hle_lo : k * 2 ^ (L - j.val) ≤ 2 ^ L := calc
      k * 2 ^ (L - j.val) ≤ 2 ^ j.val * 2 ^ (L - j.val) := Nat.mul_le_mul_right _ hk.le
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
    have hle_hi : (k + 1) * 2 ^ (L - j.val) ≤ 2 ^ L := calc
      (k + 1) * 2 ^ (L - j.val) ≤ 2 ^ j.val * 2 ^ (L - j.val) := Nat.mul_le_mul_right _ hk
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
    rw [dyadicMidResidual_def]
    dsimp only [G]
    rw [dite_eq_left hle_m, dite_eq_left hle_lo, dite_eq_left hle_hi,
      ← dyadicUnitPt_refine (j.val + 1) L (2 * k + 1) j.isLt (by rw [pow_succ]; omega),
      ← dyadicUnitPt_refine j.val L k j.isLt.le hk.le,
      ← dyadicUnitPt_refine j.val L (k + 1) j.isLt.le hk]
    have hpow : 2 ^ (L - j.val) = 2 * 2 ^ (L - (j.val + 1)) := by
      rw [show L - j.val = (L - (j.val + 1)) + 1 by omega, pow_succ]; ring
    have hlin : (((2 * k + 1) * 2 ^ (L - (j.val + 1)) : ℕ) : ℝ) / (2 ^ L : ℝ) -
        ((((k * 2 ^ (L - j.val) : ℕ) : ℝ) / (2 ^ L : ℝ)) +
          (((k + 1) * 2 ^ (L - j.val) : ℕ) : ℝ) / (2 ^ L : ℝ)) / 2 = 0 := by
      rw [hpow]; push_cast; ring
    have hcancel :
        Real.sqrt (n : ℝ) * (γ (dyadicUnitPt (j.val + 1) (2 * k + 1) (by rw [pow_succ]; omega)) -
            (((2 * k + 1) * 2 ^ (L - (j.val + 1)) : ℕ) : ℝ) / (2 ^ L : ℝ) * γ 1) -
          (Real.sqrt (n : ℝ) * (γ (dyadicUnitPt j.val k hk.le) -
              ((k * 2 ^ (L - j.val) : ℕ) : ℝ) / (2 ^ L : ℝ) * γ 1) +
            Real.sqrt (n : ℝ) * (γ (dyadicUnitPt j.val (k + 1) hk) -
              (((k + 1) * 2 ^ (L - j.val) : ℕ) : ℝ) / (2 ^ L : ℝ) * γ 1)) / 2 =
        Real.sqrt (n : ℝ) *
          (γ (dyadicUnitPt (j.val + 1) (2 * k + 1) (by rw [pow_succ]; omega)) -
            (γ (dyadicUnitPt j.val k hk.le) + γ (dyadicUnitPt j.val (k + 1) hk)) / 2) := by
      have := congrArg (fun t ↦ Real.sqrt (n : ℝ) * γ 1 * t) hlin
      simp only [mul_zero] at this
      linarith
    rw [hcancel, pathProj_apply, show z = haarZ L γ from rfl, haarZ_apply]
    have hsq2 : Real.sqrt ((2 : ℝ) ^ (j.val + 2)) = 2 * Real.sqrt ((2 : ℝ) ^ j.val) := by
      rw [pow_add, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [Real.sqrt_div hn_pos.le, hsq2]
    have hsq_ne : Real.sqrt ((2 : ℝ) ^ j.val) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq_ne]
    ring
  have hsch := dyadic_schauder_expansion L (fun r ↦ E r - G r) hm
    (by simp [hE0, hG0]) (by simp [hE1, hG1])
  have hEm : E m - G m =
      Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) *
            (((n : ℝ)⁻¹ * ∑ i : Fin n,
                (Iic ((m : ℝ) / (2 ^ L : ℝ))).indicator (fun _ ↦ (1 : ℝ))
                  (dyadicUniforms n L ((z, p), v) i)) -
              (m : ℝ) / (2 ^ L : ℝ)) -
          (γ (dyadicUnitPt L m hm.le) - ((m : ℝ) / (2 ^ L : ℝ)) * γ 1)) := by
    dsimp only [E, G]
    rw [dite_eq_left hm.le, dyadicUniforms_empirical_count n L z p hv hm.le]
    have hmul_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    set S_m := ∑ k ∈ Finset.range m, (dyadicTreeCount n z L k : ℝ)
    set b_m := γ (dyadicUnitPt L m hm.le) - ((m : ℝ) / (2 ^ L : ℝ)) * γ 1
    have h1 : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * S_m - (m : ℝ) / (2 ^ L : ℝ)) -
          b_m) =
        (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ((n : ℝ)⁻¹ * S_m - (m : ℝ) / (2 ^ L : ℝ)) -
          Real.sqrt (n : ℝ) * b_m := by ring
    have h2 : (n : ℝ) * ((n : ℝ)⁻¹ * S_m - (m : ℝ) / (2 ^ L : ℝ)) =
        S_m - (n : ℝ) * ((m : ℝ) / (2 ^ L : ℝ)) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [h1, hmul_sq, h2]
  rw [eq_div_iff hsqrt_pos.ne', mul_comm, ← hEm, hsch]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dyadicMidResidual_sub, hresE j, hresG j]

private lemma log_two_bound_for_nat_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have hlog := Real.log_le_log (by positivity) hpow
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hlog
  have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_nn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  have hmul : (2 / 3 : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
  have hsum : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    push_cast; linarith
  linarith

private lemma pow_two_mul_exp_neg_two_le_one (L : ℕ) :
    (2 ^ L : ℝ) * Real.exp (-2 * (L : ℝ)) ≤ 1 := by
  have h1 : (2 : ℝ) * Real.exp (-2) ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (2 : ℝ) ≤ Real.exp 2 := he.trans (Real.exp_le_exp.mpr (by norm_num))
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos 2)).mpr he2
  calc (2 ^ L : ℝ) * Real.exp (-2 * (L : ℝ))
      = ((2 : ℝ) * Real.exp (-2)) ^ L := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    _ ≤ 1 ^ L := pow_le_pow_left₀ (by positivity) h1 L
    _ = 1 := one_pow L

/-- **Fixed-`n` randomized KMT coupling**: for every `n ≥ 2`, there exists a jointly measurable
coding map `f : (Fin n → ℝ) → unitInterval → C(unitInterval, ℝ)` pushing
`Uniform([0, 1])^n × Uniform([0, 1])` forward to `stdWienerMeasure` with the universal KMT
rational-supremum tail bound. -/
private theorem exists_finite_kmt_coupling (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : (Fin n → ℝ) → unitInterval → C(unitInterval, ℝ),
      Measurable (Function.uncurry f) ∧
      ((Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)).prod
          (volume : Measure unitInterval)).map (fun p ↦ f p.1 p.2) =
        (stdWienerMeasure : Measure C(unitInterval, ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x →
        ((Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)).prod
            (volume : Measure unitInterval)).real
          {p | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              finiteRatDev n (p.1, f p.1 p.2)} ≤
          (4 + Real.exp 3 + 6 * Real.exp (1 / 2)) * Real.exp (-(1 / 1152 : ℝ) * x) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  let L : ℕ := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have hn_le : n ≤ 2 ^ L := hn_lt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let W : Measure C(unitInterval, ℝ) := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  have hW : IsWienerMeasure 1 W := isWienerMeasure_wienerMeasure 1
  let μ : Measure ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) :=
    (W.prod (uniformFin n.factorial)).prod (Measure.pi fun _ : Fin n ↦ ν)
  let X : ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) → (Fin n → ℝ) :=
    fun ω ↦ dyadicUniforms n L ((haarZ L ω.1.1, ω.1.2), ω.2)
  let Y : ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) → C(unitInterval, ℝ) :=
    fun ω ↦ ω.1.1
  have hX_meas : Measurable X :=
    (measurable_dyadicUniforms n L).comp
      ((((measurable_haarZ L).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hY_meas : Measurable Y := measurable_fst.comp measurable_fst
  have hX_law : μ.map X = Measure.pi fun _ : Fin n ↦ ν := by
    let g : ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) →
        ((DyadicIdx L → ℝ) × Fin (n.factorial)) × (Fin n → ℝ) :=
      Prod.map (Prod.map (haarZ L) id) id
    have hg : Measurable g :=
      ((measurable_haarZ L).prodMap measurable_id).prodMap measurable_id
    have hX_comp : X = dyadicUniforms n L ∘ g := rfl
    rw [hX_comp, ← Measure.map_map (measurable_dyadicUniforms n L) hg]
    have hmap_g : μ.map g =
        ((dyadicTreeMeasure L).prod (uniformFin n.factorial)).prod
          (Measure.pi fun _ : Fin n ↦ ν) := by
      dsimp only [μ, g]
      rw [← Measure.map_prod_map _ _ ((measurable_haarZ L).prodMap measurable_id) measurable_id,
        ← Measure.map_prod_map _ _ (measurable_haarZ L) measurable_id,
        (hasLaw_haarZ L).map_eq, Measure.map_id, Measure.map_id]
    rw [hmap_g]
    exact (hasLaw_dyadicUniforms n L).map_eq
  have hY_law : μ.map Y = W := (measurePreserving_fst.comp measurePreserving_fst).map_eq
  have hZ_mp : MeasurePreserving
      (fun ω : (C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ) ↦ haarZ L ω.1.1)
      μ (dyadicTreeMeasure L) := by
    have hmpY : MeasurePreserving Y μ W := measurePreserving_fst.comp measurePreserving_fst
    exact ⟨(measurable_haarZ L).comp hY_meas, by
      rw [show (fun ω ↦ haarZ L ω.1.1) = haarZ L ∘ Y from rfl,
        ← Measure.map_map (measurable_haarZ L) hY_meas, hmpY.map_eq, (hasLaw_haarZ L).map_eq]⟩
  have htail_μ : ∀ x : ℝ, 0 ≤ x →
      μ.real {ω | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          finiteRatDev n (X ω, Y ω)} ≤
        (4 + Real.exp 3 + 6 * Real.exp (1 / 2)) * Real.exp (-(1 / 1152 : ℝ) * x) := by
    intro x hx
    let y : ℝ := x / 4
    have hy : 0 ≤ y := by dsimp only [y]; linarith
    have hthresh : (767 * (L : ℝ) + x) / Real.sqrt (n : ℝ) ≤
        (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
      linarith [log_two_bound_for_nat_log hn]
    have hgood : ∀ᵐ ω ∂μ, ω.1.1 0 = 0 ∧ ∀ i : Fin n, ω.2 i ∈ Ioo (0 : ℝ) 1 := by
      have h1 : ∀ᵐ ω ∂μ, ω.1.1 0 = 0 :=
        (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae hW.ae_eval_zero
      have h2 : ∀ᵐ ω ∂μ, ∀ i : Fin n, ω.2 i ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_all_iff]
        intro i
        have hmp_i : MeasurePreserving
            (fun ω : (C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ) ↦ ω.2 i) μ ν :=
          (measurePreserving_eval (fun _ : Fin n ↦ ν) i).comp measurePreserving_snd
        have hν_ioo : ∀ᵐ u ∂ν, u ∈ Ioo (0 : ℝ) 1 := by
          rw [ae_iff]
          have hsub_null : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 ⊆ {(0 : ℝ), 1} := by
            intro u ⟨hno, h0, h1⟩
            simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hno
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases hno with h | h
            · left; linarith
            · right; linarith
          change ν (Ioo (0 : ℝ) 1)ᶜ = 0
          dsimp only [ν]
          rw [Measure.restrict_apply measurableSet_Ioo.compl]
          exact measure_mono_null hsub_null (by
            rw [Set.insert_eq, measure_union_null_iff]
            exact ⟨Real.volume_singleton, Real.volume_singleton⟩)
        exact hmp_i.quasiMeasurePreserving.ae hν_ioo
      exact h1.and h2
    let A : Fin (2 ^ L) → Set ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) := fun m ↦
      {ω | 763 * (L : ℝ) + y <
        |∑ j : Fin L, schauderWeight L j.val m.val *
          ((dyadicSplit (dyadicTreeCount n (haarZ L ω.1.1) j.val (m.val / 2 ^ (L - j.val)))
              (pathProj L m.isLt (haarZ L ω.1.1) j) : ℝ) -
            (dyadicTreeCount n (haarZ L ω.1.1) j.val (m.val / 2 ^ (L - j.val)) : ℝ) / 2 -
            Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L m.isLt (haarZ L ω.1.1) j)|}
    let B : Fin (2 ^ L) → Set ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) := fun m ↦
      {ω | 2 * (L : ℝ) + y - 1 ≤ (dyadicTreeCount n (haarZ L ω.1.1) L m.val : ℝ)}
    let Cset : Fin (2 ^ L) → Set ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) :=
      fun m ↦ Y ⁻¹' (⋃ q : {q : ℚ // (dyadicUnitPt L m.val m.isLt.le : ℝ) ≤ (q : ℝ) ∧
            (q : ℝ) ≤ (dyadicUnitPt L m.val m.isLt.le : ℝ) + 1 / (2 ^ L : ℝ)},
        {γ : C(unitInterval, ℝ) |
          (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) <
            |γ ⟨(q.val : ℝ), ⟨(dyadicUnitPt L m.val m.isLt.le).property.1.trans q.property.1,
                q.property.2.trans (by
                  simp only [dyadicUnitPt_coe, ← add_div]
                  exact (div_le_one (by positivity)).mpr (by exact_mod_cast m.isLt))⟩⟩ -
              γ (dyadicUnitPt L m.val m.isLt.le)|})
    let D : Set ((C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ)) :=
      {ω | y ≤ |ω.1.1 1|}
    have hincl : ∀ ω, (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          finiteRatDev n (X ω, Y ω) →
        (ω.1.1 0 = 0 ∧ ∀ i : Fin n, ω.2 i ∈ Ioo (0 : ℝ) 1) →
        ω ∈ (⋃ m : Fin (2 ^ L), A m) ∪ (⋃ m : Fin (2 ^ L), B m) ∪
            (⋃ m : Fin (2 ^ L), Cset m) ∪ D := by
      intro ω hlt ⟨hγ0, hv⟩
      have hlt' : (767 * (L : ℝ) + x) / Real.sqrt (n : ℝ) < finiteRatDev n (X ω, Y ω) :=
        lt_of_le_of_lt hthresh hlt
      have hexq : ∃ q : RatUnit,
          (767 * (L : ℝ) + x) / Real.sqrt (n : ℝ) <
            |Real.sqrt (n : ℝ) *
                (((n : ℝ)⁻¹ * ∑ i : Fin n,
                    (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (X ω i)) - (q.val : ℝ)) -
              ((ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 0) - (q.val : ℝ) * (ω.1.1 1 -
                  ω.1.1 0))| := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (ciSup_le hnone) hlt'
      rcases hexq with ⟨q, hq⟩
      let mNat : ℕ := min ⌊(q.val : ℝ) * (2 ^ L : ℝ)⌋₊ (2 ^ L - 1)
      have hm_lt : mNat < 2 ^ L := by
        have h2pos : 0 < 2 ^ L := by positivity
        exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h2pos Nat.one_pos)
      let m : Fin (2 ^ L) := ⟨mNat, hm_lt⟩
      have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
      have hmq_lo : (m.val : ℝ) / (2 ^ L : ℝ) ≤ (q.val : ℝ) := by
        rw [div_le_iff₀ h2L_pos]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans
          (Nat.floor_le (mul_nonneg q.property.1 h2L_pos.le))
      have hmq_hi : (q.val : ℝ) ≤ (m.val : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) := by
        rw [← add_div, le_div_iff₀ h2L_pos]
        by_cases hfl : ⌊(q.val : ℝ) * (2 ^ L : ℝ)⌋₊ ≤ 2 ^ L - 1
        · have hm_eq : m.val = ⌊(q.val : ℝ) * (2 ^ L : ℝ)⌋₊ := min_eq_left hfl
          rw [hm_eq]; exact (Nat.lt_floor_add_one _).le
        · have hm_eq : m.val = 2 ^ L - 1 := min_eq_right (by omega)
          have h2L_ge : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 zero_lt_two
          rw [hm_eq, Nat.cast_sub h2L_ge, Nat.cast_one, sub_add_cancel]
          push_cast; nlinarith [q.property.2]
      have hq_sub_le : (q.val : ℝ) - (m.val : ℝ) / (2 ^ L : ℝ) ≤ 1 / (2 ^ L : ℝ) := by linarith
      set t_m : ℝ := (m.val : ℝ) / (2 ^ L : ℝ)
      let α : ℝ → ℝ := fun t ↦ Real.sqrt (n : ℝ) *
        (((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X ω i)) - t)
      have htri : |α (q.val : ℝ) - ((ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 0) -
            (q.val : ℝ) * (ω.1.1 1 - ω.1.1 0))| ≤
          |α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1)| +
          |α (q.val : ℝ) - α t_m| +
          |ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 (dyadicUnitPt L m.val m.isLt.le)| +
          |((q.val : ℝ) - t_m) * ω.1.1 1| := by
        rw [hγ0, sub_zero, sub_zero]
        have hsplit : α (q.val : ℝ) - (ω.1.1 ⟨(q.val : ℝ), q.property⟩ - (q.val : ℝ) * ω.1.1 1) =
            (α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1)) +
            (α (q.val : ℝ) - α t_m) -
            (ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 (dyadicUnitPt L m.val m.isLt.le)) +
            ((q.val : ℝ) - t_m) * ω.1.1 1 := by ring
        rw [hsplit]
        have h1 := abs_add_le
          ((α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1)) +
            (α (q.val : ℝ) - α t_m) -
            (ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 (dyadicUnitPt L m.val m.isLt.le)))
          (((q.val : ℝ) - t_m) * ω.1.1 1)
        have h2 := abs_sub
          ((α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1)) +
            (α (q.val : ℝ) - α t_m))
          (ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 (dyadicUnitPt L m.val m.isLt.le))
        have h3 := abs_add_le
          (α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1))
          (α (q.val : ℝ) - α t_m)
        linarith
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      rcases hnot with ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
      have hterm1 : |α t_m - (ω.1.1 (dyadicUnitPt L m.val m.isLt.le) - t_m * ω.1.1 1)| ≤
          (763 * (L : ℝ) + y) / Real.sqrt (n : ℝ) := by
        have hAm : |∑ j : Fin L, schauderWeight L j.val m.val *
            ((dyadicSplit (dyadicTreeCount n (haarZ L ω.1.1) j.val (m.val / 2 ^ (L - j.val)))
                (pathProj L m.isLt (haarZ L ω.1.1) j) : ℝ) -
              (dyadicTreeCount n (haarZ L ω.1.1) j.val (m.val / 2 ^ (L - j.val)) : ℝ) / 2 -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L m.isLt (haarZ L ω.1.1) j)| ≤
            763 * (L : ℝ) + y := not_lt.mp (hA m)
        rw [dyadic_grid_identity n L (by omega) ω.1.1 hγ0 ω.1.2 hv m.isLt, abs_div,
          abs_of_pos hsqrt_pos]
        exact div_le_div_of_nonneg_right hAm hsqrt_pos.le
      have hterm2 : |α (q.val : ℝ) - α t_m| ≤ (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) := by
        have hBm : (dyadicTreeCount n (haarZ L ω.1.1) L m.val : ℝ) < 2 * (L : ℝ) + y - 1 :=
          not_le.mp (hB m)
        let S : ℝ → ℝ := fun t ↦
          ∑ i : Fin n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X ω i)
        have hS_mono : ∀ {a b : ℝ}, a ≤ b → S a ≤ S b := fun {a b} hab ↦
          Finset.sum_le_sum fun i _ ↦ Set.indicator_le_indicator_of_subset
            (Set.Iic_subset_Iic.mpr hab) (fun _ ↦ zero_le_one) (X ω i)
        have hS_lo : S t_m ≤ S (q.val : ℝ) := hS_mono hmq_lo
        have hS_hi : S (q.val : ℝ) ≤ S (((m.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)) := by
          refine hS_mono ?_
          simpa only [Nat.cast_add, Nat.cast_one, add_div] using hmq_hi
        have hS_diff : S (((m.val + 1 : ℕ) : ℝ) / (2 ^ L : ℝ)) - S t_m =
            (dyadicTreeCount n (haarZ L ω.1.1) L m.val : ℝ) := by
          dsimp only [S, t_m, X]
          rw [dyadicUniforms_empirical_count n L (haarZ L ω.1.1) ω.1.2 hv m.isLt,
            dyadicUniforms_empirical_count n L (haarZ L ω.1.1) ω.1.2 hv m.isLt.le,
            Finset.sum_range_succ, add_sub_cancel_left]
        have hS_bd : 0 ≤ S (q.val : ℝ) - S t_m ∧
            S (q.val : ℝ) - S t_m ≤ (dyadicTreeCount n (haarZ L ω.1.1) L m.val : ℝ) :=
          ⟨sub_nonneg.mpr hS_lo, by linarith⟩
        have hdrift_bd : 0 ≤ (n : ℝ) * ((q.val : ℝ) - t_m) ∧ (n : ℝ) * ((q.val : ℝ) - t_m) ≤ 1 := by
          refine ⟨mul_nonneg hn_pos.le (sub_nonneg.mpr hmq_lo), ?_⟩
          have hn2L : (n : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast hn_le
          calc (n : ℝ) * ((q.val : ℝ) - t_m)
              ≤ (n : ℝ) * (1 / (2 ^ L : ℝ)) := mul_le_mul_of_nonneg_left hq_sub_le hn_pos.le
            _ = (n : ℝ) / (2 ^ L : ℝ) := by ring
            _ ≤ 1 := (div_le_one h2L_pos).mpr hn2L
        have hα_diff : α (q.val : ℝ) - α t_m =
            ((S (q.val : ℝ) - S t_m) - (n : ℝ) * ((q.val : ℝ) - t_m)) / Real.sqrt (n : ℝ) := by
          dsimp only [α, S]
          have hmul_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          rw [eq_div_iff hsqrt_pos.ne']
          calc (Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * S (q.val : ℝ) - (q.val : ℝ)) -
                Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * S t_m - t_m)) * Real.sqrt (n : ℝ)
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                  ((n : ℝ)⁻¹ * (S (q.val : ℝ) - S t_m) - ((q.val : ℝ) - t_m)) := by ring
            _ = (n : ℝ) * ((n : ℝ)⁻¹ * (S (q.val : ℝ) - S t_m) - ((q.val : ℝ) - t_m)) := by
                  rw [hmul_sq]
            _ = (S (q.val : ℝ) - S t_m) - (n : ℝ) * ((q.val : ℝ) - t_m) := by
                  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        rw [hα_diff, abs_div, abs_of_pos hsqrt_pos]
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        rw [abs_le]; constructor <;> linarith
      have hterm3 : |ω.1.1 ⟨(q.val : ℝ), q.property⟩ - ω.1.1 (dyadicUnitPt L m.val m.isLt.le)| ≤
          (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) := by
        have hCm := hC m
        simp only [Cset, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
          not_lt, Y] at hCm
        exact hCm ⟨q.val, ⟨by simpa only [dyadicUnitPt_coe] using hmq_lo,
          by simpa only [dyadicUnitPt_coe] using hmq_hi⟩⟩
      have hterm4 : |((q.val : ℝ) - t_m) * ω.1.1 1| ≤ y / Real.sqrt (n : ℝ) := by
        have hDm : |ω.1.1 1| < y := not_le.mp hD
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmq_lo)]
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ n)
        have hstep_le : 1 / (2 ^ L : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
          refine one_div_le_one_div_of_le hsqrt_pos ?_
          calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                le_mul_of_one_le_right hsqrt_pos.le h1_le_sqrt
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            _ ≤ (2 ^ L : ℝ) := by exact_mod_cast hn_le
        calc ((q.val : ℝ) - t_m) * |ω.1.1 1|
            ≤ (1 / (2 ^ L : ℝ)) * y :=
              mul_le_mul hq_sub_le hDm.le (abs_nonneg _) (by positivity)
          _ ≤ (1 / Real.sqrt (n : ℝ)) * y := mul_le_mul_of_nonneg_right hstep_le hy
          _ = y / Real.sqrt (n : ℝ) := by ring
      have hsum_thresh : (763 * (L : ℝ) + y) / Real.sqrt (n : ℝ) +
            (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) +
            (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) +
            y / Real.sqrt (n : ℝ) = (767 * (L : ℝ) + x) / Real.sqrt (n : ℝ) := by
        dsimp only [y]; ring
      linarith
    have hA_bd : μ.real (⋃ m : Fin (2 ^ L), A m) ≤ 4 * Real.exp (-(1 / 1152 : ℝ) * x) := by
      have hterm : ∀ m : Fin (2 ^ L), μ.real (A m) ≤ 4 * Real.exp (-2 * (L : ℝ) - y / 288) := by
        intro m
        let S_m : Set (DyadicIdx L → ℝ) :=
          {z | 763 * (L : ℝ) + y <
            |∑ j : Fin L, schauderWeight L j.val m.val *
              ((dyadicSplit (dyadicTreeCount n z j.val (m.val / 2 ^ (L - j.val)))
                  (pathProj L m.isLt z j) : ℝ) -
                (dyadicTreeCount n z j.val (m.val / 2 ^ (L - j.val)) : ℝ) / 2 -
                Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L m.isLt z j)|}
        have hSm_meas : MeasurableSet S_m := by
          refine measurableSet_lt measurable_const (continuous_abs.measurable.comp
            (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_))
          have hm_tc : Measurable (fun z : DyadicIdx L → ℝ ↦
              dyadicTreeCount n z j.val (m.val / 2 ^ (L - j.val))) :=
            measurable_dyadicTreeCount n L j.val (m.val / 2 ^ (L - j.val))
          have hm_pp : Measurable (fun z : DyadicIdx L → ℝ ↦ pathProj L m.isLt z j) := by
            have : (fun z : DyadicIdx L → ℝ ↦ pathProj L m.isLt z j) =
                fun z ↦ z ⟨j, ⟨m.val / 2 ^ (L - j.val), Nat.div_lt_of_lt_mul (by
                  rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact m.isLt)⟩⟩ := by
              ext z; exact pathProj_apply L m.isLt z j
            rw [this]; exact measurable_pi_apply _
          have hm_sp : Measurable (fun z : DyadicIdx L → ℝ ↦
              dyadicSplit (dyadicTreeCount n z j.val (m.val / 2 ^ (L - j.val)))
                (pathProj L m.isLt z j)) :=
            measurable_uncurry_dyadicSplit.comp (hm_tc.prodMk hm_pp)
          exact (((measurable_of_countable _).comp hm_sp).sub
            (((measurable_of_countable _).comp hm_tc).div_const 2)).sub
            (measurable_const.mul hm_pp)
        have hpre : A m = (fun ω ↦ haarZ L ω.1.1) ⁻¹' S_m := rfl
        rw [hpre, hZ_mp.measureReal_preimage hSm_meas.nullMeasurableSet]
        exact dyadic_grid_point_tail L n m.isLt hy
      calc μ.real (⋃ m : Fin (2 ^ L), A m)
          ≤ ∑ m : Fin (2 ^ L), μ.real (A m) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _m : Fin (2 ^ L), (4 * Real.exp (-2 * (L : ℝ) - y / 288)) :=
              Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (2 ^ L : ℝ) * (4 * Real.exp (-2 * (L : ℝ) - y / 288)) := by simp
        _ = 4 * ((2 ^ L : ℝ) * Real.exp (-2 * (L : ℝ))) * Real.exp (-(1 / 1152 : ℝ) * x) := by
              rw [show -2 * (L : ℝ) - y / 288 = -2 * (L : ℝ) + -(1 / 1152 : ℝ) * x by
                dsimp only [y]; ring, Real.exp_add]; ring
        _ ≤ 4 * 1 * Real.exp (-(1 / 1152 : ℝ) * x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_two_mul_exp_neg_two_le_one L) (by norm_num))
                (Real.exp_pos _).le
        _ = 4 * Real.exp (-(1 / 1152 : ℝ) * x) := by ring
    have hB_bd : μ.real (⋃ m : Fin (2 ^ L), B m) ≤
        Real.exp 3 * Real.exp (-(1 / 1152 : ℝ) * x) := by
      have hterm : ∀ m : Fin (2 ^ L), μ.real (B m) ≤ Real.exp (3 - 2 * (L : ℝ) - y) := by
        intro m
        let S_m : Set (DyadicIdx L → ℝ) :=
          {z | 2 * (L : ℝ) + y - 1 ≤ (dyadicTreeCount n z L m.val : ℝ)}
        have hSm_meas : MeasurableSet S_m :=
          measurableSet_le measurable_const
            ((measurable_of_countable _).comp (measurable_dyadicTreeCount n L L m.val))
        have hpre : B m = (fun ω ↦ haarZ L ω.1.1) ⁻¹' S_m := rfl
        rw [hpre, hZ_mp.measureReal_preimage hSm_meas.nullMeasurableSet]
        exact (dyadicTreeMeasure_leaf_ge_le hn_le m (2 * (L : ℝ) + y - 1)).trans_eq
          (congrArg Real.exp (by ring))
      calc μ.real (⋃ m : Fin (2 ^ L), B m)
          ≤ ∑ m : Fin (2 ^ L), μ.real (B m) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _m : Fin (2 ^ L), Real.exp (3 - 2 * (L : ℝ) - y) :=
              Finset.sum_le_sum fun m _ ↦ hterm m
        _ = Real.exp 3 * ((2 ^ L : ℝ) * Real.exp (-2 * (L : ℝ))) * Real.exp (-y) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              rw [show 3 - 2 * (L : ℝ) - y = 3 + (-2 * (L : ℝ)) + (-y) by ring,
                Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp 3 * 1 * Real.exp (-(1 / 1152 : ℝ) * x) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_two_mul_exp_neg_two_le_one L) (Real.exp_pos _).le)
                (Real.exp_le_exp.mpr (by dsimp only [y]; linarith)) (Real.exp_pos _).le
                (by positivity)
        _ = Real.exp 3 * Real.exp (-(1 / 1152 : ℝ) * x) := by ring
    have hC_bd : μ.real (⋃ m : Fin (2 ^ L), Cset m) ≤
        4 * Real.exp (1 / 2) * Real.exp (-(1 / 1152 : ℝ) * x) := by
      have hmpY : MeasurePreserving Y μ W := measurePreserving_fst.comp measurePreserving_fst
      have hterm : ∀ m : Fin (2 ^ L),
          μ.real (Cset m) ≤ 4 * Real.exp (1 / 2 - 2 * (L : ℝ) - y) := by
        intro m
        have hmeas_c : MeasurableSet
            (⋃ q : {q : ℚ // (dyadicUnitPt L m.val m.isLt.le : ℝ) ≤ (q : ℝ) ∧
                  (q : ℝ) ≤ (dyadicUnitPt L m.val m.isLt.le : ℝ) + 1 / (2 ^ L : ℝ)},
              {γ : C(unitInterval, ℝ) |
                (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ) <
                  |γ ⟨(q.val : ℝ),
                      ⟨(dyadicUnitPt L m.val m.isLt.le).property.1.trans q.property.1,
                        q.property.2.trans (by
                          simp only [dyadicUnitPt_coe, ← add_div]
                          exact (div_le_one (by positivity)).mpr (by exact_mod_cast m.isLt))⟩⟩ -
                    γ (dyadicUnitPt L m.val m.isLt.le)|}) :=
          MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
            (continuous_abs.measurable.comp
              ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)))
        rw [hmpY.measureReal_preimage hmeas_c.nullMeasurableSet]
        have hosc := wiener_rat_interval_osc_tail (dyadicUnitPt L m.val m.isLt.le)
          (h := 1 / (2 ^ L : ℝ)) (by positivity)
          (by simp only [dyadicUnitPt_coe, ← add_div]
              exact (div_le_one (by positivity)).mpr (by exact_mod_cast m.isLt))
          (a := (2 * (L : ℝ) + y) / Real.sqrt (n : ℝ)) (by positivity)
        refine hosc.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hratio : (1 : ℝ) ≤ (2 ^ L : ℝ) / (n : ℝ) :=
          (one_le_div hn_pos).mpr (by exact_mod_cast hn_le)
        have hexp_eq : -((2 * (L : ℝ) + y) / Real.sqrt (n : ℝ)) ^ 2 / (2 * (1 / (2 ^ L : ℝ))) =
            -((2 ^ L : ℝ) / (n : ℝ)) * ((2 * (L : ℝ) + y) ^ 2 / 2) := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp
        rw [hexp_eq]
        have hu_sq : 2 * (L : ℝ) + y - 1 / 2 ≤ (2 * (L : ℝ) + y) ^ 2 / 2 := by
          nlinarith [sq_nonneg (2 * (L : ℝ) + y - 1)]
        have hle1 : (2 * (L : ℝ) + y) ^ 2 / 2 ≤
            ((2 ^ L : ℝ) / (n : ℝ)) * ((2 * (L : ℝ) + y) ^ 2 / 2) :=
          le_mul_of_one_le_left (by positivity) hratio
        linarith
      calc μ.real (⋃ m : Fin (2 ^ L), Cset m)
          ≤ ∑ m : Fin (2 ^ L), μ.real (Cset m) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _m : Fin (2 ^ L), (4 * Real.exp (1 / 2 - 2 * (L : ℝ) - y)) :=
              Finset.sum_le_sum fun m _ ↦ hterm m
        _ = 4 * Real.exp (1 / 2) * ((2 ^ L : ℝ) * Real.exp (-2 * (L : ℝ))) * Real.exp (-y) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              rw [show 1 / 2 - 2 * (L : ℝ) - y = 1 / 2 + (-2 * (L : ℝ)) + (-y) by ring,
                Real.exp_add, Real.exp_add]; ring
        _ ≤ 4 * Real.exp (1 / 2) * 1 * Real.exp (-(1 / 1152 : ℝ) * x) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_two_mul_exp_neg_two_le_one L) (by positivity))
                (Real.exp_le_exp.mpr (by dsimp only [y]; linarith)) (Real.exp_pos _).le
                (by positivity)
        _ = 4 * Real.exp (1 / 2) * Real.exp (-(1 / 1152 : ℝ) * x) := by ring
    have hD_bd : μ.real D ≤ 2 * Real.exp (1 / 2) * Real.exp (-(1 / 1152 : ℝ) * x) := by
      have hmpY : MeasurePreserving Y μ W := measurePreserving_fst.comp measurePreserving_fst
      have hvar1 : (1 : ℝ≥0) * ⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ = 1 :=
        NNReal.eq (by change (1 : ℝ) * (1 : ℝ) = 1; ring)
      have hlaw1 : HasLaw (fun ω : (C(unitInterval, ℝ) × Fin (n.factorial)) × (Fin n → ℝ) ↦
          ω.1.1 1) (gaussianReal 0 1) μ := by
        have h := (hW.hasLaw_eval 1).comp hmpY.hasLaw
        rwa [hvar1] at h
      rw [hlaw1.measureReal_eq (p := fun t : ℝ ↦ y ≤ |t|)
        (measurableSet_le measurable_const continuous_abs.measurable)]
      refine (gaussianReal_abs_ge_le_std hy).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have h1 : -y ^ 2 / 2 ≤ 1 / 2 - y := by nlinarith [sq_nonneg (y - 1)]
      dsimp only [y] at h1 ⊢; linarith
    have hsub_ae : μ.real {ω | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          finiteRatDev n (X ω, Y ω)} ≤
        μ.real ((⋃ m : Fin (2 ^ L), A m) ∪ (⋃ m : Fin (2 ^ L), B m) ∪
          (⋃ m : Fin (2 ^ L), Cset m) ∪ D) := by
      let S_bad := (⋃ m : Fin (2 ^ L), A m) ∪ (⋃ m : Fin (2 ^ L), B m) ∪
          (⋃ m : Fin (2 ^ L), Cset m) ∪ D
      have hsub : {ω | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
            finiteRatDev n (X ω, Y ω)} ⊆
          S_bad ∪ {ω | ¬ (ω.1.1 0 = 0 ∧ ∀ i : Fin n, ω.2 i ∈ Ioo (0 : ℝ) 1)} := fun ω hω ↦
        (em _).imp (hincl ω hω) id
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_eq
        (by simp only [measureReal_def, ae_iff.mp hgood, ENNReal.toReal_zero, add_zero]; rfl)
    calc μ.real {ω | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
            finiteRatDev n (X ω, Y ω)}
        ≤ μ.real (⋃ m : Fin (2 ^ L), A m) + μ.real (⋃ m : Fin (2 ^ L), B m) +
            μ.real (⋃ m : Fin (2 ^ L), Cset m) + μ.real D := by
          have hu1 := measureReal_union_le (μ := μ)
            ((⋃ m : Fin (2 ^ L), A m) ∪ (⋃ m : Fin (2 ^ L), B m) ∪ (⋃ m : Fin (2 ^ L), Cset m)) D
          have hu2 := measureReal_union_le (μ := μ)
            ((⋃ m : Fin (2 ^ L), A m) ∪ (⋃ m : Fin (2 ^ L), B m)) (⋃ m : Fin (2 ^ L), Cset m)
          have hu3 := measureReal_union_le (μ := μ)
            (⋃ m : Fin (2 ^ L), A m) (⋃ m : Fin (2 ^ L), B m)
          linarith
      _ ≤ (4 + Real.exp 3 + 6 * Real.exp (1 / 2)) * Real.exp (-(1 / 1152 : ℝ) * x) := by linarith
  obtain ⟨f, hf_meas, hcode⟩ :=
    TauCeti.Probability.exists_measurable_map_map_prod_volume_eq_map_prodMk (μ := μ)
      X Y hX_meas.aemeasurable hY_meas.aemeasurable
  rw [hX_law] at hcode
  refine ⟨f, hf_meas, ?_, ?_⟩
  · have hpair_meas : Measurable (fun p : (Fin n → ℝ) × unitInterval ↦ (p.1, f p.1 p.2)) :=
      measurable_fst.prodMk hf_meas
    have hproj : (fun p : (Fin n → ℝ) × unitInterval ↦ f p.1 p.2) =
        Prod.snd ∘ (fun p : (Fin n → ℝ) × unitInterval ↦ (p.1, f p.1 p.2)) := rfl
    rw [hproj, ← Measure.map_map measurable_snd hpair_meas, hcode,
      Measure.map_map measurable_snd (hX_meas.prodMk hY_meas)]
    exact hY_law
  · intro x hx
    let S_x : Set ((Fin n → ℝ) × C(unitInterval, ℝ)) :=
      {q | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) < finiteRatDev n q}
    have hSx_meas : MeasurableSet S_x :=
      measurableSet_lt measurable_const (measurable_finiteRatDev n)
    have hpair_meas : Measurable (fun p : (Fin n → ℝ) × unitInterval ↦ (p.1, f p.1 p.2)) :=
      measurable_fst.prodMk hf_meas
    have h1 : ((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)).real
          {p | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              finiteRatDev n (p.1, f p.1 p.2)} =
        (((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)).map
          (fun p ↦ (p.1, f p.1 p.2))).real S_x := by
      simp only [measureReal_def, Measure.map_apply hpair_meas hSx_meas]; rfl
    rw [h1, hcode, measureReal_def, Measure.map_apply (hX_meas.prodMk hY_meas) hSx_meas,
      ← measureReal_def]
    exact htail_μ x hx

end FixedNCoupling

/-! ### Section 2: Global probability space and universal KMT empirical-bridge coupling -/

section GlobalCoupling

/-- Prepends a head element `x` to a sequence `tail : ℕ → α`. -/
def natCons {α : Type*} (x : α) (tail : ℕ → α) : ℕ → α
  | 0 => x
  | k + 1 => tail k

/-- Head evaluation of `natCons`. -/
@[simp]
lemma natCons_zero {α : Type*} (x : α) (tail : ℕ → α) : natCons x tail 0 = x := by rfl

/-- Tail evaluation of `natCons`. -/
@[simp]
lemma natCons_succ {α : Type*} (x : α) (tail : ℕ → α) (k : ℕ) :
    natCons x tail (k + 1) = tail k := by rfl

private lemma measurable_natCons {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × (ℕ → α) ↦ natCons p.1 p.2) :=
  Measurable.of_eval fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma measurePreserving_natCons {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : α × (ℕ → α) ↦ natCons p.1 p.2)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  refine ⟨measurable_natCons, Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply measurable_natCons (MeasurableSet.pi s.countable_toSet ht)]
  let s' : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)
  have hpre : (fun p : α × (ℕ → α) ↦ natCons p.1 p.2) ⁻¹' (s : Set ℕ).pi t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ (s' : Set ℕ).pi (fun k ↦ t (k + 1)) := by
    ext ⟨x, tail⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk ↦ h (k + 1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, htail⟩ k hk
      cases k with
      | zero => simpa [hk] using h0
      | succ k => exact htail k hk
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun k hk ↦ ht (Nat.succ k) (Finset.mem_preimage.mp hk)]
  have hprod_s' : ∏ k ∈ s', μ (t (k + 1)) = ∏ m ∈ s.erase 0, μ (t m) := by
    refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, by simpa [s'] using hk⟩
    · intro k₁ _ k₂ _ h; exact Nat.succ_injective h
    · intro m hm
      rcases Finset.mem_erase.mp hm with ⟨hm0, hms⟩
      cases m with
      | zero => exact absurd rfl hm0
      | succ k => exact ⟨k, Finset.mem_preimage.mpr hms, rfl⟩
    · intro _ _; rfl
  rw [hprod_s']
  by_cases h0 : 0 ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Finset.mul_prod_erase s (fun m ↦ μ (t m)) h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, measure_univ, one_mul,
      Finset.erase_eq_of_notMem h0]

private lemma measurePreserving_takeFin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (x : ℕ → α) (i : Fin n) ↦ x i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hmeas : Measurable (fun (x : ℕ → α) (i : Fin n) ↦ x i.val) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set α := fun k ↦ if h : k < n then s ⟨k, h⟩ else Set.univ
  have hpre : (fun (x : ℕ → α) (i : Fin n) ↦ x i.val) ⁻¹' Set.univ.pi s =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h k hk; rw [dite_eq_left hk]; exact h ⟨k, hk⟩
    · intro h i; simpa [i.isLt] using h i.val i.isLt
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ by dsimp only [t]; split_ifs; exacts [hs _, .univ]]
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [t, i.isLt]

private lemma brownianBridge_gluedWienerProcess_natCons_eq (γ : C(unitInterval, ℝ))
    (tail : ℕ → C(unitInterval, ℝ)) (q : RatUnit) :
    brownianBridge 1 (fun t ω ↦ gluedWienerProcess t ω) ⟨(q.val : ℝ), q.property.1⟩
        (natCons γ tail) =
      (γ ⟨(q.val : ℝ), q.property⟩ - γ 0) - (q.val : ℝ) * (γ 1 - γ 0) := by
  set t : ℝ≥0 := ⟨(q.val : ℝ), q.property.1⟩
  have ht_le : t ≤ (1 : ℝ≥0) := q.property.2
  rw [brownianBridge_of_le zero_lt_one ht_le, NNReal.coe_one, div_one]
  have h1_eq : (1 : ℝ≥0) = ⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ := rfl
  have ht_eq : t = ⟨((⟨(q.val : ℝ), q.property⟩ : unitInterval) : ℝ), q.property.1⟩ := rfl
  rw [show (t : ℝ) = (q.val : ℝ) from rfl, ht_eq, gluedWienerProcess_unit_eq,
    h1_eq, gluedWienerProcess_unit_eq, natCons_zero]

/-- **Universal KMT empirical-bridge coupling over rationals in `[0, 1]`**: constructs a single
probability space `(Ω, P)` carrying an i.i.d. uniform `[0, 1]` sequence `U` and a sequence of
standard real Brownian motions `W n` satisfying the universal `O(log n / √n)` exponential tail
bound for the rational supremum over `q ∈ [0, 1] ∩ ℚ`. -/
theorem tusnady_empirical_bridge_coupling :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun U P ∧
        (∀ k, HasLaw (U k) (volume.restrict (Icc (0 : ℝ) 1)) P) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
                |Real.sqrt (n : ℝ) *
                    (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
                        (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U k ω)) - (q.val : ℝ)) -
                  brownianBridge 1 (W n) ⟨(q.val : ℝ), q.property.1⟩ ω|} ≤
            K * Real.exp (-lam * x) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let P₂ : Measure (ℕ → unitInterval) :=
    Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
  let Ω : Type := ((ℕ → ℝ) × (ℕ → unitInterval)) × (ℕ → C(unitInterval, ℝ))
  let P : Measure Ω := (P₁.prod P₂).prod stdWienerInfinitePi
  let U : ℕ → Ω → ℝ := fun k ω ↦ ω.1.1 k
  let f : ∀ n : ℕ, 2 ≤ n → (Fin n → ℝ) → unitInterval → C(unitInterval, ℝ) :=
    fun n hn ↦ (exists_finite_kmt_coupling n hn).choose
  have hf_spec : ∀ (n : ℕ) (hn : 2 ≤ n),
      Measurable (Function.uncurry (f n hn)) ∧
      ((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)).map
          (fun p ↦ f n hn p.1 p.2) = (stdWienerMeasure : Measure C(unitInterval, ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x →
        ((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)).real
          {p | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              finiteRatDev n (p.1, f n hn p.1 p.2)} ≤
          (4 + Real.exp 3 + 6 * Real.exp (1 / 2)) * Real.exp (-(1 / 1152 : ℝ) * x) :=
    fun n hn ↦ (exists_finite_kmt_coupling n hn).choose_spec
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    if h : 2 ≤ n then
      gluedWienerProcess t (natCons (f n h (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n)) ω.2)
    else
      gluedWienerProcess t ω.2
  have hmp1 : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P P₁ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hU_indep : iIndepFun U P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hbase := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν))) S (sets := sets) hsets
    have hpre : ∀ i ∈ S,
        U i ⁻¹' sets i = (fun ω : Ω ↦ ω.1.1) ⁻¹' ((fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) :=
      fun _ _ ↦ rfl
    have hmeas : ∀ i ∈ S, MeasurableSet ((fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) :=
      fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [Set.iInter₂_congr hpre, ← Set.preimage_iInter₂,
      hmp1.measure_preimage (Finset.measurableSet_biInter S hmeas).nullMeasurableSet,
      show P₁ (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) =
        ∏ i ∈ S, P₁ ((fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) from hbase]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i hi, hmp1.measure_preimage (hmeas i hi).nullMeasurableSet]
  have hU_law : ∀ k, HasLaw (U k) ν P := fun k ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).comp hmp1).hasLaw
  have hW_bm : ∀ n, IsBrownianReal (W n) P := fun n ↦ by
    by_cases h : 2 ≤ n
    · let g : (ℕ → ℝ) × (ℕ → unitInterval) → C(unitInterval, ℝ) :=
        fun p ↦ f n h (fun i : Fin n ↦ p.1 i.val) (p.2 n)
      have hpair_mp : MeasurePreserving
          (fun p : (ℕ → ℝ) × (ℕ → unitInterval) ↦ ((fun i : Fin n ↦ p.1 i.val), p.2 n))
          (P₁.prod P₂) ((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)) :=
        (measurePreserving_takeFin ν n).prod
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) n)
      have hg_mp : MeasurePreserving g (P₁.prod P₂)
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
        refine ⟨(hf_spec n h).1.comp hpair_mp.measurable, ?_⟩
        rw [show g = Function.uncurry (f n h) ∘
              (fun p : (ℕ → ℝ) × (ℕ → unitInterval) ↦
                ((fun i : Fin n ↦ p.1 i.val), p.2 n)) from rfl,
          ← Measure.map_map (hf_spec n h).1 hpair_mp.measurable, hpair_mp.map_eq]
        exact (hf_spec n h).2.1
      let φ : Ω → (ℕ → C(unitInterval, ℝ)) := fun ω ↦ natCons (g ω.1) ω.2
      have hφ_mp : MeasurePreserving φ P stdWienerInfinitePi := by
        have h1 : MeasurePreserving (Prod.map g id) P
            ((stdWienerMeasure : Measure C(unitInterval, ℝ)).prod stdWienerInfinitePi) :=
          hg_mp.prod (MeasurePreserving.id _)
        have h2 : MeasurePreserving (fun p : C(unitInterval, ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
            natCons p.1 p.2)
            ((stdWienerMeasure : Measure C(unitInterval, ℝ)).prod stdWienerInfinitePi)
            stdWienerInfinitePi := by
          rw [stdWienerInfinitePi_def]
          exact measurePreserving_natCons (stdWienerMeasure : Measure C(unitInterval, ℝ))
        exact h2.comp h1
      have hW_eq : W n = fun t ω ↦ gluedWienerProcess t (φ ω) := by
        ext t ω; simp [W, h, φ, g]
      rw [hW_eq]
      exact ⟨⟨fun J ↦ (isBrownianReal_gluedWienerProcess.hasLaw J).fun_comp hφ_mp.hasLaw⟩,
        Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (φ ω)⟩
    · have hW_eq : W n = fun t ω ↦ gluedWienerProcess t ω.2 := by
        ext t ω; simp [W, h]
      rw [hW_eq]
      exact ⟨⟨fun J ↦ (isBrownianReal_gluedWienerProcess.hasLaw J).fun_comp
          measurePreserving_snd.hasLaw⟩,
        Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess ω.2⟩
  refine ⟨2301, by norm_num, 4 + Real.exp 3 + 6 * Real.exp (1 / 2), by positivity,
    1 / 1152, by norm_num, Ω, inferInstance, P, inferInstance, U, W, hU_indep, hU_law, hW_bm,
    fun n hn x hx ↦ ?_⟩
  by_cases h2 : 2 ≤ n
  · have hmp_in : MeasurePreserving
        (fun ω : Ω ↦ ((fun i : Fin n ↦ ω.1.1 i.val), ω.1.2 n)) P
        ((Measure.pi fun _ : Fin n ↦ ν).prod (volume : Measure unitInterval)) :=
      ((measurePreserving_takeFin ν n).prod
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) n)).comp
        measurePreserving_fst
    have hpt_eq : ∀ ω : Ω,
        (⨆ q : RatUnit,
          |Real.sqrt (n : ℝ) *
              (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
                  (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U k ω)) - (q.val : ℝ)) -
            brownianBridge 1 (W n) ⟨(q.val : ℝ), q.property.1⟩ ω|) =
        finiteRatDev n
          ((fun i : Fin n ↦ ω.1.1 i.val), f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n)) := by
      intro ω
      refine iSup_congr fun q ↦ ?_
      have hsum : ∑ k ∈ Finset.range n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U k ω) =
          ∑ i : Fin n, (Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω.1.1 i.val) := by
        dsimp only [U]; rw [← Fin.sum_univ_eq_sum_range]
      have hbr : brownianBridge 1 (W n) ⟨(q.val : ℝ), q.property.1⟩ ω =
          (f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n) ⟨(q.val : ℝ), q.property⟩ -
            f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n) 0) -
          (q.val : ℝ) * (f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n) 1 -
            f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n) 0) := by
        have hWeq : W n = fun t ω' ↦
            gluedWienerProcess t
              (natCons (f n h2 (fun i : Fin n ↦ ω'.1.1 i.val) (ω'.1.2 n)) ω'.2) := by
          ext t ω'; simp [W, h2]
        rw [hWeq]
        exact brownianBridge_gluedWienerProcess_natCons_eq _ ω.2 q
      rw [hsum, hbr]
    simp_rw [hpt_eq]
    let S_x : Set ((Fin n → ℝ) × unitInterval) :=
      {p | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
        finiteRatDev n (p.1, f n h2 p.1 p.2)}
    have hSx_meas : MeasurableSet S_x :=
      measurableSet_lt measurable_const
        ((measurable_finiteRatDev n).comp (measurable_fst.prodMk (hf_spec n h2).1))
    have hpre : {ω : Ω | (2301 * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          finiteRatDev n ((fun i : Fin n ↦ ω.1.1 i.val),
            f n h2 (fun i : Fin n ↦ ω.1.1 i.val) (ω.1.2 n))} =
        (fun ω : Ω ↦ ((fun i : Fin n ↦ ω.1.1 i.val), ω.1.2 n)) ⁻¹' S_x := rfl
    rw [hpre, hmp_in.measureReal_preimage hSx_meas.nullMeasurableSet]
    exact (hf_spec n h2).2.2 x hx
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Real.sqrt_one, div_one, inv_one,
      one_mul, Finset.range_one, Finset.sum_singleton]
    have hW1_eq : W 1 = fun t ω ↦ gluedWienerProcess t ω.2 := by
      ext t ω; simp [W]
    have hW1_pre : IsPreBrownianReal (W 1) P := (hW_bm 1).toIsPreBrownianReal
    have hW1_cont : ∀ ω, Continuous (W 1 · ω) := fun ω ↦ by
      rw [hW1_eq]; exact continuous_gluedWienerProcess ω.2
    have hW1_zero : ∀ ω, W 1 0 ω = 0 := fun ω ↦ by
      rw [hW1_eq]; exact gluedWienerProcess_zero ω.2
    have hW1_sm : ∀ t, StronglyMeasurable (W 1 t) := fun t ↦ by
      rw [hW1_eq]; exact ((measurable_gluedWienerProcess t).comp measurable_snd).stronglyMeasurable
    have hpt1 : ∀ ω : Ω,
        (⨆ q : RatUnit,
          |((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)) -
            brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω|) ≤
        1 + 2 * max (processRunningMax (W 1) 1 ω) (processRunningMax (-W 1) 1 ω) := by
      intro ω
      refine ciSup_le fun q ↦ ?_
      have hα : |(Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)| ≤ 1 := by
        by_cases hu : U 0 ω ∈ Iic (q.val : ℝ)
        · simp only [Set.indicator_of_mem hu]; rw [abs_le]; constructor <;> linarith
            [q.property.1, q.property.2]
        · simp only [Set.indicator_of_notMem hu, zero_sub, abs_neg, abs_of_nonneg q.property.1]
          exact q.property.2
      have hM_abs : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
          |W 1 t ω| ≤ max (processRunningMax (W 1) 1 ω) (processRunningMax (-W 1) 1 ω) := by
        intro t ht
        have h1 : W 1 t ω ≤ processRunningMax (W 1) 1 ω :=
          le_csSup (isCompact_Icc.image (hW1_cont ω)).bddAbove ⟨t, ht, rfl⟩
        have h2 : -W 1 t ω ≤ processRunningMax (-W 1) 1 ω :=
          le_csSup (isCompact_Icc.image (hW1_cont ω).neg).bddAbove ⟨t, ht, rfl⟩
        have hm2 := le_max_right (processRunningMax (W 1) 1 ω) (processRunningMax (-W 1) 1 ω)
        exact abs_le.mpr ⟨by linarith, h1.trans (le_max_left _ _)⟩
      have hB : |brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω| ≤
          2 * max (processRunningMax (W 1) 1 ω) (processRunningMax (-W 1) 1 ω) := by
        set t : ℝ≥0 := ⟨(q.val : ℝ), q.property.1⟩
        have ht_le : t ≤ (1 : ℝ≥0) := q.property.2
        rw [brownianBridge_of_le zero_lt_one ht_le, NNReal.coe_one, div_one]
        have hmul : |(t : ℝ) * W 1 1 ω| ≤ |W 1 1 ω| := by
          rw [abs_mul, abs_of_nonneg t.coe_nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _) ht_le
        have h1 := hM_abs t ⟨bot_le, ht_le⟩
        have h2 := hM_abs 1 ⟨bot_le, le_rfl⟩
        linarith [abs_sub (W 1 t ω) ((t : ℝ) * W 1 1 ω)]
      linarith [abs_sub ((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ))
        (brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω)]
    have hK_ge : 4 * Real.exp 1 ≤ 4 + Real.exp 3 + 6 * Real.exp (1 / 2) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4e : 4 * Real.exp 1 ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      linarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1step : P.real {ω | x < ⨆ q : RatUnit,
          |((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)) -
            brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω|} ≤
        (4 * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * x) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hle1 : P.real {ω | x < ⨆ q : RatUnit,
              |((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)) -
                brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [mul_assoc, ← Real.exp_add]
        linarith [Real.one_le_exp (show 0 ≤ 1 + -(1 / 2 : ℝ) * x by linarith)]
      · let a : ℝ := (x - 1) / 2
        have ha : 0 ≤ a := by dsimp only [a]; linarith
        have hsub : {ω | x < ⨆ q : RatUnit,
              |((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)) -
                brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω|} ⊆
            {ω | a ≤ processRunningMax (W 1) 1 ω} ∪
            {ω | a ≤ processRunningMax (-W 1) 1 ω} := fun ω hω ↦
          (lt_max_iff.mp (show a < max (processRunningMax (W 1) 1 ω)
              (processRunningMax (-W 1) 1 ω) by
            change x < _ at hω; dsimp only [a]; linarith [hpt1 ω])).imp le_of_lt le_of_lt
        have hmeas_abs : MeasurableSet {y : ℝ | a ≤ |y|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        have href1 : P.real {ω | a ≤ processRunningMax (W 1) 1 ω} =
            (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by
          rw [measureReal_def,
            (hW1_pre.isFilteredPreBrownianReal_natural hW1_sm).measure_le_processRunningMax_eq_abs
              hW1_cont hW1_zero (zero_lt_one : (0 : ℝ≥0) < 1) ha,
            ← measureReal_def,
            (hW1_pre.hasLaw_eval 1).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|) hmeas_abs]
        have href2 : P.real {ω | a ≤ processRunningMax (-W 1) 1 ω} =
            (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by
          have hfilt := hW1_pre.neg.isFilteredPreBrownianReal_natural (fun t ↦ (hW1_sm t).neg)
          rw [measureReal_def,
            hfilt.measure_le_processRunningMax_eq_abs
              (fun ω ↦ (hW1_cont ω).neg) (fun ω ↦ by simp [hW1_zero ω])
              (zero_lt_one : (0 : ℝ≥0) < 1) ha,
            ← measureReal_def,
            (hW1_pre.neg.hasLaw_eval 1).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|) hmeas_abs]
        calc P.real {ω | x < ⨆ q : RatUnit,
                |((Iic (q.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) - (q.val : ℝ)) -
                  brownianBridge 1 (W 1) ⟨(q.val : ℝ), q.property.1⟩ ω|}
            ≤ P.real {ω | a ≤ processRunningMax (W 1) 1 ω} +
              P.real {ω | a ≤ processRunningMax (-W 1) 1 ω} :=
                (measureReal_mono hsub).trans (measureReal_union_le _ _)
          _ = 2 * (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by rw [href1, href2]; ring
          _ ≤ 4 * Real.exp (-a ^ 2 / 2) := by linarith [gaussianReal_abs_ge_le_std ha]
          _ ≤ (4 * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * x) := by
                rw [mul_assoc, ← Real.exp_add]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                dsimp only [a]; nlinarith [sq_nonneg (x - 3)]
    exact h1step.trans (mul_le_mul hK_ge (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity))

end GlobalCoupling

end ProbabilityTheory
