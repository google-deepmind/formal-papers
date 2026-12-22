/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Distributional Damped Second-Order ODEs with Measure Forcing and Derivative Jumps

One-dimensional distributional theory for `-u'' - c u' = g - ν` on `ℝ`, where `c : ℝ`, `g` is
locally integrable, and `ν` is a locally finite Borel measure.

## Main declarations

* **Stieltjes cumulative function**: `ODE.measureStieltjesFun`, `ODE.measureStieltjesFun_def`,
  `ODE.measureStieltjesFun_of_nonneg`, `ODE.measureStieltjesFun_of_lt`,
  `ODE.measureStieltjesFun_zero`, `ODE.measureStieltjesFun_zero_measure`,
  `ODE.measureStieltjesFun_sub`, `ODE.monotone_measureStieltjesFun`,
  `ODE.locallyIntegrable_measureStieltjesFun`, `ODE.measureStieltjesFun_volume_withDensity`,
  `ODE.continuousWithinAt_measureStieltjesFun_Ici`, `ODE.tendsto_measureStieltjesFun_nhdsLT`,
  `ODE.continuousAt_measureStieltjesFun_iff`, `ODE.continuous_measureStieltjesFun`,
  `ODE.measureStieltjesFun_eq_on_Ioo`,
  `ODE.integral_eq_neg_integral_measureStieltjesFun_mul_deriv`,
  `ODE.isLocallyFiniteMeasure_volume_withDensity_ofReal`,
  `ODE.integral_volume_withDensity_ofReal_eq`.
* **Distributional ODE predicate**: `ODE.IsDistributionalDampedSecondOrderSol`,
  `ODE.isDistributionalDampedSecondOrderSol_def`, `ODE.isDistributionalDampedSecondOrderSol_iff`,
  `ODE.isDistributionalDampedSecondOrderSol_volume_withDensity_iff`, and projections/transfers
  `locallyIntegrable_sol`, `locallyIntegrable_drift`, `isLocallyFiniteMeasure`, `integral_eq`,
  `congr_measure`, `congr_rhs`, `congr_ae`, `translate`.
* **First-integral representation, jumps, atomlessness, regularity**:
  `exists_unique_stieltjes_integral_rep`, `exists_stieltjes_integral_rep`,
  `exists_unique_one_sided_deriv`, `exists_hasDerivWithinAt_right_left`, `deriv_jump_eq`,
  `nullSingletonClass_of_jump_nonpos`, `nullSingletonClass_of_weighted_jump_nonpos`,
  `exists_unique_hasDerivAt_of_nullSingletonClass`, `contDiff_one_of_nullSingletonClass`,
  `contDiff_one_of_volume_withDensity`, `deriv_sub_eq_integral_of_volume_withDensity`,
  `contDiffOn_two_of_measure_Ioo_eq_zero`, `classical_ode_on_Ioo_of_measure_eq_zero`.
* **Converses & witnesses**: `ODE.isDistributionalDampedSecondOrderSol_of_deriv_integral`,
  `ODE.isDistributionalDampedSecondOrderSol_of_hasDeriv_right`,
  `ODE.isDistributionalDampedSecondOrderSol_of_contDiff_two`,
  `ODE.isDistributionalDampedSecondOrderSol_abs`, `ODE.isDistributionalDampedSecondOrderSol_sin`,
  `ODE.isDistributionalDampedSecondOrderSol_exp`,
  `ODE.not_isDistributionalDampedSecondOrderSol_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace ODE

section Helpers

private lemma ii_of_loc {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma int_mul_cs {f φ : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ) :
    Integrable (fun s ↦ f s * φ s) volume := by
  simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hφc hφcs

private lemma measure_Ioc_ne_top (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (a b : ℝ) :
    ν (Ioc a b) ≠ ⊤ :=
  ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

private lemma exists_radius_tsupport_subset {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hφ.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 1 + 1, by positivity, fun x hx ↦ ?_⟩
  have hx' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  exact ⟨by linarith [(abs_le.mp hx').1, le_max_left r 1],
    by linarith [(abs_le.mp hx').2, le_max_left r 1]⟩

private lemma eq_zero_of_notMem_Ioo {f : ℝ → ℝ} {R x : ℝ}
    (hs : tsupport f ⊆ Ioo (-R) R) (hx : x ∉ Ioo (-R) R) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)

private lemma integral_deriv_eq_zero_of_compact {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_cs : HasCompactSupport φ) : ∫ x, deriv φ x ∂volume = 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_subset hφ_cs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R) fun x hx ↦
      eq_zero_of_notMem_Ioo ((tsupport_deriv_subset (f := φ)).trans hsupp)
        (fun h ↦ hx (Ioo_subset_Ioc_self h)),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable (-R) R),
    eq_zero_of_notMem_Ioo hsupp (by simp), eq_zero_of_notMem_Ioo hsupp (by simp), sub_self]

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d x : ℝ}
    (hL : HasDerivWithinAt f d (Iic x) x) (hR : HasDerivWithinAt f d (Ici x) x) :
    HasDerivAt f d x := by
  simpa [Iic_union_Ici] using hL.union hR

private lemma one_div_succ_anti : Antitone fun n : ℕ ↦ (1 : ℝ) / (n + 1) :=
  fun _ _ h ↦ one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private lemma tendsto_toReal_iInter_empty {ν : Measure ℝ} {A : ℕ → Set ℝ}
    (hmeas : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) (hfin : ν (A 0) ≠ ⊤)
    (hempty : ⋂ n, A n = ∅) :
    Tendsto (fun n ↦ (ν (A n)).toReal) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n ↦ ν (A n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hempty] using
      tendsto_measure_iInter_atTop (μ := ν) (fun n ↦ (hmeas n).nullMeasurableSet) hanti ⟨0, hfin⟩
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq

end Helpers

/-! ### 1. Signed Stieltjes Cumulative Function -/

section StieltjesCumulative

/-- Signed Stieltjes cumulative function of a Borel measure `ν` on `ℝ`, normalized at `0`:
`F(s) = (ν (Ioc 0 s)).toReal` for `s ≥ 0` and `F(s) = -(ν (Ioc s 0)).toReal` for `s < 0`. -/
def measureStieltjesFun (ν : Measure ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then (ν (Ioc 0 s)).toReal else -(ν (Ioc s 0)).toReal

/-- Definitional unfolding of `ODE.measureStieltjesFun`. -/
theorem measureStieltjesFun_def (ν : Measure ℝ) (s : ℝ) :
    measureStieltjesFun ν s =
      if 0 ≤ s then (ν (Ioc 0 s)).toReal else -(ν (Ioc s 0)).toReal := rfl

theorem measureStieltjesFun_of_nonneg (ν : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    measureStieltjesFun ν s = (ν (Ioc 0 s)).toReal := by simp [measureStieltjesFun_def, hs]

theorem measureStieltjesFun_of_lt (ν : Measure ℝ) {s : ℝ} (hs : s < 0) :
    measureStieltjesFun ν s = -(ν (Ioc s 0)).toReal := by
  simp [measureStieltjesFun_def, not_le.mpr hs]

@[simp, grind =]
theorem measureStieltjesFun_zero (ν : Measure ℝ) : measureStieltjesFun ν 0 = 0 := by
  simp [measureStieltjesFun_def]

@[simp]
theorem measureStieltjesFun_zero_measure (s : ℝ) : measureStieltjesFun (0 : Measure ℝ) s = 0 := by
  simp [measureStieltjesFun_def]

private lemma toReal_measure_Ioc_add (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (ν (Ioc a b)).toReal + (ν (Ioc b c)).toReal = (ν (Ioc a c)).toReal := by
  rw [← ENNReal.toReal_add (measure_Ioc_ne_top ν a b) (measure_Ioc_ne_top ν b c),
    ← measure_union (s₁ := Ioc a b) (s₂ := Ioc b c)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1.2) h2.1) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-- For a locally finite Borel measure `ν` and `a ≤ b`, the increment of `measureStieltjesFun ν`
over `(a, b]` equals `(ν (Ioc a b)).toReal`. -/
theorem measureStieltjesFun_sub (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) :
    measureStieltjesFun ν b - measureStieltjesFun ν a = (ν (Ioc a b)).toReal := by
  by_cases ha : 0 ≤ a
  · rw [measureStieltjesFun_of_nonneg ν (ha.trans hab), measureStieltjesFun_of_nonneg ν ha]
    linarith [toReal_measure_Ioc_add ν ha hab]
  · push Not at ha
    by_cases hb : 0 ≤ b
    · rw [measureStieltjesFun_of_nonneg ν hb, measureStieltjesFun_of_lt ν ha]
      linarith [toReal_measure_Ioc_add ν ha.le hb]
    · push Not at hb
      rw [measureStieltjesFun_of_lt ν hb, measureStieltjesFun_of_lt ν ha]
      linarith [toReal_measure_Ioc_add ν hab hb.le]

/-- `measureStieltjesFun ν` is monotone for every locally finite Borel measure `ν`. -/
theorem monotone_measureStieltjesFun (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    Monotone (measureStieltjesFun ν) := fun _ _ hab ↦ by
  rw [← sub_nonneg, measureStieltjesFun_sub ν hab]; exact ENNReal.toReal_nonneg

/-- `measureStieltjesFun ν` is locally integrable with respect to Lebesgue measure. -/
theorem locallyIntegrable_measureStieltjesFun (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    LocallyIntegrable (measureStieltjesFun ν) volume := fun x ↦ by
  have hm := monotone_measureStieltjesFun ν
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top hm.measurable.aestronglyMeasurable
      (max |measureStieltjesFun ν (x - 1)| |measureStieltjesFun ν (x + 1)|) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hm ht.1, neg_abs_le (measureStieltjesFun ν (x - 1)),
    le_max_left |measureStieltjesFun ν (x - 1)| |measureStieltjesFun ν (x + 1)|],
    by linarith [hm ht.2, le_abs_self (measureStieltjesFun ν (x + 1)),
    le_max_right |measureStieltjesFun ν (x - 1)| |measureStieltjesFun ν (x + 1)|]⟩

/-- Any locally integrable density `h : ℝ → ℝ` defines a locally finite Borel measure
`volume.withDensity (fun s ↦ ENNReal.ofReal (h s))`. -/
theorem isLocallyFiniteMeasure_volume_withDensity_ofReal {h : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) :
    IsLocallyFiniteMeasure (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) := ⟨fun x ↦
  ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), by
    rw [withDensity_apply _ measurableSet_Icc]
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hh.integrableOn_isCompact isCompact_Icc).2
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩⟩

/-- Pairing a function `φ` against `volume.withDensity (ofReal ∘ h)` equals the Lebesgue integral
of `h * φ` whenever `h` is locally integrable and nonnegative. -/
theorem integral_volume_withDensity_ofReal_eq {h φ : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s) :
    ∫ s, φ s ∂(volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) = ∫ s, h s * φ s ∂volume := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hh.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by
    simp [smul_eq_mul, ENNReal.toReal_ofReal (hnn s)])

/-- For a nonnegative locally integrable density `h`, the signed Stieltjes cumulative function of
`volume.withDensity (ofReal ∘ h)` equals the primitive `∫ r in 0..s, h r`. -/
theorem measureStieltjesFun_volume_withDensity {h : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s) (s : ℝ) :
    measureStieltjesFun (volume.withDensity (fun r ↦ ENNReal.ofReal (h r))) s =
      ∫ r in (0 : ℝ)..s, h r := by
  have hae : ∀ a b : ℝ, ((volume.withDensity fun r ↦ ENNReal.ofReal (h r)) (Ioc a b)).toReal =
      ∫ r in Ioc a b, h r ∂volume := fun a b ↦ by
    rw [withDensity_apply _ measurableSet_Ioc]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      ((hh.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self).1).symm
  by_cases hs : 0 ≤ s
  · rw [measureStieltjesFun_of_nonneg _ hs, hae 0 s, intervalIntegral.integral_of_le hs]
  · push Not at hs
    rw [measureStieltjesFun_of_lt _ hs, hae s 0, intervalIntegral.integral_of_ge hs.le]

/-- `measureStieltjesFun ν` is right-continuous at every `s : ℝ`. -/
theorem continuousWithinAt_measureStieltjesFun_Ici (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (s : ℝ) : ContinuousWithinAt (measureStieltjesFun ν) (Ici s) s := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_toReal_iInter_empty (ν := ν)
    (A := fun n : ℕ ↦ Ioc s (s + 1 / (n + 1 : ℝ))) (fun _ ↦ measurableSet_Ioc)
    (fun _ _ h ↦ Ioc_subset_Ioc_right (add_le_add_right (one_div_succ_anti h) s))
    (measure_Ioc_ne_top ν _ _) (by
      ext x; simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxs : s < x
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxs)
        exact ⟨n, fun h ↦ by linarith [h.2]⟩
      · exact ⟨0, fun h ↦ hxs h.1⟩)) ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s (by positivity : 0 < 1 / (N + 1 : ℝ)))]
    with t ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (monotone_measureStieltjesFun ν ht.1.le)),
    measureStieltjesFun_sub ν ht.1.le]
  have hN0 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hN N le_rfl
  exact (ENNReal.toReal_mono (measure_Ioc_ne_top ν _ _)
    (measure_mono (Ioc_subset_Ioc_right ht.2.le))).trans_lt hN0

/-- Left-hand limit of `measureStieltjesFun ν` at every `s : ℝ`:
`lim_{t → s⁻} F(t) = F(s) - (ν {s}).toReal`. -/
theorem tendsto_measureStieltjesFun_nhdsLT (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (s : ℝ) :
    Tendsto (measureStieltjesFun ν) (𝓝[<] s) (𝓝 (measureStieltjesFun ν s - (ν {s}).toReal)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hfin : ∀ a : ℝ, ν (Ioo a s) ≠ ⊤ := fun a ↦
    ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_toReal_iInter_empty (ν := ν)
    (A := fun n : ℕ ↦ Ioo (s - 1 / (n + 1 : ℝ)) s) (fun _ ↦ measurableSet_Ioo)
    (fun _ _ h ↦ Ioo_subset_Ioo_left (sub_le_sub_left (one_div_succ_anti h) s)) (hfin _) (by
      ext x; simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxs : x < s
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxs)
        exact ⟨n, fun h ↦ by linarith [h.1]⟩
      · exact ⟨0, fun h ↦ hxs h.2⟩)) ε hε
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self s (by positivity : 0 < 1 / (N + 1 : ℝ)))] with t ht
  have hsub := measureStieltjesFun_sub ν ht.2.le
  rw [← Ioo_union_right ht.2, measure_union (s₁ := Ioo t s) (s₂ := {s})
      (Set.disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl) (measurableSet_singleton s),
    ENNReal.toReal_add (hfin t) isCompact_singleton.measure_lt_top.ne] at hsub
  have hdiff : measureStieltjesFun ν t - (measureStieltjesFun ν s - (ν {s}).toReal) =
      -(ν (Ioo t s)).toReal := by linarith
  rw [Real.dist_eq, hdiff, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  have hN0 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hN N le_rfl
  exact (ENNReal.toReal_mono (hfin _) (measure_mono (Ioo_subset_Ioo_left ht.1.le))).trans_lt hN0

/-- `measureStieltjesFun ν` is continuous at `s` if and only if `ν {s} = 0`. -/
theorem continuousAt_measureStieltjesFun_iff (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (s : ℝ) :
    ContinuousAt (measureStieltjesFun ν) s ↔ ν {s} = 0 :=
  ⟨fun hc ↦ (ENNReal.toReal_eq_zero_iff (ν {s})).mp (by
      linarith [tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s)))
        (tendsto_measureStieltjesFun_nhdsLT ν s)]) |>.resolve_right
      isCompact_singleton.measure_lt_top.ne,
    fun hs ↦ continuousAt_iff_continuous_left'_right'.mpr
      ⟨by simpa [ContinuousWithinAt, hs] using tendsto_measureStieltjesFun_nhdsLT ν s,
        continuousWithinAt_Ioi_iff_Ici.mpr (continuousWithinAt_measureStieltjesFun_Ici ν s)⟩⟩

/-- For an atomless (`NullSingletonClass`) locally finite Borel measure `ν`,
`measureStieltjesFun ν` is globally continuous. -/
theorem continuous_measureStieltjesFun (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] : Continuous (measureStieltjesFun ν) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (continuousAt_measureStieltjesFun_iff ν s).mpr (measure_singleton s)

/-- If `ν (Ioo a b) = 0`, then `measureStieltjesFun ν` is constant on `Ioo a b`. -/
theorem measureStieltjesFun_eq_on_Ioo (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {a b : ℝ} (hν : ν (Ioo a b) = 0) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    measureStieltjesFun ν x = measureStieltjesFun ν y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  have h := measureStieltjesFun_sub ν hxy
  rw [measure_mono_null (s := Ioc x y) (t := Ioo a b)
      (fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩) hν, ENNReal.toReal_zero] at h
  linarith

/-- General Fubini integration by parts for a `C¹` compactly supported test function `φ` against a
locally finite Borel measure `ν`:
`∫ s, φ s ∂ν = - ∫ s, measureStieltjesFun ν s * deriv φ s ∂volume`. -/
theorem integral_eq_neg_integral_measureStieltjesFun_mul_deriv (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ s, φ s ∂ν = - ∫ s, measureStieltjesFun ν s * deriv φ s ∂volume := by
  obtain ⟨R, _, hsupp⟩ := exists_radius_tsupport_subset hφ_cs
  have hdφ_c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hdφ_supp : tsupport (deriv φ) ⊆ Ioo (-R) R := (tsupport_deriv_subset (f := φ)).trans hsupp
  let μ₁ : Measure ℝ := ν.restrict (Ioc (-R) R)
  let μ₂ : Measure ℝ := volume.restrict (Ioc (-R) R)
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, (measure_Ioc_ne_top ν (-R) R).lt_top]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then deriv φ p.2 else 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdφ_c.continuousOn (s := Icc (-R) R))
  have hK_int : Integrable K (μ₁.prod μ₂) := by
    refine Integrable.of_bound
      (Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
        (hdφ_c.measurable.comp measurable_snd) measurable_const).aestronglyMeasurable (max M 0) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), p.2 ∈ Ioc (-R) R := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
      exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc
    filter_upwards [hae] with p hp
    simp only [K]; split_ifs
    · exact (hM p.2 (Ioc_subset_Icc_self hp)).trans (le_max_left M 0)
    · simp
  have h_eq1 : ∫ t, φ t ∂ν = - ∫ t, (∫ x, K (t, x) ∂μ₂) ∂μ₁ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R)
      (fun t ht ↦ eq_zero_of_notMem_Ioo hsupp fun h ↦ ht (Ioo_subset_Ioc_self h)), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt) (hdφ_c.intervalIntegrable t R)
    rw [eq_zero_of_notMem_Ioo hsupp (by simp), zero_sub,
      intervalIntegral.integral_of_le ht.2] at hftc
    have hae : (fun x ↦ if t ≤ x then deriv φ x else 0) =ᵐ[μ₂]
        Set.indicator (Ioc t R) (deriv φ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume t)] with x hx hxt
      by_cases htx : t < x
      · simp [htx.le, Set.indicator_of_mem (show x ∈ Ioc t R from ⟨htx, hx.2⟩)]
      · have hnot : ¬ t ≤ x := fun h ↦ hxt (le_antisymm (not_lt.mp htx) h)
        simp [hnot, Set.indicator_of_notMem (show x ∉ Ioc t R from fun h ↦ htx h.1)]
    change φ t = - ∫ x, (if t ≤ x then deriv φ x else 0) ∂μ₂
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_left ht.1.le), hftc, neg_neg]
  have h_inner : ∀ x ∈ Ioc (-R) R, ∫ t in Ioc (-R) R, (if t ≤ x then deriv φ x else 0) ∂ν =
      (measureStieltjesFun ν x - measureStieltjesFun ν (-R)) * deriv φ x := fun x hx ↦ by
    have hfun : (fun t ↦ if t ≤ x then deriv φ x else 0) =
        Set.indicator (Iic x) (fun _ ↦ deriv φ x) := by ext t; by_cases h : t ≤ x <;> simp [h]
    rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, min_eq_right hx.2, setIntegral_const, smul_eq_mul, Measure.real,
      measureStieltjesFun_sub ν hx.1.le]
  have hd_zero : ∫ x in Ioc (-R) R, deriv φ x ∂volume = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R)
      (fun x hx ↦ eq_zero_of_notMem_Ioo hdφ_supp fun h ↦ hx (Ioo_subset_Ioc_self h)),
      integral_deriv_eq_zero_of_compact hφ hφ_cs]
  rw [h_eq1, MeasureTheory.integral_integral_swap hK_int]
  change - (∫ x in Ioc (-R) R,
    (∫ t in Ioc (-R) R, (if t ≤ x then deriv φ x else 0) ∂ν) ∂volume) = _
  rw [setIntegral_congr_fun measurableSet_Ioc h_inner,
    setIntegral_congr_fun measurableSet_Ioc (fun x _ ↦ sub_mul _ _ _),
    integral_sub ((int_mul_cs (locallyIntegrable_measureStieltjesFun ν)
      hdφ_c hφ_cs.deriv).integrableOn (s := Ioc (-R) R))
      ((hdφ_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _),
    integral_const_mul, hd_zero, mul_zero, sub_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R) fun x hx ↦ by
      rw [eq_zero_of_notMem_Ioo hdφ_supp fun h ↦ hx (Ioo_subset_Ioc_self h), mul_zero]]

end StieltjesCumulative

/-! ### 2. Distributional Damped Second-Order ODE Predicate -/

section DistributionalPredicate

/-- Predicate stating that `u : ℝ → ℝ` solves the damped second-order ODE `-u'' - c u' = g - ν`
distributionally on `ℝ` against smooth (`ContDiff ℝ ∞`) compactly supported test functions.
Includes `LocallyIntegrable u volume`, `LocallyIntegrable g volume`, and
`IsLocallyFiniteMeasure ν`. -/
def IsDistributionalDampedSecondOrderSol (c : ℝ) (g : ℝ → ℝ) (ν : Measure ℝ)
    (u : ℝ → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧ IsLocallyFiniteMeasure ν ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
      ∫ s, g s * φ s ∂volume - ∫ s, φ s ∂ν

/-- Definitional unfolding of `ODE.IsDistributionalDampedSecondOrderSol`. -/
theorem isDistributionalDampedSecondOrderSol_def (c : ℝ) (g : ℝ → ℝ) (ν : Measure ℝ) (u : ℝ → ℝ) :
    IsDistributionalDampedSecondOrderSol c g ν u ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧ IsLocallyFiniteMeasure ν ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
          ∫ s, g s * φ s ∂volume - ∫ s, φ s ∂ν := Iff.rfl

@[simp, grind =]
theorem isDistributionalDampedSecondOrderSol_iff (c : ℝ) (g : ℝ → ℝ) (ν : Measure ℝ) (u : ℝ → ℝ) :
    IsDistributionalDampedSecondOrderSol c g ν u ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧ IsLocallyFiniteMeasure ν ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
          ∫ s, g s * φ s ∂volume - ∫ s, φ s ∂ν := Iff.rfl

namespace IsDistributionalDampedSecondOrderSol

variable {c : ℝ} {g u : ℝ → ℝ} {ν : Measure ℝ}

theorem locallyIntegrable_sol (h : IsDistributionalDampedSecondOrderSol c g ν u) :
    LocallyIntegrable u volume := h.1

theorem locallyIntegrable_drift (h : IsDistributionalDampedSecondOrderSol c g ν u) :
    LocallyIntegrable g volume := h.2.1

theorem isLocallyFiniteMeasure (h : IsDistributionalDampedSecondOrderSol c g ν u) :
    IsLocallyFiniteMeasure ν := h.2.2.1

theorem integral_eq (h : IsDistributionalDampedSecondOrderSol c g ν u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
      ∫ s, g s * φ s ∂volume - ∫ s, φ s ∂ν := h.2.2.2 φ hφ hφ_cs

/-- Replace the forcing measure `ν` by an equal measure. -/
theorem congr_measure (h : IsDistributionalDampedSecondOrderSol c g ν u) {ν' : Measure ℝ}
    (hν : ν = ν') : IsDistributionalDampedSecondOrderSol c g ν' u := hν ▸ h

/-- Transfer across almost-everywhere equality of `u` and `g`, and equality of `ν`. -/
theorem congr_ae (h : IsDistributionalDampedSecondOrderSol c g ν u) {u' g' : ℝ → ℝ}
    {ν' : Measure ℝ} (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') (hν : ν = ν') :
    IsDistributionalDampedSecondOrderSol c g' ν' u' := by
  subst hν
  refine ⟨h.1.congr hu, h.2.1.congr hg, h.2.2.1, fun φ hφ hφ_cs ↦ ?_⟩
  exact (integral_congr_ae (hu.symm.mono fun _ hs ↦ congrArg (· * _) hs)).trans
    ((h.2.2.2 φ hφ hφ_cs).trans (congrArg (· - _)
      (integral_congr_ae (hg.mono fun _ hs ↦ congrArg (· * _) hs))))

/-- Transfer across almost-everywhere equality of `g` and equality of `ν`. -/
theorem congr_rhs (h : IsDistributionalDampedSecondOrderSol c g ν u) {g' : ℝ → ℝ}
    {ν' : Measure ℝ} (hg : g =ᵐ[volume] g') (hν : ν = ν') :
    IsDistributionalDampedSecondOrderSol c g' ν' u := h.congr_ae EventuallyEq.rfl hg hν

/-- Spatial translation invariance: `s ↦ u (s - R)` solves the translated equation with drift
`s ↦ g (s - R)` and pushforward measure `ν.map (· + R)`. -/
theorem translate (h : IsDistributionalDampedSecondOrderSol c g ν u) (R : ℝ) :
    IsDistributionalDampedSecondOrderSol c (fun s ↦ g (s - R)) (ν.map (· + R))
      (fun s ↦ u (s - R)) := by
  have : IsLocallyFiniteMeasure ν := h.isLocallyFiniteMeasure
  have hloc_sub : ∀ {f : ℝ → ℝ}, LocallyIntegrable f volume →
      LocallyIntegrable (fun s ↦ f (s - R)) volume := fun {f} hf x ↦
    ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), by
      have hpre : (fun s : ℝ ↦ s - R) ⁻¹' Icc (x - 1 - R) (x + 1 - R) = Icc (x - 1) (x + 1) := by
        ext s; simp only [mem_preimage, mem_Icc, sub_le_sub_iff_right]
      exact hpre ▸ ((measurePreserving_sub_right volume R).integrableOn_comp_preimage
        (Homeomorph.subRight R).measurableEmbedding (s := Icc (x - 1 - R) (x + 1 - R))).mpr
        (hf.integrableOn_isCompact isCompact_Icc)⟩
  have hν_loc : IsLocallyFiniteMeasure (ν.map (· + R)) := ⟨fun x ↦
    ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), by
      have hpre : (fun t : ℝ ↦ t + R) ⁻¹' Icc (x - 1) (x + 1) = Icc (x - 1 - R) (x + 1 - R) := by
        ext s; simp only [mem_preimage, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
      rw [Measure.map_apply (measurable_add_const R) measurableSet_Icc, hpre]
      exact isCompact_Icc.measure_lt_top⟩⟩
  refine ⟨hloc_sub h.1, hloc_sub h.2.1, hν_loc, fun φ hφ hφ_cs ↦ ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ φ (t + R)
  have hd_shift : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ∀ t, deriv (fun s ↦ f (s + R)) t = deriv f (t + R) := fun hf t ↦ by
    simpa [Function.comp_def] using ((hf.differentiable (by simp) (t + R)).hasDerivAt.comp t
      ((hasDerivAt_id' t).add_const R)).deriv
  have hd1 : ∀ t, deriv ψ t = deriv φ (t + R) := hd_shift hφ
  have hd2 : ∀ t, deriv (deriv ψ) t = deriv (deriv φ) (t + R) := fun t ↦
    (funext hd1) ▸ hd_shift (contDiff_infty_iff_deriv.mp hφ).2 t
  have hlhs : ∫ s, u (s - R) * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
      ∫ t, u t * (c * deriv ψ t - deriv (deriv ψ) t) ∂volume :=
    (integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp only [hd1, hd2, ← sub_eq_add_neg, sub_add_cancel])).trans
      (MeasureTheory.integral_add_right_eq_self _ (-R))
  have hrhs1 : ∫ s, g (s - R) * φ s ∂volume = ∫ t, g t * ψ t ∂volume :=
    (integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp only [ψ, ← sub_eq_add_neg, sub_add_cancel])).trans
      (MeasureTheory.integral_add_right_eq_self _ (-R))
  rw [hlhs, hrhs1, integral_map (measurable_add_const R).aemeasurable
    hφ.continuous.aestronglyMeasurable]
  exact h.2.2.2 ψ (hφ.comp (contDiff_id.add contDiff_const))
    (hφ_cs.comp_homeomorph (Homeomorph.addRight R))

end IsDistributionalDampedSecondOrderSol

/-- Equivalence for an absolutely continuous measure `ν = volume.withDensity (ofReal ∘ h)` with
nonnegative locally integrable density `h`. -/
theorem isDistributionalDampedSecondOrderSol_volume_withDensity_iff {c : ℝ} {g h u : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s) :
    IsDistributionalDampedSecondOrderSol c g (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
          ∫ s, (g s - h s) * φ s ∂volume := by
  have hsub : ∀ {φ : ℝ → ℝ}, LocallyIntegrable g volume → Continuous φ → HasCompactSupport φ →
      ∫ s, g s * φ s ∂volume - ∫ s, h s * φ s ∂volume = ∫ s, (g s - h s) * φ s ∂volume :=
    fun {φ} hg hφc hφcs ↦
      (integral_sub (int_mul_cs hg hφc hφcs) (int_mul_cs hh hφc hφcs)).symm.trans
        (integral_congr_ae (Eventually.of_forall fun s ↦ (sub_mul (g s) (h s) (φ s)).symm))
  exact ⟨fun ⟨hu, hg, _, hp⟩ ↦ ⟨hu, hg, fun φ hφ hcs ↦ by
      rw [hp φ hφ hcs, integral_volume_withDensity_ofReal_eq hh hnn, hsub hg hφ.continuous hcs]⟩,
    fun ⟨hu, hg, hp⟩ ↦ ⟨hu, hg, isLocallyFiniteMeasure_volume_withDensity_ofReal hh,
      fun φ hφ hcs ↦ by
        rw [hp φ hφ hcs, integral_volume_withDensity_ofReal_eq hh hnn, hsub hg hφ.continuous hcs]⟩⟩

end DistributionalPredicate

/-! ### 3. Du Bois-Reymond First-Integral Stieltjes Representation & Jump Law -/

section FirstIntegralAndJump

private lemma integral_mul_eq_neg_primitive_of_nonneg {q φ : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hnn : ∀ s, 0 ≤ q s)
    (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ t, q t * φ t ∂volume = - ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume := by
  have := isLocallyFiniteMeasure_volume_withDensity_ofReal hq
  have h := integral_eq_neg_integral_measureStieltjesFun_mul_deriv
    (volume.withDensity fun r ↦ ENNReal.ofReal (q r)) hφ hφ_cs
  rw [integral_volume_withDensity_ofReal_eq hq hnn] at h
  simpa only [measureStieltjesFun_volume_withDensity hq hnn] using h

private lemma integral_mul_eq_neg_integral_primitive_mul_deriv {q φ : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ t, q t * φ t ∂volume = - ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume := by
  let qp : ℝ → ℝ := fun s ↦ (q s + |q s|) / 2
  let qm : ℝ → ℝ := fun s ↦ (-q s + |q s|) / 2
  have hq_abs : LocallyIntegrable (fun s ↦ |q s|) volume := fun x ↦ by
    obtain ⟨s, hs, hi⟩ := hq x
    exact ⟨s, hs, hi.norm.congr (Eventually.of_forall fun a ↦ Real.norm_eq_abs (q a))⟩
  have hqp_loc : LocallyIntegrable qp volume := ((hq.add hq_abs).smul (2⁻¹ : ℝ)).congr
    (Eventually.of_forall fun s ↦ by
      dsimp only [qp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)
  have hqm_loc : LocallyIntegrable qm volume := ((hq.neg.add hq_abs).smul (2⁻¹ : ℝ)).congr
    (Eventually.of_forall fun s ↦ by
      dsimp only [qm, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring)
  have hsp : ∀ s, q s = qp s - qm s := fun s ↦ by simp only [qp, qm]; ring
  have hp := integral_mul_eq_neg_primitive_of_nonneg hqp_loc
    (fun s ↦ by simp only [qp]; linarith [neg_abs_le (q s)]) hφ hφ_cs
  have hm := integral_mul_eq_neg_primitive_of_nonneg hqm_loc
    (fun s ↦ by simp only [qm]; linarith [le_abs_self (q s)]) hφ hφ_cs
  have hdφ_c := hφ.continuous_deriv le_rfl
  have hl : ∫ t, q t * φ t ∂volume = (∫ t, qp t * φ t ∂volume) - ∫ t, qm t * φ t ∂volume := by
    rw [← integral_sub (int_mul_cs hqp_loc hφ.continuous hφ_cs)
      (int_mul_cs hqm_loc hφ.continuous hφ_cs)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [hsp t, sub_mul])
  have hr : ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume =
      (∫ x, (∫ r in (0 : ℝ)..x, qp r) * deriv φ x ∂volume) -
        ∫ x, (∫ r in (0 : ℝ)..x, qm r) * deriv φ x ∂volume := by
    rw [← integral_sub
      (int_mul_cs (intervalIntegral.continuous_primitive (ii_of_loc hqp_loc) 0).locallyIntegrable
        hdφ_c hφ_cs.deriv)
      (int_mul_cs (intervalIntegral.continuous_primitive (ii_of_loc hqm_loc) 0).locallyIntegrable
        hdφ_c hφ_cs.deriv)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hdiff : ∫ r in (0 : ℝ)..x, q r = (∫ r in (0 : ℝ)..x, qp r) - ∫ r in (0 : ℝ)..x, qm r := by
      rw [← intervalIntegral.integral_sub (ii_of_loc hqp_loc 0 x) (ii_of_loc hqm_loc 0 x)]
      exact intervalIntegral.integral_congr fun r _ ↦ hsp r
    dsimp only; rw [hdiff, sub_mul]
  linarith

private lemma ibp_of_primitive_eq_sub {q f φ : ℝ → ℝ} (hq : LocallyIntegrable q volume)
    (hf : LocallyIntegrable f volume) (hprim : ∀ x, ∫ r in (0 : ℝ)..x, q r = f x - f 0)
    (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ t, q t * φ t ∂volume = - ∫ x, f x * deriv φ x ∂volume := by
  have hdφ_c := hφ.continuous_deriv le_rfl
  have h1 := integral_mul_eq_neg_integral_primitive_mul_deriv hq hφ hφ_cs
  have hsub : ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume =
      (∫ x, f x * deriv φ x ∂volume) - f 0 * ∫ x, deriv φ x ∂volume := by
    rw [← integral_const_mul, ← integral_sub (int_mul_cs hf hdφ_c hφ_cs.deriv)
      ((hdφ_c.integrable_of_hasCompactSupport hφ_cs.deriv).const_mul (f 0))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hprim x, sub_mul])
  rw [hsub, integral_deriv_eq_zero_of_compact hφ hφ_cs, mul_zero, sub_zero] at h1; exact h1

private lemma integral_mul_deriv_eq_neg_of_contDiff_one {u φ : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ s, u s * deriv φ s ∂volume = - ∫ s, deriv u s * φ s ∂volume := by
  have h := ibp_of_primitive_eq_sub (hu.continuous_deriv le_rfl).locallyIntegrable
    hu.continuous.locallyIntegrable (fun x ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (hu.differentiable one_ne_zero r).hasDerivAt)
      ((hu.continuous_deriv le_rfl).intervalIntegrable 0 x)) hφ hφ_cs
  linarith

private lemma locallyIntegrable_stieltjesDrift (c : ℝ) {g u : ℝ → ℝ} (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] (hg : LocallyIntegrable g volume) (hu : Continuous u) :
    LocallyIntegrable
      (fun s ↦ measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s) volume :=
  ((locallyIntegrable_measureStieltjesFun ν).sub
    (intervalIntegral.continuous_primitive (ii_of_loc hg) 0).locallyIntegrable).sub
    (continuous_const.mul hu).locallyIntegrable

private lemma exists_affine_of_integral_mul_deriv_deriv_eq_zero {h : ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, h x * deriv (deriv φ) x ∂volume = 0) :
    ∃ b : ℝ, ∀ x : ℝ, h x = h 0 + b * x := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ρ : ℝ → ℝ := β.normed volume with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρ_supp : tsupport ρ ⊆ Ioo (-1) 1 := by
    rw [hρ_def, β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [β]) (by norm_num [β])
  let b : ℝ := - ∫ x, deriv ρ x * h x ∂volume
  refine ⟨b, fun x ↦ ?_⟩
  let R : ℝ := |x| + 2
  have hρ_sub : tsupport ρ ⊆ Ioo (-R) R :=
    hρ_supp.trans (Ioo_subset_Ioo (by linarith [abs_nonneg x]) (by linarith [abs_nonneg x]))
  have hdρh_int : Integrable (fun t ↦ deriv ρ t * h t) volume :=
    ((hρ.continuous_deriv (by simp)).mul hh).integrable_of_hasCompactSupport
      β.hasCompactSupport_normed.deriv.mul_right
  have hcs_of : ∀ {f : ℝ → ℝ}, tsupport f ⊆ Ioo (-R) R → HasCompactSupport f := fun hf ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      ((subset_tsupport _).trans (hf.trans Ioo_subset_Icc_self))
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (-R) R →
      ∫ t, deriv ψ t • (h t - b * t) ∂volume = 0 := by
    intro ψ hψ hψ_supp
    have hψ_cs := hcs_of hψ_supp
    have hdψ_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    set η : ℝ → ℝ := fun t ↦ ψ t - (∫ y, ψ y ∂volume) * ρ t
    have hη_int0 : ∫ t, η t ∂volume = 0 := by
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψ_cs)
        ((hρ.continuous.integrable_of_hasCompactSupport β.hasCompactSupport_normed).const_mul _),
        integral_const_mul, β.integral_normed, mul_one, sub_self]
    obtain ⟨φ, hφ_cd, hφ_supp, hφ_d⟩ :=
      (hψ.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero
        ((tsupport_sub _ _).trans (union_subset hψ_supp (tsupport_mul_subset_right.trans hρ_sub)))
        hη_int0
    have hη_deriv : ∀ t, deriv η t = deriv ψ t - (∫ y, ψ y ∂volume) * deriv ρ t := fun t ↦
      ((hψ.differentiable (by simp) t).hasDerivAt.sub
        ((hρ.differentiable (by simp) t).hasDerivAt.const_mul _)).deriv
    have hpair0 := h0 φ hφ_cd (hcs_of hφ_supp); rw [hφ_d] at hpair0
    have hdψh_int : Integrable (fun t ↦ deriv ψ t * h t) volume :=
      (int_mul_cs hh.locallyIntegrable hdψ_c hψ_cs.deriv).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hsub : ∫ t, h t * deriv η t ∂volume =
        (∫ t, deriv ψ t * h t ∂volume) - (∫ y, ψ y ∂volume) * ∫ t, deriv ρ t * h t ∂volume := by
      rw [← integral_const_mul, ← integral_sub hdψh_int (hdρh_int.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [hη_deriv t]; ring)
    have h_id_ibp : ∫ t, deriv ψ t * t ∂volume = - ∫ t, ψ t ∂volume := by
      have hibp := integral_mul_deriv_eq_neg_of_contDiff_one (u := fun t : ℝ ↦ t)
        contDiff_id (hψ.of_le (by simp)) hψ_cs
      simp only [deriv_id'', one_mul] at hibp
      exact (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hibp
    have hdψt_int : Integrable (fun t ↦ deriv ψ t * t) volume :=
      (int_mul_cs continuous_id.locallyIntegrable hdψ_c hψ_cs.deriv).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hsplit : ∫ t, deriv ψ t • (h t - b * t) ∂volume =
        (∫ t, deriv ψ t * h t ∂volume) - b * ∫ t, deriv ψ t * t ∂volume := by
      rw [← integral_const_mul, ← integral_sub hdψh_int (hdψt_int.const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
    have hpair1 : ∫ t, deriv ψ t * h t ∂volume =
        (∫ y, ψ y ∂volume) * ∫ t, deriv ρ t * h t ∂volume := by linarith
    rw [hsplit, hpair1, h_id_ibp]; simp only [b]; ring
  obtain ⟨c₀, hc₀⟩ := (hh.sub (continuous_const (y := b) |>.mul continuous_id)).continuousOn
    |>.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hc_x := hc₀ (⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩ : x ∈ Ioo (-R) R)
  have hc_0 := hc₀ (⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩ : (0 : ℝ) ∈ Ioo (-R) R)
  dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hc_x hc_0; linarith

namespace IsDistributionalDampedSecondOrderSol

variable {c : ℝ} {g u : ℝ → ℝ} {ν : Measure ℝ}

/-- **Du Bois-Reymond First-Integral Stieltjes Representation**: if `u` is continuous and solves
`-u'' - c u' = g - ν` distributionally on `ℝ`, then there exists a unique constant `b : ℝ` such
that for all `x, y : ℝ`,
`u y - u x = ∫ s in x..y, (b + (measureStieltjesFun ν s - (∫ r in 0..s, g r) - c * u s))`. -/
theorem exists_unique_stieltjes_integral_rep
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) :
    ∃! b : ℝ, ∀ x y : ℝ, u y - u x = ∫ s in x..y,
      (b + (measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s)) := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  have hg_loc := hsol.locallyIntegrable_drift
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_c : Continuous G := intervalIntegral.continuous_primitive (ii_of_loc hg_loc) 0
  let W : ℝ → ℝ := fun s ↦ measureStieltjesFun ν s - G s - c * u s
  have hW_loc : LocallyIntegrable W volume := locallyIntegrable_stieltjesDrift c ν hg_loc hu
  let P : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, W s
  have hP_c : Continuous P := intervalIntegral.continuous_primitive (ii_of_loc hW_loc) 0
  have horth : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ s, (u s - P s) * deriv (deriv φ) s ∂volume = 0 := by
    intro φ hφ hφ_cs
    have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hdφ_c := hφ.continuous_deriv (by simp)
    have hddφ_c := hφ'.continuous_deriv (by simp)
    have h1 := hsol.integral_eq hφ hφ_cs
    have hF_ibp := integral_eq_neg_integral_measureStieltjesFun_mul_deriv ν
      (hφ.of_le (by simp)) hφ_cs
    have hG_ibp := integral_mul_eq_neg_integral_primitive_mul_deriv hg_loc
      (hφ.of_le (by simp)) hφ_cs
    have hW_ibp := integral_mul_eq_neg_integral_primitive_mul_deriv hW_loc
      (hφ'.of_le (by simp)) hφ_cs.deriv
    have huφ'' := int_mul_cs hu.locallyIntegrable hddφ_c hφ_cs.deriv.deriv
    have hFφ' := int_mul_cs (locallyIntegrable_measureStieltjesFun ν) hdφ_c hφ_cs.deriv
    have hGφ' := int_mul_cs hG_c.locallyIntegrable hdφ_c hφ_cs.deriv
    have hcuφ' : Integrable (fun s ↦ c * u s * deriv φ s) volume :=
      ((int_mul_cs hu.locallyIntegrable hdφ_c hφ_cs.deriv).const_mul c).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hsplit1 : ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
        (∫ s, c * u s * deriv φ s ∂volume) - ∫ s, u s * deriv (deriv φ) s ∂volume :=
      (integral_sub hcuφ' huφ'').symm.trans
        (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)) |>.symm
    have hW_split : ∫ s, W s * deriv φ s ∂volume =
        (∫ s, measureStieltjesFun ν s * deriv φ s ∂volume) -
          (∫ s, G s * deriv φ s ∂volume) - ∫ s, c * u s * deriv φ s ∂volume := by
      have hFG : Integrable (fun s ↦ measureStieltjesFun ν s * deriv φ s - G s * deriv φ s)
          volume := hFφ'.sub hGφ'
      rw [← integral_sub hFφ' hGφ', ← integral_sub hFG hcuφ']
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [W]; ring)
    have hsub : ∫ s, (u s - P s) * deriv (deriv φ) s ∂volume =
        (∫ s, u s * deriv (deriv φ) s ∂volume) - ∫ s, P s * deriv (deriv φ) s ∂volume := by
      rw [← integral_sub huφ'' (int_mul_cs hP_c.locallyIntegrable hddφ_c hφ_cs.deriv.deriv)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ sub_mul _ _ _)
    rw [hsub]; linarith
  obtain ⟨b, hb⟩ := exists_affine_of_integral_mul_deriv_deriv_eq_zero (hu.sub hP_c) horth
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  refine ⟨b, fun x y ↦ ?_, fun b' hb' ↦ ?_⟩
  · have hx := hb x; have hy := hb y
    dsimp only [Pi.sub_apply] at hx hy; rw [hP0, sub_zero] at hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (ii_of_loc hW_loc 0 x) (ii_of_loc hW_loc x y)
    rw [intervalIntegral.integral_add intervalIntegrable_const (ii_of_loc hW_loc x y),
      intervalIntegral.integral_const, smul_eq_mul]
    change u y - u x = (y - x) * b + ∫ s in x..y, W s; linarith
  · have h1 := hb' 0 1; have h01 := hb 1
    dsimp only [Pi.sub_apply] at h01; rw [hP0, sub_zero] at h01
    rw [intervalIntegral.integral_add intervalIntegrable_const (ii_of_loc hW_loc 0 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
    change u 1 - u 0 = b' + P 1 at h1; linarith

/-- Existential form of the first-integral Stieltjes representation anchored at `0`:
`u x = (u 0 + b * x) + ∫ s in 0..x, W s`. -/
theorem exists_stieltjes_integral_rep
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) :
    ∃ b : ℝ, ∀ x : ℝ, u x = (u 0 + b * x) + ∫ s in (0 : ℝ)..x,
      (measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s) := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  obtain ⟨b, hb, _⟩ := hsol.exists_unique_stieltjes_integral_rep hu
  refine ⟨b, fun x ↦ ?_⟩
  have h0x := hb 0 x
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (ii_of_loc (locallyIntegrable_stieltjesDrift c ν hsol.locallyIntegrable_drift hu) 0 x),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h0x; linarith

/-- One-sided derivative representation: there is a unique constant `b : ℝ` giving both the
first-integral formula and the explicit right and left derivatives at every `s : ℝ`. -/
theorem exists_unique_one_sided_deriv
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) :
    ∃! b : ℝ,
      (∀ x y : ℝ, u y - u x = ∫ s in x..y,
        (b + (measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s))) ∧
      (∀ s : ℝ, HasDerivWithinAt u
        (b + (measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s)) (Ici s) s) ∧
      (∀ s : ℝ, HasDerivWithinAt u
        (b + (measureStieltjesFun ν s - (∫ r in (0 : ℝ)..s, g r) - c * u s) - (ν {s}).toReal)
        (Iic s) s) := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_c := intervalIntegral.continuous_primitive (ii_of_loc hsol.locallyIntegrable_drift) 0
  let W : ℝ → ℝ := fun s ↦ measureStieltjesFun ν s - G s - c * u s
  have hW_loc : LocallyIntegrable W volume :=
    locallyIntegrable_stieltjesDrift c ν hsol.locallyIntegrable_drift hu
  obtain ⟨b, hb, hb_uniq⟩ := hsol.exists_unique_stieltjes_integral_rep hu
  have hsm : ∀ (l : Filter ℝ), StronglyMeasurableAtFilter (fun r ↦ b + W r) l volume := fun _ ↦
    ((monotone_measureStieltjesFun ν).measurable.sub hG_c.measurable |>.sub
      (continuous_const (y := c) |>.mul hu).measurable).const_add b
      |>.stronglyMeasurable.stronglyMeasurableAtFilter
  have hbW_ii : ∀ s, IntervalIntegrable (fun r ↦ b + W r) volume s s := fun s ↦
    ii_of_loc ((locallyIntegrable_const b).add hW_loc) s s
  have hcu_t : ∀ {s : ℝ} {S : Set ℝ}, Tendsto (fun r ↦ G r) (𝓝[S] s) (𝓝 (G s)) ∧
      Tendsto (fun r ↦ c * u r) (𝓝[S] s) (𝓝 (c * u s)) := fun {s _} ↦
    ⟨hG_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      tendsto_const_nhds (x := c) |>.mul (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
  refine ⟨b, ⟨hb, fun s ↦ ?_, fun s ↦ ?_⟩, fun b' hb' ↦ hb_uniq b' hb'.1⟩
  · have hu_eq : u = fun y ↦ u s + ∫ r in s..y, (b + W r) := funext fun y ↦ by linarith [hb s y]
    have htend_W : Tendsto W (𝓝[>] s) (𝓝 (W s)) :=
      ((continuousWithinAt_Ioi_iff_Ici.mpr (continuousWithinAt_measureStieltjesFun_Ici ν s)).sub
        hcu_t.1).sub hcu_t.2
    rw [hu_eq]
    simpa using (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (a := s) (b := s) (s := Ici s) (t := Ioi s) (hbW_ii s) (hsm _)
      ((tendsto_const_nhds.add htend_W).mono_left inf_le_left)).const_add (u s)
  · have hu_eq : u = fun y ↦ u s + ∫ r in s..y, (b + W r) := funext fun y ↦ by linarith [hb s y]
    have htend_W : Tendsto W (𝓝[<] s) (𝓝 (W s - (ν {s}).toReal)) := by
      convert ((tendsto_measureStieltjesFun_nhdsLT ν s).sub hcu_t.1).sub hcu_t.2 using 2
      simp only [W]; ring
    have hinf_le : 𝓝[Iic s] s ⊓ ae volume ≤ 𝓝[<] s :=
      le_inf (inf_le_left.trans nhdsWithin_le_nhds) (Filter.le_principal_iff.mpr <| by
        filter_upwards [Filter.mem_inf_of_left self_mem_nhdsWithin,
          Filter.mem_inf_of_right (Measure.ae_ne volume s)] with _ hr hne
        exact lt_of_le_of_ne hr hne)
    have htend : Tendsto (fun r ↦ b + W r) (𝓝[Iic s] s ⊓ ae volume)
        (𝓝 (b + W s - (ν {s}).toReal)) := by
      convert ((tendsto_const_nhds (x := b)).add htend_W).mono_left hinf_le using 2; ring
    rw [hu_eq]
    simpa using (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (a := s) (b := s) (s := Iic s) (t := Iic s) (hbW_ii s) (hsm _) htend).const_add (u s)

/-- Every continuous distributional solution has finite left and right derivatives at every point
`s : ℝ`, whose jump equals the point mass `(ν {s}).toReal`. -/
theorem exists_hasDerivWithinAt_right_left
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) (s : ℝ) :
    ∃ dL dR : ℝ, HasDerivWithinAt u dL (Iic s) s ∧ HasDerivWithinAt u dR (Ici s) s ∧
      dR - dL = (ν {s}).toReal := by
  obtain ⟨_, ⟨_, hR, hL⟩, _⟩ := hsol.exists_unique_one_sided_deriv hu
  exact ⟨_, _, hL s, hR s, by ring⟩

/-- **Exact Derivative Jump Formula**: if `u` is continuous and solves `-u'' - c u' = g - ν`
distributionally on `ℝ`, and has left derivative `dL` and right derivative `dR` at `s`, then
`dR - dL = (ν {s}).toReal`. -/
theorem deriv_jump_eq (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u)
    {s dL dR : ℝ} (hdL : HasDerivWithinAt u dL (Iic s) s)
    (hdR : HasDerivWithinAt u dR (Ici s) s) : dR - dL = (ν {s}).toReal := by
  obtain ⟨_, _, hdL₀, hdR₀, hj⟩ := hsol.exists_hasDerivWithinAt_right_left hu s
  rw [(hdL.derivWithin (uniqueDiffWithinAt_Iic s)).symm.trans
      (hdL₀.derivWithin (uniqueDiffWithinAt_Iic s)),
    (hdR.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
      (hdR₀.derivWithin (uniqueDiffWithinAt_Ici s)), hj]

end IsDistributionalDampedSecondOrderSol

end FirstIntegralAndJump

/-! ### 4. Atomlessness Criteria, `C¹` Regularity, and Classical `C²` Regularity -/

section AtomlessnessAndRegularity

namespace IsDistributionalDampedSecondOrderSol

variable {c : ℝ} {g u : ℝ → ℝ} {ν : Measure ℝ}

private lemma measure_singleton_eq_zero_of_notMem_support {μ : Measure ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∉ μ.support) : μ {s₀} = 0 := by
  obtain ⟨_, hU, h0⟩ := Measure.notMem_support_iff_exists.mp hs₀
  exact measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hU)) h0

private lemma measure_singleton_eq_zero_of_jump_nonpos
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) {s₀ : ℝ}
    (hjump : ∀ dL dR : ℝ, HasDerivWithinAt u dL (Iic s₀) s₀ →
      HasDerivWithinAt u dR (Ici s₀) s₀ → dR ≤ dL) : ν {s₀} = 0 := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  obtain ⟨dL, dR, hdL, hdR, hj⟩ := hsol.exists_hasDerivWithinAt_right_left hu s₀
  exact (ENNReal.toReal_eq_zero_iff (ν {s₀})).mp
    (le_antisymm (by linarith [hjump dL dR hdL hdR]) ENNReal.toReal_nonneg) |>.resolve_right
    isCompact_singleton.measure_lt_top.ne

/-- **Atomlessness Criterion**: if `u` is continuous, solves `-u'' - c u' = g - ν`
distributionally, and has nonpositive derivative jump (`dR ≤ dL`) at every point of `ν.support`,
then `ν` is atomless (`NullSingletonClass ν`). -/
theorem nullSingletonClass_of_jump_nonpos
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u)
    (hjump : ∀ s₀ ∈ ν.support, ∀ dL dR : ℝ, HasDerivWithinAt u dL (Iic s₀) s₀ →
      HasDerivWithinAt u dR (Ici s₀) s₀ → dR ≤ dL) : NullSingletonClass ν := ⟨fun s₀ ↦ by
  by_cases hs₀ : s₀ ∈ ν.support
  · exact hsol.measure_singleton_eq_zero_of_jump_nonpos hu (hjump s₀ hs₀)
  · exact measure_singleton_eq_zero_of_notMem_support hs₀⟩

/-- **Weighted Atomlessness Criterion**: if `u` is continuous, solves
`-u'' - c u' = g - w dμ` distributionally, `w > 0` on `μ.support`, and `u` has nonpositive
derivative jump (`dR ≤ dL`) at every point of `μ.support`, then `μ` is atomless
(`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_weighted_jump_nonpos {w : ℝ → ℝ} {μ : Measure ℝ}
    (hsol : IsDistributionalDampedSecondOrderSol c g
      (μ.withDensity (fun s ↦ ENNReal.ofReal (w s))) u)
    (hu : Continuous u) (hw_pos : ∀ s₀ ∈ μ.support, 0 < w s₀)
    (hjump : ∀ s₀ ∈ μ.support, ∀ dL dR : ℝ, HasDerivWithinAt u dL (Iic s₀) s₀ →
      HasDerivWithinAt u dR (Ici s₀) s₀ → dR ≤ dL) : NullSingletonClass μ := ⟨fun s₀ ↦ by
  by_cases hs₀ : s₀ ∈ μ.support
  · have hν0 := hsol.measure_singleton_eq_zero_of_jump_nonpos hu (hjump s₀ hs₀)
    simp only [withDensity_apply _ (measurableSet_singleton s₀), lintegral_singleton,
      mul_eq_zero] at hν0
    exact hν0.resolve_left (ENNReal.ofReal_pos.mpr (hw_pos s₀ hs₀)).ne'
  · exact measure_singleton_eq_zero_of_notMem_support hs₀⟩

/-- For an atomless (`NullSingletonClass ν`) forcing measure, every continuous distributional
solution has a unique constant `b : ℝ` such that `u` is everywhere differentiable with derivative
`b + measureStieltjesFun ν x - ∫ r in 0..x, g r - c * u x`. -/
theorem exists_unique_hasDerivAt_of_nullSingletonClass
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) [NullSingletonClass ν]
    (hu : Continuous u) :
    ∃! b : ℝ, ∀ x : ℝ,
      HasDerivAt u (b + (measureStieltjesFun ν x - (∫ r in (0 : ℝ)..x, g r) - c * u x)) x := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  obtain ⟨b, ⟨_, hR, hL⟩, _⟩ := hsol.exists_unique_one_sided_deriv hu
  have hhd : ∀ x : ℝ,
      HasDerivAt u (b + (measureStieltjesFun ν x - (∫ r in (0 : ℝ)..x, g r) - c * u x)) x :=
    fun x ↦ hasDerivAt_of_left_right (by simpa [measure_singleton] using hL x) (hR x)
  exact ⟨b, hhd, fun _ hb' ↦ by linarith [(hb' 0).unique (hhd 0)]⟩

/-- For an atomless (`NullSingletonClass ν`) forcing measure, every continuous distributional
solution is globally `C¹`. -/
theorem contDiff_one_of_nullSingletonClass
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) [NullSingletonClass ν]
    (hu : Continuous u) : ContDiff ℝ 1 u := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  obtain ⟨b, hb, _⟩ := hsol.exists_unique_hasDerivAt_of_nullSingletonClass hu
  have hG_c := intervalIntegral.continuous_primitive (ii_of_loc hsol.locallyIntegrable_drift) 0
  have hd_eq : deriv u = fun x ↦
      b + (measureStieltjesFun ν x - (∫ r in (0 : ℝ)..x, g r) - c * u x) :=
    funext fun x ↦ (hb x).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hb x).differentiableAt, hd_eq ▸
    continuous_const.add (((continuous_measureStieltjesFun ν).sub hG_c).sub
      (continuous_const.mul hu))⟩

/-- Every continuous distributional solution with Lebesgue-absolutely-continuous forcing measure
`volume.withDensity (ofReal ∘ h)` is globally `C¹`. -/
theorem contDiff_one_of_volume_withDensity {h : ℝ → ℝ}
    (hsol : IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u)
    (hu : Continuous u) : ContDiff ℝ 1 u := hsol.contDiff_one_of_nullSingletonClass hu

/-- First-derivative integral identity for absolutely continuous forcing `h ≥ 0`:
`deriv u b - deriv u a = ∫ s in a..b, (h s - g s - c * deriv u s)`. -/
theorem deriv_sub_eq_integral_of_volume_withDensity {h : ℝ → ℝ}
    (hsol : IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u)
    (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s) (hu : Continuous u) (a b : ℝ) :
    deriv u b - deriv u a = ∫ s in a..b, (h s - g s - c * deriv u s) := by
  have hg_loc := hsol.locallyIntegrable_drift
  have hu_c1 := hsol.contDiff_one_of_volume_withDensity hu
  obtain ⟨_, hb₀, _⟩ := hsol.exists_unique_hasDerivAt_of_nullSingletonClass hu
  have hcu_diff : c * u b - c * u a = ∫ s in a..b, c * deriv u s := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hu_c1.differentiable one_ne_zero x).hasDerivAt)
      ((hu_c1.continuous_deriv le_rfl).intervalIntegrable a b)]; ring
  have h_lhs : deriv u b - deriv u a =
      (∫ s in a..b, h s) - (∫ s in a..b, g s) - (∫ s in a..b, c * deriv u s) := by
    rw [(hb₀ b).deriv, (hb₀ a).deriv, measureStieltjesFun_volume_withDensity hh hnn b,
      measureStieltjesFun_volume_withDensity hh hnn a]
    linarith [
      intervalIntegral.integral_add_adjacent_intervals (ii_of_loc hh 0 a) (ii_of_loc hh a b),
      intervalIntegral.integral_add_adjacent_intervals (ii_of_loc hg_loc 0 a)
        (ii_of_loc hg_loc a b)]
  rw [h_lhs, ← intervalIntegral.integral_sub (ii_of_loc hh a b) (ii_of_loc hg_loc a b),
    ← intervalIntegral.integral_sub ((ii_of_loc hh a b).sub (ii_of_loc hg_loc a b))
      (((hu_c1.continuous_deriv le_rfl).intervalIntegrable a b).const_mul c)]

private lemma hasDerivAt_deriv_on_Ioo
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) {a b : ℝ}
    (hg : ContinuousOn g (Ioo a b)) (hν : ν (Ioo a b) = 0) {s : ℝ} (hs : s ∈ Ioo a b) :
    DifferentiableAt ℝ u s ∧ HasDerivAt (deriv u) (-g s - c * deriv u s) s := by
  have : IsLocallyFiniteMeasure ν := hsol.isLocallyFiniteMeasure
  obtain ⟨b₀, ⟨_, hR, hL⟩, _⟩ := hsol.exists_unique_one_sided_deriv hu
  let G : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hu_hd : ∀ r ∈ Ioo a b,
      HasDerivAt u (b₀ + (measureStieltjesFun ν s - G r - c * u r)) r := fun r hr ↦ by
    have hRr := hR r; have hLr := hL r
    rw [measureStieltjesFun_eq_on_Ioo ν hν hr hs] at hRr hLr
    rw [measure_mono_null (singleton_subset_iff.mpr hr) hν, ENNReal.toReal_zero, sub_zero] at hLr
    exact hasDerivAt_of_left_right hLr hRr
  have hG_hd : HasDerivAt G (g s) s := intervalIntegral.integral_hasDerivAt_right
    (ii_of_loc hsol.locallyIntegrable_drift 0 s)
    hsol.locallyIntegrable_drift.aestronglyMeasurable.stronglyMeasurableAtFilter
    (hg.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hbase : HasDerivAt (fun r ↦ b₀ + (measureStieltjesFun ν s - G r - c * u r))
      (-g s - c * deriv u s) s := by
    convert (((hasDerivAt_const s (measureStieltjesFun ν s)).sub hG_hd).sub
      ((hu_hd s hs).const_mul c)).const_add b₀ using 1
    rw [(hu_hd s hs).deriv]; ring
  exact ⟨(hu_hd s hs).differentiableAt, hbase.congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hs) fun r hr ↦ (hu_hd r hr).deriv)⟩

/-- **Classical `C²` Regularity on Measure-Free Open Intervals**: if `u` is continuous, `g` is
continuous on `Ioo a b`, and `ν (Ioo a b) = 0`, then `u` is `C²` on `Ioo a b`. -/
theorem contDiffOn_two_of_measure_Ioo_eq_zero
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) {a b : ℝ}
    (hg : ContinuousOn g (Ioo a b)) (hν : ν (Ioo a b) = 0) : ContDiffOn ℝ 2 u (Ioo a b) := by
  have hinfo := fun (s : ℝ) (hs : s ∈ Ioo a b) ↦ hsol.hasDerivAt_deriv_on_Ioo hu hg hν hs
  have hdu_c : ContinuousOn (deriv u) (Ioo a b) := fun s hs ↦
    (hinfo s hs).2.continuousAt.continuousWithinAt
  have hddu_c : ContinuousOn (deriv (deriv u)) (Ioo a b) :=
    (hg.neg.sub (continuousOn_const.mul hdu_c)).congr fun s hs ↦ (hinfo s hs).2.deriv
  have hc1_du : ContDiffOn ℝ 1 (deriv u) (Ioo a b) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := (0 : ℕ∞ω))).mpr
      ⟨fun s hs ↦ (hinfo s hs).2.differentiableAt.differentiableWithinAt,
        by simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr hddu_c⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := (1 : ℕ∞ω))).mpr
    ⟨fun s hs ↦ (hinfo s hs).1.differentiableWithinAt, by simpa using hc1_du⟩

/-- **Pointwise Classical ODE on Measure-Free Open Intervals**: if `u` is continuous, `g` is
continuous on `Ioo a b`, and `ν (Ioo a b) = 0`, then `-u''(s) - c u'(s) = g(s)` for every
`s ∈ Ioo a b`. -/
theorem classical_ode_on_Ioo_of_measure_eq_zero
    (hsol : IsDistributionalDampedSecondOrderSol c g ν u) (hu : Continuous u) {a b : ℝ}
    (hg : ContinuousOn g (Ioo a b)) (hν : ν (Ioo a b) = 0) {s : ℝ} (hs : s ∈ Ioo a b) :
    -deriv (deriv u) s - c * deriv u s = g s := by
  linarith [(hsol.hasDerivAt_deriv_on_Ioo hu hg hν hs).2.deriv]

end IsDistributionalDampedSecondOrderSol

end AtomlessnessAndRegularity

/-! ### 5. Converses: Integral, Right-Differentiable, and Classical `C²` Solutions -/

section Converses

/-- **Integral Converse**: a `C¹` function `u` whose derivative satisfies the integral relation
`deriv u b - deriv u a = ∫ s in a..b, (h s - g s - c * deriv u s)` for locally integrable `g` and
nonnegative locally integrable `h` is a distributional solution with measure
`volume.withDensity (ofReal ∘ h)`. -/
theorem isDistributionalDampedSecondOrderSol_of_deriv_integral {c : ℝ} {g h u : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s)
    (hu : ContDiff ℝ 1 u)
    (hint : ∀ a b : ℝ, deriv u b - deriv u a = ∫ s in a..b, (h s - g s - c * deriv u s)) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u := by
  rw [isDistributionalDampedSecondOrderSol_volume_withDensity_iff hh hnn]
  refine ⟨hu.continuous.locallyIntegrable, hg, fun φ hφ hφ_cs ↦ ?_⟩
  have hdu_c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  let q : ℝ → ℝ := fun s ↦ h s - g s - c * deriv u s
  have hq_loc : LocallyIntegrable q volume :=
    (hh.sub hg).sub (continuous_const.mul hdu_c).locallyIntegrable
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ_ibp := integral_mul_deriv_eq_neg_of_contDiff_one hu (hφ.of_le (by simp)) hφ_cs
  have hφ'_ibp := integral_mul_deriv_eq_neg_of_contDiff_one hu (hφ'.of_le (by simp)) hφ_cs.deriv
  have hq_ibp := ibp_of_primitive_eq_sub hq_loc hdu_c.locallyIntegrable (fun x ↦ (hint 0 x).symm)
    (hφ.of_le (by simp)) hφ_cs
  have hlhs : ∫ s, u s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
      c * (∫ s, u s * deriv φ s ∂volume) - ∫ s, u s * deriv (deriv φ) s ∂volume := by
    rw [← integral_const_mul, ← integral_sub
      ((int_mul_cs hu.continuous.locallyIntegrable (hφ.continuous_deriv (by simp))
        hφ_cs.deriv).const_mul c)
      (int_mul_cs hu.continuous.locallyIntegrable (hφ'.continuous_deriv (by simp))
        hφ_cs.deriv.deriv)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hq_eq : ∫ s, q s * φ s ∂volume =
      (∫ s, (h s - g s) * φ s ∂volume) - c * ∫ s, deriv u s * φ s ∂volume := by
    have hhg : LocallyIntegrable (fun s ↦ h s - g s) volume := hh.sub hg
    rw [← integral_const_mul, ← integral_sub (int_mul_cs hhg hφ.continuous hφ_cs)
        ((int_mul_cs hdu_c.locallyIntegrable hφ.continuous hφ_cs).const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [q]; ring)
  have hneg_rhs : ∫ s, (h s - g s) * φ s ∂volume = - ∫ s, (g s - h s) * φ s ∂volume := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hlhs, hφ_ibp, hφ'_ibp, ← hq_ibp, hq_eq, hneg_rhs]; ring

/-- **Right-Derivative Converse**: a `C¹` function `u` whose derivative has everywhere right
derivative `q` locally integrable and equal a.e. to `h - g - c * deriv u` (with `h ≥ 0` locally
integrable) is a distributional solution with measure `volume.withDensity (ofReal ∘ h)`. -/
theorem isDistributionalDampedSecondOrderSol_of_hasDeriv_right {c : ℝ} {g h q u : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s)
    (hq : LocallyIntegrable q volume) (hu : ContDiff ℝ 1 u)
    (hright : ∀ s : ℝ, HasDerivWithinAt (deriv u) (q s) (Ioi s) s)
    (hq_ae : q =ᵐ[volume] fun s ↦ h s - g s - c * deriv u s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u := by
  refine isDistributionalDampedSecondOrderSol_of_deriv_integral hg hh hnn hu fun a b ↦ ?_
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hu.continuous_deriv le_rfl).continuousOn (fun x _ ↦ hright x) (ii_of_loc hq a b)]
  exact intervalIntegral.integral_congr_ae (hq_ae.mono fun _ hs _ ↦ hs)

/-- **Classical `C²` Converse**: any global `C²` solution of `-u'' - c u' = g` solves the
distributional equation with `ν = 0`. -/
theorem isDistributionalDampedSecondOrderSol_of_contDiff_two {c : ℝ} {g u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hode : ∀ s : ℝ, -deriv (deriv u) s - c * deriv u s = g s) :
    IsDistributionalDampedSecondOrderSol c g 0 u := by
  have hdu_cd : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hg_c : Continuous g := (show g = fun s ↦ -deriv (deriv u) s - c * deriv u s from
    funext fun s ↦ (hode s).symm) ▸ (hdu_cd.continuous_deriv le_rfl).neg.sub
      (continuous_const.mul (hu.continuous_deriv (by norm_num)))
  exact (isDistributionalDampedSecondOrderSol_of_deriv_integral (c := c) (g := g) (h := 0)
    hg_c.locallyIntegrable (locallyIntegrable_const 0) (fun _ ↦ le_rfl) (hu.of_le (by norm_num))
    fun a b ↦ by
      simp_rw [Pi.zero_apply, show ∀ s, (0 : ℝ) - g s - c * deriv u s = deriv (deriv u) s from
        fun s ↦ by linarith [hode s]]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hdu_cd.differentiable one_ne_zero x).hasDerivAt)
        ((hdu_cd.continuous_deriv le_rfl).intervalIntegrable a b)).symm).congr_measure
    (by simp [ENNReal.ofReal_zero])

end Converses

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive atomic witness: `u(x) = |x|` solves `-u'' = 0 - 2 δ₀` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_abs :
    IsDistributionalDampedSecondOrderSol 0 0 ((2 : ENNReal) • Measure.dirac 0)
      (fun s : ℝ ↦ |s|) := by
  let ν : Measure ℝ := (2 : ENNReal) • Measure.dirac (0 : ℝ)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hF : ∀ s : ℝ, measureStieltjesFun ν s = if 0 ≤ s then 0 else -2 := fun s ↦ by
    by_cases hs : 0 ≤ s
    · rw [measureStieltjesFun_of_nonneg ν hs]
      simp [ν, hs, Measure.dirac_apply' _ measurableSet_Ioc]
    · push Not at hs; rw [measureStieltjesFun_of_lt ν hs]
      simp [ν, not_le.mpr hs, Measure.dirac_apply' _ measurableSet_Ioc,
        (⟨hs, le_rfl⟩ : (0 : ℝ) ∈ Ioc s 0)]
  refine ⟨continuous_abs.locallyIntegrable, locallyIntegrable_const 0, inferInstance,
    fun φ hφ hφ_cs ↦ ?_⟩
  let q : ℝ → ℝ := fun s ↦ 1 + measureStieltjesFun ν s
  have hq_loc : LocallyIntegrable q volume :=
    (locallyIntegrable_const 1).add (locallyIntegrable_measureStieltjesFun ν)
  have hprim : ∀ x : ℝ, ∫ r in (0 : ℝ)..x, q r = |x| - |(0 : ℝ)| := fun x ↦ by
    rw [abs_zero, sub_zero]
    by_cases hx : 0 ≤ x
    · rw [intervalIntegral.integral_of_le hx, abs_of_nonneg hx]
      have h1 : ∫ r in Ioc 0 x, q r ∂volume = ∫ _ in Ioc 0 x, (1 : ℝ) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [q, hF r, hr.1.le]
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hx, sub_zero]
    · push Not at hx; rw [intervalIntegral.integral_of_ge hx.le, abs_of_neg hx]
      have h1 : ∫ r in Ioc x 0, q r ∂volume = ∫ _ in Ioc x 0, (-1 : ℝ) ∂volume := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hne hr
        simp [q, hF r, not_le.mpr (lt_of_le_of_ne hr.2 hne)]; ring
      rw [h1, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx.le]; ring
  have hdφ_c := hφ.continuous_deriv (by simp)
  have hq_ibp := ibp_of_primitive_eq_sub hq_loc continuous_abs.locallyIntegrable hprim
    (((contDiff_infty_iff_deriv.mp hφ).2).of_le (by simp)) hφ_cs.deriv
  have hF_ibp := integral_eq_neg_integral_measureStieltjesFun_mul_deriv ν (hφ.of_le (by simp)) hφ_cs
  have hq_split : ∫ s, q s * deriv φ s ∂volume =
      (∫ s, deriv φ s ∂volume) + ∫ s, measureStieltjesFun ν s * deriv φ s ∂volume := by
    rw [← integral_add (hdφ_c.integrable_of_hasCompactSupport hφ_cs.deriv)
      (int_mul_cs (locallyIntegrable_measureStieltjesFun ν) hdφ_c hφ_cs.deriv)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [q]; ring)
  have hlhs : ∫ s, |s| * (0 * deriv φ s - deriv (deriv φ) s) ∂volume =
      - ∫ s, |s| * deriv (deriv φ) s ∂volume := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [integral_deriv_eq_zero_of_compact (hφ.of_le (by simp)) hφ_cs, zero_add] at hq_split
  rw [show ∫ s, (0 : ℝ → ℝ) s * φ s ∂volume = 0 by simp, zero_sub]; linarith

/-- Positive smooth witness: `Real.sin` solves `-u'' = Real.sin` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_sin :
    IsDistributionalDampedSecondOrderSol 0 Real.sin 0 Real.sin := by
  refine isDistributionalDampedSecondOrderSol_of_contDiff_two (Real.contDiff_sin.of_le le_top)
    fun s ↦ ?_
  rw [show deriv Real.sin = Real.cos from funext fun x ↦ (Real.hasDerivAt_sin x).deriv,
    (Real.hasDerivAt_cos s).deriv]; ring

/-- Positive damped witness: `s ↦ Real.exp (-c * s)` solves `-u'' - c u' = 0` for any `c : ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_exp (c : ℝ) :
    IsDistributionalDampedSecondOrderSol c 0 0 (fun s : ℝ ↦ Real.exp (-c * s)) := by
  refine isDistributionalDampedSecondOrderSol_of_contDiff_two
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top) fun s ↦ ?_
  have hd_exp : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x))
      (-c * Real.exp (-c * r)) r := fun r ↦ by
    convert ((hasDerivAt_id' r).const_mul (-c)).exp using 1; ring
  rw [show deriv (fun r : ℝ ↦ Real.exp (-c * r)) = fun r ↦ -c * Real.exp (-c * r) from
      funext fun r ↦ (hd_exp r).deriv, ((hd_exp s).const_mul (-c)).deriv, Pi.zero_apply]; ring

/-- Negative witness: `u(s) = s ^ 2` does not solve `-u'' = 0` distributionally on `ℝ`. -/
theorem not_isDistributionalDampedSecondOrderSol_sq :
    ¬ IsDistributionalDampedSecondOrderSol 0 0 0 (fun s : ℝ ↦ s ^ 2) := by
  intro hsol
  have hode := hsol.classical_ode_on_Ioo_of_measure_eq_zero (a := -1) (b := 1)
    (continuous_pow 2) continuousOn_const (by simp) (s := 0) (by norm_num)
  rw [show deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s from by ext s; simp,
    show deriv (fun s : ℝ ↦ 2 * s) 0 = 2 from by simp] at hode
  norm_num at hode

end Witnesses

end ODE
