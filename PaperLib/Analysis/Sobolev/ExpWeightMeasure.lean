module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Exponentially Weighted Lebesgue Measure on the Positive Half-Line

This module defines and develops the exponentially weighted measure
`halfLineExpMeasure a` (given by `(volume.restrict (Ioi 0)).withDensity` with exponential
density `t ↦ ENNReal.ofReal (Real.exp (-a * t))`) on `ℝ` for any decay parameter `a : ℝ`,
together with invariance and scaling lemmas for `volume.restrict (Ioi 0)` under positive
dilations `t ↦ b * t`.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.halfLineExpMeasure`: the exponentially weighted measure `e^{-a t} dt` on `(0, ∞)`.
* `MeasureTheory.isFiniteMeasure_halfLineExpMeasure`, `MeasureTheory.halfLineExpMeasure_univ`,
  `MeasureTheory.not_isFiniteMeasure_halfLineExpMeasure_zero`: finiteness for `a > 0`, exact
  total mass `a⁻¹`, and non-finiteness at `a = 0`.
* `MeasureTheory.integrable_halfLineExpMeasure_iff`,
  `MeasureTheory.integral_halfLineExpMeasure_eq`, `MeasureTheory.ae_halfLineExpMeasure_iff`,
  `MeasureTheory.aestronglyMeasurable_halfLineExpMeasure_iff`: Bochner integrability, integral
  formula, almost-everywhere equivalence, and `AEStronglyMeasurable` equivalence.
* `MeasureTheory.memLp_two_halfLineExpMeasure_iff_memLp`,
  `MeasureTheory.memLp_two_halfLineExpMeasure_iff`,
  `MeasureTheory.memLp_halfLineExpMeasure_imp_integrableOn_Ioo`,
  `MeasureTheory.memLp_top_imp_memLp_halfLineExpMeasure`: `L²` and `L^p` characterizations and
  local integrability on `(0, T)`.
* `MeasureTheory.quasiMeasurePreserving_mul_left_Ioi`,
  `MeasureTheory.integrableOn_comp_mul_left_Ioi_iff`,
  `MeasureTheory.aestronglyMeasurable_comp_mul_left_Ioi_iff`,
  `MeasureTheory.ae_comp_mul_left_Ioi_iff`, `MeasureTheory.eLpNorm_top_comp_mul_left_Ioi`,
  `MeasureTheory.memLp_two_halfLineExpMeasure_scale_iff`: positive dilation invariance on `(0, ∞)`.

## References

* Edoardo Mainini, Danilo Percivale, *Newton's second law as limit of variational problems*,
  arXiv:2304.15007 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace
open scoped ENNReal Topology

/-- The exponentially weighted measure `e^{-a t} dt` on `(0, ∞)`. -/
def halfLineExpMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))

/-- Definitional expansion of `halfLineExpMeasure`. -/
theorem halfLineExpMeasure_def (a : ℝ) :
    halfLineExpMeasure a =
      (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-a * t))) := by
  rfl

private lemma measurable_exp_ofReal (a : ℝ) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-a * t))) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) volume := by
  simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  rw [h, mul_zero, Real.exp_zero]
  field_simp [ha.ne']

/-- At `a = 0`, `halfLineExpMeasure 0` reduces to Lebesgue measure restricted to `(0, ∞)`. -/
theorem halfLineExpMeasure_zero :
    halfLineExpMeasure 0 = volume.restrict (Ioi 0) := by
  rw [halfLineExpMeasure_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
  exact withDensity_one

/-- For `a > 0`, `halfLineExpMeasure a` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_halfLineExpMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (halfLineExpMeasure a) := by
  refine ⟨?_⟩
  rw [halfLineExpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint := integrableOn_exp_neg_mul_Ioi ha
  have hlt := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [← hlt]
  exact ENNReal.ofReal_lt_top

/-- Total mass of `halfLineExpMeasure a` for `a > 0`. -/
theorem halfLineExpMeasure_univ {a : ℝ} (ha : 0 < a) :
    halfLineExpMeasure a univ = ENNReal.ofReal a⁻¹ := by
  rw [halfLineExpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi ha)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  rw [integral_exp_neg_mul_Ioi ha]

/-- For `a = 0`, `halfLineExpMeasure 0` is not a finite measure. -/
theorem not_isFiniteMeasure_halfLineExpMeasure_zero :
    ¬ IsFiniteMeasure (halfLineExpMeasure 0) := by
  intro h
  have hlt : halfLineExpMeasure 0 univ < ⊤ := h.measure_univ_lt_top
  rw [halfLineExpMeasure_zero, Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
  exact lt_irrefl ⊤ hlt

/-- Bochner integrability with respect to `halfLineExpMeasure a` coincides with weighted Lebesgue
integrability on `(0, ∞)`. -/
theorem integrable_halfLineExpMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {g : ℝ → E} :
    Integrable g (halfLineExpMeasure a) ↔
      IntegrableOn (fun t ↦ Real.exp (-a * t) • g t) (Ioi 0) volume := by
  rw [halfLineExpMeasure_def]
  have h := integrable_withDensity_iff_integrable_smul' (μ := volume.restrict (Ioi 0))
    (measurable_exp_ofReal a) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := g)
  refine h.trans ?_
  have heq : (fun t ↦ (ENNReal.ofReal (Real.exp (-a * t))).toReal • g t) =
      fun t ↦ Real.exp (-a * t) • g t := by
    ext t
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [heq]
  rfl

/-- Bochner integral against `halfLineExpMeasure a` equals the weighted Lebesgue integral on
`(0, ∞)`. -/
theorem integral_halfLineExpMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (g : ℝ → E) :
    ∫ t, g t ∂halfLineExpMeasure a = ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • g t := by
  rw [halfLineExpMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_exp_ofReal a) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Almost everywhere equality with respect to `halfLineExpMeasure a` coincides with almost
everywhere equality on `(0, ∞)` with respect to Lebesgue measure. -/
theorem ae_halfLineExpMeasure_iff {a : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂halfLineExpMeasure a, p t) ↔ ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  rw [halfLineExpMeasure_def, ae_withDensity_iff (measurable_exp_ofReal a)]
  refine ⟨fun h ↦ h.mono fun t ht ↦ ht (by positivity), fun h ↦ h.mono fun t ht _ ↦ ht⟩

/-- `AEStronglyMeasurable` with respect to `halfLineExpMeasure a` agrees with
`AEStronglyMeasurable` on `volume.restrict (Ioi 0)`. -/
theorem aestronglyMeasurable_halfLineExpMeasure_iff {E : Type*} [TopologicalSpace E]
    (a : ℝ) {g : ℝ → E} :
    AEStronglyMeasurable g (halfLineExpMeasure a) ↔
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
  rw [halfLineExpMeasure_def]
  have h1 : (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-a * t))) ≪
      volume.restrict (Ioi 0) :=
    withDensity_absolutelyContinuous _ _
  have h2 : volume.restrict (Ioi 0) ≪
      (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-a * t))) :=
    withDensity_absolutelyContinuous' (measurable_exp_ofReal a).aemeasurable
      (Eventually.of_forall fun t ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  exact ⟨fun hg ↦ hg.mono_ac h2, fun hg ↦ hg.mono_ac h1⟩

private lemma memLp_two_iff_aestronglyMeasurable_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} :
    MemLp f 2 μ ↔ AEStronglyMeasurable f μ ∧ Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  ⟨fun h ↦ ⟨h.aestronglyMeasurable, (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h⟩,
   fun ⟨hm, hi⟩ ↦ (memLp_two_iff_integrable_sq_norm hm).2 hi⟩

/-- `MemLp g 2 (halfLineExpMeasure a)` is equivalent to
`MemLp (fun t ↦ Real.exp (-a * t / 2) • g t) 2 (volume.restrict (Ioi 0))`. -/
theorem memLp_two_halfLineExpMeasure_iff_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) {g : ℝ → E} :
    MemLp g 2 (halfLineExpMeasure a) ↔
      MemLp (fun t ↦ Real.exp (-a * t / 2) • g t) 2 (volume.restrict (Ioi 0)) := by
  have hs : Measurable (fun t : ℝ ↦ Real.exp (-a * t / 2)) := by fun_prop
  have hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) ↔
      AEStronglyMeasurable (fun t ↦ Real.exp (-a * t / 2) • g t)
        (volume.restrict (Ioi 0)) := by
    refine ⟨fun h ↦ hs.aemeasurable.aestronglyMeasurable.smul h, fun h ↦ ?_⟩
    have hinv : AEStronglyMeasurable
        (fun t ↦ (Real.exp (-a * t / 2))⁻¹ • (Real.exp (-a * t / 2) • g t))
        (volume.restrict (Ioi 0)) := hs.inv.aemeasurable.aestronglyMeasurable.smul h
    exact hinv.congr (Eventually.of_forall fun t ↦ inv_smul_smul₀ (Real.exp_ne_zero _) (g t))
  rw [memLp_two_iff_aestronglyMeasurable_sq, memLp_two_iff_aestronglyMeasurable_sq,
    aestronglyMeasurable_halfLineExpMeasure_iff, hm, integrable_halfLineExpMeasure_iff]
  refine and_congr Iff.rfl ?_
  have heq : (fun t ↦ Real.exp (-a * t) • ‖g t‖ ^ 2) =
      fun t ↦ ‖Real.exp (-a * t / 2) • g t‖ ^ 2 := by
    ext t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul,
      smul_eq_mul]
    congr 2
    ring
  rw [heq]
  rfl

/-- For `AEStronglyMeasurable g (volume.restrict (Ioi 0))`, `MemLp g 2 (halfLineExpMeasure a)`
is equivalent to `IntegrableOn (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-a * t)) (Ioi 0) volume`. -/
theorem memLp_two_halfLineExpMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) {g : ℝ → E} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    MemLp g 2 (halfLineExpMeasure a) ↔
      IntegrableOn (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-a * t)) (Ioi 0) volume := by
  rw [memLp_two_iff_aestronglyMeasurable_sq, aestronglyMeasurable_halfLineExpMeasure_iff,
    integrable_halfLineExpMeasure_iff, and_iff_right hg]
  have hmul : (fun t ↦ Real.exp (-a * t) • ‖g t‖ ^ 2) =
      fun t ↦ ‖g t‖ ^ 2 * Real.exp (-a * t) := by
    ext t
    rw [smul_eq_mul, mul_comm]
  rw [hmul]

/-- Any function in `L²(halfLineExpMeasure a)` is locally integrable on `(0, T)` for any
`T : ℝ`. -/
theorem memLp_halfLineExpMeasure_imp_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {g : ℝ → E} (hg : MemLp g 2 (halfLineExpMeasure a))
    (T : ℝ) :
    IntegrableOn g (Ioo 0 T) volume := by
  have hg_w : MemLp (fun t ↦ Real.exp (-a * t / 2) • g t) 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_halfLineExpMeasure_iff_memLp a).1 hg
  have hg_sub : MemLp (fun t ↦ Real.exp (-a * t / 2) • g t) 2 (volume.restrict (Ioo 0 T)) :=
    hg_w.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hfin : Fact ((volume.restrict (Ioo (0 : ℝ) T)) univ < ⊤) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hint_w : IntegrableOn (fun t ↦ Real.exp (-a * t / 2) • g t) (Ioo 0 T) volume :=
    hg_sub.integrable one_le_two
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (a * t / 2)) (Icc 0 T) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).continuousOn
  have hbdd : ContinuousOn (fun t : ℝ ↦ Real.exp (a * t / 2)) (Ioo 0 T) :=
    hcont.mono Ioo_subset_Icc_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hsmul : IntegrableOn (fun t ↦ Real.exp (a * t / 2) • (Real.exp (-a * t / 2) • g t))
      (Ioo 0 T) volume := by
    refine (hint_w.norm.const_mul (max M 0)).mono'
      ((hbdd.aestronglyMeasurable measurableSet_Ioo).smul hint_w.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0))
      (norm_nonneg _)
  refine hsmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [smul_smul, ← Real.exp_add, show a * t / 2 + -a * t / 2 = 0 by ring, Real.exp_zero, one_smul]

/-- The `L^∞` seminorm against `halfLineExpMeasure a` equals the `L^∞` seminorm on `(0, ∞)`
with respect to Lebesgue measure. -/
theorem eLpNorm_top_halfLineExpMeasure {E : Type*} [NormedAddCommGroup E] (a : ℝ) (g : ℝ → E) :
    eLpNorm g ∞ (halfLineExpMeasure a) = eLpNorm g ∞ (volume.restrict (Ioi 0)) := by
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))
  · have hga : AEStronglyMeasurable g (halfLineExpMeasure a) :=
      (aestronglyMeasurable_halfLineExpMeasure_iff a).2 hg
    rw [eLpNorm_exponent_top hga, eLpNorm_exponent_top hg]
    simp only [eLpNormEssSup]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [(ae_halfLineExpMeasure_iff (a := a)).2
        (ae_le_essSup (μ := volume.restrict (Ioi 0)) (f := fun t ↦ ‖g t‖ₑ))] with t ht
      exact ht
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [(ae_halfLineExpMeasure_iff (a := a)).1
        (ae_le_essSup (μ := halfLineExpMeasure a) (f := fun t ↦ ‖g t‖ₑ))] with t ht
      exact ht
  · have hga : ¬ AEStronglyMeasurable g (halfLineExpMeasure a) := by
      rwa [aestronglyMeasurable_halfLineExpMeasure_iff]
    rw [eLpNorm_of_not_aestronglyMeasurable hga, eLpNorm_of_not_aestronglyMeasurable hg]

/-- For `a > 0`, every function in `L^∞((0, ∞))` belongs to `L^p(halfLineExpMeasure a)` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_top_imp_memLp_halfLineExpMeasure {E : Type*} [NormedAddCommGroup E] {a : ℝ}
    (ha : 0 < a) {p : ℝ≥0∞} {g : ℝ → E} (hg : MemLp g ∞ (volume.restrict (Ioi 0))) :
    MemLp g p (halfLineExpMeasure a) := by
  have hfin : IsFiniteMeasure (halfLineExpMeasure a) := isFiniteMeasure_halfLineExpMeasure ha
  have hg_top : MemLp g ∞ (halfLineExpMeasure a) := by
    rw [MemLp, inhmgELpNorm_eq_eLpNorm le_top, eLpNorm_top_halfLineExpMeasure]
    exact hg.eLpNorm_lt_top
  exact hg_top.mono_exponent le_top

/-- For `b > 0`, `t ↦ b * t` is quasi-measure-preserving on `(Ioi 0, volume)`. -/
theorem quasiMeasurePreserving_mul_left_Ioi {b : ℝ} (hb : 0 < b) :
    QuasiMeasurePreserving (fun t : ℝ ↦ b * t)
      (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0)) := by
  refine ⟨(measurable_const_mul b).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply (measurable_const_mul b) hs,
    Measure.restrict_apply (measurable_const_mul b hs)]
  have hpre : (fun t : ℝ ↦ b * t) ⁻¹' s ∩ Ioi 0 = (fun t : ℝ ↦ b * t) ⁻¹' (s ∩ Ioi 0) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left hb]
  rw [hpre, Real.volume_preimage_mul_left hb.ne', h0, mul_zero]

/-- Scaling `t ↦ b * t` (`b > 0`) preserves `IntegrableOn` over `Ioi 0`. -/
theorem integrableOn_comp_mul_left_Ioi_iff {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t ↦ g (b * t)) (Ioi 0) volume ↔ IntegrableOn g (Ioi 0) volume := by
  have h1 : IntegrableOn (fun t ↦ g (b * t)) (Ioi 0) volume ↔
      Integrable (fun t ↦ (Ioi (0 : ℝ)).indicator g (b * t)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine integrable_congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have hbt : 0 < b * t := mul_pos hb ht
      simp [Set.indicator_of_mem, mem_Ioi.mpr ht, mem_Ioi.mpr hbt]
    · have hbt : ¬ 0 < b * t := fun h ↦ ht (pos_of_mul_pos_right h hb.le)
      simp [Set.indicator_of_notMem, mem_Ioi.not.mpr ht, mem_Ioi.not.mpr hbt]
  have h2 : IntegrableOn g (Ioi 0) volume ↔ Integrable ((Ioi (0 : ℝ)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioi).symm
  rw [h1, h2]
  exact integrable_comp_mul_left_iff ((Ioi (0 : ℝ)).indicator g) hb.ne'

/-- Scaling `t ↦ b * t` (`b > 0`) preserves `AEStronglyMeasurable` over `Ioi 0`. -/
theorem aestronglyMeasurable_comp_mul_left_Ioi_iff {E : Type*} [TopologicalSpace E]
    {g : ℝ → E} {b : ℝ} (hb : 0 < b) :
    AEStronglyMeasurable (fun t ↦ g (b * t)) (volume.restrict (Ioi 0)) ↔
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_Ioi hb)⟩
  have hc := h.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr hb))
  refine hc.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_inv_cancel_left₀ hb.ne']

/-- Scaling `t ↦ b * t` (`b > 0`) preserves `∀ᵐ t ∂volume.restrict (Ioi 0), p t`. -/
theorem ae_comp_mul_left_Ioi_iff {p : ℝ → Prop} {b : ℝ} (hb : 0 < b) :
    (∀ᵐ t ∂volume.restrict (Ioi 0), p (b * t)) ↔ ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  refine ⟨fun h ↦ ?_, fun h ↦ (quasiMeasurePreserving_mul_left_Ioi hb).ae h⟩
  have h' := (quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr hb)).ae h
  filter_upwards [h'] with t ht
  rwa [mul_inv_cancel_left₀ hb.ne'] at ht

/-- For `b > 0`, `‖g (b * ·)‖_{L^∞(0, ∞)} = ‖g‖_{L^∞(0, ∞)}`. -/
theorem eLpNorm_top_comp_mul_left_Ioi {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) {b : ℝ} (hb : 0 < b) :
    eLpNorm (fun t ↦ g (b * t)) ∞ (volume.restrict (Ioi 0)) =
      eLpNorm g ∞ (volume.restrict (Ioi 0)) := by
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))
  · have hgb : AEStronglyMeasurable (fun t ↦ g (b * t)) (volume.restrict (Ioi 0)) :=
      (aestronglyMeasurable_comp_mul_left_Ioi_iff hb).2 hg
    rw [eLpNorm_exponent_top hgb, eLpNorm_exponent_top hg]
    simp only [eLpNormEssSup]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards
        [(ae_comp_mul_left_Ioi_iff hb).2 (ae_le_essSup (f := fun t ↦ ‖g t‖ₑ))] with t ht
      exact ht
    · refine essSup_le_of_ae_le _ ?_
      have h := (ae_comp_mul_left_Ioi_iff (p := fun s ↦ ‖g s‖ₑ ≤
        essSup (fun t ↦ ‖g (b * t)‖ₑ) (volume.restrict (Ioi 0))) hb).1
        (ae_le_essSup (μ := volume.restrict (Ioi 0)) (f := fun t ↦ ‖g (b * t)‖ₑ))
      filter_upwards [h] with t ht
      exact ht
  · have hgb : ¬ AEStronglyMeasurable (fun t ↦ g (b * t)) (volume.restrict (Ioi 0)) := by
      rwa [aestronglyMeasurable_comp_mul_left_Ioi_iff hb]
    rw [eLpNorm_of_not_aestronglyMeasurable hgb, eLpNorm_of_not_aestronglyMeasurable hg]

/-- For `b > 0`, `g (b * ·) ∈ L²(halfLineExpMeasure (a * b))` iff `g ∈ L²(halfLineExpMeasure a)`.
-/
theorem memLp_two_halfLineExpMeasure_scale_iff {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) {a b : ℝ} (hb : 0 < b) :
    MemLp (fun t ↦ g (b * t)) 2 (halfLineExpMeasure (a * b)) ↔
      MemLp g 2 (halfLineExpMeasure a) := by
  rw [memLp_two_iff_aestronglyMeasurable_sq, memLp_two_iff_aestronglyMeasurable_sq,
    aestronglyMeasurable_halfLineExpMeasure_iff (a * b),
    aestronglyMeasurable_halfLineExpMeasure_iff a,
    aestronglyMeasurable_comp_mul_left_Ioi_iff hb, integrable_halfLineExpMeasure_iff,
    integrable_halfLineExpMeasure_iff]
  refine and_congr Iff.rfl ?_
  have heq : (fun t : ℝ ↦ Real.exp (-(a * b) * t) • ‖g (b * t)‖ ^ 2) =
      fun t : ℝ ↦ Real.exp (-a * (b * t)) • ‖g (b * t)‖ ^ 2 := by
    ext t
    ring_nf
  rw [heq]
  exact integrableOn_comp_mul_left_Ioi_iff (fun t ↦ Real.exp (-a * t) • ‖g t‖ ^ 2) hb

/-- Non-vacuity witness: for `a > 0`, the constant function `1` belongs to
`L²(halfLineExpMeasure a)`. -/
theorem memLp_two_halfLineExpMeasure_const_one {a : ℝ} (ha : 0 < a) :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (halfLineExpMeasure a) := by
  have hfin : IsFiniteMeasure (halfLineExpMeasure a) := isFiniteMeasure_halfLineExpMeasure ha
  exact memLp_const (1 : ℝ)

/-- Sharpness witness: at `a = 0`, the constant function `1` does not belong to
`L²(halfLineExpMeasure 0)`. -/
theorem not_memLp_two_halfLineExpMeasure_zero_const_one :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (halfLineExpMeasure 0) := by
  intro h
  rcases (memLp_const_iff (p := (2 : ℝ≥0∞)) (by norm_num)).1 h with h0 | htop
  · exact one_ne_zero h0
  · exact not_isFiniteMeasure_halfLineExpMeasure_zero ⟨htop⟩

end MeasureTheory
