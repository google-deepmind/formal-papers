module

public import PaperLib.Analysis.CompletelyMonotone.HarmonicKernel
public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Kernel

/-!
# Subordinator Potential Measures and Berg–Durán Reciprocity

This module constructs the subordinator potential measure of a Bernstein function on `ℝ≥0` and
`unitInterval`, establishes the Berg–Durán harmonic reciprocal measure for finite Borel measures on
`[0, 1]`, and proves the Berg–Durán reciprocity theorems on completely monotone sequences and on
the closed complex right half-plane:

1. **Subordinator potential measure**: `HarmonicMoment.measurable_subordinatorMeasure` and
   `HarmonicMoment.bernsteinPotentialMeasure` (mixing `subordinatorMeasure f t` against
   `TauCeti.nnvolume`), `HarmonicMoment.lintegral_bernsteinPotentialMeasure`, Laplace representation
   `HarmonicMoment.representsLaplaceOnIoi_bernsteinPotentialMeasure` of `(f s)⁻¹` on `(0, ∞)` when
   `∀ s > 0, 0 < f s`, and pushforward `HarmonicMoment.unitIntervalPotentialMeasure` along
   `HarmonicMoment.expNegUnitInterval` with Mellin moment formula `∫ t, (t : ℝ) ^ s ∂_ = (f s)⁻¹`.
2. **Berg–Durán harmonic reciprocal measure**: `HarmonicMoment.harmonicReciprocalMeasure ν` (equal
   to `0` when `ν = 0`, and density `(t : ℝ)` against
   `unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)` otherwise), with finiteness and
   total mass `(ν.real Set.univ)⁻¹`, zero origin mass `harmonicReciprocalMeasure ν {0} = 0`,
   Mellin moments `(harmonicBernsteinTransform ν (s + 1))⁻¹` for `s ≥ 0`, and Hausdorff
   representation of `(∑ k ∈ Finset.range (n + 1), ∫ t, t ^ k ∂ν)⁻¹` (and of
   `n ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹` for completely monotone sequences `a`).
3. **Right-half-plane reciprocity identity**: for every nonzero finite Borel measure `ν` on
   `unitInterval` and every `z : ℂ` with `0 ≤ z.re`,
   `harmonicMomentTransform ν z * ∫ t, (t : ℂ) ^ z ∂(harmonicReciprocalMeasure ν) = 1`,
   proved on `{z : ℂ | 0 < z.re}` by holomorphicity and the identity theorem, then extended to
   `{z : ℂ | 0 ≤ z.re}` by dominated convergence along `z + 1 / (n + 1)`.
4. **Positive and negative witnesses**: `harmonicReciprocalMeasure (Measure.dirac 1) = volume`,
   `harmonicReciprocalMeasure (Measure.dirac 0) = Measure.dirac 1`,
   `harmonicReciprocalMeasure 0 = 0`, failure of reciprocity at `ν = 0`, and boundary discontinuity
   of `harmonicBernsteinKernel 0`.

## Main declarations

* `HarmonicMoment.expNegUnitInterval`, `HarmonicMoment.measurable_subordinatorMeasure`,
  `HarmonicMoment.measurable_subordinatorMeasure_apply`,
  `HarmonicMoment.bernsteinPotentialMeasure`,
  `HarmonicMoment.lintegral_bernsteinPotentialMeasure`,
  `HarmonicMoment.representsLaplaceOnIoi_bernsteinPotentialMeasure`,
  `HarmonicMoment.unitIntervalPotentialMeasure`,
  `HarmonicMoment.unitIntervalPotentialMeasure_singleton_zero`,
  `HarmonicMoment.integral_rpow_unitIntervalPotentialMeasure`
* `HarmonicMoment.harmonicReciprocalMeasure`,
  `HarmonicMoment.isFiniteMeasure_harmonicReciprocalMeasure`,
  `HarmonicMoment.harmonicReciprocalMeasure_real_univ`,
  `HarmonicMoment.harmonicReciprocalMeasure_singleton_zero`,
  `HarmonicMoment.integral_rpow_harmonicReciprocalMeasure`,
  `HarmonicMoment.representsHausdorffMoment_harmonicReciprocalMeasure`,
  `HarmonicMoment.isCompletelyMonotoneSeq_inv_sum_range_of_isCompletelyMonotoneSeq`
* `HarmonicMoment.integrable_cpow_harmonicReciprocalMeasure`,
  `HarmonicMoment.differentiableOn_integral_cpow_harmonicReciprocalMeasure`,
  `HarmonicMoment.harmonicMomentTransform_mul_integral_cpow_harmonicReciprocalMeasure`
* `HarmonicMoment.harmonicReciprocalMeasure_dirac_one`,
  `HarmonicMoment.harmonicReciprocalMeasure_dirac_zero`,
  `HarmonicMoment.harmonicReciprocalMeasure_zero`,
  `HarmonicMoment.not_harmonicMomentTransform_mul_zero_eq_one`,
  `HarmonicMoment.not_continuousAt_harmonicBernsteinKernel_zero`,
  `HarmonicMoment.harmonicReciprocalMeasure_dirac_one_ne_dirac_one`

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal unitInterval

namespace HarmonicMoment

/-! ### 1. Subordinator potential measure on `ℝ≥0` and `unitInterval` -/

/-- The exponential embedding `u ↦ exp (-u)` from `ℝ≥0` into `unitInterval`. -/
def expNegUnitInterval (u : ℝ≥0) : unitInterval :=
  ⟨Real.exp (-(u : ℝ)), Real.exp_nonneg _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg)⟩

/-- Definitional unfolding of `expNegUnitInterval`. -/
theorem expNegUnitInterval_def (u : ℝ≥0) :
    expNegUnitInterval u =
      ⟨Real.exp (-(u : ℝ)), Real.exp_nonneg _,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg)⟩ := by
  rfl

/-- Real value of `expNegUnitInterval u`. -/
@[simp, grind =]
theorem coe_expNegUnitInterval (u : ℝ≥0) :
    (expNegUnitInterval u : ℝ) = Real.exp (-(u : ℝ)) := by
  rfl

/-- The exponential embedding `expNegUnitInterval` is continuous. -/
@[fun_prop]
theorem continuous_expNegUnitInterval : Continuous expNegUnitInterval :=
  Continuous.subtype_mk (by fun_prop) _

/-- The exponential embedding `expNegUnitInterval` is Borel-measurable. -/
@[fun_prop]
theorem measurable_expNegUnitInterval : Measurable expNegUnitInterval :=
  continuous_expNegUnitInterval.measurable

/-- For every Bernstein function `f`, the subordinator family `t ↦ subordinatorMeasure f t` is
measurable for the Giry σ-algebra on `Measure ℝ≥0`. -/
theorem measurable_subordinatorMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f) :
    Measurable (subordinatorMeasure f) := by
  let F : ℝ≥0 → ℝ → ℝ := fun t s ↦ Real.exp (-((t : ℝ) * f s))
  have hcm : ∀ t : ℝ≥0, IsContinuousCompletelyMonotoneOnIoi (F t) := fun t ↦ by
    simpa only [F, neg_mul] using hf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul t.coe_nonneg
  have hmeas : ∀ n : ℕ, Measurable fun t : ℝ≥0 ↦ F t (n : ℝ) := fun n ↦
    (Real.continuous_exp.comp
      ((NNReal.continuous_coe.mul continuous_const).neg)).measurable
  have hbm := measurable_bernsteinMeasure hcm hmeas
  have heq : subordinatorMeasure f = fun t : ℝ≥0 ↦ bernsteinMeasure (F t) :=
    funext fun t ↦ subordinatorMeasure_def f t
  rwa [heq]

/-- For every Bernstein function `f` and measurable set `s : Set ℝ≥0`, the evaluation map
`t ↦ subordinatorMeasure f t s` is measurable on `ℝ≥0`. -/
theorem measurable_subordinatorMeasure_apply {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun t : ℝ≥0 ↦ subordinatorMeasure f t s) :=
  (Measure.measurable_coe hs).comp (measurable_subordinatorMeasure hf)

/-- The **subordinator potential measure** `U_f = ∫₀^∞ η_t^f dt` on `ℝ≥0` attached to a
Bernstein function `f`, defined as `TauCeti.nnvolume.bind (subordinatorMeasure f)` when
`IsBernsteinFunction f` holds and `0` otherwise. -/
def bernsteinPotentialMeasure (f : ℝ → ℝ) : Measure ℝ≥0 := by
  classical
  exact if IsBernsteinFunction f then nnvolume.bind (subordinatorMeasure f) else 0

/-- Definitional unfolding of `bernsteinPotentialMeasure`. -/
theorem bernsteinPotentialMeasure_def (f : ℝ → ℝ) :
    bernsteinPotentialMeasure f =
      by classical exact if IsBernsteinFunction f then
        nnvolume.bind (subordinatorMeasure f) else 0 := by
  rfl

/-- Outside the cone of Bernstein functions, `bernsteinPotentialMeasure f` is `0`. -/
theorem bernsteinPotentialMeasure_eq_zero_of_not {f : ℝ → ℝ} (hf : ¬ IsBernsteinFunction f) :
    bernsteinPotentialMeasure f = 0 := by
  classical
  rw [bernsteinPotentialMeasure_def, ite_eq_right hf]

/-- Set-evaluation formula for `bernsteinPotentialMeasure f` on measurable sets when `f` is a
Bernstein function. -/
theorem bernsteinPotentialMeasure_apply {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    bernsteinPotentialMeasure f s = ∫⁻ t : ℝ≥0, subordinatorMeasure f t s ∂nnvolume := by
  classical
  rw [bernsteinPotentialMeasure_def, ite_eq_left hf,
    Measure.bind_apply hs (measurable_subordinatorMeasure hf).aemeasurable]

/-- Disintegration formula for `lintegral` against `bernsteinPotentialMeasure f` (`AEMeasurable`
version). -/
theorem lintegral_bernsteinPotentialMeasure₀ {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {g : ℝ≥0 → ℝ≥0∞} (hg : AEMeasurable g (bernsteinPotentialMeasure f)) :
    ∫⁻ u : ℝ≥0, g u ∂(bernsteinPotentialMeasure f) =
      ∫⁻ t : ℝ≥0, ∫⁻ u : ℝ≥0, g u ∂(subordinatorMeasure f t) ∂nnvolume := by
  classical
  have hbind : bernsteinPotentialMeasure f = nnvolume.bind (subordinatorMeasure f) := by
    rw [bernsteinPotentialMeasure_def, ite_eq_left hf]
  rw [hbind] at hg ⊢
  exact Measure.lintegral_bind (measurable_subordinatorMeasure hf).aemeasurable hg

/-- Disintegration formula for `lintegral` against `bernsteinPotentialMeasure f`. -/
theorem lintegral_bernsteinPotentialMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : ℝ≥0, g u ∂(bernsteinPotentialMeasure f) =
      ∫⁻ t : ℝ≥0, ∫⁻ u : ℝ≥0, g u ∂(subordinatorMeasure f t) ∂nnvolume :=
  lintegral_bernsteinPotentialMeasure₀ hf hg.aemeasurable

private lemma lintegral_Ioi_exp_neg_mul_eq_ofReal_inv {c : ℝ} (hc : 0 < c) :
    ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-(c * r))) = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-(c * r))) (Ioi 0) volume := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [show c⁻¹ = ∫ r : ℝ in Ioi 0, Real.exp (-(c * r)) by rw [h]; ring]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm

/-- **Laplace representation of the potential measure.** For any Bernstein function `f` strictly
positive on `(0, ∞)`, `bernsteinPotentialMeasure f` represents `s ↦ (f s)⁻¹` on `(0, ∞)` via the
Laplace transform. -/
theorem representsLaplaceOnIoi_bernsteinPotentialMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    (hpos : ∀ s : ℝ, 0 < s → 0 < f s) :
    RepresentsLaplaceOnIoi (bernsteinPotentialMeasure f) (fun s : ℝ ↦ (f s)⁻¹) := by
  have hlin : ∀ s : ℝ, 0 < s →
      ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂(bernsteinPotentialMeasure f) =
        ENNReal.ofReal (f s)⁻¹ := fun s hs ↦ by
    rw [lintegral_bernsteinPotentialMeasure hf
      (by fun_prop : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))))]
    have hinner : ∀ t : ℝ≥0,
        (∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂(subordinatorMeasure f t)) =
          ENNReal.ofReal (Real.exp (-((t : ℝ) * f s))) := fun t ↦ by
      have hlap := (hf.representsLaplace_subordinatorMeasure t).laplaceTransformENN_eq s.toNNReal
      rw [laplaceTransformENN_apply] at hlap
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
      simp only [hcoe, neg_mul] at hlap ⊢
      exact hlap
    simp_rw [hinner]
    have hmap : ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-((t : ℝ) * f s))) ∂nnvolume =
        ∫⁻ x : ℝ in Ici 0, ENNReal.ofReal (Real.exp (-(f s * x))) := by
      rw [← map_coe_nnvolume,
        lintegral_map
          (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(f s * x))))
          NNReal.continuous_coe.measurable]
      refine lintegral_congr fun t ↦ ?_
      rw [mul_comm]
    rw [hmap, ← restrict_Ioi_eq_restrict_Ici]
    exact lintegral_Ioi_exp_neg_mul_eq_ofReal_inv (hpos s hs)
  rw [representsLaplaceOnIoi_iff]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine ⟨(continuous_exp_neg_mul s).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le), hlin s hs]
    exact ENNReal.ofReal_lt_top
  · rw [laplaceTransform_apply,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
        (continuous_exp_neg_mul s).aestronglyMeasurable,
      hlin s hs, ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos s hs).le)]

/-- Pushforward of `bernsteinPotentialMeasure f` to `unitInterval` along `t ↦ exp (-t)`. -/
def unitIntervalPotentialMeasure (f : ℝ → ℝ) : Measure unitInterval :=
  (bernsteinPotentialMeasure f).map expNegUnitInterval

/-- Definitional unfolding of `unitIntervalPotentialMeasure`. -/
theorem unitIntervalPotentialMeasure_def (f : ℝ → ℝ) :
    unitIntervalPotentialMeasure f = (bernsteinPotentialMeasure f).map expNegUnitInterval := by
  rfl

/-- `unitIntervalPotentialMeasure f` assigns measure zero to `{0}`. -/
@[simp, grind =]
theorem unitIntervalPotentialMeasure_singleton_zero (f : ℝ → ℝ) :
    unitIntervalPotentialMeasure f {(0 : unitInterval)} = 0 := by
  rw [unitIntervalPotentialMeasure_def,
    Measure.map_apply measurable_expNegUnitInterval (measurableSet_singleton 0)]
  have hpre : expNegUnitInterval ⁻¹' {(0 : unitInterval)} = ∅ := by
    ext u
    simp [Subtype.ext_iff, (Real.exp_pos _).ne']
  simp [hpre]

/-- For `s > 0`, `t ↦ (t : ℝ) ^ s` is integrable against `unitIntervalPotentialMeasure f` when
`f` is a Bernstein function strictly positive on `(0, ∞)`. -/
theorem integrable_rpow_unitIntervalPotentialMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    (hpos : ∀ s : ℝ, 0 < s → 0 < f s) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : unitInterval ↦ (t : ℝ) ^ s) (unitIntervalPotentialMeasure f) := by
  rw [unitIntervalPotentialMeasure_def, integrable_map_measure
    (by fun_prop : AEStronglyMeasurable (fun t : unitInterval ↦ (t : ℝ) ^ s) _)
    measurable_expNegUnitInterval.aemeasurable]
  have heq : (fun u : ℝ≥0 ↦ (expNegUnitInterval u : ℝ) ^ s) =
      fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ))) := by
    ext u
    rw [coe_expNegUnitInterval, ← Real.exp_mul]
    congr 1; ring
  rw [Function.comp_def]
  simp_rw [heq]
  exact (representsLaplaceOnIoi_bernsteinPotentialMeasure hf hpos).integrable hs

/-- **Mellin moment formula for `unitIntervalPotentialMeasure f`**: for `s > 0`,
`∫ t : unitInterval, (t : ℝ) ^ s ∂(unitIntervalPotentialMeasure f) = (f s)⁻¹`. -/
theorem integral_rpow_unitIntervalPotentialMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    (hpos : ∀ s : ℝ, 0 < s → 0 < f s) {s : ℝ} (hs : 0 < s) :
    ∫ t : unitInterval, (t : ℝ) ^ s ∂(unitIntervalPotentialMeasure f) = (f s)⁻¹ := by
  rw [unitIntervalPotentialMeasure_def, integral_map measurable_expNegUnitInterval.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun t : unitInterval ↦ (t : ℝ) ^ s) _)]
  have heq : (fun u : ℝ≥0 ↦ (expNegUnitInterval u : ℝ) ^ s) =
      fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ))) := by
    ext u
    rw [coe_expNegUnitInterval, ← Real.exp_mul]
    congr 1; ring
  simp_rw [heq]
  rw [← laplaceTransform_apply,
    ← (representsLaplaceOnIoi_bernsteinPotentialMeasure hf hpos).eq_laplaceTransform hs]

/-! ### 2. Berg–Durán harmonic reciprocal measure -/

/-- The **Berg–Durán harmonic reciprocal measure** associated to a Borel measure `ν` on
`unitInterval`: equal to `0` when `ν = 0`, and otherwise obtained by weighting
`unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)` by the coordinate `t ↦ (t : ℝ)`. -/
def harmonicReciprocalMeasure (ν : Measure unitInterval) : Measure unitInterval := by
  classical
  exact if ν = 0 then 0 else
    (unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)).withDensity
      (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ))

/-- Definitional unfolding of `harmonicReciprocalMeasure`. -/
theorem harmonicReciprocalMeasure_def (ν : Measure unitInterval) :
    harmonicReciprocalMeasure ν =
      by classical exact (if ν = 0 then 0 else
        (unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)).withDensity
          (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ))) := by
  rfl

/-- The Berg–Durán reciprocal measure of the zero measure is `0`. -/
@[simp, grind =]
theorem harmonicReciprocalMeasure_zero :
    harmonicReciprocalMeasure 0 = 0 := by
  classical
  rw [harmonicReciprocalMeasure_def, ite_eq_left rfl]

/-- Every Berg–Durán reciprocal measure assigns measure zero to `{0}`. -/
@[simp, grind =]
theorem harmonicReciprocalMeasure_singleton_zero (ν : Measure unitInterval) :
    harmonicReciprocalMeasure ν {(0 : unitInterval)} = 0 := by
  classical
  rw [harmonicReciprocalMeasure_def]
  split_ifs with hν
  · simp
  · rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
      unitIntervalPotentialMeasure_singleton_zero, zero_smul, lintegral_zero_measure]

/-- The total `ℝ≥0∞`-mass of `harmonicReciprocalMeasure ν` equals
`ENNReal.ofReal (ν.real Set.univ)⁻¹`. -/
theorem harmonicReciprocalMeasure_univ (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    harmonicReciprocalMeasure ν Set.univ = ENNReal.ofReal (ν.real Set.univ)⁻¹ := by
  classical
  rw [harmonicReciprocalMeasure_def]
  split_ifs with hν
  · subst hν; simp
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hbf := isBernsteinFunction_harmonicBernsteinTransform ν
    have hpos : ∀ s : ℝ, 0 < s → 0 < harmonicBernsteinTransform ν s :=
      fun _ hs ↦ harmonicBernsteinTransform_pos ν hν hs
    have hint := integrable_rpow_unitIntervalPotentialMeasure hbf hpos one_pos
    have hval := integral_rpow_unitIntervalPotentialMeasure hbf hpos one_pos
    simp only [Real.rpow_one] at hint hval
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t ↦ t.property.1), hval,
      harmonicBernsteinTransform_one]

/-- The total real mass of `harmonicReciprocalMeasure ν` equals `(ν.real Set.univ)⁻¹`. -/
theorem harmonicReciprocalMeasure_real_univ (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    (harmonicReciprocalMeasure ν).real Set.univ = (ν.real Set.univ)⁻¹ := by
  rw [measureReal_def, harmonicReciprocalMeasure_univ ν,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg)]

/-- For every finite Borel measure `ν` on `unitInterval`, `harmonicReciprocalMeasure ν` is a
finite measure. -/
instance isFiniteMeasure_harmonicReciprocalMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] : IsFiniteMeasure (harmonicReciprocalMeasure ν) :=
  ⟨by rw [harmonicReciprocalMeasure_univ ν]; exact ENNReal.ofReal_lt_top⟩

/-- **Real Mellin moment formula for `harmonicReciprocalMeasure ν`**: for any nonzero finite Borel
measure `ν` on `unitInterval` and every `s ≥ 0` (including `s = 0`),
`∫ t, (t : ℝ) ^ s ∂(harmonicReciprocalMeasure ν) = (harmonicBernsteinTransform ν (s + 1))⁻¹`. -/
theorem integral_rpow_harmonicReciprocalMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t : unitInterval, (t : ℝ) ^ s ∂(harmonicReciprocalMeasure ν) =
      (harmonicBernsteinTransform ν (s + 1))⁻¹ := by
  classical
  have hdef : harmonicReciprocalMeasure ν =
      (unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)).withDensity
        (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) := by
    rw [harmonicReciprocalMeasure_def, ite_eq_right hν]
  have hw_meas : Measurable (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) :=
    ENNReal.measurable_ofReal.comp measurable_subtypeVal
  rw [hdef, integral_withDensity_eq_integral_toReal_smul hw_meas
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : unitInterval ↦
        (ENNReal.ofReal (t : ℝ)).toReal • (t : ℝ) ^ s) =
      fun t : unitInterval ↦ (t : ℝ) ^ (s + 1) := by
    ext t
    rw [ENNReal.toReal_ofReal t.property.1, smul_eq_mul]
    rcases eq_or_lt_of_le t.property.1 with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + s ≠ 0), add_comm 1 s]
  rw [hcongr]
  exact integral_rpow_unitIntervalPotentialMeasure
    (isBernsteinFunction_harmonicBernsteinTransform ν)
    (fun _ hr ↦ harmonicBernsteinTransform_pos ν hν hr) (by linarith)

/-- **Berg–Durán Hausdorff moment representation**: for any nonzero finite Borel measure `ν` on
`unitInterval`, `harmonicReciprocalMeasure ν` represents the sequence
`n ↦ (∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)⁻¹`. -/
theorem representsHausdorffMoment_harmonicReciprocalMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    RepresentsHausdorffMoment (harmonicReciprocalMeasure ν)
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)⁻¹) := by
  refine representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
  have hpow : (fun t : unitInterval ↦ (t : ℝ) ^ n) =
      fun t : unitInterval ↦ (t : ℝ) ^ (n : ℝ) := by
    ext t; rw [Real.rpow_natCast]
  rw [hpow, integral_rpow_harmonicReciprocalMeasure ν hν (Nat.cast_nonneg n),
    harmonicBernsteinTransform_natCast_add_one ν n]

/-- For every completely monotone sequence `a : ℕ → ℝ`,
`harmonicReciprocalMeasure (hausdorffMeasure a)` represents the harmonic reciprocal sequence
`n ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹` on `unitInterval`. -/
theorem representsHausdorffMoment_harmonicReciprocalMeasure_hausdorffMeasure {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) :
    RepresentsHausdorffMoment (harmonicReciprocalMeasure (hausdorffMeasure a))
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹) := by
  by_cases hμ : hausdorffMeasure a = 0
  · have ha0 : a 0 = 0 := by
      have h := hausdorffMeasure_real_univ ha
      rw [hμ] at h
      simpa using h.symm
    have hzero : ∀ n : ℕ, a n = 0 := fun n ↦
      le_antisymm ((ha.apply_le_zero n).trans_eq ha0) (ha.nonneg n)
    have hseq : (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹) = 0 := by
      ext n; simp [hzero]
    rw [hμ, harmonicReciprocalMeasure_zero, hseq]
    exact RepresentsHausdorffMoment.zero
  · have hrep := representsHausdorffMoment_harmonicReciprocalMeasure (hausdorffMeasure a) hμ
    refine representsHausdorffMoment_iff.mpr ⟨hrep.isFiniteMeasure, fun n ↦ ?_⟩
    rw [hrep.integral_pow_eq n]
    simp_rw [integral_pow_hausdorffMeasure ha]

/-- **Berg–Durán sequence theorem**: if `a : ℕ → ℝ` is completely monotone, then its harmonic
reciprocal sequence `n ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹` is also completely monotone. -/
theorem isCompletelyMonotoneSeq_inv_sum_range_of_isCompletelyMonotoneSeq {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) :
    IsCompletelyMonotoneSeq (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹) :=
  (representsHausdorffMoment_harmonicReciprocalMeasure_hausdorffMeasure ha).isCompletelyMonotoneSeq

/-! ### 3. Right-half-plane reciprocity identity -/

private lemma norm_ofReal_cpow_le_one {t : unitInterval} {z : ℂ} (hz : 0 ≤ z.re) :
    ‖((t : ℝ) : ℂ) ^ z‖ ≤ 1 := by
  rcases eq_or_lt_of_le t.property.1 with h0 | ht_pos
  · rw [← h0, Complex.ofReal_zero]
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp [Complex.zero_cpow hz0]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos z]
    exact Real.rpow_le_one ht_pos.le t.property.2 hz

/-- For any finite Borel measure `ν` on `unitInterval` and `z : ℂ` with `0 ≤ z.re`,
`t ↦ (t : ℂ) ^ z` is integrable against `harmonicReciprocalMeasure ν`. -/
theorem integrable_cpow_harmonicReciprocalMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun t : unitInterval ↦ ((t : ℝ) : ℂ) ^ z) (harmonicReciprocalMeasure ν) := by
  have hmeas : Measurable (fun t : unitInterval ↦ ((t : ℝ) : ℂ) ^ z) :=
    (Complex.continuous_ofReal.measurable.comp measurable_subtypeVal).pow_const z
  exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun _ ↦ norm_ofReal_cpow_le_one hz)

private lemma ae_pos_harmonicReciprocalMeasure (ν : Measure unitInterval) :
    ∀ᵐ t : unitInterval ∂(harmonicReciprocalMeasure ν), 0 < (t : ℝ) := by
  have hnull : ∀ᵐ t : unitInterval ∂(harmonicReciprocalMeasure ν), t ≠ 0 :=
    ae_iff.mpr (by simp)
  refine hnull.mono fun t ht ↦ ?_
  exact lt_of_le_of_ne t.property.1 (Subtype.coe_injective.ne ht).symm

/-- Holomorphicity of `z ↦ ∫ t : unitInterval, (t : ℂ) ^ z ∂(harmonicReciprocalMeasure ν)` on
the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_integral_cpow_harmonicReciprocalMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂(harmonicReciprocalMeasure ν))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let δ : ℝ := z₀.re / 2
  have hδ_pos : 0 < δ := half_pos hz₀_pos
  have hball_re : ∀ w ∈ Metric.ball z₀ δ, δ ≤ w.re := fun w hw ↦ by
    have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have hlt : ‖w - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    dsimp [δ] at hlt ⊢
    linarith [(abs_le.mp (hre.trans hlt.le)).1]
  let F' : ℂ → unitInterval → ℂ := fun w t ↦ ((t : ℝ) : ℂ) ^ w * Complex.log ((t : ℝ) : ℂ)
  have hF'_meas : Measurable (F' z₀) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_subtypeVal).pow_const z₀).mul
      (Complex.measurable_log.comp
        (Complex.continuous_ofReal.measurable.comp measurable_subtypeVal))
  have hbound : ∀ᵐ t : unitInterval ∂(harmonicReciprocalMeasure ν), ∀ w ∈ Metric.ball z₀ δ,
      ‖F' w t‖ ≤ δ⁻¹ := by
    refine (ae_pos_harmonicReciprocalMeasure ν).mono fun t ht_pos w hw ↦ ?_
    have hw_ge : δ ≤ w.re := hball_re w hw
    have hlog_neg : Real.log (t : ℝ) ≤ 0 := Real.log_nonpos ht_pos.le t.property.2
    have hrpow_le : (t : ℝ) ^ w.re ≤ (t : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos t.property.2 hw_ge
    have htδ_nonneg : 0 ≤ (t : ℝ) ^ δ := Real.rpow_nonneg ht_pos.le δ
    have hneg_mul : -((t : ℝ) ^ δ) * Real.log ((t : ℝ) ^ δ) ≤ 1 := by
      have h1 := Real.negMulLog_le_one_sub_self htδ_nonneg
      rw [Real.negMulLog_def] at h1
      linarith
    have hlog_pow : Real.log ((t : ℝ) ^ δ) = δ * Real.log (t : ℝ) :=
      Real.log_rpow ht_pos δ
    rw [hlog_pow] at hneg_mul
    have hnorm : ‖F' w t‖ = (t : ℝ) ^ w.re * (-Real.log (t : ℝ)) := by
      dsimp [F']
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos w, ← Complex.ofReal_log ht_pos.le,
        Complex.norm_real, Real.norm_of_nonpos hlog_neg]
    rw [hnorm]
    calc
      (t : ℝ) ^ w.re * (-Real.log (t : ℝ))
          ≤ (t : ℝ) ^ δ * (-Real.log (t : ℝ)) :=
            mul_le_mul_of_nonneg_right hrpow_le (neg_nonneg.mpr hlog_neg)
      _ = δ⁻¹ * (-((t : ℝ) ^ δ) * (δ * Real.log (t : ℝ))) := by
            field_simp [hδ_pos.ne']
      _ ≤ δ⁻¹ * 1 := mul_le_mul_of_nonneg_left hneg_mul (inv_nonneg.mpr hδ_pos.le)
      _ = δ⁻¹ := mul_one _
  have hdiff : ∀ᵐ t : unitInterval ∂(harmonicReciprocalMeasure ν), ∀ w ∈ Metric.ball z₀ δ,
      HasDerivAt (fun v : ℂ ↦ ((t : ℝ) : ℂ) ^ v) (F' w t) w := by
    refine (ae_pos_harmonicReciprocalMeasure ν).mono fun t ht_pos w _ ↦ ?_
    have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    exact (Complex.hasStrictDerivAt_const_cpow (Or.inl htc)).hasDerivAt
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := harmonicReciprocalMeasure ν)
    (F := fun w (t : unitInterval) ↦ ((t : ℝ) : ℂ) ^ w)
    (F' := F') (bound := fun _ : unitInterval ↦ δ⁻¹) (Metric.ball_mem_nhds z₀ hδ_pos)
    (.of_forall fun w ↦
      ((Complex.continuous_ofReal.measurable.comp measurable_subtypeVal).pow_const w
        ).aestronglyMeasurable)
    (integrable_cpow_harmonicReciprocalMeasure ν hz₀_pos.le)
    hF'_meas.aestronglyMeasurable hbound (integrable_const _) hdiff
  exact hd.2.differentiableAt.differentiableWithinAt

/-- **Berg–Durán right-half-plane reciprocity identity:** for every nonzero finite Borel measure `ν`
on `unitInterval` and every `z : ℂ` with `0 ≤ z.re`,
`harmonicMomentTransform ν z * ∫ t, (t : ℂ) ^ z ∂(harmonicReciprocalMeasure ν) = 1`. -/
theorem harmonicMomentTransform_mul_integral_cpow_harmonicReciprocalMeasure
    (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : ν ≠ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    harmonicMomentTransform ν z *
        ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂(harmonicReciprocalMeasure ν) = 1 := by
  let g : ℂ → ℂ := fun w ↦
    harmonicMomentTransform ν w *
      ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ w ∂(harmonicReciprocalMeasure ν)
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | 0 < w.re} :=
    (differentiableOn_harmonicMomentTransform ν).mul
      (differentiableOn_integral_cpow_harmonicReciprocalMeasure ν)
  have hg_real : ∀ s : ℝ, 0 < s → g (s : ℂ) = 1 := fun s hs ↦ by
    have hbridge : ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ (s : ℂ) ∂(harmonicReciprocalMeasure ν) =
        ((∫ t : unitInterval, (t : ℝ) ^ s ∂(harmonicReciprocalMeasure ν) : ℝ) : ℂ) := by
      have heq : (fun t : unitInterval ↦ ((t : ℝ) : ℂ) ^ (s : ℂ)) =
          fun t : unitInterval ↦ Complex.ofRealCLM ((t : ℝ) ^ s) := by
        ext t
        exact (Complex.ofReal_cpow t.property.1 s).symm
      have hint_real : Integrable (fun t : unitInterval ↦ (t : ℝ) ^ s)
          (harmonicReciprocalMeasure ν) :=
        ((Real.continuous_rpow_const hs.le).comp continuous_subtypeVal
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [heq, Complex.ofRealCLM.integral_comp_comm hint_real]
      rfl
    have hpos : harmonicBernsteinTransform ν (s + 1) ≠ 0 :=
      (harmonicBernsteinTransform_pos ν hν (by linarith)).ne'
    dsimp only [g]
    rw [harmonicMomentTransform_ofReal ν hs.le, hbridge,
      integral_rpow_harmonicReciprocalMeasure ν hν hs.le, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hpos, Complex.ofReal_one]
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpreconn : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), g w = (1 : ℂ) := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa only [one_div, add_zero] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
        linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    exact htend.frequently (Frequently.of_forall fun n ↦ hg_real _ (by positivity))
  have hg_pos : ∀ {w : ℂ}, 0 < w.re → g w = 1 := fun {w} hw ↦
    (hg_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_const (1 : ℂ)).analyticOnNhd hopen) hpreconn (z₀ := (1 : ℂ))
      (by simp) hfreq hw
  let zn : ℕ → ℂ := fun n ↦ z + (((n : ℝ) + 1)⁻¹ : ℝ)
  have hzn_re : ∀ n : ℕ, 0 < (zn n).re := fun n ↦ by
    dsimp [zn]
    linarith [hz, show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hzn_lim : Tendsto zn atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [zn] using tendsto_const_nhds.add h0
  have hzn_mem : ∀ n : ℕ, zn n ∈ {w : ℂ | 0 ≤ w.re} := fun n ↦ (hzn_re n).le
  have hleft_lim : Tendsto (fun n : ℕ ↦ harmonicMomentTransform ν (zn n)) atTop
      (𝓝 (harmonicMomentTransform ν z)) :=
    ((continuousOn_harmonicMomentTransform ν).continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hzn_lim, Eventually.of_forall hzn_mem⟩)
  have hright_lim : Tendsto
      (fun n : ℕ ↦ ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ (zn n) ∂(harmonicReciprocalMeasure ν))
      atTop (𝓝 (∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂(harmonicReciprocalMeasure ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
      (fun n ↦
        ((Complex.continuous_ofReal.measurable.comp measurable_subtypeVal).pow_const
          (zn n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ .of_forall fun _ ↦ norm_ofReal_cpow_le_one (hzn_mem n)) ?_
    refine (ae_pos_harmonicReciprocalMeasure ν).mono fun t ht_pos ↦ ?_
    have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hpow : ∀ w : ℂ, ((t : ℝ) : ℂ) ^ w = Complex.exp (Complex.log ((t : ℝ) : ℂ) * w) :=
      fun w ↦ Complex.cpow_def_of_ne_zero htc w
    simp_rw [hpow]
    exact ((by fun_prop : Continuous fun w : ℂ ↦
      Complex.exp (Complex.log ((t : ℝ) : ℂ) * w)).tendsto z).comp hzn_lim
  have hprod_lim : Tendsto (fun n : ℕ ↦ g (zn n)) atTop (𝓝 (g z)) :=
    hleft_lim.mul hright_lim
  have hconst_lim : Tendsto (fun n : ℕ ↦ g (zn n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (.of_forall fun n ↦ (hg_pos (hzn_re n)).symm)
  exact tendsto_nhds_unique hprod_lim hconst_lim

/-! ### 4. Positive and negative witnesses -/

/-- Evaluation of `harmonicBernsteinTransform` at `Measure.dirac 1`: `s ↦ s`. -/
@[simp, grind =]
theorem harmonicBernsteinTransform_dirac_one (s : ℝ) :
    harmonicBernsteinTransform (Measure.dirac (1 : unitInterval)) s = s := by
  rw [harmonicBernsteinTransform_dirac]
  simp

/-- Evaluation of `harmonicBernsteinTransform` at `Measure.dirac 0`: constantly `1`. -/
@[simp, grind =]
theorem harmonicBernsteinTransform_dirac_zero (s : ℝ) :
    harmonicBernsteinTransform (Measure.dirac (0 : unitInterval)) s = 1 := by
  rw [harmonicBernsteinTransform_dirac]
  simp

/-- Positive witness: `Measure.dirac 1` has harmonic reciprocal measure equal to Lebesgue measure
`volume` on `unitInterval` (representing the harmonic sequence `n ↦ ((n : ℝ) + 1)⁻¹`). -/
@[simp, grind =]
theorem harmonicReciprocalMeasure_dirac_one :
    harmonicReciprocalMeasure (Measure.dirac (1 : unitInterval)) = volume := by
  have hne : (Measure.dirac (1 : unitInterval)) ≠ 0 := by
    intro h0
    have h := congrArg (fun μ : Measure unitInterval ↦ μ Set.univ) h0
    simp at h
  have hrep := representsHausdorffMoment_harmonicReciprocalMeasure
    (Measure.dirac (1 : unitInterval)) hne
  have hseq : (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        ∫ t : unitInterval, (t : ℝ) ^ k ∂(Measure.dirac (1 : unitInterval)))⁻¹) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n; simp
  rw [hseq] at hrep
  exact hrep.unique representsHausdorffMoment_volume

/-- Positive witness: `Measure.dirac 0` has harmonic reciprocal measure `Measure.dirac 1`. -/
@[simp, grind =]
theorem harmonicReciprocalMeasure_dirac_zero :
    harmonicReciprocalMeasure (Measure.dirac (0 : unitInterval)) =
      Measure.dirac (1 : unitInterval) := by
  have hne : (Measure.dirac (0 : unitInterval)) ≠ 0 := by
    intro h0
    have h := congrArg (fun μ : Measure unitInterval ↦ μ Set.univ) h0
    simp at h
  have hrep := representsHausdorffMoment_harmonicReciprocalMeasure
    (Measure.dirac (0 : unitInterval)) hne
  have hseq : (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        ∫ t : unitInterval, (t : ℝ) ^ k ∂(Measure.dirac (0 : unitInterval)))⁻¹) =
      fun n : ℕ ↦ ((1 : unitInterval) : ℝ) ^ n := by
    ext n
    rw [Finset.sum_range_succ']
    simp
  rw [hseq] at hrep
  exact hrep.unique (RepresentsHausdorffMoment.dirac 1)

/-- Negative witness: for `ν = 0`, the Berg–Durán reciprocity product vanishes (`0 ≠ 1`). -/
theorem not_harmonicMomentTransform_mul_zero_eq_one (z : ℂ) :
    harmonicMomentTransform 0 z *
      ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂(harmonicReciprocalMeasure 0) ≠ 1 := by
  simp

/-- Sharpness witness for continuity of `harmonicBernsteinKernel s`: at `s = 0`,
`harmonicBernsteinKernel 0` is discontinuous at `0`. -/
theorem not_continuousAt_harmonicBernsteinKernel_zero :
    ¬ ContinuousAt (harmonicBernsteinKernel 0) 0 := by
  intro hc
  have hright : Tendsto (harmonicBernsteinKernel 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (harmonicBernsteinKernel 0) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      simp [ht.ne']
  exact one_ne_zero (tendsto_nhds_unique hright hzero)

/-- Non-degeneracy witness: `harmonicReciprocalMeasure (Measure.dirac 1)` is atomless (`volume`),
hence distinct from `Measure.dirac 1`. -/
theorem harmonicReciprocalMeasure_dirac_one_ne_dirac_one :
    harmonicReciprocalMeasure (Measure.dirac (1 : unitInterval)) ≠
      Measure.dirac (1 : unitInterval) := by
  intro heq
  have h := congrArg (fun μ : Measure unitInterval ↦ μ {(1 : unitInterval)}) heq
  simp at h

end HarmonicMoment

end
