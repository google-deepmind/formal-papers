module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.BoxContinuity
public import PaperLib.Probability.RandomMeasure.CoxProcess
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Poisson.Tail
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.RandomMeasure.Determination
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Canonical Record Intensities, Exponential-Logarithmic Duality, and First Exceedance Times

This module constructs the canonical planar and marginal intensities underlying Resnick's
(§4.1–4.4) theory of record point processes on the open right half-plane `Set.Ioi (0 : ℝ) × ℝ`,
together with Slivnyak–Mecke tie-absence and first-exceedance exponential laws:

1. **Canonical planar and marginal intensities:** Lebesgue measure `timeLebesgue` on `(0, ∞)`,
   canonical exponential-tail value measure `expValueMeasure` (`e^{-z} dz` on `ℝ`), canonical
   planar product intensity `canonicalRecordIntensity = timeLebesgue × expValueMeasure`, and
   logarithmic record-time intensity `invTimeMeasure` (`t⁻¹ dt` on `(0, ∞)`), with interval
   evaluations, `flipExpLog`-invariance (`map_flipExpLog_canonicalRecordIntensity`), and
   multiplicative scaling identities (`map_mul_timeLebesgue`, `map_mul_invTimeMeasure`).
2. **Slivnyak–Mecke absence of horizontal and vertical ties:** for any Poisson random measure `N`
   on `(0, ∞) × ℝ` with intensity `canonicalRecordIntensity`, almost surely no two distinct atoms
   share a time or value coordinate (`ae_no_ties_canonicalRecordIntensity`).
3. **First exceedance times above a threshold:** measurable functional `firstExceedTime a ξ` giving
   the infimum of times `t > 0` at which `ξ` places an atom strictly above threshold `a`, together
   with its exponential law `expMeasure (Real.exp (-a))` under `canonicalRecordIntensity`
   (`hasLaw_toReal_firstExceedTime`).

## Main declarations

- `ProbabilityTheory.timeLebesgue`, `ProbabilityTheory.expValueMeasure`,
  `ProbabilityTheory.canonicalRecordIntensity`, `ProbabilityTheory.invTimeMeasure`: canonical
  measures on `(0, ∞)`, `ℝ`, and `(0, ∞) × ℝ`.
- `ProbabilityTheory.map_exp_neg_volume`, `ProbabilityTheory.map_neg_log_invTimeMeasure`,
  `ProbabilityTheory.invTimeMeasure_Ioc`,
  `ProbabilityTheory.map_flipExpLog_canonicalRecordIntensity`,
  `ProbabilityTheory.map_mul_timeLebesgue`, `ProbabilityTheory.map_mul_invTimeMeasure`: Jacobian
  pushforward, `flipExpLog`-invariance, and multiplicative scaling identities.
- `ProbabilityTheory.ae_no_ties_canonicalRecordIntensity`: almost-sure absence of horizontal and
  vertical coordinate ties for canonical planar Poisson random measures.
- `ProbabilityTheory.firstExceedTime`, `ProbabilityTheory.measurable_firstExceedTime`,
  `ProbabilityTheory.firstExceedTime_ge_iff`, `ProbabilityTheory.firstExceedTime_pos_lt_top_ae`,
  `ProbabilityTheory.hasLaw_toReal_firstExceedTime`: first exceedance time above `a` and its
  exponential distribution `expMeasure (Real.exp (-a))`.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Canonical planar intensities and invariance identities -/

section CanonicalIntensities

/-- Lebesgue measure on the open positive half-line `(0, ∞)`, defined as the pullback of
`volume : Measure ℝ` along `Subtype.val`. -/
def timeLebesgue : Measure (Set.Ioi (0 : ℝ)) :=
  (volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)

/-- Defining formula for `timeLebesgue`. -/
theorem timeLebesgue_def :
    timeLebesgue = (volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := (rfl)

/-- Evaluation of `timeLebesgue` on any subset `s ⊆ (0, ∞)`. -/
theorem timeLebesgue_apply (s : Set (Set.Ioi (0 : ℝ))) :
    timeLebesgue s = volume ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' s) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioi).comap_apply volume s

/-- Pushing `timeLebesgue` forward to `ℝ` yields `volume.restrict (Ioi 0)`. -/
@[simp]
theorem map_coe_timeLebesgue :
    timeLebesgue.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) = volume.restrict (Ioi (0 : ℝ)) := by
  rw [timeLebesgue_def, (MeasurableEmbedding.subtypeVal measurableSet_Ioi).map_comap,
    Subtype.range_coe]

/-- `timeLebesgue` is finite on compact subsets of `(0, ∞)`. -/
instance instIsFiniteMeasureOnCompactsTimeLebesgue : IsFiniteMeasureOnCompacts timeLebesgue := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [timeLebesgue_apply]
  exact (hK.image continuous_subtypeVal).measure_lt_top

/-- `timeLebesgue` is locally finite on `(0, ∞)`. -/
instance instIsLocallyFiniteMeasureTimeLebesgue : IsLocallyFiniteMeasure timeLebesgue := by
  let := locallyCompactSpace_Ioi_zero
  infer_instance

/-- `timeLebesgue` is σ-finite on `(0, ∞)`. -/
instance instSigmaFiniteTimeLebesgue : SigmaFinite timeLebesgue := by
  let := sigmaCompactSpace_Ioi_zero
  infer_instance

/-- `timeLebesgue` has no atoms. -/
instance instNullSingletonClassTimeLebesgue : NullSingletonClass timeLebesgue := by
  refine ⟨fun t ↦ ?_⟩
  rw [timeLebesgue_apply, image_singleton, Real.volume_singleton]

/-- `timeLebesgue` of `(0, t]` equals `ENNReal.ofReal t`. -/
@[simp]
theorem timeLebesgue_Iic (t : Set.Ioi (0 : ℝ)) :
    timeLebesgue (Iic t) = ENNReal.ofReal (t : ℝ) := by
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Iic t = Ioc 0 (t : ℝ) := by
    ext x
    simp only [mem_image, mem_Iic, mem_Ioc, Subtype.exists]
    exact ⟨fun ⟨y, hy, hyt, hyx⟩ ↦ hyx ▸ ⟨hy, hyt⟩,
      fun ⟨hx0, hxt⟩ ↦ ⟨x, hx0, hxt, rfl⟩⟩
  rw [timeLebesgue_apply, himg, Real.volume_Ioc, sub_zero]

/-- `timeLebesgue` of `(0, t)` equals `ENNReal.ofReal t`. -/
@[simp]
theorem timeLebesgue_Iio (t : Set.Ioi (0 : ℝ)) :
    timeLebesgue (Iio t) = ENNReal.ofReal (t : ℝ) := by
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Iio t = Ioo 0 (t : ℝ) := by
    ext x
    simp only [mem_image, mem_Iio, mem_Ioo, Subtype.exists]
    exact ⟨fun ⟨y, hy, hyt, hyx⟩ ↦ hyx ▸ ⟨hy, hyt⟩,
      fun ⟨hx0, hxt⟩ ↦ ⟨x, hx0, hxt, rfl⟩⟩
  rw [timeLebesgue_apply, himg, Real.volume_Ioo, sub_zero]

/-- `timeLebesgue` of `(a, b]` equals `ENNReal.ofReal (b - a)`. -/
@[simp]
theorem timeLebesgue_Ioc (a b : Set.Ioi (0 : ℝ)) :
    timeLebesgue (Ioc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioc, Subtype.exists]
    exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨x, lt_trans a.property hx.1, hx, rfl⟩⟩
  rw [timeLebesgue_apply, himg, Real.volume_Ioc]

/-- Canonical exponential-tail value intensity `e^{-z} dz` on `ℝ`. -/
def expValueMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-z))

/-- Defining formula for `expValueMeasure`. -/
theorem expValueMeasure_def :
    expValueMeasure = (volume : Measure ℝ).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-z)) :=
  (rfl)

/-- `expValueMeasure` of `(z, ∞)` equals `ENNReal.ofReal (Real.exp (-z))`. -/
@[simp]
theorem expValueMeasure_Ioi (z : ℝ) :
    expValueMeasure (Ioi z) = ENNReal.ofReal (Real.exp (-z)) := by
  rw [expValueMeasure_def, withDensity_apply _ measurableSet_Ioi]
  have hint := integrableOn_exp_neg_Ioi z
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le), integral_exp_neg_Ioi]

/-- `expValueMeasure` has no atoms. -/
instance instNullSingletonClassExpValueMeasure : NullSingletonClass expValueMeasure := by
  refine ⟨fun z ↦ ?_⟩
  rw [expValueMeasure_def, withDensity_apply _ (measurableSet_singleton z),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

/-- `expValueMeasure` of `[z, ∞)` equals `ENNReal.ofReal (Real.exp (-z))`. -/
@[simp]
theorem expValueMeasure_Ici (z : ℝ) :
    expValueMeasure (Ici z) = ENNReal.ofReal (Real.exp (-z)) := by
  have hdiff : Ici z = Ioi z ∪ {z} := (Ioi_union_left).symm
  rw [hdiff, measure_union (by simp) (measurableSet_singleton z), expValueMeasure_Ioi,
    measure_singleton, add_zero]

/-- `expValueMeasure` of `(a, b]` for `a ≤ b` equals `ENNReal.ofReal (exp (-a) - exp (-b))`. -/
theorem expValueMeasure_Ioc {a b : ℝ} (hab : a ≤ b) :
    expValueMeasure (Ioc a b) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  have hsplit : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi_same
  have hadd := measure_union hdisj measurableSet_Ioi (μ := expValueMeasure)
  rw [← hsplit, expValueMeasure_Ioi, expValueMeasure_Ioi] at hadd
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  have hsum : ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) + ENNReal.ofReal (Real.exp (-b)) =
      ENNReal.ofReal (Real.exp (-a)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (Real.exp_pos _).le, sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.symm.trans hsum.symm)

/-- `expValueMeasure` is finite on compact subsets of `ℝ`. -/
instance instIsFiniteMeasureOnCompactsExpValueMeasure :
    IsFiniteMeasureOnCompacts expValueMeasure := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  have hsub : K ⊆ Ici a := fun x hx ↦ ha hx
  exact (measure_mono hsub).trans_lt (by rw [expValueMeasure_Ici]; exact ENNReal.ofReal_lt_top)

/-- `expValueMeasure` is locally finite on `ℝ`. -/
instance instIsLocallyFiniteMeasureExpValueMeasure : IsLocallyFiniteMeasure expValueMeasure := by
  infer_instance

/-- `expValueMeasure` is σ-finite on `ℝ`. -/
instance instSigmaFiniteExpValueMeasure : SigmaFinite expValueMeasure := by
  infer_instance

/-- Canonical planar intensity `dt ⊗ e^{-z} dz` on `(0, ∞) × ℝ`. -/
def canonicalRecordIntensity : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
  timeLebesgue.prod expValueMeasure

/-- Defining formula for `canonicalRecordIntensity`. -/
theorem canonicalRecordIntensity_def :
    canonicalRecordIntensity = timeLebesgue.prod expValueMeasure := (rfl)

/-- `canonicalRecordIntensity` is σ-finite. -/
instance instSigmaFiniteCanonicalRecordIntensity : SigmaFinite canonicalRecordIntensity := by
  rw [canonicalRecordIntensity_def]; infer_instance

/-- `canonicalRecordIntensity` is finite on compact subsets of `(0, ∞) × ℝ`. -/
instance instIsFiniteMeasureOnCompactsCanonicalRecordIntensity :
    IsFiniteMeasureOnCompacts canonicalRecordIntensity := by
  refine ⟨fun K hK ↦ ?_⟩
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  calc
    canonicalRecordIntensity K
        ≤ canonicalRecordIntensity ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
    _ = timeLebesgue (Prod.fst '' K) * expValueMeasure (Prod.snd '' K) := by
        rw [canonicalRecordIntensity_def, Measure.prod_prod]
    _ < ∞ := ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
        (hK.image continuous_snd).measure_lt_top

/-- Logarithmic record-time intensity `t⁻¹ dt` on `(0, ∞)`. -/
def invTimeMeasure : Measure (Set.Ioi (0 : ℝ)) :=
  timeLebesgue.withDensity fun t ↦ ENNReal.ofReal ((t : ℝ)⁻¹)

/-- Defining formula for `invTimeMeasure`. -/
theorem invTimeMeasure_def :
    invTimeMeasure = timeLebesgue.withDensity fun t ↦ ENNReal.ofReal ((t : ℝ)⁻¹) := (rfl)

private lemma hasDerivAt_exp_neg (w : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) w := by
  have h := (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
  simpa only [Function.comp_def, mul_neg_one] using h

/-- Pushing `volume` on `ℝ` forward along `w ↦ e^{-w}` gives `invTimeMeasure` on `(0, ∞)`. -/
theorem map_exp_neg_volume :
    (volume : Measure ℝ).map
      (fun w : ℝ ↦ (⟨Real.exp (-w), Real.exp_pos (-w)⟩ : Set.Ioi (0 : ℝ))) = invTimeMeasure := by
  let ψ : ℝ → Set.Ioi (0 : ℝ) := fun w ↦ ⟨Real.exp (-w), Real.exp_pos (-w)⟩
  have hψ : Measurable ψ := (Real.continuous_exp.comp continuous_neg).measurable.subtype_mk
  have hme := MeasurableEmbedding.subtypeVal (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hval : (volume.map ψ).map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) =
      invTimeMeasure.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
    rw [Measure.map_map measurable_subtypeVal hψ]
    have hcomp : (Subtype.val ∘ ψ) = fun w : ℝ ↦ Real.exp (-w) := rfl
    rw [hcomp]
    have hlhs : (volume : Measure ℝ).map (fun w : ℝ ↦ Real.exp (-w)) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t⁻¹) := by
      have hinj : InjOn (fun w : ℝ ↦ Real.exp (-w)) univ := fun x _ y _ h ↦
        neg_injective (Real.exp_injective h)
      have himg : (fun w : ℝ ↦ Real.exp (-w)) '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
        ext t
        simp only [mem_image, mem_univ, true_and, mem_Ioi]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ Real.exp_pos (-w),
          fun ht ↦ ⟨-Real.log t, by rw [neg_neg, Real.exp_log ht]⟩⟩
      have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
        (s := (univ : Set ℝ)) (f := fun t : ℝ ↦ ENNReal.ofReal (t⁻¹))
        MeasurableSet.univ (fun w _ ↦ (hasDerivAt_exp_neg w).hasDerivWithinAt) hinj
      rw [Measure.restrict_univ, himg] at hcov
      have hweight : (fun w : ℝ ↦
          ENNReal.ofReal |-Real.exp (-w)| * ENNReal.ofReal ((Real.exp (-w))⁻¹)) = 1 := by
        funext w
        rw [Pi.one_apply, abs_neg, abs_of_pos (Real.exp_pos (-w)),
          ← ENNReal.ofReal_mul (Real.exp_pos (-w)).le,
          mul_inv_cancel₀ (Real.exp_pos (-w)).ne', ENNReal.ofReal_one]
      rw [hweight, withDensity_one] at hcov
      exact hcov
    rw [hlhs]
    ext s hs
    rw [Measure.map_apply measurable_subtypeVal hs, invTimeMeasure_def,
      withDensity_apply _ (measurable_subtypeVal hs), withDensity_apply _ hs,
      ← map_coe_timeLebesgue,
      setLIntegral_map hs (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal x⁻¹)
        measurable_subtypeVal]
  ext s hs
  have h1 := congrArg (fun μ ↦ μ ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' s)) hval
  rw [Measure.map_apply measurable_subtypeVal (hme.measurableSet_image.mpr hs),
    Measure.map_apply measurable_subtypeVal (hme.measurableSet_image.mpr hs),
    preimage_image_eq _ Subtype.val_injective] at h1
  exact h1

/-- Pushing `invTimeMeasure` forward along `t ↦ -Real.log t` gives `volume` on `ℝ`. -/
theorem map_neg_log_invTimeMeasure :
    invTimeMeasure.map (fun t : Set.Ioi (0 : ℝ) ↦ -Real.log (t : ℝ)) = (volume : Measure ℝ) := by
  rw [← map_exp_neg_volume,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun t : Set.Ioi (0 : ℝ) ↦ -Real.log (t : ℝ)) ∘
      fun w : ℝ ↦ (⟨Real.exp (-w), Real.exp_pos (-w)⟩ : Set.Ioi (0 : ℝ))) = id := by
    funext w; simp [Real.log_exp]
  rw [hcomp, Measure.map_id]

/-- `invTimeMeasure` of `(a, b]` for `a ≤ b` equals `ENNReal.ofReal (Real.log (b / a))`. -/
theorem invTimeMeasure_Ioc (a b : Set.Ioi (0 : ℝ)) :
    invTimeMeasure (Ioc a b) = ENNReal.ofReal (Real.log ((b : ℝ) / (a : ℝ))) := by
  rw [← map_exp_neg_volume, Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have hpre : (fun w : ℝ ↦ (⟨Real.exp (-w), Real.exp_pos (-w)⟩ : Set.Ioi (0 : ℝ))) ⁻¹' Ioc a b =
      Ico (-Real.log (b : ℝ)) (-Real.log (a : ℝ)) := by
    ext w
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have ha : Real.log (a : ℝ) < -w := by
        simpa [Real.log_exp] using Real.log_lt_log a.property h1
      have hb : -w ≤ Real.log (b : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-w)) h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have ha : (a : ℝ) < Real.exp (-w) := by
        simpa [Real.exp_log a.property] using Real.exp_lt_exp.mpr (show Real.log
            (a : ℝ) < -w by linarith)
      have hb : Real.exp (-w) ≤ (b : ℝ) := by
        simpa [Real.exp_log b.property] using Real.exp_le_exp.mpr (show -w ≤
            Real.log (b : ℝ) by linarith)
      exact ⟨ha, hb⟩
  rw [hpre, Real.volume_Ico, sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div b.property.ne'
      a.property.ne']

/-- Pushing `expValueMeasure` forward along `z ↦ e^{-z}` gives `timeLebesgue` on `(0, ∞)`. -/
theorem map_exp_neg_expValueMeasure :
    expValueMeasure.map
      (fun z : ℝ ↦ (⟨Real.exp (-z), Real.exp_pos (-z)⟩ : Set.Ioi (0 : ℝ))) = timeLebesgue := by
  let ψ : ℝ → Set.Ioi (0 : ℝ) := fun z ↦ ⟨Real.exp (-z), Real.exp_pos (-z)⟩
  have hψ : Measurable ψ := (Real.continuous_exp.comp continuous_neg).measurable.subtype_mk
  have hme := MeasurableEmbedding.subtypeVal (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hval : (expValueMeasure.map ψ).map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) =
      timeLebesgue.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
    rw [Measure.map_map measurable_subtypeVal hψ, map_coe_timeLebesgue]
    have hcomp : (Subtype.val ∘ ψ) = fun z : ℝ ↦ Real.exp (-z) := rfl
    rw [hcomp, expValueMeasure_def]
    have hinj : InjOn (fun z : ℝ ↦ Real.exp (-z)) univ := fun x _ y _ h ↦
      neg_injective (Real.exp_injective h)
    have himg : (fun z : ℝ ↦ Real.exp (-z)) '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_image, mem_univ, true_and, mem_Ioi]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ Real.exp_pos (-w),
        fun ht ↦ ⟨-Real.log t, by rw [neg_neg, Real.exp_log ht]⟩⟩
    have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
      (s := (univ : Set ℝ)) (f := (1 : ℝ → ℝ≥0∞))
      MeasurableSet.univ (fun z _ ↦ (hasDerivAt_exp_neg z).hasDerivWithinAt) hinj
    rw [Measure.restrict_univ, himg, withDensity_one] at hcov
    have hweight : (fun z : ℝ ↦ ENNReal.ofReal |-Real.exp (-z)| * (1 : ℝ → ℝ≥0∞) (Real.exp (-z))) =
        fun z : ℝ ↦ ENNReal.ofReal (Real.exp (-z)) := by
      funext z
      rw [Pi.one_apply, mul_one, abs_neg, abs_of_pos (Real.exp_pos (-z))]
    rw [hweight] at hcov
    exact hcov
  ext s hs
  have h1 := congrArg (fun μ ↦ μ ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' s)) hval
  rw [Measure.map_apply measurable_subtypeVal (hme.measurableSet_image.mpr hs),
    Measure.map_apply measurable_subtypeVal (hme.measurableSet_image.mpr hs),
    preimage_image_eq _ Subtype.val_injective] at h1
  exact h1

/-- Pushing `timeLebesgue` forward along `t ↦ -Real.log t` gives `expValueMeasure` on `ℝ`. -/
theorem map_neg_log_timeLebesgue :
    timeLebesgue.map (fun t : Set.Ioi (0 : ℝ) ↦ -Real.log (t : ℝ)) = expValueMeasure := by
  rw [← map_exp_neg_expValueMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun t : Set.Ioi (0 : ℝ) ↦ -Real.log (t : ℝ)) ∘
      fun z : ℝ ↦ (⟨Real.exp (-z), Real.exp_pos (-z)⟩ : Set.Ioi (0 : ℝ))) = id := by
    funext z; simp [Real.log_exp]
  rw [hcomp, Measure.map_id]

/-- **`flipExpLog`-invariance of the canonical planar intensity.** Pushing
`canonicalRecordIntensity` forward along `(t, z) ↦ (e^{-z}, -log t)` preserves
`canonicalRecordIntensity`. -/
theorem map_flipExpLog_canonicalRecordIntensity :
    canonicalRecordIntensity.map flipExpLog = canonicalRecordIntensity := by
  let f₁ : ℝ → Set.Ioi (0 : ℝ) := fun z ↦ ⟨Real.exp (-z), Real.exp_pos (-z)⟩
  let f₂ : Set.Ioi (0 : ℝ) → ℝ := fun t ↦ -Real.log (t : ℝ)
  have hf₁ : Measurable f₁ := (Real.continuous_exp.comp continuous_neg).measurable.subtype_mk
  have hf₂ : Measurable f₂ := by fun_prop
  have hdecomp : flipExpLog = Prod.map f₁ f₂ ∘ Prod.swap := by
    funext ⟨t, z⟩
    simp [flipExpLog_def, f₁, f₂]
  rw [hdecomp, ← Measure.map_map (hf₁.prodMap hf₂) measurable_swap,
    canonicalRecordIntensity_def, Measure.prod_swap,
    ← Measure.map_prod_map expValueMeasure timeLebesgue hf₁ hf₂,
    map_exp_neg_expValueMeasure, map_neg_log_timeLebesgue]

/-- Scaling `(0, ∞)` by `c > 0` scales `timeLebesgue` by `c⁻¹`. -/
theorem map_mul_timeLebesgue {c : ℝ} (hc : 0 < c) :
    timeLebesgue.map (fun t : Set.Ioi (0 : ℝ) ↦ (⟨c * (t : ℝ), mul_pos hc t.property⟩ : Set.Ioi
        (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • timeLebesgue := by
  let g : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun t ↦ ⟨c * (t : ℝ), mul_pos hc t.property⟩
  have hg : Measurable g := (measurable_const.mul measurable_subtypeVal).subtype_mk
  ext s hs
  rw [Measure.map_apply hg hs, smul_apply, smul_eq_mul, timeLebesgue_apply,
    timeLebesgue_apply]
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' (g ⁻¹' s) =
      (fun x : ℝ ↦ c * x) ⁻¹' ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' s) := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨t, ht, hts, rfl⟩
      exact ⟨c * t, mul_pos hc ht, hts, rfl⟩
    · rintro ⟨y, hy, hys, hxy⟩
      have hx : 0 < x := by
        have hpos : 0 < c * x := hxy.symm ▸ hy
        exact pos_of_mul_pos_right hpos hc.le
      refine ⟨x, hx, ?_, rfl⟩
      convert hys using 1
      exact Subtype.ext hxy.symm
  rw [himg, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]

/-- `invTimeMeasure` is invariant under positive multiplicative scaling `t ↦ c * t` on `(0, ∞)`. -/
theorem map_mul_invTimeMeasure {c : ℝ} (hc : 0 < c) :
    invTimeMeasure.map
      (fun t : Set.Ioi (0 : ℝ) ↦ (⟨c * (t : ℝ), mul_pos hc t.property⟩ : Set.Ioi (0 : ℝ))) =
      invTimeMeasure := by
  rw [← map_exp_neg_volume, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun t : Set.Ioi (0 : ℝ) ↦ (⟨c * (t : ℝ), mul_pos hc t.property⟩ : Set.Ioi
      (0 : ℝ))) ∘
      fun w : ℝ ↦ (⟨Real.exp (-w), Real.exp_pos (-w)⟩ : Set.Ioi (0 : ℝ))) =
      (fun w : ℝ ↦ (⟨Real.exp (-w), Real.exp_pos (-w)⟩ : Set.Ioi (0 : ℝ))) ∘
      (fun w : ℝ ↦ w + (-Real.log c)) := by
    funext w
    apply Subtype.ext
    simp only [Function.comp_apply, neg_add, neg_neg, Real.exp_add, Real.exp_log hc]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_right_eq_self (volume : Measure ℝ) (-Real.log c)]

end CanonicalIntensities

/-! ### Record-value Poisson theorem via strip decomposition and Rényi's PGF -/

section RecordValuePRM

private lemma measurableSet_loc_measure_pos
    {E : Set (((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) × (Set.Ioi (0 : ℝ) × ℝ))}
    (hE : MeasurableSet E)
    (F : (Set.Ioi (0 : ℝ) × ℝ) → Set (Set.Ioi (0 : ℝ) × ℝ))
    (hF_meas : ∀ p, MeasurableSet (F p))
    (hsec : ∀ q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ),
      Prod.mk q ⁻¹' E = F q.1) :
    MeasurableSet
      {q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure q.2 ∧ 0 < q.2 (F q.1)} := by
  classical
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let K := CompactExhaustion.choice (Set.Ioi (0 : ℝ) × ℝ)
  let L : Set (Measure (Set.Ioi (0 : ℝ) × ℝ)) := {ξ | IsLocallyFiniteMeasure ξ}
  have hL : MeasurableSet L := by
    have hEq : L = ⋂ n : ℕ, {ξ | ξ (K n) < ∞} := by
      ext ξ; simp [L, K.isLocallyFiniteMeasure_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Measure.measurable_coe (K.isCompact n).measurableSet) measurable_const
  let D (n : ℕ) : Set (Set.Ioi (0 : ℝ) × ℝ) := disjointed (fun k ↦ (K k : Set _)) n
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (K.isCompact k).measurableSet) n
  let κ (n : ℕ) :
      Kernel ((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) (Set.Ioi (0 : ℝ) × ℝ) :=
    { toFun := fun q ↦ if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite (measurable_snd hL) ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact (Measure.measurable_coe (hs.inter (hD n))).comp measurable_snd }
  have hκ_fin (n : ℕ) (q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      IsFiniteMeasure (κ n q) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure q.2 := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  have hmeas_eval : Measurable fun q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      if IsLocallyFiniteMeasure q.2 then q.2 (F q.1) else 0 := by
    have heq : (fun q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          if IsLocallyFiniteMeasure q.2 then q.2 (F q.1) else 0) =
        fun q ↦ ∑' n : ℕ, κ n q (Prod.mk q ⁻¹' E) := by
      funext q
      by_cases hlf : IsLocallyFiniteMeasure q.2
      · simp only [hlf, ↓reduceIte]
        have hcov : F q.1 = ⋃ n : ℕ, F q.1 ∩ D n := by
          rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
        rw [hcov, measure_iUnion]
        · refine tsum_congr fun n ↦ ?_
          change q.2 (F q.1 ∩ D n) =
            (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) (Prod.mk q ⁻¹' E)
          simp only [hlf, ↓reduceIte, hsec q, Measure.restrict_apply (hF_meas q.1)]
        · exact fun m n hmn ↦ (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
        · exact fun n ↦ (hF_meas q.1).inter (hD n)
      · simp only [hlf, ↓reduceIte]
        have hzero : ∀ n : ℕ, κ n q (Prod.mk q ⁻¹' E) = 0 := fun n ↦ by
          change (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) _ = 0
          simp [hlf]
        simp [hzero]
    rw [heq]
    exact Measurable.tsum fun n ↦ Kernel.measurable_kernel_prodMk_left_of_finite hE (hκ_fin n)
  have hset : {q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) |
      IsLocallyFiniteMeasure q.2 ∧ 0 < q.2 (F q.1)} =
      {q | 0 < if IsLocallyFiniteMeasure q.2 then q.2 (F q.1) else 0} := by
    ext q; by_cases hlf : IsLocallyFiniteMeasure q.2 <;> simp [hlf]
  rw [hset]
  exact measurableSet_lt measurable_const hmeas_eval

private lemma ae_zero_on_atoms_of_mecke {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (F : (Set.Ioi (0 : ℝ) × ℝ) → Set (Set.Ioi (0 : ℝ) × ℝ))
    (hF_meas : ∀ p, MeasurableSet (F p))
    (hF_self : ∀ p, p ∉ F p)
    (hF_null : ∀ p, canonicalRecordIntensity (F p) = 0)
    (hS : MeasurableSet
      {q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure q.2 ∧ 0 < q.2 (F q.1)}) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, N ω (F p) = 0 := by
  classical
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let S : Set ((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) :=
    {q | IsLocallyFiniteMeasure q.2 ∧ 0 < q.2 (F q.1)}
  let g : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  have hzero : ∫⁻ ω, ∫⁻ p, g (p, N ω) ∂N ω ∂P = 0 := by
    rw [hN.lintegral_mecke hg]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p ↦ ?_)
    have hae0 : ∀ᵐ ω ∂P, N ω (F p) = 0 := by
      have hlaw := hN.hasLaw (hF_meas p) (by rw [hF_null p]; exact ENNReal.zero_lt_top)
      rw [hF_null p, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac] at hlaw
      have h0 : P {ω | N ω (F p) ≠ 0} = 0 := by
        have h1 := hlaw.measure_eq (p := fun x : ℝ≥0∞ ↦ x ≠ 0) (measurableSet_singleton _).compl
        simpa using h1
      rw [ae_iff]
      exact h0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae0] with ω hω
    have hdir : Measure.dirac p (F p) = 0 := by
      rw [Measure.dirac_apply' _ (hF_meas p)]
      simp [hF_self p]
    have hnot : (p, N ω + Measure.dirac p) ∉ S := by
      simp [S, hω, hdir]
    simp [g, hnot]
  let K := CompactExhaustion.choice (Set.Ioi (0 : ℝ) × ℝ)
  let L : Set (Measure (Set.Ioi (0 : ℝ) × ℝ)) := {ξ | IsLocallyFiniteMeasure ξ}
  have hL : MeasurableSet L := by
    have hEq : L = ⋂ n : ℕ, {ξ | ξ (K n) < ∞} := by
      ext ξ; simp [L, K.isLocallyFiniteMeasure_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Measure.measurable_coe (K.isCompact n).measurableSet) measurable_const
  let D (n : ℕ) : Set (Set.Ioi (0 : ℝ) × ℝ) := disjointed (fun k ↦ (K k : Set _)) n
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (K.isCompact k).measurableSet) n
  let κ (n : ℕ) : Kernel (Measure (Set.Ioi (0 : ℝ) × ℝ)) (Set.Ioi (0 : ℝ) × ℝ) :=
    { toFun := fun ξ ↦ if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite hL ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact Measure.measurable_coe (hs.inter (hD n)) }
  have hκ_fin (n : ℕ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : IsFiniteMeasure (κ n ξ) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure ξ := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  have hmeas_sum : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      ∑' n : ℕ, κ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S)) :=
    Measurable.tsum fun n ↦
      Kernel.measurable_kernel_prodMk_left_of_finite (measurable_swap hS) (hκ_fin n)
  have hlf_ae : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) := hN.ae_isLocallyFiniteMeasure
  have hae_eq : (fun ω ↦ ∫⁻ p, g (p, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ ∑' n : ℕ, κ n (N ω) (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S)) := by
    filter_upwards [hlf_ae] with ω hlf
    have hsec : Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S) = {p | (p, N ω) ∈ S} := rfl
    have hsec_meas : MeasurableSet {p | (p, N ω) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    have hlhs : ∫⁻ p, g (p, N ω) ∂N ω = N ω {p | (p, N ω) ∈ S} := by
      have hind : (fun p ↦ g (p, N ω)) = {p | (p, N ω) ∈ S}.indicator 1 := by
        funext p; by_cases hp : (p, N ω) ∈ S <;> simp [g, hp]
      rw [hind, lintegral_indicator_one hsec_meas]
    rw [hlhs]
    have hcov : {p | (p, N ω) ∈ S} = ⋃ n : ℕ, {p | (p, N ω) ∈ S} ∩ D n := by
      rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
    rw [hcov, measure_iUnion]
    · refine tsum_congr fun n ↦ ?_
      change N ω ({p | (p, N ω) ∈ S} ∩ D n) =
        (if IsLocallyFiniteMeasure (N ω) then (N ω).restrict (D n) else 0)
          (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S))
      simp only [hlf, ↓reduceIte, hsec, Measure.restrict_apply hsec_meas]
    · exact fun m n hmn ↦ (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
    · exact fun n ↦ hsec_meas.inter (hD n)
  have hsum_zero : ∀ᵐ ω ∂P,
      ∑' n : ℕ, κ n (N ω) (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S)) = 0 := by
    rw [lintegral_congr_ae hae_eq] at hzero
    exact (lintegral_eq_zero_iff (hmeas_sum.comp hN.measurable)).mp hzero
  filter_upwards [hlf_ae, hae_eq, hsum_zero] with ω hlf heq h0
  have hint0 : ∫⁻ p, g (p, N ω) ∂N ω = 0 := heq.trans h0
  have hmeas_p : Measurable fun p ↦ g (p, N ω) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have hae_p := (lintegral_eq_zero_iff hmeas_p).mp hint0
  filter_upwards [hae_p] with p hp
  by_contra hne
  have hpos : 0 < N ω (F p) := pos_iff_ne_zero.mpr hne
  have hmem : (p, N ω) ∈ S := ⟨hlf, hpos⟩
  simp [g, hmem] at hp

/-- For a Poisson random measure `N` with intensity `canonicalRecordIntensity`, almost every
realization has no horizontal ties (`N ω (Iio p.1 ×ˢ {p.2}) = 0`) and no vertical ties
(`N ω ({p.1} ×ˢ Ioi p.2) = 0`) at `N ω`-almost every point `p`. -/
theorem ae_no_ties_canonicalRecordIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) :
    ∀ᵐ ω ∂P,
      (∀ᵐ p ∂N ω, N ω (Iio p.1 ×ˢ {p.2}) = 0) ∧
      (∀ᵐ p ∂N ω, N ω ({p.1} ×ˢ Ioi p.2) = 0) := by
  have hhor := ae_zero_on_atoms_of_mecke hN (fun p ↦ Iio p.1 ×ˢ {p.2})
    (fun p ↦ measurableSet_Iio.prod (measurableSet_singleton _))
    (fun p h ↦ lt_irrefl p.1 h.1)
    (fun p ↦ by rw [canonicalRecordIntensity_def, Measure.prod_prod, measure_singleton, mul_zero])
    (measurableSet_loc_measure_pos
      (E := {r | r.2.1 < r.1.1.1 ∧ r.2.2 = r.1.1.2})
      ((measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_fst.comp (measurable_fst.comp measurable_fst))).inter
        (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
          (measurable_snd.comp (measurable_fst.comp measurable_fst))))
      (fun p ↦ Iio p.1 ×ˢ {p.2})
      (fun p ↦ measurableSet_Iio.prod (measurableSet_singleton _))
      (fun q ↦ by ext ⟨s, w⟩; simp))
  have hvert := ae_zero_on_atoms_of_mecke hN (fun p ↦ {p.1} ×ˢ Ioi p.2)
    (fun p ↦ (measurableSet_singleton _).prod measurableSet_Ioi)
    (fun p h ↦ lt_irrefl p.2 h.2)
    (fun p ↦ by rw [canonicalRecordIntensity_def, Measure.prod_prod, measure_singleton, zero_mul])
    (measurableSet_loc_measure_pos
      (E := {r | r.2.1 = r.1.1.1 ∧ r.1.1.2 < r.2.2})
      ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (measurable_fst.comp (measurable_fst.comp measurable_fst))).inter
        (measurableSet_lt (measurable_snd.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_snd)))
      (fun p ↦ {p.1} ×ˢ Ioi p.2)
      (fun p ↦ (measurableSet_singleton _).prod measurableSet_Ioi)
      (fun q ↦ by ext ⟨s, w⟩; simp))
  exact hhor.and hvert

/-- For `u : ℝ` and `ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)`, the first exceedance time above `u`,
defined as the `timeLebesgue` measure of `{t > 0 | ξ ((0, t) × (u, ∞)) = 0}`. -/
def firstExceedTime (u : ℝ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ t : Set.Ioi (0 : ℝ), {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi u) = 0}.indicator 1 t ∂timeLebesgue

/-- Defining formula for `firstExceedTime`. -/
theorem firstExceedTime_def (u : ℝ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    firstExceedTime u ξ =
      ∫⁻ t : Set.Ioi (0 : ℝ),
        {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi u) = 0}.indicator 1 t ∂timeLebesgue := (rfl)

/-- `firstExceedTime u` is Giry-measurable. -/
@[fun_prop]
theorem measurable_firstExceedTime (u : ℝ) : Measurable (firstExceedTime u) := by
  let ratPos : {q : ℚ // 0 < q} → Set.Ioi (0 : ℝ) := fun q ↦
    ⟨(q.val : ℝ), show (0 : ℝ) < (q.val : ℝ) by exact_mod_cast q.property⟩
  let S : Set (Measure (Set.Ioi (0 : ℝ) × ℝ) × Set.Ioi (0 : ℝ)) :=
    {p | p.1 (Iio p.2 ×ˢ Ioi u) = 0}
  have hS : MeasurableSet S := by
    have hrat : S = ⋂ q : {q : ℚ // 0 < q},
        {p : Measure (Set.Ioi (0 : ℝ) × ℝ) × Set.Ioi (0 : ℝ) |
          p.2 ≤ ratPos q ∨ p.1 (Iio (ratPos q) ×ˢ Ioi u) = 0} := by
      ext ⟨ξ, t⟩
      simp only [S, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h0 q
        by_cases hqt : t ≤ ratPos q
        · exact Or.inl hqt
        · refine Or.inr (le_antisymm ((measure_mono ?_).trans_eq h0) zero_le)
          exact Set.prod_mono (Iio_subset_Iio (le_of_not_ge hqt)) Subset.rfl
      · intro hall
        have hcov : Iio t ×ˢ Ioi u =
            ⋃ (q : {q : ℚ // 0 < q}) (_ : ratPos q < t), Iio (ratPos q) ×ˢ Ioi u := by
          ext ⟨s, z⟩
          simp only [mem_prod, mem_Iio, mem_Ioi, mem_iUnion]
          constructor
          · rintro ⟨hst, hzu⟩
            obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s : ℝ) < t from hst)
            have hqpos : (0 : ℚ) < q := by
              have : (0 : ℝ) < (q : ℝ) := lt_trans s.property hsq
              exact_mod_cast this
            exact ⟨⟨q, hqpos⟩, hqt, hsq, hzu⟩
          · rintro ⟨q, hqt, hsq, hzu⟩
            exact ⟨lt_trans hsq hqt, hzu⟩
        rw [hcov, measure_iUnion_null_iff]
        intro q
        rw [measure_iUnion_null_iff]
        intro hqt
        rcases hall q with hle | h0
        · exact (not_le_of_gt hqt hle).elim
        · exact h0
    rw [hrat]
    refine MeasurableSet.iInter fun q ↦ ?_
    exact (measurableSet_le measurable_snd measurable_const).union
      (measurableSet_eq_fun ((Measure.measurable_coe
        (measurableSet_Iio.prod measurableSet_Ioi)).comp measurable_fst) measurable_const)
  let g : Measure (Set.Ioi (0 : ℝ) × ℝ) × Set.Ioi (0 : ℝ) → ℝ≥0∞ := S.indicator 1
  have hmeas : Measurable g := measurable_const.indicator hS
  have heq : firstExceedTime u =
      fun ξ ↦ ∫⁻ t : Set.Ioi (0 : ℝ), g (ξ, t) ∂timeLebesgue := by
    funext ξ
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : ξ (Iio t ×ˢ Ioi u) = 0 <;> simp [g, S, ht]
  rw [heq]
  exact hmeas.lintegral_prod_right'

/-- `firstExceedTime u` depends only on the restriction to `(0, ∞) × (u, ∞)`. -/
theorem firstExceedTime_restrict_Ioi (u : ℝ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    firstExceedTime u (ξ.restrict (univ ×ˢ Ioi u)) = firstExceedTime u ξ := by
  refine lintegral_congr fun t ↦ ?_
  have hsub : Iio t ×ˢ Ioi u ⊆ (univ : Set (Set.Ioi (0 : ℝ))) ×ˢ Ioi u :=
    Set.prod_mono (subset_univ _) Subset.rfl
  have heq : (ξ.restrict (univ ×ˢ Ioi u)) (Iio t ×ˢ Ioi u) = ξ (Iio t ×ˢ Ioi u) := by
    rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioi), inter_eq_left.mpr hsub]
  by_cases ht : ξ (Iio t ×ˢ Ioi u) = 0 <;> simp [heq, ht]

/-- Threshold characterization: `t ≤ firstExceedTime u ξ ↔ ξ ((0, t) × (u, ∞)) = 0`. -/
theorem firstExceedTime_ge_iff (u : ℝ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    (t : Set.Ioi (0 : ℝ)) :
    ENNReal.ofReal (t : ℝ) ≤ firstExceedTime u ξ ↔ ξ (Iio t ×ˢ Ioi u) = 0 := by
  have hmono : ∀ s₁ s₂ : Set.Ioi (0 : ℝ), s₁ ≤ s₂ →
      ξ (Iio s₂ ×ˢ Ioi u) = 0 → ξ (Iio s₁ ×ˢ Ioi u) = 0 := fun s₁ s₂ h12 h0 ↦
    le_antisymm ((measure_mono (Set.prod_mono (Iio_subset_Iio h12) Subset.rfl)).trans_eq h0) zero_le
  have hmeas_set : MeasurableSet {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioi u) = 0} := by
    have hmon : Monotone (fun s : Set.Ioi (0 : ℝ) ↦ ξ (Iio s ×ˢ Ioi u)) := fun _ _ h ↦
      measure_mono (Set.prod_mono (Iio_subset_Iio h) Subset.rfl)
    exact measurableSet_eq_fun hmon.measurable measurable_const
  constructor
  · intro hge
    by_contra hne
    have hcov_r : ∃ r : Set.Ioi (0 : ℝ), r < t ∧ 0 < ξ (Iio r ×ˢ Ioi u) := by
      have hcov : Iio t ×ˢ Ioi u =
          ⋃ (q : {q : ℚ // 0 < q}) (_ : (q.val : ℝ) < (t : ℝ)),
            Iio ⟨(q.val : ℝ), show (0 : ℝ) <
                (q.val : ℝ) by exact_mod_cast q.property⟩ ×ˢ Ioi u := by
        ext ⟨s, z⟩
        simp only [mem_prod, mem_Iio, mem_Ioi, mem_iUnion]
        constructor
        · rintro ⟨hst, hzu⟩
          obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s : ℝ) < t from hst)
          have hqpos : (0 : ℚ) < q := by
            have : (0 : ℝ) < (q : ℝ) := lt_trans s.property hsq
            exact_mod_cast this
          exact ⟨⟨q, hqpos⟩, hqt, hsq, hzu⟩
        · rintro ⟨q, hqt, hsq, hzu⟩
          exact ⟨lt_trans hsq hqt, hzu⟩
      by_contra hall
      push Not at hall
      apply hne
      rw [hcov, measure_iUnion_null_iff]
      intro q
      rw [measure_iUnion_null_iff]
      intro hqt
      exact le_antisymm (hall ⟨(q.val : ℝ), show (0 : ℝ) <
          (q.val : ℝ) by exact_mod_cast q.property⟩ hqt)
        zero_le
    obtain ⟨r, hrt, hrpos⟩ := hcov_r
    have hsub_r : {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioi u) = 0} ⊆ Iio r := by
      intro s hs
      by_contra hnot
      exact hrpos.ne' (hmono r s (not_lt.mp hnot) hs)
    have hle : firstExceedTime u ξ ≤ ENNReal.ofReal (r : ℝ) := by
      rw [firstExceedTime, lintegral_indicator_one hmeas_set, ← timeLebesgue_Iio r]
      exact measure_mono hsub_r
    have hlt : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal (t : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff t.property).mpr hrt
    exact (lt_of_le_of_lt (hge.trans hle) hlt).false
  · intro h0
    have hsub : Iic t ⊆ {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioi u) = 0} :=
      fun s hs ↦ hmono s t hs h0
    rw [firstExceedTime, lintegral_indicator_one hmeas_set, ← timeLebesgue_Iic t]
    exact measure_mono hsub

private lemma poisson_zero_prob {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0 ≤ r) (hΛ : Λ A = ENNReal.ofReal r) :
    P {ω | N ω A = 0} = ENNReal.ofReal (Real.exp (-r)) := by
  have hlaw := hN.hasLaw hA (by rw [hΛ]; exact ENNReal.ofReal_lt_top)
  have h1 := hlaw.measure_eq (p := fun y : ℝ≥0∞ ↦ y = 0) (measurableSet_singleton 0)
  rw [show ({x : ℝ≥0∞ | x = 0} : Set ℝ≥0∞) = {0} from rfl,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at h1
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
  rw [hpre, poissonMeasure_singleton] at h1
  have hrate : ((Λ A).toNNReal : ℝ) = r := by
    change (Λ A).toReal = r
    rw [hΛ, ENNReal.toReal_ofReal hr]
  rw [hrate, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  exact h1

/-- Almost surely `0 < firstExceedTime u (N ω) < ∞` for a canonical planar Poisson random
measure. -/
theorem firstExceedTime_pos_lt_top_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) (u : ℝ) :
    ∀ᵐ ω ∂P, 0 < firstExceedTime u (N ω) ∧ firstExceedTime u (N ω) < ∞ := by
  let := hN.isProbabilityMeasure
  have hpos : ∀ᵐ ω ∂P, 0 < firstExceedTime u (N ω) := by
    have h0 : P {ω | firstExceedTime u (N ω) = 0} = 0 := by
      have hsub (n : ℕ) : {ω | firstExceedTime u (N ω) = 0} ⊆
          {ω | N ω (Iio ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩ ×ˢ Ioi u) ≠ 0} := by
        intro ω hω hzero
        have hge := (firstExceedTime_ge_iff u (N ω)
          ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩).mpr hzero
        rw [show firstExceedTime u (N ω) = 0 from hω] at hge
        have hpos' : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        exact hpos'.not_ge hge
      have hbound (n : ℕ) :
          P {ω | firstExceedTime u (N ω) = 0} ≤
            1 - ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))) := by
        refine (measure_mono (hsub n)).trans ?_
        let t_n : Set.Ioi (0 : ℝ) := ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩
        have hΛ : canonicalRecordIntensity (Iio t_n ×ˢ Ioi u) =
            ENNReal.ofReal (1 / ((n : ℝ) + 1) * Real.exp (-u)) := by
          rw [canonicalRecordIntensity_def, Measure.prod_prod, timeLebesgue_Iio,
            expValueMeasure_Ioi, ← ENNReal.ofReal_mul (by positivity)]
        have hm0 : MeasurableSet {ω | N ω (Iio t_n ×ˢ Ioi u) = 0} :=
          measurableSet_eq_fun ((Measure.measurable_coe
            (measurableSet_Iio.prod measurableSet_Ioi)).comp hN.measurable) measurable_const
        rw [show {ω | N ω (Iio t_n ×ˢ Ioi u) ≠ 0} = {ω | N ω (Iio t_n ×ˢ Ioi u) = 0}ᶜ from rfl,
          prob_compl_eq_one_sub hm0,
          poisson_zero_prob hN (measurableSet_Iio.prod measurableSet_Ioi) (by positivity) hΛ]
      have htend : Tendsto (fun n : ℕ ↦
          1 - ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1) * Real.exp (-u))) atTop (𝓝 0) := by
          simpa using (h1.mul_const (Real.exp (-u))).neg
        have h3 : Tendsto (fun n : ℕ ↦
            ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))))
            atTop (𝓝 (ENNReal.ofReal (Real.exp 0))) :=
          (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h2
        rw [Real.exp_zero, ENNReal.ofReal_one] at h3
        have h4 := (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp h3
        simpa [Function.comp_def] using h4
      exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) zero_le
    rw [ae_iff]
    have hset : {ω | ¬ 0 < firstExceedTime u (N ω)} = {ω | firstExceedTime u (N ω) = 0} := by
      ext ω; simp
    rw [hset]; exact h0
  have hlt : ∀ᵐ ω ∂P, firstExceedTime u (N ω) < ∞ := by
    have hinf : P {ω | firstExceedTime u (N ω) = ∞} = 0 := by
      have hsub : {ω | firstExceedTime u (N ω) = ∞} ⊆
          {ω | N ω (univ ×ˢ Ioi u) = 0} := by
        intro ω hω
        change N ω (univ ×ˢ Ioi u) = 0
        have hcov : (univ : Set (Set.Ioi (0 : ℝ))) ×ˢ Ioi u =
            ⋃ n : ℕ, Iio (⟨(n : ℝ) + 1, show (0 : ℝ) < (n : ℝ) + 1 by positivity⟩ :
              Set.Ioi (0 : ℝ)) ×ˢ Ioi u := by
          ext ⟨t, z⟩
          simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_Iio]
          constructor
          · intro hz
            obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
            exact ⟨n, show (t : ℝ) < (n : ℝ) + 1 by linarith, hz⟩
          · rintro ⟨_, _, hz⟩; exact hz
        rw [hcov, measure_iUnion_null_iff]
        intro n
        exact (firstExceedTime_ge_iff u (N ω)
          ⟨(n : ℝ) + 1, show (0 : ℝ) < (n : ℝ) + 1 by positivity⟩).mp
          (by rw [show firstExceedTime u (N ω) = ∞ from hω]; exact le_top)
      refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
      have hΛ : canonicalRecordIntensity (univ ×ˢ Ioi u) = ∞ := by
        rw [canonicalRecordIntensity_def, Measure.prod_prod, expValueMeasure_Ioi]
        have htu : timeLebesgue (univ : Set (Set.Ioi (0 : ℝ))) = ∞ := by
          rw [timeLebesgue_apply, image_univ, Subtype.range_coe, Real.volume_Ioi]
        rw [htu, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos (-u))).ne']
      have hae_top := hN.ae_eq_top (MeasurableSet.univ.prod measurableSet_Ioi) hΛ
      have hdisj : {ω | N ω (univ ×ˢ Ioi u) = 0} ⊆ {ω | N ω (univ ×ˢ Ioi u) ≠ ∞} := by
        intro ω hω
        change N ω (univ ×ˢ Ioi u) ≠ ∞
        rw [show N ω (univ ×ˢ Ioi u) = 0 from hω]
        exact ENNReal.zero_ne_top
      exact (measure_mono hdisj).trans (by simpa [ae_iff] using hae_top)
    rw [ae_iff]
    have hset : {ω | ¬ firstExceedTime u (N ω) < ∞} = {ω | firstExceedTime u (N ω) = ∞} := by
      ext ω; simp
    rw [hset]; exact hinf
  exact hpos.and hlt

/-- For a canonical planar Poisson random measure, `(firstExceedTime u (N ω)).toReal` has the
exponential distribution `expMeasure (Real.exp (-u))`. -/
theorem hasLaw_toReal_firstExceedTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) (u : ℝ) :
    HasLaw (fun ω ↦ (firstExceedTime u (N ω)).toReal) (expMeasure (Real.exp (-u))) P := by
  let := hN.isProbabilityMeasure
  let := isProbabilityMeasure_expMeasure (Real.exp_pos (-u))
  have hm : Measurable fun ω ↦ (firstExceedTime u (N ω)).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_firstExceedTime u).comp hN.measurable)
  refine ⟨hm.aemeasurable, ?_⟩
  have hIoi (x : ℝ) :
      (P.map fun ω ↦ (firstExceedTime u (N ω)).toReal) (Ioi x) =
        expMeasure (Real.exp (-u)) (Ioi x) := by
    rw [Measure.map_apply hm measurableSet_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure (Real.exp_pos (-u)) x]
    change P {ω | x < (firstExceedTime u (N ω)).toReal} = _
    by_cases hx : 0 < x
    · have hstrict : ∀ᵐ ω ∂P, firstExceedTime u (N ω) ≠ ENNReal.ofReal x := by
        have hsub : {ω | firstExceedTime u (N ω) = ENNReal.ofReal x} ⊆
            {ω | N ω (Iio ⟨x, hx⟩ ×ˢ Ioi u) = 0 ∧
              ∀ n : ℕ, 0 < N ω (Iio ⟨x + 1 / ((n : ℝ) + 1),
                show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩ ×ˢ Ioi u)} := by
          intro ω hω
          have hω' : firstExceedTime u (N ω) = ENNReal.ofReal x := hω
          refine ⟨(firstExceedTime_ge_iff u (N ω) ⟨x, hx⟩).mp (le_of_eq hω'.symm), fun n ↦ ?_⟩
          by_contra h0
          have h0' : N ω (Iio ⟨x + 1 / ((n : ℝ) + 1),
              show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩ ×ˢ Ioi u) = 0 :=
            le_antisymm (not_lt.mp h0) zero_le
          have hge := (firstExceedTime_ge_iff u (N ω)
            ⟨x + 1 / ((n : ℝ) + 1), show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩).mpr h0'
          rw [hω'] at hge
          have hlt : ENNReal.ofReal x < ENNReal.ofReal (x + 1 / ((n : ℝ) + 1)) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          exact hlt.not_ge hge
        have hnull_eq : P {ω | firstExceedTime u (N ω) = ENNReal.ofReal x} = 0 := by
          have hsub2 (n : ℕ) : {ω | firstExceedTime u (N ω) = ENNReal.ofReal x} ⊆
              {ω | N ω (Ico ⟨x, hx⟩ ⟨x + 1 / ((n : ℝ) + 1),
                show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩ ×ˢ Ioi u) ≠ 0} := by
            intro ω hω hzero
            have ⟨h1, h2⟩ := hsub hω
            let b_n : Set.Ioi (0 : ℝ) :=
              ⟨x + 1 / ((n : ℝ) + 1), show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩
            have hcov : Iio b_n ×ˢ Ioi u =
                (Iio ⟨x, hx⟩ ×ˢ Ioi u) ∪ (Ico ⟨x, hx⟩ b_n ×ˢ Ioi u) := by
              ext ⟨t, z⟩
              simp only [mem_prod, mem_Iio, mem_union, mem_Ico]
              constructor
              · rintro ⟨ht, hz⟩
                by_cases htx : (t : ℝ) < x
                · exact Or.inl ⟨htx, hz⟩
                · exact Or.inr ⟨⟨not_lt.mp htx, ht⟩, hz⟩
              · rintro (⟨ht, hz⟩ | ⟨⟨_, ht⟩, hz⟩)
                · exact ⟨lt_trans ht (show x < x + 1 / ((n : ℝ) + 1) by
                    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]), hz⟩
                · exact ⟨ht, hz⟩
            have hle : N ω (Iio b_n ×ˢ Ioi u) ≤
                N ω (Iio ⟨x, hx⟩ ×ˢ Ioi u) + N ω (Ico ⟨x, hx⟩ b_n ×ˢ Ioi u) := by
              rw [hcov]; exact measure_union_le _ _
            rw [h1, hzero, zero_add] at hle
            exact (h2 n).not_ge hle
          have hbound (n : ℕ) : P {ω | firstExceedTime u (N ω) = ENNReal.ofReal x} ≤
              1 - ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))) := by
            refine (measure_mono (hsub2 n)).trans ?_
            let a_n : Set.Ioi (0 : ℝ) := ⟨x, hx⟩
            let b_n : Set.Ioi (0 : ℝ) :=
              ⟨x + 1 / ((n : ℝ) + 1), show (0 : ℝ) < x + 1 / ((n : ℝ) + 1) by positivity⟩
            have hIco : timeLebesgue (Ico a_n b_n) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Ico a_n b_n =
                  Ico x (x + 1 / ((n : ℝ) + 1)) := by
                ext y
                simp only [mem_image, mem_Ico, Subtype.exists]
                exact ⟨fun ⟨t, _, ht, hty⟩ ↦ hty ▸ ht,
                  fun hy ↦ ⟨y, lt_of_lt_of_le hx hy.1, hy, rfl⟩⟩
              rw [timeLebesgue_apply, himg, Real.volume_Ico, add_sub_cancel_left]
            have hΛ : canonicalRecordIntensity (Ico a_n b_n ×ˢ Ioi u) =
                ENNReal.ofReal (1 / ((n : ℝ) + 1) * Real.exp (-u)) := by
              rw [canonicalRecordIntensity_def, Measure.prod_prod, hIco, expValueMeasure_Ioi,
                ← ENNReal.ofReal_mul (by positivity)]
            have hm0 : MeasurableSet {ω | N ω (Ico a_n b_n ×ˢ Ioi u) = 0} :=
              measurableSet_eq_fun ((Measure.measurable_coe
                (measurableSet_Ico.prod measurableSet_Ioi)).comp hN.measurable) measurable_const
            rw [show {ω | N ω (Ico a_n b_n ×ˢ Ioi u) ≠ 0} = {ω | N ω (Ico a_n b_n ×ˢ Ioi u) = 0}ᶜ
                from rfl, prob_compl_eq_one_sub hm0,
              poisson_zero_prob hN (measurableSet_Ico.prod measurableSet_Ioi) (by positivity) hΛ]
          have htend : Tendsto (fun n : ℕ ↦
              1 - ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))))
              atTop (𝓝 (0 : ℝ≥0∞)) := by
            have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1) * Real.exp (-u))) atTop (𝓝 0) := by
              simpa using (h1.mul_const (Real.exp (-u))).neg
            have h3 : Tendsto (fun n : ℕ ↦
                ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * Real.exp (-u)))))
                atTop (𝓝 (ENNReal.ofReal (Real.exp 0))) :=
              (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h2
            rw [Real.exp_zero, ENNReal.ofReal_one] at h3
            have h4 :=
              (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp h3
            simpa [Function.comp_def] using h4
          exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) zero_le
        rw [ae_iff]; simpa using hnull_eq
      have hae : {ω | x < (firstExceedTime u (N ω)).toReal} =ᵐ[P]
          {ω | N ω (Iio ⟨x, hx⟩ ×ˢ Ioi u) = 0} := by
        filter_upwards [firstExceedTime_pos_lt_top_ae hN u, hstrict] with ω ⟨_, hlt⟩ hne
        rw [← firstExceedTime_ge_iff u (N ω) ⟨x, hx⟩]
        constructor
        · intro hgt
          have hge : x ≤ (firstExceedTime u (N ω)).toReal := hgt.le
          simpa [ENNReal.ofReal_toReal hlt.ne] using ENNReal.ofReal_le_ofReal hge
        · intro hge
          have hgt : ENNReal.ofReal x < firstExceedTime u (N ω) := lt_of_le_of_ne hge hne.symm
          simpa [ENNReal.toReal_ofReal hx.le] using
            (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlt.ne).mpr hgt
      rw [measure_congr hae]
      have hΛ : canonicalRecordIntensity (Iio ⟨x, hx⟩ ×ˢ Ioi u) =
          ENNReal.ofReal (x * Real.exp (-u)) := by
        rw [canonicalRecordIntensity_def, Measure.prod_prod, timeLebesgue_Iio,
          expValueMeasure_Ioi, ← ENNReal.ofReal_mul hx.le]
      rw [poisson_zero_prob hN (measurableSet_Iio.prod measurableSet_Ioi)
        (mul_nonneg hx.le (Real.exp_pos (-u)).le) hΛ, ite_eq_left hx.le, mul_comm]
    · have hxle : x ≤ 0 := not_lt.mp hx
      have hae : {ω | x < (firstExceedTime u (N ω)).toReal} =ᵐ[P] univ := by
        filter_upwards [firstExceedTime_pos_lt_top_ae hN u] with ω ⟨hpos, hlt⟩
        exact ⟨fun _ ↦ mem_univ ω,
          fun _ ↦ lt_of_le_of_lt hxle (ENNReal.toReal_pos hpos.ne' hlt.ne)⟩
      rw [measure_congr hae, measure_univ]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxneg : ¬ (0 ≤ x) := not_le.mpr (lt_of_le_of_ne hxle hx0)
        simp [hxneg]
  let : IsProbabilityMeasure (P.map fun ω ↦ (firstExceedTime u (N ω)).toReal) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hcompl : Iic x = (Ioi x)ᶜ := by ext y; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    hIoi x]

end RecordValuePRM

end ProbabilityTheory

