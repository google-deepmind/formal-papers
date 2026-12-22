module

public import PaperLib.Probability.Queueing.StationaryLindley
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
public import TauCeti.Probability.Distributions.AtomMixture

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Waiting-Time Law of the $M/M/1$ Queue

This module develops the Pollaczek–Khinchine stationary waiting-time law of a single-server
FIFO $M/M/1$ queue, connects it to Loynes's all-time random-walk supremum measure for
asymmetric Laplace increments, and establishes stationary trajectory invariance, transient
tail convergence, and canonical product-space inhabitation:

1. **Idle weight and Pollaczek–Khinchine waiting-time measure**: `mm1IdleWeight`,
   `mm1WaitingMeasure`, probability-measure normalization, support on `[0, ∞)`, atom at zero,
   Dirac limit as `lam → 0`, and boundary vanishing outside `0 ≤ lam < mu`.
2. **CDF, tail survival, moments, variance, and MGF**: closed-form expressions for the
   cumulative distribution function, upper-tail probability, raw integer moments, mean,
   variance, exponential integrability threshold `t < mu - lam`, and moment-generating function.
3. **Pollaczek–Khinchine / Loynes invariance and identification**: exact invariance of
   `mm1WaitingMeasure lam mu` under `lindleyKernel (asymmetricLaplaceMeasure 0 lam mu)` and
   equality with `lindleyStationaryMeasure (asymmetricLaplaceMeasure 0 lam mu)`.
4. **Canonical $M/M/1$ queue predicate, stationary trajectories, transient convergence, and
   witnesses**: `IsMM1Queue`, independence of `W_n` from `(S_n, A_n)`, preservation of the
   stationary waiting-time law across all steps, convergence of `P.real {ω | t < W_n(ω)}` from
   any nonnegative independent initial waiting time, and the canonical stationary path measure
   `mm1StationaryPathMeasure` with concrete evaluation at `(1 / 2, 1)` and critical sharpness
   at `(1, 1)`.

## Main declarations

- `ProbabilityTheory.mm1IdleWeight`, `ProbabilityTheory.mm1WaitingMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_mm1WaitingMeasure`,
  `ProbabilityTheory.mm1WaitingMeasure_real_singleton_zero`.
- `ProbabilityTheory.cdf_mm1WaitingMeasure`,
  `ProbabilityTheory.measureReal_Ioi_mm1WaitingMeasure`,
  `ProbabilityTheory.integral_pow_mm1WaitingMeasure`,
  `ProbabilityTheory.integral_id_mm1WaitingMeasure`,
  `ProbabilityTheory.variance_id_mm1WaitingMeasure`,
  `ProbabilityTheory.integrable_exp_mul_mm1WaitingMeasure_iff`,
  `ProbabilityTheory.mgf_id_mm1WaitingMeasure`.
- `ProbabilityTheory.invariant_lindleyKernel_mm1WaitingMeasure`,
  `ProbabilityTheory.mm1WaitingMeasure_eq_lindleyStationaryMeasure`.
- `ProbabilityTheory.IsMM1Queue`, `ProbabilityTheory.IsMM1Queue.indepFun_lindleyWait_pair`,
  `ProbabilityTheory.IsMM1Queue.hasLaw_lindleyWait_mm1WaitingMeasure`,
  `ProbabilityTheory.IsMM1Queue.tendsto_measureReal_Ioi_lindleyWait`,
  `ProbabilityTheory.mm1StationaryPathMeasure`.

## References

* Sergio Palomo, Jamol Pender, *The Maximum Overlap Time in the M/M/1 Queue*, arXiv:2311.04387
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Idle Weight and Pollaczek–Khinchine Waiting-Time Measure -/

section IdleWeightAndMeasure

/-- Clamped server idle probability $1 - \lambda / \mu \in [0, 1]$ of an $M/M/1$ queue with
arrival rate `lam` and service rate `mu`. -/
def mm1IdleWeight (lam mu : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - lam / mu)

/-- Definitional formula for `ProbabilityTheory.mm1IdleWeight`. -/
lemma mm1IdleWeight_def (lam mu : ℝ) :
    mm1IdleWeight lam mu = Set.projIcc 0 1 zero_le_one (1 - lam / mu) := rfl

@[simp, grind =]
lemma coe_mm1IdleWeight_of_nonneg_of_le {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam ≤ mu) :
    (mm1IdleWeight lam mu : ℝ) = 1 - lam / mu := by
  rw [mm1IdleWeight_def]
  have hmem : 1 - lam / mu ∈ Icc (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le (hlam.trans hmu) with rfl | hmu_pos
    · simp
    · exact ⟨sub_nonneg.mpr ((div_le_one hmu_pos).mpr hmu),
        sub_le_self 1 (div_nonneg hlam hmu_pos.le)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- In the strictly positive subcritical regime `0 < lam < mu`, `mm1IdleWeight lam mu ≠ 1`. -/
theorem mm1IdleWeight_ne_one_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    mm1IdleWeight lam mu ≠ 1 := fun h ↦ by
  have hval := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_mm1IdleWeight_of_nonneg_of_le hlam.le hmu.le, Icc.coe_one] at hval
  linarith [div_pos hlam (hlam.trans hmu)]

@[simp]
lemma mm1IdleWeight_zero_left (mu : ℝ) : mm1IdleWeight 0 mu = 1 := by ext; simp [mm1IdleWeight_def]

/-- The Pollaczek–Khinchine stationary waiting-time measure of an $M/M/1$ queue with arrival
rate `lam` and service rate `mu`: for `0 ≤ lam < mu`, the mixture placing atom weight
`1 - lam / mu` at `0` and weight `lam / mu` on `expMeasure (mu - lam)`, and `0` otherwise. -/
def mm1WaitingMeasure (lam mu : ℝ) : Measure ℝ :=
  if 0 ≤ lam ∧ lam < mu then (expMeasure (mu - lam)).atomMixture 0 (mm1IdleWeight lam mu) else 0

/-- Definitional unfolding of `ProbabilityTheory.mm1WaitingMeasure`. -/
lemma mm1WaitingMeasure_def (lam mu : ℝ) :
    mm1WaitingMeasure lam mu = if 0 ≤ lam ∧ lam < mu then
      (expMeasure (mu - lam)).atomMixture 0 (mm1IdleWeight lam mu) else 0 := rfl

/-- Evaluation of `mm1WaitingMeasure` in the subcritical regime `0 ≤ lam < mu`. -/
theorem mm1WaitingMeasure_of_nonneg_of_lt {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    mm1WaitingMeasure lam mu = (expMeasure (mu - lam)).atomMixture 0 (mm1IdleWeight lam mu) := by
  rw [mm1WaitingMeasure_def, ite_eq_left ⟨hlam, hmu⟩]

@[simp] lemma mm1WaitingMeasure_of_neg {lam : ℝ} (hlam : lam < 0) (mu : ℝ) :
    mm1WaitingMeasure lam mu = 0 := by
  rw [mm1WaitingMeasure_def, ite_eq_right (fun h ↦ not_le_of_gt hlam h.1)]

@[simp] lemma mm1WaitingMeasure_of_le {lam mu : ℝ} (hmu : mu ≤ lam) :
    mm1WaitingMeasure lam mu = 0 := by
  rw [mm1WaitingMeasure_def, ite_eq_right (fun h ↦ not_lt_of_ge hmu h.2)]

@[simp, grind =] lemma mm1WaitingMeasure_zero_left {mu : ℝ} (hmu : 0 < mu) :
    mm1WaitingMeasure 0 mu = Measure.dirac 0 := by
  rw [mm1WaitingMeasure_of_nonneg_of_lt le_rfl hmu, mm1IdleWeight_zero_left,
    Measure.atomMixture_one]

/-- For `0 ≤ lam < mu`, `mm1WaitingMeasure lam mu` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    IsProbabilityMeasure (mm1WaitingMeasure lam mu) := by
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu]; infer_instance

/-- `mm1WaitingMeasure lam mu` assigns zero mass to `(-∞, 0)` for all `lam, mu : ℝ`. -/
@[simp] theorem mm1WaitingMeasure_Iio_zero (lam mu : ℝ) :
    mm1WaitingMeasure lam mu (Iio 0) = 0 := by
  rw [mm1WaitingMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_apply _ _ _ measurableSet_Iio]
    have hexp : expMeasure (mu - lam) (Iio 0) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact (ae_pos_expMeasure (mu - lam)).mono fun x hx hmem ↦ not_lt.mpr hx.le hmem
    simp [hexp]
  · simp

/-- Real mass of `mm1WaitingMeasure lam mu` at `{0}` in the subcritical regime `0 ≤ lam < mu`. -/
@[simp] theorem mm1WaitingMeasure_real_singleton_zero {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : lam < mu) : (mm1WaitingMeasure lam mu).real {0} = 1 - lam / mu := by
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu, Measure.atomMixture_real_singleton,
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le, measureReal_def, measure_singleton]
  simp

end IdleWeightAndMeasure

/-! ### 2. CDF, Tail Survival, Moments, Variance, and Moment-Generating Function -/

section MomentsAndTransforms

/-- Closed-form cumulative distribution function of `mm1WaitingMeasure lam mu` for
`0 ≤ lam < mu`. -/
theorem cdf_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) (t : ℝ) :
    cdf (mm1WaitingMeasure lam mu) t =
      if 0 ≤ t then 1 - (lam / mu) * Real.exp (-(mu - lam) * t) else 0 := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu, Measure.cdf_atomMixture,
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le, cdf_expMeasure_eq hsub]
  split_ifs with ht
  · rw [show -((mu - lam) * t) = -(mu - lam) * t by ring]; ring
  · ring

/-- Real-valued upper-tail probability `(mm1WaitingMeasure lam mu).real (Ioi t)` for
`0 ≤ lam < mu`. -/
theorem measureReal_Ioi_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    (t : ℝ) :
    (mm1WaitingMeasure lam mu).real (Ioi t) =
      if 0 ≤ t then (lam / mu) * Real.exp (-(mu - lam) * t) else 1 := by
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam hmu
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_mm1WaitingMeasure hlam hmu t]
  split_ifs <;> ring

/-- Real-valued upper-tail probability on `t ≥ 0`:
`(mm1WaitingMeasure lam mu).real (Ioi t) = (lam / mu) * exp (-(mu - lam) * t)`. -/
theorem measureReal_Ioi_mm1WaitingMeasure_of_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam)
    (hmu : lam < mu) (ht : 0 ≤ t) :
    (mm1WaitingMeasure lam mu).real (Ioi t) = (lam / mu) * Real.exp (-(mu - lam) * t) := by
  rw [measureReal_Ioi_mm1WaitingMeasure hlam hmu t, ite_eq_left ht]

/-- Every integer power `x ↦ x ^ p` is integrable under `mm1WaitingMeasure lam mu` for all
parameters `lam, mu : ℝ`. -/
theorem integrable_pow_mm1WaitingMeasure (lam mu : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (mm1WaitingMeasure lam mu) := by
  rw [mm1WaitingMeasure_def]
  split_ifs with h
  · exact _root_.Integrable.atomMixture (integrable_pow_expMeasure (sub_pos.mpr h.2) p) 0
      (mm1IdleWeight lam mu)
  · exact integrable_zero_measure

/-- Positive integer raw moments of `mm1WaitingMeasure lam mu` for `0 ≤ lam < mu` and `1 ≤ p`:
`∫ x, x ^ p ∂mm1WaitingMeasure lam mu = (lam / mu) * (p! / (mu - lam) ^ p)`. -/
theorem integral_pow_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ x, x ^ p ∂mm1WaitingMeasure lam mu =
      (lam / mu) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu,
    Measure.integral_atomMixture _ _ _ _ (integrable_pow_expMeasure hsub p),
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le, integral_pow_expMeasure hsub p,
    zero_pow hp0, smul_zero, zero_add, smul_eq_mul]
  ring

/-- Pollaczek–Khinchine mean waiting time of the $M/M/1$ queue (`0 ≤ lam < mu`):
`∫ x, x ∂mm1WaitingMeasure lam mu = lam / (mu * (mu - lam))`. -/
theorem integral_id_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    ∫ x, x ∂mm1WaitingMeasure lam mu = lam / (mu * (mu - lam)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hmu_pos : 0 < mu := lt_of_le_of_lt hlam hmu
  have h := integral_pow_mm1WaitingMeasure hlam hmu le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h]
  field_simp [hmu_pos.ne', hsub.ne']

/-- The identity belongs to `L²(mm1WaitingMeasure lam mu)` for all `lam, mu : ℝ`. -/
theorem memLp_id_mm1WaitingMeasure (lam mu : ℝ) :
    MemLp id 2 (mm1WaitingMeasure lam mu) := by
  rw [mm1WaitingMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_def]
    have hdirac : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by simp)
    exact (hdirac.smul_measure (by simp)).add_measure
      ((memLp_id_expMeasure (sub_pos.mpr h.2)).smul_measure (by simp))
  · simp

/-- Variance of `mm1WaitingMeasure lam mu` for `0 ≤ lam < mu`:
`Var[id; mm1WaitingMeasure lam mu] = lam * (2 * mu - lam) / (mu ^ 2 * (mu - lam) ^ 2)`. -/
theorem variance_id_mm1WaitingMeasure {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu) :
    variance id (mm1WaitingMeasure lam mu) =
      lam * (2 * mu - lam) / (mu ^ 2 * (mu - lam) ^ 2) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hmu_pos : 0 < mu := lt_of_le_of_lt hlam hmu
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu,
    Measure.variance_id_atomMixture _ 0 _ (memLp_id_expMeasure hsub),
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le,
    variance_id_expMeasure hsub, integral_id_expMeasure hsub]
  field_simp [hmu_pos.ne', hsub.ne']
  ring

/-- Exact exponential-moment integrability domain of `mm1WaitingMeasure lam mu` for
`0 < lam < mu`: `x ↦ exp (t * x)` is integrable iff `t < mu - lam`. -/
theorem integrable_exp_mul_mm1WaitingMeasure_iff {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * x)) (mm1WaitingMeasure lam mu) ↔ t < mu - lam := by
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam.le hmu,
    Measure.integrable_atomMixture_iff _ 0
      (mm1IdleWeight_ne_one_of_pos_of_lt hlam hmu),
    integrable_exp_mul_expMeasure_iff (sub_pos.mpr hmu)]

/-- Pollaczek–Khinchine moment-generating function of `mm1WaitingMeasure lam mu` for
`0 ≤ lam < mu` and `t < mu - lam`. -/
theorem mgf_id_mm1WaitingMeasure {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : lam < mu)
    (ht : t < mu - lam) :
    mgf id (mm1WaitingMeasure lam mu) t =
      (1 - lam / mu) + (lam / mu) * ((mu - lam) / (mu - lam - t)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hexp_mem : t ∈ integrableExpSet id
      ((expMeasure (mu - lam)).atomMixture 0 (mm1IdleWeight lam mu)) := by
    rw [Measure.integrableExpSet_id_atomMixture]
    split_ifs with hw
    · exact mem_univ t
    · rwa [integrableExpSet_id_expMeasure hsub, mem_Iio]
  rw [mm1WaitingMeasure_of_nonneg_of_lt hlam hmu,
    Measure.mgf_id_atomMixture _ 0 _ t hexp_mem,
    coe_mm1IdleWeight_of_nonneg_of_le hlam hmu.le, mgf_id_expMeasure hsub ht]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

end MomentsAndTransforms

/-! ### 3. Pollaczek–Khinchine / Loynes Invariance and Identification -/

section PollaczekKhinchineInvariance

private lemma cdf_lindleyKernel_bind_of_nonneg {μZ π : Measure ℝ}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure π] {x : ℝ} (hx : 0 ≤ x) :
    cdf (lindleyKernel μZ ∘ₘ π) x = ∫ w, cdf μZ (x - w) ∂π := by
  have _ : IsProbabilityMeasure (lindleyKernel μZ ∘ₘ π) := inferInstance
  have hmeas : Measurable (fun w ↦ lindleyKernel μZ w (Iic x)) :=
    Kernel.measurable_coe _ measurableSet_Iic
  have hfin : ∀ᵐ w ∂π, lindleyKernel μZ w (Iic x) < ⊤ :=
    ae_of_all _ fun w ↦ measure_lt_top (lindleyKernel μZ w) (Iic x)
  rw [cdf_eq_real, measureReal_def, Measure.bind_apply measurableSet_Iic (Kernel.aemeasurable _),
    ← integral_toReal hmeas.aemeasurable hfin]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hpre : lindleyStep w ⁻¹' Iic x = Iic (x - w) := by
    ext z
    simp only [mem_preimage, mem_Iic, lindleyStep_apply, max_le_iff]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hx, by linarith⟩⟩
  rw [← measureReal_def, lindleyKernel_apply,
    map_measureReal_apply (measurable_lindleyStep_left w) measurableSet_Iic, hpre, ← cdf_eq_real]

private lemma integrable_cdf_sub {ν π : Measure ℝ} [IsProbabilityMeasure π] (x : ℝ) :
    Integrable (fun w ↦ cdf ν (x - w)) π := by
  have hmeas : Measurable (fun w ↦ cdf ν (x - w)) :=
    (monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id)
  refine (integrable_const (1 : ℝ)).mono hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg ν _), Real.norm_eq_abs, abs_one]
  exact cdf_le_one ν _

private lemma intervalIntegral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ w in a..b, Real.exp (c * w)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ w : ℝ, HasDerivAt (fun y ↦ Real.exp (c * y) / c) (Real.exp (c * w)) w := fun w ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    convert (h1.exp).div_const c using 1
    field_simp [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun w ↦ (hd w).deriv)
    (fun w _ ↦ (hd w).differentiableAt) (by fun_prop)]
  ring

private lemma integral_expMeasure_asymmetricLaplace_cdf {lam mu x : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) (hx : 0 ≤ x) :
    ∫ w, cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w) ∂expMeasure (mu - lam) =
      1 + ((mu - lam) / (lam + mu)) * Real.exp (-(mu * x)) -
        Real.exp (-(mu - lam) * x) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hsum : 0 < lam + mu := add_pos hlam hmu_pos
  have _ : IsProbabilityMeasure (asymmetricLaplaceMeasure 0 lam mu) :=
    isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  have hint_Ioi : IntegrableOn (fun w ↦
      ((mu - lam) * Real.exp (-((mu - lam) * w))) *
        cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w)) (Ioi 0) := by
    simpa [smul_eq_mul] using
      (integrable_expMeasure_iff_integrableOn_Ioi hsub _).mp (integrable_cdf_sub x)
  rw [integral_expMeasure_eq_integral_Ioi hsub]
  simp only [smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi hx))]
  have hIoc : (∫ w in Ioc 0 x, ((mu - lam) * Real.exp (-((mu - lam) * w))) *
        cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w)) =
      (1 - Real.exp (-(mu - lam) * x)) -
        ((mu - lam) / (lam + mu)) * (Real.exp (-(mu - lam) * x) - Real.exp (-(mu * x))) := by
    have hcongr : EqOn
        (fun w ↦ ((mu - lam) * Real.exp (-((mu - lam) * w))) *
          cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w))
        (fun w ↦ (mu - lam) * Real.exp (-(mu - lam) * w) -
          (lam * (mu - lam) / (lam + mu) * Real.exp (-(mu * x))) * Real.exp (lam * w))
        (Ioc 0 x) := fun w hw ↦ by
      dsimp only; rw [cdf_asymmetricLaplaceMeasure_eq hlam hmu_pos 0 (x - w)]
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · simp only [sub_self, le_refl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one, neg_mul]
        have hexp_eq : Real.exp (-(mu * w)) * Real.exp (lam * w) =
            Real.exp (-((mu - lam) * w)) := by rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc (lam * (mu - lam) / (lam + mu)), hexp_eq]
        field_simp [hsum.ne']; ring
      · rw [ite_eq_right (not_le.mpr (sub_pos.mpr hlt))]
        have hexp_eq : Real.exp (-(mu - lam) * w) * Real.exp (-(mu * (x - w - 0))) =
            Real.exp (-(mu * x)) * Real.exp (lam * w) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [show -((mu - lam) * w) = -(mu - lam) * w by ring]
        linear_combination -(lam * (mu - lam) / (lam + mu)) * hexp_eq
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 x)
        (Continuous.intervalIntegrable (by fun_prop) 0 x),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_mul_real (neg_ne_zero.mpr hsub.ne') 0 x,
      intervalIntegral_exp_mul_real hlam.ne' 0 x]
    have hprod : Real.exp (-(mu * x)) * Real.exp (lam * x) = Real.exp (-(mu - lam) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [mul_zero, Real.exp_zero, neg_mul]
    rw [neg_mul] at hprod
    field_simp [hsub.ne', hlam.ne', hsum.ne']
    linear_combination -(mu - lam) * hprod
  have hIoi : (∫ w in Ioi x, ((mu - lam) * Real.exp (-((mu - lam) * w))) *
        cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w)) =
      ((mu - lam) / (lam + mu)) * Real.exp (-(mu - lam) * x) := by
    have hcongr : EqOn
        (fun w ↦ ((mu - lam) * Real.exp (-((mu - lam) * w))) *
          cdf (asymmetricLaplaceMeasure 0 lam mu) (x - w))
        (fun w ↦ (mu * (mu - lam) / (lam + mu) * Real.exp (lam * x)) * Real.exp (-mu * w))
        (Ioi x) := fun w (hw : x < w) ↦ by
      dsimp only
      rw [cdf_asymmetricLaplaceMeasure_eq hlam hmu_pos 0 (x - w),
        ite_eq_left (sub_nonpos.mpr hw.le)]
      have hexp_eq : Real.exp (-((mu - lam) * w)) * Real.exp (lam * (x - w - 0)) =
          Real.exp (lam * x) * Real.exp (-mu * w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (mu * (mu - lam) / (lam + mu)) * hexp_eq
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hmu_pos) x]
    have hexp_eq : Real.exp (lam * x) * Real.exp (-mu * x) = Real.exp (-(mu - lam) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [neg_mul] at hexp_eq ⊢
    field_simp [hmu_pos.ne', hsum.ne']
    linear_combination hexp_eq
  rw [hIoc, hIoi]
  field_simp [hsum.ne']
  ring

/-- **Pollaczek–Khinchine Invariance**: for `0 < lam < mu`, `mm1WaitingMeasure lam mu` is an
invariant probability measure of `lindleyKernel (asymmetricLaplaceMeasure 0 lam mu)`. -/
theorem invariant_lindleyKernel_mm1WaitingMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    (lindleyKernel (asymmetricLaplaceMeasure 0 lam mu)).Invariant
      (mm1WaitingMeasure lam mu) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hsum : 0 < lam + mu := add_pos hlam hmu_pos
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  let π := mm1WaitingMeasure lam mu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  have _ : IsProbabilityMeasure (lindleyKernel μZ ∘ₘ π) := inferInstance
  rw [Kernel.Invariant]
  apply Measure.eq_of_cdf
  ext x
  by_cases hx : 0 ≤ x
  · rw [cdf_lindleyKernel_bind_of_nonneg hx, cdf_mm1WaitingMeasure hlam.le hmu x, ite_eq_left hx]
    change ∫ w, cdf μZ (x - w) ∂mm1WaitingMeasure lam mu = _
    rw [mm1WaitingMeasure_of_nonneg_of_lt hlam.le hmu,
      Measure.integral_atomMixture _ 0 _ _ (integrable_cdf_sub x),
      coe_mm1IdleWeight_of_nonneg_of_le hlam.le hmu.le, sub_zero, smul_eq_mul, smul_eq_mul,
      integral_expMeasure_asymmetricLaplace_cdf hlam hmu hx]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [cdf_asymmetricLaplaceMeasure_eq hlam hmu_pos 0 0, ite_eq_left le_rfl]
      simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      field_simp [hmu_pos.ne', hsum.ne']; ring
    · rw [cdf_asymmetricLaplaceMeasure_eq hlam hmu_pos 0 x,
        ite_eq_right (not_le.mpr hx_pos), sub_zero]
      field_simp [hmu_pos.ne', hsum.ne']; ring
  · have hbind_Iio : (lindleyKernel μZ ∘ₘ π) (Iio 0) = 0 := by
      rw [Measure.bind_apply measurableSet_Iio (Kernel.aemeasurable _)]
      exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ measurableSet_Iio)).mpr
        (ae_of_all _ (lindleyKernel_Iio_zero μZ))
    rw [cdf_eq_real, measureReal_def,
      measure_mono_null (fun y hy ↦ lt_of_le_of_lt hy (lt_of_not_ge hx)) hbind_Iio,
      ENNReal.toReal_zero, cdf_mm1WaitingMeasure hlam.le hmu x, ite_eq_right hx]

/-- **Pollaczek–Khinchine / Loynes Identification**: for `0 < lam < mu`,
`mm1WaitingMeasure lam mu` equals `lindleyStationaryMeasure (asymmetricLaplaceMeasure 0 lam mu)`. -/
theorem mm1WaitingMeasure_eq_lindleyStationaryMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    mm1WaitingMeasure lam mu =
      lindleyStationaryMeasure (asymmetricLaplaceMeasure 0 lam mu) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have _ : IsProbabilityMeasure (asymmetricLaplaceMeasure 0 lam mu) :=
    isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have hneg : ∫ z, z ∂asymmetricLaplaceMeasure 0 lam mu < 0 := by
    rw [integral_id_asymmetricLaplaceMeasure hlam hmu_pos 0, zero_add, sub_neg]
    exact inv_strictAnti₀ hlam hmu
  exact eq_lindleyStationaryMeasure_of_invariant
    (integrable_id_asymmetricLaplaceMeasure 0 lam mu) hneg
    (invariant_lindleyKernel_mm1WaitingMeasure hlam hmu)

end PollaczekKhinchineInvariance

/-! ### 4. Canonical $M/M/1$ Queue Predicate, Stationary Trajectories, and Transient Convergence -/

section MM1QueueProcess

/-- Canonical probabilistic specification of a single-server FIFO $M/M/1$ queue on `(Ω, P)` with
arrival rate `lam`, service rate `mu`, service-time sequence `S : ℕ → Ω → ℝ`, and interarrival
sequence `A : ℕ → Ω → ℝ`. -/
structure IsMM1Queue {Ω : Type*} [MeasurableSpace Ω] (lam mu : ℝ) (S A : ℕ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  /-- Every service time `S n` is measurable. -/
  measurable_service : ∀ n, Measurable (S n)
  /-- Every interarrival time `A n` is measurable. -/
  measurable_arrival : ∀ n, Measurable (A n)
  /-- Every service time `S n` has law `expMeasure mu` under `P`. -/
  hasLaw_service : ∀ n, HasLaw (S n) (expMeasure mu) P
  /-- Every interarrival time `A n` has law `expMeasure lam` under `P`. -/
  hasLaw_arrival : ∀ n, HasLaw (A n) (expMeasure lam) P
  /-- Within each cycle `n`, `S n` and `A n` are independent under `P`. -/
  indepFun_step : ∀ n, IndepFun (S n) (A n) P
  /-- Across cycles `n : ℕ`, the pairs `(S n, A n)` are mutually independent under `P`. -/
  iIndepFun_pair : iIndepFun (fun n ω ↦ (S n ω, A n ω)) P

/-- Unfolding characterization of `ProbabilityTheory.IsMM1Queue`. -/
@[simp, grind =]
theorem isMM1Queue_iff {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ}
    {P : Measure Ω} :
    IsMM1Queue lam mu S A P ↔
      (∀ n, Measurable (S n)) ∧ (∀ n, Measurable (A n)) ∧
      (∀ n, HasLaw (S n) (expMeasure mu) P) ∧ (∀ n, HasLaw (A n) (expMeasure lam) P) ∧
      (∀ n, IndepFun (S n) (A n) P) ∧ iIndepFun (fun n ω ↦ (S n ω, A n ω)) P :=
  ⟨fun h ↦ ⟨h.measurable_service, h.measurable_arrival, h.hasLaw_service, h.hasLaw_arrival,
      h.indepFun_step, h.iIndepFun_pair⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

namespace IsMM1Queue

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}

/-- On a probability space, an $M/M/1$ queue has strictly positive arrival rate `0 < lam`. -/
theorem lam_pos [IsProbabilityMeasure P] (hQ : IsMM1Queue lam mu S A P) : 0 < lam :=
  pos_of_hasLaw_expMeasure (hQ.hasLaw_arrival 0)

/-- On a probability space, an $M/M/1$ queue has strictly positive service rate `0 < mu`. -/
theorem mu_pos [IsProbabilityMeasure P] (hQ : IsMM1Queue lam mu S A P) : 0 < mu :=
  pos_of_hasLaw_expMeasure (hQ.hasLaw_service 0)

/-- Joint law of the `n`-th service and interarrival pair `(S n, A n)` on a finite measure
space. -/
theorem hasLaw_pair [IsFiniteMeasure P] (hQ : IsMM1Queue lam mu S A P) (n : ℕ) :
    HasLaw (fun ω ↦ (S n ω, A n ω)) ((expMeasure mu).prod (expMeasure lam)) P :=
  (hQ.indepFun_step n).hasLaw_prod (hQ.hasLaw_service n) (hQ.hasLaw_arrival n)

/-- Net-increment law: for each `n : ℕ`, `S n - A n` has law
`asymmetricLaplaceMeasure 0 lam mu`. -/
theorem hasLaw_sub_asymmetricLaplaceMeasure (hQ : IsMM1Queue lam mu S A P) (n : ℕ) :
    HasLaw (fun ω ↦ S n ω - A n ω) (asymmetricLaplaceMeasure 0 lam mu) P := by
  simpa only [zero_add] using (hQ.indepFun_step n).hasLaw_asymmetricLaplaceMeasure
    (hQ.hasLaw_service n) (hQ.hasLaw_arrival n) 0

private lemma measurable_pair (hQ : IsMM1Queue lam mu S A P) (n : ℕ) :
    Measurable (fun ω ↦ (S n ω, A n ω)) :=
  (hQ.measurable_service n).prodMk (hQ.measurable_arrival n)

private lemma measurable_sub (hQ : IsMM1Queue lam mu S A P) (n : ℕ) :
    Measurable (fun ω ↦ S n ω - A n ω) :=
  (hQ.measurable_service n).sub (hQ.measurable_arrival n)

private lemma iIndepFun_sub (hQ : IsMM1Queue lam mu S A P) :
    iIndepFun (fun n ω ↦ S n ω - A n ω) P :=
  hQ.iIndepFun_pair.comp (fun _ ↦ fun p : ℝ × ℝ ↦ p.1 - p.2)
    (fun _ ↦ measurable_fst.sub measurable_snd)

end BasicProperties

section TrajectoryAndConvergence

private lemma tendsto_measure_zero_lindleyWait_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {Zseq : Ω → WalkStepSpace}
    (hZseq_mp : MeasurePreserving Zseq P (walkStepLaw μZ)) (t : ℝ) :
    Tendsto (fun n ↦ P {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t}) atTop
      (𝓝 (lindleyStationaryMeasure μZ (Iic t))) := by
  have hfin_sup_law (n : ℕ) : P {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t} =
      walkStepLaw μZ {u | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k u) ≤ t} := by
    have hm : MeasurableSet {u : WalkStepSpace | lindleyWait 0 u (fun _ ↦ 0) n ≤ t} :=
      measurableSet_le (measurable_lindleyWait measurable_const
        (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const)) measurable_const
    change P (Zseq ⁻¹' {u : WalkStepSpace | lindleyWait 0 u (fun _ ↦ 0) n ≤ t}) = _
    rw [hZseq_mp.measure_preimage hm.nullMeasurableSet,
      ← (measurePreserving_walkPrefixRev μZ n).measure_preimage hm.nullMeasurableSet]
    congr 1; ext u; exact iff_of_eq (congrArg (· ≤ t) (lindleyWait_zero_walkPrefixRev u n))
  simp_rw [hfin_sup_law]
  have hmeas_set (n : ℕ) : MeasurableSet {u : WalkStepSpace |
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k u) ≤ t} := by
    rw [show {u : WalkStepSpace | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k u) ≤ t} =
        ⋂ k ∈ Finset.range (n + 1), {u | walkPartialSum k u ≤ t} by
      ext u; simp [Finset.sup'_le_iff]]
    exact Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_le (measurable_walkPartialSum k) measurable_const
  have hinter_eq : walkStepLaw μZ (⋂ n : ℕ, {u : WalkStepSpace |
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k u) ≤ t}) = lindleyStationaryMeasure μZ (Iic t) := by
    rw [lindleyStationaryMeasure_def,
      Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Iic]
    refine measure_congr ?_
    filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with u hbdd
    change (u ∈ ⋂ n : ℕ, {u | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ walkPartialSum k u) ≤ t}) ↔ lindleyAllTimeSup u ≤ t
    rw [mem_iInter]
    simp only [mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_range, lindleyAllTimeSup_def,
      ciSup_le_iff hbdd]
    exact ⟨fun h n ↦ h n n (Nat.lt_succ_self n), fun h _ k _ ↦ h k⟩
  rw [← hinter_eq]
  exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas_set n).nullMeasurableSet)
    (fun _ _ hmn u hu ↦ Finset.sup'_le _ _ fun k hk ↦
      (Finset.le_sup' (fun j ↦ walkPartialSum j u)
        (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)))).trans hu)
    ⟨0, measure_ne_top _ _⟩

private lemma lindleyWait_eq_sub_zero (w₀ : ℝ) (s a : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ s a n = lindleyWait w₀ (fun k ↦ s k - a k) (fun _ ↦ 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lindleyWait_succ, ih, sub_eq_add_neg, add_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- If `W₀` is measurable and independent of the full innovation sequence `(S, A)`, then at
every step `n : ℕ` the waiting time `W_n` is independent of `(S n, A n)`. -/
theorem indepFun_lindleyWait_pair (hQ : IsMM1Queue lam mu S A P) {W₀ : Ω → ℝ}
    (hW₀_meas : Measurable W₀) (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P)
    (n : ℕ) :
    IndepFun (fun ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
      (fun ω ↦ (S n ω, A n ω)) P := by
  let U : ℕ → Ω → ℝ × ℝ := fun k ω ↦ (S k ω, A k ω)
  have hU_meas : ∀ k, Measurable (U k) := hQ.measurable_pair
  have hpref_meas : Measurable (fun ω (i : Fin n) ↦ U i ω) :=
    measurable_pi_iff.mpr fun i ↦ hU_meas i
  have hpref_pair : IndepFun (fun ω ↦ (W₀ ω, fun i : Fin n ↦ U i ω)) (U n) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (μ := P)
      (hW₀_meas.prodMk hpref_meas).aemeasurable (hU_meas n).aemeasurable).mpr ?_
    have h1 : P.map (fun ω ↦ (W₀ ω, (fun i : Fin n ↦ U i ω, U n ω))) =
        (P.map W₀).prod (P.map (fun ω ↦ (fun i : Fin n ↦ U i ω, U n ω))) :=
      (indepFun_iff_map_prod_eq_prod_map_map (μ := P) hW₀_meas.aemeasurable
        (hpref_meas.prodMk (hU_meas n)).aemeasurable).mp
        (hW₀_indep.comp measurable_id
          ((measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply i.val).prodMk
            (measurable_pi_apply n)))
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (μ := P) hpref_meas.aemeasurable
      (hU_meas n).aemeasurable).mp (hQ.iIndepFun_pair.indepFun_prefix hU_meas n)
    have h3 : P.map (fun ω ↦ (W₀ ω, fun i : Fin n ↦ U i ω)) =
        (P.map W₀).prod (P.map (fun ω (i : Fin n) ↦ U i ω)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (μ := P) hW₀_meas.aemeasurable
        hpref_meas.aemeasurable).mp
        (hW₀_indep.comp measurable_id
          (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply i.val))
    change P.map (MeasurableEquiv.prodAssoc.symm ∘
      fun ω ↦ (W₀ ω, (fun i : Fin n ↦ U i ω, U n ω))) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _)
      (hW₀_meas.prodMk (hpref_meas.prodMk (hU_meas n))), h1, h2, h3]
    exact (Measure.prod_eq fun s t hs ht ↦ by
      rw [Measure.map_apply (MeasurableEquiv.measurable _) (hs.prod ht),
        Measure.prod_apply ((MeasurableEquiv.measurable _) (hs.prod ht)), Measure.prod_apply hs]
      have hslice (x : ℝ) : (P.map (fun ω (i : Fin n) ↦ U i ω)).prod (P.map (U n))
          (Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t))) =
          (P.map (fun ω (i : Fin n) ↦ U i ω)) (Prod.mk x ⁻¹' s) * (P.map (U n)) t := by
        rw [show Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t)) =
          (Prod.mk x ⁻¹' s) ×ˢ t from rfl, Measure.prod_prod]
      simp_rw [hslice]
      exact lintegral_mul_const _ (measurable_measure_prodMk_left hs)).symm
  let Φ : ℝ × (Fin n → ℝ × ℝ) → ℝ := fun p ↦
    lindleyWait p.1 (fun j ↦ if h : j < n then (p.2 ⟨j, h⟩).1 else 0)
      (fun j ↦ if h : j < n then (p.2 ⟨j, h⟩).2 else 0) n
  have hΦ_meas : Measurable Φ :=
    measurable_lindleyWait measurable_fst
      (fun k hk ↦ by
        simp only [hk, ↓reduceDIte]
        exact measurable_fst.comp ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd))
      (fun k hk ↦ by
        simp only [hk, ↓reduceDIte]
        exact measurable_snd.comp ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd))
  have hWn_eq : (fun ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) =
      Φ ∘ (fun ω ↦ (W₀ ω, fun i : Fin n ↦ U i ω)) := by
    ext ω; exact lindleyWait_congr_of_lt (fun j hj ↦ by simp [U, hj]) (fun j hj ↦ by simp [U, hj])
  rw [hWn_eq]
  exact hpref_pair.comp hΦ_meas measurable_id

/-- **Stationary Trajectory Law**: in an underloaded $M/M/1$ queue (`lam < mu`), if `W₀` is
measurable, independent of `(S, A)`, and distributed according to `mm1WaitingMeasure lam mu`,
then every customer's waiting time `W_n` has law `mm1WaitingMeasure lam mu`. -/
theorem hasLaw_lindleyWait_mm1WaitingMeasure (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) :
    HasLaw (fun ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
      (mm1WaitingMeasure lam mu) P := by
  have hlam : 0 < lam := hQ.lam_pos
  have hmu_pos : 0 < mu := hQ.mu_pos
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  let π := mm1WaitingMeasure lam mu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  let Z : ℕ → Ω → ℝ := fun k ω ↦ S k ω - A k ω
  have hW₀Z : IndepFun W₀ (fun ω k ↦ Z k ω) P :=
    hW₀_indep.comp measurable_id
      (measurable_pi_iff.mpr fun k ↦
        (measurable_fst.sub measurable_snd).comp (measurable_pi_apply k))
  have hmc : HasLaw (fun ω m ↦ lindleyWait (W₀ ω) (fun k ↦ Z k ω) (fun _ ↦ 0) m)
      (markovChainLaw π (lindleyKernel μZ)) P :=
    hasLaw_lindleyWait_markovChainLaw hW₀_meas hW₀_law hQ.measurable_sub hQ.iIndepFun_sub
      hQ.hasLaw_sub_asymmetricLaplaceMeasure hW₀Z
  have hinv : (lindleyKernel μZ).Invariant π :=
    invariant_lindleyKernel_mm1WaitingMeasure hlam hmu
  have hshift := hmc.processShift_markovChainLaw hinv n
  have heval0 : HasLaw (fun x : ℕ → ℝ ↦ x 0) π (markovChainLaw π (lindleyKernel μZ)) :=
    ⟨(measurable_pi_apply 0).aemeasurable, markovChainLaw_map_eval_zero π (lindleyKernel μZ)⟩
  refine (heval0.fun_comp hshift).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [processShift_apply, Nat.add_zero]
  exact lindleyWait_eq_sub_zero (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n

/-- **Transient Waiting-Time Convergence**: in an underloaded $M/M/1$ queue (`lam < mu`), for
any measurable, almost surely nonnegative initial waiting time `W₀` independent of `(S, A)`,
the upper-tail probability `P.real {ω | t < W_n(ω)}` converges as `n → ∞` to
`(mm1WaitingMeasure lam mu).real (Ioi t)` for every `t : ℝ`. -/
theorem tendsto_measureReal_Ioi_lindleyWait (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_nonneg : 0 ≤ᵐ[P] W₀)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (t : ℝ) :
    Tendsto
      (fun n ↦ P.real {ω | t < lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((mm1WaitingMeasure lam mu).real (Ioi t))) := by
  have hlam : 0 < lam := hQ.lam_pos
  have hmu_pos : 0 < mu := hQ.mu_pos
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have hint : Integrable id μZ := integrable_id_asymmetricLaplaceMeasure 0 lam mu
  have hneg : ∫ z, z ∂μZ < 0 := by
    rw [integral_id_asymmetricLaplaceMeasure hlam hmu_pos 0, zero_add, sub_neg]
    exact inv_strictAnti₀ hlam hmu
  let Zseq : Ω → WalkStepSpace := fun ω k ↦ S k ω - A k ω
  have hZseq_meas : Measurable Zseq := measurable_pi_iff.mpr hQ.measurable_sub
  have hZseq_law : HasLaw Zseq (walkStepLaw μZ) P := by
    rw [walkStepLaw_def]
    exact hQ.iIndepFun_sub.hasLaw_infinitePi hQ.hasLaw_sub_asymmetricLaplaceMeasure
      hZseq_meas.aemeasurable
  have hW₀Z : IndepFun W₀ Zseq P :=
    hW₀_indep.comp measurable_id
      (measurable_pi_iff.mpr fun k ↦
        (measurable_fst.sub measurable_snd).comp (measurable_pi_apply k))
  have hjoint_law : HasLaw (fun ω ↦ (W₀ ω, Zseq ω)) ((P.map W₀).prod (walkStepLaw μZ)) P :=
    hW₀Z.hasLaw_prod (hasLaw_map hW₀_meas.aemeasurable) hZseq_law
  have hZseq_mp : MeasurePreserving Zseq P (walkStepLaw μZ) :=
    (measurePreserving_snd.comp_hasLaw hjoint_law).measurePreserving hZseq_meas
  let Wn : ℕ → Ω → ℝ := fun n ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n
  have hWn_meas (n : ℕ) : Measurable (Wn n) :=
    measurable_lindleyWait hW₀_meas (fun k _ ↦ hQ.measurable_service k)
      (fun k _ ↦ hQ.measurable_arrival k)
  have hbot : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W₀ ω + walkPartialSum n (Zseq ω)) atTop atBot :=
    (hZseq_mp.quasiMeasurePreserving.ae (ae_tendsto_walkPartialSum_atBot hint hneg)).mono
      fun ω hω ↦ tendsto_atBot_add_const_left atTop (W₀ ω) hω
  have hlim_zero : Tendsto (fun n ↦ P {ω | t < W₀ ω + walkPartialSum n (Zseq ω)})
      atTop (𝓝 0) := by
    have hinter : P (⋂ n : ℕ, {ω : Ω | ∃ k ≥ n, t < W₀ ω + walkPartialSum k (Zseq ω)}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hbot] with ω hω
      simp only [mem_iInter, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt]
      exact eventually_atTop.mp (hω.eventually (eventually_le_atBot t))
    have htend : Tendsto (fun n ↦ P {ω | ∃ k ≥ n, t < W₀ ω + walkPartialSum k (Zseq ω)})
        atTop (𝓝 0) := by
      rw [← hinter]
      refine tendsto_measure_iInter_atTop (fun n ↦ ?_)
        (fun _ _ hmn _ ⟨k, hk, h⟩ ↦ ⟨k, hmn.trans hk, h⟩) ⟨0, measure_ne_top P _⟩
      rw [show {ω : Ω | ∃ k ≥ n, t < W₀ ω + walkPartialSum k (Zseq ω)} =
        ⋃ k ≥ n, {ω | t < W₀ ω + walkPartialSum k (Zseq ω)} by ext ω; simp]
      exact (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_lt
        measurable_const (hW₀_meas.add ((measurable_walkPartialSum k).comp hZseq_meas)))
        |>.nullMeasurableSet
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ⟨n, le_rfl, hω⟩)
  have hlim_sup : Tendsto (fun n ↦ P {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t}) atTop
      (𝓝 (mm1WaitingMeasure lam mu (Iic t))) := by
    rw [mm1WaitingMeasure_eq_lindleyStationaryMeasure hlam hmu]
    exact tendsto_measure_zero_lindleyWait_Iic hint hneg hZseq_mp t
  have hlim_zero_real : Tendsto (fun n ↦ P.real {ω | t < W₀ ω + walkPartialSum n (Zseq ω)})
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_zero
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using h
  have hlim_sup_real : Tendsto (fun n ↦ P.real {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t})
      atTop (𝓝 ((mm1WaitingMeasure lam mu).real (Iic t))) := by
    have h := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim_sup
    simpa only [Function.comp_def, measureReal_def] using h
  have hupper (n : ℕ) :
      P.real {ω | Wn n ω ≤ t} ≤ P.real {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t} := by
    refine ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (hW₀_nonneg.mono fun ω hω hle ↦ ?_))
    have hle' : lindleyWait (W₀ ω) (Zseq ω) (fun _ ↦ 0) n ≤ t := by
      rwa [← lindleyWait_eq_sub_zero]
    exact (le_max_right _ _).trans
      ((lindleyWait_eq_max_sup'_partialSum hω (Zseq ω) (fun _ ↦ 0) n) ▸ hle')
  have hlower (n : ℕ) :
      P.real {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t} -
        P.real {ω | t < W₀ ω + walkPartialSum n (Zseq ω)} ≤ P.real {ω | Wn n ω ≤ t} := by
    have hunion : P {ω | lindleyWait 0 (Zseq ω) (fun _ ↦ 0) n ≤ t} ≤
        P {ω | Wn n ω ≤ t} + P {ω | t < W₀ ω + walkPartialSum n (Zseq ω)} := by
      refine (measure_mono_ae (hW₀_nonneg.mono fun ω hω hle ↦ ?_)).trans (measure_union_le _ _)
      by_cases hgt : t < W₀ ω + walkPartialSum n (Zseq ω)
      · exact Or.inr hgt
      · left
        change lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n ≤ t
        rw [lindleyWait_eq_sub_zero,
          lindleyWait_eq_max_sup'_partialSum hω (Zseq ω) (fun _ ↦ 0) n,
          show lindleyPartialSum (Zseq ω) (fun _ ↦ 0) 0 n = walkPartialSum n (Zseq ω) by
            simp [lindleyPartialSum_def, walkPartialSum_def]]
        exact max_le (not_lt.mp hgt) hle
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hunion
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
    simp only [measureReal_def] at hreal ⊢
    linarith
  have hlim_Iic : Tendsto (fun n ↦ P.real {ω | Wn n ω ≤ t}) atTop
      (𝓝 ((mm1WaitingMeasure lam mu).real (Iic t))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hlim_sup_real.sub hlim_zero_real) hlim_sup_real hlower hupper
  have hcompl_P (n : ℕ) : P.real {ω | t < Wn n ω} = 1 - P.real {ω | Wn n ω ≤ t} := by
    rw [show {ω | t < Wn n ω} = ({ω | Wn n ω ≤ t})ᶜ by ext ω; simp,
      measureReal_compl (measurableSet_le (hWn_meas n) measurable_const), probReal_univ]
  have hcompl_mm1 : (mm1WaitingMeasure lam mu).real (Ioi t) =
      1 - (mm1WaitingMeasure lam mu).real (Iic t) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  simp_rw [show (fun n ↦ P.real {ω | t < lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n}) =
    fun n ↦ P.real {ω | t < Wn n ω} from rfl, hcompl_P, hcompl_mm1]
  exact tendsto_const_nhds.sub hlim_Iic

/-- Specialization of `tendsto_measureReal_Ioi_lindleyWait` to an initially empty $M/M/1$ queue
(`W₀ = 0`). -/
theorem tendsto_measureReal_Ioi_lindleyWait_zero (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) (t : ℝ) :
    Tendsto
      (fun n ↦ P.real {ω | t < lindleyWait 0 (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((mm1WaitingMeasure lam mu).real (Ioi t))) :=
  hQ.tendsto_measureReal_Ioi_lindleyWait hmu measurable_const (ae_of_all _ fun _ ↦ le_rfl)
    (indepFun_const_left 0 _) t

end TrajectoryAndConvergence

end IsMM1Queue

end MM1QueueProcess

/-! ### 5. Canonical Stationary Product Space and Concrete Witnesses -/

section StationaryPathMeasureAndWitnesses

/-- The canonical stationary path measure on `ℝ × (ℕ → ℝ × ℝ)` coupling an initial waiting time
drawn from `mm1WaitingMeasure lam mu` with an independent i.i.d. sequence of
`expMeasure mu × expMeasure lam` service and interarrival pairs. -/
def mm1StationaryPathMeasure (lam mu : ℝ) : Measure (ℝ × (ℕ → ℝ × ℝ)) :=
  (mm1WaitingMeasure lam mu).prod
    (Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam))

/-- Definitional formula for `ProbabilityTheory.mm1StationaryPathMeasure`. -/
lemma mm1StationaryPathMeasure_def (lam mu : ℝ) :
    mm1StationaryPathMeasure lam mu =
      (mm1WaitingMeasure lam mu).prod
        (Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) := rfl

private lemma isProbabilityMeasure_mm1InnovationLaw {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) :
    IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure (hlam.trans hmu)
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  infer_instance

/-- In the subcritical regime `0 < lam < mu`, `mm1StationaryPathMeasure lam mu` is a
probability measure. -/
theorem isProbabilityMeasure_mm1StationaryPathMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    IsProbabilityMeasure (mm1StationaryPathMeasure lam mu) := by
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ := isProbabilityMeasure_mm1InnovationLaw hlam hmu
  rw [mm1StationaryPathMeasure_def]
  infer_instance

private lemma measurePreserving_fst_mm1StationaryPathMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    MeasurePreserving Prod.fst (mm1StationaryPathMeasure lam mu) (mm1WaitingMeasure lam mu) := by
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ := isProbabilityMeasure_mm1InnovationLaw hlam hmu
  rw [mm1StationaryPathMeasure_def]
  exact measurePreserving_fst

private lemma measurePreserving_snd_mm1StationaryPathMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    MeasurePreserving Prod.snd (mm1StationaryPathMeasure lam mu)
      (Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) := by
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ := isProbabilityMeasure_mm1InnovationLaw hlam hmu
  rw [mm1StationaryPathMeasure_def]
  exact measurePreserving_snd

/-- Under `mm1StationaryPathMeasure lam mu` (`0 < lam < mu`), the coordinate processes
`S n p = (p.2 n).1` and `A n p = (p.2 n).2` form a canonical $M/M/1$ queue. -/
theorem isMM1Queue_mm1StationaryPathMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    IsMM1Queue lam mu (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2)
      (mm1StationaryPathMeasure lam mu) := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure (hlam.trans hmu)
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  have hmp_snd := measurePreserving_snd_mm1StationaryPathMeasure hlam hmu
  have hpair_mp (n : ℕ) : MeasurePreserving (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ p.2 n)
      (mm1StationaryPathMeasure lam mu) ((expMeasure mu).prod (expMeasure lam)) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) n).comp hmp_snd
  refine ⟨fun n ↦ measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd),
    fun n ↦ measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd),
    fun n ↦ (measurePreserving_fst.comp (hpair_mp n)).hasLaw,
    fun n ↦ (measurePreserving_snd.comp (hpair_mp n)).hasLaw,
    fun n ↦ (indepFun_iff_hasLaw_prodMk_prod
      (measurePreserving_fst.comp (hpair_mp n)).hasLaw
      (measurePreserving_snd.comp (hpair_mp n)).hasLaw).mpr (hpair_mp n).hasLaw, ?_⟩
  have hc : iIndepFun (fun n (u : ℕ → ℝ × ℝ) ↦ u n)
      (Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hc ⊢
  intro S sets hsets
  have hpre (k : ℕ) : (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ p.2 k) ⁻¹' sets k =
      Prod.snd ⁻¹' ((fun u : ℕ → ℝ × ℝ ↦ u k) ⁻¹' sets k) := rfl
  simp_rw [hpre, ← preimage_iInter₂]
  have hm (k : ℕ) (hk : k ∈ S) : MeasurableSet ((fun u : ℕ → ℝ × ℝ ↦ u k) ⁻¹' sets k) :=
    (measurable_pi_apply k) (hsets k hk)
  rw [hmp_snd.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet, hc S hsets]
  exact Finset.prod_congr rfl fun k hk ↦
    (hmp_snd.measure_preimage (hm k hk).nullMeasurableSet).symm

/-- Under `mm1StationaryPathMeasure lam mu` (`0 < lam < mu`), the initial waiting-time
coordinate `Prod.fst` has law `mm1WaitingMeasure lam mu`. -/
theorem hasLaw_fst_mm1StationaryPathMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    HasLaw Prod.fst (mm1WaitingMeasure lam mu) (mm1StationaryPathMeasure lam mu) :=
  (measurePreserving_fst_mm1StationaryPathMeasure hlam hmu).hasLaw

/-- Under `mm1StationaryPathMeasure lam mu` (`0 < lam < mu`), the initial waiting time
`Prod.fst` and the innovation trajectory `Prod.snd` are independent. -/
theorem indepFun_fst_snd_mm1StationaryPathMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) :
    IndepFun Prod.fst Prod.snd (mm1StationaryPathMeasure lam mu) := by
  have _ := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_fst_mm1StationaryPathMeasure hlam hmu)
    (measurePreserving_snd_mm1StationaryPathMeasure hlam hmu).hasLaw).mpr HasLaw.id

/-- Concrete benchmark evaluation at `(lam, mu) = (1 / 2, 1)`: idle atom `1 / 2`, mean waiting
time `1`, variance `3`, and moment-generating function `(1 - t) / (1 - 2 * t)` at
`t = 1 / 4` equal to `3 / 2`. -/
theorem mm1WaitingMeasure_half_one_stats :
    (mm1WaitingMeasure (1 / 2) 1).real {0} = 1 / 2 ∧
      (∫ x, x ∂mm1WaitingMeasure (1 / 2) 1) = 1 ∧
      variance id (mm1WaitingMeasure (1 / 2) 1) = 3 ∧
      mgf id (mm1WaitingMeasure (1 / 2) 1) (1 / 4) = 3 / 2 := by
  have hlam : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mm1WaitingMeasure_real_singleton_zero hlam hmu]; norm_num
  · rw [integral_id_mm1WaitingMeasure hlam hmu]; norm_num
  · rw [variance_id_mm1WaitingMeasure hlam hmu]; norm_num
  · rw [mgf_id_mm1WaitingMeasure hlam hmu (by norm_num : (1 / 4 : ℝ) < 1 - 1 / 2)]; norm_num

/-- Hypothesis-sharpness check at the critical boundary `lam = mu = 1`: `mm1WaitingMeasure 1 1`
degenerates to `0` and is not a probability measure. -/
theorem mm1WaitingMeasure_critical_one_one :
    mm1WaitingMeasure 1 1 = 0 ∧ ¬ IsProbabilityMeasure (mm1WaitingMeasure 1 1) := by
  refine ⟨mm1WaitingMeasure_of_le le_rfl, fun h ↦ ?_⟩
  have huniv := h.measure_univ
  rw [mm1WaitingMeasure_of_le le_rfl] at huniv
  simp at huniv

end StationaryPathMeasureAndWitnesses

end ProbabilityTheory

end
