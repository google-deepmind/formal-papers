module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import TauCeti.Probability.Distributions.Poisson.Zero.Truncated

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Mixed Zero-Truncated Poisson, Zero-Truncated Mixed Poisson, and Valero et al. (2010)

Develops the zero-truncated Poisson (ZTP) family extended to rate `r = 0` via `Measure.dirac 1`,
its probability-generating function and moment inversion `ztpMeanInv`, strict convexity of the
ZTP second moment as a function of the mean, mixed zero-truncated Poisson (MZTP) distributions with
strict overdispersion relative to the mean-matched ZTP law, zero-truncated mixed Poisson (ZTMP)
distributions with the inclusion ZTMP ⊆ MZTP, and the Valero et al. (2010) analytic PGF necessity
criterion proving ZTMP ⊂ MZTP is strict.

## Main declarations

- **ZTP family & PGF**: `ProbabilityTheory.ztPoissonMeasure`, `ProbabilityTheory.ztpPgfFun`,
  `ProbabilityTheory.continuous_ztpPgfFun_fst`, `ProbabilityTheory.pgf_ztPoissonMeasure`.
- **ZTP moments, inversion & second-moment strict convexity**: `ProbabilityTheory.ztpMean`,
  `ProbabilityTheory.ztpVar`, `ProbabilityTheory.integral_id_map_cast_ztPoissonMeasure`,
  `ProbabilityTheory.integral_sq_map_cast_ztPoissonMeasure`,
  `ProbabilityTheory.variance_id_map_cast_ztPoissonMeasure`,
  `ProbabilityTheory.ztpMean_continuousOn`, `ProbabilityTheory.ztpMean_strictMonoOn`,
  `ProbabilityTheory.tendsto_ztpMean_atTop`, `ProbabilityTheory.existsUnique_ztpMean_eq`,
  `ProbabilityTheory.ztpMeanInv`, `ProbabilityTheory.ztpSecondMomentOfMean`,
  `ProbabilityTheory.strictConvexOn_ztpSecondMomentOfMean`.
- **MZTP distributions & strict overdispersion**: `ProbabilityTheory.mixedZTPoissonMeasure`,
  `ProbabilityTheory.pgf_mixedZTPoissonMeasure`,
  `ProbabilityTheory.integrable_natCast_mixedZTPoissonMeasure_iff`,
  `ProbabilityTheory.integral_natCast_mixedZTPoissonMeasure`,
  `ProbabilityTheory.memLp_two_natCast_mixedZTPoissonMeasure_iff`,
  `ProbabilityTheory.integral_natCast_sq_mixedZTPoissonMeasure`,
  `ProbabilityTheory.variance_mixedZTPoissonMeasure`,
  `ProbabilityTheory.variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure`.
- **ZTMP distributions, ZTMP ⊆ MZTP & Valero et al. (2010)**:
  `ProbabilityTheory.ztMixedPoissonMeasure`, `ProbabilityTheory.IsMixedPoisson`,
  `ProbabilityTheory.IsMixedZTPoisson`, `ProbabilityTheory.IsZTMixedPoisson`,
  `ProbabilityTheory.isMixedZTPoisson_ztMixedPoissonMeasure`, `ProbabilityTheory.ztmpPgfComplex`,
  `ProbabilityTheory.ztmpPgfComplex_ofReal_eq_pgf`,
  `ProbabilityTheory.analyticOnNhd_ztmpPgfComplex`,
  `ProbabilityTheory.tendsto_ztmpPgfComplex_atBot`,
  `ProbabilityTheory.not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot`.
- **Witnesses**: `ProbabilityTheory.isMixedZTPoisson_dirac_one`,
  `ProbabilityTheory.not_isZTMixedPoisson_dirac_one`,
  `ProbabilityTheory.isZTMixedPoisson_cond_compl_zero_geometricMeasure`,
  `ProbabilityTheory.not_isMixedZTPoisson_dirac_two`,
  `ProbabilityTheory.variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure_twoPoint`.

## References

* Marta Pérez-Casany, Ariel Duarte-López, Jordi Valero, *Exploring the Zipf Distribution Through
  the Lens of Mixtures*, arXiv:2511.11530 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Private analytic and measure-theoretic helpers -/

private lemma one_sub_exp_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) := by
  rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; exact hr

private lemma exp_sub_one_pos {r : ℝ} (hr : 0 < r) : 0 < Real.exp r - 1 := by
  linarith [Real.add_one_lt_exp hr.ne']

private lemma exp_sub_one_sub_self_pos {r : ℝ} (hr : 0 < r) : 0 < Real.exp r - 1 - r := by
  linarith [Real.add_one_lt_exp hr.ne']

private lemma measure_eq_dirac_of_ae_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ] {a : α}
    (h : ∀ᵐ x ∂μ, x = a) : μ = Measure.dirac a := by
  ext s hs
  have hcompl : μ {a}ᶜ = 0 := ae_iff.mp h
  by_cases ha : a ∈ s
  · have hμsc : μ sᶜ = 0 :=
      measure_mono_null (t := {a}ᶜ) (fun x hx hxa ↦ hx (Set.mem_singleton_iff.mp hxa ▸ ha)) hcompl
    rw [measure_compl hs (measure_ne_top μ s), measure_univ] at hμsc
    rw [le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hμsc), Measure.dirac_apply_of_mem ha]
  · simp [Measure.dirac_apply, ha,
      measure_mono_null (t := {a}ᶜ) (fun x hx hxa ↦ ha (Set.mem_singleton_iff.mp hxa ▸ hx)) hcompl]

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    Integrable (fun k : ℕ ↦ z ^ k) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_pow, mul_comm (|z| ^ _)] using
    (TauCeti.Probability.hasSum_pow_poissonMeasure r |z|).summable

private lemma integrable_exp_mul_nnreal (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ]
    {t : ℝ} (ht : t ≤ 0) : Integrable (fun r : ℝ≥0 ↦ Real.exp (t * (r : ℝ))) ρ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun r ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht r.coe_nonneg))

private lemma hasDerivAt_exp_sub_one_div_exp_neg {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ x / (1 - Real.exp (-x)))
      ((Real.exp r - 1 - r) / ((Real.exp r - 1) * (1 - Real.exp (-r)))) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-r)) r :=
    (((hasDerivAt_neg r).exp).const_sub 1).congr_deriv (by ring)
  refine ((hasDerivAt_id' r).div h1 (one_sub_exp_neg_pos hr).ne').congr_deriv ?_
  have hexp_ne : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
  have hE : Real.exp r - 1 ≠ 0 := (exp_sub_one_pos hr).ne'
  rw [Real.exp_neg]; field_simp

private lemma exp_half_sub_exp_neg_half_gt {r : ℝ} (hr : 0 < r) :
    r < Real.exp (r / 2) - Real.exp (-(r / 2)) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (x / 2) - Real.exp (-(x / 2)) - x
  have hderiv : ∀ x : ℝ, HasDerivAt g
      ((1 / 2) * (Real.exp (x / 2) + Real.exp (-(x / 2))) - 1) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).div_const 2).exp
    have h2 := (((hasDerivAt_id' x).div_const 2).neg).exp
    exact ((h1.sub h2).sub (hasDerivAt_id' x)).congr_deriv (by
      simp only [Pi.neg_apply]; ring)
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hderiv x).deriv]
    have hpos : 0 < Real.exp (-(x / 2)) * (Real.exp (x / 2) - 1) ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (exp_sub_one_pos (half_pos hx)).ne')
    have hm : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : Real.exp (-(x / 2)) * (Real.exp (x / 2) ^ 2) = Real.exp (x / 2) := by
      rw [sq, ← mul_assoc, hm, one_mul]
    have hid : (1 / 2) * (Real.exp (x / 2) + Real.exp (-(x / 2))) - 1 =
        (1 / 2) * (Real.exp (-(x / 2)) * (Real.exp (x / 2) - 1) ^ 2) := by
      calc (1 / 2) * (Real.exp (x / 2) + Real.exp (-(x / 2))) - 1
          = (1 / 2) * (Real.exp (x / 2) - 2 + Real.exp (-(x / 2))) := by ring
        _ = (1 / 2) * (Real.exp (-(x / 2)) * (Real.exp (x / 2) ^ 2) -
              2 * (Real.exp (-(x / 2)) * Real.exp (x / 2)) + Real.exp (-(x / 2))) := by
            rw [hsq, hm, mul_one]
        _ = (1 / 2) * (Real.exp (-(x / 2)) * (Real.exp (x / 2) - 1) ^ 2) := by ring
    rw [hid]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
  dsimp only [g] at h0; norm_num at h0; linarith

private lemma exp_sub_one_sq_sub_sq_mul_exp_pos {r : ℝ} (hr : 0 < r) :
    0 < (Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r := by
  have hsq : r ^ 2 < (Real.exp (r / 2) - Real.exp (-(r / 2))) ^ 2 := by
    have hlt := exp_half_sub_exp_neg_half_gt hr; nlinarith
  have hid : (Real.exp (r / 2) - Real.exp (-(r / 2))) ^ 2 * Real.exp r = (Real.exp r - 1) ^ 2 := by
    have h1 : Real.exp r = Real.exp (r / 2) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
    have h2 : Real.exp (-(r / 2)) * Real.exp (r / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h1, ← mul_pow, sub_mul, ← sq, ← h1, h2]
  nlinarith [Real.exp_pos r]

private lemma integral_pos_of_pos_on_Ioi {ρ : Measure ℝ≥0} [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) {g : ℝ≥0 → ℝ} (hg_nn : ∀ r : ℝ≥0, 0 ≤ g r)
    (hg_pos : ∀ r : ℝ≥0, 0 < r → 0 < g r) (hg_int : Integrable g ρ) :
    0 < ∫ r : ℝ≥0, g r ∂ρ := by
  refine lt_of_le_of_ne (integral_nonneg hg_nn) fun h0 ↦ ?_
  have hae : g =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0.symm
  exact hρ (measure_eq_dirac_of_ae_eq (hae.mono fun r hr ↦ by
    by_contra hne; exact (hg_pos r (pos_iff_ne_zero.mpr hne)).ne' hr))

/-! ### The Zero-Truncated Poisson (ZTP) family on `[0, ∞)` -/

/-- Zero-truncated Poisson distribution extended continuously to rate `0` via `Measure.dirac 1`.
For `r ≠ 0`, `ztPoissonMeasure r = (poissonMeasure r)[|{0}ᶜ]`. -/
noncomputable def ztPoissonMeasure (r : ℝ≥0) : Measure ℕ :=
  if r = 0 then Measure.dirac 1 else (poissonMeasure r)[|{0}ᶜ]

/-- Definitional unfolding of `ProbabilityTheory.ztPoissonMeasure`. -/
lemma ztPoissonMeasure_def (r : ℝ≥0) :
    ztPoissonMeasure r = if r = 0 then Measure.dirac 1 else (poissonMeasure r)[|{0}ᶜ] := by rfl

/-- At rate `0`, `ztPoissonMeasure 0` is `Measure.dirac 1`. -/
@[simp, grind =] theorem ztPoissonMeasure_zero : ztPoissonMeasure 0 = Measure.dirac 1 := by
  simp [ztPoissonMeasure_def]

/-- For nonzero rate `r ≠ 0`, `ztPoissonMeasure r = (poissonMeasure r)[|{0}ᶜ]`. -/
theorem ztPoissonMeasure_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) :
    ztPoissonMeasure r = (poissonMeasure r)[|{0}ᶜ] := by simp [ztPoissonMeasure_def, hr]

/-- Every `ztPoissonMeasure r` (`r : ℝ≥0`) is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_ztPoissonMeasure (r : ℝ≥0) :
    IsProbabilityMeasure (ztPoissonMeasure r) := by
  by_cases hr : r = 0
  · subst hr; rw [ztPoissonMeasure_zero]; infer_instance
  · rw [ztPoissonMeasure_of_ne_zero hr]
    exact TauCeti.Probability.isProbabilityMeasure_poissonMeasure_cond_compl_zero hr

/-- `ztPoissonMeasure` depends measurably on the rate parameter `r : ℝ≥0`. -/
@[fun_prop] theorem measurable_ztPoissonMeasure : Measurable ztPoissonMeasure := by
  simp_rw [funext ztPoissonMeasure_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.cond_const TauCeti.Probability.measurable_poissonMeasure
      (measurableSet_singleton 0).compl)

/-- Every `ztPoissonMeasure r` assigns zero mass to `{0}`. -/
@[simp] theorem ztPoissonMeasure_singleton_zero (r : ℝ≥0) : ztPoissonMeasure r {0} = 0 := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ztPoissonMeasure_of_ne_zero hr]; exact cond_compl_singleton_apply_self

/-- Every `ztPoissonMeasure r` assigns zero real mass to `{0}`. -/
@[simp] theorem ztPoissonMeasure_real_singleton_zero (r : ℝ≥0) :
    (ztPoissonMeasure r).real {0} = 0 := by simp [Measure.real]

/-- Real singleton mass of `ztPoissonMeasure r` at `k : ℕ` for all `r : ℝ≥0` and `k : ℕ`. -/
theorem ztPoissonMeasure_real_singleton (r : ℝ≥0) (k : ℕ) :
    (ztPoissonMeasure r).real {k} =
      if r = 0 then (if k = 1 then 1 else 0)
      else if k = 0 then 0 else (r : ℝ) ^ k / (k ! * (Real.exp (r : ℝ) - 1)) := by
  by_cases hr : r = 0
  · subst hr; simp only [ztPoissonMeasure_zero, ↓reduceIte]
    by_cases hk : k = 1 <;> simp [hk, Ne.symm]
  · rw [ztPoissonMeasure_of_ne_zero hr, ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
    by_cases hk : k = 0
    · subst hk; simp [cond_compl_singleton_apply_self, Measure.real]
    · simp [hk, TauCeti.Probability.poissonMeasure_cond_compl_zero_real_singleton hk]

/-- Real singleton mass of `ztPoissonMeasure r` at `k ≠ 0` when `r ≠ 0`. -/
theorem ztPoissonMeasure_real_singleton_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    (ztPoissonMeasure r).real {k} = (r : ℝ) ^ k / (k ! * (Real.exp (r : ℝ) - 1)) := by
  rw [ztPoissonMeasure_real_singleton]; simp [hr, hk]

/-- Exponentially damped PMF formula `exp (-r) * r^k / ((1 - exp (-r)) * k!)` for `r ≠ 0`,
`k ≠ 0`. -/
theorem ztPoissonMeasure_real_singleton_exp_neg {r : ℝ≥0} (hr : r ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    (ztPoissonMeasure r).real {k} =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((1 - Real.exp (-(r : ℝ))) * k !) := by
  rw [ztPoissonMeasure_real_singleton_of_ne_zero hr hk, Real.exp_neg]
  have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hexp_ne : Real.exp (r : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : Real.exp (r : ℝ) - 1 ≠ 0 := (exp_sub_one_pos hrpos).ne'
  have hden2 : 1 - (Real.exp (r : ℝ))⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]; exact (one_sub_exp_neg_pos hrpos).ne'
  field_simp

/-! ### ZTP probability-generating function -/

/-- Closed-form probability-generating function of `ztPoissonMeasure r` at `z : ℝ`, extended
continuously to `r = 0` by `z`. -/
noncomputable def ztpPgfFun (r z : ℝ) : ℝ :=
  if r = 0 then z else (Real.exp (r * z) - 1) / (Real.exp r - 1)

/-- Definitional unfolding of `ProbabilityTheory.ztpPgfFun`. -/
lemma ztpPgfFun_def (r z : ℝ) :
    ztpPgfFun r z = if r = 0 then z else (Real.exp (r * z) - 1) / (Real.exp r - 1) := by rfl

@[simp, grind =] lemma ztpPgfFun_zero (z : ℝ) : ztpPgfFun 0 z = z := by simp [ztpPgfFun_def]

lemma ztpPgfFun_of_ne_zero {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    ztpPgfFun r z = (Real.exp (r * z) - 1) / (Real.exp r - 1) := by simp [ztpPgfFun_def, hr]

@[simp] lemma ztpPgfFun_one_right (r : ℝ) : ztpPgfFun r 1 = 1 := by
  by_cases hr : r = 0
  · simp [ztpPgfFun_def, hr]
  · have hne : Real.exp r - 1 ≠ 0 := by rwa [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
    rw [ztpPgfFun_of_ne_zero hr, mul_one, div_self hne]

@[simp] lemma ztpPgfFun_zero_right (r : ℝ) : ztpPgfFun r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [ztpPgfFun_def, hr]

/-- Continuity of `r ↦ ztpPgfFun r z` on all of `ℝ` for any fixed `z : ℝ`. -/
theorem continuous_ztpPgfFun_fst (z : ℝ) : Continuous fun r : ℝ ↦ ztpPgfFun r z := by
  rw [continuous_iff_continuousAt]; intro r
  by_cases hr : r = 0
  · subst hr
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * z)) z 0 := by
      simpa only [zero_mul, Real.exp_zero, one_mul] using ((hasDerivAt_id' 0).mul_const z).exp
    have hnum := hasDerivAt_iff_tendsto_slope.mp hd
    have hden : Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Real.exp_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    have hdiv : Tendsto (slope (fun y : ℝ ↦ Real.exp (y * z)) 0 / slope Real.exp 0)
        (𝓝[≠] 0) (𝓝 z) := by
      simpa only [div_one] using hnum.div hden one_ne_zero
    have hlim : Tendsto (fun x : ℝ ↦ ztpPgfFun x z) (𝓝[≠] 0) (𝓝 (ztpPgfFun 0 z)) := by
      rw [ztpPgfFun_zero]
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x ≠ 0 := hx
      simp only [Pi.div_apply, slope_def_field, sub_zero, zero_mul, Real.exp_zero]
      rw [ztpPgfFun_of_ne_zero hne]; field_simp [hne]
    exact continuousWithinAt_compl_self.mp hlim
  · have hne : Real.exp r - 1 ≠ 0 := by rwa [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
    have hcont : ContinuousAt (fun x : ℝ ↦ (Real.exp (x * z) - 1) / (Real.exp x - 1)) r :=
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
        continuous_const).continuousAt.div
        (Real.continuous_exp.sub continuous_const).continuousAt hne
    exact hcont.congr (by
      filter_upwards [(isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℝ)).mem_nhds hr] with x hx
      exact (ztpPgfFun_of_ne_zero hx z).symm)

/-- For every `r : ℝ≥0` and EVERY `z : ℝ`, `pgf id (ztPoissonMeasure r) z = ztpPgfFun (r : ℝ) z`. -/
theorem pgf_ztPoissonMeasure (r : ℝ≥0) (z : ℝ) :
    TauCeti.Probability.pgf id (ztPoissonMeasure r) z = ztpPgfFun (r : ℝ) z := by
  by_cases hr : r = 0
  · subst hr; simp [TauCeti.Probability.pgf_def]
  · rw [ztPoissonMeasure_of_ne_zero hr, ztpPgfFun_of_ne_zero (NNReal.coe_ne_zero.mpr hr),
      TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [integral_cond_compl_singleton (integrable_pow_poissonMeasure r z),
      show ∫ k : ℕ, z ^ k ∂poissonMeasure r = TauCeti.Probability.pgf id (poissonMeasure r) z from
        (TauCeti.Probability.pgf_def id _ z).symm,
      TauCeti.Probability.pgf_poissonMeasure,
      TauCeti.Probability.poissonMeasure_real_singleton_zero, pow_zero]
    simp only [smul_eq_mul, mul_one, inv_mul_eq_div]
    have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    have hexp_ne : Real.exp (r : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    have hsub1 : Real.exp (r : ℝ) - 1 ≠ 0 := (exp_sub_one_pos hrpos).ne'
    have hsub2 : 1 - Real.exp (-(r : ℝ)) ≠ 0 := (one_sub_exp_neg_pos hrpos).ne'
    have hmul : Real.exp ((r : ℝ) * (z - 1)) = Real.exp ((r : ℝ) * z) * Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul, Real.exp_neg]; field_simp

/-- On `|z| ≤ 1`, `|ztpPgfFun (r : ℝ) z| ≤ 1` for every `r : ℝ≥0`. -/
lemma abs_ztpPgfFun_le_one (r : ℝ≥0) {z : ℝ} (hz : |z| ≤ 1) : |ztpPgfFun (r : ℝ) z| ≤ 1 := by
  rw [← pgf_ztPoissonMeasure, TauCeti.Probability.pgf_def]
  simp only [id_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∫ k : ℕ, ‖z ^ k‖ ∂ztPoissonMeasure r ≤ ∫ _ : ℕ, (1 : ℝ) ∂ztPoissonMeasure r :=
    integral_mono ((integrable_const 1).mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg z) hz))
      (integrable_const 1) fun k ↦ by
        rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg z) hz
  simpa using hb

/-! ### ZTP moments, mean inversion, and strict convexity of the second moment -/

/-- Mean of `ztPoissonMeasure r` for `r ≥ 0` (totalized to `1` for `r ≤ 0`). -/
noncomputable def ztpMean (r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else r / (1 - Real.exp (-r))

/-- Variance of `ztPoissonMeasure r` for `r ≥ 0` (totalized to `0` for `r ≤ 0`). -/
noncomputable def ztpVar (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else r * (1 + r) / (1 - Real.exp (-r)) - (r / (1 - Real.exp (-r))) ^ 2

lemma ztpMean_def (r : ℝ) :
    ztpMean r = if r ≤ 0 then 1 else r / (1 - Real.exp (-r)) := by rfl

lemma ztpVar_def (r : ℝ) : ztpVar r =
    if r ≤ 0 then 0 else r * (1 + r) / (1 - Real.exp (-r)) - (r / (1 - Real.exp (-r))) ^ 2 := by
  rfl

@[simp, grind =] lemma ztpMean_zero : ztpMean 0 = 1 := by simp [ztpMean_def]

lemma ztpMean_of_nonpos {r : ℝ} (hr : r ≤ 0) : ztpMean r = 1 := by simp [ztpMean_def, hr]

lemma ztpMean_of_pos {r : ℝ} (hr : 0 < r) : ztpMean r = r / (1 - Real.exp (-r)) := by
  simp [ztpMean_def, hr.not_ge]

@[simp, grind =] lemma ztpVar_zero : ztpVar 0 = 0 := by simp [ztpVar_def]

lemma ztpVar_of_nonpos {r : ℝ} (hr : r ≤ 0) : ztpVar r = 0 := by simp [ztpVar_def, hr]

lemma ztpVar_of_pos {r : ℝ} (hr : 0 < r) :
    ztpVar r = r * (1 + r) / (1 - Real.exp (-r)) - (r / (1 - Real.exp (-r))) ^ 2 := by
  simp [ztpVar_def, hr.not_ge]

lemma ztpVar_add_ztpMean_sq {r : ℝ} (hr : 0 ≤ r) :
    ztpVar r + ztpMean r ^ 2 = ztpMean r * (r + 1) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [ztpVar_of_pos hpos, ztpMean_of_pos hpos]; ring

/-- Measurability of `ztpMean` on `ℝ`. -/
@[fun_prop] theorem measurable_ztpMean : Measurable ztpMean := by
  simp_rw [funext ztpMean_def]
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- Every `ztPoissonMeasure r` (cast to `ℝ`) has all exponential moments. -/
theorem integrableExpSet_id_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    integrableExpSet id ((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  by_cases hr : r = 0
  · subst hr; rw [ztPoissonMeasure_zero, Measure.map_dirac' (by fun_prop)]
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
    exact integrable_dirac (by simp)
  · rw [ztPoissonMeasure_of_ne_zero hr]
    exact TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure_cond_compl_zero

/-- The real cast of `ztPoissonMeasure r` lies in `L^p` for every `p : ℝ≥0`. -/
theorem memLp_id_map_cast_ztPoissonMeasure (r p : ℝ≥0) :
    MemLp id p ((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
  memLp_of_mem_interior_integrableExpSet
    (by simp [integrableExpSet_id_map_cast_ztPoissonMeasure r]) p

/-- The real cast of `ztPoissonMeasure r` is integrable. -/
theorem integrable_id_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    Integrable id ((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
  (memLp_id_map_cast_ztPoissonMeasure r 1).integrable le_rfl

/-- The real cast of `ztPoissonMeasure r` is square-integrable (`MemLp id 2`). -/
theorem memLp_two_id_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    MemLp id 2 ((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
  memLp_id_map_cast_ztPoissonMeasure r 2

/-- The mean of the real cast of `ztPoissonMeasure r` is `ztpMean r`. -/
theorem integral_id_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    ∫ x : ℝ, x ∂((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) = ztpMean (r : ℝ) := by
  by_cases hr : r = 0
  · subst hr; rw [ztPoissonMeasure_zero, Measure.map_dirac' (by fun_prop)]; simp
  · rw [ztPoissonMeasure_of_ne_zero hr,
      ztpMean_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))]
    exact TauCeti.Probability.integral_id_map_cast_poissonMeasure_cond_compl_zero

/-- The variance of the real cast of `ztPoissonMeasure r` is `ztpVar r`. -/
theorem variance_id_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    variance id ((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) = ztpVar (r : ℝ) := by
  by_cases hr : r = 0
  · subst hr; rw [ztPoissonMeasure_zero, Measure.map_dirac' (by fun_prop)]; simp
  · rw [ztPoissonMeasure_of_ne_zero hr,
      ztpVar_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))]
    exact TauCeti.Probability.variance_id_map_cast_poissonMeasure_cond_compl_zero

/-- The second moment of the real cast of `ztPoissonMeasure r` is `ztpMean r * (r + 1)`. -/
theorem integral_sq_map_cast_ztPoissonMeasure (r : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂((ztPoissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ztpMean (r : ℝ) * ((r : ℝ) + 1) := by
  have hvar := variance_eq_sub (memLp_two_id_map_cast_ztPoissonMeasure r)
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [variance_id_map_cast_ztPoissonMeasure, integral_id_map_cast_ztPoissonMeasure] at hvar
  linarith [ztpVar_add_ztpMean_sq r.coe_nonneg]

theorem integrable_natCast_ztPoissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure r) :=
  (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
    (integrable_id_map_cast_ztPoissonMeasure r)

theorem memLp_two_natCast_ztPoissonMeasure (r : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (ztPoissonMeasure r) :=
  (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
    (memLp_two_id_map_cast_ztPoissonMeasure r)

@[simp] theorem integral_natCast_ztPoissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂ztPoissonMeasure r = ztpMean (r : ℝ) := by
  simpa only [id_eq] using (integral_map Measurable.of_discrete.aemeasurable
    aestronglyMeasurable_id).symm.trans (integral_id_map_cast_ztPoissonMeasure r)

@[simp] theorem integral_natCast_sq_ztPoissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂ztPoissonMeasure r = ztpMean (r : ℝ) * ((r : ℝ) + 1) := by
  simpa only [id_eq] using (integral_map Measurable.of_discrete.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)).symm.trans
    (integral_sq_map_cast_ztPoissonMeasure r)

@[simp] theorem variance_natCast_ztPoissonMeasure (r : ℝ≥0) :
    variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure r) = ztpVar (r : ℝ) := by
  have h := variance_id_map_cast_ztPoissonMeasure r
  rwa [variance_map aemeasurable_id Measurable.of_discrete.aemeasurable, Function.id_comp] at h

/-- Derivative of `ztpMean` on `(0, ∞)`. -/
theorem hasDerivAt_ztpMean {r : ℝ} (hr : 0 < r) :
    HasDerivAt ztpMean ((Real.exp r - 1 - r) / ((Real.exp r - 1) * (1 - Real.exp (-r)))) r :=
  (hasDerivAt_exp_sub_one_div_exp_neg hr).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hr)) fun _ hx ↦ ztpMean_of_pos hx)

/-- Continuity of `ztpMean` on `[0, ∞)`. -/
theorem ztpMean_continuousOn : ContinuousOn ztpMean (Set.Ici 0) := by
  intro r hr
  rcases (Set.mem_Ici.mp hr).eq_or_lt with rfl | hpos
  · have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      simpa only [neg_zero, Real.exp_zero, mul_neg, mul_one] using (hasDerivAt_neg (0 : ℝ)).exp
    have hinv : Tendsto (fun x : ℝ ↦ -(slope (fun y : ℝ ↦ Real.exp (-y)) 0 x)⁻¹)
        (𝓝[≠] 0) (𝓝 1) := by
      simpa only [inv_neg, inv_one, neg_neg] using
        ((hasDerivAt_iff_tendsto_slope.mp hd).inv₀ (by norm_num)).neg
    have hlim : Tendsto ztpMean (𝓝[>] 0) (𝓝 1) := by
      refine (hinv.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) ↦
        (Set.mem_Ioi.mp hx).ne')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h1 : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
      have h2 : Real.exp (-x) - 1 ≠ 0 := fun h ↦ h1 (by linarith)
      simp only [slope_def_field, sub_zero, neg_zero, Real.exp_zero]
      rw [ztpMean_of_pos hx]; field_simp [hx.ne']; ring
    rw [ContinuousWithinAt, ztpMean_zero,
      show (Set.Ici (0 : ℝ)) = insert 0 (Set.Ioi 0) from by ext x; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨ztpMean_zero ▸ tendsto_pure_nhds ztpMean 0, hlim⟩
  · exact (hasDerivAt_ztpMean hpos).continuousAt.continuousWithinAt

/-- Strict monotonicity of `ztpMean` on `[0, ∞)`. -/
theorem ztpMean_strictMonoOn : StrictMonoOn ztpMean (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ztpMean_continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr; rw [(hasDerivAt_ztpMean hr).deriv]
  exact div_pos (exp_sub_one_sub_self_pos hr)
    (mul_pos (exp_sub_one_pos hr) (one_sub_exp_neg_pos hr))

/-- Lower linear bound `r ≤ ztpMean r` for `0 ≤ r`. -/
lemma self_le_ztpMean {r : ℝ} (hr : 0 ≤ r) : r ≤ ztpMean r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [ztpMean_of_pos hpos, le_div_iff₀ (one_sub_exp_neg_pos hpos)]
    nlinarith [one_sub_exp_neg_pos hpos, Real.exp_pos (-r)]

/-- Upper linear bound `ztpMean r ≤ r + 1` for `0 ≤ r`. -/
lemma ztpMean_le_add_one {r : ℝ} (hr : 0 ≤ r) : ztpMean r ≤ r + 1 := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [ztpMean_of_pos hpos, div_le_iff₀ (one_sub_exp_neg_pos hpos)]
    have h1 := Real.add_one_le_exp r
    have h2 : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-r)]

/-- `ztpMean r → ∞` as `r → ∞`. -/
theorem tendsto_ztpMean_atTop : Tendsto ztpMean atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ hr ↦ self_le_ztpMean hr) tendsto_id

/-- For `0 ≤ r`, `1 ≤ ztpMean r`. -/
theorem one_le_ztpMean {r : ℝ} (hr : 0 ≤ r) : 1 ≤ ztpMean r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact (ztpMean_zero ▸ ztpMean_strictMonoOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hr) hpos).le

/-- `ztpMean r` is positive for every `r : ℝ`. -/
theorem ztpMean_pos (r : ℝ) : 0 < ztpMean r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ztpMean_of_nonpos hr]; exact zero_lt_one
  · exact lt_of_lt_of_le zero_lt_one (one_le_ztpMean hr.le)

/-- `ztpMean r ≠ 0` for every `r : ℝ`. -/
theorem ztpMean_ne_zero (r : ℝ) : ztpMean r ≠ 0 := (ztpMean_pos r).ne'

/-- For `0 ≤ r`, `ztpMean r = 1 ↔ r = 0`. -/
theorem ztpMean_eq_one_iff {r : ℝ} (hr : 0 ≤ r) : ztpMean r = 1 ↔ r = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩
  have hgt := ztpMean_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr)
    (lt_of_le_of_ne hr (Ne.symm hne))
  rw [ztpMean_zero, h] at hgt; exact lt_irrefl 1 hgt

/-- Unique inversion of the ZTP mean map on `ℝ≥0` for any target mean `μ₀ ≥ 1`. -/
theorem existsUnique_ztpMean_eq {μ₀ : ℝ} (hμ : 1 ≤ μ₀) :
    ∃! r : ℝ≥0, ztpMean (r : ℝ) = μ₀ := by
  rcases hμ.eq_or_lt with rfl | hgt
  · refine ⟨0, by simp, fun r hr ↦ NNReal.coe_injective ((ztpMean_eq_one_iff r.coe_nonneg).mp hr)⟩
  · obtain ⟨R, hR_pos, hR⟩ :=
      (eventually_gt_atTop 0 |>.and (tendsto_ztpMean_atTop.eventually_ge_atTop μ₀)).exists
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Icc hR_pos.le (ztpMean_continuousOn.mono Set.Icc_subset_Ici_self)
        ⟨by simpa [ztpMean_zero] using hgt.le, hR⟩
    exact ⟨⟨r, hr_mem.1⟩, hr_eq, fun r' hr' ↦
      NNReal.coe_injective
        (ztpMean_strictMonoOn.injOn r'.coe_nonneg hr_mem.1 (hr'.trans hr_eq.symm))⟩

/-- Inverse of the ZTP mean function `r ↦ ztpMean r` for `μ₀ ≥ 1`
(totalized to `0` for `μ₀ < 1`). -/
noncomputable def ztpMeanInv (μ₀ : ℝ) : ℝ≥0 :=
  if h : 1 ≤ μ₀ then (existsUnique_ztpMean_eq h).exists.choose else 0

/-- For `1 ≤ μ₀`, `ztpMean (ztpMeanInv μ₀) = μ₀`. -/
theorem ztpMeanInv_spec {μ₀ : ℝ} (hμ : 1 ≤ μ₀) : ztpMean (ztpMeanInv μ₀ : ℝ) = μ₀ := by
  simp only [ztpMeanInv, hμ, ↓reduceDIte]
  exact (existsUnique_ztpMean_eq hμ).exists.choose_spec

/-- Uniqueness of `ztpMeanInv`: if `ztpMean (r : ℝ) = μ₀`, then `ztpMeanInv μ₀ = r`. -/
theorem ztpMeanInv_eq {μ₀ : ℝ} {r : ℝ≥0} (h : ztpMean (r : ℝ) = μ₀) : ztpMeanInv μ₀ = r := by
  have hμ : 1 ≤ μ₀ := h ▸ one_le_ztpMean r.coe_nonneg
  exact (existsUnique_ztpMean_eq hμ).unique (ztpMeanInv_spec hμ) h

/-- At `μ₀ = 1`, `ztpMeanInv 1 = 0`. -/
@[simp] lemma ztpMeanInv_one : ztpMeanInv 1 = 0 := ztpMeanInv_eq ztpMean_zero

/-- Left inverse property `ztpMeanInv (ztpMean r) = r` on `ℝ≥0`. -/
@[simp] lemma ztpMeanInv_ztpMean (r : ℝ≥0) : ztpMeanInv (ztpMean (r : ℝ)) = r := ztpMeanInv_eq rfl

/-- For `1 ≤ μ₀`, `0 < ztpMeanInv μ₀ ↔ 1 < μ₀`. -/
lemma ztpMeanInv_pos_iff {μ₀ : ℝ} (hμ : 1 ≤ μ₀) : 0 < ztpMeanInv μ₀ ↔ 1 < μ₀ := by
  rw [pos_iff_ne_zero, ne_eq, ← NNReal.coe_eq_zero,
    ← ztpMean_eq_one_iff (ztpMeanInv μ₀).coe_nonneg, ztpMeanInv_spec hμ]
  exact ⟨fun h ↦ lt_of_le_of_ne hμ (Ne.symm h), fun h ↦ h.ne'⟩

/-- `ztpMeanInv` is strictly increasing on `[1, ∞)`. -/
theorem ztpMeanInv_strictMonoOn : StrictMonoOn ztpMeanInv (Set.Ici 1) := by
  intro x hx y hy hxy; by_contra hle; push Not at hle
  have hmono := ztpMean_strictMonoOn.monotoneOn (ztpMeanInv y).coe_nonneg (ztpMeanInv x).coe_nonneg
    (NNReal.coe_le_coe.mpr hle)
  rw [ztpMeanInv_spec hx, ztpMeanInv_spec hy] at hmono; linarith

/-- Continuity of `m ↦ (ztpMeanInv m : ℝ)` on `[1, ∞)`. -/
theorem ztpMeanInv_continuousOn :
    ContinuousOn (fun m : ℝ ↦ (ztpMeanInv m : ℝ)) (Set.Ici 1) := by
  have hmono : StrictMonoOn (fun m : ℝ ↦ (ztpMeanInv m : ℝ)) (Set.Ici 1) :=
    fun _ hx _ hy hxy ↦ NNReal.coe_lt_coe.mpr (ztpMeanInv_strictMonoOn hx hy hxy)
  have hsurj : SurjOn (fun m : ℝ ↦ (ztpMeanInv m : ℝ)) (Set.Ici 1) (Set.Ici 0) := fun r hr ↦
    ⟨ztpMean r, one_le_ztpMean hr, congrArg NNReal.toReal (ztpMeanInv_ztpMean ⟨r, hr⟩)⟩
  intro m hm
  rcases (Set.mem_Ici.mp hm).eq_or_lt with rfl | hgt
  · exact hmono.continuousWithinAt_right_of_surjOn (s := Set.Ici 1) self_mem_nhdsWithin
      fun r hr ↦ by rw [ztpMeanInv_one, NNReal.coe_zero] at hr; exact hsurj (le_of_lt hr)
  · have himg : (fun m : ℝ ↦ (ztpMeanInv m : ℝ)) '' Set.Ici 1 = Set.Ici 0 :=
      Set.Subset.antisymm (fun _ ⟨_, _, hy⟩ ↦ hy ▸ NNReal.coe_nonneg _) hsurj
    exact (hmono.continuousAt_of_image_mem_nhds (Ici_mem_nhds hgt) (by
      rw [himg]; exact Ici_mem_nhds (NNReal.coe_pos.mpr
        ((ztpMeanInv_pos_iff (le_of_lt hgt)).mpr hgt)))).continuousWithinAt

/-- Derivative of `m ↦ (ztpMeanInv m : ℝ)` on `(1, ∞)`. -/
theorem hasDerivAt_ztpMeanInv {m : ℝ} (hm : 1 < m) :
    HasDerivAt (fun x : ℝ ↦ (ztpMeanInv x : ℝ))
      (((Real.exp (ztpMeanInv m : ℝ) - 1) * (1 - Real.exp (-(ztpMeanInv m : ℝ)))) /
        (Real.exp (ztpMeanInv m : ℝ) - 1 - (ztpMeanInv m : ℝ))) m := by
  have hr_pos : 0 < (ztpMeanInv m : ℝ) := NNReal.coe_pos.mpr ((ztpMeanInv_pos_iff hm.le).mpr hm)
  have hcont : ContinuousAt (fun x : ℝ ↦ (ztpMeanInv x : ℝ)) m :=
    ztpMeanInv_continuousOn.continuousAt (Ici_mem_nhds hm)
  have hne : (Real.exp (ztpMeanInv m : ℝ) - 1 - (ztpMeanInv m : ℝ)) /
      ((Real.exp (ztpMeanInv m : ℝ) - 1) * (1 - Real.exp (-(ztpMeanInv m : ℝ)))) ≠ 0 :=
    (div_pos (exp_sub_one_sub_self_pos hr_pos)
      (mul_pos (exp_sub_one_pos hr_pos) (one_sub_exp_neg_pos hr_pos))).ne'
  simpa only [inv_div] using HasDerivAt.of_local_left_inverse hcont (hasDerivAt_ztpMean hr_pos) hne
    (eventually_of_mem (Ioi_mem_nhds hm) fun _ hy ↦ ztpMeanInv_spec (le_of_lt hy))

/-- Second moment of a ZTP law parameterized by its mean `m ≥ 1`: `m * (ztpMeanInv m + 1)`. -/
noncomputable def ztpSecondMomentOfMean (m : ℝ) : ℝ := m * ((ztpMeanInv m : ℝ) + 1)

/-- Definitional unfolding of `ProbabilityTheory.ztpSecondMomentOfMean`. -/
lemma ztpSecondMomentOfMean_def (m : ℝ) :
    ztpSecondMomentOfMean m = m * ((ztpMeanInv m : ℝ) + 1) := by rfl

/-- Evaluation of `ztpSecondMomentOfMean` at `ztpMean r` (`r : ℝ≥0`). -/
@[simp]
lemma ztpSecondMomentOfMean_ztpMean (r : ℝ≥0) :
    ztpSecondMomentOfMean (ztpMean (r : ℝ)) = ztpMean (r : ℝ) * ((r : ℝ) + 1) := by
  rw [ztpSecondMomentOfMean_def, ztpMeanInv_ztpMean]

/-- Derivative of `ztpSecondMomentOfMean` on `(1, ∞)`. -/
theorem hasDerivAt_ztpSecondMomentOfMean {m : ℝ} (hm : 1 < m) :
    HasDerivAt ztpSecondMomentOfMean
      ((ztpMeanInv m : ℝ) + 1 + (ztpMeanInv m : ℝ) * (Real.exp (ztpMeanInv m : ℝ) - 1) /
        (Real.exp (ztpMeanInv m : ℝ) - 1 - (ztpMeanInv m : ℝ))) m := by
  have hr_pos : 0 < (ztpMeanInv m : ℝ) := NNReal.coe_pos.mpr ((ztpMeanInv_pos_iff hm.le).mpr hm)
  have hm_eq : m = (ztpMeanInv m : ℝ) / (1 - Real.exp (-(ztpMeanInv m : ℝ))) := by
    rw [← ztpMean_of_pos hr_pos, ztpMeanInv_spec hm.le]
  refine ((hasDerivAt_id' m).mul ((hasDerivAt_ztpMeanInv hm).add_const 1)).congr_deriv ?_
  set r : ℝ := (ztpMeanInv m : ℝ)
  have h1 : 1 - Real.exp (-r) ≠ 0 := (one_sub_exp_neg_pos hr_pos).ne'
  have h2 : Real.exp r - 1 - r ≠ 0 := (exp_sub_one_sub_self_pos hr_pos).ne'
  rw [hm_eq]; field_simp

private lemma strictMonoOn_ztpSecondMomentDerivFactor :
    StrictMonoOn (fun r : ℝ ↦ r + 1 + r * (Real.exp r - 1) / (Real.exp r - 1 - r))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun r ↦ r * (Real.exp r - 1) / (Real.exp r - 1 - r)
  have hg_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g
      (((Real.exp r - 1) ^ 2 - r ^ 2 * Real.exp r) / (Real.exp r - 1 - r) ^ 2) r := fun r hr ↦ by
    have hnum := (hasDerivAt_id' r).mul ((Real.hasDerivAt_exp r).sub_const 1)
    have hden := ((Real.hasDerivAt_exp r).sub_const 1).sub (hasDerivAt_id' r)
    refine (hnum.div hden (exp_sub_one_sub_self_pos hr).ne').congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    have hne : Real.exp r - 1 - r ≠ 0 := (exp_sub_one_sub_self_pos hr).ne'
    field_simp; ring
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun r hr ↦ (hg_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioi] at hr; rw [(hg_deriv r hr).deriv]
    exact div_pos (exp_sub_one_sq_sub_sq_mul_exp_pos hr)
      (sq_pos_of_ne_zero (exp_sub_one_sub_self_pos hr).ne')
  intro x hx y hy hxy
  exact add_lt_add (add_lt_add_left hxy 1) (hg_mono hx hy hxy)

/-- Strict convexity of `ztpSecondMomentOfMean` on `[1, ∞)`. -/
theorem strictConvexOn_ztpSecondMomentOfMean :
    StrictConvexOn ℝ (Set.Ici 1) ztpSecondMomentOfMean := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 1)
    (continuousOn_id.mul (ztpMeanInv_continuousOn.add continuousOn_const))
    fun x hx y hy hxy ↦ ?_
  rw [interior_Ici] at hx hy
  rw [(hasDerivAt_ztpSecondMomentOfMean hx).deriv, (hasDerivAt_ztpSecondMomentOfMean hy).deriv]
  exact strictMonoOn_ztpSecondMomentDerivFactor
    (NNReal.coe_pos.mpr ((ztpMeanInv_pos_iff hx.le).mpr hx))
    (NNReal.coe_pos.mpr ((ztpMeanInv_pos_iff hy.le).mpr hy))
    (NNReal.coe_lt_coe.mpr (ztpMeanInv_strictMonoOn (Set.mem_Ici.mpr hx.le)
      (Set.mem_Ici.mpr hy.le) hxy))

/-! ### Mixed Zero-Truncated Poisson (MZTP) distributions and strict overdispersion -/

/-- The Mixed Zero-Truncated Poisson (MZTP) law with mixing measure `ρ` on the ZTP rate `r ≥ 0`. -/
noncomputable def mixedZTPoissonMeasure (ρ : Measure ℝ≥0) : Measure ℕ :=
  ρ.bind ztPoissonMeasure

lemma mixedZTPoissonMeasure_def (ρ : Measure ℝ≥0) :
    mixedZTPoissonMeasure ρ = ρ.bind ztPoissonMeasure := by rfl

@[fun_prop] theorem measurable_mixedZTPoissonMeasure : Measurable mixedZTPoissonMeasure :=
  Measure.measurable_bind' measurable_ztPoissonMeasure

instance isProbabilityMeasure_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (mixedZTPoissonMeasure ρ) :=
  isProbabilityMeasure_bind measurable_ztPoissonMeasure.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

instance isFiniteMeasure_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (mixedZTPoissonMeasure ρ) :=
  ⟨by simp [mixedZTPoissonMeasure_def,
    Measure.bind_apply MeasurableSet.univ measurable_ztPoissonMeasure.aemeasurable]⟩

@[simp, grind =] theorem mixedZTPoissonMeasure_dirac (r : ℝ≥0) :
    mixedZTPoissonMeasure (Measure.dirac r) = ztPoissonMeasure r :=
  Measure.dirac_bind measurable_ztPoissonMeasure r

@[simp] theorem mixedZTPoissonMeasure_singleton_zero (ρ : Measure ℝ≥0) :
    mixedZTPoissonMeasure ρ {0} = 0 := by
  simp [mixedZTPoissonMeasure_def,
    Measure.bind_apply (measurableSet_singleton 0) measurable_ztPoissonMeasure.aemeasurable]

@[simp] theorem mixedZTPoissonMeasure_real_singleton_zero (ρ : Measure ℝ≥0) :
    (mixedZTPoissonMeasure ρ).real {0} = 0 := by simp [Measure.real]

/-- Real singleton mass formula for `mixedZTPoissonMeasure ρ`. -/
theorem mixedZTPoissonMeasure_real_singleton (ρ : Measure ℝ≥0) (k : ℕ) :
    (mixedZTPoissonMeasure ρ).real {k} = ∫ r : ℝ≥0, (ztPoissonMeasure r).real {k} ∂ρ := by
  rw [measureReal_def, mixedZTPoissonMeasure_def,
    Measure.bind_apply (measurableSet_singleton k) measurable_ztPoissonMeasure.aemeasurable]
  have hto := integral_toReal (μ := ρ) (((Measure.measurable_coe
    (measurableSet_singleton k)).comp measurable_ztPoissonMeasure).aemeasurable)
    (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  simpa only [Function.comp_def, measureReal_def] using hto.symm

/-- Probability-generating function of `mixedZTPoissonMeasure ρ` on `|z| ≤ 1`. -/
theorem pgf_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (mixedZTPoissonMeasure ρ) z =
      ∫ r : ℝ≥0, ztpPgfFun (r : ℝ) z ∂ρ := by
  have hint : Integrable (fun k : ℕ ↦ z ^ k) (mixedZTPoissonMeasure ρ) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hz
  rw [TauCeti.Probability.pgf_def]; simp only [id_eq]
  rw [mixedZTPoissonMeasure_def,
    Measure.integral_bind measurable_ztPoissonMeasure.aemeasurable hint]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by
    simpa only [TauCeti.Probability.pgf_def, id_eq] using pgf_ztPoissonMeasure r z)

private lemma lintegral_ofReal_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) {f : ℕ → ℝ}
    (hf : 0 ≤ f) (hf_int : ∀ r : ℝ≥0, Integrable f (ztPoissonMeasure r)) :
    ∫⁻ k : ℕ, ENNReal.ofReal (f k) ∂mixedZTPoissonMeasure ρ =
      ∫⁻ r : ℝ≥0, ENNReal.ofReal (∫ k : ℕ, f k ∂ztPoissonMeasure r) ∂ρ := by
  rw [mixedZTPoissonMeasure_def,
    Measure.lintegral_bind measurable_ztPoissonMeasure.aemeasurable .of_discrete]
  exact lintegral_congr fun r ↦
    (ofReal_integral_eq_lintegral_ofReal (hf_int r) (ae_of_all _ hf)).symm

private lemma integrable_mixedZTPoissonMeasure_iff (ρ : Measure ℝ≥0) {f : ℕ → ℝ} {g : ℝ≥0 → ℝ}
    (hf : 0 ≤ f) (hf_int : ∀ r : ℝ≥0, Integrable f (ztPoissonMeasure r)) (hg : Measurable g)
    (hfg : ∀ r : ℝ≥0, ∫ k : ℕ, f k ∂ztPoissonMeasure r = g r) :
    Integrable f (mixedZTPoissonMeasure ρ) ↔ Integrable g ρ := by
  simp only [Integrable, AEStronglyMeasurable.of_discrete (f := f), hg.aestronglyMeasurable,
    true_and, hasFiniteIntegral_iff_ofReal (ae_of_all _ hf),
    hasFiniteIntegral_iff_ofReal (ae_of_all _ fun r ↦ hfg r ▸ integral_nonneg hf),
    lintegral_ofReal_mixedZTPoissonMeasure ρ hf hf_int, hfg]

private lemma integral_mixedZTPoissonMeasure_eq (ρ : Measure ℝ≥0) {f : ℕ → ℝ} {g : ℝ≥0 → ℝ}
    (hf : 0 ≤ f) (hf_int : ∀ r : ℝ≥0, Integrable f (ztPoissonMeasure r)) (hg : Measurable g)
    (hfg : ∀ r : ℝ≥0, ∫ k : ℕ, f k ∂ztPoissonMeasure r = g r) :
    ∫ k : ℕ, f k ∂mixedZTPoissonMeasure ρ = ∫ r : ℝ≥0, g r ∂ρ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) AEStronglyMeasurable.of_discrete,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r ↦ hfg r ▸ integral_nonneg hf)
      hg.aestronglyMeasurable, lintegral_ofReal_mixedZTPoissonMeasure ρ hf hf_int]
  simp_rw [hfg]

/-- First-moment integrability equivalence for `mixedZTPoissonMeasure ρ`. -/
theorem integrable_natCast_mixedZTPoissonMeasure_iff (ρ : Measure ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (mixedZTPoissonMeasure ρ) ↔
      Integrable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) ρ :=
  integrable_mixedZTPoissonMeasure_iff ρ (fun k ↦ Nat.cast_nonneg k)
    integrable_natCast_ztPoissonMeasure (by fun_prop) integral_natCast_ztPoissonMeasure

/-- First moment of `mixedZTPoissonMeasure ρ`: `E[K] = E[ztpMean Λ]`. -/
theorem integral_natCast_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ = ∫ r : ℝ≥0, ztpMean (r : ℝ) ∂ρ :=
  integral_mixedZTPoissonMeasure_eq ρ (fun k ↦ Nat.cast_nonneg k)
    integrable_natCast_ztPoissonMeasure (by fun_prop) integral_natCast_ztPoissonMeasure

private lemma integrable_natCast_sq_ztPoissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (ztPoissonMeasure r) :=
  (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mp
    (memLp_two_natCast_ztPoissonMeasure r)

/-- Second moment of `mixedZTPoissonMeasure ρ`: `E[K ^ 2] = E[ztpMean Λ * (Λ + 1)]`. -/
theorem integral_natCast_sq_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂mixedZTPoissonMeasure ρ =
      ∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ :=
  integral_mixedZTPoissonMeasure_eq ρ (fun k ↦ sq_nonneg (k : ℝ))
    integrable_natCast_sq_ztPoissonMeasure (by fun_prop) integral_natCast_sq_ztPoissonMeasure

/-- Square-integrability equivalence for `mixedZTPoissonMeasure ρ`:
`K ∈ L^2` iff `ztpMean Λ ∈ L^2`. -/
theorem memLp_two_natCast_mixedZTPoissonMeasure_iff (ρ : Measure ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (mixedZTPoissonMeasure ρ) ↔
      MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ := by
  have hm_meas : Measurable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) := by fun_prop
  rw [memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete,
    memLp_two_iff_integrable_sq hm_meas.aestronglyMeasurable,
    integrable_mixedZTPoissonMeasure_iff ρ (fun k ↦ sq_nonneg (k : ℝ))
      integrable_natCast_sq_ztPoissonMeasure (by fun_prop) integral_natCast_sq_ztPoissonMeasure]
  refine ⟨fun h ↦ h.mono' (hm_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_),
    fun h ↦ (h.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [one_le_ztpMean r.coe_nonneg, ztpMean_le_add_one r.coe_nonneg]
  · rw [Real.norm_of_nonneg (mul_nonneg (ztpMean_pos (r : ℝ)).le (by positivity))]
    nlinarith [one_le_ztpMean r.coe_nonneg, self_le_ztpMean r.coe_nonneg]

private lemma integrable_ztpMean_mul_add_one {ρ : Measure ℝ≥0}
    (hρ : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ) :
    Integrable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ) * ((r : ℝ) + 1)) ρ :=
  (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mp
    ((memLp_two_natCast_mixedZTPoissonMeasure_iff ρ).mpr hρ) |> fun h ↦ by
      rwa [integrable_mixedZTPoissonMeasure_iff ρ (fun k ↦ sq_nonneg (k : ℝ))
        integrable_natCast_sq_ztPoissonMeasure (by fun_prop)
        integral_natCast_sq_ztPoissonMeasure] at h

/-- Law of total variance for `mixedZTPoissonMeasure ρ`: `Var(K) = E[ztpVar Λ] + Var(ztpMean Λ)`. -/
theorem variance_mixedZTPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ) :
    variance (fun k : ℕ ↦ (k : ℝ)) (mixedZTPoissonMeasure ρ) =
      (∫ r : ℝ≥0, ztpVar (r : ℝ) ∂ρ) + variance (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) ρ := by
  have hk2 := (memLp_two_natCast_mixedZTPoissonMeasure_iff ρ).mpr hρ
  have hm2_int : Integrable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ) ^ 2) ρ :=
    (memLp_two_iff_integrable_sq hρ.aestronglyMeasurable).mp hρ
  have hvar_eq : (fun r : ℝ≥0 ↦ ztpVar (r : ℝ)) =
      fun r : ℝ≥0 ↦ ztpMean (r : ℝ) * ((r : ℝ) + 1) - ztpMean (r : ℝ) ^ 2 :=
    funext fun r ↦ by linarith [ztpVar_add_ztpMean_sq r.coe_nonneg]
  rw [variance_eq_sub hk2, variance_eq_sub hρ]
  simp only [Pi.pow_apply]
  rw [integral_natCast_sq_mixedZTPoissonMeasure, integral_natCast_mixedZTPoissonMeasure, hvar_eq,
    integral_sub (integrable_ztpMean_mul_add_one hρ) hm2_int]
  ring

private lemma ztpSecondMoment_tangent_gap (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ)
    (hm_gt : 1 < ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ) :
    let m₀ : ℝ := ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ
    let rStar : ℝ≥0 := ztpMeanInv m₀
    0 ≤ (∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ) - ztpMean (rStar : ℝ) * ((rStar : ℝ) + 1) ∧
      ((∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ) -
        ztpMean (rStar : ℝ) * ((rStar : ℝ) + 1) = 0 → ρ = Measure.dirac rStar) := by
  intro m₀ rStar
  have hm₀_eq : m₀ = ∫ r : ℝ≥0, ztpMean (r : ℝ) ∂ρ := integral_natCast_mixedZTPoissonMeasure ρ
  have hm_int : Integrable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) ρ := hρ.integrable one_le_two
  have hm₀_ge : 1 ≤ m₀ := hm_gt.le
  have hrStar_eq : ztpMean (rStar : ℝ) = m₀ := ztpMeanInv_spec hm₀_ge
  have hd := hasDerivAt_ztpSecondMomentOfMean hm_gt
  set d : ℝ := (ztpMeanInv m₀ : ℝ) + 1 + (ztpMeanInv m₀ : ℝ) *
    (Real.exp (ztpMeanInv m₀ : ℝ) - 1) / (Real.exp (ztpMeanInv m₀ : ℝ) - 1 - (ztpMeanInv m₀ : ℝ))
  let Δ : ℝ≥0 → ℝ := fun r ↦
    ztpSecondMomentOfMean (ztpMean (r : ℝ)) -
      (ztpSecondMomentOfMean m₀ + d * (ztpMean (r : ℝ) - m₀))
  have hΔ_nn : ∀ r : ℝ≥0, 0 ≤ Δ r := fun r ↦ by
    dsimp only [Δ]
    rcases lt_trichotomy m₀ (ztpMean (r : ℝ)) with hlt | heq | hgt
    · have hsl := strictConvexOn_ztpSecondMomentOfMean.lt_slope_of_hasDerivAt
        (Set.mem_Ici.mpr hm₀_ge) (Set.mem_Ici.mpr (one_le_ztpMean r.coe_nonneg)) hlt hd
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
    · rw [← heq]; ring_nf; exact le_rfl
    · have hsl := strictConvexOn_ztpSecondMomentOfMean.slope_lt_of_hasDerivAt
        (Set.mem_Ici.mpr (one_le_ztpMean r.coe_nonneg)) (Set.mem_Ici.mpr hm₀_ge) hgt hd
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl; linarith
  have hΔ_zero : ∀ r : ℝ≥0, Δ r = 0 → r = rStar := fun r hr ↦ by
    by_contra hne
    have hm_ne : ztpMean (r : ℝ) ≠ m₀ := fun heq ↦
      hne (NNReal.coe_injective (ztpMean_strictMonoOn.injOn r.coe_nonneg rStar.coe_nonneg
        (heq.trans hrStar_eq.symm)))
    have hlt : 0 < Δ r := by
      dsimp only [Δ]
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · have hsl := strictConvexOn_ztpSecondMomentOfMean.slope_lt_of_hasDerivAt
          (Set.mem_Ici.mpr (one_le_ztpMean r.coe_nonneg)) (Set.mem_Ici.mpr hm₀_ge) hlt hd
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
      · have hsl := strictConvexOn_ztpSecondMomentOfMean.lt_slope_of_hasDerivAt
          (Set.mem_Ici.mpr hm₀_ge) (Set.mem_Ici.mpr (one_le_ztpMean r.coe_nonneg)) hgt hd
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith
    exact hlt.ne' hr
  have hS_eq : (fun r : ℝ≥0 ↦ ztpSecondMomentOfMean (ztpMean (r : ℝ))) =
      fun r : ℝ≥0 ↦ ztpMean (r : ℝ) * ((r : ℝ) + 1) :=
    funext fun r ↦ ztpSecondMomentOfMean_ztpMean r
  have hsq_int := integrable_ztpMean_mul_add_one hρ
  have hsub_int : Integrable (fun r : ℝ≥0 ↦ d * (ztpMean (r : ℝ) - m₀)) ρ :=
    (hm_int.sub (integrable_const m₀)).const_mul d
  have hlin_int : Integrable (fun r : ℝ≥0 ↦ ztpSecondMomentOfMean m₀ + d * (ztpMean (r : ℝ) - m₀))
      ρ := (integrable_const _).add hsub_int
  have hΔ_int : Integrable Δ ρ := (hS_eq ▸ hsq_int).sub hlin_int
  have hΔ_eval : ∫ r : ℝ≥0, Δ r ∂ρ =
      (∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ) -
        ztpMean (rStar : ℝ) * ((rStar : ℝ) + 1) := by
    simp only [Δ]; rw [show (fun r : ℝ≥0 ↦ ztpSecondMomentOfMean (ztpMean (r : ℝ)) -
      (ztpSecondMomentOfMean m₀ + d * (ztpMean (r : ℝ) - m₀))) =
      fun r : ℝ≥0 ↦ ztpMean (r : ℝ) * ((r : ℝ) + 1) -
        (ztpSecondMomentOfMean m₀ + d * (ztpMean (r : ℝ) - m₀)) from by funext r; simp]
    rw [integral_sub hsq_int hlin_int, integral_add (integrable_const _) hsub_int,
      integral_const, integral_const_mul d (fun r : ℝ≥0 ↦ ztpMean (r : ℝ) - m₀),
      integral_sub hm_int (integrable_const m₀), integral_const, probReal_univ, one_smul,
      ← hm₀_eq, ← hrStar_eq, ztpSecondMomentOfMean_ztpMean]
    ring
  refine ⟨hΔ_eval ▸ integral_nonneg hΔ_nn, fun h0 ↦ ?_⟩
  have hae : Δ =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg hΔ_nn hΔ_int).mp (hΔ_eval.trans h0)
  exact measure_eq_dirac_of_ae_eq (hae.mono fun r hr ↦ hΔ_zero r hr)

/-- Weak MZTP overdispersion relative to the mean-matched ZTP law. -/
theorem variance_ztPoissonMeasure_le_variance_mixedZTPoissonMeasure
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ) :
    let rStar : ℝ≥0 := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ)
    variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure rStar) ≤
      variance (fun k : ℕ ↦ (k : ℝ)) (mixedZTPoissonMeasure ρ) := by
  intro rStar
  have hm₀_ge : 1 ≤ ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ := by
    rw [integral_natCast_mixedZTPoissonMeasure]
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
      integral_mono (integrable_const 1) (hρ.integrable one_le_two) fun r ↦
        one_le_ztpMean r.coe_nonneg
  have hrStar_eq : ztpMean (rStar : ℝ) = ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ :=
    ztpMeanInv_spec hm₀_ge
  rw [variance_eq_sub (memLp_two_natCast_ztPoissonMeasure rStar),
    variance_eq_sub ((memLp_two_natCast_mixedZTPoissonMeasure_iff ρ).mpr hρ)]
  simp only [Pi.pow_apply, integral_natCast_ztPoissonMeasure,
    integral_natCast_sq_ztPoissonMeasure, integral_natCast_sq_mixedZTPoissonMeasure]
  rcases hm₀_ge.eq_or_lt with hm1 | hm_gt
  · have hr0 : rStar = 0 := NNReal.coe_injective ((ztpMean_eq_one_iff rStar.coe_nonneg).mp
      (hrStar_eq.trans hm1.symm))
    have hge1 : 1 ≤ ∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
        integral_mono (integrable_const 1) (integrable_ztpMean_mul_add_one hρ) fun r ↦ by
          nlinarith [one_le_ztpMean r.coe_nonneg, r.coe_nonneg]
    rw [hr0, NNReal.coe_zero, zero_add, ztpMean_zero, mul_one, ← hm1]; linarith
  · have hgap := (ztpSecondMoment_tangent_gap ρ hρ hm_gt).1
    change 0 ≤ _ - ztpMean (rStar : ℝ) * ((rStar : ℝ) + 1) at hgap
    rw [hrStar_eq] at hgap ⊢; linarith

/-- **Strict MZTP overdispersion**: for any non-Dirac mixing law `ρ` with `ztpMean ∈ L²(ρ)`, the
MZTP variance strictly exceeds the variance of the mean-matched ZTP distribution. -/
theorem variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ)
    (hdirac : ∀ r₀ : ℝ≥0, ρ ≠ Measure.dirac r₀) :
    let rStar : ℝ≥0 := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ)
    variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure rStar) <
      variance (fun k : ℕ ↦ (k : ℝ)) (mixedZTPoissonMeasure ρ) := by
  intro rStar
  have hm_int := hρ.integrable one_le_two
  have hm₀_ge : 1 ≤ ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ := by
    rw [integral_natCast_mixedZTPoissonMeasure]
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
      integral_mono (integrable_const 1) hm_int fun r ↦ one_le_ztpMean r.coe_nonneg
  have hm_gt : 1 < ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ := by
    refine lt_of_le_of_ne hm₀_ge fun hm1 ↦ ?_
    have hzero : ∫ r : ℝ≥0, (ztpMean (r : ℝ) - 1) ∂ρ = 0 := by
      rw [integral_sub hm_int (integrable_const 1), integral_const, probReal_univ, one_smul,
        ← integral_natCast_mixedZTPoissonMeasure, ← hm1, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun r ↦ sub_nonneg.mpr (one_le_ztpMean r.coe_nonneg))
      (hm_int.sub (integrable_const 1))).mp hzero
    exact hdirac 0 (measure_eq_dirac_of_ae_eq (hae.mono fun r hr ↦
      NNReal.coe_injective ((ztpMean_eq_one_iff r.coe_nonneg).mp (sub_eq_zero.mp hr))))
  have hrStar_eq : ztpMean (rStar : ℝ) = ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ :=
    ztpMeanInv_spec hm₀_ge
  obtain ⟨hle, hneq⟩ := ztpSecondMoment_tangent_gap ρ hρ hm_gt
  have hpos : 0 < (∫ r : ℝ≥0, ztpMean (r : ℝ) * ((r : ℝ) + 1) ∂ρ) -
      ztpMean (rStar : ℝ) * ((rStar : ℝ) + 1) :=
    lt_of_le_of_ne hle fun h0 ↦ hdirac rStar (hneq h0.symm)
  rw [variance_eq_sub (memLp_two_natCast_ztPoissonMeasure rStar),
    variance_eq_sub ((memLp_two_natCast_mixedZTPoissonMeasure_iff ρ).mpr hρ)]
  simp only [Pi.pow_apply, integral_natCast_ztPoissonMeasure,
    integral_natCast_sq_ztPoissonMeasure, integral_natCast_sq_mixedZTPoissonMeasure]
  rw [hrStar_eq] at hpos ⊢; linarith

/-! ### Zero-Truncated Mixed Poisson (ZTMP) distributions, ZTMP ⊆ MZTP, and Valero et al. (2010) -/

/-- Zero-Truncated Mixed Poisson (ZTMP) law with mixing measure `ρ` on `ℝ≥0`:
the mixed Poisson law `TauCeti.Probability.mixedPoissonMeasure ρ` conditioned on `{0}ᶜ`. -/
noncomputable def ztMixedPoissonMeasure (ρ : Measure ℝ≥0) : Measure ℕ :=
  (TauCeti.Probability.mixedPoissonMeasure ρ)[|{0}ᶜ]

/-- Definitional unfolding of `ProbabilityTheory.ztMixedPoissonMeasure`. -/
lemma ztMixedPoissonMeasure_def (ρ : Measure ℝ≥0) :
    ztMixedPoissonMeasure ρ = (TauCeti.Probability.mixedPoissonMeasure ρ)[|{0}ᶜ] := by rfl

/-- Every ZTMP law gives zero mass to `{0}`. -/
@[simp]
theorem ztMixedPoissonMeasure_singleton_zero (ρ : Measure ℝ≥0) :
    ztMixedPoissonMeasure ρ {0} = 0 := cond_compl_singleton_apply_self

/-- Every ZTMP law gives zero real mass to `{0}`. -/
@[simp]
theorem ztMixedPoissonMeasure_real_singleton_zero (ρ : Measure ℝ≥0) :
    (ztMixedPoissonMeasure ρ).real {0} = 0 := by simp [Measure.real]

/-- A mixed Poisson law with probability mixing measure `ρ` puts all mass at `0` iff
`ρ = Measure.dirac 0`. -/
theorem mixedPoissonMeasure_singleton_zero_eq_one_iff {ρ : Measure ℝ≥0} [IsProbabilityMeasure ρ] :
    TauCeti.Probability.mixedPoissonMeasure ρ {0} = 1 ↔ ρ = Measure.dirac 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hreal : (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} = 1 := by
    simp [Measure.real, h]
  rw [TauCeti.Probability.mixedPoissonMeasure_real_singleton] at hreal
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hreal
  have hint : Integrable (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ))) ρ := by
    simpa only [neg_one_mul] using integrable_exp_mul_nnreal ρ (by norm_num : (-1 : ℝ) ≤ 0)
  have hzero : ∫ r : ℝ≥0, (1 - Real.exp (-(r : ℝ))) ∂ρ = 0 := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul, hreal,
      sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun r ↦ sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)))
    ((integrable_const 1).sub hint)).mp hzero
  refine measure_eq_dirac_of_ae_eq (hae.mono fun r hr ↦ ?_)
  dsimp only [Pi.zero_apply] at hr
  have h1 : Real.exp (-(r : ℝ)) = 1 := by linarith
  rw [Real.exp_eq_one_iff, neg_eq_zero, NNReal.coe_eq_zero] at h1; exact h1

private lemma mixedPoissonMeasure_real_singleton_zero_lt_one {ρ : Measure ℝ≥0}
    [IsProbabilityMeasure ρ] (hρ : ρ ≠ Measure.dirac 0) :
    (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} < 1 := by
  refine lt_of_le_of_ne measureReal_le_one fun hp1 ↦ hρ ?_
  rw [← mixedPoissonMeasure_singleton_zero_eq_one_iff]
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hp1

/-- When `[IsProbabilityMeasure ρ]` and `ρ ≠ Measure.dirac 0`, `ztMixedPoissonMeasure ρ` is a
probability measure. -/
theorem isProbabilityMeasure_ztMixedPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) : IsProbabilityMeasure (ztMixedPoissonMeasure ρ) :=
  isProbabilityMeasure_cond_compl_singleton
    (mixedPoissonMeasure_singleton_zero_eq_one_iff.not.mpr hρ)

/-- Membership predicate on `Measure ℕ` for Mixed Poisson laws. -/
@[expose] def IsMixedPoisson (ν : Measure ℕ) : Prop :=
  ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ν = TauCeti.Probability.mixedPoissonMeasure ρ

/-- Membership predicate on `Measure ℕ` for Mixed Zero-Truncated Poisson (MZTP) laws. -/
@[expose] def IsMixedZTPoisson (ν : Measure ℕ) : Prop :=
  ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ν = mixedZTPoissonMeasure ρ

/-- Membership predicate on `Measure ℕ` for Zero-Truncated Mixed Poisson (ZTMP) laws. -/
@[expose] def IsZTMixedPoisson (ν : Measure ℕ) : Prop :=
  ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ρ ≠ Measure.dirac 0 ∧ ν = ztMixedPoissonMeasure ρ

@[simp, grind =] lemma isMixedPoisson_iff {ν : Measure ℕ} : IsMixedPoisson ν ↔
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ν = TauCeti.Probability.mixedPoissonMeasure ρ :=
  Iff.rfl

@[simp, grind =] lemma isMixedZTPoisson_iff {ν : Measure ℕ} : IsMixedZTPoisson ν ↔
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ν = mixedZTPoissonMeasure ρ := Iff.rfl

@[simp, grind =] lemma isZTMixedPoisson_iff {ν : Measure ℕ} : IsZTMixedPoisson ν ↔
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ρ ≠ Measure.dirac 0 ∧ ν = ztMixedPoissonMeasure ρ :=
  Iff.rfl

lemma IsMixedPoisson.isProbabilityMeasure {ν : Measure ℕ} (h : IsMixedPoisson ν) :
    IsProbabilityMeasure ν := by rcases h with ⟨ρ, _, rfl⟩; infer_instance

lemma IsMixedZTPoisson.isProbabilityMeasure {ν : Measure ℕ} (h : IsMixedZTPoisson ν) :
    IsProbabilityMeasure ν := by rcases h with ⟨ρ, _, rfl⟩; infer_instance

lemma IsZTMixedPoisson.isProbabilityMeasure {ν : Measure ℕ} (h : IsZTMixedPoisson ν) :
    IsProbabilityMeasure ν := by
  rcases h with ⟨ρ, _, hne, rfl⟩; exact isProbabilityMeasure_ztMixedPoissonMeasure ρ hne

lemma isMixedPoisson_poissonMeasure (r : ℝ≥0) : IsMixedPoisson (poissonMeasure r) :=
  ⟨Measure.dirac r, inferInstance, (TauCeti.Probability.mixedPoissonMeasure_dirac r).symm⟩

lemma isMixedZTPoisson_ztPoissonMeasure (r : ℝ≥0) : IsMixedZTPoisson (ztPoissonMeasure r) :=
  ⟨Measure.dirac r, inferInstance, (mixedZTPoissonMeasure_dirac r).symm⟩

lemma isZTMixedPoisson_ztPoissonMeasure_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) :
    IsZTMixedPoisson (ztPoissonMeasure r) := by
  refine ⟨Measure.dirac r, inferInstance, fun h ↦ hr ?_, ?_⟩
  · have h0 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {0}) h; simp [hr] at h0
  · rw [ztMixedPoissonMeasure_def, TauCeti.Probability.mixedPoissonMeasure_dirac,
      ztPoissonMeasure_of_ne_zero hr]

/-- **ZTMP ⊆ MZTP**: every ZTMP law `ztMixedPoissonMeasure ρ` (`ρ ≠ δ₀`) equals
`mixedZTPoissonMeasure ρ̃` for the explicit tilted mixing law
`ρ̃ = (1 - p₀)⁻¹ (1 - e^{-r}) dρ(r)`, which puts zero mass at `0`. -/
theorem exists_mixedZTPoissonMeasure_eq_ztMixedPoissonMeasure (ρ : Measure ℝ≥0)
    [IsProbabilityMeasure ρ] (hρ : ρ ≠ Measure.dirac 0) :
    ∃ ρ' : Measure ℝ≥0, IsProbabilityMeasure ρ' ∧ ρ' {0} = 0 ∧
      mixedZTPoissonMeasure ρ' = ztMixedPoissonMeasure ρ := by
  set p₀ : ℝ := (TauCeti.Probability.mixedPoissonMeasure ρ).real {0}
  have h1p₀_pos : 0 < 1 - p₀ :=
    sub_pos.mpr (mixedPoissonMeasure_real_singleton_zero_lt_one hρ)
  let w : ℝ≥0 → ℝ := fun r ↦ 1 - Real.exp (-(r : ℝ))
  let ρ' : Measure ℝ≥0 :=
    ENNReal.ofReal (1 - p₀)⁻¹ • ρ.withDensity (fun r : ℝ≥0 ↦ ENNReal.ofReal (w r))
  have hw_nn : ∀ r : ℝ≥0, 0 ≤ w r := fun r ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg))
  have hexp_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ))) ρ := by
    simpa only [neg_one_mul] using integrable_exp_mul_nnreal ρ (by norm_num : (-1 : ℝ) ≤ 0)
  have hw_lint : ∫⁻ r : ℝ≥0, ENNReal.ofReal (w r) ∂ρ = ENNReal.ofReal (1 - p₀) := by
    have hp₀_eq : p₀ = ∫ r : ℝ≥0, Real.exp (-(r : ℝ)) ∂ρ := by
      simpa [p₀] using TauCeti.Probability.mixedPoissonMeasure_real_singleton ρ 0
    have hw_val : ∫ r : ℝ≥0, w r ∂ρ = 1 - p₀ := by
      change ∫ r : ℝ≥0, (1 - Real.exp (-(r : ℝ))) ∂ρ = 1 - p₀
      rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul,
        hp₀_eq]
    rw [← hw_val]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).sub hexp_int)
      (ae_of_all _ hw_nn)).symm
  have hprob' : IsProbabilityMeasure ρ' := by
    refine ⟨?_⟩
    simp only [ρ', _root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hw_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1p₀_pos.le),
      inv_mul_cancel₀ h1p₀_pos.ne', ENNReal.ofReal_one]
  have hztmp_prob := isProbabilityMeasure_ztMixedPoissonMeasure ρ hρ
  refine ⟨ρ', hprob', by simp [ρ', w], Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; simp
  · rw [mixedZTPoissonMeasure_real_singleton, ztMixedPoissonMeasure_def,
      cond_compl_singleton_real_singleton hk,
      TauCeti.Probability.mixedPoissonMeasure_real_singleton]
    have hsmul : ∫ r : ℝ≥0, (ztPoissonMeasure r).real {k} ∂ρ' =
        (1 - p₀)⁻¹ * ∫ r : ℝ≥0, (ztPoissonMeasure r).real {k} ∂
          (ρ.withDensity (fun r : ℝ≥0 ↦ ENNReal.ofReal (w r))) := by
      simp only [ρ', integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h1p₀_pos.le),
        smul_eq_mul]
    rw [hsmul, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), div_eq_inv_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hw_nn r), smul_eq_mul]
    by_cases hr : r = 0
    · subst hr; simp [w, hk]
    · rw [ztPoissonMeasure_real_singleton_exp_neg hr hk]
      have hne := (one_sub_exp_neg_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))).ne'
      dsimp only [w]; field_simp

/-- Every `ztMixedPoissonMeasure ρ` (`ρ ≠ δ₀`) belongs to `IsMixedZTPoisson`. -/
theorem isMixedZTPoisson_ztMixedPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) : IsMixedZTPoisson (ztMixedPoissonMeasure ρ) := by
  obtain ⟨ρ', hprob', _, heq⟩ := exists_mixedZTPoissonMeasure_eq_ztMixedPoissonMeasure ρ hρ
  exact ⟨ρ', hprob', heq.symm⟩

/-- Every ZTMP distribution is an MZTP distribution (`ZTMP ⊆ MZTP`). -/
theorem IsZTMixedPoisson.isMixedZTPoisson {ν : Measure ℕ} (h : IsZTMixedPoisson ν) :
    IsMixedZTPoisson ν := by
  rcases h with ⟨ρ, _, hne, rfl⟩; exact isMixedZTPoisson_ztMixedPoissonMeasure ρ hne

/-! ### Analytic ZTMP probability-generating function and Valero et al. (2010) necessity -/

/-- Analytic continuation of the ZTMP probability-generating function to `{z : ℂ | z.re < 1}`. -/
noncomputable def ztmpPgfComplex (ρ : Measure ℝ≥0) (z : ℂ) : ℂ :=
  ((∫ r : ℝ≥0, Complex.exp ((r : ℂ) * (z - 1)) ∂ρ) -
    ((TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℂ)) /
    ((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ)

/-- Definitional unfolding of `ProbabilityTheory.ztmpPgfComplex`. -/
lemma ztmpPgfComplex_def (ρ : Measure ℝ≥0) (z : ℂ) : ztmpPgfComplex ρ z =
    ((∫ r : ℝ≥0, Complex.exp ((r : ℂ) * (z - 1)) ∂ρ) -
      ((TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℂ)) /
      ((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ) := by rfl

private lemma ztmpPgfComplex_eq_complexMGF (ρ : Measure ℝ≥0) (z : ℂ) :
    ztmpPgfComplex ρ z =
      (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ (z - 1) -
        ((TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℂ)) *
        (((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ)⁻¹) := by
  rw [ztmpPgfComplex_def, complexMGF, div_eq_mul_inv]; simp_rw [mul_comm (z - 1)]

private lemma mem_interior_integrableExpSet_of_lt_zero (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ]
    {t : ℝ} (ht : t < 0) :
    t ∈ interior (integrableExpSet (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) := by
  have hsub : Set.Iio (0 : ℝ) ⊆ integrableExpSet (fun r : ℝ≥0 ↦ (r : ℝ)) ρ :=
    fun _ (h : _ < 0) ↦ integrable_exp_mul_nnreal ρ h.le
  exact interior_maximal hsub isOpen_Iio ht

/-- Analyticity of `ztmpPgfComplex ρ` on the open left half-plane `{z : ℂ | z.re < 1}`. -/
theorem analyticOnNhd_ztmpPgfComplex (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] :
    AnalyticOnNhd ℂ (ztmpPgfComplex ρ) {z : ℂ | z.re < 1} := by
  simp_rw [funext (ztmpPgfComplex_eq_complexMGF ρ)]
  have hcomp : AnalyticOnNhd ℂ (fun z : ℂ ↦ complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ (z - 1))
      {z : ℂ | z.re < 1} :=
    analyticOnNhd_complexMGF.comp (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz ↦
      mem_interior_integrableExpSet_of_lt_zero ρ
        (by rw [Complex.sub_re, Complex.one_re, sub_lt_zero]; exact hz)
  exact (hcomp.sub analyticOnNhd_const).mul analyticOnNhd_const

/-- On `[-1, 1]`, `ztmpPgfComplex ρ (t : ℂ)` agrees with
`(pgf id (ztMixedPoissonMeasure ρ) t : ℂ)`. -/
theorem ztmpPgfComplex_ofReal_eq_pgf (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ztmpPgfComplex ρ (t : ℂ) =
      (TauCeti.Probability.pgf id (ztMixedPoissonMeasure ρ) t : ℂ) := by
  have hint_mp : Integrable (fun k : ℕ ↦ t ^ k) (TauCeti.Probability.mixedPoissonMeasure ρ) := by
    simpa only [id_eq] using TauCeti.Probability.integrable_pow_of_abs_le_one
      (μ := TauCeti.Probability.mixedPoissonMeasure ρ) aemeasurable_id (abs_le.mpr ht)
  have hpgf_mp : TauCeti.Probability.pgf id (TauCeti.Probability.mixedPoissonMeasure ρ) t =
      ∫ r : ℝ≥0, Real.exp ((r : ℝ) * (t - 1)) ∂ρ := by
    rw [TauCeti.Probability.pgf_def]; simp only [id_eq]
    rw [TauCeti.Probability.mixedPoissonMeasure_def, Measure.integral_bind
      (TauCeti.Probability.measurable_poissonMeasure).aemeasurable
      (by simpa only [TauCeti.Probability.mixedPoissonMeasure_def] using hint_mp)]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by
      simpa only [TauCeti.Probability.pgf_def, id_eq] using
        TauCeti.Probability.pgf_poissonMeasure r t)
  have hpgf_ztmp : TauCeti.Probability.pgf id (ztMixedPoissonMeasure ρ) t =
      ((∫ r : ℝ≥0, Real.exp ((r : ℝ) * (t - 1)) ∂ρ) -
        (TauCeti.Probability.mixedPoissonMeasure ρ).real {0}) /
        (1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0}) := by
    rw [TauCeti.Probability.pgf_def]; simp only [id_eq]
    rw [ztMixedPoissonMeasure_def, integral_cond_compl_singleton hint_mp,
      show ∫ k : ℕ, t ^ k ∂TauCeti.Probability.mixedPoissonMeasure ρ =
        TauCeti.Probability.pgf id (TauCeti.Probability.mixedPoissonMeasure ρ) t from
        (TauCeti.Probability.pgf_def id _ t).symm, hpgf_mp, pow_zero]
    simp only [smul_eq_mul, mul_one, inv_mul_eq_div]
  rw [hpgf_ztmp, ztmpPgfComplex_def]; push_cast; congr 2
  have hc : (fun r : ℝ≥0 ↦ Complex.exp ((r : ℂ) * ((t : ℂ) - 1))) =
      fun r : ℝ≥0 ↦ ((Real.exp ((r : ℝ) * (t - 1)) : ℝ) : ℂ) := funext fun r ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hc, integral_complex_ofReal]

/-- At `z = 0`, `ztmpPgfComplex ρ 0 = 0` for any measure `ρ`. -/
@[simp]
theorem ztmpPgfComplex_zero (ρ : Measure ℝ≥0) : ztmpPgfComplex ρ 0 = 0 := by
  rw [ztmpPgfComplex_def]
  have h0 : ∫ r : ℝ≥0, Complex.exp ((r : ℂ) * (0 - 1)) ∂ρ =
      ((TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℂ) := by
    have heq : (fun r : ℝ≥0 ↦ Complex.exp ((r : ℂ) * (0 - 1))) =
        fun r : ℝ≥0 ↦ ((Real.exp (-(r : ℝ)) : ℝ) : ℂ) := funext fun r ↦ by
      rw [zero_sub, mul_neg_one, ← Complex.ofReal_neg, Complex.ofReal_exp]
    rw [heq, integral_complex_ofReal, TauCeti.Probability.mixedPoissonMeasure_real_singleton ρ 0]
    simp
  rw [h0, sub_self, zero_div]

/-- At `z = 1`, `ztmpPgfComplex ρ 1 = 1` when `[IsProbabilityMeasure ρ]` and
`ρ ≠ Measure.dirac 0`. -/
@[simp]
theorem ztmpPgfComplex_one (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) : ztmpPgfComplex ρ 1 = 1 := by
  have hne : ((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (mixedPoissonMeasure_real_singleton_zero_lt_one hρ)).ne'
  rw [ztmpPgfComplex_def]
  simp only [sub_self, mul_zero, Complex.exp_zero, integral_const, probReal_univ, one_smul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, div_self hne, Complex.ofReal_one]

private lemma iteratedDeriv_ztmpPgfComplex_aux (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] (k : ℕ) :
    ∀ z : ℂ, z.re < 1 → iteratedDeriv (k + 1) (ztmpPgfComplex ρ) z =
      ((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ)⁻¹ *
        iteratedDeriv (k + 1) (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) (z - 1) := by
  induction k with
  | zero =>
    intro z hz; simp only [zero_add, iteratedDeriv_one]
    have hz' := mem_interior_integrableExpSet_of_lt_zero ρ (t := (z - 1).re)
      (by rw [Complex.sub_re, Complex.one_re, sub_lt_zero]; exact hz)
    have hcm := hasDerivAt_complexMGF hz'
    set c : ℂ := (((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ)⁻¹)
    set p₀ : ℂ := ((TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℂ)
    have hfun : (fun w : ℂ ↦
        (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ (w - 1) - p₀) * c) = ztmpPgfComplex ρ :=
      funext fun w ↦ (ztmpPgfComplex_eq_complexMGF ρ w).symm
    have htot : HasDerivAt (ztmpPgfComplex ρ)
        (c * deriv (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) (z - 1)) z := by
      rw [← hfun]
      convert (((hcm.comp z ((hasDerivAt_id' z).sub_const 1)).sub_const p₀).mul_const c) using 1
      · rfl
      · rw [hcm.deriv]; ring
    exact htot.deriv
  | succ k ih =>
    intro z hz; rw [iteratedDeriv_succ]
    set c : ℂ := (((1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0} : ℝ) : ℂ)⁻¹)
    have hev : iteratedDeriv (k + 1) (ztmpPgfComplex ρ) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c * iteratedDeriv (k + 1) (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) (w - 1) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hz' := mem_interior_integrableExpSet_of_lt_zero ρ (t := (z - 1).re)
      (by rw [Complex.sub_re, Complex.one_re, sub_lt_zero]; exact hz)
    have hcm := hasDerivAt_iteratedDeriv_complexMGF hz' (k + 1)
    have htot : HasDerivAt
        (fun w : ℂ ↦ c * iteratedDeriv (k + 1) (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) (w - 1))
        (c * iteratedDeriv (k + 2) (complexMGF (fun r : ℝ≥0 ↦ (r : ℝ)) ρ) (z - 1)) z := by
      convert ((hcm.comp z ((hasDerivAt_id' z).sub_const 1)).const_mul c) using 1
      · rfl
      · rw [iteratedDeriv_succ, hcm.deriv]; ring
    exact htot.deriv

/-- For `n ≥ 1` and real `x < 1`, the `n`-th complex derivative of `ztmpPgfComplex ρ` at `x`
is real and strictly positive when `[IsProbabilityMeasure ρ]` and `ρ ≠ Measure.dirac 0`. -/
theorem iteratedDeriv_ztmpPgfComplex_ofReal_pos (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x < 1) :
    0 < (iteratedDeriv n (ztmpPgfComplex ρ) (x : ℂ)).re ∧
      (iteratedDeriv n (ztmpPgfComplex ρ) (x : ℂ)).im = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hx' := mem_interior_integrableExpSet_of_lt_zero ρ (t := ((x : ℂ) - 1).re)
    (by rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re, sub_lt_zero]; exact hx)
  rw [iteratedDeriv_ztmpPgfComplex_aux ρ k (x : ℂ) (by simpa using hx),
    iteratedDeriv_complexMGF hx']
  have hreal_fun : (fun r : ℝ≥0 ↦ ((r : ℝ) : ℂ) ^ (k + 1) * Complex.exp (((x : ℂ) - 1) * (r : ℝ))) =
      fun r : ℝ≥0 ↦ (((r : ℝ) ^ (k + 1) * Real.exp ((x - 1) * (r : ℝ)) : ℝ) : ℂ) := by
    funext r
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    push_cast; rfl
  rw [hreal_fun, integral_complex_ofReal]
  have hint_pos : 0 < ∫ r : ℝ≥0, (r : ℝ) ^ (k + 1) * Real.exp ((x - 1) * (r : ℝ)) ∂ρ := by
    have hint_real :
        Integrable (fun r : ℝ≥0 ↦ (r : ℝ) ^ (k + 1) * Real.exp ((x - 1) * (r : ℝ))) ρ :=
      ((integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hx' (k + 1)).re).congr
        (ae_of_all _ fun r ↦ by
          dsimp only; rw [congrFun hreal_fun r, RCLike.re_eq_complex_re, Complex.ofReal_re])
    exact integral_pos_of_pos_on_Ioi hρ (fun r ↦ by positivity)
      (fun r hr ↦ mul_pos (pow_pos (NNReal.coe_pos.mpr hr) _) (Real.exp_pos _)) hint_real
  have h1p₀_pos := sub_pos.mpr (mixedPoissonMeasure_real_singleton_zero_lt_one hρ)
  set p₀ : ℝ := (TauCeti.Probability.mixedPoissonMeasure ρ).real {0}
  have hmul_eq : (((1 - p₀ : ℝ) : ℂ)⁻¹ *
      ((∫ r : ℝ≥0, (r : ℝ) ^ (k + 1) * Real.exp ((x - 1) * (r : ℝ)) ∂ρ : ℝ) : ℂ)) =
      (((1 - p₀)⁻¹ *
        (∫ r : ℝ≥0, (r : ℝ) ^ (k + 1) * Real.exp ((x - 1) * (r : ℝ)) ∂ρ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hmul_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (inv_pos.mpr h1p₀_pos) hint_pos, rfl⟩

/-- **Valero et al. (2010) finite left limit**: for `[IsProbabilityMeasure ρ]` with
`ρ ≠ Measure.dirac 0`, as `x → -∞` along `ℝ`, `ztmpPgfComplex ρ (x : ℂ)` converges to `-L` where
`L = (∫ r in Ioi 0, exp (-r) ∂ρ) / (1 - (mixedPoissonMeasure ρ).real {0}) > 0`. -/
theorem tendsto_ztmpPgfComplex_atBot (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : ρ ≠ Measure.dirac 0) :
    let L : ℝ := (∫ r : ℝ≥0 in Set.Ioi (0 : ℝ≥0), Real.exp (-(r : ℝ)) ∂ρ) /
      (1 - (TauCeti.Probability.mixedPoissonMeasure ρ).real {0})
    0 < L ∧ Tendsto (fun x : ℝ ↦ ztmpPgfComplex ρ (x : ℂ)) atBot (𝓝 (-(L : ℂ))) := by
  intro L; set p₀ : ℝ := (TauCeti.Probability.mixedPoissonMeasure ρ).real {0}
  have h1p₀_pos : 0 < 1 - p₀ := sub_pos.mpr (mixedPoissonMeasure_real_singleton_zero_lt_one hρ)
  have hexp_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ))) ρ := by
    simpa only [neg_one_mul] using integrable_exp_mul_nnreal ρ (by norm_num : (-1 : ℝ) ≤ 0)
  have hIoi_pos : 0 < ∫ r : ℝ≥0 in Set.Ioi (0 : ℝ≥0), Real.exp (-(r : ℝ)) ∂ρ := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_pos_of_pos_on_Ioi hρ
      (fun r ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) r)
      (fun r hr ↦ by rw [Set.indicator_of_mem hr]; exact Real.exp_pos _)
      (hexp_int.indicator measurableSet_Ioi)
  have hsplit : p₀ - ρ.real {0} = ∫ r : ℝ≥0 in Set.Ioi (0 : ℝ≥0), Real.exp (-(r : ℝ)) ∂ρ := by
    have hcomp : ({0} : Set ℝ≥0)ᶜ = Set.Ioi 0 := by ext r; simp [pos_iff_ne_zero]
    have hp₀_eq : p₀ = ∫ r : ℝ≥0, Real.exp (-(r : ℝ)) ∂ρ := by
      simpa [p₀] using TauCeti.Probability.mixedPoissonMeasure_real_singleton ρ 0
    have hadd := integral_add_compl (measurableSet_singleton (0 : ℝ≥0)) hexp_int
    rw [integral_singleton, NNReal.coe_zero, neg_zero, Real.exp_zero, smul_eq_mul, mul_one,
      hcomp, ← hp₀_eq] at hadd; linarith
  have htend_int : Tendsto (fun x : ℝ ↦ ∫ r : ℝ≥0, Real.exp ((r : ℝ) * (x - 1)) ∂ρ)
      atBot (𝓝 (ρ.real {0})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ≥0))]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (Eventually.of_forall fun x ↦ by fun_prop) ?_ (integrable_const 1) (ae_of_all _ fun r ↦ ?_)
    · filter_upwards [eventually_le_atBot (1 : ℝ)] with x hx; refine ae_of_all _ fun r ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg (by linarith))
    · by_cases hr : r = 0
      · subst hr; simp
      · rw [Set.indicator_of_notMem hr]
        exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot
          (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))
          (tendsto_atBot_add_const_right atBot (-1) tendsto_id))
  refine ⟨div_pos hIoi_pos h1p₀_pos, ?_⟩
  have heq : (fun x : ℝ ↦ ztmpPgfComplex ρ (x : ℂ)) =
      fun x : ℝ ↦ (((((∫ r : ℝ≥0, Real.exp ((r : ℝ) * (x - 1)) ∂ρ) - p₀) /
        (1 - p₀)) : ℝ) : ℂ) := by
    funext x; rw [ztmpPgfComplex_def]
    have hc : (fun r : ℝ≥0 ↦ Complex.exp ((r : ℂ) * ((x : ℂ) - 1))) =
        fun r : ℝ≥0 ↦ ((Real.exp ((r : ℝ) * (x - 1)) : ℝ) : ℂ) := funext fun r ↦ by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hc, integral_complex_ofReal]; push_cast; rfl
  rw [heq, show -(L : ℂ) = ((-L : ℝ) : ℂ) by push_cast; rfl]
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  rw [show -L = (ρ.real {0} - p₀) / (1 - p₀) by dsimp only [L]; rw [← hsplit]; ring]
  exact (htend_int.sub_const p₀).div_const (1 - p₀)

/-- **Valero et al. (2010) Theorem 1 necessity**: if the PGF of `ν : Measure ℕ` admits an analytic
continuation `H` to `{z : ℂ | z.re < 1}` whose real part tends to `-∞` as `x → -∞` along `ℝ`, then
`ν` is NOT a zero-truncated mixed Poisson distribution. -/
theorem not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot (ν : Measure ℕ) {H : ℂ → ℂ}
    (hH_an : AnalyticOnNhd ℂ H {z : ℂ | z.re < 1})
    (hH_pgf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, H (t : ℂ) = (TauCeti.Probability.pgf id ν t : ℂ))
    (hH_bot : Tendsto (fun x : ℝ ↦ (H (x : ℂ)).re) atBot atBot) :
    ¬ IsZTMixedPoisson ν := by
  rintro ⟨ρ, _, hρ_ne, rfl⟩
  let U : Set ℂ := {z : ℂ | z.re < 1}
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), H z = ztmpPgfComplex ρ z := by
    have hreal : ∀ᶠ t : ℝ in 𝓝[≠] 0, H (t : ℂ) = ztmpPgfComplex ρ (t : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by
        norm_num))] with t ht
      rw [hH_pgf t ht, ztmpPgfComplex_ofReal_eq_pgf ρ ⟨ht.1.le, ht.2.le⟩]
    exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦
      mt Complex.ofReal_eq_zero.mp hx).frequently hreal.frequently
  have heqU : Set.EqOn H (ztmpPgfComplex ρ) U := hH_an.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_ztmpPgfComplex ρ)
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
    (show (0 : ℂ) ∈ U from show (0 : ℂ).re < 1 from by norm_num) hfreq
  have ⟨_, hL_lim⟩ := tendsto_ztmpPgfComplex_atBot ρ hρ_ne
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hL_lim
  simp only [Function.comp_def, Complex.neg_re, Complex.ofReal_re] at hre_lim
  exact not_tendsto_atBot_of_tendsto_nhds (hre_lim.congr' (eventually_le_atBot (0 : ℝ) |>.mono
    fun x hx ↦ congrArg Complex.re (heqU (show (x : ℂ) ∈ U from by
      change x < 1; linarith)).symm)) hH_bot

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `Measure.dirac 1 = ztPoissonMeasure 0` is MZTP (`IsMixedZTPoisson`). -/
theorem isMixedZTPoisson_dirac_one : IsMixedZTPoisson (Measure.dirac 1) := by
  simpa only [ztPoissonMeasure_zero] using isMixedZTPoisson_ztPoissonMeasure 0

/-- Separation witness (Valero et al. 2010): `Measure.dirac 1` is MZTP
(`isMixedZTPoisson_dirac_one`) but NOT ZTMP (`¬ IsZTMixedPoisson (Measure.dirac 1)`), proving
`ZTMP ⊂ MZTP` is strict. -/
theorem not_isZTMixedPoisson_dirac_one : ¬ IsZTMixedPoisson (Measure.dirac 1) :=
  not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot (Measure.dirac 1) (H := id)
    analyticOnNhd_id (fun t _ ↦ by simp [TauCeti.Probability.pgf_def]) tendsto_id

/-- Positive ZTMP witness: for `0 < p < 1`, the zero-truncated geometric distribution
`(geometricMeasure p)[|{0}ᶜ]` is ZTMP (and hence MZTP). -/
theorem isZTMixedPoisson_cond_compl_zero_geometricMeasure {p : unitInterval} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) : IsZTMixedPoisson ((geometricMeasure p)[|{0}ᶜ]) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 (fun h ↦ hp1 (Subtype.ext h))
  let _ : IsProbabilityMeasure (gammaMeasure 1 ((p : ℝ) / (1 - (p : ℝ)))) :=
    isProbabilityMeasure_gammaMeasure one_pos (div_pos hp_pos (sub_pos.mpr hp_lt1))
  let ρ : Measure ℝ≥0 := (gammaMeasure 1 ((p : ℝ) / (1 - (p : ℝ)))).map Real.toNNReal
  have hρ_zero : ρ {0} = 0 := by
    dsimp only [ρ]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp
      (TauCeti.Probability.ae_pos_gammaMeasure 1 ((p : ℝ) / (1 - (p : ℝ)))))
    simpa [mem_ofPred_eq] using hx
  refine ⟨ρ, inferInstance, fun h ↦ ?_, ?_⟩
  · have h0 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {0}) h; simp [hρ_zero] at h0
  · rw [ztMixedPoissonMeasure_def,
      TauCeti.Probability.mixedPoissonMeasure_map_toNNReal_gammaMeasure one_pos hp_pos hp_lt1,
      ← TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp0]

/-- Non-MZTP witness: `Measure.dirac 2` is NOT MZTP (every MZTP law puts positive mass on `{1}`). -/
theorem not_isMixedZTPoisson_dirac_two : ¬ IsMixedZTPoisson (Measure.dirac 2) := by
  rintro ⟨ρ, _, heq⟩
  have h1 : (mixedZTPoissonMeasure ρ).real {1} = 0 := by
    rw [← heq]; simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 1)]
  rw [mixedZTPoissonMeasure_real_singleton] at h1
  have hpt : ∀ r : ℝ≥0, 0 < (ztPoissonMeasure r).real {1} := fun r ↦ by
    by_cases hr : r = 0
    · subst hr; simp
    · rw [ztPoissonMeasure_real_singleton_of_ne_zero hr one_ne_zero]
      have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      simpa using div_pos hr_pos (exp_sub_one_pos hr_pos)
  have hmeas : Integrable (fun r : ℝ≥0 ↦ (ztPoissonMeasure r).real {1}) ρ :=
    (integrable_const (1 : ℝ)).mono' (((Measure.measurable_coe (measurableSet_singleton 1)).comp
      measurable_ztPoissonMeasure).ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hae := (integral_eq_zero_iff_of_nonneg (fun r ↦ (hpt r).le) hmeas).mp h1
  obtain ⟨r, hr⟩ := hae.exists
  exact (hpt r).ne' hr

/-- Nontrivial strict MZTP overdispersion witness for the symmetric two-point mixing measure
`ρ = (1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 1`. -/
theorem variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure_twoPoint :
    let ρ : Measure ℝ≥0 := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let rStar : ℝ≥0 := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure ρ)
    variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure rStar) <
      variance (fun k : ℕ ↦ (k : ℝ)) (mixedZTPoissonMeasure ρ) := by
  intro ρ
  have hprob : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
  have hmem : MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 ρ := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) ρ :=
      Measurable.aestronglyMeasurable (by fun_prop)
    rw [memLp_two_iff_integrable_sq hmeas]
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hdirac : ∀ r₀ : ℝ≥0, ρ ≠ Measure.dirac r₀ := fun r₀ heq ↦ by
    have h0 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {0}) heq
    simp only [ρ, add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ≥0)),
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0)),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ≥0) ∉ ({0} : Set ℝ≥0)), mul_one, mul_zero,
      add_zero] at h0
    by_cases hr0 : r₀ = 0 <;> simp [hr0] at h0
  exact variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure ρ hmem hdirac

end ProbabilityTheory

end
