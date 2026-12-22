module

public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# DUS and Power Generalized DUS Probability Distortions and Measure Transforms

This module develops the DUS (`u ↦ (exp u - 1) / (exp 1 - 1)`) and Power Generalized DUS
(PGDUS, `u ↦ ((exp u - 1) / (exp 1 - 1)) ^ γ` for `γ > 0`) probability distortion families on
`[0, 1]`, their closed-form inverse distortions, and the induced probability measure transform
`ProbabilityTheory.pgdusTransform` on `Measure ℝ`:

1. **DUS and PGDUS distortions and closed-form inverses**:
   `dusDistortion`, `pgdusDistortion`, `pgdusInvDistortion`, unit-interval distortion verification
   (`IsDistortionFun`), strict monotonicity on `[0, 1]`, derivatives on `(0, ∞)`, mutual inverse
   identities, Galois equivalence on `[0, 1]`, and identification with `distortionQuantile`.
2. **PGDUS density and probability measure transform**:
   `pgdusDensity`, `pgdusTransform`, preservation of `IsProbabilityMeasure` and
   `NullSingletonClass`, distorted CDF `cdf (pgdusTransform γ μ) t = pgdusDistortion γ (cdf μ t)`,
   quantile transformation `(pgdusTransform γ μ).quantile p = μ.quantile (pgdusInvDistortion γ p)`,
   survival function, and right-hand hazard rate formula.
3. **Lebesgue density pushforward and exponential specialization**:
   `pgdusTransform_eq_withDensity` identifying `pgdusTransform γ μ` with
   `volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusDensity γ (cdf μ) f t))` for any density `f`,
   closed forms for `expMeasure r`, and non-vacuity and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.dusDistortion`, `ProbabilityTheory.pgdusDistortion`,
  `ProbabilityTheory.pgdusInvDistortion`: DUS and PGDUS distortion functions and inverse.
* `ProbabilityTheory.isDistortionFun_dusDistortion`,
  `ProbabilityTheory.isDistortionFun_pgdusDistortion`,
  `ProbabilityTheory.distortionQuantile_pgdusDistortion_eq`: unit-interval distortion and
  quantile characterizations.
* `ProbabilityTheory.pgdusDensity`, `ProbabilityTheory.pgdusTransform`,
  `ProbabilityTheory.cdf_pgdusTransform`, `ProbabilityTheory.quantile_pgdusTransform`,
  `ProbabilityTheory.survivalFun_pgdusTransform`, `ProbabilityTheory.hazardRate_pgdusTransform`:
  PGDUS measure transform and distributional functionals.
* `ProbabilityTheory.pgdusTransform_eq_withDensity`: Lebesgue density pushforward theorem.

## References

* P Gauthami, V M Chacko, *On a new PGDUS transformed model using Inverse Weibull distribution*,
  arXiv:2504.12307 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

/-! ### 1. DUS and PGDUS probability distortions and closed-form inverses -/

section DistortionDefs

/-- The DUS probability distortion function `u ↦ (exp u - 1) / (exp 1 - 1)`. -/
noncomputable def dusDistortion (u : ℝ) : ℝ :=
  (Real.exp u - 1) / (Real.exp 1 - 1)

/-- Function-level unfolding of `ProbabilityTheory.dusDistortion`. -/
theorem dusDistortion_def :
    dusDistortion = fun u ↦ (Real.exp u - 1) / (Real.exp 1 - 1) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.dusDistortion`. -/
@[simp, grind =]
theorem dusDistortion_apply (u : ℝ) :
    dusDistortion u = (Real.exp u - 1) / (Real.exp 1 - 1) := by rfl

/-- The Power Generalized DUS (PGDUS) distortion `u ↦ ((exp u - 1) / (exp 1 - 1)) ^ γ` for `γ > 0`
(totalized to `0` for `γ ≤ 0`). -/
noncomputable def pgdusDistortion (γ u : ℝ) : ℝ :=
  if 0 < γ then (dusDistortion u) ^ γ else 0

/-- Function-level unfolding of `ProbabilityTheory.pgdusDistortion`. -/
theorem pgdusDistortion_def (γ : ℝ) :
    pgdusDistortion γ = fun u ↦ if 0 < γ then (dusDistortion u) ^ γ else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pgdusDistortion`. -/
@[simp, grind =]
theorem pgdusDistortion_apply (γ u : ℝ) :
    pgdusDistortion γ u = if 0 < γ then (dusDistortion u) ^ γ else 0 := by rfl

/-- Closed-form inverse PGDUS distortion `p ↦ log (1 + (exp 1 - 1) * p ^ γ⁻¹)` for `γ > 0`
(totalized to `0` for `γ ≤ 0`). -/
noncomputable def pgdusInvDistortion (γ p : ℝ) : ℝ :=
  if 0 < γ then Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) else 0

/-- Function-level unfolding of `ProbabilityTheory.pgdusInvDistortion`. -/
theorem pgdusInvDistortion_def (γ : ℝ) :
    pgdusInvDistortion γ = fun p ↦
      if 0 < γ then Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pgdusInvDistortion`. -/
@[simp, grind =]
theorem pgdusInvDistortion_apply (γ p : ℝ) :
    pgdusInvDistortion γ p =
      if 0 < γ then Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) else 0 := by rfl

end DistortionDefs

section DusProperties

/-- Boundary evaluation `dusDistortion 0 = 0`. -/
theorem dusDistortion_zero : dusDistortion 0 = 0 := by
  simp [dusDistortion_apply]

/-- Boundary evaluation `dusDistortion 1 = 1`. -/
theorem dusDistortion_one : dusDistortion 1 = 1 := by
  rw [dusDistortion_apply, div_self exp_one_sub_one_pos.ne']

/-- Strict positivity of `dusDistortion u` for `0 < u`. -/
theorem dusDistortion_pos {u : ℝ} (hu : 0 < u) : 0 < dusDistortion u :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) exp_one_sub_one_pos

/-- Nonnegativity of `dusDistortion u` for `0 ≤ u`. -/
theorem dusDistortion_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ dusDistortion u :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)) exp_one_sub_one_pos.le

/-- Strict upper bound `dusDistortion u < 1` for `u < 1`. -/
theorem dusDistortion_lt_one {u : ℝ} (hu : u < 1) : dusDistortion u < 1 := by
  rw [dusDistortion_apply, div_lt_one exp_one_sub_one_pos]
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr hu) 1

/-- Upper bound `dusDistortion u ≤ 1` for `u ≤ 1`. -/
theorem dusDistortion_le_one {u : ℝ} (hu : u ≤ 1) : dusDistortion u ≤ 1 := by
  rw [dusDistortion_apply, div_le_one exp_one_sub_one_pos]
  exact sub_le_sub_right (Real.exp_le_exp.mpr hu) 1

/-- Global strict monotonicity of `dusDistortion` on `ℝ`. -/
theorem strictMono_dusDistortion : StrictMono dusDistortion := fun _ _ huv ↦
  div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr huv) 1) exp_one_sub_one_pos

/-- Strict monotonicity of `dusDistortion` on `[0, 1]`. -/
theorem strictMonoOn_dusDistortion : StrictMonoOn dusDistortion (Set.Icc 0 1) :=
  strictMono_dusDistortion.strictMonoOn (Set.Icc 0 1)

/-- Global continuity of `dusDistortion` on `ℝ`. -/
theorem continuous_dusDistortion : Continuous dusDistortion :=
  (Real.continuous_exp.sub continuous_const).div_const _

/-- `dusDistortion` is a univariate probability distortion function on `[0, 1]`. -/
theorem isDistortionFun_dusDistortion : IsDistortionFun dusDistortion :=
  ⟨continuous_dusDistortion.continuousOn, strictMonoOn_dusDistortion.monotoneOn,
    dusDistortion_zero, dusDistortion_one⟩

/-- Derivative of `dusDistortion` at any `u : ℝ`. -/
theorem hasDerivAt_dusDistortion (u : ℝ) :
    HasDerivAt dusDistortion (Real.exp u / (Real.exp 1 - 1)) u := by
  rw [dusDistortion_def]
  exact ((Real.hasDerivAt_exp u).sub_const 1).div_const (Real.exp 1 - 1)

/-- Chain-rule derivative for `x ↦ dusDistortion (F x)`. -/
theorem hasDerivAt_dusDistortion_comp {F : ℝ → ℝ} {f t : ℝ} (hF : HasDerivAt F f t) :
    HasDerivAt (fun x ↦ dusDistortion (F x)) ((Real.exp (F t) / (Real.exp 1 - 1)) * f) t :=
  HasDerivAt.comp t (hasDerivAt_dusDistortion (F t)) hF

end DusProperties

section PgdusProperties

/-- Evaluation of `pgdusDistortion γ u` for `0 < γ`. -/
theorem pgdusDistortion_of_pos {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    pgdusDistortion γ u = (dusDistortion u) ^ γ := by
  rw [pgdusDistortion_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Totalized evaluation `pgdusDistortion γ u = 0` for `γ ≤ 0`. -/
theorem pgdusDistortion_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (u : ℝ) :
    pgdusDistortion γ u = 0 := by
  rw [pgdusDistortion_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ)

/-- Boundary evaluation `pgdusDistortion γ 0 = 0` for all `γ : ℝ`. -/
theorem pgdusDistortion_zero (γ : ℝ) : pgdusDistortion γ 0 = 0 := by
  by_cases hγ : 0 < γ
  · rw [pgdusDistortion_of_pos hγ, dusDistortion_zero, Real.zero_rpow hγ.ne']
  · exact pgdusDistortion_of_nonpos (not_lt.mp hγ) 0

/-- Upper boundary evaluation `pgdusDistortion γ 1 = 1` for `0 < γ`. -/
theorem pgdusDistortion_one_right {γ : ℝ} (hγ : 0 < γ) : pgdusDistortion γ 1 = 1 := by
  rw [pgdusDistortion_of_pos hγ, dusDistortion_one, Real.one_rpow]

/-- At shape parameter `γ = 1`, `pgdusDistortion 1` coincides with `dusDistortion`. -/
theorem pgdusDistortion_one : pgdusDistortion 1 = dusDistortion := by
  ext u; rw [pgdusDistortion_of_pos zero_lt_one, Real.rpow_one]

/-- Lehmann power-family identity: for `0 < γ`, `pgdusDistortion γ` raises `dusDistortion` to the
power `γ`. -/
theorem pgdusDistortion_eq_rpow_dusDistortion {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    pgdusDistortion γ u = (dusDistortion u) ^ γ :=
  pgdusDistortion_of_pos hγ u

/-- Strict positivity of `pgdusDistortion γ u` for `0 < γ` and `0 < u`. -/
theorem pgdusDistortion_pos {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    0 < pgdusDistortion γ u := by
  rw [pgdusDistortion_of_pos hγ]
  exact Real.rpow_pos_of_pos (dusDistortion_pos hu) γ

/-- Nonnegativity of `pgdusDistortion γ u` for `0 ≤ u`. -/
theorem pgdusDistortion_nonneg {γ u : ℝ} (hu : 0 ≤ u) :
    0 ≤ pgdusDistortion γ u := by
  by_cases hγ : 0 < γ
  · rw [pgdusDistortion_of_pos hγ]
    exact Real.rpow_nonneg (dusDistortion_nonneg hu) γ
  · rw [pgdusDistortion_of_nonpos (not_lt.mp hγ)]

/-- Strict upper bound `pgdusDistortion γ u < 1` for `0 < γ`, `0 ≤ u`, and `u < 1`. -/
theorem pgdusDistortion_lt_one {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    pgdusDistortion γ u < 1 := by
  rw [pgdusDistortion_of_pos hγ]
  exact Real.rpow_lt_one (dusDistortion_nonneg hu0) (dusDistortion_lt_one hu1) hγ

/-- Upper bound `pgdusDistortion γ u ≤ 1` for `0 < γ`, `0 ≤ u`, and `u ≤ 1`. -/
theorem pgdusDistortion_le_one {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    pgdusDistortion γ u ≤ 1 := by
  rw [pgdusDistortion_of_pos hγ]
  exact Real.rpow_le_one (dusDistortion_nonneg hu0) (dusDistortion_le_one hu1) hγ.le

/-- Strict monotonicity of `pgdusDistortion γ` on `[0, 1]` for `0 < γ`. -/
theorem strictMonoOn_pgdusDistortion {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (pgdusDistortion γ) (Set.Icc 0 1) := by
  intro u hu v _ huv
  rw [pgdusDistortion_of_pos hγ u, pgdusDistortion_of_pos hγ v]
  exact Real.rpow_lt_rpow (dusDistortion_nonneg hu.1) (strictMono_dusDistortion huv) hγ

/-- For every `0 < γ`, `pgdusDistortion γ` is a univariate probability distortion function on
`[0, 1]`. -/
theorem isDistortionFun_pgdusDistortion {γ : ℝ} (hγ : 0 < γ) :
    IsDistortionFun (pgdusDistortion γ) := by
  refine (isDistortionFun_congr fun u _ ↦ (pgdusDistortion_of_pos hγ u).symm).mp ?_
  simpa only [Function.comp_def] using
    (isDistortionFun_rpow hγ).comp isDistortionFun_dusDistortion

/-- Derivative of `pgdusDistortion γ` at any strictly positive point `u > 0` for `0 < γ`. -/
theorem hasDerivAt_pgdusDistortion {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) :
    HasDerivAt (pgdusDistortion γ)
      ((γ / (Real.exp 1 - 1) ^ γ) * Real.exp u * (Real.exp u - 1) ^ (γ - 1)) u := by
  have hdus_pos : 0 < dusDistortion u := dusDistortion_pos hu0
  have he_pos : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have hexp_nonneg : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu0.le)
  have hraw := (hasDerivAt_dusDistortion u).rpow_const (p := γ) (Or.inl hdus_pos.ne')
  have hderiv_eq :
      (Real.exp u / (Real.exp 1 - 1)) * γ * (dusDistortion u) ^ (γ - 1) =
        (γ / (Real.exp 1 - 1) ^ γ) * Real.exp u * (Real.exp u - 1) ^ (γ - 1) := by
    rw [dusDistortion_apply, Real.div_rpow hexp_nonneg he_pos.le]
    have hpow : (Real.exp 1 - 1) ^ (γ - 1) * (Real.exp 1 - 1) = (Real.exp 1 - 1) ^ γ := by
      simpa [sub_add_cancel] using (Real.rpow_add_one he_pos.ne' (γ - 1)).symm
    calc
      (Real.exp u / (Real.exp 1 - 1)) * γ *
          ((Real.exp u - 1) ^ (γ - 1) / (Real.exp 1 - 1) ^ (γ - 1))
        = γ * ((Real.exp u / (Real.exp 1 - 1)) *
            ((Real.exp u - 1) ^ (γ - 1) / (Real.exp 1 - 1) ^ (γ - 1))) := by ring
      _ = γ * ((Real.exp u * (Real.exp u - 1) ^ (γ - 1)) /
            ((Real.exp 1 - 1) * (Real.exp 1 - 1) ^ (γ - 1))) := by rw [div_mul_div_comm]
      _ = γ * ((Real.exp u * (Real.exp u - 1) ^ (γ - 1)) /
            ((Real.exp 1 - 1) ^ (γ - 1) * (Real.exp 1 - 1))) := by rw [mul_comm (Real.exp 1 - 1)]
      _ = γ * ((Real.exp u * (Real.exp u - 1) ^ (γ - 1)) / (Real.exp 1 - 1) ^ γ) := by rw [hpow]
      _ = (γ / (Real.exp 1 - 1) ^ γ) * Real.exp u * (Real.exp u - 1) ^ (γ - 1) := by ring
  have hfun : pgdusDistortion γ = fun x ↦ (dusDistortion x) ^ γ :=
    funext fun x ↦ pgdusDistortion_of_pos hγ x
  rw [hfun]
  exact hraw.congr_deriv hderiv_eq

/-- Evaluation of `pgdusInvDistortion γ p` for `0 < γ`. -/
theorem pgdusInvDistortion_of_pos {γ : ℝ} (hγ : 0 < γ) (p : ℝ) :
    pgdusInvDistortion γ p = Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) := by
  rw [pgdusInvDistortion_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Totalized evaluation `pgdusInvDistortion γ p = 0` for `γ ≤ 0`. -/
theorem pgdusInvDistortion_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (p : ℝ) :
    pgdusInvDistortion γ p = 0 := by
  rw [pgdusInvDistortion_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ)

/-- Boundary evaluation `pgdusInvDistortion γ 0 = 0` for all `γ : ℝ`. -/
theorem pgdusInvDistortion_zero (γ : ℝ) : pgdusInvDistortion γ 0 = 0 := by
  by_cases hγ : 0 < γ
  · rw [pgdusInvDistortion_of_pos hγ, Real.zero_rpow (inv_ne_zero hγ.ne'), mul_zero,
      add_zero, Real.log_one]
  · exact pgdusInvDistortion_of_nonpos (not_lt.mp hγ) 0

/-- Upper boundary evaluation `pgdusInvDistortion γ 1 = 1` for `0 < γ`. -/
theorem pgdusInvDistortion_one_right {γ : ℝ} (hγ : 0 < γ) : pgdusInvDistortion γ 1 = 1 := by
  rw [pgdusInvDistortion_of_pos hγ, Real.one_rpow, mul_one, add_sub_cancel, Real.log_exp]

/-- Interior mapping property: `pgdusInvDistortion γ p ∈ (0, 1)` for `0 < γ` and `p ∈ (0, 1)`. -/
theorem pgdusInvDistortion_mem_Ioo {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    pgdusInvDistortion γ p ∈ Set.Ioo 0 1 := by
  have he_pos : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have hp_pow_pos : 0 < p ^ γ⁻¹ := Real.rpow_pos_of_pos hp0 _
  have hp_pow_lt : p ^ γ⁻¹ < 1 := Real.rpow_lt_one hp0.le hp1 (inv_pos.mpr hγ)
  have harg_gt : 1 < 1 + (Real.exp 1 - 1) * p ^ γ⁻¹ := by nlinarith
  have harg_lt : 1 + (Real.exp 1 - 1) * p ^ γ⁻¹ < Real.exp 1 := by nlinarith
  rw [pgdusInvDistortion_of_pos hγ]
  refine ⟨?_, ?_⟩
  · simpa only [Real.log_one] using Real.log_lt_log zero_lt_one harg_gt
  · simpa only [Real.log_exp] using Real.log_lt_log (zero_lt_one.trans harg_gt) harg_lt

/-- Closed unit-interval mapping property: `pgdusInvDistortion γ p ∈ [0, 1]` for `0 < γ` and
`p ∈ [0, 1]`. -/
theorem pgdusInvDistortion_mem_Icc {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pgdusInvDistortion γ p ∈ Set.Icc 0 1 := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · rw [pgdusInvDistortion_zero]
    exact ⟨le_rfl, zero_le_one⟩
  rcases hp1.eq_or_lt with rfl | hp1'
  · rw [pgdusInvDistortion_one_right hγ]
    exact ⟨zero_le_one, le_rfl⟩
  have h := pgdusInvDistortion_mem_Ioo hγ hp0' hp1'
  exact ⟨h.1.le, h.2.le⟩

/-- Right-inverse identity `pgdusDistortion γ (pgdusInvDistortion γ p) = p` for `0 < γ` and
`0 ≤ p`. -/
theorem pgdusDistortion_pgdusInvDistortion {γ p : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p) :
    pgdusDistortion γ (pgdusInvDistortion γ p) = p := by
  have he_pos : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have harg_pos : 0 < 1 + (Real.exp 1 - 1) * p ^ γ⁻¹ := by
    have := Real.rpow_nonneg hp γ⁻¹
    nlinarith
  rw [pgdusDistortion_of_pos hγ, dusDistortion_apply, pgdusInvDistortion_of_pos hγ,
    Real.exp_log harg_pos, add_sub_cancel_left, mul_div_cancel_left₀ _ he_pos.ne',
    ← Real.rpow_mul hp, inv_mul_cancel₀ hγ.ne', Real.rpow_one]

/-- Left-inverse identity `pgdusInvDistortion γ (pgdusDistortion γ u) = u` for `0 < γ` and
`0 ≤ u`. -/
theorem pgdusInvDistortion_pgdusDistortion {γ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) :
    pgdusInvDistortion γ (pgdusDistortion γ u) = u := by
  have he_pos : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have hdus_nonneg : 0 ≤ dusDistortion u := dusDistortion_nonneg hu
  rw [pgdusInvDistortion_of_pos hγ, pgdusDistortion_of_pos hγ,
    ← Real.rpow_mul hdus_nonneg, mul_inv_cancel₀ hγ.ne', Real.rpow_one,
    dusDistortion_apply, mul_div_cancel₀ _ he_pos.ne', add_sub_cancel, Real.log_exp]

/-- Exact identification of the unit-interval generalized quantile `distortionQuantile` of
`pgdusDistortion γ` on `[0, 1]` with `pgdusInvDistortion γ`. -/
theorem distortionQuantile_pgdusDistortion_eq {γ p : ℝ} (hγ : 0 < γ) (hp : p ∈ Set.Icc 0 1) :
    distortionQuantile (pgdusDistortion γ) p = pgdusInvDistortion γ p := by
  have hmem := pgdusInvDistortion_mem_Icc hγ hp.1 hp.2
  have hinv := (isDistortionFun_pgdusDistortion hγ).unitQuantile_apply_of_strictMonoOn
    (strictMonoOn_pgdusDistortion hγ) hmem
  rwa [pgdusDistortion_pgdusInvDistortion hγ hp.1] at hinv

/-- Strict monotonicity of `pgdusInvDistortion γ` on `[0, 1]` for `0 < γ`. -/
theorem strictMonoOn_pgdusInvDistortion {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (pgdusInvDistortion γ) (Set.Icc 0 1) :=
  ((isDistortionFun_pgdusDistortion hγ).strictMonoOn_unitQuantile).congr
    fun _ hp ↦ distortionQuantile_pgdusDistortion_eq hγ hp

/-- For every `0 < γ`, `pgdusInvDistortion γ` is a univariate probability distortion function on
`[0, 1]`. -/
theorem isDistortionFun_pgdusInvDistortion {γ : ℝ} (hγ : 0 < γ) :
    IsDistortionFun (pgdusInvDistortion γ) :=
  (isDistortionFun_congr fun _ hp ↦ distortionQuantile_pgdusDistortion_eq hγ hp).mp
    ((isDistortionFun_pgdusDistortion hγ).isDistortionFun_unitQuantile
      (strictMonoOn_pgdusDistortion hγ))

/-- Unit-interval Galois connection `pgdusInvDistortion γ p ≤ u ↔ p ≤ pgdusDistortion γ u` for
`0 < γ` and `p, u ∈ [0, 1]`. -/
theorem pgdusInvDistortion_le_iff {γ p u : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    pgdusInvDistortion γ p ≤ u ↔ p ≤ pgdusDistortion γ u := by
  rw [← distortionQuantile_pgdusDistortion_eq hγ ⟨hp0, hp1⟩]
  exact (isDistortionFun_pgdusDistortion hγ).unitQuantile_le_iff hp1 ⟨hu0, hu1⟩

/-- Strict unit-interval Galois equivalence
`u < pgdusInvDistortion γ p ↔ pgdusDistortion γ u < p` for `0 < γ` and `p, u ∈ [0, 1]`. -/
theorem lt_pgdusInvDistortion_iff {γ p u : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u < pgdusInvDistortion γ p ↔ pgdusDistortion γ u < p :=
  not_le.symm.trans ((pgdusInvDistortion_le_iff hγ hp0 hp1 hu0 hu1).not.trans not_le)

/-- Borel measurability of `pgdusInvDistortion γ` for every `γ : ℝ`. -/
@[fun_prop]
theorem measurable_pgdusInvDistortion (γ : ℝ) : Measurable (pgdusInvDistortion γ) := by
  by_cases hγ : 0 < γ
  · have hfun : pgdusInvDistortion γ =
        fun p ↦ Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) :=
      funext fun p ↦ pgdusInvDistortion_of_pos hγ p
    rw [hfun]
    exact (((measurable_id.pow_const γ⁻¹).const_mul (Real.exp 1 - 1)).const_add 1).log
  · have hfun : pgdusInvDistortion γ = fun _ ↦ (0 : ℝ) :=
      funext fun p ↦ pgdusInvDistortion_of_nonpos (not_lt.mp hγ) p
    rw [hfun]
    exact measurable_const

end PgdusProperties

/-! ### 2. PGDUS density and probability measure transform -/

section PgdusTransformDefs

/-- The PGDUS probability density function associated with shape `γ > 0`, cumulative distribution
function `F`, and density `f`:
`t ↦ (γ / (exp 1 - 1) ^ γ) * f t * exp (F t) * (exp (F t) - 1) ^ (γ - 1)` (totalized to `0` for
`γ ≤ 0`). -/
noncomputable def pgdusDensity (γ : ℝ) (F f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < γ then
    (γ / (Real.exp 1 - 1) ^ γ) * f t * Real.exp (F t) * (Real.exp (F t) - 1) ^ (γ - 1)
  else 0

/-- Function-level unfolding of `ProbabilityTheory.pgdusDensity`. -/
theorem pgdusDensity_def (γ : ℝ) (F f : ℝ → ℝ) :
    pgdusDensity γ F f = fun t ↦
      if 0 < γ then
        (γ / (Real.exp 1 - 1) ^ γ) * f t * Real.exp (F t) * (Real.exp (F t) - 1) ^ (γ - 1)
      else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pgdusDensity`. -/
@[simp, grind =]
theorem pgdusDensity_apply (γ : ℝ) (F f : ℝ → ℝ) (t : ℝ) :
    pgdusDensity γ F f t =
      if 0 < γ then
        (γ / (Real.exp 1 - 1) ^ γ) * f t * Real.exp (F t) * (Real.exp (F t) - 1) ^ (γ - 1)
      else 0 := by rfl

/-- The PGDUS probability measure transform on `Measure ℝ`, defined for `γ > 0` as the pushforward
of `volume.restrict (Set.Ioo 0 1)` under `u ↦ μ.quantile (pgdusInvDistortion γ u)` (totalized to
`0` for `γ ≤ 0`). -/
noncomputable def pgdusTransform (γ : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  if 0 < γ then
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (fun u ↦ μ.quantile (pgdusInvDistortion γ u))
  else 0

/-- Function-level unfolding of `ProbabilityTheory.pgdusTransform`. -/
theorem pgdusTransform_def (γ : ℝ) (μ : Measure ℝ) :
    pgdusTransform γ μ =
      if 0 < γ then
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map
          (fun u ↦ μ.quantile (pgdusInvDistortion γ u))
      else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pgdusTransform`. -/
@[simp, grind =]
theorem pgdusTransform_apply (γ : ℝ) (μ : Measure ℝ) :
    pgdusTransform γ μ =
      if 0 < γ then
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map
          (fun u ↦ μ.quantile (pgdusInvDistortion γ u))
      else 0 := by rfl

/-- Evaluation of `pgdusTransform γ μ` for `0 < γ`. -/
theorem pgdusTransform_of_pos {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ) :
    pgdusTransform γ μ =
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u ↦ μ.quantile (pgdusInvDistortion γ u)) := by
  rw [pgdusTransform_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Totalized evaluation `pgdusTransform γ μ = 0` for `γ ≤ 0`. -/
theorem pgdusTransform_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (μ : Measure ℝ) :
    pgdusTransform γ μ = 0 := by
  rw [pgdusTransform_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ)

end PgdusTransformDefs

section TransformProperties

private lemma measurable_quantile_pgdusInvDistortion (γ : ℝ) (μ : Measure ℝ) :
    Measurable (fun u ↦ μ.quantile (pgdusInvDistortion γ u)) :=
  μ.measurable_quantile.comp (measurable_pgdusInvDistortion γ)

/-- For every `0 < γ` and Borel measure `μ` on `ℝ`, `pgdusTransform γ μ` is a probability
measure. -/
theorem isProbabilityMeasure_pgdusTransform {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ) :
    IsProbabilityMeasure (pgdusTransform γ μ) := by
  rw [pgdusTransform_of_pos hγ]
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_quantile_pgdusInvDistortion γ μ) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one]

/-- Typeclass instance exposing `IsProbabilityMeasure (pgdusTransform γ μ)` when
`Fact (0 < γ)` is available. -/
instance instIsProbabilityMeasurePgdusTransform {γ : ℝ} [Fact (0 < γ)] (μ : Measure ℝ) :
    IsProbabilityMeasure (pgdusTransform γ μ) :=
  isProbabilityMeasure_pgdusTransform Fact.out μ

private lemma volume_Ioo_inter_Iic_of_mem_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c) = ENNReal.ofReal c := by
  rcases hc0.eq_or_lt with rfl | hc0'
  · have hemp : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 0 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro h0 _
      linarith
    rw [hemp, measure_empty, ENNReal.ofReal_zero]
  · rcases hc1.eq_or_lt with rfl | hc1'
    · have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 1 = Set.Ioo 0 1 := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, and_iff_left_iff_imp]
        exact fun h ↦ h.2.le
      rw [hsub, Real.volume_Ioo, sub_zero]
    · have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h0, _⟩, hxc⟩ ↦ ⟨h0, hxc⟩,
          fun ⟨h0, hxc⟩ ↦ ⟨⟨h0, hxc.trans_lt hc1'⟩, hxc⟩⟩
      rw [hsub, Real.volume_Ioc, sub_zero]

/-- Cumulative distribution function of `pgdusTransform γ μ`: for `0 < γ` and any Borel
measure `μ` on `ℝ`, `cdf (pgdusTransform γ μ) t = pgdusDistortion γ (cdf μ t)`. -/
theorem cdf_pgdusTransform {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ) (t : ℝ) :
    cdf (pgdusTransform γ μ) t = pgdusDistortion γ (cdf μ t) := by
  have hprob : IsProbabilityMeasure (pgdusTransform γ μ) :=
    isProbabilityMeasure_pgdusTransform hγ μ
  rw [cdf_eq_real, Measure.real, pgdusTransform_of_pos hγ,
    Measure.map_apply (measurable_quantile_pgdusInvDistortion γ μ) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  have hpre :
      (fun u ↦ μ.quantile (pgdusInvDistortion γ u)) ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (pgdusDistortion γ (cdf μ t)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
    constructor
    · rintro ⟨hq, hu0, hu1⟩
      have hmem := pgdusInvDistortion_mem_Ioo hγ hu0 hu1
      have hle := (μ.quantile_le_iff hmem.1 hmem.2).mp hq
      exact ⟨⟨hu0, hu1⟩, (pgdusInvDistortion_le_iff hγ hu0.le hu1.le
        (cdf_nonneg μ t) (cdf_le_one μ t)).mp hle⟩
    · rintro ⟨⟨hu0, hu1⟩, hu_le⟩
      have hmem := pgdusInvDistortion_mem_Ioo hγ hu0 hu1
      have hle := (pgdusInvDistortion_le_iff hγ hu0.le hu1.le
        (cdf_nonneg μ t) (cdf_le_one μ t)).mpr hu_le
      exact ⟨(μ.quantile_le_iff hmem.1 hmem.2).mpr hle, hu0, hu1⟩
  rw [hpre, volume_Ioo_inter_Iic_of_mem_Icc (pgdusDistortion_nonneg (cdf_nonneg μ t))
    (pgdusDistortion_le_one hγ (cdf_nonneg μ t) (cdf_le_one μ t)),
    ENNReal.toReal_ofReal (pgdusDistortion_nonneg (cdf_nonneg μ t))]

/-- If `μ` is atomless (`NullSingletonClass μ`), then `pgdusTransform γ μ` is also atomless for
every `0 < γ`. -/
theorem nullSingletonClass_pgdusTransform {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    NullSingletonClass (pgdusTransform γ μ) := by
  have hprob : IsProbabilityMeasure (pgdusTransform γ μ) :=
    isProbabilityMeasure_pgdusTransform hγ μ
  have hcont : Continuous (cdf (pgdusTransform γ μ)) := by
    rw [funext (cdf_pgdusTransform hγ μ)]
    exact (isDistortionFun_pgdusDistortion hγ).continuousOn.comp_continuous
      (Measure.continuous_cdf_of_noAtoms μ) fun t ↦ ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
  exact ⟨fun t ↦ (Measure.continuousAt_cdf_iff (pgdusTransform γ μ) t).mp hcont.continuousAt⟩

/-- Quantile transformation under `pgdusTransform γ μ`: for `0 < γ` and `p ∈ (0, 1)`,
`(pgdusTransform γ μ).quantile p = μ.quantile (pgdusInvDistortion γ p)`. -/
theorem quantile_pgdusTransform {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (pgdusTransform γ μ).quantile p = μ.quantile (pgdusInvDistortion γ p) := by
  refine Measure.quantile_eq_of_le_cdf_iff (pgdusTransform γ μ) μ fun x ↦ ?_
  rw [cdf_pgdusTransform hγ μ x]
  exact (pgdusInvDistortion_le_iff hγ hp0.le hp1.le (cdf_nonneg μ x) (cdf_le_one μ x)).symm

/-- Survival function of `pgdusTransform γ μ`: for `0 < γ` and any Borel measure `μ` on `ℝ`,
`survivalFun (pgdusTransform γ μ) t = 1 - pgdusDistortion γ (cdf μ t)`. -/
theorem survivalFun_pgdusTransform {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ) (t : ℝ) :
    survivalFun (pgdusTransform γ μ) t = 1 - pgdusDistortion γ (cdf μ t) := by
  rw [survivalFun_def, cdf_pgdusTransform hγ μ t]

/-- Chain-rule derivative for `x ↦ pgdusDistortion γ (F x)` when `0 < γ`, `0 < F t`, and
`HasDerivAt F (f t) t`. -/
theorem hasDerivAt_pgdusDistortion_comp {γ t : ℝ} {F f : ℝ → ℝ} (hγ : 0 < γ)
    (hF : HasDerivAt F (f t) t) (hF0 : 0 < F t) :
    HasDerivAt (fun x ↦ pgdusDistortion γ (F x)) (pgdusDensity γ F f t) t := by
  have hcomp := HasDerivAt.comp t (hasDerivAt_pgdusDistortion hγ hF0) hF
  refine hcomp.congr_deriv ?_
  rw [pgdusDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
  ring

/-- Derivative of `cdf (pgdusTransform γ μ)` at `t` when `0 < γ`, `HasDerivAt (cdf μ) (f t) t`,
and `0 < cdf μ t`. -/
theorem hasDerivAt_cdf_pgdusTransform {γ t : ℝ} {f : ℝ → ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    (hF : HasDerivAt (cdf μ) (f t) t) (hF0 : 0 < cdf μ t) :
    HasDerivAt (cdf (pgdusTransform γ μ)) (pgdusDensity γ (cdf μ) f t) t := by
  rw [funext (cdf_pgdusTransform hγ μ)]
  exact hasDerivAt_pgdusDistortion_comp hγ hF hF0

/-- Right-hand hazard rate of `pgdusTransform γ μ` at `t` where `0 < cdf μ t < 1` and
`HasDerivAt (cdf μ) (f t) t`. -/
theorem hazardRate_pgdusTransform {γ t : ℝ} {f : ℝ → ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    (hF : HasDerivAt (cdf μ) (f t) t) (hF0 : 0 < cdf μ t) (hF1 : cdf μ t < 1) :
    hazardRate (pgdusTransform γ μ) t =
      pgdusDensity γ (cdf μ) f t / (1 - pgdusDistortion γ (cdf μ t)) := by
  have hS_pos : 0 < survivalFun (pgdusTransform γ μ) t := by
    rw [survivalFun_pgdusTransform hγ μ t]
    exact sub_pos.mpr (pgdusDistortion_lt_one hγ (cdf_nonneg μ t) hF1)
  rw [hazardRate_eq_div_of_hasDerivAt (hasDerivAt_cdf_pgdusTransform hγ μ hF hF0) hS_pos,
    survivalFun_pgdusTransform hγ μ t]

/-- Multiplicative hazard-rate distortion relation expressing `hazardRate (pgdusTransform γ μ) t`
in terms of the baseline hazard rate `hazardRate μ t`. -/
theorem hazardRate_pgdusTransform_eq_mul {γ t : ℝ} {f : ℝ → ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    (hF : HasDerivAt (cdf μ) (f t) t) (hF0 : 0 < cdf μ t) (hF1 : cdf μ t < 1) :
    hazardRate (pgdusTransform γ μ) t =
      ((γ / (Real.exp 1 - 1) ^ γ) * survivalFun μ t * Real.exp (cdf μ t) *
        (Real.exp (cdf μ t) - 1) ^ (γ - 1) / (1 - pgdusDistortion γ (cdf μ t))) *
        hazardRate μ t := by
  have hSμ : 0 < survivalFun μ t := survivalFun_pos_iff_cdf_lt_one.mpr hF1
  have hhazμ : hazardRate μ t = f t / survivalFun μ t :=
    hazardRate_eq_div_of_hasDerivAt hF hSμ
  rw [hazardRate_pgdusTransform hγ μ hF hF0 hF1, pgdusDensity_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hγ h, hhazμ]
  field_simp [hSμ.ne']

end TransformProperties

/-! ### 3. Lebesgue density pushforward and exponential specialization -/

section DensityPushforward

/-- Nonnegativity of `pgdusDensity γ F f t` wherever `0 ≤ F t` and `0 ≤ f t`. -/
theorem pgdusDensity_nonneg {γ t : ℝ} {F f : ℝ → ℝ} (hFt : 0 ≤ F t) (hft : 0 ≤ f t) :
    0 ≤ pgdusDensity γ F f t := by
  by_cases hγ : 0 < γ
  · rw [pgdusDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
    have he : 0 ≤ Real.exp 1 - 1 := exp_one_sub_one_pos.le
    have hexp : 0 ≤ Real.exp (F t) - 1 := sub_nonneg.mpr (Real.one_le_exp hFt)
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hγ.le (Real.rpow_nonneg he γ)) hft)
      (Real.exp_nonneg (F t))) (Real.rpow_nonneg hexp (γ - 1))
  · rw [pgdusDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hγ]

/-- Lebesgue a.e. measurability of `pgdusDensity γ F f` when `F` is measurable and `f` is
Lebesgue a.e. measurable. -/
theorem aemeasurable_pgdusDensity (γ : ℝ) {F f : ℝ → ℝ} (hF : Measurable F)
    (hf : AEMeasurable f volume) :
    AEMeasurable (pgdusDensity γ F f) volume := by
  by_cases hγ : 0 < γ
  · have hfun : pgdusDensity γ F f = fun t ↦
        (γ / (Real.exp 1 - 1) ^ γ) * f t * Real.exp (F t) * (Real.exp (F t) - 1) ^ (γ - 1) :=
      funext fun t ↦ by rw [pgdusDensity_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h
    rw [hfun]
    have h1 : AEMeasurable (fun t ↦ (γ / (Real.exp 1 - 1) ^ γ) * f t) volume :=
      hf.const_mul _
    have h2 : AEMeasurable (fun t ↦ Real.exp (F t)) volume :=
      (Real.measurable_exp.comp hF).aemeasurable
    have h3 : AEMeasurable (fun t ↦ (Real.exp (F t) - 1) ^ (γ - 1)) volume :=
      (((Real.measurable_exp.comp hF).sub measurable_const).pow_const (γ - 1)).aemeasurable
    exact (h1.mul h2).mul h3
  · have hfun : pgdusDensity γ F f = fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ by rw [pgdusDensity_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hγ
    rw [hfun]
    exact aemeasurable_const

private lemma nullSingletonClass_of_eq_withDensity (μ : Measure ℝ) {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) :
    NullSingletonClass μ := by
  have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous volume _
  exact ⟨fun _ ↦ hac Real.volume_singleton⟩

private lemma integrableOn_Ioc_of_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (a b : ℝ) :
    IntegrableOn f (Set.Ioc a b) volume := by
  refine ⟨hf_meas.aestronglyMeasurable.restrict, ?_⟩
  have hfin : (∫⁻ t in Set.Ioc a b, ENNReal.ofReal (f t)) ≠ ⊤ := by
    rw [← withDensity_apply _ measurableSet_Ioc, ← hμ]
    exact measure_ne_top μ _
  refine (lintegral_congr_ae ?_).trans_lt hfin.lt_top
  filter_upwards [ae_restrict_of_ae hf_nonneg] with t ht
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht]

private lemma cdf_sub_eq_intervalIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) {a x : ℝ} (hax : a ≤ x) :
    cdf μ x - cdf μ a = ∫ u in a..x, f u := by
  have hint := integrableOn_Ioc_of_withDensity μ hf_meas hf_nonneg hμ a x
  have hdiff : Set.Iic x \ Set.Iic a = Set.Ioc a x := by
    ext z; simp [and_comm]
  rw [intervalIntegral.integral_of_le hax,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hf_nonneg) hint.aestronglyMeasurable,
    ← withDensity_apply _ measurableSet_Ioc, ← hμ, cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hax) measurableSet_Iic, hdiff, Measure.real]

private lemma lintegral_pgdusDensity_Ioc_of_cdf_pos {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    {a b : ℝ} (hab : a ≤ b) (hFa : 0 < cdf μ a) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (pgdusDensity γ (cdf μ) f x) =
      ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ a)) := by
  have hint_ab : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (integrableOn_Ioc_of_withDensity μ hf_meas hf_nonneg hμ a b)
  have hac_F : AbsolutelyContinuousOnInterval (cdf μ) a b := by
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ cdf μ a) a b :=
      (LipschitzWith.const (cdf μ a)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac0 := hac_const.add
      (hint_ab.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac0.congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    dsimp only [Pi.add_apply]
    linarith [cdf_sub_eq_intervalIntegral μ hf_meas hf_nonneg hμ hx.1]
  let g : ℝ → ℝ := pgdusDistortion γ
  let g' : ℝ → ℝ := fun w ↦
    (γ / (Real.exp 1 - 1) ^ γ) * Real.exp w * (Real.exp w - 1) ^ (γ - 1)
  have hcont_g' : ContinuousOn g' (Set.Icc (cdf μ a) 1) := by
    have h1 : ContinuousOn (fun w : ℝ ↦ (γ / (Real.exp 1 - 1) ^ γ) * Real.exp w)
        (Set.Icc (cdf μ a) 1) :=
      continuousOn_const.mul Real.continuous_exp.continuousOn
    have h2 : ContinuousOn (fun w : ℝ ↦ (Real.exp w - 1) ^ (γ - 1))
        (Set.Icc (cdf μ a) 1) := by
      refine ContinuousOn.rpow_const
        (Real.continuous_exp.continuousOn.sub continuousOn_const) fun w hw ↦ Or.inl ?_
      exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hFa.trans_le hw.1))).ne'
    exact h1.mul h2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g'
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith K g (Set.Icc (cdf μ a) 1) := by
    refine (convex_Icc (cdf μ a) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w hw ↦ (hasDerivAt_pgdusDistortion hγ (hFa.trans_le hw.1)).hasDerivWithinAt)
      fun w hw ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC w hw).trans (le_max_left C 0)
  have hmaps : MapsTo (cdf μ) (uIcc a b) (Set.Icc (cdf μ a) 1) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ⟨monotone_cdf μ hx.1, cdf_le_one μ x⟩
  have hac_gF : AbsolutelyContinuousOnInterval (g ∘ cdf μ) a b :=
    hlip.comp_absolutelyContinuousOnInterval hmaps hac_F
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ Set.Icc a b → HasDerivAt (cdf μ) (f x) x := by
    have hlebesgue := hint_ab.ae_hasDerivAt_integral
    have hdiff : ∀ᵐ x ∂volume, x ∈ Set.Icc a b → x ≠ a ∧ x ≠ b := by
      have hnull : volume ({a, b} : Set ℝ) = 0 :=
        measure_union_null Real.volume_singleton Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hxab
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      exact hx
    filter_upwards [hlebesgue, hdiff] with x hx_int hx_ne hxab
    rw [uIcc_of_le hab] at hx_int
    have ha_mem : a ∈ Set.Icc a b := left_mem_Icc.mpr hab
    have h1 := (hx_int hxab a ha_mem).const_add (cdf μ a)
    have hx_oo : x ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hxab.1 (Ne.symm (hx_ne hxab).1), lt_of_le_of_ne hxab.2 (hx_ne hxab).2⟩
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx_oo.1 hx_oo.2] with y hy
    linarith [cdf_sub_eq_intervalIntegral μ hf_meas hf_nonneg hμ hy.1.le]
  have hae_pgdus :
      ∀ᵐ x ∂volume, x ∈ Set.Ioc a b → deriv (g ∘ cdf μ) x = pgdusDensity γ (cdf μ) f x := by
    filter_upwards [hae_deriv] with x hx hxoc
    have hxcc : x ∈ Set.Icc a b := ⟨hxoc.1.le, hxoc.2⟩
    have hFx_pos : 0 < cdf μ x := hFa.trans_le (monotone_cdf μ hxcc.1)
    exact (hasDerivAt_pgdusDistortion_comp hγ (hx hxcc) hFx_pos).deriv
  have hint_eq : ∫ x in a..b, pgdusDensity γ (cdf μ) f x = g (cdf μ b) - g (cdf μ a) := by
    have hftc := hac_gF.integral_deriv_eq_sub
    dsimp only [Function.comp_apply] at hftc
    rw [← hftc, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (hae_pgdus.mono fun x hx hxoc ↦ (hx hxoc).symm))
  have hae_nonneg : ∀ᵐ x ∂volume, 0 ≤ pgdusDensity γ (cdf μ) f x :=
    hf_nonneg.mono fun x hx ↦ pgdusDensity_nonneg (cdf_nonneg μ x) hx
  have hmeas_dens : AEMeasurable (pgdusDensity γ (cdf μ) f) volume :=
    aemeasurable_pgdusDensity γ (monotone_cdf μ).measurable hf_meas
  have hint_pgdus : IntervalIntegrable (pgdusDensity γ (cdf μ) f) volume a b := by
    refine hac_gF.intervalIntegrable_deriv.congr_ae ?_
    rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr hae_pgdus
  have hfin : (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (pgdusDensity γ (cdf μ) f x)) ≠ ⊤ := by
    refine ne_top_of_lt ((lintegral_congr_ae ?_).trans_lt hint_pgdus.1.2)
    filter_upwards [ae_restrict_of_ae hae_nonneg] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hae_nonneg)
    hmeas_dens.aestronglyMeasurable.restrict, ← intervalIntegral.integral_of_le hab, hint_eq]

private lemma lintegral_pgdusDensity_Ioc_of_cdf_eq_zero {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    {a b : ℝ} (hab : a ≤ b) (hFb : cdf μ b = 0) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (pgdusDensity γ (cdf μ) f x) =
      ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ a)) := by
  have hFa : cdf μ a = 0 := le_antisymm ((monotone_cdf μ hab).trans_eq hFb) (cdf_nonneg μ a)
  rw [hFa, hFb, pgdusDistortion_zero, sub_self, ENNReal.ofReal_zero]
  have hint := integrableOn_Ioc_of_withDensity μ hf_meas hf_nonneg hμ a b
  have hint0 : ∫ x in Set.Ioc a b, f x = 0 := by
    rw [← intervalIntegral.integral_of_le hab,
      ← cdf_sub_eq_intervalIntegral μ hf_meas hf_nonneg hμ hab, hFa, hFb, sub_self]
  have hae0 : f =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf_nonneg) hint).mp hint0
  rw [lintegral_eq_zero_iff' (aemeasurable_pgdusDensity γ
    (monotone_cdf μ).measurable hf_meas).ennreal_ofReal.restrict]
  filter_upwards [hae0] with x hx
  simp [pgdusDensity_apply, hx, hγ]

private lemma lintegral_pgdusDensity_Ioc {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (pgdusDensity γ (cdf μ) f x) =
      ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ a)) := by
  by_cases hFa_pos : 0 < cdf μ a
  · exact lintegral_pgdusDensity_Ioc_of_cdf_pos hγ μ hf_meas hf_nonneg hμ hab hFa_pos
  have hFa0 : cdf μ a = 0 := le_antisymm (not_lt.mp hFa_pos) (cdf_nonneg μ a)
  by_cases hFb_pos : 0 < cdf μ b
  · have hnoatom : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity μ hμ
    have hcontF : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
    let S : Set ℝ := {x ∈ Set.Icc a b | cdf μ x = 0}
    have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.mpr hab, hFa0⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hcontF)
    let c : ℝ := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hac : a ≤ c := hc_mem.1.1
    have hcb : c ≤ b := hc_mem.1.2
    have hFc0 : cdf μ c = 0 := hc_mem.2
    have hcb_lt : c < b := by
      refine lt_of_le_of_ne hcb fun hceqb ↦ ?_
      rw [hceqb] at hFc0
      linarith
    have hpos_of_gt : ∀ y ∈ Set.Ioc c b, 0 < cdf μ y := by
      intro y hy
      by_contra! hle
      have hy0 : cdf μ y = 0 := le_antisymm hle (cdf_nonneg μ y)
      have hyS : y ∈ S := ⟨⟨hac.trans hy.1.le, hy.2⟩, hy0⟩
      exact hy.1.not_ge (le_csSup hS_bdd hyS)
    let ν : Measure ℝ :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (pgdusDensity γ (cdf μ) f x))
    have hdisj : Disjoint (Set.Ioc a c) (Set.Ioc c b) :=
      disjoint_iff_inter_eq_empty.mpr (by
        ext z
        simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and, not_le, and_imp]
        intro _ hzc hcz
        linarith)
    have hsplit : ν (Set.Ioc a b) = ν (Set.Ioc a c) + ν (Set.Ioc c b) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hac hcb, measure_union hdisj measurableSet_Ioc]
    have hleft : ν (Set.Ioc a c) = 0 := by
      rw [withDensity_apply _ measurableSet_Ioc,
        lintegral_pgdusDensity_Ioc_of_cdf_eq_zero hγ μ hf_meas hf_nonneg hμ hac hFc0,
        hFc0, pgdusDistortion_zero, hFa0, pgdusDistortion_zero, sub_self, ENNReal.ofReal_zero]
    let y : ℕ → ℝ := fun n ↦ c + (b - c) / ((n : ℝ) + 2)
    have hy_gt : ∀ n : ℕ, c < y n := fun n ↦ by
      have : 0 < (b - c) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hcb_lt) (by positivity)
      linarith
    have hy_lt : ∀ n : ℕ, y n < b := fun n ↦ by
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - c) / ((n : ℝ) + 2) < b - c :=
        div_lt_self (sub_pos.mpr hcb_lt) hden
      linarith
    have hy_anti : Antitone y := fun m n hmn ↦ by
      dsimp only [y]
      gcongr
    have hy_lim : Tendsto y atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ ↦ (b - c) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [y] using tendsto_const_nhds.add h0
    have hunion : Set.Ioc c b = ⋃ n : ℕ, Set.Ioc (y n) b := by
      ext x
      simp only [mem_Ioc, mem_iUnion]
      refine ⟨fun ⟨hcx, hxb⟩ ↦ ?_, fun ⟨n, hyx, hxb⟩ ↦ ⟨(hy_gt n).trans hyx, hxb⟩⟩
      obtain ⟨n, hn⟩ := ((hy_lim.eventually (Iio_mem_nhds hcx)).and
        (Filter.Eventually.of_forall fun _ ↦ hxb)).exists
      exact ⟨n, hn⟩
    have hmono_sets : Monotone (fun n : ℕ ↦ Set.Ioc (y n) b) :=
      fun m n hmn ↦ Set.Ioc_subset_Ioc_left (hy_anti hmn)
    have hright_sup : ν (Set.Ioc c b) = ⨆ n : ℕ, ν (Set.Ioc (y n) b) := by
      rw [hunion, hmono_sets.measure_iUnion]
    have hterm : ∀ n : ℕ,
        ν (Set.Ioc (y n) b) =
          ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ (y n))) := by
      intro n
      rw [withDensity_apply _ measurableSet_Ioc]
      exact lintegral_pgdusDensity_Ioc_of_cdf_pos hγ μ hf_meas hf_nonneg hμ
        (hy_lt n).le (hpos_of_gt (y n) ⟨hy_gt n, (hy_lt n).le⟩)
    have hcont_g : Continuous (pgdusDistortion γ ∘ cdf μ) :=
      (isDistortionFun_pgdusDistortion hγ).continuousOn.comp_continuous hcontF
        fun x ↦ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩
    have hlim_term : Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ (y n))))
        atTop (𝓝 (ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ c)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact tendsto_const_nhds.sub (hcont_g.continuousAt.tendsto.comp hy_lim)
    have hmono_term : Monotone (fun n : ℕ ↦
        ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ (y n)))) := by
      intro m n hmn
      dsimp only
      rw [← hterm m, ← hterm n]
      exact measure_mono (hmono_sets hmn)
    have hright : ν (Set.Ioc c b) =
        ENNReal.ofReal (pgdusDistortion γ (cdf μ b) - pgdusDistortion γ (cdf μ c)) := by
      rw [hright_sup]
      simp_rw [hterm]
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_term) hlim_term
    rw [← withDensity_apply _ measurableSet_Ioc]
    change ν (Set.Ioc a b) = _
    rw [hsplit, hleft, zero_add, hright, hFc0, hFa0]
  · exact lintegral_pgdusDensity_Ioc_of_cdf_eq_zero hγ μ hf_meas hf_nonneg hμ hab
      (le_antisymm (not_lt.mp hFb_pos) (cdf_nonneg μ b))

/-- Pushforward density theorem for `pgdusTransform`: if `0 < γ` and `μ` has Lebesgue density
`f ≥ 0` a.e., then `pgdusTransform γ μ` equals
`volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusDensity γ (cdf μ) f t))`. -/
theorem pgdusTransform_eq_withDensity {γ : ℝ} (hγ : 0 < γ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) :
    pgdusTransform γ μ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusDensity γ (cdf μ) f t)) := by
  let ν : Measure ℝ :=
    volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusDensity γ (cdf μ) f t))
  have hcont_g : ContinuousOn (pgdusDistortion γ) (Set.Icc 0 1) :=
    (isDistortionFun_pgdusDistortion hγ).continuousOn
  have hν_Iic : ∀ t : ℝ, ν (Set.Iic t) = ENNReal.ofReal (pgdusDistortion γ (cdf μ t)) := by
    intro t
    have hunion : Set.Iic t = ⋃ n : ℕ, Set.Ioc (t - (n : ℝ)) t := by
      ext x
      simp only [mem_Iic, mem_iUnion, mem_Ioc]
      refine ⟨fun hxt ↦ ?_, fun ⟨_, _, hxt⟩ ↦ hxt⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (t - x)
      exact ⟨n, by linarith, hxt⟩
    have hmono_sets : Monotone (fun n : ℕ ↦ Set.Ioc (t - (n : ℝ)) t) := by
      intro m n hmn
      refine Set.Ioc_subset_Ioc_left ?_
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hterm : ∀ n : ℕ,
        ν (Set.Ioc (t - (n : ℝ)) t) =
          ENNReal.ofReal (pgdusDistortion γ (cdf μ t) - pgdusDistortion γ (cdf μ (t - n))) := by
      intro n
      have hle : t - (n : ℝ) ≤ t := sub_le_self t (Nat.cast_nonneg n)
      rw [withDensity_apply _ measurableSet_Ioc]
      exact lintegral_pgdusDensity_Ioc hγ μ hf_meas hf_nonneg hμ hle
    have hlim_bot : Tendsto (fun n : ℕ ↦ t - (n : ℝ)) atTop atBot := by
      refine Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨⌈t - b⌉₊, fun n hn ↦ ?_⟩
      have h1 : t - b ≤ (⌈t - b⌉₊ : ℝ) := Nat.le_ceil (t - b)
      have h2 : (⌈t - b⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hlim_cdf : Tendsto (fun n : ℕ ↦ cdf μ (t - (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_cdf_atBot μ).comp hlim_bot
    have hlim_g : Tendsto (fun n : ℕ ↦ pgdusDistortion γ (cdf μ (t - (n : ℝ)))) atTop (𝓝 0) := by
      have h0 : Tendsto (pgdusDistortion γ) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        simpa only [pgdusDistortion_zero] using (hcont_g 0 ⟨le_rfl, zero_le_one⟩).tendsto
      exact h0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_cdf
        (Filter.Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩))
    have hlim_term : Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal (pgdusDistortion γ (cdf μ t) - pgdusDistortion γ (cdf μ (t - n))))
        atTop (𝓝 (ENNReal.ofReal (pgdusDistortion γ (cdf μ t)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim_g
    have hmono_term : Monotone (fun n : ℕ ↦
        ENNReal.ofReal (pgdusDistortion γ (cdf μ t) - pgdusDistortion γ (cdf μ (t - n)))) := by
      intro m n hmn
      dsimp only
      rw [← hterm m, ← hterm n]
      exact measure_mono (hmono_sets hmn)
    rw [hunion, hmono_sets.measure_iUnion]
    simp_rw [hterm]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_term) hlim_term
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
      exact exists_nat_ge x
    have hmono_Iic : Monotone (fun n : ℕ ↦ Set.Iic (n : ℝ)) :=
      fun m n hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
    have hlim_top : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop μ).comp tendsto_natCast_atTop_atTop
    have hlim_g1 : Tendsto (fun n : ℕ ↦ pgdusDistortion γ (cdf μ (n : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (pgdusDistortion γ) (𝓝[Set.Icc 0 1] 1) (𝓝 1) := by
        simpa only [pgdusDistortion_one_right hγ] using
          (hcont_g 1 ⟨zero_le_one, le_rfl⟩).tendsto
      exact h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_top
        (Filter.Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩))
    have hlim_one : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (pgdusDistortion γ (cdf μ (n : ℝ))))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_g1
    have hmono_one : Monotone (fun n : ℕ ↦ ENNReal.ofReal (pgdusDistortion γ (cdf μ (n : ℝ)))) := by
      intro m n hmn
      dsimp only
      rw [← hν_Iic m, ← hν_Iic n]
      exact measure_mono (hmono_Iic hmn)
    rw [huniv, hmono_Iic.measure_iUnion]
    simp_rw [hν_Iic]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_one) hlim_one
  have hprob_pgdus : IsProbabilityMeasure (pgdusTransform γ μ) :=
    isProbabilityMeasure_pgdusTransform hγ μ
  refine (Measure.cdf_eq_iff (pgdusTransform γ μ) ν).mp ?_
  ext t
  have hcdf_ν : cdf ν t = pgdusDistortion γ (cdf μ t) := by
    rw [cdf_eq_real, Measure.real, hν_Iic t,
      ENNReal.toReal_ofReal (pgdusDistortion_nonneg (cdf_nonneg μ t))]
  rw [cdf_pgdusTransform hγ μ t, hcdf_ν]

end DensityPushforward

/-! ### 4. Exponential specialization and non-vacuity / sharpness witnesses -/

section ExponentialAndWitnesses

private lemma cdf_expMeasure_eq_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    cdf (expMeasure r) t = 1 - Real.exp (-r * t) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf (expMeasure r) t
  have h2 := TauCeti.Probability.measureReal_Ioi_expMeasure hr t
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h] at h2
  rw [neg_mul]
  linarith

/-- Cumulative distribution function of the PGDUS-exponential law `pgdusTransform γ (expMeasure r)`
for `0 < γ`, `0 < r`, and `0 ≤ t`. -/
theorem cdf_pgdusTransform_expMeasure {γ r t : ℝ} (hγ : 0 < γ) (hr : 0 < r) (ht : 0 ≤ t) :
    cdf (pgdusTransform γ (expMeasure r)) t = pgdusDistortion γ (1 - Real.exp (-r * t)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [cdf_pgdusTransform hγ (expMeasure r) t, cdf_expMeasure_eq_of_nonneg hr ht]

/-- Survival function of the PGDUS-exponential law `pgdusTransform γ (expMeasure r)` for `0 < γ`,
`0 < r`, and `0 ≤ t`. -/
theorem survivalFun_pgdusTransform_expMeasure {γ r t : ℝ} (hγ : 0 < γ) (hr : 0 < r) (ht : 0 ≤ t) :
    survivalFun (pgdusTransform γ (expMeasure r)) t =
      1 - pgdusDistortion γ (1 - Real.exp (-r * t)) := by
  rw [survivalFun_def, cdf_pgdusTransform_expMeasure hγ hr ht]

/-- Right-hand hazard rate of the PGDUS-exponential law `pgdusTransform γ (expMeasure r)` for
`0 < γ`, `0 < r`, and `0 < t`. -/
theorem hazardRate_pgdusTransform_expMeasure {γ r t : ℝ} (hγ : 0 < γ) (hr : 0 < r) (ht : 0 < t) :
    hazardRate (pgdusTransform γ (expMeasure r)) t =
      pgdusDensity γ (cdf (expMeasure r)) (fun x ↦ r * Real.exp (-r * x)) t /
        (1 - pgdusDistortion γ (1 - Real.exp (-r * t))) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hF0 : 0 < cdf (expMeasure r) t := by
    rw [cdf_expMeasure_eq_of_nonneg hr ht.le]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hF1 : cdf (expMeasure r) t < 1 := by
    rw [cdf_expMeasure_eq_of_nonneg hr ht.le]
    linarith [Real.exp_pos (-r * t)]
  have hderiv : HasDerivAt (cdf (expMeasure r))
      ((fun x : ℝ ↦ r * Real.exp (-r * x)) t) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-r * x)) (r * Real.exp (-r * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -r * x) (-r) t := by
        simpa using (hasDerivAt_id t).const_mul (-r)
      simpa [mul_comm] using (h1.exp.const_sub 1).congr_deriv (by simp [mul_comm])
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact cdf_expMeasure_eq_of_nonneg hr (le_of_lt hx)
  rw [hazardRate_pgdusTransform (f := fun x ↦ r * Real.exp (-r * x)) hγ (expMeasure r)
    hderiv hF0 hF1, cdf_expMeasure_eq_of_nonneg hr ht.le]

/-- Non-vacuity witness: there exists `γ : ℝ` (namely `γ = 1`) for which `pgdusDistortion γ` is a
univariate probability distortion function on `[0, 1]`. -/
theorem exists_isDistortionFun_pgdusDistortion :
    ∃ γ : ℝ, IsDistortionFun (pgdusDistortion γ) :=
  ⟨1, isDistortionFun_pgdusDistortion zero_lt_one⟩

/-- Sharpness witness: at the boundary parameter `γ = 0`, the totalized function
`pgdusDistortion 0` vanishes identically and is not a probability distortion function on
`[0, 1]`. -/
theorem not_isDistortionFun_pgdusDistortion_zero :
    ¬ IsDistortionFun (pgdusDistortion 0) := by
  intro h
  have h1 := h.map_one
  rw [pgdusDistortion_of_nonpos le_rfl] at h1
  exact zero_ne_one h1

end ExponentialAndWitnesses

end ProbabilityTheory
