module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classical Kearns–Saul Inequality and Schlemm's Strict Unimodality Lemma

This module formalizes the classical Kearns–Saul sub-Gaussian inequality for centered Bernoulli
random variables (`ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p`) together with Schlemm's
strict unimodality theorem for the cumulant ratio:

1. **Bernoulli log-odds and centered CGF**: `ProbabilityTheory.bernoulliLogOdds`
   (`β_p = log ((1 - p) / p)`), `ProbabilityTheory.bernoulliCenteredCgf`
   (`g_p(s) = -p s + log (1 - p + p exp s)`), exact MGF and CGF identification with
   `x ↦ x - (p : ℝ)` under `bernoulliMeasure (1 : ℝ) 0 p`, monotonicity, divergence at `+∞`,
   and evaluation at `2 * bernoulliLogOdds p`.
2. **Schlemm's strict unimodality**: `ProbabilityTheory.kearnsSaulRatio`
   (`ψ_p(s) = g_p(s) / s ^ 2`) tends to `p * (1 - p) / 2` as `s → 0⁺`, is strictly increasing on
   `(0, 2 β_p]` and strictly decreasing on `[2 β_p, ∞)` for `0 < p < 1 / 2` with peak
   `(1 - 2p) / (4 β_p)`, and is strictly decreasing on `(0, ∞)` below `1 / 8` for `p = 1 / 2`.
3. **Optimal Kearns–Saul constant, sign asymmetry, and sharpness**:
   `ProbabilityTheory.kearnsSaulConst`, the sign comparison `M(-t) ≤ M(t)` (strict for `p < 1/2`),
   the full-line MGF bound, the `HasSubgaussianMGF` instance, optimality among quadratic MGF
   bounds, and concrete non-vacuity and sharpness witnesses at `p = 1 / 4` and `p = 1 / 2`.

## Main declarations

- `ProbabilityTheory.bernoulliLogOdds`, `ProbabilityTheory.bernoulliLogOdds_def`,
  `ProbabilityTheory.bernoulliLogOdds_apply`, `ProbabilityTheory.bernoulliLogOdds_pos`,
  `ProbabilityTheory.bernoulliLogOdds_half`, `ProbabilityTheory.bernoulliLogOdds_one_sub`,
  `ProbabilityTheory.exp_bernoulliLogOdds`.
- `ProbabilityTheory.bernoulliCenteredCgf`, `ProbabilityTheory.bernoulliCenteredCgf_def`,
  `ProbabilityTheory.bernoulliCenteredCgf_apply`, `ProbabilityTheory.bernoulliCenteredCgf_zero`,
  `ProbabilityTheory.bernoulliCenteredCgf_one_sub`, `ProbabilityTheory.mgf_sub_bernoulliMeasure`,
  `ProbabilityTheory.bernoulliCenteredCgf_eq_cgf`,
  `ProbabilityTheory.continuous_bernoulliCenteredCgf`,
  `ProbabilityTheory.strictMonoOn_bernoulliCenteredCgf`,
  `ProbabilityTheory.tendsto_bernoulliCenteredCgf_atTop`,
  `ProbabilityTheory.bernoulliCenteredCgf_two_mul_bernoulliLogOdds`.
- `ProbabilityTheory.kearnsSaulRatio`, `ProbabilityTheory.kearnsSaulRatio_def`,
  `ProbabilityTheory.kearnsSaulRatio_apply`, `ProbabilityTheory.kearnsSaulRatio_zero`,
  `ProbabilityTheory.tendsto_kearnsSaulRatio_nhdsGT_zero`,
  `ProbabilityTheory.strictMonoOn_kearnsSaulRatio`,
  `ProbabilityTheory.strictAntiOn_kearnsSaulRatio`,
  `ProbabilityTheory.strictAntiOn_kearnsSaulRatio_half`,
  `ProbabilityTheory.kearnsSaulRatio_half_lt`, `ProbabilityTheory.kearnsSaulRatio_peak`.
- `ProbabilityTheory.kearnsSaulConst`, `ProbabilityTheory.kearnsSaulConst_def`,
  `ProbabilityTheory.kearnsSaulConst_half`, `ProbabilityTheory.kearnsSaulConst_of_ne`,
  `ProbabilityTheory.kearnsSaulConst_one_sub`, `ProbabilityTheory.kearnsSaulConst_pos`.
- `ProbabilityTheory.bernoulli_neg_mgf_le_pos`, `ProbabilityTheory.bernoulli_neg_mgf_lt_pos`,
  `ProbabilityTheory.bernoulli_neg_mgf_eq_pos_iff`.
- `ProbabilityTheory.bernoulliCenteredCgf_le_kearnsSaul`,
  `ProbabilityTheory.mgf_sub_bernoulliMeasure_le_kearnsSaul`,
  `ProbabilityTheory.hasSubgaussianMGF_sub_bernoulliMeasure`,
  `ProbabilityTheory.kearnsSaulConst_le_of_forall_mgf_le`,
  `ProbabilityTheory.kearnsSaulConst_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.kearnsSaul_witness_quarter`, `ProbabilityTheory.kearnsSaul_witness_half`.

## References

- M. Kearns and L. Saul, *Large deviation methods for approximate probabilistic inference*,
  UAI 1998.
- V. V. Buldygin and K. K. Moskvichova, *The sub-Gaussian norm of a binary random variable*,
  Theory Probab. Math. Statist. 86 (2013), 33–49.
- E. Schlemm, *The Kearns–Saul inequality for Bernoulli and Poisson-binomial distributions*,
  J. Theoret. Probab. 29 (2016), 48–62.
* El Mahdi Khribch, Badr-Eddine Chérief-Abdellatif, *Convex Order Comparisons for Sub-Gamma
  Random Variables*, arXiv:2609.02398 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Bernoulli log-odds -/

section LogOdds

/-- Log-odds `log ((1 - p) / p)` of a Bernoulli parameter `p : ℝ`. -/
noncomputable def bernoulliLogOdds (p : ℝ) : ℝ :=
  Real.log ((1 - p) / p)

/-- Function-level definitional unfolding of `ProbabilityTheory.bernoulliLogOdds`. -/
theorem bernoulliLogOdds_def : bernoulliLogOdds = fun p ↦ Real.log ((1 - p) / p) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.bernoulliLogOdds`. -/
theorem bernoulliLogOdds_apply (p : ℝ) : bernoulliLogOdds p = Real.log ((1 - p) / p) := by rfl

/-- For `p ∈ (0, 1 / 2)`, the Bernoulli log-odds `bernoulliLogOdds p` is strictly positive. -/
theorem bernoulliLogOdds_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bernoulliLogOdds p := by
  rw [bernoulliLogOdds_apply]
  exact Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))

/-- At `p = 1 / 2`, the Bernoulli log-odds vanishes. -/
@[grind =]
theorem bernoulliLogOdds_half : bernoulliLogOdds (1 / 2) = 0 := by
  rw [bernoulliLogOdds_apply]; norm_num

/-- Complement symmetry of `bernoulliLogOdds`: `bernoulliLogOdds (1 - p) = -bernoulliLogOdds p`.
-/
theorem bernoulliLogOdds_one_sub (p : ℝ) :
    bernoulliLogOdds (1 - p) = -bernoulliLogOdds p := by
  rw [bernoulliLogOdds_apply, bernoulliLogOdds_apply, sub_sub_cancel, ← inv_div, Real.log_inv]

/-- Exponential identity `exp (bernoulliLogOdds p) = (1 - p) / p` for `p ∈ (0, 1)`. -/
theorem exp_bernoulliLogOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (bernoulliLogOdds p) = (1 - p) / p := by
  rw [bernoulliLogOdds_apply]
  exact Real.exp_log (div_pos (sub_pos.mpr hp.2) hp.1)

end LogOdds

/-! ### 2. Centered Bernoulli CGF and tilt calculus -/

section CenteredCgf

/-- Centered Bernoulli cumulant-generating function `-p * s + log (1 - p + p * exp s)`. -/
noncomputable def bernoulliCenteredCgf (p s : ℝ) : ℝ :=
  -p * s + Real.log (1 - p + p * Real.exp s)

/-- Function-level definitional unfolding of `ProbabilityTheory.bernoulliCenteredCgf`. -/
theorem bernoulliCenteredCgf_def :
    bernoulliCenteredCgf = fun p s ↦ -p * s + Real.log (1 - p + p * Real.exp s) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.bernoulliCenteredCgf`. -/
theorem bernoulliCenteredCgf_apply (p s : ℝ) :
    bernoulliCenteredCgf p s = -p * s + Real.log (1 - p + p * Real.exp s) := by rfl

private noncomputable def bernoulliTiltDen (p s : ℝ) : ℝ :=
  1 - p + p * Real.exp s

private lemma bernoulliTiltDen_apply (p s : ℝ) :
    bernoulliTiltDen p s = 1 - p + p * Real.exp s := rfl

private lemma bernoulliTiltDen_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    0 < bernoulliTiltDen p s := by
  rw [bernoulliTiltDen_apply]
  rcases hp.1.eq_or_lt with rfl | hp0
  · norm_num
  · linarith [sub_nonneg.mpr hp.2, mul_pos hp0 (Real.exp_pos s)]

/-- At `s = 0`, `bernoulliCenteredCgf p 0` vanishes for all `p : ℝ`. -/
@[simp, grind =]
theorem bernoulliCenteredCgf_zero (p : ℝ) : bernoulliCenteredCgf p 0 = 0 := by
  simp [bernoulliCenteredCgf_apply]

/-- Reflection identity `bernoulliCenteredCgf (1 - p) s = bernoulliCenteredCgf p (-s)` for
`p ∈ [0, 1]`. -/
theorem bernoulliCenteredCgf_one_sub {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    bernoulliCenteredCgf (1 - p) s = bernoulliCenteredCgf p (-s) := by
  have hden : 0 < bernoulliTiltDen p (-s) := bernoulliTiltDen_pos hp (-s)
  have hexp_inv : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac : 1 - (1 - p) + (1 - p) * Real.exp s = Real.exp s * bernoulliTiltDen p (-s) := by
    rw [bernoulliTiltDen_apply]
    calc 1 - (1 - p) + (1 - p) * Real.exp s
        = Real.exp s * (1 - p) + p * (Real.exp s * Real.exp (-s)) := by
          rw [hexp_inv, mul_one]; ring
      _ = Real.exp s * (1 - p + p * Real.exp (-s)) := by ring
  rw [bernoulliCenteredCgf_apply, bernoulliCenteredCgf_apply, hfac,
    Real.log_mul (Real.exp_pos s).ne' hden.ne', Real.log_exp, bernoulliTiltDen_apply]
  ring

/-- Moment-generating function of the centered Bernoulli variable `x ↦ x - (p : ℝ)` under
`bernoulliMeasure (1 : ℝ) 0 p`. -/
theorem mgf_sub_bernoulliMeasure (p : unitInterval) (s : ℝ) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) s =
      Real.exp (bernoulliCenteredCgf p s) := by
  have hden : 0 < bernoulliTiltDen (p : ℝ) s := bernoulliTiltDen_pos p.property s
  rw [mgf, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  rw [bernoulliCenteredCgf_apply, Real.exp_add, ← bernoulliTiltDen_apply, Real.exp_log hden,
    bernoulliTiltDen_apply]
  have hexp : Real.exp (s * (1 - (p : ℝ))) = Real.exp (-(p : ℝ) * s) * Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp0 : Real.exp (s * (0 - (p : ℝ))) = Real.exp (-(p : ℝ) * s) := by congr 1; ring
  rw [hexp, hexp0]; ring

/-- Cumulant-generating function identity `bernoulliCenteredCgf p s = cgf (fun x ↦ x - p)
(bernoulliMeasure (1 : ℝ) 0 p) s` for `p : unitInterval`. -/
theorem bernoulliCenteredCgf_eq_cgf (p : unitInterval) (s : ℝ) :
    bernoulliCenteredCgf p s = cgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) s := by
  rw [cgf, mgf_sub_bernoulliMeasure, Real.log_exp]

/-- Continuity of `bernoulliCenteredCgf p` for `p ∈ [0, 1]`. -/
theorem continuous_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (bernoulliCenteredCgf p) := by
  rw [bernoulliCenteredCgf_def]
  refine (continuous_const.mul continuous_id).add
    (Continuous.log (by fun_prop) fun s ↦ (bernoulliTiltDen_pos hp s).ne')

private noncomputable def bernoulliTiltMass (p s : ℝ) : ℝ := p * Real.exp s / bernoulliTiltDen p s

private noncomputable def bernoulliCgfDeriv (p s : ℝ) : ℝ := bernoulliTiltMass p s - p

private noncomputable def bernoulliCgfDeriv2 (p s : ℝ) : ℝ :=
  bernoulliTiltMass p s * (1 - bernoulliTiltMass p s)

private noncomputable def bernoulliCgfDeriv3 (p s : ℝ) : ℝ :=
  bernoulliTiltMass p s * (1 - bernoulliTiltMass p s) * (1 - 2 * bernoulliTiltMass p s)

private lemma one_sub_bernoulliTiltMass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    1 - bernoulliTiltMass p s = (1 - p) / bernoulliTiltDen p s := by
  have hden : bernoulliTiltDen p s ≠ 0 := (bernoulliTiltDen_pos hp s).ne'
  rw [bernoulliTiltMass, one_sub_div hden, bernoulliTiltDen]; ring

private lemma bernoulliTiltMass_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    bernoulliTiltMass p s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hden : 0 < bernoulliTiltDen p s := bernoulliTiltDen_pos hpIcc s
  refine ⟨div_pos (mul_pos hp.1 (Real.exp_pos s)) hden, ?_⟩
  rw [← sub_pos, one_sub_bernoulliTiltMass hpIcc s]
  exact div_pos (sub_pos.mpr hp.2) hden

private lemma hasDerivAt_bernoulliTiltDen (p s : ℝ) :
    HasDerivAt (bernoulliTiltDen p) (p * Real.exp s) s :=
  (((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (bernoulliCenteredCgf p) (bernoulliCgfDeriv p s) s := by
  have hlin : HasDerivAt (fun x ↦ -p * x) (-p) s := by
    simpa using (hasDerivAt_id s).const_mul (-p)
  have hlog : HasDerivAt (fun x ↦ Real.log (bernoulliTiltDen p x)) (bernoulliTiltMass p s) s :=
    (hasDerivAt_bernoulliTiltDen p s).log (bernoulliTiltDen_pos hp s).ne'
  refine ((hlin.add hlog).congr_deriv (by rw [bernoulliCgfDeriv]; ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ ↦ rfl

private lemma hasDerivAt_bernoulliTiltMass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (bernoulliTiltMass p) (bernoulliCgfDeriv2 p s) s := by
  have hden : bernoulliTiltDen p s ≠ 0 := (bernoulliTiltDen_pos hp s).ne'
  have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul p
  refine ((hnum.div (hasDerivAt_bernoulliTiltDen p s) hden).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  rw [bernoulliCgfDeriv2, one_sub_bernoulliTiltMass hp s, bernoulliTiltMass, bernoulliTiltDen]
  field_simp [show 1 - p + p * Real.exp s ≠ 0 by simpa [bernoulliTiltDen] using hden]; ring

private lemma hasDerivAt_bernoulliCgfDeriv {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (bernoulliCgfDeriv p) (bernoulliCgfDeriv2 p s) s :=
  ((hasDerivAt_bernoulliTiltMass hp s).sub_const p).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_bernoulliCgfDeriv2 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (bernoulliCgfDeriv2 p) (bernoulliCgfDeriv3 p s) s := by
  have hq := hasDerivAt_bernoulliTiltMass hp s
  refine ((hq.mul (hq.const_sub 1)).congr_deriv (by
    rw [bernoulliCgfDeriv3, bernoulliCgfDeriv2]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private lemma bernoulliCgfDeriv_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    bernoulliCgfDeriv p s = p * (1 - p) * (Real.exp s - 1) / bernoulliTiltDen p s := by
  have hden : 1 - p + p * Real.exp s ≠ 0 := (bernoulliTiltDen_pos hp s).ne'
  rw [bernoulliCgfDeriv, bernoulliTiltMass, bernoulliTiltDen]; field_simp [hden]; ring

/-- For `p ∈ (0, 1)`, `bernoulliCenteredCgf p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (bernoulliCenteredCgf p) (Set.Ici 0) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuous_bernoulliCenteredCgf hpIcc).continuousOn
    (fun s _ ↦ (hasDerivAt_bernoulliCenteredCgf hpIcc s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hs
  rw [bernoulliCgfDeriv_eq hpIcc s]
  have hnum : 0 < p * (1 - p) * (Real.exp s - 1) :=
    mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs))
  exact div_pos hnum (bernoulliTiltDen_pos hpIcc s)

/-- For `p ∈ (0, 1)`, `bernoulliCenteredCgf p s → +∞` as `s → +∞`. -/
theorem tendsto_bernoulliCenteredCgf_atTop {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (bernoulliCenteredCgf p) atTop atTop := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlin : Tendsto (fun s : ℝ ↦ (1 - p) * s + Real.log p) atTop atTop :=
    Tendsto.atTop_add (tendsto_id.const_mul_atTop h1p) tendsto_const_nhds
  refine tendsto_atTop_mono (fun s ↦ ?_) hlin
  have hpe : 0 < p * Real.exp s := mul_pos hp.1 (Real.exp_pos s)
  have hle : p * Real.exp s ≤ 1 - p + p * Real.exp s := by linarith
  have hlog : Real.log p + s ≤ Real.log (1 - p + p * Real.exp s) := by
    calc Real.log p + s = Real.log (p * Real.exp s) := by
          rw [Real.log_mul hp.1.ne' (Real.exp_pos s).ne', Real.log_exp]
      _ ≤ Real.log (1 - p + p * Real.exp s) := Real.log_le_log hpe hle
  rw [bernoulliCenteredCgf_apply]; linarith

/-- Exact evaluation at twice the log-odds: for `p ∈ (0, 1)`,
`bernoulliCenteredCgf p (2 * bernoulliLogOdds p) = (1 - 2 * p) * bernoulliLogOdds p`. -/
theorem bernoulliCenteredCgf_two_mul_bernoulliLogOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliCenteredCgf p (2 * bernoulliLogOdds p) = (1 - 2 * p) * bernoulliLogOdds p := by
  have hexp : Real.exp (2 * bernoulliLogOdds p) = ((1 - p) / p) ^ 2 := by
    rw [show (2 : ℝ) * bernoulliLogOdds p = ((2 : ℕ) : ℝ) * bernoulliLogOdds p by norm_num,
      exp_natCast_mul, exp_bernoulliLogOdds hp]
  have hden : 1 - p + p * ((1 - p) / p) ^ 2 = (1 - p) / p := by
    field_simp [hp.1.ne']; ring
  rw [bernoulliCenteredCgf_apply, hexp, hden, ← bernoulliLogOdds_apply p]; ring

end CenteredCgf

/-! ### 3. Kearns–Saul ratio and Schlemm's strict unimodality lemma -/

section RatioAndUnimodality

/-- The sub-Gaussian cumulant ratio `bernoulliCenteredCgf p s / s ^ 2`. -/
noncomputable def kearnsSaulRatio (p s : ℝ) : ℝ :=
  bernoulliCenteredCgf p s / s ^ 2

/-- Function-level definitional unfolding of `ProbabilityTheory.kearnsSaulRatio`. -/
theorem kearnsSaulRatio_def :
    kearnsSaulRatio = fun p s ↦ bernoulliCenteredCgf p s / s ^ 2 := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kearnsSaulRatio`. -/
theorem kearnsSaulRatio_apply (p s : ℝ) :
    kearnsSaulRatio p s = bernoulliCenteredCgf p s / s ^ 2 := by rfl

/-- At `s = 0`, `kearnsSaulRatio p 0` evaluates to `0` by totalization of division. -/
@[simp, grind =]
theorem kearnsSaulRatio_zero (p : ℝ) : kearnsSaulRatio p 0 = 0 := by
  simp [kearnsSaulRatio_apply]

/-- Right-hand limit at zero: for `p ∈ (0, 1)`, `kearnsSaulRatio p s → p * (1 - p) / 2` as
`s → 0⁺`. -/
theorem tendsto_kearnsSaulRatio_nhdsGT_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (kearnsSaulRatio p) (𝓝[>] 0) (𝓝 (p * (1 - p) / 2)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  rw [kearnsSaulRatio_def]
  have hff' : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt (bernoulliCenteredCgf p)
      (bernoulliCgfDeriv p s) s :=
    Eventually.of_forall fun s ↦ hasDerivAt_bernoulliCenteredCgf hpIcc s
  have hgg' : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s :=
    Eventually.of_forall fun s ↦ by simpa using hasDerivAt_pow 2 s
  have hg' : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * s : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using mul_ne_zero two_ne_zero hs.ne'
  have hfa : Tendsto (bernoulliCenteredCgf p) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_bernoulliCenteredCgf hpIcc).tendsto 0).mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hslope : Tendsto (fun s : ℝ ↦ (Real.exp s - 1) / s) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [Real.exp_zero, zero_add] at h0
    refine (h0.mono_left (nhdsWithin_mono 0 fun x hx ↦ (Set.mem_Ioi.mp hx).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [smul_eq_mul, inv_mul_eq_div]
  have hfac : Tendsto (fun s : ℝ ↦ p * (1 - p) / (2 * bernoulliTiltDen p s)) (𝓝[>] 0)
      (𝓝 (p * (1 - p) / 2)) := by
    have hden0 : bernoulliTiltDen p 0 = 1 := by simp [bernoulliTiltDen_apply]
    have hc : ContinuousAt (fun s : ℝ ↦ p * (1 - p) / (2 * bernoulliTiltDen p s)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num [hden0])
      have heq : (fun s ↦ 2 * bernoulliTiltDen p s) = fun s ↦ 2 * (1 - p + p * Real.exp s) := by
        ext s; rw [bernoulliTiltDen_apply]
      rw [heq]; fun_prop
    simpa [hden0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun s : ℝ ↦ bernoulliCgfDeriv p s / (2 * s)) (𝓝[>] 0)
      (𝓝 (p * (1 - p) / 2)) := by
    have hmul := hfac.mul hslope
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [bernoulliCgfDeriv_eq hpIcc s]
    have hden : bernoulliTiltDen p s ≠ 0 := (bernoulliTiltDen_pos hpIcc s).ne'
    field_simp [hs.ne', hden]
  exact HasDerivAt.lhopital_zero_nhdsGT hff' hgg' hg' hfa hga hdiv

private noncomputable def ksDiff (p s : ℝ) : ℝ :=
  s * bernoulliCgfDeriv p s - 2 * bernoulliCenteredCgf p s

private noncomputable def ksDiffDeriv (p s : ℝ) : ℝ :=
  s * bernoulliCgfDeriv2 p s - bernoulliCgfDeriv p s

private noncomputable def ksDiffDeriv2 (p s : ℝ) : ℝ := s * bernoulliCgfDeriv3 p s

private lemma ksDiff_zero (p : ℝ) : ksDiff p 0 = 0 := by simp [ksDiff]

private lemma ksDiffDeriv_zero (p : ℝ) : ksDiffDeriv p 0 = 0 := by
  simp [ksDiffDeriv, bernoulliCgfDeriv, bernoulliTiltMass, bernoulliTiltDen]

private lemma hasDerivAt_ksDiff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (ksDiff p) (ksDiffDeriv p s) s := by
  have h1 := (hasDerivAt_id s).mul (hasDerivAt_bernoulliCgfDeriv hp s)
  have h2 := (hasDerivAt_bernoulliCenteredCgf hp s).const_mul 2
  refine ((h1.sub h2).congr_deriv (by
    rw [ksDiffDeriv]; simp only [id_eq, one_mul]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_ksDiffDeriv {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (ksDiffDeriv p) (ksDiffDeriv2 p s) s := by
  have h1 := (hasDerivAt_id s).mul (hasDerivAt_bernoulliCgfDeriv2 hp s)
  have h2 := hasDerivAt_bernoulliCgfDeriv hp s
  refine ((h1.sub h2).congr_deriv (by
    rw [ksDiffDeriv2]; simp only [id_eq, one_mul]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_kearnsSaulRatio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ≠ 0) :
    HasDerivAt (kearnsSaulRatio p) (ksDiff p s / s ^ 3) s := by
  have hnum := hasDerivAt_bernoulliCenteredCgf hp s
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  refine ((hnum.div hden (pow_ne_zero 2 hs)).congr_deriv (by
    rw [ksDiff]; field_simp [hs])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma continuous_ksDiff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : Continuous (ksDiff p) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_ksDiff hp s).continuousAt

private lemma continuous_ksDiffDeriv {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (ksDiffDeriv p) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_ksDiffDeriv hp s).continuousAt

private lemma continuousOn_kearnsSaulRatio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ}
    (hS : ∀ s ∈ S, s ≠ 0) : ContinuousOn (kearnsSaulRatio p) S := by
  rw [kearnsSaulRatio_def]
  exact (continuous_bernoulliCenteredCgf hp).continuousOn.div
    ((continuous_pow 2).continuousOn) fun s hs ↦ pow_ne_zero 2 (hS s hs)

private lemma one_sub_two_bernoulliTiltMass {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    1 - 2 * bernoulliTiltMass p s =
      p * (Real.exp (bernoulliLogOdds p) - Real.exp s) / bernoulliTiltDen p s := by
  have hden : 1 - p + p * Real.exp s ≠ 0 :=
    (bernoulliTiltDen_pos (Set.Ioo_subset_Icc_self hp) s).ne'
  rw [bernoulliTiltMass, exp_bernoulliLogOdds hp, bernoulliTiltDen]
  field_simp [hden, hp.1.ne']; ring

private lemma bernoulliCgfDeriv3_pos_of_lt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s < bernoulliLogOdds p) : 0 < bernoulliCgfDeriv3 p s := by
  have hq := bernoulliTiltMass_mem_Ioo hp s
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  rw [bernoulliCgfDeriv3, one_sub_two_bernoulliTiltMass hp s]
  have h3 : 0 < p * (Real.exp (bernoulliLogOdds p) - Real.exp s) / bernoulliTiltDen p s :=
    div_pos (mul_pos hp.1 (sub_pos.mpr (Real.exp_lt_exp.mpr hs))) (bernoulliTiltDen_pos hpIcc s)
  exact mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) h3

private lemma bernoulliCgfDeriv3_neg_of_gt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : bernoulliLogOdds p < s) : bernoulliCgfDeriv3 p s < 0 := by
  have hq := bernoulliTiltMass_mem_Ioo hp s
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  rw [bernoulliCgfDeriv3, one_sub_two_bernoulliTiltMass hp s]
  have h3 : p * (Real.exp (bernoulliLogOdds p) - Real.exp s) / bernoulliTiltDen p s < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp.1 (sub_neg.mpr (Real.exp_lt_exp.mpr hs)))
      (bernoulliTiltDen_pos hpIcc s)
  exact mul_neg_of_pos_of_neg (mul_pos hq.1 (sub_pos.mpr hq.2)) h3

private lemma bernoulliCgfDeriv_two_mul_bernoulliLogOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliCgfDeriv p (2 * bernoulliLogOdds p) = 1 - 2 * p := by
  have hexp : Real.exp (2 * bernoulliLogOdds p) = ((1 - p) / p) ^ 2 := by
    rw [show (2 : ℝ) * bernoulliLogOdds p = ((2 : ℕ) : ℝ) * bernoulliLogOdds p by norm_num,
      exp_natCast_mul, exp_bernoulliLogOdds hp]
  rw [bernoulliCgfDeriv, bernoulliTiltMass, bernoulliTiltDen, hexp]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']; ring

private lemma ksDiff_two_mul_bernoulliLogOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ksDiff p (2 * bernoulliLogOdds p) = 0 := by
  rw [ksDiff, bernoulliCgfDeriv_two_mul_bernoulliLogOdds hp,
    bernoulliCenteredCgf_two_mul_bernoulliLogOdds hp]; ring

private lemma strictAntiOn_ksDiffDeriv_Ici_logOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hβ0 : 0 ≤ bernoulliLogOdds p) :
    StrictAntiOn (ksDiffDeriv p) (Set.Ici (bernoulliLogOdds p)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (bernoulliLogOdds p))
    (continuous_ksDiffDeriv hpIcc).continuousOn
    (fun s _ ↦ (hasDerivAt_ksDiffDeriv hpIcc s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hs
  rw [ksDiffDeriv2]
  exact mul_neg_of_pos_of_neg (hβ0.trans_lt hs) (bernoulliCgfDeriv3_neg_of_gt hp hs)

private lemma ksDiffDeriv_pos_on_Ioc_logOdds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ s ∈ Set.Ioc 0 (bernoulliLogOdds p), 0 < ksDiffDeriv p s := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hD'mono0 : StrictMonoOn (ksDiffDeriv p) (Set.Icc 0 (bernoulliLogOdds p)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (bernoulliLogOdds p))
      (continuous_ksDiffDeriv hpIcc).continuousOn
      (fun s _ ↦ (hasDerivAt_ksDiffDeriv hpIcc s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hs
    rw [ksDiffDeriv2]
    exact mul_pos hs.1 (bernoulliCgfDeriv3_pos_of_lt hp hs.2)
  intro s hs
  simpa [ksDiffDeriv_zero] using
    hD'mono0 (Set.left_mem_Icc.mpr hβ.le) (Set.Ioc_subset_Icc_self hs) hs.1

private lemma ksDiff_strictMonoOn_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ}
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < ksDiffDeriv p s) : StrictMonoOn (ksDiff p) (Set.Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (continuous_ksDiff hp).continuousOn
    (fun s _ ↦ (hasDerivAt_ksDiff hp s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hs
  exact hpos s hs

private lemma ksDiff_strictAntiOn_Ici {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {a : ℝ}
    (hneg : ∀ s ∈ Set.Ioi a, ksDiffDeriv p s < 0) : StrictAntiOn (ksDiff p) (Set.Ici a) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici a)
    (continuous_ksDiff hp).continuousOn
    (fun s _ ↦ (hasDerivAt_ksDiff hp s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hs
  exact hneg s hs

private lemma ksDiff_pos_on_Ioc_logOdds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ s ∈ Set.Ioc 0 (bernoulliLogOdds p), 0 < ksDiff p s := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hDmono0 := ksDiff_strictMonoOn_Icc hpIcc (a := 0) (b := bernoulliLogOdds p) fun s hs ↦
    ksDiffDeriv_pos_on_Ioc_logOdds hp0 hp1 s (Set.Ioo_subset_Ioc_self hs)
  intro s hs
  simpa [ksDiff_zero] using
    hDmono0 (Set.left_mem_Icc.mpr hβ.le) (Set.Ioc_subset_Icc_self hs) hs.1

private lemma ksDiffDeriv_two_mul_logOdds_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ksDiffDeriv p (2 * bernoulliLogOdds p) < 0 := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set β := bernoulliLogOdds p
  have hβ : 0 < β := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hD'anti := strictAntiOn_ksDiffDeriv_Ici_logOdds hp hβ.le
  by_contra! hnonneg
  have hDmonoβ := ksDiff_strictMonoOn_Icc (Set.Ioo_subset_Icc_self hp) (a := β) (b := 2 * β)
    fun s hs ↦ by
      have hgt : ksDiffDeriv p (2 * β) < ksDiffDeriv p s :=
        hD'anti (Set.mem_Ici.mpr hs.1.le) (Set.mem_Ici.mpr (by linarith)) hs.2
      linarith
  have hlt := hDmonoβ (Set.left_mem_Icc.mpr (by linarith))
    (Set.right_mem_Icc.mpr (by linarith)) (by linarith : β < 2 * β)
  have hDβ := ksDiff_pos_on_Ioc_logOdds hp0 hp1 β ⟨hβ, le_rfl⟩
  rw [ksDiff_two_mul_bernoulliLogOdds hp] at hlt
  linarith

private lemma ksDiff_pos_on_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ s ∈ Set.Ioo 0 (2 * bernoulliLogOdds p), 0 < ksDiff p s := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  set β := bernoulliLogOdds p
  have hβ : 0 < β := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hD'anti := strictAntiOn_ksDiffDeriv_Ici_logOdds hp hβ.le
  obtain ⟨s₁, hs₁, hs₁_eq⟩ : ∃ s₁ ∈ Set.Icc β (2 * β), ksDiffDeriv p s₁ = 0 :=
    intermediate_value_Icc' (by linarith : β ≤ 2 * β)
      (continuous_ksDiffDeriv hpIcc).continuousOn
      ⟨(ksDiffDeriv_two_mul_logOdds_neg hp0 hp1).le,
        (ksDiffDeriv_pos_on_Ioc_logOdds hp0 hp1 β ⟨hβ, le_rfl⟩).le⟩
  have hDmono1 := ksDiff_strictMonoOn_Icc hpIcc (a := 0) (b := s₁) fun s hs ↦ by
    rcases le_or_gt s β with hsβ | hsβ
    · exact ksDiffDeriv_pos_on_Ioc_logOdds hp0 hp1 s ⟨hs.1, hsβ⟩
    · exact hs₁_eq ▸ hD'anti (Set.mem_Ici.mpr hsβ.le) (Set.mem_Ici.mpr hs₁.1) hs.2
  have hDanti1 := ksDiff_strictAntiOn_Ici hpIcc (a := s₁) fun s hs ↦
    hs₁_eq ▸ hD'anti (Set.mem_Ici.mpr hs₁.1) (Set.mem_Ici.mpr (hs₁.1.trans hs.le)) hs
  intro s hs
  rcases le_or_gt s s₁ with hss₁ | hss₁
  · simpa [ksDiff_zero] using
      hDmono1 (Set.left_mem_Icc.mpr (hβ.le.trans hs₁.1)) ⟨hs.1.le, hss₁⟩ hs.1
  · have hlt := hDanti1 (Set.mem_Ici.mpr hss₁.le) (Set.mem_Ici.mpr hs₁.2) hs.2
    rwa [ksDiff_two_mul_bernoulliLogOdds hp] at hlt

private lemma ksDiff_neg_on_Ioi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ s ∈ Set.Ioi (2 * bernoulliLogOdds p), ksDiff p s < 0 := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set β := bernoulliLogOdds p
  have hβ : 0 < β := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hDanti2 := ksDiff_strictAntiOn_Ici (Set.Ioo_subset_Icc_self hp) (a := 2 * β) fun s hs ↦
    ((strictAntiOn_ksDiffDeriv_Ici_logOdds hp hβ.le)
      (Set.mem_Ici.mpr (by linarith : β ≤ 2 * β))
      (Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hs])) hs).trans
      (ksDiffDeriv_two_mul_logOdds_neg hp0 hp1)
  intro s hs
  have hlt := hDanti2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le) hs
  rwa [ksDiff_two_mul_bernoulliLogOdds hp] at hlt

/-- **Schlemm's strict unimodality (increasing branch)**: for `0 < p < 1 / 2`, `kearnsSaulRatio p`
is strictly increasing on `(0, 2 * bernoulliLogOdds p]`. -/
theorem strictMonoOn_kearnsSaulRatio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (kearnsSaulRatio p) (Set.Ioc 0 (2 * bernoulliLogOdds p)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hDpos := ksDiff_pos_on_Ioo hp0 hp1
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (2 * bernoulliLogOdds p))
    (continuousOn_kearnsSaulRatio hpIcc fun s hs ↦ hs.1.ne')
    (fun s hs ↦ (hasDerivAt_kearnsSaulRatio hpIcc ?_).hasDerivWithinAt) fun s hs ↦ ?_
  · rw [interior_Ioc] at hs; exact hs.1.ne'
  · rw [interior_Ioc] at hs; exact div_pos (hDpos s hs) (pow_pos hs.1 3)

/-- **Schlemm's strict unimodality (decreasing branch)**: for `0 < p < 1 / 2`, `kearnsSaulRatio p`
is strictly decreasing on `[2 * bernoulliLogOdds p, ∞)`. -/
theorem strictAntiOn_kearnsSaulRatio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictAntiOn (kearnsSaulRatio p) (Set.Ici (2 * bernoulliLogOdds p)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hβ : 0 < bernoulliLogOdds p := bernoulliLogOdds_pos ⟨hp0, hp1⟩
  have hDneg := ksDiff_neg_on_Ioi hp0 hp1
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (2 * bernoulliLogOdds p))
    (continuousOn_kearnsSaulRatio hpIcc fun s hs ↦
      (by linarith [Set.mem_Ici.mp hs] : 0 < s).ne')
    (fun s hs ↦ (hasDerivAt_kearnsSaulRatio hpIcc ?_).hasDerivWithinAt) fun s hs ↦ ?_
  · rw [interior_Ici, Set.mem_Ioi] at hs; exact (by linarith : 0 < s).ne'
  · rw [interior_Ici, Set.mem_Ioi] at hs
    exact div_neg_of_neg_of_pos (hDneg s hs) (pow_pos (by linarith : 0 < s) 3)

/-- **Schlemm's strict unimodality (symmetric case `p = 1 / 2`)**: `kearnsSaulRatio (1 / 2)` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_kearnsSaulRatio_half :
    StrictAntiOn (kearnsSaulRatio (1 / 2)) (Set.Ioi 0) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hD'anti : StrictAntiOn (ksDiffDeriv (1 / 2)) (Set.Ici 0) := by
    have h0 : (0 : ℝ) ≤ bernoulliLogOdds (1 / 2) := bernoulliLogOdds_half.ge
    have hanti := strictAntiOn_ksDiffDeriv_Ici_logOdds hp h0
    rwa [bernoulliLogOdds_half] at hanti
  have hD'neg : ∀ s ∈ Set.Ioi (0 : ℝ), ksDiffDeriv (1 / 2) s < 0 := fun s hs ↦ by
    simpa [ksDiffDeriv_zero] using
      hD'anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le) hs
  have hDanti := ksDiff_strictAntiOn_Ici hpIcc (a := 0) hD'neg
  have hDneg : ∀ s ∈ Set.Ioi (0 : ℝ), ksDiff (1 / 2) s < 0 := fun s hs ↦ by
    simpa [ksDiff_zero] using
      hDanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le) hs
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (continuousOn_kearnsSaulRatio hpIcc fun s hs ↦ (Set.mem_Ioi.mp hs).ne')
    (fun s hs ↦ (hasDerivAt_kearnsSaulRatio hpIcc ?_).hasDerivWithinAt) fun s hs ↦ ?_
  · rw [interior_Ioi, Set.mem_Ioi] at hs; exact hs.ne'
  · rw [interior_Ioi, Set.mem_Ioi] at hs; exact div_neg_of_neg_of_pos (hDneg s hs) (pow_pos hs 3)

/-- Strict upper bound for `p = 1 / 2`: `kearnsSaulRatio (1 / 2) s < 1 / 8` for every `s > 0`. -/
theorem kearnsSaulRatio_half_lt {s : ℝ} (hs : 0 < s) : kearnsSaulRatio (1 / 2) s < 1 / 8 := by
  have hlim : Tendsto (kearnsSaulRatio (1 / 2)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
    have h0 := tendsto_kearnsSaulRatio_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num)
    rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 8 by norm_num] at h0
  have hmid : kearnsSaulRatio (1 / 2) s < kearnsSaulRatio (1 / 2) (s / 2) :=
    strictAntiOn_kearnsSaulRatio_half (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hs)
      (by linarith)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), kearnsSaulRatio (1 / 2) (s / 2) ≤ kearnsSaulRatio (1 / 2) t := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < s / 2)] with t ht
    exact (strictAntiOn_kearnsSaulRatio_half (Set.mem_Ioi.mpr ht.1)
      (Set.mem_Ioi.mpr (by positivity)) ht.2).le
  exact hmid.trans_le (ge_of_tendsto hlim hev)

/-- Peak value of `kearnsSaulRatio p` at `2 * bernoulliLogOdds p` for `0 < p < 1 / 2`. -/
theorem kearnsSaulRatio_peak {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    kearnsSaulRatio p (2 * bernoulliLogOdds p) = (1 - 2 * p) / (4 * bernoulliLogOdds p) := by
  have hβ : bernoulliLogOdds p ≠ 0 := (bernoulliLogOdds_pos ⟨hp0, hp1⟩).ne'
  rw [kearnsSaulRatio_apply, bernoulliCenteredCgf_two_mul_bernoulliLogOdds ⟨hp0, by linarith⟩]
  field_simp [hβ]; ring

end RatioAndUnimodality

/-! ### 4. Optimal Kearns–Saul constant -/

section Const

/-- Optimal Kearns–Saul sub-Gaussian constant for `Bernoulli(p)`:
`1 / 8` at `p = 1 / 2` and `(1 - 2 * p) / (4 * bernoulliLogOdds p)` for `p ≠ 1 / 2`. -/
noncomputable def kearnsSaulConst (p : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / 8 else (1 - 2 * p) / (4 * bernoulliLogOdds p)

/-- Definitional unfolding of `ProbabilityTheory.kearnsSaulConst`. -/
theorem kearnsSaulConst_def (p : ℝ) :
    kearnsSaulConst p = if p = 1 / 2 then 1 / 8 else (1 - 2 * p) / (4 * bernoulliLogOdds p) := by
  rfl

/-- At `p = 1 / 2`, `kearnsSaulConst (1 / 2) = 1 / 8`. -/
@[grind =]
theorem kearnsSaulConst_half : kearnsSaulConst (1 / 2) = 1 / 8 := by
  simp [kearnsSaulConst_def]

/-- Off-midpoint formula for `ProbabilityTheory.kearnsSaulConst`. -/
theorem kearnsSaulConst_of_ne {p : ℝ} (hp : p ≠ 1 / 2) :
    kearnsSaulConst p = (1 - 2 * p) / (4 * bernoulliLogOdds p) := by
  rw [kearnsSaulConst_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hp

/-- Complement symmetry `kearnsSaulConst (1 - p) = kearnsSaulConst p`. -/
theorem kearnsSaulConst_one_sub (p : ℝ) : kearnsSaulConst (1 - p) = kearnsSaulConst p := by
  by_cases hp : p = 1 / 2
  · subst hp; norm_num
  · have h1p : 1 - p ≠ 1 / 2 := fun h ↦ hp (by linarith)
    rw [kearnsSaulConst_of_ne h1p, kearnsSaulConst_of_ne hp, bernoulliLogOdds_one_sub]
    have hnum : 1 - 2 * (1 - p) = -(1 - 2 * p) := by ring
    rw [hnum, mul_neg, neg_div_neg_eq]

/-- Positivity of `kearnsSaulConst p` for `p ∈ (0, 1)`. -/
theorem kearnsSaulConst_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < kearnsSaulConst p := by
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · rw [kearnsSaulConst_of_ne hlt.ne]
    exact div_pos (by linarith) (mul_pos (by norm_num) (bernoulliLogOdds_pos ⟨hp.1, hlt⟩))
  · rw [kearnsSaulConst_half]; norm_num
  · rw [← kearnsSaulConst_one_sub, kearnsSaulConst_of_ne (by linarith)]
    exact div_pos (by linarith)
      (mul_pos (by norm_num) (bernoulliLogOdds_pos ⟨sub_pos.mpr hp.2, by linarith⟩))

private lemma kearnsSaulRatio_le_kearnsSaulConst {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {s : ℝ} (hs : 0 < s) : kearnsSaulRatio p s ≤ kearnsSaulConst p := by
  rcases hp1.eq_or_lt with rfl | hlt
  · rw [kearnsSaulConst_half]; exact (kearnsSaulRatio_half_lt hs).le
  · have hpeak : kearnsSaulRatio p (2 * bernoulliLogOdds p) = kearnsSaulConst p := by
      rw [kearnsSaulRatio_peak hp0 hlt, kearnsSaulConst_of_ne hlt.ne]
    rw [← hpeak]
    rcases le_total s (2 * bernoulliLogOdds p) with hle | hge
    · exact (strictMonoOn_kearnsSaulRatio hp0 hlt).monotoneOn ⟨hs, hle⟩
        ⟨by linarith [bernoulliLogOdds_pos ⟨hp0, hlt⟩], le_rfl⟩ hle
    · exact (strictAntiOn_kearnsSaulRatio hp0 hlt).antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge

end Const

/-! ### 5. Sign asymmetry for centered Bernoulli MGFs -/

section SignAsymmetry

private lemma strictMonoOn_sinh_div : StrictMonoOn (fun y : ℝ ↦ Real.sinh y / y) (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun y ↦ y * Real.cosh y - Real.sinh y
  have hderiv (y : ℝ) : HasDerivAt h (y * Real.sinh y) y := by
    have heq : h = (id * Real.cosh - Real.sinh) := by ext x; simp [h]
    rw [heq]
    have hd := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    exact hd.congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun y ↦ (hderiv y).continuousAt).continuousOn
      (fun y _ ↦ (hderiv y).hasDerivWithinAt) fun y hy ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hy
    exact mul_pos hy (Real.sinh_pos_iff.mpr hy)
  have hpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < h y := fun y hy ↦ by
    simpa [h] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hy).le) hy
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun y : ℝ ↦ h y / y ^ 2) (convex_Ioi 0)
    (Real.continuous_sinh.continuousOn.div continuousOn_id fun y hy ↦ (Set.mem_Ioi.mp hy).ne')
    (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [interior_Ioi, Set.mem_Ioi] at hy
    refine (((Real.hasDerivAt_sinh y).div (hasDerivAt_id y) hy.ne').congr_deriv ?_).hasDerivWithinAt
    dsimp [h]; ring
  · rw [interior_Ioi, Set.mem_Ioi] at hy
    exact div_pos (hpos y hy) (sq_pos_of_pos hy)

private lemma mgf_sub_bernoulliMeasure_sub_neg_eq {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t -
        mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) =
      2 * (p : ℝ) * (1 - (p : ℝ)) * t *
        (Real.sinh ((1 - (p : ℝ)) * t) / ((1 - (p : ℝ)) * t) -
          Real.sinh ((p : ℝ) * t) / ((p : ℝ) * t)) := by
  have hM (u : ℝ) : mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) u =
      (p : ℝ) * Real.exp ((1 - (p : ℝ)) * u) + (1 - (p : ℝ)) * Real.exp (-(p : ℝ) * u) := by
    rw [mgf, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    congr 1 <;> ring_nf
  have hsinh : mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t -
        mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) =
      2 * (p : ℝ) * Real.sinh ((1 - (p : ℝ)) * t) -
        2 * (1 - (p : ℝ)) * Real.sinh ((p : ℝ) * t) := by
    rw [hM t, hM (-t), Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp ((1 - (p : ℝ)) * -t) = Real.exp (-((1 - (p : ℝ)) * t)) := by congr 1; ring
    have h2 : Real.exp (-(p : ℝ) * -t) = Real.exp ((p : ℝ) * t) := by congr 1; ring
    have h3 : Real.exp (-(p : ℝ) * t) = Real.exp (-((p : ℝ) * t)) := by congr 1; ring
    rw [h1, h2, h3]; ring
  rw [hsinh]
  field_simp [hp0.ne', (sub_pos.mpr hp1).ne', ht.ne']

/-- **Sign asymmetry of the centered Bernoulli MGF**: for `0 < p ≤ 1 / 2` and `t ≥ 0`, the MGF
at `-t` is at most the MGF at `t`. -/
theorem bernoulli_neg_mgf_le_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) ≤
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  have hmono := strictMonoOn_sinh_div.monotoneOn (Set.mem_Ioi.mpr (mul_pos hp0 ht_pos))
    (Set.mem_Ioi.mpr (mul_pos h1p ht_pos)) (by nlinarith : (p : ℝ) * t ≤ (1 - (p : ℝ)) * t)
  have hdiff : 0 ≤ mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t -
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) := by
    rw [mgf_sub_bernoulliMeasure_sub_neg_eq hp0 (by linarith) ht_pos]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hmono)
  linarith

/-- **Strict sign asymmetry**: for `0 < p < 1 / 2` and `t > 0`, the MGF at `-t` is strictly less
than the MGF at `t`. -/
theorem bernoulli_neg_mgf_lt_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {t : ℝ} (ht : 0 < t) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) <
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t := by
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  have hmono := strictMonoOn_sinh_div (Set.mem_Ioi.mpr (mul_pos hp0 ht))
    (Set.mem_Ioi.mpr (mul_pos h1p ht)) (by nlinarith : (p : ℝ) * t < (1 - (p : ℝ)) * t)
  have hdiff : 0 < mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t -
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) := by
    rw [mgf_sub_bernoulliMeasure_sub_neg_eq hp0 (by linarith) ht]
    exact mul_pos (mul_pos (mul_pos (mul_pos two_pos hp0) h1p) ht) (sub_pos.mpr hmono)
  linarith

/-- Equality characterization for `bernoulli_neg_mgf_le_pos`: for `0 < p ≤ 1 / 2` and `t > 0`,
equality holds at `±t` if and only if `p = 1 / 2`. -/
theorem bernoulli_neg_mgf_eq_pos_iff {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t) =
        mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t ↔
      (p : ℝ) = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · by_contra hne
    exact (bernoulli_neg_mgf_lt_pos hp0 (lt_of_le_of_ne hp1 hne) ht).ne heq
  · rw [mgf_sub_bernoulliMeasure, mgf_sub_bernoulliMeasure]
    have h1 : (1 - (p : ℝ)) = (p : ℝ) := by linarith
    have hcgf := bernoulliCenteredCgf_one_sub p.property t
    rw [h1] at hcgf
    rw [hcgf]

private lemma bernoulliCenteredCgf_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) {t : ℝ}
    (ht : 0 ≤ t) : bernoulliCenteredCgf p (-t) ≤ bernoulliCenteredCgf p t := by
  let q : unitInterval := ⟨p, hp0.le, by linarith⟩
  have h := bernoulli_neg_mgf_le_pos (p := q) hp0 hp1 ht
  rw [mgf_sub_bernoulliMeasure, mgf_sub_bernoulliMeasure, Real.exp_le_exp] at h
  exact h

end SignAsymmetry

/-! ### 6. Classical Kearns–Saul inequality, optimality, and witnesses -/

section KearnsSaulInequality

/-- Log-MGF form of the classical Kearns–Saul inequality: for `p ∈ (0, 1)` and all `t : ℝ`,
`bernoulliCenteredCgf p t ≤ kearnsSaulConst p * t ^ 2`. -/
theorem bernoulliCenteredCgf_le_kearnsSaul {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    bernoulliCenteredCgf p t ≤ kearnsSaulConst p * t ^ 2 := by
  have hle_half {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (u : ℝ) :
      bernoulliCenteredCgf q u ≤ kearnsSaulConst q * u ^ 2 := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hpos : bernoulliCenteredCgf q (-u) ≤ kearnsSaulConst q * (-u) ^ 2 := by
        have hrat := kearnsSaulRatio_le_kearnsSaulConst hq0 hq1 (neg_pos.mpr hu)
        rwa [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos (neg_pos.mpr hu))] at hrat
      have hneg := bernoulliCenteredCgf_neg_le hq0 hq1 (neg_pos.mpr hu).le
      rw [neg_neg] at hneg
      linarith [show (-u) ^ 2 = u ^ 2 by ring]
    · simp
    · have hrat := kearnsSaulRatio_le_kearnsSaulConst hq0 hq1 hu
      rwa [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos hu)] at hrat
  rcases le_or_gt p (1 / 2) with hp_le | hp_gt
  · exact hle_half hp.1 hp_le t
  · have hq := hle_half (sub_pos.mpr hp.2) (by linarith) (-t)
    rw [bernoulliCenteredCgf_one_sub (Set.Ioo_subset_Icc_self hp) (-t), neg_neg,
      kearnsSaulConst_one_sub, neg_sq] at hq
    exact hq

/-- **Classical Kearns–Saul inequality**: for `p : unitInterval` with `0 < (p : ℝ) < 1` and every
`t : ℝ`, `mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t ≤
exp (kearnsSaulConst p * t ^ 2)`. -/
theorem mgf_sub_bernoulliMeasure_le_kearnsSaul {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (t : ℝ) :
    mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t ≤
      Real.exp (kearnsSaulConst p * t ^ 2) := by
  rw [mgf_sub_bernoulliMeasure, Real.exp_le_exp]
  exact bernoulliCenteredCgf_le_kearnsSaul ⟨hp0, hp1⟩ t

/-- Sub-Gaussian MGF witness for a centered Bernoulli distribution with parameter
`Real.toNNReal (2 * kearnsSaulConst p)`. -/
theorem hasSubgaussianMGF_sub_bernoulliMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    HasSubgaussianMGF (fun x ↦ x - (p : ℝ)) (Real.toNNReal (2 * kearnsSaulConst p))
      (bernoulliMeasure (1 : ℝ) 0 p) where
  integrable_exp_mul _ := integrable_bernoulliMeasure (1 : ℝ) 0 p _
  mgf_le t := by
    have hpos : 0 ≤ 2 * kearnsSaulConst p :=
      mul_nonneg two_pos.le (kearnsSaulConst_pos ⟨hp0, hp1⟩).le
    rw [Real.coe_toNNReal _ hpos]
    simpa [show (2 * kearnsSaulConst p) * t ^ 2 / 2 = kearnsSaulConst p * t ^ 2 by ring] using
      mgf_sub_bernoulliMeasure_le_kearnsSaul hp0 hp1 t

/-- **Optimality of the Kearns–Saul constant**: if `mgf (fun x ↦ x - (p : ℝ))
(bernoulliMeasure (1 : ℝ) 0 p) t ≤ exp (A * t ^ 2)` for all `t : ℝ`, then
`kearnsSaulConst p ≤ A`. -/
theorem kearnsSaulConst_le_of_forall_mgf_le {p : unitInterval} {A : ℝ}
    (hA : ∀ t : ℝ, mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t ≤
      Real.exp (A * t ^ 2)) :
    kearnsSaulConst p ≤ A := by
  have hlog (t : ℝ) : bernoulliCenteredCgf p t ≤ A * t ^ 2 := by
    have ht := hA t
    rwa [mgf_sub_bernoulliMeasure, Real.exp_le_exp] at ht
  rcases p.property.1.eq_or_lt with hp0 | hp0
  · have hk0 : kearnsSaulConst (p : ℝ) = 0 := by
      rw [← hp0, kearnsSaulConst_of_ne (by norm_num), bernoulliLogOdds_apply]; norm_num
    have h0 : bernoulliCenteredCgf 0 1 = 0 := by simp [bernoulliCenteredCgf_apply]
    rw [hk0]
    have h1 := hlog 1
    rwa [← hp0, h0, one_pow, mul_one] at h1
  rcases p.property.2.eq_or_lt with hp1 | hp1
  · have hk1 : kearnsSaulConst (p : ℝ) = 0 := by
      rw [hp1, kearnsSaulConst_of_ne (by norm_num), bernoulliLogOdds_apply]; norm_num
    have h0 : bernoulliCenteredCgf 1 1 = 0 := by simp [bernoulliCenteredCgf_apply]
    rw [hk1]
    have h1 := hlog 1
    rwa [hp1, h0, one_pow, mul_one] at h1
  rcases lt_trichotomy (p : ℝ) (1 / 2) with hlt | heq | hgt
  · set t₀ := 2 * bernoulliLogOdds p
    have ht₀ : 0 < t₀ := mul_pos two_pos (bernoulliLogOdds_pos ⟨hp0, hlt⟩)
    have hrat : kearnsSaulRatio p t₀ ≤ A := by
      rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos ht₀)]; exact hlog t₀
    rwa [kearnsSaulRatio_peak hp0 hlt, ← kearnsSaulConst_of_ne hlt.ne] at hrat
  · rw [heq, kearnsSaulConst_half]
    have hlim : Tendsto (kearnsSaulRatio (1 / 2)) (𝓝[>] 0) (𝓝 (1 / 8)) := by
      have h0 := tendsto_kearnsSaulRatio_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num)
      rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 8 by norm_num] at h0
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos ht)]
    simpa [heq] using hlog t
  · set q : ℝ := 1 - p
    have hq0 : 0 < q := sub_pos.mpr hp1
    have hqlt : q < 1 / 2 := by dsimp [q]; linarith
    set t₀ := 2 * bernoulliLogOdds q
    have ht₀ : 0 < t₀ := mul_pos two_pos (bernoulliLogOdds_pos ⟨hq0, hqlt⟩)
    have hcgf : bernoulliCenteredCgf q t₀ ≤ A * t₀ ^ 2 := by
      have hsub := bernoulliCenteredCgf_one_sub p.property t₀
      have h1 := hlog (-t₀)
      rw [← hsub] at h1
      simpa [q] using h1
    have hrat : kearnsSaulRatio q t₀ ≤ A := by
      rw [kearnsSaulRatio_apply, div_le_iff₀ (sq_pos_of_pos ht₀)]; exact hcgf
    rwa [kearnsSaulRatio_peak hq0 hqlt, ← kearnsSaulConst_of_ne hqlt.ne,
      kearnsSaulConst_one_sub] at hrat

/-- Optimality stated for `ProbabilityTheory.HasSubgaussianMGF`: if `x ↦ x - (p : ℝ)` is
`c`-sub-Gaussian under `bernoulliMeasure (1 : ℝ) 0 p`, then `2 * kearnsSaulConst p ≤ c`. -/
theorem kearnsSaulConst_le_of_hasSubgaussianMGF {p : unitInterval} {c : ℝ≥0}
    (hc : HasSubgaussianMGF (fun x ↦ x - (p : ℝ)) c (bernoulliMeasure (1 : ℝ) 0 p)) :
    2 * kearnsSaulConst p ≤ c := by
  have hle : kearnsSaulConst p ≤ (c : ℝ) / 2 := by
    refine kearnsSaulConst_le_of_forall_mgf_le fun t ↦ ?_
    simpa [mul_div_assoc', div_mul_eq_mul_div] using hc.mgf_le t
  linarith

/-- Non-vacuity and exact sharpness witness at `p = 1 / 4`: the Kearns–Saul constant equals
`1 / (8 * log 3) ∈ (0, 1 / 8)`, yields a `HasSubgaussianMGF` witness strictly beating Hoeffding's
proxy `1 / 4`, attains equality at `t = 2 * log 3`, and has strict sign asymmetry at `-(2 * log 3)`.
-/
theorem kearnsSaul_witness_quarter :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let t₀ : ℝ := 2 * Real.log 3
    kearnsSaulConst p = 1 / (8 * Real.log 3) ∧
      0 < kearnsSaulConst p ∧
      kearnsSaulConst p < 1 / 8 ∧
      HasSubgaussianMGF (fun x ↦ x - (p : ℝ)) (Real.toNNReal (2 * kearnsSaulConst p))
        (bernoulliMeasure (1 : ℝ) 0 p) ∧
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t₀ =
        Real.exp (kearnsSaulConst p * t₀ ^ 2) ∧
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-t₀) <
        mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t₀ := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let t₀ : ℝ := 2 * Real.log 3
  have hlog : bernoulliLogOdds p = Real.log 3 := by
    rw [bernoulliLogOdds_apply]; norm_num [p]
  have hconst : kearnsSaulConst p = 1 / (8 * Real.log 3) := by
    rw [kearnsSaulConst_of_ne (by norm_num [p]), hlog]; norm_num [p]; ring
  have hlog_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hlt_oct : kearnsSaulConst p < 1 / 8 := by
    rw [hconst, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heq : mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t₀ =
      Real.exp (kearnsSaulConst p * t₀ ^ 2) := by
    have hcgf := bernoulliCenteredCgf_two_mul_bernoulliLogOdds (p := (1 / 4 : ℝ)) (by norm_num)
    rw [mgf_sub_bernoulliMeasure]
    congr 1
    calc bernoulliCenteredCgf (p : ℝ) t₀
        = bernoulliCenteredCgf (1 / 4) (2 * bernoulliLogOdds (1 / 4)) := by
          simp only [p, t₀, hlog]
      _ = (1 - 2 * (1 / 4 : ℝ)) * bernoulliLogOdds (1 / 4) := hcgf
      _ = kearnsSaulConst p * t₀ ^ 2 := by
          rw [hconst]
          have : bernoulliLogOdds (1 / 4 : ℝ) = Real.log 3 := hlog
          rw [this]; dsimp [t₀]; field_simp [hlog_gt1.ne']; ring
  refine ⟨hconst, kearnsSaulConst_pos (by norm_num [p]), hlt_oct,
    hasSubgaussianMGF_sub_bernoulliMeasure (by norm_num [p]) (by norm_num [p]), heq,
    bernoulli_neg_mgf_lt_pos (by norm_num [p]) (by norm_num [p]) (by positivity)⟩

/-- Non-vacuity and asymptotic sharpness witness at `p = 1 / 2`: `kearnsSaulConst (1 / 2) = 1 / 8`,
gives a `HasSubgaussianMGF` witness with parameter `1 / 4`, exhibits exact sign symmetry and strict
sub-Gaussian slack at `t = 1`, and rejects any quadratic exponent `A < 1 / 8`. -/
theorem kearnsSaul_witness_half :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    kearnsSaulConst p = 1 / 8 ∧
      HasSubgaussianMGF (fun x ↦ x - (p : ℝ)) (Real.toNNReal (2 * kearnsSaulConst p))
        (bernoulliMeasure (1 : ℝ) 0 p) ∧
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-1) =
        mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) 1 ∧
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) 1 <
        Real.exp (kearnsSaulConst p * (1 : ℝ) ^ 2) ∧
      ∀ A : ℝ, A < 1 / 8 →
        ¬ ∀ t : ℝ, mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) t ≤
          Real.exp (A * t ^ 2) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsymm : mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (-1) =
      mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) 1 :=
    (bernoulli_neg_mgf_eq_pos_iff (p := p) (by norm_num [p]) (by norm_num [p]) zero_lt_one).mpr
      (by norm_num [p])
  have hstrict : mgf (fun x ↦ x - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) 1 <
      Real.exp (kearnsSaulConst p * (1 : ℝ) ^ 2) := by
    rw [mgf_sub_bernoulliMeasure, Real.exp_lt_exp]
    have hlt := kearnsSaulRatio_half_lt (s := 1) zero_lt_one
    rw [kearnsSaulRatio_apply, one_pow, div_one, ← kearnsSaulConst_half] at hlt
    simpa [p] using hlt
  have hk : kearnsSaulConst (p : ℝ) = 1 / 8 := by
    change kearnsSaulConst (1 / 2 : ℝ) = 1 / 8; exact kearnsSaulConst_half
  refine ⟨hk, hasSubgaussianMGF_sub_bernoulliMeasure (by norm_num [p]) (by norm_num [p]),
    hsymm, hstrict, fun A hA hAll ↦ ?_⟩
  have hle := kearnsSaulConst_le_of_forall_mgf_le hAll
  rw [hk] at hle; linarith

end KearnsSaulInequality

end ProbabilityTheory
