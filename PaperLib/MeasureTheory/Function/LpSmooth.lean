module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.MeasureTheory.Function.Lp.Duality

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Fréchet Smoothness of `Lᵖ` Norms, Extremal Power Duality, and Constrained `Lᵖ` Approximation

For `1 < p < ∞` with Hölder conjugate exponent `q`, the signed power homeomorphism
`Real.lpDualPower p s = |s| ^ (p - 2) * s` is the pointwise derivative of `s ↦ |s| ^ p / p` and
its composition with `Real.lpDualPower q` is the identity on `ℝ`. Lifting `Real.lpDualPower p` as a
Nemytskii operator `MeasureTheory.Lp.dualPowerMap p q : Lp ℝ p μ → Lp ℝ q μ` yields continuous
Fréchet differentiability (`C¹` and strict Fréchet differentiability) of `f ↦ ‖f‖ ^ p / p` on
`Lp ℝ p μ` on an arbitrary measure space `(α, μ)` without `σ`-finiteness, strict Fréchet
differentiability of shifted `Lᵖ` distances `u ↦ ‖u - q₀‖` away from `q₀`, and the explicit
Euler–Lagrange characterization of constrained `Lᵖ` norm extrema via Lagrange multipliers.

This module develops four layers:

1. **Scalar extremal power homeomorphism and quantitative modulus bounds**
   (`Real.lpDualPower`, `Real.lpDualPowerHomeomorph`, `Real.hasStrictDerivAt_abs_rpow_div`,
   `Real.contDiff_one_abs_rpow_div`, `Real.abs_lpDualPower_sub_le_of_le_two`,
   `Real.abs_lpDualPower_sub_le_of_two_le`): algebraic, order, continuity, and mutual-inversion
   laws for `s ↦ |s| ^ (p - 2) * s`, global `C¹` and strict differentiability of `s ↦ |s| ^ p / p`
   for `1 < p`, `(p - 1)`-Hölder continuity for `1 < p ≤ 2`, and local Lipschitz control for
   `2 ≤ p`.
2. **Nemytskii extremal map and `C¹` Fréchet smoothness of `Lᵖ` norms**
   (`MeasureTheory.MemLp.lpDualPower`, `MeasureTheory.Lp.dualPowerMap`,
   `MeasureTheory.Lp.powerGradCLM`, `MeasureTheory.Lp.hasFDerivAt_norm_rpow_div`,
   `MeasureTheory.Lp.contDiff_one_norm_rpow_div`,
   `MeasureTheory.Lp.hasStrictFDerivAt_norm_rpow_div`,
   `MeasureTheory.Lp.hasStrictFDerivAt_norm_sub`): norm-preserving duality, `L^q` continuity of
   `dualPowerMap` via Hölder's inequality in the regimes `p ≤ 2` and `2 ≤ p`, the continuous
   gradient map `powerGradCLM`, global `C¹` Fréchet smoothness of `u ↦ ‖u‖ ^ p.toReal / p.toReal`,
   and strict Fréchet differentiability of `u ↦ ‖u - q₀‖` at `u ≠ q₀`.
3. **Weak pairing convergence, `σ`-finite-free integral uniqueness, and constrained `Lᵖ`
   Euler–Lagrange equations**
   (`MeasureTheory.Lp.tendsto_integral_mul_of_tendsto_toWeakSpace`,
   `MeasureTheory.Lp.tendsto_setIntegral_Icc_mul_of_tendsto_toWeakSpace`,
   `MeasureTheory.MemLp.ae_eq_of_forall_integral_mul_eq`,
   `MeasureTheory.Lp.exists_multiplier_of_isLocalExtrOn_norm_sub`,
   `MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub`): weak convergence of integral pairings
   against `L^q` kernels (and continuous kernels on `[a, b]`), almost-everywhere uniqueness of
   `L^q` kernels tested against `Lᵖ` via `dualPowerMap` without `[SigmaFinite μ]`, and the nonzero
   Lagrange multiplier representation of constrained `Lᵖ` local extrema and global minimizers.
4. **Endpoint sharpness and nontrivial constrained minimization witnesses**
   (`Real.not_differentiableAt_abs_rpow_div_one`, `Real.not_continuousAt_lpDualPower_one`,
   `Real.not_strictMono_lpDualPower_one`, `MeasureTheory.Lp.nontrivial_lp_two_Icc_zero_one`,
   `MeasureTheory.Lp.exists_constrained_min_witness_Icc_zero_one`): failure of differentiability,
   continuity, and strict monotonicity at the `p = 1` endpoint, together with an explicit active
   witness for constrained `L²([0, 1])` norm minimization.

## Main declarations

* `Real.lpDualPower`, `Real.lpDualPower_def`, `Real.lpDualPower_apply`, `Real.lpDualPower_zero`,
  `Real.lpDualPower_neg`, `Real.lpDualPower_two`, `Real.lpDualPower_mul`,
  `Real.lpDualPower_of_pos`, `Real.lpDualPower_of_nonneg`, `Real.lpDualPower_of_neg`,
  `Real.abs_lpDualPower`, `Real.mul_lpDualPower`, `Real.lpDualPower_mul_self`,
  `Real.lpDualPower_eq_zero_iff`, `Real.lpDualPower_pos_iff`, `Real.strictMono_lpDualPower`,
  `Real.continuous_lpDualPower`, `Real.measurable_lpDualPower`.
* `Real.lpDualPower_comp_symm`, `Real.lpDualPowerHomeomorph`, `Real.lpDualPowerHomeomorph_def`,
  `Real.lpDualPowerHomeomorph_apply`, `Real.lpDualPowerHomeomorph_symm_apply`,
  `Real.lpDualPowerHomeomorph_symm`.
* `Real.hasDerivAt_abs_rpow_div`, `Real.contDiff_one_abs_rpow_div`,
  `Real.hasStrictDerivAt_abs_rpow_div`, `Real.abs_lpDualPower_sub_le_of_le_two`,
  `Real.abs_lpDualPower_sub_le_of_two_le`.
* `MeasureTheory.MemLp.lpDualPower`, `MeasureTheory.Lp.dualPowerMap`,
  `MeasureTheory.Lp.dualPowerMap_def`, `MeasureTheory.Lp.coeFn_dualPowerMap`,
  `MeasureTheory.Lp.norm_dualPowerMap`, `MeasureTheory.Lp.integral_dualPowerMap_mul_self`,
  `MeasureTheory.Lp.dualPowerMap_dualPowerMap`,
  `MeasureTheory.Lp.norm_dualPowerMap_sub_le_of_le_two`,
  `MeasureTheory.Lp.norm_dualPowerMap_sub_le_of_two_le`,
  `MeasureTheory.Lp.continuous_dualPowerMap`.
* `MeasureTheory.Lp.powerGradCLM`, `MeasureTheory.Lp.powerGradCLM_def`,
  `MeasureTheory.Lp.powerGradCLM_apply`, `MeasureTheory.Lp.powerGradCLM_sub_apply`,
  `MeasureTheory.Lp.powerGradCLM_eq_toDual`, `MeasureTheory.Lp.norm_powerGradCLM`,
  `MeasureTheory.Lp.continuous_powerGradCLM`, `MeasureTheory.Lp.hasFDerivAt_norm_rpow_div`,
  `MeasureTheory.Lp.contDiff_one_norm_rpow_div`,
  `MeasureTheory.Lp.hasStrictFDerivAt_norm_rpow_div`,
  `MeasureTheory.Lp.hasStrictFDerivAt_norm`, `MeasureTheory.Lp.hasFDerivAt_norm`,
  `MeasureTheory.Lp.hasStrictFDerivAt_norm_sub`, `MeasureTheory.Lp.hasFDerivAt_norm_sub`.
* `MeasureTheory.Lp.tendsto_integral_mul_of_tendsto_toWeakSpace`,
  `MeasureTheory.Lp.tendsto_setIntegral_Icc_mul_of_tendsto_toWeakSpace`,
  `MeasureTheory.MemLp.ae_eq_of_forall_integral_mul_eq`,
  `MeasureTheory.Lp.exists_multiplier_of_isLocalExtrOn_norm_sub`,
  `MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub`.
* `Real.not_differentiableAt_abs_rpow_div_one`, `Real.not_continuousAt_lpDualPower_one`,
  `Real.not_strictMono_lpDualPower_one`, `MeasureTheory.Lp.nontrivial_lp_two_Icc_zero_one`,
  `MeasureTheory.Lp.exists_constrained_min_witness_Icc_zero_one`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Scalar extremal power homeomorphism and quantitative modulus bounds -/

namespace Real

/-- The signed extremal power map `s ↦ |s| ^ (p - 2) * s` associated with the `Lᵖ` norm:
for `1 < p`, it is the derivative of `s ↦ |s| ^ p / p` and maps `ℝ` homeomorphically onto `ℝ`
with inverse `lpDualPower q` for the Hölder conjugate exponent `q`. -/
def lpDualPower (p s : ℝ) : ℝ :=
  |s| ^ (p - 2) * s

/-- Function-level unfolding of `Real.lpDualPower`. -/
theorem lpDualPower_def (p : ℝ) : lpDualPower p = fun s ↦ |s| ^ (p - 2) * s := by
  rfl

@[simp, grind =]
theorem lpDualPower_apply (p s : ℝ) : lpDualPower p s = |s| ^ (p - 2) * s := by
  rfl

/-- `Real.lpDualPower p` vanishes at `0` for every real exponent `p`. -/
theorem lpDualPower_zero (p : ℝ) : lpDualPower p 0 = 0 := by
  simp

/-- `Real.lpDualPower p` is an odd function of `s` for every real exponent `p`. -/
theorem lpDualPower_neg (p s : ℝ) : lpDualPower p (-s) = -lpDualPower p s := by
  simp

/-- At `p = 2`, `Real.lpDualPower 2` is the identity map on `ℝ`. -/
theorem lpDualPower_two (s : ℝ) : lpDualPower 2 s = s := by
  simp

/-- `Real.lpDualPower p` is completely multiplicative in the state variable `s`. -/
theorem lpDualPower_mul (p a b : ℝ) :
    lpDualPower p (a * b) = lpDualPower p a * lpDualPower p b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  simp only [lpDualPower_apply, abs_mul, mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

/-- On `(0, ∞)`, `Real.lpDualPower p s` equals `s ^ (p - 1)`. -/
theorem lpDualPower_of_pos (p : ℝ) {s : ℝ} (hs : 0 < s) :
    lpDualPower p s = s ^ (p - 1) := by
  rw [lpDualPower_apply, abs_of_pos hs, ← rpow_add_one hs.ne']
  ring_nf

/-- On `[0, ∞)` for `1 < p`, `Real.lpDualPower p s` equals `s ^ (p - 1)`. -/
theorem lpDualPower_of_nonneg {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    lpDualPower p s = s ^ (p - 1) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [lpDualPower_zero, zero_rpow (sub_pos.2 hp).ne']
  · exact lpDualPower_of_pos p hs_pos

/-- On `(-∞, 0)`, `Real.lpDualPower p s` equals `-((-s) ^ (p - 1))`. -/
theorem lpDualPower_of_neg (p : ℝ) {s : ℝ} (hs : s < 0) :
    lpDualPower p s = -((-s) ^ (p - 1)) := by
  have hpos : 0 < -s := neg_pos.2 hs
  calc lpDualPower p s = -lpDualPower p (-s) := by rw [lpDualPower_neg, neg_neg]
    _ = -((-s) ^ (p - 1)) := by rw [lpDualPower_of_pos p hpos]

/-- For `1 < p`, the absolute value of `Real.lpDualPower p s` is `|s| ^ (p - 1)`. -/
theorem abs_lpDualPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |lpDualPower p s| = |s| ^ (p - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [lpDualPower_zero, abs_zero, zero_rpow (sub_pos.2 hp).ne']
  · have hpos : 0 < |s| := abs_pos.2 hs
    rw [lpDualPower_apply, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg s) _),
      ← rpow_add_one hpos.ne']
    ring_nf

/-- Pairing `s` with `Real.lpDualPower p s` yields `|s| ^ p` for `1 < p`. -/
theorem mul_lpDualPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    s * lpDualPower p s = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, abs_zero, zero_rpow (zero_lt_one.trans hp).ne']
  · have hpos : 0 < |s| := abs_pos.2 hs
    have hsq : s * s = |s| ^ (2 : ℝ) := by
      rw [rpow_two, sq_abs, sq]
    calc s * lpDualPower p s = |s| ^ (p - 2) * (s * s) := by rw [lpDualPower_apply]; ring
      _ = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by rw [hsq]
      _ = |s| ^ p := by rw [← rpow_add hpos]; ring_nf

/-- Pairing `Real.lpDualPower p s` with `s` yields `|s| ^ p` for `1 < p`. -/
theorem lpDualPower_mul_self {p : ℝ} (hp : 1 < p) (s : ℝ) :
    lpDualPower p s * s = |s| ^ p := by
  rw [mul_comm, mul_lpDualPower hp]

/-- `Real.lpDualPower p s` vanishes if and only if `s = 0`. -/
theorem lpDualPower_eq_zero_iff {p s : ℝ} :
    lpDualPower p s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun hs ↦ by rw [hs, lpDualPower_zero]⟩
  by_contra hs
  exact mul_ne_zero (rpow_pos_of_pos (abs_pos.2 hs) (p - 2)).ne' hs h

/-- `Real.lpDualPower p s` is positive if and only if `0 < s`. -/
theorem lpDualPower_pos_iff {p s : ℝ} :
    0 < lpDualPower p s ↔ 0 < s := by
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with rfl | hneg
    · exact (lpDualPower_zero p ▸ h).false
    · rw [lpDualPower_of_neg p hneg] at h
      linarith [rpow_pos_of_pos (neg_pos.2 hneg) (p - 1)]
  · rw [lpDualPower_of_pos p hs]
    exact rpow_pos_of_pos hs (p - 1)

/-- For `1 < p`, `Real.lpDualPower p` is strictly monotone on `ℝ`. -/
theorem strictMono_lpDualPower {p : ℝ} (hp : 1 < p) : StrictMono (lpDualPower p) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [lpDualPower_of_neg p ha, lpDualPower_of_neg p hb, neg_lt_neg_iff]
      exact rpow_lt_rpow (neg_pos.2 hb).le (neg_lt_neg hab) hp1
    · rw [lpDualPower_of_neg p ha, lpDualPower_zero]
      linarith [rpow_pos_of_pos (neg_pos.2 ha) (p - 1)]
    · have ha_neg : lpDualPower p a < 0 := by
        rw [lpDualPower_of_neg p ha]
        linarith [rpow_pos_of_pos (neg_pos.2 ha) (p - 1)]
      exact ha_neg.trans (lpDualPower_pos_iff.2 hb)
  · rw [lpDualPower_zero]
    exact lpDualPower_pos_iff.2 hab
  · have hb : 0 < b := ha.trans hab
    rw [lpDualPower_of_pos p ha, lpDualPower_of_pos p hb]
    exact rpow_lt_rpow ha.le hab hp1

/-- For `1 < p`, `Real.lpDualPower p` is continuous on `ℝ`. -/
theorem continuous_lpDualPower {p : ℝ} (hp : 1 < p) : Continuous (lpDualPower p) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, lpDualPower_zero, Metric.tendsto_nhds]
    intro ε hε
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.2 hp).le
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow (sub_pos.2 hp).ne'] using hc.tendsto 0
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with t ht
    rw [dist_zero_right, Real.norm_eq_abs, abs_lpDualPower hp]
    exact ht
  · exact (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.2 hs))).mul continuousAt_id

/-- For every real exponent `p`, `Real.lpDualPower p` is Borel measurable on `ℝ`. -/
theorem measurable_lpDualPower (p : ℝ) : Measurable (lpDualPower p) := by
  have heq : lpDualPower p = fun s ↦ (ENNReal.ofReal |s| ^ (p - 2)).toReal * s := by
    ext s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [lpDualPower_apply, ← ENNReal.toReal_ofReal (rpow_nonneg (abs_nonneg s) _),
        ← ENNReal.ofReal_rpow_of_pos (abs_pos.2 hs)]
  rw [heq]
  exact ((ENNReal.continuous_rpow_const.comp
    (ENNReal.continuous_ofReal.comp continuous_abs)).measurable.ennreal_toReal).mul measurable_id

private lemma sub_one_mul_sub_one_eq_one {p q : ℝ} (hpq : p.HolderConjugate q) :
    (p - 1) * (q - 1) = 1 := by
  linear_combination hpq.sub_one_mul_conj

/-- For real Hölder conjugate exponents `p` and `q`, `lpDualPower q` and `lpDualPower p` are
mutual inverses on `ℝ`. -/
theorem lpDualPower_comp_symm {p q : ℝ} (hpq : p.HolderConjugate q) (s : ℝ) :
    lpDualPower q (lpDualPower p s) = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpos : 0 < -s := neg_pos.2 hs
    have h1 : 0 < lpDualPower p (-s) := lpDualPower_pos_iff.2 hpos
    calc lpDualPower q (lpDualPower p s)
        = lpDualPower q (-lpDualPower p (-s)) := by rw [← lpDualPower_neg, neg_neg]
      _ = -lpDualPower q (lpDualPower p (-s)) := lpDualPower_neg q _
      _ = -(((-s) ^ (p - 1)) ^ (q - 1)) := by
          rw [lpDualPower_of_pos q h1, lpDualPower_of_pos p hpos]
      _ = -((-s) ^ ((p - 1) * (q - 1))) := by rw [← rpow_mul hpos.le]
      _ = s := by rw [sub_one_mul_sub_one_eq_one hpq, rpow_one, neg_neg]
  · rw [lpDualPower_zero, lpDualPower_zero]
  · have h1 : 0 < lpDualPower p s := lpDualPower_pos_iff.2 hs
    rw [lpDualPower_of_pos q h1, lpDualPower_of_pos p hs, ← rpow_mul hs.le,
      sub_one_mul_sub_one_eq_one hpq, rpow_one]

/-- The order-preserving homeomorphism `ℝ ≃ₜ ℝ` given by `Real.lpDualPower p` with inverse
`Real.lpDualPower q` for real Hölder conjugate exponents `p` and `q`. -/
def lpDualPowerHomeomorph {p q : ℝ} (hpq : p.HolderConjugate q) : ℝ ≃ₜ ℝ where
  toFun := lpDualPower p
  invFun := lpDualPower q
  left_inv := lpDualPower_comp_symm hpq
  right_inv := lpDualPower_comp_symm hpq.symm
  continuous_toFun := continuous_lpDualPower hpq.lt
  continuous_invFun := continuous_lpDualPower hpq.symm.lt

/-- Unfolded definition of `Real.lpDualPowerHomeomorph`. -/
theorem lpDualPowerHomeomorph_def {p q : ℝ} (hpq : p.HolderConjugate q) :
    (lpDualPowerHomeomorph hpq : ℝ → ℝ) = lpDualPower p := by
  rfl

@[simp, grind =]
theorem lpDualPowerHomeomorph_apply {p q : ℝ} (hpq : p.HolderConjugate q) (s : ℝ) :
    lpDualPowerHomeomorph hpq s = lpDualPower p s := by
  rfl

@[simp, grind =]
theorem lpDualPowerHomeomorph_symm_apply {p q : ℝ} (hpq : p.HolderConjugate q) (s : ℝ) :
    (lpDualPowerHomeomorph hpq).symm s = lpDualPower q s := by
  rfl

/-- Symmetry of `Real.lpDualPowerHomeomorph` under swapping Hölder conjugate exponents. -/
theorem lpDualPowerHomeomorph_symm {p q : ℝ} (hpq : p.HolderConjugate q) :
    (lpDualPowerHomeomorph hpq).symm = lpDualPowerHomeomorph hpq.symm := by
  rfl

/-- For `1 < p`, `t ↦ |t| ^ p / p` has derivative `lpDualPower p s` at every `s : ℝ`. -/
theorem hasDerivAt_abs_rpow_div {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p / p) (lpDualPower p s) s := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ (-t) ^ p / p) =ᶠ[𝓝 s] (fun t : ℝ ↦ |t| ^ p / p) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p / p) (lpDualPower p s) s := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) s := (hasDerivAt_id s).neg
      have hpow := hneg.rpow_const (p := p) (Or.inl (neg_pos.2 hs).ne')
      refine (hpow.div_const p).congr_deriv ?_
      rw [lpDualPower_of_neg p hs]
      field_simp [hp0.ne']
    exact hd.congr_of_eventuallyEq hev.symm
  · rw [lpDualPower_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, zero_rpow hp0.ne', zero_div, sub_zero, smul_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    have hc_tendsto : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1) / p) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ |h| ^ (p - 1) / p) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.2 hp).le).div_const p
      simpa [zero_rpow (sub_pos.2 hp).ne'] using hcont.tendsto 0
    filter_upwards [hc_tendsto.eventually (Iic_mem_nhds hc)] with h hh
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [zero_rpow hp0.ne']
    · have hpos : 0 < |h| := abs_pos.2 hh0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hpos.le p)
        hp0.le), show |h| ^ p / p = (|h| ^ (p - 1) / p) * |h| by
          rw [div_mul_eq_mul_div, ← rpow_add_one hpos.ne']; ring_nf]
      exact mul_le_mul_of_nonneg_right hh hpos.le
  · have hev : (fun t : ℝ ↦ t ^ p / p) =ᶠ[𝓝 s] (fun t : ℝ ↦ |t| ^ p / p) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p / p) (lpDualPower p s) s := by
      refine ((hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')).div_const p).congr_deriv ?_
      rw [lpDualPower_of_pos p hs, mul_div_cancel_left₀ _ hp0.ne']
    exact hd.congr_of_eventuallyEq hev.symm

/-- For `1 < p`, `t ↦ |t| ^ p / p` is `C¹` on `ℝ`. -/
theorem contDiff_one_abs_rpow_div {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p / p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_abs_rpow_div hp s).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ |t| ^ p / p) = lpDualPower p :=
    funext fun s ↦ (hasDerivAt_abs_rpow_div hp s).deriv
  rw [hderiv]
  exact continuous_lpDualPower hp

/-- For `1 < p`, `t ↦ |t| ^ p / p` is strictly differentiable at every `s : ℝ` with strict
derivative `lpDualPower p s`. -/
theorem hasStrictDerivAt_abs_rpow_div {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ |t| ^ p / p) (lpDualPower p s) s :=
  (contDiff_one_abs_rpow_div hp).contDiffAt.hasStrictDerivAt
    (hasDerivAt_abs_rpow_div hp s) one_ne_zero

/-- **Global `(p - 1)`-Hölder modulus bound for `lpDualPower` (`1 < p ≤ 2`).** For `1 < p ≤ 2`
and all `x, y : ℝ`, `|lpDualPower p x - lpDualPower p y| ≤ 2 * |x - y| ^ (p - 1)`. -/
theorem abs_lpDualPower_sub_le_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (x y : ℝ) :
    |lpDualPower p x - lpDualPower p y| ≤ 2 * |x - y| ^ (p - 1) := by
  have hr0 : 0 ≤ p - 1 := (sub_pos.2 hp1).le
  have hr1 : p - 1 ≤ 1 := by linarith
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  rcases le_or_gt 0 y with hy | hy
  · have hx : 0 ≤ x := hy.trans hxy
    rw [lpDualPower_of_nonneg hp1 hx, lpDualPower_of_nonneg hp1 hy]
    calc |x ^ (p - 1) - y ^ (p - 1)| ≤ |x - y| ^ (p - 1) := abs_rpow_sub_rpow_le hx hy hr0 hr1
      _ ≤ 2 * |x - y| ^ (p - 1) := by linarith [rpow_nonneg (abs_nonneg (x - y)) (p - 1)]
  · rcases le_or_gt x 0 with hx | hx
    · have hnx : 0 ≤ -x := neg_nonneg.2 hx
      have hny : 0 ≤ -y := (neg_pos.2 hy).le
      have hsub : lpDualPower p x - lpDualPower p y = lpDualPower p (-y) - lpDualPower p (-x) := by
        rw [lpDualPower_neg, lpDualPower_neg]; ring
      rw [hsub, lpDualPower_of_nonneg hp1 hny, lpDualPower_of_nonneg hp1 hnx]
      calc |(-y) ^ (p - 1) - (-x) ^ (p - 1)|
          ≤ |(-y) - (-x)| ^ (p - 1) := abs_rpow_sub_rpow_le hny hnx hr0 hr1
        _ = |x - y| ^ (p - 1) := by rw [show (-y) - (-x) = x - y by ring]
        _ ≤ 2 * |x - y| ^ (p - 1) := by linarith [rpow_nonneg (abs_nonneg (x - y)) (p - 1)]
    · have hny : 0 < -y := neg_pos.2 hy
      have hdiff : 0 < x - y := by linarith
      rw [lpDualPower_of_pos p hx, lpDualPower_of_neg p hy, sub_neg_eq_add,
        abs_of_pos (add_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hny _)), abs_of_pos hdiff]
      have h1 : x ^ (p - 1) ≤ (x - y) ^ (p - 1) := rpow_le_rpow hx.le (by linarith) hr0
      have h2 : (-y) ^ (p - 1) ≤ (x - y) ^ (p - 1) := rpow_le_rpow hny.le (by linarith) hr0
      linarith

private lemma abs_rpow_sub_rpow_le_mul_max_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) : |a ^ r - b ^ r| ≤ r * max a b ^ (r - 1) * |a - b| := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ ↦ t ^ r)
    (f' := fun t : ℝ ↦ r * t ^ (r - 1)) (s := Icc (min a b) (max a b))
    (C := r * max a b ^ (r - 1))
    (fun t _ ↦ (hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (le_min ha hb).trans ht.1
      rw [Real.norm_of_nonneg (mul_nonneg hr0 (rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow ht0 ht.2 hr1) hr0)
    (convex_Icc _ _) ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simp only [Real.norm_eq_abs] at h
  rw [abs_sub_comm b a, abs_sub_comm (b ^ r) (a ^ r)] at h
  linarith

/-- **Local Lipschitz modulus bound for `lpDualPower` (`2 ≤ p`).** For `2 ≤ p` and all `x, y : ℝ`,
`|lpDualPower p x - lpDualPower p y| ≤ (p - 1) * (|x| + |y|) ^ (p - 2) * |x - y|`. -/
theorem abs_lpDualPower_sub_le_of_two_le {p : ℝ} (hp2 : 2 ≤ p) (x y : ℝ) :
    |lpDualPower p x - lpDualPower p y| ≤ (p - 1) * (|x| + |y|) ^ (p - 2) * |x - y| := by
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two hp2
  have hr1 : 1 ≤ p - 1 := by linarith
  have hp2_nonneg : 0 ≤ p - 2 := sub_nonneg.2 hp2
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, add_comm |x| |y|, abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  rcases le_or_gt 0 y with hy | hy
  · have hx : 0 ≤ x := hy.trans hxy
    rw [lpDualPower_of_nonneg hp1 hx, lpDualPower_of_nonneg hp1 hy]
    have hmax : max x y ≤ |x| + |y| := by
      rw [abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left hxy]
      linarith
    have hmax0 : 0 ≤ max x y := hy.trans (le_max_right x y)
    calc |x ^ (p - 1) - y ^ (p - 1)|
        ≤ (p - 1) * max x y ^ ((p - 1) - 1) * |x - y| := abs_rpow_sub_rpow_le_mul_max_rpow hx hy hr1
      _ = (p - 1) * max x y ^ (p - 2) * |x - y| := by ring_nf
      _ ≤ (p - 1) * (|x| + |y|) ^ (p - 2) * |x - y| := by gcongr
  · rcases le_or_gt x 0 with hx | hx
    · have hnx : 0 ≤ -x := neg_nonneg.2 hx
      have hny : 0 ≤ -y := (neg_pos.2 hy).le
      have hsub : lpDualPower p x - lpDualPower p y = lpDualPower p (-y) - lpDualPower p (-x) := by
        rw [lpDualPower_neg, lpDualPower_neg]; ring
      have hmax : max (-y) (-x) ≤ |x| + |y| := by
        rw [abs_of_nonpos hx, abs_of_neg hy, max_eq_left (neg_le_neg hxy)]
        linarith
      have hmax0 : 0 ≤ max (-y) (-x) := hnx.trans (le_max_right (-y) (-x))
      rw [hsub, lpDualPower_of_nonneg hp1 hny, lpDualPower_of_nonneg hp1 hnx]
      calc |(-y) ^ (p - 1) - (-x) ^ (p - 1)|
          ≤ (p - 1) * max (-y) (-x) ^ ((p - 1) - 1) * |(-y) - (-x)| :=
            abs_rpow_sub_rpow_le_mul_max_rpow hny hnx hr1
        _ = (p - 1) * max (-y) (-x) ^ (p - 2) * |x - y| := by
            rw [show (-y) - (-x) = x - y by ring]; ring_nf
        _ ≤ (p - 1) * (|x| + |y|) ^ (p - 2) * |x - y| := by gcongr
    · have hny : 0 < -y := neg_pos.2 hy
      have hsum : 0 < x + (-y) := add_pos hx hny
      rw [lpDualPower_of_pos p hx, lpDualPower_of_neg p hy, sub_neg_eq_add,
        abs_of_pos (add_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hny _)),
        abs_of_pos hx, abs_of_neg hy, show x - y = x + (-y) by ring, abs_of_pos hsum]
      have hx_pow : x ^ (p - 1) ≤ (x + (-y)) ^ (p - 2) * x := by
        calc x ^ (p - 1) = x ^ (p - 2) * x := by
              rw [← rpow_add_one hx.ne']; ring_nf
          _ ≤ (x + (-y)) ^ (p - 2) * x := by gcongr; linarith
      have hy_pow : (-y) ^ (p - 1) ≤ (x + (-y)) ^ (p - 2) * (-y) := by
        calc (-y) ^ (p - 1) = (-y) ^ (p - 2) * (-y) := by
              rw [← rpow_add_one hny.ne']; ring_nf
          _ ≤ (x + (-y)) ^ (p - 2) * (-y) := by gcongr; linarith
      calc x ^ (p - 1) + (-y) ^ (p - 1)
          ≤ (x + (-y)) ^ (p - 2) * x + (x + (-y)) ^ (p - 2) * (-y) := add_le_add hx_pow hy_pow
        _ = 1 * ((x + (-y)) ^ (p - 2) * (x + (-y))) := by ring
        _ ≤ (p - 1) * ((x + (-y)) ^ (p - 2) * (x + (-y))) :=
            mul_le_mul_of_nonneg_right hr1 (by positivity)
        _ = (p - 1) * (x + (-y)) ^ (p - 2) * (x + (-y)) := by ring

end Real

/-! ### 2. Nemytskii extremal map and `C¹` Fréchet smoothness of `Lᵖ` norms -/

namespace MeasureTheory

section MemLpDualPower

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Composing `f ∈ Lᵖ(μ)` (`p < ∞`, `[p.HolderConjugate q]`) pointwise with
`Real.lpDualPower p.toReal` produces a function in `L^q(μ)`. -/
theorem MemLp.lpDualPower {p q : ℝ≥0∞} [p.HolderConjugate q] {f : α → ℝ}
    (hf : MemLp f p μ) (hp_top : p ≠ ∞) :
    MemLp (fun x ↦ Real.lpDualPower p.toReal (f x)) q μ := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hr1 : 0 ≤ p.toReal - 1 := sub_nonneg.2 (by simpa using ENNReal.toReal_mono hp_top hp1)
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.lpDualPower p.toReal (f x)) μ :=
    ((Real.measurable_lpDualPower p.toReal).comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbound : ∀ x, ‖Real.lpDualPower p.toReal (f x)‖ ≤ ‖f x‖ ^ (p.toReal - 1) := fun x ↦ by
    simpa [Real.lpDualPower_apply] using
      TauCeti.norm_ofReal_rpow_sub_two_smul_le (𝕜 := ℝ) p.toReal (f x)
  have heLp : eLpNorm (fun x ↦ Real.lpDualPower p.toReal (f x)) q μ ≤
      eLpNorm f p μ ^ (p.toReal - 1) :=
    TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hp_top hmeas (ae_of_all _ hbound)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hq0).2 (heLp.trans_lt
    (ENNReal.rpow_ne_top_of_nonneg hr1 hf.eLpNorm_lt_top.ne).lt_top)

end MemLpDualPower

namespace Lp

section DualPowerMap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞} [p.HolderConjugate q]

variable (p q) in
/-- The Nemytskii extremal operator `Lp ℝ p μ → Lp ℝ q μ` lifting `Real.lpDualPower p.toReal`
for `p < ∞` (and returning `0` at `p = ∞`). No `σ`-finiteness assumption on `μ` is needed. -/
def dualPowerMap (f : Lp ℝ p μ) : Lp ℝ q μ :=
  if hp : p = ∞ then 0
  else ((Lp.memLp f).lpDualPower (q := q) hp).toLp (fun x ↦ Real.lpDualPower p.toReal (f x))

/-- Unfolded definition of `MeasureTheory.Lp.dualPowerMap`. -/
theorem dualPowerMap_def (f : Lp ℝ p μ) :
    dualPowerMap p q f =
      if hp : p = ∞ then 0
      else ((Lp.memLp f).lpDualPower (q := q) hp).toLp
        (fun x ↦ Real.lpDualPower p.toReal (f x)) := by
  rfl

/-- Almost-everywhere evaluation of `MeasureTheory.Lp.dualPowerMap` for `p ≠ ∞`. -/
theorem coeFn_dualPowerMap (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    dualPowerMap p q f =ᵐ[μ] fun x ↦ Real.lpDualPower p.toReal (f x) := by
  simp only [dualPowerMap_def, hp_top, ↓reduceDIte]
  exact ((Lp.memLp f).lpDualPower hp_top).coeFn_toLp

@[simp, grind =]
theorem dualPowerMap_zero : dualPowerMap p q (0 : Lp ℝ p μ) = 0 := by
  rw [dualPowerMap_def]
  split_ifs with hp
  · rfl
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((Lp.memLp (0 : Lp ℝ p μ)).lpDualPower (q := q) hp).coeFn_toLp,
      Lp.coeFn_zero ℝ p μ] with x hx h0
    rw [hx, Pi.zero_apply] at *
    rw [h0, Real.lpDualPower_zero]

/-- Mutual inversion of `MeasureTheory.Lp.dualPowerMap` for `1 < p < ∞`: composing
`dualPowerMap p q` with `dualPowerMap q p` recovers `f`. -/
theorem dualPowerMap_dualPowerMap (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    dualPowerMap q p (dualPowerMap p q f) = f := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hr1
  refine Lp.ext ?_
  filter_upwards [coeFn_dualPowerMap (p := q) (q := p) hq_top (dualPowerMap p q f),
    coeFn_dualPowerMap (q := q) hp_top f] with x hx1 hx2
  rw [hx1, hx2, Real.lpDualPower_comp_symm hpq]

/-- Pairing `dualPowerMap p q f` with `f` integrates to `‖f‖ ^ p.toReal` for `p ≠ ∞`. -/
theorem integral_dualPowerMap_mul_self (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ∫ x, dualPowerMap p q f x * f x ∂μ = ‖f‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dualPowerMap (q := q) hp_top f] with x hx
  rw [hx, Real.norm_eq_abs]
  rcases eq_or_ne (f x) 0 with h0 | hne
  · rw [h0, Real.lpDualPower_zero, zero_mul, abs_zero, Real.zero_rpow hr_pos.ne']
  · have hpos : 0 < |f x| := abs_pos.2 hne
    have hsq : f x * f x = |f x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs, sq]
    calc Real.lpDualPower p.toReal (f x) * f x
        = |f x| ^ (p.toReal - 2) * (f x * f x) := by rw [Real.lpDualPower_apply]; ring
      _ = |f x| ^ (p.toReal - 2) * |f x| ^ (2 : ℝ) := by rw [hsq]
      _ = |f x| ^ p.toReal := by rw [← Real.rpow_add hpos]; ring_nf

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- For `1 < p < ∞`, `‖dualPowerMap p q f‖ = ‖f‖ ^ (p.toReal - 1)`. -/
theorem norm_dualPowerMap (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖dualPowerMap p q f‖ = ‖f‖ ^ (p.toReal - 1) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hr1
  have hrpow : ‖dualPowerMap p q f‖ ^ q.toReal = (‖f‖ ^ (p.toReal - 1)) ^ q.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (dualPowerMap p q f),
      ← Real.rpow_mul (norm_nonneg f), hpq.sub_one_mul_conj,
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualPowerMap (q := q) hp_top f] with x hx
    rw [hx, Real.norm_eq_abs, Real.abs_lpDualPower hr1, ← Real.rpow_mul (abs_nonneg _),
      hpq.sub_one_mul_conj, Real.norm_eq_abs]
  calc ‖dualPowerMap p q f‖
      = (‖dualPowerMap p q f‖ ^ q.toReal) ^ q.toReal⁻¹ :=
        (Real.rpow_rpow_inv (norm_nonneg _) hq_pos.ne').symm
    _ = ((‖f‖ ^ (p.toReal - 1)) ^ q.toReal) ^ q.toReal⁻¹ := by rw [hrpow]
    _ = ‖f‖ ^ (p.toReal - 1) :=
        Real.rpow_rpow_inv (Real.rpow_nonneg (norm_nonneg f) _) hq_pos.ne'

/-- **Quantitative `(p.toReal - 1)`-Hölder continuity of `dualPowerMap` (`1 < p ≤ 2`).** -/
theorem norm_dualPowerMap_sub_le_of_le_two (hp1 : 1 < p) (hp2 : p ≤ 2) (f g : Lp ℝ p μ) :
    ‖dualPowerMap p q f - dualPowerMap p q g‖ ≤ 2 * ‖f - g‖ ^ (p.toReal - 1) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hr1
  have hrpow : ‖dualPowerMap p q f - dualPowerMap p q g‖ ^ q.toReal ≤
      (2 * ‖f - g‖ ^ (p.toReal - 1)) ^ q.toReal := by
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj,
      ← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top,
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f - g), ← integral_const_mul]
    refine integral_mono_ae
      ((Lp.memLp (dualPowerMap p q f - dualPowerMap p q g)).integrable_norm_rpow hq0 hq_top)
      (((Lp.memLp (f - g)).integrable_norm_rpow hp0 hp_top).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (dualPowerMap p q f) (dualPowerMap p q g),
      coeFn_dualPowerMap (q := q) hp_top f, coeFn_dualPowerMap (q := q) hp_top g,
      Lp.coeFn_sub f g] with x hsub hf hg hfg
    rw [hsub, Pi.sub_apply, hf, hg, Real.norm_eq_abs, hfg, Pi.sub_apply, Real.norm_eq_abs]
    calc |Real.lpDualPower p.toReal (f x) - Real.lpDualPower p.toReal (g x)| ^ q.toReal
        ≤ (2 * |f x - g x| ^ (p.toReal - 1)) ^ q.toReal :=
          Real.rpow_le_rpow (abs_nonneg _)
            (Real.abs_lpDualPower_sub_le_of_le_two hr1 hr2 (f x) (g x)) hq_pos.le
      _ = (2 : ℝ) ^ q.toReal * |f x - g x| ^ p.toReal := by
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hq_pos).1 hrpow

/-- **Bounded-set Lipschitz continuity of `dualPowerMap` (`2 ≤ p < ∞`).** -/
theorem norm_dualPowerMap_sub_le_of_two_le (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (f g : Lp ℝ p μ) :
    ‖dualPowerMap p q f - dualPowerMap p q g‖ ≤
      (p.toReal - 1) * (‖f‖ + ‖g‖) ^ (p.toReal - 2) * ‖f - g‖ := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hr2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hr1
  rcases hr2.eq_or_lt with hr_eq2 | hr_gt2
  · have hp_eq2 : p = 2 := by
      rw [← ENNReal.ofReal_toReal hp_top, ← hr_eq2, ENNReal.ofReal_ofNat]
    have hle : ‖dualPowerMap p q f - dualPowerMap p q g‖ ≤ ‖f - g‖ := by
      have hq_eq2 : q = 2 := by
        subst hp_eq2
        exact ENNReal.HolderConjugate.unique 2 q 2
      have hdiff_eq : ‖dualPowerMap p q f - dualPowerMap p q g‖ = ‖f - g‖ := by
        subst hp_eq2 hq_eq2
        congr 1
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (dualPowerMap 2 2 f) (dualPowerMap 2 2 g),
          coeFn_dualPowerMap (p := 2) (q := 2) ENNReal.ofNat_ne_top f,
          coeFn_dualPowerMap (p := 2) (q := 2) ENNReal.ofNat_ne_top g, Lp.coeFn_sub f g]
          with x hsub hf hg hfg
        rw [hsub, Pi.sub_apply, hf, hg, ENNReal.toReal_ofNat, Real.lpDualPower_two,
          Real.lpDualPower_two, hfg, Pi.sub_apply]
      exact hdiff_eq.le
    rw [← hr_eq2]
    norm_num
    exact hle
  · set r := p.toReal
    set r' := q.toReal
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr2_pos : 0 < r - 2 := sub_pos.2 hr_gt2
    have hs_conj : ((r - 1) / (r - 2)).HolderConjugate (r - 1) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hr2_pos).2 (by linarith), ?_⟩
      field_simp [hr2_pos.ne', (sub_pos.2 hr1).ne']
      ring
    set A : Lp ℝ p μ := (Lp.memLp f).norm.toLp _ + (Lp.memLp g).norm.toLp _
    have hA_norm : ‖A‖ ≤ ‖f‖ + ‖g‖ := by
      calc ‖A‖ ≤ ‖(Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)‖ +
            ‖(Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)‖ := norm_add_le _ _
        _ = ‖f‖ + ‖g‖ := by
            rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def,
              Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
    have hA_coe : ∀ᵐ x ∂μ, |f x| + |g x| = ‖A x‖ := by
      filter_upwards [Lp.coeFn_add ((Lp.memLp f).norm.toLp _) ((Lp.memLp g).norm.toLp _),
        (Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hadd hf_n hg_n
      have hnn : 0 ≤ ‖f x‖ + ‖g x‖ := by positivity
      rw [hadd, Pi.add_apply, hf_n, hg_n, Real.norm_of_nonneg hnn, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have hint_enorm (u : Lp ℝ p μ) : ∫⁻ x, ‖u x‖ₑ ^ r ∂μ = ENNReal.ofReal (‖u‖ ^ r) := by
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr_pos,
        ← eLpNorm_eq_eLpNorm' hp0 hp_top (Lp.aestronglyMeasurable u), ← MeasureTheory.Lp.eNorm_def,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) hr_pos.le]
    set F₁ : α → ℝ≥0∞ := fun x ↦ ‖A x‖ₑ ^ ((r - 2) * r')
    set F₂ : α → ℝ≥0∞ := fun x ↦ ‖(f - g) x‖ₑ ^ r'
    have hF₁_meas : AEMeasurable F₁ μ := (Lp.aestronglyMeasurable A).eNorm.pow_const _
    have hF₂_meas : AEMeasurable F₂ μ := (Lp.aestronglyMeasurable (f - g)).eNorm.pow_const _
    have hexp1 : ((r - 2) * r') * ((r - 1) / (r - 2)) = r := by
      calc ((r - 2) * r') * ((r - 1) / (r - 2))
          = (r - 1) * r' := by field_simp [hr2_pos.ne']
        _ = r := hpq.sub_one_mul_conj
    have hF₁_int : ∫⁻ x, F₁ x ^ ((r - 1) / (r - 2)) ∂μ = ENNReal.ofReal (‖A‖ ^ r) := by
      rw [← hint_enorm A]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [F₁]
      rw [← ENNReal.rpow_mul, hexp1]
    have hF₂_int : ∫⁻ x, F₂ x ^ (r - 1) ∂μ = ENNReal.ofReal (‖f - g‖ ^ r) := by
      rw [← hint_enorm (f - g)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [F₂]
      rw [← ENNReal.rpow_mul, mul_comm, hpq.sub_one_mul_conj]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hs_conj hF₁_meas hF₂_meas
    rw [hF₁_int, hF₂_int] at hholder
    have h_diff_lintegral :
        ∫⁻ x, ‖(dualPowerMap p q f - dualPowerMap p q g) x‖ₑ ^ r' ∂μ ≤
          ENNReal.ofReal ((r - 1) ^ r') * ∫⁻ x, (F₁ * F₂) x ∂μ := by
      rw [← lintegral_const_mul'' _ (hF₁_meas.mul hF₂_meas)]
      refine lintegral_mono_ae ?_
      filter_upwards [Lp.coeFn_sub (dualPowerMap p q f) (dualPowerMap p q g),
        coeFn_dualPowerMap (q := q) hp_top f, coeFn_dualPowerMap (q := q) hp_top g,
        Lp.coeFn_sub f g, hA_coe] with x hsub hf hg hfg hAx
      have hpt := Real.abs_lpDualPower_sub_le_of_two_le hr2 (f x) (g x)
      rw [hAx] at hpt
      have hpt_rpow := Real.rpow_le_rpow (abs_nonneg _) hpt hq_pos.le
      rw [hsub, Pi.sub_apply, hf, hg, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      refine (ENNReal.ofReal_le_ofReal hpt_rpow).trans_eq ?_
      dsimp only [Pi.mul_apply, F₁, F₂]
      rw [hfg, Pi.sub_apply, ← ofReal_norm (A x), ← ofReal_norm (f x - g x), Real.norm_eq_abs,
        Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (mul_nonneg hr2_pos.le hq_pos.le),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_assoc]
    have h_lhs : ∫⁻ x, ‖(dualPowerMap p q f - dualPowerMap p q g) x‖ₑ ^ r' ∂μ =
        ENNReal.ofReal (‖dualPowerMap p q f - dualPowerMap p q g‖ ^ r') := by
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq_pos,
        ← eLpNorm_eq_eLpNorm' hq0 hq_top (Lp.aestronglyMeasurable _), ← MeasureTheory.Lp.eNorm_def,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    have h_rhs : ENNReal.ofReal ((r - 1) ^ r') *
        (ENNReal.ofReal (‖A‖ ^ r) ^ (1 / ((r - 1) / (r - 2))) *
          ENNReal.ofReal (‖f - g‖ ^ r) ^ (1 / (r - 1))) =
        ENNReal.ofReal (((r - 1) * ‖A‖ ^ (r - 2) * ‖f - g‖) ^ r') := by
      have hexpA : r * (1 / ((r - 1) / (r - 2))) = (r - 2) * r' := by
        rw [one_div_div]
        calc r * ((r - 2) / (r - 1)) = (r - 2) * (r / (r - 1)) := by ring
          _ = (r - 2) * r' := by rw [← hpq.conjugate_eq]
      have hexpB : r * (1 / (r - 1)) = r' := by
        rw [mul_one_div, ← hpq.conjugate_eq]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg A) r) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r) (by positivity),
        ← Real.rpow_mul (norm_nonneg A), hexpA, ← Real.rpow_mul (norm_nonneg _), hexpB,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg A) _),
        ← Real.rpow_mul (norm_nonneg A), mul_assoc]
    have h_comb := h_lhs ▸ (h_diff_lintegral.trans
      ((mul_le_mul_right hholder _).trans_eq h_rhs))
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_comb
    have h_root := (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hq_pos).1 h_real
    refine h_root.trans ?_
    gcongr

/-- **Norm continuity of `MeasureTheory.Lp.dualPowerMap` (`1 < p < ∞`).** -/
theorem continuous_dualPowerMap (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (dualPowerMap p q : Lp ℝ p μ → Lp ℝ q μ) := by
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  rcases le_or_gt p 2 with hp2 | hp2
  · refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun g ↦ norm_dualPowerMap_sub_le_of_le_two hp hp2 g f) ?_
    have hc : Continuous (fun g : Lp ℝ p μ ↦ 2 * ‖g - f‖ ^ (p.toReal - 1)) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr (sub_pos.2 hr1).le)
    simpa [Real.zero_rpow (sub_pos.2 hr1).ne'] using hc.tendsto f
  · have hr2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun g ↦ norm_dualPowerMap_sub_le_of_two_le hp2.le hp_top g f) ?_
    have hc : Continuous (fun g : Lp ℝ p μ ↦
        (p.toReal - 1) * (‖g‖ + ‖f‖) ^ (p.toReal - 2) * ‖g - f‖) :=
      (continuous_const.mul ((continuous_norm.add continuous_const).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.2 hr2))).mul (continuous_id.sub continuous_const).norm
    simpa using hc.tendsto f

variable (p q) in
/-- The norm-power Fréchet gradient functional `h ↦ ∫ x, lpDualPower p.toReal (f x) * h x ∂μ`
in `StrongDual ℝ (Lp ℝ p μ)`, constructed without `[SigmaFinite μ]` via `lpPairing`. -/
def powerGradCLM (f : Lp ℝ p μ) : StrongDual ℝ (Lp ℝ p μ) :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (dualPowerMap p q f)

/-- Unfolded definition of `MeasureTheory.Lp.powerGradCLM`. -/
theorem powerGradCLM_def (f : Lp ℝ p μ) :
    powerGradCLM p q f = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (dualPowerMap p q f) := by
  rfl

/-- Integral evaluation of `MeasureTheory.Lp.powerGradCLM` for `p ≠ ∞`. -/
@[simp, grind =]
theorem powerGradCLM_apply (hp_top : p ≠ ∞) (f h : Lp ℝ p μ) :
    powerGradCLM p q f h = ∫ x, Real.lpDualPower p.toReal (f x) * h x ∂μ := by
  rw [powerGradCLM_def, ContinuousLinearMap.lpPairing_mul_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dualPowerMap (q := q) hp_top f] with x hx
  rw [hx]

/-- Integral evaluation of `powerGradCLM p q (u - q₀)` on `h` in terms of `u x - q₀ x`. -/
theorem powerGradCLM_sub_apply (hp_top : p ≠ ∞) (u q₀ h : Lp ℝ p μ) :
    powerGradCLM p q (u - q₀) h = ∫ x, Real.lpDualPower p.toReal (u x - q₀ x) * h x ∂μ := by
  rw [powerGradCLM_apply hp_top]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u q₀] with x hx
  rw [hx, Pi.sub_apply]

/-- On a `σ`-finite measure space, `powerGradCLM p q f` coincides with
`Lp.toDual ℝ μ q p (dualPowerMap p q f)`. -/
theorem powerGradCLM_eq_toDual [SigmaFinite μ] (f : Lp ℝ p μ) :
    powerGradCLM p q f = Lp.toDual ℝ μ q p (dualPowerMap p q f) := by
  ext h
  rw [powerGradCLM_def, Lp.toDual_apply, ContinuousLinearMap.lpPairing_mul_eq_integral]

/-- Pairing `powerGradCLM p q f` with `f` gives `‖f‖ ^ p.toReal` when `p ≠ ∞`. -/
theorem powerGradCLM_apply_self (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    powerGradCLM p q f f = ‖f‖ ^ p.toReal := by
  rw [powerGradCLM_def, ContinuousLinearMap.lpPairing_mul_eq_integral,
    integral_dualPowerMap_mul_self hp_top]

/-- Operator norm bound `‖powerGradCLM p q f‖ ≤ ‖dualPowerMap p q f‖` on any measure space. -/
theorem norm_powerGradCLM_le (f : Lp ℝ p μ) :
    ‖powerGradCLM p q f‖ ≤ ‖dualPowerMap p q f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
  rw [powerGradCLM_def, ContinuousLinearMap.lpPairing_mul_eq_integral]
  have hle := TauCeti.enorm_integral_mul_le (μ := μ) (p := q) (q := p)
    (u := dualPowerMap p q f) (v := h)
  rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hle

/-- Exact operator norm `‖powerGradCLM p q f‖ = ‖f‖ ^ (p.toReal - 1)` for `1 < p < ∞` on any
measure space (no `σ`-finiteness required). -/
theorem norm_powerGradCLM (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖powerGradCLM p q f‖ = ‖f‖ ^ (p.toReal - 1) := by
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  refine le_antisymm ((norm_powerGradCLM_le f).trans_eq (norm_dualPowerMap hp hp_top f)) ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Real.zero_rpow (sub_pos.2 hr1).ne']
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hf
    have hself := (le_abs_self _).trans ((powerGradCLM p q f).le_opNorm f)
    rw [powerGradCLM_apply_self hp_top, show ‖f‖ ^ p.toReal = ‖f‖ ^ (p.toReal - 1) * ‖f‖ by
      rw [← Real.rpow_add_one hf_pos.ne']; ring_nf] at hself
    exact le_of_mul_le_mul_right hself hf_pos

/-- Continuity of `f ↦ powerGradCLM p q f` from `Lp ℝ p μ` into `StrongDual ℝ (Lp ℝ p μ)` for
`1 < p < ∞`. -/
theorem continuous_powerGradCLM (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (powerGradCLM p q : Lp ℝ p μ → StrongDual ℝ (Lp ℝ p μ)) :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p).continuous.comp
    (continuous_dualPowerMap hp hp_top)

private lemma norm_rpow_div_sub_ge (hp : 1 < p) (hp_top : p ≠ ∞) (f u : Lp ℝ p μ) :
    0 ≤ ‖u‖ ^ p.toReal / p.toReal - ‖f‖ ^ p.toReal / p.toReal - powerGradCLM p q f (u - f) := by
  set r := p.toReal
  set r' := q.toReal
  have hr1 : 1 < r := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : r.HolderConjugate r' := ENNReal.HolderConjugate.toReal hr1
  have hpair_u : powerGradCLM p q f u ≤ ‖f‖ ^ (r - 1) * ‖u‖ := by
    calc powerGradCLM p q f u ≤ ‖powerGradCLM p q f u‖ := le_abs_self _
      _ ≤ ‖powerGradCLM p q f‖ * ‖u‖ := (powerGradCLM p q f).le_opNorm u
      _ = ‖f‖ ^ (r - 1) * ‖u‖ := by rw [norm_powerGradCLM (q := q) hp hp_top f]
  have hyoung : ‖f‖ ^ (r - 1) * ‖u‖ ≤ ‖f‖ ^ r / r' + ‖u‖ ^ r / r := by
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg f) (r - 1))
      (norm_nonneg u) hpq.symm
    rwa [← Real.rpow_mul (norm_nonneg f), hpq.sub_one_mul_conj] at hy
  have hdiv_sum : ‖f‖ ^ r / r + ‖f‖ ^ r / r' = ‖f‖ ^ r := by
    calc ‖f‖ ^ r / r + ‖f‖ ^ r / r' = ‖f‖ ^ r * (r⁻¹ + r'⁻¹) := by ring
      _ = ‖f‖ ^ r := by rw [hpq.inv_add_inv_eq_one, mul_one]
  rw [map_sub, powerGradCLM_apply_self hp_top]
  linarith [hpair_u.trans hyoung]

/-- **Fréchet differentiability of `u ↦ ‖u‖ ^ p.toReal / p.toReal` (`1 < p < ∞`).** At every
`f : Lp ℝ p μ` (including `f = 0`), the Fréchet derivative is `powerGradCLM p q f`. -/
theorem hasFDerivAt_norm_rpow_div (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    HasFDerivAt (fun u : Lp ℝ p μ ↦ ‖u‖ ^ p.toReal / p.toReal) (powerGradCLM p q f) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound (h : Lp ℝ p μ) :
      ‖‖f + h‖ ^ p.toReal / p.toReal - ‖f‖ ^ p.toReal / p.toReal - powerGradCLM p q f h‖ ≤
        ‖powerGradCLM p q (f + h) - powerGradCLM p q f‖ * ‖h‖ := by
    have hlow := norm_rpow_div_sub_ge (q := q) hp hp_top f (f + h)
    have hup := norm_rpow_div_sub_ge (q := q) hp hp_top (f + h) f
    rw [add_sub_cancel_left] at hlow
    have hfk : f - (f + h) = -h := by abel
    rw [hfk, map_neg] at hup
    have hdiff_le :
        ‖f + h‖ ^ p.toReal / p.toReal - ‖f‖ ^ p.toReal / p.toReal - powerGradCLM p q f h ≤
          (powerGradCLM p q (f + h) - powerGradCLM p q f) h := by
      simp only [sub_apply]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hlow]
    exact hdiff_le.trans ((le_abs_self _).trans
      ((powerGradCLM p q (f + h) - powerGradCLM p q f).le_opNorm h))
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hshift : Tendsto (fun h : Lp ℝ p μ ↦ f + h) (𝓝 0) (𝓝 f) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := f)).add (tendsto_id (x := 𝓝 (0 : Lp ℝ p μ)))
  have htend : Tendsto (fun h : Lp ℝ p μ ↦ ‖powerGradCLM p q (f + h) - powerGradCLM p q f‖)
      (𝓝 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((continuous_powerGradCLM (q := q) hp hp_top).tendsto f).comp hshift)
  filter_upwards [htend.eventually (Iic_mem_nhds hc)] with h hh
  exact (hbound h).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg h))

/-- **Global `C¹` Fréchet smoothness of `u ↦ ‖u‖ ^ p.toReal / p.toReal` (`1 < p < ∞`).** -/
theorem contDiff_one_norm_rpow_div (hp : 1 < p) (hp_top : p ≠ ∞) :
    ContDiff ℝ 1 (fun u : Lp ℝ p μ ↦ ‖u‖ ^ p.toReal / p.toReal) := by
  let q' := p.conjExponent
  have hconj : p.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq'1 : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' p⟩
  exact contDiff_one_iff_hasFDerivAt.2
    ⟨powerGradCLM p q', continuous_powerGradCLM hp hp_top, hasFDerivAt_norm_rpow_div hp hp_top⟩

/-- **Strict Fréchet differentiability of `u ↦ ‖u‖ ^ p.toReal / p.toReal` (`1 < p < ∞`).** -/
theorem hasStrictFDerivAt_norm_rpow_div (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    HasStrictFDerivAt (fun u : Lp ℝ p μ ↦ ‖u‖ ^ p.toReal / p.toReal) (powerGradCLM p q f) f :=
  (contDiff_one_norm_rpow_div hp hp_top).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_norm_rpow_div hp hp_top f) one_ne_zero

/-- **Strict Fréchet differentiability of the `Lᵖ` norm away from `0` (`1 < p < ∞`).** -/
theorem hasStrictFDerivAt_norm (hp : 1 < p) (hp_top : p ≠ ∞) {f : Lp ℝ p μ} (hf : f ≠ 0) :
    HasStrictFDerivAt (fun u : Lp ℝ p μ ↦ ‖u‖)
      (‖f‖ ^ (1 - p.toReal) • powerGradCLM p q f) f := by
  set r := p.toReal
  have hr1 : 1 < r := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  set y₀ : ℝ := ‖f‖ ^ r / r
  have hry₀ : r * y₀ = ‖f‖ ^ r := mul_div_cancel₀ _ hr_pos.ne'
  have hry₀_ne : r * y₀ ≠ 0 := by rw [hry₀]; exact (Real.rpow_pos_of_pos hf_pos r).ne'
  have houter_mul : HasStrictDerivAt (fun y : ℝ ↦ r * y) r y₀ := by
    simpa using (hasStrictDerivAt_id y₀).const_mul r
  have houter_pow : HasStrictDerivAt (fun z : ℝ ↦ z ^ (1 / r))
      ((1 / r) * (r * y₀) ^ (1 / r - 1)) (r * y₀) :=
    Real.hasStrictDerivAt_rpow_const (Or.inl hry₀_ne)
  have houter : HasStrictDerivAt (fun y : ℝ ↦ (r * y) ^ (1 / r)) (‖f‖ ^ (1 - r)) y₀ := by
    refine (houter_pow.comp y₀ houter_mul).congr_deriv ?_
    rw [hry₀, ← Real.rpow_mul hf_pos.le]
    have hexp : r * (1 / r - 1) = 1 - r := by field_simp [hr_pos.ne']
    rw [hexp]
    field_simp [hr_pos.ne']
  have hcomp :=
    houter.comp_hasStrictFDerivAt f (hasStrictFDerivAt_norm_rpow_div (q := q) hp hp_top f)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ hr_pos.ne', one_div, Real.rpow_rpow_inv (norm_nonneg u) hr_pos.ne']

/-- **Fréchet differentiability of the `Lᵖ` norm away from `0` (`1 < p < ∞`).** -/
theorem hasFDerivAt_norm (hp : 1 < p) (hp_top : p ≠ ∞) {f : Lp ℝ p μ} (hf : f ≠ 0) :
    HasFDerivAt (fun u : Lp ℝ p μ ↦ ‖u‖) (‖f‖ ^ (1 - p.toReal) • powerGradCLM p q f) f :=
  (hasStrictFDerivAt_norm hp hp_top hf).hasFDerivAt

/-- **Strict Fréchet differentiability of `u ↦ ‖u - q₀‖` at `u ≠ q₀` (`1 < p < ∞`).** -/
theorem hasStrictFDerivAt_norm_sub (hp : 1 < p) (hp_top : p ≠ ∞) {u q₀ : Lp ℝ p μ}
    (hu : u ≠ q₀) :
    HasStrictFDerivAt (fun v : Lp ℝ p μ ↦ ‖v - q₀‖)
      (‖u - q₀‖ ^ (1 - p.toReal) • powerGradCLM p q (u - q₀)) u := by
  have hsub : HasStrictFDerivAt (fun v : Lp ℝ p μ ↦ v - q₀)
      (ContinuousLinearMap.id ℝ (Lp ℝ p μ)) u := by
    simpa using (hasStrictFDerivAt_id u).sub_const q₀
  simpa using (hasStrictFDerivAt_norm (q := q) hp hp_top (sub_ne_zero.2 hu)).comp u hsub

/-- **Fréchet differentiability of `u ↦ ‖u - q₀‖` at `u ≠ q₀` (`1 < p < ∞`).** -/
theorem hasFDerivAt_norm_sub (hp : 1 < p) (hp_top : p ≠ ∞) {u q₀ : Lp ℝ p μ} (hu : u ≠ q₀) :
    HasFDerivAt (fun v : Lp ℝ p μ ↦ ‖v - q₀‖)
      (‖u - q₀‖ ^ (1 - p.toReal) • powerGradCLM p q (u - q₀)) u :=
  (hasStrictFDerivAt_norm_sub hp hp_top hu).hasFDerivAt

end DualPowerMap

end Lp

/-! ### 3. Weak pairing convergence, integral uniqueness, and constrained `Lᵖ` Euler–Lagrange -/

section WeakAndEulerLagrange

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace Lp

/-- **Weak pairing convergence in `Lᵖ(μ)`.** If `u i` converges weakly in `WeakSpace ℝ (Lp ℝ p μ)`
to `u₀` along a filter `l`, then `∫ x, g x * u i x ∂μ → ∫ x, g x * u₀ x ∂μ` for every `g` with
`MemLp g q μ` (`[p.HolderConjugate q]`). No `σ`-finiteness assumption on `μ` is needed. -/
theorem tendsto_integral_mul_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {u : ι → Lp ℝ p μ} {u₀ : Lp ℝ p μ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ (Lp ℝ p μ) (u i)) l (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) u₀)))
    {g : α → ℝ} (hg : MemLp g q μ) :
    Tendsto (fun i ↦ ∫ x, g x * u i x ∂μ) l (𝓝 (∫ x, g x * u₀ x ∂μ)) := by
  set Λ : StrongDual ℝ (Lp ℝ p μ) := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (hg.toLp g)
  have hΛ (v : Lp ℝ p μ) : Λ v = ∫ x, g x * v x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  simpa only [hΛ] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu Λ

/-- **Weak pairing convergence on compact real intervals `[a, b]`.** If `u i` converges weakly in
`WeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b)))` to `u₀`, then for every `g : ℝ → ℝ` continuous on
`Icc a b`, `∫ x in Icc a b, g x * u i x → ∫ x in Icc a b, g x * u₀ x`. -/
theorem tendsto_setIntegral_Icc_mul_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    {u : ι → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u i)) l
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun i ↦ ∫ x in Icc a b, g x * u i x) l (𝓝 (∫ x in Icc a b, g x * u₀ x)) := by
  have hfin : Fact (volume (Icc a b) < ∞) := ⟨by simp [Real.volume_Icc]⟩
  let q := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hg_top : MemLp g ∞ (volume.restrict (Icc a b)) :=
    hg.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl
  exact tendsto_integral_mul_of_tendsto_toWeakSpace (q := q) hu (hg_top.mono_exponent le_top)

end Lp

/-- **Integral uniqueness in `L^q(μ)` without `σ`-finiteness.** For `q < ∞` and Hölder conjugate
`p`, if `g₁, g₂ ∈ L^q(μ)` satisfy `∫ x, g₁ x * h x ∂μ = ∫ x, g₂ x * h x ∂μ` for all `h : Lp ℝ p μ`,
then `g₁ =ᵐ[μ] g₂` (proved by testing `D = toLp g₁ - toLp g₂` against `Lp.dualPowerMap q p D`). -/
theorem MemLp.ae_eq_of_forall_integral_mul_eq {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] {g₁ g₂ : α → ℝ} (hg₁ : MemLp g₁ q μ) (hg₂ : MemLp g₂ q μ)
    (hq_top : q ≠ ∞) (h : ∀ u : Lp ℝ p μ, ∫ x, g₁ x * u x ∂μ = ∫ x, g₂ x * u x ∂μ) :
    g₁ =ᵐ[μ] g₂ := by
  set D : Lp ℝ q μ := hg₁.toLp g₁ - hg₂.toLp g₂
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hD_int (u : Lp ℝ p μ) : ∫ x, D x * u x ∂μ = 0 := by
    have hint1 : Integrable (fun x ↦ g₁ x * u x) μ := hg₁.integrable_mul (Lp.memLp u)
    have hint2 : Integrable (fun x ↦ g₂ x * u x) μ := hg₂.integrable_mul (Lp.memLp u)
    have hcongr : (fun x ↦ D x * u x) =ᵐ[μ] fun x ↦ g₁ x * u x - g₂ x * u x := by
      filter_upwards [Lp.coeFn_sub (hg₁.toLp g₁) (hg₂.toLp g₂), hg₁.coeFn_toLp, hg₂.coeFn_toLp]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, sub_mul]
    rw [integral_congr_ae hcongr, integral_sub hint1 hint2, h u, sub_self]
  have hnorm_rpow : ‖D‖ ^ q.toReal = 0 := by
    rw [← Lp.integral_dualPowerMap_mul_self (p := q) (q := p) hq_top D]
    have hcomm : (fun x ↦ Lp.dualPowerMap q p D x * D x) = fun x ↦ D x * Lp.dualPowerMap q p D x :=
      funext fun x ↦ mul_comm _ _
    rw [hcomm, hD_int]
  have hD0 : D = 0 := norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg D) hq_pos.ne').1 hnorm_rpow)
  have h_toLp : hg₁.toLp g₁ = hg₂.toLp g₂ := sub_eq_zero.1 hD0
  filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h1 h2
  rw [← h1, h_toLp, h2]

namespace Lp

/-- **Euler–Lagrange theorem for constrained `Lᵖ` norm local extrema (`1 < p < ∞`).**
Let `q₀, q_hat : Lp ℝ p μ` with `q_hat ≠ q₀`, let `F : Lp ℝ p μ → ℝ` have strict Fréchet derivative
`F' ≠ 0` at `q_hat` represented as `F' h = ∫ x, K x * h x ∂μ` for `K ∈ L^q(μ)`, and suppose `q_hat`
is a local extremum of `u ↦ ‖u - q₀‖` on `{u | F u = F q_hat}`. Then there exists a nonzero scalar
`c ≠ 0` satisfying the variational identity, the almost-everywhere dual relation, and the inverted
extremal representation of `q_hat - q₀`. No `[SigmaFinite μ]` hypothesis is required. -/
theorem exists_multiplier_of_isLocalExtrOn_norm_sub {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞)
    {q₀ q_hat : Lp ℝ p μ} (hq_ne : q_hat ≠ q₀)
    {F : Lp ℝ p μ → ℝ} {F' : StrongDual ℝ (Lp ℝ p μ)} {K : α → ℝ}
    (hK : MemLp K q μ) (hF'_int : ∀ h : Lp ℝ p μ, F' h = ∫ x, K x * h x ∂μ)
    (hF' : HasStrictFDerivAt F F' q_hat) (hF'_ne : F' ≠ 0)
    (hextr : IsLocalExtrOn (fun u : Lp ℝ p μ ↦ ‖u - q₀‖) {u | F u = F q_hat} q_hat) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ h : Lp ℝ p μ,
        ‖q_hat - q₀‖ ^ (1 - p.toReal) *
          ∫ x, Real.lpDualPower p.toReal (q_hat x - q₀ x) * h x ∂μ = c * F' h) ∧
      ((fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) =ᵐ[μ]
        fun x ↦ c * K x) ∧
      ((fun x ↦ q_hat x - q₀ x) =ᵐ[μ]
        fun x ↦ Real.lpDualPower q.toReal (‖q_hat - q₀‖ ^ (p.toReal - 1) * c * K x)) := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hr1
  set φ' : StrongDual ℝ (Lp ℝ p μ) :=
    ‖q_hat - q₀‖ ^ (1 - p.toReal) • powerGradCLM p q (q_hat - q₀)
  have hφ' : HasStrictFDerivAt (fun u : Lp ℝ p μ ↦ ‖u - q₀‖) φ' q_hat :=
    hasStrictFDerivAt_norm_sub hp hp_top hq_ne
  obtain ⟨a, b, hab_ne, hab_eq⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d hF' hφ'
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at hab_eq
    rcases hab_eq with rfl | hF'0
    · exact hab_ne rfl
    · exact hF'_ne hF'0
  have hN_pos : 0 < ‖q_hat - q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hq_ne)
  have hφ'_self : φ' (q_hat - q₀) = ‖q_hat - q₀‖ := by
    dsimp only [φ']
    rw [smul_apply, smul_eq_mul, powerGradCLM_apply_self hp_top,
      ← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  let c : ℝ := -(a / b)
  have hφ'_eq : φ' = c • F' := by
    ext h
    have hh := congr($hab_eq h)
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hh ⊢
    dsimp only [c]
    have hdiv : φ' h = -(a * F' h) / b := (eq_div_iff hb_ne).2 (by linarith)
    rw [hdiv]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : φ' (q_hat - q₀) = 0 := by rw [hφ'_eq, hc0, zero_smul, zero_apply]
    linarith [hφ'_self]
  have hvar : ∀ h : Lp ℝ p μ,
      ‖q_hat - q₀‖ ^ (1 - p.toReal) *
        ∫ x, Real.lpDualPower p.toReal (q_hat x - q₀ x) * h x ∂μ = c * F' h := by
    intro h
    have hh := congr($hφ'_eq h)
    simpa only [φ', smul_apply, smul_eq_mul, powerGradCLM_sub_apply hp_top] using hh
  have hmem_lhs : MemLp
      (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) q μ := by
    have hmem_diff : MemLp (fun x ↦ q_hat x - q₀ x) p μ :=
      (Lp.memLp q_hat).sub (Lp.memLp q₀)
    exact (hmem_diff.lpDualPower hp_top).const_mul _
  have hae_dual :
      (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) =ᵐ[μ]
        fun x ↦ c * K x := by
    refine MemLp.ae_eq_of_forall_integral_mul_eq (p := p) (q := q) hmem_lhs (hK.const_mul c)
      hq_top fun h ↦ ?_
    calc ∫ x, ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x) * h x ∂μ
        = ‖q_hat - q₀‖ ^ (1 - p.toReal) *
            ∫ x, Real.lpDualPower p.toReal (q_hat x - q₀ x) * h x ∂μ := by
          simp_rw [mul_assoc]
          exact integral_const_mul _ _
      _ = c * F' h := hvar h
      _ = ∫ x, c * K x * h x ∂μ := by
          rw [hF'_int h, ← integral_const_mul]
          simp_rw [mul_assoc]
  have hae_inv : (fun x ↦ q_hat x - q₀ x) =ᵐ[μ]
      fun x ↦ Real.lpDualPower q.toReal (‖q_hat - q₀‖ ^ (p.toReal - 1) * c * K x) := by
    filter_upwards [hae_dual] with x hx
    have hmul : ‖q_hat - q₀‖ ^ (p.toReal - 1) * ‖q_hat - q₀‖ ^ (1 - p.toReal) = 1 := by
      rw [← Real.rpow_add hN_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have h_iso : Real.lpDualPower p.toReal (q_hat x - q₀ x) =
        ‖q_hat - q₀‖ ^ (p.toReal - 1) * c * K x := by
      calc Real.lpDualPower p.toReal (q_hat x - q₀ x)
          = (‖q_hat - q₀‖ ^ (p.toReal - 1) * ‖q_hat - q₀‖ ^ (1 - p.toReal)) *
              Real.lpDualPower p.toReal (q_hat x - q₀ x) := by rw [hmul, one_mul]
        _ = ‖q_hat - q₀‖ ^ (p.toReal - 1) *
              (‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) := by
            ring
        _ = ‖q_hat - q₀‖ ^ (p.toReal - 1) * c * K x := by rw [hx]; ring
    rw [← h_iso, Real.lpDualPower_comp_symm hpq]
  exact ⟨c, hc_ne, hvar, hae_dual, hae_inv⟩

/-- **Euler–Lagrange corollary for constrained `Lᵖ` norm minimizers (`IsMinOn`, `1 < p < ∞`).** -/
theorem exists_multiplier_of_isMinOn_norm_sub {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞)
    {q₀ q_hat : Lp ℝ p μ} (hq_ne : q_hat ≠ q₀)
    {F : Lp ℝ p μ → ℝ} {F' : StrongDual ℝ (Lp ℝ p μ)} {K : α → ℝ}
    (hK : MemLp K q μ) (hF'_int : ∀ h : Lp ℝ p μ, F' h = ∫ x, K x * h x ∂μ)
    (hF' : HasStrictFDerivAt F F' q_hat) (hF'_ne : F' ≠ 0)
    (hmin : IsMinOn (fun u : Lp ℝ p μ ↦ ‖u - q₀‖) {u | F u = F q_hat} q_hat) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ h : Lp ℝ p μ,
        ‖q_hat - q₀‖ ^ (1 - p.toReal) *
          ∫ x, Real.lpDualPower p.toReal (q_hat x - q₀ x) * h x ∂μ = c * F' h) ∧
      ((fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x)) =ᵐ[μ]
        fun x ↦ c * K x) ∧
      ((fun x ↦ q_hat x - q₀ x) =ᵐ[μ]
        fun x ↦ Real.lpDualPower q.toReal (‖q_hat - q₀‖ ^ (p.toReal - 1) * c * K x)) :=
  exists_multiplier_of_isLocalExtrOn_norm_sub hp hp_top hq_ne hK hF'_int hF' hF'_ne
    (Or.inl hmin.isLocalMinOn)

end Lp

end WeakAndEulerLagrange

end MeasureTheory

/-! ### 4. Endpoint sharpness and nontrivial constrained minimization witnesses -/

namespace Real

/-- **Endpoint sharpness (`p = 1`):** `s ↦ |s| ^ 1 / 1 = |s|` fails to be differentiable at `0`,
showing that `1 < p` cannot be relaxed to `1 ≤ p` in `Real.hasStrictDerivAt_abs_rpow_div`. -/
theorem not_differentiableAt_abs_rpow_div_one :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ |s| ^ (1 : ℝ) / (1 : ℝ)) 0 := by
  simpa using not_differentiableAt_abs_zero

/-- **Endpoint sharpness (`p = 1`):** `Real.lpDualPower 1` fails to be continuous at `0`. -/
theorem not_continuousAt_lpDualPower_one : ¬ ContinuousAt (lpDualPower 1) 0 := by
  intro hc
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (lpDualPower 1 ∘ fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (lpDualPower 1 0)) :=
    hc.tendsto.comp hseq
  rw [lpDualPower_zero] at hlim
  have heq : (lpDualPower 1 ∘ fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [Function.comp_apply, lpDualPower_of_pos 1 hpos, sub_self, rpow_zero]
  rw [heq] at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim (tendsto_const_nhds (x := (1 : ℝ))))

/-- **Endpoint sharpness (`p = 1`):** `Real.lpDualPower 1` is not strictly monotone on `ℝ`. -/
theorem not_strictMono_lpDualPower_one : ¬ StrictMono (lpDualPower 1) := by
  intro hmono
  have hlt := hmono (by norm_num : (1 : ℝ) < 2)
  rw [lpDualPower_of_pos 1 zero_lt_one, lpDualPower_of_pos 1 zero_lt_two, sub_self, rpow_zero,
    rpow_zero] at hlt
  exact lt_irrefl 1 hlt

end Real

namespace MeasureTheory.Lp

/-- `Lp ℝ 2 (volume.restrict (Icc 0 1))` is a nontrivial Banach space. -/
theorem nontrivial_lp_two_Icc_zero_one :
    Nontrivial (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) := by
  set μ₀ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨by simp [Real.volume_Icc]⟩
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ₀ := memLp_const (1 : ℝ)
  refine ⟨0, hmem.toLp _, fun h ↦ ?_⟩
  have hnorm : ‖hmem.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = 1 := by
    rw [hmem.norm_toLp_sq]
    simp [μ₀, Real.volume_real_Icc_of_le zero_le_one]
  rw [← h, norm_zero, zero_pow two_ne_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Active non-vacuity witness for constrained `Lᵖ` minimization.** On the nontrivial space
`Lp ℝ 2 (volume.restrict (Icc 0 1))`, the constant profile `q_hat = 1` minimizes `‖u‖` subject to
`∫ x in Icc 0 1, u x = 1`, satisfying every hypothesis of
`MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub` and yielding a nonzero multiplier `c` with
`q_hat =ᵐ 1`. -/
theorem exists_constrained_min_witness_Icc_zero_one :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (q₀ q_hat : Lp ℝ 2 μ₀) (F : Lp ℝ 2 μ₀ → ℝ) (F' : StrongDual ℝ (Lp ℝ 2 μ₀)) (K : ℝ → ℝ),
      Nontrivial (Lp ℝ 2 μ₀) ∧
      q_hat ≠ q₀ ∧
      MemLp K 2 μ₀ ∧
      (∀ h : Lp ℝ 2 μ₀, F' h = ∫ x, K x * h x ∂μ₀) ∧
      HasStrictFDerivAt F F' q_hat ∧
      F' ≠ 0 ∧
      IsMinOn (fun u : Lp ℝ 2 μ₀ ↦ ‖u - q₀‖) {u | F u = F q_hat} q_hat ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (fun x ↦ q_hat x - q₀ x) =ᵐ[μ₀]
          fun x ↦ Real.lpDualPower (2 : ℝ≥0∞).toReal
            (‖q_hat - q₀‖ ^ ((2 : ℝ≥0∞).toReal - 1) * c * K x) := by
  intro μ₀
  have hfin : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨by simp [Real.volume_Icc]⟩
  let K : ℝ → ℝ := fun _ ↦ 1
  have hK : MemLp K 2 μ₀ := memLp_const (1 : ℝ)
  let q₀ : Lp ℝ 2 μ₀ := 0
  let q_hat : Lp ℝ 2 μ₀ := hK.toLp K
  let F' : StrongDual ℝ (Lp ℝ 2 μ₀) := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ₀ 2 2 q_hat
  have hF'_int : ∀ h : Lp ℝ 2 μ₀, F' h = ∫ x, K x * h x ∂μ₀ := fun h ↦ by
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with x hx
    rw [hx]
  have hq_norm_sq : ‖q_hat‖ ^ 2 = 1 := by
    rw [hK.norm_toLp_sq]
    simp [K, μ₀, Real.volume_real_Icc_of_le zero_le_one]
  have hq_norm : ‖q_hat‖ = 1 := by
    nlinarith [norm_nonneg q_hat]
  have hFq_hat : F' q_hat = 1 := by
    rw [hF'_int]
    have hcongr : (fun x ↦ K x * q_hat x) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hK.coeFn_toLp] with x hx
      change 1 * (hK.toLp K) x = 1
      rw [one_mul, hx]
    rw [integral_congr_ae hcongr]
    simp [μ₀, Real.volume_real_Icc_of_le zero_le_one]
  have hq_ne : q_hat ≠ q₀ := by
    intro h0
    rw [h0] at hq_norm
    simp [q₀] at hq_norm
  have hF'_ne : F' ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at hFq_hat
    exact one_ne_zero hFq_hat.symm
  have hmin : IsMinOn (fun u : Lp ℝ 2 μ₀ ↦ ‖u - q₀‖) {u | F' u = F' q_hat} q_hat := by
    intro u hu
    rw [Set.mem_ofPred_eq, hFq_hat] at hu
    simp only [q₀, sub_zero, hq_norm]
    have hbound := TauCeti.enorm_integral_mul_le (μ := μ₀) (p := 2) (q := 2) (u := q_hat) (v := u)
    rw [← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 :=
      ℝ), ← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def,
      show (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ₀ 2 2 q_hat u = F' u from rfl, hu,
      ← ofReal_norm (1 : ℝ), norm_one, ENNReal.ofReal_one, ← ofReal_norm q_hat, hq_norm,
      ENNReal.ofReal_one, one_mul, ← ofReal_norm u] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).1 (ENNReal.ofReal_one ▸ hbound)
  obtain ⟨c, hc_ne, -, -, hae⟩ := exists_multiplier_of_isMinOn_norm_sub (p := 2) (q := 2)
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hq_ne hK hF'_int
    F'.hasStrictFDerivAt hF'_ne hmin
  exact ⟨q₀, q_hat, F', F', K, nontrivial_lp_two_Icc_zero_one, hq_ne, hK, hF'_int,
    F'.hasStrictFDerivAt, hF'_ne, hmin, c, hc_ne, hae⟩

end MeasureTheory.Lp

