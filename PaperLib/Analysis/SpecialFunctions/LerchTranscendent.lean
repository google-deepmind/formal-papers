module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Lerch Transcendent

This module develops the real Lerch transcendent `Real.lerchPhi` ($\Phi(z, s, a)$) for
$a > 0$, $z < 1$, and $s > -1$, extending the Laplace-type integral representation
$$
  \Phi(z, s, a) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-a x}}{1 - z e^{-x}} \, dx
  \qquad (s > 0,\, a > 0,\, z < 1)
$$
to $-1 < s \le 0$ via integration by parts, and establishing its shift recurrences in $s$ and $a$,
special-value evaluations, convergent Dirichlet series on $|z| < 1$, and partial and composite
derivatives.

## Main declarations

* `Real.lerchPhi`, `Real.lerchPhi_def`: core definition on `ℝ` (totalized by `0` outside
  `0 < a`, `z < 1`, `-1 < s`) and unfolding identity.
* `Real.lerchPhi_of_nonpos_a`, `Real.lerchPhi_of_ge_one_z`, `Real.lerchPhi_of_le_neg_one_s`:
  boundary vanishing outside the domain of definition.
* `Real.integrableOn_lerchPhiKernel`, `Real.lerchPhi_eq_integral`, `Real.lerchPhi_pos`,
  `Real.lerchPhi_nonneg`: convergence of the Laplace integral on $(0, \infty)$ for $s > 0$,
  integral representation, and strict positivity.
* `Real.lerchPhi_eq_add_one`, `Real.lerchPhi_zero`, `Real.lerchPhi_zero_left`,
  `Real.lerchPhi_add_one`: order-shift identity in $s$, closed form $\Phi(z, 0, a) = (1 - z)^{-1}$,
  zero-argument evaluation $\Phi(0, s, a) = a^{-s}$, and parameter-shift identity in $a$.
* `Real.hasSum_lerchPhi`, `Real.tsum_eq_lerchPhi`: Dirichlet series representation
  $\sum_{n=0}^\infty z^n (n + a)^{-s}$ for $|z| < 1$.
* `Real.hasFDerivAt_lerchPhi`, `Real.hasDerivAt_lerchPhi_fst`,
  `Real.hasDerivAt_lerchPhi_thd`, `Real.hasDerivAt_lerchPhi_comp`: joint Fréchet
  differentiability, partial derivatives with respect to $z$ and $a$, and composite chain rule.
* `Real.lerchPhi_zero_one_two`, `Real.lerchPhi_half_zero_one`,
  `Real.lerchPhi_neg_one_one_one_pos`: concrete evaluation and positivity witnesses.

## References

* Aamir Mahmood, *Average Finite-Blocklength Packet Error Rate over Nakagami-$m$ Fading via a
  Logistic--Lerch Approximation*, arXiv:2608.21564 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Real

/-! ### Core definitions and denominator bounds -/

private def lerchDenomBound (z : ℝ) : ℝ :=
  min 1 (1 - z)

private lemma lerchDenomBound_pos {z : ℝ} (hz : z < 1) : 0 < lerchDenomBound z :=
  lt_min zero_lt_one (sub_pos.mpr hz)

private lemma lerchDenomBound_le_one (z : ℝ) : lerchDenomBound z ≤ 1 :=
  min_le_left 1 (1 - z)

private lemma lerchDenomBound_le_one_sub_mul_exp {z w x : ℝ} (hw : w ≤ z) (hx : 0 ≤ x) :
    lerchDenomBound z ≤ 1 - w * Real.exp (-x) := by
  by_cases hw0 : w ≤ 0
  · have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
    have hmul : w * Real.exp (-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw0 hexp
    exact (lerchDenomBound_le_one z).trans (by linarith)
  · push Not at hw0
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hmul : w * Real.exp (-x) ≤ z := by
      calc
        w * Real.exp (-x) ≤ w * 1 := mul_le_mul_of_nonneg_left hexp hw0.le
        _ = w := mul_one w
        _ ≤ z := hw
    exact (min_le_right 1 (1 - z)).trans (sub_le_sub_left hmul 1)

private lemma lerchPhi_one_sub_mul_exp_pos {z x : ℝ} (hz : z < 1) (hx : 0 ≤ x) :
    0 < 1 - z * Real.exp (-x) :=
  (lerchDenomBound_pos hz).trans_le (lerchDenomBound_le_one_sub_mul_exp le_rfl hx)

private lemma hasDerivAt_exp_neg_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (-a * Real.exp (-(a * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-(a * 1)) x :=
    ((hasDerivAt_id x).const_mul a).neg
  exact h1.exp.congr_deriv (by ring)

private lemma hasDerivAt_one_sub_mul_exp_neg (z x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - z * Real.exp (-t)) (z * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => z * Real.exp (-t)) (-z * Real.exp (-x)) x :=
    ((hasDerivAt_neg x).exp.const_mul z).congr_deriv (by ring)
  exact ((hasDerivAt_const x (1 : ℝ)).sub h1).congr_deriv (by ring)

/-- The real Lerch transcendent `Φ(z, s, a)`.

For `0 < a`, `z < 1`, and `0 < s`, it is given by the Laplace-type integral
`(Real.Gamma s)⁻¹ * ∫ x in Set.Ioi 0, x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))`.
For `-1 < s ≤ 0`, it is extended analytically via the shift identity
`Φ(z, s, a) = a * Φ(z, s + 1, a) + z / Real.Gamma (s + 1) * ∫ x in Set.Ioi 0, ...`.
Outside `0 < a`, `z < 1`, and `-1 < s`, it takes the totalized value `0`. -/
def lerchPhi (z s a : ℝ) : ℝ :=
  if 0 < a ∧ z < 1 then
    if 0 < s then
      (Real.Gamma s)⁻¹ *
        ∫ x in Ioi (0 : ℝ),
          x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
    else if -1 < s then
      a * ((Real.Gamma (s + 1))⁻¹ *
        ∫ x in Ioi (0 : ℝ),
          x ^ ((s + 1) - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) +
        z / Real.Gamma (s + 1) *
          ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2
    else 0
  else 0

/-- Unfolding lemma for `Real.lerchPhi`. -/
theorem lerchPhi_def (z s a : ℝ) :
    lerchPhi z s a =
      if 0 < a ∧ z < 1 then
        if 0 < s then
          (Real.Gamma s)⁻¹ *
            ∫ x in Ioi (0 : ℝ),
              x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
        else if -1 < s then
          a * ((Real.Gamma (s + 1))⁻¹ *
            ∫ x in Ioi (0 : ℝ),
              x ^ ((s + 1) - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) +
            z / Real.Gamma (s + 1) *
              ∫ x in Ioi (0 : ℝ),
                x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2
        else 0
      else 0 := by
  rfl

/-- `Real.lerchPhi` vanishes when `a ≤ 0`. -/
@[simp]
theorem lerchPhi_of_nonpos_a {a : ℝ} (ha : a ≤ 0) (z s : ℝ) : lerchPhi z s a = 0 := by
  have h : ¬ (0 < a ∧ z < 1) := fun h' => absurd h'.1 (not_lt.mpr ha)
  rw [lerchPhi, ite_eq_right h]

/-- `Real.lerchPhi` vanishes when `1 ≤ z`. -/
@[simp]
theorem lerchPhi_of_ge_one_z {z : ℝ} (hz : 1 ≤ z) (s a : ℝ) : lerchPhi z s a = 0 := by
  have h : ¬ (0 < a ∧ z < 1) := fun h' => absurd h'.2 (not_lt.mpr hz)
  rw [lerchPhi, ite_eq_right h]

/-- `Real.lerchPhi` vanishes when `s ≤ -1`. -/
@[simp]
theorem lerchPhi_of_le_neg_one_s {s : ℝ} (hs : s ≤ -1) (z a : ℝ) : lerchPhi z s a = 0 := by
  have hs1 : ¬ (0 < s) := not_lt.mpr (hs.trans (by norm_num))
  have hs2 : ¬ (-1 < s) := not_lt.mpr hs
  rw [lerchPhi, ite_eq_right hs1, ite_eq_right hs2, ite_self]

/-! ### Integrability and integral representation -/

private lemma measurable_lerchPhiKernel (z s a : ℝ) :
    Measurable fun x : ℝ =>
      x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) := by
  fun_prop

private lemma measurable_lerchPhiKernelSq (z s a : ℝ) :
    Measurable fun x : ℝ =>
      x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) ^ 2 := by
  fun_prop

/-- For `0 < s`, `0 < a`, and `z < 1`, the Lerch integrand
`x ↦ x ^ (s - 1) * exp (-(a * x)) / (1 - z * exp (-x))` is integrable on `(0, ∞)`. -/
theorem integrableOn_lerchPhiKernel {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    IntegrableOn
      (fun x : ℝ => x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)))
      (Ioi 0) := by
  set c := lerchDenomBound z
  have hc : 0 < c := lerchDenomBound_pos hz
  have hdom : IntegrableOn (fun x : ℝ => c⁻¹ * (x ^ (s - 1) * Real.exp (-(a * x)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs ha le_rfl).const_mul c⁻¹
  refine hdom.mono' (measurable_lerchPhiKernel z s a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hden : c ≤ 1 - z * Real.exp (-x) := lerchDenomBound_le_one_sub_mul_exp le_rfl hx0.le
  have hden_pos : 0 < 1 - z * Real.exp (-x) := hc.trans_le hden
  have hnum_nonneg : 0 ≤ x ^ (s - 1) * Real.exp (-(a * x)) :=
    mul_nonneg (rpow_nonneg hx0.le _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hden) hnum_nonneg

private lemma integrableOn_lerchPhiKernelSq {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    IntegrableOn
      (fun x : ℝ => x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) ^ 2)
      (Ioi 0) := by
  set c := lerchDenomBound z
  have hc : 0 < c := lerchDenomBound_pos hz
  have hdom :
      IntegrableOn (fun x : ℝ => (c ^ 2)⁻¹ * (x ^ (s - 1) * Real.exp (-(a * x)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs ha le_rfl).const_mul (c ^ 2)⁻¹
  refine hdom.mono' (measurable_lerchPhiKernelSq z s a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hden : c ≤ 1 - z * Real.exp (-x) := lerchDenomBound_le_one_sub_mul_exp le_rfl hx0.le
  have hden_pos : 0 < 1 - z * Real.exp (-x) := hc.trans_le hden
  have hden2 : c ^ 2 ≤ (1 - z * Real.exp (-x)) ^ 2 := by gcongr
  have hnum_nonneg : 0 ≤ x ^ (s - 1) * Real.exp (-(a * x)) :=
    mul_nonneg (rpow_nonneg hx0.le _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (sq_nonneg _)), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hc) hden2) hnum_nonneg

/-- Integral representation of `Real.lerchPhi` for `0 < s`, `0 < a`, and `z < 1`. -/
theorem lerchPhi_eq_integral {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    lerchPhi z s a =
      (Real.Gamma s)⁻¹ *
        ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) := by
  rw [lerchPhi, ite_eq_left ⟨ha, hz⟩, ite_eq_left hs]

/-- Strict positivity of `Real.lerchPhi` for `0 < s`, `0 < a`, and `z < 1`. -/
theorem lerchPhi_pos {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    0 < lerchPhi z s a := by
  rw [lerchPhi_eq_integral hs ha hz]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hs)) ?_
  have hint := integrableOn_lerchPhiKernel hs ha hz
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsup :
        Function.support
            (fun x : ℝ => x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) ∩
          Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
      intro hx
      have hden : 0 < 1 - z * Real.exp (-x) :=
        (lerchDenomBound_pos hz).trans_le (lerchDenomBound_le_one_sub_mul_exp le_rfl hx.le)
      exact (div_pos (mul_pos (rpow_pos_of_pos hx _) (Real.exp_pos _)) hden).ne'
    rw [hsup, volume_Ioi, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hden : 0 < 1 - z * Real.exp (-x) :=
      (lerchDenomBound_pos hz).trans_le (lerchDenomBound_le_one_sub_mul_exp le_rfl hx0.le)
    exact div_nonneg (mul_nonneg (rpow_nonneg hx0.le _) (Real.exp_pos _).le) hden.le
  · exact hint

/-- Nonnegativity of `Real.lerchPhi` for `0 < s`, `0 < a`, and `z < 1`. -/
theorem lerchPhi_nonneg {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    0 ≤ lerchPhi z s a :=
  (lerchPhi_pos hs ha hz).le

/-! ### Order-shift identity, special values, and parameter-shift recurrence -/

private lemma lerchPhi_eq_add_one_of_pos {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    lerchPhi z s a =
      a * lerchPhi z (s + 1) a +
        z / Real.Gamma (s + 1) *
          ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2 := by
  have hs1 : 0 < s + 1 := by linarith
  have ha1 : 0 < a + 1 := by linarith
  set u : ℝ → ℝ := fun x => x ^ s
  set v : ℝ → ℝ := fun x => Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
  set u' : ℝ → ℝ := fun x => s * x ^ (s - 1)
  set v' : ℝ → ℝ := fun x =>
    -a * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) -
      z * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have hden_pos : 0 < 1 - z * Real.exp (-x) :=
      lerchPhi_one_sub_mul_exp_pos hz (mem_Ioi.mp hx).le
    have hexp : Real.exp (-((a + 1) * x)) = Real.exp (-(a * x)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    refine ((hasDerivAt_exp_neg_mul a x).div (hasDerivAt_one_sub_mul_exp_neg z x)
      hden_pos.ne').congr_deriv ?_
    dsimp only [v']
    rw [hexp]
    field_simp [hden_pos.ne']
  have hint1 : IntegrableOn
      (fun x : ℝ => s * (x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))))
      (Ioi 0) :=
    (integrableOn_lerchPhiKernel hs ha hz).const_mul s
  have hint2 : IntegrableOn
      (fun x : ℝ => (-a) * (x ^ ((s + 1) - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))))
      (Ioi 0) :=
    (integrableOn_lerchPhiKernel hs1 ha hz).const_mul (-a)
  have hint3 : IntegrableOn
      (fun x : ℝ => (-z) * (x ^ ((s + 1) - 1) * Real.exp (-((a + 1) * x)) /
        (1 - z * Real.exp (-x)) ^ 2))
      (Ioi 0) :=
    (integrableOn_lerchPhiKernelSq hs1 ha1 hz).const_mul (-z)
  have huv : IntegrableOn (u' * v + u * v') (Ioi 0) := by
    refine ((hint1.add hint2).add hint3).congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.add_apply, Pi.mul_apply, add_sub_cancel_right, u, v, u', v']
    ring
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousWithinAt (fun x : ℝ => x ^ s) (Ioi 0) 0 :=
        (continuousAt_rpow_const (0 : ℝ) s (Or.inr hs.le)).continuousWithinAt
      have ht := h0.tendsto
      rw [Real.zero_rpow hs.ne'] at ht
      exact ht
    have hv0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ((1 - z)⁻¹)) := by
      have hnum : Tendsto (fun x : ℝ => Real.exp (-(a * x))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun x : ℝ => Real.exp (-(a * x))) := by fun_prop
        have ht : Tendsto (fun x : ℝ => Real.exp (-(a * x))) (𝓝[>] (0 : ℝ))
            (𝓝 (Real.exp (-(a * 0)))) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      have hden : Tendsto (fun x : ℝ => 1 - z * Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝 (1 - z)) := by
        have hc : Continuous (fun x : ℝ => 1 - z * Real.exp (-x)) := by fun_prop
        have ht : Tendsto (fun x : ℝ => 1 - z * Real.exp (-x)) (𝓝[>] (0 : ℝ))
            (𝓝 (1 - z * Real.exp (-(0 : ℝ)))) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      have hdiv : Tendsto (fun x : ℝ => Real.exp (-(a * x)) / (1 - z * Real.exp (-x)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / (1 - z))) :=
        hnum.div hden (sub_pos.mpr hz).ne'
      simpa [v, one_div] using hdiv
    exact (by simpa using hu0.mul hv0 :
      Tendsto (fun x : ℝ => u x * v x) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    set c := lerchDenomBound z
    have hc : 0 < c := lerchDenomBound_pos hz
    have hpow : Tendsto (fun x : ℝ => x ^ s * Real.exp (-(a * x))) atTop (𝓝 0) := by
      simpa [mul_comm a] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s a ha
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun _ _ => norm_nonneg _)
      ?_ (by simpa using hpow.const_mul c⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hden : c ≤ 1 - z * Real.exp (-x) := lerchDenomBound_le_one_sub_mul_exp le_rfl hx.le
    have hden_pos : 0 < 1 - z * Real.exp (-x) := hc.trans_le hden
    have hnonneg : 0 ≤ x ^ s * (Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) :=
      mul_nonneg (rpow_nonneg hx.le _) (div_nonneg (Real.exp_pos _).le hden_pos.le)
    change ‖x ^ s * (Real.exp (-(a * x)) / (1 - z * Real.exp (-x)))‖ ≤
      c⁻¹ * (x ^ s * Real.exp (-(a * x)))
    rw [Real.norm_of_nonneg hnonneg, div_eq_mul_inv]
    calc
      x ^ s * (Real.exp (-(a * x)) * (1 - z * Real.exp (-x))⁻¹)
        = (1 - z * Real.exp (-x))⁻¹ * (x ^ s * Real.exp (-(a * x))) := by ring
      _ ≤ c⁻¹ * (x ^ s * Real.exp (-(a * x))) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hc hden)
            (mul_nonneg (rpow_nonneg hx.le _) (Real.exp_pos _).le)
  have hibp := integral_Ioi_deriv_mul_eq_sub hu hv huv hzero hinfty
  rw [sub_zero] at hibp
  have hsplit : ∫ x in Ioi (0 : ℝ), u' x * v x + u x * v' x =
      (∫ x in Ioi (0 : ℝ), s * (x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)))) +
      (∫ x in Ioi (0 : ℝ), (-a) * (x ^ s * Real.exp (-(a * x)) /
        (1 - z * Real.exp (-x)))) +
      (∫ x in Ioi (0 : ℝ), (-z) * (x ^ s * Real.exp (-((a + 1) * x)) /
        (1 - z * Real.exp (-x)) ^ 2)) := by
    have hi2' : IntegrableOn
        (fun x : ℝ => (-a) * (x ^ s * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))))
        (Ioi 0) := by
      simpa only [add_sub_cancel_right] using hint2
    have hi3' : IntegrableOn
        (fun x : ℝ => (-z) * (x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2))
        (Ioi 0) := by
      simpa only [add_sub_cancel_right] using hint3
    have hi12 : IntegrableOn
        (fun x : ℝ =>
          s * (x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) +
          (-a) * (x ^ s * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))))
        (Ioi 0) :=
      hint1.add hi2'
    rw [← integral_add hint1 hi2', ← integral_add hi12 hi3']
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [u, v, u', v']
    ring
  rw [hsplit, integral_const_mul, integral_const_mul, integral_const_mul] at hibp
  simp only [neg_mul] at hibp
  have hG : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs.ne'
  rw [lerchPhi_eq_integral hs ha hz, lerchPhi_eq_integral hs1 ha hz]
  simp only [add_sub_cancel_right]
  set I1 : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
  set I2 : ℝ := ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
  set I3 : ℝ := ∫ x in Ioi (0 : ℝ),
    x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2
  have hmain : s * I1 = a * I2 + z * I3 := by linarith
  have hinv : (Real.Gamma (s + 1))⁻¹ = s⁻¹ * (Real.Gamma s)⁻¹ := by
    rw [hG, mul_inv, mul_comm]
  rw [div_eq_mul_inv]
  calc
    (Real.Gamma s)⁻¹ * I1 = (Real.Gamma s)⁻¹ * (s⁻¹ * (s * I1)) := by
      rw [inv_mul_cancel_left₀ hs.ne']
    _ = (Real.Gamma s)⁻¹ * (s⁻¹ * (a * I2 + z * I3)) := by rw [hmain]
    _ = a * (s⁻¹ * (Real.Gamma s)⁻¹ * I2) + z * (s⁻¹ * (Real.Gamma s)⁻¹) * I3 := by ring
    _ = a * ((Real.Gamma (s + 1))⁻¹ * I2) + z * (Real.Gamma (s + 1))⁻¹ * I3 := by rw [← hinv]

/-- Order-shift recurrence for `Real.lerchPhi` valid across the full range `-1 < s`, `0 < a`,
`z < 1`:
`Φ(z, s, a) = a * Φ(z, s + 1, a) + z / Γ(s + 1) * ∫ x in Ioi 0, x^s e^{-(a+1)x} / (1 - z e^{-x})^2`.
-/
theorem lerchPhi_eq_add_one {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : z < 1) :
    lerchPhi z s a =
      a * lerchPhi z (s + 1) a +
        z / Real.Gamma (s + 1) *
          ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2 := by
  by_cases hs0 : 0 < s
  · exact lerchPhi_eq_add_one_of_pos hs0 ha hz
  · have hs1 : 0 < s + 1 := by linarith
    rw [lerchPhi, ite_eq_left ⟨ha, hz⟩, ite_eq_right hs0, ite_eq_left hs,
      lerchPhi_eq_integral hs1 ha hz]

/-- Exact evaluation at order `s = 0`: `Φ(z, 0, a) = (1 - z)⁻¹` for `0 < a` and `z < 1`. -/
@[simp]
theorem lerchPhi_zero {z a : ℝ} (ha : 0 < a) (hz : z < 1) :
    lerchPhi z 0 a = (1 - z)⁻¹ := by
  rw [lerchPhi_eq_add_one (by norm_num : (-1 : ℝ) < 0) ha hz, zero_add, Real.Gamma_one, div_one,
    lerchPhi_eq_integral zero_lt_one ha hz, Real.Gamma_one, inv_one, one_mul]
  set F : ℝ → ℝ := fun x => -Real.exp (-(a * x)) / (1 - z * Real.exp (-x))
  set f : ℝ → ℝ := fun x =>
    a * (Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) +
      z * (Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2)
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have hc : ContinuousAt F 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa using (sub_pos.mpr hz).ne'
    exact hc.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    have hden_pos : 0 < 1 - z * Real.exp (-x) :=
      lerchPhi_one_sub_mul_exp_pos hz (mem_Ioi.mp hx).le
    have hexp : Real.exp (-((a + 1) * x)) = Real.exp (-(a * x)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    have hnum_d : HasDerivAt (fun t : ℝ => -Real.exp (-(a * t)))
        (-(-a * Real.exp (-(a * x)))) x :=
      (hasDerivAt_exp_neg_mul a x).neg
    refine (hnum_d.div (hasDerivAt_one_sub_mul_exp_neg z x) hden_pos.ne').congr_deriv ?_
    dsimp only [f]
    rw [hexp]
    field_simp [hden_pos.ne']
    ring
  have hint1 : IntegrableOn
      (fun x : ℝ => a * (Real.exp (-(a * x)) / (1 - z * Real.exp (-x))))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_lerchPhiKernel zero_lt_one ha hz).const_mul a)
      (fun x _ => ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, one_mul, mul_div_assoc']
  have hint2 : IntegrableOn
      (fun x : ℝ => z * (Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2))
      (Ioi 0) := by
    have ha1 : 0 < a + 1 := by linarith
    refine IntegrableOn.congr_fun
      ((integrableOn_lerchPhiKernelSq zero_lt_one ha1 hz).const_mul z)
      (fun x _ => ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, one_mul, mul_div_assoc']
  have hf_int : IntegrableOn f (Ioi 0) := hint1.add hint2
  have htop : Tendsto F atTop (𝓝 0) := by
    set c := lerchDenomBound z
    have hc : 0 < c := lerchDenomBound_pos hz
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(a * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun _ _ => norm_nonneg _)
      ?_ (by simpa using hexp.const_mul c⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hden : c ≤ 1 - z * Real.exp (-x) := lerchDenomBound_le_one_sub_mul_exp le_rfl hx.le
    have hden_pos : 0 < 1 - z * Real.exp (-x) := hc.trans_le hden
    rw [norm_div, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hden_pos.le, div_eq_mul_inv, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hden) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf_int htop
  have hsplit : ∫ x in Ioi (0 : ℝ), f x =
      a * (∫ x in Ioi (0 : ℝ), Real.exp (-(a * x)) / (1 - z * Real.exp (-x))) +
      z * (∫ x in Ioi (0 : ℝ), Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
  rw [hsplit] at hftc
  have hF0 : F 0 = -(1 - z)⁻¹ := by
    simp [F, div_eq_mul_inv]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  simp only [sub_self, Real.rpow_zero, one_mul]
  exact hftc

/-- Evaluation at `z = 0`: `Φ(0, s, a) = a ^ (-s)` for `-1 < s` and `0 < a`. -/
@[simp]
theorem lerchPhi_zero_left {s a : ℝ} (hs : -1 < s) (ha : 0 < a) :
    lerchPhi 0 s a = a ^ (-s) := by
  by_cases hs0 : 0 < s
  · rw [lerchPhi_eq_integral hs0 ha zero_lt_one]
    simp only [zero_mul, sub_zero, div_one]
    rw [integral_Ioi_zero_rpow_mul_exp_neg_mul hs0 ha, mul_comm (a ^ (-s)),
      inv_mul_cancel_left₀ (Gamma_pos_of_pos hs0).ne']
  · have hs1 : 0 < s + 1 := by linarith
    rw [lerchPhi_eq_add_one hs ha zero_lt_one, lerchPhi_eq_integral hs1 ha zero_lt_one]
    simp only [zero_mul, sub_zero, div_one, zero_div, add_zero]
    rw [integral_Ioi_zero_rpow_mul_exp_neg_mul hs1 ha, mul_comm (a ^ (-(s + 1))),
      inv_mul_cancel_left₀ (Gamma_pos_of_pos hs1).ne']
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1
    ring

private lemma lerchPhi_add_one_of_pos {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    lerchPhi z s a = a ^ (-s) + z * lerchPhi z s (a + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  rw [lerchPhi_eq_integral hs ha hz, lerchPhi_eq_integral hs ha1 hz]
  have h1 : IntegrableOn (fun x : ℝ => x ^ (s - 1) * Real.exp (-(a * x))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs ha le_rfl
  have h2 : IntegrableOn
      (fun x : ℝ => z * (x ^ (s - 1) * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x))))
      (Ioi 0) :=
    (integrableOn_lerchPhiKernel hs ha1 hz).const_mul z
  have hint : ∫ x in Ioi (0 : ℝ),
        x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) =
      (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(a * x))) +
        z * ∫ x in Ioi (0 : ℝ),
          x ^ (s - 1) * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) := by
    rw [← integral_const_mul, ← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hden_pos : 0 < 1 - z * Real.exp (-x) :=
      lerchPhi_one_sub_mul_exp_pos hz (mem_Ioi.mp hx).le
    have hexp : Real.exp (-((a + 1) * x)) = Real.exp (-(a * x)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp [hden_pos.ne']
    ring
  rw [hint, integral_Ioi_zero_rpow_mul_exp_neg_mul hs ha, mul_add, mul_comm (a ^ (-s)),
    inv_mul_cancel_left₀ (Gamma_pos_of_pos hs).ne']
  ring

/-- Parameter-shift identity in `a`: `Φ(z, s, a) = a ^ (-s) + z * Φ(z, s, a + 1)` for `-1 < s`,
`0 < a`, and `z < 1`. -/
theorem lerchPhi_add_one {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : z < 1) :
    lerchPhi z s a = a ^ (-s) + z * lerchPhi z s (a + 1) := by
  by_cases hs0 : 0 < s
  · exact lerchPhi_add_one_of_pos hs0 ha hz
  · have hs1 : 0 < s + 1 := by linarith
    have ha1 : 0 < a + 1 := by linarith
    have ha2 : 0 < a + 2 := by linarith
    rw [lerchPhi_eq_add_one hs ha hz, lerchPhi_eq_add_one hs ha1 hz,
      lerchPhi_add_one_of_pos hs1 ha hz, lerchPhi_eq_integral hs1 ha1 hz]
    simp only [add_sub_cancel_right]
    have h1 : IntegrableOn
        (fun x : ℝ => x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)))
        (Ioi 0) := by
      simpa only [add_sub_cancel_right] using integrableOn_lerchPhiKernel hs1 ha1 hz
    have h2 : IntegrableOn
        (fun x : ℝ => z * (x ^ s * Real.exp (-((a + 2) * x)) / (1 - z * Real.exp (-x)) ^ 2))
        (Ioi 0) :=
      ((integrableOn_lerchPhiKernelSq hs1 ha2 hz).congr_fun
        (fun x _ => by simp only [add_sub_cancel_right]) measurableSet_Ioi).const_mul z
    have hint : ∫ x in Ioi (0 : ℝ),
          x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2 =
        (∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x))) +
          z * ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-((a + 2) * x)) / (1 - z * Real.exp (-x)) ^ 2 := by
      rw [← integral_const_mul, ← integral_add h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hden_pos : 0 < 1 - z * Real.exp (-x) :=
        lerchPhi_one_sub_mul_exp_pos hz (mem_Ioi.mp hx).le
      have hexp : Real.exp (-((a + 2) * x)) = Real.exp (-((a + 1) * x)) * Real.exp (-x) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      field_simp [hden_pos.ne']
      ring
    have hapow : a * a ^ (-(s + 1)) = a ^ (-s) := by
      calc
        a * a ^ (-(s + 1)) = a ^ (1 : ℝ) * a ^ (-(s + 1)) := by rw [Real.rpow_one]
        _ = a ^ (1 + -(s + 1)) := (Real.rpow_add ha _ _).symm
        _ = a ^ (-s) := by ring_nf
    rw [hint]
    set I1 : ℝ := ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-((a + 1) * x)) / (1 - z * Real.exp (-x))
    set I2 : ℝ := ∫ x in Ioi (0 : ℝ),
      x ^ s * Real.exp (-((a + 2) * x)) / (1 - z * Real.exp (-x)) ^ 2
    have ha2_eq : a + 1 + 1 = a + 2 := by ring
    rw [ha2_eq]
    change a * (a ^ (-(s + 1)) + z * ((Real.Gamma (s + 1))⁻¹ * I1)) +
        z / Real.Gamma (s + 1) * (I1 + z * I2) =
      a ^ (-s) + z * ((a + 1) * ((Real.Gamma (s + 1))⁻¹ * I1) + z / Real.Gamma (s + 1) * I2)
    rw [← hapow]
    ring

/-! ### Dirichlet series on the open unit interval -/

private lemma lerchPhi_sum_rem {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : z < 1) :
    ∀ n : ℕ, lerchPhi z s a =
      (∑ k ∈ Finset.range n, z ^ k / ((k : ℝ) + a) ^ s) +
        z ^ n * lerchPhi z s ((n : ℝ) + a) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have han : 0 < (n : ℝ) + a := by positivity
    rw [ih, Finset.sum_range_succ, lerchPhi_add_one hs han hz]
    have hcast : ((n + 1 : ℕ) : ℝ) + a = (n : ℝ) + a + 1 := by
      push_cast
      ring
    rw [hcast, Real.rpow_neg han.le]
    ring

private lemma lerchPhi_bdd_shift {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : z < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖lerchPhi z s ((n : ℝ) + a)‖ ≤ C * ((n : ℝ) + a + 1) := by
  set c := lerchDenomBound z
  have hc : 0 < c := lerchDenomBound_pos hz
  by_cases hs0 : 0 < s
  · refine ⟨c⁻¹ * a ^ (-s), fun n => ?_⟩
    have han : 0 < (n : ℝ) + a := by positivity
    rw [Real.norm_of_nonneg (lerchPhi_nonneg hs0 han hz), lerchPhi_eq_integral hs0 han hz]
    have hle : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(((n : ℝ) + a) * x)) /
          (1 - z * Real.exp (-x)) ≤
        c⁻¹ * (((n : ℝ) + a) ^ (-s) * Real.Gamma s) := by
      rw [← integral_Ioi_zero_rpow_mul_exp_neg_mul hs0 han, ← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_lerchPhiKernel hs0 han hz)
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs0 han le_rfl).const_mul c⁻¹)
        measurableSet_Ioi fun x hx => ?_
      have hden : c ≤ 1 - z * Real.exp (-x) :=
        lerchDenomBound_le_one_sub_mul_exp le_rfl (mem_Ioi.mp hx).le
      have hnonneg : 0 ≤ x ^ (s - 1) * Real.exp (-(((n : ℝ) + a) * x)) :=
        mul_nonneg (rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
      rw [div_eq_mul_inv, mul_comm c⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hden) hnonneg
    calc
      (Real.Gamma s)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(((n : ℝ) + a) * x)) /
            (1 - z * Real.exp (-x))
        ≤ (Real.Gamma s)⁻¹ * (c⁻¹ * (((n : ℝ) + a) ^ (-s) * Real.Gamma s)) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr (Real.Gamma_pos_of_pos hs0)).le
      _ = c⁻¹ * ((n : ℝ) + a) ^ (-s) := by
          field_simp [(Real.Gamma_pos_of_pos hs0).ne']
      _ ≤ c⁻¹ * a ^ (-s) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc).le
          rw [Real.rpow_neg han.le, Real.rpow_neg ha.le]
          exact inv_anti₀ (rpow_pos_of_pos ha s)
            (Real.rpow_le_rpow ha.le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs0.le)
      _ ≤ (c⁻¹ * a ^ (-s)) * ((n : ℝ) + a + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · have hs1 : 0 < s + 1 := by linarith
    refine ⟨c⁻¹ + |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1)), fun n => ?_⟩
    have han : 0 < (n : ℝ) + a := by positivity
    have han1 : 0 < (n : ℝ) + a + 1 := by linarith
    rw [lerchPhi_eq_add_one hs han hz]
    have hterm1 : ‖((n : ℝ) + a) * lerchPhi z (s + 1) ((n : ℝ) + a)‖ ≤
        c⁻¹ * ((n : ℝ) + a + 1) := by
      rw [norm_mul, Real.norm_of_nonneg han.le,
        Real.norm_of_nonneg (lerchPhi_nonneg hs1 han hz), lerchPhi_eq_integral hs1 han hz]
      have hle : ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-(((n : ℝ) + a) * x)) / (1 - z * Real.exp (-x)) ≤
          c⁻¹ * (((n : ℝ) + a) ^ (-(s + 1)) * Real.Gamma (s + 1)) := by
        rw [← integral_Ioi_zero_rpow_mul_exp_neg_mul hs1 han, ← integral_const_mul]
        refine setIntegral_mono_on
          ((integrableOn_lerchPhiKernel hs1 han hz).congr_fun
            (fun x _ => by simp only [add_sub_cancel_right]) measurableSet_Ioi)
          ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs1 han le_rfl).const_mul c⁻¹)
          measurableSet_Ioi fun x hx => ?_
        have hden : c ≤ 1 - z * Real.exp (-x) :=
          lerchDenomBound_le_one_sub_mul_exp le_rfl (mem_Ioi.mp hx).le
        have hnonneg : 0 ≤ x ^ ((s + 1) - 1) * Real.exp (-(((n : ℝ) + a) * x)) :=
          mul_nonneg (rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
        simp only [add_sub_cancel_right] at hnonneg ⊢
        rw [div_eq_mul_inv, mul_comm c⁻¹]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hden) hnonneg
      have hapow : ((n : ℝ) + a) * ((n : ℝ) + a) ^ (-(s + 1)) = ((n : ℝ) + a) ^ (-s) := by
        calc
          ((n : ℝ) + a) * ((n : ℝ) + a) ^ (-(s + 1))
            = ((n : ℝ) + a) ^ (1 : ℝ) * ((n : ℝ) + a) ^ (-(s + 1)) := by rw [Real.rpow_one]
          _ = ((n : ℝ) + a) ^ (1 + -(s + 1)) := (Real.rpow_add han _ _).symm
          _ = ((n : ℝ) + a) ^ (-s) := by ring_nf
      simp only [add_sub_cancel_right]
      have hle' : (Real.Gamma (s + 1))⁻¹ *
            ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a) * x)) / (1 - z * Real.exp (-x)) ≤
          (Real.Gamma (s + 1))⁻¹ * (c⁻¹ * (((n : ℝ) + a) ^ (-(s + 1)) * Real.Gamma (s + 1))) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr (Real.Gamma_pos_of_pos hs1)).le
      calc
        ((n : ℝ) + a) * ((Real.Gamma (s + 1))⁻¹ *
            ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a) * x)) /
              (1 - z * Real.exp (-x)))
          ≤ ((n : ℝ) + a) * ((Real.Gamma (s + 1))⁻¹ *
              (c⁻¹ * (((n : ℝ) + a) ^ (-(s + 1)) * Real.Gamma (s + 1)))) :=
            mul_le_mul_of_nonneg_left hle' han.le
        _ = c⁻¹ * (((n : ℝ) + a) * ((n : ℝ) + a) ^ (-(s + 1))) := by
            field_simp [(Real.Gamma_pos_of_pos hs1).ne']
        _ = c⁻¹ * ((n : ℝ) + a) ^ (-s) := by rw [hapow]
        _ ≤ c⁻¹ * ((n : ℝ) + a + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc).le
            calc
              ((n : ℝ) + a) ^ (-s) ≤ ((n : ℝ) + a + 1) ^ (-s) :=
                Real.rpow_le_rpow han.le (by linarith) (by linarith)
              _ ≤ ((n : ℝ) + a + 1) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
              _ = (n : ℝ) + a + 1 := Real.rpow_one _
    have hterm2 : ‖z / Real.Gamma (s + 1) *
          ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) /
            (1 - z * Real.exp (-x)) ^ 2‖ ≤
        |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1)) * ((n : ℝ) + a + 1) := by
      have hint_nonneg : 0 ≤ ∫ x in Ioi (0 : ℝ),
          x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2 := by
        refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
        exact div_nonneg (mul_nonneg (rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le)
          (sq_nonneg _)
      have hle : ∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) / (1 - z * Real.exp (-x)) ^ 2 ≤
          (c ^ 2)⁻¹ * (((n : ℝ) + a + 1) ^ (-(s + 1)) * Real.Gamma (s + 1)) := by
        rw [← integral_Ioi_zero_rpow_mul_exp_neg_mul hs1 han1, ← integral_const_mul]
        refine setIntegral_mono_on
          ((integrableOn_lerchPhiKernelSq hs1 han1 hz).congr_fun
            (fun x _ => by simp only [add_sub_cancel_right]) measurableSet_Ioi)
          ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs1 han1 le_rfl).const_mul (c ^ 2)⁻¹)
          measurableSet_Ioi fun x hx => ?_
        have hden : c ≤ 1 - z * Real.exp (-x) :=
          lerchDenomBound_le_one_sub_mul_exp le_rfl (mem_Ioi.mp hx).le
        have hden2 : c ^ 2 ≤ (1 - z * Real.exp (-x)) ^ 2 := by gcongr
        have hnonneg : 0 ≤ x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) :=
          mul_nonneg (rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
        simp only [add_sub_cancel_right]
        rw [div_eq_mul_inv, mul_comm (c ^ 2)⁻¹]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hc) hden2) hnonneg
      rw [norm_mul, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hs1).le, Real.norm_of_nonneg hint_nonneg]
      calc
        |z| / Real.Gamma (s + 1) *
            ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) /
              (1 - z * Real.exp (-x)) ^ 2
          ≤ |z| / Real.Gamma (s + 1) *
              ((c ^ 2)⁻¹ * (((n : ℝ) + a + 1) ^ (-(s + 1)) * Real.Gamma (s + 1))) :=
            mul_le_mul_of_nonneg_left hle
              (div_nonneg (abs_nonneg z) (Real.Gamma_pos_of_pos hs1).le)
        _ = |z| * (c ^ 2)⁻¹ * ((n : ℝ) + a + 1) ^ (-(s + 1)) := by
            field_simp [(Real.Gamma_pos_of_pos hs1).ne']
        _ ≤ |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (abs_nonneg z) (inv_pos.mpr (sq_pos_of_pos hc)).le)
            rw [Real.rpow_neg han1.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (rpow_pos_of_pos (by linarith) (s + 1))
              (Real.rpow_le_rpow (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs1.le)
        _ ≤ |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1)) * ((n : ℝ) + a + 1) :=
            le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      ‖((n : ℝ) + a) * lerchPhi z (s + 1) ((n : ℝ) + a) +
          z / Real.Gamma (s + 1) *
            ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) /
              (1 - z * Real.exp (-x)) ^ 2‖
        ≤ ‖((n : ℝ) + a) * lerchPhi z (s + 1) ((n : ℝ) + a)‖ +
            ‖z / Real.Gamma (s + 1) *
              ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(((n : ℝ) + a + 1) * x)) /
                (1 - z * Real.exp (-x)) ^ 2‖ := norm_add_le _ _
      _ ≤ c⁻¹ * ((n : ℝ) + a + 1) +
            |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1)) * ((n : ℝ) + a + 1) :=
          add_le_add hterm1 hterm2
      _ = (c⁻¹ + |z| * (c ^ 2)⁻¹ * (a + 1) ^ (-(s + 1))) * ((n : ℝ) + a + 1) := by ring

private lemma summable_norm_lerchPhi_terms {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : |z| < 1) :
    Summable fun n : ℕ => ‖z ^ n / ((n : ℝ) + a) ^ s‖ := by
  by_cases hs0 : 0 ≤ s
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (a ^ (-s)))
    have han : 0 < (n : ℝ) + a := by positivity
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg han.le _),
      div_eq_mul_inv, ← Real.rpow_neg han.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg z) n)
    rw [Real.rpow_neg han.le, Real.rpow_neg ha.le]
    exact inv_anti₀ (rpow_pos_of_pos ha s)
      (Real.rpow_le_rpow ha.le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs0)
  · push Not at hs0
    have hpow1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * |z| ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hz)
    have hpow0 : Summable fun n : ℕ => |z| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg z) hz
    have hdom : Summable fun n : ℕ =>
        (a ^ (-s) + (1 + a)) * ((n : ℝ) * |z| ^ n + |z| ^ n) := by
      simpa [mul_add, add_mul] using ((hpow1.add hpow0).mul_left (a ^ (-s) + (1 + a)))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    have han : 0 < (n : ℝ) + a := by positivity
    have hrpow : ((n : ℝ) + a) ^ (-s) ≤ a ^ (-s) + (1 + a) * ((n : ℝ) + 1) := by
      by_cases h1 : (n : ℝ) + a ≤ 1
      · have hle : ((n : ℝ) + a) ^ (-s) ≤ 1 ^ (-s) :=
          Real.rpow_le_rpow han.le h1 (neg_pos.mpr hs0).le
        rw [Real.one_rpow] at hle
        have hpos1 : 0 ≤ a ^ (-s) := rpow_nonneg ha.le _
        have hpos2 : 0 ≤ (1 + a) * (n : ℝ) := by positivity
        linarith
      · push Not at h1
        have hle : ((n : ℝ) + a) ^ (-s) ≤ ((n : ℝ) + a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
        rw [Real.rpow_one] at hle
        have hpos1 : 0 ≤ a ^ (-s) := rpow_nonneg ha.le _
        have hna : (n : ℝ) + a ≤ (1 + a) * ((n : ℝ) + 1) := by
          have ha_nonneg : 0 ≤ a := ha.le
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        linarith
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg han.le _),
      div_eq_mul_inv, ← Real.rpow_neg han.le]
    calc
      |z| ^ n * ((n : ℝ) + a) ^ (-s)
        ≤ |z| ^ n * (a ^ (-s) + (1 + a) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrpow (pow_nonneg (abs_nonneg z) n)
      _ ≤ |z| ^ n * ((a ^ (-s) + (1 + a)) * ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg z) n)
          have hpos1 : 0 ≤ a ^ (-s) := rpow_nonneg ha.le _
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
      _ = (a ^ (-s) + (1 + a)) * ((n : ℝ) * |z| ^ n + |z| ^ n) := by ring

/-- Dirichlet series representation of `Real.lerchPhi` on the open unit interval `|z| < 1`. -/
theorem hasSum_lerchPhi {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : |z| < 1) :
    HasSum (fun n : ℕ => z ^ n / ((n : ℝ) + a) ^ s) (lerchPhi z s a) := by
  have hz1 : z < 1 := (le_abs_self z).trans_lt hz
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_lerchPhi_terms hs ha hz)]
  obtain ⟨C, hC⟩ := lerchPhi_bdd_shift hs ha hz1
  have hrem : Tendsto (fun n : ℕ => z ^ n * lerchPhi z s ((n : ℝ) + a)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ => |z| ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz
    have hs1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * |z| ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hz)
    have hpow1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * |z| ^ n) atTop (𝓝 0) :=
      hs1.tendsto_atTop_zero
    have hdom : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ 1 * |z| ^ n + (a + 1) * |z| ^ n))
        atTop (𝓝 0) := by
      simpa using (hpow1.add (hpow0.const_mul (a + 1))).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdom
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    calc
      |z| ^ n * ‖lerchPhi z s ((n : ℝ) + a)‖
        ≤ |z| ^ n * (C * ((n : ℝ) + a + 1)) :=
          mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (abs_nonneg z) n)
      _ = C * ((n : ℝ) ^ 1 * |z| ^ n + (a + 1) * |z| ^ n) := by ring
  have hsum : Tendsto
      (fun n : ℕ => lerchPhi z s a - z ^ n * lerchPhi z s ((n : ℝ) + a))
      atTop (𝓝 (lerchPhi z s a)) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hsum.congr fun n => ?_
  rw [lerchPhi_sum_rem hs ha hz1 n, add_sub_cancel_right]

/-- `tsum` form of the Dirichlet series representation of `Real.lerchPhi` on `|z| < 1`. -/
theorem tsum_eq_lerchPhi {z s a : ℝ} (hs : -1 < s) (ha : 0 < a) (hz : |z| < 1) :
    (∑' n : ℕ, z ^ n / ((n : ℝ) + a) ^ s) = lerchPhi z s a :=
  (hasSum_lerchPhi hs ha hz).tsum_eq

/-! ### Partial and composite derivatives -/

/-- Joint Fréchet differentiability of `(z, a) ↦ Φ(z, s, a)` on `{(z, a) | z < 1 ∧ 0 < a}`
for `0 < s`. -/
theorem hasFDerivAt_lerchPhi {z₀ s a₀ : ℝ} (hs : 0 < s) (ha₀ : 0 < a₀) (hz₀ : z₀ < 1) :
    HasFDerivAt (fun p : ℝ × ℝ => lerchPhi p.1 s p.2)
      ((Real.Gamma s)⁻¹ •
        ((∫ x in Ioi (0 : ℝ),
            x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ -
        (∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ))
      (z₀, a₀) := by
  have hz₁ : (1 + z₀) / 2 < 1 := by linarith
  have ha₁ : 0 < a₀ / 2 := by linarith
  set z₁ : ℝ := (1 + z₀) / 2
  set a₁ : ℝ := a₀ / 2
  have hε : 0 < min ((1 - z₀) / 2) (a₀ / 2) := lt_min (by linarith) (by linarith)
  set ε : ℝ := min ((1 - z₀) / 2) (a₀ / 2)
  set c₁ : ℝ := lerchDenomBound z₁
  have hc₁ : 0 < c₁ := lerchDenomBound_pos hz₁
  have hball_mem : ∀ {p : ℝ × ℝ}, p ∈ Metric.ball (z₀, a₀) ε → p.1 < z₁ ∧ a₁ < p.2 := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    have hpz : |p.1 - z₀| < (1 - z₀) / 2 := hp.1.trans_le (min_le_left _ _)
    have hpa : |p.2 - a₀| < a₀ / 2 := hp.2.trans_le (min_le_right _ _)
    dsimp only [z₁, a₁]
    exact ⟨by linarith [(abs_lt.mp hpz).2], by linarith [(abs_lt.mp hpa).1]⟩
  set F : (ℝ × ℝ) → ℝ → ℝ := fun p x =>
    x ^ (s - 1) * Real.exp (-(p.2 * x)) / (1 - p.1 * Real.exp (-x))
  set F' : (ℝ × ℝ) → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p x =>
    (x ^ (s - 1) * Real.exp (-((p.2 + 1) * x)) / (1 - p.1 * Real.exp (-x)) ^ 2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ -
    (x ^ s * Real.exp (-(p.2 * x)) / (1 - p.1 * Real.exp (-x))) •
      ContinuousLinearMap.snd ℝ ℝ ℝ
  set bound : ℝ → ℝ := fun x =>
    (c₁ ^ 2)⁻¹ * (x ^ (s - 1) * Real.exp (-((a₁ + 1) * x))) +
      c₁⁻¹ * (x ^ ((s + 1) - 1) * Real.exp (-(a₁ * x)))
  have hF_meas : ∀ᶠ p in 𝓝 (z₀, a₀),
      AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun p => (measurable_lerchPhiKernel p.1 s p.2).aestronglyMeasurable
  have hF_int : Integrable (F (z₀, a₀)) (volume.restrict (Ioi 0)) :=
    integrableOn_lerchPhiKernel hs ha₀ hz₀
  have hF'_meas : AEStronglyMeasurable (F' (z₀, a₀)) (volume.restrict (Ioi 0)) := by
    have hm1 : Measurable fun x : ℝ =>
        (x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (by fun_prop : Measurable fun x : ℝ =>
        x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2).smul_const _
    have hm2 : Measurable fun x : ℝ =>
        (x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (by fun_prop : Measurable fun x : ℝ =>
        x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))).smul_const _
    exact (hm1.sub hm2).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs (by linarith) le_rfl).const_mul _).add
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by linarith) ha₁ le_rfl).const_mul _)
  have h_bound : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ∀ p ∈ Metric.ball (z₀, a₀) ε, ‖F' p x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx p hp
    have hx0 : 0 < x := mem_Ioi.mp hx
    obtain ⟨hpz, hpa⟩ := hball_mem hp
    have hden : c₁ ≤ 1 - p.1 * Real.exp (-x) :=
      lerchDenomBound_le_one_sub_mul_exp hpz.le hx0.le
    have hden_pos : 0 < 1 - p.1 * Real.exp (-x) := hc₁.trans_le hden
    have hden2 : c₁ ^ 2 ≤ (1 - p.1 * Real.exp (-x)) ^ 2 := by gcongr
    have hexp1 : Real.exp (-((p.2 + 1) * x)) ≤ Real.exp (-((a₁ + 1) * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-(p.2 * x)) ≤ Real.exp (-(a₁ * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht1 : ‖(x ^ (s - 1) * Real.exp (-((p.2 + 1) * x)) / (1 - p.1 * Real.exp (-x)) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤
        (c₁ ^ 2)⁻¹ * (x ^ (s - 1) * Real.exp (-((a₁ + 1) * x))) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (rpow_nonneg hx0.le _) (Real.exp_pos _).le) (sq_nonneg _))]
      calc
        x ^ (s - 1) * Real.exp (-((p.2 + 1) * x)) / (1 - p.1 * Real.exp (-x)) ^ 2 *
            ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
          ≤ x ^ (s - 1) * Real.exp (-((a₁ + 1) * x)) / (c₁ ^ 2) * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
        _ = (c₁ ^ 2)⁻¹ * (x ^ (s - 1) * Real.exp (-((a₁ + 1) * x))) := by ring
    have ht2 : ‖(x ^ s * Real.exp (-(p.2 * x)) / (1 - p.1 * Real.exp (-x))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        c₁⁻¹ * (x ^ ((s + 1) - 1) * Real.exp (-(a₁ * x))) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (rpow_nonneg hx0.le _) (Real.exp_pos _).le) hden_pos.le)]
      calc
        x ^ s * Real.exp (-(p.2 * x)) / (1 - p.1 * Real.exp (-x)) *
            ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ x ^ s * Real.exp (-(a₁ * x)) / c₁ * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
        _ = c₁⁻¹ * (x ^ ((s + 1) - 1) * Real.exp (-(a₁ * x))) := by
            simp only [add_sub_cancel_right]
            ring
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have h_diff : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ∀ p ∈ Metric.ball (z₀, a₀) ε, HasFDerivAt (F · x) (F' p x) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx p hp
    have hx0 : 0 < x := mem_Ioi.mp hx
    obtain ⟨hpz, _⟩ := hball_mem hp
    have hden_pos : 0 < 1 - p.1 * Real.exp (-x) :=
      (lerchDenomBound_pos hz₁).trans_le (lerchDenomBound_le_one_sub_mul_exp hpz.le hx0.le)
    have hnum : HasFDerivAt (fun q : ℝ × ℝ => x ^ (s - 1) * Real.exp (-(q.2 * x)))
        ((-(x ^ s * Real.exp (-(p.2 * x)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => -(q.2 * x))
          ((-x) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const x).neg.congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp [smul_eq_mul])
      have hexp_d : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (-(q.2 * x)))
          ((Real.exp (-(p.2 * x)) * (-x)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        refine ((Real.hasDerivAt_exp (-(p.2 * x))).comp_hasFDerivAt p h1).congr_fderiv
          (ContinuousLinearMap.ext fun q => ?_)
        simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      refine (hexp_d.const_smul (x ^ (s - 1))).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      have hrp : x ^ (s - 1) * x = x ^ s := by
        rw [Real.rpow_sub_one hx0.ne']
        field_simp [hx0.ne']
      calc
        x ^ (s - 1) * (Real.exp (-(p.2 * x)) * (-x) * q.2)
          = -((x ^ (s - 1) * x) * Real.exp (-(p.2 * x))) * q.2 := by ring
        _ = (-(x ^ s * Real.exp (-(p.2 * x)))) * q.2 := by rw [hrp]
    have hden : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1 * Real.exp (-x))
        ((-Real.exp (-x)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.exp (-x))
          ((Real.exp (-x)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const (Real.exp (-x))).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp [smul_eq_mul, mul_comm])
      exact ((hasFDerivAt_const (1 : ℝ) p).sub h1).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp [smul_eq_mul])
    have hden_inv : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1 * Real.exp (-x))⁻¹)
        ((Real.exp (-x) / (1 - p.1 * Real.exp (-x)) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      refine ((hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt p hden).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
    refine (hnum.mul hden_inv).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp only [F', sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hexp : Real.exp (-((p.2 + 1) * x)) = Real.exp (-(p.2 * x)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp [hden_pos.ne']
    ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds (z₀, a₀) hε) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint_split :
      (∫ x in Ioi (0 : ℝ), F' (z₀, a₀) x) =
        (∫ x in Ioi (0 : ℝ),
            x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ -
        (∫ x in Ioi (0 : ℝ),
            x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have hs1 : 0 < s + 1 := by linarith
    have hi1 : IntegrableOn
        (fun x : ℝ => x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2)
        (Ioi 0) :=
      integrableOn_lerchPhiKernelSq hs (by linarith) hz₀
    have hi2 : IntegrableOn
        (fun x : ℝ => x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x)))
        (Ioi 0) :=
      (integrableOn_lerchPhiKernel hs1 ha₀ hz₀).congr_fun
        (fun x _ => by simp only [add_sub_cancel_right]) measurableSet_Ioi
    have h1 : Integrable (fun x : ℝ =>
        (x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) (volume.restrict (Ioi 0)) :=
      hi1.smul_const _
    have h2 : Integrable (fun x : ℝ =>
        (x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (volume.restrict (Ioi 0)) :=
      hi2.smul_const _
    have hsub : (∫ x in Ioi (0 : ℝ), F' (z₀, a₀) x) =
        (∫ x in Ioi (0 : ℝ),
            (x ^ (s - 1) * Real.exp (-((a₀ + 1) * x)) / (1 - z₀ * Real.exp (-x)) ^ 2) •
              ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (∫ x in Ioi (0 : ℝ),
            (x ^ s * Real.exp (-(a₀ * x)) / (1 - z₀ * Real.exp (-x))) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      integral_sub h1 h2
    rw [hsub, integral_smul_const, integral_smul_const]
  rw [hint_split] at hfderiv
  have hcongr : (fun p : ℝ × ℝ => lerchPhi p.1 s p.2) =ᶠ[𝓝 (z₀, a₀)]
      fun p : ℝ × ℝ => (Real.Gamma s)⁻¹ * ∫ x in Ioi (0 : ℝ), F p x := by
    filter_upwards [Metric.ball_mem_nhds (z₀, a₀) hε] with p hp
    obtain ⟨hpz, hpa⟩ := hball_mem hp
    exact lerchPhi_eq_integral hs (ha₁.trans hpa) (hpz.trans hz₁)
  exact (hfderiv.const_smul (Real.Gamma s)⁻¹).congr_of_eventuallyEq hcongr

/-- Partial derivative of `Real.lerchPhi` with respect to the third argument `a`:
`∂_a Φ(z, s, a) = -s * Φ(z, s + 1, a)`. -/
theorem hasDerivAt_lerchPhi_thd {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) :
    HasDerivAt (fun α => lerchPhi z s α) (-s * lerchPhi z (s + 1) a) a := by
  have hcomp : HasDerivAt (fun α : ℝ => (z, α)) (0, 1) a :=
    (hasDerivAt_const a z).prodMk (hasDerivAt_id a)
  refine ((hasFDerivAt_lerchPhi hs ha hz).comp_hasDerivAt a hcomp).congr_deriv ?_
  simp only [smul_apply, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, mul_one, zero_sub]
  rw [lerchPhi_eq_integral (by linarith) ha hz, Real.Gamma_add_one hs.ne']
  simp only [add_sub_cancel_right]
  have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

/-- Composite chain-rule derivative of `t ↦ Φ(ζ t, s, α t)` for `0 < s`, `0 < α t`,
`ζ t < 1`, and `ζ t ≠ 0`. -/
theorem hasDerivAt_lerchPhi_comp {ζ α : ℝ → ℝ} {ζ' α' t s : ℝ}
    (hs : 0 < s) (hα : 0 < α t) (hζ : ζ t < 1) (hζ0 : ζ t ≠ 0)
    (hdζ : HasDerivAt ζ ζ' t) (hdα : HasDerivAt α α' t) :
    HasDerivAt (fun u => lerchPhi (ζ u) s (α u))
      (((lerchPhi (ζ t) (s - 1) (α t) - α t * lerchPhi (ζ t) s (α t)) / ζ t) * ζ' -
        s * lerchPhi (ζ t) (s + 1) (α t) * α')
      t := by
  have hcomp : HasDerivAt (fun u : ℝ => (ζ u, α u)) (ζ', α') t := hdζ.prodMk hdα
  refine ((hasFDerivAt_lerchPhi hs hα hζ).comp_hasDerivAt t hcomp).congr_deriv ?_
  simp only [smul_apply, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have hshift := lerchPhi_eq_add_one (by linarith : -1 < s - 1) hα hζ
  simp only [sub_add_cancel] at hshift
  have hint2 := lerchPhi_eq_integral (by linarith : 0 < s + 1) hα hζ
  rw [hshift, hint2, Real.Gamma_add_one hs.ne']
  simp only [add_sub_cancel_right]
  have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp
  ring

/-- Partial derivative of `Real.lerchPhi` with respect to the first argument `z` (for `z ≠ 0`):
`∂_z Φ(z, s, a) = (Φ(z, s - 1, a) - a * Φ(z, s, a)) / z`. -/
theorem hasDerivAt_lerchPhi_fst {z s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : z < 1) (hz0 : z ≠ 0) :
    HasDerivAt (fun w => lerchPhi w s a)
      ((lerchPhi z (s - 1) a - a * lerchPhi z s a) / z) z := by
  simpa using hasDerivAt_lerchPhi_comp hs ha hz hz0 (hasDerivAt_id z) (hasDerivAt_const z a)

/-! ### Concrete evaluation and positivity witnesses -/

/-- Concrete evaluation at `z = 0, s = 1, a = 2`: `Φ(0, 1, 2) = 2⁻¹`. -/
theorem lerchPhi_zero_one_two : lerchPhi 0 1 2 = 2⁻¹ := by
  rw [lerchPhi_zero_left (by norm_num) (by norm_num)]
  norm_num

/-- Concrete evaluation at `z = 1/2, s = 0, a = 1`: `Φ(1/2, 0, 1) = 2`. -/
theorem lerchPhi_half_zero_one : lerchPhi (1 / 2) 0 1 = 2 := by
  rw [lerchPhi_zero (by norm_num) (by norm_num)]
  norm_num

/-- Concrete positivity witness at negative `z = -1`, `s = 1`, `a = 1`: `0 < Φ(-1, 1, 1)`. -/
theorem lerchPhi_neg_one_one_one_pos : 0 < lerchPhi (-1) 1 1 :=
  lerchPhi_pos (by norm_num) (by norm_num) (by norm_num)

end Real
