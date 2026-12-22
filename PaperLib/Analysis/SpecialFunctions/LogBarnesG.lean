/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The Holomorphic Logarithm of the Barnes $G$-Function and Reflection Formulas

This module constructs the normalized holomorphic logarithm `Complex.logBarnesG` of the entire
complex Barnes $G$-function `AutomorphicForm.barnesG` on `Complex.slitPlane`
($\mathbb{C} \setminus (-\infty, 0]$), normalized by `logBarnesG 1 = 0`, together with its core
analytic theory, shift recurrence, Schwarz reflection, and the Kuznetsov/Euler--Barnes reflection
formulas for both `TauCeti.logGamma` and `Complex.logBarnesG`.

## Main declarations

* `Complex.logBarnesG`: the normalized holomorphic logarithm of `AutomorphicForm.barnesG` on
  `Complex.slitPlane`, vanishing at `1`.
* `Complex.differentiableOn_logBarnesG`, `Complex.analyticOnNhd_logBarnesG`,
  `Complex.exp_logBarnesG`, `Complex.logBarnesG_one`, `Complex.logBarnesG_two`,
  `Complex.eqOn_logBarnesG`, `Complex.logBarnesG_ofReal`, `Complex.logBarnesG_re`:
  holomorphy, analyticity, exponential inverse, normalizations, uniqueness, positive-real
  compatibility, and norm-logarithm identity.
* `Complex.hasDerivAt_logBarnesG`, `Complex.deriv_logBarnesG`, `Complex.logBarnesG_add_one`:
  complex derivative in terms of `Complex.digamma` and the slit-plane shift recurrence
  $\log G(z + 1) = \log G(z) + \log \Gamma(z)$.
* `Complex.logBarnesG_conj`: Schwarz reflection symmetry of `Complex.logBarnesG` on
  `Complex.slitPlane`.
* `Complex.logGamma_reflection_of_im_pos`, `Complex.logGamma_reflection_of_Ioo`: Euler reflection
  formula for `TauCeti.logGamma` on the upper half-plane and on $(0, 1)$.
* `Complex.logBarnesG_reflection_of_im_pos`, `Complex.logBarnesG_reflection_of_Ioo`:
  Barnes/Kuznetsov reflection formula for `Complex.logBarnesG` on the upper half-plane and on
  $(0, 1)$ involving `TauCeti.Polylog.polylog 2`.

## References

* Alexey Kuznetsov, *Computing the Barnes $G$-function and the gamma function in the entire
  complex plane*, arXiv:2109.12061 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Set Topology
open scoped Real

namespace Complex

/-! ### Construction and core analytic API of `Complex.logBarnesG` -/

private lemma nonpole_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  rintro rfl
  have hneg := (Complex.neg_ofReal_mem_slitPlane (x := (m : ℝ))).mp (by simpa using hz)
  exact (Nat.cast_nonneg (α := ℝ) m).not_gt hneg

private lemma barnesG_ne_zero_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    AutomorphicForm.barnesG z ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (AutomorphicForm.barnesG_eq_zero_iff z).mp h0
  exact nonpole_of_mem_slitPlane hz n hn

private lemma gamma_ne_zero_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero (nonpole_of_mem_slitPlane hz)

private theorem exists_normalized_logBarnesG :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
      EqOn (Complex.exp ∘ L) AutomorphicForm.barnesG slitPlane ∧ L 1 = 0 := by
  have hsc : IsSimplyConnected slitPlane := by
    let : ContractibleSpace slitPlane :=
      starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_slitPlane
    AutomorphicForm.differentiable_barnesG.differentiableOn
    (by rintro ⟨z, hz, h0⟩; exact barnesG_ne_zero_of_mem_slitPlane hz h0)
  have hone_val : AutomorphicForm.barnesG (1 : ℂ) = 1 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Real.ofReal_barnesG, Real.barnesG_one,
      Complex.ofReal_one]
  have hone : Complex.exp (L 1) = 1 := by
    simpa [hone_val] using he one_mem_slitPlane
  refine ⟨fun z ↦ L z - L 1, hL.sub_const _, fun z hz ↦ ?_, sub_self _⟩
  simpa [Complex.exp_sub, hone] using he hz

/-- The normalized holomorphic logarithm of `AutomorphicForm.barnesG` on `Complex.slitPlane`,
normalized by `logBarnesG 1 = 0`. Values outside `Complex.slitPlane` are unspecified. -/
noncomputable def logBarnesG : ℂ → ℂ := Classical.choose exists_normalized_logBarnesG

/-- `Complex.logBarnesG` is complex differentiable on `Complex.slitPlane`. -/
theorem differentiableOn_logBarnesG : DifferentiableOn ℂ logBarnesG Complex.slitPlane :=
  (Classical.choose_spec exists_normalized_logBarnesG).1

/-- `Complex.logBarnesG` is analytic at every point of `Complex.slitPlane`. -/
theorem analyticOnNhd_logBarnesG : AnalyticOnNhd ℂ logBarnesG Complex.slitPlane :=
  differentiableOn_logBarnesG.analyticOnNhd isOpen_slitPlane

/-- Exponentiating `Complex.logBarnesG` recovers `AutomorphicForm.barnesG` on
`Complex.slitPlane`. -/
@[simp]
theorem exp_logBarnesG {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.exp (logBarnesG z) = AutomorphicForm.barnesG z :=
  (Classical.choose_spec exists_normalized_logBarnesG).2.1 hz

/-- Normalization of `Complex.logBarnesG` at `1`. -/
@[simp]
theorem logBarnesG_one : logBarnesG 1 = 0 :=
  (Classical.choose_spec exists_normalized_logBarnesG).2.2

/-- Uniqueness of the normalized holomorphic logarithm of `AutomorphicForm.barnesG` on
`Complex.slitPlane` vanishing at `1`. -/
theorem eqOn_logBarnesG {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L Complex.slitPlane)
    (he : ∀ z ∈ Complex.slitPlane, Complex.exp (L z) = AutomorphicForm.barnesG z) (h1 : L 1 = 0) :
    Set.EqOn L logBarnesG Complex.slitPlane :=
  hL.continuousOn.eqOn_of_eqOn_exp_comp differentiableOn_logBarnesG.continuousOn
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    (fun z hz ↦ (he z hz).trans (exp_logBarnesG hz).symm)
    one_mem_slitPlane (h1.trans logBarnesG_one.symm)

/-- On the positive real axis, `Complex.logBarnesG` agrees with `Real.log (Real.barnesG x)`. -/
@[simp]
theorem logBarnesG_ofReal {x : ℝ} (hx : 0 < x) :
    logBarnesG (x : ℂ) = (Real.log (Real.barnesG x) : ℂ) := by
  let d : ℝ → ℂ := fun t ↦ logBarnesG (t : ℂ) - (Real.log (Real.barnesG t) : ℂ)
  have hc : ContinuousOn d (Ioi 0) := by
    refine (differentiableOn_logBarnesG.continuousOn.comp continuous_ofReal.continuousOn
      (fun t ht ↦ ofReal_mem_slitPlane.mpr ht)).sub ?_
    exact continuous_ofReal.comp_continuousOn
      (Real.continuous_barnesG.continuousOn.log fun t ht ↦ (Real.barnesG_pos ht).ne')
  have he : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (d t) = 1 := by
    intro t ht
    have hpos : 0 < Real.barnesG t := Real.barnesG_pos ht
    simp only [d, Complex.exp_sub, exp_logBarnesG (ofReal_mem_slitPlane.mpr ht),
      ← Real.ofReal_barnesG, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_self (ofReal_ne_zero.mpr hpos.ne')]
  have hd : d x = d 1 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ioi.image d hc)
      (by rintro _ ⟨t, ht, rfl⟩; exact he t ht) ⟨x, hx, rfl⟩ ⟨1, zero_lt_one, rfl⟩
  have hd1 : d 1 = 0 := by simp [d]
  exact sub_eq_zero.mp (hd.trans hd1)

/-- Normalization of `Complex.logBarnesG` at `2`. -/
@[simp]
theorem logBarnesG_two : logBarnesG 2 = 0 := by
  simpa using logBarnesG_ofReal (x := 2) (by norm_num)

/-- The real part of `Complex.logBarnesG z` equals `Real.log ‖AutomorphicForm.barnesG z‖` on
`Complex.slitPlane`. -/
theorem logBarnesG_re {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (logBarnesG z).re = Real.log ‖AutomorphicForm.barnesG z‖ := by
  rw [← exp_logBarnesG hz, Complex.norm_exp, Real.log_exp]

/-- Complex derivative of `Complex.logBarnesG` on `Complex.slitPlane`:
$\frac{d}{dz}\log G(z) = \frac{\log(2\pi)}{2} - \frac{1}{2} - (z - 1) + (z - 1)\psi(z)$. -/
theorem deriv_logBarnesG {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv logBarnesG z =
      Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (z - 1) + (z - 1) * Complex.digamma z := by
  have hld : deriv logBarnesG z = logDeriv AutomorphicForm.barnesG z :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_slitPlane differentiableOn_logBarnesG
      (fun _ hw ↦ exp_logBarnesG hw) hz
  have hcomp : AutomorphicForm.barnesG = fun w : ℂ ↦ AutomorphicForm.barnesGPlusOne (w - 1) :=
    funext AutomorphicForm.barnesG_def
  have hz1 : ∀ k : ℕ, z - 1 ≠ -((k : ℂ) + 1) := fun k hk ↦
    nonpole_of_mem_slitPlane hz k (by linear_combination hk)
  rw [hld, hcomp, logDeriv_fun_comp (f := AutomorphicForm.barnesGPlusOne) (g := fun w : ℂ ↦ w - 1)
    (AutomorphicForm.differentiable_barnesGPlusOne (z - 1))
    (differentiableAt_fun_id.sub_const 1)]
  simp only [deriv_sub_const, deriv_id'', mul_one]
  rw [AutomorphicForm.logDeriv_barnesGPlusOne hz1, sub_add_cancel]

/-- Pointwise `HasDerivAt` statement for `Complex.logBarnesG` on `Complex.slitPlane`. -/
theorem hasDerivAt_logBarnesG {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt logBarnesG
      (Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (z - 1) + (z - 1) * Complex.digamma z) z := by
  rw [← deriv_logBarnesG hz]
  exact (differentiableOn_logBarnesG.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

/-- Shift recurrence for `Complex.logBarnesG` on `Complex.slitPlane`:
$\log G(z + 1) = \log G(z) + \log \Gamma(z)$. -/
theorem logBarnesG_add_one {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    logBarnesG (z + 1) = logBarnesG z + TauCeti.logGamma z := by
  let d : ℂ → ℂ := fun w ↦ logBarnesG (w + 1) - logBarnesG w - TauCeti.logGamma w
  have hshift : ∀ w ∈ slitPlane, w + 1 ∈ slitPlane := fun w hw ↦ by
    simpa only [add_comm, Complex.ofReal_one] using TauCeti.ofReal_add_mem_slitPlane hw zero_le_one
  have hd_diff : DifferentiableOn ℂ d slitPlane := by
    intro w hw
    have hw1 : w + 1 ∈ slitPlane := hshift w hw
    have h1 : DifferentiableAt ℂ (fun u ↦ logBarnesG (u + 1)) w :=
      (differentiableOn_logBarnesG.differentiableAt (isOpen_slitPlane.mem_nhds hw1)).comp w
        (differentiableAt_id.add_const 1)
    have h2 : DifferentiableAt ℂ logBarnesG w :=
      differentiableOn_logBarnesG.differentiableAt (isOpen_slitPlane.mem_nhds hw)
    have h3 : DifferentiableAt ℂ TauCeti.logGamma w :=
      TauCeti.differentiableOn_logGamma.differentiableAt (isOpen_slitPlane.mem_nhds hw)
    exact ((h1.sub h2).sub h3).differentiableWithinAt
  have hd_deriv : ∀ w ∈ slitPlane, deriv d w = 0 := by
    intro w hw
    have hw1 : w + 1 ∈ slitPlane := hshift w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 : HasDerivAt (fun u ↦ logBarnesG (u + 1))
        (Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - w + w * Complex.digamma (w + 1)) w := by
      have hc := (hasDerivAt_logBarnesG hw1).comp w ((hasDerivAt_id' w).add_const 1)
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt logBarnesG
        (Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (w - 1) +
          (w - 1) * Complex.digamma w) w :=
      hasDerivAt_logBarnesG hw
    have h3 : HasDerivAt TauCeti.logGamma (Complex.digamma w) w :=
      TauCeti.hasDerivAt_logGamma hw
    have hd_at := (h1.sub h2).sub h3
    have hdeq : d = (fun u ↦ logBarnesG (u + 1)) - logBarnesG - TauCeti.logGamma := rfl
    rw [hdeq, hd_at.deriv, Complex.digamma_apply_add_one w (nonpole_of_mem_slitPlane hw)]
    field_simp [hw0]
    ring
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have hconst : d z = d 1 :=
    isOpen_slitPlane.is_const_of_deriv_eq_zero hpre hd_diff hd_deriv hz one_mem_slitPlane
  have hd1 : d 1 = 0 := by
    dsimp only [d]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, logBarnesG_two, logBarnesG_one, TauCeti.logGamma_one,
      sub_zero, sub_zero]
  linear_combination hconst.trans hd1

private lemma mem_slitPlane_conj {z : ℂ} (hz : z ∈ slitPlane) : starRingEnd ℂ z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by simpa using hre)
  · exact Or.inr (by simpa using him)

/-- Schwarz reflection for `Complex.logBarnesG` on `Complex.slitPlane`. -/
theorem logBarnesG_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    logBarnesG (starRingEnd ℂ z) = starRingEnd ℂ (logBarnesG z) := by
  let L : ℂ → ℂ := fun w ↦ starRingEnd ℂ (logBarnesG (starRingEnd ℂ w))
  have hL : ContinuousOn L slitPlane :=
    Complex.continuous_conj.comp_continuousOn
      (differentiableOn_logBarnesG.continuousOn.comp Complex.continuous_conj.continuousOn
        fun _ hw ↦ mem_slitPlane_conj hw)
  have heq : EqOn (Complex.exp ∘ L) (Complex.exp ∘ logBarnesG) slitPlane := fun w hw ↦ by
    simp only [Function.comp_def, L]
    rw [Complex.exp_conj, exp_logBarnesG (mem_slitPlane_conj hw),
      AutomorphicForm.barnesG_conj, starRingEnd_self_apply, exp_logBarnesG hw]
  have h := hL.eqOn_of_eqOn_exp_comp differentiableOn_logBarnesG.continuousOn
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    heq one_mem_slitPlane (by simp [L]) hz
  simpa [L] using congrArg (starRingEnd ℂ) h

/-! ### Slit-plane helpers and Euler reflection for `TauCeti.logGamma` -/

private lemma mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr hz.ne')

private lemma one_sub_mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne']))

private lemma two_sub_mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : 2 - z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne']))

private lemma norm_cexp_two_pi_I_mul_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * z.im := by
    simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    1 - Complex.exp (2 * Real.pi * Complex.I * z) ∈ slitPlane := by
  have hlt := norm_cexp_two_pi_I_mul_lt_one hz
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)).re ≤
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)‖ :=
    Complex.re_le_norm _
  simp only [sub_re, one_re]
  linarith

private lemma one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_Ioo {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [sub_re, one_re, hexp, Complex.exp_ofReal_mul_I_re]
  have htrig : 1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  rw [htrig]
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  positivity

private lemma exp_neg_pi_mul_I_div_two :
    Complex.exp (-Real.pi * Complex.I / 2) = -Complex.I := by
  have heq : -(Real.pi : ℂ) * Complex.I / 2 = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp

private noncomputable def logGammaReflDiff (z : ℂ) : ℂ :=
  TauCeti.logGamma z -
    (-TauCeti.logGamma (1 - z) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
      Real.pi * Complex.I * z - Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)))

private lemma continuousAt_logGammaReflDiff {z : ℂ} (hz : z ∈ slitPlane)
    (h1z : 1 - z ∈ slitPlane) (hcexp : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ∈ slitPlane) :
    ContinuousAt logGammaReflDiff z := by
  have h1 : ContinuousAt TauCeti.logGamma z :=
    (TauCeti.differentiableOn_logGamma.differentiableAt (isOpen_slitPlane.mem_nhds hz)).continuousAt
  have h2 : ContinuousAt (fun w : ℂ ↦ TauCeti.logGamma (1 - w)) z :=
    ((TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds h1z)).comp z
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)).continuousAt
  have h3 : ContinuousAt (fun w : ℂ ↦ Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)))
      z := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * w)) z :=
      (differentiableAt_const (1 : ℂ)).sub
        (Complex.differentiableAt_exp.comp z (differentiableAt_id.const_mul _))
    exact ((Complex.differentiableAt_log hcexp).comp z hd).continuousAt
  exact h1.sub ((((h2.neg.add continuousAt_const).sub continuousAt_const).add
    (continuousAt_const.mul continuousAt_id)).sub h3)

/-- Euler's reflection formula for `TauCeti.logGamma` on the upper half-plane `0 < z.im`:
$\log\Gamma(z) = -\log\Gamma(1 - z) + \log(2\pi) - \frac{\pi i}{2} + \pi i z -
\log(1 - e^{2\pi i z})$. -/
theorem logGamma_reflection_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    TauCeti.logGamma z =
      -TauCeti.logGamma (1 - z) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
        Real.pi * Complex.I * z - Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hc : ContinuousOn logGammaReflDiff U := fun w hw ↦
    (continuousAt_logGammaReflDiff (mem_slitPlane_of_im_pos hw)
      (one_sub_mem_slitPlane_of_im_pos hw)
      (one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_im_pos hw)).continuousWithinAt
  have hexp : ∀ w ∈ U, Complex.exp (logGammaReflDiff w) = 1 := by
    intro w hw
    have hw_slit : w ∈ slitPlane := mem_slitPlane_of_im_pos hw
    have h1w_slit : 1 - w ∈ slitPlane := one_sub_mem_slitPlane_of_im_pos hw
    have hcexp_slit : 1 - Complex.exp (2 * Real.pi * Complex.I * w) ∈ slitPlane :=
      one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_im_pos hw
    have hcexp_ne : 1 - Complex.exp (2 * Real.pi * Complex.I * w) ≠ 0 :=
      slitPlane_ne_zero hcexp_slit
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    have hgam1w_ne : Complex.Gamma (1 - w) ≠ 0 := gamma_ne_zero_of_mem_slitPlane h1w_slit
    have hsin_eq : 2 * Complex.sin ((Real.pi : ℂ) * w) =
        Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
          (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)) * Complex.I := by
      rw [Complex.two_sin]
      have hmul : -(Real.pi : ℂ) * Complex.I * w + 2 * (Real.pi : ℂ) * Complex.I * w =
          (Real.pi : ℂ) * Complex.I * w := by ring
      have h1 : Complex.exp (-((Real.pi : ℂ) * w) * Complex.I) =
          Complex.exp (-(Real.pi : ℂ) * Complex.I * w) := by congr 1; ring
      have h2 : Complex.exp ((Real.pi : ℂ) * w * Complex.I) =
          Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) := by
        rw [← Complex.exp_add, hmul]; congr 1; ring
      rw [h1, h2]
      ring
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
      intro h0
      have h2s : 2 * Complex.sin ((Real.pi : ℂ) * w) = 0 := by rw [h0, mul_zero]
      rw [hsin_eq] at h2s
      rcases mul_eq_zero.mp h2s with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact Complex.exp_ne_zero _ h'
        · exact hcexp_ne h'
      · exact Complex.I_ne_zero h
    have hrefl := Complex.Gamma_mul_Gamma_one_sub w
    have hgam_eq : Complex.Gamma w =
        ((2 * (Real.pi : ℂ)) * (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * w)) /
          (Complex.Gamma (1 - w) * (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w))) := by
      have h0 : Complex.Gamma w * Complex.Gamma (1 - w) =
          (2 * (Real.pi : ℂ)) / (2 * Complex.sin ((Real.pi : ℂ) * w)) := by
        rw [hrefl]; field_simp [hsin_ne]
      rw [hsin_eq] at h0
      have hneg_exp : Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * w) = 1 := by
        rw [← Complex.exp_add, show -(Real.pi : ℂ) * Complex.I * w +
          (Real.pi : ℂ) * Complex.I * w = 0 by ring, Complex.exp_zero]
      rw [eq_div_iff (mul_ne_zero hgam1w_ne hcexp_ne)]
      calc Complex.Gamma w * (Complex.Gamma (1 - w) *
              (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)))
          = (Complex.Gamma w * Complex.Gamma (1 - w)) *
              (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)) := by ring
        _ = ((2 * (Real.pi : ℂ)) /
              (Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
                (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)) * Complex.I)) *
              (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)) := by rw [h0]
        _ = 2 * (Real.pi : ℂ) *
              (Complex.exp (-(Real.pi : ℂ) * Complex.I * w) * Complex.I)⁻¹ := by
            have hexp_ne : Complex.exp (-(Real.pi : ℂ) * Complex.I * w) ≠ 0 :=
              Complex.exp_ne_zero _
            field_simp [hexp_ne, hcexp_ne, Complex.I_ne_zero]
        _ = 2 * (Real.pi : ℂ) * (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * w) := by
            have hexp_ne : Complex.exp (-(Real.pi : ℂ) * Complex.I * w) ≠ 0 :=
              Complex.exp_ne_zero _
            have hinv : (Complex.exp (-(Real.pi : ℂ) * Complex.I * w) * Complex.I)⁻¹ =
                (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * w) := by
              rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (mul_ne_zero hexp_ne Complex.I_ne_zero)]
              calc (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * w) *
                    (Complex.exp (-(Real.pi : ℂ) * Complex.I * w) * Complex.I)
                  = (-(Complex.I * Complex.I)) *
                      (Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
                        Complex.exp ((Real.pi : ℂ) * Complex.I * w)) := by ring
                _ = 1 := by rw [Complex.I_mul_I, neg_neg, hneg_exp, mul_one]
            rw [hinv]; ring
    have hrhs : Complex.exp (-TauCeti.logGamma (1 - w) + Complex.log (2 * Real.pi) -
          Real.pi * Complex.I / 2 + Real.pi * Complex.I * w -
          Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))) =
        Complex.Gamma w := by
      rw [show -TauCeti.logGamma (1 - w) + Complex.log (2 * Real.pi) -
          Real.pi * Complex.I / 2 + Real.pi * Complex.I * w -
          Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)) =
          (-TauCeti.logGamma (1 - w) -
            Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))) +
            (Complex.log (2 * Real.pi) + (-Real.pi * Complex.I / 2) +
              Real.pi * Complex.I * w) by ring,
        Complex.exp_add, Complex.exp_sub, Complex.exp_neg, TauCeti.exp_logGamma h1w_slit,
        Complex.exp_log hcexp_ne, Complex.exp_add, Complex.exp_add, Complex.exp_log h2pi_ne,
        exp_neg_pi_mul_I_div_two, hgam_eq]
      field_simp [hgam1w_ne, hcexp_ne]
    simp only [logGammaReflDiff, Complex.exp_sub, TauCeti.exp_logGamma hw_slit, hrhs,
      div_self (gamma_ne_zero_of_mem_slitPlane hw_slit)]
  have hpre : IsPreconnected (logGammaReflDiff '' U) :=
    (convex_halfSpace_im_gt 0).isPreconnected.image logGammaReflDiff hc
  have hlim_const : Tendsto (fun y : ℝ ↦ logGammaReflDiff (1 / 2 + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (logGammaReflDiff z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hyU : (1 / 2 + (y : ℂ) * Complex.I) ∈ U := by simp [U, hy]
    exact TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre
      (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) ⟨z, hz, rfl⟩ ⟨_, hyU, rfl⟩
  have hhalf_slit : (1 / 2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hhalf_1_slit : 1 - (1 / 2 : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hhalf_exp_slit : 1 - Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) ∈ slitPlane := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I := by ring
    rw [heq, Complex.exp_pi_mul_I]
    exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hcont_half : ContinuousAt logGammaReflDiff (1 / 2 : ℂ) :=
    continuousAt_logGammaReflDiff hhalf_slit hhalf_1_slit hhalf_exp_slit
  have ht_pt : Tendsto (fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 (1 / 2 : ℂ)) := by
    have hc_pt : ContinuousAt (fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc_pt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_half := hcont_half.tendsto.comp ht_pt
  have hval : logGammaReflDiff (1 / 2 : ℂ) = 0 := by
    dsimp only [logGammaReflDiff]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hhalf_cast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hlg : TauCeti.logGamma (1 / 2 : ℂ) = (Real.log (Real.sqrt Real.pi) : ℂ) := by
      rw [hhalf_cast, TauCeti.logGamma_ofReal (by norm_num : (0 : ℝ) < 1 / 2),
        Real.Gamma_one_half_eq]
    have h1sub : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    have hexp2 : 1 - Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = ((2 : ℝ) : ℂ) := by
      have heq : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I := by ring
      rw [heq, Complex.exp_pi_mul_I]
      norm_num
    rw [h1sub, hlg, hexp2, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_log h2pi_pos.le, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_pos.ne']
    push_cast
    ring
  have hzero : logGammaReflDiff z = 0 :=
    (tendsto_nhds_unique hlim_const hlim_half).trans hval
  exact sub_eq_zero.mp hzero

/-- Euler's reflection formula for `TauCeti.logGamma` on the open unit interval `(0, 1)`. -/
theorem logGamma_reflection_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    TauCeti.logGamma x =
      -TauCeti.logGamma (1 - x) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
        Real.pi * Complex.I * x - Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * x)) := by
  have hx_slit : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx0
  have h1x_slit : 1 - (x : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have hcexp_slit : 1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ slitPlane :=
    one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_Ioo hx0 hx1
  have hcont := continuousAt_logGammaReflDiff hx_slit h1x_slit hcexp_slit
  have ht_pt : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc_pt : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc_pt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun y : ℝ ↦ logGammaReflDiff ((x : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hrefl := logGamma_reflection_of_im_pos (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa)
    exact sub_eq_zero.mpr hrefl
  have hzero : logGammaReflDiff (x : ℂ) = 0 :=
    tendsto_nhds_unique (hcont.tendsto.comp ht_pt) (tendsto_const_nhds.congr' hev.symm)
  exact sub_eq_zero.mp hzero

/-! ### Barnes/Kuznetsov reflection formula for `Complex.logBarnesG` -/

private lemma digamma_sub_digamma_one_sub_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.digamma z - Complex.digamma (1 - z) =
      Real.pi * Complex.I +
        2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let lhs : ℂ → ℂ := TauCeti.logGamma
  let rhs : ℂ → ℂ := fun w ↦
    -TauCeti.logGamma (1 - w) + Complex.log (2 * Real.pi) - Real.pi * Complex.I / 2 +
      Real.pi * Complex.I * w - Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))
  have heq : lhs =ᶠ[𝓝 z] rhs := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact logGamma_reflection_of_im_pos hw
  have hderiv_eq : deriv lhs z = deriv rhs z := heq.deriv_eq
  have hl : HasDerivAt lhs (Complex.digamma z) z := by
    rw [← TauCeti.deriv_logGamma (mem_slitPlane_of_im_pos hz)]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (mem_slitPlane_of_im_pos hz))).hasDerivAt
  have hr : HasDerivAt rhs
      (Complex.digamma (1 - z) + Real.pi * Complex.I +
        2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * z))) z := by
    have h1z : 1 - z ∈ slitPlane := one_sub_mem_slitPlane_of_im_pos hz
    have hcexp : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ∈ slitPlane :=
      one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_im_pos hz
    have hlg1z : HasDerivAt (fun w : ℂ ↦ -TauCeti.logGamma (1 - w))
        (Complex.digamma (1 - z)) z := by
      have hg : HasDerivAt TauCeti.logGamma (Complex.digamma (1 - z)) (1 - z) := by
        rw [← TauCeti.deriv_logGamma h1z]
        exact (TauCeti.differentiableOn_logGamma.differentiableAt
          (isOpen_slitPlane.mem_nhds h1z)).hasDerivAt
      have hcomp := (hg.comp z ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id' z))).neg
      exact hcomp.congr_deriv (by ring)
    have hlin : HasDerivAt (fun w : ℂ ↦ Real.pi * Complex.I * w) (Real.pi * Complex.I) z := by
      simpa using (hasDerivAt_id' z).const_mul (Real.pi * Complex.I)
    have hclog : HasDerivAt
        (fun w : ℂ ↦ Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)))
        (-(2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * z))) z := by
      have hexp : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * w))
          (-(Complex.exp (2 * Real.pi * Complex.I * z) * (2 * Real.pi * Complex.I))) z := by
        have harg : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w)
            (2 * Real.pi * Complex.I) z := by
          simpa using (hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I)
        exact harg.cexp.const_sub (1 : ℂ)
      exact (hexp.clog hcexp).congr_deriv (by ring)
    have htot := (((hlg1z.add_const (Complex.log (2 * Real.pi))).sub_const
      (Real.pi * Complex.I / 2)).add hlin).sub hclog
    refine htot.congr_deriv ?_
    ring
  rw [hl.deriv, hr.deriv] at hderiv_eq
  linear_combination hderiv_eq

private noncomputable def logBarnesGReflDiff (z : ℂ) : ℂ :=
  logBarnesG z -
    (logBarnesG (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
      (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
      (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
      (1 / (2 * Real.pi * Complex.I)) *
        TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)))

private lemma hasDerivAt_logBarnesGReflDiff_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt logBarnesGReflDiff 0 z := by
  have hz_slit : z ∈ slitPlane := mem_slitPlane_of_im_pos hz
  have h2z_slit : 2 - z ∈ slitPlane := two_sub_mem_slitPlane_of_im_pos hz
  have hcexp_slit : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ∈ slitPlane :=
    one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_im_pos hz
  have hw_ne : Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h1z_np : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) :=
    nonpole_of_mem_slitPlane (one_sub_mem_slitPlane_of_im_pos hz)
  have h1z_ne : 1 - z ≠ 0 := by simpa using h1z_np 0
  have hcexp_ne : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0 :=
    slitPlane_ne_zero hcexp_slit
  have hl : HasDerivAt logBarnesG
      (Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (z - 1) + (z - 1) * Complex.digamma z) z :=
    hasDerivAt_logBarnesG hz_slit
  have h2z_d : HasDerivAt (fun w : ℂ ↦ logBarnesG (2 - w))
      (-(Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (1 - z) +
        (1 - z) * Complex.digamma (2 - z))) z := by
    have hcomp := (hasDerivAt_logBarnesG h2z_slit).comp z
      ((hasDerivAt_const z (2 : ℂ)).sub (hasDerivAt_id' z))
    refine hcomp.congr_deriv ?_
    ring
  have hlog2pi_d : HasDerivAt (fun w : ℂ ↦ (w - 1) * Complex.log (2 * Real.pi))
      (Complex.log (2 * Real.pi)) z := by
    simpa using ((hasDerivAt_id' z).sub_const (1 : ℂ)).mul_const (Complex.log (2 * Real.pi))
  have hpoly_d : HasDerivAt (fun w : ℂ ↦ (Real.pi * Complex.I / 2) * (w ^ 2 - 2 * w + 5 / 6))
      ((Real.pi * Complex.I / 2) * (2 * z - 2)) z := by
    have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 2 * w + 5 / 6) (2 * z - 2) z := by
      have hp := ((hasDerivAt_pow 2 z).sub ((hasDerivAt_id' z).const_mul (2 : ℂ))).add_const
        (5 / 6 : ℂ)
      simpa using hp
    exact hq.const_mul _
  have hexp_d : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w))
      (Complex.exp (2 * Real.pi * Complex.I * z) * (2 * Real.pi * Complex.I)) z := by
    have harg : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w)
        (2 * Real.pi * Complex.I) z := by
      simpa using (hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I)
    exact harg.cexp
  have hclog_d : HasDerivAt
      (fun w : ℂ ↦ Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)))
      (-(Complex.exp (2 * Real.pi * Complex.I * z) * (2 * Real.pi * Complex.I)) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * z))) z :=
    (hexp_d.const_sub (1 : ℂ)).clog hcexp_slit
  have hterm4_d : HasDerivAt
      (fun w : ℂ ↦ (w - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w)))
      (1 * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) +
        (z - 1) * (-(Complex.exp (2 * Real.pi * Complex.I * z) * (2 * Real.pi * Complex.I)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * z)))) z :=
    ((hasDerivAt_id' z).sub_const (1 : ℂ)).mul hclog_d
  have hli2_d : HasDerivAt
      (fun w : ℂ ↦ (1 / (2 * Real.pi * Complex.I)) *
        TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * w)))
      ((1 / (2 * Real.pi * Complex.I)) *
        ((-Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) /
          Complex.exp (2 * Real.pi * Complex.I * z)) *
          (Complex.exp (2 * Real.pi * Complex.I * z) * (2 * Real.pi * Complex.I)))) z :=
    ((TauCeti.Polylog.hasDerivAt_polylog_two hcexp_slit hw_ne).comp z hexp_d).const_mul _
  have htot := hl.sub ((((h2z_d.add hlog2pi_d).add hpoly_d).sub hterm4_d).sub hli2_d)
  refine htot.congr_deriv ?_
  have hdig2 : Complex.digamma (2 - z) = Complex.digamma (1 - z) + (1 - z)⁻¹ := by
    rw [show (2 : ℂ) - z = (1 - z) + 1 by ring]
    exact Complex.digamma_apply_add_one (1 - z) h1z_np
  have hdig_z : Complex.digamma z = Complex.digamma (1 - z) + Real.pi * Complex.I +
      2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
    linear_combination digamma_sub_digamma_one_sub_of_im_pos hz
  rw [hdig2, hdig_z]
  field_simp [h1z_ne, hw_ne, h2piI_ne, hcexp_ne]
  ring

private lemma tendsto_self_mul_log_one_sub_exp_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ y * Real.log (1 - Real.exp (-2 * Real.pi * y))) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun y ↦ 1 - Real.exp (-2 * Real.pi * y)
  have hg_deriv : HasDerivAt g (2 * Real.pi) 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -2 * Real.pi * y) (-2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * Real.pi)
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-2 * Real.pi * y))
        (-(Real.exp (-2 * Real.pi * 0) * (-2 * Real.pi))) 0 :=
      h1.exp.const_sub (1 : ℝ)
    refine h2.congr_deriv ?_
    simp
  have hslope : Tendsto (fun y : ℝ ↦ g y / y) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hy ↦ ne_of_gt hy)
    refine h.congr fun y ↦ ?_
    simp [g, div_eq_inv_mul]
  have hlog_slope : Tendsto (fun y : ℝ ↦ Real.log (g y / y)) (𝓝[>] 0)
      (𝓝 (Real.log (2 * Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp hslope
  have hmul : Tendsto (fun y : ℝ ↦ y * Real.log y) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun y : ℝ ↦ y * Real.log y + y * Real.log (g y / y)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ y * Real.log (g y / y)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
        continuousWithinAt_id.tendsto
      simpa only [zero_mul] using h0.mul hlog_slope
    simpa only [add_zero] using hmul.add ht
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hg_pos : 0 < g y := by
    dsimp only [g]
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  rw [← mul_add, ← Real.log_mul hy.ne' (div_pos hg_pos hy).ne', mul_div_cancel₀ _ hy.ne']

/-- Barnes/Kuznetsov reflection formula for `Complex.logBarnesG` on the upper half-plane
`0 < z.im`:
$\log G(z) = \log G(2 - z) + (z - 1)\log(2\pi) + \frac{\pi i}{2}\left(z^2 - 2z + \frac{5}{6}\right)
- (z - 1)\log(1 - e^{2\pi i z}) - \frac{1}{2\pi i}\mathrm{Li}_2(e^{2\pi i z})$. -/
theorem logBarnesG_reflection_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    logBarnesG z =
      logBarnesG (2 - z) + (z - 1) * Complex.log (2 * Real.pi) +
        (Real.pi * Complex.I / 2) * (z ^ 2 - 2 * z + 5 / 6) -
        (z - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * z)) -
        (1 / (2 * Real.pi * Complex.I)) *
          TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_pre : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hconst : ∀ w ∈ U, logBarnesGReflDiff w = logBarnesGReflDiff z := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_pre
      (fun u hu ↦
        (hasDerivAt_logBarnesGReflDiff_of_im_pos hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hasDerivAt_logBarnesGReflDiff_of_im_pos hu).deriv) hw hz
  have hlim_const : Tendsto (fun y : ℝ ↦ logBarnesGReflDiff (1 + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (logBarnesGReflDiff z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (hconst (1 + (y : ℂ) * Complex.I) (by simp [U, hy])).symm
  have h1_cont : ContinuousAt logBarnesG 1 :=
    (differentiableOn_logBarnesG.differentiableAt
      (isOpen_slitPlane.mem_nhds one_mem_slitPlane)).continuousAt
  have hlim_lhs : Tendsto (fun y : ℝ ↦ logBarnesG (1 + (y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ 1 + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, logBarnesG_one] using h1_cont.tendsto.comp ht
  have hlim_2z : Tendsto (fun y : ℝ ↦ logBarnesG (2 - (1 + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ 2 - (1 + (y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun y : ℝ ↦ (2 : ℂ) - (1 + (y : ℂ) * Complex.I)) 0 := by fun_prop
      simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, logBarnesG_one] using h1_cont.tendsto.comp ht
  have hlim_lin : Tendsto (fun y : ℝ ↦ ((1 + (y : ℂ) * Complex.I) - 1) *
      Complex.log (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ ((1 + (y : ℂ) * Complex.I) - 1) *
        Complex.log (2 * Real.pi)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_poly : Tendsto (fun y : ℝ ↦ (Real.pi * Complex.I / 2) *
      ((1 + (y : ℂ) * Complex.I) ^ 2 - 2 * (1 + (y : ℂ) * Complex.I) + 5 / 6))
      (𝓝[>] 0) (𝓝 (-(Real.pi * Complex.I / 12))) := by
    have hc : ContinuousAt (fun y : ℝ ↦ (Real.pi * Complex.I / 2) *
        ((1 + (y : ℂ) * Complex.I) ^ 2 - 2 * (1 + (y : ℂ) * Complex.I) + 5 / 6)) 0 := by
      fun_prop
    have hval : (Real.pi * Complex.I / 2) *
        ((1 + (0 : ℂ) * Complex.I) ^ 2 - 2 * (1 + (0 : ℂ) * Complex.I) + 5 / 6) =
        -(Real.pi * Complex.I / 12) := by ring
    have ht : Tendsto (fun y : ℝ ↦ (Real.pi * Complex.I / 2) *
        ((1 + (y : ℂ) * Complex.I) ^ 2 - 2 * (1 + (y : ℂ) * Complex.I) + 5 / 6))
        (𝓝[>] 0) (𝓝 ((Real.pi * Complex.I / 2) *
          ((1 + (0 : ℂ) * Complex.I) ^ 2 - 2 * (1 + (0 : ℂ) * Complex.I) + 5 / 6))) := by
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hval] at ht
  have hexp_1y (y : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (1 + (y : ℂ) * Complex.I)) =
        ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (1 + (y : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
      calc 2 * (Real.pi : ℂ) * Complex.I * (1 + (y : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * Complex.I +
              2 * (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
    rw [hmul, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.ofReal_exp]
  have hlim_t4 : Tendsto (fun y : ℝ ↦ ((1 + (y : ℂ) * Complex.I) - 1) *
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (1 + (y : ℂ) * Complex.I))))
      (𝓝[>] 0) (𝓝 0) := by
    have hC : Tendsto (fun y : ℝ ↦ ((y * Real.log (1 - Real.exp (-2 * Real.pi * y)) : ℝ) : ℂ) *
        Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp
        tendsto_self_mul_log_one_sub_exp_nhdsGT_zero
      simpa [Function.comp_def] using h1.mul_const Complex.I
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hpos : 0 < 1 - Real.exp (-2 * Real.pi * y) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    rw [hexp_1y y, show 1 - ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) =
        ((1 - Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hpos.le, add_sub_cancel_left]
    push_cast; ring
  have hlim_t5 : Tendsto (fun y : ℝ ↦ (1 / (2 * Real.pi * Complex.I)) *
      TauCeti.Polylog.polylog 2
        (Complex.exp (2 * Real.pi * Complex.I * (1 + (y : ℂ) * Complex.I))))
      (𝓝[>] 0) (𝓝 (-(Real.pi * Complex.I / 12))) := by
    have hli2_1 : ContinuousWithinAt (TauCeti.Polylog.polylog 2) (Metric.closedBall 0 1) 1 :=
      TauCeti.Polylog.continuousOn_polylog_two_closedBall 1 (by simp)
    have ht_ball : Tendsto (fun y : ℝ ↦ ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝[Metric.closedBall 0 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun y : ℝ ↦ ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ)) 0 := by
          fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg
          (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [Real.pi_pos]
    have hli2_lim : Tendsto
        (fun y : ℝ ↦ TauCeti.Polylog.polylog 2
          (Complex.exp (2 * Real.pi * Complex.I * (1 + (y : ℂ) * Complex.I))))
        (𝓝[>] 0) (𝓝 (TauCeti.Polylog.polylog 2 1)) :=
      (hli2_1.tendsto.comp ht_ball).congr fun y ↦ by
        dsimp only [Function.comp_def]; rw [← hexp_1y y]
    rw [TauCeti.Polylog.polylog_two_one] at hli2_lim
    have hmul := hli2_lim.const_mul (1 / (2 * Real.pi * Complex.I))
    have hval : (1 / (2 * Real.pi * Complex.I)) * (Real.pi ^ 2 / 6 : ℂ) =
        -(Real.pi * Complex.I / 12) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rwa [hval] at hmul
  have hlim_rhs : Tendsto (fun y : ℝ ↦ logBarnesGReflDiff (1 + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := hlim_lhs.sub ((((hlim_2z.add hlim_lin).add hlim_poly).sub hlim_t4).sub hlim_t5)
    simpa [logBarnesGReflDiff] using hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_const hlim_rhs)

/-- Barnes/Kuznetsov reflection formula for `Complex.logBarnesG` on the open unit interval
`(0, 1)`. -/
theorem logBarnesG_reflection_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    logBarnesG (x : ℂ) =
      logBarnesG (2 - (x : ℂ)) + ((x : ℂ) - 1) * Complex.log (2 * Real.pi) +
        (Real.pi * Complex.I / 2) * ((x : ℂ) ^ 2 - 2 * (x : ℂ) + 5 / 6) -
        ((x : ℂ) - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) -
        (1 / (2 * Real.pi * Complex.I)) *
          TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) := by
  have hx_slit : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx0
  have h2x_slit : 2 - (x : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have hcexp_slit : 1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ slitPlane :=
    one_sub_cexp_two_pi_I_mul_mem_slitPlane_of_Ioo hx0 hx1
  have h1 : ContinuousAt logBarnesG (x : ℂ) :=
    (differentiableOn_logBarnesG.differentiableAt (isOpen_slitPlane.mem_nhds hx_slit)).continuousAt
  have h2 : ContinuousAt (fun w : ℂ ↦ logBarnesG (2 - w)) (x : ℂ) :=
    ((differentiableOn_logBarnesG.differentiableAt
      (isOpen_slitPlane.mem_nhds h2x_slit)).comp (x : ℂ)
      ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id)).continuousAt
  have h4 : ContinuousAt (fun w : ℂ ↦
      (w - 1) * Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))) (x : ℂ) := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * w))
        (x : ℂ) :=
      (differentiableAt_const (1 : ℂ)).sub
        (Complex.differentiableAt_exp.comp (x : ℂ) (differentiableAt_id.const_mul _))
    have hlog_at : ContinuousAt
        (fun w : ℂ ↦ Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * w))) (x : ℂ) :=
      ContinuousAt.comp (g := Complex.log)
        (f := fun w : ℂ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * w))
        (Complex.differentiableAt_log hcexp_slit).continuousAt hd.continuousAt
    exact (continuousAt_id.sub continuousAt_const).mul hlog_at
  have h5 : ContinuousAt (fun w : ℂ ↦ (1 / (2 * Real.pi * Complex.I)) *
      TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * w))) (x : ℂ) := by
    have hopen : IsOpen {u : ℂ | 1 - u ∈ slitPlane} :=
      isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hli2 : ContinuousAt (TauCeti.Polylog.polylog 2)
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) :=
      TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds hcexp_slit)
    have hli2_comp : ContinuousAt
        (fun w : ℂ ↦ TauCeti.Polylog.polylog 2 (Complex.exp (2 * Real.pi * Complex.I * w)))
        (x : ℂ) :=
      ContinuousAt.comp (g := TauCeti.Polylog.polylog 2)
        (f := fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w))
        hli2 (Continuous.continuousAt (by fun_prop))
    exact continuousAt_const.mul hli2_comp
  have hcont : ContinuousAt logBarnesGReflDiff (x : ℂ) :=
    h1.sub ((((h2.add ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)).add
      (continuousAt_const.mul (by fun_prop))).sub h4).sub h5)
  have ht_pt : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc_pt : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc_pt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun y : ℝ ↦ logBarnesGReflDiff ((x : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact sub_eq_zero.mpr
      (logBarnesG_reflection_of_im_pos (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.comp ht_pt)
    (tendsto_const_nhds.congr' hev.symm))

end Complex
