module

public import PaperLib.Analysis.SpecialFunctions.Whittaker

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Kummer and Whittaker Connection Formulas

This module establishes the two-branch connection formulas for Tricomi's confluent
hypergeometric function $U(a, b, z)$ and Whittaker's second function $W_{\kappa, \mu}(z)$ in
terms of Kummer's function $M(a, b, z)$ and Whittaker's first function $M_{\kappa, \pm \mu}(z)$,
following Olver et al., *NIST Digital Library of Mathematical Functions*, §13.2 and §13.14:

- `Complex.kummerU_eq_kummerM_add`, `Complex.kummerU_ofReal_eq_kummerM_add`:
  $U(a, b, z) = \frac{\Gamma(1 - b)}{\Gamma(a - b + 1)} M(a, b, z) +
  \frac{\Gamma(b - 1)}{\Gamma(a)} z^{1 - b} M(a - b + 1, 2 - b, z)$ for
  $0 < \mathrm{Re}(a)$, $b \notin \mathbb{Z}$, and $0 < \mathrm{Re}(z)$ (respectively $x > 0$).
- `Complex.whittakerW_eq_whittakerM_add`, `Real.whittakerW_eq_whittakerM_add`:
  $W_{\kappa, \mu}(z) = \frac{\Gamma(-2\mu)}{\Gamma(1 / 2 - \mu - \kappa)} M_{\kappa, \mu}(z) +
  \frac{\Gamma(2\mu)}{\Gamma(1 / 2 + \mu - \kappa)} M_{\kappa, -\mu}(z)$ whenever
  $0 < \mathrm{Re}(\mu - \kappa + 1 / 2)$, $2\mu \notin \mathbb{Z}$, and $0 < \mathrm{Re}(z)$
  (respectively $x > 0$).

By Mathlib's convention for `Gamma`, $1 / \Gamma(s) = 0$ at non-positive integers
$s \in \mathbb{Z}_{\le 0}$, so the first term vanishes whenever $a - b + 1 \in \mathbb{Z}_{\le 0}$
(respectively $1 / 2 - \mu - \kappa \in \mathbb{Z}_{\le 0}$).

## References

* Gaetano Agazzotti, Jean-Philippe Aguilar, *Fast and explicit European option pricing under
  tempered stable processes*, arXiv:2510.01211 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Complex

private lemma one_add_rpow_le_const_mul_exp_conn {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · exact ⟨1, zero_lt_one, fun t _ ↦ by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]⟩
  let n : ℕ := Nat.ceil c
  refine ⟨(2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n), by positivity, fun t ht ↦ ?_⟩
  have h1t : (1 + t) ^ c ≤ (1 + t) ^ n := (Real.rpow_natCast (1 + t) n) ▸
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil c)
  have hpow_le : (1 + t) ^ n ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ 2) n
      nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n, pow_nonneg ht.le n]
    · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * t ^ n := mul_pow 2 t n
        _ ≤ 2 ^ n * (1 + t ^ n) := by gcongr; linarith
  have hexp_ge : 1 ≤ Real.exp (r * t) := Real.one_le_exp (by positivity)
  have htn : t ^ n ≤ (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by
    have h := Real.pow_div_factorial_le_exp (r * t) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    calc t ^ n = (r ^ n * t ^ n) * r⁻¹ ^ n := by rw [inv_pow]; field_simp [(pow_pos hr n).ne']
      _ ≤ (Real.exp (r * t) * (n ! : ℝ)) * r⁻¹ ^ n := by gcongr
      _ = (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by ring
  calc (1 + t) ^ c ≤ (2 : ℝ) ^ n * (1 + t ^ n) := h1t.trans hpow_le
    _ ≤ (2 : ℝ) ^ n * (Real.exp (r * t) + (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t)) := by gcongr
    _ = _ := by ring

private lemma tendsto_add_div_nhdsNE_conn {a δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((a + δ / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (a : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n h ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (continuous_ofReal.tendsto a).comp
      (by simpa using (tendsto_const_nhds (x := a)).add h0)
  · have hr := Complex.ofReal_injective h; have hp : 0 < δ / ((n : ℝ) + 1) := by positivity
    linarith

private lemma eqOn_right_halfPlane_of_ofReal_eq_conn {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hreal : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})
    ((tendsto_add_div_nhdsNE_conn (a := 1) (δ := 1) zero_lt_one).frequently
      ((Filter.Eventually.of_forall fun n : ℕ ↦
        hreal (1 + 1 / ((n : ℝ) + 1)) (by positivity)).frequently))

private lemma ofReal_ne_intCast_of_Ioo {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) (k : ℤ) :
    (x : ℂ) ≠ k := fun h ↦ by
  have hre : x = k := by simpa using congr_arg Complex.re h
  have : (1 : ℤ) < k := by exact_mod_cast hre ▸ hx1
  have : k < (2 : ℤ) := by exact_mod_cast hre ▸ hx2
  omega

private lemma not_mem_neg_natCast_of_not_intCast {w : ℂ} (hw : ∀ k : ℤ, w ≠ k) (n : ℕ) :
    w + n ≠ 0 := fun h ↦ hw (-n) (by push_cast; linear_combination h)

private lemma two_sub_not_mem_neg_natCast {w : ℂ} (hw : ∀ k : ℤ, w ≠ k) (n : ℕ) :
    (2 - w) + n ≠ 0 := fun h ↦ hw (n + 2 : ℤ) (by push_cast; linear_combination -h)

private lemma succ_not_mem_neg_natCast {w : ℂ} (hw : ∀ n : ℕ, w + n ≠ 0) (n : ℕ) :
    (w + 1) + n ≠ 0 := by simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hw (n + 1)

private lemma hasDerivAt_cpow_const_right_half {z c : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ w ^ c) (c * z ^ (c - 1)) z := by
  simpa using (hasDerivAt_id z).cpow_const (mem_slitPlane_iff.mpr (Or.inl hz))

private lemma continuousAt_kummerM_ofReal (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ kummerM a b (t : ℂ)) x :=
  ((analyticOnNhd_kummerM a hb (x : ℂ) (mem_univ _)).continuousAt).comp
    continuous_ofReal.continuousAt

private lemma continuousAt_deriv_kummerM_ofReal (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (x : ℝ) : ContinuousAt (fun t : ℝ ↦ deriv (kummerM a b) (t : ℂ)) x := by
  rw [show (fun t : ℝ ↦ deriv (kummerM a b) (t : ℂ)) =
      fun t : ℝ ↦ a / b * kummerM (a + 1) (b + 1) (t : ℂ) from
    funext fun t ↦ deriv_kummerM a hb (t : ℂ)]
  exact (continuousAt_kummerM_ofReal (a + 1) (succ_not_mem_neg_natCast hb) x).const_mul _

private lemma kummerU_branch2_ode {a b z : ℂ} (h2b : ∀ k : ℤ, b ≠ k) (hz : 0 < z.re) :
    let f₂ : ℂ → ℂ := fun w ↦ w ^ (1 - b) * kummerM (a - b + 1) (2 - b) w
    DifferentiableAt ℂ f₂ z ∧ DifferentiableAt ℂ (deriv f₂) z ∧
      z * deriv (deriv f₂) z + (b - z) * deriv f₂ z - a * f₂ z = 0 := by
  intro f₂
  have hb' := two_sub_not_mem_neg_natCast h2b
  let M : ℂ → ℂ := kummerM (a - b + 1) (2 - b)
  let M₁ : ℂ → ℂ := kummerM (a - b + 1 + 1) (2 - b + 1)
  let r : ℂ := (a - b + 1) / (2 - b)
  have hM : ∀ w, HasDerivAt M (r * M₁ w) w := fun w ↦ hasDerivAt_kummerM (a - b + 1) hb' w
  have hM1 := hasDerivAt_kummerM (a - b + 1 + 1) (succ_not_mem_neg_natCast hb') z
  have hf₂_ev : ∀ᶠ w in 𝓝 z,
      HasDerivAt f₂ ((1 - b) * w ^ (1 - b - 1) * M w + w ^ (1 - b) * (r * M₁ w)) w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact ((hasDerivAt_cpow_const_right_half hw).mul (hM w)).congr_deriv (by ring)
  have hd2_at := (((((hasDerivAt_cpow_const_right_half (c := 1 - b - 1) hz).const_mul
    (1 - b)).mul (hM z))).add ((hasDerivAt_cpow_const_right_half (c := 1 - b) hz).mul
    (hM1.const_mul r))).congr_of_eventuallyEq (hf₂_ev.mono fun _ h ↦ h.deriv)
  refine ⟨hf₂_ev.self_of_nhds.differentiableAt, hd2_at.differentiableAt, ?_⟩
  have hM_d2 : deriv (deriv M) z = r * ((a - b + 1 + 1) / (2 - b + 1) *
      kummerM (a - b + 1 + 1 + 1) (2 - b + 1 + 1) z) := by
    rw [show deriv M = fun w ↦ r * M₁ w from funext fun w ↦ (hM w).deriv]
    exact (hM1.const_mul r).deriv
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [hf₂_ev.self_of_nhds.deriv, hd2_at.deriv, ← (hM z).deriv, ← hM_d2]
  linear_combination ((1 - b) * (1 - b - 1) * M z) * mul_cpow_sub_one hz0 (1 - b - 1) +
    (2 * (1 - b) * deriv M z - (1 - b) * M z) * mul_cpow_sub_one hz0 (1 - b) +
    z ^ (1 - b) * kummerM_ode (a - b + 1) hb' z

private lemma kummer_abel_const {v w : ℂ → ℂ} {a b : ℂ}
    (hv_diff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ v z)
    (hvd_diff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ (deriv v) z)
    (hw_diff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ w z)
    (hwd_diff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ (deriv w) z)
    (hv_eq : ∀ {z : ℂ}, 0 < z.re → z * deriv (deriv v) z + (b - z) * deriv v z - a * v z = 0)
    (hw_eq : ∀ {z : ℂ}, 0 < z.re → z * deriv (deriv w) z + (b - z) * deriv w z - a * w z = 0) :
    ∀ x y : ℝ, 0 < x → 0 < y →
      (x : ℂ) ^ b * exp (-(x : ℂ)) *
          (v (x : ℂ) * deriv w (x : ℂ) - deriv v (x : ℂ) * w (x : ℂ)) =
        (y : ℂ) ^ b * exp (-(y : ℂ)) *
          (v (y : ℂ) * deriv w (y : ℂ) - deriv v (y : ℂ) * w (y : ℂ)) := by
  let A : ℂ → ℂ := fun z ↦ z ^ b * exp (-z) * (v z * deriv w z - deriv v z * w z)
  have hA_deriv : ∀ z ∈ {z : ℂ | 0 < z.re}, HasDerivAt A 0 z := fun z (hz : 0 < z.re) ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ b * exp (-z))
        (b * z ^ (b - 1) * exp (-z) + z ^ b * (exp (-z) * -1)) z :=
      (hasDerivAt_cpow_const_right_half (c := b) hz).mul (hasDerivAt_neg' z).cexp
    have h2 : HasDerivAt (fun z : ℂ ↦ v z * deriv w z - deriv v z * w z)
        ((deriv v z * deriv w z + v z * deriv (deriv w) z) -
          (deriv (deriv v) z * w z + deriv v z * deriv w z)) z :=
      ((hv_diff hz).hasDerivAt.mul (hwd_diff hz).hasDerivAt).sub
        ((hvd_diff hz).hasDerivAt.mul (hw_diff hz).hasDerivAt)
    refine (h1.mul h2).congr_deriv ?_
    rw [← mul_cpow_sub_one hz0 b]
    linear_combination z ^ (b - 1) * exp (-z) * (v z * hw_eq hz - w z * hv_eq hz)
  intro x y hx hy
  exact (convex_halfSpace_re_gt 0).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hA_deriv z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ by
      rw [(hA_deriv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        ((isOpen_lt continuous_const Complex.continuous_re).uniqueDiffWithinAt hz)]
      ext; simp) (by simpa using hx) (by simpa using hy)

private lemma tendsto_kummerM_div_asymptotic_const {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (e : ℝ) (he : e = (p - q) - (a - b)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (e : ℂ) * kummerM (a : ℂ) (b : ℂ) (t : ℂ) /
        ((Real.exp t * t ^ (p - q) : ℝ) : ℂ)) atTop (𝓝 (Gamma (b : ℂ) / Gamma (a : ℂ))) := by
  have hmul := (tendsto_kummerM_ofReal_div_asymptotic ha hab).const_mul
    (Gamma (b : ℂ) / Gamma (a : ℂ))
  rw [mul_one] at hmul
  refine hmul.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t (ht : 0 < t) ↦ ?_)
  have htpow : (t : ℂ) ^ (e : ℂ) * ((Real.exp t * t ^ (a - b) : ℝ) : ℂ) =
      ((Real.exp t * t ^ (p - q) : ℝ) : ℂ) := by
    rw [← ofReal_cpow ht.le, ofReal_mul, ofReal_mul, mul_left_comm ((t ^ e : ℝ) : ℂ),
      ← ofReal_mul, ← Real.rpow_add ht, he, sub_add_cancel]
  have hΓa : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hΓb : Gamma (b : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha.trans_le hab)
  have hp1 : ((Real.exp t * t ^ (a - b) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (Real.exp_pos t) (Real.rpow_pos_of_pos ht _)).ne'
  dsimp only; rw [← htpow, ofReal_mul, ofReal_mul, ofReal_div, ← Gamma_ofReal, ← Gamma_ofReal]
  rw [ofReal_mul] at hp1 ⊢
  field_simp [hΓa, hΓb, hp1, cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))]

private lemma kummerU_ofReal_eq_kummerM_add_base {a b x : ℝ}
    (ha0 : 0 < a) (hb1 : 1 < b) (hb32 : b < 3 / 2) (hba : b - 1 < a) (ha1 : a < 1)
    (hx : 0 < x) :
    kummerU (a : ℂ) (b : ℂ) (x : ℂ) =
      (Gamma (1 - (b : ℂ)) / Gamma ((a : ℂ) - (b : ℂ) + 1)) *
          kummerM (a : ℂ) (b : ℂ) (x : ℂ) +
        (Gamma ((b : ℂ) - 1) / Gamma (a : ℂ)) *
          (x : ℂ) ^ (1 - (b : ℂ)) * kummerM ((a : ℂ) - (b : ℂ) + 1) (2 - (b : ℂ)) (x : ℂ) := by
  have hb_int : ∀ k : ℤ, (b : ℂ) ≠ k := ofReal_ne_intCast_of_Ioo hb1 (by linarith)
  have hb_ne := not_mem_neg_natCast_of_not_intCast hb_int
  have h2b_ne := two_sub_not_mem_neg_natCast hb_int
  have ha_re : 0 < (a : ℂ).re := by simpa using ha0
  let f₁ : ℂ → ℂ := kummerM (a : ℂ) (b : ℂ)
  let M₂ : ℂ → ℂ := kummerM ((a : ℂ) - (b : ℂ) + 1) (2 - (b : ℂ))
  let f₂ : ℂ → ℂ := fun z ↦ z ^ (1 - (b : ℂ)) * M₂ z
  let u : ℂ → ℂ := kummerU (a : ℂ) (b : ℂ)
  have hf₁_d : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ f₁ z := fun _ ↦
    (analyticOnNhd_kummerM (a : ℂ) hb_ne _ (mem_univ _)).differentiableAt
  have hf₁'_d : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ (deriv f₁) z := fun {z} _ ↦ by
    rw [show deriv f₁ = fun w ↦ (a : ℂ) / (b : ℂ) * kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) w from
      funext fun w ↦ deriv_kummerM (a : ℂ) hb_ne w]
    exact ((analyticOnNhd_kummerM ((a : ℂ) + 1) (succ_not_mem_neg_natCast hb_ne) z
      (mem_univ _)).differentiableAt).const_mul _
  have hu_d : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ u z := fun hz ↦
    (hasDerivAt_kummerU ha_re (b : ℂ) hz).differentiableAt
  have hu'_d : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ (deriv u) z := fun {z} hz ↦
    ((hasDerivAt_kummerU (by simp; linarith : 0 < ((a : ℂ) + 1).re) ((b : ℂ) + 1)
      hz).differentiableAt.const_mul (-(a : ℂ))).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with _ hw
        exact deriv_kummerU ha_re (b : ℂ) hw)
  let A : (ℂ → ℂ) → (ℂ → ℂ) → ℝ → ℂ := fun v w t ↦ (t : ℂ) ^ (b : ℂ) * exp (-(t : ℂ)) *
    (v (t : ℂ) * deriv w (t : ℂ) - deriv v (t : ℂ) * w (t : ℂ))
  have hA12 := kummer_abel_const hf₁_d hf₁'_d (fun hz ↦ (kummerU_branch2_ode hb_int hz).1)
    (fun hz ↦ (kummerU_branch2_ode hb_int hz).2.1) (fun _ ↦ kummerM_ode (a : ℂ) hb_ne _)
    (fun hz ↦ (kummerU_branch2_ode hb_int hz).2.2)
  have hAu2 := kummer_abel_const hu_d hu'_d (fun hz ↦ (kummerU_branch2_ode hb_int hz).1)
    (fun hz ↦ (kummerU_branch2_ode hb_int hz).2.1) (fun hz ↦ kummerU_ode ha_re (b : ℂ) hz)
    (fun hz ↦ (kummerU_branch2_ode hb_int hz).2.2)
  have hA1u := kummer_abel_const hf₁_d hf₁'_d hu_d hu'_d
    (fun _ ↦ kummerM_ode (a : ℂ) hb_ne _) (fun hz ↦ kummerU_ode ha_re (b : ℂ) hz)
  have hA12_lim : Tendsto (A f₁ f₂) (𝓝[>] 0) (𝓝 (1 - (b : ℂ))) := by
    let g : ℝ → ℂ := fun t ↦ exp (-(t : ℂ)) * ((1 - (b : ℂ)) * f₁ (t : ℂ) * M₂ (t : ℂ) +
      (t : ℂ) * (f₁ (t : ℂ) * deriv M₂ (t : ℂ) - deriv f₁ (t : ℂ) * M₂ (t : ℂ)))
    have hcont : ContinuousAt g 0 :=
      (Complex.continuous_exp.comp continuous_ofReal.neg).continuousAt.mul
        (((continuousAt_const.mul (continuousAt_kummerM_ofReal (a : ℂ) hb_ne 0)).mul
          (continuousAt_kummerM_ofReal _ h2b_ne 0)).add (continuous_ofReal.continuousAt.mul
            (((continuousAt_kummerM_ofReal (a : ℂ) hb_ne 0).mul
              (continuousAt_deriv_kummerM_ofReal _ h2b_ne 0)).sub
              ((continuousAt_deriv_kummerM_ofReal (a : ℂ) hb_ne 0).mul
                (continuousAt_kummerM_ofReal _ h2b_ne 0)))))
    refine (by simpa [g, f₁, M₂, kummerM_zero_right] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto g (𝓝[>] 0) (𝓝 (1 - (b : ℂ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hM₂d := hasDerivAt_kummerM ((a : ℂ) - (b : ℂ) + 1) h2b_ne (t : ℂ)
    have hf₂d := ((hasDerivAt_cpow_const_right_half (c := 1 - (b : ℂ))
      (by simpa using ht)).mul hM₂d).deriv
    change deriv f₂ (t : ℂ) = _ at hf₂d
    rw [← hM₂d.deriv, show (1 - (b : ℂ)) - 1 = -(b : ℂ) by ring] at hf₂d
    have htb0 : (t : ℂ) ^ (b : ℂ) * (t : ℂ) ^ (-(b : ℂ)) = 1 := by
      rw [← cpow_add _ _ ht0, add_neg_cancel, cpow_zero]
    have htb1 : (t : ℂ) ^ (b : ℂ) * (t : ℂ) ^ (1 - (b : ℂ)) = (t : ℂ) := by
      rw [← cpow_add _ _ ht0, show (b : ℂ) + (1 - (b : ℂ)) = 1 by ring, cpow_one]
    dsimp only [A, f₂, g]; rw [hf₂d]
    linear_combination -exp (-(t : ℂ)) * ((1 - (b : ℂ)) * f₁ (t : ℂ) * M₂ (t : ℂ)) * htb0 -
      exp (-(t : ℂ)) * (f₁ (t : ℂ) * deriv M₂ (t : ℂ) - deriv f₁ (t : ℂ) * M₂ (t : ℂ)) * htb1
  have h1b_ne : (1 - (b : ℂ)) ≠ 0 := fun h ↦ hb_int 1 (by linear_combination -h)
  let c₁ : ℂ := A u f₂ 1 / (1 - (b : ℂ)); let c₂ : ℂ := A f₁ u 1 / (1 - (b : ℂ))
  have hu_comb : ∀ t : ℝ, 0 < t → u (t : ℂ) = c₁ * f₁ (t : ℂ) + c₂ * f₂ (t : ℂ) := fun t ht ↦ by
    have h12 : A f₁ f₂ t = 1 - (b : ℂ) := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ hA12 t s ht hs)) hA12_lim
    have hcr : (1 - (b : ℂ)) * u (t : ℂ) = A u f₂ 1 * f₁ (t : ℂ) + A f₁ u 1 * f₂ (t : ℂ) := by
      rw [← h12]; dsimp only [A, f₂, M₂]
      rw [← hAu2 t 1 ht zero_lt_one, ← hA1u t 1 ht zero_lt_one]; ring
    apply mul_left_cancel₀ h1b_ne; dsimp [c₁, c₂]
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h1b_ne, mul_div_cancel₀ _ h1b_ne]
  have hc₂_eq : c₂ = Gamma ((b : ℂ) - 1) / Gamma (a : ℂ) := by
    have hU_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ ((b : ℂ) - 1) * u (t : ℂ)) (𝓝[>] 0)
        (𝓝 (Gamma ((b : ℂ) - 1) / Gamma (a : ℂ))) := by
      rw [show Gamma ((b : ℂ) - 1) / Gamma (a : ℂ) = ((Real.Gamma (b - 1) / Real.Gamma a : ℝ) : ℂ)
        by rw [ofReal_div, ← Gamma_ofReal, ← Gamma_ofReal]; congr 1; push_cast; ring]
      refine ((continuous_ofReal.tendsto _).comp
        (Real.tendsto_rpow_mul_kummerU_re_nhdsGT ha0 hb1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [ofReal_mul, ofReal_cpow ht.le, show u (t : ℂ) = ((u (t : ℂ)).re : ℂ) from
        Complex.ext rfl (kummerU_ofReal_im a b t)]
      congr 1; push_cast; ring
    have htb : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ ((b : ℂ) - 1)) (𝓝[>] 0) (𝓝 0) := by
      refine ((continuous_ofReal.tendsto 0).comp (by
        simpa [Real.zero_rpow (by linarith : b - 1 ≠ 0)] using
          (Real.continuousAt_rpow_const 0 (b - 1)
            (Or.inr (by linarith : 0 ≤ b - 1))).tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]; rw [ofReal_cpow ht.le]; push_cast; rfl
    have hrhs_lim : Tendsto
        (fun t : ℝ ↦ (t : ℂ) ^ ((b : ℂ) - 1) * (c₁ * f₁ (t : ℂ) + c₂ * f₂ (t : ℂ)))
        (𝓝[>] 0) (𝓝 c₂) := by
      have hsum : Tendsto (fun t : ℝ ↦ c₁ * (t : ℂ) ^ ((b : ℂ) - 1) * f₁ (t : ℂ) +
          c₂ * M₂ (t : ℂ)) (𝓝[>] 0) (𝓝 c₂) := by
        simpa [f₁, M₂, kummerM_zero_right] using ((tendsto_const_nhds.mul htb).mul
          ((continuousAt_kummerM_ofReal (a : ℂ) hb_ne 0).tendsto.mono_left
            nhdsWithin_le_nhds)).add ((tendsto_const_nhds (x := c₂)).mul
              ((continuousAt_kummerM_ofReal _ h2b_ne 0).tendsto.mono_left nhdsWithin_le_nhds))
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpow : (t : ℂ) ^ ((b : ℂ) - 1) * (t : ℂ) ^ (1 - (b : ℂ)) = 1 := by
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
          show ((b : ℂ) - 1) + (1 - (b : ℂ)) = 0 by ring, cpow_zero]
      dsimp only [f₂]; linear_combination -c₂ * M₂ (t : ℂ) * hpow
    exact tendsto_nhds_unique hrhs_lim
      (hU_lim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by rw [hu_comb t ht]))
  have hc₁_eq : c₁ = Gamma (1 - (b : ℂ)) / Gamma ((a : ℂ) - (b : ℂ) + 1) := by
    let D : ℝ → ℂ := fun t ↦ (Real.exp t * t ^ (a - b) : ℝ)
    have hD_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ (-(a : ℂ))) / D t) atTop (𝓝 0) := by
      refine (((continuous_ofReal.tendsto 0).comp (by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
          (b - 2 * a) 1 zero_lt_one)).congr fun _ ↦ rfl).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
      dsimp only [Function.comp_apply, D]
      rw [← ofReal_neg, ← ofReal_cpow ht.le, ← ofReal_div, Real.exp_neg,
        show t ^ (-a) = t ^ (a - b) * t ^ (b - 2 * a) by rw [← Real.rpow_add ht]; congr 1; ring]
      congr 1; field_simp [(Real.exp_pos t).ne', (Real.rpow_pos_of_pos ht (a - b)).ne']
    have hU_div : Tendsto (fun t : ℝ ↦ u (t : ℂ) / D t) atTop (𝓝 0) := by
      have hmul := (tendsto_cpow_mul_kummerU_ofReal_atTop ha_re (b : ℂ)).mul hD_lim
      rw [one_mul] at hmul
      refine hmul.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t (ht : 0 < t) ↦ ?_)
      have hpow : (t : ℂ) ^ (-(a : ℂ)) * (t : ℂ) ^ (a : ℂ) = 1 := by
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), neg_add_cancel, cpow_zero]
      linear_combination (u (t : ℂ) / D t) * hpow
    have hf1_div : Tendsto (fun t : ℝ ↦ f₁ (t : ℂ) / D t) atTop
        (𝓝 (Gamma (b : ℂ) / Gamma (a : ℂ))) := by
      simpa [f₁, D] using
        tendsto_kummerM_div_asymptotic_const ha0 (by linarith : a ≤ b) 0 (by ring)
    have hf2_div : Tendsto (fun t : ℝ ↦ f₂ (t : ℂ) / D t) atTop
        (𝓝 (Gamma (2 - (b : ℂ)) / Gamma ((a : ℂ) - (b : ℂ) + 1))) := by
      simpa [f₂, M₂, D, show ((a - b + 1 : ℝ) : ℂ) = (a : ℂ) - (b : ℂ) + 1 by push_cast; ring,
        show ((2 - b : ℝ) : ℂ) = 2 - (b : ℂ) by push_cast; ring,
        show ((1 - b : ℝ) : ℂ) = 1 - (b : ℂ) by push_cast; ring, mul_div_assoc] using
        tendsto_kummerM_div_asymptotic_const (by linarith : 0 < a - b + 1)
          (by linarith : a - b + 1 ≤ 2 - b) (1 - b) (by ring)
    have hlin := tendsto_nhds_unique ((hf1_div.const_mul c₁).add (hf2_div.const_mul c₂))
      (hU_div.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by rw [hu_comb t ht]; ring))
    have hΓb1 : Gamma (b : ℂ) = ((b : ℂ) - 1) * Gamma ((b : ℂ) - 1) := by
      simpa using Gamma_add_one ((b : ℂ) - 1) (fun h ↦ hb_int 1 (by linear_combination h))
    have hΓ2b : Gamma (2 - (b : ℂ)) = (1 - (b : ℂ)) * Gamma (1 - (b : ℂ)) := by
      simpa [show (1 - (b : ℂ)) + 1 = 2 - (b : ℂ) by ring] using
        Gamma_add_one (1 - (b : ℂ)) (fun h ↦ hb_int 1 (by linear_combination -h))
    rw [hc₂_eq, hΓb1, hΓ2b] at hlin
    have hlin' : ((b : ℂ) - 1) * Gamma ((b : ℂ) - 1) / Gamma (a : ℂ) *
        (c₁ - Gamma (1 - (b : ℂ)) / Gamma ((a : ℂ) - (b : ℂ) + 1)) = 0 := by
      rw [mul_sub]; linear_combination hlin
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin').resolve_left (div_ne_zero
      (mul_ne_zero (fun h ↦ hb_int 1 (by linear_combination h))
        (Gamma_ne_zero_of_re_pos (by simp; linarith))) (Gamma_ne_zero_of_re_pos ha_re)))
  change u (x : ℂ) = _; rw [hu_comb x hx, hc₁_eq, hc₂_eq]; dsimp only [f₁, f₂, M₂]; ring

private lemma differentiableOn_kummerM_comp {α β : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U)
    (hβ_ne : ∀ w ∈ U, ∀ n : ℕ, β w + n ≠ 0) (z : ℂ) :
    DifferentiableOn ℂ (fun w ↦ kummerM (α w) (β w) z) U := by
  have hΓ : DifferentiableOn ℂ (fun w ↦ Gamma (β w)) U := fun w hw ↦
    ((differentiableAt_Gamma _ fun m h ↦ hβ_ne w hw m (by linear_combination h)).comp w
      ((hβ w hw).differentiableAt (hU.mem_nhds hw))).differentiableWithinAt
  exact (hΓ.mul (hα.regularizedHGFun_singleton hβ (differentiableOn_const z))).congr
    fun w hw ↦ kummerM_eq_Gamma_mul_regularizedHGFun (α w) (hβ_ne w hw) z

private lemma integrableOn_rpow_exp_mul_one_add {x M p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * (1 + t) ^ M * t ^ (p - 1)) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := one_add_rpow_le_const_mul_exp_conn (half_pos hx) M
  have hmeas : ContinuousOn (fun t : ℝ ↦ Real.exp (-(x * t)) * (1 + t) ^ M * t ^ (p - 1))
      (Ioi 0) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun (t : ℝ) (ht : t ∈ Ioi 0) ↦
        Or.inl (by change 1 + t ≠ 0; linarith [mem_Ioi.mp ht]))).mul
      (continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioi 0) ↦ Or.inl ht.ne')
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p) hp (half_pos hx)).const_mul
    C).mono' (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg ht.le _))]
  calc Real.exp (-(x * t)) * (1 + t) ^ M * t ^ (p - 1)
      ≤ Real.exp (-(x * t)) * (C * Real.exp (x / 2 * t)) * t ^ (p - 1) := by gcongr; exact hC t ht
    _ = C * (t ^ (p - 1) * Real.exp (-(x / 2 * t))) := by
        rw [show -(x / 2 * t) = -(x * t) + x / 2 * t by ring, Real.exp_add]; ring

private lemma continuousOn_kummerU_kernel {x : ℝ} (p q : ℂ) :
    ContinuousOn (fun t : ℝ ↦ exp (-(x : ℂ) * t) * (t : ℂ) ^ p * (1 + (t : ℂ)) ^ q) (Ioi 0) :=
  (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
    (continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simpa using ht))).mul
    ((continuousOn_const.add continuous_ofReal.continuousOn).cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simp; linarith))

private lemma norm_kummerU_kernel (x : ℝ) {t : ℝ} (ht : 0 < t) (p q : ℂ) :
    ‖exp (-(x : ℂ) * t) * (t : ℂ) ^ p * (1 + (t : ℂ)) ^ q‖ =
      Real.exp (-(x * t)) * t ^ p.re * (1 + t) ^ q.re := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + t),
    show (-(x : ℂ) * (t : ℂ)).re = -(x * t) by simp]

private lemma integrableOn_kummerU_kernel {x : ℝ} (hx : 0 < x) {p q : ℂ} (hp : 0 < p.re) :
    IntegrableOn
      (fun t : ℝ ↦ exp (-(x : ℂ) * t) * (t : ℂ) ^ (p - 1) * (1 + (t : ℂ)) ^ q) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := one_add_rpow_le_const_mul_exp_conn (half_pos hx) q.re
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp (half_pos hx)).const_mul C).mono'
    ((continuousOn_kummerU_kernel (p - 1) q).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_kummerU_kernel x ht, show (p - 1).re = p.re - 1 by simp]
  calc Real.exp (-(x * t)) * t ^ (p.re - 1) * (1 + t) ^ q.re
      ≤ Real.exp (-(x * t)) * t ^ (p.re - 1) * (C * Real.exp (x / 2 * t)) := by
        gcongr; exact hC t ht
    _ = C * (t ^ (p.re - 1) * Real.exp (-(x / 2 * t))) := by
        rw [show -(x / 2 * t) = -(x * t) + x / 2 * t by ring, Real.exp_add]; ring

private lemma norm_log_one_add_ofReal_le {t : ℝ} (ht : 0 < t) :
    ‖Complex.log (1 + (t : ℂ))‖ ≤ t := by
  rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by linarith : 0 ≤ 1 + t), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]

private lemma continuousOn_log_one_add_ofReal :
    ContinuousOn (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) (Ioi 0) :=
  (continuousOn_const.add continuous_ofReal.continuousOn).clog
    fun _ (ht : 0 < _) ↦ mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))

private lemma rpow_le_rpow_add_rpow {t a b c : ℝ} (ht : 0 < t) (hac : a ≤ c) (hcb : c ≤ b) :
    t ^ c ≤ t ^ a + t ^ b := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 hac)
      (Real.rpow_nonneg ht.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
      (Real.rpow_le_rpow_of_exponent_le ht1.le hcb)

private lemma differentiableOn_kummerU_left {U : Set ℂ} (hU : IsOpen U)
    (hU_re : ∀ w ∈ U, 0 < w.re) (b : ℂ) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun w ↦ kummerU w b (x : ℂ)) U := by
  intro w₀ hw₀
  obtain ⟨r, hr, _⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  let σ : ℝ := min (w₀.re / 2) 1
  have hσ : 0 < σ := lt_min (half_pos (hU_re w₀ hw₀)) zero_lt_one
  let F : ℂ → ℝ → ℂ := fun w t ↦
    exp (-(x : ℂ) * t) * (t : ℂ) ^ (w - 1) * (1 + (t : ℂ)) ^ (b - w - 1)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ F w t * (Complex.log (t : ℂ) - Complex.log (1 + (t : ℂ)))
  let M_exp : ℝ := |(b - w₀ - 1).re| + 1; let M_log : ℝ := 2 / σ + 1
  let bound : ℝ → ℝ := fun t ↦ 2 * (M_log + 1) * Real.exp (-(x * t)) * (1 + t) ^ M_exp *
    (t ^ (σ / 2 - 1) + t ^ (w₀.re + 2 - 1))
  have hlog_bd : ∀ t : ℝ, 0 < t → |Real.log t| ≤ M_log * (t ^ (-(σ / 2)) + t) := fun t ht ↦ by
    have hpos : 0 ≤ t ^ (-(σ / 2)) := Real.rpow_nonneg ht.le _
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [abs_of_nonneg (Real.log_nonneg ht1)]
      nlinarith [Real.log_le_sub_one_of_pos ht, show (1 : ℝ) ≤ M_log from by
        dsimp [M_log]; linarith [div_pos zero_lt_two hσ]]
    · rw [abs_of_nonpos (Real.log_neg ht ht1).le]
      have hexp : -(σ / 2) * Real.log t ≤ t ^ (-(σ / 2)) - 1 := by
        simpa [Real.log_rpow ht] using
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-(σ / 2)))
      have hpow : -(Real.log t) ≤ (2 / σ) * t ^ (-(σ / 2)) := by
        calc -(Real.log t) = (2 / σ) * ((σ / 2) * (-Real.log t)) := by field_simp [hσ.ne']
          _ ≤ (2 / σ) * t ^ (-(σ / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [div_pos zero_lt_two hσ, ht.le,
        show (2 / σ : ℝ) ≤ M_log from by dsimp [M_log]; linarith]
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    (((integrableOn_rpow_exp_mul_one_add (M := M_exp) hx (half_pos hσ)).add
      (integrableOn_rpow_exp_mul_one_add (M := M_exp) hx
        (by linarith [hU_re w₀ hw₀] : 0 < w₀.re + 2))).const_mul (2 * (M_log + 1))).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        simp only [Pi.add_apply]; dsimp [bound]; ring)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds w₀ (lt_min hr (half_pos hσ)))
    (Filter.Eventually.of_forall fun w ↦
      (continuousOn_kummerU_kernel (w - 1) (b - w - 1)).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_kummerU_kernel hx (hU_re w₀ hw₀))
    (((continuousOn_kummerU_kernel (w₀ - 1) (b - w₀ - 1)).mul
      ((continuous_ofReal.continuousOn.clog fun _ (ht : 0 < _) ↦
        mem_slitPlane_iff.mpr (Or.inl (by simpa using ht))).sub
        continuousOn_log_one_add_ofReal)).aestronglyMeasurable measurableSet_Ioi) ?_ hbound_int ?_
  · have hprod := differentiable_one_div_Gamma.differentiableAt.mul hder.2.differentiableAt
    rw [show ((fun w ↦ (Gamma w)⁻¹) * (fun w ↦ ∫ t in Ioi (0 : ℝ), F w t)) =
        fun w ↦ kummerU w b (x : ℂ) from funext fun w ↦ (kummerU_def _ _ _).symm] at hprod
    exact hprod.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hw_norm : ‖w - w₀‖ < σ := by
      have := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
      rw [dist_eq_norm] at this; linarith
    have hw_re := abs_le.mp (by simpa [sub_re] using abs_re_le_norm (w - w₀))
    have : σ ≤ w₀.re / 2 := min_le_left _ _; have : σ ≤ 1 := min_le_right _ _
    have h1t_pow : (1 + t) ^ ((b - w - 1).re) ≤ (1 + t) ^ M_exp :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have h1 := le_abs_self (b - w₀ - 1).re
        simp only [sub_re, one_re] at h1 ⊢; dsimp [M_exp]; linarith)
    have hlog_tot : ‖Complex.log (t : ℂ) - Complex.log (1 + (t : ℂ))‖ ≤
        (M_log + 1) * (t ^ (-(σ / 2)) + t) := by
      refine (norm_sub_le _ _).trans ?_
      have hlog_t : ‖Complex.log (t : ℂ)‖ ≤ M_log * (t ^ (-(σ / 2)) + t) := by
        rw [← Complex.ofReal_log ht.le, Complex.norm_real, Real.norm_eq_abs]; exact hlog_bd t ht
      linarith [norm_log_one_add_ofReal_le ht, Real.rpow_nonneg ht.le (-(σ / 2))]
    have hprod_pow : t ^ (w.re - 1) * (t ^ (-(σ / 2)) + t) ≤
        2 * (t ^ (σ / 2 - 1) + t ^ (w₀.re + 2 - 1)) := by
      have h1 : t ^ (w.re - 1) * t ^ (-(σ / 2)) ≤ t ^ (σ / 2 - 1) + t ^ (w₀.re + 2 - 1) := by
        rw [← Real.rpow_add ht]; exact rpow_le_rpow_add_rpow ht (by linarith) (by linarith)
      have h2 : t ^ (w.re - 1) * t ≤ t ^ (σ / 2 - 1) + t ^ (w₀.re + 2 - 1) := by
        rw [show t ^ (w.re - 1) * t = t ^ (w.re - 1) * t ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add ht]
        exact rpow_le_rpow_add_rpow ht (by linarith) (by linarith)
      linarith
    dsimp only [F', F, bound]
    rw [norm_mul, norm_kummerU_kernel x ht, show (w - 1).re = w.re - 1 by simp]
    calc Real.exp (-(x * t)) * t ^ (w.re - 1) * (1 + t) ^ ((b - w - 1).re) *
          ‖Complex.log (t : ℂ) - Complex.log (1 + (t : ℂ))‖
        ≤ Real.exp (-(x * t)) * t ^ (w.re - 1) * (1 + t) ^ M_exp *
            ((M_log + 1) * (t ^ (-(σ / 2)) + t)) := by gcongr
      _ = (M_log + 1) * Real.exp (-(x * t)) * (1 + t) ^ M_exp *
            (t ^ (w.re - 1) * (t ^ (-(σ / 2)) + t)) := by ring
      _ ≤ (M_log + 1) * Real.exp (-(x * t)) * (1 + t) ^ M_exp *
            (2 * (t ^ (σ / 2 - 1) + t ^ (w₀.re + 2 - 1))) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
    have hpow1 : HasDerivAt (fun v : ℂ ↦ (t : ℂ) ^ (v - 1))
        ((t : ℂ) ^ (w - 1) * Complex.log (t : ℂ)) w := by
      simpa using (hasDerivAt_const w (t : ℂ)).cpow (hasDerivAt_id w |>.sub_const 1)
        (mem_slitPlane_iff.mpr (Or.inl (by simpa using ht)))
    have hpow2 : HasDerivAt (fun v : ℂ ↦ (1 + (t : ℂ)) ^ (b - v - 1))
        ((1 + (t : ℂ)) ^ (b - w - 1) * Complex.log (1 + (t : ℂ)) * (-1)) w := by
      simpa using (hasDerivAt_const w (1 + (t : ℂ))).cpow
        (by simpa using ((hasDerivAt_const w b).sub (hasDerivAt_id w)).sub_const 1 :
          HasDerivAt (fun v : ℂ ↦ b - v - 1) (-1) w)
        (mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)))
    exact (((hpow1.mul hpow2).const_mul (exp (-(x : ℂ) * t))).congr_deriv
      (by dsimp [F', F]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by dsimp [F]; ring)

private lemma differentiableOn_kummerU_right {a : ℂ} (ha : 0 < a.re) {U : Set ℂ} {x : ℝ}
    (hx : 0 < x) : DifferentiableOn ℂ (fun w ↦ kummerU a w (x : ℂ)) U := by
  intro w₀ _
  let F : ℂ → ℝ → ℂ := fun w t ↦
    exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (w - a - 1)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ F w t * Complex.log (1 + (t : ℂ))
  let M_exp : ℝ := |(w₀ - a - 1).re| + 1
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-(x * t)) * (1 + t) ^ M_exp * t ^ (a.re + 1 - 1)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds w₀ zero_lt_one) (Filter.Eventually.of_forall fun w ↦
      (continuousOn_kummerU_kernel (a - 1) (w - a - 1)).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_kummerU_kernel hx ha)
    (((continuousOn_kummerU_kernel (a - 1) (w₀ - a - 1)).mul
      continuousOn_log_one_add_ofReal).aestronglyMeasurable measurableSet_Ioi)
    ?_ (integrableOn_rpow_exp_mul_one_add hx (by linarith)) ?_
  · have hprod := (hder.2.differentiableAt).const_mul (Gamma a)⁻¹
    rw [show (fun w ↦ (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), F w t) =
        fun w ↦ kummerU a w (x : ℂ) from funext fun w ↦ (kummerU_def _ _ _).symm] at hprod
    exact hprod.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hw_norm := Metric.mem_ball.mp hw; rw [dist_eq_norm] at hw_norm
    have hw_re := abs_le.mp (by simpa [sub_re] using abs_re_le_norm (w - w₀))
    have h1t_pow : (1 + t) ^ ((w - a - 1).re) ≤ (1 + t) ^ M_exp :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have h1 := le_abs_self (w₀ - a - 1).re
        simp only [sub_re, one_re] at h1 ⊢; dsimp [M_exp]; linarith)
    dsimp only [F', F, bound]
    rw [norm_mul, norm_kummerU_kernel x ht, show (a - 1).re = a.re - 1 by simp]
    calc Real.exp (-(x * t)) * t ^ (a.re - 1) * (1 + t) ^ ((w - a - 1).re) *
          ‖Complex.log (1 + (t : ℂ))‖
        ≤ Real.exp (-(x * t)) * t ^ (a.re - 1) * (1 + t) ^ M_exp * t := by
          gcongr; exact norm_log_one_add_ofReal_le ht
      _ = Real.exp (-(x * t)) * (1 + t) ^ M_exp * (t ^ (a.re - 1) * t ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = Real.exp (-(x * t)) * (1 + t) ^ M_exp * t ^ (a.re + 1 - 1) := by
          rw [← Real.rpow_add ht]; congr 2; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
    have hpow2 : HasDerivAt (fun v : ℂ ↦ (1 + (t : ℂ)) ^ (v - a - 1))
        ((1 + (t : ℂ)) ^ (w - a - 1) * Complex.log (1 + (t : ℂ))) w := by
      simpa using (hasDerivAt_const w (1 + (t : ℂ))).cpow
        (((hasDerivAt_id w).sub_const a).sub_const 1)
        (mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)))
    exact (hpow2.const_mul (exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1))).congr_deriv
      (by dsimp [F', F]; ring)

private lemma kummerU_ofReal_eq_kummerM_add_of_re_pos {a b : ℂ} (ha : 0 < a.re)
    (hb : ∀ k : ℤ, b ≠ k) {x : ℝ} (hx : 0 < x) :
    kummerU a b (x : ℂ) =
      (Gamma (1 - b) / Gamma (a - b + 1)) * kummerM a b (x : ℂ) +
        (Gamma (b - 1) / Gamma a) * (x : ℂ) ^ (1 - b) * kummerM (a - b + 1) (2 - b) (x : ℂ) := by
  have hstep1 : ∀ {b0 : ℝ}, 1 < b0 → b0 < 3 / 2 → ∀ a0 : ℂ, 0 < a0.re →
      kummerU a0 (b0 : ℂ) (x : ℂ) =
        (Gamma (1 - (b0 : ℂ)) / Gamma (a0 - (b0 : ℂ) + 1)) * kummerM a0 (b0 : ℂ) (x : ℂ) +
          (Gamma ((b0 : ℂ) - 1) / Gamma a0) * (x : ℂ) ^ (1 - (b0 : ℂ)) *
            kummerM (a0 - (b0 : ℂ) + 1) (2 - (b0 : ℂ)) (x : ℂ) := by
    intro b0 hb1 hb32 a0 ha0
    have hUa_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hb_int : ∀ k : ℤ, (b0 : ℂ) ≠ k := ofReal_ne_intCast_of_Ioo hb1 (by linarith)
    have hR_diff : DifferentiableOn ℂ (fun w ↦
        Gamma (1 - (b0 : ℂ)) * (Gamma (w - (b0 : ℂ) + 1))⁻¹ * kummerM w (b0 : ℂ) (x : ℂ) +
          Gamma ((b0 : ℂ) - 1) * (Gamma w)⁻¹ * (x : ℂ) ^ (1 - (b0 : ℂ)) *
            kummerM (w - (b0 : ℂ) + 1) (2 - (b0 : ℂ)) (x : ℂ)) {w : ℂ | 0 < w.re} := by
      have hg1 : DifferentiableOn ℂ (fun w ↦ (Gamma (w - (b0 : ℂ) + 1))⁻¹) {w : ℂ | 0 < w.re} :=
        fun w _ ↦ (differentiable_one_div_Gamma.differentiableAt.comp w
          ((differentiableAt_id.sub_const _).add_const _)).differentiableWithinAt
      have hg2 : DifferentiableOn ℂ (fun w ↦ (Gamma w)⁻¹) {w : ℂ | 0 < w.re} := fun w _ ↦
        differentiable_one_div_Gamma.differentiableAt.differentiableWithinAt
      exact ((hg1.const_mul _).mul (differentiableOn_kummerM_comp hUa_open differentiableOn_id
        (differentiableOn_const (b0 : ℂ)) (fun _ _ ↦ not_mem_neg_natCast_of_not_intCast hb_int)
        (x : ℂ))).add (((hg2.const_mul _).mul_const _).mul (differentiableOn_kummerM_comp hUa_open
          ((differentiableOn_id.sub (differentiableOn_const (b0 : ℂ))).add
            (differentiableOn_const (1 : ℂ))) (differentiableOn_const (2 - (b0 : ℂ)))
          (fun _ _ ↦ two_sub_not_mem_neg_natCast hb_int) (x : ℂ)))
    let δ : ℝ := min (1 - (b0 - 1 / 2)) ((b0 - 1 / 2) - (b0 - 1)) / 2
    have hδ : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
    have hfreq : ∃ᶠ w in 𝓝[≠] ((b0 - 1 / 2 : ℝ) : ℂ),
        kummerU w (b0 : ℂ) (x : ℂ) =
          Gamma (1 - (b0 : ℂ)) * (Gamma (w - (b0 : ℂ) + 1))⁻¹ * kummerM w (b0 : ℂ) (x : ℂ) +
            Gamma ((b0 : ℂ) - 1) * (Gamma w)⁻¹ * (x : ℂ) ^ (1 - (b0 : ℂ)) *
              kummerM (w - (b0 : ℂ) + 1) (2 - (b0 : ℂ)) (x : ℂ) := by
      refine (tendsto_add_div_nhdsNE_conn hδ).frequently
        ((Filter.Eventually.of_forall fun n : ℕ ↦ ?_).frequently)
      have hn1 : δ / ((n : ℝ) + 1) ≤ δ :=
        div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpos : 0 < δ / ((n : ℝ) + 1) := by positivity
      have hδ1 : δ ≤ (1 - (b0 - 1 / 2)) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      simpa [div_eq_mul_inv] using kummerU_ofReal_eq_kummerM_add_base
        (by linarith : 0 < b0 - 1 / 2 + δ / ((n : ℝ) + 1)) hb1 hb32 (by linarith)
        (by linarith) hx
    simpa [div_eq_mul_inv] using
      ((differentiableOn_kummerU_left hUa_open (fun _ hw ↦ hw) (b0 : ℂ) hx).analyticOnNhd
        hUa_open).eqOn_of_preconnected_of_frequently_eq (hR_diff.analyticOnNhd hUa_open)
        (convex_halfSpace_re_gt 0).isPreconnected (by simp; linarith) hfreq ha0
  let Ub : Set ℂ := {w : ℂ | ∀ k : ℤ, w ≠ k}
  have hUb_eq : Ub = (Set.range (Int.cast : ℤ → ℂ))ᶜ := by ext w; simp [Ub, eq_comm]
  have hUb_open : IsOpen Ub := hUb_eq ▸ Complex.isOpen_compl_range_intCast
  have hR_diff : DifferentiableOn ℂ (fun w ↦
      (Gamma (1 - w) / Gamma (a - w + 1)) * kummerM a w (x : ℂ) +
        (Gamma (w - 1) / Gamma a) * (x : ℂ) ^ (1 - w) *
          kummerM (a - w + 1) (2 - w) (x : ℂ)) Ub := by
    have hg1 : DifferentiableOn ℂ (fun w ↦ Gamma (1 - w)) Ub := fun w hw ↦
      ((differentiableAt_Gamma _ fun m h ↦
        hw (m + 1 : ℤ) (by change 1 - w = -m at h; push_cast; linear_combination -h)).comp w
        ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt
    have hg2 : DifferentiableOn ℂ (fun w ↦ (Gamma (a - w + 1))⁻¹) Ub := fun w _ ↦
      (differentiable_one_div_Gamma.differentiableAt.comp w
        (((differentiableAt_const _).sub differentiableAt_id).add_const _)).differentiableWithinAt
    have hg3 : DifferentiableOn ℂ (fun w ↦ Gamma (w - 1)) Ub := fun w hw ↦
      ((differentiableAt_Gamma _ fun m h ↦
        hw (1 - (m : ℤ)) (by change w - 1 = -m at h; push_cast; linear_combination h)).comp w
        (differentiableAt_id.sub_const _)).differentiableWithinAt
    have hx_pow : DifferentiableOn ℂ (fun w ↦ (x : ℂ) ^ (1 - w)) Ub := fun w _ ↦
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).differentiableWithinAt
    simp only [div_eq_mul_inv]
    exact ((hg1.mul hg2).mul (differentiableOn_kummerM_comp hUb_open (differentiableOn_const a)
      differentiableOn_id (fun _ hw ↦ not_mem_neg_natCast_of_not_intCast hw) (x : ℂ))).add
      (((hg3.mul_const _).mul hx_pow).mul (differentiableOn_kummerM_comp hUb_open
        (((differentiableOn_const a).sub differentiableOn_id).add
          (differentiableOn_const (1 : ℂ))) ((differentiableOn_const (2 : ℂ)).sub
            differentiableOn_id) (fun _ hw ↦ two_sub_not_mem_neg_natCast hw) (x : ℂ)))
  have hfreq : ∃ᶠ w in 𝓝[≠] ((5 / 4 : ℝ) : ℂ),
      kummerU a w (x : ℂ) =
        (Gamma (1 - w) / Gamma (a - w + 1)) * kummerM a w (x : ℂ) +
          (Gamma (w - 1) / Gamma a) * (x : ℂ) ^ (1 - w) *
            kummerM (a - w + 1) (2 - w) (x : ℂ) := by
    refine (tendsto_add_div_nhdsNE_conn (a := 5 / 4) (δ := 1 / 8) (by norm_num)).frequently
      ((Filter.Eventually.of_forall fun n : ℕ ↦ ?_).frequently)
    have hn_pos : 0 < (1 / 8 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hn_le : (1 / 8 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 8 :=
      div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hstep1 (by linarith) (by linarith) a ha
  exact ((differentiableOn_kummerU_right ha hx).analyticOnNhd
    hUb_open).eqOn_of_preconnected_of_frequently_eq (hR_diff.analyticOnNhd hUb_open)
    (hUb_eq ▸ (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Set.countable_range _)).isPreconnected)
    (ofReal_ne_intCast_of_Ioo (by norm_num) (by norm_num)) hfreq hb

/-- **Kummer's connection formula on the open right half-plane** (*DLMF* 13.2.42): for
$0 < \mathrm{Re}(a)$, $b \notin \mathbb{Z}$, and $0 < \mathrm{Re}(z)$,
$$U(a, b, z) = \frac{\Gamma(1 - b)}{\Gamma(a - b + 1)}\,M(a, b, z) +
  \frac{\Gamma(b - 1)}{\Gamma(a)}\,z^{1 - b}\,M(a - b + 1, 2 - b, z),$$
where $1 / \Gamma(a - b + 1) = 0$ if $a - b + 1 \in \mathbb{Z}_{\le 0}$. -/
theorem kummerU_eq_kummerM_add {a b z : ℂ} (ha : 0 < a.re) (hb : ∀ k : ℤ, b ≠ k)
    (hz : 0 < z.re) :
    kummerU a b z =
      (Gamma (1 - b) / Gamma (a - b + 1)) * kummerM a b z +
        (Gamma (b - 1) / Gamma a) * z ^ (1 - b) * kummerM (a - b + 1) (2 - b) z := by
  have hR_diff : DifferentiableOn ℂ (fun w ↦
      (Gamma (1 - b) / Gamma (a - b + 1)) * kummerM a b w +
        (Gamma (b - 1) / Gamma a) * w ^ (1 - b) * kummerM (a - b + 1) (2 - b) w)
      {w : ℂ | 0 < w.re} := fun w (hw : 0 < w.re) ↦
    (((analyticOnNhd_kummerM a (not_mem_neg_natCast_of_not_intCast hb) w
      (mem_univ _)).differentiableAt.const_mul _).add
      (((differentiableAt_id.cpow_const (Or.inl hw)).const_mul _).mul
        (analyticOnNhd_kummerM (a - b + 1) (two_sub_not_mem_neg_natCast hb) w
          (mem_univ _)).differentiableAt)).differentiableWithinAt
  exact eqOn_right_halfPlane_of_ofReal_eq_conn
    (fun w hw ↦ (hasDerivAt_kummerU ha b hw).differentiableAt.differentiableWithinAt) hR_diff
    (fun x hx ↦ kummerU_ofReal_eq_kummerM_add_of_re_pos ha hb hx) hz

/-- **Kummer's connection formula on $(0, \infty)$** (*DLMF* 13.2.42) for complex parameters
$a, b \in \mathbb{C}$ with $0 < \mathrm{Re}(a)$ and $b \notin \mathbb{Z}$. -/
theorem kummerU_ofReal_eq_kummerM_add {a b : ℂ} (ha : 0 < a.re) (hb : ∀ k : ℤ, b ≠ k)
    {x : ℝ} (hx : 0 < x) :
    kummerU a b (x : ℂ) =
      (Gamma (1 - b) / Gamma (a - b + 1)) * kummerM a b (x : ℂ) +
        (Gamma (b - 1) / Gamma a) * (x : ℂ) ^ (1 - b) * kummerM (a - b + 1) (2 - b) (x : ℂ) :=
  kummerU_ofReal_eq_kummerM_add_of_re_pos ha hb hx

/-- **Whittaker connection formula** (*DLMF* 13.14.33): for
$0 < \mathrm{Re}(\mu - \kappa + 1 / 2)$, $2\mu \notin \mathbb{Z}$, and $0 < \mathrm{Re}(z)$,
$$W_{\kappa, \mu}(z) = \frac{\Gamma(-2\mu)}{\Gamma(1 / 2 - \mu - \kappa)}\,M_{\kappa, \mu}(z) +
  \frac{\Gamma(2\mu)}{\Gamma(1 / 2 + \mu - \kappa)}\,M_{\kappa, -\mu}(z),$$
where $1 / \Gamma(1 / 2 - \mu - \kappa) = 0$ if $1 / 2 - \mu - \kappa \in \mathbb{Z}_{\le 0}$. -/
theorem whittakerW_eq_whittakerM_add {κ μ z : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ k : ℤ, 2 * μ ≠ k) (hz : 0 < z.re) :
    whittakerW κ μ z =
      (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)) * whittakerM κ μ z +
        (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)) * whittakerM κ (-μ) z := by
  have hb : ∀ k : ℤ, 1 + 2 * μ ≠ k := fun k h ↦ hμ (k - 1) (by push_cast; linear_combination h)
  have hk := kummerU_eq_kummerM_add ha hb hz
  have hpow : z ^ (μ + 1 / 2) * z ^ (-2 * μ) = z ^ (-μ + 1 / 2) := by
    rw [← cpow_add _ _ (fun h ↦ by simp [h] at hz)]; congr 1; ring
  rw [whittakerW_def, tricomiU_eq_kummerU ha _ hz, whittakerM_def, whittakerM_def, hk,
    show 1 - (1 + 2 * μ) = -2 * μ by ring,
    show (μ - κ + 1 / 2) - (1 + 2 * μ) + 1 = -μ - κ + 1 / 2 by ring,
    show (1 + 2 * μ) - 1 = 2 * μ by ring, show 2 - (1 + 2 * μ) = 1 + 2 * (-μ) by ring,
    show μ - κ + 1 / 2 = 1 / 2 + μ - κ by ring,
    show 1 / 2 - μ - κ = -μ - κ + 1 / 2 by ring]
  linear_combination (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * exp (-z / 2) *
    kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) z) * hpow

end Complex

namespace Real

/-- **Real Whittaker connection formula** (*DLMF* 13.14.33): for $0 < \mu - \kappa + 1 / 2$,
$2\mu \notin \mathbb{Z}$, and $0 < x$,
$$W_{\kappa, \mu}(x) = \frac{\Gamma(-2\mu)}{\Gamma(1 / 2 - \mu - \kappa)}\,M_{\kappa, \mu}(x) +
  \frac{\Gamma(2\mu)}{\Gamma(1 / 2 + \mu - \kappa)}\,M_{\kappa, -\mu}(x),$$
where $1 / \Gamma(1 / 2 - \mu - \kappa) = 0$ if $1 / 2 - \mu - \kappa \in \mathbb{Z}_{\le 0}$. -/
theorem whittakerW_eq_whittakerM_add {κ μ x : ℝ} (ha : 0 < μ - κ + 1 / 2)
    (hμ : ∀ k : ℤ, 2 * μ ≠ k) (hx : 0 < x) :
    whittakerW κ μ x =
      (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)) * whittakerM κ μ x +
        (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)) * whittakerM κ (-μ) x := by
  have hc := Complex.whittakerW_eq_whittakerM_add (κ := (κ : ℂ)) (μ := (μ : ℂ)) (z := (x : ℂ))
    (by simp; linarith) (fun k h ↦ hμ k (by exact_mod_cast h)) (by simpa using hx)
  rw [← ofReal_whittakerW κ μ hx, ← ofReal_whittakerM κ μ hx,
    ← Complex.ofReal_neg, ← ofReal_whittakerM κ (-μ) hx,
    show Complex.Gamma (-2 * (μ : ℂ)) / Complex.Gamma (1 / 2 - (μ : ℂ) - (κ : ℂ)) =
      ((Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) : ℝ) : ℂ) by
      rw [Complex.ofReal_div, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring,
    show Complex.Gamma (2 * (μ : ℂ)) / Complex.Gamma (1 / 2 + (μ : ℂ) - (κ : ℂ)) =
      ((Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) : ℝ) : ℂ) by
      rw [Complex.ofReal_div, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hc
  exact Complex.ofReal_injective hc

end Real

end
