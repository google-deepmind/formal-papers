/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.Clausen
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Modular Transformations of Complete Elliptic Integrals and Singular Modulus $k_2$

This module establishes algebraic modular transformations of degrees $2$, $3$, and $5$ for
Legendre's complete elliptic integrals $K(k)$ (`TauCeti.Real.legendreK`) and $E(k)$
(`TauCeti.Real.legendreEc`), together with exact closed-form evaluations at the singular modulus
$k_2 = \sqrt{2} - 1$.

1. **Singular modulus $k_2 = \sqrt{2} - 1$**: bounds $0 < k_2 < 1 / \sqrt{2} < 1$ and exact
   evaluations of $K(\sqrt{1 - k_2^2})$ and $K(k_2) E(k_2)$ from Landen's ascending transformation
   and Legendre's relation.
2. **Jacobi's degree-$3$ modular transformation**: hypergeometric identity on $(-1/16, 1)$ via
   second-order regular-singular Euler ODE uniqueness
   (`PaperLib.EllipticIntegral.eqOn_of_euler_ode_two`), and coupled $K$ and $E$ transformations on
   $(0, 1)$.
3. **Degree-$5$ modular transformation on $X_0(10)$**: the parameter
   `PaperLib.EllipticIntegral.modParamX` inverting $Y = \frac{x}{16(1 - x)^2}$, its Picard--Fuchs
   ODE on $(-1/64, \infty)$, the degree-$5$ identity `PaperLib.EllipticIntegral.psi_degree_five`
   on $(-1/512, 1/4)$, and the coupled $K$ and $E$ relations on $(0, 1/4)$.

## Main declarations

* `PaperLib.EllipticIntegral.singularModulusTwo`,
  `PaperLib.EllipticIntegral.singularModulusTwo_def`,
  `PaperLib.EllipticIntegral.singularModulusTwo_pos`,
  `PaperLib.EllipticIntegral.singularModulusTwo_lt_one_div_sqrt_two`,
  `PaperLib.EllipticIntegral.singularModulusTwo_lt_one`,
  `PaperLib.EllipticIntegral.two_mul_sqrt_singularModulusTwo_div_one_add`,
  `PaperLib.EllipticIntegral.legendreK_compl_singularModulusTwo`,
  `PaperLib.EllipticIntegral.legendreK_mul_legendreEc_singularModulusTwo`.
* `PaperLib.EllipticIntegral.ordinaryHypergeometric_half_degree_three`,
  `PaperLib.EllipticIntegral.legendreK_degree_three`,
  `PaperLib.EllipticIntegral.legendreEc_degree_three`.
* `PaperLib.EllipticIntegral.modParamX`, `PaperLib.EllipticIntegral.modParamX_def`,
  `PaperLib.EllipticIntegral.modParamX_zero`,
  `PaperLib.EllipticIntegral.modParamX_eq_sub_div_add`,
  `PaperLib.EllipticIntegral.modParamX_pos_of_pos`,
  `PaperLib.EllipticIntegral.modParamX_of_eq_div`,
  `PaperLib.EllipticIntegral.psi_degree_five`,
  `PaperLib.EllipticIntegral.legendreK_degree_five`,
  `PaperLib.EllipticIntegral.legendreEc_degree_five`.

## References

* Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
  arXiv:2602.06679 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EllipticIntegral

open Real TauCeti.Real Filter Set
open scoped Topology

/-! ### Regular-singular Euler ODE uniqueness and pullback helpers -/

private lemma eqOn_Ioo_of_euler_ode {L R : ℝ} (hL : L < 0) (hR : 0 < R) {f g a₁ a₀ : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo L R)) (hg : AnalyticOnNhd ℝ g (Ioo L R))
    (ha₁ : AnalyticAt ℝ a₁ 0) (ha₀ : AnalyticAt ℝ a₀ 0) (hfg0 : f 0 = g 0)
    (hf_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      x * deriv (fun t ↦ t * deriv f t) x = x * (a₁ x * (x * deriv f x) + a₀ x * f x))
    (hg_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      x * deriv (fun t ↦ t * deriv g t) x = x * (a₁ x * (x * deriv g x) + a₀ x * g x)) :
    EqOn f g (Ioo L R) :=
  eqOn_of_euler_ode_two hL hR hf hg ha₁ ha₀ hfg0
    (hf_ode.mono fun x hx ↦ by
      simpa only [eulerDeriv_apply,
        show eulerDeriv f = fun t ↦ t * deriv f t from funext (eulerDeriv_apply f)] using hx)
    (hg_ode.mono fun x hx ↦ by
      simpa only [eulerDeriv_apply,
        show eulerDeriv g = fun t ↦ t * deriv g t from funext (eulerDeriv_apply g)] using hx)

private lemma analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h0 : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ ↦ (t - x) / x) x :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hx.ne'
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ √x * (1 + (t - x) / x) ^ (1 / 2 : ℝ)) x :=
    analyticAt_const.mul (h0.comp_of_eq hlin (by simp))
  refine hcomp.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [← sqrt_eq_rpow, ← sqrt_mul hx.le]; congr 1; field_simp [hx.ne']; ring

private lemma euler_deriv_eq {y : ℝ → ℝ} {x : ℝ} (hy : AnalyticAt ℝ y x) :
    x * deriv (fun t ↦ t * deriv y t) x = x * deriv y x + x ^ 2 * deriv (deriv y) x := by
  have hd : HasDerivAt (fun t ↦ t * deriv y t) (1 * deriv y x + x * deriv (deriv y) x) x :=
    (hasDerivAt_id x).mul hy.deriv.differentiableAt.hasDerivAt
  rw [hd.deriv]; ring

private lemma deriv_and_second_deriv_mul_comp {G A A' A'' B B' B'' : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hG : ∀ x ∈ U, AnalyticAt ℝ G (B x))
    (hA : ∀ x ∈ U, HasDerivAt A (A' x) x) (hA' : ∀ x ∈ U, HasDerivAt A' (A'' x) x)
    (hB : ∀ x ∈ U, HasDerivAt B (B' x) x) (hB' : ∀ x ∈ U, HasDerivAt B' (B'' x) x)
    {x : ℝ} (hx : x ∈ U) :
    deriv (fun t ↦ A t * G (B t)) x = A' x * G (B x) + A x * B' x * deriv G (B x) ∧
    deriv (deriv (fun t ↦ A t * G (B t))) x =
      A'' x * G (B x) + (2 * A' x * B' x + A x * B'' x) * deriv G (B x) +
        A x * B' x ^ 2 * deriv (deriv G) (B x) := by
  have hd1_all : ∀ t ∈ U, HasDerivAt (fun s ↦ A s * G (B s))
      (A' t * G (B t) + A t * (deriv G (B t) * B' t)) t := fun t ht ↦
    (hA t ht).mul ((hG t ht).differentiableAt.hasDerivAt.comp t (hB t ht))
  have hd1_ev : deriv (fun s ↦ A s * G (B s)) =ᶠ[𝓝 x]
      fun t ↦ A' t * G (B t) + A t * B' t * deriv G (B t) := by
    filter_upwards [hU.mem_nhds hx] with t ht; rw [(hd1_all t ht).deriv]; ring
  have hGx := hG x hx
  have hd2 : HasDerivAt (fun t ↦ A' t * G (B t) + A t * B' t * deriv G (B t))
      ((A'' x * G (B x) + A' x * (deriv G (B x) * B' x)) +
        ((A' x * B' x + A x * B'' x) * deriv G (B x) +
          A x * B' x * (deriv (deriv G) (B x) * B' x))) x :=
    ((hA' x hx).mul (hGx.differentiableAt.hasDerivAt.comp x (hB x hx))).add
      (((hA x hx).mul (hB' x hx)).mul (hGx.deriv.differentiableAt.hasDerivAt.comp x (hB x hx)))
  refine ⟨hd1_ev.self_of_nhds, ?_⟩
  rw [hd1_ev.deriv_eq, hd2.deriv]; ring

private lemma one_add_nat_ne_zero (n : ℕ) : (1 : ℝ) + n ≠ 0 := by positivity

private lemma analyticOnNhd_ordinaryHypergeometric_half :
    AnalyticOnNhd ℝ (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1) (Ioo (-1 : ℝ) 1) := by
  intro x hx
  exact TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1 x
    (by simpa [Real.dist_0_eq_abs, abs_lt] using hx)

private lemma ordinaryHypergeometric_half_ode {x : ℝ} (hx : |x| < 1) :
    let Φ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
    x * (1 - x) * deriv (deriv Φ) x + (1 - 2 * x) * deriv Φ x - (1 / 4) * Φ x = 0 := by
  linear_combination ordinaryHypergeometric_ode (1 / 2 : ℝ) (1 / 2) one_add_nat_ne_zero
    (z := x) (by simpa [Real.norm_eq_abs] using hx)

/-! ### Singular modulus $k_2 = \sqrt{2} - 1$ -/

/-- The second singular modulus $k_2 = \sqrt{2} - 1$. -/
@[expose] noncomputable def singularModulusTwo : ℝ := √2 - 1

/-- Defining formula for `singularModulusTwo`. -/
theorem singularModulusTwo_def : singularModulusTwo = √2 - 1 := rfl

/-- The singular modulus $k_2 = \sqrt{2} - 1$ is strictly positive. -/
theorem singularModulusTwo_pos : 0 < singularModulusTwo := by
  rw [singularModulusTwo_def, sub_pos]
  calc (1 : ℝ) = √1 := sqrt_one.symm
    _ < √2 := sqrt_lt_sqrt zero_le_one one_lt_two

/-- The singular modulus $k_2 = \sqrt{2} - 1$ satisfies $k_2 < 1 / \sqrt{2}$. -/
theorem singularModulusTwo_lt_one_div_sqrt_two : singularModulusTwo < 1 / √2 := by
  have hs2 : 0 < √2 := sqrt_pos.2 two_pos
  have h1 : 1 < √2 := by linarith [singularModulusTwo_pos, singularModulusTwo_def]
  rw [singularModulusTwo_def, lt_div_iff₀ hs2, sub_mul, mul_self_sqrt zero_le_two, one_mul]
  linarith

/-- The singular modulus $k_2 = \sqrt{2} - 1$ is strictly less than $1$. -/
theorem singularModulusTwo_lt_one : singularModulusTwo < 1 := by
  rw [singularModulusTwo_def]
  have h2 : √2 < 2 := by
    calc √2 < √(2 ^ 2) := sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := sqrt_sq zero_le_two
  linarith

/-- Landen's ascending modulus at $k_2 = \sqrt{2} - 1$ equals the complementary modulus
$\sqrt{1 - k_2^2}$. -/
theorem two_mul_sqrt_singularModulusTwo_div_one_add :
    2 * √singularModulusTwo / (1 + singularModulusTwo) = √(1 - singularModulusTwo ^ 2) := by
  have hk0 := singularModulusTwo_pos; have hk1 := singularModulusTwo_lt_one
  have h1k : 1 + singularModulusTwo = √2 := by rw [singularModulusTwo_def]; ring
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h1_sub : 0 ≤ 1 - singularModulusTwo ^ 2 := by nlinarith
  have hlhs_nn : 0 ≤ 2 * √singularModulusTwo / (1 + singularModulusTwo) := by positivity
  rw [← sq_eq_sq₀ hlhs_nn (sqrt_nonneg _), sq_sqrt h1_sub, div_pow, mul_pow, sq_sqrt hk0.le, h1k,
    hsq2, singularModulusTwo_def]
  linear_combination hsq2

/-- At $k_2 = \sqrt{2} - 1$, the complementary complete elliptic integral satisfies
$K(\sqrt{1 - k_2^2}) = \sqrt{2}\, K(k_2)$. -/
theorem legendreK_compl_singularModulusTwo :
    legendreK √(1 - singularModulusTwo ^ 2) = √2 * legendreK singularModulusTwo := by
  rw [← two_mul_sqrt_singularModulusTwo_div_one_add,
    legendreK_two_mul_sqrt_div_one_add singularModulusTwo_pos.le singularModulusTwo_lt_one]
  congr 1; rw [singularModulusTwo_def]; ring

/-- Exact closed-form evaluation of $K(k_2) E(k_2)$ at $k_2 = \sqrt{2} - 1$. -/
theorem legendreK_mul_legendreEc_singularModulusTwo :
    legendreK singularModulusTwo * legendreEc singularModulusTwo =
      (√2 / 2) * legendreK singularModulusTwo ^ 2 + π / (4 * √2) := by
  have hk0 := singularModulusTwo_pos; have hk1 := singularModulusTwo_lt_one
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hs2 : 0 < √2 := sqrt_pos.2 two_pos
  have h1k : 1 + singularModulusTwo = √2 := by rw [singularModulusTwo_def]; ring
  have hE' : legendreEc √(1 - singularModulusTwo ^ 2) =
      (2 * legendreEc singularModulusTwo -
        (1 - singularModulusTwo ^ 2) * legendreK singularModulusTwo) / √2 := by
    rw [← two_mul_sqrt_singularModulusTwo_div_one_add,
      legendreEc_two_mul_sqrt_div_one_add hk0.le hk1, h1k]
  have hleg := legendre_relation hk0 hk1
  have h1mk2 : 1 - singularModulusTwo ^ 2 = 2 * √2 - 2 := by
    rw [singularModulusTwo_def]; linear_combination -hsq2
  rw [legendreK_compl_singularModulusTwo, hE', h1mk2] at hleg
  have h1 : 4 * legendreK singularModulusTwo * legendreEc singularModulusTwo -
      2 * √2 * legendreK singularModulusTwo ^ 2 = √2 * π / 2 := by
    have h := congrArg (fun z ↦ √2 * z) hleg
    rw [mul_sub, mul_add] at h
    have hmul : √2 * ((2 * legendreEc singularModulusTwo -
        (2 * √2 - 2) * legendreK singularModulusTwo) / √2 * legendreK singularModulusTwo) =
        (2 * legendreEc singularModulusTwo -
          (2 * √2 - 2) * legendreK singularModulusTwo) * legendreK singularModulusTwo := by
      field_simp [hs2.ne']
    rw [hmul] at h
    linear_combination h +
      (legendreK singularModulusTwo ^ 2 -
        legendreK singularModulusTwo * legendreEc singularModulusTwo) * hsq2
  apply mul_left_cancel₀ (show (4 * √2 : ℝ) ≠ 0 by positivity)
  have hrhs : 4 * √2 * ((√2 / 2) * legendreK singularModulusTwo ^ 2 + π / (4 * √2)) =
      2 * √2 ^ 2 * legendreK singularModulusTwo ^ 2 + π := by
    field_simp [hs2.ne']; ring
  rw [hrhs]
  linear_combination √2 * h1 + (π / 2) * hsq2

/-! ### Jacobi's degree-3 modular transformation -/

private lemma deg3_bounds {u : ℝ} (hu_lo : -1 / 16 < u) (hu_hi : u < 1) :
    0 < 1 + 2 * u ∧ |u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3| < 1 ∧
      |u ^ 3 * (2 + u) / (1 + 2 * u)| < 1 := by
  have h12u : 0 < 1 + 2 * u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h2pu : 0 < 2 + u := by linarith
  have hL_hi : u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3 < 1 := by
    rw [div_lt_one (pow_pos h12u 3)]
    have hfac : (1 + 2 * u) ^ 3 - u * (2 + u) ^ 3 = (1 - u) ^ 3 * (1 + u) := by ring
    linarith [mul_pos (pow_pos h1mu 3) h1pu]
  have hL_lo : -1 < u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos h12u 3)]
    rcases le_or_gt 0 u with hu0 | hu0
    · linarith [mul_nonneg hu0 (pow_nonneg h2pu.le 3), pow_pos h12u 3]
    · have h1 : (2 + u) ^ 3 < 8 := by
        calc (2 + u) ^ 3 < (2 : ℝ) ^ 3 := pow_lt_pow_left₀ (by linarith) h2pu.le (by norm_num)
          _ = 8 := by norm_num
      have h2 : -u * (2 + u) ^ 3 < (1 / 16) * 8 := by nlinarith [pow_pos h2pu 3]
      have h3 : (7 / 8 : ℝ) ^ 3 < (1 + 2 * u) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith
  have hX_hi : u ^ 3 * (2 + u) / (1 + 2 * u) < 1 := by
    rw [div_lt_one h12u]
    have hfac : (1 + 2 * u) - u ^ 3 * (2 + u) = (1 - u) * (1 + u) ^ 3 := by ring
    linarith [mul_pos h1mu (pow_pos h1pu 3)]
  have hX_lo : -1 < u ^ 3 * (2 + u) / (1 + 2 * u) := by
    rw [lt_div_iff₀ h12u]
    rcases le_or_gt 0 u with hu0 | hu0
    · linarith [mul_nonneg (pow_nonneg hu0 3) h2pu.le]
    · have hu2 : u ^ 2 < 1 := by nlinarith
      have hu3 : -1 / 16 < u ^ 3 := by nlinarith
      nlinarith
  exact ⟨h12u, abs_lt.mpr ⟨hL_lo, hL_hi⟩, abs_lt.mpr ⟨hX_lo, hX_hi⟩⟩

private lemma hasDerivAt_deg3_L {u : ℝ} (h12u : 1 + 2 * u ≠ 0) :
    HasDerivAt (fun t ↦ t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3)
      (2 * (2 + u) ^ 2 * (1 - u) ^ 2 / (1 + 2 * u) ^ 4) u ∧
    HasDerivAt (fun t ↦ 2 * (2 + t) ^ 2 * (1 - t) ^ 2 / (1 + 2 * t) ^ 4)
      (-36 * (2 + u) * (1 - u) / (1 + 2 * u) ^ 5) u := by
  have hd_2pu : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 u := (hasDerivAt_id u).const_add 2
  have hd_1mu : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
  have hd_12u : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
  constructor
  · refine (((hasDerivAt_id u).mul (hd_2pu.pow 3)).div (hd_12u.pow 3)
      (pow_ne_zero 3 h12u)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 h12u)) (pow_ne_zero 4 h12u)]; ring
  · refine ((((hd_2pu.pow 2).const_mul 2).mul (hd_1mu.pow 2)).div (hd_12u.pow 4)
      (pow_ne_zero 4 h12u)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 4 h12u)) (pow_ne_zero 5 h12u)]; ring

private lemma hasDerivAt_deg3_X {u : ℝ} (h12u : 1 + 2 * u ≠ 0) :
    HasDerivAt (fun t ↦ t ^ 3 * (2 + t) / (1 + 2 * t))
      (6 * u ^ 2 * (1 + u) ^ 2 / (1 + 2 * u) ^ 2) u ∧
    HasDerivAt (fun t ↦ 6 * t ^ 2 * (1 + t) ^ 2 / (1 + 2 * t) ^ 2)
      (12 * u * (1 + u) * (1 + 2 * u + 2 * u ^ 2) / (1 + 2 * u) ^ 3) u := by
  have hd_2pu : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 u := (hasDerivAt_id u).const_add 2
  have hd_1pu : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hd_12u : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
  constructor
  · refine (((hasDerivAt_pow 3 u).mul hd_2pu).div hd_12u h12u).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 h12u) (pow_ne_zero 2 h12u)]; ring
  · refine ((((hasDerivAt_pow 2 u).const_mul 6).mul (hd_1pu.pow 2)).div (hd_12u.pow 2)
      (pow_ne_zero 2 h12u)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 h12u)) (pow_ne_zero 3 h12u)]; ring

private lemma deg3_algebra_f {t P0 P1 P2 : ℝ} (h12t : 1 + 2 * t ≠ 0) (h1pt : 1 + t ≠ 0)
    (h1mt : 1 - t ≠ 0) (h2pt : 2 + t ≠ 0)
    (hgauss : (t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3) * (1 - t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3) * P2 +
      (1 - 2 * (t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3)) * P1 - (1 / 4) * P0 = 0) :
    let Bp := 2 * (2 + t) ^ 2 * (1 - t) ^ 2 / (1 + 2 * t) ^ 4
    let Bpp := -36 * (2 + t) * (1 - t) / (1 + 2 * t) ^ 5
    let yp := 0 * P0 + 1 * Bp * P1
    let ypp := 0 * P0 + (2 * 0 * Bp + 1 * Bpp) * P1 + 1 * Bp ^ 2 * P2
    t * yp + t ^ 2 * ypp = t *
      ((7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) / (1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4) *
        (t * yp) + (2 - t - t ^ 2) / (1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3) * P0) := by
  dsimp only
  set q := 1 + 2 * t
  have h1m : 1 - t * (2 + t) ^ 3 / q ^ 3 = (1 - t) ^ 3 * (1 + t) / q ^ 3 := by
    rw [one_sub_div (pow_ne_zero 3 h12t)]; congr 1; dsimp only [q]; ring
  have hg2 : t * (2 + t) ^ 3 * ((1 - t) ^ 3 * (1 + t)) * P2 +
      (q ^ 3 - 2 * t * (2 + t) ^ 3) * q ^ 3 * P1 - (1 / 4) * q ^ 6 * P0 = 0 := by
    rw [h1m] at hgauss
    have h := congrArg (fun z ↦ q ^ 6 * z) hgauss
    have h1 : q ^ 6 * (t * (2 + t) ^ 3 / q ^ 3 * ((1 - t) ^ 3 * (1 + t) / q ^ 3) * P2) =
        t * (2 + t) ^ 3 * ((1 - t) ^ 3 * (1 + t)) * P2 := by field_simp [h12t]
    have h2 : q ^ 6 * ((1 - 2 * (t * (2 + t) ^ 3 / q ^ 3)) * P1) =
        (q ^ 3 - 2 * t * (2 + t) ^ 3) * q ^ 3 * P1 := by field_simp [h12t]
    linear_combination h - h1 - h2
  rw [show 1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4 = (1 - t) * (1 + t) * q * (2 + t) / 2 by
      dsimp only [q]; ring,
    show 1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3 = (1 + t) * q ^ 2 by dsimp only [q]; ring]
  set D := (1 - t) * (1 + t) * (2 + t) * q ^ 8
  apply mul_left_cancel₀ (show D ≠ 0 by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1mt h1pt) h2pt) (pow_ne_zero 8 h12t))
  have hl : D * (t * (0 * P0 + 1 * (2 * (2 + t) ^ 2 * (1 - t) ^ 2 / q ^ 4) * P1) +
      t ^ 2 * (0 * P0 + (2 * 0 * (2 * (2 + t) ^ 2 * (1 - t) ^ 2 / q ^ 4) +
        1 * (-36 * (2 + t) * (1 - t) / q ^ 5)) * P1 +
        1 * (2 * (2 + t) ^ 2 * (1 - t) ^ 2 / q ^ 4) ^ 2 * P2)) =
      (1 - t) * (1 + t) * (2 + t) * (t * (2 * (2 + t) ^ 2 * (1 - t) ^ 2 * q ^ 4) * P1 +
        t ^ 2 * (-36 * (2 + t) * (1 - t) * q ^ 3 * P1 +
          (2 * (2 + t) ^ 2 * (1 - t) ^ 2) ^ 2 * P2)) := by
    dsimp only [D]; field_simp [h12t]; ring
  have hr : D * (t * ((7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) /
        ((1 - t) * (1 + t) * q * (2 + t) / 2) *
        (t * (0 * P0 + 1 * (2 * (2 + t) ^ 2 * (1 - t) ^ 2 / q ^ 4) * P1)) +
      (2 - t - t ^ 2) / ((1 + t) * q ^ 2) * P0)) =
      t * (2 * (7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) *
        (t * (2 * (2 + t) ^ 2 * (1 - t) ^ 2) * q ^ 3) * P1 +
        (1 - t) * (2 + t) * (2 - t - t ^ 2) * q ^ 6 * P0) := by
    dsimp only [D]; field_simp [h12t, h1mt, h1pt, h2pt]; ring
  rw [hl, hr]; dsimp only [q] at hg2 ⊢
  linear_combination 4 * t * (2 + t) ^ 2 * (1 - t) ^ 2 * hg2

private lemma deg3_algebra_g {t P0 P1 P2 : ℝ} (h12t : 1 + 2 * t ≠ 0) (h1pt : 1 + t ≠ 0)
    (h1mt : 1 - t ≠ 0) (h2pt : 2 + t ≠ 0)
    (hgauss : (t ^ 3 * (2 + t) / (1 + 2 * t)) * (1 - t ^ 3 * (2 + t) / (1 + 2 * t)) * P2 +
      (1 - 2 * (t ^ 3 * (2 + t) / (1 + 2 * t))) * P1 - (1 / 4) * P0 = 0) :
    let Bp := 6 * t ^ 2 * (1 + t) ^ 2 / (1 + 2 * t) ^ 2
    let Bpp := 12 * t * (1 + t) * (1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t) ^ 3
    let yp := 2 * P0 + (1 + 2 * t) * Bp * P1
    let ypp := 0 * P0 + (2 * 2 * Bp + (1 + 2 * t) * Bpp) * P1 + (1 + 2 * t) * Bp ^ 2 * P2
    t * yp + t ^ 2 * ypp = t *
      ((7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) / (1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4) *
        (t * yp) + (2 - t - t ^ 2) / (1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3) * ((1 + 2 * t) * P0)) := by
  dsimp only
  set q := 1 + 2 * t
  have hg2 : t ^ 3 * (2 + t) * (q - t ^ 3 * (2 + t)) * P2 +
      (q - 2 * t ^ 3 * (2 + t)) * q * P1 - (1 / 4) * q ^ 2 * P0 = 0 := by
    have h := congrArg (fun z ↦ q ^ 2 * z) hgauss
    have h1 : q ^ 2 * (t ^ 3 * (2 + t) / q * (1 - t ^ 3 * (2 + t) / q) * P2) =
        t ^ 3 * (2 + t) * (q - t ^ 3 * (2 + t)) * P2 := by field_simp [h12t]
    have h2 : q ^ 2 * ((1 - 2 * (t ^ 3 * (2 + t) / q)) * P1) =
        (q - 2 * t ^ 3 * (2 + t)) * q * P1 := by field_simp [h12t]
    linear_combination h - h1 - h2
  rw [show 1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4 = (1 - t) * (1 + t) * q * (2 + t) / 2 by
      dsimp only [q]; ring,
    show 1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3 = (1 + t) * q ^ 2 by dsimp only [q]; ring]
  set D := (1 - t) * (1 + t) * (2 + t) * q ^ 3
  apply mul_left_cancel₀ (show D ≠ 0 by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1mt h1pt) h2pt) (pow_ne_zero 3 h12t))
  have hl : D * (t * (2 * P0 + q * (6 * t ^ 2 * (1 + t) ^ 2 / q ^ 2) * P1) +
      t ^ 2 * (0 * P0 + (2 * 2 * (6 * t ^ 2 * (1 + t) ^ 2 / q ^ 2) +
        q * (12 * t * (1 + t) * (1 + 2 * t + 2 * t ^ 2) / q ^ 3)) * P1 +
        q * (6 * t ^ 2 * (1 + t) ^ 2 / q ^ 2) ^ 2 * P2)) =
      (1 - t) * (1 + t) * (2 + t) * (t * (2 * q ^ 3 * P0 + 6 * t ^ 2 * (1 + t) ^ 2 * q ^ 2 * P1) +
        t ^ 2 * ((24 * t ^ 2 * (1 + t) ^ 2 * q +
          12 * t * (1 + t) * (1 + 2 * t + 2 * t ^ 2) * q) * P1 +
          (6 * t ^ 2 * (1 + t) ^ 2) ^ 2 * P2)) := by
    dsimp only [D]; field_simp [h12t]; ring
  have hr : D * (t * ((7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) /
        ((1 - t) * (1 + t) * q * (2 + t) / 2) *
        (t * (2 * P0 + q * (6 * t ^ 2 * (1 + t) ^ 2 / q ^ 2) * P1)) +
      (2 - t - t ^ 2) / ((1 + t) * q ^ 2) * (q * P0))) =
      t * (2 * (7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) *
        (t * (2 * q ^ 2 * P0 + 6 * t ^ 2 * (1 + t) ^ 2 * q * P1)) +
        (1 - t) * (2 + t) * (2 - t - t ^ 2) * q ^ 2 * P0) := by
    dsimp only [D]; field_simp [h12t, h1mt, h1pt, h2pt]
  rw [hl, hr]; dsimp only [q] at hg2 ⊢
  linear_combination 36 * t ^ 3 * (1 + t) ^ 2 * hg2

/-- **Jacobi's degree-$3$ hypergeometric transformation**: for $-1/16 < u < 1$,
$${}_2F_1\!\left(\tfrac{1}{2}, \tfrac{1}{2}; 1; \frac{u(2 + u)^3}{(1 + 2u)^3}\right)
  = (1 + 2u)\,{}_2F_1\!\left(\tfrac{1}{2}, \tfrac{1}{2}; 1; \frac{u^3(2 + u)}{1 + 2u}\right).$$ -/
theorem ordinaryHypergeometric_half_degree_three {u : ℝ} (hu_lo : -1 / 16 < u) (hu_hi : u < 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) =
      (1 + 2 * u) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (u ^ 3 * (2 + u) / (1 + 2 * u)) := by
  let Φ : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  let L₃ : ℝ → ℝ := fun t ↦ t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3
  let X₃ : ℝ → ℝ := fun t ↦ t ^ 3 * (2 + t) / (1 + 2 * t)
  let f₃ : ℝ → ℝ := fun t ↦ Φ (L₃ t)
  let g₃ : ℝ → ℝ := fun t ↦ (1 + 2 * t) * Φ (X₃ t)
  let b₃ : ℝ → ℝ := fun t ↦
    (7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) / (1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4)
  let c₃ : ℝ → ℝ := fun t ↦ (2 - t - t ^ 2) / (1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3)
  have hΦ := analyticOnNhd_ordinaryHypergeometric_half
  have hf₃_an : AnalyticOnNhd ℝ f₃ (Ioo (-1 / 16) 1) := by
    intro t ⟨ht_lo, ht_hi⟩
    obtain ⟨h12t, hLt, _⟩ := deg3_bounds ht_lo ht_hi
    have hL_an : AnalyticAt ℝ L₃ t :=
      (analyticAt_id.mul ((analyticAt_const.add analyticAt_id).pow 3)).div
        ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow 3) (pow_ne_zero 3 h12t.ne')
    exact (hΦ (L₃ t) (abs_lt.mp hLt)).comp hL_an
  have hg₃_an : AnalyticOnNhd ℝ g₃ (Ioo (-1 / 16) 1) := by
    intro t ⟨ht_lo, ht_hi⟩
    obtain ⟨h12t, _, hXt⟩ := deg3_bounds ht_lo ht_hi
    have hX_an : AnalyticAt ℝ X₃ t :=
      ((analyticAt_id.pow 3).mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) h12t.ne'
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul
      ((hΦ (X₃ t) (abs_lt.mp hXt)).comp hX_an)
  have hb₃_an : AnalyticAt ℝ b₃ 0 := by
    have hnum : AnalyticAt ℝ (fun t : ℝ ↦ 7 / 2 + 3 * t + (3 / 2) * t ^ 2 + t ^ 3) 0 :=
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
        (analyticAt_const.mul (analyticAt_id.pow 2))).add (analyticAt_id.pow 3))
    have hden : AnalyticAt ℝ (fun t : ℝ ↦ 1 + (5 / 2) * t - (5 / 2) * t ^ 3 - t ^ 4) 0 :=
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub
        (analyticAt_const.mul (analyticAt_id.pow 3))).sub (analyticAt_id.pow 4))
    exact hnum.div hden (by norm_num)
  have hc₃_an : AnalyticAt ℝ c₃ 0 := by
    have hnum : AnalyticAt ℝ (fun t : ℝ ↦ 2 - t - t ^ 2) 0 :=
      (analyticAt_const.sub analyticAt_id).sub (analyticAt_id.pow 2)
    have hden : AnalyticAt ℝ (fun t : ℝ ↦ 1 + 5 * t + 8 * t ^ 2 + 4 * t ^ 3) 0 :=
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
        (analyticAt_const.mul (analyticAt_id.pow 2))).add
        (analyticAt_const.mul (analyticAt_id.pow 3)))
    exact hnum.div hden (by norm_num)
  have hf₃_ode : ∀ᶠ t in 𝓝 (0 : ℝ),
      t * deriv (fun s ↦ s * deriv f₃ s) t = t * (b₃ t * (t * deriv f₃ t) + c₃ t * f₃ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 / 16) 1)]
      with t ht
    obtain ⟨h12t, hLt, _⟩ := deg3_bounds ht.1 ht.2
    have ⟨hd1, hd2⟩ := deriv_and_second_deriv_mul_comp (G := Φ)
      (A := fun _ ↦ 1) (A' := fun _ ↦ 0) (A'' := fun _ ↦ 0) (B := L₃)
      (B' := fun s ↦ 2 * (2 + s) ^ 2 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4)
      (B'' := fun s ↦ -36 * (2 + s) * (1 - s) / (1 + 2 * s) ^ 5)
      isOpen_Ioo (fun s hs ↦ hΦ (L₃ s) (abs_lt.mp (deg3_bounds hs.1 hs.2).2.1))
      (fun s _ ↦ hasDerivAt_const s 1) (fun s _ ↦ hasDerivAt_const s 0)
      (fun s hs ↦ (hasDerivAt_deg3_L (deg3_bounds hs.1 hs.2).1.ne').1)
      (fun s hs ↦ (hasDerivAt_deg3_L (deg3_bounds hs.1 hs.2).1.ne').2) (x := t) ht
    have hf₃_eq : f₃ = fun s ↦ 1 * Φ (L₃ s) := by ext s; simp [f₃]
    rw [euler_deriv_eq (hf₃_an t ht)]; rw [← hf₃_eq] at hd1 hd2; rw [hd1, hd2]
    exact deg3_algebra_f h12t.ne' (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])
      (ordinaryHypergeometric_half_ode hLt)
  have hg₃_ode : ∀ᶠ t in 𝓝 (0 : ℝ),
      t * deriv (fun s ↦ s * deriv g₃ s) t = t * (b₃ t * (t * deriv g₃ t) + c₃ t * g₃ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 / 16) 1)]
      with t ht
    obtain ⟨h12t, _, hXt⟩ := deg3_bounds ht.1 ht.2
    have ⟨hd1, hd2⟩ := deriv_and_second_deriv_mul_comp (G := Φ)
      (A := fun s ↦ 1 + 2 * s) (A' := fun _ ↦ 2) (A'' := fun _ ↦ 0) (B := X₃)
      (B' := fun s ↦ 6 * s ^ 2 * (1 + s) ^ 2 / (1 + 2 * s) ^ 2)
      (B'' := fun s ↦ 12 * s * (1 + s) * (1 + 2 * s + 2 * s ^ 2) / (1 + 2 * s) ^ 3)
      isOpen_Ioo (fun s hs ↦ hΦ (X₃ s) (abs_lt.mp (deg3_bounds hs.1 hs.2).2.2))
      (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul 2).const_add 1)
      (fun s _ ↦ hasDerivAt_const s 2)
      (fun s hs ↦ (hasDerivAt_deg3_X (deg3_bounds hs.1 hs.2).1.ne').1)
      (fun s hs ↦ (hasDerivAt_deg3_X (deg3_bounds hs.1 hs.2).1.ne').2) (x := t) ht
    rw [euler_deriv_eq (hg₃_an t ht), hd1, hd2]
    exact deg3_algebra_g h12t.ne' (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])
      (ordinaryHypergeometric_half_ode hXt)
  exact eqOn_Ioo_of_euler_ode (by norm_num) (by norm_num) hf₃_an hg₃_an hb₃_an hc₃_an
    (by simp [f₃, g₃, L₃, X₃]) hf₃_ode hg₃_ode ⟨hu_lo, hu_hi⟩

/-- **Jacobi's degree-$3$ transformation of $K$**: for $0 < u < 1$,
$$K\!\left(\sqrt{\frac{u(2 + u)^3}{(1 + 2u)^3}}\right)
  = (1 + 2u)\, K\!\left(\sqrt{\frac{u^3(2 + u)}{1 + 2u}}\right).$$ -/
theorem legendreK_degree_three {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    legendreK √(u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) =
      (1 + 2 * u) * legendreK √(u ^ 3 * (2 + u) / (1 + 2 * u)) := by
  obtain ⟨_, hL, hX⟩ := deg3_bounds (by linarith : -1 / 16 < u) hu1
  have hL0 : 0 ≤ u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3 := by positivity
  have hX0 : 0 ≤ u ^ 3 * (2 + u) / (1 + 2 * u) := by positivity
  have hL1 : √(u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) ^ 2 < 1 := by
    rw [sq_sqrt hL0]; exact (abs_lt.mp hL).2
  have hX1 : √(u ^ 3 * (2 + u) / (1 + 2 * u)) ^ 2 < 1 := by
    rw [sq_sqrt hX0]; exact (abs_lt.mp hX).2
  rw [legendreK_eq_ordinaryHypergeometric hL1, legendreK_eq_ordinaryHypergeometric hX1,
    sq_sqrt hL0, sq_sqrt hX0, ordinaryHypergeometric_half_degree_three (by linarith) hu1]
  ring

/-- **Jacobi's degree-$3$ transformation of $E$**: for $0 < u < 1$,
$$E\!\left(\sqrt{\frac{u(2 + u)^3}{(1 + 2u)^3}}\right)
  = \frac{3\,E\!\left(\sqrt{\frac{u^3(2 + u)}{1 + 2u}}\right)
      - 2(1 - u^2)\,K\!\left(\sqrt{\frac{u^3(2 + u)}{1 + 2u}}\right)}{1 + 2u}.$$ -/
theorem legendreEc_degree_three {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    legendreEc √(u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) =
      (3 * legendreEc √(u ^ 3 * (2 + u) / (1 + 2 * u)) -
        2 * (1 - u ^ 2) * legendreK √(u ^ 3 * (2 + u) / (1 + 2 * u))) / (1 + 2 * u) := by
  obtain ⟨h12u, hL_abs, hX_abs⟩ := deg3_bounds (by linarith : -1 / 16 < u) hu1
  set L := u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3
  set X := u ^ 3 * (2 + u) / (1 + 2 * u)
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hX0 : 0 < X := by dsimp only [X]; positivity
  have hL1 : √L ^ 2 < 1 := by rw [sq_sqrt hL0.le]; exact (abs_lt.mp hL_abs).2
  have hX1 : √X ^ 2 < 1 := by rw [sq_sqrt hX0.le]; exact (abs_lt.mp hX_abs).2
  have hleft := (hasDerivAt_legendreK hL1).comp u (((hasDerivAt_deg3_L h12u.ne').1).sqrt hL0.ne')
  have hright := (by simpa using ((hasDerivAt_id u).const_mul 2).const_add 1 :
      HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 u).mul
    ((hasDerivAt_legendreK hX1).comp u (((hasDerivAt_deg3_X h12u.ne').1).sqrt hX0.ne'))
  have heq : (fun t : ℝ ↦ legendreK √(t * (2 + t) ^ 3 / (1 + 2 * t) ^ 3)) =ᶠ[𝓝 u]
      fun t ↦ (1 + 2 * t) * legendreK √(t ^ 3 * (2 + t) / (1 + 2 * t)) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht; exact legendreK_degree_three ht.1 ht.2
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply, sq_sqrt hL0.le, sq_sqrt hX0.le] at hderiv
  rw [legendreK_degree_three hu0 hu1] at hderiv
  have h1mL : 1 - L = (1 - u) ^ 3 * (1 + u) / (1 + 2 * u) ^ 3 := by
    dsimp only [L]; rw [one_sub_div (pow_ne_zero 3 h12u.ne')]; congr 1; ring
  have h1mX : 1 - X = (1 - u) * (1 + u) ^ 3 / (1 + 2 * u) := by
    dsimp only [X]; rw [one_sub_div h12u.ne']; congr 1; ring
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h2pu : 0 < 2 + u := by linarith
  have hL_coeff : (legendreEc √L - (1 - L) * ((1 + 2 * u) * legendreK √X)) /
      (√L * (1 - L)) * (2 * (2 + u) ^ 2 * (1 - u) ^ 2 / (1 + 2 * u) ^ 4 / (2 * √L)) =
      (1 + 2 * u) ^ 2 * (legendreEc √L - (1 - L) * ((1 + 2 * u) * legendreK √X)) /
        (u * (2 + u) * (1 - u) * (1 + u)) := by
    have hden : √L * (1 - L) * (2 * √L) = 2 * L * (1 - L) := by
      calc √L * (1 - L) * (2 * √L) = 2 * √L ^ 2 * (1 - L) := by ring
        _ = 2 * L * (1 - L) := by rw [sq_sqrt hL0.le]
    rw [div_mul_div_comm, hden]; dsimp only [L]; rw [h1mL]
    field_simp [hu0.ne', h2pu.ne', h1mu.ne', h1pu.ne', h12u.ne']
  have hX_coeff : (legendreEc √X - (1 - X) * legendreK √X) /
      (√X * (1 - X)) * (6 * u ^ 2 * (1 + u) ^ 2 / (1 + 2 * u) ^ 2 / (2 * √X)) =
      3 * (legendreEc √X - (1 - X) * legendreK √X) /
        (u * (2 + u) * (1 - u) * (1 + u)) := by
    have hden : √X * (1 - X) * (2 * √X) = 2 * X * (1 - X) := by
      calc √X * (1 - X) * (2 * √X) = 2 * √X ^ 2 * (1 - X) := by ring
        _ = 2 * X * (1 - X) := by rw [sq_sqrt hX0.le]
    rw [div_mul_div_comm, hden]; dsimp only [X]; rw [h1mX]
    field_simp [hu0.ne', h2pu.ne', h1mu.ne', h1pu.ne', h12u.ne']; ring
  rw [hL_coeff, hX_coeff, h1mL, h1mX] at hderiv
  field_simp [hu0.ne', h2pu.ne', h1mu.ne', h1pu.ne', h12u.ne'] at hderiv ⊢
  apply mul_left_cancel₀ h12u.ne'; linear_combination hderiv

/-! ### Degree-5 modular transformation on $X_0(10)$ -/

/-- The modular parameter $x(Y) = \frac{32Y}{1 + 32Y + \sqrt{1 + 64Y}}$ inverting
$Y = \frac{x}{16(1 - x)^2}$ on $(-1/64, \infty) \to (-1, 1)$. -/
@[expose] noncomputable def modParamX (Y : ℝ) : ℝ :=
  32 * Y / (1 + 32 * Y + √(1 + 64 * Y))

/-- Defining formula for `modParamX`. -/
theorem modParamX_def (Y : ℝ) :
    modParamX Y = 32 * Y / (1 + 32 * Y + √(1 + 64 * Y)) := rfl

/-- Value of `modParamX` at `0`. -/
@[simp, grind =]
theorem modParamX_zero : modParamX 0 = 0 := by simp [modParamX_def]

private lemma sqrt_one_add_sixtyFour_props {Y : ℝ} (hY : -1 / 64 < Y) :
    0 < 1 + 64 * Y ∧ 0 < √(1 + 64 * Y) ∧ 0 < √(1 + 64 * Y) + 1 ∧
      √(1 + 64 * Y) ^ 2 = 1 + 64 * Y := by
  have h164 : 0 < 1 + 64 * Y := by linarith
  have hS : 0 < √(1 + 64 * Y) := sqrt_pos.2 h164
  exact ⟨h164, hS, by linarith, sq_sqrt h164.le⟩

/-- Rational-radical expression $x(Y) = \frac{\sqrt{1 + 64Y} - 1}{\sqrt{1 + 64Y} + 1}$ for
$Y > -1 / 64$. -/
theorem modParamX_eq_sub_div_add {Y : ℝ} (hY : -1 / 64 < Y) :
    modParamX Y = (√(1 + 64 * Y) - 1) / (√(1 + 64 * Y) + 1) := by
  obtain ⟨_, _, hS1, hS2⟩ := sqrt_one_add_sixtyFour_props hY
  set S := √(1 + 64 * Y)
  rw [modParamX_def, show 1 + 32 * Y + S = (S + 1) ^ 2 / 2 by linear_combination -hS2 / 2,
    show 32 * Y = (S - 1) * (S + 1) / 2 by linear_combination -hS2 / 2]
  field_simp [hS1.ne']

private lemma modParamX_props {Y : ℝ} (hY : -1 / 64 < Y) :
    |modParamX Y| < 1 ∧ 0 < 1 - modParamX Y ∧
      1 - modParamX Y = 2 / (√(1 + 64 * Y) + 1) ∧
      modParamX Y / (16 * (1 - modParamX Y) ^ 2) = Y := by
  obtain ⟨_, hS, hS1, hS2⟩ := sqrt_one_add_sixtyFour_props hY
  set S := √(1 + 64 * Y)
  have hx := modParamX_eq_sub_div_add hY
  have h1mx : 1 - modParamX Y = 2 / (S + 1) := by rw [hx]; field_simp [hS1.ne']; ring
  have h1mx_pos : 0 < 1 - modParamX Y := by rw [h1mx]; positivity
  have habs : |modParamX Y| < 1 := by
    rw [abs_lt, hx, lt_div_iff₀ hS1, div_lt_iff₀ hS1]; constructor <;> linarith
  have hinv : modParamX Y / (16 * (1 - modParamX Y) ^ 2) = Y := by
    rw [h1mx, hx]; field_simp [hS1.ne']; linear_combination (S + 1) * hS2
  exact ⟨habs, h1mx_pos, h1mx, hinv⟩

/-- For $Y > 0$, the modular parameter $x(Y)$ is strictly positive. -/
theorem modParamX_pos_of_pos {Y : ℝ} (hY : 0 < Y) : 0 < modParamX Y := by
  rw [modParamX_eq_sub_div_add (by linarith)]
  have hS : 1 < √(1 + 64 * Y) := by
    calc (1 : ℝ) = √1 := sqrt_one.symm
      _ < √(1 + 64 * Y) := sqrt_lt_sqrt zero_le_one (by linarith)
  exact div_pos (by linarith) (by linarith)

/-- Left-inverse property of `modParamX`: for $x \in (-1, 1)$ and $Y = \frac{x}{16(1 - x)^2}$,
one has $x(Y) = x$. -/
theorem modParamX_of_eq_div {x Y : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1)
    (hY : Y = x / (16 * (1 - x) ^ 2)) : modParamX Y = x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have h164 : 1 + 64 * Y = ((1 + x) / (1 - x)) ^ 2 := by rw [hY]; field_simp [h1mx.ne']; ring
  have hY_gt : -1 / 64 < Y := by linarith [sq_pos_of_pos (div_pos h1px h1mx)]
  rw [modParamX_eq_sub_div_add hY_gt, h164, sqrt_sq (div_pos h1px h1mx).le]
  field_simp [h1mx.ne']; ring

private lemma analyticAt_modParamX {Y : ℝ} (hY : -1 / 64 < Y) : AnalyticAt ℝ modParamX Y := by
  obtain ⟨h164, _, _, hS2⟩ := sqrt_one_add_sixtyFour_props hY
  have hlin : AnalyticAt ℝ (fun t : ℝ ↦ 1 + 64 * t) Y :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hS : AnalyticAt ℝ (fun t ↦ √(1 + 64 * t)) Y :=
    (analyticAt_sqrt_of_pos h164).comp_of_eq hlin rfl
  have hden : 1 + 32 * Y + √(1 + 64 * Y) ≠ 0 := by
    rw [show 1 + 32 * Y + √(1 + 64 * Y) = (√(1 + 64 * Y) + 1) ^ 2 / 2 by
      linear_combination -hS2 / 2]
    positivity
  exact (analyticAt_const.mul analyticAt_id).div
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add hS) hden

private lemma hasDerivAt_modParamX {Y : ℝ} (hY : -1 / 64 < Y) :
    HasDerivAt modParamX (64 / (√(1 + 64 * Y) * (√(1 + 64 * Y) + 1) ^ 2)) Y ∧
    HasDerivAt (fun t ↦ 64 / (√(1 + 64 * t) * (√(1 + 64 * t) + 1) ^ 2))
      (-2048 * (3 * √(1 + 64 * Y) + 1) / (√(1 + 64 * Y) ^ 3 * (√(1 + 64 * Y) + 1) ^ 3)) Y := by
  obtain ⟨h164, hS, hS1, _⟩ := sqrt_one_add_sixtyFour_props hY
  set S := √(1 + 64 * Y)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + 64 * t) 64 Y := by
    simpa using ((hasDerivAt_id Y).const_mul 64).const_add 1
  have hd_S : HasDerivAt (fun t : ℝ ↦ √(1 + 64 * t)) (32 / S) Y := by
    refine (hd_lin.sqrt h164.ne').congr_deriv ?_; field_simp [hS.ne']; ring
  constructor
  · have hq : HasDerivAt (fun t : ℝ ↦ (√(1 + 64 * t) - 1) / (√(1 + 64 * t) + 1))
        (64 / (S * (S + 1) ^ 2)) Y := by
      refine ((hd_S.sub_const 1).div (hd_S.add_const 1) hS1.ne').congr_deriv ?_
      change (32 / S * (S + 1) - (S - 1) * (32 / S)) / (S + 1) ^ 2 = 64 / (S * (S + 1) ^ 2)
      field_simp [hS.ne', hS1.ne']; ring
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hY] with t ht; exact modParamX_eq_sub_div_add ht
  · refine (hasDerivAt_const Y (64 : ℝ) |>.div
      (hd_S.mul ((hd_S.add_const 1).pow 2))
      (mul_ne_zero hS.ne' (pow_ne_zero 2 hS1.ne'))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    change (0 * (S * (S + 1) ^ 2) - 64 * (32 / S * (S + 1) ^ 2 + S * (2 * (S + 1) ^ 1 * (32 / S))))
      / (S * (S + 1) ^ 2) ^ 2 = -2048 * (3 * S + 1) / (S ^ 3 * (S + 1) ^ 3)
    field_simp [hS.ne', hS1.ne']; ring

private lemma analyticAt_psi {Y : ℝ} (hY : -1 / 64 < Y) :
    AnalyticAt ℝ (fun t ↦ √(1 - modParamX t) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (modParamX t)) Y := by
  obtain ⟨habs, h1mx, _, _⟩ := modParamX_props hY
  have hx_an := analyticAt_modParamX hY
  have h1mx_an : AnalyticAt ℝ (fun t ↦ 1 - modParamX t) Y := analyticAt_const.sub hx_an
  have hsqrt : AnalyticAt ℝ (fun t ↦ √(1 - modParamX t)) Y :=
    (analyticAt_sqrt_of_pos h1mx).comp_of_eq h1mx_an rfl
  have hΦ : AnalyticAt ℝ (fun t ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (modParamX t)) Y :=
    (analyticOnNhd_ordinaryHypergeometric_half (modParamX Y) (abs_lt.mp habs)).comp hx_an
  exact hsqrt.mul hΦ

private lemma psi_ode_algebra {S A P0 P1 P2 : ℝ} (hS : S ≠ 0) (hS1 : S + 1 ≠ 0) (hA : A ≠ 0)
    (hA2 : A ^ 2 = 2 / (S + 1))
    (hgauss : ((S - 1) / (S + 1)) * (2 / (S + 1)) * P2 +
      (1 - 2 * ((S - 1) / (S + 1))) * P1 - (1 / 4) * P0 = 0) :
    let Y := (S ^ 2 - 1) / 64
    let xp := 64 / (S * (S + 1) ^ 2)
    let xpp := -2048 * (3 * S + 1) / (S ^ 3 * (S + 1) ^ 3)
    let A' := -xp / (2 * A)
    let A'' := (-2 * xpp * (2 / (S + 1)) - xp ^ 2) / (4 * A ^ 3)
    Y * (1 + 64 * Y) * (A'' * P0 + (2 * A' * xp + A * xpp) * P1 + A * xp ^ 2 * P2) +
      (1 + 96 * Y) * (A' * P0 + A * xp * P1) + 4 * (A * P0) = 0 := by
  dsimp only
  have hAp : -(64 / (S * (S + 1) ^ 2)) / (2 * A) = A * (-16 / (S * (S + 1))) := by
    field_simp [hS, hS1, hA]; rw [hA2]; field_simp [hS1]; ring
  have hApp : (-2 * (-2048 * (3 * S + 1) / (S ^ 3 * (S + 1) ^ 3)) * (2 / (S + 1)) -
      (64 / (S * (S + 1) ^ 2)) ^ 2) / (4 * A ^ 3) =
      A * (256 * (5 * S + 2) / (S ^ 3 * (S + 1) ^ 2)) := by
    have hA4 : A ^ 4 = 4 / (S + 1) ^ 2 := by
      rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, hA2, div_pow]; norm_num
    rw [show A ^ 3 = A ^ 4 / A by field_simp [hA], hA4]
    field_simp [hS, hS1, hA]; ring
  rw [hAp, hApp]
  have hId : (S ^ 2 - 1) / 64 * (1 + 64 * ((S ^ 2 - 1) / 64)) *
      (A * (256 * (5 * S + 2) / (S ^ 3 * (S + 1) ^ 2)) * P0 +
        (2 * (A * (-16 / (S * (S + 1)))) * (64 / (S * (S + 1) ^ 2)) +
          A * (-2048 * (3 * S + 1) / (S ^ 3 * (S + 1) ^ 3))) * P1 +
        A * (64 / (S * (S + 1) ^ 2)) ^ 2 * P2) +
      (1 + 96 * ((S ^ 2 - 1) / 64)) *
        (A * (-16 / (S * (S + 1))) * P0 + A * (64 / (S * (S + 1) ^ 2)) * P1) +
      4 * (A * P0) =
      A * (32 / (S + 1)) * (((S - 1) / (S + 1)) * (2 / (S + 1)) * P2 +
        (1 - 2 * ((S - 1) / (S + 1))) * P1 - (1 / 4) * P0) := by
    field_simp [hS, hS1]; ring
  rw [hId, hgauss, mul_zero]

private lemma psi_ode {Y : ℝ} (hY : -1 / 64 < Y) :
    let Ψ : ℝ → ℝ := fun t ↦ √(1 - modParamX t) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (modParamX t)
    Y * (1 + 64 * Y) * deriv (deriv Ψ) Y + (1 + 96 * Y) * deriv Ψ Y + 4 * Ψ Y = 0 := by
  let Φ : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  let A : ℝ → ℝ := fun t ↦ √(1 - modParamX t)
  let xp : ℝ → ℝ := fun t ↦ 64 / (√(1 + 64 * t) * (√(1 + 64 * t) + 1) ^ 2)
  let xpp : ℝ → ℝ := fun t ↦
    -2048 * (3 * √(1 + 64 * t) + 1) / (√(1 + 64 * t) ^ 3 * (√(1 + 64 * t) + 1) ^ 3)
  let A' : ℝ → ℝ := fun t ↦ -xp t / (2 * A t)
  let A'' : ℝ → ℝ := fun t ↦ (-2 * xpp t * (1 - modParamX t) - xp t ^ 2) / (4 * A t ^ 3)
  have hA : ∀ t ∈ Ioi (-1 / 64 : ℝ), HasDerivAt A (A' t) t := fun t ht ↦
    (((hasDerivAt_modParamX ht).1.const_sub 1).sqrt (modParamX_props ht).2.1.ne').congr_deriv rfl
  have hA' : ∀ t ∈ Ioi (-1 / 64 : ℝ), HasDerivAt A' (A'' t) t := by
    intro t ht
    have h1mx := (modParamX_props ht).2.1
    have hAt : 0 < A t := sqrt_pos.2 h1mx
    have hAt2 : A t ^ 2 = 1 - modParamX t := sq_sqrt h1mx.le
    refine (((hasDerivAt_modParamX ht).2.neg).div ((hA t ht).const_mul 2)
      (by positivity)).congr_deriv ?_
    change (-xpp t * (2 * A t) - -xp t * (2 * (-xp t / (2 * A t)))) / (2 * A t) ^ 2 =
      (-2 * xpp t * (1 - modParamX t) - xp t ^ 2) / (4 * A t ^ 3)
    have h1 : (-xpp t * (2 * A t) - -xp t * (2 * (-xp t / (2 * A t)))) / (2 * A t) ^ 2 =
        (-2 * xpp t * A t ^ 2 - xp t ^ 2) / (4 * A t ^ 3) := by
      field_simp [hAt.ne']; ring
    rw [h1, hAt2]
  have ⟨hd1, hd2⟩ := deriv_and_second_deriv_mul_comp (G := Φ) (A := A) (A' := A') (A'' := A'')
    (B := modParamX) (B' := xp) (B'' := xpp) isOpen_Ioi
    (fun t ht ↦ analyticOnNhd_ordinaryHypergeometric_half _ (abs_lt.mp (modParamX_props ht).1))
    hA hA' (fun t ht ↦ (hasDerivAt_modParamX ht).1) (fun t ht ↦ (hasDerivAt_modParamX ht).2)
    (x := Y) hY
  obtain ⟨habs, h1mx_pos, h1mx_eq, _⟩ := modParamX_props hY
  obtain ⟨_, hS, hS1, hS2⟩ := sqrt_one_add_sixtyFour_props hY
  set S := √(1 + 64 * Y)
  have hAY : 0 < A Y := sqrt_pos.2 h1mx_pos
  have hAY2 : A Y ^ 2 = 2 / (S + 1) := by rw [sq_sqrt h1mx_pos.le, h1mx_eq]
  have hxY : modParamX Y = (S - 1) / (S + 1) := modParamX_eq_sub_div_add hY
  have hgauss := ordinaryHypergeometric_half_ode habs
  dsimp only at hgauss; rw [h1mx_eq, hxY] at hgauss
  change Y * (1 + 64 * Y) * deriv (deriv (fun t ↦ A t * Φ (modParamX t))) Y +
      (1 + 96 * Y) * deriv (fun t ↦ A t * Φ (modParamX t)) Y + 4 * (A Y * Φ (modParamX Y)) = 0
  rw [hd1, hd2]
  have hY_eq : Y = (S ^ 2 - 1) / 64 := by linear_combination -hS2 / 64
  have halg := psi_ode_algebra (P0 := Φ (modParamX Y)) (P1 := deriv Φ (modParamX Y))
    (P2 := deriv (deriv Φ) (modParamX Y)) hS.ne' hS1.ne' hAY.ne' hAY2
    (by simpa only [hxY] using hgauss)
  dsimp only [A'', A', xp, xpp] at halg ⊢
  rw [h1mx_eq]; simpa only [← hY_eq] using halg

private lemma deg5_bounds {w : ℝ} (hw_lo : -1 / 512 < w) (hw_hi : w < 1 / 4) :
    0 < 1 - 4 * w ∧ -1 / 64 < w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5 ∧
      -1 / 64 < w ^ 5 * (1 + w) / (1 - 4 * w) := by
  have h14w : 0 < 1 - 4 * w := by linarith
  have h1pw : 0 < 1 + w := by linarith
  have hY1 : -1 / 64 < w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5 := by
    rw [lt_div_iff₀ (pow_pos h14w 5)]
    rcases le_or_gt 0 w with hw0 | hw0
    · linarith [mul_nonneg hw0 (pow_nonneg h1pw.le 5), pow_pos h14w 5]
    · have h1 : (1 + w) ^ 5 ≤ 1 := pow_le_one₀ h1pw.le (by linarith)
      have h2 : 1 ≤ (1 - 4 * w) ^ 5 := one_le_pow₀ (by linarith)
      nlinarith
  have hY5 : -1 / 64 < w ^ 5 * (1 + w) / (1 - 4 * w) := by
    rw [lt_div_iff₀ h14w]
    rcases le_or_gt 0 w with hw0 | hw0
    · linarith [mul_nonneg (pow_nonneg hw0 5) h1pw.le]
    · have hle : (-w) ^ 5 ≤ (-w) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have hw5 : -1 / 512 ≤ w ^ 5 := by
        have hpow : (-w) ^ 5 = -(w ^ 5) := by ring
        linarith
      nlinarith
  exact ⟨h14w, hY1, hY5⟩

private lemma hasDerivAt_deg5_Y1 {w : ℝ} (h14w : 1 - 4 * w ≠ 0) :
    HasDerivAt (fun t ↦ t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5)
      ((1 + w) ^ 4 * (1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 6) w ∧
    HasDerivAt (fun t ↦ (1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / (1 - 4 * t) ^ 6)
      (50 * (1 + w) ^ 3 * (1 + 11 * w) / (1 - 4 * w) ^ 7) w := by
  have hd_1pw : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id w).const_add 1
  have hd_14w : HasDerivAt (fun t : ℝ ↦ 1 - 4 * t) (-4) w := by
    simpa using ((hasDerivAt_id w).const_mul 4).const_sub 1
  have hd_q : HasDerivAt (fun t : ℝ ↦ 1 + 22 * t - 4 * t ^ 2) (22 - 8 * w) w :=
    (by simpa using ((hasDerivAt_id w).const_mul 22).const_add 1 :
      HasDerivAt (fun t : ℝ ↦ 1 + 22 * t) 22 w).sub
      (by convert (hasDerivAt_pow 2 w).const_mul 4 using 1; ring)
  constructor
  · refine (((hasDerivAt_id w).mul (hd_1pw.pow 5)).div (hd_14w.pow 5)
      (pow_ne_zero 5 h14w)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 5 h14w)) (pow_ne_zero 6 h14w)]; ring
  · refine (((hd_1pw.pow 4).mul hd_q).div (hd_14w.pow 6)
      (pow_ne_zero 6 h14w)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 6 h14w)) (pow_ne_zero 7 h14w)]; ring

private lemma hasDerivAt_deg5_Y5 {w : ℝ} (h14w : 1 - 4 * w ≠ 0) :
    HasDerivAt (fun t ↦ t ^ 5 * (1 + t) / (1 - 4 * t))
      (5 * w ^ 4 * (1 - 2 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2) w ∧
    HasDerivAt (fun t ↦ 5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / (1 - 4 * t) ^ 2)
      (10 * w ^ 3 * (2 - 9 * w + 32 * w ^ 3) / (1 - 4 * w) ^ 3) w := by
  have hd_1pw : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id w).const_add 1
  have hd_14w : HasDerivAt (fun t : ℝ ↦ 1 - 4 * t) (-4) w := by
    simpa using ((hasDerivAt_id w).const_mul 4).const_sub 1
  have hd_q : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t - 4 * t ^ 2) (-2 - 8 * w) w :=
    (by simpa using ((hasDerivAt_id w).const_mul 2).const_sub 1 :
      HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) w).sub
      (by convert (hasDerivAt_pow 2 w).const_mul 4 using 1; ring)
  constructor
  · refine (((hasDerivAt_pow 5 w).mul hd_1pw).div hd_14w h14w).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 h14w) (pow_ne_zero 2 h14w)]; ring
  · refine ((((hasDerivAt_pow 4 w).const_mul 5).mul hd_q).div (hd_14w.pow 2)
      (pow_ne_zero 2 h14w)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 h14w)) (pow_ne_zero 3 h14w)]; ring

private lemma deg5_algebra_f {t Q0 Q1 Q2 : ℝ} (h1pt : 1 + t ≠ 0) (h14t : 1 - 4 * t ≠ 0)
    (h14t2 : 1 + 4 * t ^ 2 ≠ 0)
    (hpsi : (t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5) * (1 + 64 * (t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5)) *
      Q2 + (1 + 96 * (t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5)) * Q1 + 4 * Q0 = 0) :
    let Bp := (1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / (1 - 4 * t) ^ 6
    let Bpp := 50 * (1 + t) ^ 3 * (1 + 11 * t) / (1 - 4 * t) ^ 7
    let yp := 0 * Q0 + 1 * Bp * Q1
    let ypp := 0 * Q0 + (2 * 0 * Bp + 1 * Bpp) * Q1 + 1 * Bp ^ 2 * Q2
    t * yp + t ^ 2 * ypp = t *
      ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) / (1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4) * (t * yp) +
        (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) /
          (1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4) * Q0) := by
  dsimp only
  set q := 1 - 4 * t
  have hp2 : t * (1 + t) ^ 5 * (q ^ 5 + 64 * t * (1 + t) ^ 5) * Q2 +
      (q ^ 5 + 96 * t * (1 + t) ^ 5) * q ^ 5 * Q1 + 4 * q ^ 10 * Q0 = 0 := by
    have h := congrArg (fun z ↦ q ^ 10 * z) hpsi
    have h1 : q ^ 10 * (t * (1 + t) ^ 5 / q ^ 5 * (1 + 64 * (t * (1 + t) ^ 5 / q ^ 5)) * Q2) =
        t * (1 + t) ^ 5 * (q ^ 5 + 64 * t * (1 + t) ^ 5) * Q2 := by field_simp [h14t]
    have h2 : q ^ 10 * ((1 + 96 * (t * (1 + t) ^ 5 / q ^ 5)) * Q1) =
        (q ^ 5 + 96 * t * (1 + t) ^ 5) * q ^ 5 * Q1 := by field_simp [h14t]
    linear_combination h - h1 - h2
  rw [show 1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4 = (1 + t) * q * (1 + 4 * t ^ 2) by
      dsimp only [q]; ring,
    show 1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4 = q ^ 2 * (1 + 4 * t ^ 2) by
      dsimp only [q]; ring]
  set D := (1 + t) * (1 + 4 * t ^ 2) * q ^ 12
  apply mul_left_cancel₀ (show D ≠ 0 by
    dsimp only [D]; exact mul_ne_zero (mul_ne_zero h1pt h14t2) (pow_ne_zero 12 h14t))
  have hl : D * (t * (0 * Q0 + 1 * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / q ^ 6) * Q1) +
      t ^ 2 * (0 * Q0 + (2 * 0 * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / q ^ 6) +
        1 * (50 * (1 + t) ^ 3 * (1 + 11 * t) / q ^ 7)) * Q1 +
        1 * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / q ^ 6) ^ 2 * Q2)) =
      (1 + t) * (1 + 4 * t ^ 2) * (t * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) * q ^ 6) * Q1 +
        t ^ 2 * (50 * (1 + t) ^ 3 * (1 + 11 * t) * q ^ 5 * Q1 +
          ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2)) ^ 2 * Q2)) := by
    dsimp only [D]; field_simp [h14t]; ring
  have hr : D * (t * ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) / ((1 + t) * q * (1 + 4 * t ^ 2)) *
        (t * (0 * Q0 + 1 * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2) / q ^ 6) * Q1)) +
      (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) / (q ^ 2 * (1 + 4 * t ^ 2)) * Q0)) =
      t * ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) *
        (t * ((1 + t) ^ 4 * (1 + 22 * t - 4 * t ^ 2)) * q ^ 5) * Q1 +
        (1 + t) * (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) * q ^ 10 * Q0) := by
    dsimp only [D]; field_simp [h1pt, h14t, h14t2]; ring
  rw [hl, hr]; dsimp only [q] at hp2 ⊢
  linear_combination t * (1 + t) ^ 4 * hp2

private lemma deg5_algebra_g {t Q0 Q1 Q2 : ℝ} (h1pt : 1 + t ≠ 0) (h14t : 1 - 4 * t ≠ 0)
    (h14t2 : 1 + 4 * t ^ 2 ≠ 0)
    (hpsi : (t ^ 5 * (1 + t) / (1 - 4 * t)) * (1 + 64 * (t ^ 5 * (1 + t) / (1 - 4 * t))) *
      Q2 + (1 + 96 * (t ^ 5 * (1 + t) / (1 - 4 * t))) * Q1 + 4 * Q0 = 0) :
    let Bp := 5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / (1 - 4 * t) ^ 2
    let Bpp := 10 * t ^ 3 * (2 - 9 * t + 32 * t ^ 3) / (1 - 4 * t) ^ 3
    let yp := (-4) * Q0 + (1 - 4 * t) * Bp * Q1
    let ypp := 0 * Q0 + (2 * (-4) * Bp + (1 - 4 * t) * Bpp) * Q1 + (1 - 4 * t) * Bp ^ 2 * Q2
    t * yp + t ^ 2 * ypp = t *
      ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) / (1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4) * (t * yp) +
        (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) /
          (1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4) * ((1 - 4 * t) * Q0)) := by
  dsimp only
  set q := 1 - 4 * t
  have hp2 : t ^ 5 * (1 + t) * (q + 64 * t ^ 5 * (1 + t)) * Q2 +
      (q + 96 * t ^ 5 * (1 + t)) * q * Q1 + 4 * q ^ 2 * Q0 = 0 := by
    have h := congrArg (fun z ↦ q ^ 2 * z) hpsi
    have h1 : q ^ 2 * (t ^ 5 * (1 + t) / q * (1 + 64 * (t ^ 5 * (1 + t) / q)) * Q2) =
        t ^ 5 * (1 + t) * (q + 64 * t ^ 5 * (1 + t)) * Q2 := by field_simp [h14t]
    have h2 : q ^ 2 * ((1 + 96 * (t ^ 5 * (1 + t) / q)) * Q1) =
        (q + 96 * t ^ 5 * (1 + t)) * q * Q1 := by field_simp [h14t]
    linear_combination h - h1 - h2
  rw [show 1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4 = (1 + t) * q * (1 + 4 * t ^ 2) by
      dsimp only [q]; ring,
    show 1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4 = q ^ 2 * (1 + 4 * t ^ 2) by
      dsimp only [q]; ring]
  set D := (1 + t) * (1 + 4 * t ^ 2) * q ^ 3
  apply mul_left_cancel₀ (show D ≠ 0 by
    dsimp only [D]; exact mul_ne_zero (mul_ne_zero h1pt h14t2) (pow_ne_zero 3 h14t))
  have hl : D * (t * ((-4) * Q0 + q * (5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / q ^ 2) * Q1) +
      t ^ 2 * (0 * Q0 + (2 * (-4) * (5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / q ^ 2) +
        q * (10 * t ^ 3 * (2 - 9 * t + 32 * t ^ 3) / q ^ 3)) * Q1 +
        q * (5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / q ^ 2) ^ 2 * Q2)) =
      (1 + t) * (1 + 4 * t ^ 2) *
        (t * ((-4) * q ^ 3 * Q0 + 5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) * q ^ 2 * Q1) +
        t ^ 2 * ((-40 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) * q +
          10 * t ^ 3 * (2 - 9 * t + 32 * t ^ 3) * q) * Q1 +
          (5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2)) ^ 2 * Q2)) := by
    dsimp only [D]; field_simp [h14t]; ring
  have hr : D * (t * ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) / ((1 + t) * q * (1 + 4 * t ^ 2)) *
        (t * ((-4) * Q0 + q * (5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) / q ^ 2) * Q1)) +
      (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) / (q ^ 2 * (1 + 4 * t ^ 2)) * (q * Q0))) =
      t * ((-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) *
        (t * ((-4) * q ^ 2 * Q0 + 5 * t ^ 4 * (1 - 2 * t - 4 * t ^ 2) * q * Q1)) +
        (1 + t) * (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) * q ^ 2 * Q0) := by
    dsimp only [D]; field_simp [h1pt, h14t, h14t2]
  rw [hl, hr]; dsimp only [q] at hp2 ⊢
  linear_combination 25 * t ^ 5 * hp2

/-- **Degree-$5$ modular transformation on $X_0(10)$**: for $-1/512 < w < 1/4$, letting
$Y_1(w) = w(1 + w)^5 / (1 - 4w)^5$, $Y_5(w) = w^5(1 + w) / (1 - 4w)$, and
$\Psi(Y) = \sqrt{1 - x(Y)}\,{}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; x(Y))$, we have
$\Psi(Y_1(w)) = (1 - 4w)\,\Psi(Y_5(w))$. -/
theorem psi_degree_five {w : ℝ} (hw_lo : -1 / 512 < w) (hw_hi : w < 1 / 4) :
    √(1 - modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
          (modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)) =
      (1 - 4 * w) * (√(1 - modParamX (w ^ 5 * (1 + w) / (1 - 4 * w))) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
          (modParamX (w ^ 5 * (1 + w) / (1 - 4 * w)))) := by
  let Ψ : ℝ → ℝ := fun Y ↦ √(1 - modParamX Y) *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (modParamX Y)
  let Y₁ : ℝ → ℝ := fun t ↦ t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5
  let Y₅ : ℝ → ℝ := fun t ↦ t ^ 5 * (1 + t) / (1 - 4 * t)
  let f₅ : ℝ → ℝ := fun t ↦ Ψ (Y₁ t)
  let g₅ : ℝ → ℝ := fun t ↦ (1 - 4 * t) * Ψ (Y₅ t)
  let b₅ : ℝ → ℝ := fun t ↦
    (-7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) / (1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4)
  let c₅ : ℝ → ℝ := fun t ↦
    (-4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) /
      (1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4)
  have hf₅_an : AnalyticOnNhd ℝ f₅ (Ioo (-1 / 512) (1 / 4)) := by
    intro t ⟨ht_lo, ht_hi⟩
    obtain ⟨h14t, hY1, _⟩ := deg5_bounds ht_lo ht_hi
    have hY1_an : AnalyticAt ℝ Y₁ t :=
      (analyticAt_id.mul ((analyticAt_const.add analyticAt_id).pow 5)).div
        ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 5) (pow_ne_zero 5 h14t.ne')
    exact (analyticAt_psi hY1).comp_of_eq hY1_an rfl
  have hg₅_an : AnalyticOnNhd ℝ g₅ (Ioo (-1 / 512) (1 / 4)) := by
    intro t ⟨ht_lo, ht_hi⟩
    obtain ⟨h14t, _, hY5⟩ := deg5_bounds ht_lo ht_hi
    have hY5_an : AnalyticAt ℝ Y₅ t :=
      ((analyticAt_id.pow 5).mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h14t.ne'
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
      ((analyticAt_psi hY5).comp_of_eq hY5_an rfl)
  have hb₅_an : AnalyticAt ℝ b₅ 0 := by
    have hnum : AnalyticAt ℝ (fun t : ℝ ↦ -7 - 6 * t - 16 * t ^ 2 + 8 * t ^ 3) 0 :=
      (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).sub
        (analyticAt_const.mul (analyticAt_id.pow 2))).add
        (analyticAt_const.mul (analyticAt_id.pow 3)))
    have hden : AnalyticAt ℝ (fun t : ℝ ↦ 1 - 3 * t - 12 * t ^ 3 - 16 * t ^ 4) 0 :=
      (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).sub
        (analyticAt_const.mul (analyticAt_id.pow 3))).sub
        (analyticAt_const.mul (analyticAt_id.pow 4)))
    exact hnum.div hden (by norm_num)
  have hc₅_an : AnalyticAt ℝ c₅ 0 := by
    have hnum : AnalyticAt ℝ (fun t : ℝ ↦ -4 - 12 * t - 12 * t ^ 2 - 4 * t ^ 3) 0 :=
      (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).sub
        (analyticAt_const.mul (analyticAt_id.pow 2))).sub
        (analyticAt_const.mul (analyticAt_id.pow 3)))
    have hden : AnalyticAt ℝ (fun t : ℝ ↦ 1 - 8 * t + 20 * t ^ 2 - 32 * t ^ 3 + 64 * t ^ 4) 0 :=
      ((((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add
        (analyticAt_const.mul (analyticAt_id.pow 2))).sub
        (analyticAt_const.mul (analyticAt_id.pow 3))).add
        (analyticAt_const.mul (analyticAt_id.pow 4)))
    exact hnum.div hden (by norm_num)
  have hf₅_ode : ∀ᶠ t in 𝓝 (0 : ℝ),
      t * deriv (fun s ↦ s * deriv f₅ s) t = t * (b₅ t * (t * deriv f₅ t) + c₅ t * f₅ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 / 512) (1 / 4))] with t ht
    obtain ⟨h14t, hY1, _⟩ := deg5_bounds ht.1 ht.2
    have ⟨hd1, hd2⟩ := deriv_and_second_deriv_mul_comp (G := Ψ)
      (A := fun _ ↦ 1) (A' := fun _ ↦ 0) (A'' := fun _ ↦ 0) (B := Y₁)
      (B' := fun s ↦ (1 + s) ^ 4 * (1 + 22 * s - 4 * s ^ 2) / (1 - 4 * s) ^ 6)
      (B'' := fun s ↦ 50 * (1 + s) ^ 3 * (1 + 11 * s) / (1 - 4 * s) ^ 7)
      isOpen_Ioo (fun s hs ↦ analyticAt_psi (deg5_bounds hs.1 hs.2).2.1)
      (fun s _ ↦ hasDerivAt_const s 1) (fun s _ ↦ hasDerivAt_const s 0)
      (fun s hs ↦ (hasDerivAt_deg5_Y1 (deg5_bounds hs.1 hs.2).1.ne').1)
      (fun s hs ↦ (hasDerivAt_deg5_Y1 (deg5_bounds hs.1 hs.2).1.ne').2) (x := t) ht
    have hf₅_eq : f₅ = fun s ↦ 1 * Ψ (Y₁ s) := by ext s; simp [f₅]
    rw [euler_deriv_eq (hf₅_an t ht)]; rw [← hf₅_eq] at hd1 hd2; rw [hd1, hd2]
    exact deg5_algebra_f (by linarith [ht.1]) h14t.ne' (by positivity) (psi_ode hY1)
  have hg₅_ode : ∀ᶠ t in 𝓝 (0 : ℝ),
      t * deriv (fun s ↦ s * deriv g₅ s) t = t * (b₅ t * (t * deriv g₅ t) + c₅ t * g₅ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 / 512) (1 / 4))] with t ht
    obtain ⟨h14t, _, hY5⟩ := deg5_bounds ht.1 ht.2
    have ⟨hd1, hd2⟩ := deriv_and_second_deriv_mul_comp (G := Ψ)
      (A := fun s ↦ 1 - 4 * s) (A' := fun _ ↦ -4) (A'' := fun _ ↦ 0) (B := Y₅)
      (B' := fun s ↦ 5 * s ^ 4 * (1 - 2 * s - 4 * s ^ 2) / (1 - 4 * s) ^ 2)
      (B'' := fun s ↦ 10 * s ^ 3 * (2 - 9 * s + 32 * s ^ 3) / (1 - 4 * s) ^ 3)
      isOpen_Ioo (fun s hs ↦ analyticAt_psi (deg5_bounds hs.1 hs.2).2.2)
      (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul 4).const_sub 1)
      (fun s _ ↦ hasDerivAt_const s (-4))
      (fun s hs ↦ (hasDerivAt_deg5_Y5 (deg5_bounds hs.1 hs.2).1.ne').1)
      (fun s hs ↦ (hasDerivAt_deg5_Y5 (deg5_bounds hs.1 hs.2).1.ne').2) (x := t) ht
    rw [euler_deriv_eq (hg₅_an t ht), hd1, hd2]
    exact deg5_algebra_g (by linarith [ht.1]) h14t.ne' (by positivity) (psi_ode hY5)
  exact eqOn_Ioo_of_euler_ode (by norm_num) (by norm_num) hf₅_an hg₅_an hb₅_an hc₅_an
    (by simp [f₅, g₅, Ψ, Y₁, Y₅]) hf₅_ode hg₅_ode ⟨hw_lo, hw_hi⟩

/-- **Degree-$5$ transformation of $K$ on $X_0(10)$**: for $0 < w < 1/4$, letting
$x_1 = x(w(1+w)^5 / (1 - 4w)^5)$ and $x_5 = x(w^5(1+w) / (1 - 4w))$,
$$\sqrt{1 - x_1}\, K(\sqrt{x_1}) = (1 - 4w)\,\sqrt{1 - x_5}\, K(\sqrt{x_5}).$$ -/
theorem legendreK_degree_five {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    let x₁ := modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)
    let x₅ := modParamX (w ^ 5 * (1 + w) / (1 - 4 * w))
    √(1 - x₁) * legendreK √x₁ = (1 - 4 * w) * (√(1 - x₅) * legendreK √x₅) := by
  have h14w : 0 < 1 - 4 * w := by linarith
  have hY1 : 0 < w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5 := by positivity
  have hY5 : 0 < w ^ 5 * (1 + w) / (1 - 4 * w) := by positivity
  have hx1_pos : 0 < modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5) := modParamX_pos_of_pos hY1
  have hx5_pos : 0 < modParamX (w ^ 5 * (1 + w) / (1 - 4 * w)) := modParamX_pos_of_pos hY5
  have hx1_lt : √(modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)) ^ 2 < 1 := by
    rw [sq_sqrt hx1_pos.le]; exact (abs_lt.mp (modParamX_props (by linarith)).1).2
  have hx5_lt : √(modParamX (w ^ 5 * (1 + w) / (1 - 4 * w))) ^ 2 < 1 := by
    rw [sq_sqrt hx5_pos.le]; exact (abs_lt.mp (modParamX_props (by linarith)).1).2
  dsimp only
  rw [legendreK_eq_ordinaryHypergeometric hx1_lt, legendreK_eq_ordinaryHypergeometric hx5_lt,
    sq_sqrt hx1_pos.le, sq_sqrt hx5_pos.le]
  linear_combination (π / 2) * psi_degree_five (by linarith : -1 / 512 < w) hw1

private lemma hasDerivAt_sqrt_one_sub_mul_legendreK {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun t ↦ √(1 - modParamX t) * legendreK √(modParamX t))
      ((legendreEc √(modParamX Y) - legendreK √(modParamX Y)) /
        (2 * Y * √(1 + 64 * Y) * √(1 - modParamX Y))) Y := by
  have hY_gt : -1 / 64 < Y := by linarith
  obtain ⟨habs, h1mx_pos, _, _⟩ := modParamX_props hY_gt
  have hx_pos : 0 < modParamX Y := modParamX_pos_of_pos hY
  have hx_lt : √(modParamX Y) ^ 2 < 1 := by rw [sq_sqrt hx_pos.le]; exact (abs_lt.mp habs).2
  obtain ⟨_, hS, hS1, hS2⟩ := sqrt_one_add_sixtyFour_props hY_gt
  set S := √(1 + 64 * Y)
  have hdx := (hasDerivAt_modParamX hY_gt).1
  have hd_A := (hdx.const_sub 1).sqrt h1mx_pos.ne'
  have hd_K := (hasDerivAt_legendreK hx_lt).comp Y (hdx.sqrt hx_pos.ne')
  refine (hd_A.mul hd_K).congr_deriv ?_
  simp only [Function.comp_apply, sq_sqrt hx_pos.le]
  set x := modParamX Y; set K := legendreK √x; set E := legendreEc √x
  set xp := 64 / (S * (S + 1) ^ 2)
  have hA_pos : 0 < √(1 - x) := sqrt_pos.2 h1mx_pos
  have hK_pos : 0 < √x := sqrt_pos.2 hx_pos
  have hstep1 : -xp / (2 * √(1 - x)) * K +
      √(1 - x) * ((E - (1 - x) * K) / (√x * (1 - x)) * (xp / (2 * √x))) =
      (E - K) * xp / (2 * x * √(1 - x)) := by
    have hsqA : √(1 - x) ^ 2 = 1 - x := sq_sqrt h1mx_pos.le
    have hsqK : √x ^ 2 = x := sq_sqrt hx_pos.le
    have h1 : √(1 - x) * ((E - (1 - x) * K) / (√x * (1 - x)) * (xp / (2 * √x))) =
        (E - (1 - x) * K) * xp / (2 * x * √(1 - x)) := by
      have hden1 : √(1 - x) * (2 * x * √(1 - x)) = 2 * x * (1 - x) := by
        calc √(1 - x) * (2 * x * √(1 - x)) = 2 * x * √(1 - x) ^ 2 := by ring
          _ = 2 * x * (1 - x) := by rw [hsqA]
      have hden2 : √x * (1 - x) * (2 * √x) = 2 * x * (1 - x) := by
        calc √x * (1 - x) * (2 * √x) = 2 * √x ^ 2 * (1 - x) := by ring
          _ = 2 * x * (1 - x) := by rw [hsqK]
      rw [div_mul_div_comm, hden2, ← mul_div_assoc]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (E - (1 - x) * K) * xp * hden1
    rw [h1]; field_simp [hx_pos.ne', hA_pos.ne']; ring
  have hstep2 : xp / (2 * x * √(1 - x)) = 1 / (2 * Y * S * √(1 - x)) := by
    have hx_eq : x = (S - 1) / (S + 1) := modParamX_eq_sub_div_add hY_gt
    have hS_sub : S - 1 ≠ 0 := by
      have h1S : 1 < S := by
        calc (1 : ℝ) = √1 := sqrt_one.symm
          _ < √(1 + 64 * Y) := sqrt_lt_sqrt zero_le_one (by linarith)
      linarith
    dsimp only [xp]; rw [hx_eq]
    field_simp [hS.ne', hS1.ne', hS_sub, hA_pos.ne', hY.ne']
    linear_combination -hS2
  rw [hstep1, mul_div_assoc, hstep2]; ring

/-- **Degree-$5$ transformation of $E$ on $X_0(10)$**: for $0 < w < 1/4$, letting
$x_1 = x(w(1+w)^5 / (1 - 4w)^5)$ and $x_5 = x(w^5(1+w) / (1 - 4w))$,
$$\frac{1 - 4w}{\sqrt{1 - x_1}}\bigl(E(\sqrt{x_1}) - K(\sqrt{x_1})\bigr)
  = \frac{5}{\sqrt{1 - x_5}}\bigl(E(\sqrt{x_5}) - K(\sqrt{x_5})\bigr)
    - 8 w (1 + w)\sqrt{\frac{1 + 4w^2}{1 - 4w}}\,\sqrt{1 - x_5}\, K(\sqrt{x_5}).$$ -/
theorem legendreEc_degree_five {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    let x₁ := modParamX (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)
    let x₅ := modParamX (w ^ 5 * (1 + w) / (1 - 4 * w))
    (1 - 4 * w) / √(1 - x₁) * (legendreEc √x₁ - legendreK √x₁) =
      5 / √(1 - x₅) * (legendreEc √x₅ - legendreK √x₅) -
        8 * w * (1 + w) * √((1 + 4 * w ^ 2) / (1 - 4 * w)) *
          √(1 - x₅) * legendreK √x₅ := by
  have h14w : 0 < 1 - 4 * w := by linarith
  have h1pw : 0 < 1 + w := by linarith
  have h14w2 : 0 < 1 + 4 * w ^ 2 := by positivity
  set Y₁ := w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5
  set Y₅ := w ^ 5 * (1 + w) / (1 - 4 * w)
  have hY1_pos : 0 < Y₁ := by dsimp only [Y₁]; positivity
  have hY5_pos : 0 < Y₅ := by dsimp only [Y₅]; positivity
  set x₁ := modParamX Y₁; set x₅ := modParamX Y₅
  have hA1 : 0 < √(1 - x₁) := sqrt_pos.2 (modParamX_props (by linarith)).2.1
  have hA5 : 0 < √(1 - x₅) := sqrt_pos.2 (modParamX_props (by linarith)).2.1
  have hleft := (hasDerivAt_sqrt_one_sub_mul_legendreK hY1_pos).comp w
    (hasDerivAt_deg5_Y1 h14w.ne').1
  have hright := (by simpa using ((hasDerivAt_id w).const_mul 4).const_sub 1 :
      HasDerivAt (fun t : ℝ ↦ 1 - 4 * t) (-4) w).mul
    ((hasDerivAt_sqrt_one_sub_mul_legendreK hY5_pos).comp w (hasDerivAt_deg5_Y5 h14w.ne').1)
  have heq : (fun t : ℝ ↦ √(1 - modParamX (t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5)) *
      legendreK √(modParamX (t * (1 + t) ^ 5 / (1 - 4 * t) ^ 5))) =ᶠ[𝓝 w]
      fun t ↦ (1 - 4 * t) * (√(1 - modParamX (t ^ 5 * (1 + t) / (1 - 4 * t))) *
        legendreK √(modParamX (t ^ 5 * (1 + t) / (1 - 4 * t)))) := by
    filter_upwards [Ioo_mem_nhds hw0 hw1] with t ht; exact legendreK_degree_five ht.1 ht.2
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply] at hderiv
  have hp1 : 0 < 1 + 22 * w - 4 * w ^ 2 := by nlinarith
  have hp5 : 0 < 1 - 2 * w - 4 * w ^ 2 := by nlinarith
  set R := √((1 + 4 * w ^ 2) / (1 - 4 * w))
  have hR : 0 < R := sqrt_pos.2 (div_pos h14w2 h14w)
  have hS1 : √(1 + 64 * Y₁) = R * (1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2 := by
    have hsq : 1 + 64 * Y₁ =
        ((1 + 4 * w ^ 2) / (1 - 4 * w)) * ((1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2) ^ 2 := by
      dsimp only [Y₁]
      apply mul_left_cancel₀ (pow_ne_zero 5 h14w.ne')
      have hl : (1 - 4 * w) ^ 5 * (1 + 64 * (w * (1 + w) ^ 5 / (1 - 4 * w) ^ 5)) =
          (1 - 4 * w) ^ 5 + 64 * w * (1 + w) ^ 5 := by field_simp [h14w.ne']
      have hr : (1 - 4 * w) ^ 5 * (((1 + 4 * w ^ 2) / (1 - 4 * w)) *
          ((1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2) ^ 2) =
          (1 + 4 * w ^ 2) * (1 + 22 * w - 4 * w ^ 2) ^ 2 := by field_simp [h14w.ne']
      rw [hl, hr]; ring
    rw [hsq, sqrt_mul (div_pos h14w2 h14w).le,
      sqrt_sq (div_pos hp1 (pow_pos h14w 2)).le, mul_div_assoc]
  have hS5 : √(1 + 64 * Y₅) = R * (1 - 2 * w - 4 * w ^ 2) := by
    have hsq : 1 + 64 * Y₅ = ((1 + 4 * w ^ 2) / (1 - 4 * w)) * (1 - 2 * w - 4 * w ^ 2) ^ 2 := by
      dsimp only [Y₅]
      apply mul_left_cancel₀ h14w.ne'
      have hl : (1 - 4 * w) * (1 + 64 * (w ^ 5 * (1 + w) / (1 - 4 * w))) =
          (1 - 4 * w) + 64 * w ^ 5 * (1 + w) := by field_simp [h14w.ne']
      have hr : (1 - 4 * w) * (((1 + 4 * w ^ 2) / (1 - 4 * w)) * (1 - 2 * w - 4 * w ^ 2) ^ 2) =
          (1 + 4 * w ^ 2) * (1 - 2 * w - 4 * w ^ 2) ^ 2 := by field_simp [h14w.ne']
      rw [hl, hr]; ring
    rw [hsq, sqrt_mul (div_pos h14w2 h14w).le, sqrt_sq hp5.le]
  have hL_simp : (legendreEc √x₁ - legendreK √x₁) / (2 * Y₁ * √(1 + 64 * Y₁) * √(1 - x₁)) *
      ((1 + w) ^ 4 * (1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 6) =
      (1 - 4 * w) / (2 * w * (1 + w) * R * √(1 - x₁)) * (legendreEc √x₁ - legendreK √x₁) := by
    rw [hS1]; dsimp only [Y₁]
    set q := 1 - 4 * w; set p := 1 + 22 * w - 4 * w ^ 2
    have hden : 2 * (w * (1 + w) ^ 5 / q ^ 5) * (R * p / q ^ 2) * √(1 - x₁) =
        2 * w * (1 + w) ^ 5 * R * p * √(1 - x₁) / q ^ 7 := by
      field_simp [h14w.ne']
    rw [hden, div_div_eq_mul_div, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  have hR_simp : (1 - 4 * w) * ((legendreEc √x₅ - legendreK √x₅) /
      (2 * Y₅ * √(1 + 64 * Y₅) * √(1 - x₅)) *
        (5 * w ^ 4 * (1 - 2 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2)) =
      5 / (2 * w * (1 + w) * R * √(1 - x₅)) * (legendreEc √x₅ - legendreK √x₅) := by
    rw [hS5]; dsimp only [Y₅]
    set q := 1 - 4 * w; set p := 1 - 2 * w - 4 * w ^ 2
    have hden : 2 * (w ^ 5 * (1 + w) / q) * (R * p) * √(1 - x₅) =
        2 * w ^ 5 * (1 + w) * R * p * √(1 - x₅) / q := by
      field_simp [h14w.ne']
    rw [hden, div_div_eq_mul_div, div_mul_div_comm, mul_div_assoc', div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  change (legendreEc √x₁ - legendreK √x₁) / (2 * Y₁ * √(1 + 64 * Y₁) * √(1 - x₁)) *
      ((1 + w) ^ 4 * (1 + 22 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 6) =
      -4 * (√(1 - x₅) * legendreK √x₅) + (1 - 4 * w) *
        ((legendreEc √x₅ - legendreK √x₅) / (2 * Y₅ * √(1 + 64 * Y₅) * √(1 - x₅)) *
          (5 * w ^ 4 * (1 - 2 * w - 4 * w ^ 2) / (1 - 4 * w) ^ 2)) at hderiv
  rw [hL_simp, hR_simp] at hderiv
  set D := 2 * w * (1 + w) * R
  have hD : D ≠ 0 := by dsimp only [D]; positivity
  have hmul := congrArg (fun z ↦ D * z) hderiv
  have hDL : D * ((1 - 4 * w) / (D * √(1 - x₁)) * (legendreEc √x₁ - legendreK √x₁)) =
      (1 - 4 * w) / √(1 - x₁) * (legendreEc √x₁ - legendreK √x₁) := by
    field_simp [hD, hA1.ne']
  have hDR : D * (-4 * (√(1 - x₅) * legendreK √x₅) +
      5 / (D * √(1 - x₅)) * (legendreEc √x₅ - legendreK √x₅)) =
      5 / √(1 - x₅) * (legendreEc √x₅ - legendreK √x₅) -
        4 * D * √(1 - x₅) * legendreK √x₅ := by
    field_simp [hD, hA5.ne']; ring
  rw [hDL, hDR] at hmul; dsimp only [D, R] at hmul ⊢; linear_combination hmul

end PaperLib.EllipticIntegral
