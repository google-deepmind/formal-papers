module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBlaschke

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Stechkin's Explicit Zero-Free Region for the Riemann Zeta Function

Using the finite-Blaschke representation of `logDeriv zetaEntireCompletion` from `ZetaBlaschke`,
Stechkin's paired-zero positivity inequality (`σ₁ = 1.618`, `κ = 0.447`), and the nonnegative
degree-4 trigonometric polynomial `(cos θ + 9/10)^2 (cos θ + 7/25)^2`, this module proves
`riemannZeta_zero_free_stechkin`: every zero `ρ` of `riemannZeta` with `0 < ρ.re` and
`20 ≤ |ρ.im|` satisfies `ρ.re ≤ 1 - 1 / (9.66 * Real.log |ρ.im|)`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Stechkin's algebraic inequality and degree-4 trigonometric polynomial -/

private lemma stechkin_pair_nonneg {σ β y : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 6 / 5) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let σ₁ : ℝ := 1618 / 1000
    let κ : ℝ := 447 / 1000
    let f : ℝ → ℝ := fun s ↦
      (s - β) / ((s - β) ^ 2 + y ^ 2) + (s - (1 - β)) / ((s - (1 - β)) ^ 2 + y ^ 2)
    0 ≤ f σ - κ * f σ₁ := by
  intro σ₁ κ f
  set a : ℝ := σ - 1 / 2
  set A : ℝ := σ₁ - 1 / 2
  set b : ℝ := β - 1 / 2
  set q : ℝ := b ^ 2
  set u : ℝ := y ^ 2
  set p : ℝ := a ^ 2 - q
  set P : ℝ := A ^ 2 - q
  have ha1 : 1 / 2 < a := by simp only [a]; linarith
  have ha2 : a ≤ 7 / 10 := by simp only [a]; linarith
  have hA : A = 1118 / 1000 := by simp only [A, σ₁]; norm_num
  have hκA : κ * A = 249873 / 500000 := by rw [hA]; simp only [κ]; norm_num
  have hA2 : A ^ 2 = 312481 / 250000 := by rw [hA]; norm_num
  have hq0 : 0 ≤ q := sq_nonneg b
  have hq1 : q < 1 / 4 := by
    have hb1 : -1 / 2 < b := by simp only [b]; linarith
    have hb2 : b < 1 / 2 := by simp only [b]; linarith
    have hsq : b ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [hb1, hb2]
    simp only [q]; linarith only [hsq]
  have hu0 : 0 ≤ u := sq_nonneg y
  have ha_sq_ub : a ^ 2 ≤ 49 / 100 := by nlinarith only [ha1, ha2]
  have ha_sq_lb : 1 / 4 < a ^ 2 := by nlinarith only [ha1]
  have hp : 0 < p := by simp only [p]; linarith only [ha_sq_lb, hq1]
  have hP : 0 < P := by simp only [P, hA2]; linarith only [hq1]
  have hD : 0 < (u + p) ^ 2 + 4 * q * u := by positivity
  have hD1 : 0 < (u + P) ^ 2 + 4 * q * u := by positivity
  have hf_eq : ∀ s : ℝ, 1 / 2 < s - 1 / 2 →
      f s = 2 * (s - 1 / 2) * (u + ((s - 1 / 2) ^ 2 - q)) /
        ((u + ((s - 1 / 2) ^ 2 - q)) ^ 2 + 4 * q * u) := by
    intro s hs
    have h1 : 0 < (s - β) ^ 2 + y ^ 2 := by nlinarith only [hs, hβ1]
    have h2 : 0 < (s - (1 - β)) ^ 2 + y ^ 2 := by nlinarith only [hs, hβ0]
    have hprod : ((s - β) ^ 2 + y ^ 2) * ((s - (1 - β)) ^ 2 + y ^ 2) =
        (u + ((s - 1 / 2) ^ 2 - q)) ^ 2 + 4 * q * u := by
      simp only [u, q, b]; ring
    have h3 : (u + ((s - 1 / 2) ^ 2 - q)) ^ 2 + 4 * q * u ≠ 0 := by
      rw [← hprod]; exact mul_ne_zero h1.ne' h2.ne'
    simp only [f]
    rw [div_add_div _ _ h1.ne' h2.ne', hprod]
    congr 1
    simp only [u, q, b]; ring
  rw [hf_eq σ ha1, hf_eq σ₁ (by simp only [σ₁]; norm_num)]
  change 0 ≤ 2 * a * (u + p) / ((u + p) ^ 2 + 4 * q * u) -
    κ * (2 * A * (u + P) / ((u + P) ^ 2 + 4 * q * u))
  have hdiff :
      2 * a * (u + p) / ((u + p) ^ 2 + 4 * q * u) -
        κ * (2 * A * (u + P) / ((u + P) ^ 2 + 4 * q * u)) =
      2 * (a * (u + p) * ((u + P) ^ 2 + 4 * q * u) -
        κ * A * (u + P) * ((u + p) ^ 2 + 4 * q * u)) /
      (((u + p) ^ 2 + 4 * q * u) * ((u + P) ^ 2 + 4 * q * u)) := by
    field_simp [hD.ne', hD1.ne']
  rw [hdiff]
  refine div_nonneg (mul_nonneg (by norm_num) ?_) (mul_pos hD hD1).le
  set c3 : ℝ := a - κ * A
  set c2 : ℝ := a * (2 * P + p + 4 * q) - κ * A * (2 * p + P + 4 * q)
  set c1 : ℝ := a * (P ^ 2 + 2 * p * P + 4 * p * q) - κ * A * (p ^ 2 + 2 * p * P + 4 * P * q)
  set c0 : ℝ := p * P * (a * P - κ * A * p)
  have hexp :
      a * (u + p) * ((u + P) ^ 2 + 4 * q * u) -
        κ * A * (u + P) * ((u + p) ^ 2 + 4 * q * u) =
      c3 * u ^ 3 + c2 * u ^ 2 + c1 * u + c0 := by
    simp only [c3, c2, c1, c0]; ring
  rw [hexp]
  have hc3 : 0 ≤ c3 := by simp only [c3, hκA]; linarith only [ha1]
  have hc2 : 0 ≤ c2 := by
    have hc2_eq : c2 = (2 * a - κ * A) * A ^ 2 + (a - 2 * κ * A) * a ^ 2 + q * (a - κ * A) := by
      simp only [c2, p, P]; ring
    rw [hc2_eq]
    have h1 : 1 / 2 ≤ 2 * a - κ * A := by rw [hκA]; linarith only [ha1]
    have h2 : (312481 / 500000 : ℝ) ≤ (2 * a - κ * A) * A ^ 2 := by
      have htmp := mul_le_mul_of_nonneg_right h1 (sq_nonneg A)
      have hnum : (312481 / 500000 : ℝ) = (1 / 2 : ℝ) * (312481 / 250000 : ℝ) := by norm_num
      rw [hnum, ← hA2]
      exact htmp
    have h3 : -(1 / 2 : ℝ) ≤ a - 2 * κ * A := by
      rw [mul_assoc 2 κ A, hκA]; linarith only [ha1]
    have h4 : -(49 / 200 : ℝ) ≤ (a - 2 * κ * A) * a ^ 2 := by
      nlinarith only [h3, ha_sq_ub, ha_sq_lb]
    have h5 : 0 ≤ q * (a - κ * A) := mul_nonneg hq0 (by rw [hκA]; linarith only [ha1])
    have hsum := add_le_add (add_le_add h2 h4) h5
    exact (by norm_num : (0 : ℝ) ≤ 312481 / 500000 + -(49 / 200) + 0).trans hsum
  have hc1 : 0 ≤ c1 := by
    set d2 : ℝ := -(a - κ * A)
    set d1 : ℝ := 2 * (a + 2 * κ * A) * a ^ 2 - 2 * (2 * a + κ * A) * A ^ 2
    set d0 : ℝ := a * A ^ 4 - κ * A * a ^ 4 + 2 * (a - κ * A) * a ^ 2 * A ^ 2
    have hc1_eq : c1 = d0 + d1 * q + d2 * q ^ 2 := by
      simp only [c1, d0, d1, d2, p, P]; ring
    have hd2 : d2 ≤ 0 := by simp only [d2, hκA]; linarith only [ha1]
    have hd1 : d1 ≤ 0 := by
      have h1 : 2 * (a + 2 * κ * A) ≤ 4 := by
        rw [mul_assoc 2 κ A, hκA]; linarith only [ha2]
      have h2 : 2 * (a + 2 * κ * A) * a ^ 2 ≤ 196 / 100 :=
        (mul_le_mul h1 ha_sq_ub (sq_nonneg a) (by norm_num)).trans (by norm_num)
      have h3 : 299 / 100 ≤ 2 * (2 * a + κ * A) := by rw [hκA]; linarith only [ha1]
      have h4 : (3 : ℝ) ≤ 2 * (2 * a + κ * A) * A ^ 2 := by
        have htmp := mul_le_mul_of_nonneg_right h3 (sq_nonneg A)
        have hnum : (3 : ℝ) ≤ (299 / 100 : ℝ) * (312481 / 250000 : ℝ) := by norm_num
        rw [← hA2] at hnum
        exact hnum.trans htmp
      simp only [d1]
      exact sub_nonpos.mpr (h2.trans ((by norm_num : (196 / 100 : ℝ) ≤ 3).trans h4))
    have hq2 : q ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hq0, hq1]
    have hmono : d0 + d1 * (1 / 4) + d2 * (1 / 4) ^ 2 ≤ c1 := by
      rw [hc1_eq]
      have hm1 : d1 * (1 / 4 : ℝ) ≤ d1 * q := mul_le_mul_of_nonpos_left hq1.le hd1
      have hm2 : d2 * (1 / 4 : ℝ) ^ 2 ≤ d2 * q ^ 2 := mul_le_mul_of_nonpos_left hq2 hd2
      linarith only [hm1, hm2]
    set t : ℝ := a - 1 / 2
    have ht0 : 0 ≤ t := by simp only [t]; linarith only [ha1]
    have ht1 : t ≤ 1 / 5 := by simp only [t]; linarith only [ha2]
    have hq_val :
        d0 + d1 * (1 / 4) + d2 * (1 / 4) ^ 2 =
        6749487 / 31250000000 + 23443061987 / 15625000000 * t +
          187538122587 / 62500000000 * t ^ 2 +
          t ^ 3 * (500089 / 250000 - 249873 / 500000 * t) := by
      have ha_t : a = 1 / 2 + t := by simp only [t]; ring
      have hA4 : A ^ 4 = (312481 / 250000 : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hA2]
      dsimp only [d0, d1, d2]
      rw [hA4, hA2, hκA, ha_t]
      ring
    have hpos_val : 0 ≤ d0 + d1 * (1 / 4) + d2 * (1 / 4) ^ 2 := by
      rw [hq_val]
      have h4 : 0 ≤ 500089 / 250000 - 249873 / 500000 * t := by linarith only [ht1]
      positivity
    linarith only [hmono, hpos_val]
  have hc0 : 0 ≤ c0 := by
    have hinner : 0 ≤ a * P - κ * A * p := by
      have heq : a * P - κ * A * p =
          a * A ^ 2 - κ * A * a ^ 2 - q * (a - κ * A) := by
        simp only [p, P]; ring
      rw [heq]
      have h1 : (312481 / 500000 : ℝ) ≤ a * A ^ 2 := by
        have htmp := mul_le_mul_of_nonneg_right ha1.le (sq_nonneg A)
        have hnum : (312481 / 500000 : ℝ) = (1 / 2 : ℝ) * (312481 / 250000 : ℝ) := by norm_num
        rw [hnum, ← hA2]
        exact htmp
      have h2 : κ * A * a ^ 2 ≤ 1 / 4 := by
        rw [hκA]; linarith only [ha_sq_ub]
      have h3 : q * (a - κ * A) ≤ 1 / 10 := by
        rw [hκA]; nlinarith only [hq0, hq1, ha1, ha2]
      have hsum := sub_le_sub (sub_le_sub h1 h2) h3
      exact (by norm_num : (0 : ℝ) ≤ 312481 / 500000 - 1 / 4 - 1 / 10).trans hsum
    exact mul_nonneg (mul_pos hp hP).le hinner
  positivity

private lemma trig_poly_deg4_nonneg (θ : ℝ) :
    0 ≤ (86669 / 62500 : ℝ) + (29559 / 12500 : ℝ) * Real.cos θ +
      (7241 / 5000 : ℝ) * Real.cos (2 * θ) + (59 / 100 : ℝ) * Real.cos (3 * θ) +
      (1 / 8 : ℝ) * Real.cos (4 * θ) := by
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    have h1 :
        (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ =
        (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ ^ 2 * Real.cos θ := by ring
    rw [h1, hs]
    ring
  have hc4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, hc2]
    ring
  rw [hc2, hc3, hc4]
  have hid :
      (86669 / 62500 : ℝ) + (29559 / 12500 : ℝ) * Real.cos θ +
        (7241 / 5000 : ℝ) * (2 * Real.cos θ ^ 2 - 1) +
        (59 / 100 : ℝ) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) +
        (1 / 8 : ℝ) * (8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1) =
      (Real.cos θ + 9 / 10) ^ 2 * (Real.cos θ + 7 / 25) ^ 2 := by ring
  rw [hid]
  positivity

/-! ### 2. Auxiliary real/complex estimates for the Stechkin contradiction -/

private lemma re_neg_logDeriv_riemannZeta_eq_tsum {σ t : ℝ} (hσ : 1 < σ) :
    -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re =
      ∑' n : ℕ, if n = 0 then 0 else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s)
    (by rw [hs_re]; exact hσ)
  have hneg : -logDeriv riemannZeta s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [logDeriv_apply, hL, neg_div]
  rw [← Complex.neg_re, hneg, LSeries]
  have hsumm : Summable (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) (by rw [hs_re]; exact hσ)
  rw [Complex.re_tsum hsumm]
  congr 1 with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiv : ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp ((-(σ : ℂ) - (t : ℂ) * I) * ((Real.log n : ℝ) : ℂ)) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log hn_pos.le]
      congr 2; simp [s]; ring
    rw [hdiv]
    have hexp_re :
        (Complex.exp ((-(σ : ℂ) - (t : ℂ) * I) * ((Real.log n : ℝ) : ℂ))).re =
          (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
      have he : (-(σ : ℂ) - (t : ℂ) * I) * ((Real.log n : ℝ) : ℂ) =
          ((-σ * Real.log n : ℝ) : ℂ) + ((-(t * Real.log n) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [he, Complex.exp_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add, Real.cos_neg]
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) (-σ)]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]
    ring

private lemma re_neg_logDeriv_riemannZeta_eq_xi {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s).re =
      (1 / (s - 1)).re + (1 / s).re + (Complex.digamma (s / 2)).re / 2 -
        Real.log π / 2 - (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re := by
  have hne0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  have hne1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; linarith
  have hG : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z ↦ z * (z - 1) * Gammaℝ z * riemannZeta z := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; linarith
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hz; linarith
    have hGz : Gammaℝ z ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
      show completedRiemannZeta z = Gammaℝ z * riemannZeta z from by
        rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hGz]]
    ring
  have hd_G : DifferentiableAt ℂ Gammaℝ s := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) ^ (-z / 2)) s := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hfn : (fun z : ℂ ↦ (π : ℂ) ^ (-z / 2)) =
          fun z ↦ Complex.exp (Complex.log (π : ℂ) * (-z / 2)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero hpi]
      rw [hfn]
      exact (((differentiableAt_id.neg).div_const 2).const_mul _).cexp
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s := by
      have hne_nat : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h ↦ by
        have := congrArg Complex.re h
        simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (Complex.differentiableAt_Gamma _ hne_nat).comp s (differentiableAt_id.div_const 2)
    have hEq : Gammaℝ = fun z ↦ (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
      ext z; exact Gammaℝ_def z
    rw [hEq]
    exact h1.mul h2
  have hd_ζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hne1
  have hld : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
    rw [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds, ← logDeriv_apply]
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z - 1) * Gammaℝ z) s :=
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hd_G
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z - 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))
    rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1) * Gammaℝ z) (g := riemannZeta) s
        (mul_ne_zero (mul_ne_zero hne0 (sub_ne_zero.mpr hne1)) hG) hζ h1 hd_ζ,
      logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1)) (g := Gammaℝ) s
        (mul_ne_zero hne0 (sub_ne_zero.mpr hne1)) hG h2 hd_G,
      logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
        hne0 (sub_ne_zero.mpr hne1) differentiableAt_id
        (differentiableAt_id.sub (differentiableAt_const 1))]
    have hi : logDeriv (fun z : ℂ ↦ z) s = 1 / s := by
      rw [logDeriv_apply, (hasDerivAt_id' s).deriv]
    have hs1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
      rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const 1).deriv]
    rw [hi, hs1]
  have hne_even : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have := congrArg Complex.re h
    simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℝ hne_even] at hld
  have hre := congrArg Complex.re hld
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre
  linarith

private lemma re_digamma_half_upper {σ t : ℝ} (hσ0 : 0 < σ) (ht : 20 ≤ t) :
    (Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2)).re ≤
      Real.log (t / 2) + (σ / t) ^ 2 / 2 + 8 / t ^ 2 := by
  set z : ℂ := ((σ : ℂ) + (t : ℂ) * I) / 2
  have hz_re : z.re = σ / 2 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hz_norm_ge : t / 2 ≤ ‖z‖ := by
    calc t / 2 = |z.im| := by rw [hz_im, abs_of_pos (by linarith)]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hdg := Complex.abs_re_digamma_sub_le_of_re_nonneg (z := z) (by rw [hz_re]; linarith)
  have hre_diff :
      (Complex.digamma z).re - Real.log ‖z‖ + ((2 * z)⁻¹).re ≤ 2 / ‖z‖ ^ 2 := by
    have hsqrt : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hz_pos : 0 < ‖z‖ := by linarith
    have hbd : 1 / (2 * Real.sqrt 2 * ‖z‖ ^ 2) ≤ 2 / ‖z‖ ^ 2 :=
      div_le_div₀ (by norm_num) (by norm_num) (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) hsqrt)
    linarith [(abs_le.mp (hdg.trans hbd)).2]
  have hinv_nn : 0 ≤ ((2 * z)⁻¹).re := by
    rw [Complex.inv_re]
    have h2z : 2 * z = (σ : ℂ) + (t : ℂ) * I := by
      dsimp only [z]; exact mul_div_cancel₀ _ two_ne_zero
    rw [h2z]
    have h2re : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [h2re]
    exact div_nonneg hσ0.le (Complex.normSq_nonneg _)
  have hlog_z : Real.log ‖z‖ ≤ Real.log (t / 2) + (σ / t) ^ 2 / 2 := by
    have hnorm_sq : ‖z‖ ^ 2 = (t / 2) ^ 2 * (1 + (σ / t) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
      field_simp [show t ≠ 0 by linarith]; ring
    have h2log : 2 * Real.log ‖z‖ = 2 * Real.log (t / 2) + Real.log (1 + (σ / t) ^ 2) := by
      have h1 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by rw [Real.log_pow]; norm_num
      have h2 : Real.log ((t / 2) ^ 2) = 2 * Real.log (t / 2) := by rw [Real.log_pow]; norm_num
      rw [← h1, hnorm_sq, Real.log_mul (by positivity) (by positivity), h2]
    have hlog1 : Real.log (1 + (σ / t) ^ 2) ≤ (σ / t) ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (σ / t) ^ 2)
      linarith
    linarith
  have h2z : 2 / ‖z‖ ^ 2 ≤ 8 / t ^ 2 := by
    have : (t / 2) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    calc 2 / ‖z‖ ^ 2 ≤ 2 / (t / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      _ = 8 / t ^ 2 := by field_simp; ring
  linarith

private lemma re_digamma_half_lower {σ t : ℝ} (hσ0 : 0 < σ) (ht : 20 ≤ t) :
    Real.log (t / 2) - σ / t ^ 2 - 8 / t ^ 2 ≤
      (Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2)).re := by
  set z : ℂ := ((σ : ℂ) + (t : ℂ) * I) / 2
  have hz_re : z.re = σ / 2 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hz_norm_ge : t / 2 ≤ ‖z‖ := by
    calc t / 2 = |z.im| := by rw [hz_im, abs_of_pos (by linarith)]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hdg := Complex.abs_re_digamma_sub_le_of_re_nonneg (z := z) (by rw [hz_re]; linarith)
  have hre_diff :
      -(2 / ‖z‖ ^ 2) ≤ (Complex.digamma z).re - Real.log ‖z‖ + ((2 * z)⁻¹).re := by
    have hsqrt : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hz_pos : 0 < ‖z‖ := by linarith
    have hbd : 1 / (2 * Real.sqrt 2 * ‖z‖ ^ 2) ≤ 2 / ‖z‖ ^ 2 :=
      div_le_div₀ (by norm_num) (by norm_num) (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) hsqrt)
    linarith [(abs_le.mp (hdg.trans hbd)).1]
  have hlog_ge : Real.log (t / 2) ≤ Real.log ‖z‖ :=
    Real.log_le_log (by linarith) hz_norm_ge
  have hinv_le : ((2 * z)⁻¹).re ≤ σ / t ^ 2 := by
    rw [Complex.inv_re]
    have h2z : 2 * z = (σ : ℂ) + (t : ℂ) * I := by
      dsimp only [z]; exact mul_div_cancel₀ _ two_ne_zero
    rw [h2z]
    have h2re : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have h2im : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have hns : t ^ 2 ≤ Complex.normSq ((σ : ℂ) + (t : ℂ) * I) := by
      rw [Complex.normSq_apply, h2re, h2im]; nlinarith
    rw [h2re]
    exact div_le_div_of_nonneg_left hσ0.le (by positivity) hns
  have h2z : 2 / ‖z‖ ^ 2 ≤ 8 / t ^ 2 := by
    have : (t / 2) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    calc 2 / ‖z‖ ^ 2 ≤ 2 / (t / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      _ = 8 / t ^ 2 := by field_simp; ring
  linarith

private lemma real_log_bounds_stechkin :
    (17 / 6 : ℝ) < Real.log 20 ∧
    (1 : ℝ) < Real.log π ∧
    Real.log (1 / (2 * π)) < -(3 / 2 : ℝ) ∧
    Real.log (2 / (2 * π)) < -1 ∧
    Real.log (3 / (2 * π)) < -(1 / 2 : ℝ) ∧
    Real.log (4 / (2 * π)) < 0 := by
  have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hlog20 : (17 / 6 : ℝ) < Real.log 20 := by
    have hpow : Real.exp (17 : ℝ) < (20 : ℝ) ^ (6 : ℕ) := by
      have h1 : Real.exp (17 : ℝ) = Real.exp 1 ^ (17 : ℕ) := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h1]
      have h2 : Real.exp 1 ^ (17 : ℕ) < (272 / 100 : ℝ) ^ (17 : ℕ) :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      refine h2.trans ?_; norm_num
    have hlog := Real.log_lt_log (Real.exp_pos 17) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hlogpi : (1 : ℝ) < Real.log π := by
    have hlt : Real.exp 1 < π := he_lt.trans (by linarith : (272 / 100 : ℝ) < π)
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have h1 : Real.log (1 / (2 * π)) < -(3 / 2 : ℝ) := by
    have hpow : Real.exp (3 : ℝ) < (2 * π) ^ (2 : ℕ) := by
      have ha : Real.exp (3 : ℝ) = Real.exp 1 ^ (3 : ℕ) := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [ha]
      have hb : Real.exp 1 ^ (3 : ℕ) < (272 / 100 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      have hc : (272 / 100 : ℝ) ^ (3 : ℕ) < 36 := by norm_num
      have hd : (36 : ℝ) < (2 * π) ^ (2 : ℕ) := by nlinarith
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 3) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
    linarith
  have h2 : Real.log (2 / (2 * π)) < -1 := by
    rw [show (2 : ℝ) / (2 * π) = π⁻¹ by field_simp, Real.log_inv]; linarith
  have h3 : Real.log (3 / (2 * π)) < -(1 / 2 : ℝ) := by
    have hlt : 3 / (2 * π) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have he2 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos 1) he2
      rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
    have hlt' := Real.log_lt_log (by positivity) hlt
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hlt'
    linarith
  have h4 : Real.log (4 / (2 * π)) < 0 := by
    refine Real.log_neg (by positivity) ?_
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨hlog20, hlogpi, h1, h2, h3, h4⟩

/-! ### 3. Stechkin's explicit zero-free region -/

private lemma stechkin_trig_sum_nonneg {σ γ : ℝ} (hσ_gt : 1 < σ) (hσ_lt : σ < 1618 / 1000) :
    let a : Fin 5 → ℝ := ![86669 / 62500, 29559 / 12500, 7241 / 5000, 59 / 100, 1 / 8]
    0 ≤ ∑ k : Fin 5, a k *
      (-(logDeriv riemannZeta ((σ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
        (447 / 1000 : ℝ) *
          (-(logDeriv riemannZeta (((1618 / 1000 : ℝ) : ℂ) +
            ((k.val : ℝ) * γ : ℝ) * I)).re)) := by
  intro a
  set σ₁ : ℝ := 1618 / 1000
  set κ : ℝ := 447 / 1000
  have hσ1_gt : (1 : ℝ) < σ₁ := by simp only [σ₁]; norm_num
  have hsumm_term : ∀ (s : ℝ), 1 < s → ∀ k : Fin 5,
      Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s) *
          Real.cos ((k.val : ℝ) * γ * Real.log n)) := by
    intro s hs k
    have hC : Summable (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
        ((s : ℂ) + (((k.val : ℝ) * γ : ℝ) : ℂ) * I)) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hs])
    have hre : Summable (fun n ↦ (LSeries.term
        (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
        ((s : ℂ) + (((k.val : ℝ) * γ : ℝ) : ℂ) * I) n).re) :=
      (Complex.reCLM.hasSum hC.hasSum).summable
    refine hre.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv : ((ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ ((s : ℂ) + (((k.val : ℝ) * γ : ℝ) : ℂ) * I)) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp ((-(s : ℂ) - (((k.val : ℝ) * γ : ℝ) : ℂ) * I) *
              ((Real.log n : ℝ) : ℂ)) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg,
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          ← Complex.ofReal_log hn_pos.le]
        congr 2; ring
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have he :
          (-(s : ℂ) - (((k.val : ℝ) * γ : ℝ) : ℂ) * I) * ((Real.log n : ℝ) : ℂ) =
          ((-s * Real.log n : ℝ) : ℂ) +
            ((-((k.val : ℝ) * γ * Real.log n) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [he, Complex.exp_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add, Real.cos_neg]
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) (-s)]
      ring
  have hterm_eq : ∀ k : Fin 5,
      a k * (-(logDeriv riemannZeta ((σ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
        κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re)) =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        a k * ArithmeticFunction.vonMangoldt n *
          ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
          Real.cos ((k.val : ℝ) * γ * Real.log n) := by
    intro k
    rw [re_neg_logDeriv_riemannZeta_eq_tsum hσ_gt,
      re_neg_logDeriv_riemannZeta_eq_tsum hσ1_gt,
      ← tsum_mul_left, ← (hsumm_term σ hσ_gt k).tsum_sub
        ((hsumm_term σ₁ hσ1_gt k).mul_left κ),
      ← tsum_mul_left]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]; ring
  have hsumm_k : ∀ k : Fin 5,
      Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        a k * ArithmeticFunction.vonMangoldt n *
          ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
          Real.cos ((k.val : ℝ) * γ * Real.log n)) := by
    intro k
    refine ((hsumm_term σ hσ_gt k).sub
      ((hsumm_term σ₁ hσ1_gt k).mul_left κ)).mul_left (a k) |>.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k,
    ← Summable.tsum_finsetSum (fun k _ ↦ hsumm_k k)]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hfac :
        (∑ k : Fin 5, a k * ArithmeticFunction.vonMangoldt n *
          ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
          Real.cos ((k.val : ℝ) * γ * Real.log n)) =
        ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
          ((86669 / 62500 : ℝ) + (29559 / 12500 : ℝ) * Real.cos (γ * Real.log n) +
            (7241 / 5000 : ℝ) * Real.cos (2 * (γ * Real.log n)) +
            (59 / 100 : ℝ) * Real.cos (3 * (γ * Real.log n)) +
            (1 / 8 : ℝ) * Real.cos (4 * (γ * Real.log n))) := by
      rw [Fin.sum_univ_five]
      simp only [a, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, Nat.cast_zero, zero_mul, Real.cos_zero,
        Nat.cast_one, one_mul, Nat.cast_ofNat]
      ring_nf
    rw [hfac]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : (n : ℝ) ^ (-σ₁) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hσ_lt])
    have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity)
        (by simp only [κ]; norm_num)).trans hpow)
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hdiff_nn)
      (trig_poly_deg4_nonneg (γ * Real.log n))

private lemma stechkin_k0_ub {σ : ℝ} {zsum : ℝ → ℝ → ℝ}
    (hσ_gt : 1 < σ) (hσ_le : σ ≤ 112 / 100) (hlogpi : 1 < Real.log π)
    (herr1 : |(logDeriv TauCeti.LFunctions.zetaEntireCompletion (σ : ℂ)).re - zsum σ 0| ≤
      1 / 100)
    (herr2 : |(logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1618 / 1000 : ℝ) : ℂ)).re -
      zsum (1618 / 1000) 0| ≤ 1 / 100)
    (hz0 : 0 ≤ zsum σ 0 - (447 / 1000 : ℝ) * zsum (1618 / 1000) 0) :
    -(logDeriv riemannZeta (σ : ℂ)).re -
      (447 / 1000 : ℝ) * (-(logDeriv riemannZeta ((1618 / 1000 : ℝ) : ℂ)).re) ≤
        1 / (σ - 1) - 55 / 100 := by
  set σ₁ : ℝ := 1618 / 1000
  set κ : ℝ := 447 / 1000
  have he1 := re_neg_logDeriv_riemannZeta_eq_xi (s := (σ : ℂ)) (by simpa using hσ_gt)
  have he2 := re_neg_logDeriv_riemannZeta_eq_xi (s := (σ₁ : ℂ)) (by simp [σ₁]; norm_num)
  have hxi_diff : -(logDeriv TauCeti.LFunctions.zetaEntireCompletion (σ : ℂ)).re +
      κ * (logDeriv TauCeti.LFunctions.zetaEntireCompletion (σ₁ : ℂ)).re ≤ 2 / 100 := by
    rw [abs_le] at herr1 herr2
    simp only [κ, σ₁] at *
    linarith only [hz0, herr1.1, herr2.2]
  have h1s : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((σ - 1 : ℝ) : ℂ) = (((1 / (σ - 1) : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  have h2s : (1 / (σ : ℂ)).re = 1 / σ := by
    rw [show (1 : ℂ) / (σ : ℂ) = (((1 / σ : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  have h1s1 : (1 / ((σ₁ : ℂ) - 1)).re = 1 / (σ₁ - 1) := by
    rw [show (σ₁ : ℂ) - 1 = ((σ₁ - 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((σ₁ - 1 : ℝ) : ℂ) = (((1 / (σ₁ - 1) : ℝ) : ℂ)) by
        push_cast; ring,
      Complex.ofReal_re]
  have h2s1 : (1 / (σ₁ : ℂ)).re = 1 / σ₁ := by
    rw [show (1 : ℂ) / (σ₁ : ℂ) = (((1 / σ₁ : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  have hdg_s : (Complex.digamma ((σ : ℂ) / 2)).re ≤ σ / 2 - 2 / σ := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.digamma_ofReal, Complex.ofReal_re]
    have hne : ∀ m : ℕ, σ / 2 ≠ -(m : ℝ) := fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 := Real.digamma_apply_add_one hne
    have h2 := (Real.digamma_le_log_le (by linarith only [hσ_gt] : 0 < σ / 2 + 1)).1
    have h3 := Real.log_le_sub_one_of_pos (by linarith only [hσ_gt] : 0 < σ / 2 + 1)
    have hdiv : 1 / (σ / 2) = 2 / σ := by field_simp
    linarith only [h1, h2, h3, hdiv]
  have hdg_s1 : -(18 / 10 : ℝ) ≤ (Complex.digamma ((σ₁ : ℂ) / 2)).re := by
    rw [show (σ₁ : ℂ) / 2 = ((σ₁ / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.digamma_ofReal, Complex.ofReal_re]
    have hne1 : ∀ m : ℕ, σ₁ / 2 ≠ -(m : ℝ) := fun m h ↦ by
      simp [σ₁] at h; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hne2 : ∀ m : ℕ, σ₁ / 2 + 1 ≠ -(m : ℝ) := fun m h ↦ by
      simp [σ₁] at h; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 := Real.digamma_apply_add_one hne1
    have h2 := Real.digamma_apply_add_one hne2
    have h3 := (Real.digamma_le_log_le (by simp [σ₁]; norm_num : 0 < σ₁ / 2 + 1)).2
    have h4 : (0 : ℝ) ≤ Real.log (σ₁ / 2 + 1) :=
      Real.log_nonneg (by simp [σ₁]; norm_num)
    simp only [σ₁] at *
    linarith only [h1, h2, h3, h4]
  have hcomb_s : (1 / (σ : ℂ)).re + (Complex.digamma ((σ : ℂ) / 2)).re / 2 ≤ σ / 4 := by
    rw [h2s]
    have h2inv : 2 / σ = 2 * (1 / σ) := by ring
    rw [h2inv] at hdg_s
    linarith only [hdg_s]
  have h1s1' : (1 / ((σ₁ : ℂ) - 1)).re = 500 / 309 := by
    rw [h1s1]; simp only [σ₁]; norm_num
  have h2s1' : (1 / (σ₁ : ℂ)).re = 500 / 809 := by
    rw [h2s1]; simp only [σ₁]; norm_num
  rw [he1, he2, h1s, h1s1', h2s1']
  simp only [κ, σ₁] at *
  linarith only [hxi_diff, hcomb_s, hdg_s1, hσ_le, hlogpi]

private lemma stechkin_kpos_ub {σ γ : ℝ} {zsum : ℝ → ℝ → ℝ} (k : Fin 5)
    (hσ_gt : 1 < σ) (hσ_le : σ ≤ 112 / 100) (him₀ : 20 ≤ γ) (hk1 : 1 ≤ k.val)
    (herr1 : |(logDeriv TauCeti.LFunctions.zetaEntireCompletion
        ((σ : ℂ) + (((k.val : ℝ) * γ : ℝ) : ℂ) * I)).re -
      zsum σ ((k.val : ℝ) * γ)| ≤ 1 / 100)
    (herr2 : |(logDeriv TauCeti.LFunctions.zetaEntireCompletion
        (((1618 / 1000 : ℝ) : ℂ) + (((k.val : ℝ) * γ : ℝ) : ℂ) * I)).re -
      zsum (1618 / 1000) ((k.val : ℝ) * γ)| ≤ 1 / 100) :
    -(logDeriv riemannZeta ((σ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
      (447 / 1000 : ℝ) * (-(logDeriv riemannZeta
        (((1618 / 1000 : ℝ) : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re) ≤
      ((1 - (447 / 1000 : ℝ)) / 2) * (Real.log γ + Real.log ((k.val : ℝ) / (2 * π))) +
        4 / 100 - (zsum σ ((k.val : ℝ) * γ) -
          (447 / 1000 : ℝ) * zsum (1618 / 1000) ((k.val : ℝ) * γ)) := by
  set σ₁ : ℝ := 1618 / 1000
  set κ : ℝ := 447 / 1000
  set t : ℝ := (k.val : ℝ) * γ
  have ht_ge : 20 ≤ t := by
    have hk_r : (1 : ℝ) ≤ k.val := by exact_mod_cast hk1
    simp only [t]; nlinarith only [hk_r, him₀]
  have he1 := re_neg_logDeriv_riemannZeta_eq_xi (s := (σ : ℂ) + (t : ℂ) * I)
    (by simp [hσ_gt])
  have he2 := re_neg_logDeriv_riemannZeta_eq_xi (s := (σ₁ : ℂ) + (t : ℂ) * I)
    (by simp [σ₁]; norm_num)
  rw [abs_le] at herr1 herr2
  have hre_inv_le :
      ∀ x : ℝ, 0 < x → (1 / ((x : ℂ) + (t : ℂ) * I)).re ≤ x / t ^ 2 := by
    intro x hx
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact div_le_div_of_nonneg_left hx.le (by positivity)
      (by nlinarith only [sq_nonneg x])
  have hre_inv_nn : ∀ x : ℝ, 0 < x → 0 ≤ (1 / ((x : ℂ) + (t : ℂ) * I)).re := by
    intro x hx
    rw [one_div, Complex.inv_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact div_nonneg hx.le (Complex.normSq_nonneg _)
  have hp1 : (1 / ((σ : ℂ) + (t : ℂ) * I - 1)).re ≤ (σ - 1) / t ^ 2 := by
    rw [show (σ : ℂ) + (t : ℂ) * I - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I by
      push_cast; ring]
    exact hre_inv_le (σ - 1) (by linarith only [hσ_gt])
  have hp2 : (1 / ((σ : ℂ) + (t : ℂ) * I)).re ≤ σ / t ^ 2 :=
    hre_inv_le σ (by linarith only [hσ_gt])
  have hp3 : 0 ≤ (1 / ((σ₁ : ℂ) + (t : ℂ) * I - 1)).re := by
    rw [show (σ₁ : ℂ) + (t : ℂ) * I - 1 = ((σ₁ - 1 : ℝ) : ℂ) + (t : ℂ) * I by
      push_cast; ring]
    exact hre_inv_nn (σ₁ - 1) (by simp [σ₁]; norm_num)
  have hp4 : 0 ≤ (1 / ((σ₁ : ℂ) + (t : ℂ) * I)).re :=
    hre_inv_nn σ₁ (by simp [σ₁])
  have hdg1 := re_digamma_half_upper (σ := σ) (t := t) (by linarith only [hσ_gt]) ht_ge
  have hdg2 := re_digamma_half_lower (σ := σ₁) (t := t) (by simp [σ₁]) ht_ge
  have hlog_split : Real.log (t / 2) - Real.log π =
      Real.log γ + Real.log ((k.val : ℝ) / (2 * π)) := by
    have hk_pos : (0 : ℝ) < k.val := by exact_mod_cast hk1
    rw [← Real.log_div (by positivity) Real.pi_pos.ne',
      show t / 2 / π = γ * ((k.val : ℝ) / (2 * π)) by simp [t]; ring,
      Real.log_mul (by linarith only [him₀]) (by positivity)]
  have ht2 : (400 : ℝ) ≤ t ^ 2 := by nlinarith only [ht_ge]
  have herr_t : (σ - 1) / t ^ 2 + σ / t ^ 2 +
      ((σ / t) ^ 2 / 2 + 8 / t ^ 2 + κ * (σ₁ / t ^ 2 + 8 / t ^ 2)) / 2 ≤ 2 / 100 := by
    have h1 : (σ - 1) / t ^ 2 ≤ (12 / 100 : ℝ) / 400 :=
      div_le_div₀ (by norm_num) (by linarith only [hσ_le]) (by norm_num) ht2
    have h2 : σ / t ^ 2 ≤ (112 / 100 : ℝ) / 400 :=
      div_le_div₀ (by norm_num) hσ_le (by norm_num) ht2
    have h3 : (σ / t) ^ 2 ≤ (112 / 100 : ℝ) ^ 2 / 400 := by
      rw [div_pow]
      exact div_le_div₀ (by norm_num) (by nlinarith only [hσ_gt, hσ_le]) (by norm_num) ht2
    have h4 : 8 / t ^ 2 ≤ 8 / 400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht2
    have h5 : σ₁ / t ^ 2 ≤ σ₁ / 400 :=
      div_le_div_of_nonneg_left (by simp [σ₁]; norm_num) (by norm_num) ht2
    simp only [κ, σ₁] at *
    linarith only [h1, h2, h3, h4, h5]
  change -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
      κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)).re) ≤
      ((1 - κ) / 2) * (Real.log γ + Real.log ((k.val : ℝ) / (2 * π))) + 4 / 100 -
        (zsum σ t - κ * zsum σ₁ t)
  rw [he1, he2, ← hlog_split]
  have h1e : -(logDeriv TauCeti.LFunctions.zetaEntireCompletion
      ((σ : ℂ) + (t : ℂ) * I)).re ≤ 1 / 100 - zsum σ t := by
    linarith only [herr1.1]
  have h2e : (logDeriv TauCeti.LFunctions.zetaEntireCompletion
      ((σ₁ : ℂ) + (t : ℂ) * I)).re ≤ 1 / 100 + zsum σ₁ t := by
    linarith only [herr2.2]
  simp only [κ] at *
  linarith only [hp1, hp2, hp3, hp4, hdg1, hdg2, h1e, h2e, herr_t]

/-- **Stechkin's explicit zero-free region** for the Riemann zeta function:
every zero `ρ` of `riemannZeta` with `0 < ρ.re` and `20 ≤ |ρ.im|` satisfies
`ρ.re ≤ 1 - 1 / (9.66 * Real.log |ρ.im|)`. -/
theorem riemannZeta_zero_free_stechkin {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre : 0 < ρ.re) (him : 20 ≤ |ρ.im|) :
    ρ.re ≤ 1 - 1 / ((966 / 100 : ℝ) * Real.log |ρ.im|) := by
  -- Reduce by conjugation symmetry to `20 ≤ ρ.im`.
  suffices hpos : ∀ ρ₀ : ℂ, riemannZeta ρ₀ = 0 → 0 < ρ₀.re → 20 ≤ ρ₀.im →
      ρ₀.re ≤ 1 - 1 / ((966 / 100 : ℝ) * Real.log ρ₀.im) by
    rcases le_total 0 ρ.im with h | h
    · rw [abs_of_nonneg h] at him ⊢
      exact hpos ρ hζ hre him
    · rw [abs_of_nonpos h] at him ⊢
      have hρ1 : ρ ≠ 1 := fun heq ↦
        riemannZeta_ne_zero_of_one_le_re (s := 1) (by simp) (heq ▸ hζ)
      have hζc : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj hρ1, hζ, map_zero]
      have hrec : 0 < (conj ρ).re := by simpa using hre
      have himc : 20 ≤ (conj ρ).im := by simpa using him
      simpa using hpos (conj ρ) hζc hrec himc
  intro ρ₀ hζ₀ hre₀ him₀
  have hxi₀ : TauCeti.LFunctions.zetaEntireCompletion ρ₀ = 0 :=
    zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ₀ hre₀
  obtain ⟨hβ0, hβ1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hxi₀
  set β₀ : ℝ := ρ₀.re
  set γ : ℝ := ρ₀.im
  set L : ℝ := Real.log γ
  obtain ⟨hlog20, hlogpi, hlog1, hlog2, hlog3, hlog4⟩ := real_log_bounds_stechkin
  have hL_gt : (17 / 6 : ℝ) < L :=
    hlog20.trans_le (Real.log_le_log (by norm_num) him₀)
  have hL_pos : 0 < L := by linarith only [hL_gt]
  by_contra hcontra
  push Not at hcontra
  set σ₁ : ℝ := 1618 / 1000
  set κ : ℝ := 447 / 1000
  set c : ℝ := 34 / 100
  set σ : ℝ := 1 + c / L
  have hσ_gt : 1 < σ := by simp only [σ]; linarith [div_pos (by norm_num : (0 : ℝ) < c) hL_pos]
  have hσ_le : σ ≤ 112 / 100 := by
    simp only [σ, c]
    have hdiv : (34 / 100 : ℝ) / L ≤ (34 / 100 : ℝ) / (17 / 6 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_gt.le
    linarith only [hdiv]
  have hσ_lt_σ₁ : σ < σ₁ := by simp only [σ₁]; linarith only [hσ_le]
  let a : Fin 5 → ℝ := ![86669 / 62500, 29559 / 12500, 7241 / 5000, 59 / 100, 1 / 8]
  -- Step 1: Nonnegativity of the degree-4 Stechkin trigonometric sum.
  have hmain_nn :
      0 ≤ ∑ k : Fin 5, a k *
        (-(logDeriv riemannZeta ((σ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
          κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re)) :=
    stechkin_trig_sum_nonneg hσ_gt hσ_lt_σ₁
  -- Step 2: Choose large `R` in finite-Blaschke so the 10-point error is `≤ 1 / 100`.
  set xiShift : ℂ → ℂ := fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)
  set m : ℂ → ℕ := analyticOrderNatAt xiShift
  set C₀ : ℝ := 15 - Real.log ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖
  set W : ℝ := 4 * γ + 4
  have hW_pos : 0 < W := by simp only [W]; linarith only [him₀]
  set R₀ : ℝ := max (max 4 (4 * W))
    (max ((68 * 24 * W * 200) ^ 2) (Real.sqrt (68 * (|C₀| + 1) * W * 200) + 1))
  have hR₀_ge4 : 4 ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨R, S, hR_gt, _, hS_iff, _, hS_sym, hS_ord, _, hblaschke⟩ :=
    exists_finite_blaschke_logDeriv_zetaEntireCompletion R₀ hR₀_ge4
  have hR_pos : 0 < R := by linarith only [hR_gt, hR₀_ge4]
  have hR_4W : 4 * W ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_gt.le
  have hR_err_bound :
      68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) * W / R ^ 2 ≤ 1 / 100 := by
    have hlog_sq : Real.log (2 * R + 3) ≤ 2 * Real.sqrt (2 * R + 3) := by
      have h1 := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (by linarith only [hR_pos] : 0 < 2 * R + 3))
      rw [Real.log_sqrt (by linarith only [hR_pos])] at h1; linarith only [h1]
    have h3R : 2 * R + 3 ≤ 3 * R := by linarith only [hR_gt, hR₀_ge4]
    have hsqrt3 : Real.sqrt (2 * R + 3) ≤ 2 * Real.sqrt R := by
      calc Real.sqrt (2 * R + 3) ≤ Real.sqrt (4 * R) :=
              Real.sqrt_le_sqrt (by linarith only [hR_gt, hR₀_ge4])
        _ = 2 * Real.sqrt R := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hmain_term : 2 * (2 * R + 3) * Real.log (2 * R + 3) ≤ 24 * R * Real.sqrt R := by
      have h1 : Real.log (2 * R + 3) ≤ 4 * Real.sqrt R := by linarith only [hlog_sq, hsqrt3]
      have h2 : 0 ≤ Real.log (2 * R + 3) := Real.log_nonneg (by linarith only [hR_gt, hR₀_ge4])
      nlinarith only [h1, h2, h3R, hR_pos, Real.sqrt_nonneg R]
    have hnum_le : 2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀ ≤
        24 * R * Real.sqrt R + (|C₀| + 1) := by linarith only [hmain_term, le_abs_self C₀]
    have hpart1 : 68 * (24 * R * Real.sqrt R) * W / R ^ 2 ≤ 1 / 200 := by
      have hR_sq : (68 * 24 * W * 200) ^ 2 ≤ R :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_gt.le
      have hsqrt_ge : 68 * 24 * W * 200 ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 68 * 24 * W * 200)]
        exact Real.sqrt_le_sqrt hR_sq
      have hsimpl : 68 * (24 * R * Real.sqrt R) * W / R ^ 2 =
          68 * 24 * W / Real.sqrt R := by
        have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
        have hsr0 : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hR_pos.ne', hsr0]
        nlinarith only [hsqR]
      rw [hsimpl, div_le_iff₀ (Real.sqrt_pos.mpr hR_pos)]
      linarith only [hsqrt_ge]
    have hpart2 : 68 * (|C₀| + 1) * W / R ^ 2 ≤ 1 / 200 := by
      have hR_ge : Real.sqrt (68 * (|C₀| + 1) * W * 200) ≤ R := by
        have htmp := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_gt.le
        linarith only [htmp]
      have hR2 : 68 * (|C₀| + 1) * W * 200 ≤ R ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_ge 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith only [hR2]
    calc 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) * W / R ^ 2
        ≤ 68 * (24 * R * Real.sqrt R + (|C₀| + 1)) * W / R ^ 2 := by gcongr
      _ = 68 * (24 * R * Real.sqrt R) * W / R ^ 2 + 68 * (|C₀| + 1) * W / R ^ 2 := by ring
      _ ≤ 1 / 200 + 1 / 200 := add_le_add hpart1 hpart2
      _ = 1 / 100 := by norm_num
  have hpoint_err : ∀ (s : ℝ) (k : Fin 5), 1 < s → s ≤ 2 →
      |(logDeriv TauCeti.LFunctions.zetaEntireCompletion
          ((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
        (∑ z ∈ S, (m z : ℂ) /
          (((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) - ((1 / 2 : ℂ) + z))).re| ≤
        1 / 100 := by
    intro s k hs1 hs2
    set w : ℂ := ((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) - (1 / 2 : ℂ)
    have hsw : (1 / 2 : ℂ) + w = (s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I := by simp [w]
    have hw_norm : ‖w‖ ≤ W := by
      have hre_w : |w.re| ≤ 2 := by
        rw [show w.re = s - 1 / 2 by simp [w], abs_le]
        constructor <;> linarith only [hs1, hs2]
      have him_w : |w.im| ≤ 4 * γ := by
        simp only [w, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
          Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero]
        rw [abs_of_nonneg (by positivity)]
        have hk4 : (k.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        exact mul_le_mul_of_nonneg_right hk4 (by linarith only [him₀])
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 + 4 * γ := add_le_add hre_w him_w
        _ ≤ W := by simp only [W]; linarith
    have hw_ne : TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w) ≠ 0 := by
      intro h0
      have hstrip := (zero_strip_of_zetaEntireCompletion_eq_zero h0).2.1
      rw [hsw] at hstrip
      simp at hstrip; linarith only [hs1, hstrip]
    have hb := hblaschke w (by linarith only [hw_norm, hR_4W]) hw_ne
    have hsum_eq :
        (∑ z ∈ S, (m z : ℂ) / (w - z)) =
        ∑ z ∈ S, (m z : ℂ) /
          (((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) - ((1 / 2 : ℂ) + z)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 1; simp [w]; ring
    have hb' :
        ‖logDeriv TauCeti.LFunctions.zetaEntireCompletion
            ((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) -
          ∑ z ∈ S, (m z : ℂ) /
            (((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) - ((1 / 2 : ℂ) + z))‖ ≤
        68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) * ‖w‖ / R ^ 2 := by
      rw [← hsum_eq, ← hsw]
      convert hb using 2
      simp only [C₀]; ring
    have hre_le := Complex.abs_re_le_norm
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion
          ((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) -
        ∑ z ∈ S, (m z : ℂ) /
          (((s : ℂ) + ((k.val : ℝ) * γ : ℝ) * I) - ((1 / 2 : ℂ) + z)))
    rw [Complex.sub_re] at hre_le
    refine hre_le.trans (hb'.trans ?_)
    have hM_nn : 0 ≤ 2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀ := by
      have h0le : ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖ ≤
          Real.exp (2 * (‖(1 / 2 : ℂ)‖ + 2) * Real.log (‖(1 / 2 : ℂ)‖ + 2) + 14) :=
        norm_zetaEntireCompletion_le (1 / 2 : ℂ)
      have hhalf_n : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
        norm_num
      rw [hhalf_n] at h0le
      have hlog0 : Real.log ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖ ≤
          2 * (1 / 2 + 2) * Real.log (1 / 2 + 2) + 14 := by
        rw [← Real.log_exp (2 * (1 / 2 + 2) * Real.log (1 / 2 + 2) + 14)]
        exact Real.log_le_log (norm_pos_iff.mpr zetaEntireCompletion_half_ne_zero) h0le
      have hlogR : Real.log (1 / 2 + 2) ≤ Real.log (2 * R + 3) :=
        Real.log_le_log (by norm_num) (by linarith only [hR_pos])
      have hlog52_nn : 0 ≤ Real.log (1 / 2 + 2) := Real.log_nonneg (by norm_num)
      have hmul : 2 * (1 / 2 + 2) * Real.log (1 / 2 + 2) ≤
          2 * (2 * R + 3) * Real.log (2 * R + 3) := by
        nlinarith only [hlogR, hlog52_nn, hR_pos]
      simp only [C₀]; linarith only [hlog0, hmul]
    have hcoeff_nn : 0 ≤ 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) / R ^ 2 := by
      positivity
    calc 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) * ‖w‖ / R ^ 2
        = (68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) / R ^ 2) * ‖w‖ := by ring
      _ ≤ (68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) / R ^ 2) * W :=
          mul_le_mul_of_nonneg_left hw_norm hcoeff_nn
      _ = 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + C₀) * W / R ^ 2 := by ring
      _ ≤ 1 / 100 := hR_err_bound
  -- Step 3: Paired Stechkin lower bound on the finite zero sum.
  set zsum : ℝ → ℝ → ℝ := fun s t ↦
    (∑ z ∈ S, (m z : ℂ) /
      (((s : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + z))).re
  have hzsum_pair : ∀ t : ℝ,
      zsum σ t - κ * zsum σ₁ t =
      (1 / 2 : ℝ) * ∑ z ∈ S, (m z : ℝ) *
        ((((σ - ((1 / 2 : ℂ) + z).re) /
            ((σ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) -
         κ * ((σ₁ - ((1 / 2 : ℂ) + z).re) /
            ((σ₁ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)))) := by
    intro t
    have hre_div : ∀ (s : ℝ) (z : ℂ),
        ((m z : ℂ) /
          (((s : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + z))).re =
        (m z : ℝ) *
          ((s - ((1 / 2 : ℂ) + z).re) /
            ((s - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) := by
      intro s z
      rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, Complex.inv_re, Complex.normSq_apply]
      congr 1
      have hre_d : (((s : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + z)).re =
          s - ((1 / 2 : ℂ) + z).re := by simp
      have him_d : (((s : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + z)).im =
          t - ((1 / 2 : ℂ) + z).im := by simp
      rw [hre_d, him_d]; ring
    have hz_eq : ∀ s : ℝ, zsum s t =
        ∑ z ∈ S, (m z : ℝ) *
          ((s - ((1 / 2 : ℂ) + z).re) /
            ((s - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) := by
      intro s
      simp only [zsum, Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ ↦ hre_div s z
    have hsym_sum : ∀ s : ℝ, zsum s t =
        ∑ z ∈ S, (m z : ℝ) *
          ((s - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((s - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) := by
      intro s
      rw [hz_eq s]
      refine Finset.sum_bij (fun z _ ↦ -conj z) (fun z hz ↦ (hS_sym z hz).2)
        (fun z₁ _ z₂ _ h ↦ by
          have := congrArg (fun x ↦ conj (-x)) h; simpa using this)
        (fun b hb ↦ ⟨-conj b, (hS_sym b hb).2, by simp⟩) (fun z _ ↦ ?_)
      dsimp only [m]
      rw [(hS_ord z).2]
      have h1 : ((1 / 2 : ℂ) + -conj z).re = 1 - ((1 / 2 : ℂ) + z).re := by simp; ring
      have h2 : ((1 / 2 : ℂ) + -conj z).im = ((1 / 2 : ℂ) + z).im := by simp
      rw [h1, h2]
      dsimp only [xiShift]; ring_nf
    have havg : ∀ s : ℝ, zsum s t =
        (1 / 2 : ℝ) * ∑ z ∈ S, (m z : ℝ) *
          ((s - ((1 / 2 : ℂ) + z).re) /
            ((s - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (s - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((s - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) := by
      intro s
      have h2s : 2 * zsum s t =
          ∑ z ∈ S, (m z : ℝ) *
            ((s - ((1 / 2 : ℂ) + z).re) /
              ((s - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
            (s - (1 - ((1 / 2 : ℂ) + z).re)) /
              ((s - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) := by
        calc 2 * zsum s t = zsum s t + zsum s t := by ring
          _ = (∑ z ∈ S, (m z : ℝ) *
                ((s - ((1 / 2 : ℂ) + z).re) /
                  ((s - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2))) +
              (∑ z ∈ S, (m z : ℝ) *
                ((s - (1 - ((1 / 2 : ℂ) + z).re)) /
                  ((s - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 +
                    (t - ((1 / 2 : ℂ) + z).im) ^ 2))) := by
                rw [← hz_eq s, ← hsym_sum s]
          _ = _ := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith only [h2s]
    rw [havg σ, havg σ₁,
      show κ * ((1 / 2 : ℝ) * ∑ z ∈ S, (m z : ℝ) *
        ((σ₁ - ((1 / 2 : ℂ) + z).re) /
            ((σ₁ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2))) =
      (1 / 2 : ℝ) * (κ * ∑ z ∈ S, (m z : ℝ) *
        ((σ₁ - ((1 / 2 : ℂ) + z).re) /
            ((σ₁ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 +
              (t - ((1 / 2 : ℂ) + z).im) ^ 2))) by ring,
      ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  have hterm_nn : ∀ t : ℝ, ∀ z ∈ S,
      0 ≤ (m z : ℝ) *
        ((((σ - ((1 / 2 : ℂ) + z).re) /
            ((σ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)) -
         κ * ((σ₁ - ((1 / 2 : ℂ) + z).re) /
            ((σ₁ - ((1 / 2 : ℂ) + z).re) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2) +
          (σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) /
            ((σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (t - ((1 / 2 : ℂ) + z).im) ^ 2)))) := by
    intro t z hz
    obtain ⟨hstrip0, hstrip1, _⟩ :=
      zero_strip_of_zetaEntireCompletion_eq_zero ((hS_iff z).mp hz).1
    exact mul_nonneg (Nat.cast_nonneg _)
      (stechkin_pair_nonneg hσ_gt (by linarith only [hσ_le]) hstrip0 hstrip1)
  have hzsum_nn : ∀ t : ℝ, 0 ≤ zsum σ t - κ * zsum σ₁ t := fun t ↦ by
    rw [hzsum_pair t]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun z hz ↦ hterm_nn t z hz)
  -- At `k = 1` (`t = γ`), retain the distinct pair `{a₀, -conj a₀} ⊆ S`.
  set a₀ : ℂ := ρ₀ - (1 / 2 : ℂ)
  have ha₀_S : a₀ ∈ S := by
    refine (hS_iff a₀).mpr ⟨by simpa [a₀] using hxi₀, ?_⟩
    have hnorm : ‖a₀‖ ≤ W := by
      have hre_a : |a₀.re| ≤ 1 := by
        rw [show a₀.re = β₀ - 1 / 2 by simp [a₀, β₀], abs_le]
        constructor <;> linarith only [hβ0, hβ1]
      have him_a : |a₀.im| ≤ γ := by
        rw [show a₀.im = γ by simp [a₀, γ], abs_of_nonneg (by linarith only [him₀])]
      calc ‖a₀‖ ≤ |a₀.re| + |a₀.im| := Complex.norm_le_abs_re_add_abs_im a₀
        _ ≤ 1 + γ := add_le_add hre_a him_a
        _ ≤ W := by simp only [W]; linarith only [him₀]
    linarith only [hnorm, hR_4W, hW_pos]
  have hβ₀_gt_half : 1 / 2 < β₀ := by
    have hlt : 1 / ((966 / 100 : ℝ) * L) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL_gt]
    linarith only [hcontra, hlt]
  have ha₀_ne_pair : a₀ ≠ -conj a₀ := by
    intro heq
    have hre_eq := congrArg Complex.re heq
    simp only [a₀, Complex.neg_re, Complex.conj_re, Complex.sub_re, Complex.div_ofNat_re,
      Complex.one_re] at hre_eq
    linarith only [hre_eq, hβ₀_gt_half]
  have hm₀_ge1 : 1 ≤ (m a₀ : ℝ) := by
    have hdiff : Differentiable ℂ xiShift :=
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.comp
        (differentiable_const (1 / 2 : ℂ) |>.add differentiable_id)
    have hanal : AnalyticOnNhd ℂ xiShift Set.univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have hne_top : analyticOrderAt xiShift a₀ ≠ ⊤ := by
      intro htop
      have hev : xiShift =ᶠ[𝓝 a₀] 0 := analyticOrderAt_eq_top.mp htop
      have hzero := hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ a₀) hev (Set.mem_univ (0 : ℂ))
      exact zetaEntireCompletion_half_ne_zero (by simpa [xiShift] using hzero)
    have hne0 : analyticOrderAt xiShift a₀ ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hanal a₀ (Set.mem_univ a₀),
        by simpa [xiShift, a₀] using hxi₀⟩
    have hnat : 1 ≤ m a₀ := Nat.pos_of_ne_zero fun hz ↦
      hne0 (by rw [← Nat.cast_analyticOrderNatAt hne_top, show analyticOrderNatAt xiShift a₀ = 0
        from hz, Nat.cast_zero])
    exact_mod_cast hnat
  have hzsum_k1 : 1 / (σ - β₀) - 1 / 9 ≤ zsum σ γ - κ * zsum σ₁ γ := by
    rw [hzsum_pair γ]
    set g_term : ℂ → ℝ := fun z ↦ (m z : ℝ) *
      ((((σ - ((1 / 2 : ℂ) + z).re) /
          ((σ - ((1 / 2 : ℂ) + z).re) ^ 2 + (γ - ((1 / 2 : ℂ) + z).im) ^ 2) +
        (σ - (1 - ((1 / 2 : ℂ) + z).re)) /
          ((σ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (γ - ((1 / 2 : ℂ) + z).im) ^ 2)) -
       κ * ((σ₁ - ((1 / 2 : ℂ) + z).re) /
          ((σ₁ - ((1 / 2 : ℂ) + z).re) ^ 2 + (γ - ((1 / 2 : ℂ) + z).im) ^ 2) +
        (σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) /
          ((σ₁ - (1 - ((1 / 2 : ℂ) + z).re)) ^ 2 + (γ - ((1 / 2 : ℂ) + z).im) ^ 2))))
    have hpair_sub : ({a₀, -conj a₀} : Finset ℂ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha₀_S
      · exact (hS_sym a₀ ha₀_S).2
    have hsum_ge : g_term a₀ + g_term (-conj a₀) ≤ ∑ z ∈ S, g_term z := by
      rw [← Finset.sum_pair ha₀_ne_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun z hz _ ↦ hterm_nn γ z hz)
    have hga_eq : g_term (-conj a₀) = g_term a₀ := by
      simp only [g_term]
      have hm_eq : m (-conj a₀) = m a₀ := (hS_ord a₀).2
      rw [hm_eq]
      have h1 : ((1 / 2 : ℂ) + -conj a₀).re = 1 - ((1 / 2 : ℂ) + a₀).re := by simp; ring
      have h2 : ((1 / 2 : ℂ) + -conj a₀).im = ((1 / 2 : ℂ) + a₀).im := by simp
      rw [h1, h2]; ring
    have hga_val : g_term a₀ = (m a₀ : ℝ) *
        (1 / (σ - β₀) + 1 / (σ - (1 - β₀)) -
          κ * (1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀)))) := by
      have hre1 : ((1 / 2 : ℂ) + a₀).re = β₀ := by simp [a₀, β₀]
      have him1 : ((1 / 2 : ℂ) + a₀).im = γ := by simp [a₀, γ]
      simp only [g_term, hre1, him1, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have d1 : σ - β₀ ≠ 0 := by linarith only [hσ_gt, hβ1]
      have d2 : σ - (1 - β₀) ≠ 0 := by linarith only [hσ_gt, hβ0]
      have d3 : σ₁ - β₀ ≠ 0 := by simp only [σ₁]; linarith only [hβ1]
      have d4 : σ₁ - (1 - β₀) ≠ 0 := by simp only [σ₁]; linarith only [hβ0]
      congr 1; field_simp [d1, d2, d3, d4]
    have hval_ge : 1 / (σ - β₀) - 1 / 9 ≤
        1 / (σ - β₀) + 1 / (σ - (1 - β₀)) -
          κ * (1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀))) := by
      have h1 : 1 / (112 / 100 : ℝ) ≤ 1 / (σ - (1 - β₀)) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith only [hσ_gt, hβ0])
          (by linarith only [hσ_le, hβ1])
      have h2 :
          1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀)) ≤ 1 / (σ₁ - 1) + 1 / σ₁ := by
        have hpos_l : 0 < (σ₁ - β₀) * (σ₁ - (1 - β₀)) := by
          have ha : 0 < σ₁ - β₀ := by simp only [σ₁]; linarith only [hβ1]
          have hb : 0 < σ₁ - (1 - β₀) := by simp only [σ₁]; linarith only [hβ0]
          exact mul_pos ha hb
        have hpos_r : 0 < (σ₁ - 1) * σ₁ := by simp only [σ₁]; norm_num
        rw [div_add_div _ _ (by simp only [σ₁]; linarith only [hβ1])
            (by simp only [σ₁]; linarith only [hβ0]),
          div_add_div _ _ (by simp only [σ₁]; norm_num) (by simp only [σ₁]; norm_num)]
        have hnum : 1 * (σ₁ - (1 - β₀)) + (σ₁ - β₀) * 1 = 2 * σ₁ - 1 := by ring
        have hnum2 : 1 * σ₁ + (σ₁ - 1) * 1 = 2 * σ₁ - 1 := by ring
        rw [hnum, hnum2]
        refine div_le_div_of_nonneg_left (by simp only [σ₁]; norm_num) hpos_r ?_
        have hdiff : (σ₁ - β₀) * (σ₁ - (1 - β₀)) - (σ₁ - 1) * σ₁ =
            β₀ * (1 - β₀) := by ring
        have hprod_nn : 0 ≤ β₀ * (1 - β₀) := mul_nonneg (by linarith only [hβ0])
          (by linarith only [hβ1])
        linarith only [hdiff, hprod_nn]
      have h3 : κ * (1 / (σ₁ - 1) + 1 / σ₁) ≤ 1 := by simp only [κ, σ₁]; norm_num
      have h4 : 1 / (112 / 100 : ℝ) - 1 ≥ -(1 / 9 : ℝ) := by norm_num
      have hκ0 : (0 : ℝ) ≤ κ := by simp only [κ]; norm_num
      have h2k : κ * (1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀))) ≤
          κ * (1 / (σ₁ - 1) + 1 / σ₁) := mul_le_mul_of_nonneg_left h2 hκ0
      linarith only [h1, h2k, h3, h4]
    have hinner_nn : 0 ≤ 1 / (σ - β₀) + 1 / (σ - (1 - β₀)) -
        κ * (1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀))) := by
      have hgt1 : 1 / (σ - β₀) > 1 := by
        rw [gt_iff_lt, one_lt_div (by linarith only [hσ_gt, hβ1])]
        linarith only [hσ_le, hβ₀_gt_half]
      linarith only [hval_ge, hgt1]
    have hge1 : 1 / (σ - β₀) - 1 / 9 ≤ g_term a₀ := by
      rw [hga_val]
      calc 1 / (σ - β₀) - 1 / 9
          ≤ 1 * (1 / (σ - β₀) + 1 / (σ - (1 - β₀)) -
              κ * (1 / (σ₁ - β₀) + 1 / (σ₁ - (1 - β₀)))) := by linarith only [hval_ge]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm₀_ge1 hinner_nn
    linarith only [hsum_ge, hga_eq, hge1]
  -- Step 4: Upper-bound each `k ∈ Fin 5` term in `hmain_nn` and reach a contradiction.
  have h0 : -(logDeriv riemannZeta (σ : ℂ)).re -
      κ * (-(logDeriv riemannZeta (σ₁ : ℂ)).re) ≤ 1 / (σ - 1) - 55 / 100 := by
    have hz0_eq : ∀ s : ℝ,
        zsum s 0 = (∑ z ∈ S, (m z : ℂ) / ((s : ℂ) - ((1 / 2 : ℂ) + z))).re := by
      intro s; simp [zsum]
    have herr1 := hpoint_err σ 0 hσ_gt (by linarith only [hσ_le])
    have herr2 := hpoint_err σ₁ 0 (by simp [σ₁]; norm_num) (by simp [σ₁]; norm_num)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero] at herr1 herr2
    rw [← hz0_eq σ] at herr1
    rw [← hz0_eq σ₁] at herr2
    exact stechkin_k0_ub hσ_gt hσ_le hlogpi herr1 herr2 (hzsum_nn 0)
  have hk_ub : ∀ k : Fin 5, 1 ≤ k.val →
      -(logDeriv riemannZeta ((σ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re -
        κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((k.val : ℝ) * γ : ℝ) * I)).re) ≤
        ((1 - κ) / 2) * (L + Real.log ((k.val : ℝ) / (2 * π))) + 4 / 100 -
          (zsum σ ((k.val : ℝ) * γ) - κ * zsum σ₁ ((k.val : ℝ) * γ)) := fun k hk1 ↦
    stechkin_kpos_ub k hσ_gt hσ_le him₀ hk1
      (hpoint_err σ k hσ_gt (by linarith only [hσ_le]))
      (hpoint_err σ₁ k (by simp [σ₁]; norm_num) (by simp [σ₁]; norm_num))
  have h1 := hk_ub 1 (by norm_num)
  have h2 := hk_ub 2 (by norm_num)
  have h3 := hk_ub 3 (by norm_num)
  have h4 := hk_ub 4 (by norm_num)
  have hz2 := hzsum_nn ((2 : ℝ) * γ)
  have hz3 := hzsum_nn ((3 : ℝ) * γ)
  have hz4 := hzsum_nn ((4 : ℝ) * γ)
  rw [Fin.sum_univ_five] at hmain_nn
  simp only [a, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
    add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at hmain_nn h1 h2 h3 h4
  have h1' : -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re -
      κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + (γ : ℂ) * I)).re) ≤
      ((1 - κ) / 2) * (L - 3 / 2) + 4 / 100 - (1 / (σ - β₀) - 1 / 9) := by
    simp only [κ] at *; linarith only [h1, hlog1, hzsum_k1]
  have h2' : -(logDeriv riemannZeta ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re -
      κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re) ≤
      ((1 - κ) / 2) * (L - 1) + 4 / 100 := by
    simp only [κ] at *; linarith only [h2, hlog2, hz2]
  have h3' : -(logDeriv riemannZeta ((σ : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re -
      κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re) ≤
      ((1 - κ) / 2) * (L - 1 / 2) + 4 / 100 := by
    simp only [κ] at *; linarith only [h3, hlog3, hz3]
  have h4' : -(logDeriv riemannZeta ((σ : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re -
      κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re) ≤
      ((1 - κ) / 2) * L + 4 / 100 := by
    simp only [κ] at *; linarith only [h4, hlog4, hz4]
  have hsig1 : 1 / (σ - 1) = L / c := by
    simp only [σ]; field_simp [hL_pos.ne', show c ≠ 0 by simp only [c]; norm_num]; ring
  have hsigβ : L / (c + 1 / (966 / 100 : ℝ)) < 1 / (σ - β₀) := by
    have hden_lt : σ - β₀ < (c + 1 / (966 / 100 : ℝ)) / L := by
      simp only [σ]
      have h1mb : 1 - β₀ < 1 / ((966 / 100 : ℝ) * L) := by linarith only [hcontra]
      have heq : 1 / ((966 / 100 : ℝ) * L) = (1 / (966 / 100 : ℝ)) / L := by ring
      rw [heq] at h1mb
      rw [add_div]
      linarith only [h1mb]
    have h1 : (1 / ((c + 1 / (966 / 100 : ℝ)) / L)) < 1 / (σ - β₀) :=
      one_div_lt_one_div_of_lt (by linarith only [hσ_gt, hβ1]) hden_lt
    rwa [one_div_div] at h1
  have hlin :
      (86669 / 62500 : ℝ) * (L / c - 55 / 100) +
      (29559 / 12500 : ℝ) * (((1 - κ) / 2) * (L - 3 / 2) + 4 / 100 -
        (L / (c + 1 / (966 / 100 : ℝ)) - 1 / 9)) +
      (7241 / 5000 : ℝ) * (((1 - κ) / 2) * (L - 1) + 4 / 100) +
      (59 / 100 : ℝ) * (((1 - κ) / 2) * (L - 1 / 2) + 4 / 100) +
      (1 / 8 : ℝ) * (((1 - κ) / 2) * L + 4 / 100) < 0 := by
    simp only [c, κ]
    ring_nf
    linarith only [hL_gt]
  have hcomb :
      0 < (86669 / 62500 : ℝ) * (L / c - 55 / 100) +
      (29559 / 12500 : ℝ) * (((1 - κ) / 2) * (L - 3 / 2) + 4 / 100 -
        (L / (c + 1 / (966 / 100 : ℝ)) - 1 / 9)) +
      (7241 / 5000 : ℝ) * (((1 - κ) / 2) * (L - 1) + 4 / 100) +
      (59 / 100 : ℝ) * (((1 - κ) / 2) * (L - 1 / 2) + 4 / 100) +
      (1 / 8 : ℝ) * (((1 - κ) / 2) * L + 4 / 100) := by
    rw [hsig1] at h0
    have h1'' : -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re -
        κ * (-(logDeriv riemannZeta ((σ₁ : ℂ) + (γ : ℂ) * I)).re) <
        ((1 - κ) / 2) * (L - 3 / 2) + 4 / 100 -
          (L / (c + 1 / (966 / 100 : ℝ)) - 1 / 9) := by
      linarith only [h1', hsigβ]
    linarith only [hmain_nn, h0, h1'', h2', h3', h4']
  linarith only [hlin, hcomb]

end

end ExplicitPrimeAbundancy
