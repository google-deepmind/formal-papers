module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Associated Legendre Functions of the First Kind on $(1, \infty)$

This module defines the complex and real associated Legendre functions of the first kind
$P_\nu^\mu(z)$ for arbitrary complex degree $\nu \in \mathbb{C}$ and order $\mu \in \mathbb{C}$ on
the right half-plane $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ ($z \neq 1$), and in
particular on $(1, \infty)$, via Olver's globally convergent hypergeometric representation
$$P_\nu^\mu(z) = \left(\frac{z + 1}{z - 1}\right)^{\mu / 2} \left(\frac{z + 1}{2}\right)^\nu
  \mathbf{F}\!\left(-\nu, -\nu - \mu; 1 - \mu; \frac{z - 1}{z + 1}\right),$$
where $\mathbf{F}(a, b; c; w) = {}_2F_1(a, b; c; w) / \Gamma(c)$ is the regularized Gauss
hypergeometric function (`Complex.regularizedGaussHGFun`).

## Main declarations

* `Complex.assocLegendreFirst`, `Real.assocLegendreFirst`: complex and real associated
  Legendre functions of the first kind $P_\nu^\mu(z)$, with `_def`, `hasSum_assocLegendreFirst`,
  and real-bridge lemmas.
* `Complex.analyticOnNhd_assocLegendreFirst_degree`, `Complex.hasDerivAt_assocLegendreFirst_degree`,
  `Complex.analyticOnNhd_assocLegendreFirst_right`, `Real.contDiffOn_assocLegendreFirst_right`:
  entireness in $\nu$ with termwise degree differentiation and analyticity/$C^\infty$ smoothness in
  the argument on $\{\mathrm{Re}\,z > 1\}$ / $(1, \infty)$.
* `Complex.assocLegendreFirst_zero_degree`, `Real.assocLegendreFirst_zero_degree`,
  `Complex.assocLegendreFirst_natCast_eq_zero_of_lt`,
  `Real.assocLegendreFirst_natCast_eq_zero_of_lt`: degree-$0$ evaluations and vanishing for
  integer degree $p < m$.
* `Complex.assocLegendreFirst_eq_regularizedGaussHGFun_one_sub_div_two`,
  `Real.assocLegendreFirst_eq_ordinaryHypergeometric`, `Complex.assocLegendreFirst_neg_sub_one`,
  `Real.assocLegendreFirst_neg_sub_one`: Pfaff equivalence with
  ${}_2F_1(-\nu, \nu + 1; 1 - \mu; (1 - z) / 2)$ and degree reflection symmetry
  $P_{-\nu - 1}^\mu = P_\nu^\mu$.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Complex

/-! ### 1. Definitions, Series Representation, and Real Bridge -/

/-- Associated Legendre function of the first kind $P_\nu^\mu(z)$ defined via the regularized
Gauss hypergeometric representation valid for all $\nu, \mu \in \mathbb{C}$ and
$\mathrm{Re}\,z > 0$ ($z \neq 1$). -/
def assocLegendreFirst (ν μ z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
    regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1))

/-- Definitional unfolding of `Complex.assocLegendreFirst`. -/
theorem assocLegendreFirst_def (ν μ z : ℂ) :
    assocLegendreFirst ν μ z = ((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
      regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1)) :=
  rfl

/-- For `0 < z.re`, the Möbius argument `(z - 1) / (z + 1)` lies strictly inside the open unit
disk. -/
theorem norm_sub_one_div_add_one_lt_one {z : ℂ} (hz : 0 < z.re) :
    ‖(z - 1) / (z + 1)‖ < 1 := by
  have hz1 : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith

/-- For `1 < z.re`, `(z + 1) / (z - 1)` has strictly positive real part. -/
theorem add_one_div_sub_one_re_pos {z : ℂ} (hz : 1 < z.re) :
    0 < ((z + 1) / (z - 1)).re := by
  have hzm1 : z - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hns : 0 < normSq (z - 1) := normSq_pos.mpr hzm1
  rw [div_re, sub_re, one_re, add_re, one_re, sub_im, one_im, sub_zero, add_im, one_im, add_zero,
    ← add_div]
  refine div_pos ?_ hns
  nlinarith [sq_nonneg z.im]

private lemma add_one_div_two_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < ((z + 1) / 2).re := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, add_re, one_re]; linarith

/-- Infinite series expansion of `Complex.assocLegendreFirst` valid for `0 < z.re`. -/
theorem hasSum_assocLegendreFirst (ν μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n : ℕ ↦ ((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
        (((ascPochhammer ℂ n).eval (-ν) * (ascPochhammer ℂ n).eval (-ν - μ)) /
          (n ! * Gamma (1 - μ + n)) * ((z - 1) / (z + 1)) ^ n))
      (assocLegendreFirst ν μ z) := by
  rw [assocLegendreFirst_def]
  exact ((Complex.hasSum_regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)
    (norm_sub_one_div_add_one_lt_one hz)).congr_fun fun n ↦ by
      rw [coeff_regularizedGaussHGFunSeries]).mul_left _

private lemma ascPochhammer_ofReal (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

/-- For real `ν, μ` and real `x > 1`, `Complex.assocLegendreFirst ν μ x` is real. -/
@[simp]
theorem assocLegendreFirst_ofReal_im (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (assocLegendreFirst (ν : ℂ) (μ : ℂ) (x : ℂ)).im = 0 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hw : ‖(((x - 1) / (x + 1) : ℝ) : ℂ)‖ < 1 := by
    simpa [ofReal_sub, ofReal_add, ofReal_div] using
      norm_sub_one_div_add_one_lt_one (z := (x : ℂ)) (by simpa using hx0)
  have h1 : 0 ≤ (x + 1) / (x - 1) := by positivity [sub_pos.mpr hx]
  have h2 : 0 ≤ (x + 1) / 2 := by positivity
  have hcp1 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) =
      ((((x + 1) / (x - 1)) ^ (μ / 2) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_add, ← ofReal_sub, ← ofReal_div, ← ofReal_ofNat, ← ofReal_div,
      ← ofReal_cpow h1]
  have hcp2 : (((x : ℂ) + 1) / 2) ^ (ν : ℂ) = ((((x + 1) / 2) ^ ν : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_add, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cpow h2]
  have hseries : HasSum (fun n : ℕ ↦
      ((((ascPochhammer ℝ n).eval (-ν) * (ascPochhammer ℝ n).eval (-ν - μ)) /
        (n ! * Real.Gamma (1 - μ + n)) * ((x - 1) / (x + 1)) ^ n : ℝ) : ℂ))
      (regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
        (((x : ℂ) - 1) / ((x : ℂ) + 1))) := by
    rw [show (((x : ℂ) - 1) / ((x : ℂ) + 1)) = (((x - 1) / (x + 1) : ℝ) : ℂ) by push_cast; ring]
    refine (Complex.hasSum_regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
      hw).congr_fun fun n ↦ ?_
    rw [coeff_regularizedGaussHGFunSeries, ofReal_mul, ofReal_div, ofReal_mul, ofReal_mul,
      ofReal_pow, ofReal_natCast,
      show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_ofReal,
      show ((-ν : ℝ) : ℂ) - (μ : ℂ) = ((-ν - μ : ℝ) : ℂ) by push_cast; ring,
      ascPochhammer_ofReal,
      show (1 - (μ : ℂ) + (n : ℂ)) = ((1 - μ + n : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have him : (regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
      (((x : ℂ) - 1) / ((x : ℂ) + 1))).im = 0 := by
    have him0 := hasSum_im hseries
    simp only [ofReal_im] at him0
    exact him0.unique hasSum_zero
  rw [assocLegendreFirst_def, hcp1, hcp2, mul_im, mul_im]
  simp [him]

end Complex

namespace Real

/-- Real associated Legendre function of the first kind $P_\nu^\mu(x)$ on $(1, \infty)$, defined
as the real part of `Complex.assocLegendreFirst`. -/
def assocLegendreFirst (ν μ x : ℝ) : ℝ :=
  (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (x : ℂ)).re

/-- Definitional unfolding of `Real.assocLegendreFirst`. -/
theorem assocLegendreFirst_def (ν μ x : ℝ) :
    assocLegendreFirst ν μ x = (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (x : ℂ)).re :=
  rfl

/-- Bridge from `Real.assocLegendreFirst` to `Complex.assocLegendreFirst` for `1 < x`. -/
theorem ofReal_assocLegendreFirst (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (assocLegendreFirst ν μ x : ℂ) = Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (x : ℂ) :=
  Complex.ext rfl (Complex.assocLegendreFirst_ofReal_im ν μ hx).symm

/-- Real infinite series expansion of `Real.assocLegendreFirst` for `1 < x`. -/
theorem hasSum_assocLegendreFirst (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasSum (fun n : ℕ ↦ ((x + 1) / (x - 1)) ^ (μ / 2) * ((x + 1) / 2) ^ ν *
        (((ascPochhammer ℝ n).eval (-ν) * (ascPochhammer ℝ n).eval (-ν - μ)) /
          (n ! * Real.Gamma (1 - μ + n)) * ((x - 1) / (x + 1)) ^ n))
      (assocLegendreFirst ν μ x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 : 0 ≤ (x + 1) / (x - 1) := by positivity [sub_pos.mpr hx]
  have h2 : 0 ≤ (x + 1) / 2 := by positivity
  have hs := Complex.hasSum_re
    (Complex.hasSum_assocLegendreFirst (ν : ℂ) (μ : ℂ) (z := (x : ℂ)) (by simpa using hx0))
  refine hs.congr_fun fun n ↦ ?_
  let r : ℝ := ((x + 1) / (x - 1)) ^ (μ / 2) * ((x + 1) / 2) ^ ν *
    (((ascPochhammer ℝ n).eval (-ν) * (ascPochhammer ℝ n).eval (-ν - μ)) /
      (n ! * Real.Gamma (1 - μ + n)) * ((x - 1) / (x + 1)) ^ n)
  have hterm :
      (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
        (((ascPochhammer ℂ n).eval (-(ν : ℂ)) * (ascPochhammer ℂ n).eval (-(ν : ℂ) - (μ : ℂ))) /
          (n ! * Complex.Gamma (1 - (μ : ℂ) + n)) *
          (((x : ℂ) - 1) / ((x : ℂ) + 1)) ^ n) = (r : ℂ) := by
    have hpoch1 : (ascPochhammer ℂ n).eval (-(ν : ℂ)) =
        (((ascPochhammer ℝ n).eval (-ν) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ascPochhammer_ofReal]
    have hpoch2 : (ascPochhammer ℂ n).eval (-(ν : ℂ) - (μ : ℂ)) =
        (((ascPochhammer ℝ n).eval (-ν - μ) : ℝ) : ℂ) := by
      rw [show -(ν : ℂ) - (μ : ℂ) = ((-ν - μ : ℝ) : ℂ) by push_cast; ring,
        Complex.ascPochhammer_ofReal]
    have hcp1 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) =
        ((((x + 1) / (x - 1) : ℝ) ^ (μ / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow h1]
    have hcp2 : (((x : ℂ) + 1) / 2) ^ (ν : ℂ) = ((((x + 1) / 2 : ℝ) ^ ν : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow h2]
    dsimp [r]
    rw [hcp1, hcp2, hpoch1, hpoch2,
      show (1 : ℂ) - (μ : ℂ) + (n : ℂ) = ((1 - μ + n : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

end Real

namespace Complex

/-! ### 2. Analyticity and Termwise Differentiation in Degree and Argument -/

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (ascPochhammer ℝ n).eval r := by
  rw [ascPochhammer_eval_eq_prod]
  exact prod_nonneg fun j _ ↦ by positivity

private lemma ascPochhammer_eval_mono (n : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (ascPochhammer ℝ n).eval r ≤ (ascPochhammer ℝ n).eval R := by
  rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod]
  gcongr with j _

private lemma ascPochhammer_eval_neg_eq (n : ℕ) (ν : ℂ) :
    (ascPochhammer ℂ n).eval (-ν) = (-1 : ℂ) ^ n * ∏ j ∈ range n, (ν - (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ, pow_succ]; ring

private lemma norm_ascPochhammer_eval_le (n : ℕ) (a : ℂ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hnorm : ‖a + (n : ℂ)‖ ≤ ‖a‖ + n := by
      simpa [Complex.norm_natCast] using norm_add_le a (n : ℂ)
    exact mul_le_mul ih hnorm (norm_nonneg _) (ascPochhammer_eval_nonneg n (norm_nonneg a))

private lemma norm_deriv_ascPochhammer_eval_neg_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) {ν : ℂ}
    (hν : ‖ν‖ ≤ R) :
    ‖deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) ν‖ ≤
      (n : ℝ) * (ascPochhammer ℝ n).eval R := by
  have hfun : (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) =
      fun t : ℂ ↦ (-1 : ℂ) ^ n * ∏ j ∈ range n, (t - (j : ℂ)) :=
    funext (ascPochhammer_eval_neg_eq n)
  rw [hfun, deriv_const_mul_field', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hd : HasDerivAt (fun t : ℂ ↦ ∏ j ∈ range n, (t - (j : ℂ)))
      (∑ j ∈ range n, ∏ i ∈ (range n).erase j, (ν - (i : ℂ))) ν := by
    simpa using HasDerivAt.fun_finsetProd (u := range n) (f := fun j (t : ℂ) ↦ t - (j : ℂ))
      (f' := fun _ ↦ (1 : ℂ)) (fun j _ ↦ (hasDerivAt_id ν).sub_const (j : ℂ))
  rw [hd.deriv]
  calc ‖∑ j ∈ range n, ∏ i ∈ (range n).erase j, (ν - (i : ℂ))‖
      ≤ ∑ j ∈ range n, ∏ i ∈ (range n).erase j, ‖ν - (i : ℂ)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_prod_le _ _)
    _ ≤ ∑ _j ∈ range n, (ascPochhammer ℝ n).eval R := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [ascPochhammer_eval_eq_prod, ← mul_prod_erase (range n) (fun i : ℕ ↦ R + i) hj]
        calc ∏ i ∈ (range n).erase j, ‖ν - (i : ℂ)‖
            ≤ ∏ i ∈ (range n).erase j, (R + i) := by
              gcongr with i _
              calc ‖ν - (i : ℂ)‖ ≤ ‖ν‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
                _ ≤ R + i := by
                  rw [Complex.norm_natCast]; exact add_le_add hν le_rfl
          _ ≤ (R + j) * ∏ i ∈ (range n).erase j, (R + i) :=
              le_mul_of_one_le_left (prod_nonneg fun i _ ↦ by positivity) (by linarith)
    _ = (n : ℝ) * (ascPochhammer ℝ n).eval R := by simp

private lemma summable_regularizedGaussHGFun_majorant (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (c : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + M) /
      (n ! * ‖Gamma (c + n)‖) * r ^ n) := by
  have hc : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hs := (((Complex.hasSum_regularizedGaussHGFun (R : ℂ) (R + M : ℂ) c hc).congr_fun
    fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]).summable).norm
  refine hs.congr fun n ↦ ?_
  have h1 : (ascPochhammer ℂ n).eval (R : ℂ) = (((ascPochhammer ℝ n).eval R : ℝ) : ℂ) :=
    (ascPochhammer_ofReal n R).symm
  have h2 : (ascPochhammer ℂ n).eval ((R : ℂ) + (M : ℂ)) =
      (((ascPochhammer ℝ n).eval (R + M) : ℝ) : ℂ) := by rw [← ofReal_add, ascPochhammer_ofReal]
  have hR_nn : 0 ≤ (ascPochhammer ℝ n).eval R := ascPochhammer_eval_nonneg n hR
  have hRM_nn : 0 ≤ (ascPochhammer ℝ n).eval (R + M) :=
    ascPochhammer_eval_nonneg n (add_nonneg hR hM)
  rw [h1, h2, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hR_nn,
    Real.norm_of_nonneg hRM_nn, Real.norm_of_nonneg hr0]

/-- Termwise derivative in the degree parameter `ν` of the regularized Gauss hypergeometric factor
`ν ↦ regularizedGaussHGFun (-ν) (-ν - μ) c w` on `‖w‖ < 1`. -/
theorem hasDerivAt_regularizedGaussHGFun_degree (ν μ c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun t : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w)
      (∑' n : ℕ, (deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
        (ascPochhammer ℂ n).eval (-t - μ)) ν) / (n ! * Gamma (c + n)) * w ^ n) ν := by
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  let R : ℝ := max 1 (‖ν‖ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  let r : ℝ := (‖w‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hw_lt_r : ‖w‖ < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let g : ℕ → ℂ → ℂ := fun n t ↦
    ((ascPochhammer ℂ n).eval (-t) * (ascPochhammer ℂ n).eval (-t - μ)) /
      (n ! * Gamma (c + n)) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n t ↦
    deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s) * (ascPochhammer ℂ n).eval (-s - μ)) t /
      (n ! * Gamma (c + n)) * w ^ n
  have hdiff_poly : ∀ n : ℕ, Differentiable ℂ
      (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s) * (ascPochhammer ℂ n).eval (-s - μ)) :=
    fun n ↦ ((ascPochhammer ℂ n).differentiable.comp differentiable_neg).mul
      ((ascPochhammer ℂ n).differentiable.comp (differentiable_neg.sub_const μ))
  have hg_deriv : ∀ n t, t ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n t) t :=
    fun n t _ ↦ (((hdiff_poly n t).hasDerivAt).div_const _).mul_const _
  have hq_norm : ‖‖w‖ / r‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hw0 hr_pos.le), div_lt_one hr_pos]; exact hw_lt_r
  have hsum_q := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  let C : ℝ := 2 * ∑' k : ℕ, (k : ℝ) ^ 1 * (‖w‖ / r) ^ k
  have hC_bd : ∀ n : ℕ, 2 * (n : ℝ) * ‖w‖ ^ n ≤ C * r ^ n := fun n ↦ by
    have hle : (n : ℝ) * (‖w‖ / r) ^ n ≤ ∑' k : ℕ, (k : ℝ) ^ 1 * (‖w‖ / r) ^ k := by
      simpa only [pow_one] using hsum_q.le_tsum n (fun k _ ↦ by positivity)
    calc 2 * (n : ℝ) * ‖w‖ ^ n
        = (2 * ((n : ℝ) * (‖w‖ / r) ^ n)) * r ^ n := by rw [div_pow]; field_simp [hr_pos.ne']
      _ ≤ C * r ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle' := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
          simpa only [C, pow_one] using hle'
  let u : ℕ → ℝ := fun n ↦
    C * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) /
      (n ! * ‖Gamma (c + n)‖) * r ^ n)
  have hu : Summable u :=
    (summable_regularizedGaussHGFun_majorant R ‖μ‖ hR0 (norm_nonneg μ) c hr0 hr1).mul_left C
  have hg_bound : ∀ n t, t ∈ Metric.ball (0 : ℂ) R → ‖g' n t‖ ≤ u n := by
    intro n t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have htR : ‖t‖ ≤ R := ht.le
    have htmR : ‖t + μ‖ ≤ R + ‖μ‖ := (norm_add_le t μ).trans (by linarith)
    have hd1_poly (z : ℂ) : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s))
        (-(ascPochhammer ℂ n).derivative.eval (-z)) z := by
      have hneg : HasDerivAt (fun s : ℂ ↦ -s) (-1 : ℂ) z := (hasDerivAt_id z).neg
      have hp : HasDerivAt (fun x : ℂ ↦ (ascPochhammer ℂ n).eval x)
          ((ascPochhammer ℂ n).derivative.eval (-z)) (-z) := (ascPochhammer ℂ n).hasDerivAt (-z)
      exact (hp.comp z hneg).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s))
        (deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) t) t := by
      rw [(hd1_poly t).deriv]; exact hd1_poly t
    have hd2 : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s - μ))
        (deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) (t + μ)) t := by
      rw [(hd1_poly (t + μ)).deriv]
      have hsub : HasDerivAt (fun s : ℂ ↦ -s - μ) (-1 : ℂ) t :=
        ((hasDerivAt_id t).neg.sub_const μ)
      have hp : HasDerivAt (fun x : ℂ ↦ (ascPochhammer ℂ n).eval x)
          ((ascPochhammer ℂ n).derivative.eval (-t - μ)) (-t - μ) :=
        (ascPochhammer ℂ n).hasDerivAt (-t - μ)
      refine (hp.comp t hsub).congr_deriv ?_
      rw [show -(t + μ) = -t - μ by ring]; ring
    have hderiv_prod :
        deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s) * (ascPochhammer ℂ n).eval (-s - μ)) t =
        deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) t * (ascPochhammer ℂ n).eval (-t - μ) +
        (ascPochhammer ℂ n).eval (-t) *
          deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) (t + μ) :=
      (hd1.mul hd2).deriv
    have hpoly_bd :
        ‖deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s) * (ascPochhammer ℂ n).eval (-s - μ)) t‖ ≤
        2 * (n : ℝ) * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) := by
      rw [hderiv_prod]
      have hA1 := norm_deriv_ascPochhammer_eval_neg_le hR1 n htR
      have hA2 : ‖(ascPochhammer ℂ n).eval (-t - μ)‖ ≤ (ascPochhammer ℝ n).eval (R + ‖μ‖) :=
        (norm_ascPochhammer_eval_le n _).trans (ascPochhammer_eval_mono n (norm_nonneg _)
          (by rw [show -t - μ = -(t + μ) by ring, norm_neg]; exact htmR))
      have hB1 : ‖(ascPochhammer ℂ n).eval (-t)‖ ≤ (ascPochhammer ℝ n).eval R :=
        (norm_ascPochhammer_eval_le n _).trans
          (by rw [norm_neg]; exact ascPochhammer_eval_mono n (norm_nonneg _) htR)
      have hB2 := norm_deriv_ascPochhammer_eval_neg_le
        (le_add_of_le_of_nonneg hR1 (norm_nonneg μ)) n htmR
      have hR_nn : 0 ≤ (ascPochhammer ℝ n).eval R := ascPochhammer_eval_nonneg n hR0
      have hRM_nn : 0 ≤ (ascPochhammer ℝ n).eval (R + ‖μ‖) :=
        ascPochhammer_eval_nonneg n (add_nonneg hR0 (norm_nonneg μ))
      calc ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) t * (ascPochhammer ℂ n).eval (-t - μ) +
            (ascPochhammer ℂ n).eval (-t) *
              deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) (t + μ)‖
          ≤ ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) t‖ *
              ‖(ascPochhammer ℂ n).eval (-t - μ)‖ +
            ‖(ascPochhammer ℂ n).eval (-t)‖ *
              ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) (t + μ)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ((n : ℝ) * (ascPochhammer ℝ n).eval R) * (ascPochhammer ℝ n).eval (R + ‖μ‖) +
              (ascPochhammer ℝ n).eval R * ((n : ℝ) * (ascPochhammer ℝ n).eval (R + ‖μ‖)) := by
            gcongr
        _ = 2 * (n : ℝ) * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) := by
            ring
    have hR_nn : 0 ≤ (ascPochhammer ℝ n).eval R := ascPochhammer_eval_nonneg n hR0
    have hRM_nn : 0 ≤ (ascPochhammer ℝ n).eval (R + ‖μ‖) :=
      ascPochhammer_eval_nonneg n (add_nonneg hR0 (norm_nonneg μ))
    dsimp only [g', u]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    calc ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s) *
          (ascPochhammer ℂ n).eval (-s - μ)) t‖ / (n ! * ‖Gamma (c + n)‖) * ‖w‖ ^ n
        ≤ (2 * (n : ℝ) * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖)) /
            (n ! * ‖Gamma (c + n)‖) * ‖w‖ ^ n := by gcongr
      _ = (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) /
            (n ! * ‖Gamma (c + n)‖) * (2 * (n : ℝ) * ‖w‖ ^ n) := by ring
      _ ≤ (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) /
            (n ! * ‖Gamma (c + n)‖) * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hC_bd n) (by positivity)
      _ = C * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) /
            (n ! * ‖Gamma (c + n)‖) * r ^ n) := by ring
  have hg0 : Summable (fun n ↦ g n 0) :=
    ((Complex.hasSum_regularizedGaussHGFun (-0) (-0 - μ) c hw).congr_fun fun n ↦ by
      rw [coeff_regularizedGaussHGFunSeries]).summable.congr fun n ↦ by simp [g]
  have hνR : ν ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (lt_add_one ‖ν‖) (le_max_right _ _)
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self (by linarith)) hg0 hνR
  have hfun : (fun t : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) = fun t ↦ ∑' n, g n t :=
    funext fun t ↦ ((Complex.hasSum_regularizedGaussHGFun (-t) (-t - μ) c hw).congr_fun
      fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]).tsum_eq.symm
  rw [hfun]
  simpa only [g'] using hd

/-- Termwise derivative in degree `ν` of `Complex.assocLegendreFirst ν μ z` for `0 < z.re`. -/
theorem hasDerivAt_assocLegendreFirst_degree (ν μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun t : ℂ ↦ assocLegendreFirst t μ z)
      (((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν *
        (log ((z + 1) / 2) *
          regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1)) +
        ∑' n : ℕ, (deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
          (ascPochhammer ℂ n).eval (-t - μ)) ν) / (n ! * Gamma (1 - μ + n)) *
            ((z - 1) / (z + 1)) ^ n)) ν := by
  have hz2_ne : (z + 1) / 2 ≠ 0 := fun h ↦ by
    have := add_one_div_two_re_pos hz; rw [h, zero_re] at this; exact this.false
  have hcp : HasDerivAt (fun t : ℂ ↦ ((z + 1) / 2) ^ t)
      (((z + 1) / 2) ^ ν * log ((z + 1) / 2)) ν := by
    simpa [mul_comm] using (hasDerivAt_id ν).const_cpow (Or.inl hz2_ne)
  have hF := hasDerivAt_regularizedGaussHGFun_degree ν μ (1 - μ)
    (norm_sub_one_div_add_one_lt_one hz)
  have hprod := (hcp.mul hF).const_mul (((z + 1) / (z - 1)) ^ (μ / 2))
  have hprod' : HasDerivAt (fun t : ℂ ↦ assocLegendreFirst t μ z) _ ν :=
    hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [assocLegendreFirst_def, mul_assoc])
  exact hprod'.congr_deriv (by ring)

/-- For fixed `μ : ℂ` and `z : ℂ` with `0 < z.re`, `ν ↦ assocLegendreFirst ν μ z` is entire on
`ℂ`. -/
theorem analyticOnNhd_assocLegendreFirst_degree (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ assocLegendreFirst ν μ z) .univ :=
  DifferentiableOn.analyticOnNhd
    (fun ν _ ↦
      (hasDerivAt_assocLegendreFirst_degree ν μ hz).differentiableAt.differentiableWithinAt)
    isOpen_univ

/-- For fixed `ν, μ : ℂ`, `z ↦ assocLegendreFirst ν μ z` is analytic on `{z : ℂ | 1 < z.re}`. -/
theorem analyticOnNhd_assocLegendreFirst_right (ν μ : ℂ) :
    AnalyticOnNhd ℂ (assocLegendreFirst ν μ) {z : ℂ | 1 < z.re} := by
  intro z hz
  have hz_re : 1 < z.re := by simpa only [Set.mem_ofPred_eq] using hz
  have hz0 : 0 < z.re := by linarith
  have hz_slit1 : (z + 1) / (z - 1) ∈ slitPlane := Or.inl (add_one_div_sub_one_re_pos hz_re)
  have hz_slit2 : (z + 1) / 2 ∈ slitPlane := Or.inl (add_one_div_two_re_pos hz0)
  have hzm1_ne : z - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hzp1_ne : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ ((w + 1) / (w - 1)) ^ (μ / 2)) z :=
    (((analyticAt_id.add analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hzm1_ne).cpow
      (analyticAt_const (v := μ / 2)) hz_slit1)
  have han2 : AnalyticAt ℂ (fun w : ℂ ↦ ((w + 1) / 2) ^ ν) z :=
    (((analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero).cpow
      (analyticAt_const (v := ν)) hz_slit2)
  have hw_eball : (z - 1) / (z + 1) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (norm_sub_one_div_add_one_lt_one hz0)
  have hanF : AnalyticAt ℂ (fun w : ℂ ↦
      regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((w - 1) / (w + 1))) z := by
    have hF := analyticOnNhd_regularizedHGFun_of_card_eq_add_one (a := {-ν, -ν - μ}) (b := {1 - μ})
      rfl _ hw_eball
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) / (w + 1)) z :=
      (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hzp1_ne
    exact hF.comp_of_eq hg rfl
  exact (han1.mul han2).mul hanF

end Complex

namespace Real

/-- For fixed `ν, μ : ℝ`, `x ↦ Real.assocLegendreFirst ν μ x` is $C^\infty$ on `(1, ∞)`. -/
theorem contDiffOn_assocLegendreFirst_right (ν μ : ℝ) :
    ContDiffOn ℝ ⊤ (assocLegendreFirst ν μ) (Set.Ioi 1) := fun x hx ↦
  (Complex.analyticOnNhd_assocLegendreFirst_right (ν : ℂ) (μ : ℂ) (x : ℂ)
    (by simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using Set.mem_Ioi.mp hx)
    ).contDiffAt.real_of_complex.contDiffWithinAt

/-- For fixed `μ : ℝ` and `x > 1`, `ν ↦ Real.assocLegendreFirst ν μ x` is $C^\infty$ on `ℝ`. -/
theorem contDiff_assocLegendreFirst_degree (μ : ℝ) {x : ℝ} (hx : 1 < x) :
    ContDiff ℝ ⊤ (fun ν : ℝ ↦ assocLegendreFirst ν μ x) := by
  have hc : ContDiff ℂ ⊤ (fun ν : ℂ ↦ Complex.assocLegendreFirst ν (μ : ℂ) (x : ℂ)) :=
    contDiffOn_univ.mp ((Complex.analyticOnNhd_assocLegendreFirst_degree (μ : ℂ) (z := (x : ℂ))
      (by simpa using (by linarith : (0 : ℝ) < x))).contDiffOn uniqueDiffOn_univ)
  exact Complex.reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

end Real

namespace Complex

/-! ### 3. Special Values and Vanishing for Integer Degrees -/

/-- Degree-zero evaluation: $P_0^\mu(z) = \Gamma(1 - \mu)^{-1} ((z + 1) / (z - 1))^{\mu / 2}$ for
`0 < z.re`. -/
theorem assocLegendreFirst_zero_degree (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    assocLegendreFirst 0 μ z = (Gamma (1 - μ))⁻¹ * ((z + 1) / (z - 1)) ^ (μ / 2) := by
  have hs := hasSum_assocLegendreFirst 0 μ hz
  have huniq := hs.unique (hasSum_single (0 : ℕ) fun n hn ↦ by
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
      have h0 : (ascPochhammer ℂ (n + 1)).eval (-0 : ℂ) = 0 := by
        rw [neg_zero, ascPochhammer_eval_eq_zero_iff]; exact ⟨0, Nat.succ_pos n, by simp⟩
      rw [h0]; simp)
  rw [huniq]
  simp only [neg_zero, ascPochhammer_zero, eval_one, one_mul, Nat.factorial_zero, Nat.cast_one,
    Nat.cast_zero, add_zero, pow_zero, mul_one, cpow_zero]
  ring

/-- Vanishing for positive integer order larger than integer degree: $P_p^m(z) = 0$ for `p < m`
when `0 < z.re`. -/
theorem assocLegendreFirst_natCast_eq_zero_of_lt {p m : ℕ} (hpm : p < m) {z : ℂ} (hz : 0 < z.re) :
    assocLegendreFirst (p : ℂ) (m : ℂ) z = 0 := by
  refine (hasSum_assocLegendreFirst (p : ℂ) (m : ℂ) hz).unique (hasSum_zero.congr_fun fun n ↦ ?_)
  by_cases hn : n < m
  · have hG : Gamma (1 - (m : ℂ) + n) = 0 := by
      have hk : 1 - (m : ℂ) + n = -((m - n - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hk, Gamma_neg_nat_eq_zero]
    simp [hG]
  · have hp0 : (ascPochhammer ℂ n).eval (-(p : ℂ)) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n (-(p : ℂ))).mpr ⟨p, by omega, by ring⟩
    simp [hp0]

end Complex

namespace Real

/-- Degree-zero evaluation: $P_0^\mu(x) = \Gamma(1 - \mu)^{-1} ((x + 1) / (x - 1))^{\mu / 2}$ for
`1 < x`. -/
theorem assocLegendreFirst_zero_degree (μ : ℝ) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst 0 μ x = (Real.Gamma (1 - μ))⁻¹ * ((x + 1) / (x - 1)) ^ (μ / 2) := by
  have h1 : 0 ≤ (x + 1) / (x - 1) := by positivity [sub_pos.mpr hx]
  have hx0 : (0 : ℂ).re < (x : ℂ).re := by simpa using (by linarith : (0 : ℝ) < x)
  have hC := Complex.assocLegendreFirst_zero_degree (μ : ℂ) (z := (x : ℂ)) hx0
  rw [assocLegendreFirst_def, Complex.ofReal_zero, hC]
  rw [show (1 : ℂ) - (μ : ℂ) = ((1 - μ : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow h1,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Vanishing for positive integer order larger than integer degree: $P_p^m(x) = 0$ for `p < m`
when `1 < x`. -/
theorem assocLegendreFirst_natCast_eq_zero_of_lt {p m : ℕ} (hpm : p < m) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst (p : ℝ) (m : ℝ) x = 0 := by
  rw [assocLegendreFirst_def]
  norm_cast
  rw [Complex.assocLegendreFirst_natCast_eq_zero_of_lt hpm
    (by simpa using (by linarith : (0 : ℝ) < x)), Complex.zero_re]

end Real

namespace Complex

/-! ### 4. Pfaff Equivalence and Degree Reflection Symmetry -/

private lemma binomial_one_sub_hasSum (s : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval (-s) / (k ! : ℂ) * w ^ k) ((1 - w) ^ s) := by
  have hbin := one_add_cpow_hasFPowerSeriesOnBall_zero (a := s)
  have hw_mem : (-w) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have hs := hbin.hasSum hw_mem
  rw [show (1 + (0 + -w) : ℂ) = 1 - w by ring] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [binomialSeries_apply]
  have hprod : (List.ofFn (fun _ : Fin k ↦ -w)).prod = (-w) ^ k := by simp
  have hdesc : (descPochhammer ℂ k).eval s = (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-s) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, ← mul_assoc, ← pow_add, ← two_mul]; simp
  rw [hprod, smul_eq_mul, Ring.choose_eq_smul,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    ← descPochhammer_eval_eq_ascPochhammer, hdesc]
  have hneg : (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := by rw [← mul_pow]; ring
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
  rw [hneg, smul_eq_mul]
  simp only [div_eq_mul_inv]
  linear_combination -(((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-s) * w ^ k)) * hsq

private lemma ascPochhammer_eval_add_nat (m n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma choose_eq_factorial_mul_inv {n j : ℕ} (hjn : j ≤ n) :
    (n.choose j : ℂ) = (n ! : ℂ) * ((j ! : ℂ)⁻¹ * ((n - j)! : ℂ)⁻¹) := by
  have hcast : ((n.choose j * j ! * (n - j)! : ℕ) : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  push_cast at hcast
  have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnj_ne : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  rw [← hcast]; field_simp [hj_ne, hnj_ne]

private lemma pfaff_summable (ν μ : ℂ) {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    let g : ℕ × ℕ → ℂ := fun p ↦
      ((ascPochhammer ℂ p.1).eval (-ν) * (ascPochhammer ℂ p.1).eval (-ν - μ)) /
        (p.1 ! * Gamma (1 - μ + p.1)) * (-1) ^ p.1 *
        ((ascPochhammer ℂ p.2).eval (p.1 - ν) / p.2 !) * w ^ (p.1 + p.2)
    Summable g := by
  intro g
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
  have hinner_bd : ∀ j : ℕ,
      Summable (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (j + ‖ν‖) / (k ! : ℝ) * ‖w‖ ^ k) ∧
      ∑' k : ℕ, (ascPochhammer ℝ k).eval (j + ‖ν‖) / (k ! : ℝ) * ‖w‖ ^ k =
        (1 - ‖w‖) ^ (-(j + ‖ν‖)) := fun j ↦ by
    let t : ℝ := -(j + ‖ν‖)
    have hbin := binomial_one_sub_hasSum (t : ℂ) (w := (‖w‖ : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hw0] using hw1)
    have hcon : HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (j + ‖ν‖) / (k ! : ℝ) * ‖w‖ ^ k)
        ((1 - ‖w‖) ^ t) := by
      have hre := hasSum_re hbin
      have hlhs : (fun k : ℕ ↦ ((ascPochhammer ℂ k).eval (-(t : ℂ)) / (k ! : ℂ) *
          (‖w‖ : ℂ) ^ k).re) =
          fun k : ℕ ↦ (ascPochhammer ℝ k).eval (j + ‖ν‖) / (k ! : ℝ) * ‖w‖ ^ k := by
        ext k
        rw [show -(t : ℂ) = (((j + ‖ν‖ : ℝ)) : ℂ) by dsimp [t]; push_cast; ring,
          ← ascPochhammer_ofReal, ← ofReal_natCast, ← ofReal_pow, ← ofReal_div, ← ofReal_mul,
          ofReal_re]
      have hrhs : ((1 - (‖w‖ : ℂ)) ^ (t : ℂ)).re = (1 - ‖w‖) ^ t := by
        rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow (by linarith), ofReal_re]
      rw [← hlhs, ← hrhs]
      exact hre
    exact ⟨hcon.summable, hcon.tsum_eq⟩
  have hsumm_g_col : ∀ j : ℕ, Summable (fun k ↦ ‖g (j, k)‖) := fun j ↦ by
    refine ((hinner_bd j).1.mul_left
      ‖((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
        (j ! * Gamma (1 - μ + j)) * (-1) ^ j * w ^ j‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle : ‖(ascPochhammer ℂ k).eval ((j : ℂ) - ν)‖ ≤ (ascPochhammer ℝ k).eval (j + ‖ν‖) :=
      (norm_ascPochhammer_eval_le k _).trans (ascPochhammer_eval_mono k (norm_nonneg _)
        (by simpa [Complex.norm_natCast] using norm_sub_le (j : ℂ) ν))
    have hrew : g (j, k) =
        (((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
          (j ! * Gamma (1 - μ + j)) * (-1) ^ j * w ^ j) *
        ((ascPochhammer ℂ k).eval ((j : ℂ) - ν) / (k ! : ℂ) * w ^ k) := by
      dsimp only [g]; rw [pow_add]; ring
    have hg_norm : ‖g (j, k)‖ =
        ‖((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
          (j ! * Gamma (1 - μ + j)) * (-1) ^ j * w ^ j‖ *
        (‖(ascPochhammer ℂ k).eval ((j : ℂ) - ν)‖ / (k ! : ℝ) * ‖w‖ ^ k) := by
      rw [hrew, norm_mul]
      congr 1
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    rw [hg_norm]
    gcongr
  have hcol_bound : Summable (fun j : ℕ ↦ ∑' k : ℕ, ‖g (j, k)‖) := by
    have hq : ‖w‖ / (1 - ‖w‖) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hC_sum := (((Complex.hasSum_regularizedGaussHGFun (‖ν‖ : ℂ) (‖ν‖ + ‖μ‖ : ℂ) (1 - μ)
      (z := ((‖w‖ / (1 - ‖w‖) : ℝ) : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw0 (by linarith))]
        exact hq)).congr_fun fun j ↦ by rw [coeff_regularizedGaussHGFunSeries]).summable).norm
      |>.mul_left ((1 - ‖w‖) ^ (-‖ν‖))
    refine hC_sum.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ norm_nonneg _) fun j ↦ ?_
    have hle_col : ∑' k : ℕ, ‖g (j, k)‖ ≤
        ‖((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
          (j ! * Gamma (1 - μ + j))‖ * ‖w‖ ^ j *
          ∑' k : ℕ, (ascPochhammer ℝ k).eval (j + ‖ν‖) / (k ! : ℝ) * ‖w‖ ^ k := by
      rw [← tsum_mul_left]
      refine (hsumm_g_col j).tsum_le_tsum (fun k ↦ ?_) ((hinner_bd j).1.mul_left _)
      have hle : ‖(ascPochhammer ℂ k).eval ((j : ℂ) - ν)‖ ≤ (ascPochhammer ℝ k).eval (j + ‖ν‖) :=
        (norm_ascPochhammer_eval_le k _).trans (ascPochhammer_eval_mono k (norm_nonneg _)
          (by simpa [Complex.norm_natCast] using norm_sub_le (j : ℂ) ν))
      have hrew : g (j, k) =
          (-1) ^ j *
            ((((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
              (j ! * Gamma (1 - μ + j))) * w ^ j) *
            ((ascPochhammer ℂ k).eval ((j : ℂ) - ν) / (k ! : ℂ) * w ^ k) := by
        dsimp only [g]; rw [pow_add]; ring
      have hg_norm : ‖g (j, k)‖ =
          ‖((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
            (j ! * Gamma (1 - μ + j))‖ * ‖w‖ ^ j *
          (‖(ascPochhammer ℂ k).eval ((j : ℂ) - ν)‖ / (k ! : ℝ) * ‖w‖ ^ k) := by
        rw [hrew, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_mul, norm_pow]
        congr 1
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      rw [hg_norm]
      gcongr
    rw [(hinner_bd j).2] at hle_col
    have hj_bd1 : ‖(ascPochhammer ℂ j).eval (-ν)‖ ≤ (ascPochhammer ℝ j).eval ‖ν‖ := by
      simpa [norm_neg] using norm_ascPochhammer_eval_le j (-ν)
    have hj_bd2 : ‖(ascPochhammer ℂ j).eval (-ν - μ)‖ ≤
        (ascPochhammer ℝ j).eval (‖ν‖ + ‖μ‖) := by
      refine (norm_ascPochhammer_eval_le j _).trans (ascPochhammer_eval_mono j (norm_nonneg _) ?_)
      rw [show -ν - μ = -(ν + μ) by ring, norm_neg]; exact norm_add_le ν μ
    have h1mw_pos : 0 < 1 - ‖w‖ := by linarith
    have hrpow : (1 - ‖w‖) ^ (-((j : ℝ) + ‖ν‖)) = (1 - ‖w‖) ^ (-‖ν‖) * ((1 - ‖w‖)⁻¹) ^ j := by
      rw [neg_add, Real.rpow_add h1mw_pos, mul_comm, Real.rpow_neg h1mw_pos.le (j : ℝ),
        Real.rpow_natCast, inv_pow]
    refine hle_col.trans ?_
    rw [hrpow]
    have h1 : (ascPochhammer ℂ j).eval (‖ν‖ : ℂ) =
        (((ascPochhammer ℝ j).eval ‖ν‖ : ℝ) : ℂ) := (ascPochhammer_ofReal j ‖ν‖).symm
    have h2 : (ascPochhammer ℂ j).eval ((‖ν‖ : ℂ) + (‖μ‖ : ℂ)) =
        (((ascPochhammer ℝ j).eval (‖ν‖ + ‖μ‖) : ℝ) : ℂ) := by
      rw [← ofReal_add, ascPochhammer_ofReal]
    have hRHS_eq : ‖(ascPochhammer ℂ j).eval (‖ν‖ : ℂ) *
        (ascPochhammer ℂ j).eval ((‖ν‖ : ℂ) + (‖μ‖ : ℂ)) / (↑j ! * Gamma (1 - μ + ↑j)) *
        ((‖w‖ / (1 - ‖w‖) : ℝ) : ℂ) ^ j‖ =
        ((ascPochhammer ℝ j).eval ‖ν‖ * (ascPochhammer ℝ j).eval (‖ν‖ + ‖μ‖) /
          (j ! * ‖Gamma (1 - μ + j)‖)) * (‖w‖ / (1 - ‖w‖)) ^ j := by
      rw [h1, h2, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (ascPochhammer_eval_nonneg j (norm_nonneg ν)),
        Real.norm_of_nonneg (ascPochhammer_eval_nonneg j (by positivity)),
        Real.norm_of_nonneg (div_nonneg hw0 h1mw_pos.le)]
    rw [hRHS_eq, norm_div, norm_mul, norm_mul, Complex.norm_natCast]
    calc (‖eval (-ν) (ascPochhammer ℂ j)‖ * ‖eval (-ν - μ) (ascPochhammer ℂ j)‖ /
            (↑j ! * ‖Gamma (1 - μ + ↑j)‖)) * ‖w‖ ^ j *
          ((1 - ‖w‖) ^ (-‖ν‖) * ((1 - ‖w‖)⁻¹) ^ j)
        = (1 - ‖w‖) ^ (-‖ν‖) * (‖eval (-ν) (ascPochhammer ℂ j)‖ *
            ‖eval (-ν - μ) (ascPochhammer ℂ j)‖ / (↑j ! * ‖Gamma (1 - μ + ↑j)‖) *
            (‖w‖ / (1 - ‖w‖)) ^ j) := by rw [div_pow, inv_pow]; ring
      _ ≤ (1 - ‖w‖) ^ (-‖ν‖) * ((ascPochhammer ℝ j).eval ‖ν‖ *
            (ascPochhammer ℝ j).eval (‖ν‖ + ‖μ‖) / (j ! * ‖Gamma (1 - μ + ↑j)‖) *
            (‖w‖ / (1 - ‖w‖)) ^ j) := by
          gcongr; exact ascPochhammer_eval_nonneg j (norm_nonneg ν)
  have hsumm_sigma : Summable (fun p : Σ _ : ℕ, ℕ ↦ ‖g (p.1, p.2)‖) :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hsumm_g_col, hcol_bound⟩
  have hsumm_g_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mp hsumm_sigma
  exact hsumm_g_norm.of_norm

private lemma regularizedGaussHGFun_pfaff (ν μ : ℂ) {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    (1 - w) ^ ν * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) (-w / (1 - w)) =
      regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) w := by
  have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
  have h1mw_norm : 1 / 2 < ‖1 - w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at htri; linarith
  have h1mw_ne : 1 - w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_mob : ‖-w / (1 - w)‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr h1mw_ne)]; linarith [h1mw_norm]
  let g : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.1).eval (-ν) * (ascPochhammer ℂ p.1).eval (-ν - μ)) /
      (p.1 ! * Gamma (1 - μ + p.1)) * (-1) ^ p.1 *
      ((ascPochhammer ℂ p.2).eval (p.1 - ν) / p.2 !) * w ^ (p.1 + p.2)
  have hsumm_g : Summable g := pfaff_summable ν μ hw
  have hLHS : ∑' p : ℕ × ℕ, g p =
      (1 - w) ^ ν * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) (-w / (1 - w)) := by
    rw [hsumm_g.tsum_prod' (fun j ↦ hsumm_g.comp_injective (Prod.mk_right_injective j)),
      ((Complex.hasSum_regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) hw_mob).congr_fun fun n ↦ by
        rw [coeff_regularizedGaussHGFunSeries]).tsum_eq.symm,
      ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hcol : ∑' k : ℕ, g (j, k) =
        ((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
          (j ! * Gamma (1 - μ + j)) * (-1) ^ j * w ^ j * (1 - w) ^ (ν - j) := by
      have hbin := (binomial_one_sub_hasSum (ν - j) hw1).mul_left
        (((ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ j).eval (-ν - μ)) /
          (j ! * Gamma (1 - μ + j)) * (-1) ^ j * w ^ j)
      refine (hbin.congr_fun fun k ↦ ?_).tsum_eq
      dsimp only [g]; rw [show -((ν : ℂ) - j) = (j : ℂ) - ν by ring, pow_add]; ring
    rw [hcol, show (ν - (j : ℂ)) = ν + -(j : ℂ) by ring, cpow_add _ _ h1mw_ne, cpow_neg,
      cpow_natCast, div_pow, neg_eq_neg_one_mul w, mul_pow]
    ring
  have hRHS : ∑' p : ℕ × ℕ, g p = regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) w := by
    rw [((Complex.hasSum_regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) hw1).congr_fun fun n ↦ by
      rw [coeff_regularizedGaussHGFunSeries]).tsum_eq.symm]
    let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun q ↦ (q.2.val, q.1 - q.2.val)
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
          refine Sigma.ext (by dsimp; omega) ?_
          exact Fin.heq_ext_iff (by dsimp; omega) |>.mpr rfl
        right_inv := fun ⟨j, k⟩ ↦ by ext <;> [rfl; (dsimp; omega)] }
    have hsumm_sig : Summable (fun q : Σ n : ℕ, Fin (n + 1) ↦ g (e q)) :=
      e.summable_iff.mpr hsumm_g
    rw [← e.tsum_eq g, hsumm_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    have hsum_fin : (∑ b : Fin (n + 1), g (e ⟨n, b⟩)) = ∑ j ∈ range (n + 1), g (j, n - j) := by
      simpa [e] using Fin.sum_univ_eq_sum_range (fun j ↦ g (j, n - j)) (n + 1)
    rw [hsum_fin]
    have hterm : ∀ j ∈ range (n + 1), g (j, n - j) =
        (((ascPochhammer ℂ n).eval (-ν)) / (n ! * Gamma (1 - μ + n)) * w ^ n) *
          ((-1 : ℂ) ^ j * (n.choose j : ℂ) * (ascPochhammer ℂ j).eval (-ν - μ) *
            (ascPochhammer ℂ (n - j)).eval ((1 - μ) + j)) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hnu : (ascPochhammer ℂ j).eval (-ν) * (ascPochhammer ℂ (n - j)).eval (j - ν) =
          (ascPochhammer ℂ n).eval (-ν) := by
        have h := ascPochhammer_eval_add_nat j (n - j) (-ν)
        rw [Nat.add_sub_of_le hjn, show -ν + (j : ℂ) = j - ν by ring] at h
        exact h.symm
      have hG := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (1 - μ + j) (n - j)
      rw [show 1 - μ + (j : ℂ) + ((n - j : ℕ) : ℂ) = 1 - μ + n by
        rw [Nat.cast_sub hjn]; ring] at hG
      dsimp only [g]
      rw [Nat.add_sub_of_le hjn, choose_eq_factorial_mul_inv hjn]
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      calc (eval (-ν) (ascPochhammer ℂ j) * eval (-ν - μ) (ascPochhammer ℂ j)) /
              (↑j ! * Gamma (1 - μ + ↑j)) * (-1) ^ j *
              (eval (↑j - ν) (ascPochhammer ℂ (n - j)) / ↑(n - j)!) * w ^ n
          = (eval (-ν) (ascPochhammer ℂ j) * eval (↑j - ν) (ascPochhammer ℂ (n - j))) *
              (Gamma (1 - μ + ↑j))⁻¹ * ((j ! : ℂ)⁻¹ * ((n - j)! : ℂ)⁻¹) *
              (-1) ^ j * eval (-ν - μ) (ascPochhammer ℂ j) * w ^ n := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = _ := by rw [hnu, hG]; field_simp [hn_ne]
    rw [sum_congr rfl hterm, ← mul_sum,
      TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer n (-ν - μ) (1 - μ),
      show (1 - μ) - (-ν - μ) = ν + 1 by ring]
    ring
  exact hLHS.symm.trans hRHS

private lemma assocLegendreFirst_pfaff_core (ν μ : ℂ) :
    Set.EqOn
      (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ ν *
        regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((ζ - 1) / (ζ + 1)))
      (fun ζ : ℂ ↦ regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) ((1 - ζ) / 2))
      ({ζ : ℂ | 0 < ζ.re} ∩ Metric.ball 1 2) := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re} ∩ Metric.ball 1 2
  have hU_conn : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball (1 : ℂ) 2)).isPreconnected
  have hanL : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ ν *
      regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((ζ - 1) / (ζ + 1))) U := by
    intro ζ hζ
    have hζ0 : 0 < ζ.re := by simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using hζ.1
    have hzp1_ne : ζ + 1 ≠ 0 := fun h ↦ by
      have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ ((w + 1) / 2) ^ ν) ζ :=
      ((analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero).cpow
        (analyticAt_const (v := ν)) (Or.inl (add_one_div_two_re_pos hζ0))
    have hF := analyticOnNhd_regularizedHGFun_of_card_eq_add_one (a := {-ν, -ν - μ}) (b := {1 - μ})
      rfl ((ζ - 1) / (ζ + 1)) (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact ENNReal.ofReal_lt_one.mpr (norm_sub_one_div_add_one_lt_one hζ0))
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) / (w + 1)) ζ :=
      (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hzp1_ne
    exact h1.mul (hF.comp_of_eq hg rfl)
  have hanR : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) ((1 - ζ) / 2)) U := by
    intro ζ hζ
    have hball : ‖(1 - ζ) / 2‖ < 1 := by
      have hζb : ζ ∈ Metric.ball (1 : ℂ) 2 := hζ.2
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hζb
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hF := analyticOnNhd_regularizedHGFun_of_card_eq_add_one (a := {-ν, ν + 1}) (b := {1 - μ})
      rfl ((1 - ζ) / 2) (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact ENNReal.ofReal_lt_one.mpr hball)
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) / 2) ζ :=
      (analyticAt_const.sub analyticAt_id).div analyticAt_const two_ne_zero
    exact hF.comp_of_eq hg rfl
  have hev : (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ ν *
      regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((ζ - 1) / (ζ + 1))) =ᶠ[𝓝 (1 : ℂ)]
      (fun ζ : ℂ ↦ regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) ((1 - ζ) / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) one_pos] with ζ hζ
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hζ
    have hw : ‖(1 - ζ) / 2‖ < 1 / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have hpf := regularizedGaussHGFun_pfaff ν μ hw
    have h1mw : 1 - (1 - ζ) / 2 = (ζ + 1) / 2 := by ring
    have hzp1_ne : ζ + 1 ≠ 0 := by
      intro h; have h1 : ζ = -1 := eq_neg_of_add_eq_zero_left h; rw [h1] at hζ; norm_num at hζ
    have hmob : -((1 - ζ) / 2) / ((ζ + 1) / 2) = (ζ - 1) / (ζ + 1) := by
      field_simp [hzp1_ne]; ring
    rwa [h1mw, hmob] at hpf
  refine hanL.eqOn_of_preconnected_of_eventuallyEq hanR hU_conn ?_ hev
  exact ⟨by simp, Metric.mem_ball_self (by norm_num)⟩

/-- Pfaff equivalence for `Complex.assocLegendreFirst`: on `0 < z.re` and `‖(1 - z) / 2‖ < 1`,
$P_\nu^\mu(z) = ((z+1)/(z-1))^{\mu/2} \mathbf{F}(-\nu, \nu+1; 1-\mu; (1-z)/2)$. -/
theorem assocLegendreFirst_eq_regularizedGaussHGFun_one_sub_div_two (ν μ : ℂ) {z : ℂ}
    (hz : 0 < z.re) (hz_ball : ‖(1 - z) / 2‖ < 1) :
    assocLegendreFirst ν μ z = ((z + 1) / (z - 1)) ^ (μ / 2) *
      regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) ((1 - z) / 2) := by
  have hz_mem : z ∈ {ζ : ℂ | 0 < ζ.re} ∩ Metric.ball 1 2 := by
    refine ⟨hz, ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    rw [norm_div, Complex.norm_ofNat] at hz_ball; linarith
  have hcore := assocLegendreFirst_pfaff_core ν μ hz_mem
  dsimp only at hcore
  rw [assocLegendreFirst_def, mul_assoc, hcore]

/-- Degree reflection symmetry: $P_{-\nu - 1}^\mu(z) = P_\nu^\mu(z)$ for all `ν, μ : ℂ` and
`0 < z.re`. -/
theorem assocLegendreFirst_neg_sub_one (ν μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    assocLegendreFirst (-ν - 1) μ z = assocLegendreFirst ν μ z := by
  have hcore : Set.EqOn
      (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ (-ν - 1) *
        regularizedGaussHGFun (-(-ν - 1)) (-(-ν - 1) - μ) (1 - μ) ((ζ - 1) / (ζ + 1)))
      (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ ν *
        regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((ζ - 1) / (ζ + 1)))
      {ζ : ℂ | 0 < ζ.re} := by
    have hconn : IsPreconnected {ζ : ℂ | 0 < ζ.re} := (convex_halfSpace_re_gt 0).isPreconnected
    have han (α : ℂ) : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ α *
        regularizedGaussHGFun (-α) (-α - μ) (1 - μ) ((ζ - 1) / (ζ + 1)))
        {ζ : ℂ | 0 < ζ.re} := by
      intro ζ hζ
      have hζ0 : 0 < ζ.re := by simpa only [Set.mem_ofPred_eq] using hζ
      have hzp1_ne : ζ + 1 ≠ 0 := fun h ↦ by
        have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
      have h1 : AnalyticAt ℂ (fun w : ℂ ↦ ((w + 1) / 2) ^ α) ζ :=
        ((analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero).cpow
          (analyticAt_const (v := α)) (Or.inl (add_one_div_two_re_pos hζ0))
      have hF := analyticOnNhd_regularizedHGFun_of_card_eq_add_one
        (a := {-α, -α - μ}) (b := {1 - μ}) rfl ((ζ - 1) / (ζ + 1)) (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right]
          exact ENNReal.ofReal_lt_one.mpr (norm_sub_one_div_add_one_lt_one hζ0))
      have hg : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) / (w + 1)) ζ :=
        (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hzp1_ne
      exact h1.mul (hF.comp_of_eq hg rfl)
    have hev :
        (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ (-ν - 1) *
          regularizedGaussHGFun (-(-ν - 1)) (-(-ν - 1) - μ) (1 - μ) ((ζ - 1) / (ζ + 1)))
        =ᶠ[𝓝 (1 : ℂ)]
        (fun ζ : ℂ ↦ ((ζ + 1) / 2) ^ ν *
          regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((ζ - 1) / (ζ + 1))) := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) one_pos] with ζ hζ
      have hmem : ζ ∈ {ζ : ℂ | 0 < ζ.re} ∩ Metric.ball 1 2 := by
        refine ⟨?_, ?_⟩
        · have hnorm : ‖ζ - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          have hre : |(ζ - 1).re| ≤ ‖ζ - 1‖ := Complex.abs_re_le_norm (ζ - 1)
          have hre' : -1 < (ζ - 1).re := by linarith [(abs_lt.mp (hre.trans_lt hnorm)).1]
          rw [Set.mem_ofPred_eq]
          rw [sub_re, one_re] at hre'
          linarith
        · exact Metric.ball_subset_ball (by norm_num) hζ
      have hc1 := assocLegendreFirst_pfaff_core (-ν - 1) μ hmem
      have hc2 := assocLegendreFirst_pfaff_core ν μ hmem
      dsimp only at hc1 hc2
      rw [hc1, hc2, show -(-ν - 1) = ν + 1 by ring, show (-ν - 1) + 1 = -ν by ring,
        regularizedGaussHGFun_symm]
    exact (han (-ν - 1)).eqOn_of_preconnected_of_eventuallyEq (han ν) hconn (by simp) hev
  have hcz := hcore hz
  dsimp only at hcz
  rw [assocLegendreFirst_def, assocLegendreFirst_def, mul_assoc, mul_assoc, hcz]

end Complex

namespace Real

/-- Classical hypergeometric formula for `Real.assocLegendreFirst` on `1 < x < 3` when
`∀ k : ℕ, 1 - μ ≠ -k`:
$P_\nu^\mu(x) = \Gamma(1 - \mu)^{-1} ((x+1)/(x-1))^{\mu/2} {}_2F_1(-\nu, \nu+1; 1-\mu; (1-x)/2)$. -/
theorem assocLegendreFirst_eq_ordinaryHypergeometric (ν : ℝ) {μ : ℝ} (hμ : ∀ k : ℕ, 1 - μ ≠ -k)
    {x : ℝ} (hx1 : 1 < x) (hx3 : x < 3) :
    assocLegendreFirst ν μ x = (Real.Gamma (1 - μ))⁻¹ * ((x + 1) / (x - 1)) ^ (μ / 2) *
      (ordinaryHypergeometric (-(ν : ℂ)) ((ν : ℂ) + 1) (1 - (μ : ℂ))
        (((1 - x) / 2 : ℝ) : ℂ)).re := by
  have hx0 : (0 : ℂ).re < (x : ℂ).re := by simpa using (by linarith : (0 : ℝ) < x)
  have hball : ‖(1 - (x : ℂ)) / 2‖ < 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hpf := Complex.assocLegendreFirst_eq_regularizedGaussHGFun_one_sub_div_two (ν : ℂ) (μ : ℂ)
    hx0 hball
  have hμC : ∀ k : ℕ, 1 - (μ : ℂ) ≠ -k := fun k hk ↦ hμ k (by exact_mod_cast hk)
  rw [← Complex.ordinaryHypergeometric_div_Gamma_eq hμC] at hpf
  have h1 : 0 ≤ (x + 1) / (x - 1) := by positivity [sub_pos.mpr hx1]
  have hcp : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) =
      ((((x + 1) / (x - 1)) ^ (μ / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow h1]
  have hG : Complex.Gamma (1 - (μ : ℂ)) = ((Real.Gamma (1 - μ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal]
  rw [assocLegendreFirst_def, hpf, hcp, hG,
    show (1 - (x : ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (((((x + 1) / (x - 1)) ^ (μ / 2) : ℝ) : ℂ) *
        (ordinaryHypergeometric (-(ν : ℂ)) ((ν : ℂ) + 1) (1 - (μ : ℂ))
          (((1 - x) / 2 : ℝ) : ℂ) / ((Real.Gamma (1 - μ) : ℝ) : ℂ))) =
      ((((Real.Gamma (1 - μ))⁻¹ * ((x + 1) / (x - 1)) ^ (μ / 2) : ℝ) : ℂ) *
        ordinaryHypergeometric (-(ν : ℂ)) ((ν : ℂ) + 1) (1 - (μ : ℂ))
          (((1 - x) / 2 : ℝ) : ℂ)) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- Degree reflection symmetry: $P_{-\nu - 1}^\mu(x) = P_\nu^\mu(x)$ for all `ν, μ : ℝ` and
`1 < x`. -/
theorem assocLegendreFirst_neg_sub_one (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst (-ν - 1) μ x = assocLegendreFirst ν μ x := by
  have hx0 : (0 : ℂ).re < (x : ℂ).re := by simpa using (by linarith : (0 : ℝ) < x)
  rw [assocLegendreFirst_def, assocLegendreFirst_def]
  push_cast
  rw [Complex.assocLegendreFirst_neg_sub_one (ν : ℂ) (μ : ℂ) hx0]

end Real
