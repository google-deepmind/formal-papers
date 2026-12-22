module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Real Two-Variable Cosine Theta Function $\vartheta(X; Y)$

This module develops the real two-variable cosine Jacobi theta function
$\vartheta(X; Y) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 X} \cos(2\pi n Y)$ for $X > 0$ and
$Y \in \mathbb{R}$, establishing its bridge to Mathlib's `jacobiTheta₂`, Poisson summation formula,
infinite product expansion, strict positivity, and termwise partial derivatives in $X$ and $Y$.

## Main declarations

- `Real.jacobiTheta₂Cos`, `Real.jacobiTheta₂Cos_def`: real two-variable cosine theta function.
- `Real.jacobiTheta₂Cos_zero_right`, `Real.jacobiTheta₂Cos_neg_right`,
  `Real.jacobiTheta₂Cos_add_intCast`, `Real.jacobiTheta₂Cos_periodic`,
  `Real.ofReal_jacobiTheta₂Cos`, `Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum`,
  `Real.abs_jacobiTheta₂Cos_le_jacobiTheta₃`: symmetries, complex bridge, and upper bound by
  `Real.jacobiTheta₃`.
- `Real.jacobiTheta₂Cos_eq_poisson`, `Real.jacobiTheta₂Cos_eq_tprod`, `Real.jacobiTheta₂Cos_pos`:
  Poisson summation, infinite product expansion, and strict positivity for $X > 0$.
- `Real.hasDerivAt_jacobiTheta₂Cos_right`, `Real.deriv_jacobiTheta₂Cos_right`,
  `Real.hasDerivAt_jacobiTheta₂Cos_right_poisson`, `Real.deriv_jacobiTheta₂Cos_right_eq_poisson`,
  `Real.hasDerivAt_jacobiTheta₂Cos_left`, `Real.deriv_jacobiTheta₂Cos_left`,
  `Real.abs_deriv_jacobiTheta₂Cos_left_le`: termwise partial derivatives in $Y$ and $X$.

## References

* Senping Luo, Juncheng Wei, *On minima of difference of theta functions and application to
  hexagonal crystallization*, arXiv:2203.00264 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Part 2: Real Two-Variable Cosine Theta Function and Derivative Bounds -/

namespace Real

/-- The real two-variable cosine theta function
$\vartheta(X; Y) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 X} \cos(2\pi n Y)$. -/
def jacobiTheta₂Cos (X Y : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y)

/-- Definitional unfolding of `Real.jacobiTheta₂Cos`. -/
lemma jacobiTheta₂Cos_def (X Y : ℝ) :
    jacobiTheta₂Cos X Y =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) := rfl

/-- At $Y = 0$, `Real.jacobiTheta₂Cos` reduces to `Real.jacobiTheta₃`. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_zero_right (X : ℝ) : jacobiTheta₂Cos X 0 = jacobiTheta₃ X := by
  simp [jacobiTheta₂Cos_def, jacobiTheta₃_def]

/-- `Real.jacobiTheta₂Cos` is even in its second argument $Y$. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_neg_right (X Y : ℝ) : jacobiTheta₂Cos X (-Y) = jacobiTheta₂Cos X Y :=
  tsum_congr fun _ ↦ by rw [mul_neg, Real.cos_neg]

/-- `Real.jacobiTheta₂Cos` is invariant under integer shifts of $Y$. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_add_intCast (X Y : ℝ) (k : ℤ) :
    jacobiTheta₂Cos X (Y + k) = jacobiTheta₂Cos X Y :=
  tsum_congr fun n ↦ by
    rw [show 2 * Real.pi * (n : ℝ) * (Y + (k : ℝ)) =
      2 * Real.pi * (n : ℝ) * Y + ((n * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]

/-- `Real.jacobiTheta₂Cos X` is $1$-periodic in $Y$. -/
theorem jacobiTheta₂Cos_periodic (X : ℝ) : Function.Periodic (jacobiTheta₂Cos X) 1 := fun Y ↦ by
  simpa using jacobiTheta₂Cos_add_intCast X Y 1

/-- For $X > 0$, the series defining `Real.jacobiTheta₂Cos X Y` is absolutely summable. -/
theorem summable_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) :=
  (summable_exp_neg_pi_mul_sq_int hX).of_norm_bounded fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Bridge from `Real.jacobiTheta₂Cos` to Mathlib's complex `jacobiTheta₂`: for $X > 0$ and
$Y \in \mathbb{R}$, $(\vartheta(X; Y) : \mathbb{C}) = \theta(Y, i X)$. -/
theorem ofReal_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    (jacobiTheta₂Cos X Y : ℂ) = jacobiTheta₂ (Y : ℂ) (Complex.I * (X : ℂ)) := by
  have hsum := (summable_jacobiTheta₂_term_iff (Y : ℂ)
    (Complex.I * (X : ℂ))).mpr (by simpa using hX)
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (Y : ℂ) (Complex.I * (X : ℂ)) =
      ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * Y : ℝ) : ℂ) * Complex.I) := fun n ↦ by
    rw [jacobiTheta₂_term, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Y : ℂ) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (X : ℂ)) =
        ((-Real.pi * (n : ℝ) ^ 2 * X : ℝ) : ℂ) +
          ((2 * Real.pi * (n : ℝ) * Y : ℝ) : ℂ) * Complex.I by
      push_cast; linear_combination (Real.pi : ℂ) * (n : ℂ) ^ 2 * (X : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.ofReal_exp]
  have hre : (jacobiTheta₂ (Y : ℂ) (Complex.I * (X : ℂ))).re = jacobiTheta₂Cos X Y := by
    rw [jacobiTheta₂, Complex.re_tsum hsum, jacobiTheta₂Cos_def]
    exact tsum_congr fun n ↦ by rw [hterm n, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him_zero : (jacobiTheta₂ (Y : ℂ) (Complex.I * (X : ℂ))).im = 0 := by
    rw [jacobiTheta₂, Complex.im_tsum hsum]
    set S : ℝ := ∑' n : ℤ, (jacobiTheta₂_term n (Y : ℂ) (Complex.I * (X : ℂ))).im
    have hneg : S = -S := by
      simp only [S]; conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
      simp only [Equiv.neg_apply, hterm, Int.cast_neg, neg_sq, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      rw [show 2 * Real.pi * -(n : ℝ) * Y = -(2 * Real.pi * (n : ℝ) * Y) by ring, Real.sin_neg]
      ring
    linarith
  exact Complex.ext (by simp [hre]) (by simp [him_zero])

/-- One-sided cosine series representation of `Real.jacobiTheta₂Cos` ($X > 0$). -/
theorem jacobiTheta₂Cos_eq_one_add_two_mul_tsum {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y = 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
  let f : ℤ → ℝ := fun n ↦
    Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y)
  have hf : f.Even := fun n ↦ by
    simp only [f, Int.cast_neg, neg_sq]
    rw [show 2 * Real.pi * -(n : ℝ) * Y = -(2 * Real.pi * (n : ℝ) * Y) by ring, Real.cos_neg]
  rw [jacobiTheta₂Cos_def,
    tsum_int_eq_zero_add_two_mul_tsum_pnat hf (summable_jacobiTheta₂Cos hX Y),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f n)]; simp [f]

/-- Triangle-inequality bound $|\vartheta(X; Y)| \le \vartheta_3(X)$ for $X > 0$. -/
theorem abs_jacobiTheta₂Cos_le_jacobiTheta₃ {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |jacobiTheta₂Cos X Y| ≤ jacobiTheta₃ X := by
  rw [jacobiTheta₂Cos_def, jacobiTheta₃_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_jacobiTheta₂Cos hX Y).norm).trans
    ((summable_jacobiTheta₂Cos hX Y).norm.tsum_le_tsum (fun _ ↦ ?_)
      (summable_exp_neg_pi_mul_sq_int hX))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma jacobiTheta₂Cos_eq_mul_gaussianLatticeSum {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      X ^ (-(1 / 2 : ℝ)) * gaussianLatticeSum Y (Real.sqrt (X / (2 * Real.pi))) := by
  set s : ℝ := Real.sqrt (X / (2 * Real.pi))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hX (by positivity))
  have hs_sq : s ^ 2 = X / (2 * Real.pi) := Real.sq_sqrt (div_nonneg hX.le (by positivity))
  have hfour := gaussianLatticeSum_eq_fourier Y s
  rw [show Real.sqrt (2 * Real.pi) * |s| = X ^ (1 / 2 : ℝ) by
    rw [abs_of_pos hs_pos, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), Real.sqrt_eq_rpow],
    show (∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * (n : ℝ) * Y)) = jacobiTheta₂Cos X Y by
      rw [jacobiTheta₂Cos_def]
      exact tsum_congr fun _ ↦ by congr 2; rw [hs_sq]; field_simp [Real.pi_ne_zero]] at hfour
  rw [hfour, ← mul_assoc, ← Real.rpow_add hX]; norm_num

/-- **Poisson summation for `Real.jacobiTheta₂Cos`**: for $X > 0$ and $Y \in \mathbb{R}$,
$\vartheta(X; Y) = X^{-1/2} \sum_{n \in \mathbb{Z}} e^{-\pi (n - Y)^2 / X}$. -/
theorem jacobiTheta₂Cos_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      X ^ (-(1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  rw [jacobiTheta₂Cos_eq_mul_gaussianLatticeSum hX Y, gaussianLatticeSum_def,
    Real.sq_sqrt (div_nonneg hX.le (by positivity))]
  congr 1; exact tsum_congr fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero, hX.ne']

/-- Strict positivity $\vartheta(X; Y) > 0$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem jacobiTheta₂Cos_pos {X : ℝ} (hX : 0 < X) (Y : ℝ) : 0 < jacobiTheta₂Cos X Y := by
  rw [jacobiTheta₂Cos_eq_mul_gaussianLatticeSum hX Y]
  exact mul_pos (Real.rpow_pos_of_pos hX _)
    (gaussianLatticeSum_pos Y (Real.sqrt_ne_zero'.mpr (div_pos hX (by positivity))))

/-- Geometric norm bound on the $n$-th complex cosine-theta product perturbation term. -/
theorem norm_jacobiTheta₂Cos_prodTerm_le {X M : ℝ} (hX : 0 < X) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ M) :
    ‖((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) +
        2 * ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) * z‖ ≤
      (1 + 2 * M) * Real.exp (-Real.pi * X) * Real.exp (-2 * Real.pi * X) ^ n := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos_arg : 0 < (2 * (n : ℝ) + 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
  set r : ℝ := Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr2 : Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) = r ^ 2 := by
    simp only [r, sq, ← Real.exp_add]; congr 1; ring
  have hrq : r = Real.exp (-Real.pi * X) * Real.exp (-2 * Real.pi * X) ^ n := by
    simp only [r, ← exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [hr2]
  calc
    ‖((r ^ 2 : ℝ) : ℂ) + 2 * (r : ℂ) * z‖ ≤ r ^ 2 + 2 * r * ‖z‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_pos_of_pos hr_pos).le,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    _ ≤ r + 2 * r * M := by nlinarith
    _ = (1 + 2 * M) * Real.exp (-Real.pi * X) * Real.exp (-2 * Real.pi * X) ^ n := by
        rw [hrq]; ring

/-- Multipliability of the Euler factor $\prod_{n=0}^\infty (1 - e^{-2\pi(n+1)X})$ for $X > 0$. -/
theorem multipliable_jacobiTheta₂Cos_factor_left {X : ℝ} (hX : 0 < X) :
    Multipliable fun n : ℕ ↦ 1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X) := by
  have hq : ‖Real.exp (-2 * Real.pi * X)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine (TauCeti.multipliable_one_sub_pow_mul hq 1).congr fun n ↦ ?_
  rw [mul_one, ← exp_natCast_mul]; congr 2; ring

/-- Multipliability of $\prod_{n=0}^\infty (1 + e^{-2(2n+1)\pi X} + 2 e^{-(2n+1)\pi X} c)$ for
$X > 0$. -/
theorem multipliable_jacobiTheta₂Cos_factor_right {X : ℝ} (hX : 0 < X) (c : ℝ) :
    Multipliable fun n : ℕ ↦
      1 + (Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
        2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c) := by
  have hq_lt : Real.exp (-2 * Real.pi * X) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine multipliable_one_add_of_summable ?_
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left
    ((1 + 2 * |c|) * Real.exp (-Real.pi * X))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have h := norm_jacobiTheta₂Cos_prodTerm_le hX n (z := (c : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hcast : (((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
      2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c : ℝ) : ℂ)) =
      ((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) +
        2 * ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) * (c : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rwa [← hcast, Complex.norm_real] at h

/-- Multipliability of the combined cosine-theta product factor for $X > 0$. -/
theorem multipliable_jacobiTheta₂Cos_factor {X : ℝ} (hX : 0 < X) (c : ℝ) :
    Multipliable fun n : ℕ ↦
      (1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X)) *
        (1 + Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
          2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c) :=
  ((multipliable_jacobiTheta₂Cos_factor_left hX).mul
    (multipliable_jacobiTheta₂Cos_factor_right hX c)).congr fun _ ↦ by ring

/-- **Infinite product expansion of `Real.jacobiTheta₂Cos`**: for $X > 0$ and $Y \in \mathbb{R}$,
$\vartheta(X; Y) = \prod_{n = 0}^{\infty} (1 - e^{-2\pi (n + 1) X})
(1 + e^{-2(2n + 1)\pi X} + 2 e^{-(2n + 1)\pi X} \cos(2\pi Y))$. -/
theorem jacobiTheta₂Cos_eq_tprod {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X)) *
        (1 + Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
          2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * Real.cos (2 * Real.pi * Y)) := by
  apply Complex.ofReal_injective
  have him : 0 < (Complex.I * (X : ℂ)).im := by simpa using hX
  rw [ofReal_jacobiTheta₂Cos hX Y, Complex.jacobiTheta₂_eq_tprod him (Y : ℂ)]
  have hm := multipliable_jacobiTheta₂Cos_factor hX (Real.cos (2 * Real.pi * Y))
  have hmap := (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  simp only [Complex.ofRealHom_eq_coe, Function.comp_apply] at hmap
  rw [← hmap]
  refine tprod_congr fun n ↦ ?_
  have hq : cexp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (X : ℂ))) ^ (n + 1) =
      ((Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X) : ℝ) : ℂ) := by
    rw [← Complex.exp_natCast_mul, Complex.ofReal_exp]; congr 1
    push_cast; linear_combination 2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (X : ℂ) * Complex.I_sq
  have hs : cexp ((Real.pi : ℂ) * Complex.I * (Complex.I * (X : ℂ))) ^ (2 * n + 1) =
      ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) := by
    rw [← Complex.exp_natCast_mul, Complex.ofReal_exp]; congr 1
    push_cast; linear_combination (2 * (n : ℂ) + 1) * (Real.pi : ℂ) * (X : ℂ) * Complex.I_sq
  set r : ℝ := Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X)
  have hr2 : Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) = r ^ 2 := by
    simp only [r, sq, ← Real.exp_add]; congr 1; ring
  have hw_inv : cexp (2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ)) *
      (cexp (2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hw_sum : cexp (2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ)) +
      (cexp (2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ)))⁻¹ =
      2 * ((Real.cos (2 * Real.pi * Y) : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos,
      show 2 * (Real.pi : ℂ) * Complex.I * (Y : ℂ) = ((2 * Real.pi * Y : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -(((2 * Real.pi * Y : ℝ) : ℂ) * Complex.I) = -((2 * Real.pi * Y : ℝ) : ℂ) * Complex.I by
        ring]
    ring
  rw [hq, hs, hr2]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  linear_combination (1 - ((Real.exp (-2 * Real.pi * (((n + 1 : ℕ) : ℝ)) * X) : ℝ) : ℂ)) *
    ((r : ℂ) ^ 2 * hw_inv + (r : ℂ) * hw_sum)

/-! ### Termwise Partial Derivatives of `Real.jacobiTheta₂Cos` -/

/-- Termwise $Y$-derivative of `Real.jacobiTheta₂Cos` in Fourier sine series form ($X > 0$). -/
theorem hasDerivAt_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (jacobiTheta₂Cos X) (-4 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) Y := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
    Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ -(2 * Real.pi) * (((n + 1 : ℕ) : ℝ) *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  let u : ℕ → ℝ := fun n ↦
    2 * Real.pi * (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X))
  have hu : Summable u := (summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hX).congr
    (fun _ ↦ by simp only [pow_one]) |>.mul_left (2 * Real.pi)
  have hg : ∀ n y, y ∈ (univ : Set ℝ) → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) y := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id y).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    exact (hlin.cos.const_mul _).congr_deriv (by simp only [g']; ring)
  have hg' : ∀ n y, y ∈ (univ : Set ℝ) → ‖g' n y‖ ≤ u n := fun n y _ ↦ by
    have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    simp only [g', u, Real.norm_eq_abs]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _))
      (by positivity)
  have hsum_g : Summable fun n : ℕ ↦ g n Y :=
    (summable_exp_neg_pi_mul_sq_nat hX).of_norm_bounded fun _ ↦ by
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hg hg'
    (mem_univ Y) hsum_g (mem_univ Y)
  exact (((htsum.const_mul 2).const_add 1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX y)).congr_deriv
    (by simp only [g', tsum_mul_left]; ring)

/-- Explicit Fourier sine series formula for `deriv (jacobiTheta₂Cos X) Y` ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) Y = -4 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  (hasDerivAt_jacobiTheta₂Cos_right hX Y).deriv

/-- Termwise $Y$-derivative of `Real.jacobiTheta₂Cos` in Poisson Gaussian form ($X > 0$). -/
theorem hasDerivAt_jacobiTheta₂Cos_right_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (jacobiTheta₂Cos X) (-2 * Real.pi * X ^ (-(3 / 2 : ℝ)) *
      ∑' n : ℤ, (Y - (n : ℝ)) * Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X)) Y := by
  set s : ℝ := Real.sqrt (X / (2 * Real.pi))
  have hs_sq : s ^ 2 = X / (2 * Real.pi) := Real.sq_sqrt (div_nonneg hX.le (by positivity))
  rw [funext (jacobiTheta₂Cos_eq_mul_gaussianLatticeSum hX)]
  refine ((hasDerivAt_gaussianLatticeSum Y s).const_mul (X ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
  have hrpow : X ^ (-(1 / 2 : ℝ)) * (2 * Real.pi / X) = 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) := by
    rw [show 2 * Real.pi / X = 2 * Real.pi * X ^ (-1 : ℝ) by
      rw [div_eq_mul_inv, Real.rpow_neg_one], mul_left_comm, ← Real.rpow_add hX]; norm_num
  rw [show (∑' n : ℤ, ((n : ℝ) - Y) / s ^ 2 * Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2))) =
      -(2 * Real.pi / X) * ∑' n : ℤ, (Y - (n : ℝ)) * Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X) by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [show -((n : ℝ) - Y) ^ 2 / (2 * s ^ 2) = -Real.pi * (Y - (n : ℝ)) ^ 2 / X by
      rw [hs_sq]; field_simp [Real.pi_ne_zero, hX.ne']; ring, hs_sq]
    field_simp [Real.pi_ne_zero, hX.ne']; ring]
  linear_combination -hrpow * ∑' n : ℤ, (Y - (n : ℝ)) * Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X)

/-- Explicit Poisson Gaussian series formula for `deriv (jacobiTheta₂Cos X) Y` ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) Y = -2 * Real.pi * X ^ (-(3 / 2 : ℝ)) *
      ∑' n : ℤ, (Y - (n : ℝ)) * Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X) :=
  (hasDerivAt_jacobiTheta₂Cos_right_poisson hX Y).deriv

/-- Termwise $X$-derivative of `Real.jacobiTheta₂Cos` ($X > 0$). -/
theorem hasDerivAt_jacobiTheta₂Cos_left {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ jacobiTheta₂Cos x Y) (-2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) X := by
  let g : ℕ → ℝ → ℝ := fun n x ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) *
    Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)
  let g' : ℕ → ℝ → ℝ := fun n x ↦ -Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y))
  let u : ℕ → ℝ := fun n ↦
    Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (X / 2)))
  have hu := (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 (half_pos hX)).mul_left Real.pi
  have hg : ∀ n x, x ∈ Ioi (X / 2) → HasDerivAt (g n) (g' n x) x := fun n x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t)
        (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) x := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id x).const_mul (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)
    exact (hlin.exp.mul_const _).congr_deriv (by simp only [g']; ring)
  have hg' : ∀ n x, x ∈ Ioi (X / 2) → ‖g' n x‖ ≤ u n := fun n x hx ↦ by
    have hpow : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hprod : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) :=
      mul_pos hpow (Real.exp_pos _)
    simp only [g', u, Real.norm_eq_abs]
    rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos hprod]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hprod.le
      (Real.abs_cos_le_one _)).trans ?_) Real.pi_pos.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpow.le
    have hcoeff : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := mul_pos Real.pi_pos hpow
    nlinarith [le_of_lt hx]
  have hsum_g : Summable fun n : ℕ ↦ g n X :=
    (summable_exp_neg_pi_mul_sq_nat hX).of_norm_bounded fun _ ↦ by
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hxmem : X ∈ Ioi (X / 2) := by simp only [mem_Ioi]; linarith
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
    hxmem hsum_g hxmem
  have heq : (fun x : ℝ ↦ jacobiTheta₂Cos x Y) =ᶠ[𝓝 X] fun x : ℝ ↦ 1 + 2 * ∑' n : ℕ, g n x := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with x hx
    exact jacobiTheta₂Cos_eq_one_add_two_mul_tsum hx Y
  exact (((htsum.const_mul 2).const_add 1).congr_of_eventuallyEq heq).congr_deriv
    (by simp only [g', tsum_mul_left]; ring)

/-- Explicit series formula for `deriv (fun x ↦ jacobiTheta₂Cos x Y) X` ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_left {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun x : ℝ ↦ jacobiTheta₂Cos x Y) X = -2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  (hasDerivAt_jacobiTheta₂Cos_left hX Y).deriv

/-- Uniform-in-$Y$ upper bound on $|\frac{\partial}{\partial X}\vartheta(X; Y)|$ ($X > 0$). -/
theorem abs_deriv_jacobiTheta₂Cos_left_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (fun x : ℝ ↦ jacobiTheta₂Cos x Y) X| ≤ 2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [deriv_jacobiTheta₂Cos_left hX Y, show -2 * Real.pi = -(2 * Real.pi) by ring,
    abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm_le : ∀ n : ℕ,
      ‖((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := fun n ↦ by
    have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
      by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)
  have hdom := (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX).of_norm_bounded hterm_le
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hdom.norm).trans
    (hdom.norm.tsum_le_tsum hterm_le (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX))

/-- Concrete positivity witness $\vartheta(1; 1 / 4) > 0$. -/
theorem jacobiTheta₂Cos_one_quarter_pos : 0 < jacobiTheta₂Cos 1 (1 / 4) :=
  jacobiTheta₂Cos_pos zero_lt_one (1 / 4)

end Real

end
