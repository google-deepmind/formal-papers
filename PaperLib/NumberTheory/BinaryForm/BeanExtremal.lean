module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
public import PaperLib.NumberTheory.BinaryForm.FundamentalRegion

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Bean's Extremal Binary Forms and Bean's Isoperimetric Conjecture

This module develops Bean's extremal binary form
$F_n^*(X_0, X_1) = \prod_{k=1}^n (\sin(k\pi/n) X_0 - \cos(k\pi/n) X_1)$, Mosunov's scaled binary
form $S_n(X_0, X_1) = 2^{n - 1 - \nu_2(n)} F_n^*(X_0, X_1)$, exact polar, discriminant, and area
formulas, and the canonical open conjecture (`Polynomial.BeanConjectureAt` and
`Polynomial.BeanConjecture`) asserting that $F_n^*$ maximizes Bean's
$(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-invariant $Q_n(F)$ among degree-$n$
($n \ge 3$) complex binary forms with nonzero discriminant, uniquely up to nonzero complex scaling
and $\mathrm{GL}_2(\mathbb{R})$ coordinate substitution.

## Main declarations

- `Polynomial.beanExtremalForm`, `Polynomial.scaledBeanForm`, `Polynomial.padicValNat_two_le_pred`,
  `Polynomial.scaledBeanForm_eq_zpow_smul`, `Polynomial.eval_beanExtremalForm_polar`,
  `Polynomial.abs_eval_beanExtremalForm_polar`, `Polynomial.abs_eval_beanExtremalForm_cot`.
- `Polynomial.binaryFormClassicDiscr_beanExtremalForm`,
  `Polynomial.norm_binaryFormClassicDiscr_beanExtremalForm`,
  `Polynomial.fundamentalRegionArea_beanExtremalForm`, `Polynomial.beanInvariant_beanExtremalForm`,
  `Polynomial.tendsto_beanInvariant_beanExtremalForm`,
  `Polynomial.fundamentalRegionArea_scaledBeanForm`,
  `Polynomial.tendsto_fundamentalRegionArea_scaledBeanForm`,
  `Polynomial.beanInvariant_scaledBeanForm`.
- `Polynomial.IsComplexScaleGL2REquiv`, `Polynomial.BeanConjectureAt`, `Polynomial.BeanConjecture`,
  `Polynomial.sSup_beanInvariant_of_beanConjectureAt`,
  `Polynomial.tendsto_sSup_beanInvariant_of_beanConjecture`,
  `Polynomial.volume_fundamentalRegion_beanExtremalForm_two`,
  `Polynomial.volume_fundamentalRegion_sum_sq_pos_lt_top`,
  `Polynomial.beanInvariant_chebyshev_T_three_eq_scaledBeanForm`,
  `Polynomial.beanInvariant_chebyshev_U_three_eq_scaledBeanForm`,
  `Polynomial.not_isComplexScaleGL2REquiv_beanExtremalForm_fermat_cubic`.

## References

* Anton Mosunov, *On the Area of the Fundamental Region of a Binary Form Associated with
  Algebraic Trigonometric Quantities*, arXiv:2012.13274 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Polynomial ENNReal

namespace Polynomial

/-! ### Section 1: Bean's Extremal Binary Form, Scaled Form, and Polar Evaluation -/

section BeanForms

/-- Bean's extremal degree-`n` binary form
$F_n^*(X_0, X_1) = \prod_{k=1}^n (\sin(k\pi/n) X_0 - \cos(k\pi/n) X_1)$ over $\mathbb{R}$. -/
@[expose] noncomputable def beanExtremalForm (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∏ k ∈ Finset.range n,
    (MvPolynomial.C (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n)) * MvPolynomial.X 0 -
      MvPolynomial.C (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / n)) * MvPolynomial.X 1)

lemma beanExtremalForm_def (n : ℕ) :
    beanExtremalForm n = ∏ k ∈ Finset.range n,
      (MvPolynomial.C (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n)) * MvPolynomial.X 0 -
        MvPolynomial.C (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / n)) * MvPolynomial.X 1) := rfl

private lemma two_pow_padicValNat_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n :=
  ⟨n.divMaxPow 2, (Nat.divMaxPow_mul_pow_padicValNat 2 n).symm.trans (Nat.mul_comm _ _)⟩

/-- For $n \ge 1$, the $2$-adic valuation satisfies $\nu_2(n) \le n - 1$. -/
theorem padicValNat_two_le_pred {n : ℕ} (hn : 1 ≤ n) : padicValNat 2 n ≤ n - 1 := by
  have hdvd : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd (by omega) (two_pow_padicValNat_dvd n)
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := (padicValNat 2 n).lt_two_pow_self
  omega

/-- Mosunov's scaled degree-`n` binary form
$S_n(X_0, X_1) = 2^{n - 1 - \nu_2(n)} F_n^*(X_0, X_1)$ over $\mathbb{R}$. -/
@[expose] noncomputable def scaledBeanForm (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (2 : ℝ) ^ (n - 1 - padicValNat 2 n) • beanExtremalForm n

lemma scaledBeanForm_def (n : ℕ) :
    scaledBeanForm n = (2 : ℝ) ^ (n - 1 - padicValNat 2 n) • beanExtremalForm n := rfl

/-- For `1 ≤ n`, `scaledBeanForm n` agrees with integer-power scaling by
`(2 : ℝ) ^ ((n : ℤ) - 1 - (padicValNat 2 n : ℤ))`. -/
theorem scaledBeanForm_eq_zpow_smul {n : ℕ} (hn : 1 ≤ n) :
    scaledBeanForm n = ((2 : ℝ) ^ ((n : ℤ) - 1 - (padicValNat 2 n : ℤ))) • beanExtremalForm n := by
  have hle := padicValNat_two_le_pred hn; rw [scaledBeanForm_def]; congr 1
  rw [show ((n : ℤ) - 1 - (padicValNat 2 n : ℤ)) = ((n - 1 - padicValNat 2 n : ℕ) : ℤ) by omega,
    zpow_natCast]

/-- `beanExtremalForm n` is homogeneous of degree `n`. -/
theorem isHomogeneous_beanExtremalForm (n : ℕ) : (beanExtremalForm n).IsHomogeneous n := by
  rw [beanExtremalForm_def]
  have hfac : ∀ k ∈ Finset.range n,
      (MvPolynomial.C (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
        MvPolynomial.C (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / n)) *
        MvPolynomial.X 1).IsHomogeneous 1 := fun _ _ ↦ by
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
    exact ((MvPolynomial.isHomogeneous_C (Fin 2) _).mul (MvPolynomial.isHomogeneous_X ℝ 0)).add
      ((MvPolynomial.isHomogeneous_C (Fin 2) _).mul (MvPolynomial.isHomogeneous_X ℝ 1))
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.range n) _ (fun _ ↦ 1) hfac

/-- `scaledBeanForm n` is homogeneous of degree `n`. -/
theorem isHomogeneous_scaledBeanForm (n : ℕ) : (scaledBeanForm n).IsHomogeneous n := by
  rw [scaledBeanForm_def, MvPolynomial.smul_eq_C_mul]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2)
    ((2 : ℝ) ^ (n - 1 - padicValNat 2 n))).mul (isHomogeneous_beanExtremalForm n)

/-- Pointwise evaluation of `beanExtremalForm n` at `(x, y) ∈ ℝ²`. -/
@[simp, grind =] theorem eval_beanExtremalForm (n : ℕ) (x y : ℝ) :
    (beanExtremalForm n).eval ![x, y] = ∏ k ∈ Finset.range n,
      (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n) * x -
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / n) * y) := by simp [beanExtremalForm_def, map_prod]

/-- Pointwise evaluation of `scaledBeanForm n` at `(x, y) ∈ ℝ²`. -/
@[simp, grind =] theorem eval_scaledBeanForm (n : ℕ) (x y : ℝ) :
    (scaledBeanForm n).eval ![x, y] =
      (2 : ℝ) ^ (n - 1 - padicValNat 2 n) * (beanExtremalForm n).eval ![x, y] := by
  rw [scaledBeanForm_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma exp_two_mul_I_sub (u v : ℝ) :
    Complex.exp (2 * (u : ℂ) * Complex.I) - Complex.exp (2 * (v : ℂ) * Complex.I) =
      2 * Complex.I * Complex.exp (((u + v : ℝ) : ℂ) * Complex.I) * (Real.sin (u - v) : ℂ) := by
  have h1 : 2 * (u : ℂ) * Complex.I =
      ((u + v : ℝ) : ℂ) * Complex.I + ((u - v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (v : ℂ) * Complex.I =
      ((u + v : ℝ) : ℂ) * Complex.I + ((-(u - v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
  simp only [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma prod_range_succ_shift {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M)
    (hg : g 0 = g n) : ∏ k ∈ Finset.range n, g (k + 1) = ∏ k ∈ Finset.range n, g k := by
  cases n with
  | zero => rfl
  | succ m => rw [Finset.prod_range_succ, ← hg, ← Finset.prod_range_succ']

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
  induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma two_pow_mul_prod_sin_sub {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.range n, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ) =
      Real.sin ((n : ℝ) * φ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  set w : ℂ := Complex.exp (2 * (φ : ℂ) * Complex.I)
  have hpoly := congrArg (Polynomial.eval w) (X_pow_sub_C_eq_prod hζ (by omega) (one_pow n))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at hpoly
  rw [← prod_range_succ_shift n (fun k ↦ w - ζ ^ k) (by rw [pow_zero, hζ.pow_eq_one])] at hpoly
  have hlhs : w ^ n - 1 = 2 * Complex.I * Complex.exp (((n : ℝ) * φ : ℝ) * Complex.I) *
      (Real.sin ((n : ℝ) * φ) : ℂ) := by
    rw [show w ^ n = Complex.exp (2 * (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I) by
        dsimp [w]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring,
      show (1 : ℂ) = Complex.exp (2 * ((0 : ℝ) : ℂ) * Complex.I) by simp, exp_two_mul_I_sub]; simp
  have hfac : ∀ k : ℕ, w - ζ ^ (k + 1) = (-2 * Complex.I) *
      Complex.exp (((φ + ((k + 1 : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) * Complex.I) *
      (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ) : ℂ) := fun k ↦ by
    set v : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / n
    rw [show ζ ^ (k + 1) = Complex.exp (2 * (v : ℂ) * Complex.I) by
        dsimp [ζ, v]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring]
    dsimp [w]; rw [exp_two_mul_I_sub, show Real.sin (φ - v) = -Real.sin (v - φ) by
      rw [← Real.sin_neg]; congr 1; ring, Complex.ofReal_neg]; ring
  have hsum_ang : ∑ k ∈ Finset.range n, (φ + ((k + 1 : ℕ) : ℝ) * Real.pi / n) =
      (n : ℝ) * φ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
      ← Finset.sum_mul]
    have hs : (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 := by
      have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_range_add_one n)
      push_cast at h ⊢; linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hs]; field_simp [hn0]
  have hexp_sum : (∏ k ∈ Finset.range n,
      Complex.exp (((φ + ((k + 1 : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((n : ℝ) * φ : ℝ) * Complex.I) * Complex.I ^ (n + 1) := by
    rw [← Complex.exp_sum, show (∑ k ∈ Finset.range n,
        ((φ + ((k + 1 : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) * Complex.I) =
      ((((n : ℝ) * φ : ℝ) : ℂ) * Complex.I) +
        ((n + 1 : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
      simpa only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, Finset.sum_mul, add_mul, mul_assoc] using
        congrArg (· * Complex.I) (congrArg Complex.ofReal hsum_ang),
      Complex.exp_add, Complex.exp_natCast_mul,
      show Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp]
  have hphase : (-2 * Complex.I) ^ n * Complex.I ^ (n + 1) = 2 * Complex.I * (2 : ℂ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    calc (-2 * Complex.I) ^ (m + 1) * Complex.I ^ (m + 1 + 1)
        = (2 : ℂ) ^ (m + 1) * ((-Complex.I) ^ (m + 1) * Complex.I ^ (m + 1)) * Complex.I := by
            rw [show (-2 * Complex.I : ℂ) = 2 * (-Complex.I) by ring, mul_pow,
              pow_succ Complex.I (m + 1)]; ring
      _ = 2 * Complex.I * (2 : ℂ) ^ m := by
            rw [← mul_pow, show -Complex.I * Complex.I = 1 by simp, one_pow, pow_succ]; ring
  set P : ℝ := ∏ k ∈ Finset.range n, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ)
  have hrhs : ∏ k ∈ Finset.range n, (w - ζ ^ (k + 1)) = 2 * Complex.I *
      Complex.exp (((n : ℝ) * φ : ℝ) * Complex.I) * (((2 : ℝ) ^ (n - 1) * P : ℝ) : ℂ) := by
    rw [show (((2 : ℝ) ^ (n - 1) * P : ℝ) : ℂ) = (2 : ℂ) ^ (n - 1) * (P : ℂ) by push_cast; rfl]
    simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hexp_sum,
      show (∏ k ∈ Finset.range n, (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ) : ℂ)) = (P : ℂ)
        by dsimp [P]; push_cast; rfl]
    linear_combination Complex.exp (((n : ℝ) * φ : ℝ) * Complex.I) * (P : ℂ) * hphase
  rw [hlhs, hrhs] at hpoly
  exact Complex.ofReal_injective (mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)) hpoly).symm

/-- **Polar evaluation of Bean's extremal binary form**: for `1 ≤ n` and all real `r, φ`,
$F_n^*(r \cos\varphi, r \sin\varphi) = 2^{1 - n} r^n \sin(n\varphi)$. -/
theorem eval_beanExtremalForm_polar {n : ℕ} (hn : 1 ≤ n) (r φ : ℝ) :
    (beanExtremalForm n).eval ![r * Real.cos φ, r * Real.sin φ] =
      (2 : ℝ) ^ (1 - (n : ℝ)) * r ^ n * Real.sin ((n : ℝ) * φ) := by
  rw [eval_beanExtremalForm, Finset.prod_congr rfl fun k _ ↦ show
    Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n) * (r * Real.cos φ) -
      Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / n) * (r * Real.sin φ) =
    r * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ) by rw [Real.sin_sub]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← two_pow_mul_prod_sin_sub hn φ]
  have h2pow : (2 : ℝ) ^ (1 - (n : ℝ)) * (2 : ℝ) ^ (n - 1) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - 1), ← Real.rpow_add two_pos, Nat.cast_sub hn,
      Nat.cast_one, show (1 : ℝ) - n + (n - 1) = 0 by ring, Real.rpow_zero]
  linear_combination -r ^ n *
    (∏ k ∈ Finset.range n, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n - φ)) * h2pow

/-- Modulus of Bean's extremal binary form in polar coordinates (`1 ≤ n`). -/
theorem abs_eval_beanExtremalForm_polar {n : ℕ} (hn : 1 ≤ n) (r φ : ℝ) :
    |(beanExtremalForm n).eval ![r * Real.cos φ, r * Real.sin φ]| =
      (2 : ℝ) ^ (1 - (n : ℝ)) * |r| ^ n * |Real.sin ((n : ℝ) * φ)| := by
  rw [eval_beanExtremalForm_polar hn, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos two_pos _), abs_pow]

/-- Cotangent evaluation of Bean's extremal binary form: for `1 ≤ n` and `θ ∈ (0, π)`,
$|F_n^*(\cot\theta, 1)| = 2^{1 - n} |\sin(n\theta)| / (\sin\theta)^n$. -/
theorem abs_eval_beanExtremalForm_cot {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    |(beanExtremalForm n).eval ![Real.cos θ / Real.sin θ, 1]| =
      (2 : ℝ) ^ (1 - (n : ℝ)) * |Real.sin ((n : ℝ) * θ)| / (Real.sin θ) ^ n := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [show (![Real.cos θ / Real.sin θ, (1 : ℝ)] : Fin 2 → ℝ) =
      ![(Real.sin θ)⁻¹ * Real.cos θ, (Real.sin θ)⁻¹ * Real.sin θ] by
    ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hsin.ne'],
    abs_eval_beanExtremalForm_polar hn, abs_inv, abs_of_pos hsin, inv_pow]; ring

end BeanForms

/-! ### Section 2: Exact Discriminant, Fundamental Region Area, and Bean–Laugesen Formula -/

section DiscriminantAndArea

private lemma prod_sin_pi_div_eq {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Finset.range (n - 1), Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n) =
      (n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
  have hprod := congrArg norm
    (Complex.isPrimitiveRoot_exp (m + 1) (by omega)).prod_one_sub_pow_eq_order
  rw [norm_prod, show ‖((m : ℂ) + 1)‖ = ((m + 1 : ℕ) : ℝ) by
    rw [← Nat.cast_add_one (R := ℂ), Complex.norm_natCast]] at hprod
  have hterm : ∀ k ∈ Finset.range m,
      ‖1 - ζ ^ (k + 1)‖ = 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (m + 1 : ℕ)) := fun k hk ↦ by
    have hkm : k < m := Finset.mem_range.mp hk
    set v : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / (m + 1 : ℕ)
    have hv_pos : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi (by positivity) <| by
      rw [div_lt_iff₀ (by positivity)]
      have hlt : ((k + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]
    rw [show (1 : ℂ) = Complex.exp (2 * ((0 : ℝ) : ℂ) * Complex.I) by simp,
      show ζ ^ (k + 1) = Complex.exp (2 * (v : ℂ) * Complex.I) by
        dsimp [ζ, v]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring,
      exp_two_mul_I_sub, zero_sub, Real.sin_neg, Complex.ofReal_neg, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv_pos]; simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range] at hprod
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma prod_Ioi_sq_eq_prod_erase {n : ℕ} (h : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, h i j = h j i) : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, h i j ^ 2) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, h i j := by
  have hsplit : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, h i j =
      (∏ j ∈ Finset.Iio i, h i j) * (∏ j ∈ Finset.Ioi i, h i j) := fun i ↦ by
    rw [show Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt, or_comm],
      Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, h i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, h i j := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ heq ↦ Sigma.ext (congrArg Sigma.snd heq) (heq_of_eq (congrArg Sigma.fst heq)))
      (fun ⟨j, i⟩ hp ↦ ⟨⟨i, j⟩, by simpa using hp, rfl⟩) fun ⟨i, j⟩ _ ↦ hsym i j
  rw [hswap, ← sq, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow (Finset.Ioi i) 2 (h i)

private lemma mod_eq_ite_of_lt_two_mul {n a : ℕ} (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma prod_erase_abs_sin_sub {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, |Real.sin (((j.val : ℝ) - (i.val : ℝ)) * Real.pi / n)| =
      ∏ k ∈ Finset.range (n - 1), Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n) := by
  symm; refine Finset.prod_bij
    (fun k _ ↦ (⟨(i.val + k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k hk; have hkn := Finset.mem_range.mp hk
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hv := congrArg Fin.val heq
    simp only [mod_eq_ite_of_lt_two_mul (by omega : i.val + k + 1 < 2 * n)] at hv
    split_ifs at hv <;> omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
    have hv := congrArg Fin.val heq
    simp only [mod_eq_ite_of_lt_two_mul (by omega : i.val + k₁ + 1 < 2 * n),
      mod_eq_ite_of_lt_two_mul (by omega : i.val + k₂ + 1 < 2 * n)] at hv
    split_ifs at hv <;> omega
  · intro j hj
    have hne : j.val ≠ i.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨j.val + n - i.val - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      change (i.val + (j.val + n - i.val - 1) + 1) % n = j.val
      rw [mod_eq_ite_of_lt_two_mul (by omega)]; split_ifs <;> omega
    · refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      change (i.val + (j.val - i.val - 1) + 1) % n = j.val
      rw [mod_eq_ite_of_lt_two_mul (by omega)]; split_ifs <;> omega
  · intro k hk; have hkn : k < n - 1 := Finset.mem_range.mp hk
    have hsin_pos : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) <| by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos, show ((k + 1 : ℕ) : ℝ) < (n : ℝ) by exact_mod_cast (by omega)]
    rcases lt_or_ge (i.val + k + 1) n with hlt | hge
    · simp only [Nat.mod_eq_of_lt hlt]
      rw [show (((i.val + k + 1 : ℕ) : ℝ) - (i.val : ℝ)) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        abs_of_pos hsin_pos]
    · simp only [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : i.val + k + 1 - n < n)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((((i.val + k + 1 - n : ℕ) : ℝ) - (i.val : ℝ)) * Real.pi / n) =
          (((k + 1 : ℕ) : ℝ) * Real.pi / n) - Real.pi by
            rw [Nat.cast_sub hge]; push_cast; field_simp [hn0]; ring,
        Real.sin_sub_pi, abs_neg, abs_of_pos hsin_pos]

/-- **Exact classical discriminant of Bean's extremal binary form**: for `2 ≤ n`,
$D_n(F_n^*) = 2^{-n(n - 1)} n^n$. -/
theorem binaryFormClassicDiscr_beanExtremalForm {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (beanExtremalForm n) =
      (2 : ℝ) ^ (-(n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ) ^ n := by
  let a : Fin n → ℝ := fun i ↦ Real.sin (((i.val + 1 : ℕ) : ℝ) * Real.pi / n)
  let b : Fin n → ℝ := fun i ↦ -Real.cos (((i.val + 1 : ℕ) : ℝ) * Real.pi / n)
  rw [show beanExtremalForm n = ∏ i : Fin n,
      (MvPolynomial.C (a i) * MvPolynomial.X 0 + MvPolynomial.C (b i) * MvPolynomial.X 1) by
    rw [beanExtremalForm_def, ← Fin.prod_univ_eq_prod_range _ n]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [a, b, sub_eq_add_neg, neg_mul],
    binaryFormClassicDiscr_prod_linear_eq_prod hn a b]
  let h : Fin n → Fin n → ℝ := fun i j ↦ |Real.sin (((j.val : ℝ) - (i.val : ℝ)) * Real.pi / n)|
  have hdet : ∀ i j : Fin n, (a i * b j - a j * b i) ^ 2 = h i j ^ 2 := fun i j ↦ by
    rw [show a i * b j - a j * b i = Real.sin (((j.val : ℝ) - (i.val : ℝ)) * Real.pi / n) by
      dsimp [a, b]; rw [show (((j.val : ℝ) - (i.val : ℝ)) * Real.pi / n) =
        (((j.val + 1 : ℕ) : ℝ) * Real.pi / n) - (((i.val + 1 : ℕ) : ℝ) * Real.pi / n) by
          push_cast; ring, Real.sin_sub]; ring, sq_abs]
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hdet i j,
    prod_Ioi_sq_eq_prod_erase h fun i j ↦ by
      dsimp [h]; rw [show (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / n) =
        -(((j.val : ℝ) - (i.val : ℝ)) * Real.pi / n) by ring, Real.sin_neg, abs_neg]]
  have hrow : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, h i j = (n : ℝ) / (2 : ℝ) ^ (n - 1) :=
    fun i ↦ by dsimp [h]; rw [prod_erase_abs_sin_sub hn i, prod_sin_pi_div_eq (by omega)]
  simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, ← pow_mul]
  rw [div_eq_inv_mul, ← Real.rpow_natCast (2 : ℝ) ((n - 1) * n), ← Real.rpow_neg two_pos.le]
  congr 2; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- Norm of the classical discriminant of `beanExtremalForm n` over $\mathbb{C}$ (`2 ≤ n`). -/
theorem norm_binaryFormClassicDiscr_beanExtremalForm {n : ℕ} (hn : 2 ≤ n) :
    ‖binaryFormClassicDiscr n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n))‖ =
      (2 : ℝ) ^ (-(n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ) ^ n := by
  rw [← binaryFormClassicDiscr_map Complex.ofRealHom, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs, binaryFormClassicDiscr_beanExtremalForm hn,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (by positivity))]

/-- The classical discriminant of `beanExtremalForm n` over $\mathbb{C}$ is nonzero (`2 ≤ n`). -/
theorem binaryFormClassicDiscr_beanExtremalForm_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_binaryFormClassicDiscr_beanExtremalForm hn]; positivity

/-- Exact classical discriminant of Mosunov's scaled form $S_n$ (`2 ≤ n`):
$D_n(S_n) = 2^{(n - 1)(n - 2 - 2\nu_2(n))} n^n$. -/
theorem binaryFormClassicDiscr_scaledBeanForm {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (scaledBeanForm n) =
      (2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) - 2 - 2 * (padicValNat 2 n : ℝ))) * (n : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hle := padicValNat_two_le_pred hn1
  rw [scaledBeanForm_def, binaryFormClassicDiscr_smul hn,
    binaryFormClassicDiscr_beanExtremalForm hn, ← pow_mul, ← mul_assoc,
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add two_pos]
  congr 2; rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one]; ring

/-- Norm of the classical discriminant of `scaledBeanForm n` over $\mathbb{C}$ (`2 ≤ n`). -/
theorem norm_binaryFormClassicDiscr_scaledBeanForm {n : ℕ} (hn : 2 ≤ n) :
    ‖binaryFormClassicDiscr n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n))‖ =
      (2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) - 2 - 2 * (padicValNat 2 n : ℝ))) * (n : ℝ) ^ n := by
  rw [← binaryFormClassicDiscr_map Complex.ofRealHom, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs, binaryFormClassicDiscr_scaledBeanForm hn,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (by positivity))]

private lemma cot_hasDerivWithinAt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.cos t / Real.sin t) (-(Real.sin θ ^ 2)⁻¹)
      (Set.Ioo 0 Real.pi) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine (((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin).hasDerivWithinAt
    (s := Set.Ioo 0 Real.pi)).congr_deriv ?_
  rw [show -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 by
    linarith [Real.sin_sq_add_cos_sq θ], neg_div, one_div]

private lemma injOn_cot_Ioo : Set.InjOn (fun θ : ℝ ↦ Real.cos θ / Real.sin θ) (Set.Ioo 0 Real.pi) :=
  fun θ₁ h₁ θ₂ h₂ heq ↦ by
  have hs₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1 h₁.2
  have hs₂ := Real.sin_pos_of_pos_of_lt_pi h₂.1 h₂.2
  have hsub : Real.sin (θ₂ - θ₁) = 0 := by
    rw [Real.sin_sub]; linarith [(div_eq_div_iff hs₁.ne' hs₂.ne').mp heq]
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · exact ((Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₁.1, h₂.2])).ne' hsub).elim
  · rfl
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ₁ - θ₂) (by linarith [h₂.1, h₁.2])
    rw [show θ₂ - θ₁ = -(θ₁ - θ₂) by ring, Real.sin_neg, neg_eq_zero] at hsub
    exact (hpos.ne' hsub).elim

private lemma image_cot_Ioo :
    (fun θ : ℝ ↦ Real.cos θ / Real.sin θ) '' Set.Ioo 0 Real.pi = Set.univ := by
  ext x; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_univ, iff_true]
  refine ⟨Real.pi / 2 - Real.arctan x, ⟨by linarith [Real.arctan_lt_pi_div_two x],
    by linarith [Real.neg_pi_div_two_lt_arctan x]⟩, ?_⟩
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

private lemma abs_sin_sub_nat_mul_pi (u : ℝ) (m : ℕ) :
    |Real.sin (u - (m : ℝ) * Real.pi)| = |Real.sin u| := by
  induction m with
  | zero => simp
  | succ k ih => rw [show u - ((k + 1 : ℕ) : ℝ) * Real.pi = (u - (k : ℝ) * Real.pi) - Real.pi by
      push_cast; ring, Real.sin_sub_pi, abs_neg, ih]

private lemma integral_abs_sin_rpow_nat_mul_pi {α : ℝ} (hα : α < 1) (m : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ |Real.sin u| ^ (-α)) volume 0 ((m : ℝ) * Real.pi) ∧
      ∫ u in (0 : ℝ)..((m : ℝ) * Real.pi), |Real.sin u| ^ (-α) =
        (m : ℝ) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) := by
  have hint_half : IntervalIntegrable (fun u : ℝ ↦ Real.sin u ^ (-α)) volume 0 (Real.pi / 2) := by
    simpa [show 2 * ((1 - α) / 2) - 1 = -α by ring] using
      Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := (1 - α) / 2) (y := 1 / 2)
        (by linarith) (by norm_num)
  have hcongr : EqOn (fun u : ℝ ↦ |Real.sin u| ^ (-α))
      (fun u : ℝ ↦ Real.sin u ^ (-α)) (Set.Ioo 0 (Real.pi / 2)) := fun u hu ↦ by
    dsimp only
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ |Real.sin u| ^ (-α)) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hint_half).congr_fun
        hcongr.symm measurableSet_Ioo
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ |Real.sin u| ^ (-α)) volume
      (Real.pi / 2) Real.pi := by
    have hc := hint1.comp_sub_left Real.pi
    simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub]
      using hc.symm
  have hint_pi := hint1.trans hint2
  have hval_pi : ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| ^ (-α) =
      ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hv1 : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.sin u| ^ (-α) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ (-α) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity), ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo hcongr
    have hv2 := (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ |Real.sin u| ^ (-α))
      Real.pi (a := 0) (b := Real.pi / 2)).symm
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at hv2
    rw [hv2, hv1, ← two_mul, Real.two_mul_integral_sin_rpow hα]
  induction m with
  | zero => simp
  | succ k ih =>
    have hsh : (fun u : ℝ ↦ |Real.sin (u + -((k : ℝ) * Real.pi))| ^ (-α)) =
        fun u : ℝ ↦ |Real.sin u| ^ (-α) := by ext u; rw [← sub_eq_add_neg, abs_sin_sub_nat_mul_pi]
    have hstep_int := hint_pi.comp_add_right (-((k : ℝ) * Real.pi))
    rw [hsh, show (0 : ℝ) - -((k : ℝ) * Real.pi) = (k : ℝ) * Real.pi by ring,
      show Real.pi - -((k : ℝ) * Real.pi) = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      at hstep_int
    have hstep_val := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ |Real.sin u| ^ (-α))
      (-((k : ℝ) * Real.pi)) (a := (k : ℝ) * Real.pi) (b := ((k + 1 : ℕ) : ℝ) * Real.pi)
    rw [hsh, show (k : ℝ) * Real.pi + -((k : ℝ) * Real.pi) = 0 by ring,
      show ((k + 1 : ℕ) : ℝ) * Real.pi + -((k : ℝ) * Real.pi) = Real.pi by push_cast; ring,
      hval_pi] at hstep_val
    refine ⟨ih.1.trans hstep_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep_int, ih.2, hstep_val]
    push_cast; ring

/-- **Fundamental region area of Bean's extremal binary form**: for `3 ≤ n`,
$A_{F_n^*} = 2^{2 - 2/n} B(1/2 - 1/n, 1/2)$. -/
theorem fundamentalRegionArea_beanExtremalForm {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) =
      (2 : ℝ) ^ (2 - (2 : ℝ) / n) * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  rw [fundamentalRegionArea_eq_integral hn
    ((isHomogeneous_beanExtremalForm n).map Complex.ofRealHom)
    (binaryFormClassicDiscr_beanExtremalForm_ne_zero (by omega))]
  have heval_norm : ∀ x : ℝ,
      ‖(MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)).eval ![↑x, 1]‖ =
        |(beanExtremalForm n).eval ![x, 1]| := fun x ↦ by
    have hev : (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)).eval ![↑x, 1] =
        (((beanExtremalForm n).eval ![x, 1] : ℝ) : ℂ) := by
      symm; change Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) ![x, 1] _) = _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.eval_map]; congr 1; ext i; fin_cases i <;> rfl
    rw [hev, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [heval_norm]
  rw [← MeasureTheory.setIntegral_univ, ← image_cot_Ioo,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ hθ ↦ cot_hasDerivWithinAt hθ) injOn_cot_Ioo]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub : EqOn
      (fun θ : ℝ ↦ |-(Real.sin θ ^ 2)⁻¹| •
        |(beanExtremalForm n).eval ![Real.cos θ / Real.sin θ, 1]| ^ (-(2 : ℝ) / n))
      (fun θ : ℝ ↦ (2 : ℝ) ^ (2 - (2 : ℝ) / n) * |Real.sin ((n : ℝ) * θ)| ^ (-(2 : ℝ) / n))
      (Set.Ioo 0 Real.pi) := fun θ hθ ↦ by
    dsimp only; have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hsin),
      abs_eval_beanExtremalForm_cot (by omega) hθ]
    by_cases hsn : Real.sin ((n : ℝ) * θ) = 0
    · simp [hsn, Real.zero_rpow (div_ne_zero (by norm_num : -(2 : ℝ) ≠ 0) hn_pos.ne')]
    · rw [div_eq_mul_inv,
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg two_pos.le _) (abs_nonneg _)) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (abs_nonneg _),
        ← Real.rpow_mul two_pos.le, ← inv_pow (Real.sin θ) n,
        ← Real.rpow_natCast (Real.sin θ)⁻¹ n, ← Real.rpow_mul (inv_nonneg.mpr hsin.le),
        show (n : ℝ) * (-(2 : ℝ) / n) = -2 by field_simp [hn_pos.ne'],
        show ((Real.sin θ)⁻¹) ^ (-2 : ℝ) = Real.sin θ ^ 2 by
          rw [Real.inv_rpow hsin.le, inv_eq_iff_eq_inv, Real.rpow_neg hsin.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        show (1 - (n : ℝ)) * (-(2 : ℝ) / n) = 2 - (2 : ℝ) / n by field_simp [hn_pos.ne']; ring]
      field_simp [hsin.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hsub, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    show -(2 : ℝ) / (n : ℝ) = -((2 : ℝ) / n) by ring]
  have h2n_lt : (2 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n))
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ |Real.sin u| ^ (-((2 : ℝ) / n))) hn_pos.ne' (a := 0) (b := Real.pi)
  simp only [mul_zero, smul_eq_mul] at hcomp
  rw [hcomp, (integral_abs_sin_rpow_nat_mul_pi h2n_lt n).2, inv_mul_cancel_left₀ hn_pos.ne']
  congr 2; ring

/-- **Bean–Laugesen exact invariant formula**: for `3 ≤ n`,
$Q_n(F_n^*) = 2^{1 - 2/n} n^{1/(n - 1)} B(1/2 - 1/n, 1/2)$. -/
theorem beanInvariant_beanExtremalForm {n : ℕ} (hn : 3 ≤ n) :
    beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) =
      (2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  rw [beanInvariant_def, norm_binaryFormClassicDiscr_beanExtremalForm (by omega),
    fundamentalRegionArea_beanExtremalForm hn,
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (by positivity),
    ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le,
    show -(n : ℝ) * ((n : ℝ) - 1) * ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = -1 by
      field_simp [hn_pos.ne', hn1_pos.ne'],
    show (n : ℝ) * ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = (1 : ℝ) / ((n : ℝ) - 1) by
      field_simp [hn_pos.ne', hn1_pos.ne']]
  calc (2 : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        ((2 : ℝ) ^ (2 - (2 : ℝ) / n) * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
      = ((2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (2 - (2 : ℝ) / n)) *
          (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by ring
    _ = _ := by
      rw [← Real.rpow_add two_pos, show (-1 : ℝ) + (2 - (2 : ℝ) / n) = 1 - (2 : ℝ) / n by ring]

private lemma tendsto_const_rpow_of_tendsto {b c : ℝ} (hb : b ≠ 0) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds c)) : Tendsto (fun n ↦ b ^ f n) atTop (nhds (b ^ c)) :=
  ((Real.continuous_const_rpow hb).tendsto c).comp hf

private lemma tendsto_beta_half_sub_inv :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
      atTop (nhds Real.pi) := by
  have hG_half := (Real.differentiableAt_Gamma (s := 1 / 2)
    fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hG_one := (Real.differentiableAt_Gamma (s := 1)
    fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hcont_beta : ContinuousAt (fun x : ℝ ↦ ProbabilityTheory.beta x (1 / 2)) (1 / 2) := by
    change ContinuousAt (fun x : ℝ ↦ Real.Gamma x * Real.Gamma (1 / 2) / Real.Gamma (x + 1 / 2)) _
    refine ContinuousAt.div (hG_half.mul continuousAt_const) ?_ (by norm_num [Real.Gamma_one])
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun x : ℝ ↦ x + 1 / 2)
      (by norm_num; exact hG_one) (continuous_add_const (1 / 2 : ℝ)).continuousAt
  have harg : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (1 : ℝ) / n) atTop (nhds (1 / 2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub tendsto_one_div_atTop_nhds_zero_nat
  rw [← ProbabilityTheory.beta_half_half]; exact hcont_beta.tendsto.comp harg

private lemma tendsto_nat_rpow_one_div_pred :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) atTop (nhds 1) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / (x - 1)) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, sub_eq_add_neg] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / ((n : ℝ) - 1))) atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hlog; rwa [Real.exp_zero] at h
  refine hexp.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n)), mul_one_div]

/-- **Bean–Laugesen asymptotic limit**: $\lim_{n \to \infty} Q_n(F_n^*) = 2\pi$. -/
theorem tendsto_beanInvariant_beanExtremalForm :
    Tendsto (fun n : ℕ ↦ beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)))
      atTop (nhds (2 * Real.pi)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / n)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  have hexp1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 : ℝ) * ((1 : ℝ) / n)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 - (2 : ℝ) / n)) atTop (nhds 2) := by
    simpa only [Real.rpow_one] using
      tendsto_const_rpow_of_tendsto two_pos.ne' (hexp1.congr fun n ↦ by ring)
  have hprod := (h2.mul tendsto_nat_rpow_one_div_pred).mul tendsto_beta_half_sub_inv
  rw [mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn; exact (beanInvariant_beanExtremalForm hn).symm

private lemma map_ofReal_scaledBeanForm (n : ℕ) :
    MvPolynomial.map Complex.ofRealHom (scaledBeanForm n) =
      ((2 : ℂ) ^ (n - 1 - padicValNat 2 n)) •
        MvPolynomial.map Complex.ofRealHom (beanExtremalForm n) := by
  rw [scaledBeanForm_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C]; simp

/-- **Mosunov's exact area formula for $S_n$**: for `3 ≤ n`,
$A_{S_n} = 4^{\nu_2(n)/n} B(1/2 - 1/n, 1/2)$. -/
theorem fundamentalRegionArea_scaledBeanForm {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) =
      (4 : ℝ) ^ ((padicValNat 2 n : ℝ) / n) *
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  have hle := padicValNat_two_le_pred (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [map_ofReal_scaledBeanForm, fundamentalRegionArea_smul (by omega)
    ((isHomogeneous_beanExtremalForm n).map Complex.ofRealHom) (pow_ne_zero _ two_ne_zero),
    fundamentalRegionArea_beanExtremalForm hn, norm_pow, Complex.norm_ofNat,
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
  congr 1; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  congr 1; rw [Nat.cast_sub hle, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hn_pos.ne']; ring

private lemma tendsto_padicValNat_two_div :
    Tendsto (fun n : ℕ ↦ (padicValNat 2 n : ℝ) / n) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / n) atTop (nhds 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * (Real.log (n : ℝ) / n)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2pow : ((2 ^ padicValNat 2 n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (two_pow_padicValNat_dvd n)
  have hlog_le : (padicValNat 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) h2pow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  calc (padicValNat 2 n : ℝ) / n
      ≤ (Real.log n / Real.log 2) / n := div_le_div_of_nonneg_right
          ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_le) hn_pos.le
    _ = (Real.log 2)⁻¹ * (Real.log (n : ℝ) / n) := by ring

/-- **Mosunov's area limit**: $\lim_{n \to \infty} A_{S_n} = \pi$. -/
theorem tendsto_fundamentalRegionArea_scaledBeanForm :
    Tendsto (fun n : ℕ ↦
      fundamentalRegionArea (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)))
      atTop (nhds Real.pi) := by
  have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((padicValNat 2 n : ℝ) / n)) atTop (nhds 1) := by
    simpa only [Real.rpow_zero] using
      tendsto_const_rpow_of_tendsto (by norm_num : (4 : ℝ) ≠ 0) tendsto_padicValNat_two_div
  have hprod := h4.mul tendsto_beta_half_sub_inv; rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (fundamentalRegionArea_scaledBeanForm hn).symm

/-- Scaling invariance between $S_n$ and $F_n^*$: $Q_n(S_n) = Q_n(F_n^*)$ for `3 ≤ n`. -/
theorem beanInvariant_scaledBeanForm {n : ℕ} (hn : 3 ≤ n) :
    beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) =
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) := by
  rw [map_ofReal_scaledBeanForm]
  exact beanInvariant_smul (by omega)
    ((isHomogeneous_beanExtremalForm n).map Complex.ofRealHom) (pow_ne_zero _ two_ne_zero)

/-- Asymptotic limit of Bean's invariant for $S_n$: $\lim_{n \to \infty} Q_n(S_n) = 2\pi$. -/
theorem tendsto_beanInvariant_scaledBeanForm :
    Tendsto (fun n : ℕ ↦ beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)))
      atTop (nhds (2 * Real.pi)) := by
  refine tendsto_beanInvariant_beanExtremalForm.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn; exact (beanInvariant_scaledBeanForm hn).symm

end DiscriminantAndArea

/-! ### Section 3: Bean's Conjecture, Conditional Supremum, Sharpness, and `n = 3` Witnesses -/

section BeanConjecture

/-- Equivalence of complex bivariate polynomials up to nonzero complex scaling and
$\mathrm{GL}_2(\mathbb{R})$ coordinate substitution. -/
@[expose] def IsComplexScaleGL2REquiv (F G : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∃ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℝ),
    c ≠ 0 ∧ M.det ≠ 0 ∧ G = c • MvPolynomial.linearSubst (M.map Complex.ofReal) F

lemma isComplexScaleGL2REquiv_def (F G : MvPolynomial (Fin 2) ℂ) :
    IsComplexScaleGL2REquiv F G = ∃ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      c ≠ 0 ∧ M.det ≠ 0 ∧ G = c • MvPolynomial.linearSubst (M.map Complex.ofReal) F := rfl

theorem isComplexScaleGL2REquiv_iff (F G : MvPolynomial (Fin 2) ℂ) :
    IsComplexScaleGL2REquiv F G ↔ ∃ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      c ≠ 0 ∧ M.det ≠ 0 ∧ G = c • MvPolynomial.linearSubst (M.map Complex.ofReal) F := Iff.rfl

/-- `IsComplexScaleGL2REquiv` is reflexive. -/
@[refl] theorem IsComplexScaleGL2REquiv.refl (F : MvPolynomial (Fin 2) ℂ) :
    IsComplexScaleGL2REquiv F F := by
  refine ⟨1, 1, one_ne_zero, by simp, ?_⟩
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp, MvPolynomial.linearSubst_one, AlgHom.id_apply,
    one_smul]

/-- `IsComplexScaleGL2REquiv` is symmetric. -/
@[symm] theorem IsComplexScaleGL2REquiv.symm {F G : MvPolynomial (Fin 2) ℂ}
    (h : IsComplexScaleGL2REquiv F G) : IsComplexScaleGL2REquiv G F := by
  obtain ⟨c, M, hc, hM, rfl⟩ := h; have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  refine ⟨c⁻¹, M⁻¹, inv_ne_zero hc, ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_of_isUnit hunit]; exact Units.ne_zero _
  · rw [map_smul, ← MvPolynomial.linearSubst_mul_apply,
      show (M.map Complex.ofReal) * (M⁻¹.map Complex.ofReal) = 1 by
        change (Complex.ofRealHom.mapMatrix M) * (Complex.ofRealHom.mapMatrix M⁻¹) = 1
        rw [← map_mul, Matrix.mul_nonsing_inv M hunit, map_one],
      MvPolynomial.linearSubst_one, AlgHom.id_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `IsComplexScaleGL2REquiv` is transitive. -/
@[trans] theorem IsComplexScaleGL2REquiv.trans {F G H : MvPolynomial (Fin 2) ℂ}
    (hFG : IsComplexScaleGL2REquiv F G) (hGH : IsComplexScaleGL2REquiv G H) :
    IsComplexScaleGL2REquiv F H := by
  obtain ⟨c₁, M₁, hc₁, hM₁, rfl⟩ := hFG; obtain ⟨c₂, M₂, hc₂, hM₂, rfl⟩ := hGH
  refine ⟨c₂ * c₁, M₁ * M₂, mul_ne_zero hc₂ hc₁, by rw [Matrix.det_mul]; exact mul_ne_zero hM₁ hM₂,
    ?_⟩
  rw [map_smul, ← MvPolynomial.linearSubst_mul_apply,
    show (M₁.map Complex.ofReal) * (M₂.map Complex.ofReal) = (M₁ * M₂).map Complex.ofReal from
      (map_mul Complex.ofRealHom.mapMatrix M₁ M₂).symm, smul_smul]

/-- `IsComplexScaleGL2REquiv` preserves degree-`d` homogeneity. -/
theorem IsComplexScaleGL2REquiv.isHomogeneous {d : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous d) (h : IsComplexScaleGL2REquiv F G) : G.IsHomogeneous d := by
  obtain ⟨c, M, _, _, rfl⟩ := h; rw [MvPolynomial.smul_eq_C_mul]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (hF.linearSubst (M.map Complex.ofReal))

/-- `IsComplexScaleGL2REquiv` preserves nonvanishing of `binaryFormClassicDiscr d` (`2 ≤ d`). -/
theorem IsComplexScaleGL2REquiv.binaryFormClassicDiscr_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {F G : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous d)
    (hD : binaryFormClassicDiscr d F ≠ 0) (h : IsComplexScaleGL2REquiv F G) :
    binaryFormClassicDiscr d G ≠ 0 := by
  obtain ⟨c, M, hc, hM, rfl⟩ := h
  rw [binaryFormClassicDiscr_smul hd, binaryFormClassicDiscr_linearSubst hd _ hF,
    show (M.map Complex.ofReal).det = (M.det : ℂ) from (RingHom.map_det Complex.ofRealHom M).symm]
  exact mul_ne_zero (pow_ne_zero _ hc)
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hM)) hD)

/-- Bean's invariant $Q_n$ is invariant under `IsComplexScaleGL2REquiv` (`2 ≤ n`, homogeneous
`F`). -/
theorem IsComplexScaleGL2REquiv.beanInvariant_eq {n : ℕ} (hn : 2 ≤ n)
    {F G : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (h : IsComplexScaleGL2REquiv F G) : beanInvariant n G = beanInvariant n F := by
  obtain ⟨c, M, hc, hM, rfl⟩ := h
  rw [beanInvariant_smul hn (hF.linearSubst _) hc, beanInvariant_linearSubst hn hF hM]

/-- `beanExtremalForm n` and `scaledBeanForm n` are `IsComplexScaleGL2REquiv` over $\mathbb{C}$. -/
theorem isComplexScaleGL2REquiv_beanExtremalForm_scaledBeanForm (n : ℕ) :
    IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n))
      (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  refine ⟨(2 : ℂ) ^ (n - 1 - padicValNat 2 n), 1, pow_ne_zero _ two_ne_zero, by simp, ?_⟩
  rw [map_ofReal_scaledBeanForm, show (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp, MvPolynomial.linearSubst_one, AlgHom.id_apply]

/-- **Bean's Conjecture at degree `n`**: among all homogeneous degree-`n` complex binary forms `F`
with nonzero classical discriminant, `beanInvariant n F ≤ beanInvariant n F_n^*`, with equality if
and only if `F` is $(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-equivalent to $F_n^*$. -/
@[expose] def BeanConjectureAt (n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℂ, F.IsHomogeneous n → binaryFormClassicDiscr n F ≠ 0 →
    beanInvariant n F ≤
        beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ∧
      (beanInvariant n F =
          beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ↔
        IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) F)

lemma beanConjectureAt_def (n : ℕ) :
    BeanConjectureAt n = ∀ F : MvPolynomial (Fin 2) ℂ, F.IsHomogeneous n →
      binaryFormClassicDiscr n F ≠ 0 →
        beanInvariant n F ≤
            beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ∧
          (beanInvariant n F =
              beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ↔
            IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) F) :=
  rfl

theorem beanConjectureAt_iff (n : ℕ) :
    BeanConjectureAt n ↔ ∀ F : MvPolynomial (Fin 2) ℂ, F.IsHomogeneous n →
      binaryFormClassicDiscr n F ≠ 0 →
        beanInvariant n F ≤
            beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ∧
          (beanInvariant n F =
              beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) ↔
            IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) F) :=
  Iff.rfl

/-- **Bean's Isoperimetric Conjecture**: `BeanConjectureAt n` holds for all degrees `n ≥ 3`. -/
@[expose] def BeanConjecture : Prop := ∀ n : ℕ, 3 ≤ n → BeanConjectureAt n

lemma beanConjecture_def : BeanConjecture = ∀ n : ℕ, 3 ≤ n → BeanConjectureAt n := rfl

theorem beanConjecture_iff : BeanConjecture ↔ ∀ n : ℕ, 3 ≤ n → BeanConjectureAt n :=
  Iff.rfl

/-- Unconditional non-vacuity of the admissible domain (`2 ≤ n`). -/
theorem nonempty_isHomogeneous_discr_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}.Nonempty :=
  ⟨_, (isHomogeneous_beanExtremalForm n).map Complex.ofRealHom,
    binaryFormClassicDiscr_beanExtremalForm_ne_zero hn⟩

/-- Under `BeanConjectureAt n` (`3 ≤ n`), `beanInvariant n F_n^*` is the greatest element of
`{Q_n(F) | F homogeneous of degree n, D_n(F) ≠ 0}`. -/
theorem isGreatest_beanInvariant_of_beanConjectureAt {n : ℕ} (hn : 3 ≤ n) (h : BeanConjectureAt n) :
    IsGreatest (beanInvariant n ''
      {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0})
      (beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n))) := by
  refine ⟨⟨_, ⟨(isHomogeneous_beanExtremalForm n).map Complex.ofRealHom,
    binaryFormClassicDiscr_beanExtremalForm_ne_zero (by omega)⟩, rfl⟩, ?_⟩
  rintro _ ⟨F, ⟨hF, hD⟩, rfl⟩; exact (h F hF hD).1

/-- Under `BeanConjectureAt n` (`3 ≤ n`), `beanInvariant n` is bounded above on nondegenerate
degree-`n` complex binary forms. -/
theorem bddAbove_beanInvariant_of_beanConjectureAt {n : ℕ} (hn : 3 ≤ n) (h : BeanConjectureAt n) :
    BddAbove (beanInvariant n ''
      {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}) :=
  (isGreatest_beanInvariant_of_beanConjectureAt hn h).bddAbove

/-- Under `BeanConjectureAt n` (`3 ≤ n`), $M_n = \sup_{D_n(F) \neq 0} Q_n(F) = Q_n(F_n^*)$. -/
theorem sSup_beanInvariant_of_beanConjectureAt {n : ℕ} (hn : 3 ≤ n) (h : BeanConjectureAt n) :
    sSup (beanInvariant n ''
        {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}) =
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (beanExtremalForm n)) :=
  (isGreatest_beanInvariant_of_beanConjectureAt hn h).csSup_eq

/-- Under `BeanConjecture`, the sequence of maxima
$M_n = \sup \{Q_n(F) : F \text{ homogeneous of degree } n,\, D_n(F) \neq 0\}$ tends to $2\pi$. -/
theorem tendsto_sSup_beanInvariant_of_beanConjecture (h : BeanConjecture) :
    Tendsto (fun n : ℕ ↦ sSup (beanInvariant n ''
      {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}))
      atTop (nhds (2 * Real.pi)) := by
  refine tendsto_beanInvariant_beanExtremalForm.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (sSup_beanInvariant_of_beanConjectureAt hn (h n hn)).symm

/-- **Degree-`2` boundary sharpness (infinite measure)**: at degree `2`, Mahler finiteness fails
for Bean's extremal form $F_2^*(X_0, X_1) = X_0 X_1$, whose fundamental region has infinite
planar Lebesgue measure `⊤`. -/
theorem volume_fundamentalRegion_beanExtremalForm_two :
    MeasureTheory.volume (fundamentalRegion
      (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 2))) = ⊤ := by
  have hF2_eq : MvPolynomial.map Complex.ofRealHom (beanExtremalForm 2) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [beanExtremalForm_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul,
      show ((0 + 1 : ℕ) : ℝ) * Real.pi / (2 : ℕ) = Real.pi / 2 by push_cast; ring,
      show ((1 + 1 : ℕ) : ℝ) * Real.pi / (2 : ℕ) = Real.pi by push_cast; ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi]; simp
  rw [hF2_eq, volume_fundamentalRegion_eq_lintegral (n := 2) (by omega)
    ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1))
    (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))]
  have hge : ∫⁻ x : ℝ in Set.Ioi 1, ENNReal.ofReal x⁻¹ ≤ ∫⁻ x : ℝ, ENNReal.ofReal
      (‖((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1).eval
        ![(x : ℂ), 1]‖ ^ (-(2 : ℝ) / (2 : ℕ))) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]
    refine MeasureTheory.lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioi (1 : ℝ)
    · have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hev : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1).eval
          ![(x : ℂ), 1] = (x : ℂ) := by simp
      rw [Set.indicator_of_mem hx, hev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
        show -(2 : ℝ) / (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    · simp [hx]
  have hnot_int : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 1) := fun hint ↦ by
    have h := (integrableOn_Ioi_rpow_iff zero_lt_one).mp
      (hint.congr_fun (fun x (_ : 1 < x) ↦ (Real.rpow_neg_one x).symm) measurableSet_Ioi)
    linarith
  have htop_inv : ∫⁻ x : ℝ in Set.Ioi 1, ENNReal.ofReal x⁻¹ = ⊤ := by
    by_contra hlt
    exact hnot_int ⟨Measurable.aestronglyMeasurable (by fun_prop), by
      rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (_ : 1 < x) ↦ by positivity)]
      exact lt_top_iff_ne_top.mpr hlt⟩
  exact top_unique (htop_inv ▸ hge)

/-- **Degree-`2` boundary sharpness (finite positive measure)**: by contrast with $F_2^* = X_0 X_1$,
the positive-definite quadratic form $G(X_0, X_1) = X_0^2 + X_1^2$ has fundamental region equal
to the closed unit disk, which has strictly positive finite planar Lebesgue measure. -/
theorem volume_fundamentalRegion_sum_sq_pos_lt_top :
    0 < MeasureTheory.volume (fundamentalRegion
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2)) ∧
      MeasureTheory.volume (fundamentalRegion
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2)) < ⊤ := by
  set G : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hG_reg : fundamentalRegion G = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    ext p; rw [mem_fundamentalRegion_iff, Set.mem_ofPred_eq,
      show G.eval ![↑p.1, ↑p.2] = ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) by simp [G], Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hG_lt_top : volume (fundamentalRegion G) < ⊤ :=
    lt_of_le_of_lt (measure_mono (t := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) fun p hp ↦ by
      rw [hG_reg, Set.mem_ofPred_eq] at hp
      exact ⟨abs_le.mp (by nlinarith [sq_abs p.1, sq_nonneg p.2]),
        abs_le.mp (by nlinarith [sq_abs p.2, sq_nonneg p.1])⟩)
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num)
  have hG_pos : 0 < volume (fundamentalRegion G) := by
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2) ⊆ fundamentalRegion G :=
      fun p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ by rw [hG_reg, Set.mem_ofPred_eq]; nlinarith
    have hbox : 0 < volume (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    exact lt_of_lt_of_le hbox (measure_mono hsub)
  exact ⟨hG_pos, hG_lt_top⟩

/-! #### Unconditional Degree-`3` Equivalences (`xy(x - y)`, `F_3^*`, `T_3`, `U_3`) -/

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma det_mat2 (a b c d : ℝ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

private lemma linearSubst_mat2_cubic_std (a b c d : ℝ) :
    MvPolynomial.linearSubst ((mat2 a b c d).map Complex.ofReal)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1)) =
      (MvPolynomial.C (a : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (b : ℂ) * MvPolynomial.X 1) *
        (MvPolynomial.C (c : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (d : ℂ) * MvPolynomial.X 1) *
        ((MvPolynomial.C (a : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (b : ℂ) * MvPolynomial.X 1) -
          (MvPolynomial.C (c : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C (d : ℂ) * MvPolynomial.X 1)) := by
  simp [MvPolynomial.linearSubst_X, Fin.sum_univ_two, mat2, map_mul, map_sub]

private lemma C_sqrt_three_sq :
    (MvPolynomial.C ((√3 : ℝ) : ℂ) : MvPolynomial (Fin 2) ℂ) ^ 2 = 3 := by
  rw [← map_pow, show ((√3 : ℝ) : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num),
    map_ofNat]

private lemma beanExtremalForm_three_eq :
    MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3) =
      (MvPolynomial.C (3 / 4 : ℂ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 -
        MvPolynomial.C (1 / 4 : ℂ) * MvPolynomial.X 1 ^ 2) * MvPolynomial.X 1 := by
  have h2pi3_sin : Real.sin (((1 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ)) = √3 / 2 := by
    rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have h2pi3_cos : Real.cos (((1 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ)) = -(1 / 2) := by
    rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  set q : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 4 : ℂ)
  set h : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ)
  set s3 : MvPolynomial (Fin 2) ℂ := MvPolynomial.C ((√3 : ℝ) : ℂ)
  have hsq : h ^ 2 = q := by dsimp [h, q]; rw [← map_pow]; congr 1; norm_num
  rw [beanExtremalForm_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, h2pi3_sin, h2pi3_cos,
    show ((0 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 3 by push_cast; ring,
    show ((2 + 1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi by push_cast; ring,
    Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi, Real.cos_pi,
    show MvPolynomial.C (3 / 4 : ℂ) = 3 * q by
      dsimp [q]; rw [← map_ofNat MvPolynomial.C 3, ← map_mul]; congr 1; norm_num]
  have hdiv : MvPolynomial.C (((√3 / 2 : ℝ) : ℂ)) = s3 * h := by
    dsimp [s3, h]; rw [← map_mul]; congr 1; push_cast; ring
  have hhalf : MvPolynomial.C (((1 / 2 : ℝ) : ℂ)) = h := by dsimp [h]; push_cast; rfl
  simp only [map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X, Complex.ofRealHom_eq_coe,
    map_neg, hdiv, hhalf, map_zero, map_one]
  linear_combination (s3 ^ 2 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) * MvPolynomial.X 1 *
    hsq + q * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * C_sqrt_three_sq

private lemma homogenize_cubic_odd (a b : ℂ) :
    homogenize (C a * X ^ 3 - C b * X) 3 =
      MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 -
        MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  refine homogenize_eq_of_isHomogeneous ?_ (by simp [MvPolynomial.aeval_X])
  rw [sub_eq_add_neg, ← neg_mul, ← neg_mul, ← map_neg]
  exact ((MvPolynomial.isHomogeneous_C (Fin 2) a).mul
    ((MvPolynomial.isHomogeneous_X ℂ 0).pow 3)).add
    (((MvPolynomial.isHomogeneous_C (Fin 2) (-b)).mul (MvPolynomial.isHomogeneous_X ℂ 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ 1).pow 2))

private lemma homogenize_chebyshev_T_three :
    homogenize (Chebyshev.T ℂ 3) 3 =
      MvPolynomial.C 4 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 -
        MvPolynomial.C 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [show Chebyshev.T ℂ 3 = C 4 * X ^ 3 - C 3 * X by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, Chebyshev.T_add_two,
      show (1 + 1 : ℤ) = 2 by norm_num, Chebyshev.T_two, Chebyshev.T_one, map_ofNat, map_ofNat]
    ring, homogenize_cubic_odd]

private lemma homogenize_chebyshev_U_three :
    homogenize (Chebyshev.U ℂ 3) 3 =
      MvPolynomial.C 8 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 -
        MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [show Chebyshev.U ℂ 3 = C 8 * X ^ 3 - C 4 * X by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, Chebyshev.U_add_two,
      show (1 + 1 : ℤ) = 2 by norm_num, Chebyshev.U_two, Chebyshev.U_one, map_ofNat, map_ofNat]
    ring, homogenize_cubic_odd]

/-- At degree `3`, $X_0 X_1 (X_0 - X_1)$ is equivalent to $F_3^*$. -/
theorem isComplexScaleGL2REquiv_cubic_std_beanExtremalForm_three :
    IsComplexScaleGL2REquiv
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
        (MvPolynomial.X 0 - MvPolynomial.X 1))
      (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3)) := by
  set q8 : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 8 : ℂ)
  refine ⟨(1 / 8 : ℂ), mat2 √3 1 0 2, by norm_num,
    by rw [det_mat2]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)], ?_⟩
  rw [beanExtremalForm_three_eq, linearSubst_mat2_cubic_std, MvPolynomial.smul_eq_C_mul,
    show MvPolynomial.C (1 / 4 : ℂ) = 2 * q8 by
      dsimp [q8]; rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; congr 1; norm_num,
    show MvPolynomial.C (3 / 4 : ℂ) = 6 * q8 by
      dsimp [q8]; rw [← map_ofNat MvPolynomial.C 6, ← map_mul]; congr 1; norm_num]
  change _ = q8 * _
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, map_one, map_zero,
    map_ofNat]
  linear_combination -2 * q8 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * C_sqrt_three_sq

/-- At degree `3`, $X_0 X_1 (X_0 - X_1)$ is equivalent to $T_3(X_0, X_1)$. -/
theorem isComplexScaleGL2REquiv_cubic_std_chebyshev_T_three :
    IsComplexScaleGL2REquiv
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
        (MvPolynomial.X 0 - MvPolynomial.X 1))
      (homogenize (Chebyshev.T ℂ 3) 3) := by
  set q : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (-1 / 4 : ℂ)
  set s3 : MvPolynomial (Fin 2) ℂ := MvPolynomial.C ((√3 : ℝ) : ℂ)
  have h4q : 4 * q = -1 := by
    dsimp [q]; rw [← map_ofNat MvPolynomial.C 4, ← map_mul, show (4 : ℂ) * (-1 / 4) = -1 by ring,
      map_neg, map_one]
  refine ⟨(-1 / 4 : ℂ), mat2 2 √3 4 0, by norm_num,
    by rw [det_mat2]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)], ?_⟩
  rw [homogenize_chebyshev_T_three, linearSubst_mat2_cubic_std, MvPolynomial.smul_eq_C_mul]
  change _ = q * _; simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, map_ofNat, map_zero]
  linear_combination (4 * MvPolynomial.X 0 ^ 3 - s3 ^ 2 * MvPolynomial.X 0 *
    MvPolynomial.X 1 ^ 2) * h4q + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * C_sqrt_three_sq

/-- At degree `3`, $X_0 X_1 (X_0 - X_1)$ is equivalent to $U_3(X_0, X_1)$. -/
theorem isComplexScaleGL2REquiv_cubic_std_chebyshev_U_three :
    IsComplexScaleGL2REquiv
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
        (MvPolynomial.X 0 - MvPolynomial.X 1))
      (homogenize (Chebyshev.U ℂ 3) 3) := by
  set s2 : MvPolynomial (Fin 2) ℂ := MvPolynomial.C ((√2 : ℝ) : ℂ)
  have hC2 : s2 ^ 2 = 2 := by
    dsimp [s2]; rw [← map_pow, show ((√2 : ℝ) : ℂ) ^ 2 = 2 by
      exact_mod_cast Real.sq_sqrt (by norm_num), map_ofNat]
  refine ⟨((-√2 : ℝ) : ℂ), mat2 √2 1 (2 * √2) 0,
    Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'),
    by rw [det_mat2]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)], ?_⟩
  rw [homogenize_chebyshev_U_three, linearSubst_mat2_cubic_std, MvPolynomial.smul_eq_C_mul]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg, map_one, map_zero, map_mul, map_ofNat, map_neg]
  linear_combination (-2 * MvPolynomial.X 0 ^ 3 * (s2 ^ 2 + 2) + 2 * MvPolynomial.X 0 *
    MvPolynomial.X 1 ^ 2) * hC2

/-- Bean's extremal cubic $F_3^*$ is equivalent to $T_3(X_0, X_1)$. -/
theorem isComplexScaleGL2REquiv_beanExtremalForm_chebyshev_T_three :
    IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3))
      (homogenize (Chebyshev.T ℂ 3) 3) :=
  isComplexScaleGL2REquiv_cubic_std_beanExtremalForm_three.symm.trans
    isComplexScaleGL2REquiv_cubic_std_chebyshev_T_three

/-- Bean's extremal cubic $F_3^*$ is equivalent to $U_3(X_0, X_1)$. -/
theorem isComplexScaleGL2REquiv_beanExtremalForm_chebyshev_U_three :
    IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3))
      (homogenize (Chebyshev.U ℂ 3) 3) :=
  isComplexScaleGL2REquiv_cubic_std_beanExtremalForm_three.symm.trans
    isComplexScaleGL2REquiv_cubic_std_chebyshev_U_three

/-- The homogenized Chebyshev cubics $T_3(X_0, X_1)$ and $U_3(X_0, X_1)$ are equivalent. -/
theorem isComplexScaleGL2REquiv_chebyshev_T_U_three :
    IsComplexScaleGL2REquiv (homogenize (Chebyshev.T ℂ 3) 3) (homogenize (Chebyshev.U ℂ 3) 3) :=
  isComplexScaleGL2REquiv_cubic_std_chebyshev_T_three.symm.trans
    isComplexScaleGL2REquiv_cubic_std_chebyshev_U_three

/-- At $n = 3$, $X_0 X_1 (X_0 - X_1)$ has the same Bean invariant as $F_3^*$. -/
theorem beanInvariant_cubic_std_eq_beanExtremalForm :
    beanInvariant 3
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1)) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3)) := by
  have hsub : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) - MvPolynomial.X 1).IsHomogeneous 1 := by
    rw [sub_eq_add_neg]; exact (MvPolynomial.isHomogeneous_X ℂ 0).add
      (MvPolynomial.isHomogeneous_X ℂ 1).neg
  exact (isComplexScaleGL2REquiv_cubic_std_beanExtremalForm_three.beanInvariant_eq (by omega)
    (by simpa using ((MvPolynomial.isHomogeneous_X ℂ 0).mul
      (MvPolynomial.isHomogeneous_X ℂ 1)).mul hsub)).symm

/-- At $n = 3$, $T_3(X_0, X_1)$ has the same Bean invariant as $F_3^*$. -/
theorem beanInvariant_chebyshev_T_three_eq_beanExtremalForm :
    beanInvariant 3 (homogenize (Chebyshev.T ℂ 3) 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3)) :=
  isComplexScaleGL2REquiv_beanExtremalForm_chebyshev_T_three.beanInvariant_eq (by omega)
    ((isHomogeneous_beanExtremalForm 3).map Complex.ofRealHom)

/-- At $n = 3$, $T_3(X_0, X_1)$ has the same Bean invariant as Mosunov's scaled form $S_3$. -/
theorem beanInvariant_chebyshev_T_three_eq_scaledBeanForm :
    beanInvariant 3 (homogenize (Chebyshev.T ℂ 3) 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) := by
  rw [beanInvariant_chebyshev_T_three_eq_beanExtremalForm, beanInvariant_scaledBeanForm le_rfl]

/-- At $n = 3$, $U_3(X_0, X_1)$ has the same Bean invariant as $F_3^*$. -/
theorem beanInvariant_chebyshev_U_three_eq_beanExtremalForm :
    beanInvariant 3 (homogenize (Chebyshev.U ℂ 3) 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3)) :=
  isComplexScaleGL2REquiv_beanExtremalForm_chebyshev_U_three.beanInvariant_eq (by omega)
    ((isHomogeneous_beanExtremalForm 3).map Complex.ofRealHom)

/-- At $n = 3$, $U_3(X_0, X_1)$ has the same Bean invariant as Mosunov's scaled form $S_3$. -/
theorem beanInvariant_chebyshev_U_three_eq_scaledBeanForm :
    beanInvariant 3 (homogenize (Chebyshev.U ℂ 3) 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) := by
  rw [beanInvariant_chebyshev_U_three_eq_beanExtremalForm, beanInvariant_scaledBeanForm le_rfl]

/-- Non-tautology witness: $F_3^*$ (which splits over $\mathbb{R}$) is not
$(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-equivalent to $X_0^3 + X_1^3$. -/
theorem not_isComplexScaleGL2REquiv_beanExtremalForm_fermat_cubic :
    ¬ IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3))
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 + MvPolynomial.X 1 ^ 3) := by
  intro h; obtain ⟨c, M, hc, hM, heq⟩ := h.symm
  have hzero_line : ∀ x y : ℝ,
      (MvPolynomial.map Complex.ofRealHom (beanExtremalForm 3)).eval ![↑x, ↑y] = 0 →
        (M 0 0 + M 1 0) * x + (M 0 1 + M 1 1) * y = 0 := fun x y h0 ↦ by
    rw [heq, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_linearSubst] at h0
    set u : ℝ := M 0 0 * x + M 0 1 * y; set v : ℝ := M 1 0 * x + M 1 1 * y
    have hsum_r : u ^ 3 + v ^ 3 = 0 := Complex.ofReal_injective <| by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, v] using
        (mul_eq_zero.mp h0).resolve_left hc
    have huv : u + v = 0 := by
      rcases mul_eq_zero.mp (show (u + v) * ((2 * u - v) ^ 2 + 3 * v ^ 2) = 0 by
        linarith [show 4 * (u ^ 3 + v ^ 3) = (u + v) * ((2 * u - v) ^ 2 + 3 * v ^ 2) by ring]) with
        huv | hsq
      · exact huv
      · have hv0 : v = 0 := by nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]
        nlinarith [sq_nonneg (2 * u - v), hv0]
    dsimp [u, v] at huv; linarith
  have eq1 := hzero_line 1 0 (by rw [beanExtremalForm_three_eq]; simp)
  have eq2 := hzero_line 1 √3 <| by
    have hs3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [beanExtremalForm_three_eq]
    simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hs3]; norm_num
  have hcol0 : M 1 0 = -M 0 0 := by linarith
  have hcol1 : M 1 1 = -M 0 1 := by
    have hmul : (M 0 1 + M 1 1) * √3 = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne']
  exact hM (by rw [Matrix.det_fin_two, hcol0, hcol1]; ring)

end BeanConjecture

end Polynomial
