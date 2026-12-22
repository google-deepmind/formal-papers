/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Physicists' Hermite Polynomials, Wendland $C^2$ Window, and Anisotropic Basis Functions

This module develops the univariate physicists' Hermite polynomials $H_n \in \mathbb{R}[X]$, the
compactly supported $C^2(\mathbb{R})$ Wendland radial window $w(q) = 20\,\phi_{3,1}(q/2)$, and the
two-dimensional anisotropic Wendland--Hermite basis functions on $\mathbb{R}^2$.

## Main definitions

* `PaperLib.Polynomial.physHermite`: recursive definition of the physicists' Hermite polynomials
  $H_0 = 1$ and $H_{n+1} = 2 X H_n - H_n'$.
* `PaperLib.NumericalAnalysis.wendlandC2Window`: the normalized compactly supported $C^2$ window
  $w(q) = 20\,\phi_{3,1}(q/2) = \max(1 - q/2, 0)^4 (2q + 1)$.
* `PaperLib.NumericalAnalysis.anisotropicBasisFun`: the scaled 2D anisotropic basis function
  $\Phi_{h,\alpha_1,\alpha_2}(\Delta x, \Delta y) =
    2^{-(\alpha_1+\alpha_2)/2} w(\|(\Delta x, \Delta y)\|_2 / h)
    H_{\alpha_1}(\Delta x / (h\sqrt{2})) H_{\alpha_2}(\Delta y / (h\sqrt{2}))$.

## Main results

* `PaperLib.Polynomial.physHermite_zero`, `PaperLib.Polynomial.physHermite_one`,
  `PaperLib.Polynomial.physHermite_two`, `PaperLib.Polynomial.physHermite_three`,
  `PaperLib.Polynomial.physHermite_four`: explicit formulas for $n \le 4$.
* `PaperLib.Polynomial.degree_physHermite`, `PaperLib.Polynomial.natDegree_physHermite`,
  `PaperLib.Polynomial.leadingCoeff_physHermite`: degree and leading coefficient identities.
* `PaperLib.Polynomial.derivative_physHermite_succ`: the lowering identity
  $H_{n+1}' = 2(n + 1) H_n$.
* `PaperLib.Polynomial.physHermite_eq_scale_comp_hermiteℝ` and
  `PaperLib.Polynomial.physHermite_eval_div_sqrt_two`: rescaling identities linking $H_n$ to
  `TauCeti.hermiteℝ n`.
* `PaperLib.NumericalAnalysis.wendlandC2Window_zero`,
  `PaperLib.NumericalAnalysis.wendlandC2Window_of_two_le`,
  `PaperLib.NumericalAnalysis.wendlandC2Window_nonneg`,
  `PaperLib.NumericalAnalysis.wendlandC2Window_pos_of_lt_two`, and
  `PaperLib.NumericalAnalysis.contDiff_wendlandC2Window_abs`: normalization, compact support,
  positivity, and global $C^2(\mathbb{R})$ regularity of $r \mapsto w(|r|)$.
* `PaperLib.NumericalAnalysis.anisotropicBasisFun_eq_hermiteℝ`,
  `PaperLib.NumericalAnalysis.anisotropicBasisFun_eq_zero_of_two_mul_le`,
  `PaperLib.NumericalAnalysis.anisotropicBasisFun_scale`, and
  `PaperLib.NumericalAnalysis.anisotropicBasisFun_zero_zero`: probabilists' Hermite form,
  compact support outside radius $2h$, scale invariance, and value at the origin.

## References

* G. Szegő, *Orthogonal Polynomials*, Colloquium Publications **23**, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9781107325937`.
* H. Wendland, *Piecewise polynomial, positive definite and compactly supported radial functions of
  minimal degree*, Adv. Comput. Math. **4** (1995), 389–396, `doi:10.1007/bf02123482`.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511617539`.
* G. E. Fasshauer, *Meshfree Approximation Methods with MATLAB*, World Scientific, 2007,
  `doi:10.1142/6437`.
* J. R. C. King, S. J. Lind, and A. M. A. Nasar, *High order difference schemes using the local
  anisotropic basis function method*, J. Comput. Phys. **415** (2020), 109549,
  `doi:10.1016/j.jcp.2020.109549`.
* Ruofeng Feng, Jack R. C. King, Steven J. Lind, *A p-adaptive high-order mesh-free framework
  for fluid simulations in complex geometries*, arXiv:2511.21224 (2025) (source licensed under
  CC BY 4.0).
-/

public section

/-! ### Physicists' Hermite polynomials over `ℝ` -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The $n$-th physicists' Hermite polynomial $H_n \in \mathbb{R}[X]$, defined recursively by
$H_0 = 1$ and $H_{n+1} = 2 X H_n - H_n'$. -/
noncomputable def physHermite : ℕ → _root_.Polynomial ℝ
  | 0 => 1
  | n + 1 => 2 * X * physHermite n - derivative (physHermite n)

/-- Zeroth physicists' Hermite polynomial: $H_0 = 1$. -/
@[simp, grind =]
theorem physHermite_zero : physHermite 0 = 1 := by
  rfl

/-- Defining differential-algebraic recursion for physicists' Hermite polynomials:
$H_{n+1} = 2 X H_n - H_n'$. -/
@[simp, grind =]
theorem physHermite_succ (n : ℕ) :
    physHermite (n + 1) = 2 * X * physHermite n - derivative (physHermite n) := by
  rfl

/-- First physicists' Hermite polynomial: $H_1 = 2X$. -/
@[grind =]
theorem physHermite_one : physHermite 1 = 2 * X := by
  rw [physHermite_succ 0, physHermite_zero]
  simp

/-- Second physicists' Hermite polynomial: $H_2 = 4X^2 - 2$. -/
@[grind =]
theorem physHermite_two : physHermite 2 = 4 * X ^ 2 - 2 := by
  rw [physHermite_succ 1, physHermite_one]
  have hd : derivative (2 * X : _root_.Polynomial ℝ) = 2 := by simp
  rw [hd]
  ring

/-- Third physicists' Hermite polynomial: $H_3 = 8X^3 - 12X$. -/
@[grind =]
theorem physHermite_three : physHermite 3 = 8 * X ^ 3 - 12 * X := by
  rw [physHermite_succ 2, physHermite_two]
  have hd : derivative (4 * X ^ 2 - 2 : _root_.Polynomial ℝ) = 8 * X := by
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, derivative_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat, derivative_X, mul_one, zero_add,
      sub_zero]
    ring
  rw [hd]
  ring

/-- Fourth physicists' Hermite polynomial: $H_4 = 16X^4 - 48X^2 + 12$. -/
theorem physHermite_four : physHermite 4 = 16 * X ^ 4 - 48 * X ^ 2 + 12 := by
  rw [physHermite_succ 3, physHermite_three]
  have hd : derivative (8 * X ^ 3 - 12 * X : _root_.Polynomial ℝ) = 24 * X ^ 2 - 12 := by
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, derivative_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, map_ofNat, derivative_X, mul_one, zero_add]
    ring
  rw [hd]
  ring

private lemma degree_and_leadingCoeff_physHermite (n : ℕ) :
    (physHermite n).degree = (n : WithBot ℕ) ∧ (physHermite n).leadingCoeff = 2 ^ n := by
  induction n with
  | zero =>
    simp [physHermite_zero]
  | succ n ih =>
    rcases ih with ⟨hdeg, hlc⟩
    have hne : physHermite n ≠ 0 := fun h0 ↦ by
      rw [h0, degree_zero] at hdeg
      exact absurd hdeg (by simp)
    have h2X : (2 * X : _root_.Polynomial ℝ) = C 2 * X := by rw [map_ofNat]
    have h2X_deg : (2 * X : _root_.Polynomial ℝ).degree = 1 := by
      rw [h2X, degree_C_mul_X (by norm_num)]
    have h2X_lc : (2 * X : _root_.Polynomial ℝ).leadingCoeff = 2 := by
      rw [h2X, leadingCoeff_C_mul_X]
    have hmul_deg : (2 * X * physHermite n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, h2X_deg, hdeg, Nat.cast_add, Nat.cast_one, add_comm]
    have hmul_lc : (2 * X * physHermite n).leadingCoeff = 2 ^ (n + 1) := by
      rw [leadingCoeff_mul, h2X_lc, hlc, pow_succ']
    have hderiv_lt : (derivative (physHermite n)).degree < (2 * X * physHermite n).degree := by
      refine lt_of_lt_of_le (degree_derivative_lt hne) ?_
      rw [hdeg, hmul_deg]
      exact WithBot.coe_le_coe.mpr (Nat.le_succ n)
    rw [physHermite_succ]
    refine ⟨?_, ?_⟩
    · rw [degree_sub_eq_left_of_degree_lt hderiv_lt, hmul_deg]
    · rw [leadingCoeff_sub_of_degree_lt hderiv_lt, hmul_lc]

/-- The $n$-th physicists' Hermite polynomial has degree exactly $n$. -/
theorem degree_physHermite (n : ℕ) : (physHermite n).degree = (n : WithBot ℕ) :=
  (degree_and_leadingCoeff_physHermite n).1

/-- The $n$-th physicists' Hermite polynomial has natural degree $n$. -/
@[simp]
theorem natDegree_physHermite (n : ℕ) : (physHermite n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_physHermite n)

/-- The leading coefficient of `physHermite n` is $2^n$. -/
@[simp]
theorem leadingCoeff_physHermite (n : ℕ) : (physHermite n).leadingCoeff = 2 ^ n :=
  (degree_and_leadingCoeff_physHermite n).2

/-- Lowering (derivative) identity for physicists' Hermite polynomials:
$H_{n+1}' = 2(n + 1) H_n$. -/
theorem derivative_physHermite_succ (n : ℕ) :
    (physHermite (n + 1)).derivative = C (2 * ((n : ℝ) + 1)) * physHermite n := by
  induction n with
  | zero =>
    simp [map_ofNat]
  | succ n ih =>
    rw [physHermite_succ (n + 1), derivative_sub, derivative_mul, ih, physHermite_succ n]
    have h2X : (2 * X : _root_.Polynomial ℝ).derivative = 2 := by simp
    rw [h2X, derivative_C_mul]
    simp only [map_mul, map_ofNat, map_add, map_natCast, map_one]
    push_cast
    ring

private lemma physHermite_add_two (n : ℕ) :
    physHermite (n + 2) = 2 * X * physHermite (n + 1) - C (2 * ((n : ℝ) + 1)) * physHermite n := by
  rw [physHermite_succ (n + 1), derivative_physHermite_succ]

private lemma eval_physHermite_eq_scale_aeval (n : ℕ) :
    ∀ u : ℝ, (physHermite n).eval u = Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * u) (hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro u
    simp
  | one =>
    intro u
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [physHermite_one, eval_mul, eval_ofNat, eval_X, pow_one, hermite_one, aeval_X]
    calc
      2 * u = (Real.sqrt 2 * Real.sqrt 2) * u := by rw [hsq]
      _ = Real.sqrt 2 * (Real.sqrt 2 * u) := by ring
  | more n ih0 ih1 =>
    intro u
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [physHermite_add_two n]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
    rw [ih1 u, ih0 u, hermite_add_two n, map_sub, map_mul, aeval_X, map_mul, map_add, map_natCast,
      map_one]
    calc
      2 * u * (Real.sqrt 2 ^ (n + 1) * aeval (Real.sqrt 2 * u) (hermite (n + 1))) -
          2 * (↑n + 1) * (Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * u) (hermite n))
        = (Real.sqrt 2 * Real.sqrt 2) * u *
            (Real.sqrt 2 ^ (n + 1) * aeval (Real.sqrt 2 * u) (hermite (n + 1))) -
          (Real.sqrt 2 * Real.sqrt 2) * (↑n + 1) *
            (Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * u) (hermite n)) := by rw [hsq]
      _ = Real.sqrt 2 ^ (n + 2) *
            (Real.sqrt 2 * u * aeval (Real.sqrt 2 * u) (hermite (n + 1)) -
              (↑n + 1) * aeval (Real.sqrt 2 * u) (hermite n)) := by ring

/-- Rescaling identity relating physicists' Hermite polynomials to probabilists' Hermite
polynomials `TauCeti.hermiteℝ`:
$H_n(X) = (\sqrt{2})^n\,\mathrm{He}_n(\sqrt{2}\,X)$. -/
theorem physHermite_eq_scale_comp_hermiteℝ (n : ℕ) :
    physHermite n = C (Real.sqrt 2) ^ n * (TauCeti.hermiteℝ n).comp (C (Real.sqrt 2) * X) := by
  refine _root_.Polynomial.funext fun u ↦ ?_
  rw [eval_physHermite_eq_scale_aeval n u, eval_mul, eval_pow, eval_C, eval_comp, eval_mul, eval_C,
    eval_X, TauCeti.eval_hermiteℝ]

/-- Pointwise rescaled evaluation identity between `physHermite n` and `TauCeti.hermiteℝ n`:
$H_n(u / \sqrt{2}) / \sqrt{2^n} = \mathrm{He}_n(u)$. -/
theorem physHermite_eval_div_sqrt_two (n : ℕ) (u : ℝ) :
    (physHermite n).eval (u / Real.sqrt 2) / Real.sqrt (2 ^ n) = (TauCeti.hermiteℝ n).eval u := by
  have hsqrt : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt zero_le_two]
  rw [physHermite_eq_scale_comp_hermiteℝ n, eval_mul, eval_pow, eval_C, eval_comp, eval_mul, eval_C,
    eval_X, hsqrt]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpow : Real.sqrt 2 ^ n ≠ 0 := by positivity
  rw [mul_div_cancel₀ u hsq2, mul_div_cancel_left₀ _ hpow]

end PaperLib.Polynomial

/-! ### Wendland $C^2$ window and 2D anisotropic basis functions -/

namespace PaperLib.NumericalAnalysis

/-- The normalized compactly supported $C^2$ Wendland radial window
$w(q) = 20\,\phi_{3,1}(q/2)$ on $\mathbb{R}$, normalized so that $w(0) = 1$ and
$\mathrm{supp}(w) \subseteq (-\infty, 2]$. -/
noncomputable def wendlandC2Window (q : ℝ) : ℝ :=
  20 * Wendland.wendlandPhi31 (q / 2)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.wendlandC2Window`. -/
theorem wendlandC2Window_def (q : ℝ) :
    wendlandC2Window q = 20 * Wendland.wendlandPhi31 (q / 2) := by
  rfl

/-- Closed-form truncated-polynomial representation of
`PaperLib.NumericalAnalysis.wendlandC2Window`:
$w(q) = \max(1 - q/2, 0)^4 (2q + 1)$. -/
@[grind =]
theorem wendlandC2Window_eq (q : ℝ) :
    wendlandC2Window q = max (1 - q / 2) 0 ^ 4 * (2 * q + 1) := by
  rw [wendlandC2Window_def, Wendland.wendlandPhi31_eq]
  ring

/-- Normalization of `PaperLib.NumericalAnalysis.wendlandC2Window` at $q = 0$: $w(0) = 1$. -/
@[simp, grind =]
theorem wendlandC2Window_zero : wendlandC2Window 0 = 1 := by
  rw [wendlandC2Window_eq]
  norm_num

/-- Vanishing of `PaperLib.NumericalAnalysis.wendlandC2Window` outside $[0, 2)$:
$w(q) = 0$ for $q \ge 2$. -/
@[simp, grind =]
theorem wendlandC2Window_of_two_le {q : ℝ} (hq : 2 ≤ q) : wendlandC2Window q = 0 := by
  rw [wendlandC2Window_def, Wendland.wendlandPhi31_of_one_le (by linarith), mul_zero]

/-- Nonnegativity of `PaperLib.NumericalAnalysis.wendlandC2Window` for $q \ge 0$. -/
theorem wendlandC2Window_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ wendlandC2Window q := by
  rw [wendlandC2Window_eq]
  exact mul_nonneg (pow_nonneg (le_max_right _ _) 4) (by linarith)

/-- Strict positivity of `PaperLib.NumericalAnalysis.wendlandC2Window` on $[0, 2)$. -/
theorem wendlandC2Window_pos_of_lt_two {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q < 2) :
    0 < wendlandC2Window q := by
  rw [wendlandC2Window_eq]
  exact mul_pos (pow_pos (lt_max_of_lt_left (by linarith)) 4) (by linarith)

/-- Global $C^2(\mathbb{R})$ regularity of the even radial window $r \mapsto w(|r|)$. -/
theorem contDiff_wendlandC2Window_abs :
    ContDiff ℝ 2 (fun r : ℝ ↦ wendlandC2Window |r|) := by
  have hdiv : ∀ r : ℝ, |r| / 2 = |r / 2| := fun r ↦ by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfun : (fun r : ℝ ↦ wendlandC2Window |r|) =
      fun r : ℝ ↦ 20 * (fun s : ℝ ↦ Wendland.wendlandPhi31 |s|) (r / 2) := by
    ext r
    rw [wendlandC2Window_def, hdiv]
  rw [hfun]
  exact contDiff_const.mul (Wendland.contDiff_wendlandPhi31_abs.comp (contDiff_id.div_const 2))

/-- The two-dimensional anisotropic Wendland--Hermite basis function at scale $h > 0$ and
multi-index $(\alpha_1, \alpha_2) \in \mathbb{N}^2$:
$$\Phi_{h,\alpha_1,\alpha_2}(\Delta x, \Delta y) =
  \frac{w\bigl(\sqrt{\Delta x^2 + \Delta y^2}/h\bigr)}{\sqrt{2^{\alpha_1 + \alpha_2}}}\,
  H_{\alpha_1}\!\left(\frac{\Delta x}{h\sqrt{2}}\right)
  H_{\alpha_2}\!\left(\frac{\Delta y}{h\sqrt{2}}\right).$$ -/
noncomputable def anisotropicBasisFun (h : ℝ) (α₁ α₂ : ℕ) (dx dy : ℝ) : ℝ :=
  (wendlandC2Window (Real.sqrt (dx ^ 2 + dy ^ 2) / h) / Real.sqrt (2 ^ (α₁ + α₂))) *
    (PaperLib.Polynomial.physHermite α₁).eval (dx / (h * Real.sqrt 2)) *
    (PaperLib.Polynomial.physHermite α₂).eval (dy / (h * Real.sqrt 2))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.anisotropicBasisFun`. -/
theorem anisotropicBasisFun_def (h : ℝ) (α₁ α₂ : ℕ) (dx dy : ℝ) :
    anisotropicBasisFun h α₁ α₂ dx dy =
      (wendlandC2Window (Real.sqrt (dx ^ 2 + dy ^ 2) / h) / Real.sqrt (2 ^ (α₁ + α₂))) *
        (PaperLib.Polynomial.physHermite α₁).eval (dx / (h * Real.sqrt 2)) *
        (PaperLib.Polynomial.physHermite α₂).eval (dy / (h * Real.sqrt 2)) := by
  rfl

/-- Representation of `PaperLib.NumericalAnalysis.anisotropicBasisFun` in terms of the
probabilists' Hermite polynomials `TauCeti.hermiteℝ` without $\sqrt{2}$ scaling factors:
$$\Phi_{h,\alpha_1,\alpha_2}(\Delta x, \Delta y) =
  w\bigl(\sqrt{\Delta x^2 + \Delta y^2}/h\bigr)\,
  \mathrm{He}_{\alpha_1}(\Delta x / h)\,\mathrm{He}_{\alpha_2}(\Delta y / h).$$ -/
theorem anisotropicBasisFun_eq_hermiteℝ {h : ℝ} (hh : 0 < h) (α₁ α₂ : ℕ) (dx dy : ℝ) :
    anisotropicBasisFun h α₁ α₂ dx dy =
      wendlandC2Window (Real.sqrt (dx ^ 2 + dy ^ 2) / h) *
        (TauCeti.hermiteℝ α₁).eval (dx / h) * (TauCeti.hermiteℝ α₂).eval (dy / h) := by
  have hne : h * Real.sqrt 2 ≠ 0 := mul_ne_zero hh.ne' (by positivity)
  have hx : dx / (h * Real.sqrt 2) = (dx / h) / Real.sqrt 2 := by
    rw [eq_div_iff (by positivity), eq_div_iff hh.ne', mul_assoc, mul_comm (Real.sqrt 2) h,
      div_mul_cancel₀ dx hne]
  have hy : dy / (h * Real.sqrt 2) = (dy / h) / Real.sqrt 2 := by
    rw [eq_div_iff (by positivity), eq_div_iff hh.ne', mul_assoc, mul_comm (Real.sqrt 2) h,
      div_mul_cancel₀ dy hne]
  rw [anisotropicBasisFun_def, pow_add, Real.sqrt_mul (by positivity), hx, hy,
    ← PaperLib.Polynomial.physHermite_eval_div_sqrt_two α₁ (dx / h),
    ← PaperLib.Polynomial.physHermite_eval_div_sqrt_two α₂ (dy / h)]
  ring

/-- Compact support of `PaperLib.NumericalAnalysis.anisotropicBasisFun` outside the closed disk of
radius $2h$: $\Phi_{h,\alpha_1,\alpha_2}(\Delta x, \Delta y) = 0$ whenever
$2h \le \sqrt{\Delta x^2 + \Delta y^2}$. -/
@[simp, grind =]
theorem anisotropicBasisFun_eq_zero_of_two_mul_le {h : ℝ} (hh : 0 < h) (α₁ α₂ : ℕ)
    {dx dy : ℝ} (hr : 2 * h ≤ Real.sqrt (dx ^ 2 + dy ^ 2)) :
    anisotropicBasisFun h α₁ α₂ dx dy = 0 := by
  have hq : 2 ≤ Real.sqrt (dx ^ 2 + dy ^ 2) / h := (le_div_iff₀ hh).mpr hr
  rw [anisotropicBasisFun_def, wendlandC2Window_of_two_le hq, zero_div, zero_mul, zero_mul]

/-- Positive scale invariance of `PaperLib.NumericalAnalysis.anisotropicBasisFun`:
rescaling $(h, \Delta x, \Delta y) \mapsto (ch, c\Delta x, c\Delta y)$ for $c > 0$ leaves
$\Phi_{h,\alpha_1,\alpha_2}(\Delta x, \Delta y)$ unchanged. -/
theorem anisotropicBasisFun_scale {c h : ℝ} (hc : 0 < c) (α₁ α₂ : ℕ) (dx dy : ℝ) :
    anisotropicBasisFun (c * h) α₁ α₂ (c * dx) (c * dy) =
      anisotropicBasisFun h α₁ α₂ dx dy := by
  have hrad : Real.sqrt ((c * dx) ^ 2 + (c * dy) ^ 2) / (c * h) =
      Real.sqrt (dx ^ 2 + dy ^ 2) / h := by
    have hsq : (c * dx) ^ 2 + (c * dy) ^ 2 = c ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']
  have hx : (c * dx) / (c * h * Real.sqrt 2) = dx / (h * Real.sqrt 2) := by
    rw [mul_assoc c h (Real.sqrt 2), mul_div_mul_left _ _ hc.ne']
  have hy : (c * dy) / (c * h * Real.sqrt 2) = dy / (h * Real.sqrt 2) := by
    rw [mul_assoc c h (Real.sqrt 2), mul_div_mul_left _ _ hc.ne']
  rw [anisotropicBasisFun_def, anisotropicBasisFun_def, hrad, hx, hy]

/-- Value of the zeroth mode `anisotropicBasisFun h 0 0` at the origin:
$\Phi_{h,0,0}(0, 0) = 1$ for $h \ne 0$. -/
@[simp]
theorem anisotropicBasisFun_zero_zero {h : ℝ} (hh : h ≠ 0) :
    anisotropicBasisFun h 0 0 0 0 = 1 := by
  have hdiv1 : (0 : ℝ) / h = 0 := (div_eq_iff hh).mpr (zero_mul h).symm
  have hdiv2 : (0 : ℝ) / (h * Real.sqrt 2) = 0 :=
    (div_eq_iff (mul_ne_zero hh (by positivity))).mpr (zero_mul _).symm
  rw [anisotropicBasisFun_def]
  simp only [pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero, hdiv1, wendlandC2Window_zero, Real.sqrt_one, div_one,
    PaperLib.Polynomial.physHermite_zero, hdiv2, _root_.Polynomial.eval_one, mul_one]

end PaperLib.NumericalAnalysis

end
