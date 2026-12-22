/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein–Sonin–Pólya Decay Inequality for Classical Gegenbauer Polynomials

Establishes Bernstein's / Sonin–Pólya's uniform pointwise decay inequality for the normalized
classical Gegenbauer polynomials $C_n^\lambda(t) / C_n^\lambda(1)$
(`Polynomial.gegenbauerPoly ℝ lam n`) across the entire real parameter range $\lambda > 0$ and all
degrees $n \in \mathbb{N}$:
$$\left|\frac{C_n^\lambda(\cos \theta)}{C_n^\lambda(1)}\right|
  \le C_\lambda \bigl((n + \lambda) \sin \theta\bigr)^{-\lambda} \qquad (\theta \in (0, \pi)),$$
with the explicit parameter constant
$C_\lambda = \sqrt{2}\,(2\lambda + 3)^{\lambda + 1} / (2\lambda + 1)$.

The proof proceeds by elementary one-dimensional calculus without asymptotic pillars: midpoint
value and derivative bounds at $t = 0$ via parity, the three-term recurrence, the derivative
parameter shift, and an exponential-product induction; the Liouville normal form $u'' + Q u = 0$
for $u(\theta) = (\sin \theta)^\lambda C_n^\lambda(\cos \theta) / C_n^\lambda(1)$ with
$Q(\theta) = (n + \lambda)^2 - \lambda(\lambda - 1) / \sin^2 \theta$; Sonin–Pólya energy
monotonicity on $(0, \pi / 2]$ using $E(\theta) = u^2 + (u')^2 / Q$ for $0 < \lambda \le 1$ and
$F(\theta) = Q u^2 + (u')^2$ for $\lambda > 1$; and reflection $\theta \mapsto \pi - \theta$.
We also deduce the closed-interval trigonometric bound on $[0, \pi]$, the Cartesian forms on
$[-1, 1]$ and $s \in [0, 1]$ (including the $n^{-\lambda}$ specialization for $1 \le n$), active
witnesses at the non-half-integer parameter $\lambda = 1 / 4$, and sharpness witnesses at $n = 0$
and $\lambda = 0$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.gegenbauerDecayConst`: explicit decay constant
  $C_\lambda = \sqrt{2}\,(2\lambda + 3)^{\lambda + 1} / (2\lambda + 1)$.

## Main results

* `Polynomial.gegenbauerDecayConst_def`, `Polynomial.gegenbauerDecayConst_pos`,
  `Polynomial.gegenbauerDecayConst_half`: definitional equation, positivity for `0 < lam`, and
  Legendre specialization `4 * √2` at `lam = 1 / 2`.
* `Polynomial.abs_gegenbauerPoly_eval_cos_div_eval_one_le`: Bernstein–Sonin–Pólya decay inequality
  for `gegenbauerPoly ℝ lam n` on `θ ∈ Set.Ioo 0 Real.pi` for all `0 < lam`.
* `Polynomial.abs_sin_rpow_mul_gegenbauerPoly_eval_cos_div_eval_one_le`: weighted trigonometric
  bound on the closed interval `θ ∈ Set.Icc 0 Real.pi`.
* `Polynomial.abs_one_sub_sq_rpow_mul_gegenbauerPoly_div_eval_one_le`: Cartesian weighted bound
  on `t ∈ Set.Icc (-1) 1`.
* `Polynomial.abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le`,
  `Polynomial.abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast`: square-root
  variable bounds on `s ∈ Set.Icc 0 1` with `(n + lam) ^ (-lam)` and `(n : ℝ) ^ (-lam)` (`1 ≤ n`).
* `Polynomial.abs_gegenbauerPoly_eval_cos_quarter_one_witness`,
  `Polynomial.abs_rpow_mul_gegenbauerPoly_quarter_one_half_witness`: active non-half-integer
  parameter witnesses at `lam = 1 / 4`.
* `Polynomial.not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast_zero`,
  `Polynomial.eval_one_gegenbauerPoly_zero_one`: hypothesis-sharpness witnesses at `n = 0` and
  `lam = 0`.

## References

* S. N. Bernstein, *Sur les polynômes orthogonaux relatifs à un segment fini*, J. Math. Pures
  Appl. (9) **9** (1930), 127–177.
* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ. **23**, AMS, Providence, RI,
  1939, `doi:10.1090/coll/023`, Theorem 7.33.1.
* R. Askey, *Orthogonal Polynomials and Special Functions*, Regional Conf. Ser. Appl. Math. **21**,
  SIAM, Philadelphia, PA, 1975, `doi:10.1137/1.9781611970470`.
* L. Lorch, *Inequalities for ultraspherical polynomials and the gamma function*, J. Approx. Theory
  **40** (1984), no. 2, 115–120, `doi:10.1016/0021-9045(84)90020-0`.
* Y. Chow, L. Gatteschi, and R. Wong, *A Bernstein-type inequality for the Jacobi polynomial*,
  Proc. Amer. Math. Soc. **121** (1994), no. 3, 703–709, `doi:10.1090/s0002-9939-1994-1209419-x`.
* Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for linear ill-posed
  problems*, arXiv:2101.08168 (2021) (source licensed under CC BY 4.0).

## Tags

Gegenbauer polynomials, ultraspherical polynomials, Bernstein inequality, Sonin–Pólya theorem,
Liouville normal form
-/

public section

noncomputable section

namespace Polynomial

/-! ### Section 1: Explicit Bernstein–Sonin–Pólya decay constant -/

section DecayConstant

/-- Explicit Bernstein–Sonin–Pólya decay constant
$C_\lambda = \sqrt{2}\,(2\lambda + 3)^{\lambda + 1} / (2\lambda + 1)$ for normalized classical
Gegenbauer polynomials `Polynomial.gegenbauerPoly ℝ lam n`. -/
@[expose]
def gegenbauerDecayConst (lam : ℝ) : ℝ :=
  Real.sqrt 2 * ((2 * lam + 3) ^ (lam + 1) / (2 * lam + 1))

/-- Definitional unfolding of `Polynomial.gegenbauerDecayConst`. -/
theorem gegenbauerDecayConst_def (lam : ℝ) :
    gegenbauerDecayConst lam =
      Real.sqrt 2 * ((2 * lam + 3) ^ (lam + 1) / (2 * lam + 1)) := rfl

/-- Strict positivity of `Polynomial.gegenbauerDecayConst` for every `0 < lam`. -/
theorem gegenbauerDecayConst_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < gegenbauerDecayConst lam := by
  rw [gegenbauerDecayConst_def]
  exact mul_pos (Real.sqrt_pos.mpr two_pos)
    (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))

/-- Concrete Legendre specialization `gegenbauerDecayConst (1 / 2) = 4 * √2`. -/
theorem gegenbauerDecayConst_half :
    gegenbauerDecayConst (1 / 2) = 4 * Real.sqrt 2 := by
  rw [gegenbauerDecayConst_def]; norm_num; ring

end DecayConstant

/-! ### Section 2: Midpoint estimates at `t = 0` -/

section MidpointBounds

private def normGegenbauer (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n

private lemma eval_normGegenbauer (lam : ℝ) (n : ℕ) (t : ℝ) :
    (normGegenbauer lam n).eval t =
      (gegenbauerPoly ℝ lam n).eval t / (gegenbauerPoly ℝ lam n).eval 1 := by
  simp [normGegenbauer, div_eq_inv_mul]

private lemma eval_normGegenbauer_neg (lam : ℝ) (n : ℕ) (t : ℝ) :
    (normGegenbauer lam n).eval (-t) = (-1 : ℝ) ^ n * (normGegenbauer lam n).eval t := by
  rw [eval_normGegenbauer, eval_normGegenbauer, gegenbauerPoly_eval_neg]; ring

private lemma abs_eval_normGegenbauer_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(normGegenbauer lam n).eval t| ≤ 1 := by
  have hpos := eval_one_gegenbauerPoly_pos hlam n
  rw [eval_normGegenbauer, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_gegenbauerPoly_eval_le_eval_one hlam n ht

private def decayBase (lam : ℝ) : ℝ := (2 * lam + 3) ^ (lam + 1) / (2 * lam + 1)

private lemma decayBase_pos {lam : ℝ} (hlam : 0 < lam) : 0 < decayBase lam :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)

private lemma gamma_add_two {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
  rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hx.ne']; ring

private lemma eval_zero_normGegenbauer_of_odd (lam : ℝ) {n : ℕ} (hn : Odd n) :
    (normGegenbauer lam n).eval 0 = 0 := by
  have h := eval_normGegenbauer_neg lam n 0; rw [neg_zero, hn.neg_one_pow] at h; linarith

private lemma eval_zero_derivative_normGegenbauer_of_even (lam : ℝ) {n : ℕ} (hn : Even n) :
    (normGegenbauer lam n).derivative.eval 0 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (normGegenbauer lam n).eval (-t))
      ((normGegenbauer lam n).derivative.eval 0 * (-1)) 0 := by
    simpa only [Function.comp_def, neg_zero] using
      ((normGegenbauer lam n).hasDerivAt (-0 : ℝ)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (normGegenbauer lam n).eval (-t))
      ((-1 : ℝ) ^ n * (normGegenbauer lam n).derivative.eval 0) 0 := by
    simpa only [← eval_normGegenbauer_neg] using
      ((normGegenbauer lam n).hasDerivAt (0 : ℝ)).const_mul ((-1 : ℝ) ^ n)
  have heq := h1.unique h2; rw [hn.neg_one_pow] at heq; linarith

private lemma abs_eval_zero_normGegenbauer_add_two {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    |(normGegenbauer lam (k + 2)).eval 0| =
      (((k : ℝ) + 1) / ((k : ℝ) + 2 * lam + 1)) * |(normGegenbauer lam k).eval 0| := by
  have hrec := eval_gegenbauerPoly_recurrence ℝ lam k 0
  rw [mul_zero, zero_mul] at hrec
  have hval : (normGegenbauer lam (k + 2)).eval 0 =
      -(((k : ℝ) + 1) / ((k : ℝ) + 2 * lam + 1)) * (normGegenbauer lam k).eval 0 := by
    rw [eval_normGegenbauer, eval_normGegenbauer,
      show (gegenbauerPoly ℝ lam (k + 2)).eval 0 =
        -(((k : ℝ) + 2 * lam) / ((k : ℝ) + 2)) * (gegenbauerPoly ℝ lam k).eval 0 by
        field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; linarith,
      eval_one_gegenbauerPoly_eq_gamma hlam, eval_one_gegenbauerPoly_eq_gamma hlam,
      show (((k + 2 : ℕ) : ℝ) + 2 * lam) = ((k : ℝ) + 2 * lam) + 2 by push_cast; ring,
      gamma_add_two (by positivity),
      show ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring]
    field_simp [(Real.Gamma_pos_of_pos (show 0 < 2 * lam by linarith)).ne',
      (Real.Gamma_pos_of_pos (show 0 < (k : ℝ) + 2 * lam by positivity)).ne',
      Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : (k : ℝ) + 2 * lam ≠ 0),
      (by positivity : (k : ℝ) + 2 * lam + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0),
      (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [hval, abs_mul, abs_neg, abs_of_pos (by positivity)]

private lemma abs_eval_zero_normGegenbauer_two_mul_le {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    |(normGegenbauer lam (2 * m)).eval 0| ≤
      ((2 * lam + 1) / (2 * (m : ℝ) + 2 * lam + 1)) ^ lam := by
  induction m with
  | zero => simp [normGegenbauer, div_self (by linarith : 2 * lam + 1 ≠ 0)]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      abs_eval_zero_normGegenbauer_add_two hlam (2 * m)]
    push_cast
    set D : ℝ := 2 * (m : ℝ) + 2 * lam + 1
    have hD : 0 < D := by positivity
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    set y : ℝ := 2 / D
    have hprod : ((2 * (m : ℝ) + 1) / D) * ((D + 2) / D) ^ lam ≤ 1 := by
      rw [show (2 * (m : ℝ) + 1) / D = 1 - lam * y by dsimp only [y, D]; field_simp [hD.ne']; ring,
        show (D + 2) / D = 1 + y by dsimp only [y, D]; field_simp [hD.ne']]
      have hexp2 : (1 + y) ^ lam ≤ Real.exp (lam * y) := by
        calc (1 + y) ^ lam ≤ (Real.exp y) ^ lam :=
              Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp y]) hlam.le
          _ = Real.exp (lam * y) := by rw [← Real.exp_mul]; ring_nf
      calc (1 - lam * y) * (1 + y) ^ lam ≤ Real.exp (-(lam * y)) * Real.exp (lam * y) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (-(lam * y))]) hexp2
              (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hratio : ((2 * lam + 1) / D) ^ lam =
        ((D + 2) / D) ^ lam * ((2 * lam + 1) / (D + 2)) ^ lam := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hD.ne', (by linarith : D + 2 ≠ 0)]
    rw [show 2 * ((m : ℝ) + 1) + 2 * lam + 1 = D + 2 by dsimp only [D]; ring, hratio, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans (by rw [one_mul])

private lemma rpow_two_lam_add_one_le_decayBase {lam : ℝ} (hlam : 0 < lam) :
    (2 * lam + 1) ^ lam ≤ decayBase lam := by
  dsimp only [decayBase]
  rw [le_div_iff₀ (by linarith : 0 < 2 * lam + 1),
    ← Real.rpow_add_one (by linarith : 2 * lam + 1 ≠ 0)]
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)

private lemma abs_eval_zero_normGegenbauer_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    |(normGegenbauer lam n).eval 0| ≤ decayBase lam * ((n : ℝ) + lam) ^ (-lam) := by
  have hB : 0 < decayBase lam := decayBase_pos hlam
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [show m + m = 2 * m by omega]
    calc |(normGegenbauer lam (2 * m)).eval 0|
        ≤ ((2 * lam + 1) / (2 * (m : ℝ) + 2 * lam + 1)) ^ lam :=
          abs_eval_zero_normGegenbauer_two_mul_le hlam m
      _ = (2 * lam + 1) ^ lam * (2 * (m : ℝ) + 2 * lam + 1) ^ (-lam) := by
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity)]
      _ ≤ decayBase lam * (((2 * m : ℕ) : ℝ) + lam) ^ (-lam) :=
          mul_le_mul (rpow_two_lam_add_one_le_decayBase hlam)
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))
            (by positivity) hB.le
  · rw [eval_zero_normGegenbauer_of_odd lam hodd, abs_zero]; positivity

private lemma eval_zero_derivative_normGegenbauer_odd {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (normGegenbauer lam (2 * m + 1)).derivative.eval 0 =
      ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) / (2 * lam + 1)) *
        (normGegenbauer (lam + 1) (2 * m)).eval 0 := by
  rw [normGegenbauer, derivative_C_mul, eval_mul, eval_C, derivative_gegenbauerPoly,
    eval_mul, eval_C, eval_normGegenbauer]
  have hgamma : (2 * lam + 1) * (2 * lam) * (gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 1 =
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) *
        (gegenbauerPoly ℝ lam (2 * m + 1)).eval 1 := by
    rw [eval_one_gegenbauerPoly_eq_gamma (by linarith : 0 < lam + 1),
      eval_one_gegenbauerPoly_eq_gamma hlam,
      show (((2 * m : ℕ) : ℝ) + 2 * (lam + 1)) = (((2 * m + 1 : ℕ) : ℝ) + 2 * lam) + 1 by
        push_cast; ring,
      Real.Gamma_add_one (by positivity),
      show 2 * (lam + 1) = 2 * lam + 2 by ring, gamma_add_two (by linarith),
      show ((2 * m + 1).factorial : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring]
    push_cast
    field_simp [(Real.Gamma_pos_of_pos (show 0 < 2 * lam by linarith)).ne',
      Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero, (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
      (by linarith : 2 * lam ≠ 0), (by linarith : 2 * lam + 1 ≠ 0)]; ring
  rw [← div_eq_inv_mul, div_mul_div_comm,
    div_eq_div_iff (eval_one_gegenbauerPoly_pos hlam (2 * m + 1)).ne'
      (mul_ne_zero (by linarith)
        (eval_one_gegenbauerPoly_pos (by linarith : 0 < lam + 1) (2 * m)).ne')]
  linear_combination (gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 0 * hgamma

private lemma abs_eval_zero_derivative_normGegenbauer_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    |(normGegenbauer lam n).derivative.eval 0| ≤
      decayBase lam * ((n : ℝ) + lam) * ((n : ℝ) + lam) ^ (-lam) := by
  have hB : 0 < decayBase lam := decayBase_pos hlam
  rcases Nat.even_or_odd n with hev | ⟨m, rfl⟩
  · rw [eval_zero_derivative_normGegenbauer_of_even lam hev, abs_zero]; positivity
  · -- Step 1: Express the odd-degree midpoint derivative via `lam + 1` and bound `2 * m`.
    rw [eval_zero_derivative_normGegenbauer_odd hlam m, abs_mul, abs_of_pos (by positivity)]
    have hbd := abs_eval_zero_normGegenbauer_two_mul_le (by linarith : 0 < lam + 1) m
    set M : ℝ := 2 * (m : ℝ) + 2 * lam + 3
    have hM : 0 < M := by positivity
    have hbd' : |(normGegenbauer (lam + 1) (2 * m)).eval 0| ≤
        (2 * lam + 3) ^ (lam + 1) / M * M ^ (-lam) := hbd.trans_eq <| by
      rw [show 2 * (lam + 1) + 1 = 2 * lam + 3 by ring,
        show 2 * (m : ℝ) + 2 * (lam + 1) + 1 = M by dsimp only [M]; ring,
        Real.div_rpow (by linarith) hM.le,
        show M ^ (lam + 1) = M * M ^ lam by rw [Real.rpow_add_one hM.ne']; ring,
        Real.rpow_neg hM.le]
      field_simp [hM.ne', (Real.rpow_pos_of_pos hM lam).ne']
    -- Step 2: Compare `M ^ (-lam)` and `(2 * m + 2 * lam + 1) / M` against `(2 * m + 1 + lam)`.
    have hstep1 : ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) / (2 * lam + 1)) *
        |(normGegenbauer (lam + 1) (2 * m)).eval 0| ≤
        decayBase lam * ((2 * (m : ℝ) + 2 * lam + 1) / M) * (2 * (m : ℝ) + 1) * M ^ (-lam) :=
      (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by dsimp only [decayBase]; ring)
    have hstep2 :
        decayBase lam * ((2 * (m : ℝ) + 2 * lam + 1) / M) * (2 * (m : ℝ) + 1) * M ^ (-lam) ≤
        decayBase lam * 1 * (((2 * m + 1 : ℕ) : ℝ) + lam) *
          (((2 * m + 1 : ℕ) : ℝ) + lam) ^ (-lam) :=
      mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left ((div_le_one hM).mpr (by dsimp only [M]; linarith)) hB.le)
          (by push_cast; linarith) (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [M]; push_cast; linarith)
          (by linarith)) (by positivity) (by positivity)
    exact (hstep1.trans hstep2).trans_eq (by ring)

end MidpointBounds

/-! ### Section 3: Liouville normal form ODE on `(0, π)` -/

section LiouvilleODE

private def liouvilleU (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin θ) ^ lam * (normGegenbauer lam n).eval (Real.cos θ)

private def liouvilleU' (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  lam * (Real.sin θ) ^ (lam - 1) * Real.cos θ * (normGegenbauer lam n).eval (Real.cos θ) -
    (Real.sin θ) ^ (lam + 1) * (normGegenbauer lam n).derivative.eval (Real.cos θ)

private def liouvilleQ (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin θ) ^ 2

private lemma normGegenbauer_ode_cos (lam : ℝ) (n : ℕ) (θ : ℝ) :
    (Real.sin θ) ^ 2 * (normGegenbauer lam n).derivative.derivative.eval (Real.cos θ) -
      (2 * lam + 1) * Real.cos θ * (normGegenbauer lam n).derivative.eval (Real.cos θ) +
      (n : ℝ) * ((n : ℝ) + 2 * lam) * (normGegenbauer lam n).eval (Real.cos θ) = 0 := by
  have hode := congrArg (eval (Real.cos θ)) (gegenbauerPoly_ode ℝ lam n)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
  rw [normGegenbauer, derivative_C_mul, derivative_C_mul, eval_mul, eval_mul, eval_mul, eval_C]
  rw [show 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
  linear_combination ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * hode

private lemma hasDerivAt_sin_rpow {θ : ℝ} (hsin : 0 < Real.sin θ) (p : ℝ) :
    HasDerivAt (fun t ↦ (Real.sin t) ^ p) (p * (Real.sin θ) ^ (p - 1) * Real.cos θ) θ :=
  ((Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin.ne')).congr_deriv (by ring)

private lemma hasDerivAt_poly_cos (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun t ↦ P.eval (Real.cos t)) (-(P.derivative.eval (Real.cos θ) * Real.sin θ)) θ :=
  ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

private lemma hasDerivAt_liouvilleU (lam : ℝ) (n : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleU lam n) (liouvilleU' lam n θ) θ := by
  refine ((hasDerivAt_sin_rpow hsin lam).fun_mul
    (hasDerivAt_poly_cos (normGegenbauer lam n) θ)).congr_deriv ?_
  dsimp only [liouvilleU']; rw [Real.rpow_add_one hsin.ne']; ring

private lemma hasDerivAt_liouvilleU' (lam : ℝ) (n : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleU' lam n) (-(liouvilleQ lam n θ) * liouvilleU lam n θ) θ := by
  set P : ℝ[X] := normGegenbauer lam n
  have hd1 := (((hasDerivAt_sin_rpow hsin (lam - 1)).const_mul lam).fun_mul
    (Real.hasDerivAt_cos θ)).fun_mul (hasDerivAt_poly_cos P θ)
  have hd2 := (hasDerivAt_sin_rpow hsin (lam + 1)).fun_mul (hasDerivAt_poly_cos P.derivative θ)
  refine (hd1.fun_sub hd2).congr_deriv ?_
  set s : ℝ := Real.sin θ; set c : ℝ := Real.cos θ; have hs : s ≠ 0 := hsin.ne'
  have hcs : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hode : s ^ 2 * P.derivative.derivative.eval c - (2 * lam + 1) * c * P.derivative.eval c +
      (n : ℝ) * ((n : ℝ) + 2 * lam) * P.eval c = 0 := normGegenbauer_ode_cos lam n θ
  change ((lam * ((lam - 1) * s ^ (lam - 1 - 1) * c) * c + lam * s ^ (lam - 1) * -s) * P.eval c +
      lam * s ^ (lam - 1) * c * -(P.derivative.eval c * s)) -
    ((lam + 1) * s ^ (lam + 1 - 1) * c * P.derivative.eval c +
      s ^ (lam + 1) * -(P.derivative.derivative.eval c * s)) =
    -(((n : ℝ) + lam) ^ 2 - lam * (lam - 1) / s ^ 2) * (s ^ lam * P.eval c)
  rw [show lam + 1 - 1 = lam by ring, Real.rpow_add_one hs,
    show s ^ (lam - 1) = s ^ lam / s by rw [eq_div_iff hs, ← Real.rpow_add_one hs]; ring_nf,
    show s ^ (lam - 1 - 1) = s ^ lam / s ^ 2 by
      rw [eq_div_iff (pow_ne_zero 2 hs), sq, ← mul_assoc, ← Real.rpow_add_one hs,
        ← Real.rpow_add_one hs]; ring_nf]
  field_simp [hs]
  linear_combination lam * (lam - 1) * P.eval c * hcs + s ^ 2 * hode

private lemma hasDerivAt_liouvilleQ (lam : ℝ) (n : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleQ lam n)
      (2 * lam * (lam - 1) * Real.cos θ / (Real.sin θ) ^ 3) θ := by
  have hsq : HasDerivAt (fun t ↦ (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa [pow_one] using (Real.hasDerivAt_sin θ).fun_pow 2
  have hinv : HasDerivAt (fun t ↦ lam * (lam - 1) / (Real.sin t) ^ 2)
      (-(lam * (lam - 1) * (2 * Real.sin θ * Real.cos θ)) / ((Real.sin θ) ^ 2) ^ 2) θ := by
    simpa using (hasDerivAt_const θ (lam * (lam - 1))).fun_div hsq (pow_ne_zero 2 hsin.ne')
  refine ((hasDerivAt_const θ (((n : ℝ) + lam) ^ 2)).fun_sub hinv).congr_deriv ?_
  field_simp [hsin.ne']; ring

end LiouvilleODE

/-! ### Section 4: Sonin–Pólya energy monotonicity and uniform decay inequalities -/

section BernsteinSoninDecay

private lemma le_at_pi_div_two_of_hasDerivAt_nonneg {G G' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin t → HasDerivAt G (G' t) t)
    (hnonneg : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin t → 0 ≤ Real.cos t → 0 ≤ G' t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) : G θ ≤ G (Real.pi / 2) := by
  have hsub : Set.Ioc (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (0 : ℝ) Real.pi := fun t ht ↦
    ⟨ht.1, lt_of_le_of_lt ht.2 (half_lt_self Real.pi_pos)⟩
  have hhd : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), HasDerivAt G (G' t) t := fun t ht ↦
    hderiv t (hsub ht) (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2)
  exact monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
    (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hhd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hm := interior_subset ht; rw [(hhd t hm).deriv]
      exact hnonneg t hm (Real.sin_pos_of_pos_of_lt_pi (hsub hm).1 (hsub hm).2)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩))
    hθ ⟨half_pos Real.pi_pos, le_rfl⟩ hθ.2

private lemma abs_eval_cos_le_of_liouvilleU_sq_le {lam : ℝ} {n : ℕ} {θ C : ℝ} (hC : 0 ≤ C)
    (hnl : 0 < (n : ℝ) + lam) (hsin : 0 < Real.sin θ)
    (hU : (liouvilleU lam n θ) ^ 2 ≤ (C * ((n : ℝ) + lam) ^ (-lam)) ^ 2) :
    |(normGegenbauer lam n).eval (Real.cos θ)| ≤ C * (((n : ℝ) + lam) * Real.sin θ) ^ (-lam) := by
  have hu : |liouvilleU lam n θ| ≤ C * ((n : ℝ) + lam) ^ (-lam) := by
    rw [← sq_abs] at hU
    nlinarith [abs_nonneg (liouvilleU lam n θ), mul_nonneg hC (Real.rpow_nonneg hnl.le (-lam))]
  dsimp only [liouvilleU] at hu
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsin lam)] at hu
  rw [Real.mul_rpow hnl.le hsin.le, ← mul_assoc, Real.rpow_neg hsin.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hsin lam)]
  linarith [hu]

private lemma midpoint_energy_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {a : ℝ}
    (ha : a ≤ ((n : ℝ) + lam) ^ 2) :
    a * (liouvilleU lam n (Real.pi / 2)) ^ 2 + (liouvilleU' lam n (Real.pi / 2)) ^ 2 ≤
      (decayBase lam * ((n : ℝ) + lam) * ((n : ℝ) + lam) ^ (-lam)) ^ 2 := by
  have hnl : 0 < (n : ℝ) + lam := by positivity
  simp only [liouvilleU, liouvilleU', Real.sin_pi_div_two, Real.cos_pi_div_two, Real.one_rpow,
    one_mul, mul_zero, zero_mul, zero_sub, neg_sq]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [eval_zero_derivative_normGegenbauer_of_even lam hev, zero_pow two_ne_zero, add_zero]
    have h1 : a * ((normGegenbauer lam n).eval 0) ^ 2 ≤
        (((n : ℝ) + lam) * |(normGegenbauer lam n).eval 0|) ^ 2 := by
      rw [mul_pow, sq_abs]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h0 := abs_eval_zero_normGegenbauer_le hlam n; nlinarith [hnl, h0]
  · rw [eval_zero_normGegenbauer_of_odd lam hodd, zero_pow two_ne_zero, mul_zero,
      zero_add, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eval_zero_derivative_normGegenbauer_le hlam n) 2

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma abs_eval_normGegenbauer_cos_le_Ioc_le_one {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(normGegenbauer lam n).eval (Real.cos θ)| ≤
      gegenbauerDecayConst lam * (((n : ℝ) + lam) * Real.sin θ) ^ (-lam) := by
  have hnl : 0 < (n : ℝ) + lam := by positivity
  have hprod_nonpos : lam * (lam - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith)
  have hQ_ge (t : ℝ) : ((n : ℝ) + lam) ^ 2 ≤ liouvilleQ lam n t := by
    dsimp only [liouvilleQ]
    linarith [div_nonpos_of_nonpos_of_nonneg hprod_nonpos (sq_nonneg (Real.sin t))]
  have hQ_pos (t : ℝ) : 0 < liouvilleQ lam n t :=
    lt_of_lt_of_le (sq_pos_of_pos hnl) (hQ_ge t)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_lt hθ.2 (half_lt_self Real.pi_pos))
  -- Step 1: Show the Sonin energy `E = u^2 + (u')^2 / Q` is nondecreasing on `(0, π / 2]`.
  set E : ℝ → ℝ := fun t ↦
    (liouvilleU lam n t) ^ 2 + (liouvilleU' lam n t) ^ 2 / liouvilleQ lam n t
  have hE_le : (liouvilleU lam n θ) ^ 2 ≤ E (Real.pi / 2) :=
    (show (liouvilleU lam n θ) ^ 2 ≤ E θ by
      dsimp only [E]; linarith [div_nonneg (sq_nonneg (liouvilleU' lam n θ)) (hQ_pos θ).le]).trans
      (le_at_pi_div_two_of_hasDerivAt_nonneg (G := E)
        (G' := fun t ↦ -(2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) *
          (liouvilleU' lam n t) ^ 2 / (liouvilleQ lam n t) ^ 2)
        (fun t _ hs ↦ by
          have hq := (hQ_pos t).ne'
          refine (((hasDerivAt_liouvilleU lam n hs).fun_pow 2).fun_add
            (((hasDerivAt_liouvilleU' lam n hs).fun_pow 2).fun_div
              (hasDerivAt_liouvilleQ lam n hs) hq)).congr_deriv ?_
          simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hq]; ring)
        (fun t _ hs hc ↦ by
          rw [show -(2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) =
              2 * lam * (1 - lam) * Real.cos t / (Real.sin t) ^ 3 by ring]
          exact div_nonneg
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam.le)
              (sub_nonneg.mpr hlam1)) hc) (pow_nonneg hs.le 3)) (sq_nonneg _))
            (sq_nonneg (liouvilleQ lam n t))) hθ)
  -- Step 2: Bound the midpoint energy `E (π / 2)` and deduce the pointwise bound on `|P(cos θ)|`.
  have hB : 0 < decayBase lam := decayBase_pos hlam
  have hE_mid : E (Real.pi / 2) ≤ (decayBase lam * ((n : ℝ) + lam) ^ (-lam)) ^ 2 := by
    have hq_pi := hQ_ge (Real.pi / 2)
    have hmid := midpoint_energy_le hlam n (a := ((n : ℝ) + lam) ^ 2) le_rfl
    have h1 : E (Real.pi / 2) ≤
        (((n : ℝ) + lam) ^ 2 * (liouvilleU lam n (Real.pi / 2)) ^ 2 +
          (liouvilleU' lam n (Real.pi / 2)) ^ 2) / ((n : ℝ) + lam) ^ 2 := by
      rw [add_div, mul_div_cancel_left₀ _ (sq_pos_of_pos hnl).ne']; dsimp only [E]; gcongr
    refine h1.trans ((div_le_iff₀ (sq_pos_of_pos hnl)).mpr ?_)
    linarith [show (decayBase lam * ((n : ℝ) + lam) ^ (-lam)) ^ 2 * ((n : ℝ) + lam) ^ 2 =
      (decayBase lam * ((n : ℝ) + lam) * ((n : ℝ) + lam) ^ (-lam)) ^ 2 by ring]
  refine abs_eval_cos_le_of_liouvilleU_sq_le (gegenbauerDecayConst_pos hlam).le hnl hsin
    ((hE_le.trans hE_mid).trans (pow_le_pow_left₀ (by positivity) ?_ 2))
  change decayBase lam * ((n : ℝ) + lam) ^ (-lam) ≤
    Real.sqrt 2 * decayBase lam * ((n : ℝ) + lam) ^ (-lam)
  nlinarith [one_le_sqrt_two, mul_nonneg hB.le (Real.rpow_nonneg hnl.le (-lam))]

private lemma abs_eval_normGegenbauer_cos_le_Ioc_ge_one {lam : ℝ} (hlam1 : 1 ≤ lam) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(normGegenbauer lam n).eval (Real.cos θ)| ≤
      gegenbauerDecayConst lam * (((n : ℝ) + lam) * Real.sin θ) ^ (-lam) := by
  have hlam : 0 < lam := by linarith
  have hnl : 0 < (n : ℝ) + lam := by positivity
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_lt hθ.2 (half_lt_self Real.pi_pos))
  by_cases hlarge : 2 * lam * (lam - 1) ≤ ((n : ℝ) + lam) ^ 2 * (Real.sin θ) ^ 2
  · -- Step 1: In the oscillatory region, use monotonicity of the dual energy `F = Q u^2 + (u')^2`.
    set F : ℝ → ℝ := fun t ↦
      liouvilleQ lam n t * (liouvilleU lam n t) ^ 2 + (liouvilleU' lam n t) ^ 2
    have hF_le : liouvilleQ lam n θ * (liouvilleU lam n θ) ^ 2 ≤ F (Real.pi / 2) :=
      (show liouvilleQ lam n θ * (liouvilleU lam n θ) ^ 2 ≤ F θ by
        dsimp only [F]; linarith [sq_nonneg (liouvilleU' lam n θ)]).trans
        (le_at_pi_div_two_of_hasDerivAt_nonneg (G := F)
          (G' := fun t ↦ (2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) *
            (liouvilleU lam n t) ^ 2)
          (fun t _ hs ↦ by
            refine (((hasDerivAt_liouvilleQ lam n hs).fun_mul
              ((hasDerivAt_liouvilleU lam n hs).fun_pow 2)).fun_add
              ((hasDerivAt_liouvilleU' lam n hs).fun_pow 2)).congr_deriv ?_
            simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
          (fun t _ hs hc ↦ mul_nonneg
            (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam.le)
              (sub_nonneg.mpr hlam1)) hc) (pow_nonneg hs.le 3))
            (sq_nonneg (liouvilleU lam n t))) hθ)
    -- Step 2: Combine `Q(θ) ≥ (1 / 2)(n + λ)^2` with the midpoint bound on `F (π / 2)`.
    have hF_mid :
        F (Real.pi / 2) ≤ (decayBase lam * ((n : ℝ) + lam) * ((n : ℝ) + lam) ^ (-lam)) ^ 2 :=
      midpoint_energy_le hlam n <| by
        change ((n : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin (Real.pi / 2)) ^ 2 ≤
          ((n : ℝ) + lam) ^ 2
        rw [Real.sin_pi_div_two, one_pow, div_one]; nlinarith [hlam, hlam1]
    have hq_ge : (1 / 2) * ((n : ℝ) + lam) ^ 2 ≤ liouvilleQ lam n θ := by
      change (1 / 2) * ((n : ℝ) + lam) ^ 2 ≤
        ((n : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin θ) ^ 2
      linarith [(div_le_iff₀ (sq_pos_of_pos hsin)).mpr (by linarith :
        lam * (lam - 1) ≤ (1 / 2) * ((n : ℝ) + lam) ^ 2 * (Real.sin θ) ^ 2)]
    refine abs_eval_cos_le_of_liouvilleU_sq_le (gegenbauerDecayConst_pos hlam).le hnl hsin ?_
    have h1 : (1 / 2) * ((n : ℝ) + lam) ^ 2 * (liouvilleU lam n θ) ^ 2 ≤
        (decayBase lam * ((n : ℝ) + lam) * ((n : ℝ) + lam) ^ (-lam)) ^ 2 :=
      (mul_le_mul_of_nonneg_right hq_ge (sq_nonneg _)).trans (hF_le.trans hF_mid)
    change (liouvilleU lam n θ) ^ 2 ≤ (Real.sqrt 2 * decayBase lam * ((n : ℝ) + lam) ^ (-lam)) ^ 2
    rw [show (Real.sqrt 2 * decayBase lam * ((n : ℝ) + lam) ^ (-lam)) ^ 2 =
        2 * (decayBase lam * ((n : ℝ) + lam) ^ (-lam)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring]
    nlinarith [sq_pos_of_pos hnl]
  · -- Step 3: In the small-angle region, compare the uniform `[-1, 1]` bound `≤ 1` with `C_λ`.
    push Not at hlarge
    have hprod_le : ((n : ℝ) + lam) * Real.sin θ ≤ 2 * lam + 1 := by
      nlinarith [mul_pos hnl hsin,
        show (((n : ℝ) + lam) * Real.sin θ) ^ 2 ≤ (2 * lam + 1) ^ 2 by rw [mul_pow]; nlinarith]
    refine (abs_eval_normGegenbauer_le_one hlam n
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans ?_
    rw [Real.rpow_neg (mul_pos hnl hsin).le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos (mul_pos hnl hsin) lam)]
    have h1 := Real.rpow_le_rpow (mul_pos hnl hsin).le hprod_le hlam.le
    change (((n : ℝ) + lam) * Real.sin θ) ^ lam ≤ Real.sqrt 2 * decayBase lam
    nlinarith [h1, rpow_two_lam_add_one_le_decayBase hlam, one_le_sqrt_two, decayBase_pos hlam]

/-- **Bernstein–Sonin–Pólya decay inequality** for normalized classical Gegenbauer polynomials:
for every real `0 < lam`, degree `n : ℕ`, and `θ ∈ (0, π)`,
$$\left|\frac{C_n^\lambda(\cos \theta)}{C_n^\lambda(1)}\right|
  \le C_\lambda \bigl((n + \lambda) \sin \theta\bigr)^{-\lambda}.$$ -/
theorem abs_gegenbauerPoly_eval_cos_div_eval_one_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    |(gegenbauerPoly ℝ lam n).eval (Real.cos θ) / (gegenbauerPoly ℝ lam n).eval 1| ≤
      gegenbauerDecayConst lam * (((n : ℝ) + lam) * Real.sin θ) ^ (-lam) := by
  rw [← eval_normGegenbauer]
  have hIoc (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
      |(normGegenbauer lam n).eval (Real.cos t)| ≤
        gegenbauerDecayConst lam * (((n : ℝ) + lam) * Real.sin t) ^ (-lam) := by
    rcases le_or_gt lam 1 with hle1 | hgt1
    · exact abs_eval_normGegenbauer_cos_le_Ioc_le_one hlam hle1 n ht
    · exact abs_eval_normGegenbauer_cos_le_Ioc_ge_one hgt1.le n ht
  by_cases hle : θ ≤ Real.pi / 2
  · exact hIoc θ ⟨hθ.1, hle⟩
  · simpa only [Real.cos_pi_sub, eval_normGegenbauer_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, Real.sin_pi_sub] using
      hIoc (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩

/-- Closed-interval weighted trigonometric decay bound on `[0, π]`: for every `0 < lam`, `n : ℕ`,
and `θ ∈ [0, π]`,
$$\left|(\sin \theta)^\lambda \frac{C_n^\lambda(\cos \theta)}{C_n^\lambda(1)}\right|
  \le C_\lambda (n + \lambda)^{-\lambda}.$$ -/
theorem abs_sin_rpow_mul_gegenbauerPoly_eval_cos_div_eval_one_le {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    |(Real.sin θ) ^ lam * ((gegenbauerPoly ℝ lam n).eval (Real.cos θ) /
        (gegenbauerPoly ℝ lam n).eval 1)| ≤
      gegenbauerDecayConst lam * ((n : ℝ) + lam) ^ (-lam) := by
  have hC : 0 ≤ gegenbauerDecayConst lam := (gegenbauerDecayConst_pos hlam).le
  have hnl : 0 < (n : ℝ) + lam := by positivity
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · rw [Real.sin_zero, Real.zero_rpow hlam.ne', zero_mul, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg hnl.le (-lam))
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rw [Real.sin_pi, Real.zero_rpow hlam.ne', zero_mul, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg hnl.le (-lam))
    · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsin lam)]
      refine (mul_le_mul_of_nonneg_left
        (abs_gegenbauerPoly_eval_cos_div_eval_one_le hlam n ⟨hpos, hlt⟩)
        (Real.rpow_nonneg hsin.le lam)).trans_eq ?_
      have hcancel : (Real.sin θ) ^ lam * (Real.sin θ) ^ (-lam) = 1 := by
        rw [← Real.rpow_add hsin, add_neg_cancel, Real.rpow_zero]
      rw [Real.mul_rpow hnl.le hsin.le]
      linear_combination gegenbauerDecayConst lam * ((n : ℝ) + lam) ^ (-lam) * hcancel

/-- Cartesian weighted decay bound on `[-1, 1]`: for every `0 < lam`, `n : ℕ`, and `t ∈ [-1, 1]`,
$$\left|(1 - t^2)^{\lambda / 2} \frac{C_n^\lambda(t)}{C_n^\lambda(1)}\right|
  \le C_\lambda (n + \lambda)^{-\lambda}.$$ -/
theorem abs_one_sub_sq_rpow_mul_gegenbauerPoly_div_eval_one_le {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 - t ^ 2) ^ (lam / 2) * ((gegenbauerPoly ℝ lam n).eval t /
        (gegenbauerPoly ℝ lam n).eval 1)| ≤
      gegenbauerDecayConst lam * ((n : ℝ) + lam) ^ (-lam) := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsin_eq : (Real.sin (Real.arccos t)) ^ lam = (1 - t ^ 2) ^ (lam / 2) := by
    rw [Real.sin_arccos, Real.sqrt_eq_rpow, ← Real.rpow_mul h1t,
      show (1 / 2 : ℝ) * lam = lam / 2 by ring]
  simpa only [hsin_eq, Real.cos_arccos ht.1 ht.2] using
    abs_sin_rpow_mul_gegenbauerPoly_eval_cos_div_eval_one_le hlam n
      ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩

/-- Square-root variable decay bound on `[0, 1]`: for every `0 < lam`, `n : ℕ`, and `s ∈ [0, 1]`,
$$\left|s^{\lambda / 2} \frac{C_n^\lambda(\sqrt{1 - s})}{C_n^\lambda(1)}\right|
  \le C_\lambda (n + \lambda)^{-\lambda}.$$ -/
theorem abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |s ^ (lam / 2) * ((gegenbauerPoly ℝ lam n).eval (Real.sqrt (1 - s)) /
        (gegenbauerPoly ℝ lam n).eval 1)| ≤
      gegenbauerDecayConst lam * ((n : ℝ) + lam) ^ (-lam) := by
  have ht : Real.sqrt (1 - s) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg (1 - s)], Real.sqrt_le_one.mpr (by linarith [hs.1])⟩
  have hsq : 1 - (Real.sqrt (1 - s)) ^ 2 = s := by
    rw [Real.sq_sqrt (by linarith [hs.2])]; ring
  simpa only [hsq] using
    abs_one_sub_sq_rpow_mul_gegenbauerPoly_div_eval_one_le hlam n ht

/-- Degree-power `n ^ (-lam)` decay bound on `[0, 1]` for positive degrees `1 ≤ n`: for every
`0 < lam`, `1 ≤ n`, and `s ∈ [0, 1]`,
$$\left|s^{\lambda / 2} \frac{C_n^\lambda(\sqrt{1 - s})}{C_n^\lambda(1)}\right|
  \le C_\lambda n^{-\lambda}.$$ -/
theorem abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast {lam : ℝ}
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |s ^ (lam / 2) * ((gegenbauerPoly ℝ lam n).eval (Real.sqrt (1 - s)) /
        (gegenbauerPoly ℝ lam n).eval 1)| ≤
      gegenbauerDecayConst lam * (n : ℝ) ^ (-lam) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le hlam n hs).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith))
    (gegenbauerDecayConst_pos hlam).le

end BernsteinSoninDecay

/-! ### Section 5: Active non-half-integer witnesses and hypothesis sharpness -/

section WitnessesAndSharpness

/-- Active trigonometric witness in the non-half-integer regime `lam = 1 / 4`, `n = 1`,
`θ = π / 3` (outside the integer-dimension `sphericalLegendrePoly` family). -/
theorem abs_gegenbauerPoly_eval_cos_quarter_one_witness :
    |(gegenbauerPoly ℝ (1 / 4) 1).eval (Real.cos (Real.pi / 3)) /
        (gegenbauerPoly ℝ (1 / 4) 1).eval 1| ≤
      gegenbauerDecayConst (1 / 4) *
        (((1 : ℝ) + 1 / 4) * Real.sin (Real.pi / 3)) ^ (-(1 / 4 : ℝ)) := by
  simpa only [Nat.cast_one] using
    abs_gegenbauerPoly_eval_cos_div_eval_one_le (lam := 1 / 4) (by norm_num) 1
      ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩

/-- Active square-root variable witness at the non-half-integer parameter `lam = 1 / 4`,
`n = 1`, `s = 1 / 2`. -/
theorem abs_rpow_mul_gegenbauerPoly_quarter_one_half_witness :
    |(1 / 2 : ℝ) ^ ((1 / 4 : ℝ) / 2) *
        ((gegenbauerPoly ℝ (1 / 4) 1).eval (Real.sqrt (1 - 1 / 2)) /
          (gegenbauerPoly ℝ (1 / 4) 1).eval 1)| ≤
      gegenbauerDecayConst (1 / 4) * ((1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
  abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast (by norm_num) le_rfl
    ⟨by norm_num, by norm_num⟩

/-- Sharpness of `1 ≤ n` in `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast`:
at `n = 0` and `s = 1`, the left-hand side equals `1` whereas `C * (0 : ℝ) ^ (-lam) = 0` for every
`0 < lam` and `C : ℝ`. -/
theorem not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast_zero
    {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ¬ |(1 : ℝ) ^ (lam / 2) *
        ((gegenbauerPoly ℝ lam 0).eval (Real.sqrt (1 - 1)) /
          (gegenbauerPoly ℝ lam 0).eval 1)| ≤
      C * ((0 : ℕ) : ℝ) ^ (-lam) := by
  rw [Real.one_rpow, gegenbauerPoly_zero, eval_one, eval_one, div_self one_ne_zero, mul_one,
    abs_one, Nat.cast_zero, Real.zero_rpow (by linarith : -lam ≠ 0), mul_zero]
  norm_num

/-- Sharpness of `0 < lam`: at `lam = 0` and `n = 1`, the normalization denominator
`(gegenbauerPoly ℝ 0 1).eval 1` vanishes. -/
theorem eval_one_gegenbauerPoly_zero_one : (gegenbauerPoly ℝ 0 1).eval 1 = 0 := by
  simp

end WitnessesAndSharpness

end Polynomial
