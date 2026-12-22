/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Formal Polylogarithm Power Series

This module develops the formal polylogarithm power series
$\mathrm{Li}_k(X) = \sum_{n=1}^{\infty} n^{-k} X^n \in R\llbracket X \rrbracket$ and its shifted
companion $\mathrm{Li}_k(X) / X = \sum_{n=0}^{\infty} (n + 1)^{-k} X^n \in R\llbracket X \rrbracket$
for integer weights $k \in \mathbb{Z}$ over an arbitrary commutative $\mathbb{Q}$-algebra $R$.

We establish the base-case rational identities at $k = 0$, $k = 1$, and $k = -1$, the formal
differential recurrences
$X\,\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(X) = \mathrm{Li}_{k-1}(X)$,
$\theta(\mathrm{Li}_k(X)) = \mathrm{Li}_{k-1}(X)$, and
$X\,\frac{\mathrm{d}}{\mathrm{d}X} (\mathrm{Li}_k(X) / X) = \mathrm{Li}_{k-1}(X) / X -
\mathrm{Li}_k(X) / X$, the exponential substitution $X \mapsto 1 - e^{-X}$ connecting
$\mathrm{Li}_1(1 - e^{-X}) = X$ and $(\mathrm{Li}_1 / X)(1 - e^{-X}) = \frac{X}{e^X - 1} e^X$,
explicit Stirling-number and poly-Bernoulli coefficient formulas, the finite-difference moment
identity for $(\mathrm{Li}_k / X)(1 - e^{-X}) e^{x X}$, and open unit-disk convergence to
`Complex.polylog` and `TauCeti.Polylog.polylog`.

## Main definitions

* `PowerSeries.polylog`: the formal polylogarithm series
  $\mathrm{Li}_k(X) = \sum_{n=1}^{\infty} n^{-k} X^n \in R\llbracket X \rrbracket$.
* `PowerSeries.polylogDivX`: the shifted formal polylogarithm series
  $\mathrm{Li}_k(X) / X = \sum_{n=0}^{\infty} (n + 1)^{-k} X^n \in R\llbracket X \rrbracket$.

## Main results

* `PowerSeries.coeff_polylog`, `PowerSeries.constantCoeff_polylog`,
  `PowerSeries.coeff_zero_polylog`, `PowerSeries.coeff_one_polylog`, `PowerSeries.map_polylog`,
  `PowerSeries.coeff_polylogDivX`, `PowerSeries.constantCoeff_polylogDivX`,
  `PowerSeries.map_polylogDivX`, `PowerSeries.isUnit_polylogDivX`: coefficient extraction,
  base change, and invertibility of `polylog` and `polylogDivX`.
* `PowerSeries.X_mul_polylogDivX`, `PowerSeries.polylogDivX_zero`,
  `PowerSeries.one_sub_X_mul_polylogDivX_zero`, `PowerSeries.polylog_zero_mul_one_sub_X`,
  `PowerSeries.polylog_one`, `PowerSeries.derivative_polylog`,
  `PowerSeries.X_mul_derivative_polylog`, `PowerSeries.eulerTheta_polylog`,
  `PowerSeries.pow_eulerTheta_polylog`, `PowerSeries.X_mul_derivative_polylogDivX`,
  `PowerSeries.one_sub_X_sq_mul_polylog_neg_one`: core rational, logarithmic, and differential
  identities.
* `PowerSeries.constantCoeff_one_sub_evalNegHom_exp`,
  `PowerSeries.hasSubst_one_sub_evalNegHom_exp`, `PowerSeries.constantCoeff_polylogDivX_subst`,
  `PowerSeries.isUnit_polylogDivX_subst`,
  `PowerSeries.one_sub_evalNegHom_exp_mul_polylogDivX_subst`, `PowerSeries.polylogDivX_subst_zero`,
  `PowerSeries.polylog_subst_one`, `PowerSeries.polylogDivX_subst_one_mul_exp_sub_one`,
  `PowerSeries.polylogDivX_subst_one`, `PowerSeries.exp_sub_one_mul_derivative_polylog_subst`,
  `PowerSeries.exp_sub_one_mul_derivative_polylogDivX_subst`: substitution $X \mapsto 1 - e^{-X}$
  and its differential equations.
* `PowerSeries.coeff_one_sub_evalNegHom_exp_pow`, `PowerSeries.coeff_polylogDivX_subst`,
  `PowerSeries.coeff_polylogDivX_subst_natCast`,
  `PowerSeries.coeff_polylogDivX_subst_mul_rescale_exp`: Stirling, poly-Bernoulli, and binomial
  finite-difference coefficient expansions.
* `Complex.polylog_neg_nat_eq_tauCeti`, `PowerSeries.hasSum_coeff_polylog_mul_pow`,
  `PowerSeries.tsum_coeff_polylog_mul_pow`, `PowerSeries.tsum_coeff_polylog_mul_pow_neg_nat`:
  open unit-disk convergence to `Complex.polylog` and agreement with `TauCeti.Polylog.polylog`.
* `PowerSeries.polylog_one_ne_zero`, `PowerSeries.polylog_three_ne_polylog_one`,
  `PowerSeries.tsum_coeff_polylog_neg_one_half`: nontriviality, separation, and analytic
  evaluation witnesses.

## References

* M. Kaneko, *Poly-Bernoulli numbers*, J. Théor. Nombres Bordeaux **9** (1997), no. 1, 221–228
  (`doi:10.5802/jtnb.197`).
* L. Lewin, *Polylogarithms and Associated Functions*, North-Holland, New York, 1981.
* L. Comtet, *Advanced Combinatorics*, D. Reidel, Dordrecht, 1974
  (`doi:10.1007/978-94-010-2196-8`).
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997
  (`doi:10.1017/cbo9780511805967`).
* Dae San Kim, Taekyun Kim, Takao Komatsu, *Barnes' multiple Bernoulli and poly-Bernoulli
  mixed-type polynomials*, arXiv:1312.7171 (2013) (source licensed under CC BY 3.0).

## Tags

polylogarithm, formal power series, poly-Bernoulli numbers, Stirling numbers, umbral calculus
-/

public section

namespace PowerSeries

section Definitions

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal polylogarithm power series
$\mathrm{Li}_k(X) = \sum_{n=1}^{\infty} n^{-k} X^n \in R\llbracket X \rrbracket$ of integer weight
$k \in \mathbb{Z}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def polylog (k : ℤ) : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ (-k))

/-- The shifted formal polylogarithm power series
$\mathrm{Li}_k(X) / X = \sum_{n=0}^{\infty} (n + 1)^{-k} X^n \in R\llbracket X \rrbracket$ of
integer weight $k \in \mathbb{Z}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def polylogDivX (k : ℤ) : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R ((n + 1 : ℚ) ^ (-k))

variable {R}

/-- Definitional unfolding of `PowerSeries.polylog`. -/
theorem polylog_def (k : ℤ) :
    polylog R k = mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ (-k)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.polylog R k`. -/
@[simp, grind =]
theorem coeff_polylog (k : ℤ) (n : ℕ) :
    coeff n (polylog R k) = if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ (-k)) :=
  coeff_mk _ _

/-- Constant coefficient of `PowerSeries.polylog R k`. -/
@[simp, grind =]
theorem constantCoeff_polylog (k : ℤ) : constantCoeff (polylog R k) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- Degree-zero coefficient of `PowerSeries.polylog R k`. -/
@[grind =]
theorem coeff_zero_polylog (k : ℤ) : coeff 0 (polylog R k) = 0 := by
  simp

/-- Linear coefficient of `PowerSeries.polylog R k`. -/
@[grind =]
theorem coeff_one_polylog (k : ℤ) : coeff 1 (polylog R k) = 1 := by
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.polylog`. -/
@[simp]
theorem map_polylog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    map f (polylog R k) = polylog S k := by
  ext n
  simp only [coeff_map, coeff_polylog]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

/-- Definitional unfolding of `PowerSeries.polylogDivX`. -/
theorem polylogDivX_def (k : ℤ) :
    polylogDivX R k = mk fun n ↦ algebraMap ℚ R ((n + 1 : ℚ) ^ (-k)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.polylogDivX R k`. -/
@[simp, grind =]
theorem coeff_polylogDivX (k : ℤ) (n : ℕ) :
    coeff n (polylogDivX R k) = algebraMap ℚ R ((n + 1 : ℚ) ^ (-k)) :=
  coeff_mk _ _

/-- Constant coefficient of `PowerSeries.polylogDivX R k`. -/
@[simp, grind =]
theorem constantCoeff_polylogDivX (k : ℤ) : constantCoeff (polylogDivX R k) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.polylogDivX`. -/
@[simp]
theorem map_polylogDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    map f (polylogDivX R k) = polylogDivX S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- The shifted polylogarithm series `PowerSeries.polylogDivX R k` is a unit in
$R\llbracket X \rrbracket$. -/
theorem isUnit_polylogDivX (k : ℤ) : IsUnit (polylogDivX R k) :=
  isUnit_iff_constantCoeff.mpr (by simp)

end Definitions

/-! ### Core series and differential identities -/

section CoreIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factorization $X \cdot (\mathrm{Li}_k(X) / X) = \mathrm{Li}_k(X)$. -/
theorem X_mul_polylogDivX (k : ℤ) : X * polylogDivX R k = polylog R k := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- At weight $k = 0$, the shifted series $\mathrm{Li}_0(X) / X$ is the geometric series
$\sum_{n=0}^{\infty} X^n = \mathrm{mk}\, 1$. -/
theorem polylogDivX_zero : polylogDivX R 0 = mk 1 := by
  ext n
  simp

/-- At weight $k = 0$, $(1 - X) \cdot (\mathrm{Li}_0(X) / X) = 1$. -/
theorem one_sub_X_mul_polylogDivX_zero : (1 - X) * polylogDivX R 0 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [sub_mul]

/-- At weight $k = 0$, $\mathrm{Li}_0(X) \cdot (1 - X) = X$. -/
theorem polylog_zero_mul_one_sub_X : polylog R 0 * (1 - X) = X := by
  rw [← X_mul_polylogDivX 0, mul_assoc, mul_comm (polylogDivX R 0),
    one_sub_X_mul_polylogDivX_zero, mul_one]

/-- At weight $k = 1$, $\mathrm{Li}_1(X) = -\log(1 - X)$. -/
theorem polylog_one : polylog R 1 = -evalNegHom (log R) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_polylog, ite_eq_left rfl, map_neg, evalNegHom, coeff_rescale, coeff_log,
      ite_eq_left rfl, mul_zero, neg_zero]
  | succ n =>
    simp only [coeff_polylog, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, Int.reduceNeg, zpow_neg, zpow_one, map_neg, evalNegHom,
      coeff_rescale, coeff_log]
    have hpow : (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) := by simp
    rw [hpow, ← map_mul, ← map_neg]
    congr 1
    have hsign : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1 + 1) = -1 := by
      rw [← pow_add, show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [mul_div_assoc', hsign]
    ring

/-- Formal derivative identity
$\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(X) = \mathrm{Li}_{k-1}(X) / X$. -/
theorem derivative_polylog (k : ℤ) : d⁄dX (polylog R k) = polylogDivX R (k - 1) := by
  ext n
  rw [coeff_derivative, coeff_polylog, coeff_polylogDivX]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hn : (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [hn, ← map_mul]
  congr 1
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [show -(k - 1) = -k + 1 by ring, zpow_add₀ hne, zpow_one]

/-- Differential weight-shift law
$X\,\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(X) = \mathrm{Li}_{k-1}(X)$. -/
theorem X_mul_derivative_polylog (k : ℤ) : X * d⁄dX (polylog R k) = polylog R (k - 1) := by
  rw [derivative_polylog, X_mul_polylogDivX]

/-- **Euler derivative recursion**: applying `PowerSeries.eulerTheta R` lowers the integer
weight of `polylog R k` by `1`. -/
@[simp, grind =]
theorem eulerTheta_polylog (k : ℤ) :
    eulerTheta R (polylog R k) = polylog R (k - 1) := by
  rw [eulerTheta_def, X_mul_derivative_polylog]

/-- Iterated Euler derivative recursion: `θ^m(Li_k(X)) = Li_{k - m}(X)` for all `k : ℤ` and
`m : ℕ`. -/
@[simp, grind =]
theorem pow_eulerTheta_polylog (m : ℕ) (k : ℤ) :
    (eulerTheta R ^ m) (polylog R k) = polylog R (k - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, eulerTheta_polylog]
    congr 1
    push_cast
    ring

/-- Differential weight-shift law
$X\,\frac{\mathrm{d}}{\mathrm{d}X} (\mathrm{Li}_k(X) / X) = \mathrm{Li}_{k-1}(X) / X -
\mathrm{Li}_k(X) / X$. -/
theorem X_mul_derivative_polylogDivX (k : ℤ) :
    X * d⁄dX (polylogDivX R k) = polylogDivX R (k - 1) - polylogDivX R k := by
  have h := congrArg (fun f : R⟦X⟧ ↦ d⁄dX f) (X_mul_polylogDivX (R := R) k)
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
    derivative_polylog] at h
  exact eq_sub_of_add_eq h

/-- At weight $k = -1$, $(1 - X)^2 \mathrm{Li}_{-1}(X) = X$. -/
theorem one_sub_X_sq_mul_polylog_neg_one : (1 - X) ^ 2 * polylog R (-1) = X := by
  have h1 : (1 - X) * polylog R (-1) = polylog R 0 := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [sub_mul, coeff_succ_X_mul]
      | succ n =>
        simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_polylog,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Int.reduceNeg, neg_neg,
          zpow_one, zpow_zero, map_one]
        push_cast
        ring
  rw [sq, mul_assoc, h1, mul_comm, polylog_zero_mul_one_sub_X]

end CoreIdentities

/-! ### Exponential substitution $X \mapsto 1 - e^{-X}$ -/

section ExpSubstitution

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The series $1 - e^{-X}$ has zero constant coefficient. -/
theorem constantCoeff_one_sub_evalNegHom_exp :
    constantCoeff (1 - evalNegHom (exp R)) = 0 := by
  rw [map_sub, constantCoeff_one, evalNegHom, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_exp, sub_self]

/-- The series $1 - e^{-X}$ satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_one_sub_evalNegHom_exp : HasSubst (1 - evalNegHom (exp R)) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_evalNegHom_exp

/-- Constant coefficient of $(\mathrm{Li}_k / X)(1 - e^{-X})$ is $1$. -/
@[simp]
theorem constantCoeff_polylogDivX_subst (k : ℤ) :
    constantCoeff ((polylogDivX R k).subst (1 - evalNegHom (exp R))) = 1 := by
  have ha : MvPowerSeries.constantCoeff (1 - evalNegHom (exp R)) = 0 := by
    rw [← constantCoeff_eq]
    exact constantCoeff_one_sub_evalNegHom_exp
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero ha (polylogDivX R k),
    constantCoeff_polylogDivX, map_one]

/-- The substituted series $(\mathrm{Li}_k / X)(1 - e^{-X})$ is a unit in
$R\llbracket X \rrbracket$. -/
theorem isUnit_polylogDivX_subst (k : ℤ) :
    IsUnit ((polylogDivX R k).subst (1 - evalNegHom (exp R))) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Factorization
$(1 - e^{-X}) \cdot (\mathrm{Li}_k / X)(1 - e^{-X}) = \mathrm{Li}_k(1 - e^{-X})$. -/
theorem one_sub_evalNegHom_exp_mul_polylogDivX_subst (k : ℤ) :
    (1 - evalNegHom (exp R)) * (polylogDivX R k).subst (1 - evalNegHom (exp R)) =
      (polylog R k).subst (1 - evalNegHom (exp R)) := by
  have hsub := hasSubst_one_sub_evalNegHom_exp (R := R)
  calc
    (1 - evalNegHom (exp R)) * (polylogDivX R k).subst (1 - evalNegHom (exp R))
        = (X : R⟦X⟧).subst (1 - evalNegHom (exp R)) *
            (polylogDivX R k).subst (1 - evalNegHom (exp R)) := by rw [subst_X (R := R) hsub]
    _ = (X * polylogDivX R k).subst (1 - evalNegHom (exp R)) := by rw [← subst_mul hsub]
    _ = (polylog R k).subst (1 - evalNegHom (exp R)) := by rw [X_mul_polylogDivX]

/-- At weight $k = 0$, $(\mathrm{Li}_0 / X)(1 - e^{-X}) = e^X$. -/
theorem polylogDivX_subst_zero :
    (polylogDivX R 0).subst (1 - evalNegHom (exp R)) = exp R := by
  have hsub := hasSubst_one_sub_evalNegHom_exp (R := R)
  have h1 := congrArg (subst (1 - evalNegHom (exp R))) (one_sub_X_mul_polylogDivX_zero (R := R))
  rw [subst_mul hsub, subst_sub hsub, ← coe_substAlgHom hsub, map_one, coe_substAlgHom hsub,
    subst_X (R := R) hsub, sub_sub_cancel] at h1
  calc
    (polylogDivX R 0).subst (1 - evalNegHom (exp R))
        = (exp R * evalNegHom (exp R)) * (polylogDivX R 0).subst (1 - evalNegHom (exp R)) := by
          rw [exp_mul_exp_neg_eq_one, one_mul]
    _ = exp R * (evalNegHom (exp R) * (polylogDivX R 0).subst (1 - evalNegHom (exp R))) := by
          rw [mul_assoc]
    _ = exp R := by rw [h1, mul_one]

/-- At weight $k = 1$, $\mathrm{Li}_1(1 - e^{-X}) = X$. -/
theorem polylog_subst_one : (polylog R 1).subst (1 - evalNegHom (exp R)) = X := by
  have hsub := hasSubst_one_sub_evalNegHom_exp (R := R)
  have hnegX : HasSubst ((-1 : R) • (X : R⟦X⟧)) := HasSubst.smul_X' (-1)
  have hlog : (log R).subst (evalNegHom (exp R) - 1) = -X := by
    have hcomp := congrArg (subst ((-1 : R) • (X : R⟦X⟧))) (subst_log_exp_sub_one R)
    rw [subst_comp_subst_apply HasSubst.exp_sub_one hnegX, subst_sub hnegX,
      ← coe_substAlgHom hnegX, map_one, coe_substAlgHom hnegX, ← rescale_eq_subst,
      subst_X (R := R) hnegX, neg_one_smul] at hcomp
    exact hcomp
  have hneg_log : evalNegHom (log R) = (log R).subst ((-1 : R) • (X : R⟦X⟧)) :=
    rescale_eq_subst (-1) (log R)
  rw [polylog_one, ← coe_substAlgHom hsub, map_neg, coe_substAlgHom hsub, hneg_log,
    subst_comp_subst_apply hnegX hsub, subst_smul hsub, subst_X (R := R) hsub, neg_one_smul,
    neg_sub, hlog, neg_neg]

private lemma eq_of_mul_exp_sub_one_eq {a b : R⟦X⟧}
    (h : a * (exp R - 1) = b * (exp R - 1)) : a = b := by
  let q : R⟦X⟧ := mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ))
  have hxq : X * q = exp R - 1 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [q]
  have hq : IsUnit q := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [q])
  rw [← hxq, ← mul_assoc, ← mul_assoc] at h
  have hax : a * X = b * X := hq.mul_right_cancel h
  ext n
  have hn := congrArg (coeff (n + 1)) hax
  simpa using hn

/-- At weight $k = 1$, $(\mathrm{Li}_1 / X)(1 - e^{-X}) \cdot (e^X - 1) = X e^X$. -/
theorem polylogDivX_subst_one_mul_exp_sub_one :
    (polylogDivX R 1).subst (1 - evalNegHom (exp R)) * (exp R - 1) = X * exp R := by
  have hmul : exp R * (1 - evalNegHom (exp R)) = exp R - 1 := by
    rw [mul_sub, mul_one, exp_mul_exp_neg_eq_one]
  calc
    (polylogDivX R 1).subst (1 - evalNegHom (exp R)) * (exp R - 1)
        = exp R * ((1 - evalNegHom (exp R)) *
            (polylogDivX R 1).subst (1 - evalNegHom (exp R))) := by
          rw [← hmul]
          ring
    _ = X * exp R := by
          rw [one_sub_evalNegHom_exp_mul_polylogDivX_subst, polylog_subst_one, mul_comm]

/-- At weight $k = 1$, $(\mathrm{Li}_1 / X)(1 - e^{-X})$ equals the generating series
`bernoulliPowerSeries R * exp R` of the positive Bernoulli numbers. -/
theorem polylogDivX_subst_one :
    (polylogDivX R 1).subst (1 - evalNegHom (exp R)) = bernoulliPowerSeries R * exp R := by
  refine eq_of_mul_exp_sub_one_eq ?_
  rw [polylogDivX_subst_one_mul_exp_sub_one, mul_right_comm,
    bernoulliPowerSeries_mul_exp_sub_one, mul_comm]

private lemma derivative_evalNegHom_exp :
    d⁄dX (evalNegHom (exp R)) = -evalNegHom (exp R) := by
  ext n
  rw [coeff_derivative, map_neg, evalNegHom, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  have hn : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have h1 : (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) := by simp
  have h2 : (-1 : R) ^ n = algebraMap ℚ R ((-1 : ℚ) ^ n) := by simp
  rw [hn, h1, h2, ← map_mul, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma derivative_one_sub_evalNegHom_exp :
    d⁄dX (1 - evalNegHom (exp R)) = evalNegHom (exp R) := by
  rw [map_sub, derivative_one, derivative_evalNegHom_exp, zero_sub, neg_neg]

private lemma exp_sub_one_mul_evalNegHom_exp :
    (exp R - 1) * evalNegHom (exp R) = 1 - evalNegHom (exp R) := by
  rw [sub_mul, one_mul, exp_mul_exp_neg_eq_one]

/-- Differential weight-shift equation
$(e^X - 1)\,\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(1 - e^{-X}) =
\mathrm{Li}_{k-1}(1 - e^{-X})$. -/
theorem exp_sub_one_mul_derivative_polylog_subst (k : ℤ) :
    (exp R - 1) * d⁄dX ((polylog R k).subst (1 - evalNegHom (exp R))) =
      (polylog R (k - 1)).subst (1 - evalNegHom (exp R)) := by
  calc
    (exp R - 1) * d⁄dX ((polylog R k).subst (1 - evalNegHom (exp R)))
        = (exp R - 1) * evalNegHom (exp R) *
            (polylogDivX R (k - 1)).subst (1 - evalNegHom (exp R)) := by
          rw [derivative_subst hasSubst_one_sub_evalNegHom_exp, derivative_polylog,
            derivative_one_sub_evalNegHom_exp]
          ring
    _ = (polylog R (k - 1)).subst (1 - evalNegHom (exp R)) := by
          rw [exp_sub_one_mul_evalNegHom_exp, one_sub_evalNegHom_exp_mul_polylogDivX_subst]

/-- Differential weight-shift equation
$(e^X - 1)\,\frac{\mathrm{d}}{\mathrm{d}X} (\mathrm{Li}_k / X)(1 - e^{-X}) =
(\mathrm{Li}_{k-1} / X)(1 - e^{-X}) - (\mathrm{Li}_k / X)(1 - e^{-X})$. -/
theorem exp_sub_one_mul_derivative_polylogDivX_subst (k : ℤ) :
    (exp R - 1) * d⁄dX ((polylogDivX R k).subst (1 - evalNegHom (exp R))) =
      (polylogDivX R (k - 1)).subst (1 - evalNegHom (exp R)) -
        (polylogDivX R k).subst (1 - evalNegHom (exp R)) := by
  have hsub := hasSubst_one_sub_evalNegHom_exp (R := R)
  calc
    (exp R - 1) * d⁄dX ((polylogDivX R k).subst (1 - evalNegHom (exp R)))
        = (1 - evalNegHom (exp R)) *
            (d⁄dX (polylogDivX R k)).subst (1 - evalNegHom (exp R)) := by
          rw [derivative_subst hsub, derivative_one_sub_evalNegHom_exp]
          calc
            (exp R - 1) * ((d⁄dX (polylogDivX R k)).subst (1 - evalNegHom (exp R)) *
                evalNegHom (exp R))
                = ((exp R - 1) * evalNegHom (exp R)) *
                    (d⁄dX (polylogDivX R k)).subst (1 - evalNegHom (exp R)) := by ring
            _ = (1 - evalNegHom (exp R)) *
                  (d⁄dX (polylogDivX R k)).subst (1 - evalNegHom (exp R)) := by
                rw [exp_sub_one_mul_evalNegHom_exp]
    _ = (X * d⁄dX (polylogDivX R k)).subst (1 - evalNegHom (exp R)) := by
          rw [subst_mul hsub, subst_X (R := R) hsub]
    _ = (polylogDivX R (k - 1)).subst (1 - evalNegHom (exp R)) -
          (polylogDivX R k).subst (1 - evalNegHom (exp R)) := by
          rw [X_mul_derivative_polylogDivX, subst_sub hsub]

end ExpSubstitution

/-! ### Stirling, poly-Bernoulli, and binomial finite-difference coefficient formulas -/

section CoefficientExpansions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficient formula
$[X^n] (1 - e^{-X})^m = (-1)^{n-m} \frac{m!}{n!} \genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem coeff_one_sub_evalNegHom_exp_pow (m n : ℕ) :
    coeff n ((1 - evalNegHom (exp R)) ^ m) =
      algebraMap ℚ R ((-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ)) := by
  have hpow : (1 - evalNegHom (exp R)) ^ m =
      C ((-1 : R) ^ m) * evalNegHom ((exp R - 1) ^ m) := by
    have hC : C ((-1 : R) ^ m) = (-1 : R⟦X⟧) ^ m := by simp
    rw [hC, map_pow, map_sub, map_one, ← mul_pow, mul_sub, mul_one]
    ring
  rw [hpow, exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_C_mul, evalNegHom,
    coeff_rescale, coeff_smul, smul_eq_mul, coeff_stirlingSecondPow]
  have hnegm : (-1 : R) ^ m = algebraMap ℚ R ((-1 : ℚ) ^ m) := by simp
  have hnegn : (-1 : R) ^ n = algebraMap ℚ R ((-1 : ℚ) ^ n) := by simp
  have hm : (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) := by simp
  rw [hnegm, hm, hnegn, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rcases lt_or_ge n m with hlt | hge
  · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  · have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - m) := by
      calc
        (-1 : ℚ) ^ m * (-1 : ℚ) ^ n
            = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m + (n - m)) := by rw [Nat.add_sub_cancel' hge]
        _ = ((-1 : ℚ) * (-1 : ℚ)) ^ m * (-1 : ℚ) ^ (n - m) := by
              rw [pow_add, ← mul_assoc, ← mul_pow]
        _ = (-1 : ℚ) ^ (n - m) := by norm_num
    calc
      (-1 : ℚ) ^ m * ((-1 : ℚ) ^ n * ((m.factorial : ℚ) *
          ((Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ))))
          = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ n) * (m.factorial : ℚ) *
              (Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ) := by ring
      _ = (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
            (Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ) := by rw [hsign]

private lemma coeff_polylogDivX_subst_eq_sum (k : ℤ) {l n : ℕ} (hl : l ≤ n) :
    coeff l ((polylogDivX R k).subst (1 - evalNegHom (exp R))) =
      ∑ m ∈ Finset.range (n + 1),
        coeff m (polylogDivX R k) * coeff l ((1 - evalNegHom (exp R)) ^ m) := by
  rw [coeff_subst' hasSubst_one_sub_evalNegHom_exp]
  have hsupp :
      (Function.support fun d ↦
        coeff d (polylogDivX R k) • coeff l ((1 - evalNegHom (exp R)) ^ d)) ⊆
        Finset.range (n + 1) := by
    intro d hd
    rw [Function.mem_support, smul_eq_mul] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    have hlt : l < d := by omega
    apply hd
    rw [coeff_one_sub_evalNegHom_exp_pow, Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun m _ ↦ smul_eq_mul _ _

/-- Stirling expansion for the coefficients of $(\mathrm{Li}_k / X)(1 - e^{-X})$. -/
theorem coeff_polylogDivX_subst (k : ℤ) (n : ℕ) :
    coeff n ((polylogDivX R k).subst (1 - evalNegHom (exp R))) =
      algebraMap ℚ R ((∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) *
          (m + 1 : ℚ) ^ (-k)) / (n.factorial : ℚ)) := by
  rw [coeff_polylogDivX_subst_eq_sum k (le_refl n), Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_polylogDivX, coeff_one_sub_evalNegHom_exp_pow, ← map_mul]
  congr 1
  ring

/-- Poly-Bernoulli specialization: for $k \in \mathbb{N}$,
$[X^n] (\mathrm{Li}_k / X)(1 - e^{-X}) = B_n^{(k)} / n!$. -/
theorem coeff_polylogDivX_subst_natCast (k n : ℕ) :
    coeff n ((polylogDivX R (k : ℤ)).subst (1 - evalNegHom (exp R))) =
      algebraMap ℚ R (Bernoulli.polyBernoulli k n / (n.factorial : ℚ)) := by
  rw [coeff_polylogDivX_subst, Bernoulli.polyBernoulli_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

private lemma coeff_one_sub_evalNegHom_exp_pow_mul_rescale_exp (m : ℕ) (x : R) (n : ℕ) :
    (n.factorial : R) * coeff n ((1 - evalNegHom (exp R)) ^ m * rescale x (exp R)) =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R) * (x - (j : R)) ^ n := by
  have hbin : (1 - evalNegHom (exp R)) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        C ((-1 : R) ^ j * (m.choose j : R)) * rescale (-(j : R)) (exp R) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_j : evalNegHom (exp R) ^ j = rescale (-(j : R)) (exp R) := by
      rw [evalNegHom, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, mul_neg_one]
    have hC : C ((-1 : R) ^ j * (m.choose j : R)) = (-1 : R⟦X⟧) ^ j * (m.choose j : R⟦X⟧) := by
      simp
    rw [one_pow, mul_one, neg_pow, hexp_j, mul_right_comm, ← hC]
  rw [hbin, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, exp_mul_exp_eq_exp_add, coeff_C_mul, coeff_rescale, coeff_exp]
  have hcancel : (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  calc
    (n.factorial : R) *
        ((-1 : R) ^ j * (m.choose j : R) *
          ((-(j : R) + x) ^ n * algebraMap ℚ R (1 / (n.factorial : ℚ))))
        = (-1 : R) ^ j * (m.choose j : R) * (x - (j : R)) ^ n *
            ((n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) := by
          rw [neg_add_eq_sub]
          ring
    _ = (-1 : R) ^ j * (m.choose j : R) * (x - (j : R)) ^ n := by rw [hcancel, mul_one]

/-- Binomial finite-difference moment identity for $(\mathrm{Li}_k / X)(1 - e^{-X}) e^{x X}$:
$n!\, [X^n] \bigl((\mathrm{Li}_k / X)(1 - e^{-X}) e^{x X}\bigr) =
\sum_{m=0}^{n} (m + 1)^{-k} \sum_{j=0}^{m} (-1)^j \binom{m}{j} (x - j)^n$. -/
theorem coeff_polylogDivX_subst_mul_rescale_exp (k : ℤ) (x : R) (n : ℕ) :
    (n.factorial : R) * coeff n ((polylogDivX R k).subst (1 - evalNegHom (exp R)) *
        rescale x (exp R)) =
      ∑ m ∈ Finset.range (n + 1), algebraMap ℚ R ((m + 1 : ℚ) ^ (-k)) *
        ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R) * (x - (j : R)) ^ n := by
  let P : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1),
    C (coeff m (polylogDivX R k)) * (1 - evalNegHom (exp R)) ^ m
  have hcoeff_eq : ∀ l ≤ n,
      coeff l ((polylogDivX R k).subst (1 - evalNegHom (exp R))) = coeff l P := by
    intro l hl
    rw [coeff_polylogDivX_subst_eq_sum k hl]
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ (coeff_C_mul _ _ _).symm
  have hmul_eq : coeff n ((polylogDivX R k).subst (1 - evalNegHom (exp R)) * rescale x (exp R)) =
      coeff n (P * rescale x (exp R)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hcoeff_eq p.1 (Nat.le_of_add_right_le (Finset.mem_antidiagonal.mp hp).le)]
  rw [hmul_eq]
  dsimp only [P]
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc, coeff_C_mul, ← coeff_polylogDivX (R := R) k m, mul_left_comm,
    coeff_one_sub_evalNegHom_exp_pow_mul_rescale_exp]

end CoefficientExpansions

end PowerSeries

/-! ### Open unit-disk convergence to `Complex.polylog` and `TauCeti.Polylog.polylog` -/

namespace Complex

open scoped Topology

/-- For every nonpositive integer weight `-r` (`r : ℕ`) and every `w : ℂ` with `‖w‖ < 1`,
`Complex.polylog (-(r : ℤ)) w` agrees with `TauCeti.Polylog.polylog (-(r : ℤ)) w`. -/
theorem polylog_neg_nat_eq_tauCeti (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.polylog ((-(r : ℤ) : ℤ) : ℂ) w = TauCeti.Polylog.polylog (-(r : ℤ)) w := by
  induction r generalizing w with
  | zero => simpa using Complex.polylog_zero_weight_eq_tauCeti hw
  | succ r ih =>
    have hball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hev : (fun z ↦ Complex.polylog ((-(r : ℤ) : ℤ) : ℂ) z) =ᶠ[𝓝 w]
        TauCeti.Polylog.polylog (-(r : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hstep : ((-(r : ℤ) : ℤ) : ℂ) - 1 = ((-((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [← hstep, ← Complex.mul_deriv_polylog ((-(r : ℤ) : ℤ) : ℂ) hw, hev.deriv_eq,
      TauCeti.Polylog.polylog_neg_nat_succ]

end Complex

namespace PowerSeries

section ComplexUnitDisk

/-- On the open unit disk `‖w‖ < 1`, the power series `∑_{n ≥ 0} [X^n](Li_k(X)) w^n` sums to
`Complex.polylog k w` for every integer weight `k : ℤ`. -/
theorem hasSum_coeff_polylog_mul_pow (k : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ coeff n (polylog ℂ k) * w ^ n) (Complex.polylog k w) := by
  have hsucc := Complex.hasSum_polylog (k : ℂ) hw
  have hcong : (fun n : ℕ ↦ coeff (n + 1) (polylog ℂ k) * w ^ (n + 1)) =
      fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ (k : ℂ)) := by
    ext n
    rw [coeff_polylog, ite_eq_right (Nat.succ_ne_zero n)]
    have hcast : (algebraMap ℚ ℂ) (((n + 1 : ℕ) : ℚ) ^ (-k)) =
        (((n + 1 : ℕ) : ℂ) ^ (-k)) := by
      simp
    rw [hcast, ← Complex.cpow_intCast, Int.cast_neg, Complex.cpow_neg, mul_comm,
      ← div_eq_mul_inv]
    push_cast
    rfl
  have hshift : HasSum (fun n : ℕ ↦ coeff (n + 1) (polylog ℂ k) * w ^ (n + 1))
      (Complex.polylog k w) := hcong ▸ hsucc
  have h0 : coeff 0 (polylog ℂ k) * w ^ 0 = 0 := by simp
  simpa [h0] using (hasSum_nat_add_iff' 1).mp (by simpa [add_zero] using hshift)

/-- On the open unit disk `‖w‖ < 1`, the `tsum` of `polylog ℂ k` evaluated at `w` equals
`Complex.polylog k w`. -/
theorem tsum_coeff_polylog_mul_pow (k : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (polylog ℂ k) * w ^ n = Complex.polylog k w :=
  (hasSum_coeff_polylog_mul_pow k hw).tsum_eq

/-- On the open unit disk `‖w‖ < 1`, evaluating `polylog ℂ (-r)` (`r : ℕ`) recovers the
principal integer-weight polylogarithm `TauCeti.Polylog.polylog (-r) w`. -/
theorem tsum_coeff_polylog_mul_pow_neg_nat (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (polylog ℂ (-(r : ℤ))) * w ^ n =
      TauCeti.Polylog.polylog (-(r : ℤ)) w :=
  (tsum_coeff_polylog_mul_pow (-(r : ℤ)) hw).trans
    (Complex.polylog_neg_nat_eq_tauCeti r hw)

end ComplexUnitDisk

section Witnesses

/-- Non-vacuity witness: over any nontrivial `ℚ`-algebra `R`, `Li_1(X) ≠ 0`. -/
theorem polylog_one_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    polylog R 1 ≠ 0 := fun h ↦ by
  have h1 := congrArg (coeff 1) h
  simp at h1

/-- Separation witness: over any nontrivial `ℚ`-algebra `R`, `Li_3(X) ≠ Li_1(X)` (distinguished at
degree `2`). -/
theorem polylog_three_ne_polylog_one (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    polylog R 3 ≠ polylog R 1 := fun h ↦ by
  have h2 := congrArg (coeff 2) h
  simp only [coeff_polylog, OfNat.ofNat_ne_zero, ↓reduceIte] at h2
  have hq0 : (2 : ℚ) ^ (-3 : ℤ) = (2 : ℚ) ^ (-1 : ℤ) :=
    (algebraMap ℚ R).injective (by simpa using h2)
  norm_num at hq0

/-- Analytic benchmark witness: evaluating `polylog ℂ (-1)` at `w = 1 / 2` yields `2`. -/
theorem tsum_coeff_polylog_neg_one_half :
    ∑' n : ℕ, coeff n (polylog ℂ (-1)) * (1 / 2 : ℂ) ^ n = 2 := by
  rw [tsum_coeff_polylog_mul_pow (-1) (by norm_num)]
  simpa using Complex.polylog_neg_one_half

end Witnesses

end PowerSeries
