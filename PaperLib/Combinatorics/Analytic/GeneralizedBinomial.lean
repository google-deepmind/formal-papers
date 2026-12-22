module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.WellKnown

import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Generalized Binomial Generating Series and Harmonic Generating Series

This module develops formal power series identities governing central $m$-binomial coefficients
$\binom{mk}{k}$, their reciprocally weighted logarithmic generating series
$\sum_{k \ge 1} \frac{1}{k} \binom{mk}{k} X^k$, and the ordinary generating series of the harmonic
numbers $H_n = \sum_{j=1}^n \frac{1}{j}$ under standard Lean axioms (Graham, Knuth, and Patashnik,
*Concrete Mathematics*, 2nd ed., 1994, §5.4 pp. 200–204 eq. (5.61) and §7.3).

Using Lagrange–Bürmann inversion on the Raney $m$-Fuss–Catalan series
$\mathcal{B}_m(X) = 1 + X \mathcal{B}_m(X)^m$, we prove Lambert's logarithmic identity
$\sum_{k \ge 1} \frac{1}{k} \binom{mk}{k} X^k = m \log \mathcal{B}_m(X)$ over any commutative
$\mathbb{Q}$-algebra, deduce the division-free rational generating identity
$\bigl(\sum_{k \ge 0} \binom{mk}{k} X^k\bigr)\bigl((1 - m)\mathcal{B}_m(X) + m\bigr) =
\mathcal{B}_m(X)$ over any commutative ring via universal transfer from $\mathbb{Q}$ through
$\mathbb{Z}$, and establish $\sum_{n \ge 0} H_n X^n = -(1 - X)^{-1} \log(1 - X)$.

## Main declarations

- `PowerSeries.centralMulBinomSeries`: the central $m$-binomial generating series
  $\sum_{k=0}^\infty \binom{mk}{k} X^k \in R\llbracket X \rrbracket$.
- `PowerSeries.logMulBinomSeries`,
  `PowerSeries.logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries`,
  `PowerSeries.subst_logMulBinomSeries`, `PowerSeries.X_mul_derivative_logMulBinomSeries`:
  the logarithmic $m$-binomial series, Lambert's logarithmic Fuss–Catalan identity, and its
  differential bridge to `centralMulBinomSeries`.
- `PowerSeries.isUnit_raneyCatalan_denom`,
  `PowerSeries.centralMulBinomSeries_mul_raneyCatalan_denom`,
  `PowerSeries.centralMulBinomSeries_eq_mul_inv_raneyCatalan_denom`,
  `PowerSeries.centralMulBinomSeries_eq_div_raneyCatalan`:
  invertibility of $(1 - m)\mathcal{B}_m(X) + m$ and closed formulas over rings and fields.
- `PowerSeries.harmonicSeries`, `PowerSeries.one_sub_X_mul_harmonicSeries`,
  `PowerSeries.harmonicSeries_eq_neg_invOneSub_mul_logOf`,
  `PowerSeries.harmonicSeries_eq_neg_inv_one_sub_mul_logOf`:
  the harmonic generating series $\sum_{n=0}^\infty H_n X^n$ and its closed logarithmic forms.

## References

* Helmut Prodinger, *The generating function of A348410 in OEIS using the diagonal method and
  another sequence (A001008) from OEIS*, arXiv:2605.21255 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped PowerSeries

namespace PowerSeries

/-! ### Central $m$-binomial generating series -/

section CentralMulBinom

/-- The central $m$-binomial generating series
$F_m(X) := \sum_{k=0}^\infty \binom{mk}{k} X^k \in R\llbracket X \rrbracket$ over $R$. -/
def centralMulBinomSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (fun k ↦ ((m * k).choose k : R))

/-- Explicit unfolding formula for `PowerSeries.centralMulBinomSeries`. -/
theorem centralMulBinomSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    centralMulBinomSeries R m = PowerSeries.mk (fun k ↦ ((m * k).choose k : R)) := by rfl

/-- The $k$-th coefficient of `centralMulBinomSeries R m` is $\binom{mk}{k}$ cast to $R$. -/
@[simp, grind =]
theorem coeff_centralMulBinomSeries (R : Type*) [Semiring R] (m k : ℕ) :
    coeff k (centralMulBinomSeries R m) = ((m * k).choose k : R) := by exact coeff_mk k _

/-- The constant coefficient of `centralMulBinomSeries R m` is `1`. -/
@[simp, grind =]
theorem constantCoeff_centralMulBinomSeries (R : Type*) [Semiring R] (m : ℕ) :
    constantCoeff (centralMulBinomSeries R m) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The linear coefficient $[X^1] F_m(X)$ of `centralMulBinomSeries R m` equals $m$ in $R$. -/
theorem coeff_one_centralMulBinomSeries (R : Type*) [Semiring R] (m : ℕ) :
    coeff 1 (centralMulBinomSeries R m) = (m : R) := by simp

/-- Applying a semiring homomorphism to coefficients preserves `centralMulBinomSeries`. -/
@[simp]
theorem map_centralMulBinomSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    (centralMulBinomSeries R m).map f = centralMulBinomSeries S m := by ext k; simp

/-- At $m = 0$, the central $0$-binomial generating series equals $1$. -/
@[simp]
theorem centralMulBinomSeries_zero (R : Type*) [Semiring R] :
    centralMulBinomSeries R 0 = 1 := by ext (_ | k) <;> simp

/-- At $m = 1$, the central $1$-binomial generating series equals $(1 - X)^{-1}$. -/
@[simp]
theorem centralMulBinomSeries_one (R : Type*) [CommRing R] :
    centralMulBinomSeries R 1 = (invOneSubPow R 1 : R⟦X⟧) := by
  ext k
  rw [coeff_centralMulBinomSeries, one_mul, Nat.choose_self, Nat.cast_one,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, zero_add, Nat.choose_zero_right,
    Nat.cast_one]

end CentralMulBinom

/-! ### Logarithmic $m$-binomial series and Lambert's identity -/

section LogMulBinom

private theorem coeff_one_add_X_pow {R : Type*} [CommRing R] (N k : ℕ) :
    coeff k ((1 + X : R⟦X⟧) ^ N) = (N.choose k : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]

private theorem mul_choose_mul_succ_sub_one (m n : ℕ) :
    m * (m * (n + 1) - 1).choose n = (m * (n + 1)).choose (n + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.succ_pos n)
    have hsucc : m * (n + 1) - 1 + 1 = m * (n + 1) := Nat.sub_add_cancel hpos
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    calc
      m * (m * (n + 1) - 1).choose n * (n + 1)
        = (m * (n + 1) - 1 + 1) * (m * (n + 1) - 1).choose n := by rw [hsucc]; ring
      _ = (m * (n + 1)).choose (n + 1) * (n + 1) := by rw [Nat.add_one_mul_choose_eq, hsucc]

private theorem map_logOf_of_constantCoeff_eq_one {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) {p : R⟦X⟧} (hp : constantCoeff p = 1) :
    (logOf p).map f = logOf (p.map f) := by
  have hp0 : HasSubst (p - 1) := .of_constantCoeff_zero' (by simp [hp])
  rw [logOf_eq, logOf_eq, PowerSeries.map, map_subst hp0, ← PowerSeries.map, map_log, map_sub,
    map_one]

private theorem subst_logOf_of_constantCoeff_eq_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {p u : R⟦X⟧} (hp : constantCoeff p = 1) (hu : HasSubst u) :
    (logOf p).subst u = logOf (p.subst u) := by
  have hp0 : HasSubst (p - 1) := .of_constantCoeff_zero' (by simp [hp])
  have hsub : (p - 1).subst u = p.subst u - 1 := by
    rw [← coe_substAlgHom hu, map_sub, map_one, coe_substAlgHom]
  rw [logOf_eq, logOf_eq, subst_comp_subst_apply hp0 hu, hsub]

private theorem constantCoeff_map_raneyCatalanSeries {R : Type*} [Semiring R] (m : ℕ) :
    constantCoeff ((raneyCatalanSeries m).map (Nat.castRingHom R)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_raneyCatalanSeries,
    Nat.raneyCatalan_zero_right, map_one]

/-- The logarithmic $m$-binomial generating series
$L_m(X) := \sum_{k=1}^\infty \frac{1}{k}\binom{mk}{k} X^k \in R\llbracket X \rrbracket$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (((m * k).choose k : ℚ) / (k : ℚ))

/-- Explicit unfolding formula for `PowerSeries.logMulBinomSeries`. -/
theorem logMulBinomSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    logMulBinomSeries R m =
      PowerSeries.mk fun k ↦
        if k = 0 then 0 else algebraMap ℚ R (((m * k).choose k : ℚ) / (k : ℚ)) := by rfl

/-- Coefficient formula for `logMulBinomSeries R m`. -/
@[simp, grind =]
theorem coeff_logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m k : ℕ) :
    coeff k (logMulBinomSeries R m) =
      if k = 0 then 0 else algebraMap ℚ R (((m * k).choose k : ℚ) / (k : ℚ)) := by
  exact coeff_mk k _

/-- The constant coefficient of `logMulBinomSeries R m` is `0`. -/
@[simp, grind =]
theorem constantCoeff_logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    constantCoeff (logMulBinomSeries R m) = 0 := by simp [← coeff_zero_eq_constantCoeff_apply]

/-- Positive-degree coefficient $[X^{n+1}] L_m(X) = \frac{1}{n+1}\binom{m(n+1)}{n+1}$. -/
theorem coeff_succ_logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    coeff (n + 1) (logMulBinomSeries R m) =
      algebraMap ℚ R (((m * (n + 1)).choose (n + 1) : ℚ) / ((n + 1 : ℕ) : ℚ)) := by simp

/-- Applying a ring homomorphism between commutative $\mathbb{Q}$-algebras preserves
`logMulBinomSeries`. -/
@[simp]
theorem map_logMulBinomSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (m : ℕ) :
    (logMulBinomSeries R m).map f = logMulBinomSeries S m := by
  ext (_ | n) <;> simp [RingHom.map_rat_algebraMap]

/-- At $m = 0$, the logarithmic $0$-binomial series vanishes identically. -/
@[simp]
theorem logMulBinomSeries_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    logMulBinomSeries R 0 = 0 := by ext (_ | n) <;> simp

private theorem logMulBinomSeries_rat_eq (m : ℕ) :
    logMulBinomSeries ℚ m = m • logOf ((raneyCatalanSeries m).map (Nat.castRingHom ℚ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · let φ : ℚ⟦X⟧ := (1 + X) ^ m
    have hφ : IsUnit (constantCoeff φ) := by simp [φ]
    let T : ℚ⟦X⟧ := lagrangeSeries φ hφ
    have hTs : HasSubst T := hasSubst_lagrangeSeries φ hφ
    let B : ℚ⟦X⟧ := (raneyCatalanSeries m).map (Nat.castRingHom ℚ)
    have hB_eq : 1 + T = B := by
      refine (eq_map_raneyCatalanSeries_iff m).mpr ?_
      have hsubst : φ.subst T = (1 + T) ^ m := by
        rw [← coe_substAlgHom hTs, map_pow, map_add, map_one, coe_substAlgHom, subst_X hTs]
      rw [← hsubst, ← lagrangeSeries_eq_X_mul_subst φ hφ]
    have hB_sub : B - 1 = T := by linear_combination -hB_eq
    have hlog : logOf B = (log ℚ).subst T := by rw [logOf_eq, hB_sub]
    ext (_ | n)
    · rw [coeff_logMulBinomSeries, ite_eq_left rfl, map_nsmul, coeff_zero_eq_constantCoeff,
        constantCoeff_logOf (constantCoeff_map_raneyCatalanSeries m), smul_zero]
    · rw [coeff_succ_logMulBinomSeries, Algebra.algebraMap_self, RingHom.id_apply, map_nsmul,
        hlog, coeff_succ_subst_lagrangeSeries φ (log ℚ) hφ n, Algebra.algebraMap_self,
        RingHom.id_apply]
      have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.succ_pos n)
      have hpow : d⁄dX (log ℚ) * φ ^ (n + 1) = (1 + X) ^ (m * (n + 1) - 1) := by
        have hsplit : (1 + X : ℚ⟦X⟧) ^ (m * (n + 1)) =
            (1 + X) * (1 + X) ^ (m * (n + 1) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [← pow_mul, hsplit, ← mul_assoc, derivative_log_mul_one_add_X, one_mul]
      rw [hpow, coeff_one_add_X_pow, nsmul_eq_mul]
      have hchoose : (m : ℚ) * ((m * (n + 1) - 1).choose n : ℚ) =
          ((m * (n + 1)).choose (n + 1) : ℚ) := by
        exact_mod_cast mul_choose_mul_succ_sub_one m n
      calc
        ((m * (n + 1)).choose (n + 1) : ℚ) / ((n + 1 : ℕ) : ℚ)
          = ((m : ℚ) * ((m * (n + 1) - 1).choose n : ℚ)) / ((n + 1 : ℕ) : ℚ) := by rw [hchoose]
        _ = (m : ℚ) * (1 / (n + 1 : ℚ) * ((m * (n + 1) - 1).choose n : ℚ)) := by push_cast; ring

/-- **Lambert's logarithmic binomial identity (`ℕ`-action form).** Over any commutative
$\mathbb{Q}$-algebra $R$ and $m \in \mathbb{N}$,
$\sum_{k=1}^\infty \frac{1}{k}\binom{mk}{k} X^k = m \log \mathcal{B}_m(X)$. -/
theorem logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) :
    logMulBinomSeries R m = m • logOf ((raneyCatalanSeries m).map (Nat.castRingHom R)) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ R)) (logMulBinomSeries_rat_eq m)
  have hB : (((raneyCatalanSeries m).map (Nat.castRingHom ℚ)).map (algebraMap ℚ R)) =
      (raneyCatalanSeries m).map (Nat.castRingHom R) := by ext k; simp
  rw [map_logMulBinomSeries, map_nsmul,
    map_logOf_of_constantCoeff_eq_one (algebraMap ℚ R) (constantCoeff_map_raneyCatalanSeries m),
    hB] at h
  exact h

/-- **Lambert's logarithmic binomial identity ($R$-scalar action form).** -/
theorem logMulBinomSeries_eq_smul_logOf_raneyCatalanSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) :
    logMulBinomSeries R m = (m : R) • logOf ((raneyCatalanSeries m).map (Nat.castRingHom R)) := by
  rw [logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries, Nat.cast_smul_eq_nsmul]

/-- **Lambert's logarithmic binomial identity (product form).** -/
theorem logMulBinomSeries_eq_mul_logOf_raneyCatalanSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) :
    logMulBinomSeries R m =
      (m : R⟦X⟧) * logOf ((raneyCatalanSeries m).map (Nat.castRingHom R)) := by
  rw [logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries, nsmul_eq_mul]

/-- **Parameterized Lambert logarithmic binomial identity.** Substituting any $u \in
R\llbracket X \rrbracket$ satisfying `HasSubst u` into `logMulBinomSeries R m` gives
$m \log \mathcal{B}_m(u)$. -/
theorem subst_logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) {u : R⟦X⟧}
    (hu : HasSubst u) :
    (logMulBinomSeries R m).subst u =
      m • logOf (((raneyCatalanSeries m).map (Nat.castRingHom R)).subst u) := by
  rw [logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries, ← coe_substAlgHom hu, map_nsmul,
    coe_substAlgHom,
    subst_logOf_of_constantCoeff_eq_one (constantCoeff_map_raneyCatalanSeries m) hu]

/-- **Differential bridge from `logMulBinomSeries` to `centralMulBinomSeries`.** Over any
commutative $\mathbb{Q}$-algebra $R$ and $m \in \mathbb{N}$,
$X \cdot \frac{d}{dX} L_m(X) = F_m(X) - 1$. -/
theorem X_mul_derivative_logMulBinomSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    X * d⁄dX (logMulBinomSeries R m) = centralMulBinomSeries R m - 1 := by
  ext (_ | n)
  · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, map_sub,
      constantCoeff_centralMulBinomSeries, map_one, sub_self]
  · have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcast : (n : R) + 1 = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by simp
    rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_logMulBinomSeries, hcast, ← map_mul,
      div_mul_cancel₀ _ hn_ne, map_natCast, map_sub, coeff_centralMulBinomSeries, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero]

/-- At $m = 1$, the logarithmic $1$-binomial series equals $-\log(1 - X)$. -/
@[simp]
theorem logMulBinomSeries_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    logMulBinomSeries R 1 = -logOf (1 - X) := by
  have h1 : (1 - C (1 : R) * X : R⟦X⟧) = 1 - X := by simp
  ext (_ | n)
  · rw [coeff_logMulBinomSeries, ite_eq_left rfl, map_neg, coeff_zero_eq_constantCoeff,
      constantCoeff_logOf (by simp), neg_zero]
  · rw [coeff_succ_logMulBinomSeries, one_mul, Nat.choose_self, Nat.cast_one, map_neg, ← h1,
      logOf_one_sub_C_mul_X, coeff_mk, one_pow, Algebra.smul_def, mul_neg, mul_one, neg_neg,
      one_div]

end LogMulBinom

/-! ### Closed generating identity for central $m$-binomial coefficients -/

section ClosedRationalIdentity

private theorem self_mul_derivative_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    f * d⁄dX (f ^ m) = (m : R⟦X⟧) * f ^ m * d⁄dX f := by
  cases m with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.add_sub_cancel]
    calc
      f * (↑(k + 1) * f ^ k * d⁄dX f) = ↑(k + 1) * (f * f ^ k) * d⁄dX f := by ring
      _ = ↑(k + 1) * f ^ (k + 1) * d⁄dX f := by rw [← pow_succ']

private theorem centralMulBinomSeries_mul_raneyCatalan_denom_rat (m : ℕ) :
    centralMulBinomSeries ℚ m *
        (((1 : ℚ) - (m : ℚ)) • (raneyCatalanSeries m).map (Nat.castRingHom ℚ) + C (m : ℚ)) =
      (raneyCatalanSeries m).map (Nat.castRingHom ℚ) := by
  let B : ℚ⟦X⟧ := (raneyCatalanSeries m).map (Nat.castRingHom ℚ)
  let D : ℚ⟦X⟧ := ((1 : ℚ) - (m : ℚ)) • B + C (m : ℚ)
  have hB0 : constantCoeff B = 1 := constantCoeff_map_raneyCatalanSeries m
  have hBu : IsUnit B := isUnit_iff_constantCoeff.mpr (hB0 ▸ isUnit_one)
  have hBeq : B = 1 + X * B ^ m := (eq_map_raneyCatalanSeries_iff m).mp rfl
  have hXB : X * B ^ m = B - 1 := by linear_combination -hBeq
  have hD_eq : D = (1 - (m : ℚ⟦X⟧)) * B + (m : ℚ⟦X⟧) := by simp [D, smul_eq_C_mul]
  have hderivB : d⁄dX B = B ^ m + X * d⁄dX (B ^ m) := by
    conv_lhs => rw [hBeq]
    rw [map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X, smul_eq_mul,
      smul_eq_mul, mul_one, add_comm]
  have hB_deriv : D * d⁄dX B = B ^ (m + 1) := by
    have hmul : B * d⁄dX B = B ^ (m + 1) + (m : ℚ⟦X⟧) * (B - 1) * d⁄dX B := by
      calc
        B * d⁄dX B = B * (B ^ m + X * d⁄dX (B ^ m)) := by rw [hderivB]
        _ = B * B ^ m + X * (B * d⁄dX (B ^ m)) := by ring
        _ = B ^ (m + 1) + X * ((m : ℚ⟦X⟧) * B ^ m * d⁄dX B) := by
          rw [← pow_succ', self_mul_derivative_pow]
        _ = B ^ (m + 1) + (m : ℚ⟦X⟧) * (X * B ^ m) * d⁄dX B := by ring
        _ = B ^ (m + 1) + (m : ℚ⟦X⟧) * (B - 1) * d⁄dX B := by rw [hXB]
    rw [hD_eq]; linear_combination hmul
  have hlogDeriv : d⁄dX (logOf B) * B = d⁄dX B := by rw [← logDeriv_def, logDeriv_mul B hB0]
  have hFB : centralMulBinomSeries ℚ m * B = B + (m : ℚ⟦X⟧) * X * d⁄dX B := by
    have hX := congrArg (· * B) (X_mul_derivative_logMulBinomSeries ℚ m)
    rw [logMulBinomSeries_eq_nsmul_logOf_raneyCatalanSeries, map_nsmul, nsmul_eq_mul] at hX
    have hX' : (centralMulBinomSeries ℚ m - 1) * B = (m : ℚ⟦X⟧) * X * (d⁄dX (logOf B) * B) := by
      linear_combination -hX
    rw [hlogDeriv] at hX'; linear_combination hX'
  refine hBu.mul_right_cancel ?_
  calc
    centralMulBinomSeries ℚ m * D * B = (centralMulBinomSeries ℚ m * B) * D := by ring
    _ = B * D + (m : ℚ⟦X⟧) * X * (D * d⁄dX B) := by rw [hFB]; ring
    _ = B * D + (m : ℚ⟦X⟧) * (X * B ^ m) * B := by rw [hB_deriv, pow_succ]; ring
    _ = B * ((1 - (m : ℚ⟦X⟧)) * B + (m : ℚ⟦X⟧)) + (m : ℚ⟦X⟧) * (B - 1) * B := by rw [hXB, hD_eq]
    _ = B * B := by ring

private theorem centralMulBinomSeries_mul_raneyCatalan_denom_int (m : ℕ) :
    centralMulBinomSeries ℤ m *
        (((1 : ℤ) - (m : ℤ)) • (raneyCatalanSeries m).map (Nat.castRingHom ℤ) + C (m : ℤ)) =
      (raneyCatalanSeries m).map (Nat.castRingHom ℤ) := by
  have hQ := centralMulBinomSeries_mul_raneyCatalan_denom_rat m
  have hB : ((raneyCatalanSeries m).map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ) =
      (raneyCatalanSeries m).map (Nat.castRingHom ℚ) := by ext k; simp
  have hmap :
      (centralMulBinomSeries ℤ m *
          (((1 : ℤ) - (m : ℤ)) • (raneyCatalanSeries m).map (Nat.castRingHom ℤ) +
            C (m : ℤ))).map (Int.castRingHom ℚ) =
        ((raneyCatalanSeries m).map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ) := by
    rw [zsmul_eq_mul, map_mul, map_centralMulBinomSeries, map_add, map_mul, hB]
    simpa only [smul_eq_C_mul, map_C, map_sub, map_one, map_intCast, map_natCast,
      Int.cast_sub, Int.cast_one, Int.cast_natCast] using hQ
  ext k
  apply Int.cast_injective (α := ℚ)
  simpa only [coeff_map, Int.coe_castRingHom] using congrArg (coeff k) hmap

/-- Over any commutative ring $R$ and $m \in \mathbb{N}$, the denominator series
$(1 - m)\mathcal{B}_m(X) + m \in R\llbracket X \rrbracket$ is a unit. -/
theorem isUnit_raneyCatalan_denom (R : Type*) [CommRing R] (m : ℕ) :
    IsUnit
      (((1 : R) - (m : R)) • (raneyCatalanSeries m).map (Nat.castRingHom R) + C (m : R)) := by
  rw [isUnit_iff_constantCoeff, smul_eq_C_mul, map_add, map_mul, constantCoeff_C,
    constantCoeff_map_raneyCatalanSeries, mul_one, constantCoeff_C, sub_add_cancel]
  exact isUnit_one

/-- **Closed rational identity for the central $m$-binomial series (division-free form).** Over
any commutative ring $R$ and $m \in \mathbb{N}$,
$\bigl(\sum_{k=0}^\infty \binom{mk}{k} X^k\bigr)\bigl((1 - m)\mathcal{B}_m(X) + m\bigr) =
\mathcal{B}_m(X)$. -/
theorem centralMulBinomSeries_mul_raneyCatalan_denom (R : Type*) [CommRing R] (m : ℕ) :
    centralMulBinomSeries R m *
        (((1 : R) - (m : R)) • (raneyCatalanSeries m).map (Nat.castRingHom R) + C (m : R)) =
      (raneyCatalanSeries m).map (Nat.castRingHom R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (centralMulBinomSeries_mul_raneyCatalan_denom_int m)
  have hB : ((raneyCatalanSeries m).map (Nat.castRingHom ℤ)).map (Int.castRingHom R) =
      (raneyCatalanSeries m).map (Nat.castRingHom R) := by ext k; simp
  rw [zsmul_eq_mul, map_mul, map_centralMulBinomSeries, map_add, map_mul, hB] at h
  simpa only [smul_eq_C_mul, map_C, map_sub, map_one, map_intCast, map_natCast,
    Int.cast_sub, Int.cast_one, Int.cast_natCast] using h

/-- **Closed generating formula for $\binom{mk}{k}$ over fields (quotient form).** Over any
field $K$ and $m \in \mathbb{N}$,
$F_m(X) = \mathcal{B}_m(X)\bigl((1 - m)\mathcal{B}_m(X) + m\bigr)^{-1}$. -/
theorem centralMulBinomSeries_eq_mul_inv_raneyCatalan_denom (K : Type*) [Field K] (m : ℕ) :
    centralMulBinomSeries K m =
      (raneyCatalanSeries m).map (Nat.castRingHom K) *
        (((1 : K) - (m : K)) • (raneyCatalanSeries m).map (Nat.castRingHom K) + C (m : K))⁻¹ := by
  have hD :
      constantCoeff
          (((1 : K) - (m : K)) • (raneyCatalanSeries m).map (Nat.castRingHom K) + C (m : K)) ≠
        0 := by
    rw [smul_eq_C_mul, map_add, map_mul, constantCoeff_C, constantCoeff_map_raneyCatalanSeries,
      mul_one, constantCoeff_C, sub_add_cancel]
    exact one_ne_zero
  exact (eq_mul_inv_iff_mul_eq hD).mpr (centralMulBinomSeries_mul_raneyCatalan_denom K m)

/-- **Closed generating formula for $\binom{mk}{k}$ over fields (reciprocal-sum form).** Over
any field $K$ and $m \in \mathbb{N}$, $F_m(X) = (1 - m + m \mathcal{B}_m(X)^{-1})^{-1}$. -/
theorem centralMulBinomSeries_eq_div_raneyCatalan (K : Type*) [Field K] (m : ℕ) :
    centralMulBinomSeries K m =
      (1 - (m : K⟦X⟧) + (m : K) • ((raneyCatalanSeries m).map (Nat.castRingHom K))⁻¹)⁻¹ := by
  let B : K⟦X⟧ := (raneyCatalanSeries m).map (Nat.castRingHom K)
  let ψ : K⟦X⟧ := 1 - (m : K⟦X⟧) + (m : K) • B⁻¹
  have hB0 : constantCoeff B = 1 := constantCoeff_map_raneyCatalanSeries m
  have hB_ne : constantCoeff B ≠ 0 := by rw [hB0]; exact one_ne_zero
  have hBu : IsUnit B := isUnit_iff_constantCoeff.mpr (hB0 ▸ isUnit_one)
  have hψ0 : constantCoeff ψ ≠ 0 := by simp [ψ, hB0]
  refine (eq_inv_iff_mul_eq_one hψ0).mpr ?_
  refine hBu.mul_right_cancel ?_
  have hψB : ψ * B = ((1 : K) - (m : K)) • B + C (m : K) := by
    have h1m : (1 - (m : K⟦X⟧)) = C ((1 : K) - (m : K)) := by simp
    have hm1 : (m : K) • (1 : K⟦X⟧) = C (m : K) := by rw [smul_eq_C_mul, mul_one]
    calc
      ψ * B = (1 - (m : K⟦X⟧)) * B + ((m : K) • B⁻¹) * B := by rw [add_mul]
      _ = ((1 : K) - (m : K)) • B + (m : K) • (B⁻¹ * B) := by
        rw [h1m, ← smul_eq_C_mul, smul_mul_assoc]
      _ = ((1 : K) - (m : K)) • B + C (m : K) := by rw [PowerSeries.inv_mul_cancel B hB_ne, hm1]
  rw [mul_assoc, hψB, centralMulBinomSeries_mul_raneyCatalan_denom, one_mul]

end ClosedRationalIdentity

/-! ### Ordinary generating series of the harmonic numbers -/

section HarmonicSeries

/-- The ordinary generating series $\mathcal{H}(X) := \sum_{n=0}^\infty H_n X^n \in
R\llbracket X \rrbracket$ of the harmonic numbers $H_n = \sum_{j=1}^n \frac{1}{j}$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ algebraMap ℚ R (harmonic n))

/-- Explicit unfolding formula for `PowerSeries.harmonicSeries`. -/
theorem harmonicSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    harmonicSeries R = PowerSeries.mk (fun n ↦ algebraMap ℚ R (harmonic n)) := by rfl

/-- The $n$-th coefficient of `harmonicSeries R` is the harmonic number $H_n$ mapped to $R$. -/
@[simp, grind =]
theorem coeff_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (harmonicSeries R) = algebraMap ℚ R (harmonic n) := by exact coeff_mk n _

/-- The constant coefficient of `harmonicSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (harmonicSeries R) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, harmonic_zero]

/-- The linear coefficient $[X^1] \mathcal{H}(X)$ of `harmonicSeries R` is `1`. -/
theorem coeff_one_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeff 1 (harmonicSeries R) = 1 := by simp [harmonic_succ, harmonic_zero]

/-- Applying a ring homomorphism between commutative $\mathbb{Q}$-algebras sends
`harmonicSeries R` to `harmonicSeries S`. -/
@[simp]
theorem map_harmonicSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) :
    (harmonicSeries R).map f = harmonicSeries S := by ext n; simp [RingHom.map_rat_algebraMap]

/-- **Difference equation for the harmonic generating series.** Over any commutative
$\mathbb{Q}$-algebra $R$, $(1 - X) \mathcal{H}(X) = -\log(1 - X)$. -/
theorem one_sub_X_mul_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - X) * harmonicSeries R = -logOf (1 - X) := by
  have h1 : (1 - C (1 : R) * X : R⟦X⟧) = 1 - X := by simp
  ext (_ | n)
  · rw [coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, constantCoeff_X, sub_zero,
      one_mul, constantCoeff_harmonicSeries, map_neg, constantCoeff_logOf (by simp), neg_zero]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_harmonicSeries, coeff_harmonicSeries,
      ← map_sub, harmonic_succ, add_sub_cancel_left, map_neg, ← h1, logOf_one_sub_C_mul_X,
      coeff_mk, one_pow, Algebra.smul_def, mul_neg, mul_one, neg_neg]

/-- **Closed product formula for the harmonic generating series over $\mathbb{Q}$-algebras.**
Over any commutative $\mathbb{Q}$-algebra $R$, $\mathcal{H}(X) = -(1 - X)^{-1} \log(1 - X)$ via
the unit `invOneSubPow R 1`. -/
theorem harmonicSeries_eq_neg_invOneSub_mul_logOf (R : Type*) [CommRing R] [Algebra ℚ R] :
    harmonicSeries R = -(invOneSubPow R 1 : R⟦X⟧) * logOf (1 - X) := by
  have hinv : (invOneSubPow R 1 : R⟦X⟧) * (1 - X) = 1 := by
    have h := (invOneSubPow R 1).val_inv
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  calc
    harmonicSeries R = ((invOneSubPow R 1 : R⟦X⟧) * (1 - X)) * harmonicSeries R := by
      rw [hinv, one_mul]
    _ = (invOneSubPow R 1 : R⟦X⟧) * ((1 - X) * harmonicSeries R) := by rw [mul_assoc]
    _ = (invOneSubPow R 1 : R⟦X⟧) * (-logOf (1 - X)) := by rw [one_sub_X_mul_harmonicSeries]
    _ = -(invOneSubPow R 1 : R⟦X⟧) * logOf (1 - X) := by ring

/-- **Closed product formula for the harmonic generating series over characteristic-zero
fields.** Over any field $K$ of characteristic zero,
$\mathcal{H}(X) = -(1 - X)^{-1} \log(1 - X)$ in $K\llbracket X \rrbracket$. -/
theorem harmonicSeries_eq_neg_inv_one_sub_mul_logOf (K : Type*) [Field K] [CharZero K] :
    harmonicSeries K = -(1 - X)⁻¹ * logOf (1 - X) := by
  have hne : constantCoeff (1 - X : K⟦X⟧) ≠ 0 := by simp
  calc
    harmonicSeries K = ((1 - X : K⟦X⟧)⁻¹ * (1 - X)) * harmonicSeries K := by
      rw [PowerSeries.inv_mul_cancel (1 - X) hne, one_mul]
    _ = (1 - X)⁻¹ * ((1 - X) * harmonicSeries K) := by rw [mul_assoc]
    _ = (1 - X)⁻¹ * (-logOf (1 - X)) := by rw [one_sub_X_mul_harmonicSeries]
    _ = -(1 - X)⁻¹ * logOf (1 - X) := by ring

end HarmonicSeries

end PowerSeries
