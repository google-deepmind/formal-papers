module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.NumberTheory.QSeries.ThetaCubicDissection
import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Formal Unit Rational Powers and the Alaca–Alaca–Williams Parameterization

This module develops two closely related tools in formal $q$-series algebra over arbitrary
commutative rings:

1. Uniqueness of $n$-th roots among formal power series with constant coefficient $1$ over an
   integral domain of characteristic $0$, together with formal rational powers
   `PowerSeries.unitRpow` defined via binomial series substitution over any $\mathbb{Q}$-algebra.
2. Jacobi's quartic theta relation, Legendre's degree-$3$ modular relation, the fundamental
   degree-$3$ algebraic relations linking $\varphi(X)$, $\varphi(X^3)$, $\varphi(-X)$,
   $\varphi(-X^3)$, $\psi(X^2)$, and $\psi(X^6)$, and the six Alaca–Alaca–Williams
   parameterizations of $f_k = E(X^k)$ ($k \in \{1, 2, 3, 4, 6, 12\}$) in terms of the two
   canonical unit series `PowerSeries.aawS` and `PowerSeries.aawT` — both as exact $24$-th power
   identities over any commutative ring and as literal fractional-power identities via `unitRpow`
   over any integral domain $\mathbb{Q}$-algebra.

## Main declarations

* `PowerSeries.eq_of_pow_eq_of_constantCoeff_eq_one`: uniqueness of $n$-th roots for power series
  with constant coefficient $1$ over an integral domain of characteristic $0$.
* `PowerSeries.unitRpow`, `PowerSeries.unitRpow_def`, `PowerSeries.constantCoeff_unitRpow`,
  `PowerSeries.isUnit_unitRpow`, `PowerSeries.unitRpow_zero`, `PowerSeries.unitRpow_one`,
  `PowerSeries.unitRpow_add`, `PowerSeries.unitRpow_natCast`, `PowerSeries.unitRpow_pow_nat`,
  `PowerSeries.unitRpow_pow_cancel`, `PowerSeries.unitRpow_eq_of_pow_eq`: formal rational powers
  of unit power series with constant term $1$.
* `PowerSeries.ramanujanPhi_pow_four_sub_rescale_neg_one`: Jacobi's quartic identity
  $\varphi(X)^4 - \varphi(-X)^4 = 16 X \psi(X^2)^4$.
* `PowerSeries.ramanujanPhi_mul_expand_three_sub_rescale_neg_one`: Legendre's degree-$3$ relation
  $\varphi(X)\varphi(X^3) - \varphi(-X)\varphi(-X^3) = 4 X \psi(X^2)\psi(X^6)$.
* `PowerSeries.rescale_neg_one_ramanujanPhi_sq_mul_add_expand_three`,
  `PowerSeries.expand_two_ramanujanPsi_sq_mul_sub_expand_three`: fundamental degree-$3$ algebraic
  relations among $\varphi(X)$, $\varphi(X^3)$, $\varphi(-X)$, $\varphi(-X^3)$, $\psi(X^2)$,
  and $\psi(X^6)$.
* `PowerSeries.aawS`, `PowerSeries.aawS_def`, `PowerSeries.constantCoeff_aawS`,
  `PowerSeries.isUnit_aawS`, `PowerSeries.map_aawS`, `PowerSeries.aawS_mul_ramanujanPhi`,
  `PowerSeries.aawT`, `PowerSeries.aawT_def`, `PowerSeries.constantCoeff_aawT`,
  `PowerSeries.isUnit_aawT`, `PowerSeries.map_aawT`,
  `PowerSeries.four_nsmul_X_mul_aawT_mul_expand_three_ramanujanPhi_sq`: the Alaca–Alaca–Williams
  unit parameters $s$ and $t$.
* `PowerSeries.pentagonalSeries_pow_24_aaw`, `PowerSeries.expand_two_pentagonalSeries_pow_24_aaw`,
  `PowerSeries.expand_three_pentagonalSeries_pow_24_aaw`,
  `PowerSeries.expand_four_pentagonalSeries_pow_24_aaw`,
  `PowerSeries.expand_six_pentagonalSeries_pow_24_aaw`,
  `PowerSeries.expand_twelve_pentagonalSeries_pow_24_aaw`: the six $24$-th power parameterizations
  of $f_k^{24}$ ($k \in \{1, 2, 3, 4, 6, 12\}$) over an arbitrary commutative ring.
* `PowerSeries.pentagonalSeries_eq_aaw_unitRpow`,
  `PowerSeries.expand_two_pentagonalSeries_eq_aaw_unitRpow`,
  `PowerSeries.expand_three_pentagonalSeries_eq_aaw_unitRpow`,
  `PowerSeries.expand_four_pentagonalSeries_eq_aaw_unitRpow`,
  `PowerSeries.expand_six_pentagonalSeries_eq_aaw_unitRpow`,
  `PowerSeries.expand_twelve_pentagonalSeries_eq_aaw_unitRpow`: the six fractional-power
  parameterizations of $f_k$ ($k \in \{1, 2, 3, 4, 6, 12\}$) via `unitRpow`.

Following A. Alaca, Ş. Alaca, and K. S. Williams,
*On the two-dimensional theta functions of the Borweins*, Acta Arith. 124 (2006), 177–195, and
B. C. Berndt, *Ramanujan's Notebooks, Part III*, Springer, 1991.

## References

* Shane Chern, Robson da Silva, James A. Sellers, *Elementary Proofs of Arithmetic Properties
  for Schur-Type Overpartitions Modulo Small Powers of 2*, arXiv:2308.06425 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

/-! ### Part 1: Unique $n$-th Root and Formal Unit Rational Powers -/

section UnitRpow

private lemma charZero_of_ratAlgebra {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] :
    CharZero R :=
  ⟨fun a b h ↦ by
    have hinj := (algebraMap ℚ R).injective
    have hq : (a : ℚ) = (b : ℚ) := hinj (by simpa only [map_natCast] using h)
    exact Nat.cast_injective hq⟩

/-- Over an integral domain of characteristic zero, two formal power series with constant
coefficient `1` whose `n`-th powers agree (`n ≠ 0`) must be equal. -/
theorem eq_of_pow_eq_of_constantCoeff_eq_one {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (hn : n ≠ 0) {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hpow : f ^ n = g ^ n) : f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set S : R⟦X⟧ := ∑ i ∈ Finset.range n, f ^ i * g ^ (n - 1 - i)
    have hmul : (f - g) * S = 0 := by
      have hgeom := (Commute.all f g).mul_geom_sum₂ n
      rw [hpow, sub_self] at hgeom
      exact hgeom
    have hcoeff := congrArg (coeff k) hmul
    rw [map_zero, coeff_mul] at hcoeff
    have hsingle :
        ∑ p ∈ Finset.antidiagonal k, coeff p.1 (f - g) * coeff p.2 S =
          coeff k (f - g) * coeff 0 S := by
      rw [Finset.sum_eq_single (k, 0)]
      · intro p hp hne
        have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        have hlt : p.1 < k := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [map_sub, ih p.1 hlt, sub_self, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hnot
    have hS0 : coeff 0 S = (n : R) := by
      rw [coeff_zero_eq_constantCoeff]
      simp [S, hf, hg]
    rw [hsingle, hS0, map_sub] at hcoeff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right (Nat.cast_ne_zero.mpr hn))

/-- Formal rational power `(1 + (f - 1)) ^ r` of a formal power series `f` over a `ℚ`-algebra `R`,
defined by substituting `f - 1` into `PowerSeries.binomialSeries R r`. When `constantCoeff f = 1`,
this gives the canonical power series `f ^ r` with constant term `1`. -/
noncomputable def unitRpow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (r : ℚ) : R⟦X⟧ :=
  PowerSeries.subst (f - 1) (PowerSeries.binomialSeries R r)

/-- Unfolding lemma for `PowerSeries.unitRpow`. -/
theorem unitRpow_def {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (r : ℚ) :
    unitRpow f r = PowerSeries.subst (f - 1) (PowerSeries.binomialSeries R r) := by
  rfl

private lemma hasSubst_sub_one {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    HasSubst (f - 1) :=
  HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_one, hf, sub_self])

/-- The formal rational power `unitRpow f r` of a series with constant coefficient `1` has constant
coefficient `1`. -/
@[simp]
theorem constantCoeff_unitRpow {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (r : ℚ) : constantCoeff (unitRpow f r) = 1 := by
  rw [unitRpow_def]
  have h0 : (f - 1).constantCoeff = 0 := by rw [map_sub, map_one, hf, sub_self]
  have h := constantCoeff_subst_of_constantCoeff_zero (S := R) h0 (binomialSeries R r)
  change MvPowerSeries.constantCoeff (subst (f - 1) (binomialSeries R r)) = 1
  simpa using h

/-- The formal rational power `unitRpow f r` of a series with constant coefficient `1` is a unit. -/
theorem isUnit_unitRpow {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (r : ℚ) : IsUnit (unitRpow f r) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_unitRpow hf]; exact isUnit_one)

/-- Raising a series with constant coefficient `1` to the rational power `0` yields `1`. -/
@[simp]
theorem unitRpow_zero {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : unitRpow f 0 = 1 := by
  rw [unitRpow_def, binomialSeries_zero, ← coe_substAlgHom (hasSubst_sub_one hf), map_one]

/-- Raising a series with constant coefficient `1` to a natural-number rational exponent agrees
with the ordinary power `f ^ d`. -/
theorem unitRpow_natCast {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (d : ℕ) : unitRpow f (d : ℚ) = f ^ d := by
  have hsub := hasSubst_sub_one hf
  rw [unitRpow_def, binomialSeries_nat, subst_pow hsub, subst_add hsub,
    ← coe_substAlgHom hsub, map_one, coe_substAlgHom hsub, subst_X hsub, add_sub_cancel]

/-- Raising a series with constant coefficient `1` to the rational power `1` yields `f`. -/
@[simp]
theorem unitRpow_one {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : unitRpow f 1 = f := by
  simpa using unitRpow_natCast hf 1

/-- Additive exponent law `unitRpow f (r + s) = unitRpow f r * unitRpow f s` for series with
constant coefficient `1`. -/
theorem unitRpow_add {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (r s : ℚ) :
    unitRpow f (r + s) = unitRpow f r * unitRpow f s := by
  rw [unitRpow_def, binomialSeries_add, subst_mul (hasSubst_sub_one hf), ← unitRpow_def,
    ← unitRpow_def]

/-- Taking the `n`-th power of `unitRpow f r` multiplies the rational exponent by `n`. -/
theorem unitRpow_pow_nat {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (r : ℚ) (n : ℕ) :
    unitRpow f r ^ n = unitRpow f ((n : ℚ) * r) := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    rw [pow_succ, ih, ← unitRpow_add hf, Nat.cast_succ, add_mul, one_mul]

/-- Cancellation law `(unitRpow f (k / n)) ^ n = f ^ k` for `n ≠ 0` and `constantCoeff f = 1`. -/
theorem unitRpow_pow_cancel {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    unitRpow f ((k : ℚ) / (n : ℚ)) ^ n = f ^ k := by
  rw [unitRpow_pow_nat hf, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), unitRpow_natCast hf]

/-- Characterization of `unitRpow f (k / n)` over an integral domain `ℚ`-algebra as the unique
series `g` with constant coefficient `1` satisfying `g ^ n = f ^ k` (`n ≠ 0`). -/
theorem unitRpow_eq_of_pow_eq {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) {k n : ℕ}
    (hn : n ≠ 0) (hpow : g ^ n = f ^ k) : g = unitRpow f ((k : ℚ) / (n : ℚ)) := by
  have : CharZero R := charZero_of_ratAlgebra
  refine eq_of_pow_eq_of_constantCoeff_eq_one hn hg (constantCoeff_unitRpow hf _) ?_
  rw [hpow, unitRpow_pow_cancel hf k hn]

end UnitRpow

/-! ### Part 2: Jacobi Quartic and Legendre Degree-$3$ Theta Relations -/

section JacobiLegendre

private lemma expand_expand_eq {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

private lemma constantCoeff_rescale_eq {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]

private lemma map_rescale_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (f : R⟦X⟧) : map φ (rescale a f) = rescale (φ a) (map φ f) := by
  ext n; simp [coeff_map, coeff_rescale]

private lemma rescale_neg_one_invol {R : Type*} [CommRing R] (f : R⟦X⟧) :
    rescale (-1 : R) (rescale (-1 : R) f) = f := by
  ext n; rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]; norm_num

private lemma pent_mul_psi_expand {R : Type*} [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    (h : 2 * m = k) :
    expand m hm (pentagonalSeries R) * expand m hm (ramanujanPsi R) =
      expand k hk (pentagonalSeries R) ^ 2 := by
  have heq := congrArg (expand m hm) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, expand_expand_eq hm (NeZero.ne 2) hk (by omega)] at heq
  exact heq

private lemma ramanujanPhi_mul_expand_two_ramanujanPsi {R : Type*} [CommRing R] :
    ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPsi R) = ramanujanPsi R ^ 2 := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hphi := ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hpsi1 := pentagonalSeries_mul_ramanujanPsi (R := R)
  have hpsi2 := pent_mul_psi_expand (R := R) (NeZero.ne 2) (NeZero.ne 4) rfl
  have hu : IsUnit (f1 ^ 2 * f2 * f4 ^ 2) :=
    (((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 2))).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  calc ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPsi R) * (f1 ^ 2 * f2 * f4 ^ 2)
      = (ramanujanPhi R * f1 ^ 2 * f4 ^ 2) * (f2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) := by
          ring
    _ = f2 ^ 5 * f4 ^ 2 := by rw [hphi, hpsi2]
    _ = (f1 * ramanujanPsi R) ^ 2 * (f2 * f4 ^ 2) := by rw [hpsi1]; ring
    _ = ramanujanPsi R ^ 2 * (f1 ^ 2 * f2 * f4 ^ 2) := by ring

/-- Jacobi's quartic theta relation:
$\varphi(X)^4 - \varphi(-X)^4 = 16 X \psi(X^2)^4$ over any commutative ring `R`. -/
theorem ramanujanPhi_pow_four_sub_rescale_neg_one {R : Type*} [CommRing R] :
    ramanujanPhi R ^ 4 - rescale (-1) (ramanujanPhi R) ^ 4 =
      (16 : ℕ) • (X * expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 4) := by
  have hpos := ramanujanPhi_sq_eq_expand_two_add (R := R)
  have hneg : rescale (-1) (ramanujanPhi R) ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 -
        (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2) := by
    have h := congrArg (rescale (-1)) hpos
    rw [map_pow, map_add, map_pow, map_nsmul, map_mul, map_pow, rescale_neg_one_X,
      rescale_expand 2 (NeZero.ne 2) (-1) (ramanujanPhi R),
      rescale_expand 4 (NeZero.ne 4) (-1) (ramanujanPsi R),
      show (-1 : R) ^ 2 = 1 by norm_num, show (-1 : R) ^ 4 = 1 by norm_num,
      rescale_one, RingHom.id_apply, RingHom.id_apply, neg_mul, smul_neg, ← sub_eq_add_neg] at h
    exact h
  have hprod : expand 2 (NeZero.ne 2) (ramanujanPhi R) *
      expand 4 (NeZero.ne 4) (ramanujanPsi R) = expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPhi_mul_expand_two_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h
    exact h
  calc ramanujanPhi R ^ 4 - rescale (-1) (ramanujanPhi R) ^ 4
      = (ramanujanPhi R ^ 2) ^ 2 - (rescale (-1) (ramanujanPhi R) ^ 2) ^ 2 := by ring
    _ = (expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
            (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2)) ^ 2 -
          (expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 -
            (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2)) ^ 2 := by
          rw [hpos, hneg]
    _ = (16 : ℕ) • (X * (expand 2 (NeZero.ne 2) (ramanujanPhi R) *
          expand 4 (NeZero.ne 4) (ramanujanPsi R)) ^ 2) := by
          simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = (16 : ℕ) • (X * expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 4) := by
          rw [hprod]; ring_nf

/-- Legendre's degree-$3$ theta relation:
$\varphi(X)\varphi(X^3) - \varphi(-X)\varphi(-X^3) = 4 X \psi(X^2)\psi(X^6)$
over any commutative ring `R`. -/
theorem ramanujanPhi_mul_expand_three_sub_rescale_neg_one {R : Type*} [CommRing R] :
    ramanujanPhi R * expand 3 (NeZero.ne 3) (ramanujanPhi R) -
        rescale (-1) (ramanujanPhi R) *
          expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) =
      (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (ramanujanPsi R) *
        expand 6 (NeZero.ne 6) (ramanujanPsi R)) := by
  have h1 := ramanujanPhi_eq_expand_four_add (R := R)
  have h2 := rescale_neg_one_ramanujanPhi_eq_expand_four_sub (R := R)
  have h1_3 : expand 3 (NeZero.ne 3) (ramanujanPhi R) =
      expand 12 (NeZero.ne 12) (ramanujanPhi R) +
        (2 : ℕ) • (X ^ 3 * expand 24 (NeZero.ne 24) (ramanujanPsi R)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) h1
    rw [map_add, map_nsmul, map_mul, expand_X,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
    exact h
  have h2_3 : expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) =
      expand 12 (NeZero.ne 12) (ramanujanPhi R) -
        (2 : ℕ) • (X ^ 3 * expand 24 (NeZero.ne 24) (ramanujanPsi R)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) h2
    rw [map_sub, map_nsmul, map_mul, expand_X,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
    exact h
  have hpsi26 : expand 2 (NeZero.ne 2) (ramanujanPsi R) *
      expand 6 (NeZero.ne 6) (ramanujanPsi R) =
      expand 12 (NeZero.ne 12) (ramanujanPhi R) * expand 8 (NeZero.ne 8) (ramanujanPsi R) +
        X ^ 2 * expand 4 (NeZero.ne 4) (ramanujanPhi R) *
          expand 24 (NeZero.ne 24) (ramanujanPsi R) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPsi_mul_expand_three_eq (R := R))
    rw [map_mul, map_add, map_mul, map_mul, map_mul, expand_X,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl] at h
    exact h
  have hp1 := congrArg₂ (· * ·) h1 h1_3
  have hp2 := congrArg₂ (· * ·) h2 h2_3
  calc ramanujanPhi R * expand 3 (NeZero.ne 3) (ramanujanPhi R) -
          rescale (-1) (ramanujanPhi R) *
            expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R))
      = (4 : ℕ) • (X * (expand 12 (NeZero.ne 12) (ramanujanPhi R) *
            expand 8 (NeZero.ne 8) (ramanujanPsi R) +
          X ^ 2 * expand 4 (NeZero.ne 4) (ramanujanPhi R) *
            expand 24 (NeZero.ne 24) (ramanujanPsi R))) := by
          rw [hp1, hp2]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (ramanujanPsi R) *
          expand 6 (NeZero.ne 6) (ramanujanPsi R)) := by
          rw [← hpsi26, mul_assoc]

end JacobiLegendre

/-! ### Part 3: Fundamental Degree-$3$ Algebraic Relations -/

section DegreeThreeRelations

private lemma ramanujanPhi_mul_rescale_neg_one_mul_expand_two_ramanujanPsi
    {R : Type*} [CommRing R] :
    ramanujanPhi R * rescale (-1) (ramanujanPhi R) *
        expand 2 (NeZero.ne 2) (ramanujanPsi R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have h1 := ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have h2 := rescale_neg_one_ramanujanPhi_mul (R := R)
  have h3 := pent_mul_psi_expand (R := R) (NeZero.ne 2) (NeZero.ne 4) rfl
  have hu : IsUnit (f1 ^ 2 * f2 ^ 2 * f4 ^ 2) :=
    (((isUnit_pentagonalSeries R).pow 2).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  calc ramanujanPhi R * rescale (-1) (ramanujanPhi R) *
          expand 2 (NeZero.ne 2) (ramanujanPsi R) * (f1 ^ 2 * f2 ^ 2 * f4 ^ 2)
      = (ramanujanPhi R * f1 ^ 2 * f4 ^ 2) * (rescale (-1) (ramanujanPhi R) * f2) *
          (f2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) := by ring
    _ = f2 ^ 5 * f1 ^ 2 * f4 ^ 2 := by rw [h1, h2, h3]
    _ = f2 ^ 3 * (f1 ^ 2 * f2 ^ 2 * f4 ^ 2) := by ring

private lemma cleared_cube_triple_int :
    (ramanujanPhi ℤ ^ 4 - expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4) *
      (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 -
        rescale (-1) (ramanujanPhi ℤ) ^ 4) *
      (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 -
        X ^ 2 * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4) =
    64 * X ^ 2 * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 *
      expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 *
      expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4 := by
  set f1 := pentagonalSeries ℤ; set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
  set f3 := expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)
  set f6 := expand 6 (NeZero.ne 6) (pentagonalSeries ℤ)
  set f12 := expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)
  set φ := ramanujanPhi ℤ; set φ3 := expand 3 (NeZero.ne 3) (ramanujanPhi ℤ)
  set φm := rescale (-1) (ramanujanPhi ℤ)
  set φm3 := expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))
  set ψ2 := expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)
  set ψ6 := expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)
  have hφm : φm * f2 = f1 ^ 2 := rescale_neg_one_ramanujanPhi_mul (R := ℤ)
  have hφm3 : φm3 * f6 = f3 ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hφm
    rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
    exact h
  have hA : (φm3 ^ 4 - φm ^ 4) * (f2 ^ 3 * f3) = 8 * X * f1 ^ 3 * f6 ^ 5 := by
    have hcub := expand_three_pow_nine_mul_expand_two_pow_four_sub ℤ
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hcub
    refine ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6)).pow 4)).mul_right_cancel ?_
    calc (φm3 ^ 4 - φm ^ 4) * (f2 ^ 3 * f3) * (f2 * f6 ^ 4)
        = (φm3 * f6) ^ 4 * f2 ^ 4 * f3 - (φm * f2) ^ 4 * f6 ^ 4 * f3 := by ring
      _ = f3 ^ 9 * f2 ^ 4 - f1 ^ 8 * f6 ^ 4 * f3 := by rw [hφm, hφm3]; ring
      _ = 8 * (X * f1 ^ 3 * f6 ^ 9 * f2) := by linear_combination hcub
      _ = 8 * X * f1 ^ 3 * f6 ^ 5 * (f2 * f6 ^ 4) := by ring
  have hB : (φ ^ 4 - φ3 ^ 4) * (f1 ^ 3 * f4 ^ 3) = 8 * X * f2 ^ 6 * f3 * f6 ^ 2 * f12 := by
    have hA_neg := congrArg (rescale (-1)) hA
    have hres_φm : rescale (-1) φm = φ := rescale_neg_one_invol φ
    have hres_φm3 : rescale (-1) φm3 = φ3 := by
      rw [show φm3 = expand 3 (NeZero.ne 3) φm from rfl, rescale_expand,
        show (-1 : ℤ) ^ 3 = -1 by norm_num, hres_φm]
    have hres_f2 : rescale (-1) f2 = f2 := by
      rw [show f2 = expand 2 (NeZero.ne 2) f1 from rfl, rescale_expand,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, rescale_one, RingHom.id_apply]
    have hres_f6 : rescale (-1) f6 = f6 := by
      rw [show f6 = expand 6 (NeZero.ne 6) f1 from rfl, rescale_expand,
        show (-1 : ℤ) ^ 6 = 1 by norm_num, rescale_one, RingHom.id_apply]
    have hres_f3 : rescale (-1) f3 = expand 3 (NeZero.ne 3) (rescale (-1) f1) := by
      rw [show f3 = expand 3 (NeZero.ne 3) f1 from rfl, rescale_expand,
        show (-1 : ℤ) ^ 3 = -1 by norm_num]
    simp only [map_mul, map_sub, map_pow, map_ofNat, rescale_neg_one_X, hres_φm, hres_φm3,
      hres_f2, hres_f6, hres_f3] at hA_neg
    have hA_neg' : (φ ^ 4 - φ3 ^ 4) * (f2 ^ 3 * expand 3 (NeZero.ne 3) (rescale (-1) f1)) =
        8 * X * rescale (-1) f1 ^ 3 * f6 ^ 5 := by linear_combination -hA_neg
    have hf1neg : rescale (-1) f1 * f1 * f4 = f2 ^ 3 :=
      rescale_neg_one_pentagonalSeries_mul (R := ℤ)
    have hf3neg : expand 3 (NeZero.ne 3) (rescale (-1) f1) * f3 * f12 = f6 ^ 3 := by
      have h := congrArg (expand 3 (NeZero.ne 3)) hf1neg
      rw [map_mul, map_mul, map_pow,
        expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
        expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
      exact h
    refine (((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 3).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6)).pow 3)).mul_right_cancel ?_
    calc (φ ^ 4 - φ3 ^ 4) * (f1 ^ 3 * f4 ^ 3) * (f2 ^ 3 * f6 ^ 3)
        = (φ ^ 4 - φ3 ^ 4) * (f2 ^ 3 * expand 3 (NeZero.ne 3) (rescale (-1) f1)) *
            (f1 ^ 3 * f4 ^ 3 * f3 * f12) := by rw [← hf3neg]; ring
      _ = 8 * X * (rescale (-1) f1 * f1 * f4) ^ 3 * f6 ^ 5 * f3 * f12 := by rw [hA_neg']; ring
      _ = 8 * X * f2 ^ 6 * f3 * f6 ^ 2 * f12 * (f2 ^ 3 * f6 ^ 3) := by rw [hf1neg]; ring
  have hC : (ψ2 ^ 4 - X ^ 2 * ψ6 ^ 4) * (f2 ^ 3 * f12) = f4 ^ 3 * f6 ^ 5 := by
    have hpsi2 := pent_mul_psi_expand (R := ℤ) (NeZero.ne 2) (NeZero.ne 4) rfl
    have hpsi6 := pent_mul_psi_expand (R := ℤ) (NeZero.ne 6) (NeZero.ne 12) rfl
    have hcub2 := congrArg (expand 2 (NeZero.ne 2))
      (pentagonalSeries_mul_expand_two_cube_mul_expand_three_pow_nine ℤ)
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, map_pow, map_pow, expand_X,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl] at hcub2
    refine ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6)).pow 4)).mul_right_cancel ?_
    calc (ψ2 ^ 4 - X ^ 2 * ψ6 ^ 4) * (f2 ^ 3 * f12) * (f2 * f6 ^ 4)
        = (f2 * ψ2) ^ 4 * f6 ^ 4 * f12 - X ^ 2 * f2 ^ 4 * (f6 * ψ6) ^ 4 * f12 := by ring
      _ = f4 ^ 8 * f6 ^ 4 * f12 - X ^ 2 * f2 ^ 4 * f12 ^ 9 := by rw [hpsi2, hpsi6]; ring
      _ = f2 * f4 ^ 3 * f6 ^ 9 := by linear_combination -hcub2
      _ = f4 ^ 3 * f6 ^ 5 * (f2 * f6 ^ 4) := by ring
  have hf6cube : φ3 * φm3 * ψ6 = f6 ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3))
      (ramanujanPhi_mul_rescale_neg_one_mul_expand_two_ramanujanPsi (R := ℤ))
    rw [map_mul, map_mul, map_pow,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
    exact h
  have hu : IsUnit (f1 ^ 3 * f2 ^ 6 * f3 * f4 ^ 3 * f12) :=
    (((((isUnit_pentagonalSeries ℤ).pow 3).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 6)).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3))).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).pow 3)).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12))
  refine hu.mul_right_cancel ?_
  calc (φ ^ 4 - φ3 ^ 4) * (φm3 ^ 4 - φm ^ 4) * (ψ2 ^ 4 - X ^ 2 * ψ6 ^ 4) *
          (f1 ^ 3 * f2 ^ 6 * f3 * f4 ^ 3 * f12)
      = ((φ ^ 4 - φ3 ^ 4) * (f1 ^ 3 * f4 ^ 3)) * ((φm3 ^ 4 - φm ^ 4) * (f2 ^ 3 * f3)) *
          ((ψ2 ^ 4 - X ^ 2 * ψ6 ^ 4) * (f2 ^ 3 * f12)) := by ring
    _ = 64 * X ^ 2 * (f6 ^ 3) ^ 4 * (f1 ^ 3 * f2 ^ 6 * f3 * f4 ^ 3 * f12) := by
          rw [hB, hA, hC]; ring
    _ = 64 * X ^ 2 * φ3 ^ 4 * φm3 ^ 4 * ψ6 ^ 4 * (f1 ^ 3 * f2 ^ 6 * f3 * f4 ^ 3 * f12) := by
          rw [← hf6cube]; ring

private lemma coeff_mul_zero (f g : ℤ⟦X⟧) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]

private lemma coeff_mul_one (f g : ℤ⟦X⟧) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]

private lemma coeff_mul_two (f g : ℤ⟦X⟧) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

private lemma coeff_two_of_mul_eq_one_zero_zero {f g h : ℤ⟦X⟧}
    (hg0 : coeff 0 g = 1) (hg1 : coeff 1 g = 0) (hg2 : coeff 2 g = 0) (hmul : f * g = h) :
    coeff 0 f = coeff 0 h ∧ coeff 1 f = coeff 1 h ∧ coeff 2 f = coeff 2 h := by
  have c0 := congrArg (coeff 0) hmul
  have c1 := congrArg (coeff 1) hmul
  have c2 := congrArg (coeff 2) hmul
  rw [coeff_mul_zero, hg0, mul_one] at c0
  rw [coeff_mul_one, hg0, hg1, mul_zero, zero_add, mul_one] at c1
  rw [coeff_mul_two, hg0, hg1, hg2] at c2
  exact ⟨c0, c1, by linarith⟩

private lemma coeff_two_sq_eq_zero_of_low_zero {a : ℤ⟦X⟧} (ha0 : coeff 0 a = 0)
    (ha1 : coeff 1 a = 0) (P : ℤ⟦X⟧) : coeff 2 (a ^ 2 * P) = 0 := by
  have hdvd : (X : ℤ⟦X⟧) ^ 2 ∣ a := X_pow_dvd_iff.mpr fun d hd ↦ by
    match d with | 0 => exact ha0 | 1 => exact ha1
  obtain ⟨a', rfl⟩ := hdvd
  exact (X_pow_dvd_iff (n := 4)).mp ⟨a' ^ 2 * P, by ring⟩ 2 (by omega)

private lemma q6_ne_zero_of_low_coeffs {U r : ℤ⟦X⟧}
    (hU0 : coeff 0 U = 1) (hU1 : coeff 1 U = -4) (hU2 : coeff 2 U = 4)
    (hr0 : coeff 0 r = 1) (hr1 : coeff 1 r = 4) (hr2 : coeff 2 r = 4) :
    U ^ 6 * r ^ 4 - 2 * U ^ 6 * r ^ 2 + U ^ 6 - 2 * U ^ 5 * r ^ 5 - 4 * U ^ 5 * r ^ 3 +
    6 * U ^ 5 * r + U ^ 4 * r ^ 6 - 52 * U ^ 4 * r ^ 4 - 19 * U ^ 4 * r ^ 2 + 70 * U ^ 4 -
    4 * U ^ 3 * r ^ 5 - 360 * U ^ 3 * r ^ 3 + 364 * U ^ 3 * r - 2 * U ^ 2 * r ^ 6 -
    19 * U ^ 2 * r ^ 4 - 420 * U ^ 2 * r ^ 2 + 441 * U ^ 2 + 6 * U * r ^ 5 + 364 * U * r ^ 3 -
    882 * U * r + r ^ 6 + 70 * r ^ 4 + 441 * r ^ 2 ≠ 0 := by
  intro h
  set a := U + r - 2; set b := U * r - 1
  set P1 := a ^ 4 + 12 * a ^ 3 - 2 * a ^ 2 * b ^ 2 - 4 * a ^ 2 * b + 128 * a ^ 2 -
    16 * a * b ^ 2 - 32 * a * b + 704 * a + b ^ 4 + 8 * b ^ 3 - 64 * b ^ 2 - 64 * b + 2368
  set P2 := 4 * a * b ^ 2 + 32 * a * b - 128 * a - 4 * b ^ 3 - 64 * b ^ 2 - 512 * b - 2368
  have hdecomp : 4352 * a - 4864 * b + a ^ 2 * P1 + b ^ 2 * P2 = 0 := by
    rw [← h]; simp only [P1, P2, a, b]; ring
  have ha0 : coeff 0 a = 0 := by
    rw [show a = U + r - C 2 by simp [a], map_sub, map_add, hU0, hr0, coeff_C]; norm_num
  have ha1 : coeff 1 a = 0 := by
    rw [show a = U + r - C 2 by simp [a], map_sub, map_add, hU1, hr1, coeff_C]; norm_num
  have ha2 : coeff 2 a = 8 := by
    rw [show a = U + r - C 2 by simp [a], map_sub, map_add, hU2, hr2, coeff_C]; norm_num
  have hb0 : coeff 0 b = 0 := by
    rw [show b = U * r - 1 from rfl, map_sub, coeff_mul_zero, hU0, hr0, coeff_one]; norm_num
  have hb1 : coeff 1 b = 0 := by
    rw [show b = U * r - 1 from rfl, map_sub, coeff_mul_one, hU0, hU1, hr0, hr1, coeff_one]
    norm_num
  have hb2 : coeff 2 b = -8 := by
    rw [show b = U * r - 1 from rfl, map_sub, coeff_mul_two, hU0, hU1, hU2, hr0, hr1, hr2,
      coeff_one]
    norm_num
  have h2 := congrArg (coeff 2) hdecomp
  rw [map_add, map_add, map_sub, map_zero,
    coeff_two_sq_eq_zero_of_low_zero ha0 ha1 P1,
    coeff_two_sq_eq_zero_of_low_zero hb0 hb1 P2, add_zero, add_zero,
    show (4352 : ℤ⟦X⟧) = C 4352 from rfl, show (4864 : ℤ⟦X⟧) = C 4864 from rfl,
    coeff_C_mul, coeff_C_mul, ha2, hb2] at h2
  norm_num at h2

private lemma degree_three_unit_eqs {r U w p : ℤ⟦X⟧}
    (htriple : (r ^ 2 - 1) * (1 - U ^ 2) * (w ^ 2 - X ^ 2) = 64 * X ^ 2)
    (hJac_rel : X ^ 2 * (r ^ 2 - p * U ^ 2) = (1 - p) * w ^ 2)
    (hLeg_sq : (X * r + (1 - p) * w - X * U * p) ^ 2 = 4 * X * r * (1 - p) * w)
    (hr0 : coeff 0 r = 1) (hr1 : coeff 1 r = 4) (hr2 : coeff 2 r = 4)
    (hU0 : coeff 0 U = 1) (hU1 : coeff 1 U = -4) (hU2 : coeff 2 U = 4)
    (hw0 : coeff 0 w = 1) :
    U * r + U + r - 3 = 0 ∧ w * (r - 1) = X * (r + 3) := by
  have hp1 : p * (w ^ 2 - X ^ 2 * U ^ 2) = w ^ 2 - X ^ 2 * r ^ 2 := by
    linear_combination hJac_rel
  have hp2 : (1 - p) * (w ^ 2 - X ^ 2 * U ^ 2) = X ^ 2 * (r ^ 2 - U ^ 2) := by
    linear_combination -hJac_rel
  have hElimP :
      X ^ 2 * (r - U) * (w + X * U) * (X * r - w) *
        (X * w * (U ^ 2 + 6 * U * r + r ^ 2) - (r - U) * (w ^ 2 - X ^ 2 * U * r)) = 0 := by
    have hmul := congrArg (· * (w ^ 2 - X ^ 2 * U ^ 2) ^ 2) hLeg_sq
    have hLHS : (X * r + (1 - p) * w - X * U * p) * (w ^ 2 - X ^ 2 * U ^ 2) =
        X * r * (w ^ 2 - X ^ 2 * U ^ 2) + X ^ 2 * (r ^ 2 - U ^ 2) * w -
          X * U * (w ^ 2 - X ^ 2 * r ^ 2) := by
      calc (X * r + (1 - p) * w - X * U * p) * (w ^ 2 - X ^ 2 * U ^ 2)
          = X * r * (w ^ 2 - X ^ 2 * U ^ 2) + ((1 - p) * (w ^ 2 - X ^ 2 * U ^ 2)) * w -
              X * U * (p * (w ^ 2 - X ^ 2 * U ^ 2)) := by ring
        _ = _ := by rw [hp1, hp2]
    have hRHS : 4 * X * r * (1 - p) * w * (w ^ 2 - X ^ 2 * U ^ 2) ^ 2 =
        4 * X * r * (X ^ 2 * (r ^ 2 - U ^ 2)) * w * (w ^ 2 - X ^ 2 * U ^ 2) := by
      calc 4 * X * r * (1 - p) * w * (w ^ 2 - X ^ 2 * U ^ 2) ^ 2
          = 4 * X * r * ((1 - p) * (w ^ 2 - X ^ 2 * U ^ 2)) * w * (w ^ 2 - X ^ 2 * U ^ 2) := by
              ring
        _ = _ := by rw [hp2]
    have hEq : (X * r * (w ^ 2 - X ^ 2 * U ^ 2) + X ^ 2 * (r ^ 2 - U ^ 2) * w -
          X * U * (w ^ 2 - X ^ 2 * r ^ 2)) ^ 2 =
        4 * X * r * (X ^ 2 * (r ^ 2 - U ^ 2)) * w * (w ^ 2 - X ^ 2 * U ^ 2) := by
      rw [← hLHS, ← hRHS]; linear_combination hmul
    linear_combination hEq
  have hXne : (X : ℤ⟦X⟧) ≠ 0 := fun h ↦ by have := congrArg (coeff 1) h; simp at this
  have hrUne : r - U ≠ 0 := fun h ↦ by
    have := congrArg (coeff 1) h; rw [map_sub, map_zero, hr1, hU1] at this; norm_num at this
  have hwXU : w + X * U ≠ 0 := fun h ↦ by
    have := congrArg (coeff 0) h; rw [map_add, map_zero, coeff_zero_X_mul, add_zero, hw0] at this
    exact one_ne_zero this
  have hXrw : X * r - w ≠ 0 := fun h ↦ by
    have := congrArg (coeff 0) h; rw [map_sub, map_zero, coeff_zero_X_mul, zero_sub, hw0] at this
    norm_num at this
  have hLegW : X * w * (U ^ 2 + 6 * U * r + r ^ 2) = (r - U) * (w ^ 2 - X ^ 2 * U * r) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hElimP).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hXne) hrUne) hwXU) hXrw))
  set D := (r ^ 2 - 1) * (1 - U ^ 2)
  have hDw2 : D * w ^ 2 = X ^ 2 * (D + 64) := by linear_combination htriple
  set Q6 : ℤ⟦X⟧ :=
    U ^ 6 * r ^ 4 - 2 * U ^ 6 * r ^ 2 + U ^ 6 - 2 * U ^ 5 * r ^ 5 - 4 * U ^ 5 * r ^ 3 +
    6 * U ^ 5 * r + U ^ 4 * r ^ 6 - 52 * U ^ 4 * r ^ 4 - 19 * U ^ 4 * r ^ 2 + 70 * U ^ 4 -
    4 * U ^ 3 * r ^ 5 - 360 * U ^ 3 * r ^ 3 + 364 * U ^ 3 * r - 2 * U ^ 2 * r ^ 6 -
    19 * U ^ 2 * r ^ 4 - 420 * U ^ 2 * r ^ 2 + 441 * U ^ 2 + 6 * U * r ^ 5 + 364 * U * r ^ 3 -
    882 * U * r + r ^ 6 + 70 * r ^ 4 + 441 * r ^ 2
  have hFact : -(U * r - U - r - 3) * (U * r + U + r - 3) * Q6 = 0 := by
    have hsq : X ^ 2 * D * (D * w ^ 2) * (U ^ 2 + 6 * U * r + r ^ 2) ^ 2 =
        (r - U) ^ 2 * (D * w ^ 2 - D * X ^ 2 * U * r) ^ 2 := by
      calc X ^ 2 * D * (D * w ^ 2) * (U ^ 2 + 6 * U * r + r ^ 2) ^ 2
          = D ^ 2 * (X * w * (U ^ 2 + 6 * U * r + r ^ 2)) ^ 2 := by ring
        _ = D ^ 2 * ((r - U) * (w ^ 2 - X ^ 2 * U * r)) ^ 2 := by rw [hLegW]
        _ = (r - U) ^ 2 * (D * w ^ 2 - D * X ^ 2 * U * r) ^ 2 := by ring
    rw [hDw2] at hsq
    have hX4 : X ^ 4 * (-(U * r - U - r - 3) * (U * r + U + r - 3) * Q6) = 0 := by
      have hsub : X ^ 4 * (D * (D + 64) * (U ^ 2 + 6 * U * r + r ^ 2) ^ 2 -
          (r - U) ^ 2 * (D + 64 - D * U * r) ^ 2) = 0 := by linear_combination hsq
      have hpoly : D * (D + 64) * (U ^ 2 + 6 * U * r + r ^ 2) ^ 2 -
          (r - U) ^ 2 * (D + 64 - D * U * r) ^ 2 =
          -(U * r - U - r - 3) * (U * r + U + r - 3) * Q6 := by simp only [D, Q6]; ring
      rwa [hpoly] at hsub
    exact (mul_eq_zero.mp hX4).resolve_left (pow_ne_zero 4 hXne)
  have hSpur1 : -(U * r - U - r - 3) ≠ 0 := fun h ↦ by
    have h0 := congrArg (coeff 0) h
    rw [map_neg, map_sub, map_sub, map_sub, coeff_mul_zero, map_zero,
      show (3 : ℤ⟦X⟧) = C 3 from rfl, coeff_C, hU0, hr0] at h0
    norm_num at h0
  have hRel1 : U * r + U + r - 3 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right
      (q6_ne_zero_of_low_coeffs hU0 hU1 hU2 hr0 hr1 hr2))).resolve_left hSpur1
  have hRel2 : w * (r - 1) = X * (r + 3) := by
    have hUsub : U * (r + 1) = 3 - r := by linear_combination hRel1
    have h1mU2 : (1 - U ^ 2) * (r + 1) ^ 2 = 8 * (r - 1) := by
      calc (1 - U ^ 2) * (r + 1) ^ 2 = (r + 1) ^ 2 - (U * (r + 1)) ^ 2 := by ring
        _ = (r + 1) ^ 2 - (3 - r) ^ 2 := by rw [hUsub]
        _ = 8 * (r - 1) := by ring
    have h8 : 8 * (r + 1) * ((r - 1) ^ 2 * (w ^ 2 - X ^ 2) - 8 * X ^ 2 * (r + 1)) = 0 := by
      have hm := congrArg (· * (r + 1) ^ 2) htriple
      have hL : (r ^ 2 - 1) * (1 - U ^ 2) * (w ^ 2 - X ^ 2) * (r + 1) ^ 2 =
          8 * (r + 1) * ((r - 1) ^ 2 * (w ^ 2 - X ^ 2)) := by
        calc (r ^ 2 - 1) * (1 - U ^ 2) * (w ^ 2 - X ^ 2) * (r + 1) ^ 2
            = (r ^ 2 - 1) * ((1 - U ^ 2) * (r + 1) ^ 2) * (w ^ 2 - X ^ 2) := by ring
          _ = (r ^ 2 - 1) * (8 * (r - 1)) * (w ^ 2 - X ^ 2) := by rw [h1mU2]
          _ = 8 * (r + 1) * ((r - 1) ^ 2 * (w ^ 2 - X ^ 2)) := by ring
      linear_combination hm - hL
    have hrp1 : 8 * (r + 1) ≠ 0 := fun h ↦ by
      have h0 := congrArg (coeff 0) h
      rw [show (8 : ℤ⟦X⟧) = C 8 from rfl, coeff_C_mul, map_add, hr0, coeff_one, map_zero] at h0
      norm_num at h0
    have hsq0 : (w * (r - 1) - X * (r + 3)) * (w * (r - 1) + X * (r + 3)) = 0 := by
      have hbase := (mul_eq_zero.mp h8).resolve_left hrp1
      linear_combination hbase
    have hsum_ne : w * (r - 1) + X * (r + 3) ≠ 0 := fun h ↦ by
      have h1 := congrArg (coeff 1) h
      rw [map_add, map_zero, coeff_mul_one, coeff_succ_X_mul, map_sub, map_sub, map_add,
        coeff_one, coeff_one, show (3 : ℤ⟦X⟧) = C 3 from rfl, coeff_C, hr0, hr1, hw0] at h1
      norm_num at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq0).resolve_right hsum_ne)
  exact ⟨hRel1, hRel2⟩

private lemma jacobi_int :
    ramanujanPhi ℤ ^ 4 - rescale (-1) (ramanujanPhi ℤ) ^ 4 =
      16 * X * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using
    ramanujanPhi_pow_four_sub_rescale_neg_one (R := ℤ)

private lemma jacobi_expand_three_int :
    expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 -
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 =
      16 * X ^ 3 * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4 := by
  have h := congrArg (expand 3 (NeZero.ne 3)) jacobi_int
  rw [map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat, expand_X, map_pow,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl] at h
  exact h

private lemma degree_three_unit_relations_int :
    let φ := ramanujanPhi ℤ
    let φ3 := expand 3 (NeZero.ne 3) (ramanujanPhi ℤ)
    let φm := rescale (-1) (ramanujanPhi ℤ)
    let φm3 := expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))
    let ψ2 := expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)
    let ψ6 := expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)
    φm ^ 2 * (φ ^ 2 + φ3 ^ 2) = φm3 ^ 2 * (3 * φ3 ^ 2 - φ ^ 2) ∧
      ψ2 ^ 2 * (φ ^ 2 - φ3 ^ 2) = X * ψ6 ^ 2 * (φ ^ 2 + 3 * φ3 ^ 2) := by
  intro φ φ3 φm φm3 ψ2 ψ6
  have huφ3 : IsUnit φ3 := isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_expand, constantCoeff_ramanujanPhi]; exact isUnit_one)
  have huφm3 : IsUnit φm3 := isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_expand, constantCoeff_rescale_eq, constantCoeff_ramanujanPhi]
    exact isUnit_one)
  have huψ6 : IsUnit ψ6 := isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_expand, constantCoeff_ramanujanPsi]; exact isUnit_one)
  set r := φ ^ 2 * Ring.inverse (φ3 ^ 2); set U := φm ^ 2 * Ring.inverse (φm3 ^ 2)
  set w := ψ2 ^ 2 * Ring.inverse (ψ6 ^ 2); set p := φm3 ^ 4 * Ring.inverse (φ3 ^ 4)
  have hr_mul : r * φ3 ^ 2 = φ ^ 2 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (huφ3.pow 2), mul_one]
  have hU_mul : U * φm3 ^ 2 = φm ^ 2 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (huφm3.pow 2), mul_one]
  have hw_mul : w * ψ6 ^ 2 = ψ2 ^ 2 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (huψ6.pow 2), mul_one]
  have hp_mul : p * φ3 ^ 4 = φm3 ^ 4 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (huφ3.pow 4), mul_one]
  have htriple : (r ^ 2 - 1) * (1 - U ^ 2) * (w ^ 2 - X ^ 2) = 64 * X ^ 2 := by
    refine (((huφ3.pow 4).mul (huφm3.pow 4)).mul (huψ6.pow 4)).mul_right_cancel ?_
    calc (r ^ 2 - 1) * (1 - U ^ 2) * (w ^ 2 - X ^ 2) * (φ3 ^ 4 * φm3 ^ 4 * ψ6 ^ 4)
        = ((r * φ3 ^ 2) ^ 2 - φ3 ^ 4) * (φm3 ^ 4 - (U * φm3 ^ 2) ^ 2) *
            ((w * ψ6 ^ 2) ^ 2 - X ^ 2 * ψ6 ^ 4) := by ring
      _ = (φ ^ 4 - φ3 ^ 4) * (φm3 ^ 4 - φm ^ 4) * (ψ2 ^ 4 - X ^ 2 * ψ6 ^ 4) := by
            rw [hr_mul, hU_mul, hw_mul]; ring
      _ = 64 * X ^ 2 * (φ3 ^ 4 * φm3 ^ 4 * ψ6 ^ 4) := by rw [cleared_cube_triple_int]; ring
  have hJac1 : φ ^ 4 - φm ^ 4 = 16 * X * ψ2 ^ 4 := jacobi_int
  have hJac3 : φ3 ^ 4 - φm3 ^ 4 = 16 * X ^ 3 * ψ6 ^ 4 := jacobi_expand_three_int
  have h1mp : (1 - p) * φ3 ^ 4 = 16 * X ^ 3 * ψ6 ^ 4 := by
    calc (1 - p) * φ3 ^ 4 = φ3 ^ 4 - p * φ3 ^ 4 := by ring
      _ = 16 * X ^ 3 * ψ6 ^ 4 := by rw [hp_mul, hJac3]
  have hJac_rel : X ^ 2 * (r ^ 2 - p * U ^ 2) = (1 - p) * w ^ 2 := by
    refine (huφ3.pow 4).mul_right_cancel ?_
    calc X ^ 2 * (r ^ 2 - p * U ^ 2) * φ3 ^ 4
        = X ^ 2 * ((r * φ3 ^ 2) ^ 2 - (p * φ3 ^ 4) * U ^ 2) := by ring
      _ = X ^ 2 * (φ ^ 4 - (U * φm3 ^ 2) ^ 2) := by rw [hr_mul, hp_mul]; ring
      _ = X ^ 2 * (φ ^ 4 - φm ^ 4) := by rw [hU_mul]; ring
      _ = 16 * X ^ 3 * (w * ψ6 ^ 2) ^ 2 := by rw [hJac1, hw_mul]; ring
      _ = (16 * X ^ 3 * ψ6 ^ 4) * w ^ 2 := by ring
      _ = (1 - p) * w ^ 2 * φ3 ^ 4 := by rw [← h1mp]; ring
  have hLeg_sq : (X * r + (1 - p) * w - X * U * p) ^ 2 = 4 * X * r * (1 - p) * w := by
    have hLeg : φ * φ3 - φm * φm3 = 4 * X * ψ2 * ψ6 := by
      simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using
        ramanujanPhi_mul_expand_three_sub_rescale_neg_one (R := ℤ)
    have hsq1 : (φ * φ3 - 4 * X * ψ2 * ψ6) ^ 2 = (φm * φm3) ^ 2 := by
      have h : φ * φ3 - 4 * X * ψ2 * ψ6 = φm * φm3 := by linear_combination hLeg
      rw [h]
    have hsq2 : (φ ^ 2 * φ3 ^ 2 + 16 * X ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 - φm ^ 2 * φm3 ^ 2) ^ 2 =
        64 * X ^ 2 * φ ^ 2 * φ3 ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 := by
      have h : φ ^ 2 * φ3 ^ 2 + 16 * X ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 - φm ^ 2 * φm3 ^ 2 =
          8 * X * φ * φ3 * ψ2 * ψ6 := by linear_combination hsq1
      rw [h]; ring
    refine (huφ3.pow 8).mul_right_cancel ?_
    have hL : (X * r + (1 - p) * w - X * U * p) * φ3 ^ 4 =
        X * (φ ^ 2 * φ3 ^ 2 + 16 * X ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 - φm ^ 2 * φm3 ^ 2) := by
      calc (X * r + (1 - p) * w - X * U * p) * φ3 ^ 4
          = X * (r * φ3 ^ 2) * φ3 ^ 2 + ((1 - p) * φ3 ^ 4) * w - X * U * (p * φ3 ^ 4) := by ring
        _ = X * φ ^ 2 * φ3 ^ 2 + 16 * X ^ 3 * (w * ψ6 ^ 2) * ψ6 ^ 2 -
              X * (U * φm3 ^ 2) * φm3 ^ 2 := by rw [hr_mul, h1mp, hp_mul]; ring
        _ = X * (φ ^ 2 * φ3 ^ 2 + 16 * X ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 - φm ^ 2 * φm3 ^ 2) := by
              rw [hw_mul, hU_mul]; ring
    calc (X * r + (1 - p) * w - X * U * p) ^ 2 * φ3 ^ 8
        = ((X * r + (1 - p) * w - X * U * p) * φ3 ^ 4) ^ 2 := by ring
      _ = 64 * X ^ 4 * φ ^ 2 * φ3 ^ 2 * ψ2 ^ 2 * ψ6 ^ 2 := by
            rw [hL]; linear_combination X ^ 2 * hsq2
      _ = 4 * X * (r * φ3 ^ 2) * (16 * X ^ 3 * ψ6 ^ 4) * w * φ3 ^ 2 := by
            rw [hr_mul, ← hw_mul]; ring
      _ = 4 * X * r * (1 - p) * w * φ3 ^ 8 := by rw [← h1mp]; ring
  have hφ0 : coeff 0 φ = 1 := coeff_ramanujanPhi_zero ℤ
  have hφ1 : coeff 1 φ = 2 := by simpa [φ] using coeff_ramanujanPhi_sq ℤ (m := 1) one_ne_zero
  have hφ2 : coeff 2 φ = 0 := by simp [φ, coeff_ramanujanPhi]
  have hsq_c : ∀ {f : ℤ⟦X⟧} {c1 : ℤ}, coeff 0 f = 1 → coeff 1 f = c1 → coeff 2 f = 0 →
      coeff 0 (f ^ 2) = 1 ∧ coeff 1 (f ^ 2) = 2 * c1 ∧ coeff 2 (f ^ 2) = c1 ^ 2 := by
    intro f c1 h0 h1 h2
    refine ⟨by rw [sq, coeff_mul_zero, h0, mul_one], by rw [sq, coeff_mul_one, h0, h1]; ring,
      by rw [sq, coeff_mul_two, h0, h1, h2]; ring⟩
  have hφ2_c := hsq_c hφ0 hφ1 hφ2
  have hφm2_c := hsq_c (f := φm) (c1 := -2)
    (by rw [coeff_rescale, pow_zero, one_mul, hφ0])
    (by rw [coeff_rescale, pow_one, hφ1]; norm_num)
    (by rw [coeff_rescale, hφ2, mul_zero])
  have hφ32_c := hsq_c (f := φ3) (c1 := 0)
    (by rw [coeff_zero_eq_constantCoeff, constantCoeff_expand, constantCoeff_ramanujanPhi])
    (coeff_expand_of_not_dvd 3 (NeZero.ne 3) φ (by decide : ¬ 3 ∣ 1))
    (coeff_expand_of_not_dvd 3 (NeZero.ne 3) φ (by decide : ¬ 3 ∣ 2))
  have hφm32_c := hsq_c (f := φm3) (c1 := 0)
    (by rw [coeff_zero_eq_constantCoeff, constantCoeff_expand, constantCoeff_rescale_eq,
      constantCoeff_ramanujanPhi])
    (coeff_expand_of_not_dvd 3 (NeZero.ne 3) φm (by decide : ¬ 3 ∣ 1))
    (coeff_expand_of_not_dvd 3 (NeZero.ne 3) φm (by decide : ¬ 3 ∣ 2))
  have hr_c := coeff_two_of_mul_eq_one_zero_zero hφ32_c.1 (by norm_num [hφ32_c.2.1])
    (by norm_num [hφ32_c.2.2]) hr_mul
  have hU_c := coeff_two_of_mul_eq_one_zero_zero hφm32_c.1 (by norm_num [hφm32_c.2.1])
    (by norm_num [hφm32_c.2.2]) hU_mul
  have hw0 : coeff 0 w = 1 := by
    have h := congrArg constantCoeff hw_mul
    simp only [ψ6, ψ2, map_mul, map_pow, constantCoeff_expand, constantCoeff_ramanujanPsi,
      one_pow, mul_one] at h
    rwa [← coeff_zero_eq_constantCoeff] at h
  obtain ⟨hRel1, hRel2⟩ := degree_three_unit_eqs htriple hJac_rel hLeg_sq
    (hr_c.1.trans hφ2_c.1) (hr_c.2.1.trans (by norm_num [hφ2_c.2.1]))
    (hr_c.2.2.trans (by norm_num [hφ2_c.2.2])) (hU_c.1.trans hφm2_c.1)
    (hU_c.2.1.trans (by norm_num [hφm2_c.2.1])) (hU_c.2.2.trans (by norm_num [hφm2_c.2.2])) hw0
  refine ⟨?_, ?_⟩
  · calc φm ^ 2 * (φ ^ 2 + φ3 ^ 2)
        = (U * φm3 ^ 2) * (r * φ3 ^ 2 + φ3 ^ 2) := by rw [hU_mul, hr_mul]
      _ = φm3 ^ 2 * ((3 - r) * φ3 ^ 2) := by linear_combination φm3 ^ 2 * φ3 ^ 2 * hRel1
      _ = φm3 ^ 2 * (3 * φ3 ^ 2 - φ ^ 2) := by rw [← hr_mul]; ring
  · calc ψ2 ^ 2 * (φ ^ 2 - φ3 ^ 2)
        = ψ6 ^ 2 * φ3 ^ 2 * (w * (r - 1)) := by rw [← hw_mul, ← hr_mul]; ring
      _ = X * ψ6 ^ 2 * (r * φ3 ^ 2 + 3 * φ3 ^ 2) := by rw [hRel2]; ring
      _ = X * ψ6 ^ 2 * (φ ^ 2 + 3 * φ3 ^ 2) := by rw [hr_mul]

/-- Fundamental degree-$3$ algebraic relation between $\varphi(X)$, $\varphi(X^3)$, $\varphi(-X)$,
and $\varphi(-X^3)$ over any commutative ring `R`:
$\varphi(-X)^2 (\varphi(X)^2 + \varphi(X^3)^2) =
\varphi(-X^3)^2 (3\varphi(X^3)^2 - \varphi(X)^2)$. -/
theorem rescale_neg_one_ramanujanPhi_sq_mul_add_expand_three {R : Type*} [CommRing R] :
    rescale (-1) (ramanujanPhi R) ^ 2 *
        (ramanujanPhi R ^ 2 + expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2) =
      expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) ^ 2 *
        ((3 : ℕ) • expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 - ramanujanPhi R ^ 2) := by
  have h := congrArg (map (Int.castRingHom R)) degree_three_unit_relations_int.1
  simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_expand, map_rescale_eq, map_neg,
    map_one, map_ramanujanPhi, nsmul_eq_mul, Nat.cast_ofNat] using h

/-- Fundamental degree-$3$ algebraic relation between $\psi(X^2)$, $\psi(X^6)$, $\varphi(X)$,
and $\varphi(X^3)$ over any commutative ring `R`:
$\psi(X^2)^2 (\varphi(X)^2 - \varphi(X^3)^2) = X \psi(X^6)^2 (\varphi(X)^2 + 3\varphi(X^3)^2)$. -/
theorem expand_two_ramanujanPsi_sq_mul_sub_expand_three {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 2 *
        (ramanujanPhi R ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2) =
      X * expand 6 (NeZero.ne 6) (ramanujanPsi R) ^ 2 *
        (ramanujanPhi R ^ 2 + (3 : ℕ) • expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2) := by
  have h := congrArg (map (Int.castRingHom R)) degree_three_unit_relations_int.2
  simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_X, map_expand, map_ramanujanPhi,
    map_ramanujanPsi, nsmul_eq_mul, Nat.cast_ofNat] using h

end DegreeThreeRelations

/-! ### Part 4: Alaca–Alaca–Williams Parameters and the Six Parameterizations -/

section AlacaParameterization

/-- First Alaca–Alaca–Williams parameter $s(X) = \varphi(X^3)^3 / \varphi(X)$ in
`R⟦X⟧`. -/
noncomputable def aawS (R : Type*) [CommRing R] : R⟦X⟧ :=
  expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 3 * Ring.inverse (ramanujanPhi R)

/-- Unfolding lemma for `PowerSeries.aawS`. -/
theorem aawS_def (R : Type*) [CommRing R] :
    aawS R = expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 3 * Ring.inverse (ramanujanPhi R) := by
  rfl

/-- Defining multiplication relation $s(X)\,\varphi(X) = \varphi(X^3)^3$. -/
theorem aawS_mul_ramanujanPhi (R : Type*) [CommRing R] :
    aawS R * ramanujanPhi R = expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 3 := by
  rw [aawS_def, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_ramanujanPhi R), mul_one]

/-- The constant coefficient of `aawS R` is `1`. -/
@[simp]
theorem constantCoeff_aawS (R : Type*) [CommRing R] : constantCoeff (aawS R) = 1 := by
  have h := congrArg constantCoeff (aawS_mul_ramanujanPhi R)
  simp only [map_mul, map_pow, constantCoeff_ramanujanPhi, constantCoeff_expand, mul_one,
    one_pow] at h
  exact h

/-- `aawS R` is a unit in `R⟦X⟧`. -/
theorem isUnit_aawS (R : Type*) [CommRing R] : IsUnit (aawS R) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_aawS]; exact isUnit_one)

/-- Coefficientwise homomorphism `PowerSeries.map φ` preserves `aawS`. -/
@[simp]
theorem map_aawS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (aawS R) = aawS S := by
  rw [aawS_def, aawS_def, map_mul, map_pow, map_expand, map_ringInverse_of_isUnit φ
    (isUnit_ramanujanPhi R), map_ramanujanPhi]

/-- Second Alaca–Alaca–Williams unit parameter $t(X) \in R\llbracket X \rrbracket$, characterized
over $\mathbb{Z}$ by $4 X t(X) \varphi(X^3)^2 = \varphi(X)^2 - \varphi(X^3)^2$ and transferred to
any commutative ring `R` via the canonical map $\mathbb{Z} \to R$. -/
noncomputable def aawT (R : Type*) [CommRing R] : R⟦X⟧ :=
  map (Int.castRingHom R)
    ((mk fun n ↦
        coeff (n + 1) (ramanujanPhi ℤ ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) / 4) *
      Ring.inverse (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2))

/-- Unfolding lemma for `PowerSeries.aawT`. -/
theorem aawT_def (R : Type*) [CommRing R] :
    aawT R =
      map (Int.castRingHom R)
        ((mk fun n ↦
            coeff (n + 1) (ramanujanPhi ℤ ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) / 4) *
          Ring.inverse (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2)) := by
  rfl

private lemma aawT_int_spec :
    4 * (X * aawT ℤ * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) =
      ramanujanPhi ℤ ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2 := by
  set D : ℤ⟦X⟧ := ramanujanPhi ℤ ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2
  set S : ℤ⟦X⟧ := mk fun n ↦ if n = 0 then 0 else if Nat.sqrt n ^ 2 = n then 1 else 0
  have hphiS : ramanujanPhi ℤ = 1 + 2 * S := by
    ext n
    rw [coeff_ramanujanPhi, map_add, coeff_one, show (2 : ℤ⟦X⟧) = C 2 from rfl, coeff_C_mul,
      coeff_mk]
    split_ifs <;> ring
  have hD4 : D = 4 * ((S + S ^ 2) - expand 3 (NeZero.ne 3) (S + S ^ 2)) := by
    have h1 : ramanujanPhi ℤ ^ 2 - 1 = 4 * (S + S ^ 2) := by rw [hphiS]; ring
    have h3 : expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2 - 1 =
        4 * expand 3 (NeZero.ne 3) (S + S ^ 2) := by
      have h := congrArg (expand 3 (NeZero.ne 3)) h1
      simpa only [map_sub, map_pow, map_one, map_mul, map_ofNat] using h
    linear_combination h1 - h3
  have hdvd : ∀ k : ℕ, (4 : ℤ) ∣ coeff k D := fun k ↦ by
    rw [hD4, show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul]; exact dvd_mul_right 4 _
  have hD0 : coeff 0 D = 0 := by
    simp [D, coeff_zero_eq_constantCoeff, constantCoeff_expand, constantCoeff_ramanujanPhi]
  have hnum : 4 * (X * mk fun n ↦ coeff (n + 1) D / 4) = D := by
    ext n
    cases n with
    | zero =>
      rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_zero_X_mul, mul_zero, hD0]
    | succ n =>
      rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_succ_X_mul, coeff_mk]
      exact Int.mul_ediv_cancel' (hdvd (n + 1))
  have hu : IsUnit (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) :=
    (isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_expand, constantCoeff_ramanujanPhi]; exact isUnit_one)).pow 2
  have haawT_int : aawT ℤ =
      (mk fun n ↦ coeff (n + 1) D / 4) *
        Ring.inverse (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) := by
    rw [aawT_def, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, map_id]; rfl
  rw [haawT_int]
  calc 4 * (X * ((mk fun n ↦ coeff (n + 1) D / 4) *
          Ring.inverse (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2)) *
          expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2)
      = 4 * (X * mk fun n ↦ coeff (n + 1) D / 4) *
          (Ring.inverse (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) *
            expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) := by ring
    _ = D := by rw [hnum, Ring.inverse_mul_cancel _ hu, mul_one]

/-- Coefficientwise homomorphism `PowerSeries.map φ` preserves `aawT`. -/
@[simp]
theorem map_aawT {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (aawT R) = aawT S := by
  rw [aawT_def, aawT_def]
  ext n
  rw [coeff_map, coeff_map, coeff_map, ← RingHom.comp_apply,
    show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

/-- The constant coefficient of `aawT R` is `1`. -/
@[simp]
theorem constantCoeff_aawT (R : Type*) [CommRing R] : constantCoeff (aawT R) = 1 := by
  have h1 : constantCoeff (aawT ℤ) = 1 := by
    have h := congrArg (coeff 1) aawT_int_spec
    have hφ1 : coeff 1 (ramanujanPhi ℤ ^ 2) = 4 := by
      rw [sq, coeff_mul_one, coeff_ramanujanPhi_zero,
        show coeff 1 (ramanujanPhi ℤ) = 2 by
          simpa using coeff_ramanujanPhi_sq ℤ (m := 1) one_ne_zero]; ring
    have hφ31 : coeff 1 (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 2) = 0 := by
      rw [sq, coeff_mul_one,
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) (ramanujanPhi ℤ) (by decide : ¬ 3 ∣ 1)]; ring
    rw [map_sub, hφ1, hφ31, sub_zero, show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul,
      mul_assoc X, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul, map_pow,
      constantCoeff_expand, constantCoeff_ramanujanPhi, one_pow, mul_one] at h
    omega
  rw [← map_aawT (Int.castRingHom R), ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff, h1, map_one]

/-- `aawT R` is a unit in `R⟦X⟧`. -/
theorem isUnit_aawT (R : Type*) [CommRing R] : IsUnit (aawT R) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_aawT]; exact isUnit_one)

/-- Defining relation $4 X t(X) \varphi(X^3)^2 = \varphi(X)^2 - \varphi(X^3)^2$ over any
commutative ring `R`. -/
theorem four_nsmul_X_mul_aawT_mul_expand_three_ramanujanPhi_sq (R : Type*) [CommRing R] :
    (4 : ℕ) • (X * aawT R * expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2) =
      ramanujanPhi R ^ 2 - expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 := by
  have h := congrArg (map (Int.castRingHom R)) aawT_int_spec
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_X, map_expand, map_ramanujanPhi, map_aawT,
    nsmul_eq_mul, Nat.cast_ofNat] using h

private lemma theta_pow_four_aaw_int :
    let s := aawS ℤ; let t := aawT ℤ
    let A := 1 - 2 * (X * t); let B := 1 + X * t
    let C := 1 + 2 * (X * t); let D := 1 + 4 * (X * t)
    expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 = s ^ 2 * D ∧
    ramanujanPhi ℤ ^ 4 = s ^ 2 * D ^ 3 ∧
    expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 = s ^ 2 * A * C ^ 3 ∧
    rescale (-1) (ramanujanPhi ℤ) ^ 4 = s ^ 2 * A ^ 3 * C ∧
    expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4 = s ^ 2 * t ^ 3 * B ∧
    expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 = s ^ 2 * t * B ^ 3 := by
  intro s t A B C D
  set φ := ramanujanPhi ℤ; set φ3 := expand 3 (NeZero.ne 3) (ramanujanPhi ℤ)
  set φm := rescale (-1) (ramanujanPhi ℤ)
  set φm3 := expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))
  set ψ2 := expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)
  set ψ6 := expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)
  have hφ_sq : φ ^ 2 = φ3 ^ 2 * D := by
    have h := aawT_int_spec; simp only [D, t]; linear_combination -h
  have hφ3_4 : φ3 ^ 4 = s ^ 2 * D := by
    refine ((isUnit_ramanujanPhi ℤ).pow 2).mul_right_cancel ?_
    calc φ3 ^ 4 * φ ^ 2 = (φ3 ^ 3) ^ 2 * D := by rw [hφ_sq]; ring
      _ = s ^ 2 * D * φ ^ 2 := by rw [← aawS_mul_ramanujanPhi]; ring
  have hφ_4 : φ ^ 4 = s ^ 2 * D ^ 3 := by
    calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
      _ = φ3 ^ 4 * D ^ 2 := by rw [hφ_sq]; ring
      _ = s ^ 2 * D ^ 3 := by rw [hφ3_4]; ring
  have hφ3_ne : φ3 ≠ 0 := (isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_expand, constantCoeff_ramanujanPhi]; exact isUnit_one)).ne_zero
  have hXne : (X : ℤ⟦X⟧) ≠ 0 := fun h ↦ by have := congrArg (coeff 1) h; simp at this
  have hofNat_ne : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : ℤ⟦X⟧) ≠ 0 := fun n _ h ↦ by
    have h0 := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at h0
    have hpos : 2 ≤ n := Nat.AtLeastTwo.prop
    have hn0 : (n : ℤ) = 0 := h0
    omega
  have hφm_ratio : φm ^ 2 * C = φm3 ^ 2 * A := by
    have hrel := degree_three_unit_relations_int.1; rw [hφ_sq] at hrel
    have h2 : (2 * φ3 ^ 2) * (φm ^ 2 * C - φm3 ^ 2 * A) = 0 := by
      simp only [A, C]; linear_combination hrel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (hofNat_ne 2) (pow_ne_zero 2 hφ3_ne)))
  have hψ_ratio : ψ2 ^ 2 * t = ψ6 ^ 2 * B := by
    have hrel := degree_three_unit_relations_int.2; rw [hφ_sq] at hrel
    have h4 : (4 * X * φ3 ^ 2) * (ψ2 ^ 2 * t - ψ6 ^ 2 * B) = 0 := by
      simp only [B]; linear_combination hrel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left
      (mul_ne_zero (mul_ne_zero (hofNat_ne 4) hXne) (pow_ne_zero 2 hφ3_ne)))
  have hJac1 : φ ^ 4 - φm ^ 4 = 16 * X * ψ2 ^ 4 := jacobi_int
  have hJac3 : φ3 ^ 4 - φm3 ^ 4 = 16 * X ^ 3 * ψ6 ^ 4 := jacobi_expand_three_int
  have hφm3_4 : φm3 ^ 4 = s ^ 2 * A * C ^ 3 := by
    have hlin : (C ^ 2 * B ^ 2 - (X * t) ^ 2 * A ^ 2) * (φm3 ^ 4 - s ^ 2 * A * C ^ 3) = 0 := by
      have h1 : X ^ 2 * t ^ 2 * C ^ 2 * φ ^ 4 - X ^ 2 * t ^ 2 * A ^ 2 * φm3 ^ 4 =
          C ^ 2 * B ^ 2 * (φ3 ^ 4 - φm3 ^ 4) := by
        calc X ^ 2 * t ^ 2 * C ^ 2 * φ ^ 4 - X ^ 2 * t ^ 2 * A ^ 2 * φm3 ^ 4
            = X ^ 2 * t ^ 2 * C ^ 2 * φ ^ 4 - X ^ 2 * t ^ 2 * (φm3 ^ 2 * A) ^ 2 := by ring
          _ = X ^ 2 * t ^ 2 * C ^ 2 * (φ ^ 4 - φm ^ 4) := by rw [← hφm_ratio]; ring
          _ = 16 * X ^ 3 * C ^ 2 * (ψ2 ^ 2 * t) ^ 2 := by rw [hJac1]; ring
          _ = C ^ 2 * B ^ 2 * (16 * X ^ 3 * ψ6 ^ 4) := by rw [hψ_ratio]; ring
          _ = C ^ 2 * B ^ 2 * (φ3 ^ 4 - φm3 ^ 4) := by rw [← hJac3]
      rw [hφ_4, hφ3_4] at h1
      have hpoly : D * C ^ 2 * (B ^ 2 - (X * t) ^ 2 * D ^ 2) =
          A * C ^ 3 * (C ^ 2 * B ^ 2 - (X * t) ^ 2 * A ^ 2) := by simp only [A, B, C, D]; ring
      linear_combination h1 + s ^ 2 * hpoly
    have hcoeff_ne : C ^ 2 * B ^ 2 - (X * t) ^ 2 * A ^ 2 ≠ 0 := fun h ↦ by
      have h0 := congrArg constantCoeff h; simp [A, B, C] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hcoeff_ne)
  have hφm_4 : φm ^ 4 = s ^ 2 * A ^ 3 * C := by
    have hCne : C ^ 2 ≠ 0 := fun h ↦ by have h0 := congrArg constantCoeff h; simp [C] at h0
    have hmul : C ^ 2 * (φm ^ 4 - s ^ 2 * A ^ 3 * C) = 0 := by
      calc C ^ 2 * (φm ^ 4 - s ^ 2 * A ^ 3 * C)
          = (φm3 ^ 2 * A) ^ 2 - s ^ 2 * A ^ 3 * C ^ 3 := by rw [← hφm_ratio]; ring
        _ = φm3 ^ 4 * A ^ 2 - s ^ 2 * A ^ 3 * C ^ 3 := by ring
        _ = 0 := by rw [hφm3_4]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hCne)
  have hψ6_4 : ψ6 ^ 4 = s ^ 2 * t ^ 3 * B := by
    have h16 : (16 * X ^ 3) * (ψ6 ^ 4 - s ^ 2 * t ^ 3 * B) = 0 := by
      have hsub : 16 * X ^ 3 * ψ6 ^ 4 = s ^ 2 * (D - A * C ^ 3) := by
        rw [← hJac3, hφ3_4, hφm3_4]; ring
      have hpoly : D - A * C ^ 3 = 16 * X ^ 3 * t ^ 3 * B := by simp only [A, B, C, D]; ring
      linear_combination hsub + s ^ 2 * hpoly
    exact sub_eq_zero.mp ((mul_eq_zero.mp h16).resolve_left
      (mul_ne_zero (hofNat_ne 16) (pow_ne_zero 3 hXne)))
  have hψ2_4 : ψ2 ^ 4 = s ^ 2 * t * B ^ 3 := by
    have hmul : t ^ 2 * (ψ2 ^ 4 - s ^ 2 * t * B ^ 3) = 0 := by
      calc t ^ 2 * (ψ2 ^ 4 - s ^ 2 * t * B ^ 3)
          = (ψ6 ^ 2 * B) ^ 2 - s ^ 2 * t ^ 3 * B ^ 3 := by rw [← hψ_ratio]; ring
        _ = ψ6 ^ 4 * B ^ 2 - s ^ 2 * t ^ 3 * B ^ 3 := by ring
        _ = 0 := by rw [hψ6_4]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (pow_ne_zero 2 (isUnit_aawT ℤ).ne_zero))
  exact ⟨hφ3_4, hφ_4, hφm3_4, hφm_4, hψ6_4, hψ2_4⟩

private lemma pentagonal_pow_24_theta_identities :
    pentagonalSeries ℤ ^ 24 =
      rescale (-1) (ramanujanPhi ℤ) ^ 16 * ramanujanPhi ℤ ^ 4 *
        expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 ∧
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 24 =
      ramanujanPhi ℤ ^ 8 * rescale (-1) (ramanujanPhi ℤ) ^ 8 *
        expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 8 ∧
    expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 24 =
      expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 16 *
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 *
        expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4 ∧
    expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 24 =
      expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 16 * ramanujanPhi ℤ ^ 4 *
        rescale (-1) (ramanujanPhi ℤ) ^ 4 ∧
    expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 24 =
      expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 8 *
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 8 *
        expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 8 ∧
    expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 24 =
      expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 16 *
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 := by
  have hf2 := ramanujanPhi_mul_rescale_neg_one_mul_expand_two_ramanujanPsi (R := ℤ)
  have hf1 := rescale_neg_one_ramanujanPhi_mul (R := ℤ)
  have hf4 := pent_mul_psi_expand (R := ℤ) (NeZero.ne 2) (NeZero.ne 4) rfl
  have h1 : pentagonalSeries ℤ ^ 24 =
      rescale (-1) (ramanujanPhi ℤ) ^ 16 * ramanujanPhi ℤ ^ 4 *
        expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 := by
    calc pentagonalSeries ℤ ^ 24
        = (rescale (-1) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) ^ 12 := by
            rw [hf1]; ring
      _ = rescale (-1) (ramanujanPhi ℤ) ^ 12 *
            (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3) ^ 4 := by ring
      _ = _ := by rw [← hf2]; ring
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 24 =
      ramanujanPhi ℤ ^ 8 * rescale (-1) (ramanujanPhi ℤ) ^ 8 *
        expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 8 := by
    calc expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 24
        = (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3) ^ 8 := by ring
      _ = _ := by rw [← hf2]; ring
  have h4 : expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 24 =
      expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 16 * ramanujanPhi ℤ ^ 4 *
        rescale (-1) (ramanujanPhi ℤ) ^ 4 := by
    calc expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 24
        = (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
            expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) ^ 12 := by rw [hf4]; ring
      _ = expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 12 *
            (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3) ^ 4 := by ring
      _ = _ := by rw [← hf2]; ring
  have h3 := congrArg (expand 3 (NeZero.ne 3)) h1
  have h6 := congrArg (expand 3 (NeZero.ne 3)) h2
  have h12 := congrArg (expand 3 (NeZero.ne 3)) h4
  simp only [map_pow, map_mul, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl] at h3 h6 h12
  exact ⟨h1, h2, h3, h4, h6, h12⟩

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_1 = E(X)$ over any commutative
ring `R`. -/
theorem pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    pentagonalSeries R ^ 24 =
      aawS R ^ 12 * aawT R * (1 - (2 : ℕ) • (X * aawT R)) ^ 12 *
        (1 + X * aawT R) ^ 3 * (1 + (2 : ℕ) • (X * aawT R)) ^ 4 *
        (1 + (4 : ℕ) • (X * aawT R)) ^ 3 := by
  have hint : pentagonalSeries ℤ ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ * (1 - 2 * (X * aawT ℤ)) ^ 12 * (1 + X * aawT ℤ) ^ 3 *
        (1 + 2 * (X * aawT ℤ)) ^ 4 * (1 + 4 * (X * aawT ℤ)) ^ 3 := by
    have ⟨_, hφ, _, hφm, _, hψ2⟩ := theta_pow_four_aaw_int
    calc pentagonalSeries ℤ ^ 24
        = (rescale (-1) (ramanujanPhi ℤ) ^ 4) ^ 4 * ramanujanPhi ℤ ^ 4 *
            expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4 := by
          rw [pentagonal_pow_24_theta_identities.1]; ring
      _ = _ := by rw [hφm, hφ, hψ2]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_pentagonalSeries,
    map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using congrArg (map (Int.castRingHom R)) hint

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_2 = E(X^2)$ over any commutative
ring `R`. -/
theorem expand_two_pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 24 =
      aawS R ^ 12 * aawT R ^ 2 * (1 - (2 : ℕ) • (X * aawT R)) ^ 6 *
        (1 + X * aawT R) ^ 6 * (1 + (2 : ℕ) • (X * aawT R)) ^ 2 *
        (1 + (4 : ℕ) • (X * aawT R)) ^ 6 := by
  have hint : expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ ^ 2 * (1 - 2 * (X * aawT ℤ)) ^ 6 * (1 + X * aawT ℤ) ^ 6 *
        (1 + 2 * (X * aawT ℤ)) ^ 2 * (1 + 4 * (X * aawT ℤ)) ^ 6 := by
    have ⟨_, hφ, _, hφm, _, hψ2⟩ := theta_pow_four_aaw_int
    calc expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 24
        = (ramanujanPhi ℤ ^ 4) ^ 2 * (rescale (-1) (ramanujanPhi ℤ) ^ 4) ^ 2 *
            (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4) ^ 2 := by
          rw [pentagonal_pow_24_theta_identities.2.1]; ring
      _ = _ := by rw [hφ, hφm, hψ2]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_expand,
    map_pentagonalSeries, map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (map (Int.castRingHom R)) hint

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_3 = E(X^3)$ over any commutative
ring `R`. -/
theorem expand_three_pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 24 =
      aawS R ^ 12 * aawT R ^ 3 * (1 - (2 : ℕ) • (X * aawT R)) ^ 4 *
        (1 + X * aawT R) * (1 + (2 : ℕ) • (X * aawT R)) ^ 12 *
        (1 + (4 : ℕ) • (X * aawT R)) := by
  have hint : expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ ^ 3 * (1 - 2 * (X * aawT ℤ)) ^ 4 * (1 + X * aawT ℤ) *
        (1 + 2 * (X * aawT ℤ)) ^ 12 * (1 + 4 * (X * aawT ℤ)) := by
    have ⟨hφ3, _, hφm3, _, hψ6, _⟩ := theta_pow_four_aaw_int
    calc expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 24
        = (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4) ^ 4 *
            expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 *
            expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4 := by
          rw [pentagonal_pow_24_theta_identities.2.2.1]; ring
      _ = _ := by rw [hφm3, hφ3, hψ6]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_expand,
    map_pentagonalSeries, map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (map (Int.castRingHom R)) hint

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_4 = E(X^4)$ over any commutative
ring `R`. -/
theorem expand_four_pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 24 =
      aawS R ^ 12 * aawT R ^ 4 * (1 - (2 : ℕ) • (X * aawT R)) ^ 3 *
        (1 + X * aawT R) ^ 12 * (1 + (2 : ℕ) • (X * aawT R)) *
        (1 + (4 : ℕ) • (X * aawT R)) ^ 3 := by
  have hint : expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ ^ 4 * (1 - 2 * (X * aawT ℤ)) ^ 3 * (1 + X * aawT ℤ) ^ 12 *
        (1 + 2 * (X * aawT ℤ)) * (1 + 4 * (X * aawT ℤ)) ^ 3 := by
    have ⟨_, hφ, _, hφm, _, hψ2⟩ := theta_pow_four_aaw_int
    calc expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 24
        = (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) ^ 4) ^ 4 * ramanujanPhi ℤ ^ 4 *
            rescale (-1) (ramanujanPhi ℤ) ^ 4 := by
          rw [pentagonal_pow_24_theta_identities.2.2.2.1]; ring
      _ = _ := by rw [hψ2, hφ, hφm]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_expand,
    map_pentagonalSeries, map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (map (Int.castRingHom R)) hint

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_6 = E(X^6)$ over any commutative
ring `R`. -/
theorem expand_six_pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 24 =
      aawS R ^ 12 * aawT R ^ 6 * (1 - (2 : ℕ) • (X * aawT R)) ^ 2 *
        (1 + X * aawT R) ^ 2 * (1 + (2 : ℕ) • (X * aawT R)) ^ 6 *
        (1 + (4 : ℕ) • (X * aawT R)) ^ 2 := by
  have hint : expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ ^ 6 * (1 - 2 * (X * aawT ℤ)) ^ 2 * (1 + X * aawT ℤ) ^ 2 *
        (1 + 2 * (X * aawT ℤ)) ^ 6 * (1 + 4 * (X * aawT ℤ)) ^ 2 := by
    have ⟨hφ3, _, hφm3, _, hψ6, _⟩ := theta_pow_four_aaw_int
    calc expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 24
        = (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4) ^ 2 *
            (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4) ^ 2 *
            (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4) ^ 2 := by
          rw [pentagonal_pow_24_theta_identities.2.2.2.2.1]; ring
      _ = _ := by rw [hφ3, hφm3, hψ6]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_expand,
    map_pentagonalSeries, map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (map (Int.castRingHom R)) hint

/-- Alaca–Alaca–Williams $24$-th power parameterization of $f_{12} = E(X^{12})$ over any
commutative ring `R`. -/
theorem expand_twelve_pentagonalSeries_pow_24_aaw {R : Type*} [CommRing R] :
    expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 24 =
      aawS R ^ 12 * aawT R ^ 12 * (1 - (2 : ℕ) • (X * aawT R)) *
        (1 + X * aawT R) ^ 4 * (1 + (2 : ℕ) • (X * aawT R)) ^ 3 *
        (1 + (4 : ℕ) • (X * aawT R)) := by
  have hint : expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 24 =
      aawS ℤ ^ 12 * aawT ℤ ^ 12 * (1 - 2 * (X * aawT ℤ)) * (1 + X * aawT ℤ) ^ 4 *
        (1 + 2 * (X * aawT ℤ)) ^ 3 * (1 + 4 * (X * aawT ℤ)) := by
    have ⟨hφ3, _, hφm3, _, hψ6, _⟩ := theta_pow_four_aaw_int
    calc expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 24
        = (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) ^ 4) ^ 4 *
            expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 *
            expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) ^ 4 := by
          rw [pentagonal_pow_24_theta_identities.2.2.2.2.2]; ring
      _ = _ := by rw [hψ6, hφ3, hφm3]; ring
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_X, map_expand,
    map_pentagonalSeries, map_aawS, map_aawT, nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (map (Int.castRingHom R)) hint

private lemma aaw_unitRpow_of_pow_24 {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {f : R⟦X⟧} (hf : constantCoeff f = 1) {e₁ e₂ e₃ e₄ e₅ e₆ : ℕ}
    {q₁ q₂ q₃ q₄ q₅ q₆ : ℚ}
    (hq₁ : (e₁ : ℚ) / 24 = q₁) (hq₂ : (e₂ : ℚ) / 24 = q₂) (hq₃ : (e₃ : ℚ) / 24 = q₃)
    (hq₄ : (e₄ : ℚ) / 24 = q₄) (hq₅ : (e₅ : ℚ) / 24 = q₅) (hq₆ : (e₆ : ℚ) / 24 = q₆)
    (h24 : f ^ 24 = aawS R ^ e₁ * aawT R ^ e₂ *
      (1 - (2 : ℕ) • (X * aawT R)) ^ e₃ * (1 + X * aawT R) ^ e₄ *
      (1 + (2 : ℕ) • (X * aawT R)) ^ e₅ * (1 + (4 : ℕ) • (X * aawT R)) ^ e₆) :
    f = unitRpow (aawS R) q₁ * unitRpow (aawT R) q₂ *
      unitRpow (1 - (2 : ℕ) • (X * aawT R)) q₃ *
      unitRpow (1 + X * aawT R) q₄ *
      unitRpow (1 + (2 : ℕ) • (X * aawT R)) q₅ *
      unitRpow (1 + (4 : ℕ) • (X * aawT R)) q₆ := by
  have : CharZero R := charZero_of_ratAlgebra
  subst hq₁ hq₂ hq₃ hq₄ hq₅ hq₆
  have hs : constantCoeff (aawS R) = 1 := constantCoeff_aawS R
  have ht : constantCoeff (aawT R) = 1 := constantCoeff_aawT R
  have hA : constantCoeff (1 - (2 : ℕ) • (X * aawT R)) = 1 := by simp
  have hB : constantCoeff (1 + X * aawT R) = 1 := by simp
  have hC : constantCoeff (1 + (2 : ℕ) • (X * aawT R)) = 1 := by simp
  have hD : constantCoeff (1 + (4 : ℕ) • (X * aawT R)) = 1 := by simp
  have h24q : (24 : ℚ) = ((24 : ℕ) : ℚ) := by norm_num
  have h24ne : (24 : ℕ) ≠ 0 := by decide
  refine eq_of_pow_eq_of_constantCoeff_eq_one h24ne hf ?_ ?_
  · simp
  · rw [h24, h24q]
    simp only [mul_pow, unitRpow_pow_cancel hs _ h24ne, unitRpow_pow_cancel ht _ h24ne,
      unitRpow_pow_cancel hA _ h24ne, unitRpow_pow_cancel hB _ h24ne,
      unitRpow_pow_cancel hC _ h24ne, unitRpow_pow_cancel hD _ h24ne]

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_1 = E(X)$ over any integral
domain `ℚ`-algebra `R`. -/
theorem pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] :
    pentagonalSeries R =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 24) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 2) *
        unitRpow (1 + X * aawT R) (1 / 8) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 6) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 8) :=
  aaw_unitRpow_of_pow_24 (constantCoeff_pentagonalSeries R) (e₁ := 12) (e₂ := 1) (e₃ := 12)
    (e₄ := 3) (e₅ := 4) (e₆ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simpa only [pow_one] using pentagonalSeries_pow_24_aaw (R := R))

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_2 = E(X^2)$ over any integral
domain `ℚ`-algebra `R`. -/
theorem expand_two_pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 12) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 4) *
        unitRpow (1 + X * aawT R) (1 / 4) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 12) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 4) :=
  aaw_unitRpow_of_pow_24 (by rw [constantCoeff_expand, constantCoeff_pentagonalSeries])
    (e₁ := 12) (e₂ := 2) (e₃ := 6) (e₄ := 6) (e₅ := 2) (e₆ := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (expand_two_pentagonalSeries_pow_24_aaw (R := R))

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_3 = E(X^3)$ over any integral
domain `ℚ`-algebra `R`. -/
theorem expand_three_pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 8) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 6) *
        unitRpow (1 + X * aawT R) (1 / 24) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 2) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 24) :=
  aaw_unitRpow_of_pow_24 (by rw [constantCoeff_expand, constantCoeff_pentagonalSeries])
    (e₁ := 12) (e₂ := 3) (e₃ := 4) (e₄ := 1) (e₅ := 12) (e₆ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [pow_one] using expand_three_pentagonalSeries_pow_24_aaw (R := R))

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_4 = E(X^4)$ over any integral
domain `ℚ`-algebra `R`. -/
theorem expand_four_pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] :
    expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 6) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 8) *
        unitRpow (1 + X * aawT R) (1 / 2) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 24) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 8) :=
  aaw_unitRpow_of_pow_24 (by rw [constantCoeff_expand, constantCoeff_pentagonalSeries])
    (e₁ := 12) (e₂ := 4) (e₃ := 3) (e₄ := 12) (e₅ := 1) (e₆ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [pow_one] using expand_four_pentagonalSeries_pow_24_aaw (R := R))

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_6 = E(X^6)$ over any integral
domain `ℚ`-algebra `R`. -/
theorem expand_six_pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] :
    expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 4) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 12) *
        unitRpow (1 + X * aawT R) (1 / 12) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 4) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 12) :=
  aaw_unitRpow_of_pow_24 (by rw [constantCoeff_expand, constantCoeff_pentagonalSeries])
    (e₁ := 12) (e₂ := 6) (e₃ := 2) (e₄ := 2) (e₅ := 6) (e₆ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (expand_six_pentagonalSeries_pow_24_aaw (R := R))

/-- Fractional-power Alaca–Alaca–Williams parameterization of $f_{12} = E(X^{12})$ over any
integral domain `ℚ`-algebra `R`. -/
theorem expand_twelve_pentagonalSeries_eq_aaw_unitRpow {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] :
    expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 2) *
        unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 24) *
        unitRpow (1 + X * aawT R) (1 / 6) *
        unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 8) *
        unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 24) :=
  aaw_unitRpow_of_pow_24 (by rw [constantCoeff_expand, constantCoeff_pentagonalSeries])
    (e₁ := 12) (e₂ := 12) (e₃ := 1) (e₄ := 4) (e₅ := 3) (e₆ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [pow_one] using expand_twelve_pentagonalSeries_pow_24_aaw (R := R))

end AlacaParameterization

end PowerSeries
