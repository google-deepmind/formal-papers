/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathbb{N}$-Rational Formal Power Series and Computable Rational Expressions

This module develops the theory of $\mathbb{N}$-rational formal power series over $\mathbb{Z}$
in the sense of Salomaa--Soittola (1978, Section II), together with computable syntactic
expressions, explicit polynomial-pair rational witnesses, cumulative growth series, and generating
functions of weighted linear sets.

## Main declarations

* `PowerSeries.isUnit_one_sub_of_constantCoeff_eq_zero`,
  `PowerSeries.one_sub_mul_ringInverse_of_constantCoeff_eq_zero`,
  `PowerSeries.ringInverse_mul_one_sub_of_constantCoeff_eq_zero`,
  `PowerSeries.constantCoeff_ringInverse_one_sub`,
  `PowerSeries.ringInverse_one_sub_eq_one_add_mul`,
  `PowerSeries.ringInverse_one_sub_X_pow_eq_mk`,
  `PowerSeries.coeff_ringInverse_one_sub_X_pow`,
  `PowerSeries.mk_sum_range_succ_eq_ringInverse_one_sub_X_mul`:
  quasi-inverses $(1 - h)^{-1}$ for power series with zero constant term, geometric power series
  $(1 - X^k)^{-1}$, and partial-sum (cumulative) multiplication by $(1 - X)^{-1}$.
* `PowerSeries.IsNRational`: inductive predicate for $\mathbb{N}$-rational series in
  `PowerSeries ℤ` generated from $0$ and $X$ by addition, multiplication, and the quasi-inverse
  star operation $h \mapsto (1 - h)^{-1}$ when $\mathrm{coeff}_0(h) = 0$.
* `PowerSeries.IsNRational.one`, `PowerSeries.IsNRational.X_pow`,
  `PowerSeries.IsNRational.ofNat`, `PowerSeries.IsNRational.nsmul`,
  `PowerSeries.IsNRational.pow`, `PowerSeries.IsNRational.sum`,
  `PowerSeries.IsNRational.prod`, `PowerSeries.IsNRational.geom`,
  `PowerSeries.IsNRational.polynomial_of_nonneg`, `PowerSeries.IsNRational.nonneg_coeff`,
  `PowerSeries.not_isNRational_neg_one`:
  closure properties, nonnegativity of coefficients, and non-membership of $-1$.
* `PowerSeries.NRationalExpr`, `PowerSeries.NRationalExpr.constantZero`,
  `PowerSeries.NRationalExpr.WellFormed`, `PowerSeries.NRationalExpr.eval`,
  `PowerSeries.NRationalExpr.toPolyPair`:
  computable syntax for $\mathbb{N}$-rational power series with a polynomial-pair witness
  $(p, q) \in \mathbb{Z}[X]^2$ satisfying $q(0) = 1$ and $q \cdot \mathrm{eval}(e) = p$,
  together with computable smart constructors `one`, `varPow`, `geom`, `ofNat`, `listSum`,
  `listProd`, `cumulExpr`, and `linearSetExpr`.
* `PowerSeries.isNRational_iff_exists_expr`, `PowerSeries.IsNRational.exists_poly_pair`:
  equivalence between `IsNRational` and well-formed `NRationalExpr` evaluations, and rationality
  over $\mathbb{Z}[X]$.
* `PowerSeries.cumulativeSeries_eq_ringInverse_one_sub_X_mul`,
  `PowerSeries.IsNRational.cumulative`,
  `PowerSeries.finite_weightedLinearSolutions`,
  `PowerSeries.mk_card_weightedLinearSolutions`,
  `PowerSeries.mk_card_weightedLinearSolutions_list`,
  `PowerSeries.NRationalExpr.eval_linearSetExpr_eq_mk_card`,
  `PowerSeries.isNRational_mk_card_weightedLinearSolutions`:
  cumulative (ball) growth series and weighted linear-set generating functions.

## Source correspondence

* A. Salomaa and M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, 1978, Chapter II.

## References

* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

section QuasiInverse

variable {R : Type*} [CommRing R]

/-- If a formal power series `h` over a commutative ring has zero constant term, then `1 - h` is
a unit in `PowerSeries R`. -/
private theorem isUnit_one_sub_of_constantCoeff_eq_zero {h : PowerSeries R}
    (hh : constantCoeff h = 0) : IsUnit (1 - h) := by
  rw [isUnit_iff_constantCoeff, map_sub, map_one, hh, sub_zero]
  exact isUnit_one

/-- For `h` with zero constant term, `(1 - h) * Ring.inverse (1 - h) = 1`. -/
theorem one_sub_mul_ringInverse_of_constantCoeff_eq_zero {h : PowerSeries R}
    (hh : constantCoeff h = 0) : (1 - h) * Ring.inverse (1 - h) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_sub_of_constantCoeff_eq_zero hh)

/-- For `h` with zero constant term, `Ring.inverse (1 - h) * (1 - h) = 1`. -/
theorem ringInverse_mul_one_sub_of_constantCoeff_eq_zero {h : PowerSeries R}
    (hh : constantCoeff h = 0) : Ring.inverse (1 - h) * (1 - h) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_sub_of_constantCoeff_eq_zero hh)

/-- The quasi-inverse `Ring.inverse (1 - h)` of a series with zero constant term has constant
term `1`. -/
theorem constantCoeff_ringInverse_one_sub {h : PowerSeries R}
    (hh : constantCoeff h = 0) : constantCoeff (Ring.inverse (1 - h)) = 1 := by
  have hmul := congrArg constantCoeff (one_sub_mul_ringInverse_of_constantCoeff_eq_zero hh)
  simpa [map_mul, map_sub, map_one, hh] using hmul

/-- The quasi-inverse satisfies the recursive identity
`Ring.inverse (1 - h) = 1 + h * Ring.inverse (1 - h)`. -/
theorem ringInverse_one_sub_eq_one_add_mul {h : PowerSeries R}
    (hh : constantCoeff h = 0) :
    Ring.inverse (1 - h) = 1 + h * Ring.inverse (1 - h) := by
  have hmul := one_sub_mul_ringInverse_of_constantCoeff_eq_zero hh
  have hsub : Ring.inverse (1 - h) - h * Ring.inverse (1 - h) = 1 := by
    simpa [sub_mul, one_mul] using hmul
  exact eq_add_of_sub_eq hsub

/-- For every `k ≥ 1`, the geometric power series `Ring.inverse (1 - X ^ k)` has coefficient `1`
at indices divisible by `k` and `0` otherwise. -/
theorem ringInverse_one_sub_X_pow_eq_mk {k : ℕ} (hk : 1 ≤ k) :
    Ring.inverse (1 - (X : PowerSeries R) ^ k) =
      mk fun n ↦ if k ∣ n then (1 : R) else 0 := by
  set g : PowerSeries R := mk fun n ↦ if k ∣ n then (1 : R) else 0
  have hmul : (1 - (X : PowerSeries R) ^ k) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_comm ((X : PowerSeries R) ^ k) g, coeff_mul_X_pow']
    simp only [g, coeff_mk, coeff_one]
    by_cases hn : n = 0
    · subst hn
      have hnot : ¬ k ≤ 0 := by omega
      simp [hnot]
    · by_cases hle : k ≤ n
      · have hdvd : k ∣ (n - k) ↔ k ∣ n := by
          conv_rhs => rw [← Nat.sub_add_cancel hle]
          exact (Nat.dvd_add_self_right).symm
        simp [hn, hle, hdvd]
      · have hndvd : ¬ k ∣ n := by
          intro hd
          exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
        simp [hn, hle, hndvd]
  have h0 : constantCoeff ((X : PowerSeries R) ^ k) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have hleft := ringInverse_mul_one_sub_of_constantCoeff_eq_zero h0
  calc
    Ring.inverse (1 - (X : PowerSeries R) ^ k)
        = Ring.inverse (1 - (X : PowerSeries R) ^ k) * ((1 - (X : PowerSeries R) ^ k) * g) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (1 - (X : PowerSeries R) ^ k) * (1 - (X : PowerSeries R) ^ k)) * g := by
          rw [mul_assoc]
    _ = g := by rw [hleft, one_mul]

/-- The `n`-th coefficient of `Ring.inverse (1 - X ^ k)` for `k ≥ 1` is `1` if `k ∣ n` and `0`
otherwise. -/
theorem coeff_ringInverse_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coeff n (Ring.inverse (1 - (X : PowerSeries R) ^ k)) =
      if k ∣ n then (1 : R) else 0 := by
  rw [ringInverse_one_sub_X_pow_eq_mk hk, coeff_mk]

/-- The geometric series `Ring.inverse (1 - X)` has all coefficients equal to `1`. -/
theorem ringInverse_one_sub_X_eq_mk_one :
    Ring.inverse (1 - (X : PowerSeries R)) = mk 1 := by
  ext n
  have h := coeff_ringInverse_one_sub_X_pow (R := R) (k := 1) le_rfl n
  rw [pow_one] at h
  rw [h, coeff_mk]
  simp

/-- Every coefficient of `Ring.inverse (1 - X)` equals `1`. -/
theorem coeff_ringInverse_one_sub_X (n : ℕ) :
    coeff n (Ring.inverse (1 - (X : PowerSeries R))) = 1 := by
  rw [ringInverse_one_sub_X_eq_mk_one, coeff_mk]
  rfl

/-- Multiplying a formal power series `mk a` by `Ring.inverse (1 - X)` yields its cumulative
partial-sum series `n ↦ ∑ k ∈ Finset.range (n + 1), a k`. -/
theorem mk_sum_range_succ_eq_ringInverse_one_sub_X_mul (a : ℕ → R) :
    mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) =
      Ring.inverse (1 - (X : PowerSeries R)) * mk a := by
  set B : PowerSeries R := mk fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hmul : (1 - (X : PowerSeries R)) * B = mk a := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_comm (X : PowerSeries R) B]
    have hX : coeff n (B * X) = if 1 ≤ n then coeff (n - 1) B else 0 := by
      simpa using coeff_mul_X_pow' B 1 n
    rw [hX]
    cases n with
    | zero =>
      simp [B]
    | succ m =>
      simp [B, Finset.sum_range_succ]
  have hleft := ringInverse_mul_one_sub_of_constantCoeff_eq_zero (R := R) (h := X) constantCoeff_X
  calc
    B = (Ring.inverse (1 - (X : PowerSeries R)) * (1 - (X : PowerSeries R))) * B := by
      rw [hleft, one_mul]
    _ = Ring.inverse (1 - (X : PowerSeries R)) * ((1 - (X : PowerSeries R)) * B) := by
      rw [mul_assoc]
    _ = Ring.inverse (1 - (X : PowerSeries R)) * mk a := by rw [hmul]

end QuasiInverse

section IsNRational

/-- The inductive class of $\mathbb{N}$-rational formal power series over $\mathbb{Z}$
(Salomaa--Soittola, 1978, Section II), generated from $0$ and $X$ by addition, multiplication,
and the quasi-inverse star operation $h \mapsto (1 - h)^{-1}$ for series $h$ with
`constantCoeff h = 0`. -/
inductive IsNRational : PowerSeries ℤ → Prop
  | zero : IsNRational 0
  | X : IsNRational PowerSeries.X
  | add {f g : PowerSeries ℤ} : IsNRational f → IsNRational g → IsNRational (f + g)
  | mul {f g : PowerSeries ℤ} : IsNRational f → IsNRational g → IsNRational (f * g)
  | star {h : PowerSeries ℤ} :
      IsNRational h → constantCoeff h = 0 → IsNRational (Ring.inverse (1 - h))

/-- The multiplicative identity `1` is $\mathbb{N}$-rational, realized as `(1 - 0)⁻¹`. -/
theorem IsNRational.one : IsNRational 1 := by
  have h := IsNRational.star IsNRational.zero (map_zero constantCoeff)
  simpa using h

/-- Every monomial `X ^ k` is $\mathbb{N}$-rational. -/
theorem IsNRational.X_pow : ∀ k : ℕ, IsNRational (PowerSeries.X ^ k)
  | 0 => by simpa using IsNRational.one
  | k + 1 => by
    rw [pow_succ]
    exact (IsNRational.X_pow k).mul IsNRational.X

/-- Every nonnegative integer constant `(n : PowerSeries ℤ)` is $\mathbb{N}$-rational. -/
theorem IsNRational.ofNat : ∀ n : ℕ, IsNRational (n : PowerSeries ℤ)
  | 0 => by simpa using IsNRational.zero
  | n + 1 => by
    rw [Nat.cast_succ]
    exact (IsNRational.ofNat n).add IsNRational.one

/-- Multiplying an $\mathbb{N}$-rational series by a natural number preserves
$\mathbb{N}$-rationality. -/
theorem IsNRational.nsmul (n : ℕ) {f : PowerSeries ℤ} (hf : IsNRational f) :
    IsNRational (n • f) := by
  rw [nsmul_eq_mul]
  exact (IsNRational.ofNat n).mul hf

/-- Every natural-number power of an $\mathbb{N}$-rational series is $\mathbb{N}$-rational. -/
theorem IsNRational.pow {f : PowerSeries ℤ} (hf : IsNRational f) :
    ∀ n : ℕ, IsNRational (f ^ n)
  | 0 => by simpa using IsNRational.one
  | n + 1 => by
    rw [pow_succ]
    exact (hf.pow n).mul hf

/-- Any finite sum of $\mathbb{N}$-rational series is $\mathbb{N}$-rational. -/
theorem IsNRational.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, IsNRational (f i)) : IsNRational (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsNRational.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any finite product of $\mathbb{N}$-rational series is $\mathbb{N}$-rational. -/
theorem IsNRational.prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, IsNRational (f i)) : IsNRational (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsNRational.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For every `k ≥ 1`, the geometric series `Ring.inverse (1 - X ^ k)` is
$\mathbb{N}$-rational. -/
theorem IsNRational.geom {k : ℕ} (hk : 1 ≤ k) :
    IsNRational (Ring.inverse (1 - (PowerSeries.X : PowerSeries ℤ) ^ k)) := by
  refine IsNRational.star (IsNRational.X_pow k) ?_
  rw [map_pow, constantCoeff_X, zero_pow (by omega)]

/-- Every polynomial with nonnegative integer coefficients embeds as an $\mathbb{N}$-rational
power series. -/
theorem IsNRational.polynomial_of_nonneg (p : Polynomial ℕ) :
    IsNRational (Polynomial.toPowerSeries (p.map (Nat.castRingHom ℤ))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.coe_add]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    have hC : C ((Nat.castRingHom ℤ) a) = (a : PowerSeries ℤ) := by
      change C (a : ℤ) = (a : PowerSeries ℤ)
      rw [map_natCast]
    rw [hC]
    exact (IsNRational.ofNat a).mul (IsNRational.X_pow n)

/-- Every coefficient of an $\mathbb{N}$-rational power series is nonnegative. -/
theorem IsNRational.nonneg_coeff {f : PowerSeries ℤ} (hf : IsNRational f) :
    ∀ n : ℕ, 0 ≤ coeff n f := by
  induction hf with
  | zero =>
    intro n
    simp
  | X =>
    intro n
    rw [coeff_X]
    split_ifs <;> norm_num
  | add _ _ ihf ihg =>
    intro n
    rw [map_add]
    exact add_nonneg (ihf n) (ihg n)
  | mul _ _ ihf ihg =>
    intro n
    rw [coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (ihf p.1) (ihg p.2)
  | @star h _ hh ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      rw [ringInverse_one_sub_eq_one_add_mul hh, map_add, coeff_one, coeff_mul]
      have h1 : (0 : ℤ) ≤ if n = 0 then 1 else 0 := by
        split_ifs <;> norm_num
      refine add_nonneg h1 (Finset.sum_nonneg fun p hp ↦ ?_)
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · have hc0 : coeff p.1 h = 0 := by
          rw [hp1, coeff_zero_eq_constantCoeff, hh]
        rw [hc0, zero_mul]
      · have hlt : p.2 < n := by omega
        exact mul_nonneg (ih p.1) (ihn p.2 hlt)

/-- The constant power series `-1` is not $\mathbb{N}$-rational. -/
theorem not_isNRational_neg_one : ¬ IsNRational (-1 : PowerSeries ℤ) := by
  intro h
  have h0 := h.nonneg_coeff 0
  simp at h0

end IsNRational

section NRationalExpr

/-- Concrete computable syntactic expressions for $\mathbb{N}$-rational formal power series. -/
inductive NRationalExpr : Type
  | zero
  | var
  | add (e₁ e₂ : NRationalExpr)
  | mul (e₁ e₂ : NRationalExpr)
  | star (e : NRationalExpr)
  deriving DecidableEq, Repr

namespace NRationalExpr

/-- Computable syntactic test deciding whether the evaluated series of a valid expression has
zero constant term. -/
def constantZero : NRationalExpr → Bool
  | .zero => true
  | .var => true
  | .add e₁ e₂ => e₁.constantZero && e₂.constantZero
  | .mul e₁ e₂ => e₁.constantZero || e₂.constantZero
  | .star _ => false

@[simp] theorem constantZero_zero : constantZero .zero = true := by rfl

@[simp] theorem constantZero_var : constantZero .var = true := by rfl

@[simp] theorem constantZero_add (e₁ e₂ : NRationalExpr) :
    constantZero (.add e₁ e₂) = (e₁.constantZero && e₂.constantZero) := by rfl

@[simp] theorem constantZero_mul (e₁ e₂ : NRationalExpr) :
    constantZero (.mul e₁ e₂) = (e₁.constantZero || e₂.constantZero) := by rfl

@[simp] theorem constantZero_star (e : NRationalExpr) : constantZero (.star e) = false := by rfl

/-- Well-formedness predicate for `NRationalExpr`, requiring every `star e` subexpression to have
zero constant term (`e.constantZero = true`). -/
def WellFormed : NRationalExpr → Prop
  | .zero => True
  | .var => True
  | .add e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .mul e₁ e₂ => e₁.WellFormed ∧ e₂.WellFormed
  | .star e => e.WellFormed ∧ e.constantZero = true

@[simp] theorem wellFormed_zero : WellFormed .zero := by trivial

@[simp] theorem wellFormed_var : WellFormed .var := by trivial

@[simp] theorem wellFormed_add (e₁ e₂ : NRationalExpr) :
    WellFormed (.add e₁ e₂) ↔ e₁.WellFormed ∧ e₂.WellFormed := by rfl

@[simp] theorem wellFormed_mul (e₁ e₂ : NRationalExpr) :
    WellFormed (.mul e₁ e₂) ↔ e₁.WellFormed ∧ e₂.WellFormed := by rfl

@[simp] theorem wellFormed_star (e : NRationalExpr) :
    WellFormed (.star e) ↔ e.WellFormed ∧ e.constantZero = true := by rfl

/-- Decidability of `NRationalExpr.WellFormed`. -/
instance instDecidablePredWellFormed : DecidablePred WellFormed
  | .zero => isTrue wellFormed_zero
  | .var => isTrue wellFormed_var
  | .add e₁ e₂ =>
    let _ := instDecidablePredWellFormed e₁
    let _ := instDecidablePredWellFormed e₂
    decidable_of_iff (e₁.WellFormed ∧ e₂.WellFormed) (wellFormed_add e₁ e₂).symm
  | .mul e₁ e₂ =>
    let _ := instDecidablePredWellFormed e₁
    let _ := instDecidablePredWellFormed e₂
    decidable_of_iff (e₁.WellFormed ∧ e₂.WellFormed) (wellFormed_mul e₁ e₂).symm
  | .star e =>
    let _ := instDecidablePredWellFormed e
    decidable_of_iff (e.WellFormed ∧ e.constantZero = true) (wellFormed_star e).symm

/-- Semantic evaluation of an `NRationalExpr` as a formal power series in `PowerSeries ℤ`. -/
noncomputable def eval : NRationalExpr → PowerSeries ℤ
  | .zero => 0
  | .var => PowerSeries.X
  | .add e₁ e₂ => e₁.eval + e₂.eval
  | .mul e₁ e₂ => e₁.eval * e₂.eval
  | .star e => Ring.inverse (1 - e.eval)

@[simp] theorem eval_zero : eval .zero = 0 := by rfl

@[simp] theorem eval_var : eval .var = PowerSeries.X := by rfl

@[simp] theorem eval_add (e₁ e₂ : NRationalExpr) :
    eval (.add e₁ e₂) = e₁.eval + e₂.eval := by rfl

@[simp] theorem eval_mul (e₁ e₂ : NRationalExpr) :
    eval (.mul e₁ e₂) = e₁.eval * e₂.eval := by rfl

@[simp] theorem eval_star (e : NRationalExpr) :
    eval (.star e) = Ring.inverse (1 - e.eval) := by rfl

/-- Explicit rational representation `(p, q) ∈ ℤ[X] × ℤ[X]` of an `NRationalExpr`, satisfying
`q.coeff 0 = 1` and `(q : PowerSeries ℤ) * e.eval = (p : PowerSeries ℤ)` whenever
`e.WellFormed`. -/
noncomputable def toPolyPair : NRationalExpr → Polynomial ℤ × Polynomial ℤ
  | .zero => (0, 1)
  | .var => (Polynomial.X, 1)
  | .add e₁ e₂ =>
    let pq₁ := e₁.toPolyPair
    let pq₂ := e₂.toPolyPair
    (pq₁.1 * pq₂.2 + pq₂.1 * pq₁.2, pq₁.2 * pq₂.2)
  | .mul e₁ e₂ =>
    let pq₁ := e₁.toPolyPair
    let pq₂ := e₂.toPolyPair
    (pq₁.1 * pq₂.1, pq₁.2 * pq₂.2)
  | .star e =>
    let pq := e.toPolyPair
    (pq.2, pq.2 - pq.1)

@[simp] theorem toPolyPair_zero : toPolyPair .zero = (0, 1) := by rfl

@[simp] theorem toPolyPair_var : toPolyPair .var = (Polynomial.X, 1) := by rfl

@[simp] theorem toPolyPair_add (e₁ e₂ : NRationalExpr) :
    toPolyPair (.add e₁ e₂) =
      (e₁.toPolyPair.1 * e₂.toPolyPair.2 + e₂.toPolyPair.1 * e₁.toPolyPair.2,
        e₁.toPolyPair.2 * e₂.toPolyPair.2) := by rfl

@[simp] theorem toPolyPair_mul (e₁ e₂ : NRationalExpr) :
    toPolyPair (.mul e₁ e₂) =
      (e₁.toPolyPair.1 * e₂.toPolyPair.1, e₁.toPolyPair.2 * e₂.toPolyPair.2) := by rfl

@[simp] theorem toPolyPair_star (e : NRationalExpr) :
    toPolyPair (.star e) = (e.toPolyPair.2, e.toPolyPair.2 - e.toPolyPair.1) := by rfl

private theorem eval_isNRational_and_constantZero :
    ∀ e : NRationalExpr, e.WellFormed →
      IsNRational e.eval ∧ (e.constantZero = true ↔ constantCoeff e.eval = 0)
  | .zero, _ => ⟨IsNRational.zero, by simp⟩
  | .var, _ => ⟨IsNRational.X, by simp⟩
  | .add e₁ e₂, h => by
    obtain ⟨h₁, h₂⟩ := (wellFormed_add e₁ e₂).mp h
    obtain ⟨hr₁, hz₁⟩ := eval_isNRational_and_constantZero e₁ h₁
    obtain ⟨hr₂, hz₂⟩ := eval_isNRational_and_constantZero e₂ h₂
    refine ⟨hr₁.add hr₂, ?_⟩
    simp only [constantZero_add, Bool.and_eq_true, eval_add, map_add, hz₁, hz₂]
    have hc₁ : 0 ≤ constantCoeff e₁.eval := by
      rw [← coeff_zero_eq_constantCoeff]
      exact hr₁.nonneg_coeff 0
    have hc₂ : 0 ≤ constantCoeff e₂.eval := by
      rw [← coeff_zero_eq_constantCoeff]
      exact hr₂.nonneg_coeff 0
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]
    · intro hsum
      exact ⟨by linarith, by linarith⟩
  | .mul e₁ e₂, h => by
    obtain ⟨h₁, h₂⟩ := (wellFormed_mul e₁ e₂).mp h
    obtain ⟨hr₁, hz₁⟩ := eval_isNRational_and_constantZero e₁ h₁
    obtain ⟨hr₂, hz₂⟩ := eval_isNRational_and_constantZero e₂ h₂
    refine ⟨hr₁.mul hr₂, ?_⟩
    simp only [constantZero_mul, Bool.or_eq_true, eval_mul, map_mul, mul_eq_zero, hz₁, hz₂]
  | .star e, h => by
    obtain ⟨he, hz⟩ := (wellFormed_star e).mp h
    obtain ⟨hr, hiff⟩ := eval_isNRational_and_constantZero e he
    have hc0 : constantCoeff e.eval = 0 := hiff.mp hz
    refine ⟨hr.star hc0, ?_⟩
    simp [constantCoeff_ringInverse_one_sub hc0]

/-- Every well-formed `NRationalExpr` evaluates to an $\mathbb{N}$-rational power series. -/
theorem WellFormed.isNRational_eval {e : NRationalExpr} (he : e.WellFormed) :
    IsNRational e.eval :=
  (eval_isNRational_and_constantZero e he).1

/-- For every well-formed `NRationalExpr`, `e.constantZero = true` holds if and only if
`constantCoeff e.eval = 0`. -/
theorem WellFormed.constantZero_eq_true_iff {e : NRationalExpr} (he : e.WellFormed) :
    e.constantZero = true ↔ constantCoeff e.eval = 0 :=
  (eval_isNRational_and_constantZero e he).2

/-- If `e` is well-formed and `e.constantZero = true`, then `constantCoeff e.eval = 0`. -/
theorem WellFormed.constantCoeff_eval_eq_zero {e : NRationalExpr} (he : e.WellFormed)
    (hz : e.constantZero = true) : constantCoeff e.eval = 0 :=
  he.constantZero_eq_true_iff.mp hz

private theorem toPolyPair_coeff_zero_and_spec :
    ∀ e : NRationalExpr, e.WellFormed →
      e.toPolyPair.2.coeff 0 = 1 ∧
        ((e.toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) * e.eval =
          ((e.toPolyPair.1 : Polynomial ℤ) : PowerSeries ℤ)
  | .zero, _ => by simp
  | .var, _ => by simp
  | .add e₁ e₂, h => by
    obtain ⟨h₁, h₂⟩ := (wellFormed_add e₁ e₂).mp h
    obtain ⟨hc₁, hs₁⟩ := toPolyPair_coeff_zero_and_spec e₁ h₁
    obtain ⟨hc₂, hs₂⟩ := toPolyPair_coeff_zero_and_spec e₂ h₂
    refine ⟨?_, ?_⟩
    · simp [Polynomial.mul_coeff_zero, hc₁, hc₂]
    · simp only [toPolyPair_add, eval_add, Polynomial.coe_add, Polynomial.coe_mul]
      calc
        ((e₁.toPolyPair.2 : PowerSeries ℤ) * (e₂.toPolyPair.2 : PowerSeries ℤ)) *
            (e₁.eval + e₂.eval)
            = ((e₁.toPolyPair.2 : PowerSeries ℤ) * e₁.eval) *
                (e₂.toPolyPair.2 : PowerSeries ℤ) +
              ((e₂.toPolyPair.2 : PowerSeries ℤ) * e₂.eval) *
                (e₁.toPolyPair.2 : PowerSeries ℤ) := by ring
        _ = (e₁.toPolyPair.1 : PowerSeries ℤ) * (e₂.toPolyPair.2 : PowerSeries ℤ) +
              (e₂.toPolyPair.1 : PowerSeries ℤ) * (e₁.toPolyPair.2 : PowerSeries ℤ) := by
          rw [hs₁, hs₂]
  | .mul e₁ e₂, h => by
    obtain ⟨h₁, h₂⟩ := (wellFormed_mul e₁ e₂).mp h
    obtain ⟨hc₁, hs₁⟩ := toPolyPair_coeff_zero_and_spec e₁ h₁
    obtain ⟨hc₂, hs₂⟩ := toPolyPair_coeff_zero_and_spec e₂ h₂
    refine ⟨?_, ?_⟩
    · simp [Polynomial.mul_coeff_zero, hc₁, hc₂]
    · simp only [toPolyPair_mul, eval_mul, Polynomial.coe_mul]
      calc
        ((e₁.toPolyPair.2 : PowerSeries ℤ) * (e₂.toPolyPair.2 : PowerSeries ℤ)) *
            (e₁.eval * e₂.eval)
            = ((e₁.toPolyPair.2 : PowerSeries ℤ) * e₁.eval) *
                ((e₂.toPolyPair.2 : PowerSeries ℤ) * e₂.eval) := by ring
        _ = (e₁.toPolyPair.1 : PowerSeries ℤ) * (e₂.toPolyPair.1 : PowerSeries ℤ) := by
          rw [hs₁, hs₂]
  | .star e, h => by
    obtain ⟨he, hz⟩ := (wellFormed_star e).mp h
    obtain ⟨hc, hs⟩ := toPolyPair_coeff_zero_and_spec e he
    have hc0 : constantCoeff e.eval = 0 := he.constantCoeff_eval_eq_zero hz
    have hp0 : e.toPolyPair.1.coeff 0 = 0 := by
      have hconst := congrArg constantCoeff hs
      simpa [map_mul, Polynomial.constantCoeff_coe, hc, hc0] using hconst.symm
    refine ⟨?_, ?_⟩
    · simp [hc, hp0]
    · simp only [toPolyPair_star, eval_star, Polynomial.coe_sub]
      calc
        ((e.toPolyPair.2 : PowerSeries ℤ) - (e.toPolyPair.1 : PowerSeries ℤ)) *
            Ring.inverse (1 - e.eval)
            = ((e.toPolyPair.2 : PowerSeries ℤ) -
                (e.toPolyPair.2 : PowerSeries ℤ) * e.eval) *
                Ring.inverse (1 - e.eval) := by rw [hs]
        _ = (e.toPolyPair.2 : PowerSeries ℤ) * ((1 - e.eval) * Ring.inverse (1 - e.eval)) := by
          ring
        _ = (e.toPolyPair.2 : PowerSeries ℤ) := by
          rw [one_sub_mul_ringInverse_of_constantCoeff_eq_zero hc0, mul_one]

/-- For every well-formed `NRationalExpr`, the denominator polynomial `e.toPolyPair.2` has
constant term `1`. -/
theorem WellFormed.coeff_zero_den {e : NRationalExpr} (he : e.WellFormed) :
    e.toPolyPair.2.coeff 0 = 1 :=
  (toPolyPair_coeff_zero_and_spec e he).1

/-- For every well-formed `NRationalExpr`, the denominator polynomial `e.toPolyPair.2` is
nonzero. -/
theorem WellFormed.den_ne_zero {e : NRationalExpr} (he : e.WellFormed) :
    e.toPolyPair.2 ≠ 0 := by
  intro h0
  have hc := he.coeff_zero_den
  rw [h0, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

/-- For every well-formed `NRationalExpr`, the denominator polynomial embeds as a unit in
`PowerSeries ℤ`. -/
theorem WellFormed.isUnit_den {e : NRationalExpr} (he : e.WellFormed) :
    IsUnit ((e.toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, he.coeff_zero_den]
  exact isUnit_one

/-- For every well-formed `NRationalExpr`, the polynomial pair `(p, q) = e.toPolyPair` satisfies
`q * e.eval = p` in `PowerSeries ℤ`. -/
theorem WellFormed.toPolyPair_spec {e : NRationalExpr} (he : e.WellFormed) :
    ((e.toPolyPair.2 : Polynomial ℤ) : PowerSeries ℤ) * e.eval =
      ((e.toPolyPair.1 : Polynomial ℤ) : PowerSeries ℤ) :=
  (toPolyPair_coeff_zero_and_spec e he).2

/-- Smart constructor representing the constant series `1 = (1 - 0)⁻¹`. -/
def one : NRationalExpr := .star .zero

/-- Definitional unfolding of `NRationalExpr.one`. -/
theorem one_def : one = .star .zero := by rfl

@[simp] theorem wellFormed_one : one.WellFormed := by
  simp [one_def]

@[simp] theorem constantZero_one : one.constantZero = false := by rfl

@[simp] theorem eval_one : one.eval = 1 := by
  simp [one_def]

/-- Smart constructor representing the monomial `X ^ k`. -/
def varPow : ℕ → NRationalExpr
  | 0 => one
  | k + 1 => .mul .var (varPow k)

@[simp] theorem varPow_zero : varPow 0 = one := by rfl

@[simp] theorem varPow_succ (k : ℕ) : varPow (k + 1) = .mul .var (varPow k) := by rfl

@[simp] theorem wellFormed_varPow : ∀ k : ℕ, (varPow k).WellFormed
  | 0 => wellFormed_one
  | k + 1 => (wellFormed_mul .var (varPow k)).mpr ⟨wellFormed_var, wellFormed_varPow k⟩

/-- Every positive power `varPow (k + 1)` has syntactic zero constant term. -/
theorem constantZero_varPow_succ (k : ℕ) : (varPow (k + 1)).constantZero = true := by rfl

/-- For every `k ≥ 1`, `varPow k` has syntactic zero constant term. -/
theorem constantZero_varPow_of_pos {k : ℕ} (hk : 1 ≤ k) : (varPow k).constantZero = true := by
  cases k with
  | zero => omega
  | succ m => exact constantZero_varPow_succ m

@[simp] theorem eval_varPow : ∀ k : ℕ, (varPow k).eval = PowerSeries.X ^ k
  | 0 => by simp
  | k + 1 => by
    simp only [varPow_succ, eval_mul, eval_var, eval_varPow k, pow_succ']

/-- Smart constructor representing the geometric series `(1 - X ^ k)⁻¹`. -/
def geom (k : ℕ) : NRationalExpr := .star (varPow k)

/-- Definitional unfolding of `NRationalExpr.geom`. -/
theorem geom_def (k : ℕ) : geom k = .star (varPow k) := by rfl

/-- For every `k ≥ 1`, `geom k` is well-formed. -/
theorem wellFormed_geom {k : ℕ} (hk : 1 ≤ k) : (geom k).WellFormed :=
  (wellFormed_star (varPow k)).mpr ⟨wellFormed_varPow k, constantZero_varPow_of_pos hk⟩

@[simp] theorem eval_geom (k : ℕ) :
    (geom k).eval = Ring.inverse (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) := by
  simp [geom_def]

/-- Smart constructor representing the natural-number constant `(n : PowerSeries ℤ)`. -/
def ofNat : ℕ → NRationalExpr
  | 0 => .zero
  | n + 1 => .add (ofNat n) one

@[simp] theorem ofNat_zero : ofNat 0 = .zero := by rfl

@[simp] theorem ofNat_succ (n : ℕ) : ofNat (n + 1) = .add (ofNat n) one := by rfl

@[simp] theorem wellFormed_ofNat : ∀ n : ℕ, (ofNat n).WellFormed
  | 0 => wellFormed_zero
  | n + 1 => (wellFormed_add (ofNat n) one).mpr ⟨wellFormed_ofNat n, wellFormed_one⟩

@[simp] theorem eval_ofNat : ∀ n : ℕ, (ofNat n).eval = (n : PowerSeries ℤ)
  | 0 => by simp
  | n + 1 => by
    simp [eval_ofNat n, Nat.cast_succ]

/-- Smart constructor summing a list of `NRationalExpr`s. -/
def listSum : List NRationalExpr → NRationalExpr
  | [] => .zero
  | e :: es => .add e (listSum es)

@[simp] theorem listSum_nil : listSum [] = .zero := by rfl

@[simp] theorem listSum_cons (e : NRationalExpr) (es : List NRationalExpr) :
    listSum (e :: es) = .add e (listSum es) := by rfl

/-- A list sum of well-formed `NRationalExpr`s is well-formed. -/
theorem wellFormed_listSum {es : List NRationalExpr} (h : ∀ e ∈ es, e.WellFormed) :
    (listSum es).WellFormed := by
  induction es with
  | nil => exact wellFormed_zero
  | cons e es ih =>
    rw [listSum_cons, wellFormed_add]
    exact ⟨h e List.mem_cons_self, ih fun e' he' ↦ h e' (List.mem_cons_of_mem e he')⟩

@[simp] theorem eval_listSum : ∀ es : List NRationalExpr,
    (listSum es).eval = (es.map eval).sum
  | [] => by simp
  | e :: es => by simp [eval_listSum es]

/-- Smart constructor multiplying a list of `NRationalExpr`s. -/
def listProd : List NRationalExpr → NRationalExpr
  | [] => one
  | e :: es => .mul e (listProd es)

@[simp] theorem listProd_nil : listProd [] = one := by rfl

@[simp] theorem listProd_cons (e : NRationalExpr) (es : List NRationalExpr) :
    listProd (e :: es) = .mul e (listProd es) := by rfl

/-- A list product of well-formed `NRationalExpr`s is well-formed. -/
theorem wellFormed_listProd {es : List NRationalExpr} (h : ∀ e ∈ es, e.WellFormed) :
    (listProd es).WellFormed := by
  induction es with
  | nil => exact wellFormed_one
  | cons e es ih =>
    rw [listProd_cons, wellFormed_mul]
    exact ⟨h e List.mem_cons_self, ih fun e' he' ↦ h e' (List.mem_cons_of_mem e he')⟩

@[simp] theorem eval_listProd : ∀ es : List NRationalExpr,
    (listProd es).eval = (es.map eval).prod
  | [] => by simp
  | e :: es => by simp [eval_listProd es]

/-- Smart constructor multiplying an expression on the left by `(1 - X)⁻¹`, corresponding to
forming the cumulative partial-sum series. -/
def cumulExpr (e : NRationalExpr) : NRationalExpr := .mul (.star .var) e

/-- Definitional unfolding of `NRationalExpr.cumulExpr`. -/
theorem cumulExpr_def (e : NRationalExpr) : cumulExpr e = .mul (.star .var) e := by rfl

/-- If `e` is well-formed, then `e.cumulExpr` is well-formed. -/
theorem wellFormed_cumulExpr {e : NRationalExpr} (he : e.WellFormed) :
    (cumulExpr e).WellFormed := by
  rw [cumulExpr_def, wellFormed_mul, wellFormed_star]
  exact ⟨⟨wellFormed_var, constantZero_var⟩, he⟩

@[simp] theorem eval_cumulExpr (e : NRationalExpr) :
    (cumulExpr e).eval = Ring.inverse (1 - PowerSeries.X) * e.eval := by
  rw [cumulExpr_def, eval_mul, eval_star, eval_var]

/-- Smart constructor for the generating function `X ^ w₀ * ∏_{w ∈ ws} (1 - X ^ w)⁻¹` of a
weighted linear set with base weight `w₀` and period weights `ws`. -/
def linearSetExpr (w₀ : ℕ) (ws : List ℕ) : NRationalExpr :=
  .mul (varPow w₀) (listProd (ws.map geom))

/-- Definitional unfolding of `NRationalExpr.linearSetExpr`. -/
theorem linearSetExpr_def (w₀ : ℕ) (ws : List ℕ) :
    linearSetExpr w₀ ws = .mul (varPow w₀) (listProd (ws.map geom)) := by rfl

/-- If every period weight in `ws` is positive, then `linearSetExpr w₀ ws` is well-formed. -/
theorem wellFormed_linearSetExpr (w₀ : ℕ) {ws : List ℕ} (hws : ∀ w ∈ ws, 1 ≤ w) :
    (linearSetExpr w₀ ws).WellFormed := by
  rw [linearSetExpr_def, wellFormed_mul]
  refine ⟨wellFormed_varPow w₀, wellFormed_listProd ?_⟩
  intro e he
  rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
  exact wellFormed_geom (hws w hw)

/-- Evaluation formula for `NRationalExpr.linearSetExpr`. -/
theorem eval_linearSetExpr (w₀ : ℕ) (ws : List ℕ) :
    (linearSetExpr w₀ ws).eval =
      PowerSeries.X ^ w₀ * ∏ i : Fin ws.length, Ring.inverse (1 - PowerSeries.X ^ ws[i]) := by
  rw [linearSetExpr_def, eval_mul, eval_varPow, eval_listProd]
  congr 1
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, eval_geom, ih]
    exact (Fin.prod_univ_succ fun i : Fin (w :: ws).length ↦
      Ring.inverse (1 - (PowerSeries.X : PowerSeries ℤ) ^ (w :: ws)[i])).symm

end NRationalExpr

/-- A formal power series in `PowerSeries ℤ` is $\mathbb{N}$-rational if and only if it is the
evaluation of some well-formed `NRationalExpr`. -/
theorem isNRational_iff_exists_expr {f : PowerSeries ℤ} :
    IsNRational f ↔ ∃ e : NRationalExpr, e.WellFormed ∧ e.eval = f := by
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨.zero, NRationalExpr.wellFormed_zero, NRationalExpr.eval_zero⟩
    | X => exact ⟨.var, NRationalExpr.wellFormed_var, NRationalExpr.eval_var⟩
    | add _ _ ihf ihg =>
      rcases ihf with ⟨e₁, hv₁, rfl⟩
      rcases ihg with ⟨e₂, hv₂, rfl⟩
      exact ⟨.add e₁ e₂, (NRationalExpr.wellFormed_add e₁ e₂).mpr ⟨hv₁, hv₂⟩,
        NRationalExpr.eval_add e₁ e₂⟩
    | mul _ _ ihf ihg =>
      rcases ihf with ⟨e₁, hv₁, rfl⟩
      rcases ihg with ⟨e₂, hv₂, rfl⟩
      exact ⟨.mul e₁ e₂, (NRationalExpr.wellFormed_mul e₁ e₂).mpr ⟨hv₁, hv₂⟩,
        NRationalExpr.eval_mul e₁ e₂⟩
    | star _ hh ih =>
      rcases ih with ⟨e, hv, rfl⟩
      exact ⟨.star e,
        (NRationalExpr.wellFormed_star e).mpr ⟨hv, hv.constantZero_eq_true_iff.mpr hh⟩,
        NRationalExpr.eval_star e⟩
  · rintro ⟨e, he, rfl⟩
    exact he.isNRational_eval

/-- Every $\mathbb{N}$-rational power series is rational over $\mathbb{Z}[X]$ with denominator
having constant term `1`. -/
theorem IsNRational.exists_poly_pair {f : PowerSeries ℤ} (hf : IsNRational f) :
    ∃ p q : Polynomial ℤ, q.coeff 0 = 1 ∧
      (q : PowerSeries ℤ) * f = (p : PowerSeries ℤ) := by
  rcases isNRational_iff_exists_expr.mp hf with ⟨e, he, rfl⟩
  exact ⟨e.toPolyPair.1, e.toPolyPair.2, he.coeff_zero_den, he.toPolyPair_spec⟩

end NRationalExpr

section GrowthAndLinearSets

/-- For any natural-number sequence `a : ℕ → ℕ`, the cumulative (ball) generating series equals
`Ring.inverse (1 - X)` times the spherical generating series `mk (fun n ↦ (a n : ℤ))`. -/
theorem cumulativeSeries_eq_ringInverse_one_sub_X_mul (a : ℕ → ℕ) :
    mk (fun n ↦ ((∑ k ∈ Finset.range (n + 1), a k : ℕ) : ℤ)) =
      Ring.inverse (1 - (X : PowerSeries ℤ)) * mk (fun n ↦ (a n : ℤ)) := by
  have h := mk_sum_range_succ_eq_ringInverse_one_sub_X_mul (fun n ↦ (a n : ℤ))
  simpa only [Nat.cast_sum] using h

/-- If the spherical generating series `mk (fun n ↦ (a n : ℤ))` is $\mathbb{N}$-rational, then
so is its cumulative (ball) generating series
`mk (fun n ↦ ((∑ k ∈ Finset.range (n + 1), a k : ℕ) : ℤ))`. -/
theorem IsNRational.cumulative (a : ℕ → ℕ)
    (ha : IsNRational (mk fun n ↦ (a n : ℤ))) :
    IsNRational (mk fun n ↦ ((∑ k ∈ Finset.range (n + 1), a k : ℕ) : ℤ)) := by
  rw [cumulativeSeries_eq_ringInverse_one_sub_X_mul]
  exact (IsNRational.star IsNRational.X constantCoeff_X).mul ha

/-- If an `NRationalExpr` evaluates to the spherical generating series of `a`, then `e.cumulExpr`
evaluates to the cumulative generating series of `a`. -/
theorem NRationalExpr.eval_cumulExpr_of_mk {e : NRationalExpr} (a : ℕ → ℕ)
    (ha : e.eval = mk fun n ↦ (a n : ℤ)) :
    e.cumulExpr.eval = mk fun n ↦ ((∑ k ∈ Finset.range (n + 1), a k : ℕ) : ℤ) := by
  rw [NRationalExpr.eval_cumulExpr, ha, cumulativeSeries_eq_ringInverse_one_sub_X_mul]

/-- For positive weights `w : Fin m → ℕ`, the solution set
`{c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n}` is finite for every `n : ℕ`. -/
theorem finite_weightedLinearSolutions (w₀ : ℕ) {m : ℕ} (w : Fin m → ℕ)
    (hw : ∀ i, 1 ≤ w i) (n : ℕ) :
    ({c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n}).Finite := by
  refine (Set.Finite.pi fun _ : Fin m ↦ Set.finite_Iic n).subset ?_
  intro c hc i _
  have hwi : 1 ≤ w i := hw i
  have hterm : c i ≤ c i * w i := Nat.le_mul_of_pos_right (c i) (by omega)
  have hle : c i * w i ≤ ∑ j : Fin m, c j * w j :=
    Finset.single_le_sum (f := fun j ↦ c j * w j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  change c i ≤ n
  have hsum : w₀ + ∑ j : Fin m, c j * w j = n := hc
  omega

private theorem natCard_mul_eq (d k : ℕ) (hd : 1 ≤ d) :
    Nat.card {a : ℕ // a * d = k} = if d ∣ k then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨q, rfl⟩
    have : Unique {a : ℕ // a * d = d * q} :=
      { default := ⟨q, mul_comm q d⟩
        uniq := fun ⟨a, ha⟩ ↦ by
          ext
          have hmul : a * d = q * d := by simpa [mul_comm] using ha
          exact Nat.eq_of_mul_eq_mul_right (by omega) hmul }
    exact Nat.card_unique
  · have : IsEmpty {a : ℕ // a * d = k} :=
      ⟨fun ⟨a, ha⟩ ↦ h ⟨a, by rw [mul_comm, ha]⟩⟩
    exact Nat.card_of_isEmpty

private theorem mk_card_weightedLinearSolutions_zero :
    ∀ {m : ℕ} (w : Fin m → ℕ), (∀ i, 1 ≤ w i) →
      mk (fun n ↦ (Nat.card {c : Fin m → ℕ | ∑ i, c i * w i = n} : ℤ)) =
        ∏ i : Fin m, Ring.inverse (1 - (X : PowerSeries ℤ) ^ w i)
  | 0, w, _ => by
    ext n
    rw [Finset.univ_eq_empty, Finset.prod_empty, coeff_mk, coeff_one]
    simp only [Finset.sum_empty]
    by_cases hn : n = 0
    · subst hn
      have : Unique {c : Fin 0 → ℕ | (0 : ℕ) = 0} :=
        { default := ⟨Fin.elim0, rfl⟩
          uniq := fun ⟨c, _⟩ ↦ by ext i; exact Fin.elim0 i }
      simp
    · have : IsEmpty {c : Fin 0 → ℕ | (0 : ℕ) = n} := ⟨fun ⟨_, h⟩ ↦ hn h.symm⟩
      simp [hn]
  | m + 1, w, hw => by
    have ih := mk_card_weightedLinearSolutions_zero (fun i : Fin m ↦ w i.succ)
      (fun i ↦ hw i.succ)
    rw [Fin.prod_univ_succ, ← ih]
    ext n
    rw [coeff_mk, coeff_mul]
    have hcoeff : ∀ p ∈ Finset.antidiagonal n,
        coeff p.1 (Ring.inverse (1 - (X : PowerSeries ℤ) ^ w 0)) *
          coeff p.2 (mk fun k ↦ (Nat.card {c : Fin m → ℕ | ∑ i, c i * w i.succ = k} : ℤ)) =
        (((if w 0 ∣ p.1 then 1 else 0) *
          Nat.card {c : Fin m → ℕ | ∑ i, c i * w i.succ = p.2} : ℕ) : ℤ) := by
      intro p _
      rw [coeff_ringInverse_one_sub_X_pow (hw 0), coeff_mk]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcoeff, ← Nat.cast_sum]
    congr 1
    let S := {c : Fin (m + 1) → ℕ | ∑ i, c i * w i = n}
    let F : Finset.antidiagonal n → Type := fun p ↦
      {a : ℕ // a * w 0 = p.val.1} × {c' : Fin m → ℕ | ∑ i, c' i * w i.succ = p.val.2}
    have hbij : S ≃ Σ p : Finset.antidiagonal n, F p :=
      { toFun := fun ⟨c, hc⟩ ↦
          let hc' : ∑ i : Fin (m + 1), c i * w i = n := hc
          let p : Finset.antidiagonal n :=
            ⟨(c 0 * w 0, ∑ i : Fin m, c i.succ * w i.succ),
              Finset.mem_antidiagonal.mpr (by simpa [Fin.sum_univ_succ] using hc')⟩
          ⟨p, ⟨c 0, rfl⟩, ⟨fun i ↦ c i.succ, rfl⟩⟩
        invFun := fun ⟨⟨⟨k₁, k₂⟩, hp⟩, ⟨a, ha⟩, ⟨c', hc'⟩⟩ ↦
          ⟨Fin.cons (α := fun _ ↦ ℕ) a c', by
            change ∑ i : Fin (m + 1), Fin.cons (α := fun _ ↦ ℕ) a c' i * w i = n
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hc'' : ∑ i : Fin m, c' i * w i.succ = k₂ := hc'
            rw [ha, hc'', Finset.mem_antidiagonal.mp hp]⟩
        left_inv := fun ⟨c, _⟩ ↦ by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := by
          rintro ⟨⟨⟨k₁, k₂⟩, hp⟩, ⟨a, ha⟩, ⟨c', hc'⟩⟩
          change a * w 0 = k₁ at ha
          change ∑ i : Fin m, c' i * w i.succ = k₂ at hc'
          subst ha
          subst hc'
          rfl }
    have hfin_a : ∀ p : Finset.antidiagonal n, Finite {a : ℕ // a * w 0 = p.val.1} := by
      intro p
      have hw0 : 1 ≤ w 0 := hw 0
      refine Finite.of_injective
        (fun x : {a : ℕ // a * w 0 = p.val.1} ↦ (⟨x.val, ?_⟩ : Fin (p.val.1 + 1))) ?_
      · have hle : x.val ≤ x.val * w 0 := Nat.le_mul_of_pos_right x.val (by omega)
        have hx := x.property
        omega
      · intro x y hxy
        ext
        exact congrArg Fin.val hxy
    have hfin_c' : ∀ p : Finset.antidiagonal n,
        Finite {c' : Fin m → ℕ | ∑ i, c' i * w i.succ = p.val.2} := by
      intro p
      have hf := finite_weightedLinearSolutions 0 (fun i : Fin m ↦ w i.succ)
        (fun i ↦ hw i.succ) p.val.2
      simpa only [zero_add] using hf.to_subtype
    have hfin_F : ∀ p : Finset.antidiagonal n, Finite (F p) := fun p ↦ by
      have := hfin_a p
      have := hfin_c' p
      exact inferInstance
    calc
      Nat.card S = Nat.card (Σ p : Finset.antidiagonal n, F p) := Nat.card_congr hbij
      _ = ∑ p : Finset.antidiagonal n, Nat.card (F p) := by
        let _ : ∀ p, Fintype (F p) := fun p ↦ Fintype.ofFinite (F p)
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Nat.card_eq_fintype_card]
      _ = ∑ p ∈ Finset.antidiagonal n,
            (if w 0 ∣ p.1 then 1 else 0) *
              Nat.card {c : Fin m → ℕ | ∑ i, c i * w i.succ = p.2} := by
        rw [← Finset.sum_coe_sort (Finset.antidiagonal n)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Nat.card_prod, natCard_mul_eq (w 0) p.val.1 (hw 0)]

/-- Generating function of a weighted linear set: for base weight `w₀` and positive period weights
`w : Fin m → ℕ`, the counting series of solutions `c : Fin m → ℕ` to `w₀ + ∑ i, c i * w i = n`
equals `X ^ w₀ * ∏ i, Ring.inverse (1 - X ^ w i)`. -/
theorem mk_card_weightedLinearSolutions (w₀ : ℕ) {m : ℕ} (w : Fin m → ℕ)
    (hw : ∀ i, 1 ≤ w i) :
    mk (fun n ↦ (Nat.card {c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n} : ℤ)) =
      (X : PowerSeries ℤ) ^ w₀ * ∏ i : Fin m, Ring.inverse (1 - (X : PowerSeries ℤ) ^ w i) := by
  rw [← mk_card_weightedLinearSolutions_zero w hw, mul_comm ((X : PowerSeries ℤ) ^ w₀)]
  ext n
  rw [coeff_mk, coeff_mul_X_pow', coeff_mk]
  split_ifs with hle
  · have hset : {c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n} =
        {c : Fin m → ℕ | ∑ i, c i * w i = n - w₀} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hset]
  · have hempty : {c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty]
    simp

/-- List-indexed version of `mk_card_weightedLinearSolutions`. -/
theorem mk_card_weightedLinearSolutions_list (w₀ : ℕ) (ws : List ℕ)
    (hws : ∀ w ∈ ws, 1 ≤ w) :
    mk (fun n ↦ (Nat.card {c : Fin ws.length → ℕ | w₀ + ∑ i, c i * ws[i] = n} : ℤ)) =
      (X : PowerSeries ℤ) ^ w₀ *
        ∏ i : Fin ws.length, Ring.inverse (1 - (X : PowerSeries ℤ) ^ ws[i]) :=
  mk_card_weightedLinearSolutions w₀ (fun i : Fin ws.length ↦ ws[i])
    (fun i ↦ hws ws[i] (List.getElem_mem i.isLt))

/-- The computable expression `NRationalExpr.linearSetExpr w₀ ws` evaluates to the weighted
linear-set generating function whenever every weight in `ws` is at least `1`. -/
theorem NRationalExpr.eval_linearSetExpr_eq_mk_card (w₀ : ℕ) (ws : List ℕ)
    (hws : ∀ w ∈ ws, 1 ≤ w) :
    (NRationalExpr.linearSetExpr w₀ ws).eval =
      mk (fun n ↦ (Nat.card {c : Fin ws.length → ℕ | w₀ + ∑ i, c i * ws[i] = n} : ℤ)) := by
  rw [NRationalExpr.eval_linearSetExpr, mk_card_weightedLinearSolutions_list w₀ ws hws]

/-- The weighted linear-set generating function is $\mathbb{N}$-rational whenever every weight
is positive. -/
theorem isNRational_mk_card_weightedLinearSolutions (w₀ : ℕ) {m : ℕ} (w : Fin m → ℕ)
    (hw : ∀ i, 1 ≤ w i) :
    IsNRational (mk fun n ↦ (Nat.card {c : Fin m → ℕ | w₀ + ∑ i, c i * w i = n} : ℤ)) := by
  rw [mk_card_weightedLinearSolutions w₀ w hw]
  exact (IsNRational.X_pow w₀).mul
    (IsNRational.prod Finset.univ _ fun i _ ↦ IsNRational.geom (hw i))

end GrowthAndLinearSets

end PowerSeries
