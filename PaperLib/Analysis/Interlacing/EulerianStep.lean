module

public import PaperLib.Analysis.Interlacing.StrictULC
public import PaperLib.Combinatorics.Derangements.EulerianSeries

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Hirzebruch and Eulerian Differential Step Operators, Power Series Law, and Frobenius's Theorem

This module develops the Hirzebruch differential step operator
$$
  \mathcal{H}_a(q)(X) = (1 + a X) q(X) + X (1 - X) q'(X)
$$
and the Eulerian differential step operator
$$
  \mathcal{E}_c(p)(X) = X \bigl((1 - X) p'(X) + c p(X)\bigr)
$$
over commutative rings and ordered rings, establishes the formal power series Euler-operator law
connecting multiplication of coefficients by $m$ to $\mathcal{E}_{d + 1}$ on rational generating
series with denominator $(1 - X)^{d + 1}$, proves that $\mathcal{H}_a$ preserves simple strictly
negative real roots (`Polynomial.HasSimpleNegRoots`) with Brändén interlacing whenever
$\deg q < a$, and deduces Frobenius's theorem that every Hirzebruch–Eulerian polynomial
$p_m(X)$ ($m \ge 1$) has simple strictly negative real roots.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Polynomial.hirzebruchDerivStep`, `Polynomial.hirzebruchDerivStep_def`,
  `Polynomial.eval_hirzebruchDerivStep`, `Polynomial.coeff_hirzebruchDerivStep`,
  `Polynomial.map_hirzebruchDerivStep`: the Hirzebruch differential step operator
  $(1 + a X) q + X (1 - X) q'$ and its evaluation, coefficient, and ring-map identities.
* `Polynomial.eulerianDerivStep`, `Polynomial.eulerianDerivStep_def`,
  `Polynomial.eval_eulerianDerivStep`, `Polynomial.coeff_eulerianDerivStep`,
  `Polynomial.map_eulerianDerivStep`, `Polynomial.eulerianDerivStep_X_mul`: the Eulerian
  differential step operator $X ((1 - X) p' + c p)$ and the intertwining identity
  $\mathcal{E}_{a + 1}(X q) = X \mathcal{H}_a(q)$.
* `Polynomial.natDegree_hirzebruchDerivStep`, `Polynomial.leadingCoeff_hirzebruchDerivStep`,
  `Polynomial.coeff_hirzebruchDerivStep_nonneg`, `Polynomial.natDegree_eulerianDerivStep`,
  `Polynomial.leadingCoeff_eulerianDerivStep`, `Polynomial.coeff_eulerianDerivStep_nonneg`:
  exact degree, leading coefficient, and coefficient nonnegativity laws over strict ordered
  commutative rings.
* `PowerSeries.one_sub_X_pow_mul_mk_mul_coeff`: formal power series Euler-operator law transforming
  $(1 - X)^{d + 1} F(X) = p(X)$ into
  $(1 - X)^{d + 2} \sum_{m \ge 0} m [X^m] F(X) X^m = \mathcal{E}_{d + 1}(p)(X)$.
* `Polynomial.HasSimpleNegRoots.brandenInterlaces_hirzebruchDerivStep`,
  `Polynomial.HasSimpleNegRoots.hirzebruchDerivStep`,
  `Polynomial.isNonposRealRooted_eulerianDerivStep`: preservation of Brändén interlacing, simple
  negative real roots, and nonpositive real-rootedness under the differential step operators.
* `Polynomial.hasSimpleNegRoots_hirzebruchEulerianPoly`,
  `Polynomial.brandenInterlaces_hirzebruchEulerianPoly_succ`,
  `Polynomial.isNonposRealRooted_X_mul_hirzebruchEulerianPoly`,
  `Polynomial.natDegree_hirzebruchDerivStep_self_lt`,
  `Polynomial.not_isPosLeadRealRooted_hirzebruchDerivStep_zero`: Frobenius's real-rootedness
  theorem for Eulerian polynomials and boundary sharpness counterexamples at $a \le \deg q$.

## References

* Sherry H. F. Yan, Xue Zhu, *Quasi-Stirling Polynomials on Multisets*, arXiv:2106.04347 (2021)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### Hirzebruch and Eulerian differential step operators -/

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The Hirzebruch differential step operator on $R[X]$, sending $q(X)$ to
$(1 + a X) q(X) + X (1 - X) q'(X)$. -/
noncomputable def hirzebruchDerivStep (a : R) (q : R[X]) : R[X] :=
  (1 + C a * X) * q + X * (1 - X) * q.derivative

/-- Unapplied definitional equation for `Polynomial.hirzebruchDerivStep`. -/
theorem hirzebruchDerivStep_def (a : R) (q : R[X]) :
    hirzebruchDerivStep a q = (1 + C a * X) * q + X * (1 - X) * q.derivative := by
  rfl

@[simp, grind =]
theorem hirzebruchDerivStep_zero (a : R) : hirzebruchDerivStep a (0 : R[X]) = 0 := by
  simp [hirzebruchDerivStep]

/-- Pointwise evaluation formula for `Polynomial.hirzebruchDerivStep`. -/
theorem eval_hirzebruchDerivStep (a : R) (q : R[X]) (x : R) :
    (hirzebruchDerivStep a q).eval x =
      (1 + a * x) * q.eval x + x * (1 - x) * q.derivative.eval x := by
  simp [hirzebruchDerivStep]

@[simp, grind =]
theorem eval_zero_hirzebruchDerivStep (a : R) (q : R[X]) :
    (hirzebruchDerivStep a q).eval 0 = q.eval 0 := by
  simp [eval_hirzebruchDerivStep]

@[simp, grind =]
theorem eval_one_hirzebruchDerivStep (a : R) (q : R[X]) :
    (hirzebruchDerivStep a q).eval 1 = (1 + a) * q.eval 1 := by
  simp [eval_hirzebruchDerivStep]

@[simp, grind =]
theorem coeff_zero_hirzebruchDerivStep (a : R) (q : R[X]) :
    (hirzebruchDerivStep a q).coeff 0 = q.coeff 0 := by
  rw [hirzebruchDerivStep, show (1 + C a * X) * q + X * (1 - X) * q.derivative =
    q + X * (C a * q + (1 - X) * q.derivative) by ring, coeff_add, coeff_X_mul_zero, add_zero]

@[simp, grind =]
theorem coeff_succ_hirzebruchDerivStep (a : R) (q : R[X]) (k : ℕ) :
    (hirzebruchDerivStep a q).coeff (k + 1) =
      ((k : R) + 2) * q.coeff (k + 1) + (a - (k : R)) * q.coeff k := by
  rw [hirzebruchDerivStep, show (1 + C a * X) * q + X * (1 - X) * q.derivative =
    q + X * q.derivative + X * (C a * q - X * q.derivative) by ring]
  simp only [coeff_add, coeff_X_mul, coeff_sub, coeff_C_mul, coeff_derivative]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, Nat.cast_zero, zero_add, sub_zero]
    ring
  | succ j =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit coefficient formula for `Polynomial.hirzebruchDerivStep` at every degree $k$. -/
theorem coeff_hirzebruchDerivStep (a : R) (q : R[X]) (k : ℕ) :
    (hirzebruchDerivStep a q).coeff k =
      ((k : R) + 1) * q.coeff k +
        if k = 0 then 0 else (a - ((k - 1 : ℕ) : R)) * q.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_succ_hirzebruchDerivStep, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Ring homomorphisms commute with `Polynomial.hirzebruchDerivStep`. -/
theorem map_hirzebruchDerivStep {S : Type*} [CommRing S] (f : R →+* S) (a : R) (q : R[X]) :
    (hirzebruchDerivStep a q).map f = hirzebruchDerivStep (f a) (q.map f) := by
  simp [hirzebruchDerivStep, derivative_map]

/-- The Hirzebruch–Eulerian polynomial differential recurrence written in terms of
`Polynomial.hirzebruchDerivStep`. -/
theorem hirzebruchEulerianPoly_succ_eq_hirzebruchDerivStep {m : ℕ} (hm : 1 ≤ m) :
    hirzebruchEulerianPoly R (m + 1) = hirzebruchDerivStep (m : R) (hirzebruchEulerianPoly R m) :=
  hirzebruchEulerianPoly_succ R hm

/-- The Eulerian differential step operator on $R[X]$, sending $p(X)$ to
$X ((1 - X) p'(X) + c p(X))$. -/
noncomputable def eulerianDerivStep (c : R) (p : R[X]) : R[X] :=
  X * ((1 - X) * p.derivative + C c * p)

/-- Unapplied definitional equation for `Polynomial.eulerianDerivStep`. -/
theorem eulerianDerivStep_def (c : R) (p : R[X]) :
    eulerianDerivStep c p = X * ((1 - X) * p.derivative + C c * p) := by
  rfl

@[simp, grind =]
theorem eulerianDerivStep_zero (c : R) : eulerianDerivStep c (0 : R[X]) = 0 := by
  simp [eulerianDerivStep]

/-- Pointwise evaluation formula for `Polynomial.eulerianDerivStep`. -/
theorem eval_eulerianDerivStep (c : R) (p : R[X]) (x : R) :
    (eulerianDerivStep c p).eval x = x * ((1 - x) * p.derivative.eval x + c * p.eval x) := by
  simp [eulerianDerivStep]

@[simp, grind =]
theorem eval_zero_eulerianDerivStep (c : R) (p : R[X]) :
    (eulerianDerivStep c p).eval 0 = 0 := by
  simp [eval_eulerianDerivStep]

@[simp, grind =]
theorem eval_one_eulerianDerivStep (c : R) (p : R[X]) :
    (eulerianDerivStep c p).eval 1 = c * p.eval 1 := by
  simp [eval_eulerianDerivStep]

@[simp, grind =]
theorem coeff_zero_eulerianDerivStep (c : R) (p : R[X]) :
    (eulerianDerivStep c p).coeff 0 = 0 := by
  rw [eulerianDerivStep, coeff_X_mul_zero]

@[simp, grind =]
theorem coeff_succ_eulerianDerivStep (c : R) (p : R[X]) (k : ℕ) :
    (eulerianDerivStep c p).coeff (k + 1) =
      ((k : R) + 1) * p.coeff (k + 1) + (c - (k : R)) * p.coeff k := by
  rw [eulerianDerivStep, coeff_X_mul, show (1 - X) * p.derivative + C c * p =
    p.derivative + (C c * p - X * p.derivative) by ring]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_derivative]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, Nat.cast_zero, zero_add, sub_zero]
    ring
  | succ j =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit coefficient formula for `Polynomial.eulerianDerivStep` at every degree $k$. -/
theorem coeff_eulerianDerivStep (c : R) (p : R[X]) (k : ℕ) :
    (eulerianDerivStep c p).coeff k =
      if k = 0 then 0
      else (k : R) * p.coeff k + (c - ((k - 1 : ℕ) : R)) * p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_succ_eulerianDerivStep, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]

/-- Ring homomorphisms commute with `Polynomial.eulerianDerivStep`. -/
theorem map_eulerianDerivStep {S : Type*} [CommRing S] (f : R →+* S) (c : R) (p : R[X]) :
    (eulerianDerivStep c p).map f = eulerianDerivStep (f c) (p.map f) := by
  simp [eulerianDerivStep, derivative_map]

/-- Intertwining identity relating `Polynomial.eulerianDerivStep` and
`Polynomial.hirzebruchDerivStep` under multiplication by $X$:
$\mathcal{E}_{a + 1}(X q) = X \mathcal{H}_a(q)$. -/
theorem eulerianDerivStep_X_mul (a : R) (q : R[X]) :
    eulerianDerivStep (a + 1) (X * q) = X * hirzebruchDerivStep a q := by
  rw [eulerianDerivStep_def, hirzebruchDerivStep_def, derivative_mul, derivative_X, map_add,
    map_one]
  ring

private lemma coeff_hirzebruchDerivStep_eq_zero_of_lt {a : R} {q : R[X]} {m : ℕ}
    (hm : q.natDegree + 1 < m) :
    (hirzebruchDerivStep a q).coeff m = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [coeff_succ_hirzebruchDerivStep, coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, add_zero]

private lemma coeff_eulerianDerivStep_eq_zero_of_lt {c : R} {p : R[X]} {m : ℕ}
    (hm : p.natDegree + 1 < m) :
    (eulerianDerivStep c p).coeff m = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [coeff_succ_eulerianDerivStep, coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, add_zero]

end CommRing

section StrictOrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For a nonzero polynomial $q$ over a strict ordered commutative ring with $\deg q < a$,
`hirzebruchDerivStep a q` has degree $\deg q + 1$. -/
theorem natDegree_hirzebruchDerivStep {a : R} {q : R[X]} (hq : q ≠ 0) (ha : (q.natDegree : R) < a) :
    (hirzebruchDerivStep a q).natDegree = q.natDegree + 1 := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ coeff_hirzebruchDerivStep_eq_zero_of_lt hm
  · apply le_natDegree_of_ne_zero
    rw [coeff_succ_hirzebruchDerivStep, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      mul_zero, zero_add, ← leadingCoeff]
    exact mul_ne_zero (sub_pos.mpr ha).ne' (leadingCoeff_ne_zero.mpr hq)

/-- For a nonzero polynomial $q$ over a strict ordered commutative ring with $\deg q < a$,
the leading coefficient of `hirzebruchDerivStep a q` is $(a - \deg q) \mathrm{lc}(q)$. -/
theorem leadingCoeff_hirzebruchDerivStep {a : R} {q : R[X]} (hq : q ≠ 0)
    (ha : (q.natDegree : R) < a) :
    (hirzebruchDerivStep a q).leadingCoeff = (a - (q.natDegree : R)) * q.leadingCoeff := by
  rw [leadingCoeff, natDegree_hirzebruchDerivStep hq ha, coeff_succ_hirzebruchDerivStep,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, zero_add, ← leadingCoeff]

/-- If $q$ has strictly positive leading coefficient and $\deg q < a$, then
`hirzebruchDerivStep a q` has strictly positive leading coefficient. -/
theorem leadingCoeff_hirzebruchDerivStep_pos {a : R} {q : R[X]} (hlead : 0 < q.leadingCoeff)
    (ha : (q.natDegree : R) < a) :
    0 < (hirzebruchDerivStep a q).leadingCoeff := by
  rw [leadingCoeff_hirzebruchDerivStep (leadingCoeff_ne_zero.mp hlead.ne') ha]
  exact mul_pos (sub_pos.mpr ha) hlead

/-- If $q$ has nonnegative coefficients and $\deg q \le a$, then every coefficient of
`hirzebruchDerivStep a q` is nonnegative. -/
theorem coeff_hirzebruchDerivStep_nonneg {a : R} {q : R[X]}
    (hq : ∀ k, 0 ≤ q.coeff k) (ha : (q.natDegree : R) ≤ a) (k : ℕ) :
    0 ≤ (hirzebruchDerivStep a q).coeff k := by
  cases k with
  | zero =>
    rw [coeff_zero_hirzebruchDerivStep]
    exact hq 0
  | succ j =>
    rw [coeff_succ_hirzebruchDerivStep]
    refine add_nonneg (mul_nonneg (by positivity) (hq (j + 1))) ?_
    by_cases hj : j ≤ q.natDegree
    · have hjR : (j : R) ≤ (q.natDegree : R) := Nat.cast_le.mpr hj
      exact mul_nonneg (sub_nonneg.mpr (hjR.trans ha)) (hq j)
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), mul_zero]

/-- For a nonzero polynomial $p$ over a strict ordered commutative ring with $\deg p < c$,
`eulerianDerivStep c p` has degree $\deg p + 1$. -/
theorem natDegree_eulerianDerivStep {c : R} {p : R[X]} (hp : p ≠ 0) (hc : (p.natDegree : R) < c) :
    (eulerianDerivStep c p).natDegree = p.natDegree + 1 := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ coeff_eulerianDerivStep_eq_zero_of_lt hm
  · apply le_natDegree_of_ne_zero
    rw [coeff_succ_eulerianDerivStep, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      mul_zero, zero_add, ← leadingCoeff]
    exact mul_ne_zero (sub_pos.mpr hc).ne' (leadingCoeff_ne_zero.mpr hp)

/-- For a nonzero polynomial $p$ over a strict ordered commutative ring with $\deg p < c$,
the leading coefficient of `eulerianDerivStep c p` is $(c - \deg p) \mathrm{lc}(p)$. -/
theorem leadingCoeff_eulerianDerivStep {c : R} {p : R[X]} (hp : p ≠ 0)
    (hc : (p.natDegree : R) < c) :
    (eulerianDerivStep c p).leadingCoeff = (c - (p.natDegree : R)) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_eulerianDerivStep hp hc, coeff_succ_eulerianDerivStep,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, zero_add, ← leadingCoeff]

/-- If $p$ has strictly positive leading coefficient and $\deg p < c$, then
`eulerianDerivStep c p` has strictly positive leading coefficient. -/
theorem leadingCoeff_eulerianDerivStep_pos {c : R} {p : R[X]} (hlead : 0 < p.leadingCoeff)
    (hc : (p.natDegree : R) < c) :
    0 < (eulerianDerivStep c p).leadingCoeff := by
  rw [leadingCoeff_eulerianDerivStep (leadingCoeff_ne_zero.mp hlead.ne') hc]
  exact mul_pos (sub_pos.mpr hc) hlead

/-- If $p$ has nonnegative coefficients and $\deg p \le c$, then every coefficient of
`eulerianDerivStep c p` is nonnegative. -/
theorem coeff_eulerianDerivStep_nonneg {c : R} {p : R[X]}
    (hp : ∀ k, 0 ≤ p.coeff k) (hc : (p.natDegree : R) ≤ c) (k : ℕ) :
    0 ≤ (eulerianDerivStep c p).coeff k := by
  cases k with
  | zero =>
    rw [coeff_zero_eulerianDerivStep]
  | succ j =>
    rw [coeff_succ_eulerianDerivStep]
    refine add_nonneg (mul_nonneg (by positivity) (hp (j + 1))) ?_
    by_cases hj : j ≤ p.natDegree
    · have hjR : (j : R) ≤ (p.natDegree : R) := Nat.cast_le.mpr hj
      exact mul_nonneg (sub_nonneg.mpr (hjR.trans hc)) (hp j)
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), mul_zero]

end StrictOrderedCommRing

end Polynomial

/-! ### Formal power series Euler-operator law -/

namespace PowerSeries

section EulerOperator

open scoped Polynomial PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def eulerOp (G : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (m : R) * PowerSeries.coeff m G

private lemma eulerOp_mul (A B : R⟦X⟧) :
    eulerOp (A * B) = eulerOp A * B + A * eulerOp B := by
  ext m
  simp only [eulerOp, map_add, coeff_mk, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : (ij.1 : R) + (ij.2 : R) = (m : R) := by
    rw [← Nat.cast_add, Finset.mem_antidiagonal.mp hij]
  rw [← hsum]
  ring

private lemma eulerOp_pow_succ (A : R⟦X⟧) (d : ℕ) :
    eulerOp (A ^ (d + 1)) = C ((d : R) + 1) * A ^ d * eulerOp A := by
  induction d with
  | zero =>
    simp [pow_one, pow_zero]
  | succ k ih =>
    rw [pow_succ A (k + 1), eulerOp_mul, ih]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma eulerOp_one_sub_X :
    eulerOp (1 - PowerSeries.X : R⟦X⟧) = -PowerSeries.X := by
  ext m
  simp only [eulerOp, coeff_mk, map_sub, map_neg, coeff_one, coeff_X]
  rcases m with _ | _ | n <;> simp

private lemma eulerOp_coe_polynomial (p : R[X]) :
    eulerOp (p : R⟦X⟧) = ((Polynomial.X * p.derivative : R[X]) : R⟦X⟧) := by
  ext m
  simp only [eulerOp, coeff_mk, Polynomial.coeff_coe]
  cases m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Polynomial.coeff_X_mul_zero]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- Formal power series Euler-operator law: over any commutative ring $R$, if
$(1 - X)^{d + 1} F(X) = p(X)$ in $R⟦X⟧$ for a polynomial $p \in R[X]$, then multiplying the
$m$-th coefficient of $F$ by $m$ multiplies the numerator polynomial via
`Polynomial.eulerianDerivStep ((d : R) + 1) p`:
$$
  (1 - X)^{d + 2} \sum_{m = 0}^\infty m [X^m] F(X) \, X^m = \mathcal{E}_{d + 1}(p)(X).
$$ -/
theorem one_sub_X_pow_mul_mk_mul_coeff (d : ℕ) (p : R[X]) (F : R⟦X⟧)
    (hF : (1 - PowerSeries.X) ^ (d + 1) * F = (p : R⟦X⟧)) :
    (1 - PowerSeries.X) ^ (d + 2) * PowerSeries.mk (fun m ↦ (m : R) * PowerSeries.coeff m F) =
      (Polynomial.eulerianDerivStep ((d : R) + 1) p : R⟦X⟧) := by
  change (1 - PowerSeries.X) ^ (d + 2) * eulerOp F = _
  have hderiv := congr_arg eulerOp hF
  rw [eulerOp_mul, eulerOp_pow_succ, eulerOp_one_sub_X, eulerOp_coe_polynomial] at hderiv
  have hmul := congr_arg ((1 - PowerSeries.X : R⟦X⟧) * ·) hderiv
  have hterm :
      (1 - PowerSeries.X) * (C ((d : R) + 1) * (1 - PowerSeries.X) ^ d * -PowerSeries.X * F) =
        -(C ((d : R) + 1) * PowerSeries.X * ((1 - PowerSeries.X) ^ (d + 1) * F)) := by
    rw [pow_succ (1 - PowerSeries.X) d]
    ring
  have hpow :
      (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ (d + 1) * eulerOp F) =
        (1 - PowerSeries.X) ^ (d + 2) * eulerOp F := by
    rw [pow_succ (1 - PowerSeries.X) (d + 1)]
    ring
  rw [mul_add, hterm, hF, hpow] at hmul
  have hiso :
      (Polynomial.eulerianDerivStep ((d : R) + 1) p : R⟦X⟧) =
        (1 - PowerSeries.X) * ((Polynomial.X * p.derivative : R[X]) : R⟦X⟧) +
          C ((d : R) + 1) * PowerSeries.X * (p : R⟦X⟧) := by
    rw [Polynomial.eulerianDerivStep_def]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_C]
    ring
  rw [hiso]
  linear_combination hmul

end EulerOperator

end PowerSeries

/-! ### Real-rootedness, Brändén interlacing, and Frobenius's theorem -/

namespace Polynomial

section RealRootedness

private lemma sortedRootsDesc_X_mul_of_hasSimpleNegRoots {q : ℝ[X]} (hq : q.HasSimpleNegRoots) :
    (X * q).sortedRootsDesc = 0 :: q.sortedRootsDesc := by
  have hroots : (X * q).roots = 0 ::ₘ q.roots := by
    rw [roots_mul (mul_ne_zero X_ne_zero hq.ne_zero), roots_X, Multiset.singleton_add]
  have hperm : List.Perm (X * q).sortedRootsDesc (0 :: q.sortedRootsDesc) := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, hroots, ← Multiset.cons_coe,
      coe_sortedRootsDesc]
  have hpair : (0 :: q.sortedRootsDesc).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr
      ⟨fun r hr ↦ (hq.root_lt_zero (mem_sortedRootsDesc.mp hr)).le, pairwise_ge_sortedRootsDesc q⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx ↦ le_antisymm hyx hxy)
    (pairwise_ge_sortedRootsDesc (X * q)) hpair

private lemma isCoprime_of_eval_sortedRootsDesc_ne_zero {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted)
    (hne : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length), f.eval g.sortedRootsDesc[k] ≠ 0) :
    IsCoprime f g := by
  set d := EuclideanDomain.gcd f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hd0 : d ≠ 0 := fun h0 ↦ hg.ne_zero (by rcases hdg with ⟨u, hu⟩; rw [hu, h0, zero_mul])
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    have hd_sp : d.Splits := hg.splits.of_dvd hg.ne_zero hdg
    have hcard : 0 < d.roots.card := by rw [← hd_sp.natDegree_eq_card_roots]; omega
    rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
    have hdr : d.eval r = 0 := (mem_roots hd0).mp hr
    have hgr : g.eval r = 0 := by rcases hdg with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul]
    have hfr : f.eval r = 0 := by rcases hdf with ⟨u, hu⟩; rw [hu, eval_mul, hdr, zero_mul]
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hg.ne_zero).mpr hgr)) with
      ⟨k, hk, hkr⟩
    exact hne k hk (hkr ▸ hfr)
  have hdu : IsUnit d := by
    rw [eq_C_of_natDegree_eq_zero hd_deg]
    exact isUnit_C.mpr (Ne.isUnit fun hc ↦
      hd0 (by rw [eq_C_of_natDegree_eq_zero hd_deg, hc, C_0]))
  rcases hdu.exists_right_inv with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA f g, u * EuclideanDomain.gcdB f g, ?_⟩
  calc
    (u * EuclideanDomain.gcdA f g) * f + (u * EuclideanDomain.gcdB f g) * g
      = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * u := by ring
    _ = d * u := by rw [← EuclideanDomain.gcd_eq_gcd_ab f g]
    _ = 1 := hu

private lemma brandenInterlaces_and_hasSimpleNegRoots_hirzebruchDerivStep {a : ℝ} {q : ℝ[X]}
    (hq : q.HasSimpleNegRoots) (ha : (q.natDegree : ℝ) < a) :
    (hirzebruchDerivStep a q).BrandenInterlaces (X * q) ∧
      (hirzebruchDerivStep a q).HasSimpleNegRoots := by
  set f := hirzebruchDerivStep a q
  set g := X * q
  have hg_pos : g.IsPosLeadRealRooted := isPosLeadRealRooted_mul isPosLeadRealRooted_X hq.1
  have hg_sorted : g.sortedRootsDesc = 0 :: q.sortedRootsDesc :=
    sortedRootsDesc_X_mul_of_hasSimpleNegRoots hq
  have hg_nodup : g.roots.Nodup := by
    rw [← nodup_sortedRootsDesc_iff, hg_sorted, List.nodup_cons]
    refine ⟨fun h0 ↦ lt_irrefl 0 (hq.root_lt_zero (mem_sortedRootsDesc.mp h0)), ?_⟩
    exact (nodup_sortedRootsDesc_iff q).mpr hq.nodup_roots
  have hg_deg : g.natDegree = q.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hq.ne_zero, natDegree_X]; omega
  have hf_deg : f.natDegree = q.natDegree + 1 := natDegree_hirzebruchDerivStep hq.ne_zero ha
  have hf_lead : 0 < f.leadingCoeff := leadingCoeff_hirzebruchDerivStep_pos hq.leadingCoeff_pos ha
  have hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k] := by
    intro k hk
    cases k with
    | zero =>
      simp only [hg_sorted, List.getElem_cons_zero, pow_zero, one_mul, f,
        ← coeff_zero_eq_eval_zero, coeff_zero_hirzebruchDerivStep]
      exact hq.coeff_pos (Nat.zero_le _)
    | succ j =>
      have hj : j < q.sortedRootsDesc.length := by
        simpa [hg_sorted] using hk
      simp only [hg_sorted, List.getElem_cons_succ]
      set r := q.sortedRootsDesc[j]
      have hr_mem : r ∈ q.roots := mem_sortedRootsDesc.mp (List.getElem_mem hj)
      have hr_neg : r < 0 := hq.root_lt_zero hr_mem
      have hqr : q.eval r = 0 := (mem_roots hq.ne_zero).mp hr_mem
      have hfr : f.eval r = r * (1 - r) * q.derivative.eval r := by
        simp [f, eval_hirzebruchDerivStep, hqr]
      have hderiv_sign : 0 < (-1 : ℝ) ^ j * q.derivative.eval r :=
        eval_derivative_sortedRootsDesc_sign_pos hq.isPosLeadRealRooted hq.nodup_roots hj
      have hfactor : 0 < (-r) * (1 - r) := mul_pos (neg_pos.mpr hr_neg) (by linarith)
      have hprod := mul_pos hfactor hderiv_sign
      have heq : ((-r) * (1 - r)) * ((-1 : ℝ) ^ j * q.derivative.eval r) =
          (-1 : ℝ) ^ (j + 1) * f.eval r := by
        rw [hfr, pow_succ]
        ring
      rwa [heq] at hprod
  obtain ⟨hf_pos, hint⟩ := brandenInterlaces_of_eval_sortedRootsDesc_sign hg_pos hg_nodup hf_lead
    (Or.inl (hg_deg.trans hf_deg.symm)) hsign
  have hcop : IsCoprime f g := isCoprime_of_eval_sortedRootsDesc_ne_zero hg_pos fun k hk ↦
    fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hsign k hk)
  have hint_roots := hint.hasInterlacingRoots hf_pos.ne_zero hg_pos.ne_zero
  have hf_nodup : f.roots.Nodup :=
    hint_roots.nodup_left_of_isCoprime hf_pos.ne_zero hg_pos.ne_zero hcop
  refine ⟨hint, hf_pos, hf_nodup, fun r hr ↦ ?_⟩
  rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨i, hi, rfl⟩
  have hlen_f := length_sortedRootsDesc_of_splits hf_pos.splits
  have hlen_g := length_sortedRootsDesc_of_splits hg_pos.splits
  have hi' : i < g.sortedRootsDesc.length := by omega
  have hlt := (hint_roots.strict_lt_of_isCoprime hf_pos.ne_zero hg_pos.ne_zero hcop).1 i hi hi'
  have hle0 : g.sortedRootsDesc[i] ≤ 0 := by
    have h0 : 0 < g.sortedRootsDesc.length := by omega
    have hant := sortedRootsDesc_antitone h0 hi' (Nat.zero_le i)
    simpa [hg_sorted] using hant
  exact lt_of_lt_of_le hlt hle0

/-- If $q \in \mathbb{R}[X]$ has simple strictly negative real roots and $\deg q < a$, then
`hirzebruchDerivStep a q` Brändén-interlaces $X q$. -/
theorem HasSimpleNegRoots.brandenInterlaces_hirzebruchDerivStep {a : ℝ} {q : ℝ[X]}
    (hq : q.HasSimpleNegRoots) (ha : (q.natDegree : ℝ) < a) :
    (hirzebruchDerivStep a q).BrandenInterlaces (X * q) :=
  (brandenInterlaces_and_hasSimpleNegRoots_hirzebruchDerivStep hq ha).1

/-- If $q \in \mathbb{R}[X]$ has simple strictly negative real roots and $\deg q < a$, then
`hirzebruchDerivStep a q` has simple strictly negative real roots. -/
theorem HasSimpleNegRoots.hirzebruchDerivStep {a : ℝ} {q : ℝ[X]}
    (hq : q.HasSimpleNegRoots) (ha : (q.natDegree : ℝ) < a) :
    (hirzebruchDerivStep a q).HasSimpleNegRoots :=
  (brandenInterlaces_and_hasSimpleNegRoots_hirzebruchDerivStep hq ha).2

/-- If $q \in \mathbb{R}[X]$ has simple strictly negative real roots and $\deg q + 1 < c$, then
`eulerianDerivStep c (X * q)` is positive-leading nonpositive real-rooted. -/
theorem isNonposRealRooted_eulerianDerivStep {c : ℝ} {q : ℝ[X]}
    (hq : q.HasSimpleNegRoots) (hc : (q.natDegree : ℝ) + 1 < c) :
    (eulerianDerivStep c (X * q)).IsNonposRealRooted := by
  have heq : eulerianDerivStep c (X * q) = X * hirzebruchDerivStep (c - 1) q := by
    simpa [sub_add_cancel] using eulerianDerivStep_X_mul (c - 1) q
  rw [heq]
  exact isNonposRealRooted_X_mul (hq.hirzebruchDerivStep (by linarith)).isNonposRealRooted

/-! ### Frobenius's theorem on Eulerian polynomials and boundary sharpness -/

/-- Frobenius's theorem: for every $m \ge 1$, the Hirzebruch–Eulerian polynomial
$p_m(X) \in \mathbb{R}[X]$ has simple strictly negative real roots. -/
theorem hasSimpleNegRoots_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly ℝ m).HasSimpleNegRoots := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [hirzebruchEulerianPoly_one]
    exact ⟨isPosLeadRealRooted_one, by simp, by simp⟩
  | succ k hk ih =>
    rw [hirzebruchEulerianPoly_succ_eq_hirzebruchDerivStep hk]
    refine ih.hirzebruchDerivStep ?_
    rw [natDegree_hirzebruchEulerianPoly ℝ hk]
    exact_mod_cast (by omega : k - 1 < k)

/-- Consecutive Hirzebruch–Eulerian polynomials satisfy Brändén interlacing:
$p_{m + 1}(X) \ll X p_m(X)$ for every $m \ge 1$. -/
theorem brandenInterlaces_hirzebruchEulerianPoly_succ {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly ℝ (m + 1)).BrandenInterlaces (X * hirzebruchEulerianPoly ℝ m) := by
  rw [hirzebruchEulerianPoly_succ_eq_hirzebruchDerivStep hm]
  refine (hasSimpleNegRoots_hirzebruchEulerianPoly hm).brandenInterlaces_hirzebruchDerivStep ?_
  rw [natDegree_hirzebruchEulerianPoly ℝ hm]
  exact_mod_cast (by omega : m - 1 < m)

/-- For every $m \ge 1$, the shifted Eulerian polynomial $X p_m(X) \in \mathbb{R}[X]$ is
positive-leading nonpositive real-rooted. -/
theorem isNonposRealRooted_X_mul_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (X * hirzebruchEulerianPoly ℝ m).IsNonposRealRooted :=
  isNonposRealRooted_X_mul (hasSimpleNegRoots_hirzebruchEulerianPoly hm).isNonposRealRooted

/-- Sharpness at $m = 0$: `hirzebruchEulerianPoly ℝ 0 = 0` does not have simple negative roots. -/
theorem not_hasSimpleNegRoots_hirzebruchEulerianPoly_zero :
    ¬ (hirzebruchEulerianPoly ℝ 0).HasSimpleNegRoots := fun h ↦ by
  rw [hirzebruchEulerianPoly_zero] at h
  exact h.ne_zero rfl

/-- Boundary sharpness at $a = \deg q$: for $q(X) = X + 1$ of degree $1$,
`hirzebruchDerivStep 1 (X + 1) = 3 X + 1` has degree $1$ rather than $\deg q + 1 = 2$. -/
theorem natDegree_hirzebruchDerivStep_self_lt :
    (hirzebruchDerivStep (1 : ℝ) (X + 1)).natDegree = 1 := by
  have heq : hirzebruchDerivStep (1 : ℝ) (X + 1) = C 3 * X + C 1 := by
    rw [hirzebruchDerivStep_def]
    simp only [derivative_add, derivative_X, derivative_one, add_zero, mul_one, C_1, C_ofNat]
    ring
  rw [heq]
  exact natDegree_linear (by norm_num)

/-- Boundary sharpness for $a < \deg q$: for $q(X) = X + 1$ and $a = 0 < 1 = \deg q$,
`hirzebruchDerivStep 0 (X + 1) = -X^2 + 2 X + 1` has negative leading coefficient $-1$ and fails
`IsPosLeadRealRooted`. -/
theorem not_isPosLeadRealRooted_hirzebruchDerivStep_zero :
    ¬ (hirzebruchDerivStep (0 : ℝ) (X + 1)).IsPosLeadRealRooted := fun h ↦ by
  have h2 : (hirzebruchDerivStep (0 : ℝ) (X + 1)).coeff 2 = -1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_hirzebruchDerivStep]
    norm_num [coeff_add, coeff_X, coeff_one]
  have hdeg : (hirzebruchDerivStep (0 : ℝ) (X + 1)).natDegree = 2 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      have hqdeg : (X + 1 : ℝ[X]).natDegree = 1 := by simp
      exact coeff_hirzebruchDerivStep_eq_zero_of_lt (by omega)
    · exact le_natDegree_of_ne_zero (by rw [h2]; norm_num)
  have hlead := h.leadingCoeff_pos
  rw [leadingCoeff, hdeg, h2] at hlead
  linarith

end RealRootedness

end Polynomial
