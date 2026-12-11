/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# Weight-$4$ Apostol–Carlitz Dedekind Sum Reciprocity Laws

This module proves the three weight-$4$ reciprocity laws for the two-dimensional Apostol–Carlitz
generalized Dedekind sums $s_{1,3}(a, c)$, $s_{2,2}(a, c)$, and $s_{3,1}(a, c)$ for coprime
positive integers $a, c \in \mathbb{N}$, together with the sign-reversed modular-inverse swap
symmetry when $a d \equiv -1 \pmod{c}$.

All proofs are purely algebraic over $\mathbb{Q}$: we define the rational polynomial integral
operator $\int_0^1 P(t)\,dt$ on `Polynomial ℚ`, establish its algebraic fundamental theorem of
calculus and subdivision invariance, evaluate the two-factor periodic Bernoulli integrals via
`Polynomial.bernoulli_eval_raabe`, and apply the cyclic jump-sum fundamental theorem of calculus to
the six weight-$5$ piecewise-polynomial triples on $[0, 1]$ partitioned into $a c$ equal
subintervals.

## Main results

- `PaperLib.NumberTheory.GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one`:
  modular-inverse swap when $a d \equiv -1 \pmod{c}$.
- `PaperLib.NumberTheory.GaussSum.apostolCarlitzDedekindSum_one_three_reciprocity`:
  weight-$4$ reciprocity law for $s_{1,3}(a, c)$ and $s_{1,3}(c, a)$.
- `PaperLib.NumberTheory.GaussSum.apostolCarlitzDedekindSum_two_two_reciprocity`:
  mixed weight-$4$ reciprocity law relating $s_{2,2}(a, c)$, $s_{2,2}(c, a)$, and $s_{1,3}(c, a)$.
- `PaperLib.NumberTheory.GaussSum.apostolCarlitzDedekindSum_three_one_reciprocity`:
  weight-$4$ reciprocity law relating $s_{3,1}(a, c)$, $s_{3,1}(c, a)$, $s_{1,3}(c, a)$, and
  $s_{2,2}(c, a)$.

## References

- T. M. Apostol, *Generalized Dedekind sums and transformation formulae of certain Lambert series*,
  Duke Mathematical Journal **17** (1950), no. 2, 147–157, DOI: `10.1215/s0012-7094-50-01716-9`.
- L. Carlitz, *Generalized Dedekind sums*, Mathematische Zeitschrift **85** (1964), 83–90,
  DOI: `10.1007/bf01114880`.
- R. R. Hall, J. C. Wilson, and D. Zagier, *Reciprocity formulae for general Dedekind–Rademacher
  sums*, Acta Arithmetica **73** (1995), no. 4, 389–396, DOI: `10.4064/aa-73-4-389-396`.
- H. Lang, *Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer
  Zahlkörper*, Journal für die reine und angewandte Mathematik **233** (1968), 123–175,
  DOI: `10.1515/crll.1968.233.123`.
- H. Rademacher and E. Grosswald, *Dedekind Sums*, Carus Mathematical Monographs **16**,
  Mathematical Association of America, Washington, DC, 1972, DOI: `10.5948/upo9781614440161`.
-/

public section

open Finset Polynomial _root_.GaussSum

namespace PaperLib.NumberTheory.GaussSum

/-! ### 1. Algebraic Polynomial Integral on $[0, 1]$ and Low-Degree Bernoulli Polynomials -/

section PolyIntAndBernoulli

private noncomputable def polyInt (P : Polynomial ℚ) : ℚ :=
  P.sum fun i c ↦ c / ((i + 1 : ℕ) : ℚ)

private lemma polyInt_zero : polyInt 0 = 0 := by
  simp [polyInt]

private lemma polyInt_add (P Q : Polynomial ℚ) :
    polyInt (P + Q) = polyInt P + polyInt Q := by
  unfold polyInt
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ zero_div _) (fun _ _ _ ↦ add_div _ _ _)

private lemma polyInt_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyInt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, polyInt_add, ih, Finset.sum_insert ha]

private lemma polyInt_monomial (n : ℕ) (a : ℚ) :
    polyInt (Polynomial.monomial n a) = a / ((n + 1 : ℕ) : ℚ) := by
  unfold polyInt
  rw [Polynomial.sum_monomial_index _ _ (zero_div _)]

private lemma polyInt_C_mul (a : ℚ) (P : Polynomial ℚ) :
    polyInt (Polynomial.C a * P) = a * polyInt P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, polyInt_add, hP, hQ, polyInt_add, mul_add]
  | monomial n b =>
    rw [Polynomial.C_mul_monomial, polyInt_monomial, polyInt_monomial, mul_div_assoc]

private lemma polyInt_derivative (P : Polynomial ℚ) :
    polyInt (Polynomial.derivative P) = P.eval 1 - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, polyInt_add, hP, hQ, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    cases n with
    | zero => simp [polyInt_zero]
    | succ n =>
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, polyInt_monomial,
        Polynomial.eval_monomial, Polynomial.eval_monomial, one_pow,
        zero_pow (Nat.succ_ne_zero n), mul_one, mul_zero, sub_zero]
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn]

private noncomputable def polyAntideriv (P : Polynomial ℚ) : Polynomial ℚ :=
  P.sum fun i c ↦ Polynomial.monomial (i + 1) (c / ((i + 1 : ℕ) : ℚ))

private lemma derivative_polyAntideriv (P : Polynomial ℚ) :
    Polynomial.derivative (polyAntideriv P) = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hadd : polyAntideriv (P + Q) = polyAntideriv P + polyAntideriv Q := by
      unfold polyAntideriv
      exact Polynomial.sum_add_index P Q _ (fun _ ↦ by simp only [zero_div, map_zero])
        (fun _ _ _ ↦ by rw [add_div, map_add])
    rw [hadd, map_add, hP, hQ]
  | monomial n a =>
    have hmon : polyAntideriv (Polynomial.monomial n a) =
        Polynomial.monomial (n + 1) (a / ((n + 1 : ℕ) : ℚ)) := by
      unfold polyAntideriv
      rw [Polynomial.sum_monomial_index _ _ (by simp only [zero_div, map_zero])]
    rw [hmon, Polynomial.derivative_monomial, Nat.add_sub_cancel]
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    congr 1
    field_simp [hn]

private lemma bernoulli_three_val : _root_.bernoulli 3 = 0 :=
  _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)

private lemma bernoulli_two_eq :
    Polynomial.bernoulli 2 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_monomial]
  norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  ring

private lemma bernoulli_three_eq :
    Polynomial.bernoulli 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_monomial]
  norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    bernoulli_three_val]
  ring

private lemma derivative_bernoulli_low {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.derivative (Polynomial.bernoulli k) =
      Polynomial.C (k : ℚ) * Polynomial.bernoulli (k - 1) := by
  refine Polynomial.funext fun x ↦ ?_
  rcases hk with rfl | rfl | rfl
  · simp [Polynomial.bernoulli_one, Polynomial.bernoulli_zero]
  · simp [bernoulli_two_eq, Polynomial.bernoulli_one]; ring
  · simp [bernoulli_three_eq, bernoulli_two_eq]; ring

private lemma eval_bernoulli_zero_low {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (Polynomial.bernoulli k).eval 0 =
      if k = 1 then -(1 / 2 : ℚ) else if k = 2 then (1 / 6 : ℚ) else 0 := by
  rcases hk with rfl | rfl | rfl
  · simp [Polynomial.bernoulli_one]
  · simp [bernoulli_two_eq]
  · simp [bernoulli_three_eq]

private lemma eval_bernoulli_one_low {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (Polynomial.bernoulli k).eval 1 =
      if k = 1 then (1 / 2 : ℚ) else if k = 2 then (1 / 6 : ℚ) else 0 := by
  rcases hk with rfl | rfl | rfl
  · simp [Polynomial.bernoulli_one]; norm_num
  · simp [bernoulli_two_eq]
  · simp [bernoulli_three_eq]; norm_num

private lemma polyInt_bernoulli_one_three :
    polyInt (Polynomial.bernoulli 1 * Polynomial.bernoulli 3) = -(1 / 120 : ℚ) := by
  let Q : Polynomial ℚ :=
    Polynomial.C (1 / 5 : ℚ) * Polynomial.X ^ 5 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 4 +
      Polynomial.C (5 / 12 : ℚ) * Polynomial.X ^ 3 - Polynomial.C (1 / 8 : ℚ) * Polynomial.X ^ 2
  have hQ : Polynomial.derivative Q = Polynomial.bernoulli 1 * Polynomial.bernoulli 3 := by
    refine Polynomial.funext fun x ↦ ?_
    simp [Q, Polynomial.bernoulli_one, bernoulli_three_eq]
    ring
  rw [← hQ, polyInt_derivative]
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num

private lemma polyInt_bernoulli_three_one :
    polyInt (Polynomial.bernoulli 3 * Polynomial.bernoulli 1) = -(1 / 120 : ℚ) := by
  rw [mul_comm, polyInt_bernoulli_one_three]

private lemma polyInt_bernoulli_two_two :
    polyInt (Polynomial.bernoulli 2 * Polynomial.bernoulli 2) = (1 / 180 : ℚ) := by
  let Q : Polynomial ℚ :=
    Polynomial.C (1 / 5 : ℚ) * Polynomial.X ^ 5 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 4 +
      Polynomial.C (4 / 9 : ℚ) * Polynomial.X ^ 3 - Polynomial.C (1 / 6 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 36 : ℚ) * Polynomial.X
  have hQ : Polynomial.derivative Q = Polynomial.bernoulli 2 * Polynomial.bernoulli 2 := by
    refine Polynomial.funext fun x ↦ ?_
    simp [Q, bernoulli_two_eq]
    ring
  rw [← hQ, polyInt_derivative]
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num

end PolyIntAndBernoulli

/-! ### 2. Subinterval Bernoulli Polynomials, Subdivision Invariance, and Two-Factor Integrals -/

section SubintervalIntegrals

private noncomputable def subLin (q m : ℕ) : Polynomial ℚ :=
  Polynomial.C (((m % q : ℕ) : ℚ) / (q : ℚ)) + Polynomial.C (1 / (q : ℚ)) * Polynomial.X

private noncomputable def subB (k q m : ℕ) : Polynomial ℚ :=
  (Polynomial.bernoulli k).comp (subLin q m)

private lemma subLin_mod (q m : ℕ) : subLin q (m % q) = subLin q m := by
  simp [subLin]

private lemma subB_mod (k q m : ℕ) : subB k q (m % q) = subB k q m := by
  simp [subB, subLin_mod]

private lemma subB_zero (q m : ℕ) : subB 0 q m = 1 := by
  simp [subB, Polynomial.bernoulli_zero]

private lemma derivative_subLin (q m : ℕ) :
    Polynomial.derivative (subLin q m) = Polynomial.C (1 / (q : ℚ)) := by
  simp [subLin]

private lemma derivative_subB {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (q m : ℕ) :
    Polynomial.derivative (subB k q m) =
      Polynomial.C ((k : ℚ) / (q : ℚ)) * subB (k - 1) q m := by
  rw [subB, Polynomial.derivative_comp, derivative_bernoulli_low hk, derivative_subLin,
    Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul,
    show (1 / (q : ℚ)) * (k : ℚ) = (k : ℚ) / (q : ℚ) by ring]
  rfl

private lemma polyInt_subdivision (P : Polynomial ℚ) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℚ)) * ∑ r ∈ Finset.range n, polyInt (P.comp (subLin n r)) = polyInt P := by
  let Q := polyAntideriv P
  have hQ : Polynomial.derivative Q = P := derivative_polyAntideriv P
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ r ∈ Finset.range n,
      (1 / (n : ℚ)) * polyInt (P.comp (subLin n r)) =
        Q.eval (((r + 1 : ℕ) : ℚ) / (n : ℚ)) - Q.eval ((r : ℚ) / (n : ℚ)) := by
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    have hder : Polynomial.derivative (Q.comp (subLin n r)) =
        Polynomial.C (1 / (n : ℚ)) * P.comp (subLin n r) := by
      rw [Polynomial.derivative_comp, hQ, derivative_subLin, mul_comm]
    rw [← polyInt_C_mul, ← hder, polyInt_derivative, Polynomial.eval_comp, Polynomial.eval_comp]
    have h0 : (subLin n r).eval 0 = (r : ℚ) / (n : ℚ) := by
      simp [subLin, Nat.mod_eq_of_lt hrn]
    have h1 : (subLin n r).eval 1 = ((r + 1 : ℕ) : ℚ) / (n : ℚ) := by
      simp only [subLin, Nat.mod_eq_of_lt hrn, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, mul_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [h0, h1]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun r ↦ Q.eval ((r : ℚ) / n))]
  simp only [Nat.cast_zero, zero_div, div_self hnQ]
  rw [← polyInt_derivative, hQ]

private lemma sum_subB_eq_raabe (k q : ℕ) (hq : 0 < q) :
    ∑ u ∈ Finset.range q, subB k q u =
      Polynomial.C ((q : ℚ) ^ (1 - (k : ℤ))) * Polynomial.bernoulli k := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine Polynomial.funext fun x ↦ ?_
  have hsum : (∑ u ∈ Finset.range q, subB k q u).eval x =
      ∑ u ∈ Finset.range q, (subB k q u).eval x :=
    map_sum (Polynomial.evalRingHom x) _ _
  rw [hsum, Polynomial.eval_mul, Polynomial.eval_C]
  have heval : ∀ u ∈ Finset.range q,
      (subB k q u).eval x = (Polynomial.bernoulli k).eval (x / (q : ℚ) + (u : ℚ) / (q : ℚ)) := by
    intro u hu
    have huq : u < q := Finset.mem_range.mp hu
    simp only [subB, subLin, Nat.mod_eq_of_lt huq, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    congr 1; ring
  rw [Finset.sum_congr rfl heval, Polynomial.bernoulli_eval_raabe k q hq (x / (q : ℚ)),
    mul_div_cancel₀ _ hqQ]

private lemma sum_subB_mul_eq_raabe (k a c r : ℕ) (ha : 0 < a) (hc : 0 < c) (hr : r < c) :
    ∑ j ∈ Finset.range a, subB k (a * c) (j * c + r) =
      Polynomial.C ((a : ℚ) ^ (1 - (k : ℤ))) * subB k c r := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  refine Polynomial.funext fun x ↦ ?_
  have hsum : (∑ j ∈ Finset.range a, subB k (a * c) (j * c + r)).eval x =
      ∑ j ∈ Finset.range a, (subB k (a * c) (j * c + r)).eval x :=
    map_sum (Polynomial.evalRingHom x) _ _
  rw [hsum, Polynomial.eval_mul, Polynomial.eval_C]
  have heval : ∀ j ∈ Finset.range a,
      (subB k (a * c) (j * c + r)).eval x =
        (Polynomial.bernoulli k).eval
          (((r : ℚ) + x) / ((a : ℚ) * (c : ℚ)) + (j : ℚ) / (a : ℚ)) := by
    intro j hj
    have hja : j < a := Finset.mem_range.mp hj
    have hlt : j * c + r < a * c := by
      calc j * c + r < j * c + c := Nat.add_lt_add_left hr _
        _ = (j + 1) * c := by ring
        _ ≤ a * c := Nat.mul_le_mul_right c hja
    simp only [subB, subLin, Nat.mod_eq_of_lt hlt, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul]
    congr 1; field_simp [haQ, hcQ]; ring
  rw [Finset.sum_congr rfl heval,
    Polynomial.bernoulli_eval_raabe k a ha (((r : ℚ) + x) / ((a : ℚ) * (c : ℚ)))]
  congr 1
  simp only [subB, subLin, Nat.mod_eq_of_lt hr, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  congr 1; field_simp [haQ, hcQ]

private noncomputable def tripleInt (p q r a c : ℕ) : ℚ :=
  (1 / ((a * c : ℕ) : ℚ)) *
    ∑ m ∈ Finset.range (a * c), polyInt (subB p (a * c) m * subB q c m * subB r a m)

private lemma tripleInt_right_zero (p q a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    tripleInt p q 0 a c =
      ((a : ℚ) ^ (-(p : ℤ))) * polyInt (Polynomial.bernoulli p * Polynomial.bernoulli q) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  unfold tripleInt
  simp only [subB_zero, mul_one]
  have hsplit :
      ∑ m ∈ Finset.range (a * c), polyInt (subB p (a * c) m * subB q c m) =
        ∑ r ∈ Finset.range c, ∑ j ∈ Finset.range a,
          polyInt (subB p (a * c) (j * c + r) * subB q c (j * c + r)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun m _ ↦ (m % c, m / c)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.mod_lt m hc, (Nat.div_lt_iff_lt_mul hc).mpr (Finset.mem_range.mp hm)⟩
    · intro m₁ _ m₂ _ h
      rw [Prod.mk.injEq] at h
      have h1 := Nat.div_add_mod m₁ c
      have h2 := Nat.div_add_mod m₂ c
      rw [h.1, h.2] at h1
      omega
    · intro p' hp'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
      refine ⟨p'.2 * c + p'.1, Finset.mem_range.mpr ?_, ?_⟩
      · calc p'.2 * c + p'.1 < p'.2 * c + c := Nat.add_lt_add_left hp'.1 _
          _ = (p'.2 + 1) * c := by ring
          _ ≤ a * c := Nat.mul_le_mul_right c hp'.2
      · rw [Prod.mk.injEq]
        refine ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp'.1], ?_⟩
        rw [mul_comm p'.2 c, Nat.mul_add_div hc, Nat.div_eq_of_lt hp'.1, add_zero]
    · intro m _
      have hdiv : m / c * c + m % c = m := by linarith [Nat.div_add_mod m c]
      simp [hdiv]
  rw [hsplit]
  have hinner : ∀ r ∈ Finset.range c,
      ∑ j ∈ Finset.range a, polyInt (subB p (a * c) (j * c + r) * subB q c (j * c + r)) =
        (a : ℚ) ^ (1 - (p : ℤ)) *
          polyInt ((Polynomial.bernoulli p * Polynomial.bernoulli q).comp (subLin c r)) := by
    intro r hr
    have hrc : r < c := Finset.mem_range.mp hr
    have hmod : ∀ j ∈ Finset.range a, subB q c (j * c + r) = subB q c r := fun j _ ↦ by
      rw [← subB_mod q c (j * c + r), Nat.mul_add_mod_self_right, subB_mod]
    calc ∑ j ∈ Finset.range a, polyInt (subB p (a * c) (j * c + r) * subB q c (j * c + r))
        = ∑ j ∈ Finset.range a, polyInt (subB p (a * c) (j * c + r) * subB q c r) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hmod j hj]
      _ = polyInt ((∑ j ∈ Finset.range a, subB p (a * c) (j * c + r)) * subB q c r) := by
          rw [Finset.sum_mul, polyInt_sum]
      _ = polyInt (Polynomial.C ((a : ℚ) ^ (1 - (p : ℤ))) * (subB p c r * subB q c r)) := by
          rw [sum_subB_mul_eq_raabe p a c r ha hc hrc, mul_assoc]
      _ = (a : ℚ) ^ (1 - (p : ℤ)) *
            polyInt ((Polynomial.bernoulli p * Polynomial.bernoulli q).comp (subLin c r)) := by
          rw [polyInt_C_mul, Polynomial.mul_comp]; rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hsub := polyInt_subdivision (Polynomial.bernoulli p * Polynomial.bernoulli q) hc
  have hsum_eq :
      ∑ r ∈ Finset.range c,
          polyInt ((Polynomial.bernoulli p * Polynomial.bernoulli q).comp (subLin c r)) =
        (c : ℚ) * polyInt (Polynomial.bernoulli p * Polynomial.bernoulli q) := by
    have := congrArg ((c : ℚ) * ·) hsub
    simpa [mul_assoc, hcQ] using this
  rw [hsum_eq, Nat.cast_mul, zpow_sub₀ haQ, zpow_one, zpow_neg]
  field_simp [haQ, hcQ]

private lemma tripleInt_mid_zero (p r a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    tripleInt p 0 r a c =
      ((c : ℚ) ^ (-(p : ℤ))) * polyInt (Polynomial.bernoulli p * Polynomial.bernoulli r) := by
  have hsymm : tripleInt p 0 r a c = tripleInt p r 0 c a := by
    unfold tripleInt
    rw [mul_comm a c]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [subB_zero, mul_one]
  rw [hsymm, tripleInt_right_zero p r c a hc ha]

private lemma tripleInt_left_zero (q r a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    tripleInt 0 q r a c =
      ((c : ℚ) ^ (-(q : ℤ))) * ((a : ℚ) ^ (-(r : ℤ))) *
        polyInt (Polynomial.bernoulli q * Polynomial.bernoulli r) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  unfold tripleInt
  simp only [subB_zero, one_mul]
  rw [← polyInt_sum]
  have hcrt :
      ∑ m ∈ Finset.range (a * c), subB q c m * subB r a m =
        (∑ u ∈ Finset.range c, subB q c u) * (∑ v ∈ Finset.range a, subB r a v) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun m _ ↦ (m % c, m % a)) ?_ ?_ ?_ ?_
    · intro m _
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.mod_lt m hc, Nat.mod_lt m ha⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Prod.mk.injEq] at h
      have h1 : m₁ ≡ m₂ [MOD a] := h.2
      have h2 : m₁ ≡ m₂ [MOD c] := h.1
      have h3 : m₁ ≡ m₂ [MOD a * c] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hm₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hm₂)] at h3
      exact h3
    · intro p' hp'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
      obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop.symm p'.1 p'.2
      refine ⟨k % (a * c), Finset.mem_range.mpr (Nat.mod_lt k (Nat.mul_pos ha hc)), ?_⟩
      rw [Prod.mk.injEq]
      have hkc : k % (a * c) % c = k % c := Nat.mod_mod_of_dvd k (dvd_mul_left c a)
      have hka : k % (a * c) % a = k % a := Nat.mod_mod_of_dvd k (dvd_mul_right a c)
      rw [hkc, hka]
      exact ⟨Eq.trans hk1 (Nat.mod_eq_of_lt hp'.1), Eq.trans hk2 (Nat.mod_eq_of_lt hp'.2)⟩
    · intro m _
      rw [subB_mod q c m, subB_mod r a m]
  rw [hcrt, sum_subB_eq_raabe q c hc, sum_subB_eq_raabe r a ha, mul_mul_mul_comm, ← map_mul,
    polyInt_C_mul, Nat.cast_mul, zpow_sub₀ hcQ, zpow_sub₀ haQ, zpow_one, zpow_one, zpow_neg,
    zpow_neg]
  field_simp [haQ, hcQ]

end SubintervalIntegrals

/-! ### 3. Cyclic Jump-Sum FTC on $[0, 1]$ and the Six Weight-$5$ Equations -/

section SixFTCEquations

private lemma eval_subB_zero_eq_periodic_of_not_dvd {k d m : ℕ} (hd : 0 < d)
    (hnd : ¬ d ∣ (m + 1)) :
    (subB k d m).eval 1 = Rat.periodicBernoulli k (((m + 1 : ℕ) : ℚ) / (d : ℚ)) ∧
      (subB k d (m + 1)).eval 0 = Rat.periodicBernoulli k (((m + 1 : ℕ) : ℚ) / (d : ℚ)) := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd_gt : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    rw [hd1] at hnd
    exact hnd (one_dvd _)
  have hmod_ne : (m + 1) % d ≠ 0 := fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (m + 1) % d < d := Nat.mod_lt _ hd
  have hstep : m % d + 1 = (m + 1) % d := by
    have hlt : m % d < d := Nat.mod_lt m hd
    have hne : m % d + 1 ≠ d := by
      intro heq
      have hdiv := Nat.div_add_mod m d
      exact hnd ⟨m / d + 1, by linarith⟩
    calc m % d + 1 = (m % d + 1) % d := (Nat.mod_eq_of_lt (by omega)).symm
      _ = (m % d + 1 % d) % d := by rw [Nat.mod_eq_of_lt hd_gt]
      _ = (m + 1) % d := (Nat.add_mod m 1 d).symm
  have hdiv_eq : ((m + 1 : ℕ) : ℚ) / (d : ℚ) =
      ((((m + 1) % d : ℕ) : ℚ) / (d : ℚ)) + ((((m + 1) / d : ℕ) : ℤ) : ℚ) := by
    have hnat : (m + 1 : ℕ) = (m + 1) % d + d * ((m + 1) / d) := by
      linarith [Nat.div_add_mod (m + 1) d]
    have hq : ((m + 1 : ℕ) : ℚ) =
        (((m + 1) % d : ℕ) : ℚ) + (d : ℚ) * (((m + 1) / d : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [hq, Int.cast_natCast]
    field_simp [hdQ]
  have hfr_self : Int.fract ((((m + 1) % d : ℕ) : ℚ) / (d : ℚ)) =
      (((m + 1) % d : ℕ) : ℚ) / (d : ℚ) := by
    refine Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by exact_mod_cast hd)).mpr ?_⟩
    exact_mod_cast hmod_lt
  have hfr_ne : Int.fract ((((m + 1) % d : ℕ) : ℚ) / (d : ℚ)) ≠ 0 := by
    rw [hfr_self]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hmod_ne) hdQ
  have hper : Rat.periodicBernoulli k (((m + 1 : ℕ) : ℚ) / (d : ℚ)) =
      (Polynomial.bernoulli k).eval ((((m + 1) % d : ℕ) : ℚ) / (d : ℚ)) := by
    rw [hdiv_eq, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_of_fract_ne_zero k hfr_ne,
      hfr_self]
  rw [hper]
  constructor
  · simp only [subB, subLin, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, mul_one]
    congr 1
    have hcast : ((m % d : ℕ) : ℚ) + 1 = (((m + 1) % d : ℕ) : ℚ) := by exact_mod_cast hstep
    rw [← add_div, hcast]
  · simp only [subB, subLin, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]

private lemma eval_subB_of_dvd {k d m : ℕ} (hd : 0 < d) (hdvd : d ∣ (m + 1)) :
    (subB k d m).eval 1 = (Polynomial.bernoulli k).eval 1 ∧
      (subB k d (m + 1)).eval 0 = (Polynomial.bernoulli k).eval 0 := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmod0 : (m + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmodm : m % d + 1 = d := by
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · simp at ht
      · exact ht0
    have hm : m = d * (t - 1) + (d - 1) := by
      have : d * t = d * (t - 1) + d := by
        calc d * t = d * (t - 1 + 1) := by rw [Nat.sub_add_cancel ht0]
          _ = d * (t - 1) + d := by ring
      omega
    have hmd : m % d = d - 1 := by
      rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    omega
  constructor
  · simp only [subB, subLin, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, mul_one]
    congr 1
    have hcast : ((m % d : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast hmodm
    rw [← add_div, hcast, div_self hdQ]
  · simp only [subB, subLin, hmod0, Nat.cast_zero, zero_div, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero]

private lemma eval_subB_two_or_three {k d m : ℕ} (hk : k = 2 ∨ k = 3) (hd : 0 < d) :
    (subB k d m).eval 1 = Rat.periodicBernoulli k (((m + 1 : ℕ) : ℚ) / (d : ℚ)) ∧
      (subB k d (m + 1)).eval 0 = Rat.periodicBernoulli k (((m + 1 : ℕ) : ℚ) / (d : ℚ)) := by
  by_cases hdvd : d ∣ (m + 1)
  · obtain ⟨hL, hR⟩ := eval_subB_of_dvd (k := k) hd hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hrat : ((m + 1 : ℕ) : ℚ) / (d : ℚ) = (0 : ℚ) + ((t : ℤ) : ℚ) := by
      have : ((m + 1 : ℕ) : ℚ) = (d : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [this, Int.cast_natCast]; field_simp [hdQ]; ring
    rw [hrat, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_eval_zero]
    rcases hk with rfl | rfl
    · rw [hL, hR, eval_bernoulli_one_low (Or.inr (Or.inl rfl)),
        eval_bernoulli_zero_low (Or.inr (Or.inl rfl))]
      simp [_root_.bernoulli_two]
    · rw [hL, hR, eval_bernoulli_one_low (Or.inr (Or.inr rfl)),
        eval_bernoulli_zero_low (Or.inr (Or.inr rfl))]
      simp [bernoulli_three_val]
  · exact eval_subB_zero_eq_periodic_of_not_dvd hd hdvd

private lemma eval_subB_one_sub {d m : ℕ} (hd : 0 < d) :
    (subB 1 d m).eval 1 - (subB 1 d (m + 1)).eval 0 = if d ∣ (m + 1) then 1 else 0 := by
  split_ifs with hdvd
  · obtain ⟨hL, hR⟩ := eval_subB_of_dvd (k := 1) hd hdvd
    rw [hL, hR, eval_bernoulli_one_low (Or.inl rfl), eval_bernoulli_zero_low (Or.inl rfl)]
    norm_num
  · obtain ⟨hL, hR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) hd hdvd
    rw [hL, hR, sub_self]

private lemma master_ftc {p q r a c : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 3)
    (hq : q = 1 ∨ q = 2 ∨ q = 3) (hr : r = 1 ∨ r = 2 ∨ r = 3)
    (ha : 0 < a) (hc : 0 < c) :
    ∑ m ∈ Finset.range (a * c),
        ((subB p (a * c) m).eval 1 * (subB q c m).eval 1 * (subB r a m).eval 1 -
          (subB p (a * c) (m + 1)).eval 0 * (subB q c (m + 1)).eval 0 *
            (subB r a (m + 1)).eval 0) =
      (p : ℚ) * tripleInt (p - 1) q r a c +
        (q : ℚ) * (a : ℚ) * tripleInt p (q - 1) r a c +
        (r : ℚ) * (c : ℚ) * tripleInt p q (r - 1) a c := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hac : 0 < a * c := Nat.mul_pos ha hc
  let F : ℕ → Polynomial ℚ := fun m ↦ subB p (a * c) m * subB q c m * subB r a m
  have hcyc :
      ∑ m ∈ Finset.range (a * c), (F ((m + 1) % (a * c))).eval 0 =
        ∑ m ∈ Finset.range (a * c), (F m).eval 0 := by
    refine Finset.sum_bij (fun m _ ↦ (m + 1) % (a * c)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ hac)
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 : m₁ < a * c := Finset.mem_range.mp hm₁
      have h2 : m₂ < a * c := Finset.mem_range.mp hm₂
      by_cases e1 : m₁ + 1 = a * c <;> by_cases e2 : m₂ + 1 = a * c
      · omega
      · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro n hn
      have hnlt : n < a * c := Finset.mem_range.mp hn
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨a * c - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hac, Nat.mod_self]
      · refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hnlt]
  have hF_mod : ∀ m, F ((m + 1) % (a * c)) = F (m + 1) := fun m ↦ by
    dsimp only [F]
    have h1 : subB p (a * c) ((m + 1) % (a * c)) = subB p (a * c) (m + 1) := subB_mod _ _ _
    have h2 : subB q c ((m + 1) % (a * c)) = subB q c (m + 1) := by
      rw [← subB_mod q c ((m + 1) % (a * c)), Nat.mod_mod_of_dvd _ (dvd_mul_left c a), subB_mod]
    have h3 : subB r a ((m + 1) % (a * c)) = subB r a (m + 1) := by
      rw [← subB_mod r a ((m + 1) % (a * c)), Nat.mod_mod_of_dvd _ (dvd_mul_right a c), subB_mod]
    rw [h1, h2, h3]
  have hlhs :
      ∑ m ∈ Finset.range (a * c),
          ((subB p (a * c) m).eval 1 * (subB q c m).eval 1 * (subB r a m).eval 1 -
            (subB p (a * c) (m + 1)).eval 0 * (subB q c (m + 1)).eval 0 *
              (subB r a (m + 1)).eval 0) =
        ∑ m ∈ Finset.range (a * c), polyInt (Polynomial.derivative (F m)) := by
    rw [Finset.sum_sub_distrib]
    have hA : ∑ m ∈ Finset.range (a * c),
          (subB p (a * c) (m + 1)).eval 0 * (subB q c (m + 1)).eval 0 *
            (subB r a (m + 1)).eval 0 =
        ∑ m ∈ Finset.range (a * c), (F m).eval 0 := by
      rw [← hcyc]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hF_mod m]
      simp [F]
    rw [hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polyInt_derivative]
    simp [F]
  rw [hlhs]
  have hder : ∀ m, polyInt (Polynomial.derivative (F m)) =
      ((p : ℚ) / ((a * c : ℕ) : ℚ)) *
          polyInt (subB (p - 1) (a * c) m * subB q c m * subB r a m) +
        ((q : ℚ) * (a : ℚ) / ((a * c : ℕ) : ℚ)) *
          polyInt (subB p (a * c) m * subB (q - 1) c m * subB r a m) +
        ((r : ℚ) * (c : ℚ) / ((a * c : ℕ) : ℚ)) *
          polyInt (subB p (a * c) m * subB q c m * subB (r - 1) a m) := by
    intro m
    have hprod : Polynomial.derivative (F m) =
        Polynomial.C ((p : ℚ) / ((a * c : ℕ) : ℚ)) *
            (subB (p - 1) (a * c) m * subB q c m * subB r a m) +
          Polynomial.C ((q : ℚ) * (a : ℚ) / ((a * c : ℕ) : ℚ)) *
            (subB p (a * c) m * subB (q - 1) c m * subB r a m) +
          Polynomial.C ((r : ℚ) * (c : ℚ) / ((a * c : ℕ) : ℚ)) *
            (subB p (a * c) m * subB q c m * subB (r - 1) a m) := by
      have hq_eq : (q : ℚ) / (c : ℚ) = (q : ℚ) * (a : ℚ) / ((a * c : ℕ) : ℚ) := by
        rw [Nat.cast_mul]; field_simp [haQ, hcQ]
      have hr_eq : (r : ℚ) / (a : ℚ) = (r : ℚ) * (c : ℚ) / ((a * c : ℕ) : ℚ) := by
        rw [Nat.cast_mul]; field_simp [haQ, hcQ]
      dsimp only [F]
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, derivative_subB hp,
        derivative_subB hq, derivative_subB hr, hq_eq, hr_eq]
      ring
    rw [hprod, polyInt_add, polyInt_add, polyInt_C_mul, polyInt_C_mul, polyInt_C_mul]
  simp_rw [hder]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  unfold tripleInt
  ring

private lemma sum_periodic_mul_of_div_eq_apostol {i j a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    ∑ m ∈ (Finset.range (a * c)).filter (fun m ↦ c ∣ m + 1),
        Rat.periodicBernoulli i (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
          Rat.periodicBernoulli j (((m + 1 : ℕ) : ℚ) / (a : ℚ)) =
      apostolCarlitzDedekindSum i j (c : ℤ) (a : ℤ) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [apostolCarlitzDedekindSum_def, Int.natAbs_natCast]
  refine Finset.sum_bij (fun m _ ↦ ((m + 1) / c) % a) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    obtain ⟨t₁, ht₁⟩ := hm₁.2
    obtain ⟨t₂, ht₂⟩ := hm₂.2
    have hdiv1 : (m₁ + 1) / c = t₁ := by rw [ht₁, Nat.mul_div_cancel_left _ hc]
    have hdiv2 : (m₂ + 1) / c = t₂ := by rw [ht₂, Nat.mul_div_cancel_left _ hc]
    rw [hdiv1, hdiv2] at h
    have ht1_pos : 0 < t₁ := by
      rcases Nat.eq_zero_or_pos t₁ with rfl | h0
      · simp at ht₁
      · exact h0
    have ht2_pos : 0 < t₂ := by
      rcases Nat.eq_zero_or_pos t₂ with rfl | h0
      · simp at ht₂
      · exact h0
    have ht1_le : t₁ ≤ a := by nlinarith [hm₁.1, ht₁]
    have ht2_le : t₂ ≤ a := by nlinarith [hm₂.1, ht₂]
    have ht_eq : t₁ = t₂ := by
      by_cases e1 : t₁ = a <;> by_cases e2 : t₂ = a
      · omega
      · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    nlinarith [ht₁, ht₂, ht_eq]
  · intro k hk
    have hka : k < a := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨a * c - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Nat.mul_pos ha hc; omega), ?_⟩, ?_⟩
      · rw [Nat.sub_add_cancel (Nat.mul_pos ha hc)]; exact dvd_mul_left c a
      · rw [Nat.sub_add_cancel (Nat.mul_pos ha hc), Nat.mul_div_cancel _ hc, Nat.mod_self]
    · refine ⟨k * c - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · have hkc : 0 < k * c := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hc
        have hle : k * c ≤ a * c := Nat.mul_le_mul_right c hka.le
        omega
      · rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk0) hc)]
        exact dvd_mul_left c k
      · rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk0) hc),
          Nat.mul_div_cancel _ hc, Nat.mod_eq_of_lt hka]
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨t, ht⟩ := hm.2
    have hdiv : (m + 1) / c = t := by rw [ht, Nat.mul_div_cancel_left _ hc]
    rw [hdiv]
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · simp at ht
      · exact h0
    have ht_le : t ≤ a := by nlinarith [hm.1, ht]
    have htQ : ((m + 1 : ℕ) : ℚ) = (c : ℚ) * (t : ℚ) := by exact_mod_cast ht
    by_cases hta : t = a
    · rw [hta, Nat.mod_self, Nat.cast_zero, zero_div, mul_zero, zero_div]
      have h1 : ((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ) = (0 : ℚ) + ((1 : ℤ) : ℚ) := by
        rw [htQ, hta, Nat.cast_mul]; field_simp [haQ, hcQ]; norm_num
      have h2 : ((m + 1 : ℕ) : ℚ) / (a : ℚ) = (0 : ℚ) + ((c : ℤ) : ℚ) := by
        rw [htQ, hta, Int.cast_natCast]; field_simp [haQ]; ring
      rw [h1, h2, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_add_intCast]
    · rw [Nat.mod_eq_of_lt (by omega : t < a)]
      have h1 : ((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ) = (t : ℚ) / (a : ℚ) := by
        rw [htQ, Nat.cast_mul]; field_simp [haQ, hcQ]
      have h2 : ((m + 1 : ℕ) : ℚ) / (a : ℚ) = ((c : ℤ) : ℚ) * (t : ℚ) / (a : ℚ) := by
        rw [htQ, Int.cast_natCast]
      rw [h1, h2]

private lemma sum_periodic_mul_of_div_eq_apostol_right {i j a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    ∑ m ∈ (Finset.range (a * c)).filter (fun m ↦ a ∣ m + 1),
        Rat.periodicBernoulli i (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
          Rat.periodicBernoulli j (((m + 1 : ℕ) : ℚ) / (c : ℚ)) =
      apostolCarlitzDedekindSum i j (a : ℤ) (c : ℤ) := by
  have h := sum_periodic_mul_of_div_eq_apostol (i := i) (j := j) (a := c) (c := a) hc ha
  simpa [mul_comm c a] using h

private lemma ftc_eq_122 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    5 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 =
      1 + 360 * (a : ℚ) ^ 3 * (c : ℚ) ^ 2 * tripleInt 1 1 2 a c +
        360 * (a : ℚ) ^ 2 * (c : ℚ) ^ 3 * tripleInt 1 2 1 a c := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h := master_ftc (p := 1) (q := 2) (r := 2) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inl rfl)) ha hc
  have h022 : tripleInt 0 2 2 a c = 1 / (180 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2) := by
    rw [tripleInt_left_zero 2 2 a c ha hc hcop, polyInt_bernoulli_two_two, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    field_simp [haQ, hcQ]
  have hlhs :
      ∑ m ∈ Finset.range (a * c),
          ((subB 1 (a * c) m).eval 1 * (subB 2 c m).eval 1 * (subB 2 a m).eval 1 -
            (subB 1 (a * c) (m + 1)).eval 0 * (subB 2 c (m + 1)).eval 0 *
              (subB 2 a (m + 1)).eval 0) = (1 / 36 : ℚ) := by
    have hterm : ∀ m ∈ Finset.range (a * c),
        (subB 1 (a * c) m).eval 1 * (subB 2 c m).eval 1 * (subB 2 a m).eval 1 -
          (subB 1 (a * c) (m + 1)).eval 0 * (subB 2 c (m + 1)).eval 0 *
            (subB 2 a (m + 1)).eval 0 = if m = a * c - 1 then (1 / 36 : ℚ) else 0 := by
      intro m hm
      have hmlt : m < a * c := Finset.mem_range.mp hm
      obtain ⟨hqL, hqR⟩ := eval_subB_two_or_three (k := 2) (Or.inl rfl) hc (m := m)
      obtain ⟨hrL, hrR⟩ := eval_subB_two_or_three (k := 2) (Or.inl rfl) ha (m := m)
      rw [hqL, hqR, hrL, hrR]
      have hfac :
          (subB 1 (a * c) m).eval 1 * Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) *
              Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) -
            (subB 1 (a * c) (m + 1)).eval 0 *
              Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) *
              Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) =
          ((subB 1 (a * c) m).eval 1 - (subB 1 (a * c) (m + 1)).eval 0) *
            Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) *
            Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) := by ring
      rw [hfac, eval_subB_one_sub (Nat.mul_pos ha hc)]
      have hdvd_iff : a * c ∣ m + 1 ↔ m = a * c - 1 := by
        constructor
        · intro hdvd
          have hle : a * c ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
          omega
        · rintro rfl; rw [Nat.sub_add_cancel (Nat.mul_pos ha hc)]
      by_cases h2 : m = a * c - 1
      · have h1 : a * c ∣ a * c - 1 + 1 := by rw [Nat.sub_add_cancel (Nat.mul_pos ha hc)]
        simp only [h2, h1, ↓reduceIte]
        rw [Nat.sub_add_cancel (Nat.mul_pos ha hc)]
        have hq0 : ((a * c : ℕ) : ℚ) / (c : ℚ) = (0 : ℚ) + ((a : ℤ) : ℚ) := by
          rw [Nat.cast_mul, Int.cast_natCast]; field_simp [hcQ]; ring
        have hr0 : ((a * c : ℕ) : ℚ) / (a : ℚ) = (0 : ℚ) + ((c : ℤ) : ℚ) := by
          rw [Nat.cast_mul, Int.cast_natCast]; field_simp [haQ]; ring
        rw [hq0, hr0, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_add_intCast,
          Rat.periodicBernoulli_eval_zero]
        norm_num [_root_.bernoulli_two]
      · have h1 : ¬ a * c ∣ m + 1 := fun hd ↦ h2 (hdvd_iff.mp hd)
        simp only [h1, h2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : a * c - 1 ∈ Finset.range (a * c) :=
      Finset.mem_range.mpr (Nat.sub_lt (Nat.mul_pos ha hc) Nat.one_pos)
    simp [hmem]
  rw [hlhs] at h
  norm_num at h
  rw [h022] at h
  have hmul := congrArg (180 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 * ·) h
  field_simp [haQ, hcQ] at hmul
  linarith

private lemma ftc_eq_212 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    180 * (c : ℚ) ^ 2 * apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) =
      360 * (c : ℚ) ^ 2 * tripleInt 1 1 2 a c + (a : ℚ) +
        360 * (c : ℚ) ^ 3 * tripleInt 2 1 1 a c := by
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h := master_ftc (p := 2) (q := 1) (r := 2) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    (Or.inr (Or.inl rfl)) ha hc
  have h202 : tripleInt 2 0 2 a c = 1 / (180 * (c : ℚ) ^ 2) := by
    rw [tripleInt_mid_zero 2 2 a c ha hc, polyInt_bernoulli_two_two, zpow_neg, zpow_natCast]
    field_simp [hcQ]
  have hlhs :
      ∑ m ∈ Finset.range (a * c),
          ((subB 2 (a * c) m).eval 1 * (subB 1 c m).eval 1 * (subB 2 a m).eval 1 -
            (subB 2 (a * c) (m + 1)).eval 0 * (subB 1 c (m + 1)).eval 0 *
              (subB 2 a (m + 1)).eval 0) =
        apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) := by
    rw [← sum_periodic_mul_of_div_eq_apostol ha hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    obtain ⟨hpL, hpR⟩ := eval_subB_two_or_three (k := 2) (Or.inl rfl) (Nat.mul_pos ha hc) (m := m)
    obtain ⟨hrL, hrR⟩ := eval_subB_two_or_three (k := 2) (Or.inl rfl) ha (m := m)
    rw [hpL, hpR, hrL, hrR]
    have hfac :
        Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
            (subB 1 c m).eval 1 * Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) -
          Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
            (subB 1 c (m + 1)).eval 0 * Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) =
        ((subB 1 c m).eval 1 - (subB 1 c (m + 1)).eval 0) *
          (Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
            Rat.periodicBernoulli 2 (((m + 1 : ℕ) : ℚ) / (a : ℚ))) := by ring
    rw [hfac, eval_subB_one_sub hc]
    split_ifs <;> ring
  rw [hlhs] at h
  norm_num at h
  rw [h202] at h
  have hmul := congrArg (180 * (c : ℚ) ^ 2 * ·) h
  field_simp [hcQ] at hmul
  linarith

private lemma ftc_eq_221 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    180 * (a : ℚ) ^ 2 * apostolCarlitzDedekindSum 2 2 (a : ℤ) (c : ℤ) =
      360 * (a : ℚ) ^ 2 * tripleInt 1 2 1 a c + (c : ℚ) +
        360 * (a : ℚ) ^ 3 * tripleInt 2 1 1 a c := by
  have h := ftc_eq_212 (a := c) (c := a) hc ha
  have hswap : ∀ p q r, tripleInt p q r c a = tripleInt p r q a c := fun p q r ↦ by
    unfold tripleInt; rw [mul_comm c a]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [hswap 1 1 2, hswap 2 1 1] at h
  linarith

private lemma ftc_eq_131 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    120 * (a : ℚ) * (c : ℚ) ^ 3 * apostolCarlitzDedekindSum 1 3 (a : ℤ) (c : ℤ) =
      -1 + 360 * (a : ℚ) ^ 2 * (c : ℚ) ^ 3 * tripleInt 1 2 1 a c - (c : ℚ) ^ 4 := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h := master_ftc (p := 1) (q := 3) (r := 1) (Or.inl rfl) (Or.inr (Or.inr rfl))
    (Or.inl rfl) ha hc
  have h031 : tripleInt 0 3 1 a c = -(1 : ℚ) / (120 * (a : ℚ) * (c : ℚ) ^ 3) := by
    rw [tripleInt_left_zero 3 1 a c ha hc hcop, polyInt_bernoulli_three_one, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, pow_one]
    field_simp [haQ, hcQ]
  have h130 : tripleInt 1 3 0 a c = -(1 : ℚ) / (120 * (a : ℚ)) := by
    rw [tripleInt_right_zero 1 3 a c ha hc, polyInt_bernoulli_one_three, zpow_neg, zpow_natCast,
      pow_one]
    field_simp [haQ]
  have hlhs :
      ∑ m ∈ Finset.range (a * c),
          ((subB 1 (a * c) m).eval 1 * (subB 3 c m).eval 1 * (subB 1 a m).eval 1 -
            (subB 1 (a * c) (m + 1)).eval 0 * (subB 3 c (m + 1)).eval 0 *
              (subB 1 a (m + 1)).eval 0) =
        apostolCarlitzDedekindSum 1 3 (a : ℤ) (c : ℤ) := by
    rw [← sum_periodic_mul_of_div_eq_apostol_right ha hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmlt : m < a * c := Finset.mem_range.mp hm
    obtain ⟨hqL, hqR⟩ := eval_subB_two_or_three (k := 3) (Or.inr rfl) hc (m := m)
    rw [hqL, hqR]
    by_cases hlast : m + 1 = a * c
    · have h0 : Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) = 0 := by
        have hq0 : ((m + 1 : ℕ) : ℚ) / (c : ℚ) = (0 : ℚ) + ((a : ℤ) : ℚ) := by
          rw [hlast, Nat.cast_mul, Int.cast_natCast]; field_simp [hcQ]; ring
        rw [hq0, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_eval_zero]
        simp [bernoulli_three_val]
      rw [h0]
      simp
    · have hnd_ac : ¬ a * c ∣ m + 1 := fun hdvd ↦ by
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
      obtain ⟨hpL, hpR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) (Nat.mul_pos ha hc) hnd_ac
      rw [hpL, hpR]
      have hfac :
          Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
              Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) * (subB 1 a m).eval 1 -
            Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
              Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) *
              (subB 1 a (m + 1)).eval 0 =
          ((subB 1 a m).eval 1 - (subB 1 a (m + 1)).eval 0) *
            (Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
              Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / (c : ℚ))) := by ring
      rw [hfac, eval_subB_one_sub ha]
      split_ifs <;> ring
  rw [hlhs] at h
  norm_num at h
  rw [h031, h130] at h
  have hmul := congrArg (120 * (a : ℚ) * (c : ℚ) ^ 3 * ·) h
  field_simp [haQ, hcQ] at hmul
  linarith

private lemma ftc_eq_113 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    120 * (a : ℚ) ^ 3 * (c : ℚ) * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) =
      -1 + 360 * (a : ℚ) ^ 3 * (c : ℚ) ^ 2 * tripleInt 1 1 2 a c - (a : ℚ) ^ 4 := by
  have h := ftc_eq_131 (a := c) (c := a) hc ha hcop.symm
  have hswap : tripleInt 1 2 1 c a = tripleInt 1 1 2 a c := by
    unfold tripleInt; rw [mul_comm c a]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [hswap] at h
  linarith

private lemma ftc_eq_311 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    120 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3 *
        (apostolCarlitzDedekindSum 3 1 (c : ℤ) (a : ℤ) +
          apostolCarlitzDedekindSum 3 1 (a : ℤ) (c : ℤ)) =
      360 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3 * tripleInt 2 1 1 a c - (a : ℚ) ^ 4 - (c : ℚ) ^ 4 := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h := master_ftc (p := 3) (q := 1) (r := 1) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    (Or.inl rfl) ha hc
  have h301 : tripleInt 3 0 1 a c = -(1 : ℚ) / (120 * (c : ℚ) ^ 3) := by
    rw [tripleInt_mid_zero 3 1 a c ha hc, polyInt_bernoulli_three_one, zpow_neg, zpow_natCast]
    field_simp [hcQ]
  have h310 : tripleInt 3 1 0 a c = -(1 : ℚ) / (120 * (a : ℚ) ^ 3) := by
    rw [tripleInt_right_zero 3 1 a c ha hc, polyInt_bernoulli_three_one, zpow_neg, zpow_natCast]
    field_simp [haQ]
  have hlhs :
      ∑ m ∈ Finset.range (a * c),
          ((subB 3 (a * c) m).eval 1 * (subB 1 c m).eval 1 * (subB 1 a m).eval 1 -
            (subB 3 (a * c) (m + 1)).eval 0 * (subB 1 c (m + 1)).eval 0 *
              (subB 1 a (m + 1)).eval 0) =
        apostolCarlitzDedekindSum 3 1 (c : ℤ) (a : ℤ) +
          apostolCarlitzDedekindSum 3 1 (a : ℤ) (c : ℤ) := by
    rw [← sum_periodic_mul_of_div_eq_apostol ha hc,
      ← sum_periodic_mul_of_div_eq_apostol_right ha hc,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmlt : m < a * c := Finset.mem_range.mp hm
    obtain ⟨hpL, hpR⟩ := eval_subB_two_or_three (k := 3) (Or.inr rfl) (Nat.mul_pos ha hc) (m := m)
    rw [hpL, hpR]
    by_cases hlast : m + 1 = a * c
    · have h0 : Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) = 0 := by
        have hq0 : ((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ) = (0 : ℚ) + ((1 : ℤ) : ℚ) := by
          rw [hlast, Nat.cast_mul]; field_simp [haQ, hcQ]; norm_num
        rw [hq0, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_eval_zero]
        simp [bernoulli_three_val]
      rw [h0]
      simp
    · have hnd_ac : ¬ a * c ∣ m + 1 := fun hdvd ↦ by
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
      by_cases hc_dvd : c ∣ m + 1
      · have hnd_a : ¬ a ∣ m + 1 := fun ha_dvd ↦ hnd_ac (hcop.mul_dvd_of_dvd_of_dvd ha_dvd hc_dvd)
        obtain ⟨hrL, hrR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) ha hnd_a
        rw [hrL, hrR]
        have hfac :
            Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                (subB 1 c m).eval 1 * Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) -
              Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                (subB 1 c (m + 1)).eval 0 *
                Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (a : ℚ)) =
            ((subB 1 c m).eval 1 - (subB 1 c (m + 1)).eval 0) *
              (Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (a : ℚ))) := by ring
        rw [hfac, eval_subB_one_sub hc]
        simp [hc_dvd, hnd_a]
      · by_cases ha_dvd : a ∣ m + 1
        · obtain ⟨hqL, hqR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) hc hc_dvd
          rw [hqL, hqR]
          have hfac :
              Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                  Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) * (subB 1 a m).eval 1 -
                Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                  Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (c : ℚ)) *
                  (subB 1 a (m + 1)).eval 0 =
              ((subB 1 a m).eval 1 - (subB 1 a (m + 1)).eval 0) *
                (Rat.periodicBernoulli 3 (((m + 1 : ℕ) : ℚ) / ((a * c : ℕ) : ℚ)) *
                  Rat.periodicBernoulli 1 (((m + 1 : ℕ) : ℚ) / (c : ℚ))) := by ring
          rw [hfac, eval_subB_one_sub ha]
          simp [hc_dvd, ha_dvd]
        · obtain ⟨hqL, hqR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) hc hc_dvd
          obtain ⟨hrL, hrR⟩ := eval_subB_zero_eq_periodic_of_not_dvd (k := 1) ha ha_dvd
          rw [hqL, hqR, hrL, hrR]
          simp [hc_dvd, ha_dvd]
  rw [hlhs] at h
  norm_num at h
  rw [h301, h310] at h
  have hmul := congrArg (120 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3 * ·) h
  field_simp [haQ, hcQ] at hmul
  linarith

end SixFTCEquations

/-! ### 4. Public Weight-$4$ Reciprocity Theorems and Sign-Reversed Modular-Inverse Swap -/

section PublicTheorems

/-- Sign-reversed modular-inverse weight-swap symmetry for Apostol–Carlitz Dedekind sums: if
$a d \equiv -1 \pmod{c}$, then $s_{i, j}(a, c) = (-1)^i s_{j, i}(d, c)$. -/
theorem apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one {i j c : ℕ} {a d : ℤ}
    (had : a * d ≡ -1 [ZMOD (c : ℤ)]) :
    apostolCarlitzDedekindSum i j a (c : ℤ) =
      (-1) ^ i * apostolCarlitzDedekindSum j i d (c : ℤ) := by
  have h1 : a * (-d) ≡ 1 [ZMOD (c : ℤ)] := by
    have hneg := had.neg
    simpa [mul_neg] using hneg
  rw [apostolCarlitzDedekindSum_swap_of_mul_modEq_one h1, apostolCarlitzDedekindSum_neg_left]

/-- **Weight-$4$ reciprocity law for $s_{1, 3}$** (Apostol 1950): for coprime positive integers
$a, c \in \mathbb{N}$,
$120 a c \bigl(a^2 s_{1,3}(c, a) + c^2 s_{1,3}(a, c)\bigr) = 5 a^2 c^2 - a^4 - c^4 - 3$. -/
theorem apostolCarlitzDedekindSum_one_three_reciprocity {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    120 * (a : ℚ) * (c : ℚ) *
        ((a : ℚ) ^ 2 * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) +
          (c : ℚ) ^ 2 * apostolCarlitzDedekindSum 1 3 (a : ℤ) (c : ℤ)) =
      5 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 - (a : ℚ) ^ 4 - (c : ℚ) ^ 4 - 3 := by
  have h122 := ftc_eq_122 ha hc hcop
  have h131 := ftc_eq_131 ha hc hcop
  have h113 := ftc_eq_113 ha hc hcop
  linarith

/-- **Weight-$4$ mixed reciprocity law for $s_{2, 2}$ and $s_{1, 3}$**: for coprime positive
integers $a, c \in \mathbb{N}$,
$30 c\,s_{2,2}(a, c) - 30 a\,s_{2,2}(c, a) + \frac{40 a}{c}\,s_{1,3}(c, a) =
  \frac{c^2}{6 a^2} - \frac{a^2}{2 c^2} - \frac{1}{2 a^2 c^2} + \frac{5}{6}$. -/
theorem apostolCarlitzDedekindSum_two_two_reciprocity {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    30 * (c : ℚ) * apostolCarlitzDedekindSum 2 2 (a : ℤ) (c : ℤ) -
        30 * (a : ℚ) * apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) +
        40 * ((a : ℚ) / (c : ℚ)) * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) =
      (c : ℚ) ^ 2 / (6 * (a : ℚ) ^ 2) - (a : ℚ) ^ 2 / (2 * (c : ℚ) ^ 2) -
        1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2) + 5 / 6 := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h122 := ftc_eq_122 ha hc hcop
  have h113 := ftc_eq_113 ha hc hcop
  have h212 := ftc_eq_212 ha hc
  have h221 := ftc_eq_221 ha hc
  have hpoly :
      180 * (a : ℚ) ^ 2 * (c : ℚ) ^ 3 * apostolCarlitzDedekindSum 2 2 (a : ℤ) (c : ℤ) -
          180 * (a : ℚ) ^ 3 * (c : ℚ) ^ 2 * apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) +
          240 * (a : ℚ) ^ 3 * (c : ℚ) * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) =
        (c : ℚ) ^ 4 - 3 * (a : ℚ) ^ 4 - 3 + 5 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 := by
    linear_combination (c : ℚ) ^ 3 * h221 - (a : ℚ) ^ 3 * h212 + 2 * h113 - h122
  field_simp [haQ, hcQ]
  linarith

/-- **Weight-$4$ reciprocity law for $s_{3, 1}$, $s_{2, 2}$, and $s_{1, 3}$**: for coprime positive
integers $a, c \in \mathbb{N}$,
$40\,s_{3,1}(a, c) + 40\,s_{3,1}(c, a) + \frac{40}{c^2}\,s_{1,3}(c, a) -
  \frac{60}{c}\,s_{2,2}(c, a) = -\frac{1}{3 a^3 c^3} - \frac{a}{c^3} - \frac{c}{3 a^3}$. -/
theorem apostolCarlitzDedekindSum_three_one_reciprocity {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    40 * apostolCarlitzDedekindSum 3 1 (a : ℤ) (c : ℤ) +
        40 * apostolCarlitzDedekindSum 3 1 (c : ℤ) (a : ℤ) +
        (40 / (c : ℚ) ^ 2) * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) -
        (60 / (c : ℚ)) * apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) =
      -(1 / (3 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3) + (a : ℚ) / (c : ℚ) ^ 3 +
        (c : ℚ) / (3 * (a : ℚ) ^ 3)) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h311 := ftc_eq_311 ha hc hcop
  have h113 := ftc_eq_113 ha hc hcop
  have h212 := ftc_eq_212 ha hc
  have hpoly :
      120 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3 *
          (apostolCarlitzDedekindSum 3 1 (a : ℤ) (c : ℤ) +
            apostolCarlitzDedekindSum 3 1 (c : ℤ) (a : ℤ)) +
        120 * (a : ℚ) ^ 3 * (c : ℚ) * apostolCarlitzDedekindSum 1 3 (c : ℤ) (a : ℤ) -
        180 * (a : ℚ) ^ 3 * (c : ℚ) ^ 2 * apostolCarlitzDedekindSum 2 2 (c : ℤ) (a : ℤ) =
      -(1 + 3 * (a : ℚ) ^ 4 + (c : ℚ) ^ 4) := by
    linear_combination h311 + h113 - (a : ℚ) ^ 3 * h212
  field_simp [haQ, hcQ]
  linarith

end PublicTheorems

end PaperLib.NumberTheory.GaussSum
