module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.Algebra.Polynomial.NodalDerivative
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Higher Nodal Residue Sums and Zhang's Second-Order Bethe Ansatz Theorem

This module develops higher-order nodal derivative partial-fraction expansions, cyclic Lagrange
vanishing identities, moment sums of `Lagrange.nodalSecondSum`, and Y.-Z. Zhang's (2012)
polynomial Bethe ansatz criterion for second-order linear differential equations with polynomial
solutions having simple roots, complementing `PaperLib.Algebra.Polynomial.NodalDerivative`
(Zhang, J. Phys. A: Math. Theor. 45, 065206, 2012; J. Math. Phys. 54, 102104, 2013). All results
hold over arbitrary fields and are proved under standard Lean axioms.

## Main declarations

* `Lagrange.X_mul_nodal_erase`, `Lagrange.sum_erase_inv_sub_eq_zero`,
  `Lagrange.sum_erase_inv_sub_mul_eq_zero`: nodal recurrence and cyclic vanishing.
* `Lagrange.nodalSecondSum`, `Lagrange.nodalThirdSum`, `Lagrange.nodalFourthSum`: higher nodal
  residue sums, moments, and partial fractions of `derivative^[k] (Lagrange.nodal s r)`.
* `Polynomial.secondOrderBetheResidue`, `Polynomial.secondOrderBethePoly`,
  `Polynomial.secondOrderBethe_poly_eq`, `Polynomial.secondOrderBethe_eq_zero_iff`: Zhang's 2012
  second-order Bethe ansatz criterion and rational exact-solution / sharpness witnesses.

## References

* L. M. Nieto, S. Zarrinkamar, *Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic
  Model*, arXiv:2502.21145 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Lagrange

section NodalRecurrenceAndCyclicSums

open Polynomial

private lemma sum_erase_comm {α ι : Type*} [AddCommMonoid α] [DecidableEq ι]
    (s : Finset ι) (f : ι → ι → α) :
    ∑ j ∈ s, ∑ i ∈ s.erase j, f j i = ∑ i ∈ s, ∑ j ∈ s.erase i, f j i :=
  Finset.sum_comm' fun j i ↦ by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2.symm, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1.symm, h3⟩⟩

/-- Linear recurrence `X * nodal (s.erase i) r = nodal s r + C (r i) * nodal (s.erase i) r` for
`i ∈ s`. -/
theorem X_mul_nodal_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    X * nodal (s.erase i) r = nodal s r + C (r i) * nodal (s.erase i) r := by
  rw [nodal_eq_mul_nodal_erase hi]; ring

/-- Characteristic-free cyclic vanishing of first-order reciprocal node differences over any
field `K`. -/
theorem sum_erase_inv_sub_eq_zero {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (r : ι → K) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, (1 : K) / (r i - r j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.erase_insert hat]
    have hsplit : ∑ i ∈ t, ∑ j ∈ (insert a t).erase i, (1 : K) / (r i - r j) =
        (∑ i ∈ t, (1 : K) / (r i - r a)) +
          ∑ i ∈ t, ∑ j ∈ t.erase i, (1 : K) / (r i - r j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hit ↦ ?_
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hit hat).symm,
        Finset.sum_insert (Finset.mem_erase.not.mpr fun h ↦ hat h.2)]
    rw [hsplit, ih, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← neg_sub (r a) (r j), div_neg, add_neg_cancel]

private lemma inv_sub_mul_cyclic_three {K : Type*} [Field K] {x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (1 : K) / ((x - y) * (x - z)) + (1 : K) / ((y - x) * (y - z)) +
      (1 : K) / ((z - y) * (z - x)) = 0 := by
  field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz, sub_ne_zero.mpr hyz,
    sub_ne_zero.mpr hxy.symm, sub_ne_zero.mpr hyz.symm, sub_ne_zero.mpr hxz.symm]; ring

/-- Characteristic-free cyclic vanishing of second-order reciprocal node differences over any
field `K`, provided `r` is injective on `s`. -/
theorem sum_erase_inv_sub_mul_eq_zero {K ι : Type*} [Field K] [DecidableEq ι]
    {s : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) :
    ∑ i ∈ s, ∑ l ∈ s.erase i, ∑ j ∈ (s.erase i).erase l,
      (1 : K) / ((r i - r l) * (r i - r j)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hih := ih (hrs.mono (Finset.subset_insert a t))
    rw [Finset.sum_insert hat, Finset.erase_insert hat]
    have hsplit :
        ∑ i ∈ t, ∑ l ∈ (insert a t).erase i, ∑ j ∈ ((insert a t).erase i).erase l,
          (1 : K) / ((r i - r l) * (r i - r j)) =
        (∑ i ∈ t, ∑ j ∈ t.erase i, (1 : K) / ((r i - r a) * (r i - r j))) +
          ((∑ i ∈ t, ∑ l ∈ t.erase i, (1 : K) / ((r i - r l) * (r i - r a))) +
            ∑ i ∈ t, ∑ l ∈ t.erase i, ∑ j ∈ (t.erase i).erase l,
              (1 : K) / ((r i - r l) * (r i - r j))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hit ↦ ?_
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hit hat).symm,
        Finset.sum_insert (Finset.mem_erase.not.mpr fun h ↦ hat h.2),
        Finset.erase_insert (Finset.mem_erase.not.mpr fun h ↦ hat h.2),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.erase_insert_of_ne
          (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hl) hat).symm,
        Finset.sum_insert (Finset.mem_erase.not.mpr fun h ↦ hat (Finset.mem_of_mem_erase h.2))]
    have hswap := sum_erase_comm t fun i l ↦ (1 : K) / ((r i - r l) * (r i - r a))
    rw [hsplit, hih, add_zero, hswap, ← add_assoc, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l hlt ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hjl ↦ ?_
    have hjt : j ∈ t := Finset.mem_of_mem_erase hjl
    exact inv_sub_mul_cyclic_three
      (fun h ↦ hat ((hrs (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hlt) h) ▸ hlt))
      (fun h ↦ hat ((hrs (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hjt) h) ▸ hjt))
      (fun h ↦ (Finset.mem_erase.mp hjl).1.symm
        (hrs (Finset.mem_insert_of_mem hlt) (Finset.mem_insert_of_mem hjt) h))

end NodalRecurrenceAndCyclicSums

section HigherNodalResidueSums

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Second-order nodal residue sum `∑ j ∈ s.erase i, 2 / (r i - r j)` at `i`. -/
def nodalSecondSum (s : Finset ι) (r : ι → K) (i : ι) : K :=
  ∑ j ∈ s.erase i, (2 : K) / (r i - r j)

/-- Unapplied unfolding equation for `Lagrange.nodalSecondSum`. -/
theorem nodalSecondSum_def :
    (nodalSecondSum : Finset ι → (ι → K) → ι → K) =
      fun s r i ↦ ∑ j ∈ s.erase i, (2 : K) / (r i - r j) := by rfl

/-- Evaluates `Lagrange.nodalSecondSum` at `s`, `r`, `i`. -/
@[simp, grind =]
theorem nodalSecondSum_apply (s : Finset ι) (r : ι → K) (i : ι) :
    nodalSecondSum s r i = ∑ j ∈ s.erase i, (2 : K) / (r i - r j) := by rfl

/-- Third-order nodal residue sum at `i`. -/
def nodalThirdSum (s : Finset ι) (r : ι → K) (i : ι) : K :=
  ∑ l ∈ s.erase i, ∑ j ∈ (s.erase i).erase l, (3 : K) / ((r i - r l) * (r i - r j))

/-- Unapplied unfolding equation for `Lagrange.nodalThirdSum`. -/
theorem nodalThirdSum_def :
    (nodalThirdSum : Finset ι → (ι → K) → ι → K) = fun s r i ↦
      ∑ l ∈ s.erase i, ∑ j ∈ (s.erase i).erase l, (3 : K) / ((r i - r l) * (r i - r j)) := by rfl

/-- Evaluates `Lagrange.nodalThirdSum` at `s`, `r`, `i`. -/
@[simp, grind =]
theorem nodalThirdSum_apply (s : Finset ι) (r : ι → K) (i : ι) :
    nodalThirdSum s r i =
      ∑ l ∈ s.erase i, ∑ j ∈ (s.erase i).erase l,
        (3 : K) / ((r i - r l) * (r i - r j)) := by rfl

/-- Fourth-order nodal residue sum at `i`. -/
def nodalFourthSum (s : Finset ι) (r : ι → K) (i : ι) : K :=
  ∑ p ∈ s.erase i, ∑ l ∈ (s.erase i).erase p, ∑ j ∈ ((s.erase i).erase p).erase l,
    (4 : K) / ((r i - r p) * (r i - r l) * (r i - r j))

/-- Unapplied unfolding equation for `Lagrange.nodalFourthSum`. -/
theorem nodalFourthSum_def :
    (nodalFourthSum : Finset ι → (ι → K) → ι → K) = fun s r i ↦
      ∑ p ∈ s.erase i, ∑ l ∈ (s.erase i).erase p, ∑ j ∈ ((s.erase i).erase p).erase l,
        (4 : K) / ((r i - r p) * (r i - r l) * (r i - r j)) := by rfl

/-- Evaluates `Lagrange.nodalFourthSum` at `s`, `r`, `i`. -/
@[simp, grind =]
theorem nodalFourthSum_apply (s : Finset ι) (r : ι → K) (i : ι) :
    nodalFourthSum s r i =
      ∑ p ∈ s.erase i, ∑ l ∈ (s.erase i).erase p, ∑ j ∈ ((s.erase i).erase p).erase l,
        (4 : K) / ((r i - r p) * (r i - r l) * (r i - r j)) := by rfl

end HigherNodalResidueSums

section MomentIdentities

variable {K ι : Type*} [Field K] [DecidableEq ι] {s : Finset ι} {r : ι → K}

/-- The zero-th moment of `Lagrange.nodalSecondSum` over `s` vanishes in every field `K`. -/
theorem sum_nodalSecondSum_eq_zero (s : Finset ι) (r : ι → K) :
    ∑ i ∈ s, nodalSecondSum s r i = 0 := by
  have hmul : ∀ i : ι, nodalSecondSum s r i = 2 * ∑ j ∈ s.erase i, (1 : K) / (r i - r j) :=
    fun i ↦ by rw [nodalSecondSum_apply, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun j _ ↦ (mul_one_div (2 : K) _).symm
  simp_rw [hmul, ← Finset.mul_sum, sum_erase_inv_sub_eq_zero, mul_zero]

/-- The zero-th moment of `Lagrange.nodalThirdSum` over `s` vanishes when `r` is injective on
`s`. -/
theorem sum_nodalThirdSum_eq_zero (hrs : Set.InjOn r s) :
    ∑ i ∈ s, nodalThirdSum s r i = 0 := by
  have hmul : ∀ i : ι, nodalThirdSum s r i = 3 * ∑ l ∈ s.erase i,
      ∑ j ∈ (s.erase i).erase l, (1 : K) / ((r i - r l) * (r i - r j)) := fun i ↦ by
    rw [nodalThirdSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_one_div (3 : K) _).symm
  simp_rw [hmul, ← Finset.mul_sum, sum_erase_inv_sub_mul_eq_zero hrs, mul_zero]

private lemma sum_sum_erase_const_mul (s : Finset ι) (f : ι → K) :
    ∑ i ∈ s, ∑ _ ∈ s.erase i, f i = ((s.card : K) - 1) * ∑ i ∈ s, f i := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_pred hne.card_pos]

private lemma sum_sum_erase_snd (s : Finset ι) (f : ι → K) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, f j = ((s.card : K) - 1) * ∑ i ∈ s, f i := by
  rw [sum_erase_comm]; exact sum_sum_erase_const_mul s f

private lemma sum_nodalSecondSum_pair (hrs : Set.InjOn r s) (f : K → K) (g : K → K → K)
    (hfg : ∀ x y : K, x ≠ y → f x / (x - y) + f y / (y - x) = g x y) :
    ∑ i ∈ s, f (r i) * nodalSecondSum s r i = ∑ i ∈ s, ∑ j ∈ s.erase i, g (r i) (r j) := by
  have hsplit : ∑ i ∈ s, f (r i) * nodalSecondSum s r i =
      (∑ i ∈ s, ∑ j ∈ s.erase i, f (r i) / (r i - r j)) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, f (r i) / (r i - r j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [nodalSecondSum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  conv_lhs => arg 2; rw [sum_erase_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj ↦
    let ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    hfg (r i) (r j) fun h ↦ hji (hrs hjs hi h.symm)

/-- First moment of `Lagrange.nodalSecondSum`:
`∑ i ∈ s, r i * nodalSecondSum s r i = s.card * (s.card - 1)` when `r` is injective on `s`. -/
theorem sum_mul_nodalSecondSum_eq (hrs : Set.InjOn r s) :
    ∑ i ∈ s, r i * nodalSecondSum s r i = (s.card : K) * ((s.card : K) - 1) := by
  rw [sum_nodalSecondSum_pair hrs (fun x ↦ x) (fun _ _ ↦ 1) fun x y hxy ↦ by
    field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm]; ring,
    sum_sum_erase_const_mul s (fun _ ↦ (1 : K))]
  simp [mul_comm]

/-- Second moment of `Lagrange.nodalSecondSum`:
`∑ i ∈ s, r i ^ 2 * nodalSecondSum s r i = 2 * (s.card - 1) * ∑ i ∈ s, r i` when `r` is injective
on `s`. -/
theorem sum_sq_mul_nodalSecondSum_eq (hrs : Set.InjOn r s) :
    ∑ i ∈ s, r i ^ 2 * nodalSecondSum s r i = 2 * ((s.card : K) - 1) * ∑ i ∈ s, r i := by
  rw [sum_nodalSecondSum_pair hrs (fun x ↦ x ^ 2) (fun x y ↦ x + y) fun x y hxy ↦ by
    field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm]; ring]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_sum_erase_const_mul s r, sum_sum_erase_snd s r]; ring

/-- Third moment of `Lagrange.nodalSecondSum`:
`∑ i ∈ s, r i ^ 3 * nodalSecondSum s r i = 2 * (s.card - 1) * ∑ i ∈ s, r i ^ 2 +
((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2)` when `r` is injective on `s`. -/
theorem sum_cube_mul_nodalSecondSum_eq (hrs : Set.InjOn r s) :
    ∑ i ∈ s, r i ^ 3 * nodalSecondSum s r i =
      2 * ((s.card : K) - 1) * ∑ i ∈ s, r i ^ 2 + ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) := by
  rw [sum_nodalSecondSum_pair hrs (fun x ↦ x ^ 3) (fun x y ↦ x ^ 2 + x * y + y ^ 2)
    fun x y hxy ↦ by field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm]; ring]
  have hcross : ∑ i ∈ s, ∑ j ∈ s.erase i, r i * r j = (∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2 := by
    have hsub : ∑ i ∈ s, ∑ j ∈ s.erase i, r i * r j =
        ∑ i ∈ s, (r i * (∑ j ∈ s, r j) - r i ^ 2) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi, mul_sub, sq]
    rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_sum_erase_const_mul s (fun i ↦ r i ^ 2), hcross,
    sum_sum_erase_snd s (fun i ↦ r i ^ 2)]; ring

/-- Third moment of `Lagrange.nodalSecondSum` expressed using ordered pairwise products over a
linear order on `ι`. -/
theorem sum_cube_mul_nodalSecondSum_eq_sum_lt [LinearOrder ι] (hrs : Set.InjOn r s) :
    ∑ i ∈ s, r i ^ 3 * nodalSecondSum s r i =
      2 * ((s.card : K) - 1) * ∑ i ∈ s, r i ^ 2 +
        2 * ∑ j ∈ s, ∑ k ∈ s.filter (j < ·), r j * r k := by
  have hpair := two_mul_sum_lt_sub_sq s r
  rw [sum_cube_mul_nodalSecondSum_eq hrs]; linear_combination -hpair

end MomentIdentities

section HigherNodalPartialFractions

open Polynomial

private lemma degree_iterate_derivative_nodal_lt {K ι : Type*} [CommRing K] [Nontrivial K]
    (s : Finset ι) (r : ι → K) {k : ℕ} (hk : 0 < k) :
    (derivative^[k] (nodal s r)).degree < s.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
    rw [Function.iterate_one, ← degree_nodal (v := r) (s := s)]
    exact degree_derivative_lt nodal_ne_zero
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact degree_derivative_le.trans_lt (ih (Nat.succ_pos m))

private lemma iterate_derivative_X_sub_C_mul {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    ∀ k : ℕ, derivative^[k + 1] ((X - C a) * p) =
      C ((k + 1 : ℕ) : R) * derivative^[k] p + (X - C a) * derivative^[k + 1] p
  | 0 => by simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_sub_C_mul a p k, derivative_add,
      derivative_C_mul, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul]
    simp only [← Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private lemma eval_iterate_derivative_nodal_at_node {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) (k : ℕ) :
    (derivative^[k + 1] (nodal s r)).eval (r i) =
      ((k + 1 : ℕ) : R) * (derivative^[k] (nodal (s.erase i) r)).eval (r i) := by
  rw [nodal_eq_mul_nodal_erase hi, iterate_derivative_X_sub_C_mul]; simp

private lemma second_derivative_nodal_eq_sum_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (r : ι → R) :
    derivative^[2] (nodal s r) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, nodal ((s.erase i).erase j) r := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_nodal, derivative_sum]
  exact Finset.sum_congr rfl fun i _ ↦ derivative_nodal

private lemma third_derivative_nodal_eq_sum_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (r : ι → R) :
    derivative^[3] (nodal s r) =
      ∑ p ∈ s, ∑ l ∈ s.erase p, ∑ j ∈ (s.erase p).erase l,
        nodal (((s.erase p).erase l).erase j) r := by
  rw [Function.iterate_succ_apply', second_derivative_nodal_eq_sum_erase, derivative_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [derivative_sum]; exact Finset.sum_congr rfl fun l _ ↦ derivative_nodal

private lemma sub_ne_zero_of_mem_subset_erase {K ι : Type*} [Field K] [DecidableEq ι]
    {s t : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) {i k : ι} (hi : i ∈ s)
    (ht : t ⊆ s.erase i) (hk : k ∈ t) : r i - r k ≠ 0 :=
  let ⟨hki, hks⟩ := Finset.mem_erase.mp (ht hk)
  sub_ne_zero.mpr fun h ↦ hki (hrs hks hi h.symm)

private lemma eval_nodal_subset_erase_ne_zero {K ι : Type*} [Field K] [DecidableEq ι]
    {s t : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) {i : ι} (hi : i ∈ s)
    (ht : t ⊆ s.erase i) : (nodal t r).eval (r i) ≠ 0 :=
  eval_nodal_not_at_node fun _k hk heq ↦
    sub_ne_zero_of_mem_subset_erase hrs hi ht hk (sub_eq_zero.mpr heq)

private lemma eval_sum_C_mul_nodal_erase_div_eval {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (r : ι → K) (c : ι → K) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (∑ i ∈ s, C (c i) * nodal (s.erase i) r).eval x / (nodal s r).eval x =
      ∑ i ∈ s, ((1 : K) / (x - r i)) * c i := by
  rw [eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxne : x - r i ≠ 0 := sub_ne_zero.mpr (hx i hi)
  have hQine : (nodal (s.erase i) r).eval x ≠ 0 :=
    eval_nodal_not_at_node fun j hj ↦ hx j (Finset.mem_of_mem_erase hj)
  have hfac : (nodal s r).eval x = (x - r i) * (nodal (s.erase i) r).eval x := by
    conv_lhs => rw [nodal_eq_mul_nodal_erase hi]; simp
  rw [eval_mul, eval_C, ← div_eq_mul_inv, hfac]; field_simp [hxne, hQine]

variable {K ι : Type*} [Field K] [DecidableEq ι] {s : Finset ι} {r : ι → K}

/-- Polynomial partial-fraction expansion of `derivative^[2] (nodal s r)` for `r` injective on
`s`. -/
theorem second_derivative_nodal_eq_sum (hrs : Set.InjOn r s) :
    derivative^[2] (nodal s r) =
      ∑ i ∈ s, C (nodalSecondSum s r i) * nodal (s.erase i) r := by
  rw [eq_sum_div_eval_derivative_nodal_mul_nodal_erase hrs
    (degree_iterate_derivative_nodal_lt s r (by omega))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_second_derivative_nodal_div_eval_derivative_nodal hrs hi, nodalSecondSum_apply,
    Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ mul_one_div (2 : K) _

/-- Polynomial partial-fraction expansion of `derivative^[3] (nodal s r)` for `r` injective on
`s`. -/
theorem third_derivative_nodal_eq_sum (hrs : Set.InjOn r s) :
    derivative^[3] (nodal s r) =
      ∑ i ∈ s, C (nodalThirdSum s r i) * nodal (s.erase i) r := by
  rw [eq_sum_div_eval_derivative_nodal_mul_nodal_erase hrs
    (degree_iterate_derivative_nodal_lt s r (by omega))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 2; rw [eval_third_derivative_nodal_at_node hi, eval_nodal_derivative_eval_node_eq hi,
    second_derivative_nodal_eq_sum_erase, eval_finsetSum, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul, nodalThirdSum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hprod : (nodal (s.erase i) r).eval (r i) =
      (r i - r l) * (r i - r j) * (nodal (((s.erase i).erase l).erase j) r).eval (r i) := by
    conv_lhs => rw [nodal_eq_mul_nodal_erase hl, nodal_eq_mul_nodal_erase hj]
    simp [mul_assoc]
  rw [← div_eq_mul_inv, hprod]
  field_simp [sub_ne_zero_of_mem_subset_erase hrs hi Finset.Subset.rfl hl,
    sub_ne_zero_of_mem_subset_erase hrs hi (Finset.erase_subset _ _) hj,
    eval_nodal_subset_erase_ne_zero (t := ((s.erase i).erase l).erase j) hrs hi
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]

/-- Polynomial partial-fraction expansion of `derivative^[4] (nodal s r)` for `r` injective on
`s`. -/
theorem fourth_derivative_nodal_eq_sum (hrs : Set.InjOn r s) :
    derivative^[4] (nodal s r) =
      ∑ i ∈ s, C (nodalFourthSum s r i) * nodal (s.erase i) r := by
  rw [eq_sum_div_eval_derivative_nodal_mul_nodal_erase hrs
    (degree_iterate_derivative_nodal_lt s r (by omega))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 2; rw [eval_iterate_derivative_nodal_at_node hi 3, eval_nodal_derivative_eval_node_eq hi,
    third_derivative_nodal_eq_sum_erase, eval_finsetSum, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul, nodalFourthSum_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hprod : (nodal (s.erase i) r).eval (r i) =
      (r i - r p) * (r i - r l) * (r i - r j) *
        (nodal ((((s.erase i).erase p).erase l).erase j) r).eval (r i) := by
    conv_lhs =>
      rw [nodal_eq_mul_nodal_erase hp, nodal_eq_mul_nodal_erase hl, nodal_eq_mul_nodal_erase hj]
    simp [mul_assoc]
  rw [← div_eq_mul_inv, hprod]
  field_simp [sub_ne_zero_of_mem_subset_erase hrs hi Finset.Subset.rfl hp,
    sub_ne_zero_of_mem_subset_erase hrs hi (Finset.erase_subset _ _) hl,
    sub_ne_zero_of_mem_subset_erase hrs hi
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hj,
    eval_nodal_subset_erase_ne_zero (t := (((s.erase i).erase p).erase l).erase j) hrs hi
      ((Finset.erase_subset _ _).trans <|
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
  norm_num

/-- Pointwise partial-fraction ratio of `derivative^[2] (nodal s r)` away from the nodes `r i`. -/
theorem eval_second_derivative_nodal_div_eval_eq_sum (hrs : Set.InjOn r s) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (nodal s r)).eval x / (nodal s r).eval x =
      ∑ i ∈ s, ((1 : K) / (x - r i)) * nodalSecondSum s r i := by
  rw [second_derivative_nodal_eq_sum hrs]; exact eval_sum_C_mul_nodal_erase_div_eval s r _ hx

/-- Pointwise partial-fraction ratio of `derivative^[3] (nodal s r)` away from the nodes `r i`. -/
theorem eval_third_derivative_nodal_div_eval_eq_sum (hrs : Set.InjOn r s) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[3] (nodal s r)).eval x / (nodal s r).eval x =
      ∑ i ∈ s, ((1 : K) / (x - r i)) * nodalThirdSum s r i := by
  rw [third_derivative_nodal_eq_sum hrs]; exact eval_sum_C_mul_nodal_erase_div_eval s r _ hx

/-- Pointwise partial-fraction ratio of `derivative^[4] (nodal s r)` away from the nodes `r i`. -/
theorem eval_fourth_derivative_nodal_div_eval_eq_sum (hrs : Set.InjOn r s) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[4] (nodal s r)).eval x / (nodal s r).eval x =
      ∑ i ∈ s, ((1 : K) / (x - r i)) * nodalFourthSum s r i := by
  rw [fourth_derivative_nodal_eq_sum hrs]; exact eval_sum_C_mul_nodal_erase_div_eval s r _ hx

end HigherNodalPartialFractions

end Lagrange

namespace Polynomial

section SecondOrderBetheDefs

/-- Bethe ansatz residue at node `i : ι` for `P₄ * y'' + P₃ * y' + P₂ * y` on
`y = Lagrange.nodal s r`. -/
noncomputable def secondOrderBetheResidue {K ι : Type*} [Field K] [DecidableEq ι]
    (P₄ P₃ : K[X]) (s : Finset ι) (r : ι → K) (i : ι) : K :=
  P₄.eval (r i) * Lagrange.nodalSecondSum s r i + P₃.eval (r i)

/-- Unapplied unfolding equation for `Polynomial.secondOrderBetheResidue`. -/
theorem secondOrderBetheResidue_def {K ι : Type*} [Field K] [DecidableEq ι]
    (P₄ P₃ : K[X]) (s : Finset ι) (r : ι → K) :
    secondOrderBetheResidue P₄ P₃ s r =
      fun i ↦ P₄.eval (r i) * Lagrange.nodalSecondSum s r i + P₃.eval (r i) := by rfl

/-- Evaluates `Polynomial.secondOrderBetheResidue` at node `i`. -/
@[simp, grind =]
theorem secondOrderBetheResidue_apply {K ι : Type*} [Field K] [DecidableEq ι]
    (P₄ P₃ : K[X]) (s : Finset ι) (r : ι → K) (i : ι) :
    secondOrderBetheResidue P₄ P₃ s r i =
      P₄.eval (r i) * Lagrange.nodalSecondSum s r i + P₃.eval (r i) := by rfl

/-- Quotient remainder polynomial `secondOrderBethePoly P₄ P₃ P₂ s r` in Zhang's second-order
Bethe ansatz identity. -/
noncomputable def secondOrderBethePoly {R ι : Type*} [CommRing R]
    (P₄ P₃ P₂ : R[X]) (s : Finset ι) (r : ι → R) : R[X] :=
  C ((s.card : R) * ((s.card : R) - 1) * P₄.coeff 4 +
      (s.card : R) * P₃.coeff 3 + P₂.coeff 2) * X ^ 2 +
    C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
        (s.card : R) * ((s.card : R) - 1) * P₄.coeff 3 +
        (s.card : R) * P₃.coeff 2 + P₂.coeff 1) * X +
    C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
        P₄.coeff 4 * ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) +
        (2 * ((s.card : R) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
        (s.card : R) * ((s.card : R) - 1) * P₄.coeff 2 +
        (s.card : R) * P₃.coeff 1 + P₂.coeff 0)

/-- Unapplied unfolding equation for `Polynomial.secondOrderBethePoly`. -/
theorem secondOrderBethePoly_def {R ι : Type*} [CommRing R] :
    (secondOrderBethePoly : R[X] → R[X] → R[X] → Finset ι → (ι → R) → R[X]) =
      fun P₄ P₃ P₂ s r ↦
        C ((s.card : R) * ((s.card : R) - 1) * P₄.coeff 4 +
            (s.card : R) * P₃.coeff 3 + P₂.coeff 2) * X ^ 2 +
          C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
              (s.card : R) * ((s.card : R) - 1) * P₄.coeff 3 +
              (s.card : R) * P₃.coeff 2 + P₂.coeff 1) * X +
          C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
              P₄.coeff 4 * ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) +
              (2 * ((s.card : R) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
              (s.card : R) * ((s.card : R) - 1) * P₄.coeff 2 +
              (s.card : R) * P₃.coeff 1 + P₂.coeff 0) := by rfl

section BethePolyAPI

variable {R ι : Type*} [CommRing R] (P₄ P₃ P₂ : R[X]) (s : Finset ι) (r : ι → R)

/-- Constant coefficient of `Polynomial.secondOrderBethePoly`. -/
@[simp, grind =]
theorem coeff_secondOrderBethePoly_zero :
    (secondOrderBethePoly P₄ P₃ P₂ s r).coeff 0 =
      (2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
        P₄.coeff 4 * ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) +
        (2 * ((s.card : R) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
        (s.card : R) * ((s.card : R) - 1) * P₄.coeff 2 +
        (s.card : R) * P₃.coeff 1 + P₂.coeff 0 := by
  rw [secondOrderBethePoly_def]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Linear (`X`) coefficient of `Polynomial.secondOrderBethePoly`. -/
@[simp, grind =]
theorem coeff_secondOrderBethePoly_one :
    (secondOrderBethePoly P₄ P₃ P₂ s r).coeff 1 =
      (2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
        (s.card : R) * ((s.card : R) - 1) * P₄.coeff 3 +
        (s.card : R) * P₃.coeff 2 + P₂.coeff 1 := by
  rw [secondOrderBethePoly_def]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Quadratic (`X ^ 2`) coefficient of `Polynomial.secondOrderBethePoly`. -/
@[simp, grind =]
theorem coeff_secondOrderBethePoly_two :
    (secondOrderBethePoly P₄ P₃ P₂ s r).coeff 2 =
      (s.card : R) * ((s.card : R) - 1) * P₄.coeff 4 +
        (s.card : R) * P₃.coeff 3 + P₂.coeff 2 := by
  rw [secondOrderBethePoly_def]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Every coefficient of degree `n ≥ 3` of `Polynomial.secondOrderBethePoly` vanishes. -/
@[simp, grind =]
theorem coeff_secondOrderBethePoly_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (secondOrderBethePoly P₄ P₃ P₂ s r).coeff n = 0 := by
  rw [secondOrderBethePoly_def]; simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp [show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]

/-- `Polynomial.secondOrderBethePoly` lies in `Polynomial.degreeLT R 3`. -/
theorem secondOrderBethePoly_mem_degreeLT :
    secondOrderBethePoly P₄ P₃ P₂ s r ∈ degreeLT R 3 :=
  mem_degreeLT.mpr <| (degree_lt_iff_coeff_zero _ _).mpr fun _ hn ↦
    coeff_secondOrderBethePoly_of_three_le P₄ P₃ P₂ s r hn

/-- Form of `Polynomial.secondOrderBethePoly` with ordered pairwise products `j < k`. -/
theorem secondOrderBethePoly_eq_sum_lt [LinearOrder ι] :
    secondOrderBethePoly P₄ P₃ P₂ s r =
      C ((s.card : R) * ((s.card : R) - 1) * P₄.coeff 4 +
          (s.card : R) * P₃.coeff 3 + P₂.coeff 2) * X ^ 2 +
        C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
            (s.card : R) * ((s.card : R) - 1) * P₄.coeff 3 +
            (s.card : R) * P₃.coeff 2 + P₂.coeff 1) * X +
        C ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
            2 * P₄.coeff 4 * (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), r j * r k) +
            (2 * ((s.card : R) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
            (s.card : R) * ((s.card : R) - 1) * P₄.coeff 2 +
            (s.card : R) * P₃.coeff 1 + P₂.coeff 0) := by
  have hsub : (∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2 =
      2 * ∑ j ∈ s, ∑ k ∈ s.filter (j < ·), r j * r k := by
    linear_combination -Lagrange.two_mul_sum_lt_sub_sq s r
  rw [secondOrderBethePoly_def]; dsimp only
  rw [hsub, ← mul_assoc, mul_comm (P₄.coeff 4) 2, mul_assoc]

/-- Characterizes `Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r = 0` via its coefficients. -/
theorem secondOrderBethePoly_eq_zero_iff :
    secondOrderBethePoly P₄ P₃ P₂ s r = 0 ↔
      ((s.card : R) * ((s.card : R) - 1) * P₄.coeff 4 +
          (s.card : R) * P₃.coeff 3 + P₂.coeff 2 = 0) ∧
        ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
          (s.card : R) * ((s.card : R) - 1) * P₄.coeff 3 +
          (s.card : R) * P₃.coeff 2 + P₂.coeff 1 = 0) ∧
        ((2 * ((s.card : R) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
          P₄.coeff 4 * ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) +
          (2 * ((s.card : R) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
          (s.card : R) * ((s.card : R) - 1) * P₄.coeff 2 +
          (s.card : R) * P₃.coeff 1 + P₂.coeff 0 = 0) :=
  ⟨fun h ↦ ⟨by rw [← coeff_secondOrderBethePoly_two P₄ P₃ P₂ s r, h, coeff_zero],
    by rw [← coeff_secondOrderBethePoly_one P₄ P₃ P₂ s r, h, coeff_zero],
    by rw [← coeff_secondOrderBethePoly_zero P₄ P₃ P₂ s r, h, coeff_zero]⟩,
   fun ⟨h2, h1, h0⟩ ↦ by rw [secondOrderBethePoly_def]; dsimp only; rw [h2, h1, h0]; simp⟩

end BethePolyAPI

end SecondOrderBetheDefs

section ZhangSecondOrderTheorem

private lemma expand_degreeLT_five {R : Type*} [CommRing R] {P : R[X]} (hP : P ∈ degreeLT R 5) :
    P = C (P.coeff 4) * X ^ 4 + C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hP; ext n
  rcases lt_or_ge n 5 with hn | hn
  · rcases n with _ | _ | _ | _ | _ | n <;> first | omega | simp
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hP n hn, mul_ite, mul_one,
      mul_zero]; split_ifs <;> first | omega | simp only [add_zero]

private lemma expand_degreeLT_three {R : Type*} [CommRing R] {P : R[X]} (hP : P ∈ degreeLT R 3) :
    P = C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  have hdeg := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hP)
  simpa [hdeg 4 (by omega), hdeg 3 (by omega)] using
    expand_degreeLT_five (degreeLT_mono (by omega) hP)

private lemma X_sq_mul_nodal_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    X ^ 2 * Lagrange.nodal (s.erase i) r =
      (X + C (r i)) * Lagrange.nodal s r + C (r i ^ 2) * Lagrange.nodal (s.erase i) r := by
  rw [sq, mul_assoc, Lagrange.X_mul_nodal_erase hi, mul_add, mul_left_comm,
    Lagrange.X_mul_nodal_erase hi]; simp only [map_pow]; ring

private lemma X_cube_mul_nodal_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    X ^ 3 * Lagrange.nodal (s.erase i) r =
      (X ^ 2 + C (r i) * X + C (r i ^ 2)) * Lagrange.nodal s r +
        C (r i ^ 3) * Lagrange.nodal (s.erase i) r := by
  rw [show (X : R[X]) ^ 3 = X * X ^ 2 by ring, mul_assoc, X_sq_mul_nodal_erase hi, mul_add,
    ← mul_assoc, mul_left_comm X (C (r i ^ 2)), Lagrange.X_mul_nodal_erase hi]
  simp only [map_pow]; ring

private lemma X_pow_four_mul_nodal_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    X ^ 4 * Lagrange.nodal (s.erase i) r =
      (X ^ 3 + C (r i) * X ^ 2 + C (r i ^ 2) * X + C (r i ^ 3)) * Lagrange.nodal s r +
        C (r i ^ 4) * Lagrange.nodal (s.erase i) r := by
  rw [show (X : R[X]) ^ 4 = X * X ^ 3 by ring, mul_assoc, X_cube_mul_nodal_erase hi, mul_add,
    ← mul_assoc, mul_left_comm X (C (r i ^ 3)), Lagrange.X_mul_nodal_erase hi]
  simp only [map_pow]; ring

private lemma mul_nodal_erase_of_degreeLT_five {R ι : Type*} [CommRing R] [DecidableEq ι]
    {P : R[X]} (hP : P ∈ degreeLT R 5) {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    P * Lagrange.nodal (s.erase i) r =
      (C (P.coeff 4) * X ^ 3 +
        C (P.coeff 4 * r i + P.coeff 3) * X ^ 2 +
        C (P.coeff 4 * r i ^ 2 + P.coeff 3 * r i + P.coeff 2) * X +
        C (P.coeff 4 * r i ^ 3 + P.coeff 3 * r i ^ 2 + P.coeff 2 * r i + P.coeff 1)) *
        Lagrange.nodal s r +
      C (P.eval (r i)) * Lagrange.nodal (s.erase i) r := by
  have heval : P.eval (r i) = P.coeff 4 * r i ^ 4 + P.coeff 3 * r i ^ 3 +
      P.coeff 2 * r i ^ 2 + P.coeff 1 * r i + P.coeff 0 := by
    conv_lhs => rw [expand_degreeLT_five hP]; simp
  conv_lhs => rw [expand_degreeLT_five hP]
  rw [add_mul, add_mul, add_mul, add_mul, mul_assoc (C (P.coeff 4)),
    X_pow_four_mul_nodal_erase hi, mul_assoc (C (P.coeff 3)), X_cube_mul_nodal_erase hi,
    mul_assoc (C (P.coeff 2)), X_sq_mul_nodal_erase hi, mul_assoc (C (P.coeff 1)),
    Lagrange.X_mul_nodal_erase hi, heval]; simp only [map_add, map_mul, map_pow]; ring

private lemma mul_nodal_erase_of_degreeLT_four {R ι : Type*} [CommRing R] [DecidableEq ι]
    {P : R[X]} (hP : P ∈ degreeLT R 4) {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    P * Lagrange.nodal (s.erase i) r =
      (C (P.coeff 3) * X ^ 2 +
        C (P.coeff 3 * r i + P.coeff 2) * X +
        C (P.coeff 3 * r i ^ 2 + P.coeff 2 * r i + P.coeff 1)) *
        Lagrange.nodal s r +
      C (P.eval (r i)) * Lagrange.nodal (s.erase i) r := by
  have hc4 : P.coeff 4 = 0 :=
    ((degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hP)) 4 (by omega)
  simpa [hc4] using mul_nodal_erase_of_degreeLT_five (degreeLT_mono (by omega) hP) hi

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Zhang's (2012) second-order polynomial Bethe ansatz identity for `P₄ ∈ degreeLT K 5`,
`P₃ ∈ degreeLT K 4`, `P₂ ∈ degreeLT K 3`, and `r` injective on `s`. -/
theorem secondOrderBethe_poly_eq {P₄ P₃ P₂ : K[X]}
    (h4 : P₄ ∈ degreeLT K 5) (h3 : P₃ ∈ degreeLT K 4) (h2 : P₂ ∈ degreeLT K 3)
    {s : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) :
    P₄ * derivative^[2] (Lagrange.nodal s r) +
        P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r =
      (∑ i ∈ s, C (secondOrderBetheResidue P₄ P₃ s r i) * Lagrange.nodal (s.erase i) r) +
        secondOrderBethePoly P₄ P₃ P₂ s r * Lagrange.nodal s r := by
  rw [Lagrange.second_derivative_nodal_eq_sum hrs, Lagrange.derivative_nodal, Finset.mul_sum,
    Finset.mul_sum]
  let S := Lagrange.nodalSecondSum s r
  let q4 : ι → K[X] := fun i ↦
    C (P₄.coeff 4 * S i) * X ^ 3 +
      C (P₄.coeff 4 * (r i * S i) + P₄.coeff 3 * S i) * X ^ 2 +
      C (P₄.coeff 4 * (r i ^ 2 * S i) + P₄.coeff 3 * (r i * S i) + P₄.coeff 2 * S i) * X +
      C (P₄.coeff 4 * (r i ^ 3 * S i) + P₄.coeff 3 * (r i ^ 2 * S i) +
        P₄.coeff 2 * (r i * S i) + P₄.coeff 1 * S i)
  let q3 : ι → K[X] := fun i ↦
    C (P₃.coeff 3) * X ^ 2 + C (P₃.coeff 3 * r i + P₃.coeff 2) * X +
      C (P₃.coeff 3 * r i ^ 2 + P₃.coeff 2 * r i + P₃.coeff 1)
  have hterm4 : ∑ i ∈ s, P₄ * (C (S i) * Lagrange.nodal (s.erase i) r) =
      ∑ i ∈ s, (q4 i * Lagrange.nodal s r +
        C (P₄.eval (r i) * S i) * Lagrange.nodal (s.erase i) r) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_left_comm, mul_nodal_erase_of_degreeLT_five h4 hi]
      simp only [q4, map_add, map_mul]; ring
  have hterm3 : ∑ i ∈ s, P₃ * Lagrange.nodal (s.erase i) r =
      ∑ i ∈ s, (q3 i * Lagrange.nodal s r + C (P₃.eval (r i)) * Lagrange.nodal (s.erase i) r) :=
    Finset.sum_congr rfl fun i hi ↦ mul_nodal_erase_of_degreeLT_four h3 hi
  have hrem : (∑ i ∈ s, q4 i) + (∑ i ∈ s, q3 i) + P₂ = secondOrderBethePoly P₄ P₃ P₂ s r := by
    simp only [q4, q3, S, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Lagrange.sum_nodalSecondSum_eq_zero s r,
      Lagrange.sum_mul_nodalSecondSum_eq hrs, Lagrange.sum_sq_mul_nodalSecondSum_eq hrs,
      Lagrange.sum_cube_mul_nodalSecondSum_eq hrs]
    rw [secondOrderBethePoly_def]; dsimp only
    conv_lhs => arg 2; rw [expand_degreeLT_three h2]
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, mul_zero, zero_mul, add_zero,
      zero_add]; ring
  have hres : (∑ i ∈ s, C (P₄.eval (r i) * S i) * Lagrange.nodal (s.erase i) r) +
      ∑ i ∈ s, C (P₃.eval (r i)) * Lagrange.nodal (s.erase i) r =
      ∑ i ∈ s, C (secondOrderBetheResidue P₄ P₃ s r i) * Lagrange.nodal (s.erase i) r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [secondOrderBetheResidue_apply, map_add, add_mul]
  rw [hterm4, hterm3, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← hres, ← hrem]; ring

/-- Pointwise logarithmic form of Zhang's (2012) second-order Bethe ansatz identity away from the
nodes `r i`. -/
theorem eval_secondOrderBethe_div_nodal {P₄ P₃ P₂ : K[X]}
    (h4 : P₄ ∈ degreeLT K 5) (h3 : P₃ ∈ degreeLT K 4) (h2 : P₂ ∈ degreeLT K 3)
    {s : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (P₄ * derivative^[2] (Lagrange.nodal s r) +
        P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r).eval x / (Lagrange.nodal s r).eval x -
      P₂.coeff 0 - ∑ i ∈ s, secondOrderBetheResidue P₄ P₃ s r i / (x - r i) =
      (secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval x := by
  have hsum := Lagrange.eval_sum_C_mul_nodal_erase_div_eval s r
    (secondOrderBetheResidue P₄ P₃ s r) hx
  simp_rw [one_div_mul_eq_div] at hsum
  rw [secondOrderBethe_poly_eq h4 h3 h2 hrs, eval_add, eval_mul, add_div,
    mul_div_cancel_right₀ _ (Lagrange.eval_nodal_not_at_node hx), hsum, eval_sub, eval_C]; ring

/-- Zhang's (2012) second-order Bethe ansatz characterization for simple-root nodal solutions. -/
theorem secondOrderBethe_eq_zero_iff {P₄ P₃ P₂ : K[X]}
    (h4 : P₄ ∈ degreeLT K 5) (h3 : P₃ ∈ degreeLT K 4) (h2 : P₂ ∈ degreeLT K 3)
    {s : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) :
    P₄ * derivative^[2] (Lagrange.nodal s r) +
        P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r = 0 ↔
      (∀ i ∈ s, secondOrderBetheResidue P₄ P₃ s r i = 0) ∧
        secondOrderBethePoly P₄ P₃ P₂ s r = 0 := by
  rw [secondOrderBethe_poly_eq h4 h3 h2 hrs]
  constructor
  · intro heq
    have hres : ∀ i ∈ s, secondOrderBetheResidue P₄ P₃ s r i = 0 := fun i hi ↦ by
      have heval := congr_arg (eval (r i)) heq
      rw [eval_zero, eval_add, eval_mul, Lagrange.eval_nodal_at_node hi, mul_zero, add_zero,
        eval_finsetSum, ← Finset.add_sum_erase _ _ hi, Finset.sum_eq_zero (fun j hj ↦ by
          rw [eval_mul, Lagrange.eval_nodal_erase_of_ne hi (Finset.mem_erase.mp hj).1, mul_zero]),
        add_zero, eval_mul, eval_C, ← Lagrange.eval_nodal_derivative_eval_node_eq hi] at heval
      exact
        (mul_eq_zero.mp heval).resolve_right (PaperLib.Algebra.eval_derivative_nodal_ne_zero hrs hi)
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hres i hi, map_zero, zero_mul]), zero_add,
      mul_eq_zero] at heq
    exact ⟨hres, heq.resolve_right Lagrange.nodal_ne_zero⟩
  · rintro ⟨hres, hpoly⟩
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hres i hi, map_zero, zero_mul]), hpoly, zero_mul,
      add_zero]

/-- Expanded scalar-equations form of `Polynomial.secondOrderBethe_eq_zero_iff`. -/
theorem secondOrderBethe_eq_zero_iff_coeffs {P₄ P₃ P₂ : K[X]}
    (h4 : P₄ ∈ degreeLT K 5) (h3 : P₃ ∈ degreeLT K 4) (h2 : P₂ ∈ degreeLT K 3)
    {s : Finset ι} {r : ι → K} (hrs : Set.InjOn r s) :
    P₄ * derivative^[2] (Lagrange.nodal s r) +
        P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r = 0 ↔
      (∀ i ∈ s, P₄.eval (r i) * Lagrange.nodalSecondSum s r i + P₃.eval (r i) = 0) ∧
        ((s.card : K) * ((s.card : K) - 1) * P₄.coeff 4 +
          (s.card : K) * P₃.coeff 3 + P₂.coeff 2 = 0) ∧
        ((2 * ((s.card : K) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
          (s.card : K) * ((s.card : K) - 1) * P₄.coeff 3 +
          (s.card : K) * P₃.coeff 2 + P₂.coeff 1 = 0) ∧
        ((2 * ((s.card : K) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
          P₄.coeff 4 * ((∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) +
          (2 * ((s.card : K) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
          (s.card : K) * ((s.card : K) - 1) * P₄.coeff 2 +
          (s.card : K) * P₃.coeff 1 + P₂.coeff 0 = 0) := by
  simp only [secondOrderBethe_eq_zero_iff h4 h3 h2 hrs, secondOrderBethePoly_eq_zero_iff,
    secondOrderBetheResidue_apply]

end ZhangSecondOrderTheorem

section ConcreteWitnesses

private lemma injOn_fin2_of_ne {a b : ℚ} (hab : a ≠ b) :
    Set.InjOn ![a, b] (Finset.univ : Finset (Fin 2)) := fun i _ j _ hij ↦ by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hab (by simpa using hij)).elim |
      exact (hab (by simpa using hij.symm)).elim

private lemma X_sq_sub_one_mem_degreeLT_five : (X ^ 2 - 1 : ℚ[X]) ∈ degreeLT ℚ 5 :=
  mem_degreeLT.mpr ((degree_sub_le _ _).trans_lt (max_lt (by norm_num) (by norm_num)))

/-- Concrete exact-solution witness over `ℚ`: `(X ^ 2 - 1) * y'' - 2 * y = 0` for
`y = Lagrange.nodal Finset.univ ![1, -1] = X ^ 2 - 1`. -/
theorem secondOrderBethe_witness_quadratic_nodal :
    let s : Finset (Fin 2) := Finset.univ
    let r : Fin 2 → ℚ := ![1, -1]
    let y : ℚ[X] := Lagrange.nodal s r
    y = X ^ 2 - 1 ∧ Set.InjOn r s ∧
      (∀ i ∈ s, secondOrderBetheResidue (X ^ 2 - 1 : ℚ[X]) 0 s r i = 0) ∧
      secondOrderBethePoly (X ^ 2 - 1 : ℚ[X]) 0 (-C 2) s r = 0 ∧
      (X ^ 2 - 1 : ℚ[X]) * derivative^[2] y + 0 * y.derivative + (-C 2) * y = 0 := by
  intro s r y
  have hy : y = X ^ 2 - 1 := by
    dsimp only [y, s, r]; rw [Lagrange.nodal_eq, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one]; ring
  have hrs := injOn_fin2_of_ne (show (1 : ℚ) ≠ -1 by norm_num)
  have h2 : (-C 2 : ℚ[X]) ∈ degreeLT ℚ 3 :=
    mem_degreeLT.mpr (by rw [← map_neg]; exact degree_C_le.trans_lt (by norm_num))
  have hres : ∀ i ∈ s, secondOrderBetheResidue (X ^ 2 - 1 : ℚ[X]) 0 s r i = 0 := fun i _ ↦ by
    fin_cases i <;> simp [r]
  have hpoly : secondOrderBethePoly (X ^ 2 - 1 : ℚ[X]) 0 (-C 2) s r = 0 := by
    rw [secondOrderBethePoly_eq_zero_iff]
    exact ⟨by simp [s, coeff_X_pow, coeff_one],
      by simp [s, r, coeff_X_pow, coeff_one, Fin.sum_univ_two],
      by simp [s, r, coeff_X_pow, coeff_one, Fin.sum_univ_two]; norm_num⟩
  exact ⟨hy, hrs, hres, hpoly, (secondOrderBethe_eq_zero_iff
    X_sq_sub_one_mem_degreeLT_five (Submodule.zero_mem _) h2 hrs).mpr ⟨hres, hpoly⟩⟩

/-- Non-degenerate exact-solution witness over `ℚ` with nonzero `P₄(r i)` and `P₃`:
`X ^ 2 * y'' + (-5 * X + 6) * y' + 8 * y = 0` for `y = Lagrange.nodal Finset.univ ![1, 3]`. -/
theorem secondOrderBethe_witness_nondegenerate :
    let s : Finset (Fin 2) := Finset.univ
    let r : Fin 2 → ℚ := ![1, 3]
    let P₄ : ℚ[X] := X ^ 2
    let P₃ : ℚ[X] := -C 5 * X + C 6
    let P₂ : ℚ[X] := C 8
    let y : ℚ[X] := Lagrange.nodal s r
    Set.InjOn r s ∧ (∀ i ∈ s, P₄.eval (r i) ≠ 0) ∧
      (∀ i ∈ s, secondOrderBetheResidue P₄ P₃ s r i = 0) ∧
      secondOrderBethePoly P₄ P₃ P₂ s r = 0 ∧
      P₄ * derivative^[2] y + P₃ * y.derivative + P₂ * y = 0 := by
  intro s r P₄ P₃ P₂ y
  have hrs := injOn_fin2_of_ne (show (1 : ℚ) ≠ 3 by norm_num)
  have hp4_ne : ∀ i ∈ s, P₄.eval (r i) ≠ 0 := fun i _ ↦ by fin_cases i <;> norm_num [P₄, r]
  have h4 : P₄ ∈ degreeLT ℚ 5 := mem_degreeLT.mpr (by simp only [P₄, degree_X_pow]; norm_num)
  have h3 : P₃ ∈ degreeLT ℚ 4 := mem_degreeLT.mpr <| (degree_add_le _ _).trans_lt <| max_lt
    ((degree_mul_le _ _).trans_lt <| (add_le_add ((degree_neg _).trans_le degree_C_le)
      degree_X_le).trans_lt (by norm_num)) (degree_C_le.trans_lt (by norm_num))
  have h2 : P₂ ∈ degreeLT ℚ 3 := mem_degreeLT.mpr (degree_C_le.trans_lt (by norm_num))
  have hres : ∀ i ∈ s, secondOrderBetheResidue P₄ P₃ s r i = 0 := fun i _ ↦ by
    fin_cases i
    · simp [P₄, P₃, r, show s.erase 0 = ({1} : Finset (Fin 2)) by decide]; norm_num
    · simp [P₄, P₃, r, show s.erase 1 = ({0} : Finset (Fin 2)) by decide]; norm_num
  have hpoly : secondOrderBethePoly P₄ P₃ P₂ s r = 0 := by
    rw [secondOrderBethePoly_eq_zero_iff]
    exact ⟨by simp [s, P₄, P₃, P₂, coeff_X_pow],
      by simp [s, r, P₄, P₃, P₂, coeff_X_pow, Fin.sum_univ_two],
      by simp [s, r, P₄, P₃, P₂, coeff_X_pow, Fin.sum_univ_two]; norm_num⟩
  exact ⟨hrs, hp4_ne, hres, hpoly, (secondOrderBethe_eq_zero_iff h4 h3 h2 hrs).mpr ⟨hres, hpoly⟩⟩

/-- Sharpness / non-solution witness over `ℚ`: `(X ^ 2 - 1) * y'' ≠ 0` for
`y = Lagrange.nodal Finset.univ ![1, -1]` because
`secondOrderBethePoly (X ^ 2 - 1) 0 0 s r ≠ 0`. -/
theorem secondOrderBethe_sharpness_witness :
    let s : Finset (Fin 2) := Finset.univ
    let r : Fin 2 → ℚ := ![1, -1]
    let y : ℚ[X] := Lagrange.nodal s r
    secondOrderBethePoly (X ^ 2 - 1 : ℚ[X]) 0 0 s r ≠ 0 ∧
      (X ^ 2 - 1 : ℚ[X]) * derivative^[2] y ≠ 0 := by
  intro s r y
  have hrs := injOn_fin2_of_ne (show (1 : ℚ) ≠ -1 by norm_num)
  have hpoly_ne : secondOrderBethePoly (X ^ 2 - 1 : ℚ[X]) 0 0 s r ≠ 0 := fun hzero ↦ by
    have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff 0) hzero
    simp [s, r, coeff_X_pow, coeff_one] at hc; norm_num at hc
  have hode_ne : (X ^ 2 - 1 : ℚ[X]) * derivative^[2] y ≠ 0 := fun heq ↦
    hpoly_ne ((secondOrderBethe_eq_zero_iff X_sq_sub_one_mem_degreeLT_five
      (Submodule.zero_mem _) (Submodule.zero_mem _) hrs).mp
      (by rw [zero_mul, zero_mul, add_zero, add_zero]; exact heq)).2
  exact ⟨hpoly_ne, hode_ne⟩

end ConcreteWitnesses

end Polynomial
