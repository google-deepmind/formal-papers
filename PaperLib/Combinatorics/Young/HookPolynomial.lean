module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Hook Polynomials and Nekrasov–Okounkov Polynomials

This module introduces the inverse-square hook polynomial of a Young diagram and the
Nekrasov–Okounkov polynomial of an integer partition over an arbitrary commutative `ℚ`-algebra `R`:

1. **`YoungDiagram.hookPolynomial`**: for any Young diagram `μ`, defines
   `∏ c ∈ μ.cells, (1 + C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) * X)`
   in `R[X]`. Establishes base-change functoriality (`map_hookPolynomial`), explicit evaluations at
   `z` and `0`, constant and linear coefficients (`coeff_zero_hookPolynomial`,
   `coeff_one_hookPolynomial`), transposition invariance (`hookPolynomial_transpose`), explicit
   product formulas for single-row and single-column diagrams (`hookPolynomial_of_colLen_le_one`,
   `hookPolynomial_of_rowLen_le_one`, `hookPolynomial_ofPartition_indiscrete`,
   `hookPolynomial_ofPartition_ones`), the vanishing characterization at `-1`
   (`eval_neg_one_hookPolynomial_eq_zero_iff`), and the exact leading coefficient and degree
   `μ.card` whenever `Nontrivial R`.
2. **`Nat.Partition.nekrasovOkounkovPoly`**: defines the degree-`n` Nekrasov–Okounkov polynomial
   `∑ p : n.Partition, (YoungDiagram.ofPartition p).hookPolynomial R` in `R[X]`. Establishes base
   change (`map_nekrasovOkounkovPoly`), evaluation at `0` equal to `Fintype.card n.Partition`, the
   linear coefficient formula, vanishing at `-1` for all `n ≥ 1`, explicit evaluations for
   `n = 0, 1, 2`, positivity of the rational leading coefficient and exact degree `n` over any
   nontrivial commutative `ℚ`-algebra, and sharpness witnesses at `n = 0` and for linear versus
   inverse-square hook weights at `n = 2`.

## Main declarations

* `YoungDiagram.hookPolynomial`, `YoungDiagram.map_hookPolynomial`,
  `YoungDiagram.eval_hookPolynomial`, `YoungDiagram.coeff_one_hookPolynomial`,
  `YoungDiagram.hookPolynomial_transpose`, `YoungDiagram.hookPolynomial_of_colLen_le_one`,
  `YoungDiagram.eval_neg_one_hookPolynomial_eq_zero_iff`,
  `YoungDiagram.leadingCoeff_hookPolynomial`, `YoungDiagram.natDegree_hookPolynomial`.
* `Nat.Partition.nekrasovOkounkovPoly`, `Nat.Partition.hookPolynomial_ofPartition_conjugate`,
  `Nat.Partition.map_nekrasovOkounkovPoly`, `Nat.Partition.eval_zero_nekrasovOkounkovPoly`,
  `Nat.Partition.eval_neg_one_nekrasovOkounkovPoly`, `Nat.Partition.nekrasovOkounkovPoly_zero`,
  `Nat.Partition.nekrasovOkounkovPoly_one`, `Nat.Partition.nekrasovOkounkovPoly_two`,
  `Nat.Partition.leadingCoeff_nekrasovOkounkovPoly`, `Nat.Partition.natDegree_nekrasovOkounkovPoly`,
  `Nat.Partition.linearHookSum_two_ne_nekrasovOkounkovPoly_two`.

## References

* Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono, *Dominant Zeros of
  Nekrasov--Okounkov Polynomials*, arXiv:2606.15394 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace YoungDiagram

private lemma hookInvSq_ne_zero (μ : YoungDiagram) (c : ℕ × ℕ) :
    ((μ.hookLength c : ℚ) ^ 2)⁻¹ ≠ 0 := by
  have hpos : (0 : ℚ) < μ.hookLength c := by exact_mod_cast μ.hookLength_pos c
  exact (inv_pos.mpr (sq_pos_of_pos hpos)).ne'

private lemma isUnit_algebraMap_hookInvSq (R : Type*) [CommRing R] [Algebra ℚ R]
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    IsUnit (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) :=
  (Ne.isUnit (hookInvSq_ne_zero μ c)).map (algebraMap ℚ R)

private lemma coeff_zero_prod_one_add_C_mul_X {ι R : Type*} [CommRing R]
    (s : Finset ι) (g : ι → R) :
    (∏ i ∈ s, (1 + Polynomial.C (g i) * Polynomial.X)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero]

private lemma coeff_one_prod_one_add_C_mul_X {ι R : Type*} [CommRing R]
    (s : Finset ι) (g : ι → R) :
    (∏ i ∈ s, (1 + Polynomial.C (g i) * Polynomial.X)).coeff 1 = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero)]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h0 : (∏ i ∈ s, (1 + Polynomial.C (g i) * Polynomial.X)).coeff 0 = 1 :=
        coeff_zero_prod_one_add_C_mul_X s g
      rw [add_mul, one_mul, Polynomial.coeff_add, ih, mul_assoc,
        mul_comm Polynomial.X _, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
        h0, mul_one, add_comm]

/-! ### Hook polynomials of Young diagrams -/

/-- The **hook polynomial** of a Young diagram `μ` over a commutative `ℚ`-algebra `R`:
`∏ c ∈ μ.cells, (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) * X)`. -/
noncomputable def hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R]
    (μ : YoungDiagram) : R[X] :=
  ∏ c ∈ μ.cells,
    (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) * Polynomial.X)

/-- Definitional formula for `YoungDiagram.hookPolynomial`. -/
theorem hookPolynomial_def (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    μ.hookPolynomial R =
      ∏ c ∈ μ.cells,
        (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) * Polynomial.X) := by
  rfl

@[simp, grind =]
theorem hookPolynomial_bot (R : Type*) [CommRing R] [Algebra ℚ R] :
    (⊥ : YoungDiagram).hookPolynomial R = 1 := by
  rw [hookPolynomial_def, cells_bot, Finset.prod_empty]

/-- Base change of `YoungDiagram.hookPolynomial` along any ring homomorphism of commutative
`ℚ`-algebras. -/
@[simp, grind =]
theorem map_hookPolynomial {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (μ : YoungDiagram) :
    (μ.hookPolynomial R).map φ = μ.hookPolynomial S := by
  rw [hookPolynomial_def, hookPolynomial_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, RingHom.map_rat_algebraMap]

/-- Evaluation of `μ.hookPolynomial R` at any scalar `z : R`. -/
theorem eval_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R]
    (μ : YoungDiagram) (z : R) :
    (μ.hookPolynomial R).eval z =
      ∏ c ∈ μ.cells, (1 + algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹) * z) := by
  rw [hookPolynomial_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

@[simp, grind =]
theorem eval_zero_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    (μ.hookPolynomial R).eval 0 = 1 := by
  rw [eval_hookPolynomial]
  simp only [mul_zero, add_zero, Finset.prod_const_one]

@[simp, grind =]
theorem coeff_zero_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    (μ.hookPolynomial R).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_hookPolynomial]

/-- The linear coefficient of `μ.hookPolynomial R` is the sum of `h_μ(c)⁻²` over `c ∈ μ`. -/
theorem coeff_one_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    (μ.hookPolynomial R).coeff 1 =
      algebraMap ℚ R (∑ c ∈ μ.cells, ((μ.hookLength c : ℚ) ^ 2)⁻¹) := by
  rw [hookPolynomial_def, coeff_one_prod_one_add_C_mul_X, map_sum]

@[simp, grind =]
theorem hookPolynomial_transpose (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    μ.transpose.hookPolynomial R = μ.hookPolynomial R := by
  rw [hookPolynomial_def, hookPolynomial_def]
  refine Finset.prod_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · intro c
    simp only [mem_cells, mem_transpose, Equiv.prodComm_apply]
  · intro c _
    rw [Equiv.prodComm_apply, hookLength_transpose]

/-- Explicit product formula for `μ.hookPolynomial R` when `μ` has at most one row. -/
theorem hookPolynomial_of_colLen_le_one (R : Type*) [CommRing R] [Algebra ℚ R]
    {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.hookPolynomial R =
      ∏ k ∈ Finset.Icc 1 μ.card,
        (1 + Polynomial.C (algebraMap ℚ R (((k : ℚ) ^ 2)⁻¹)) * Polynomial.X) := by
  set m := μ.rowLen 0 with hm
  have hcard : μ.card = m := card_eq_rowLen_of_colLen_le_one h
  rw [hookPolynomial_def, cells_eq_of_colLen_le_one h, Finset.prod_product,
    Finset.prod_singleton, ← hm, hcard]
  have hcongr :
      (∏ j ∈ Finset.range m,
        (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength (0, j) : ℚ) ^ 2)⁻¹)) * Polynomial.X)) =
      ∏ j ∈ Finset.range m,
        (1 + Polynomial.C (algebraMap ℚ R ((((m - j : ℕ) : ℚ) ^ 2)⁻¹)) * Polynomial.X) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [hookLength_eq_rowLen_sub_of_colLen_le_one h (Finset.mem_range.mp hj), ← hm]
  rw [hcongr, ← Finset.prod_range_reflect
    (fun j ↦ 1 + Polynomial.C (algebraMap ℚ R ((((m - j : ℕ) : ℚ) ^ 2)⁻¹)) * Polynomial.X) m]
  refine Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ hEq ↦ Nat.succ.inj hEq)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [show m - (m - 1 - j) = j + 1 by omega])

/-- Explicit product formula for `μ.hookPolynomial R` when `μ` has at most one column. -/
theorem hookPolynomial_of_rowLen_le_one (R : Type*) [CommRing R] [Algebra ℚ R]
    {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.hookPolynomial R =
      ∏ k ∈ Finset.Icc 1 μ.card,
        (1 + Polynomial.C (algebraMap ℚ R (((k : ℚ) ^ 2)⁻¹)) * Polynomial.X) := by
  rw [← hookPolynomial_transpose, hookPolynomial_of_colLen_le_one R (by simpa using h),
    card_transpose]

/-- Explicit product formula for the hook polynomial of the indiscrete partition `(n)`. -/
theorem hookPolynomial_ofPartition_indiscrete (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (ofPartition (Nat.Partition.indiscrete n)).hookPolynomial R =
      ∏ k ∈ Finset.Icc 1 n,
        (1 + Polynomial.C (algebraMap ℚ R (((k : ℚ) ^ 2)⁻¹)) * Polynomial.X) := by
  rw [hookPolynomial_of_colLen_le_one R (colLen_ofPartition_indiscrete_le_one n), card_ofPartition]

/-- Explicit product formula for the hook polynomial of the all-ones partition `(1^n)`. -/
theorem hookPolynomial_ofPartition_ones (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).hookPolynomial R =
      ∏ k ∈ Finset.Icc 1 n,
        (1 + Polynomial.C (algebraMap ℚ R (((k : ℚ) ^ 2)⁻¹)) * Polynomial.X) := by
  rw [hookPolynomial_of_rowLen_le_one R (rowLen_ofPartition_ones_le_one n 0), card_ofPartition]

private lemma card_pos_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) : 0 < μ.card := by
  rw [YoungDiagram.card, Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
  intro hempty
  apply hμ
  ext c
  rw [hempty, cells_bot]

/-- Every non-empty Young diagram has `-1` as a root of its hook polynomial, since it admits a
corner cell of hook length `1`. -/
theorem eval_neg_one_hookPolynomial_eq_zero_of_ne_bot (R : Type*) [CommRing R] [Algebra ℚ R]
    {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    (μ.hookPolynomial R).eval (-1) = 0 := by
  obtain ⟨c, hc⟩ := exists_isCorner (card_pos_of_ne_bot hμ)
  obtain ⟨hmem, hhook⟩ := isCorner_iff_hookLength_eq_one.mp hc
  rw [eval_hookPolynomial]
  refine Finset.prod_eq_zero ((mem_cells c).mpr hmem) ?_
  rw [hhook]
  simp only [Nat.cast_one, one_pow, inv_one, map_one, mul_neg, mul_one, add_neg_cancel]

/-- On the empty diagram over a nontrivial ring, evaluating the hook polynomial at `-1` yields
`1 ≠ 0`. -/
theorem eval_neg_one_hookPolynomial_bot_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    [Nontrivial R] :
    ((⊥ : YoungDiagram).hookPolynomial R).eval (-1) ≠ 0 := by
  rw [hookPolynomial_bot, Polynomial.eval_one]
  exact one_ne_zero

/-- Over a nontrivial commutative `ℚ`-algebra, `-1` is a root of `μ.hookPolynomial R` if and only
if `μ ≠ ⊥`. -/
theorem eval_neg_one_hookPolynomial_eq_zero_iff (R : Type*) [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (μ : YoungDiagram) :
    (μ.hookPolynomial R).eval (-1) = 0 ↔ μ ≠ ⊥ := by
  refine ⟨?_, eval_neg_one_hookPolynomial_eq_zero_of_ne_bot R⟩
  intro hev hbot
  subst hbot
  exact eval_neg_one_hookPolynomial_bot_ne_zero R hev

private lemma factor_natDegree (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) * Polynomial.X).natDegree =
      1 := by
  have hne : algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹) ≠ 0 :=
    (isUnit_algebraMap_hookInvSq R μ c).ne_zero
  rw [Polynomial.natDegree_one_add, Polynomial.natDegree_C_mul_X _ hne]

private lemma factor_leadingCoeff (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) *
        Polynomial.X).leadingCoeff =
      algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹) := by
  rw [Polynomial.leadingCoeff, factor_natDegree, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero), zero_add,
    Polynomial.coeff_C_mul_X]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma prod_factor_leadingCoeff_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    (∏ c ∈ μ.cells,
      (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) *
        Polynomial.X).leadingCoeff) ≠ 0 := by
  have hunit :
      IsUnit (∏ c ∈ μ.cells,
        (1 + Polynomial.C (algebraMap ℚ R (((μ.hookLength c : ℚ) ^ 2)⁻¹)) *
          Polynomial.X).leadingCoeff) := by
    refine Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun c _ ↦ ?_
    rw [factor_leadingCoeff]
    exact isUnit_algebraMap_hookInvSq R μ c
  exact hunit.ne_zero

/-- Leading coefficient of `μ.hookPolynomial R` over any nontrivial commutative `ℚ`-algebra. -/
theorem leadingCoeff_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    (μ.hookPolynomial R).leadingCoeff =
      algebraMap ℚ R (∏ c ∈ μ.cells, ((μ.hookLength c : ℚ) ^ 2)⁻¹) := by
  rw [hookPolynomial_def,
    Polynomial.leadingCoeff_prod' μ.cells _ (prod_factor_leadingCoeff_ne_zero R μ), map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  exact factor_leadingCoeff R μ c

/-- The leading coefficient of `μ.hookPolynomial R` is nonzero whenever `Nontrivial R`. -/
theorem leadingCoeff_hookPolynomial_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    (μ.hookPolynomial R).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_hookPolynomial]
  have hprod : ∏ c ∈ μ.cells, ((μ.hookLength c : ℚ) ^ 2)⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ hookInvSq_ne_zero μ c
  exact ((Ne.isUnit hprod).map (algebraMap ℚ R)).ne_zero

@[simp, grind =]
theorem natDegree_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    (μ.hookPolynomial R).natDegree = μ.card := by
  rw [hookPolynomial_def,
    Polynomial.natDegree_prod' μ.cells _ (prod_factor_leadingCoeff_ne_zero R μ),
    Finset.sum_congr rfl fun c _ ↦ factor_natDegree R μ c, Finset.sum_const, smul_eq_mul,
    mul_one]

theorem hookPolynomial_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    μ.hookPolynomial R ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 0) h0
  rw [coeff_zero_hookPolynomial, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

@[simp, grind =]
theorem degree_hookPolynomial (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (μ : YoungDiagram) :
    (μ.hookPolynomial R).degree = μ.card := by
  rw [Polynomial.degree_eq_natDegree (hookPolynomial_ne_zero R μ), natDegree_hookPolynomial]

end YoungDiagram

/-! ### Nekrasov–Okounkov polynomials of integer partitions -/

namespace Nat.Partition

private lemma eq_two_cases (p : Nat.Partition 2) :
    p = Nat.Partition.indiscrete 2 ∨ p = TauCeti.Nat.Partition.ones 2 := by
  have hzero : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.sum = 0 → s = 0 := fun s hp hs ↦
    Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have hpos := hp x hx
      have hle := Multiset.le_sum_of_mem hx
      omega
  by_cases h2 : 2 ∈ p.parts
  · left
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
    rw [Multiset.sum_cons, p.parts_sum] at hs
    have h0 := hzero _ (fun x hx ↦ p.parts_pos (Multiset.erase_subset 2 _ hx)) (by omega)
    simpa [h0] using (Multiset.cons_erase h2).symm
  · right
    apply Nat.Partition.ext
    rw [TauCeti.Nat.Partition.ones_parts]
    have hall : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
      have hpos := p.parts_pos hx
      have hle := p.le_of_mem_parts hx
      have hne : x ≠ 2 := fun hEq ↦ h2 (hEq ▸ hx)
      omega
    have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hsum := congrArg Multiset.sum hrep
    rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact hrep.trans (congrArg (fun k ↦ Multiset.replicate k 1) hsum.symm)

private lemma indiscrete_two_ne_ones_two :
    Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
  intro h
  have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
  rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
  simp at hc

private lemma sum_natDegree_and_leadingCoeff_of_const_natDegree {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[X]) (n : ℕ) (hdeg : ∀ i ∈ s, (f i).natDegree = n)
    (hlc : ∑ i ∈ s, (f i).leadingCoeff ≠ 0) :
    (∑ i ∈ s, f i).natDegree = n ∧
      (∑ i ∈ s, f i).leadingCoeff = ∑ i ∈ s, (f i).leadingCoeff := by
  have hle : (∑ i ∈ s, f i).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le s f fun i hi ↦ (hdeg i hi).le
  have hcoeff : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).leadingCoeff := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.leadingCoeff, hdeg i hi]
  have hnat : (∑ i ∈ s, f i).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ hlc)
  refine ⟨hnat, ?_⟩
  rw [Polynomial.leadingCoeff, hnat, hcoeff]

/-- The **Nekrasov–Okounkov polynomial** of degree `n` over a commutative `ℚ`-algebra `R`:
`∑ p : n.Partition, (YoungDiagram.ofPartition p).hookPolynomial R`. -/
noncomputable def nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R[X] :=
  ∑ p : n.Partition, (YoungDiagram.ofPartition p).hookPolynomial R

/-- Definitional formula for `Nat.Partition.nekrasovOkounkovPoly`. -/
theorem nekrasovOkounkovPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    nekrasovOkounkovPoly R n =
      ∑ p : n.Partition, (YoungDiagram.ofPartition p).hookPolynomial R := by
  rfl

/-- Conjugation preserves the hook polynomial of a partition's Young diagram. -/
@[grind =]
theorem hookPolynomial_ofPartition_conjugate {n : ℕ} (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : n.Partition) :
    (YoungDiagram.ofPartition p.conjugate).hookPolynomial R =
      (YoungDiagram.ofPartition p).hookPolynomial R := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.hookPolynomial_transpose]

/-- Base change of `Nat.Partition.nekrasovOkounkovPoly` along any ring homomorphism of commutative
`ℚ`-algebras. -/
@[simp, grind =]
theorem map_nekrasovOkounkovPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R]
    [Algebra ℚ S] (φ : R →+* S) (n : ℕ) :
    (nekrasovOkounkovPoly R n).map φ = nekrasovOkounkovPoly S n := by
  rw [nekrasovOkounkovPoly_def, nekrasovOkounkovPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (YoungDiagram.ofPartition p).map_hookPolynomial φ

/-- Evaluation of `nekrasovOkounkovPoly R n` at any scalar `z : R`. -/
theorem eval_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (z : R) :
    (nekrasovOkounkovPoly R n).eval z =
      ∑ p : n.Partition,
        ∏ c ∈ (YoungDiagram.ofPartition p).cells,
          (1 + algebraMap ℚ R ((((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹) * z) := by
  rw [nekrasovOkounkovPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact (YoungDiagram.ofPartition p).eval_hookPolynomial R z

@[simp, grind =]
theorem eval_zero_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).eval 0 = (Fintype.card n.Partition : R) := by
  rw [eval_nekrasovOkounkovPoly]
  simp only [mul_zero, add_zero, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

@[simp, grind =]
theorem coeff_zero_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).coeff 0 = (Fintype.card n.Partition : R) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_nekrasovOkounkovPoly]

/-- The linear coefficient of `nekrasovOkounkovPoly R n` is the partition sum of the inverse
squared hook-length sums. -/
theorem coeff_one_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).coeff 1 =
      algebraMap ℚ R
        (∑ p : n.Partition,
          ∑ c ∈ (YoungDiagram.ofPartition p).cells,
            (((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹) := by
  rw [nekrasovOkounkovPoly_def, Polynomial.finsetSum_coeff, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (YoungDiagram.ofPartition p).coeff_one_hookPolynomial R

/-- For every `n ≥ 1`, `-1` is a root of `nekrasovOkounkovPoly R n`. -/
theorem eval_neg_one_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : 1 ≤ n) :
    (nekrasovOkounkovPoly R n).eval (-1) = 0 := by
  rw [nekrasovOkounkovPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  refine YoungDiagram.eval_neg_one_hookPolynomial_eq_zero_of_ne_bot R fun hbot ↦ ?_
  have hcard := congrArg YoungDiagram.card hbot
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card, YoungDiagram.cells_bot,
    Finset.card_empty] at hcard
  omega

@[simp, grind =]
theorem nekrasovOkounkovPoly_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    nekrasovOkounkovPoly R 0 = 1 := by
  rw [nekrasovOkounkovPoly_def, Fintype.sum_unique, Subsingleton.elim default (indiscrete 0),
    YoungDiagram.hookPolynomial_ofPartition_indiscrete, Finset.Icc_eq_empty (by decide),
    Finset.prod_empty]

@[simp, grind =]
theorem nekrasovOkounkovPoly_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    nekrasovOkounkovPoly R 1 = 1 + Polynomial.X := by
  rw [nekrasovOkounkovPoly_def, Fintype.sum_unique, Subsingleton.elim default (indiscrete 1),
    YoungDiagram.hookPolynomial_ofPartition_indiscrete, Finset.Icc_self, Finset.prod_singleton]
  simp only [Nat.cast_one, one_pow, inv_one, map_one, one_mul]

private lemma univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} :=
  (Finset.eq_univ_iff_forall.mpr fun p ↦ by
    rcases eq_two_cases p with rfl | rfl <;> simp).symm

/-- Closed factored form of the Nekrasov–Okounkov polynomial at `n = 2`. -/
theorem nekrasovOkounkovPoly_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    nekrasovOkounkovPoly R 2 =
      2 * (1 + Polynomial.X) *
        (1 + Polynomial.C (algebraMap ℚ R (1 / 4 : ℚ)) * Polynomial.X) := by
  rw [nekrasovOkounkovPoly_def, univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two,
    YoungDiagram.hookPolynomial_ofPartition_indiscrete,
    YoungDiagram.hookPolynomial_ofPartition_ones]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h1 : (((1 : ℕ) : ℚ) ^ 2)⁻¹ = 1 := by norm_num
  have h2 : (((2 : ℕ) : ℚ) ^ 2)⁻¹ = (1 / 4 : ℚ) := by norm_num
  rw [hIcc, Finset.prod_pair (by decide), h1, h2, map_one, map_one, one_mul]
  ring

private lemma sum_rat_hookInvSqProd_pos (n : ℕ) :
    0 <
      ∑ p : n.Partition,
        ∏ c ∈ (YoungDiagram.ofPartition p).cells,
          (((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹ := by
  refine Finset.sum_pos (fun p _ ↦ Finset.prod_pos fun c _ ↦ ?_)
    ⟨Nat.Partition.indiscrete n, Finset.mem_univ _⟩
  have hpos : (0 : ℚ) < (YoungDiagram.ofPartition p).hookLength c := by
    exact_mod_cast (YoungDiagram.ofPartition p).hookLength_pos c
  exact inv_pos.mpr (sq_pos_of_pos hpos)

private lemma nekrasovOkounkovPoly_natDegree_and_leadingCoeff (R : Type*) [CommRing R]
    [Algebra ℚ R] [Nontrivial R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).natDegree = n ∧
      (nekrasovOkounkovPoly R n).leadingCoeff =
        algebraMap ℚ R
          (∑ p : n.Partition,
            ∏ c ∈ (YoungDiagram.ofPartition p).cells,
              (((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹) := by
  have hsum :
      (∑ p : n.Partition, ((YoungDiagram.ofPartition p).hookPolynomial R).leadingCoeff) =
        algebraMap ℚ R
          (∑ p : n.Partition,
            ∏ c ∈ (YoungDiagram.ofPartition p).cells,
              (((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      (YoungDiagram.ofPartition p).leadingCoeff_hookPolynomial R
  have hne :
      (∑ p : n.Partition, ((YoungDiagram.ofPartition p).hookPolynomial R).leadingCoeff) ≠ 0 := by
    rw [hsum]
    exact ((Ne.isUnit (sum_rat_hookInvSqProd_pos n).ne').map (algebraMap ℚ R)).ne_zero
  have hdeg : ∀ p ∈ (Finset.univ : Finset n.Partition),
      ((YoungDiagram.ofPartition p).hookPolynomial R).natDegree = n := fun p _ ↦ by
    rw [YoungDiagram.natDegree_hookPolynomial, YoungDiagram.card_ofPartition]
  have ⟨hnat, hlc⟩ := sum_natDegree_and_leadingCoeff_of_const_natDegree _ _ n hdeg hne
  rw [nekrasovOkounkovPoly_def]
  exact ⟨hnat, hlc.trans hsum⟩

/-- Leading coefficient of `nekrasovOkounkovPoly R n` over any nontrivial commutative
`ℚ`-algebra. -/
theorem leadingCoeff_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) :
    (nekrasovOkounkovPoly R n).leadingCoeff =
      algebraMap ℚ R
        (∑ p : n.Partition,
          ∏ c ∈ (YoungDiagram.ofPartition p).cells,
            (((YoungDiagram.ofPartition p).hookLength c : ℚ) ^ 2)⁻¹) :=
  (nekrasovOkounkovPoly_natDegree_and_leadingCoeff R n).2

/-- Over `ℚ`, the leading coefficient of `nekrasovOkounkovPoly ℚ n` is strictly positive. -/
theorem leadingCoeff_nekrasovOkounkovPoly_rat_pos (n : ℕ) :
    0 < (nekrasovOkounkovPoly ℚ n).leadingCoeff := by
  rw [leadingCoeff_nekrasovOkounkovPoly]
  simpa using sum_rat_hookInvSqProd_pos n

/-- The leading coefficient of `nekrasovOkounkovPoly R n` is nonzero whenever `Nontrivial R`. -/
theorem leadingCoeff_nekrasovOkounkovPoly_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_nekrasovOkounkovPoly]
  exact ((Ne.isUnit (sum_rat_hookInvSqProd_pos n).ne').map (algebraMap ℚ R)).ne_zero

@[simp, grind =]
theorem natDegree_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) :
    (nekrasovOkounkovPoly R n).natDegree = n :=
  (nekrasovOkounkovPoly_natDegree_and_leadingCoeff R n).1

theorem nekrasovOkounkovPoly_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) :
    nekrasovOkounkovPoly R n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (leadingCoeff_nekrasovOkounkovPoly_ne_zero R n)

@[simp, grind =]
theorem degree_nekrasovOkounkovPoly (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (nekrasovOkounkovPoly_ne_zero R n),
    natDegree_nekrasovOkounkovPoly]

/-! ### Boundary and exponent sharpness -/

/-- Boundary sharpness at `n = 0`: `nekrasovOkounkovPoly R 0` does not vanish at `-1` over any
nontrivial commutative `ℚ`-algebra. -/
theorem eval_neg_one_nekrasovOkounkovPoly_zero_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    [Nontrivial R] :
    (nekrasovOkounkovPoly R 0).eval (-1) ≠ 0 := by
  rw [nekrasovOkounkovPoly_zero, Polynomial.eval_one]
  exact one_ne_zero

private lemma linearHookProd_two_of_colLen_le_one {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ 1)
    (hcard : μ.card = 2) :
    (∏ c ∈ μ.cells, (1 + Polynomial.C ((μ.hookLength c : ℚ)⁻¹) * Polynomial.X)) =
      (1 + Polynomial.X) * (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
  have hrow0 : μ.rowLen 0 = 2 := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, hcard]
  rw [YoungDiagram.cells_eq_of_colLen_le_one hcol, Finset.prod_product, Finset.prod_singleton,
    hrow0, show Finset.range 2 = {0, 1} by decide, Finset.prod_pair (by decide),
    YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol (by omega),
    YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol (by omega), hrow0]
  norm_num
  ring

/-- Exponent sharpness at `n = 2`: replacing the squared hook lengths `h(c)^2` by linear hook
lengths `h(c)` yields `2 * (1 + X) * (1 + (1 / 2) * X)` with linear coefficient `3 ≠ 5 / 2`,
strictly distinct from `nekrasovOkounkovPoly ℚ 2`. -/
theorem linearHookSum_two_ne_nekrasovOkounkovPoly_two :
    (∑ p : (2 : ℕ).Partition,
      ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 + Polynomial.C (((YoungDiagram.ofPartition p).hookLength c : ℚ)⁻¹) * Polynomial.X)) =
      2 * (1 + Polynomial.X) * (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X) ∧
    (∑ p : (2 : ℕ).Partition,
      ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 + Polynomial.C (((YoungDiagram.ofPartition p).hookLength c : ℚ)⁻¹) *
          Polynomial.X)).coeff 1 = 3 ∧
    (nekrasovOkounkovPoly ℚ 2).coeff 1 = 5 / 2 ∧
    (∑ p : (2 : ℕ).Partition,
      ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 + Polynomial.C (((YoungDiagram.ofPartition p).hookLength c : ℚ)⁻¹) * Polynomial.X)) ≠
      nekrasovOkounkovPoly ℚ 2 := by
  have hind := linearHookProd_two_of_colLen_le_one
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2) (YoungDiagram.card_ofPartition _)
  have hones :
      (∏ c ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).cells,
        (1 + Polynomial.C (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).hookLength
          c : ℚ)⁻¹) * Polynomial.X)) =
        (1 + Polynomial.X) * (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
    have hswap :
        (∏ c ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).cells,
          (1 + Polynomial.C (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).hookLength
            c : ℚ)⁻¹) * Polynomial.X)) =
        ∏ c ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).transpose.cells,
          (1 + Polynomial.C (((YoungDiagram.ofPartition
            (TauCeti.Nat.Partition.ones 2)).transpose.hookLength c : ℚ)⁻¹) * Polynomial.X) :=
      Finset.prod_equiv (Equiv.prodComm ℕ ℕ)
        (fun c ↦ by simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          Equiv.prodComm_apply, Prod.swap_swap])
        (fun c _ ↦ by simp only [Equiv.prodComm_apply, YoungDiagram.hookLength_transpose,
          Prod.swap_swap])
    rw [hswap]
    exact linearHookProd_two_of_colLen_le_one
      (by simpa using YoungDiagram.rowLen_ofPartition_ones_le_one 2 0)
      (by rw [YoungDiagram.card_transpose, YoungDiagram.card_ofPartition])
  have hsum :
      (∑ p : (2 : ℕ).Partition,
        ∏ c ∈ (YoungDiagram.ofPartition p).cells,
          (1 + Polynomial.C (((YoungDiagram.ofPartition p).hookLength c : ℚ)⁻¹) * Polynomial.X)) =
        2 * (1 + Polynomial.X) * (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
    rw [univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two, hind, hones]
    ring
  have hc_lin :
      (2 * (1 + Polynomial.X) * (1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).coeff 1 = 3 := by
    norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
      Finset.Nat.antidiagonal_succ]
  have hc_no : (nekrasovOkounkovPoly ℚ 2).coeff 1 = 5 / 2 := by
    rw [nekrasovOkounkovPoly_two]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_one,
      Finset.Nat.antidiagonal_succ]
  refine ⟨hsum, by rw [hsum, hc_lin], hc_no, fun hEq ↦ ?_⟩
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hEq
  rw [hsum, hc_lin, hc_no] at hcoeff
  norm_num at hcoeff

end Nat.Partition
