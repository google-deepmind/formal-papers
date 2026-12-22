module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Tactic.LinearCombination

/-!
# Euler–Muir Continuants, Transfer Matrices, and Galois Reversal

This module develops the ring-theoretic and matrix-analytic theory of Euler continuants,
`2 × 2` transfer matrices, and Galois's reversal formulas for finite and generalized continued
fractions:

1. **Euler continuants and simple transfer matrices over semirings**: the multilinear continuant
   `GenContFract.continuant` (`K(l)`), the elementary step matrix `GenContFract.simpStepMatrix`
   (`S(b) = [[b, 1], [1, 0]]`), and the ordered transfer matrix product
   `GenContFract.continuantMatrix` (`M(l)`). We establish concatenation multiplicativity, exact
   identification of all four matrix entries in terms of `continuant`, Muir's splitting identity
   and right-end recurrence, functoriality along semiring homomorphisms, the all-ones Fibonacci
   specialization `K(1, …, 1) = F_{n+1}`, and strict monotonicity and Fibonacci lower bounds over
   strictly ordered semirings.
2. **Euler reversal symmetry, Cassini determinant law, and adjacent coprimality**: over commutative
   semirings, transposition gives `M(l)ᵀ = M(l.reverse)` and `K(l.reverse) = K(l)` (contrasted with
   an explicit counterexample on `Matrix (Fin 2) (Fin 2) ℤ` where reversal fails without
   commutativity); over commutative rings, `det M(l) = (-1) ^ l.length` yields the Euler–Cassini
   identity `K(a :: l ++ [z]) * K(l) - K(a :: l) * K(l ++ [z]) = (-1) ^ l.length` and universal
   Bézout coprimality `IsCoprime (K(a :: l)) (K(l))` and `IsCoprime (K(l ++ [a])) (K(l))`.
3. **Generalized continued-fraction transfer matrices and Galois's 1828 reversal theorem**: over
   division rings, `GenContFract.stepMatrix`, `GenContFract.contMatrix`, and
   `GenContFract.ofSimpList` connect `GenContFract` continuants to `continuantMatrix`; over fields,
   we derive the determinant formula `det (g.contMatrix n) = -∏ i ∈ range n, -aᵢ`, exact numerator
   and denominator evaluations `A_m([h; l]) = K(h :: l)` and `B_m([h; l]) = K(l)` (with prefix
   specializations at `m ≤ l.length`), and both dual forms of Galois's reversal theorem expressing
   `B_m(g) / B_{m+1}(g)` and `A_{m+1}(g) / A_m(g)` as terminal convergents of reversed simple
   continued fractions.

## Main declarations

- `GenContFract.continuant`, `GenContFract.simpStepMatrix`, `GenContFract.continuantMatrix`:
  Euler continuant polynomial, `2 × 2` simple step matrix, and ordered transfer matrix product over
  any `Semiring`.
- `GenContFract.continuantMatrix_append`, `GenContFract.continuantMatrix_zero_zero`,
  `GenContFract.continuantMatrix_one_zero`, `GenContFract.continuantMatrix_zero_one`,
  `GenContFract.continuantMatrix_one_one`, `GenContFract.continuant_append_singleton_cons`,
  `GenContFract.continuant_concat_two`: concatenation multiplicativity, exact matrix-entry
  identifications, Muir's splitting identity, and right-end recurrence.
- `GenContFract.map_continuant`, `GenContFract.continuant_replicate_one`,
  `GenContFract.fib_succ_le_continuant`, `GenContFract.one_le_continuant`,
  `GenContFract.continuant_pos`, `GenContFract.continuant_lt_cons`: semiring-homomorphism
  compatibility, Fibonacci specialization, and ordered growth bounds.
- `GenContFract.transpose_simpStepMatrix`, `GenContFract.transpose_continuantMatrix`,
  `GenContFract.continuant_reverse`, `GenContFract.det_simpStepMatrix`,
  `GenContFract.det_continuantMatrix`, `GenContFract.continuant_mul_sub_mul`,
  `GenContFract.isCoprime_continuant_cons`, `GenContFract.isCoprime_continuant_concat`:
  transposition reversal symmetry, determinant formula, Euler–Cassini identity, and adjacent
  coprimality.
- `GenContFract.stepMatrix`, `GenContFract.contMatrix`, `GenContFract.ofSimpList`,
  `GenContFract.contMatrix_succ`, `GenContFract.det_contMatrix`,
  `GenContFract.contMatrix_ofSimpList_length`, `GenContFract.nums_ofSimpList_length`,
  `GenContFract.dens_ofSimpList_length`: generalized transfer matrices and finite simple continued
  fractions.
- `GenContFract.nums_ofSimpList_zero_reverse`, `GenContFract.dens_ofSimpList_zero_reverse`,
  `GenContFract.convs_ofSimpList_zero_reverse`, `GenContFract.nums_ofSimpList_head_reverse`,
  `GenContFract.dens_ofSimpList_head_reverse`, `GenContFract.convs_ofSimpList_head_reverse`:
  Galois's reversal theorem for consecutive denominator and numerator ratios.
- `GenContFract.exists_continuant_reverse_ne_matrix`,
  `GenContFract.galois_reversal_rat_witness`, `GenContFract.euler_cassini_int_witness`:
  domain-authentic witnesses on `Matrix (Fin 2) (Fin 2) ℤ`, `ℚ`, and `ℤ`.

## References

* Gerardo González Robert, *A Complex Borel-Bernstein Theorem*, arXiv:2104.05129 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace GenContFract

/-! ### Euler Continuants and Simple Step Matrices over Semirings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The **Euler continuant** `K(l)` of a finite list `l` in a semiring `R`, defined recursively by
`K([]) = 1`, `K([b]) = b`, and `K(a :: b :: rest) = a * K(b :: rest) + K(rest)`. -/
def continuant : List R → R
  | [] => 1
  | [b] => b
  | a :: b :: rest => a * continuant (b :: rest) + continuant rest

/-- Recursive defining equation for `GenContFract.continuant`. -/
theorem continuant_def (l : List R) :
    continuant l =
      match l with
      | [] => 1
      | [b] => b
      | a :: b :: rest => a * continuant (b :: rest) + continuant rest := by
  cases l with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tl => rfl

/-- The Euler continuant of the empty list is `1`. -/
@[simp, grind =]
theorem continuant_nil : continuant ([] : List R) = 1 := by rfl

/-- The Euler continuant of a singleton list `[b]` is `b`. -/
@[simp, grind =]
theorem continuant_singleton (b : R) : continuant [b] = b := by rfl

/-- Two-step left recurrence `K(a :: b :: rest) = a * K(b :: rest) + K(rest)` for `continuant`. -/
@[simp, grind =]
theorem continuant_cons_cons (a b : R) (rest : List R) :
    continuant (a :: b :: rest) = a * continuant (b :: rest) + continuant rest := by rfl

/-- Continuant of a two-element list `[a, b]` (simplified automatically via `continuant_cons_cons`,
`continuant_singleton`, and `continuant_nil`). -/
@[grind =]
theorem continuant_pair (a b : R) : continuant [a, b] = a * b + 1 := by simp

/-- The `2 × 2` **simple continued-fraction step matrix** `S(b) = [[b, 1], [1, 0]]` over a
semiring `R`. -/
def simpStepMatrix (b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Defining formula for `GenContFract.simpStepMatrix`. -/
theorem simpStepMatrix_def (b : R) :
    simpStepMatrix b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => b
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- The `(0, 0)` entry of `simpStepMatrix b` is `b`. -/
@[simp, grind =] theorem simpStepMatrix_zero_zero (b : R) : simpStepMatrix b 0 0 = b := by rfl

/-- The `(0, 1)` entry of `simpStepMatrix b` is `1`. -/
@[simp, grind =] theorem simpStepMatrix_zero_one (b : R) : simpStepMatrix b 0 1 = 1 := by rfl

/-- The `(1, 0)` entry of `simpStepMatrix b` is `1`. -/
@[simp, grind =] theorem simpStepMatrix_one_zero (b : R) : simpStepMatrix b 1 0 = 1 := by rfl

/-- The `(1, 1)` entry of `simpStepMatrix b` is `0`. -/
@[simp, grind =] theorem simpStepMatrix_one_one (b : R) : simpStepMatrix b 1 1 = 0 := by rfl

/-- The `2 × 2` **continuant transfer matrix** `M(l) = S(b₀) ⋯ S(b_{m-1})` of a finite list `l`
in a semiring `R`, with `M([]) = 1`. -/
def continuantMatrix (l : List R) : Matrix (Fin 2) (Fin 2) R :=
  (l.map simpStepMatrix).prod

/-- Defining ordered-product formula for `GenContFract.continuantMatrix`. -/
theorem continuantMatrix_def (l : List R) :
    continuantMatrix l = (l.map simpStepMatrix).prod := by rfl

/-- The continuant transfer matrix of the empty list is the identity matrix `1`. -/
@[simp, grind =]
theorem continuantMatrix_nil : continuantMatrix ([] : List R) = 1 := by rfl

/-- Multiplicative cons recurrence `M(a :: l) = S(a) * M(l)` for `continuantMatrix`. -/
@[simp, grind =]
theorem continuantMatrix_cons (a : R) (l : List R) :
    continuantMatrix (a :: l) = simpStepMatrix a * continuantMatrix l := by
  simp [continuantMatrix]

/-- Transfer matrix of a singleton list `[b]` (simplified automatically via
`continuantMatrix_cons` and `continuantMatrix_nil`). -/
@[grind =]
theorem continuantMatrix_singleton (b : R) :
    continuantMatrix [b] = simpStepMatrix b := by
  simp [continuantMatrix]

/-- Concatenation multiplicativity of `continuantMatrix`:
`M(l₁ ++ l₂) = M(l₁) * M(l₂)` over any semiring `R`. -/
@[simp, grind =]
theorem continuantMatrix_append (l₁ l₂ : List R) :
    continuantMatrix (l₁ ++ l₂) = continuantMatrix l₁ * continuantMatrix l₂ := by
  simp [continuantMatrix, List.prod_append]

private lemma continuantMatrix_col_zero_aux :
    ∀ l : List R, continuantMatrix l 0 0 = continuant l ∧
      ∀ a : R, continuantMatrix (a :: l) 1 0 = continuant l
  | [] => ⟨by simp, fun a ↦ by simp⟩
  | [b] => ⟨by simp, fun a ↦ by
      rw [continuantMatrix_cons, continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two]
      simp⟩
  | b :: c :: rest => by
    obtain ⟨ih0, _⟩ := continuantMatrix_col_zero_aux (c :: rest)
    have h10_cr : continuantMatrix (c :: rest) 1 0 = continuant rest :=
      (continuantMatrix_col_zero_aux rest).2 c
    have h00_bc : continuantMatrix (b :: c :: rest) 0 0 = continuant (b :: c :: rest) := by
      rw [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
      simp [ih0, h10_cr]
    refine ⟨h00_bc, fun a ↦ ?_⟩
    rw [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h00_bc]

/-- The `(0, 0)` entry of `continuantMatrix l` equals `continuant l`. -/
@[simp, grind =]
theorem continuantMatrix_zero_zero (l : List R) :
    continuantMatrix l 0 0 = continuant l :=
  (continuantMatrix_col_zero_aux l).1

/-- The `(1, 0)` entry of `continuantMatrix (a :: l)` equals `continuant l`. -/
@[grind =]
theorem continuantMatrix_one_zero (a : R) (l : List R) :
    continuantMatrix (a :: l) 1 0 = continuant l :=
  (continuantMatrix_col_zero_aux l).2 a

/-- The `(0, 1)` entry of `continuantMatrix (l ++ [z])` equals `continuant l`. -/
@[grind =]
theorem continuantMatrix_zero_one (l : List R) (z : R) :
    continuantMatrix (l ++ [z]) 0 1 = continuant l := by
  rw [continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The `(1, 1)` entry of `continuantMatrix (a :: l ++ [z])` equals `continuant l`. -/
@[grind =]
theorem continuantMatrix_one_one (a : R) (l : List R) (z : R) :
    continuantMatrix (a :: l ++ [z]) 1 1 = continuant l := by
  rw [continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two,
    continuantMatrix_one_zero]
  simp

/-- **Muir's splitting identity** over an arbitrary semiring `R`:
`K(l₁ ++ [a] ++ (b :: l₂)) = K(l₁ ++ [a]) * K(b :: l₂) + K(l₁) * K(l₂)`. -/
theorem continuant_append_singleton_cons (l₁ l₂ : List R) (a b : R) :
    continuant (l₁ ++ [a] ++ (b :: l₂)) =
      continuant (l₁ ++ [a]) * continuant (b :: l₂) + continuant l₁ * continuant l₂ := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append, Matrix.mul_apply, Fin.sum_univ_two,
    continuantMatrix_zero_zero, continuantMatrix_zero_zero, continuantMatrix_zero_one,
    continuantMatrix_one_zero]

/-- **Right-end continuant recurrence** over an arbitrary semiring `R`:
`K(l ++ [a, b]) = K(l ++ [a]) * b + K(l)`. -/
theorem continuant_concat_two (l : List R) (a b : R) :
    continuant (l ++ [a, b]) = continuant (l ++ [a]) * b + continuant l := by
  simpa [List.append_assoc] using continuant_append_singleton_cons l [] a b

/-- Semiring homomorphisms commute with `continuant`: `f (K(l)) = K(l.map f)`. -/
theorem map_continuant {R' F : Type*} [Semiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) : ∀ l : List R, f (continuant l) = continuant (l.map f)
  | [] => by simp
  | [b] => by simp
  | a :: b :: rest => by
    simp [map_continuant f (b :: rest), map_continuant f rest]

/-- **Fibonacci specialization**: in any semiring `R`, the continuant of `n` ones equals the
`(n + 1)`-st Fibonacci number cast into `R`. -/
@[simp]
theorem continuant_replicate_one :
    ∀ n : ℕ, continuant (List.replicate n (1 : R)) = Nat.fib (n + 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [List.replicate_succ, List.replicate_succ, continuant_cons_cons, one_mul,
      ← List.replicate_succ, continuant_replicate_one (n + 1), continuant_replicate_one n]
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
    rw [hfib, Nat.cast_add]

end Semiring

/-! ### Ordered Growth Bounds over Strictly Ordered Semirings -/

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Over a strictly ordered semiring `R`, if every entry `b ∈ l` satisfies `1 ≤ b`, then
`continuant l` is bounded below by the `(l.length + 1)`-st Fibonacci number. -/
theorem fib_succ_le_continuant :
    ∀ {l : List R}, (∀ b ∈ l, 1 ≤ b) → (Nat.fib (l.length + 1) : R) ≤ continuant l
  | [], _ => by simp
  | [b], hb => by simpa using hb b List.mem_cons_self
  | a :: b :: rest, h => by
    have ha : 1 ≤ a := h a List.mem_cons_self
    have hbr : ∀ x ∈ b :: rest, 1 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hr : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hbr x (List.mem_cons_of_mem b hx)
    have ih1 := fib_succ_le_continuant hbr
    have ih0 := fib_succ_le_continuant hr
    have hpos1 : (0 : R) ≤ Nat.fib ((b :: rest).length + 1) := Nat.cast_nonneg _
    have hmul : (Nat.fib ((b :: rest).length + 1) : R) ≤ a * continuant (b :: rest) :=
      calc (Nat.fib ((b :: rest).length + 1) : R)
          = 1 * (Nat.fib ((b :: rest).length + 1) : R) := (one_mul _).symm
        _ ≤ a * continuant (b :: rest) :=
            mul_le_mul ha ih1 hpos1 (zero_le_one.trans ha)
    have hfib : Nat.fib ((a :: b :: rest).length + 1) =
        Nat.fib ((b :: rest).length + 1) + Nat.fib (rest.length + 1) := by
      change Nat.fib ((rest.length + 1) + 2) =
        Nat.fib (rest.length + 2) + Nat.fib (rest.length + 1)
      rw [Nat.fib_add_two, add_comm]
    rw [hfib, Nat.cast_add, continuant_cons_cons]
    exact add_le_add hmul ih0

/-- Over a strictly ordered semiring `R`, if every entry `b ∈ l` satisfies `1 ≤ b`, then
`1 ≤ continuant l`. -/
theorem one_le_continuant {l : List R} (h : ∀ b ∈ l, 1 ≤ b) : 1 ≤ continuant l := by
  have hfib : 1 ≤ Nat.fib (l.length + 1) := Nat.fib_pos.mpr (Nat.succ_pos l.length)
  exact (Nat.one_le_cast.mpr hfib).trans (fib_succ_le_continuant h)

/-- Over a strictly ordered semiring `R`, if every entry `b ∈ l` satisfies `1 ≤ b`, then
`0 < continuant l`. -/
theorem continuant_pos {l : List R} (h : ∀ b ∈ l, 1 ≤ b) : 0 < continuant l :=
  zero_lt_one.trans_le (one_le_continuant h)

/-- Over a strictly ordered semiring `R`, prepending `a ≥ 1` to any nonempty list `l` whose entries
satisfy `b ≥ 1` strictly increases the continuant: `continuant l < continuant (a :: l)`. -/
theorem continuant_lt_cons {a : R} {l : List R} (ha : 1 ≤ a) (hl : l ≠ [])
    (hb : ∀ b ∈ l, 1 ≤ b) : continuant l < continuant (a :: l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b rest =>
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hb x (List.mem_cons_of_mem b hx)
    have hpos_rest : 0 < continuant rest := continuant_pos hrest
    have hpos_l : 0 ≤ continuant (b :: rest) := (continuant_pos hb).le
    have hmul : continuant (b :: rest) ≤ a * continuant (b :: rest) := by
      simpa using mul_le_mul_of_nonneg_right ha hpos_l
    rw [continuant_cons_cons]
    exact lt_of_le_of_lt hmul (lt_add_of_pos_right _ hpos_rest)

end OrderedSemiring

/-! ### Euler Reversal Symmetry, Cassini Identity, and Adjacent Coprimality -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Every simple step matrix `S(b) = [[b, 1], [1, 0]]` is symmetric. -/
@[simp]
theorem transpose_simpStepMatrix (b : R) :
    (simpStepMatrix b).transpose = simpStepMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Over a commutative semiring `R`, transposing `continuantMatrix l` reverses `l`:
`(M(l))ᵀ = M(l.reverse)`. -/
theorem transpose_continuantMatrix (l : List R) :
    (continuantMatrix l).transpose = continuantMatrix l.reverse := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [continuantMatrix_cons, Matrix.transpose_mul, ih, transpose_simpStepMatrix,
      List.reverse_cons, continuantMatrix_append, continuantMatrix_singleton]

/-- **Euler's reversal symmetry**: over any commutative semiring `R`, reversing a list preserves
its Euler continuant `K(l.reverse) = K(l)`. -/
@[simp]
theorem continuant_reverse (l : List R) : continuant l.reverse = continuant l := by
  rw [← continuantMatrix_zero_zero l.reverse, ← transpose_continuantMatrix]
  exact continuantMatrix_zero_zero l

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Every simple step matrix `S(b)` over a commutative ring `R` has determinant `-1`. -/
@[simp]
theorem det_simpStepMatrix (b : R) : (simpStepMatrix b).det = -1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Over a commutative ring `R`, `det (continuantMatrix l) = (-1) ^ l.length`. -/
@[simp]
theorem det_continuantMatrix (l : List R) :
    (continuantMatrix l).det = (-1) ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [continuantMatrix_cons, Matrix.det_mul, det_simpStepMatrix, ih, List.length_cons,
      pow_succ']

/-- **Euler–Cassini determinant identity**: over any commutative ring `R`,
`K(a :: l ++ [z]) * K(l) - K(a :: l) * K(l ++ [z]) = (-1) ^ l.length`. -/
theorem continuant_mul_sub_mul (a : R) (l : List R) (z : R) :
    continuant (a :: l ++ [z]) * continuant l -
      continuant (a :: l) * continuant (l ++ [z]) = (-1) ^ l.length := by
  have hdet := det_continuantMatrix (a :: l ++ [z])
  rw [Matrix.det_fin_two, continuantMatrix_zero_zero, continuantMatrix_one_one,
    continuantMatrix_zero_one] at hdet
  rw [List.cons_append, continuantMatrix_one_zero,
    List.length_cons, List.length_append, List.length_singleton, pow_add, pow_one] at hdet
  rw [List.cons_append]
  linear_combination hdet

/-- **Universal left-adjacent coprimality**: over any commutative ring `R`, `continuant (a :: l)`
and `continuant l` are Bézout-coprime (`IsCoprime`). -/
theorem isCoprime_continuant_cons (a : R) (l : List R) :
    IsCoprime (continuant (a :: l)) (continuant l) := by
  rcases l.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
  · simp [isCoprime_one_right]
  · have hcas := continuant_mul_sub_mul a r z
    rw [List.cons_append] at hcas
    have hunit : ((-1 : R) ^ r.length) * ((-1 : R) ^ r.length) = 1 := by
      rw [← mul_pow]; simp
    refine ⟨(-1) ^ r.length * continuant r, -((-1) ^ r.length * continuant (a :: r)), ?_⟩
    rw [List.concat_eq_append]
    linear_combination ((-1 : R) ^ r.length) * hcas + hunit

/-- **Universal right-adjacent coprimality**: over any commutative ring `R`,
`continuant (l ++ [a])` and `continuant l` are Bézout-coprime (`IsCoprime`). -/
theorem isCoprime_continuant_concat (l : List R) (a : R) :
    IsCoprime (continuant (l ++ [a])) (continuant l) := by
  rw [← continuant_reverse (l ++ [a]), ← continuant_reverse l, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  exact isCoprime_continuant_cons a l.reverse

end CommRing

/-! ### Generalized Transfer Matrices and Galois's Reversal Theorem -/

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The `2 × 2` **generalized continued-fraction step matrix** `T(a, b) = [[b, a], [1, 0]]`
associated to a partial numerator-denominator pair `p = ⟨a, b⟩` over a division ring `K`. -/
def stepMatrix (p : Pair K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.b
    | 0, 1 => p.a
    | 1, 0 => 1
    | 1, 1 => 0

/-- Defining formula for `GenContFract.stepMatrix`. -/
theorem stepMatrix_def (p : Pair K) :
    stepMatrix p = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p.b
      | 0, 1 => p.a
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- The `(0, 0)` entry of `stepMatrix p` is `p.b`. -/
@[simp, grind =] theorem stepMatrix_zero_zero (p : Pair K) : stepMatrix p 0 0 = p.b := by rfl

/-- The `(0, 1)` entry of `stepMatrix p` is `p.a`. -/
@[simp, grind =] theorem stepMatrix_zero_one (p : Pair K) : stepMatrix p 0 1 = p.a := by rfl

/-- The `(1, 0)` entry of `stepMatrix p` is `1`. -/
@[simp, grind =] theorem stepMatrix_one_zero (p : Pair K) : stepMatrix p 1 0 = 1 := by rfl

/-- The `(1, 1)` entry of `stepMatrix p` is `0`. -/
@[simp, grind =] theorem stepMatrix_one_one (p : Pair K) : stepMatrix p 1 1 = 0 := by rfl

/-- When the partial numerator is `1`, `stepMatrix ⟨1, b⟩` coincides with `simpStepMatrix b`. -/
@[simp]
theorem stepMatrix_one_left (b : K) : stepMatrix ⟨1, b⟩ = simpStepMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The `n`-th `2 × 2` **continuant matrix** `[[Aₙ, Bₙ], [Aₙ₋₁, Bₙ₋₁]]` of a generalized continued
fraction `g` over a division ring `K`. -/
def contMatrix (g : GenContFract K) (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => g.nums n
    | 0, 1 => g.dens n
    | 1, 0 => (g.contsAux n).a
    | 1, 1 => (g.contsAux n).b

/-- Defining formula for `GenContFract.contMatrix`. -/
theorem contMatrix_def (g : GenContFract K) (n : ℕ) :
    g.contMatrix n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => g.nums n
      | 0, 1 => g.dens n
      | 1, 0 => (g.contsAux n).a
      | 1, 1 => (g.contsAux n).b := by rfl

/-- The `(0, 0)` entry of `g.contMatrix n` is the `n`-th numerator continuant `g.nums n`. -/
@[simp, grind =]
theorem contMatrix_zero_zero (g : GenContFract K) (n : ℕ) :
    g.contMatrix n 0 0 = g.nums n := by rfl

/-- The `(0, 1)` entry of `g.contMatrix n` is the `n`-th denominator continuant `g.dens n`. -/
@[simp, grind =]
theorem contMatrix_zero_one (g : GenContFract K) (n : ℕ) :
    g.contMatrix n 0 1 = g.dens n := by rfl

/-- The `(1, 0)` entry of `g.contMatrix n` is the auxiliary numerator `(g.contsAux n).a`. -/
@[simp, grind =]
theorem contMatrix_one_zero (g : GenContFract K) (n : ℕ) :
    g.contMatrix n 1 0 = (g.contsAux n).a := by rfl

/-- The `(1, 1)` entry of `g.contMatrix n` is the auxiliary denominator `(g.contsAux n).b`. -/
@[simp, grind =]
theorem contMatrix_one_one (g : GenContFract K) (n : ℕ) :
    g.contMatrix n 1 1 = (g.contsAux n).b := by rfl

/-- Initial continuant matrix: `g.contMatrix 0 = simpStepMatrix g.h`. -/
@[simp]
theorem contMatrix_zero (g : GenContFract K) :
    g.contMatrix 0 = simpStepMatrix g.h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Step recurrence for `contMatrix`: whenever `g` has `n`-th partial pair `gp = ⟨aₙ, bₙ⟩`,
`g.contMatrix (n + 1) = stepMatrix gp * g.contMatrix n`. -/
theorem contMatrix_succ {g : GenContFract K} {n : ℕ} {gp : Pair K}
    (hs : g.s.get? n = some gp) :
    g.contMatrix (n + 1) = stepMatrix gp * g.contMatrix n := by
  have hrec := contsAux_recurrence hs (ppred := g.contsAux n) (pred := g.contsAux (n + 1)) rfl rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, num_eq_conts_a, den_eq_conts_b,
      nth_cont_eq_succ_nth_contAux, hrec]

/-- The **finite simple continued fraction** `[h; b₀, …, b_{m-1}]` over a division ring `K` with
head `h` and partial-pair list `((1, b₀), …, (1, b_{m-1}))`. -/
def ofSimpList (h : K) (l : List K) : GenContFract K :=
  ⟨h, Stream'.Seq.ofList (l.map fun b ↦ ⟨1, b⟩)⟩

/-- Defining formula for `GenContFract.ofSimpList`. -/
theorem ofSimpList_def (h : K) (l : List K) :
    ofSimpList h l = ⟨h, Stream'.Seq.ofList (l.map fun b ↦ ⟨1, b⟩)⟩ := by rfl

/-- Head term of `ofSimpList h l`. -/
@[simp, grind =]
theorem ofSimpList_h (h : K) (l : List K) : (ofSimpList h l).h = h := by rfl

/-- The `n`-th partial pair of `ofSimpList h l` is `l[n]?.map (⟨1, ·⟩)`. -/
@[simp, grind =]
theorem ofSimpList_s_get? (h : K) (l : List K) (n : ℕ) :
    (ofSimpList h l).s.get? n = l[n]?.map fun b ↦ ⟨1, b⟩ := by
  simp [ofSimpList]

/-- `ofSimpList h l` terminates at index `n` if and only if `l.length ≤ n`. -/
@[simp, grind =]
theorem terminatedAt_ofSimpList (h : K) (l : List K) (n : ℕ) :
    (ofSimpList h l).TerminatedAt n ↔ l.length ≤ n := by
  simp [terminatedAt_iff_s_none]

/-- Every `ofSimpList h l` is a simple continued fraction (`IsSimpContFract`). -/
@[simp]
theorem isSimpContFract_ofSimpList (h : K) (l : List K) :
    (ofSimpList h l).IsSimpContFract := by
  intro n a hn
  obtain ⟨gp, hs, rfl⟩ := exists_s_a_of_partNum hn
  rw [ofSimpList_s_get?, Option.map_eq_some_iff] at hs
  obtain ⟨_, _, rfl⟩ := hs
  rfl

/-- Prefix transfer-matrix formula over a division ring `K`: for any `m ≤ l.length`,
`(ofSimpList h l).contMatrix m = continuantMatrix (h :: l.take m).reverse`. -/
theorem contMatrix_ofSimpList_take (h : K) (l : List K) {m : ℕ} (hm : m ≤ l.length) :
    (ofSimpList h l).contMatrix m = continuantMatrix (h :: l.take m).reverse := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hlt : m < l.length := Nat.lt_of_succ_le hm
    have hs : (ofSimpList h l).s.get? m = some ⟨1, l[m]⟩ := by
      simp [List.getElem?_eq_getElem hlt]
    have hrev : (h :: l.take (m + 1)).reverse = l[m] :: (h :: l.take m).reverse := by
      rw [List.reverse_cons, List.take_add_one, List.getElem?_eq_getElem hlt,
        Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append, ← List.reverse_cons]
    rw [contMatrix_succ hs, stepMatrix_one_left, ih (Nat.le_of_lt hlt), hrev,
      continuantMatrix_cons]

/-- Terminal transfer-matrix formula over a division ring `K`:
`(ofSimpList h l).contMatrix l.length = continuantMatrix (h :: l).reverse`. -/
@[simp, grind =]
theorem contMatrix_ofSimpList_length (h : K) (l : List K) :
    (ofSimpList h l).contMatrix l.length = continuantMatrix (h :: l).reverse := by
  simpa using contMatrix_ofSimpList_take h l le_rfl

/-- Prefix numerator formula over a division ring `K`: for `m ≤ l.length`,
`(ofSimpList h l).nums m = continuant (h :: l.take m).reverse`. -/
theorem nums_ofSimpList_take_eq_reverse (h : K) (l : List K) {m : ℕ} (hm : m ≤ l.length) :
    (ofSimpList h l).nums m = continuant (h :: l.take m).reverse := by
  rw [← contMatrix_zero_zero, contMatrix_ofSimpList_take h l hm, continuantMatrix_zero_zero]

/-- Prefix denominator formula over a division ring `K`: for `m ≤ l.length`,
`(ofSimpList h l).dens m = continuant (l.take m).reverse`. -/
theorem dens_ofSimpList_take_eq_reverse (h : K) (l : List K) {m : ℕ} (hm : m ≤ l.length) :
    (ofSimpList h l).dens m = continuant (l.take m).reverse := by
  rw [← contMatrix_zero_one, contMatrix_ofSimpList_take h l hm, List.reverse_cons,
    continuantMatrix_zero_one]

/-- Terminal numerator of `ofSimpList h l` over a division ring `K`:
`(ofSimpList h l).nums l.length = continuant (h :: l).reverse`. -/
theorem nums_ofSimpList_length_eq_reverse (h : K) (l : List K) :
    (ofSimpList h l).nums l.length = continuant (h :: l).reverse := by
  simpa using nums_ofSimpList_take_eq_reverse h l le_rfl

/-- Terminal denominator of `ofSimpList h l` over a division ring `K`:
`(ofSimpList h l).dens l.length = continuant l.reverse`. -/
theorem dens_ofSimpList_length_eq_reverse (h : K) (l : List K) :
    (ofSimpList h l).dens l.length = continuant l.reverse := by
  simpa using dens_ofSimpList_take_eq_reverse h l le_rfl

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, `det (stepMatrix p) = -p.a`. -/
@[simp]
theorem det_stepMatrix (p : Pair K) : (stepMatrix p).det = -p.a := by
  rw [Matrix.det_fin_two]
  simp

/-- **Determinant formula for `contMatrix`**: over a field `K`, whenever `n = 0` or `g` has not
terminated at `n - 1`, `det (g.contMatrix n) = -∏ i ∈ Finset.range n, -(g.partNums.get? i).getD 0`.
-/
theorem det_contMatrix {g : GenContFract K} {n : ℕ}
    (h : n = 0 ∨ ¬g.TerminatedAt (n - 1)) :
    (g.contMatrix n).det = -∏ i ∈ Finset.range n, -(g.partNums.get? i).getD 0 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hnot : ¬g.TerminatedAt n := h.resolve_left (Nat.succ_ne_zero n)
    obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hnot
    have hprev : n = 0 ∨ ¬g.TerminatedAt (n - 1) :=
      Or.inr (mt (terminated_stable (n.sub_le 1)) hnot)
    rw [contMatrix_succ hs, Matrix.det_mul, det_stepMatrix, ih hprev,
      Finset.prod_range_succ, partNum_eq_s_a hs, Option.getD_some]
    ring

/-- Prefix numerator formula over a field `K`: for `m ≤ l.length`,
`(ofSimpList h l).nums m = continuant (h :: l.take m)`. -/
theorem nums_ofSimpList_take (h : K) (l : List K) {m : ℕ} (hm : m ≤ l.length) :
    (ofSimpList h l).nums m = continuant (h :: l.take m) := by
  rw [nums_ofSimpList_take_eq_reverse h l hm, continuant_reverse]

/-- Prefix denominator formula over a field `K`: for `m ≤ l.length`,
`(ofSimpList h l).dens m = continuant (l.take m)`. -/
theorem dens_ofSimpList_take (h : K) (l : List K) {m : ℕ} (hm : m ≤ l.length) :
    (ofSimpList h l).dens m = continuant (l.take m) := by
  rw [dens_ofSimpList_take_eq_reverse h l hm, continuant_reverse]

/-- Terminal numerator formula over a field `K`:
`(ofSimpList h l).nums l.length = continuant (h :: l)`. -/
@[simp]
theorem nums_ofSimpList_length (h : K) (l : List K) :
    (ofSimpList h l).nums l.length = continuant (h :: l) := by
  rw [nums_ofSimpList_length_eq_reverse, continuant_reverse]

/-- Terminal denominator formula over a field `K`:
`(ofSimpList h l).dens l.length = continuant l`. -/
@[simp]
theorem dens_ofSimpList_length (h : K) (l : List K) :
    (ofSimpList h l).dens l.length = continuant l := by
  rw [dens_ofSimpList_length_eq_reverse, continuant_reverse]

/-- **Galois's reversal theorem (denominator numerator-evaluation)**: the terminal numerator of the
zero-headed reversed simple continued fraction `[0; (l ++ [z]).reverse]` equals `continuant l`. -/
theorem nums_ofSimpList_zero_reverse (l : List K) (z : K) :
    (ofSimpList 0 (l ++ [z]).reverse).nums (l.length + 1) = continuant l := by
  have hlen : (l ++ [z]).reverse.length = l.length + 1 := by simp
  rw [← hlen, nums_ofSimpList_length, List.reverse_append, List.reverse_singleton,
    List.singleton_append, continuant_cons_cons, zero_mul, zero_add, continuant_reverse]

/-- **Galois's reversal theorem (denominator denominator-evaluation)**: the terminal denominator of
`[0; (l ++ [z]).reverse]` equals `continuant (l ++ [z])`. -/
theorem dens_ofSimpList_zero_reverse (l : List K) (z : K) :
    (ofSimpList 0 (l ++ [z]).reverse).dens (l.length + 1) = continuant (l ++ [z]) := by
  have hlen : (l ++ [z]).reverse.length = l.length + 1 := by simp
  rw [← hlen, dens_ofSimpList_length, continuant_reverse]

/-- **Galois's reversal theorem for denominator ratios**: over any field `K`, the terminal
convergent of `[0; (l ++ [z]).reverse]` equals `B_m(g) / B_{m+1}(g)` for `g = [h; l ++ [z]]` and
`m = l.length`. -/
theorem convs_ofSimpList_zero_reverse (h : K) (l : List K) (z : K) :
    (ofSimpList 0 (l ++ [z]).reverse).convs (l.length + 1) =
      (ofSimpList h (l ++ [z])).dens l.length /
        (ofSimpList h (l ++ [z])).dens (l.length + 1) := by
  have hle : l.length ≤ (l ++ [z]).length := by simp
  have hlen : (l ++ [z]).length = l.length + 1 := by simp
  rw [conv_eq_num_div_den, nums_ofSimpList_zero_reverse, dens_ofSimpList_zero_reverse,
    dens_ofSimpList_take h (l ++ [z]) hle, List.take_left, ← hlen, dens_ofSimpList_length]

/-- **Galois's reversal theorem (head-included numerator-evaluation)**: the terminal numerator of
`[z; (b₀ :: r).reverse]` equals `continuant (b₀ :: r ++ [z])`. -/
theorem nums_ofSimpList_head_reverse (b₀ : K) (r : List K) (z : K) :
    (ofSimpList z (b₀ :: r).reverse).nums (r.length + 1) = continuant (b₀ :: r ++ [z]) := by
  have hlen : (b₀ :: r).reverse.length = r.length + 1 := by simp
  have hrev : z :: (b₀ :: r).reverse = (b₀ :: r ++ [z]).reverse := by
    simp [List.reverse_append]
  rw [← hlen, nums_ofSimpList_length, hrev, continuant_reverse]

/-- **Galois's reversal theorem (head-included denominator-evaluation)**: the terminal denominator
of `[z; (b₀ :: r).reverse]` equals `continuant (b₀ :: r)`. -/
theorem dens_ofSimpList_head_reverse (b₀ : K) (r : List K) (z : K) :
    (ofSimpList z (b₀ :: r).reverse).dens (r.length + 1) = continuant (b₀ :: r) := by
  have hlen : (b₀ :: r).reverse.length = r.length + 1 := by simp
  rw [← hlen, dens_ofSimpList_length, continuant_reverse]

/-- **Galois's reversal theorem for numerator ratios**: over any field `K`, the terminal convergent
of `[z; (b₀ :: r).reverse]` equals `A_{m+1}(g) / A_m(g)` for `g = [b₀; r ++ [z]]` and
`m = r.length`. -/
theorem convs_ofSimpList_head_reverse (b₀ : K) (r : List K) (z : K) :
    (ofSimpList z (b₀ :: r).reverse).convs (r.length + 1) =
      (ofSimpList b₀ (r ++ [z])).nums (r.length + 1) /
        (ofSimpList b₀ (r ++ [z])).nums r.length := by
  have hle : r.length ≤ (r ++ [z]).length := by simp
  have hlen : (r ++ [z]).length = r.length + 1 := by simp
  rw [conv_eq_num_div_den, nums_ofSimpList_head_reverse, dens_ofSimpList_head_reverse,
    nums_ofSimpList_take b₀ (r ++ [z]) hle, List.take_left, ← hlen, nums_ofSimpList_length,
    List.cons_append]

end Field

/-! ### Non-Vacuity and Noncommutativity Witnesses -/

section Witnesses

private def upperNilpotentInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 0

private def lowerNilpotentInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => 0

/-- **Sharpness of commutativity in `continuant_reverse`**: on the noncommutative ring
`Matrix (Fin 2) (Fin 2) ℤ`, there exists a `2`-element list `l` with
`continuant l.reverse ≠ continuant l`. -/
theorem exists_continuant_reverse_ne_matrix :
    ∃ l : List (Matrix (Fin 2) (Fin 2) ℤ), continuant l.reverse ≠ continuant l := by
  refine ⟨[upperNilpotentInt, lowerNilpotentInt], fun h ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp [upperNilpotentInt, lowerNilpotentInt, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete integer Euler–Cassini and coprimality witness on `[2, 3, 4, 5] : List ℤ`:
`K([2, 3, 4, 5]) = 157`, `K([3, 4]) = 13`, `K([2, 3, 4]) = 30`, `K([3, 4, 5]) = 68`, and
`157 * 13 - 30 * 68 = 1`. -/
theorem euler_cassini_int_witness :
    continuant ([2, 3, 4, 5] : List ℤ) = 157 ∧
      continuant ([2, 3, 4, 5] : List ℤ) * continuant ([3, 4] : List ℤ) -
        continuant ([2, 3, 4] : List ℤ) * continuant ([3, 4, 5] : List ℤ) = 1 ∧
      IsCoprime (continuant ([2, 3, 4, 5] : List ℤ)) (continuant ([3, 4, 5] : List ℤ)) := by
  refine ⟨by norm_num, ?_, isCoprime_continuant_cons 2 [3, 4, 5]⟩
  have hcas := continuant_mul_sub_mul (2 : ℤ) [3, 4] 5
  exact hcas

/-- Concrete rational Galois reversal witness on `[1; 2, 3, 4]` (`[1; 2, 3, 4] = 43 / 30`,
`[4; 3, 2, 1] = 43 / 10`, and `[0; 4, 3, 2] = 7 / 30`). -/
theorem galois_reversal_rat_witness :
    (ofSimpList (0 : ℚ) ([2, 3, 4] : List ℚ).reverse).convs 3 = 7 / 30 ∧
      (ofSimpList (4 : ℚ) ([1, 2, 3] : List ℚ).reverse).convs 3 = 43 / 10 ∧
      (ofSimpList (0 : ℚ) ([2, 3, 4] : List ℚ).reverse).convs 3 =
        (ofSimpList (1 : ℚ) [2, 3, 4]).dens 2 / (ofSimpList (1 : ℚ) [2, 3, 4]).dens 3 ∧
      (ofSimpList (4 : ℚ) ([1, 2, 3] : List ℚ).reverse).convs 3 =
        (ofSimpList (1 : ℚ) [2, 3, 4]).nums 3 / (ofSimpList (1 : ℚ) [2, 3, 4]).nums 2 := by
  have hd :
      (ofSimpList (0 : ℚ) (([2, 3] : List ℚ) ++ [4]).reverse).convs ([2, 3] : List ℚ).length.succ =
        (ofSimpList (1 : ℚ) (([2, 3] : List ℚ) ++ [4])).dens ([2, 3] : List ℚ).length /
          (ofSimpList (1 : ℚ) (([2, 3] : List ℚ) ++ [4])).dens ([2, 3] : List ℚ).length.succ :=
    convs_ofSimpList_zero_reverse 1 [2, 3] 4
  have hn :
      (ofSimpList (4 : ℚ) ((1 : ℚ) :: [2, 3]).reverse).convs ([2, 3] : List ℚ).length.succ =
        (ofSimpList (1 : ℚ) (([2, 3] : List ℚ) ++ [4])).nums ([2, 3] : List ℚ).length.succ /
          (ofSimpList (1 : ℚ) (([2, 3] : List ℚ) ++ [4])).nums ([2, 3] : List ℚ).length :=
    convs_ofSimpList_head_reverse 1 [2, 3] 4
  have hval0 :
      (ofSimpList (0 : ℚ) (([2, 3] : List ℚ) ++ [4]).reverse).convs ([2, 3] : List ℚ).length.succ =
        7 / 30 := by
    rw [conv_eq_num_div_den, Nat.succ_eq_add_one, nums_ofSimpList_zero_reverse,
      dens_ofSimpList_zero_reverse]
    norm_num
  have hval4 :
      (ofSimpList (4 : ℚ) ((1 : ℚ) :: [2, 3]).reverse).convs ([2, 3] : List ℚ).length.succ =
        43 / 10 := by
    rw [conv_eq_num_div_den, Nat.succ_eq_add_one, nums_ofSimpList_head_reverse,
      dens_ofSimpList_head_reverse]
    norm_num
  exact ⟨hval0, hval4, hd, hn⟩

end Witnesses

end GenContFract
