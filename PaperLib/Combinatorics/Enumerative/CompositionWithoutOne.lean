module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compositions Avoiding Part `1` and Run-Length Compositions of Binary Tables

This module develops two closely related enumerative constructions on integer compositions
(`Composition n`):

1. **Compositions avoiding part `1`**: Following Chinn and Heubach (2003), we study the predicate
   `PaperLib.Enumerative.Composition.AvoidsOne` (`1 ∉ c.blocks`), the minimum summand
   `PaperLib.Enumerative.Composition.minPart` of a nonempty composition `c : Composition (n + 1)`,
   and the enumerative count `PaperLib.Enumerative.countCompositionsWithoutOne n` of compositions of
   `n` with no `1`s. Constructing an explicit combinatorial bijection splitting a `1`-avoiding
   composition of `n + 2` according to whether its first block equals `2` or exceeds `2`, we prove
   the Fibonacci recurrence `C(n + 2, 1̂) = C(n + 1, 1̂) + C(n, 1̂)`, the closed form
   `C(n + 1, 1̂) = Nat.fib n`, and the formal power series identity over `ℤ⟦X⟧` under standard Lean
   axioms.
2. **Run-length compositions of binary words**: Every binary table `w : Fin (n + 1) → Bool`
   determines a composition `PaperLib.Enumerative.runComposition w : Composition (n + 1)` whose
   parts are the lengths of maximal monochromatic runs of `w`. Pairing `w 0` with
   `runComposition w` gives a canonical bijection
   `PaperLib.Enumerative.runCompositionEquiv n : (Fin (n + 1) → Bool) ≃ Bool × Composition (n + 1)`,
   and `1` occurs among the blocks of `runComposition w` if and only if `w` possesses an isolated
   entry differing from all adjacent indices.

## Main definitions

* `PaperLib.Enumerative.Composition.AvoidsOne`: predicate `1 ∉ c.blocks` on `c : Composition n`.
* `PaperLib.Enumerative.Composition.minPart`: minimum block size of `c : Composition (n + 1)`.
* `PaperLib.Enumerative.compositionsWithoutOne`: `Finset` of `1`-avoiding compositions of `n`.
* `PaperLib.Enumerative.countCompositionsWithoutOne`: number of `1`-avoiding compositions of `n`.
* `PaperLib.Enumerative.compositionWithoutOneSuccSuccEquiv`: combinatorial bijection decomposing
  `1`-avoiding compositions of `n + 2` into those of `n + 1` and `n`.
* `PaperLib.Enumerative.runCompositionAsSet`, `PaperLib.Enumerative.runComposition`: run-length
  composition of `w : Fin (n + 1) → Bool`.
* `PaperLib.Enumerative.runCompositionEquiv`: bijection between `Fin (n + 1) → Bool` and
  `Bool × Composition (n + 1)`.

## Main results

* `PaperLib.Enumerative.Composition.minPart_eq_one_iff`: the smallest summand of
  `c : Composition (n + 1)` equals `1` iff `1 ∈ c.blocks`.
* `PaperLib.Enumerative.countCompositionsWithoutOne_add_two`: Fibonacci recurrence
  `C(n + 2, 1̂) = C(n + 1, 1̂) + C(n, 1̂)`.
* `PaperLib.Enumerative.countCompositionsWithoutOne_succ`: closed form
  `C(n + 1, 1̂) = Nat.fib n` for all `n : ℕ`.
* `PaperLib.Enumerative.mk_fib_mul_one_sub_X_sub_X_sq`: formal power series identity
  `(∑ fib(n) X^n) * (1 - X - X^2) = X` in `ℤ⟦X⟧`.
* `PaperLib.Enumerative.mem_one_runComposition_iff_exists_isolated`: `1` belongs to
  `(runComposition w).blocks` iff `w` has an isolated index differing from its neighbors.

## References

* P. Chinn and S. Heubach, "Compositions of $n$ with no occurrence of $k$",
  *Journal of Integer Sequences*, Vol. 6 (2003), Article 03.2.3.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  ISBN 978-1-107-60262-5, Section 1.2.
* Jon T. Butler, Tsutomu Sasao, Shinobu Nagayama, *On the distribution of sensitivities of
  symmetric Boolean functions*, arXiv:2306.14401 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Enumerative

open Finset

/-! ### 1. Minimum Part and `1`-Avoiding Compositions -/

namespace Composition

variable {n : ℕ}

/-- A composition `c : Composition n` **avoids `1`** if none of its blocks has size `1`. -/
def AvoidsOne (c : _root_.Composition n) : Prop :=
  1 ∉ c.blocks

instance instDecidablePredAvoidsOne : DecidablePred (@AvoidsOne n) :=
  fun c ↦ inferInstanceAs (Decidable (1 ∉ c.blocks))

/-- Logical characterization of `AvoidsOne` in terms of `1 ∉ c.blocks`. -/
theorem avoidsOne_iff {c : _root_.Composition n} :
    AvoidsOne c ↔ 1 ∉ c.blocks :=
  Iff.rfl

/-- A composition avoids `1` if and only if every block has size at least `2`. -/
theorem avoidsOne_iff_forall_two_le {c : _root_.Composition n} :
    AvoidsOne c ↔ ∀ b ∈ c.blocks, 2 ≤ b := by
  rw [avoidsOne_iff]
  constructor
  · intro h1 b hb
    have hpos : 1 ≤ b := c.one_le_blocks hb
    have hne : b ≠ 1 := fun heq ↦ h1 (heq ▸ hb)
    omega
  · intro h2 hmem
    have := h2 1 hmem
    omega

private lemma toFinset_blocks_nonempty (c : _root_.Composition (n + 1)) :
    c.blocks.toFinset.Nonempty := by
  have hlen : 0 < c.length := c.length_pos_of_pos (Nat.succ_pos n)
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos hlen
  exact ⟨b, List.mem_toFinset.mpr hb⟩

/-- The smallest summand (minimum block size) of a composition of `n + 1`. -/
def minPart (c : _root_.Composition (n + 1)) : ℕ :=
  c.blocks.toFinset.min' (toFinset_blocks_nonempty c)

/-- `minPart c` is a member of `c.blocks`. -/
theorem minPart_mem_blocks (c : _root_.Composition (n + 1)) :
    minPart c ∈ c.blocks :=
  List.mem_toFinset.mp (Finset.min'_mem c.blocks.toFinset (toFinset_blocks_nonempty c))

/-- Every block of `c` is at least `minPart c`. -/
theorem minPart_le_of_mem {c : _root_.Composition (n + 1)} {b : ℕ} (hb : b ∈ c.blocks) :
    minPart c ≤ b :=
  Finset.min'_le c.blocks.toFinset b (List.mem_toFinset.mpr hb)

/-- The smallest summand of any composition of `n + 1` is at least `1`. -/
theorem one_le_minPart (c : _root_.Composition (n + 1)) :
    1 ≤ minPart c :=
  c.one_le_blocks (minPart_mem_blocks c)

/-- The smallest summand of `c : Composition (n + 1)` equals `1` iff `1 ∈ c.blocks`. -/
theorem minPart_eq_one_iff (c : _root_.Composition (n + 1)) :
    minPart c = 1 ↔ 1 ∈ c.blocks := by
  constructor
  · intro h
    have hmem := minPart_mem_blocks c
    rwa [h] at hmem
  · intro h1
    exact le_antisymm (minPart_le_of_mem h1) (one_le_minPart c)

/-- `minPart c` is strictly greater than `1` iff `c` avoids `1`. -/
theorem one_lt_minPart_iff (c : _root_.Composition (n + 1)) :
    1 < minPart c ↔ AvoidsOne c := by
  have hge := one_le_minPart c
  rw [avoidsOne_iff, ← minPart_eq_one_iff]
  omega

/-- `minPart c = 1` iff `c` does not avoid `1`. -/
theorem minPart_eq_one_iff_not_avoidsOne (c : _root_.Composition (n + 1)) :
    minPart c = 1 ↔ ¬ AvoidsOne c := by
  rw [minPart_eq_one_iff, avoidsOne_iff, not_not]

end Composition

/-! ### 2. Fibonacci Enumeration of `1`-Avoiding Compositions -/

/-- The finite set of compositions of `n` that contain no blocks of size `1`. -/
def compositionsWithoutOne (n : ℕ) : Finset (_root_.Composition n) :=
  Finset.univ.filter Composition.AvoidsOne

/-- Membership in `compositionsWithoutOne n`. -/
@[simp]
theorem mem_compositionsWithoutOne {n : ℕ} {c : _root_.Composition n} :
    c ∈ compositionsWithoutOne n ↔ Composition.AvoidsOne c := by
  simp [compositionsWithoutOne]

/-- The number `C(n, 1̂)` of compositions of `n` with no occurrence of `1`. -/
def countCompositionsWithoutOne (n : ℕ) : ℕ :=
  #(compositionsWithoutOne n)

/-- Expressing `countCompositionsWithoutOne n` as the `Fintype.card` of the subtype. -/
theorem countCompositionsWithoutOne_eq_card_subtype (n : ℕ) :
    countCompositionsWithoutOne n =
      Fintype.card {c : _root_.Composition n // Composition.AvoidsOne c} := by
  rw [countCompositionsWithoutOne, compositionsWithoutOne, Fintype.card_subtype]

/-- `C(0, 1̂) = 1`: the unique empty composition of `0` has no parts equal to `1`. -/
@[simp]
theorem countCompositionsWithoutOne_zero : countCompositionsWithoutOne 0 = 1 := by
  rw [countCompositionsWithoutOne]
  have heq : compositionsWithoutOne 0 = {_root_.Composition.ones 0} := by
    ext c
    simp only [mem_compositionsWithoutOne, mem_singleton]
    constructor
    · intro _
      ext1
      have hnil : c.blocks = [] := c.blocks_eq_nil.mpr rfl
      simp [hnil]
    · rintro rfl
      simp [Composition.AvoidsOne]
  rw [heq, card_singleton]

/-- `C(1, 1̂) = 0`: the sole composition `[1]` of `1` contains `1`. -/
@[simp]
theorem countCompositionsWithoutOne_one : countCompositionsWithoutOne 1 = 0 := by
  rw [countCompositionsWithoutOne, card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  have h2 := Composition.avoidsOne_iff_forall_two_le.mp (mem_compositionsWithoutOne.mp hc)
  have hlen : 0 < c.length := c.length_pos_of_pos Nat.one_pos
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos hlen
  have hb2 : 2 ≤ b := h2 b hb
  have hble : b ≤ 1 := c.blocks_le hb
  omega

private def splitFirstBlock {n : ℕ}
    (c : {c : _root_.Composition (n + 2) // Composition.AvoidsOne c}) :
    {c : _root_.Composition (n + 1) // Composition.AvoidsOne c} ⊕
      {c : _root_.Composition n // Composition.AvoidsOne c} :=
  match hblocks : c.val.blocks with
  | [] => False.elim (by
      have hsum := c.val.blocks_sum
      rw [hblocks] at hsum
      simp at hsum)
  | b :: bs =>
    have hb2 : 2 ≤ b :=
      (Composition.avoidsOne_iff_forall_two_le.mp c.property) b (by simp [hblocks])
    have hbs_pos : ∀ {i}, i ∈ bs → 0 < i := fun {i} hi ↦
      c.val.blocks_pos (by simp [hblocks, hi])
    have hbs_two : ∀ x ∈ bs, 2 ≤ x := fun x hx ↦
      (Composition.avoidsOne_iff_forall_two_le.mp c.property) x (by simp [hblocks, hx])
    if hb_eq : b = 2 then
      Sum.inr ⟨⟨bs, hbs_pos, by
        have hsum := c.val.blocks_sum
        rw [hblocks, List.sum_cons, hb_eq] at hsum
        omega⟩, Composition.avoidsOne_iff_forall_two_le.mpr hbs_two⟩
    else
      Sum.inl ⟨⟨(b - 1) :: bs, by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · omega
        · exact hbs_pos hi', by
        have hsum := c.val.blocks_sum
        rw [hblocks, List.sum_cons] at hsum
        rw [List.sum_cons]
        omega⟩, Composition.avoidsOne_iff_forall_two_le.mpr (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hbs_two x hx')⟩

private def unsplitFirstBlock {n : ℕ} :
    {c : _root_.Composition (n + 1) // Composition.AvoidsOne c} ⊕
      {c : _root_.Composition n // Composition.AvoidsOne c} →
    {c : _root_.Composition (n + 2) // Composition.AvoidsOne c}
  | Sum.inl c =>
    match hblocks : c.val.blocks with
    | [] => False.elim (by
        have hsum := c.val.blocks_sum
        rw [hblocks] at hsum
        simp at hsum)
    | a :: as =>
      have ha2 : 2 ≤ a :=
        (Composition.avoidsOne_iff_forall_two_le.mp c.property) a (by simp [hblocks])
      have has_two : ∀ x ∈ as, 2 ≤ x := fun x hx ↦
        (Composition.avoidsOne_iff_forall_two_le.mp c.property) x (by simp [hblocks, hx])
      ⟨⟨(a + 1) :: as, by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · omega
        · exact c.val.blocks_pos (by simp [hblocks, hi']), by
        have hsum := c.val.blocks_sum
        rw [hblocks, List.sum_cons] at hsum
        rw [List.sum_cons]
        omega⟩, Composition.avoidsOne_iff_forall_two_le.mpr (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact has_two x hx')⟩
  | Sum.inr c =>
    ⟨⟨2 :: c.val.blocks, by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · omega
      · exact c.val.blocks_pos hi', by
      have hsum := c.val.blocks_sum
      rw [List.sum_cons]
      omega⟩, Composition.avoidsOne_iff_forall_two_le.mpr (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact (Composition.avoidsOne_iff_forall_two_le.mp c.property) x hx')⟩

/-- Bijection between `1`-avoiding compositions of `n + 2` and the disjoint union of `1`-avoiding
compositions of `n + 1` (via decrementing a first block `≥ 3`) and `n` (via dropping a first block
equal to `2`). -/
def compositionWithoutOneSuccSuccEquiv (n : ℕ) :
    {c : _root_.Composition (n + 2) // Composition.AvoidsOne c} ≃
      {c : _root_.Composition (n + 1) // Composition.AvoidsOne c} ⊕
        {c : _root_.Composition n // Composition.AvoidsOne c} where
  toFun := splitFirstBlock
  invFun := unsplitFirstBlock
  left_inv c := by
    rcases c with ⟨⟨blocks, hpos, hsum⟩, hav⟩
    rcases blocks with _ | ⟨b, bs⟩
    · simp at hsum
    · have hb2 : 2 ≤ b :=
        (Composition.avoidsOne_iff_forall_two_le.mp hav) b (List.mem_cons_self ..)
      by_cases hb : b = 2
      · subst hb
        simp [splitFirstBlock, unsplitFirstBlock]
      · have hb3 : 3 ≤ b := by omega
        simp only [splitFirstBlock, hb, ↓reduceDIte, unsplitFirstBlock]
        ext1
        ext1
        simp [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  right_inv s := by
    rcases s with ⟨⟨blocks, hpos, hsum⟩, hav⟩ | ⟨⟨blocks, hpos, hsum⟩, hav⟩
    · rcases blocks with _ | ⟨a, as⟩
      · simp at hsum
      · have ha2 : 2 ≤ a :=
          (Composition.avoidsOne_iff_forall_two_le.mp hav) a (List.mem_cons_self ..)
        have hne : a + 1 ≠ 2 := by omega
        simp [unsplitFirstBlock, splitFirstBlock, hne]
    · simp [unsplitFirstBlock, splitFirstBlock]

/-- **Fibonacci recurrence for `1`-avoiding compositions** (Chinn and Heubach 2003, Theorem 1):
`C(n + 2, 1̂) = C(n + 1, 1̂) + C(n, 1̂)` for every `n : ℕ`. -/
theorem countCompositionsWithoutOne_add_two (n : ℕ) :
    countCompositionsWithoutOne (n + 2) =
      countCompositionsWithoutOne (n + 1) + countCompositionsWithoutOne n := by
  simp only [countCompositionsWithoutOne_eq_card_subtype]
  rw [Fintype.card_congr (compositionWithoutOneSuccSuccEquiv n), Fintype.card_sum]

/-- `C(2, 1̂) = 1`, corresponding to the single composition `[2]`. -/
@[simp]
theorem countCompositionsWithoutOne_two : countCompositionsWithoutOne 2 = 1 := by
  rw [countCompositionsWithoutOne_add_two 0, countCompositionsWithoutOne_one,
    countCompositionsWithoutOne_zero, zero_add]

/-- Simplified Fibonacci recurrence for `C(n, 1̂)` when `n ≥ 2`:
`C(n, 1̂) = C(n - 1, 1̂) + C(n - 2, 1̂)`. -/
theorem countCompositionsWithoutOne_sub_rec {n : ℕ} (hn : 2 ≤ n) :
    countCompositionsWithoutOne n =
      countCompositionsWithoutOne (n - 1) + countCompositionsWithoutOne (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show k + 2 - 1 = k + 1 by omega] using countCompositionsWithoutOne_add_two k

/-- **Closed-form Fibonacci count**: for every `n : ℕ`, the number of `1`-avoiding compositions of
`n + 1` equals the `n`-th Fibonacci number `Nat.fib n`. -/
theorem countCompositionsWithoutOne_succ (n : ℕ) :
    countCompositionsWithoutOne (n + 1) = Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [countCompositionsWithoutOne_add_two (m + 1), ih (m + 1) (by omega), ih m (by omega),
        Nat.fib_add_two, add_comm]

/-- Formal power series identity `(∑_{n ≥ 0} fib(n) X^n) * (1 - X - X^2) = X` in `ℤ⟦X⟧`. -/
theorem mk_fib_mul_one_sub_X_sub_X_sq :
    (PowerSeries.mk fun n ↦ (Nat.fib n : ℤ)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X := by
  set F : PowerSeries ℤ := PowerSeries.mk fun n ↦ (Nat.fib n : ℤ)
  have hcomm : F * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      F - PowerSeries.X * F - PowerSeries.X * (PowerSeries.X * F) := by
    ring
  rw [hcomm]
  ext n
  rw [map_sub, map_sub]
  rcases n with _ | _ | m
  · simp [F, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [F, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_X]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    have hX : (PowerSeries.coeff (m + 2)) (PowerSeries.X : PowerSeries ℤ) = 0 := by
      rw [PowerSeries.coeff_X]
      have hne : m + 2 ≠ 1 := by omega
      simp [hne]
    rw [hX]
    simp only [F, PowerSeries.coeff_mk]
    have hfib : (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by
      exact_mod_cast Nat.fib_add_two (n := m)
    linarith

/-! ### 3. Run-Length Compositions of Binary Tables -/

/-- Decidable boundary test for maximal constant runs of `w : Fin (n + 1) → Bool` inside
`Fin (n + 2)`: `0` and `n + 1` are boundaries, and `1 ≤ b ≤ n` is a boundary iff
`w (b - 1) ≠ w b`. -/
@[expose]
def isRunBoundary {n : ℕ} (w : Fin (n + 1) → Bool) (b : Fin (n + 2)) : Bool :=
  if h0 : (b : ℕ) = 0 then true
  else if hlast : (b : ℕ) = n + 1 then true
  else w ⟨(b : ℕ) - 1, by omega⟩ != w ⟨(b : ℕ), by omega⟩

/-- The `CompositionAsSet (n + 1)` recording the leftmost indices of all constant runs of `w`
(plus the terminal boundary `n + 1`). -/
@[expose]
def runCompositionAsSet {n : ℕ} (w : Fin (n + 1) → Bool) : CompositionAsSet (n + 1) where
  boundaries := Finset.univ.filter fun b : Fin (n + 2) ↦ isRunBoundary w b = true
  zero_mem := by simp [isRunBoundary]
  getLast_mem := by simp [isRunBoundary]

/-- Membership in `(runCompositionAsSet w).boundaries` at an interior index `1 ≤ b ≤ n`. -/
theorem mem_runCompositionAsSet_boundaries_iff_interior {n : ℕ} (w : Fin (n + 1) → Bool)
    {b : Fin (n + 2)} (h0 : 0 < (b : ℕ)) (hlast : (b : ℕ) ≤ n) :
    b ∈ (runCompositionAsSet w).boundaries ↔
      w ⟨(b : ℕ) - 1, by omega⟩ ≠ w ⟨(b : ℕ), by omega⟩ := by
  have hb0 : (b : ℕ) ≠ 0 := by omega
  have hbn : (b : ℕ) ≠ n + 1 := by omega
  rw [runCompositionAsSet, mem_filter]
  simp only [mem_univ, true_and, isRunBoundary, hb0, hbn, ↓reduceDIte, bne_iff_ne]

/-- The **run-length composition** of `w : Fin (n + 1) → Bool` as a `Composition (n + 1)` whose
blocks record the lengths of maximal consecutive runs of equal Boolean values in `w`. -/
@[expose]
def runComposition {n : ℕ} (w : Fin (n + 1) → Bool) : _root_.Composition (n + 1) :=
  (runCompositionAsSet w).toComposition

/-- Two compositions agree with `runComposition w` iff their boundary `Finset`s coincide. -/
theorem runComposition_eq_iff_boundaries {n : ℕ} (w : Fin (n + 1) → Bool)
    (c : _root_.Composition (n + 1)) :
    runComposition w = c ↔ (runCompositionAsSet w).boundaries = c.boundaries := by
  rw [runComposition, ← (compositionEquiv (n + 1)).apply_eq_iff_eq]
  change (runCompositionAsSet w).toComposition.toCompositionAsSet = c.toCompositionAsSet ↔ _
  rw [CompositionAsSet.ext_iff, Composition.toCompositionAsSet_boundaries,
    CompositionAsSet.toComposition_boundaries, Composition.toCompositionAsSet_boundaries]

private def ofInitialAndTransitions {n : ℕ} (b₀ : Bool) (S : Finset (Fin n)) : Fin (n + 1) → Bool :=
  fun k ↦ Bool.xor b₀ (decide (Odd #(Finset.univ.filter fun j : Fin n ↦ j ∈ S ∧ (j : ℕ) < (k : ℕ))))

private lemma filter_lt_succ_eq {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ∈ S ∧ (i : ℕ) < (j : ℕ) + 1) =
      if j ∈ S then insert j (Finset.univ.filter fun i : Fin n ↦ i ∈ S ∧ (i : ℕ) < (j : ℕ))
      else Finset.univ.filter fun i : Fin n ↦ i ∈ S ∧ (i : ℕ) < (j : ℕ) := by
  split_ifs with hj
  · ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hiS, hilt⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hilt) with heq | hlt
      · left; exact Fin.ext heq
      · right; exact ⟨hiS, hlt⟩
    · rintro (rfl | ⟨hiS, hlt⟩)
      · exact ⟨hj, Nat.lt_succ_self _⟩
      · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
  · ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hiS, hilt⟩ ↦ ⟨hiS, ?_⟩, fun ⟨hiS, hlt⟩ ↦ ⟨hiS, Nat.lt_succ_of_lt hlt⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hilt) with heq | hlt
    · exfalso; exact hj (Fin.ext heq ▸ hiS)
    · exact hlt

private lemma ofInitialAndTransitions_zero {n : ℕ} (b₀ : Bool) (S : Finset (Fin n)) :
    ofInitialAndTransitions b₀ S 0 = b₀ := by
  simp [ofInitialAndTransitions]

private lemma ofInitialAndTransitions_step {n : ℕ} (b₀ : Bool) (S : Finset (Fin n)) (j : Fin n) :
    (ofInitialAndTransitions b₀ S j.castSucc ≠ ofInitialAndTransitions b₀ S j.succ) ↔
      j ∈ S := by
  unfold ofInitialAndTransitions
  rw [Fin.val_castSucc, Fin.val_succ, filter_lt_succ_eq]
  set T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ∈ S ∧ (i : ℕ) < (j : ℕ)
  have hjT : j ∉ T := by simp [T]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, card_insert_of_notMem hjT, Nat.odd_add_one, iff_true]
    by_cases ho : Odd #T <;> cases b₀ <;> simp [ho]
  · simp [hj]

private def binaryWordTransitionsEquiv (n : ℕ) :
    (Fin (n + 1) → Bool) ≃ Bool × Finset (Fin n) where
  toFun w := (w 0, Finset.univ.filter fun j : Fin n ↦ w j.castSucc ≠ w j.succ)
  invFun p := ofInitialAndTransitions p.1 p.2
  left_inv w := by
    dsimp only
    funext k
    induction k using Fin.induction with
    | zero => exact ofInitialAndTransitions_zero _ _
    | succ j ih =>
      have hstep := ofInitialAndTransitions_step (w 0)
        (Finset.univ.filter fun i : Fin n ↦ w i.castSucc ≠ w i.succ) j
      rw [mem_filter] at hstep
      simp only [mem_univ, true_and] at hstep
      rw [ih] at hstep
      set u := ofInitialAndTransitions (w 0)
        (Finset.univ.filter fun i : Fin n ↦ w i.castSucc ≠ w i.succ) j.succ
      cases hw0 : w j.castSucc <;> cases hw1 : w j.succ <;> cases hu : u <;> simp_all
  right_inv := by
    rintro ⟨b₀, S⟩
    ext1
    · exact ofInitialAndTransitions_zero b₀ S
    · ext j
      rw [mem_filter]
      simp only [mem_univ, true_and]
      exact ofInitialAndTransitions_step b₀ S j

private lemma compositionAsSetEquiv_runCompositionAsSet {n : ℕ} (w : Fin (n + 1) → Bool) :
    compositionAsSetEquiv (n + 1) (runCompositionAsSet w) =
      Finset.univ.filter fun j : Fin n ↦ w j.castSucc ≠ w j.succ := by
  ext j
  simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.mem_toFinset, Set.mem_ofPred_eq,
    mem_filter, mem_univ, true_and]
  have h0 : 0 < 1 + (j : ℕ) := by omega
  have hlast : 1 + (j : ℕ) ≤ n := by omega
  rw [mem_runCompositionAsSet_boundaries_iff_interior w h0 hlast]
  have hj1 : (⟨1 + (j : ℕ) - 1, by omega⟩ : Fin (n + 1)) = j.castSucc := by
    ext; simp
  have hj2 : (⟨1 + (j : ℕ), by omega⟩ : Fin (n + 1)) = j.succ := by
    ext; simp [add_comm]
  rw [hj1, hj2]

/-- Canonical bijection between binary compact truth tables `Fin (n + 1) → Bool` and pairs
`(b₀, c) : Bool × Composition (n + 1)` consisting of the initial bit `w 0` and the run-length
composition `runComposition w`. -/
def runCompositionEquiv (n : ℕ) :
    (Fin (n + 1) → Bool) ≃ Bool × _root_.Composition (n + 1) :=
  (binaryWordTransitionsEquiv n).trans <|
    Equiv.prodCongr (Equiv.refl Bool) <|
      (compositionAsSetEquiv (n + 1)).symm.trans (compositionEquiv (n + 1)).symm

/-- The first component of `runCompositionEquiv n w` is `w 0`. -/
@[simp]
theorem runCompositionEquiv_fst {n : ℕ} (w : Fin (n + 1) → Bool) :
    (runCompositionEquiv n w).1 = w 0 := by
  rfl

/-- The second component of `runCompositionEquiv n w` is `runComposition w`. -/
@[simp]
theorem runCompositionEquiv_snd {n : ℕ} (w : Fin (n + 1) → Bool) :
    (runCompositionEquiv n w).2 = runComposition w := by
  change (compositionEquiv (n + 1)).symm
      ((compositionAsSetEquiv (n + 1)).symm
        (Finset.univ.filter fun j : Fin n ↦ w j.castSucc ≠ w j.succ)) =
    (runCompositionAsSet w).toComposition
  change ((compositionAsSetEquiv (n + 1)).symm
      (Finset.univ.filter fun j : Fin n ↦ w j.castSucc ≠ w j.succ)).toComposition =
    (runCompositionAsSet w).toComposition
  congr 1
  apply (compositionAsSetEquiv (n + 1)).injective
  rw [Equiv.apply_symm_apply, compositionAsSetEquiv_runCompositionAsSet]

/-- Negating every entry of `w` preserves its run-length composition. -/
@[simp]
theorem runComposition_not {n : ℕ} (w : Fin (n + 1) → Bool) :
    runComposition (fun k ↦ !w k) = runComposition w := by
  unfold runComposition runCompositionAsSet
  congr 2
  ext b
  rw [mem_filter, mem_filter]
  suffices isRunBoundary (fun k ↦ !w k) b = isRunBoundary w b by rw [this]
  unfold isRunBoundary
  split_ifs <;> simp

private lemma one_mem_blocks_compositionAsSet_iff {n : ℕ} (c : CompositionAsSet (n + 1)) :
    1 ∈ c.blocks ↔
      ∃ k : Fin (n + 1), k.castSucc ∈ c.boundaries ∧ k.succ ∈ c.boundaries := by
  rw [CompositionAsSet.blocks, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    unfold CompositionAsSet.blocksFun at hi
    have hlt : (c.boundary ⟨i.val, c.lt_length' i⟩ : ℕ) <
        (c.boundary ⟨i.val + 1, c.lt_length i⟩ : ℕ) :=
      c.boundary.strictMono (Nat.lt_succ_self i.val)
    have hle : (c.boundary ⟨i.val + 1, c.lt_length i⟩ : ℕ) ≤ n + 1 :=
      Nat.le_of_lt_succ (c.boundary ⟨i.val + 1, c.lt_length i⟩).isLt
    let k : Fin (n + 1) := ⟨(c.boundary ⟨i.val, c.lt_length' i⟩ : ℕ), by omega⟩
    refine ⟨k, ?_, ?_⟩
    · have hmem : c.boundary ⟨i.val, c.lt_length' i⟩ ∈ c.boundaries :=
        Finset.orderEmbOfFin_mem c.boundaries rfl ⟨i.val, c.lt_length' i⟩
      have hcast : k.castSucc = c.boundary ⟨i.val, c.lt_length' i⟩ := by
        ext; rfl
      rwa [hcast]
    · have hmem : c.boundary ⟨i.val + 1, c.lt_length i⟩ ∈ c.boundaries :=
        Finset.orderEmbOfFin_mem c.boundaries rfl ⟨i.val + 1, c.lt_length i⟩
      have hsucc : k.succ = c.boundary ⟨i.val + 1, c.lt_length i⟩ := by
        ext
        simp [k]
        omega
      rwa [hsucc]
  · rintro ⟨k, hk0, hk1⟩
    let iso := c.boundaries.orderIsoOfFin rfl
    obtain ⟨a, ha⟩ := iso.surjective ⟨k.castSucc, hk0⟩
    obtain ⟨b, hb⟩ := iso.surjective ⟨k.succ, hk1⟩
    have ha_val : c.boundary a = k.castSucc := congrArg Subtype.val ha
    have hb_val : c.boundary b = k.succ := congrArg Subtype.val hb
    have hab : a < b := by
      by_contra hge
      have hle : c.boundary b ≤ c.boundary a := c.boundary.monotone (not_lt.mp hge)
      rw [ha_val, hb_val] at hle
      exact absurd hle (not_le.mpr Fin.castSucc_lt_succ)
    have hb_lt : b.val < c.boundaries.card := b.isLt
    have hcard_eq : c.boundaries.card = c.length + 1 := c.card_boundaries_eq_succ_length
    have hab_nat : a.val < b.val := hab
    have halen : a.val < c.length := by omega
    let ia : Fin c.length := ⟨a.val, halen⟩
    refine ⟨ia, ?_⟩
    unfold CompositionAsSet.blocksFun
    have ha1_le : (⟨ia.val + 1, c.lt_length ia⟩ : Fin c.boundaries.card) ≤ b :=
      Nat.succ_le_of_lt hab_nat
    have hmono1 : (c.boundary ⟨ia.val, c.lt_length' ia⟩ : ℕ) <
        (c.boundary ⟨ia.val + 1, c.lt_length ia⟩ : ℕ) :=
      c.boundary.strictMono (Nat.lt_succ_self ia.val)
    have hmono2 : (c.boundary ⟨ia.val + 1, c.lt_length ia⟩ : ℕ) ≤
        (c.boundary b : ℕ) :=
      c.boundary.monotone ha1_le
    have ha_nat : (c.boundary ⟨ia.val, c.lt_length' ia⟩ : ℕ) = (k : ℕ) := by
      have ha_eq : c.boundary ⟨ia.val, c.lt_length' ia⟩ = c.boundary a := rfl
      rw [ha_eq, ha_val, Fin.val_castSucc]
    have hb_nat : (c.boundary b : ℕ) = (k : ℕ) + 1 := by
      rw [hb_val, Fin.val_succ]
    omega

/-- **Isolated-entry characterization of `1` in `runComposition w`**: the run-length composition of
`w : Fin (n + 1) → Bool` has `1` among its blocks iff there exists an index `k : Fin (n + 1)`
whose value differs from every adjacent index in `Fin (n + 1)`. -/
theorem mem_one_runComposition_iff_exists_isolated {n : ℕ} (w : Fin (n + 1) → Bool) :
    1 ∈ (runComposition w).blocks ↔
      ∃ k : Fin (n + 1),
        (∀ h : 0 < (k : ℕ), w ⟨(k : ℕ) - 1, by omega⟩ ≠ w k) ∧
        (∀ h : (k : ℕ) < n, w ⟨(k : ℕ) + 1, by omega⟩ ≠ w k) := by
  rw [runComposition, CompositionAsSet.toComposition_blocks, one_mem_blocks_compositionAsSet_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · by_cases hk0 : (k : ℕ) = 0
    · have hcast : k.castSucc = 0 := Fin.ext hk0
      simp [hcast, hk0, (runCompositionAsSet w).zero_mem]
    · have hpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk0
      have hle : (k.castSucc : ℕ) ≤ n := by simp; omega
      rw [mem_runCompositionAsSet_boundaries_iff_interior w hpos hle]
      simp [hpos]
  · by_cases hkn : (k : ℕ) = n
    · have hsucc : k.succ = Fin.last (n + 1) := by
        ext; simp [hkn]
      simp [hsucc, hkn, (runCompositionAsSet w).getLast_mem]
    · have hlt : (k : ℕ) < n := by omega
      have hpos : 0 < (k.succ : ℕ) := by simp
      have hle : (k.succ : ℕ) ≤ n := by simp; omega
      rw [mem_runCompositionAsSet_boundaries_iff_interior w hpos hle]
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      exact ⟨fun h _ ↦ h.symm, fun h ↦ (h hlt).symm⟩

/-- **Exact count of binary tables of length `n + 1` whose run-length composition avoids `1`**:
there are `2 * Nat.fib n` such tables, and `2 ^ (n + 1) - 2 * Nat.fib n` tables whose smallest
run-length summand is `1`. -/
theorem card_filter_avoidsOne_runComposition (n : ℕ) :
    #(Finset.univ.filter fun w : Fin (n + 1) → Bool ↦
      Composition.AvoidsOne (runComposition w)) = 2 * Nat.fib n := by
  rw [← countCompositionsWithoutOne_succ n, countCompositionsWithoutOne_eq_card_subtype,
    ← Fintype.card_subtype]
  have hequiv : {w : Fin (n + 1) → Bool // Composition.AvoidsOne (runComposition w)} ≃
      Bool × {c : _root_.Composition (n + 1) // Composition.AvoidsOne c} :=
    { toFun := fun w ↦ (w.val 0, ⟨runComposition w.val, w.property⟩)
      invFun := fun p ↦ ⟨(runCompositionEquiv n).symm (p.1, p.2.val), by
        have hsnd := runCompositionEquiv_snd ((runCompositionEquiv n).symm (p.1, p.2.val))
        rw [Equiv.apply_symm_apply] at hsnd
        exact hsnd ▸ p.2.property⟩
      left_inv := fun w ↦ by
        ext1
        have hpair : runCompositionEquiv n w.val = (w.val 0, runComposition w.val) :=
          Prod.ext (runCompositionEquiv_fst w.val) (runCompositionEquiv_snd w.val)
        exact (Equiv.symm_apply_eq (runCompositionEquiv n)).mpr hpair.symm
      right_inv := fun p ↦ by
        rcases p with ⟨b, ⟨c, hc⟩⟩
        have hfst := runCompositionEquiv_fst ((runCompositionEquiv n).symm (b, c))
        have hsnd := runCompositionEquiv_snd ((runCompositionEquiv n).symm (b, c))
        rw [Equiv.apply_symm_apply] at hfst hsnd
        exact Prod.ext hfst.symm (Subtype.ext hsnd.symm) }
  rw [Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_bool]

/-- Number of binary tables `Fin (n + 1) → Bool` whose run-length composition has minimum summand
equal to `1`. -/
theorem card_filter_minPart_runComposition_eq_one (n : ℕ) :
    #(Finset.univ.filter fun w : Fin (n + 1) → Bool ↦
      Composition.minPart (runComposition w) = 1) =
      2 ^ (n + 1) - 2 * Nat.fib n := by
  have hsplit := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1) → Bool)))
    (fun w : Fin (n + 1) → Bool ↦ Composition.AvoidsOne (runComposition w))
  have hcard : #(Finset.univ : Finset (Fin (n + 1) → Bool)) = 2 ^ (n + 1) := by
    simp
  have hnot : (Finset.univ.filter fun w : Fin (n + 1) → Bool ↦
      ¬ Composition.AvoidsOne (runComposition w)) =
      (Finset.univ.filter fun w : Fin (n + 1) → Bool ↦
        Composition.minPart (runComposition w) = 1) := by
    ext w
    simp [Composition.minPart_eq_one_iff_not_avoidsOne]
  rw [← hnot]
  rw [card_filter_avoidsOne_runComposition n, hcard] at hsplit
  omega

-- Private non-degeneracy sanity check for `n = 3` (16 tables: 4 avoiding `1`, 12 with a `1`).
example : #(Finset.univ.filter fun w : Fin 4 → Bool ↦
    Composition.minPart (runComposition w) = 1) = 12 := by
  rw [card_filter_minPart_runComposition_eq_one 3]
  decide

end Enumerative

end PaperLib
