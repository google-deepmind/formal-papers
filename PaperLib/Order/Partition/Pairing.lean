module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Order.Partition.Pairing

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pair-Partition Removal, Insertion, and Double-Factorial Enumeration

Combinatorics of finite pair partitions (`Finpartition.IsPairing`, where every block has
cardinality `2`): odd-cardinality obstruction and nontrivial `Fin 2` witnesses, the pair-removal
(`Finpartition.erasePair`) and pair-insertion (`Finpartition.insertPair`) operations, the canonical
bijection `Finpartition.erasePairEquiv` isolating a prescribed pair block `{x, y}`, unique partner
extraction, the step recurrence for multiplicative block weights (Wick expansion step), and the
exact double-factorial enumeration `(#s - 1)‼` when `#s` is even.

## Main declarations

- `Finpartition.not_isPairing_of_not_even`: odd-cardinality obstruction to `Finpartition.IsPairing`.
- `Finpartition.exists_isPairing_fin_two`, `Finpartition.exists_not_isPairing_fin_two`: positive
  and negative witnesses on `Fin 2`.
- `Finpartition.sup_parts_erase_pair`, `Finpartition.erasePair`, `Finpartition.erasePair_def`,
  `Finpartition.erasePair_parts`, `Finpartition.IsPairing.erasePair`: removal of a pair block
  `{x, y} ∈ P.parts`.
- `Finpartition.disjoint_erase_erase_pair`, `Finpartition.sup_erase_erase_pair`,
  `Finpartition.insertPair`, `Finpartition.insertPair_def`, `Finpartition.insertPair_parts`,
  `Finpartition.mem_insertPair_parts`, `Finpartition.IsPairing.insertPair`: extension of a
  partition of `(s.erase x).erase y` by `{x, y}`.
- `Finpartition.insertPair_erasePair`, `Finpartition.erasePair_insertPair`,
  `Finpartition.erasePairEquiv`, `Finpartition.erasePairEquiv_apply`,
  `Finpartition.erasePairEquiv_symm_apply`: mutual inverses and bundled equivalence on pairings.
- `Finpartition.IsPairing.exists_partner`, `Finpartition.IsPairing.existsUnique_partner`: existence
  and uniqueness of the partner `y ∈ s.erase x` with `{x, y} ∈ P.parts`.
- `Finpartition.sum_filter_isPairing_and_mem_parts`,
  `Finpartition.sum_filter_isPairing_eq_sum_erase`,
  `Finpartition.card_filter_isPairing_and_mem_parts`,
  `Finpartition.card_filter_isPairing_eq_sum_erase`: weighted product and cardinality recurrences.
- `Finpartition.card_filter_isPairing`, `Finpartition.card_subtype_isPairing`,
  `Finpartition.card_filter_isPairing_univ`, `Finpartition.card_filter_isPairing_fin`:
  double-factorial `(n - 1)‼` formulas for the number of pairings.
- `Finpartition.card_filter_isPairing_fin_four`, `Finpartition.exists_isPairing_fin_four`,
  `Finpartition.card_filter_isPairing_fin_three`, `Finpartition.forall_not_isPairing_fin_three`:
  nontrivial positive (`Fin 4`, `3` pairings) and negative (`Fin 3`, `0` pairings) witnesses.
-/

public section

open Finset
open scoped Nat

namespace Finpartition

section Witnesses

/-- Concrete witness on `Fin 2` exhibiting a finite partition satisfying
`Finpartition.IsPairing`. -/
theorem exists_isPairing_fin_two :
    ∃ P : Finpartition (univ : Finset (Fin 2)), P.IsPairing := by
  refine ⟨indiscrete (univ_nonempty (α := Fin 2)).ne_empty, isPairing_iff.mpr ?_⟩
  intro B hB
  rw [indiscrete_parts, mem_singleton] at hB
  simp [hB]

/-- Concrete witness on `Fin 2` exhibiting a finite partition not satisfying
`Finpartition.IsPairing`. -/
theorem exists_not_isPairing_fin_two :
    ∃ P : Finpartition (univ : Finset (Fin 2)), ¬ P.IsPairing := by
  refine ⟨⊥, fun hP ↦ ?_⟩
  have h0 : ({0} : Finset (Fin 2)) ∈ (⊥ : Finpartition (univ : Finset (Fin 2))).parts :=
    mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩
  have hcard := isPairing_iff.mp hP {0} h0
  simp at hcard

end Witnesses

section PairCombinatorics

variable {α : Type*} [DecidableEq α]

/-- If `#s` is not even, then no finite partition of `s` is a pairing. -/
theorem not_isPairing_of_not_even {s : Finset α} {P : Finpartition s} (hs : ¬ Even #s) :
    ¬ P.IsPairing :=
  fun hP ↦ hs hP.even_card

/-- Removing a block `{x, y} ∈ P.parts` from `P : Finpartition s` leaves parts whose union is
`(s.erase x).erase y`. -/
theorem sup_parts_erase_pair {s : Finset α} (P : Finpartition s) {x y : α}
    (hxy : {x, y} ∈ P.parts) :
    (P.parts.erase {x, y}).sup id = (s.erase x).erase y := by
  ext z
  simp only [mem_sup, mem_erase, id_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, ⟨hBne, hB⟩, hzB⟩
    have hzxy : z ∉ ({x, y} : Finset α) := disjoint_left.1 (P.disjoint hB hxy hBne) hzB
    simp only [mem_insert, mem_singleton, not_or] at hzxy
    exact ⟨hzxy.2, hzxy.1, P.le hB hzB⟩
  · rintro ⟨hzy, hzx, hzs⟩
    obtain ⟨B, hB, hzB⟩ := P.exists_mem hzs
    refine ⟨B, ⟨?_, hB⟩, hzB⟩
    rintro rfl
    simp [hzx, hzy] at hzB

/-- Removing a block `{x, y} ∈ P.parts` from `P : Finpartition s` yields a finite partition of
`(s.erase x).erase y`. -/
def erasePair {s : Finset α} (P : Finpartition s) {x y : α} (hxy : {x, y} ∈ P.parts) :
    Finpartition ((s.erase x).erase y) :=
  P.ofSubset (erase_subset {x, y} P.parts) (P.sup_parts_erase_pair hxy)

/-- Definitional formula for `Finpartition.erasePair` via `Finpartition.ofSubset`. -/
theorem erasePair_def {s : Finset α} (P : Finpartition s) {x y : α} (hxy : {x, y} ∈ P.parts) :
    P.erasePair hxy = P.ofSubset (erase_subset {x, y} P.parts) (P.sup_parts_erase_pair hxy) := by
  rfl

/-- The parts of `P.erasePair hxy` are `P.parts.erase {x, y}`. -/
@[simp, grind =]
theorem erasePair_parts {s : Finset α} (P : Finpartition s) {x y : α} (hxy : {x, y} ∈ P.parts) :
    (P.erasePair hxy).parts = P.parts.erase {x, y} := by
  rfl

/-- Removing a block `{x, y} ∈ P.parts` from a pairing `P` yields a pairing of
`(s.erase x).erase y`. -/
theorem IsPairing.erasePair {s : Finset α} {P : Finpartition s} (hP : P.IsPairing)
    {x y : α} (hxy : {x, y} ∈ P.parts) :
    (P.erasePair hxy).IsPairing := by
  rw [isPairing_iff]
  intro B hB
  rw [erasePair_parts] at hB
  exact isPairing_iff.mp hP B (mem_of_mem_erase hB)

/-- For any finset `s` and elements `x, y : α`, `(s.erase x).erase y` is disjoint from `{x, y}`. -/
theorem disjoint_erase_erase_pair (s : Finset α) (x y : α) :
    Disjoint ((s.erase x).erase y) {x, y} := by
  rw [disjoint_iff_ne]
  intro a ha b hb
  simp only [mem_erase] at ha
  rcases mem_insert.1 hb with rfl | hb
  · exact ha.2.1
  · exact mem_singleton.1 hb ▸ ha.1

/-- For `x ∈ s` and `y ∈ s.erase x`, the union `(s.erase x).erase y ⊔ {x, y}` recovers `s`. -/
theorem sup_erase_erase_pair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x) :
    (s.erase x).erase y ⊔ {x, y} = s := by
  ext z
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  have hys : y ∈ s := mem_of_mem_erase hy
  refine ⟨by rintro (⟨_, _, hzs⟩ | rfl | rfl) <;> assumption, fun hzs ↦ ?_⟩
  by_cases hzx : z = x
  · exact Or.inr (Or.inl hzx)
  · by_cases hzy : z = y
    · exact Or.inr (Or.inr hzy)
    · exact Or.inl ⟨hzy, hzx, hzs⟩

/-- Extending a finite partition `Q` of `(s.erase x).erase y` by `{x, y}` for `x ∈ s` and
`y ∈ s.erase x` yields a finite partition of `s`. -/
def insertPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) : Finpartition s :=
  Q.extend (insert_nonempty x {y}).ne_empty (disjoint_erase_erase_pair s x y)
    (sup_erase_erase_pair hx hy)

/-- Definitional formula for `Finpartition.insertPair` via `Finpartition.extend`. -/
theorem insertPair_def {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) :
    insertPair hx hy Q =
      Q.extend (insert_nonempty x {y}).ne_empty (disjoint_erase_erase_pair s x y)
        (sup_erase_erase_pair hx hy) := by
  rfl

/-- The parts of `insertPair hx hy Q` are `insert {x, y} Q.parts`. -/
@[simp, grind =]
theorem insertPair_parts {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) :
    (insertPair hx hy Q).parts = insert {x, y} Q.parts :=
  Q.extend_parts _ _ _

/-- The adjoined pair `{x, y}` belongs to `(insertPair hx hy Q).parts`. -/
theorem mem_insertPair_parts {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) :
    {x, y} ∈ (insertPair hx hy Q).parts := by
  rw [insertPair_parts]
  exact mem_insert_self _ _

/-- Adjoining `{x, y}` for `x ∈ s` and `y ∈ s.erase x` to a pairing `Q` of `(s.erase x).erase y`
yields a pairing of `s`. -/
theorem IsPairing.insertPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    {Q : Finpartition ((s.erase x).erase y)} (hQ : Q.IsPairing) :
    (Finpartition.insertPair hx hy Q).IsPairing := by
  rw [isPairing_iff]
  intro B hB
  rw [insertPair_parts] at hB
  rcases mem_insert.1 hB with rfl | hB
  · exact card_pair (mem_erase.1 hy).1.symm
  · exact isPairing_iff.mp hQ B hB

/-- Reinserting `{x, y}` after erasing `{x, y} ∈ P.parts` recovers `P`. -/
theorem insertPair_erasePair {s : Finset α} (P : Finpartition s) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s.erase x) (hxy : {x, y} ∈ P.parts) :
    insertPair hx hy (P.erasePair hxy) = P := by
  ext B
  simp only [insertPair_parts, erasePair_parts, mem_insert, mem_erase]
  exact ⟨by rintro (rfl | ⟨_, h⟩) <;> assumption, fun h ↦ by
    rcases eq_or_ne B {x, y} with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, h⟩⟩

/-- Erasing `{x, y}` after adjoining `{x, y}` to `Q` recovers `Q`. -/
theorem erasePair_insertPair {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) :
    (insertPair hx hy Q).erasePair (mem_insertPair_parts hx hy Q) = Q := by
  ext B
  simp only [erasePair_parts, insertPair_parts, mem_erase, mem_insert]
  refine ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨?_, Or.inr h⟩⟩
  rintro rfl
  have hxmem : x ∈ (s.erase x).erase y := Q.le h (mem_insert_self x {y})
  simp at hxmem

/-- Equivalence between pairings of `s` containing the block `{x, y}` and pairings of
`(s.erase x).erase y`, given by `Finpartition.erasePair` and `Finpartition.insertPair`. -/
def erasePairEquiv {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x) :
    {P : Finpartition s // P.IsPairing ∧ {x, y} ∈ P.parts} ≃
      {Q : Finpartition ((s.erase x).erase y) // Q.IsPairing} where
  toFun P := ⟨P.val.erasePair P.property.2, P.property.1.erasePair P.property.2⟩
  invFun Q := ⟨insertPair hx hy Q.val, Q.property.insertPair hx hy,
    mem_insertPair_parts hx hy Q.val⟩
  left_inv P := Subtype.ext (insertPair_erasePair P.val hx hy P.property.2)
  right_inv Q := Subtype.ext (erasePair_insertPair hx hy Q.val)

/-- Forward evaluation of `Finpartition.erasePairEquiv` via `Finpartition.erasePair`. -/
@[simp, grind =]
theorem erasePairEquiv_apply {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (P : {P : Finpartition s // P.IsPairing ∧ {x, y} ∈ P.parts}) :
    (erasePairEquiv hx hy P).val = P.val.erasePair P.property.2 := by
  rfl

/-- Inverse evaluation of `Finpartition.erasePairEquiv` via `Finpartition.insertPair`. -/
@[simp, grind =]
theorem erasePairEquiv_symm_apply {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : {Q : Finpartition ((s.erase x).erase y) // Q.IsPairing}) :
    ((erasePairEquiv hx hy).symm Q).val = insertPair hx hy Q.val := by
  rfl

/-- For any `x ∈ s`, a pairing `P` of `s` has a partner `y ∈ s.erase x` such that
`{x, y} ∈ P.parts`. -/
theorem IsPairing.exists_partner {s : Finset α} {P : Finpartition s}
    (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    ∃ y ∈ s.erase x, {x, y} ∈ P.parts := by
  have hpart : P.part x ∈ P.parts := P.part_mem.2 hx
  have hxp : x ∈ P.part x := P.mem_part hx
  have herase : #((P.part x).erase x) = 1 := by
    rw [card_erase_of_mem hxp, isPairing_iff.mp hP (P.part x) hpart]
  obtain ⟨y, hy⟩ := card_eq_one.1 herase
  have hy_mem : y ∈ (P.part x).erase x := by
    rw [hy]
    exact mem_singleton_self y
  refine ⟨y, mem_erase.2 ⟨(mem_erase.1 hy_mem).1, P.le hpart (mem_erase.1 hy_mem).2⟩, ?_⟩
  have h_eq : P.part x = {x, y} := by
    rw [← insert_erase hxp, hy]
  rwa [← h_eq]

/-- For any `x ∈ s`, a pairing `P` of `s` has a unique partner `y ∈ s.erase x` such that
`{x, y} ∈ P.parts`. -/
theorem IsPairing.existsUnique_partner {s : Finset α} {P : Finpartition s}
    (hP : P.IsPairing) {x : α} (hx : x ∈ s) :
    ∃! y, y ∈ s.erase x ∧ {x, y} ∈ P.parts := by
  obtain ⟨y, hy, hxy⟩ := hP.exists_partner hx
  refine ⟨y, ⟨hy, hxy⟩, fun y' ⟨hy', hxy'⟩ ↦ ?_⟩
  have heq : ({x, y'} : Finset α) = {x, y} :=
    P.eq_of_mem_parts hxy' hxy (mem_insert_self x {y'}) (mem_insert_self x {y})
  have hy'_mem : y' ∈ ({x, y} : Finset α) := heq ▸ mem_insert_of_mem (mem_singleton_self y')
  rcases mem_insert.1 hy'_mem with rfl | hy'_eq
  · exact ((mem_erase.1 hy').1 rfl).elim
  · exact mem_singleton.1 hy'_eq

/-- For fixed `x ∈ s` and `y ∈ s.erase x`, summing `∏ B ∈ P.parts, g B` over pairings `P` of `s`
containing `{x, y}` factors out `g {x, y}` times the sum over pairings of `(s.erase x).erase y`. -/
theorem sum_filter_isPairing_and_mem_parts {R : Type*} [CommSemiring R]
    {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x) (g : Finset α → R) :
    (∑ P ∈ univ.filter (fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts),
        ∏ B ∈ P.parts, g B) =
      g {x, y} *
        ∑ Q ∈ univ.filter (fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, g B := by
  rw [mul_sum]
  refine sum_bij (fun P hP ↦ P.erasePair (mem_filter.mp hP).2.2) ?_ ?_ ?_ ?_
  · exact fun P hP ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hP).2.1.erasePair
      (mem_filter.1 hP).2.2⟩
  · intro P₁ hP₁ P₂ hP₂ h
    rw [← insertPair_erasePair P₁ hx hy (mem_filter.1 hP₁).2.2,
      ← insertPair_erasePair P₂ hx hy (mem_filter.1 hP₂).2.2, h]
  · exact fun Q hQ ↦ ⟨insertPair hx hy Q,
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hQ).2.insertPair hx hy,
        mem_insertPair_parts hx hy Q⟩,
      erasePair_insertPair hx hy Q⟩
  · intro P hP
    simp only [erasePair_parts]
    exact (prod_erase_mul _ _ (mem_filter.1 hP).2.2).symm.trans (mul_comm _ _)

/-- Step recurrence for the sum of `∏ B ∈ P.parts, g B` over pairings `P` of `s` obtained by
isolating the partner of a fixed element `x ∈ s`. -/
theorem sum_filter_isPairing_eq_sum_erase {R : Type*} [CommSemiring R]
    {s : Finset α} {x : α} (hx : x ∈ s) (g : Finset α → R) :
    (∑ P ∈ univ.filter (fun P : Finpartition s ↦ P.IsPairing), ∏ B ∈ P.parts, g B) =
      ∑ y ∈ s.erase x,
        g {x, y} *
          ∑ Q ∈ univ.filter (fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing),
            ∏ B ∈ Q.parts, g B := by
  have hbiUnion : (univ.filter fun P : Finpartition s ↦ P.IsPairing) =
      (s.erase x).biUnion (fun y ↦
        univ.filter fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts) := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hP ↦ let ⟨y, hy, hxy⟩ := hP.exists_partner hx; ⟨y, hy, hP, hxy⟩,
      fun ⟨_, _, hP, _⟩ ↦ hP⟩
  rw [hbiUnion, sum_biUnion]
  · exact sum_congr rfl fun y hy ↦ sum_filter_isPairing_and_mem_parts hx hy g
  · intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, disjoint_left]
    intro P hP₁ hP₂
    exact hne (((mem_filter.1 hP₁).2.1.existsUnique_partner hx).unique
      ⟨hy₁, (mem_filter.1 hP₁).2.2⟩ ⟨hy₂, (mem_filter.1 hP₂).2.2⟩)

/-- For fixed `x ∈ s` and `y ∈ s.erase x`, the number of pairings of `s` containing `{x, y}` equals
the number of pairings of `(s.erase x).erase y`. -/
theorem card_filter_isPairing_and_mem_parts {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s.erase x) :
    #(univ.filter fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts) =
      #(univ.filter fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing) := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (erasePairEquiv hx hy)

/-- Step recurrence for the number of pairings of `s` when removing a fixed element `x ∈ s`. -/
theorem card_filter_isPairing_eq_sum_erase {s : Finset α} {x : α} (hx : x ∈ s) :
    #(univ.filter fun P : Finpartition s ↦ P.IsPairing) =
      ∑ y ∈ s.erase x,
        #(univ.filter fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing) := by
  simpa only [prod_const_one, one_mul, sum_const, nsmul_one, Nat.cast_id] using
    sum_filter_isPairing_eq_sum_erase hx (fun _ ↦ (1 : ℕ))

private lemma card_filter_isPairing_of_card_eq :
    ∀ (n : ℕ) (s : Finset α), #s = n →
      #(univ.filter fun P : Finpartition s ↦ P.IsPairing) =
        if Even n then (n - 1)‼ else 0
  | 0, s, hs => by
    obtain rfl : s = ∅ := card_eq_zero.1 hs
    have huniq : (univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
        {Finpartition.empty (Finset α)} := by
      ext P
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have hP : P = Finpartition.empty (Finset α) := by
        ext B
        simp [parts_eq_empty_iff.mpr rfl]
      subst hP
      simp [isPairing_iff]
    rw [huniq]
    simp
  | 1, s, hs => by
    have hnot : ¬ Even 1 := Nat.not_even_one
    simp only [hnot, ↓reduceIte, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left]
    exact fun P ↦ not_isPairing_of_not_even (hs ▸ hnot)
  | n + 2, s, hs => by
    have hne : s.Nonempty := card_pos.1 (by omega)
    let x := hne.choose
    have hx : x ∈ s := hne.choose_spec
    rw [card_filter_isPairing_eq_sum_erase hx]
    have hcard_erase : #(s.erase x) = n + 1 := by
      rw [card_erase_of_mem hx, hs]
      omega
    rw [sum_const_nat fun y hy ↦ card_filter_isPairing_of_card_eq n _
      (by rw [card_erase_of_mem hy, hcard_erase]; omega), hcard_erase]
    have heven : Even (n + 2) ↔ Even n := by
      rw [Nat.even_add]
      simp
    simp only [heven]
    split_ifs with hn
    · exact (Nat.doubleFactorial_add_one n).symm
    · exact Nat.mul_zero (n + 1)

/-- The number of pairings of a finset `s` equals `(#s - 1)‼` when `#s` is even and `0`
otherwise. -/
theorem card_filter_isPairing (s : Finset α) :
    #(univ.filter fun P : Finpartition s ↦ P.IsPairing) =
      if Even #s then (#s - 1)‼ else 0 :=
  card_filter_isPairing_of_card_eq #s s rfl

/-- The cardinality of the subtype `{P : Finpartition s // P.IsPairing}` equals `(#s - 1)‼` when
`#s` is even and `0` otherwise. -/
theorem card_subtype_isPairing (s : Finset α) :
    Fintype.card {P : Finpartition s // P.IsPairing} =
      if Even #s then (#s - 1)‼ else 0 := by
  rw [Fintype.card_subtype, card_filter_isPairing]

/-- For a finite type `α`, the number of pairings of `univ : Finset α` equals
`(Fintype.card α - 1)‼` when `Even (Fintype.card α)` and `0` otherwise. -/
theorem card_filter_isPairing_univ [Fintype α] :
    #(univ.filter fun P : Finpartition (univ : Finset α) ↦ P.IsPairing) =
      if Even (Fintype.card α) then (Fintype.card α - 1)‼ else 0 := by
  rw [card_filter_isPairing, card_univ]

end PairCombinatorics

/-- The number of pairings of `univ : Finset (Fin k)` equals `(k - 1)‼` when `Even k` and `0`
otherwise. -/
theorem card_filter_isPairing_fin (k : ℕ) :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin k)) ↦ P.IsPairing) =
      if Even k then (k - 1)‼ else 0 := by
  rw [card_filter_isPairing_univ, Fintype.card_fin]

/-- Concrete witness on `Fin 4`: there are exactly `3` pair partitions of `univ : Finset (Fin 4)`.
-/
theorem card_filter_isPairing_fin_four :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin 4)) ↦ P.IsPairing) = 3 := by
  rw [card_filter_isPairing_fin]
  decide

/-- Positive non-vacuity witness on `Fin 4`: there exists a pair partition of
`univ : Finset (Fin 4)`. -/
theorem exists_isPairing_fin_four :
    ∃ P : Finpartition (univ : Finset (Fin 4)), P.IsPairing := by
  have hne : (univ.filter fun P : Finpartition (univ : Finset (Fin 4)) ↦ P.IsPairing).Nonempty :=
    card_pos.mp (by rw [card_filter_isPairing_fin_four]; omega)
  obtain ⟨P, hP⟩ := hne
  exact ⟨P, (mem_filter.mp hP).2⟩

/-- Concrete witness on `Fin 3`: there are `0` pair partitions of `univ : Finset (Fin 3)`. -/
theorem card_filter_isPairing_fin_three :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin 3)) ↦ P.IsPairing) = 0 := by
  rw [card_filter_isPairing_fin]
  decide

/-- Negative witness on `Fin 3`: no finite partition of the odd-cardinality set
`univ : Finset (Fin 3)` is a pairing. -/
theorem forall_not_isPairing_fin_three :
    ∀ P : Finpartition (univ : Finset (Fin 3)), ¬ P.IsPairing :=
  fun _ ↦ not_isPairing_of_not_even (by decide)

end Finpartition
