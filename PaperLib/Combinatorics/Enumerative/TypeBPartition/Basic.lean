module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Type-$B$ Set Partitions and Stirling Numbers of the Second Kind

This module defines the canonical signed ground set $[\pm n] = \{\pm 1, \dots, \pm n\}$,
set partitions of Coxeter type $B$ (`Combinatorics.TypeBPartition n`, following Reiner,
Dowling, and Zaslavsky), zero blocks, non-zero blocks, canonical positive-minimum
representative blocks, and type-$B$ Stirling numbers of the second kind $S^B(n, k)$
(OEIS A085483) under standard Lean axioms.

## Main declarations

- `Combinatorics.TypeBPartition.signedRange`: the finite signed ground set
  $[\pm n] \subseteq \mathbb{Z}$.
- `Combinatorics.TypeBPartition.negBlock`: elementwise negation $-B$ on `Finset ℤ`.
- `Combinatorics.TypeBPartition`: a negation-invariant `Finpartition (signedRange n)` with at
  most one negation-invariant zero block.
- `Combinatorics.TypeBPartition.zeroBlockSet`, `Combinatorics.TypeBPartition.zeroBlock`,
  `Combinatorics.TypeBPartition.nonZeroBlocks`, `Combinatorics.TypeBPartition.IsRepBlock`,
  `Combinatorics.TypeBPartition.repBlocks`, `Combinatorics.TypeBPartition.numNonZeroBlocks`:
  block classification and representative non-zero block count.
- `Combinatorics.TypeBPartition.stirlingB`: the type-$B$ Stirling number of the second kind
  $S^B(n, k)$, defined as `#{P : TypeBPartition n | P.numNonZeroBlocks = k}`, with base cases
  and upper-triangular vanishing.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset

namespace Combinatorics

/-! ### Signed ground set $[\pm n]$ and negation on finite blocks -/

namespace TypeBPartition

/-- The canonical signed ground set $[\pm n] = \{\pm 1, \dots, \pm n\} \subseteq \mathbb{Z}$. -/
def signedRange (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0

lemma signedRange_def (n : ℕ) :
    signedRange n = (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 := by rfl

@[simp, grind =] lemma mem_signedRange_iff {n : ℕ} {x : ℤ} :
    x ∈ signedRange n ↔ x ≠ 0 ∧ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  simp [signedRange_def]

@[simp, grind =] lemma signedRange_zero : signedRange 0 = ∅ := by
  ext x
  simp only [mem_signedRange_iff, Nat.cast_zero, neg_zero, Finset.notMem_empty, iff_false]
  omega

lemma neg_mem_signedRange_iff {n : ℕ} {x : ℤ} :
    -x ∈ signedRange n ↔ x ∈ signedRange n := by
  simp only [mem_signedRange_iff]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

lemma signedRange_succ (n : ℕ) :
    signedRange (n + 1) =
      insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (signedRange n)) := by
  ext x
  simp only [mem_signedRange_iff, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
  omega

/-- Elementwise negation $-B = \{-x \mid x \in B\}$ of a finite subset $B \subseteq \mathbb{Z}$. -/
def negBlock (B : Finset ℤ) : Finset ℤ :=
  B.image Neg.neg

lemma negBlock_def (B : Finset ℤ) : negBlock B = B.image Neg.neg := by rfl

@[simp, grind =] lemma mem_negBlock_iff {B : Finset ℤ} {x : ℤ} :
    x ∈ negBlock B ↔ -x ∈ B := by
  simp only [negBlock_def, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro hx
    exact ⟨-x, hx, neg_neg x⟩

@[simp, grind =] lemma negBlock_negBlock (B : Finset ℤ) : negBlock (negBlock B) = B := by
  ext x
  simp

lemma negBlock_injective : Function.Injective negBlock := by
  intro A B h
  have h' := congrArg negBlock h
  rwa [negBlock_negBlock, negBlock_negBlock] at h'

@[simp, grind =] lemma negBlock_empty : negBlock ∅ = ∅ := by
  simp [negBlock_def]

@[simp, grind =] lemma negBlock_singleton (x : ℤ) : negBlock {x} = {-x} := by
  simp [negBlock_def]

@[simp, grind =] lemma negBlock_insert (x : ℤ) (B : Finset ℤ) :
    negBlock (insert x B) = insert (-x) (negBlock B) := by
  simp [negBlock_def]

@[simp, grind =] lemma negBlock_union (A B : Finset ℤ) :
    negBlock (A ∪ B) = negBlock A ∪ negBlock B := by
  simp [negBlock_def, Finset.image_union]

@[simp, grind =] lemma negBlock_inter (A B : Finset ℤ) :
    negBlock (A ∩ B) = negBlock A ∩ negBlock B := by
  ext x
  simp

@[simp, grind =] lemma negBlock_erase (B : Finset ℤ) (x : ℤ) :
    negBlock (B.erase x) = (negBlock B).erase (-x) := by
  ext y
  simp [neg_eq_iff_eq_neg]

@[simp, grind =] lemma card_negBlock (B : Finset ℤ) : #(negBlock B) = #B :=
  Finset.card_image_of_injective B neg_injective

@[simp, grind =] lemma negBlock_signedRange (n : ℕ) :
    negBlock (signedRange n) = signedRange n := by
  ext x
  rw [mem_negBlock_iff, neg_mem_signedRange_iff]

lemma negBlock_subset_signedRange_iff {n : ℕ} {B : Finset ℤ} :
    negBlock B ⊆ signedRange n ↔ B ⊆ signedRange n := by
  constructor
  · intro h x hx
    exact neg_mem_signedRange_iff.mp (h (mem_negBlock_iff.mpr (by rwa [neg_neg])))
  · intro h x hx
    exact neg_mem_signedRange_iff.mp (h (mem_negBlock_iff.mp hx))

end TypeBPartition

/-! ### Type-$B$ set partition carrier -/

/-- A set partition of $[n]$ of Coxeter type $B$ (a signed set partition of $[\pm n]$):
a `Finpartition` of `TypeBPartition.signedRange n` such that
1. whenever $B$ is a block, $-B$ is also a block;
2. there is at most one negation-invariant block $B = -B$ (the zero block). -/
@[ext]
structure TypeBPartition (n : ℕ) where
  /-- The underlying finite set partition of $[\pm n] = \{\pm 1, \dots, \pm n\}$. -/
  partition : Finpartition (TypeBPartition.signedRange n)
  /-- Negation invariance: if $B$ is a block, then $-B$ is also a block. -/
  neg_mem : ∀ {B}, B ∈ partition.parts → TypeBPartition.negBlock B ∈ partition.parts
  /-- Uniqueness of the zero block: at most one block satisfies $-B = B$. -/
  zero_unique : ∀ {B₁ B₂}, B₁ ∈ partition.parts → B₂ ∈ partition.parts →
    TypeBPartition.negBlock B₁ = B₁ → TypeBPartition.negBlock B₂ = B₂ → B₁ = B₂

namespace TypeBPartition

section BasicAPI

variable {n : ℕ}

/-- Decidable equality on `TypeBPartition n` inherited from `Finpartition`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (TypeBPartition n) :=
  fun P Q ↦ decidable_of_iff (P.partition = Q.partition)
    ⟨fun h ↦ TypeBPartition.ext h, fun h ↦ h ▸ rfl⟩

/-- Finite type structure on `TypeBPartition n` as a subtype of `Finpartition (signedRange n)`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (TypeBPartition n) :=
  Fintype.ofInjective (fun P : TypeBPartition n ↦ P.partition)
    (fun _ _ h ↦ TypeBPartition.ext h)

/-- The set of negation-invariant blocks (empty or a singleton containing the zero block). -/
def zeroBlockSet (P : TypeBPartition n) : Finset (Finset ℤ) :=
  P.partition.parts.filter (fun B ↦ negBlock B = B)

lemma zeroBlockSet_def (P : TypeBPartition n) :
    P.zeroBlockSet = P.partition.parts.filter (fun B ↦ negBlock B = B) := by rfl

@[simp, grind =] lemma mem_zeroBlockSet_iff (P : TypeBPartition n) (B : Finset ℤ) :
    B ∈ P.zeroBlockSet ↔ B ∈ P.partition.parts ∧ negBlock B = B := by
  simp [zeroBlockSet_def]

/-- The zero block $B_0$ of `P` as a subset of $[\pm n]$ (empty if `P` has no zero block). -/
def zeroBlock (P : TypeBPartition n) : Finset ℤ :=
  P.zeroBlockSet.biUnion id

lemma zeroBlock_def (P : TypeBPartition n) : P.zeroBlock = P.zeroBlockSet.biUnion id := by rfl

/-- The zero block of any type-$B$ partition is negation-invariant. -/
@[simp, grind =] theorem negBlock_zeroBlock (P : TypeBPartition n) :
    negBlock P.zeroBlock = P.zeroBlock := by
  ext x
  simp only [mem_negBlock_iff, zeroBlock_def, Finset.mem_biUnion, id_eq, mem_zeroBlockSet_iff]
  constructor
  · rintro ⟨B, ⟨hB, hBneg⟩, hx⟩
    refine ⟨B, ⟨hB, hBneg⟩, ?_⟩
    have h1 : x ∈ negBlock B := mem_negBlock_iff.mpr hx
    rwa [hBneg] at h1
  · rintro ⟨B, ⟨hB, hBneg⟩, hx⟩
    refine ⟨B, ⟨hB, hBneg⟩, ?_⟩
    have h1 : -x ∈ negBlock B := mem_negBlock_iff.mpr (by rwa [neg_neg])
    rwa [hBneg] at h1

lemma zeroBlock_eq_of_mem_zeroBlockSet (P : TypeBPartition n) {B : Finset ℤ}
    (hB : B ∈ P.zeroBlockSet) : P.zeroBlock = B := by
  have hsing : P.zeroBlockSet = {B} := by
    ext C
    simp only [Finset.mem_singleton, mem_zeroBlockSet_iff]
    have hB' := (mem_zeroBlockSet_iff P B).mp hB
    exact ⟨fun ⟨hC, hCn⟩ ↦ P.zero_unique hC hB'.1 hCn hB'.2, fun h ↦ h ▸ hB'⟩
  simp [zeroBlock_def, hsing]

lemma zeroBlock_mem_parts_of_nonempty (P : TypeBPartition n) (h0 : P.zeroBlockSet.Nonempty) :
    P.zeroBlock ∈ P.partition.parts := by
  obtain ⟨B, hB⟩ := h0
  rw [P.zeroBlock_eq_of_mem_zeroBlockSet hB]
  exact ((mem_zeroBlockSet_iff P B).mp hB).1

lemma zeroBlock_eq_empty_of_not_nonempty (P : TypeBPartition n)
    (h0 : ¬ P.zeroBlockSet.Nonempty) : P.zeroBlock = ∅ := by
  rw [zeroBlock_def, Finset.not_nonempty_iff_eq_empty.mp h0, Finset.biUnion_empty]

lemma zeroBlock_subset_signedRange (P : TypeBPartition n) :
    P.zeroBlock ⊆ signedRange n := by
  intro x hx
  rw [zeroBlock_def, Finset.mem_biUnion] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  exact P.partition.le ((mem_zeroBlockSet_iff P B).mp hB).1 hxB

/-- The finset of non-zero blocks of `P` (those blocks with $-B \ne B$). -/
def nonZeroBlocks (P : TypeBPartition n) : Finset (Finset ℤ) :=
  P.partition.parts.filter (fun B ↦ negBlock B ≠ B)

lemma nonZeroBlocks_def (P : TypeBPartition n) :
    P.nonZeroBlocks = P.partition.parts.filter (fun B ↦ negBlock B ≠ B) := by rfl

@[simp, grind =] lemma mem_nonZeroBlocks_iff (P : TypeBPartition n) (B : Finset ℤ) :
    B ∈ P.nonZeroBlocks ↔ B ∈ P.partition.parts ∧ negBlock B ≠ B := by
  simp [nonZeroBlocks_def]

/-- Every block in a type-$B$ partition is nonempty. -/
lemma nonempty_of_mem_parts (P : TypeBPartition n) {B : Finset ℤ} (hB : B ∈ P.partition.parts) :
    B.Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun h ↦ by
    have hbot : (⊥ : Finset ℤ) ∈ P.partition.parts := by
      rw [Finset.bot_eq_empty, ← h]
      exact hB
    exact P.partition.bot_notMem hbot

/-- Every element in a block of `P` is nonzero and has absolute value in `[1, n]`. -/
lemma mem_signedRange_of_mem_parts (P : TypeBPartition n) {B : Finset ℤ}
    (hB : B ∈ P.partition.parts) {x : ℤ} (hx : x ∈ B) : x ∈ signedRange n :=
  P.partition.le hB hx

/-- A non-zero block $B$ is disjoint from its negation $-B$. -/
lemma disjoint_negBlock_of_mem_nonZeroBlocks (P : TypeBPartition n) {B : Finset ℤ}
    (hB : B ∈ P.nonZeroBlocks) : Disjoint B (negBlock B) := by
  rw [mem_nonZeroBlocks_iff] at hB
  exact P.partition.disjoint hB.1 (P.neg_mem hB.1) hB.2.symm

/-- For any non-zero block $B$, the minimal positive element of $B \cup (-B)$ belongs to either
$B$ or $-B$, and never both; `IsRepBlock B` selects the canonical representative containing
it. -/
def IsRepBlock (B : Finset ℤ) : Prop :=
  ∃ m ∈ B, 0 < m ∧ ∀ x ∈ B, m ≤ |x|

lemma isRepBlock_def (B : Finset ℤ) :
    IsRepBlock B = (∃ m ∈ B, 0 < m ∧ ∀ x ∈ B, m ≤ |x|) := by rfl

lemma isRepBlock_iff (B : Finset ℤ) :
    IsRepBlock B ↔ ∃ m ∈ B, 0 < m ∧ ∀ x ∈ B, m ≤ |x| := by rfl

/-- Decidability of the canonical positive-minimum representative predicate `IsRepBlock`. -/
instance instDecidableIsRepBlock (B : Finset ℤ) : Decidable (IsRepBlock B) := by
  rw [isRepBlock_def]
  infer_instance

/-- Every non-zero block $B$ satisfies `IsRepBlock B` or `IsRepBlock (-B)`, and never both. -/
theorem isRepBlock_xor_negBlock (P : TypeBPartition n) {B : Finset ℤ}
    (hB : B ∈ P.nonZeroBlocks) :
    (IsRepBlock B ∧ ¬ IsRepBlock (negBlock B)) ∨
      (¬ IsRepBlock B ∧ IsRepBlock (negBlock B)) := by
  have hne : B.Nonempty := P.nonempty_of_mem_parts ((mem_nonZeroBlocks_iff P B).mp hB).1
  have hdisj : Disjoint B (negBlock B) := P.disjoint_negBlock_of_mem_nonZeroBlocks hB
  have exists_min_abs : ∀ S : Finset ℤ, S.Nonempty → ∃ x₀ ∈ S, ∀ y ∈ S, |x₀| ≤ |y| := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | insert a s _ ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨b, hbs, hbmin⟩ := ih hs
        by_cases hle : |a| ≤ |b|
        · refine ⟨a, Finset.mem_insert_self a s, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact le_rfl
          · exact hle.trans (hbmin y hys)
        · refine ⟨b, Finset.mem_insert_of_mem hbs, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · omega
          · exact hbmin y hys
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_insert_self a ∅, fun y hy ↦ by
          rw [Finset.insert_empty, Finset.mem_singleton] at hy
          rw [hy]⟩
  obtain ⟨x₀, hx₀B, hx₀min⟩ := exists_min_abs B hne
  have hx₀ne : x₀ ≠ 0 := (mem_signedRange_iff.mp
    (P.mem_signedRange_of_mem_parts ((mem_nonZeroBlocks_iff P B).mp hB).1 hx₀B)).1
  have hneg_not_mem : ∀ y ∈ B, -y ∉ B := fun y hyB hnyB ↦
    Finset.disjoint_left.mp hdisj hyB (mem_negBlock_iff.mpr hnyB)
  rcases lt_or_gt_of_ne hx₀ne with hneg | hpos
  · right
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hmB, hmpos, hmmin⟩
      have h1 : m ≤ |x₀| := hmmin x₀ hx₀B
      have h2 : |x₀| ≤ |m| := hx₀min m hmB
      have hmabs : |m| = m := abs_of_pos hmpos
      have hx₀abs : |x₀| = -x₀ := abs_of_neg hneg
      have hmeq : m = -x₀ := by omega
      exact hneg_not_mem x₀ hx₀B (hmeq ▸ hmB)
    · refine ⟨-x₀, mem_negBlock_iff.mpr (by rwa [neg_neg]), by omega, ?_⟩
      intro y hy
      rw [mem_negBlock_iff] at hy
      have h := hx₀min (-y) hy
      rwa [abs_neg, abs_of_neg hneg] at h
  · left
    refine ⟨?_, ?_⟩
    · refine ⟨x₀, hx₀B, hpos, fun y hy ↦ ?_⟩
      have h := hx₀min y hy
      rwa [abs_of_pos hpos] at h
    · rintro ⟨m, hmneg, hmpos, hmmin⟩
      rw [mem_negBlock_iff] at hmneg
      have h1 : m ≤ |-x₀| := hmmin (-x₀) (mem_negBlock_iff.mpr (by rwa [neg_neg]))
      have h2 : |x₀| ≤ |-m| := hx₀min (-m) hmneg
      rw [abs_neg] at h1 h2
      have hmabs : |m| = m := abs_of_pos hmpos
      have hx₀abs : |x₀| = x₀ := abs_of_pos hpos
      have hmeq : -m = -x₀ := by omega
      exact hneg_not_mem x₀ hx₀B (hmeq ▸ hmneg)

/-- The canonical finset of representative non-zero blocks of `P` (one from each `{B, -B}` pair,
choosing the block containing the minimal positive integer in `B ∪ -B`). -/
def repBlocks (P : TypeBPartition n) : Finset (Finset ℤ) :=
  P.nonZeroBlocks.filter IsRepBlock

lemma repBlocks_def (P : TypeBPartition n) :
    P.repBlocks = P.nonZeroBlocks.filter IsRepBlock := by rfl

@[simp, grind =] lemma mem_repBlocks_iff (P : TypeBPartition n) (B : Finset ℤ) :
    B ∈ P.repBlocks ↔ B ∈ P.nonZeroBlocks ∧ IsRepBlock B := by
  simp [repBlocks_def]

/-- The number of non-zero blocks is twice the number of representative non-zero blocks. -/
theorem card_nonZeroBlocks_eq_two_mul_card_repBlocks (P : TypeBPartition n) :
    #P.nonZeroBlocks = 2 * #P.repBlocks := by
  have hunion : P.nonZeroBlocks = P.repBlocks ∪ P.repBlocks.image negBlock := by
    ext B
    simp only [Finset.mem_union, mem_repBlocks_iff, Finset.mem_image]
    constructor
    · intro hB
      rcases P.isRepBlock_xor_negBlock hB with ⟨hrep, -⟩ | ⟨-, hrepneg⟩
      · exact Or.inl ⟨hB, hrep⟩
      · refine Or.inr ⟨negBlock B, ⟨?_, hrepneg⟩, negBlock_negBlock B⟩
        rw [mem_nonZeroBlocks_iff] at hB ⊢
        refine ⟨P.neg_mem hB.1, fun heq ↦ hB.2 ?_⟩
        rw [negBlock_negBlock] at heq
        exact heq.symm
    · rintro (⟨hB, -⟩ | ⟨C, ⟨hC, -⟩, rfl⟩)
      · exact hB
      · rw [mem_nonZeroBlocks_iff] at hC ⊢
        refine ⟨P.neg_mem hC.1, fun heq ↦ hC.2 ?_⟩
        rw [negBlock_negBlock] at heq
        exact heq.symm
  have hdisj : Disjoint P.repBlocks (P.repBlocks.image negBlock) := by
    rw [Finset.disjoint_left]
    intro B hB hBimg
    rw [mem_repBlocks_iff] at hB
    rw [Finset.mem_image] at hBimg
    obtain ⟨C, hC, rfl⟩ := hBimg
    rw [mem_repBlocks_iff] at hC
    rcases P.isRepBlock_xor_negBlock hC.1 with ⟨-, hnot⟩ | ⟨hnot, -⟩
    · exact hnot hB.2
    · exact hnot hC.2
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ negBlock_injective, two_mul]

/-- The number of representative non-zero blocks of `P : TypeBPartition n`. -/
def numNonZeroBlocks (P : TypeBPartition n) : ℕ :=
  #P.repBlocks

lemma numNonZeroBlocks_def (P : TypeBPartition n) :
    P.numNonZeroBlocks = #P.repBlocks := by rfl

/-- The signed ground set $[\pm m]$ has cardinality $2m$. -/
@[simp, grind =] theorem card_signedRange (m : ℕ) : #(signedRange m) = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((m : ℤ) + 1) ∉ insert (-((m : ℤ) + 1)) (signedRange m) := by
      simp only [Finset.mem_insert, mem_signedRange_iff]
      omega
    have h2 : -((m : ℤ) + 1) ∉ signedRange m := by
      simp only [mem_signedRange_iff]
      omega
    rw [signedRange_succ, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, ih]
    omega

/-- The number of representative non-zero blocks of a type-$B$ partition of $[n]$ is at most
$n$. -/
theorem numNonZeroBlocks_le (P : TypeBPartition n) : P.numNonZeroBlocks ≤ n := by
  have hcard_range : #(signedRange n) = 2 * n := card_signedRange n
  have hsum : ∑ B ∈ P.partition.parts, #B = #(signedRange n) := P.partition.sum_card_parts
  have hge : #P.nonZeroBlocks ≤ ∑ B ∈ P.partition.parts, #B := by
    calc
      #P.nonZeroBlocks = ∑ _B ∈ P.nonZeroBlocks, 1 := by simp
      _ ≤ ∑ B ∈ P.nonZeroBlocks, #B := by
        refine Finset.sum_le_sum fun B hB ↦ ?_
        exact Finset.card_pos.mpr
          (P.nonempty_of_mem_parts ((mem_nonZeroBlocks_iff P B).mp hB).1)
      _ ≤ ∑ B ∈ P.partition.parts, #B :=
        Finset.sum_le_sum_of_subset (by rw [nonZeroBlocks_def]; exact Finset.filter_subset _ _)
  rw [hsum, hcard_range, P.card_nonZeroBlocks_eq_two_mul_card_repBlocks,
    ← numNonZeroBlocks_def] at hge
  omega

/-- The unique type-$B$ partition of $[\pm 0] = \emptyset$. -/
instance instUniqueZero : Unique (TypeBPartition 0) where
  default :=
    { partition :=
        { parts := ∅
          supIndep := by simp
          sup_parts := by simp
          bot_notMem := by simp }
      neg_mem := by simp
      zero_unique := by simp }
  uniq P := by
    ext : 1
    have h0 : signedRange 0 = ∅ := signedRange_zero
    apply Finpartition.ext
    ext B
    simp only [Finset.notMem_empty, iff_false]
    intro hB
    have hsub := P.partition.le hB
    rw [h0, Finset.subset_empty] at hsub
    have hbot : (⊥ : Finset ℤ) ∈ P.partition.parts := by
      rw [Finset.bot_eq_empty, ← hsub]
      exact hB
    exact P.partition.bot_notMem hbot

end BasicAPI

/-! ### Type-$B$ Stirling numbers of the second kind -/

section StirlingB

/-- The Stirling number of type $B$ of the second kind $S^B(n, k)$ (OEIS A085483), defined as
the number of type-$B$ set partitions of $[n]$ having $k$ representative non-zero blocks. -/
noncomputable def stirlingB (n k : ℕ) : ℕ :=
  #{P : TypeBPartition n | P.numNonZeroBlocks = k}

/-- Unfolding equation for `stirlingB`. -/
theorem stirlingB_def (n k : ℕ) :
    stirlingB n k = #{P : TypeBPartition n | P.numNonZeroBlocks = k} := by rfl

/-- Base evaluation $S^B(0, 0) = 1$. -/
@[grind =] theorem stirlingB_zero_zero : stirlingB 0 0 = 1 := by
  rw [stirlingB_def]
  have h :
      (Finset.univ.filter (fun P : TypeBPartition 0 ↦ P.numNonZeroBlocks = 0)) = Finset.univ := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_zero.mp P.numNonZeroBlocks_le
  rw [h, Finset.card_univ, Fintype.card_unique]

/-- Boundary vanishing $S^B(0, k + 1) = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingB_zero_succ (k : ℕ) : stirlingB 0 (k + 1) = 0 := by
  rw [stirlingB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
  have hle := P.numNonZeroBlocks_le
  omega

/-- Upper-triangular vanishing: $S^B(n, k) = 0$ whenever $n < k$. -/
theorem stirlingB_eq_zero_of_lt {n k : ℕ} (h : n < k) : stirlingB n k = 0 := by
  rw [stirlingB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
  have hle := P.numNonZeroBlocks_le
  omega

end StirlingB

end TypeBPartition

end Combinatorics
