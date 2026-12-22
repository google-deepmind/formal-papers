module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Partition.Finpartition

/-!
# Signed and Type D Finite Set Partitions

This module develops the combinatorial carrier of signed (type B) and type D finite set partitions
on finite sets equipped with an involutive negation and a distinguished zero element, together with
the symmetric integer interval $\{-n, \dots, n\} \subseteq \mathbb{Z}$.

## Main declarations

- `Finset.negMap`, `Finset.signedIcc`: elementwise negation of finite sets under an involutive
  negation and the symmetric integer interval $\{-n, \dots, n\} \subseteq \mathbb{Z}$.
- `Finpartition.IsSigned`, `Finpartition.pairedBlockCount`, `Finpartition.posZeroBlock`,
  `Finpartition.IsTypeD`: universe-polymorphic predicates and block statistics for signed (type B)
  and type D finite set partitions.
- `Finpartition.IsSigned.card_parts_eq_two_mul_pairedBlockCount_add_one`,
  `Finpartition.IsSigned.pairedBlockCount_eq_iff`: parity and total-block-count formulas for
  signed finite set partitions.
- `Finpartition.posZeroBlock_subset_Icc`: inclusion of the positive zero-block of a partition of
  `Finset.signedIcc n` into $\{1, \dots, n\}$.

## References

* Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş, *On Bell numbers of type
  $D$*, arXiv:2504.16522 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Elementwise negation of finite sets and symmetric integer intervals -/

namespace Finset

section NegMap

variable {α : Type*} [InvolutiveNeg α]

/-- Elementwise negation $-B = \{-x : x \in B\}$ of a finite set under an involutive negation. -/
def negMap (B : Finset α) : Finset α :=
  B.map ⟨Neg.neg, neg_injective⟩

/-- Unfolding identity for `Finset.negMap`. -/
theorem negMap_def (B : Finset α) : B.negMap = B.map ⟨Neg.neg, neg_injective⟩ := by
  rfl

/-- Membership in `B.negMap` holds if and only if `-x ∈ B`. -/
@[simp, grind =]
theorem mem_negMap {B : Finset α} {x : α} : x ∈ B.negMap ↔ -x ∈ B := by
  simp [negMap_def, neg_eq_iff_eq_neg]

/-- Elementwise negation on `Finset α` is an involution. -/
@[simp]
theorem negMap_negMap (B : Finset α) : B.negMap.negMap = B := by
  ext x
  simp

/-- Elementwise negation preserves cardinality. -/
@[simp]
theorem card_negMap (B : Finset α) : #B.negMap = #B := by
  simp [negMap_def]

/-- Elementwise negation of the empty finite set is empty. -/
@[simp]
theorem negMap_empty : (∅ : Finset α).negMap = ∅ := by
  simp [negMap_def]

/-- Elementwise negation of a singleton `{a}` is `{-a}`. -/
@[simp]
theorem negMap_singleton (a : α) : ({a} : Finset α).negMap = {-a} := by
  simp [negMap_def]

/-- Elementwise negation commutes with `insert`. -/
theorem negMap_insert [DecidableEq α] (a : α) (B : Finset α) :
    (insert a B).negMap = insert (-a) B.negMap := by
  simp [negMap_def]

/-- Elementwise negation on `Finset α` is injective. -/
theorem negMap_inj {A B : Finset α} : A.negMap = B.negMap ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg negMap h, fun h ↦ h ▸ rfl⟩

/-- An element `x` belongs to `B` if and only if `-x` belongs to `B.negMap`. -/
theorem neg_mem_negMap {B : Finset α} {x : α} : -x ∈ B.negMap ↔ x ∈ B := by
  simp

end NegMap

/-- The symmetric integer interval $\{-n, \dots, n\} \subseteq \mathbb{Z}$ of cardinality
$2n + 1$. -/
def signedIcc (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Unfolding identity for `Finset.signedIcc`. -/
theorem signedIcc_def (n : ℕ) : Finset.signedIcc n = Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rfl

/-- Membership characterization for `Finset.signedIcc n`. -/
@[simp, grind =]
theorem mem_signedIcc {n : ℕ} {x : ℤ} :
    x ∈ Finset.signedIcc n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  rw [signedIcc_def, Finset.mem_Icc]

/-- Zero belongs to `Finset.signedIcc n` for every $n \in \mathbb{N}$. -/
theorem zero_mem_signedIcc (n : ℕ) : (0 : ℤ) ∈ Finset.signedIcc n := by
  simp

/-- The symmetric interval `Finset.signedIcc n` is invariant under `Finset.negMap`. -/
@[simp]
theorem negMap_signedIcc (n : ℕ) : (Finset.signedIcc n).negMap = Finset.signedIcc n := by
  ext x
  simp only [mem_negMap, mem_signedIcc]
  omega

/-- The symmetric interval `Finset.signedIcc n` has $2n + 1$ elements. -/
@[simp]
theorem card_signedIcc (n : ℕ) : #(Finset.signedIcc n) = 2 * n + 1 := by
  rw [signedIcc_def, Int.card_Icc]
  omega

/-- At $n = 0$, `Finset.signedIcc 0` is the singleton `{0}`. -/
@[simp]
theorem signedIcc_zero : Finset.signedIcc 0 = {0} := by
  simp [signedIcc_def]

/-- Inductive decomposition of `Finset.signedIcc (n + 1)` obtained by adjoining $n + 1$ and
$-(n + 1)$ to `Finset.signedIcc n`. -/
theorem signedIcc_succ (n : ℕ) :
    Finset.signedIcc (n + 1) =
      insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.signedIcc n)) := by
  ext x
  simp only [mem_signedIcc, mem_insert, Nat.cast_add, Nat.cast_one]
  omega

/-- Inclusion `Finset.signedIcc n ⊆ Finset.signedIcc (n + 1)`. -/
theorem signedIcc_subset_succ (n : ℕ) : Finset.signedIcc n ⊆ Finset.signedIcc (n + 1) := by
  intro x hx
  simp only [mem_signedIcc, Nat.cast_add, Nat.cast_one] at hx ⊢
  omega

end Finset

/-! ### Signed (type B) and type D finite set partitions -/

namespace Finpartition

section Signed

variable {α : Type*} [SubtractionMonoid α] [DecidableEq α] {s : Finset α}

/-- A finite set partition $P$ of $s$ is *signed* (or of *type B*) if $0 \in s$, the parts of $P$
are closed under elementwise negation $B \mapsto -B$, and the unique block invariant under
negation is the block containing $0$ (equivalently, every block $B \in P$ with $-B = B$ contains
$0$). -/
def IsSigned (P : Finpartition s) : Prop :=
  (0 : α) ∈ s ∧ (∀ B ∈ P.parts, B.negMap ∈ P.parts) ∧
    ∀ B ∈ P.parts, B.negMap = B → (0 : α) ∈ B

/-- Unfolding identity for `Finpartition.IsSigned`. -/
theorem isSigned_def (P : Finpartition s) :
    P.IsSigned =
      ((0 : α) ∈ s ∧ (∀ B ∈ P.parts, B.negMap ∈ P.parts) ∧
        ∀ B ∈ P.parts, B.negMap = B → (0 : α) ∈ B) := by
  rfl

/-- Equivalence characterization of `Finpartition.IsSigned`. -/
@[simp, grind =]
theorem isSigned_iff (P : Finpartition s) :
    P.IsSigned ↔
      (0 : α) ∈ s ∧ (∀ B ∈ P.parts, B.negMap ∈ P.parts) ∧
        ∀ B ∈ P.parts, B.negMap = B → (0 : α) ∈ B := by
  rfl

/-- Decidability of `Finpartition.IsSigned`. -/
instance instDecidableIsSigned (P : Finpartition s) : Decidable P.IsSigned := by
  rw [isSigned_def]
  infer_instance

/-- The ground set of a signed partition contains $0$. -/
theorem IsSigned.zero_mem {P : Finpartition s} (hP : P.IsSigned) : (0 : α) ∈ s :=
  hP.1

/-- Elementwise negation maps blocks of a signed partition to blocks. -/
theorem IsSigned.negMap_mem_parts {P : Finpartition s} (hP : P.IsSigned) {B : Finset α}
    (hB : B ∈ P.parts) : B.negMap ∈ P.parts :=
  hP.2.1 B hB

/-- Any negation-invariant block of a signed partition contains $0$. -/
theorem IsSigned.zero_mem_of_negMap_eq {P : Finpartition s} (hP : P.IsSigned) {B : Finset α}
    (hB : B ∈ P.parts) (hneg : B.negMap = B) : (0 : α) ∈ B :=
  hP.2.2 B hB hneg

/-- The zero-block `P.part 0` belongs to `P.parts` for any signed partition $P$. -/
theorem IsSigned.part_zero_mem {P : Finpartition s} (hP : P.IsSigned) : P.part 0 ∈ P.parts :=
  P.part_mem.mpr hP.zero_mem

/-- The zero-block `P.part 0` of a signed partition is negation-invariant. -/
theorem IsSigned.negMap_part_zero {P : Finpartition s} (hP : P.IsSigned) :
    (P.part 0).negMap = P.part 0 := by
  have h0 : (0 : α) ∈ P.part 0 := P.mem_part_self.mpr hP.zero_mem
  have h0neg : (0 : α) ∈ (P.part 0).negMap := by simpa using h0
  exact P.eq_of_mem_parts (hP.negMap_mem_parts hP.part_zero_mem) hP.part_zero_mem h0neg h0

/-- Membership in the zero-block of a signed partition is symmetric under negation. -/
theorem IsSigned.neg_mem_part_zero_iff {P : Finpartition s} (hP : P.IsSigned) {x : α} :
    -x ∈ P.part 0 ↔ x ∈ P.part 0 := by
  rw [← Finset.mem_negMap, hP.negMap_part_zero]

/-- Any block of a signed partition not containing $0$ is distinct from its negation. -/
theorem IsSigned.negMap_ne_self_of_zero_notMem {P : Finpartition s} (hP : P.IsSigned)
    {B : Finset α} (hB : B ∈ P.parts) (h0 : (0 : α) ∉ B) : B.negMap ≠ B :=
  fun h ↦ h0 (hP.zero_mem_of_negMap_eq hB h)

/-- Any block of a signed partition not containing $0$ is disjoint from its negation. -/
theorem IsSigned.disjoint_negMap_of_zero_notMem {P : Finpartition s} (hP : P.IsSigned)
    {B : Finset α} (hB : B ∈ P.parts) (h0 : (0 : α) ∉ B) : Disjoint B B.negMap :=
  P.disjoint hB (hP.negMap_mem_parts hB) (hP.negMap_ne_self_of_zero_notMem hB h0).symm

/-- The ground set of any signed partition is negation-invariant. -/
theorem IsSigned.negMap_eq_self {P : Finpartition s} (hP : P.IsSigned) : s.negMap = s := by
  have hclosed : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    have hmem : -x ∈ (P.part x).negMap := Finset.neg_mem_negMap.mpr (P.mem_part_self.mpr hx)
    exact P.subset (hP.negMap_mem_parts (P.part_mem.mpr hx)) hmem
  ext x
  simp only [Finset.mem_negMap]
  exact ⟨fun hx ↦ by simpa using hclosed (-x) hx, fun hx ↦ hclosed x hx⟩

end Signed

section PairedBlockCount

/-- Number of unordered opposite non-zero block pairs $\{B, -B\}$ of a partition $P$, defined as
$\lfloor |P \setminus \{P(0)\}| / 2 \rfloor$. -/
def pairedBlockCount {α : Type*} [Zero α] [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : ℕ :=
  #(P.parts.erase (P.part 0)) / 2

/-- Unfolding identity for `Finpartition.pairedBlockCount`. -/
theorem pairedBlockCount_def {α : Type*} [Zero α] [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : P.pairedBlockCount = #(P.parts.erase (P.part 0)) / 2 := by
  rfl

private lemma even_card_of_fixedPointFree_involution {β : Type*} (f : β → β) :
    ∀ (n : ℕ) (T : Finset β), #T = n →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even #T := by
  classical
  intro n
  refine Nat.strong_induction_on n fun m ih T hcard hclosed hinv hne ↦ ?_
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hfx : f x ∈ T := hclosed x hx
    have hfx_ne : f x ≠ x := hne x hx
    have hfx_erase : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
    let T' : Finset β := (T.erase x).erase (f x)
    have hcard_step : #T' + 2 = #T := by
      have h1 : #T' + 1 = #(T.erase x) := Finset.card_erase_add_one hfx_erase
      have h2 : #(T.erase x) + 1 = #T := Finset.card_erase_add_one hx
      omega
    have hlt : #T' < m := by omega
    have hclosed' : ∀ y ∈ T', f y ∈ T' := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hy_fx, hy'⟩
      rcases Finset.mem_erase.mp hy' with ⟨hy_x, hyT⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hyT⟩⟩
      · intro hfy
        exact hy_x (by rw [← hinv y hyT, hfy, hinv x hx])
      · intro hfy
        exact hy_fx (by rw [← hinv y hyT, hfy])
    have heven' : Even #T' :=
      ih #T' hlt T' rfl hclosed' (fun y hy ↦ hinv y (Finset.erase_subset _ _
        (Finset.erase_subset _ _ hy)))
        (fun y hy ↦ hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
    rw [← hcard_step]
    exact heven'.add ⟨1, rfl⟩

/-- Every signed partition $P$ has $2 \cdot \mathrm{pairedBlockCount}(P) + 1$ total blocks:
the unique zero-block together with $\mathrm{pairedBlockCount}(P)$ opposite pairs $\{B, -B\}$. -/
theorem IsSigned.card_parts_eq_two_mul_pairedBlockCount_add_one
    {α : Type*} [SubtractionMonoid α] [DecidableEq α] {s : Finset α}
    {P : Finpartition s} (hP : P.IsSigned) :
    #P.parts = 2 * P.pairedBlockCount + 1 := by
  let T := P.parts.erase (P.part 0)
  have heven : Even #T := by
    refine even_card_of_fixedPointFree_involution Finset.negMap #T T rfl ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_erase.mp hB with ⟨hB_ne, hB_mem⟩
      refine Finset.mem_erase.mpr ⟨?_, hP.negMap_mem_parts hB_mem⟩
      intro hneg_eq
      apply hB_ne
      simpa [hP.negMap_part_zero] using congrArg Finset.negMap hneg_eq
    · intro B _
      exact Finset.negMap_negMap B
    · intro B hB
      rcases Finset.mem_erase.mp hB with ⟨hB_ne, hB_mem⟩
      refine hP.negMap_ne_self_of_zero_notMem hB_mem fun h0 ↦ hB_ne ?_
      exact P.eq_of_mem_parts hB_mem hP.part_zero_mem h0 (P.mem_part_self.mpr hP.zero_mem)
  rcases heven with ⟨r, hr⟩
  have hcount : P.pairedBlockCount = r := by
    rw [pairedBlockCount_def]
    change #T / 2 = r
    omega
  have hadd : #T + 1 = #P.parts := Finset.card_erase_add_one hP.part_zero_mem
  omega

/-- For a signed partition $P$, having $k$ paired non-zero block pairs is equivalent to having
$2k + 1$ total blocks. -/
theorem IsSigned.pairedBlockCount_eq_iff
    {α : Type*} [SubtractionMonoid α] [DecidableEq α] {s : Finset α}
    {P : Finpartition s} (hP : P.IsSigned) {k : ℕ} :
    P.pairedBlockCount = k ↔ #P.parts = 2 * k + 1 := by
  rw [hP.card_parts_eq_two_mul_pairedBlockCount_add_one]
  omega

end PairedBlockCount

section TypeD

variable {α : Type*} [SubtractionMonoid α] [Preorder α] [DecidableEq α] [DecidableLT α]
  {s : Finset α}

/-- The set $\{x \in P(0) : 0 < x\}$ of strictly positive elements in the zero-block of $P$. -/
def posZeroBlock (P : Finpartition s) : Finset α :=
  {x ∈ P.part 0 | 0 < x}

/-- Unfolding identity for `Finpartition.posZeroBlock`. -/
theorem posZeroBlock_def (P : Finpartition s) :
    P.posZeroBlock = {x ∈ P.part 0 | 0 < x} := by
  rfl

/-- Membership characterization for `Finpartition.posZeroBlock`. -/
@[simp, grind =]
theorem mem_posZeroBlock {P : Finpartition s} {x : α} :
    x ∈ P.posZeroBlock ↔ x ∈ P.part 0 ∧ 0 < x := by
  rw [posZeroBlock_def, Finset.mem_filter]

/-- For any partition $P$ of `Finset.signedIcc n`, the positive zero-block `P.posZeroBlock` is
a subset of $\{1, \dots, n\}$. -/
theorem posZeroBlock_subset_Icc (n : ℕ) (P : Finpartition (Finset.signedIcc n)) :
    P.posZeroBlock ⊆ Finset.Icc 1 (n : ℤ) := by
  intro x hx
  rcases mem_posZeroBlock.mp hx with ⟨hx0, hpos⟩
  have hxs := Finset.mem_signedIcc.mp (P.part_subset 0 hx0)
  exact Finset.mem_Icc.mpr ⟨by omega, hxs.2⟩

/-- A finite set partition $P$ is a *type D partition* if it is signed and its zero-block
contains either $0$ or at least $2$ strictly positive elements (for $\{-n, \dots, n\}$, the
zero-block cannot have the form $\{-j, 0, j\}$ of size $3$). -/
def IsTypeD (P : Finpartition s) : Prop :=
  P.IsSigned ∧ (#P.posZeroBlock = 0 ∨ 2 ≤ #P.posZeroBlock)

/-- Unfolding identity for `Finpartition.IsTypeD`. -/
theorem isTypeD_def (P : Finpartition s) :
    P.IsTypeD = (P.IsSigned ∧ (#P.posZeroBlock = 0 ∨ 2 ≤ #P.posZeroBlock)) := by
  rfl

/-- Equivalence characterization of `Finpartition.IsTypeD` excluding a singleton positive
zero-block. -/
@[grind =]
theorem isTypeD_iff (P : Finpartition s) :
    P.IsTypeD ↔ P.IsSigned ∧ #P.posZeroBlock ≠ 1 := by
  rw [isTypeD_def]
  exact and_congr_right fun _ ↦ by omega

/-- Every type D partition is a signed (type B) partition. -/
theorem IsTypeD.isSigned {P : Finpartition s} (hP : P.IsTypeD) : P.IsSigned := by
  rw [isTypeD_def] at hP
  exact hP.1

/-- Decidability of `Finpartition.IsTypeD`. -/
instance instDecidableIsTypeD (P : Finpartition s) : Decidable P.IsTypeD := by
  rw [isTypeD_def]
  infer_instance

end TypeD

end Finpartition
