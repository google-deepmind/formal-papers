module

public import PaperLib.Combinatorics.Enumerative.TypeBPartition.Stirling

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Ordered Set Partitions of Coxeter Type $B$

This module formalizes ordered set partitions of $[n]$ of Coxeter type $B$ having $k$ non-zero
block pairs (`Combinatorics.TypeBOrderedPartition n k`, following Sagan and Swanson), constructs
their full block sequence $(S_0, S_1, \dots, S_{2k})$ with $S_{2j} = -S_{2j - 1}$ and forgetful
projection to `Combinatorics.TypeBPartition n`, and proves the exact cardinality formula
$|\mathrm{TypeBOrderedPartition}(n, k)| = 2^k k!\, S^B(n, k)$ together with a concrete example at
$(n, k) = (2, 1)$.

## Main declarations

- `Combinatorics.TypeBOrderedPartition`: ordered set partitions $(S_0, S_1, \dots, S_{2k})$ of
  $[\pm n]$ of type $B$, parameterized by the zero block $S_0$ and the $k$-tuple of odd-indexed
  non-zero blocks $(S_1, S_3, \dots, S_{2k - 1})$ determining $S_{2j} = -S_{2j - 1}$.
- `Combinatorics.TypeBOrderedPartition.block`,
  `Combinatorics.TypeBOrderedPartition.block_zero`,
  `Combinatorics.TypeBOrderedPartition.block_two_mul_succ`: full $(2k + 1)$-tuple of blocks
  satisfying $S_{2j} = -S_{2j - 1}$.
- `Combinatorics.TypeBOrderedPartition.toTypeBPartition`,
  `Combinatorics.TypeBOrderedPartition.parts_toTypeBPartition`,
  `Combinatorics.TypeBOrderedPartition.numNonZeroBlocks_toTypeBPartition`: forgetful map to
  unordered type-$B$ partitions preserving the representative non-zero block count $k$.
- `Combinatorics.TypeBOrderedPartition.card_eq_two_pow_mul_factorial_mul_stirlingB`: exact
  fiberwise enumeration $|\mathrm{TypeBOrderedPartition}(n, k)| = 2^k k!\, S^B(n, k)$.
- `Combinatorics.TypeBOrderedPartition.exampleOrderedPartitionTwoOne`,
  `Combinatorics.TypeBOrderedPartition.card_typeBOrderedPartition_two_one`: explicit ordered
  type-$B$ partition $(\{1, -1\}, \{2\}, \{-2\})$ at $(n, k) = (2, 1)$ and exact count $8$.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset

namespace Combinatorics

/-! ### Ordered set partitions of type $B$ -/

/-- An ordered set partition of $[n]$ of Coxeter type $B$ having $k$ non-zero block pairs
(following Sagan and Swanson): a tuple $(S_0, S_1, \dots, S_{2k})$ of subsets of $[\pm n]$ where
1. $S_0 \subseteq [\pm n]$ is a (possibly empty) negation-invariant zero block ($-S_0 = S_0$);
2. $S_1, \dots, S_{2k}$ are nonempty pairwise disjoint subsets of $[\pm n]$ disjoint from $S_0$,
   whose union together with $S_0$ equals $[\pm n]$;
3. for every $1 \le j \le k$, $S_{2j} = -S_{2j - 1}$ (represented canonically by the $k$-tuple of
   odd-indexed blocks $S_{2j - 1}$, since each even-indexed block is $-S_{2j - 1}$). -/
@[ext]
structure TypeBOrderedPartition (n k : ℕ) where
  /-- The zero block $S_0 \subseteq [\pm n]$ (possibly empty), satisfying $-S_0 = S_0$. -/
  zeroBlock : Finset ℤ
  /-- The $k$ chosen odd-indexed non-zero blocks $(S_1, S_3, \dots, S_{2k - 1})$, which determine
  $S_{2j} = -S_{2j - 1}$ for each $1 \le j \le k$. -/
  oddBlocks : Fin k → Finset ℤ
  /-- Every element of $S_0$ belongs to $[\pm n]$. -/
  zero_subset : zeroBlock ⊆ TypeBPartition.signedRange n
  /-- $S_0$ is closed under negation: $-S_0 = S_0$. -/
  zero_neg : TypeBPartition.negBlock zeroBlock = zeroBlock
  /-- Every odd-indexed block $S_{2j - 1}$ is nonempty. -/
  odd_nonempty : ∀ j : Fin k, (oddBlocks j).Nonempty
  /-- Every odd-indexed block lies in $[\pm n]$. -/
  odd_subset : ∀ j : Fin k, oddBlocks j ⊆ TypeBPartition.signedRange n
  /-- Every odd-indexed block is disjoint from its negation $S_{2j} = -S_{2j - 1}$. -/
  odd_disjoint_neg : ∀ j : Fin k, Disjoint (oddBlocks j) (TypeBPartition.negBlock (oddBlocks j))
  /-- Every odd-indexed block is disjoint from $S_0$. -/
  odd_disjoint_zero : ∀ j : Fin k, Disjoint (oddBlocks j) zeroBlock
  /-- Distinct odd-indexed blocks are disjoint from each other and from each other's negations. -/
  odd_pairwise_disjoint : ∀ i j : Fin k, i ≠ j →
    Disjoint (oddBlocks i) (oddBlocks j) ∧
      Disjoint (oddBlocks i) (TypeBPartition.negBlock (oddBlocks j))
  /-- The union of $S_0$ and all $S_{2j - 1} \cup S_{2j}$ covers $[\pm n]$. -/
  covers : zeroBlock ∪ Finset.univ.biUnion
      (fun j : Fin k ↦ oddBlocks j ∪ TypeBPartition.negBlock (oddBlocks j)) =
    TypeBPartition.signedRange n

namespace TypeBOrderedPartition

open TypeBPartition

/-- The full block sequence $(S_0, S_1, \dots, S_{2k})$ of an ordered type-$B$ partition, indexed
by `Fin (2 * k + 1)`: index `0` is $S_0$, index `2j + 1` is $S_{2j + 1}$, and index `2j + 2` is
$-S_{2j + 1}$. -/
def block {n k : ℕ} (O : TypeBOrderedPartition n k) (i : Fin (2 * k + 1)) : Finset ℤ :=
  if h0 : i.val = 0 then
    O.zeroBlock
  else if i.val % 2 = 1 then
    O.oddBlocks ⟨(i.val - 1) / 2, by omega⟩
  else
    negBlock (O.oddBlocks ⟨(i.val - 2) / 2, by omega⟩)

lemma block_def {n k : ℕ} (O : TypeBOrderedPartition n k) (i : Fin (2 * k + 1)) :
    O.block i =
      if h0 : i.val = 0 then
        O.zeroBlock
      else if i.val % 2 = 1 then
        O.oddBlocks ⟨(i.val - 1) / 2, by omega⟩
      else
        negBlock (O.oddBlocks ⟨(i.val - 2) / 2, by omega⟩) := by rfl

/-- The initial block $S_0$ of `O.block` is `O.zeroBlock`. -/
@[simp, grind =] theorem block_zero {n k : ℕ} (O : TypeBOrderedPartition n k) :
    O.block 0 = O.zeroBlock := by
  simp [block_def]

/-- Even-indexed non-zero blocks satisfy $S_{2j + 2} = -S_{2j + 1}$ for every
$j \in \mathrm{Fin}\, k$. -/
theorem block_two_mul_succ {n k : ℕ} (O : TypeBOrderedPartition n k) (j : Fin k) :
    O.block ⟨2 * j.val + 2, by omega⟩ = negBlock (O.block ⟨2 * j.val + 1, by omega⟩) := by
  have h1 : (2 * j.val + 2) ≠ 0 := by omega
  have h2 : (2 * j.val + 2) % 2 ≠ 1 := by omega
  have h3 : (2 * j.val + 1) ≠ 0 := by omega
  have h4 : (2 * j.val + 1) % 2 = 1 := by omega
  rw [block_def, block_def]
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3, h4]
  congr 2

/-- Decidable equality on `TypeBOrderedPartition n k`. -/
instance instDecidableEq (n k : ℕ) : DecidableEq (TypeBOrderedPartition n k) :=
  fun O₁ O₂ ↦ decidable_of_iff (O₁.zeroBlock = O₂.zeroBlock ∧ O₁.oddBlocks = O₂.oddBlocks)
    ⟨fun ⟨h1, h2⟩ ↦ TypeBOrderedPartition.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite type structure on `TypeBOrderedPartition n k` via the powerset of `signedRange n`. -/
noncomputable instance instFintype (n k : ℕ) : Fintype (TypeBOrderedPartition n k) :=
  Fintype.ofInjective
    (fun O : TypeBOrderedPartition n k ↦
      ((⟨O.zeroBlock, Finset.mem_powerset.mpr O.zero_subset⟩ :
          {S : Finset ℤ // S ∈ (signedRange n).powerset}),
        fun j : Fin k ↦
          (⟨O.oddBlocks j, Finset.mem_powerset.mpr (O.odd_subset j)⟩ :
            {S : Finset ℤ // S ∈ (signedRange n).powerset})))
    (fun _ _ h ↦
      TypeBOrderedPartition.ext
        (congrArg Subtype.val (congrArg Prod.fst h))
        (funext fun j ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd h) j)))

/-- Underlying unordered type-$B$ set partition obtained by forgetting the block ordering and
pair orientations. -/
def toTypeBPartition {n k : ℕ} (O : TypeBOrderedPartition n k) : TypeBPartition n where
  partition :=
    { parts :=
        (if O.zeroBlock.Nonempty then {O.zeroBlock} else ∅) ∪
          (Finset.univ.image O.oddBlocks ∪
            Finset.univ.image (fun j : Fin k ↦ negBlock (O.oddBlocks j)))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_univ, true_and] at hA hB
        have hneg_zero : ∀ j : Fin k, Disjoint (negBlock (O.oddBlocks j)) O.zeroBlock := by
          intro j
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [mem_negBlock_iff] at hx1
          have hx2' : -x ∈ O.zeroBlock := by rwa [← O.zero_neg, mem_negBlock_iff, neg_neg]
          exact Finset.disjoint_left.mp (O.odd_disjoint_zero j) hx1 hx2'
        have hneg_neg : ∀ i j : Fin k, i ≠ j →
            Disjoint (negBlock (O.oddBlocks i)) (negBlock (O.oddBlocks j)) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [mem_negBlock_iff] at hx1 hx2
          exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hij).1 hx1 hx2
        rcases hA with hA0 | (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · have hAeq : A = O.zeroBlock := by
            split_ifs at hA0 with hne
            · exact Finset.mem_singleton.mp hA0
            · exact absurd hA0 (Finset.notMem_empty A)
          subst hAeq
          rcases hB with hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · have hBeq : B = O.zeroBlock := by
              split_ifs at hB0 with hne
              · exact Finset.mem_singleton.mp hB0
              · exact absurd hB0 (Finset.notMem_empty B)
            exact absurd hBeq.symm hAB
          · exact (O.odd_disjoint_zero j).symm
          · exact (hneg_zero j).symm
        · rcases hB with hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · have hBeq : B = O.zeroBlock := by
              split_ifs at hB0 with hne
              · exact Finset.mem_singleton.mp hB0
              · exact absurd hB0 (Finset.notMem_empty B)
            subst hBeq; exact O.odd_disjoint_zero i
          · have hij : i ≠ j := fun h ↦ hAB (by rw [h])
            exact (O.odd_pairwise_disjoint i j hij).1
          · by_cases hij : i = j
            · subst hij; exact O.odd_disjoint_neg i
            · exact (O.odd_pairwise_disjoint i j hij).2
        · rcases hB with hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · have hBeq : B = O.zeroBlock := by
              split_ifs at hB0 with hne
              · exact Finset.mem_singleton.mp hB0
              · exact absurd hB0 (Finset.notMem_empty B)
            subst hBeq; exact hneg_zero i
          · by_cases hij : i = j
            · subst hij; exact (O.odd_disjoint_neg i).symm
            · exact (O.odd_pairwise_disjoint j i (Ne.symm hij)).2.symm
          · have hij : i ≠ j := fun h ↦ hAB (by rw [h])
            exact hneg_neg i j hij
      sup_parts := by
        rw [← O.covers, Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, id_eq]
        constructor
        · rintro ⟨B, hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩), hxB⟩
          · left
            split_ifs at hB0 with hne
            · rwa [Finset.mem_singleton.mp hB0] at hxB
            · exact absurd hB0 (Finset.notMem_empty B)
          · exact Or.inr ⟨j, Or.inl hxB⟩
          · exact Or.inr ⟨j, Or.inr hxB⟩
        · rintro (hx0 | ⟨j, hx1 | hx2⟩)
          · have hne : O.zeroBlock.Nonempty := ⟨x, hx0⟩
            refine ⟨O.zeroBlock, Or.inl ?_, hx0⟩
            simp only [hne, ↓reduceIte, Finset.mem_singleton]
          · exact ⟨O.oddBlocks j, Or.inr (Or.inl ⟨j, rfl⟩), hx1⟩
          · exact ⟨negBlock (O.oddBlocks j), Or.inr (Or.inr ⟨j, rfl⟩), hx2⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or]
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with hne
          · rw [Finset.mem_singleton]; exact hne.ne_empty.symm
          · exact Finset.notMem_empty _
        · rintro ⟨j, hj⟩; exact (O.odd_nonempty j).ne_empty hj
        · rintro ⟨j, hj⟩
          apply (O.odd_nonempty j).ne_empty
          have h' := congrArg negBlock hj
          rwa [negBlock_negBlock, negBlock_empty] at h' }
  neg_mem := by
    intro B hB
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hB ⊢
    rcases hB with hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · left
      split_ifs at hB0 with hne
      · rw [Finset.mem_singleton.mp hB0, O.zero_neg]
        simp only [hne, ↓reduceIte, Finset.mem_singleton]
      · exact absurd hB0 (Finset.notMem_empty B)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, (negBlock_negBlock (O.oddBlocks j)).symm⟩)
  zero_unique := by
    intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
    have hnot_odd : ∀ j : Fin k, negBlock (O.oddBlocks j) ≠ O.oddBlocks j := by
      intro j h
      obtain ⟨x, hx⟩ := O.odd_nonempty j
      exact Finset.disjoint_left.mp (O.odd_disjoint_neg j) hx (h.symm ▸ hx)
    have hnot_neg :
        ∀ j : Fin k, negBlock (negBlock (O.oddBlocks j)) ≠ negBlock (O.oddBlocks j) := by
      intro j h
      rw [negBlock_negBlock] at h
      exact hnot_odd j h.symm
    have honly : ∀ B,
        B ∈ ((if O.zeroBlock.Nonempty then {O.zeroBlock} else ∅) ∪
            (Finset.univ.image O.oddBlocks ∪
              Finset.univ.image (fun j : Fin k ↦ negBlock (O.oddBlocks j)))) →
        negBlock B = B → B = O.zeroBlock := by
      intro B hB hBneg
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hB
      rcases hB with hB0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · split_ifs at hB0 with hne
        · exact Finset.mem_singleton.mp hB0
        · exact absurd hB0 (Finset.notMem_empty B)
      · exact absurd hBneg (hnot_odd j)
      · exact absurd hBneg (hnot_neg j)
    rw [honly B₁ hB₁ hneg₁, honly B₂ hB₂ hneg₂]

/-- Explicit block finset of `O.toTypeBPartition`. -/
@[simp, grind =] theorem parts_toTypeBPartition {n k : ℕ} (O : TypeBOrderedPartition n k) :
    O.toTypeBPartition.partition.parts =
      (if O.zeroBlock.Nonempty then {O.zeroBlock} else ∅) ∪
        (Finset.univ.image O.oddBlocks ∪
          Finset.univ.image (fun j : Fin k ↦ negBlock (O.oddBlocks j))) := by rfl

/-- The underlying type-$B$ partition of `O : TypeBOrderedPartition n k` has `k` representative
non-zero blocks. -/
@[simp, grind =] theorem numNonZeroBlocks_toTypeBPartition {n k : ℕ}
    (O : TypeBOrderedPartition n k) : O.toTypeBPartition.numNonZeroBlocks = k := by
  suffices h2 : 2 * O.toTypeBPartition.numNonZeroBlocks = 2 * k by omega
  rw [numNonZeroBlocks_def, ← card_nonZeroBlocks_eq_two_mul_card_repBlocks]
  have hnot_odd : ∀ j : Fin k, negBlock (O.oddBlocks j) ≠ O.oddBlocks j := by
    intro j h
    obtain ⟨x, hx⟩ := O.odd_nonempty j
    exact Finset.disjoint_left.mp (O.odd_disjoint_neg j) hx (h.symm ▸ hx)
  have hnz : O.toTypeBPartition.nonZeroBlocks =
      Finset.univ.image O.oddBlocks ∪
        Finset.univ.image (fun j : Fin k ↦ negBlock (O.oddBlocks j)) := by
    ext B
    simp only [mem_nonZeroBlocks_iff, parts_toTypeBPartition, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hB0 | hrest, hne⟩
      · exfalso
        split_ifs at hB0 with h0
        · rw [Finset.mem_singleton.mp hB0] at hne
          exact hne O.zero_neg
        · exact Finset.notMem_empty B hB0
      · exact hrest
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Or.inr (Or.inl ⟨j, rfl⟩), hnot_odd j⟩
      · refine ⟨Or.inr (Or.inr ⟨j, rfl⟩), fun h ↦ hnot_odd j ?_⟩
        rw [negBlock_negBlock] at h
        exact h.symm
  have hdisj : Disjoint (Finset.univ.image O.oddBlocks)
      (Finset.univ.image (fun j : Fin k ↦ negBlock (O.oddBlocks j))) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨i, -, rfl⟩ := h1
    obtain ⟨j, -, hj⟩ := h2
    obtain ⟨x, hx⟩ := O.odd_nonempty i
    have hx' : x ∈ negBlock (O.oddBlocks j) := hj.symm ▸ hx
    by_cases hij : i = j
    · subst hij
      exact Finset.disjoint_left.mp (O.odd_disjoint_neg i) hx hx'
    · exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hij).2 hx hx'
  have hinj1 : Function.Injective O.oddBlocks := by
    intro i j h
    by_contra hij
    obtain ⟨x, hx⟩ := O.odd_nonempty i
    exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hij).1 hx (h ▸ hx)
  have hinj2 : Function.Injective (fun j : Fin k ↦ negBlock (O.oddBlocks j)) :=
    negBlock_injective.comp hinj1
  rw [hnz, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin, two_mul]

/-- Construct an ordered type-$B$ partition from a type-$B$ partition `P` with `k` representative
non-zero blocks, a bijection `σ : Fin k ≃ P.repBlocks`, and a sign vector `ε : Fin k → Bool`
choosing between `B` (`false`) and `-B` (`true`) for each block pair. -/
private def ofPartitionData {n k : ℕ} (P : TypeBPartition n)
    (σ : Fin k ≃ {B // B ∈ P.repBlocks}) (ε : Fin k → Bool) :
    TypeBOrderedPartition n k where
  zeroBlock := P.zeroBlock
  oddBlocks := fun j ↦ if ε j then negBlock (σ j).val else (σ j).val
  zero_subset := P.zeroBlock_subset_signedRange
  zero_neg := P.negBlock_zeroBlock
  odd_nonempty := fun j ↦ by
    have hmem : (σ j).val ∈ P.partition.parts :=
      ((mem_nonZeroBlocks_iff P _).mp ((mem_repBlocks_iff P _).mp (σ j).property).1).1
    split_ifs
    · exact P.nonempty_of_mem_parts (P.neg_mem hmem)
    · exact P.nonempty_of_mem_parts hmem
  odd_subset := fun j ↦ by
    have hmem : (σ j).val ∈ P.partition.parts :=
      ((mem_nonZeroBlocks_iff P _).mp ((mem_repBlocks_iff P _).mp (σ j).property).1).1
    split_ifs
    · exact P.partition.le (P.neg_mem hmem)
    · exact P.partition.le hmem
  odd_disjoint_neg := fun j ↦ by
    have hnz : (σ j).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ j).property).1
    split_ifs
    · rw [negBlock_negBlock]
      exact (P.disjoint_negBlock_of_mem_nonZeroBlocks hnz).symm
    · exact P.disjoint_negBlock_of_mem_nonZeroBlocks hnz
  odd_disjoint_zero := fun j ↦ by
    have hnz : (σ j).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ j).property).1
    have hmem : (σ j).val ∈ P.partition.parts := ((mem_nonZeroBlocks_iff P _).mp hnz).1
    have hne : negBlock (σ j).val ≠ (σ j).val := ((mem_nonZeroBlocks_iff P _).mp hnz).2
    rw [Finset.disjoint_left]
    intro x hx hx0
    rw [zeroBlock_def, Finset.mem_biUnion] at hx0
    obtain ⟨Z, hZ, hxZ⟩ := hx0
    have hZmem := ((mem_zeroBlockSet_iff P Z).mp hZ).1
    have hZneg := ((mem_zeroBlockSet_iff P Z).mp hZ).2
    split_ifs at hx
    · have heq := P.partition.eq_of_mem_parts (P.neg_mem hmem) hZmem hx hxZ
      have h' := congrArg negBlock heq
      rw [negBlock_negBlock, hZneg] at h'
      exact hne (heq.trans h'.symm)
    · have heq := P.partition.eq_of_mem_parts hmem hZmem hx hxZ
      exact hne (heq ▸ hZneg)
  odd_pairwise_disjoint := fun i j hij ↦ by
    have hnz_i : (σ i).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ i).property).1
    have hnz_j : (σ j).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ j).property).1
    have hmem_i : (σ i).val ∈ P.partition.parts := ((mem_nonZeroBlocks_iff P _).mp hnz_i).1
    have hmem_j : (σ j).val ∈ P.partition.parts := ((mem_nonZeroBlocks_iff P _).mp hnz_j).1
    have hne_rep : (σ i).val ≠ (σ j).val := fun h ↦ hij (σ.injective (Subtype.ext h))
    have hne_neg : (σ i).val ≠ negBlock (σ j).val := by
      intro h
      have hrep_i : IsRepBlock (σ i).val := ((mem_repBlocks_iff P _).mp (σ i).property).2
      have hrep_j : IsRepBlock (σ j).val := ((mem_repBlocks_iff P _).mp (σ j).property).2
      rcases P.isRepBlock_xor_negBlock hnz_j with ⟨-, hnot⟩ | ⟨hnot, -⟩
      · exact hnot (h ▸ hrep_i)
      · exact hnot hrep_j
    have hne_neg' : negBlock (σ i).val ≠ (σ j).val := fun h ↦
      hne_neg (by
        have h' := congrArg negBlock h
        rwa [negBlock_negBlock] at h')
    have hne_neg_neg : negBlock (σ i).val ≠ negBlock (σ j).val := fun h ↦
      hne_rep (negBlock_injective h)
    cases ε i <;> cases ε j <;> simp only [Bool.false_eq_true, ↓reduceIte, negBlock_negBlock]
    · exact ⟨P.partition.disjoint hmem_i hmem_j hne_rep,
        P.partition.disjoint hmem_i (P.neg_mem hmem_j) hne_neg⟩
    · exact ⟨P.partition.disjoint hmem_i (P.neg_mem hmem_j) hne_neg,
        P.partition.disjoint hmem_i hmem_j hne_rep⟩
    · exact ⟨P.partition.disjoint (P.neg_mem hmem_i) hmem_j hne_neg',
        P.partition.disjoint (P.neg_mem hmem_i) (P.neg_mem hmem_j) hne_neg_neg⟩
    · exact ⟨P.partition.disjoint (P.neg_mem hmem_i) (P.neg_mem hmem_j) hne_neg_neg,
        P.partition.disjoint (P.neg_mem hmem_i) hmem_j hne_neg'⟩
  covers := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_union] at hx
      rcases hx with hx0 | hxnz
      · exact P.zeroBlock_subset_signedRange hx0
      · rw [Finset.mem_biUnion] at hxnz
        obtain ⟨j, -, hxj⟩ := hxnz
        have hmem : (σ j).val ∈ P.partition.parts :=
          ((mem_nonZeroBlocks_iff P _).mp ((mem_repBlocks_iff P _).mp (σ j).property).1).1
        rw [Finset.mem_union] at hxj
        cases hε : ε j
        · rw [hε] at hxj
          simp only [Bool.false_eq_true, ↓reduceIte] at hxj
          rcases hxj with hx1 | hx2
          · exact P.partition.le hmem hx1
          · exact P.partition.le (P.neg_mem hmem) hx2
        · rw [hε] at hxj
          simp only [↓reduceIte, negBlock_negBlock] at hxj
          rcases hxj with hx1 | hx2
          · exact P.partition.le (P.neg_mem hmem) hx1
          · exact P.partition.le hmem hx2
    · intro hx
      have hBmem : P.partition.part x ∈ P.partition.parts := P.partition.part_mem.mpr hx
      have hxB : x ∈ P.partition.part x := P.partition.mem_part hx
      rw [Finset.mem_union]
      by_cases hneg : negBlock (P.partition.part x) = P.partition.part x
      · left
        rw [zeroBlock_def, Finset.mem_biUnion]
        exact ⟨P.partition.part x, (mem_zeroBlockSet_iff P _).mpr ⟨hBmem, hneg⟩, hxB⟩
      · right
        have hnz : P.partition.part x ∈ P.nonZeroBlocks :=
          (mem_nonZeroBlocks_iff P _).mpr ⟨hBmem, hneg⟩
        rcases P.isRepBlock_xor_negBlock hnz with ⟨hrep, -⟩ | ⟨-, hrepneg⟩
        · have hrep_mem : P.partition.part x ∈ P.repBlocks :=
            (mem_repBlocks_iff P _).mpr ⟨hnz, hrep⟩
          let j := σ.symm ⟨P.partition.part x, hrep_mem⟩
          have hσj : (σ j).val = P.partition.part x := by simp [j]
          rw [Finset.mem_biUnion]
          refine ⟨j, Finset.mem_univ j, ?_⟩
          rw [Finset.mem_union]
          cases ε j <;> simp only [Bool.false_eq_true, ↓reduceIte, negBlock_negBlock, hσj]
          · exact Or.inl hxB
          · exact Or.inr hxB
        · have hnegnz : negBlock (P.partition.part x) ∈ P.nonZeroBlocks :=
            (mem_nonZeroBlocks_iff P _).mpr
              ⟨P.neg_mem hBmem, fun h ↦ hneg (by
                rw [negBlock_negBlock] at h
                exact h.symm)⟩
          have hrep_mem : negBlock (P.partition.part x) ∈ P.repBlocks :=
            (mem_repBlocks_iff P _).mpr ⟨hnegnz, hrepneg⟩
          let j := σ.symm ⟨negBlock (P.partition.part x), hrep_mem⟩
          have hσj : (σ j).val = negBlock (P.partition.part x) := by simp [j]
          rw [Finset.mem_biUnion]
          refine ⟨j, Finset.mem_univ j, ?_⟩
          rw [Finset.mem_union]
          cases ε j <;> simp only [Bool.false_eq_true, ↓reduceIte, negBlock_negBlock, hσj]
          · exact Or.inr hxB
          · exact Or.inl hxB

/-- Exact cardinality of the set of ordered set partitions of $[n]$ of type $B$ having $k$
non-zero block pairs (Sagan–Swanson):
$$
  |\mathrm{TypeBOrderedPartition}(n, k)| = 2^k k!\, S^B(n, k).
$$ -/
theorem card_eq_two_pow_mul_factorial_mul_stirlingB (n k : ℕ) :
    Fintype.card (TypeBOrderedPartition n k) = 2 ^ k * k.factorial * stirlingB n k := by
  set T := Finset.univ.filter (fun P : TypeBPartition n ↦ P.numNonZeroBlocks = k)
  have hmaps : ∀ O ∈ (Finset.univ : Finset (TypeBOrderedPartition n k)),
      O.toTypeBPartition ∈ T := fun O _ ↦ by
    simp [T]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ P ∈ T,
      #{O : TypeBOrderedPartition n k | O.toTypeBPartition = P} = 2 ^ k * k.factorial := by
    intro P hP
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hcard_rep : Fintype.card {B : Finset ℤ // B ∈ P.repBlocks} = k := by
      rw [Fintype.card_coe, ← numNonZeroBlocks_def, hP]
    have hbij :
        Fintype.card ((Fin k ≃ {B : Finset ℤ // B ∈ P.repBlocks}) × (Fin k → Bool)) =
          #{O : TypeBOrderedPartition n k | O.toTypeBPartition = P} := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p _ ↦ ofPartitionData P p.1 p.2) ?_ ?_ ?_
      · rintro ⟨σ, ε⟩ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext : 1
        apply Finpartition.ext
        ext B
        simp only [parts_toTypeBPartition, ofPartitionData, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (h0 | (⟨j, rfl⟩ | ⟨j, rfl⟩))
          · split_ifs at h0 with hne
            · rw [Finset.mem_singleton.mp h0]
              obtain ⟨x, hx⟩ := hne
              rw [zeroBlock_def, Finset.mem_biUnion] at hx
              obtain ⟨Z, hZ, -⟩ := hx
              exact P.zeroBlock_mem_parts_of_nonempty ⟨Z, hZ⟩
            · exact absurd h0 (Finset.notMem_empty B)
          · have hmem : (σ j).val ∈ P.partition.parts :=
              ((mem_nonZeroBlocks_iff P _).mp ((mem_repBlocks_iff P _).mp (σ j).property).1).1
            cases ε j <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact hmem
            · exact P.neg_mem hmem
          · have hmem : (σ j).val ∈ P.partition.parts :=
              ((mem_nonZeroBlocks_iff P _).mp ((mem_repBlocks_iff P _).mp (σ j).property).1).1
            cases ε j <;> simp only [Bool.false_eq_true, ↓reduceIte, negBlock_negBlock]
            · exact P.neg_mem hmem
            · exact hmem
        · intro hB
          by_cases hneg : negBlock B = B
          · left
            have hZeq : P.zeroBlock = B :=
              P.zeroBlock_eq_of_mem_zeroBlockSet ((mem_zeroBlockSet_iff P B).mpr ⟨hB, hneg⟩)
            have hneB : B.Nonempty := P.nonempty_of_mem_parts hB
            rw [hZeq]
            simp only [hneB, ↓reduceIte, Finset.mem_singleton]
          · right
            have hnz : B ∈ P.nonZeroBlocks := (mem_nonZeroBlocks_iff P B).mpr ⟨hB, hneg⟩
            rcases P.isRepBlock_xor_negBlock hnz with ⟨hrep, -⟩ | ⟨-, hrepneg⟩
            · let j := σ.symm ⟨B, (mem_repBlocks_iff P B).mpr ⟨hnz, hrep⟩⟩
              have hσj : (σ j).val = B := by simp [j]
              cases hε : ε j
              · exact Or.inl ⟨j, by simp [hε, hσj]⟩
              · exact Or.inr ⟨j, by simp [hε, hσj]⟩
            · have hnegnz : negBlock B ∈ P.nonZeroBlocks :=
                (mem_nonZeroBlocks_iff P _).mpr
                  ⟨P.neg_mem hB, fun h ↦ hneg (by
                    rw [negBlock_negBlock] at h
                    exact h.symm)⟩
              let j := σ.symm ⟨negBlock B, (mem_repBlocks_iff P _).mpr ⟨hnegnz, hrepneg⟩⟩
              have hσj : (σ j).val = negBlock B := by simp [j]
              cases hε : ε j
              · exact Or.inr ⟨j, by simp [hε, hσj]⟩
              · exact Or.inl ⟨j, by simp [hε, hσj]⟩
      · rintro ⟨σ₁, ε₁⟩ _ ⟨σ₂, ε₂⟩ _ h
        have hodd : ∀ j : Fin k,
            (if ε₁ j then negBlock (σ₁ j).val else (σ₁ j).val) =
              (if ε₂ j then negBlock (σ₂ j).val else (σ₂ j).val) := fun j ↦
          congrFun (congrArg TypeBOrderedPartition.oddBlocks h) j
        have hε : ε₁ = ε₂ := by
          funext j
          have hj := hodd j
          have hrep1 : IsRepBlock (σ₁ j).val := ((mem_repBlocks_iff P _).mp (σ₁ j).property).2
          have hrep2 : IsRepBlock (σ₂ j).val := ((mem_repBlocks_iff P _).mp (σ₂ j).property).2
          have hnz1 : (σ₁ j).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ₁ j).property).1
          have hnz2 : (σ₂ j).val ∈ P.nonZeroBlocks := ((mem_repBlocks_iff P _).mp (σ₂ j).property).1
          cases h1 : ε₁ j <;> cases h2 : ε₂ j
          · rfl
          · exfalso
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hj
            rcases P.isRepBlock_xor_negBlock hnz2 with ⟨-, hnot⟩ | ⟨hnot, -⟩
            · exact hnot (hj ▸ hrep1)
            · exact hnot hrep2
          · exfalso
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hj
            rcases P.isRepBlock_xor_negBlock hnz1 with ⟨-, hnot⟩ | ⟨hnot, -⟩
            · exact hnot (hj.symm ▸ hrep2)
            · exact hnot hrep1
          · rfl
        subst hε
        have hσ : σ₁ = σ₂ := by
          apply Equiv.ext
          intro j
          apply Subtype.ext
          have hj := hodd j
          cases h1 : ε₁ j <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hj
          · exact hj
          · exact negBlock_injective hj
        subst hσ
        rfl
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO
        subst hO
        have hodd_nz : ∀ j : Fin k, O.oddBlocks j ∈ O.toTypeBPartition.nonZeroBlocks := by
          intro j
          rw [mem_nonZeroBlocks_iff]
          refine ⟨by simp [parts_toTypeBPartition], fun h ↦ ?_⟩
          obtain ⟨x, hx⟩ := O.odd_nonempty j
          exact Finset.disjoint_left.mp (O.odd_disjoint_neg j) hx (h.symm ▸ hx)
        let repOf : Fin k → {B // B ∈ O.toTypeBPartition.repBlocks} := fun j ↦
          if hrep : IsRepBlock (O.oddBlocks j) then
            ⟨O.oddBlocks j, (mem_repBlocks_iff _ _).mpr ⟨hodd_nz j, hrep⟩⟩
          else
            ⟨negBlock (O.oddBlocks j), by
              rw [mem_repBlocks_iff]
              refine ⟨?_, ?_⟩
              · rw [mem_nonZeroBlocks_iff]
                refine ⟨O.toTypeBPartition.neg_mem ((mem_nonZeroBlocks_iff _ _).mp (hodd_nz j)).1,
                  fun h ↦ ((mem_nonZeroBlocks_iff _ _).mp (hodd_nz j)).2 (by
                    rw [negBlock_negBlock] at h
                    exact h.symm)⟩
              · rcases O.toTypeBPartition.isRepBlock_xor_negBlock (hodd_nz j) with
                  ⟨hr, -⟩ | ⟨-, hrn⟩
                · exact absurd hr hrep
                · exact hrn⟩
        let ε : Fin k → Bool := fun j ↦ !decide (IsRepBlock (O.oddBlocks j))
        have hrepOf_inj : Function.Injective repOf := by
          intro i j hij
          by_contra hne
          have hval : (repOf i).val = (repOf j).val := congrArg Subtype.val hij
          dsimp only [repOf] at hval
          split_ifs at hval <;> simp only at hval
          · obtain ⟨x, hx⟩ := O.odd_nonempty i
            exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hne).1 hx (hval ▸ hx)
          · obtain ⟨x, hx⟩ := O.odd_nonempty i
            exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hne).2 hx (hval ▸ hx)
          · obtain ⟨x, hx⟩ := O.odd_nonempty j
            exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint j i (Ne.symm hne)).2 hx
              (hval.symm ▸ hx)
          · have heq := negBlock_injective hval
            obtain ⟨x, hx⟩ := O.odd_nonempty i
            exact Finset.disjoint_left.mp (O.odd_pairwise_disjoint i j hne).1 hx (heq ▸ hx)
        have hrepOf_bij : Function.Bijective repOf := by
          refine (Fintype.bijective_iff_injective_and_card repOf).mpr ⟨hrepOf_inj, ?_⟩
          rw [Fintype.card_fin, hcard_rep]
        let σ := Equiv.ofBijective repOf hrepOf_bij
        refine ⟨(σ, ε), Finset.mem_univ _, ?_⟩
        ext : 1
        · dsimp only [ofPartitionData]
          ext x
          rw [zeroBlock_def, Finset.mem_biUnion]
          constructor
          · rintro ⟨Z, hZ, hxZ⟩
            have hZ' := (mem_zeroBlockSet_iff _ Z).mp hZ
            have hZeq : Z = O.zeroBlock := by
              have hnot_odd : ∀ j : Fin k, negBlock (O.oddBlocks j) ≠ O.oddBlocks j :=
                fun j h ↦ by
                  obtain ⟨y, hy⟩ := O.odd_nonempty j
                  exact Finset.disjoint_left.mp (O.odd_disjoint_neg j) hy (h.symm ▸ hy)
              have hmemZ := hZ'.1
              simp only [parts_toTypeBPartition, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and] at hmemZ
              rcases hmemZ with h0 | (⟨j, rfl⟩ | ⟨j, rfl⟩)
              · split_ifs at h0 with hne
                · exact Finset.mem_singleton.mp h0
                · exact absurd h0 (Finset.notMem_empty Z)
              · exact absurd hZ'.2 (hnot_odd j)
              · have hneg' := hZ'.2
                rw [negBlock_negBlock] at hneg'
                exact absurd hneg'.symm (hnot_odd j)
            rwa [hZeq] at hxZ
          · intro hx0
            have hne0 : O.zeroBlock.Nonempty := ⟨x, hx0⟩
            refine ⟨O.zeroBlock, ?_, hx0⟩
            rw [mem_zeroBlockSet_iff]
            refine ⟨?_, O.zero_neg⟩
            simp only [parts_toTypeBPartition, Finset.mem_union, hne0, ↓reduceIte,
              Finset.mem_singleton, true_or]
        · funext j
          dsimp only [ofPartitionData, σ, Equiv.ofBijective_apply, repOf, ε]
          by_cases hr : IsRepBlock (O.oddBlocks j) <;> simp [hr]
    have hcard_equiv :
        Fintype.card (Fin k ≃ {B : Finset ℤ // B ∈ P.repBlocks}) = k.factorial := by
      rw [Fintype.card_congr
          (Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq hcard_rep)),
        Fintype.card_perm, Fintype.card_fin]
    rw [← hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      hcard_equiv, mul_comm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, ← stirlingB_def]

/-! ### Concrete witness at $(n, k) = (2, 1)$ -/

/-- Explicit ordered set partition $(\{1, -1\}, \{2\}, \{-2\})$ of $[2]$ of type $B$ with $k = 1$
non-zero block pair and nonempty zero block $\{1, -1\}$. -/
def exampleOrderedPartitionTwoOne : TypeBOrderedPartition 2 1 where
  zeroBlock := {1, -1}
  oddBlocks := fun _ ↦ {2}
  zero_subset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_signedRange_iff]
    omega
  zero_neg := by
    ext x
    simp only [mem_negBlock_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  odd_nonempty := fun _ ↦ Finset.singleton_nonempty 2
  odd_subset := fun _ x hx ↦ by
    rw [Finset.mem_singleton] at hx
    rw [mem_signedRange_iff]
    omega
  odd_disjoint_neg := fun _ ↦ by simp
  odd_disjoint_zero := fun _ ↦ by simp
  odd_pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  covers := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, exists_const, negBlock_singleton, mem_signedRange_iff]
    omega

/-- Exact count $|\mathrm{TypeBOrderedPartition}(2, 1)| = 2^1 \cdot 1! \cdot S^B(2, 1) = 8$. -/
theorem card_typeBOrderedPartition_two_one :
    Fintype.card (TypeBOrderedPartition 2 1) = 8 := by
  rw [card_eq_two_pow_mul_factorial_mul_stirlingB, stirlingB_two_one]
  rfl

end TypeBOrderedPartition

end Combinatorics
