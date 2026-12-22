module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.PartialSemigroup

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Semigroup

/-!
# Stronger Central Sets Theorem and Block Sequence Partial Semigroups

This module develops the block-sequence partial semigroup framework of Hindman--Strauss and proves
De--Hindman--Strauss's Stronger Central Sets Theorem together with Furstenberg's Central Sets
Theorem in Lean with standard Lean axioms:

1. **Block sequences (`Hindman.BlockSeq`)**: nonempty finite lists `(H₁, …, Hₘ)` of nonempty finite
   subsets of `ℕ+` satisfying `max Hⱼ < min Hⱼ₊₁`, endowed with partial concatenation
   `PartialSemigroup Hindman.BlockSeq`, adequacy
   (`PartialSemigroup.IsAdequate Hindman.BlockSeq`), and characterization of
   `Hindman.deltaSet Hindman.BlockSeq`.
2. **Ordered block evaluations (`Hindman.blockListEval`, `Hindman.blockSeqEval`,
   `Hindman.blockEvalSet`, and `@[to_additive]` additive forms)**: evaluation of block sequences
   with coefficient tuples `a : Fin (bs.blocks.length + 1) → S` in arbitrary semigroups,
   associative concatenation identities, and commutative collapse over `bs.unionFinset`.
3. **Hindman--Strauss Lemmas 14.8.2--14.8.3 (`Hindman.blockEvalSet_mem_of_isPiecewiseSyndeticSet`,
   `Hindman.blockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet`)**: for any piecewise syndetic
   subset `A ⊆ S` of a semigroup `S`, any finite `F ⊆ (ℕ+ → S)`, and any idempotent
   `p ∈ δ(BlockSeq)`, `blockEvalSet A F ∈ p`.
4. **De--Hindman--Strauss Stronger Central Sets Theorem (`Set.IsAddCentralSet.exists_stronger`)
   and Furstenberg Central Sets Theorem (`Set.IsAddCentralSet.exists_centralSetsTheorem`,
   `Set.IsAddCentralSet.exists_centralSetsTheorem_pnat`)**: complete proofs for arbitrary
   commutative additive semigroups and `ℕ+`, with concrete `[Nontrivial]` witnesses on `ℕ+`.

## Main declarations

- `Hindman.BlockSeq`, `Hindman.BlockSeq.single`, `Hindman.BlockSeq.append`,
  `Hindman.BlockSeq.unionFinset`, `Hindman.BlockSeq.instPartialSemigroup`,
  `Hindman.BlockSeq.instIsAdequatePartialSemigroup`,
  `Hindman.BlockSeq.mem_deltaSet_iff_forall_minElem_gt`.
- `Hindman.blockListEval`, `Hindman.blockListAddEval`, `Hindman.blockSeqEval`,
  `Hindman.blockSeqAddEval`, `Hindman.blockEvalSet`, `Hindman.blockAddEvalSet`,
  `Hindman.blockSeqEval_append`, `Hindman.blockSeqAddEval_append`,
  `Hindman.blockSeqEval_eq_blockCoeffProd_mul`,
  `Hindman.blockSeqAddEval_eq_blockCoeffSum_add`.
- `Hindman.blockEvalSet_mem_of_isPiecewiseSyndeticSet`,
  `Hindman.blockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet`.
- `Set.IsAddCentralSet.exists_stronger`, `Set.IsAddCentralSet.exists_centralSetsTheorem`,
  `Set.IsAddCentralSet.exists_centralSetsTheorem_pnat`,
  `Hindman.exists_nontrivial_strongerTheorem_witnesses`.

## References

* Pintu Debnath, Sayan Goswami, Chunlin Liu, *The Interplay between Additive and Multiplicative
  Central Sets Theorems*, arXiv:2506.00369 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open PaperLib (PartialSemigroup)

namespace Hindman

/-! ### 1. Disjoint Block Sequences as an Adequate Partial Semigroup -/

/-- A finite nonempty sequence `(H₁, …, Hₘ)` of nonempty finite subsets of `ℕ+` with strictly
increasing block separation `max Hⱼ < min Hⱼ₊₁`. -/
@[ext]
structure BlockSeq : Type where
  /-- Underlying nonempty list of blocks. -/
  blocks : List (Finset ℕ+)
  /-- The block list is nonempty. -/
  blocks_ne_nil : blocks ≠ []
  /-- Every block in `blocks` is nonempty. -/
  mem_nonempty : ∀ K ∈ blocks, K.Nonempty
  /-- Adjacent blocks satisfy `max Hⱼ < min Hⱼ₊₁`. -/
  chain_lt : ∀ i (hi : i + 1 < blocks.length),
    ∀ a ∈ blocks[i], ∀ b ∈ blocks[i + 1], a < b

namespace BlockSeq

/-- Length of a `BlockSeq`. -/
def length (bs : BlockSeq) : ℕ := bs.blocks.length

@[simp]
theorem length_eq (bs : BlockSeq) : bs.length = bs.blocks.length := rfl

theorem length_pos (bs : BlockSeq) : 0 < bs.length :=
  List.length_pos_of_ne_nil bs.blocks_ne_nil

/-- First block of a `BlockSeq`. -/
def head (bs : BlockSeq) : Finset ℕ+ := bs.blocks.head bs.blocks_ne_nil

theorem head_nonempty (bs : BlockSeq) : bs.head.Nonempty :=
  bs.mem_nonempty _ (List.head_mem bs.blocks_ne_nil)

/-- Last block of a `BlockSeq`. -/
def last (bs : BlockSeq) : Finset ℕ+ := bs.blocks.getLast bs.blocks_ne_nil

theorem last_nonempty (bs : BlockSeq) : bs.last.Nonempty :=
  bs.mem_nonempty _ (List.getLast_mem bs.blocks_ne_nil)

/-- Minimum element of the first block of a `BlockSeq`. -/
def minElem (bs : BlockSeq) : ℕ+ := bs.head.min' bs.head_nonempty

/-- Maximum element of the last block of a `BlockSeq`. -/
def maxElem (bs : BlockSeq) : ℕ+ := bs.last.max' bs.last_nonempty

theorem minElem_le_of_mem_head {bs : BlockSeq} {a : ℕ+} (ha : a ∈ bs.head) :
    bs.minElem ≤ a :=
  Finset.min'_le bs.head a ha

theorem le_maxElem_of_mem_last {bs : BlockSeq} {a : ℕ+} (ha : a ∈ bs.last) :
    a ≤ bs.maxElem :=
  Finset.le_max' bs.last a ha

/-- Singleton block sequence `[K]` for a nonempty `K : Finset ℕ+`. -/
def single (K : Finset ℕ+) (hK : K.Nonempty) : BlockSeq where
  blocks := [K]
  blocks_ne_nil := List.cons_ne_nil K []
  mem_nonempty L hL := by simp only [List.mem_singleton] at hL; subst hL; exact hK
  chain_lt i hi := by simp at hi

@[simp]
theorem blocks_single (K : Finset ℕ+) (hK : K.Nonempty) : (single K hK).blocks = [K] := rfl

@[simp]
theorem minElem_single (K : Finset ℕ+) (hK : K.Nonempty) :
    (single K hK).minElem = K.min' hK := rfl

@[simp]
theorem maxElem_single (K : Finset ℕ+) (hK : K.Nonempty) :
    (single K hK).maxElem = K.max' hK := rfl

/-- Strict separation extends to all pairs of indices `i < j` in a `BlockSeq`. -/
theorem chain_lt_of_lt (bs : BlockSeq) {i j : ℕ} (hi : i < bs.blocks.length)
    (hj : j < bs.blocks.length) (hij : i < j) :
    ∀ a ∈ bs.blocks[i], ∀ b ∈ bs.blocks[j], a < b := by
  induction j generalizing i with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    intro a ha b hb
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hij' | rfl
    · have hj_len : j < bs.blocks.length := Nat.lt_of_succ_lt hj
      obtain ⟨c, hc⟩ := bs.mem_nonempty _ (List.getElem_mem hj_len)
      exact (ih hi hj_len hij' a ha c hc).trans (bs.chain_lt j hj c hc b hb)
    · exact bs.chain_lt i hj a ha b hb

/-- Concatenation of two block sequences `bs₁` and `bs₂` when `bs₁.maxElem < bs₂.minElem`. -/
def append (bs₁ bs₂ : BlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) : BlockSeq where
  blocks := bs₁.blocks ++ bs₂.blocks
  blocks_ne_nil := List.append_ne_nil_of_left_ne_nil bs₁.blocks_ne_nil bs₂.blocks
  mem_nonempty L hL := (List.mem_append.mp hL).elim (bs₁.mem_nonempty L) (bs₂.mem_nonempty L)
  chain_lt i hi a ha b hb := by
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < bs₁.blocks.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt h1)] at ha
      rw [List.getElem_append_left h1] at hb
      exact bs₁.chain_lt i h1 a ha b hb
    · by_cases h1eq : i + 1 = bs₁.blocks.length
      · have hi1 : i < bs₁.blocks.length := by omega
        have hi0 : i = bs₁.blocks.length - 1 := by omega
        rw [List.getElem_append_left hi1] at ha
        rw [List.getElem_append_right (by omega)] at hb
        simp only [h1eq, Nat.sub_self] at hb
        have ha' : a ∈ bs₁.last := by
          rw [last, List.getLast_eq_getElem]
          simpa [hi0] using ha
        have hb' : b ∈ bs₂.head := by
          rw [head, List.head_eq_getElem_zero]
          exact hb
        exact (le_maxElem_of_mem_last ha').trans_lt
          (hlt.trans_le (minElem_le_of_mem_head hb'))
      · have hi_ge : bs₁.blocks.length ≤ i := by omega
        have hi2 : i - bs₁.blocks.length + 1 < bs₂.blocks.length := by omega
        rw [List.getElem_append_right hi_ge] at ha
        rw [List.getElem_append_right (by omega)] at hb
        have hidx : i + 1 - bs₁.blocks.length = i - bs₁.blocks.length + 1 := by omega
        have hb' : b ∈ bs₂.blocks[i - bs₁.blocks.length + 1] := by simpa [hidx] using hb
        exact bs₂.chain_lt (i - bs₁.blocks.length) hi2 a ha b hb'

@[simp]
theorem blocks_append (bs₁ bs₂ : BlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).blocks = bs₁.blocks ++ bs₂.blocks := rfl

@[simp]
theorem minElem_append (bs₁ bs₂ : BlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).minElem = bs₁.minElem := by
  simp only [minElem, head, List.head_eq_getElem_zero, blocks_append]
  congr 1
  simp only [List.getElem_append_left bs₁.length_pos]
  rfl

@[simp]
theorem maxElem_append (bs₁ bs₂ : BlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).maxElem = bs₂.maxElem := by
  simp only [maxElem, last]
  congr 1
  exact List.getLast_append_of_ne_nil _ bs₂.blocks_ne_nil

/-- Disjoint union of all blocks of a `BlockSeq`. -/
def unionFinset (bs : BlockSeq) : Finset ℕ+ :=
  bs.blocks.foldr (· ∪ ·) ∅

theorem unionFinset_nonempty (bs : BlockSeq) : bs.unionFinset.Nonempty := by
  rcases List.exists_cons_of_ne_nil bs.blocks_ne_nil with ⟨K, Ks, h⟩
  obtain ⟨t, ht⟩ := bs.mem_nonempty K (h ▸ by simp)
  exact ⟨t, by simp [unionFinset, h, ht]⟩

theorem mem_unionFinset_iff {bs : BlockSeq} {t : ℕ+} :
    t ∈ bs.unionFinset ↔ ∃ K ∈ bs.blocks, t ∈ K := by
  have hfold : ∀ (l : List (Finset ℕ+)) (t : ℕ+),
      t ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ K ∈ l, t ∈ K := by
    intro l t
    induction l with
    | nil => simp
    | cons K Ks ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]
  exact hfold bs.blocks t

theorem minElem_le_of_mem_unionFinset {bs : BlockSeq} {t : ℕ+} (ht : t ∈ bs.unionFinset) :
    bs.minElem ≤ t := by
  obtain ⟨K, hKmem, htK⟩ := mem_unionFinset_iff.mp ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hKmem
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact minElem_le_of_mem_head (by simpa [head, List.head_eq_getElem_zero] using htK)
  · obtain ⟨a, ha⟩ := bs.head_nonempty
    have ha0 : a ∈ bs.blocks[0] := by simpa [head, List.head_eq_getElem_zero] using ha
    exact (minElem_le_of_mem_head ha).trans
      (bs.chain_lt_of_lt bs.length_pos hi hi0 a ha0 t htK).le

theorem minElem_unionFinset (bs : BlockSeq) :
    bs.unionFinset.min' bs.unionFinset_nonempty = bs.minElem := by
  apply le_antisymm
  · exact Finset.min'_le _ _
      (mem_unionFinset_iff.mpr ⟨bs.head, List.head_mem bs.blocks_ne_nil, Finset.min'_mem _ _⟩)
  · exact Finset.le_min' _ _ _ fun _ ht ↦ minElem_le_of_mem_unionFinset ht

/-- Partial concatenation gives `Hindman.BlockSeq` a `PartialSemigroup` structure. -/
instance instPartialSemigroup : PartialSemigroup BlockSeq where
  pmul bs₁ bs₂ := by
    classical
    exact if hlt : bs₁.maxElem < bs₂.minElem then some (bs₁.append bs₂ hlt) else none
  pmul_assoc bs₁ bs₂ bs₃ := by
    classical
    by_cases h12 : bs₁.maxElem < bs₂.minElem <;> by_cases h23 : bs₂.maxElem < bs₃.minElem
    · have h12_3 : (bs₁.append bs₂ h12).maxElem < bs₃.minElem := by simpa using h23
      have h1_23 : bs₁.maxElem < (bs₂.append bs₃ h23).minElem := by simpa using h12
      rw [dite_eq_left h12, dite_eq_left h23, Option.bind_some, Option.bind_some,
        dite_eq_left h12_3, dite_eq_left h1_23]
      congr 1; ext1; simp [List.append_assoc]
    · have hnot : ¬ (bs₁.append bs₂ h12).maxElem < bs₃.minElem := by simpa using h23
      rw [dite_eq_left h12, dite_eq_right h23, Option.bind_some, Option.bind_none,
        dite_eq_right hnot]
    · have hnot : ¬ bs₁.maxElem < (bs₂.append bs₃ h23).minElem := by simpa using h12
      rw [dite_eq_right h12, dite_eq_left h23, Option.bind_none, Option.bind_some,
        dite_eq_right hnot]
    · rw [dite_eq_right h12, dite_eq_right h23, Option.bind_none, Option.bind_none]

@[simp]
theorem partialMul_eq_some_iff {bs₁ bs₂ r : BlockSeq} :
    PartialSemigroup.pmul bs₁ bs₂ = some r ↔
      ∃ hlt : bs₁.maxElem < bs₂.minElem, bs₁.append bs₂ hlt = r := by
  classical
  change (if hlt : bs₁.maxElem < bs₂.minElem then some (bs₁.append bs₂ hlt) else none) = some r ↔ _
  split_ifs with hlt <;> simp [hlt]

theorem domainSet_iff {bs₁ bs₂ : BlockSeq} :
    bs₂ ∈ PartialSemigroup.phi bs₁ ↔ bs₁.maxElem < bs₂.minElem := by
  classical
  change (if hlt : bs₁.maxElem < bs₂.minElem then
      some (bs₁.append bs₂ hlt) else none).isSome ↔ _
  split_ifs with h <;> simp [h]

/-- `Hindman.BlockSeq` is an adequate partial semigroup. -/
instance instIsAdequatePartialSemigroup : PartialSemigroup.IsAdequate BlockSeq where
  sigma_nonempty H := by
    classical
    let m : ℕ+ := H.sup maxElem
    refine ⟨single {m + 1} (Finset.singleton_nonempty _),
      PartialSemigroup.mem_sigma_iff.mpr fun bs hbs ↦ ?_⟩
    rw [domainSet_iff, minElem_single, Finset.min'_singleton]
    exact lt_of_le_of_lt (Finset.le_sup (f := maxElem) hbs) (PNat.lt_add_right m 1)

/-- Ultrafilter membership characterization of `Hindman.deltaSet BlockSeq`:
`q ∈ δ(BlockSeq)` if and only if `{bs | n < bs.minElem} ∈ q` for every `n : ℕ+`. -/
theorem mem_deltaSet_iff_forall_minElem_gt {q : Ultrafilter BlockSeq} :
    q ∈ Hindman.deltaSet BlockSeq ↔
      ∀ n : ℕ+, {bs : BlockSeq | n < bs.minElem} ∈ q := by
  rw [Hindman.mem_deltaSet_iff]
  refine ⟨fun h n ↦ ?_, fun h bs ↦ ?_⟩
  · have heq : PartialSemigroup.phi (single {n} (Finset.singleton_nonempty n)) =
        {bs : BlockSeq | n < bs.minElem} := by
      ext bs
      exact domainSet_iff.trans (by simp)
    exact heq ▸ h (single {n} (Finset.singleton_nonempty n))
  · have heq : PartialSemigroup.phi bs = {bs' : BlockSeq | bs.maxElem < bs'.minElem} := by
      ext bs'; exact domainSet_iff
    exact heq ▸ h bs.maxElem

end BlockSeq

/-! ### 2. Ordered Block Evaluations -/

section BlockEvaluations

/-- Left-to-right ordered block evaluation `((a₀ * ∏_{H₁} f) * (a₁ * ∏_{H₂} f) * …) * aₘ`
over a list of nonempty finsets `bs`. -/
@[to_additive blockListAddEval
  /-- Left-to-right ordered block evaluation `((a₀ + ∑_{H₁} f) + (a₁ + ∑_{H₂} f) + …) + aₘ`
  over a list of nonempty finsets `bs`. -/]
def blockListEval {S : Type*} [Mul S] (bs : List (Finset ℕ+)) (hmem : ∀ K ∈ bs, K.Nonempty)
    (a : Fin (bs.length + 1) → S) (f : ℕ+ → S) : S :=
  bs.recOn (motive := fun l ↦ (∀ K ∈ l, K.Nonempty) → (Fin (l.length + 1) → S) → S)
    (fun _ a ↦ a 0)
    (fun K Ks ih hmem a ↦
      (a 0 * Finset.sortedSemigroupProd K (hmem K (by simp)) f) *
        ih (fun L hL ↦ hmem L (by simp [hL])) (fun i ↦ a i.succ))
    hmem a

@[to_additive (attr := simp) blockListAddEval_nil]
theorem blockListEval_nil {S : Type*} [Mul S] (hmem : ∀ K ∈ ([] : List (Finset ℕ+)), K.Nonempty)
    (a : Fin 1 → S) (f : ℕ+ → S) :
    blockListEval [] hmem a f = a 0 := rfl

@[to_additive blockListAddEval_cons]
theorem blockListEval_cons {S : Type*} [Mul S] (K : Finset ℕ+) (Ks : List (Finset ℕ+))
    (hmem : ∀ L ∈ K :: Ks, L.Nonempty) (a : Fin ((K :: Ks).length + 1) → S) (f : ℕ+ → S) :
    blockListEval (K :: Ks) hmem a f =
      (a 0 * Finset.sortedSemigroupProd K (hmem K (by simp)) f) *
        blockListEval Ks (fun L hL ↦ hmem L (by simp [hL])) (fun i ↦ a i.succ) f := rfl

/-- Ordered block evaluation on a `BlockSeq`. -/
@[to_additive blockSeqAddEval
  /-- Additive ordered block evaluation on a `BlockSeq`. -/]
def blockSeqEval {S : Type*} [Mul S] (bs : BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) : S :=
  blockListEval bs.blocks bs.mem_nonempty a f

@[to_additive blockSeqAddEval_def]
theorem blockSeqEval_def {S : Type*} [Mul S] (bs : BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    blockSeqEval bs a f = blockListEval bs.blocks bs.mem_nonempty a f := rfl

@[to_additive (attr := simp) blockSeqAddEval_single]
theorem blockSeqEval_single {S : Type*} [Mul S] (K : Finset ℕ+) (hK : K.Nonempty)
    (a : Fin 2 → S) (f : ℕ+ → S) :
    blockSeqEval (BlockSeq.single K hK) a f =
      (a 0 * Finset.sortedSemigroupProd K hK f) * a 1 := rfl

@[to_additive add_blockListAddEval]
private lemma mul_blockListEval {S : Type*} [Semigroup S] (s : S)
    (bs : List (Finset ℕ+)) (hmem : ∀ K ∈ bs, K.Nonempty)
    (a : Fin (bs.length + 1) → S) (f : ℕ+ → S) :
    s * blockListEval bs hmem a f =
      blockListEval bs hmem (fun i ↦ if i = 0 then s * a 0 else a i) f := by
  cases bs with
  | nil => simp [blockListEval_nil]
  | cons K Ks =>
    rw [blockListEval_cons, blockListEval_cons, ← mul_assoc, ← mul_assoc]
    rfl

@[to_additive add_blockSeqAddEval]
theorem mul_blockSeqEval {S : Type*} [Semigroup S] (s : S) (bs : BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    s * blockSeqEval bs a f =
      blockSeqEval bs (fun i ↦ if i = 0 then s * a 0 else a i) f :=
  mul_blockListEval s bs.blocks bs.mem_nonempty a f

@[to_additive blockListAddEval_add]
private lemma blockListEval_mul {S : Type*} [Semigroup S]
    (bs : List (Finset ℕ+)) (hmem : ∀ K ∈ bs, K.Nonempty)
    (a : Fin (bs.length + 1) → S) (f : ℕ+ → S) (s : S) :
    blockListEval bs hmem a f * s =
      blockListEval bs hmem (fun i ↦ if i.val = bs.length then a i * s else a i) f := by
  induction bs with
  | nil => simp [blockListEval_nil]
  | cons K Ks ih =>
    rw [blockListEval_cons, blockListEval_cons, mul_assoc]
    have h0 : ¬ ((0 : Fin ((K :: Ks).length + 1)).val = (K :: Ks).length) := by simp
    simp only [h0, ↓reduceIte]
    congr 1
    have hsucc : (fun i : Fin (Ks.length + 1) ↦
        if i.val = Ks.length then a i.succ * s else a i.succ) =
      (fun i : Fin (Ks.length + 1) ↦
        if i.succ.val = (K :: Ks).length then a i.succ * s else a i.succ) := by
      ext i; simp only [List.length_cons, Fin.val_succ, Nat.add_right_cancel_iff]
    rw [← hsucc]
    exact ih _ (fun i ↦ a i.succ)

@[to_additive blockSeqAddEval_add]
theorem blockSeqEval_mul {S : Type*} [Semigroup S] (bs : BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) (s : S) :
    blockSeqEval bs a f * s =
      blockSeqEval bs (fun i ↦ if i.val = bs.blocks.length then a i * s else a i) f :=
  blockListEval_mul bs.blocks bs.mem_nonempty a f s

@[to_additive addInterleaveCoeff]
private def interleaveCoeff {S : Type*} [Mul S] (m n : ℕ)
    (a : Fin (m + 1) → S) (b : Fin (n + 1) → S) : Fin ((m + n) + 1) → S := fun i ↦
  if hlt : i.val < m then a ⟨i.val, Nat.lt_succ_of_lt hlt⟩
  else if heq : i.val = m then a ⟨m, Nat.lt_succ_self m⟩ * b 0
  else b ⟨i.val - m, by omega⟩

@[to_additive blockListAddEval_append]
private lemma blockListEval_append {S : Type*} [Semigroup S]
    (bs₁ bs₂ : List (Finset ℕ+)) (h₁ : ∀ K ∈ bs₁, K.Nonempty) (h₂ : ∀ K ∈ bs₂, K.Nonempty)
    (h₁₂ : ∀ K ∈ bs₁ ++ bs₂, K.Nonempty)
    (a : Fin (bs₁.length + 1) → S) (b : Fin (bs₂.length + 1) → S) (f : ℕ+ → S) :
    blockListEval bs₁ h₁ a f * blockListEval bs₂ h₂ b f =
      blockListEval (bs₁ ++ bs₂) h₁₂
        (fun i ↦ interleaveCoeff bs₁.length bs₂.length a b
          ⟨i.val, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩)
        f := by
  induction bs₁ with
  | nil =>
    have hc : (fun i : Fin (([] ++ bs₂).length + 1) ↦
        interleaveCoeff [].length bs₂.length a b
          ⟨i.val, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩) =
        (fun i ↦ if i = 0 then a 0 * b 0 else b i) := by
      ext i
      simp only [interleaveCoeff, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
        Fin.val_eq_zero_iff, Nat.sub_zero]
      split_ifs with h0
      · subst h0; rfl
      · rfl
    have hnil : blockListEval [] h₁ a f = a 0 := rfl
    rw [hnil, hc, mul_blockListEval]
    rfl
  | cons K Ks ih =>
    change blockListEval (K :: Ks) h₁ a f * blockListEval bs₂ h₂ b f =
      blockListEval (K :: (Ks ++ bs₂)) h₁₂
        (fun i ↦ interleaveCoeff (K :: Ks).length bs₂.length a b
          ⟨i.val, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩)
        f
    have h0 : (interleaveCoeff (K :: Ks).length bs₂.length a b
        ⟨(0 : Fin ((K :: (Ks ++ bs₂)).length + 1)).val,
          Nat.lt_succ_iff.mpr (Nat.zero_le _)⟩) = a 0 := by
      simp [interleaveCoeff]
    rw [blockListEval_cons, blockListEval_cons, h0, mul_assoc]
    congr 1
    have ih' := ih (fun L hL ↦ h₁ L (by simp [hL]))
      (fun L hL ↦ h₁₂ L (by simp only [List.cons_append, List.mem_cons] at hL ⊢; exact Or.inr hL))
      (fun i ↦ a i.succ)
    refine ih'.trans ?_
    congr 1
    ext i
    simp only [interleaveCoeff, List.length_cons, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    split_ifs with hlt heq
    · rfl
    · rfl
    · congr 1; apply Fin.ext; simp only [Nat.add_sub_add_right]

/-- Concatenation compatibility of `blockSeqEval` in any semigroup, uniform in `f`. -/
@[to_additive blockSeqAddEval_append
  /-- Concatenation compatibility of `blockSeqAddEval` in any additive semigroup, uniform in
  `f`. -/]
theorem blockSeqEval_append {S : Type*} [Semigroup S] (bs₁ bs₂ : BlockSeq)
    (hlt : bs₁.maxElem < bs₂.minElem)
    (a : Fin (bs₁.blocks.length + 1) → S) (b : Fin (bs₂.blocks.length + 1) → S) :
    ∃ c : Fin ((bs₁.append bs₂ hlt).blocks.length + 1) → S,
      ∀ f : ℕ+ → S,
        blockSeqEval bs₁ a f * blockSeqEval bs₂ b f =
          blockSeqEval (bs₁.append bs₂ hlt) c f :=
  ⟨fun i ↦ interleaveCoeff bs₁.blocks.length bs₂.blocks.length a b
      ⟨i.val, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ
        (by simpa [BlockSeq.blocks_append, List.length_append] using i.isLt))⟩,
    fun f ↦ blockListEval_append bs₁.blocks bs₂.blocks bs₁.mem_nonempty bs₂.mem_nonempty
      (bs₁.append bs₂ hlt).mem_nonempty a b f⟩

/-- Product of all coefficients `a 0 * a 1 * … * a m` in `Fin (bs.length + 1) → S`. -/
@[to_additive
  /-- Sum of all coefficients `a 0 + a 1 + … + a m` in `Fin (bs.length + 1) → S`. -/]
def blockCoeffProd {S : Type*} [Mul S] (bs : List (Finset ℕ+)) (a : Fin (bs.length + 1) → S) : S :=
  bs.recOn (motive := fun l ↦ (Fin (l.length + 1) → S) → S)
    (fun a ↦ a 0) (fun _ _ ih a ↦ a 0 * ih (fun i ↦ a i.succ)) a

@[to_additive (attr := simp)]
private lemma blockCoeffProd_nil {S : Type*} [Mul S] (a : Fin 1 → S) :
    blockCoeffProd [] a = a 0 := rfl

@[to_additive]
private lemma blockCoeffProd_cons {S : Type*} [Mul S] (K : Finset ℕ+) (Ks : List (Finset ℕ+))
    (a : Fin ((K :: Ks).length + 1) → S) :
    blockCoeffProd (K :: Ks) a = a 0 * blockCoeffProd Ks (fun i ↦ a i.succ) := rfl

private lemma foldr_union_nonempty (bs : List (Finset ℕ+)) (hne : bs ≠ [])
    (hmem : ∀ K ∈ bs, K.Nonempty) :
    (List.foldr (· ∪ ·) (∅ : Finset ℕ+) bs).Nonempty := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons K Ks =>
    obtain ⟨t, ht⟩ := hmem K (by simp)
    exact ⟨t, Finset.mem_union_left _ ht⟩

@[to_additive]
private lemma sortedSemigroupProd_congr_aux {S ι : Type*} [Semigroup S] [LinearOrder ι]
    (K : Finset ι) (hK : K.Nonempty) {f g : ι → S} (hfg : ∀ x ∈ K, f x = g x) :
    Finset.sortedSemigroupProd K hK f = Finset.sortedSemigroupProd K hK g := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι, K.card = n → (hK : K.Nonempty) →
      (∀ x ∈ K, f x = g x) →
      Finset.sortedSemigroupProd K hK f = Finset.sortedSemigroupProd K hK g := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK hfg
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simpa [Finset.sortedSemigroupProd_singleton] using hfg x (Finset.mem_singleton_self x)
      · have hx : K.min' hK ∈ K := Finset.min'_mem K hK
        let x := K.min' hK; let K' := K.erase x
        have hK'_ne : K'.Nonempty := by
          by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
          exact hne1 (by rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
        have hlt : ∀ a ∈ ({x} : Finset ι), ∀ b ∈ K', a < b := by
          intro a ha b hb; rw [Finset.mem_singleton] at ha; subst ha
          exact lt_of_le_of_ne (Finset.min'_le K b (Finset.erase_subset _ _ hb))
            (Finset.ne_of_mem_erase hb).symm
        have hU : ({x} : Finset ι) ∪ K' = K := by
          ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          refine ⟨?_, fun hy ↦ ?_⟩
          · rintro (rfl | ⟨_, hy⟩)
            · exact hx
            · exact hy
          · by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨hyx, hy⟩
        have hf := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x) hK'_ne hlt f
        have hg := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x) hK'_ne hlt g
        simp only [hU, Finset.sortedSemigroupProd_singleton] at hf hg
        rw [hf, hg, hfg x hx, ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) _ rfl hK'_ne
          fun y hy ↦ hfg y (Finset.erase_subset _ _ hy)]
  exact hrec K.card K rfl hK hfg

@[to_additive]
private lemma sortedSemigroupProd_congr_set {S ι : Type*} [Semigroup S] [LinearOrder ι]
    {K₁ K₂ : Finset ι} (heq : K₁ = K₂) (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) (f : ι → S) :
    Finset.sortedSemigroupProd K₁ h₁ f = Finset.sortedSemigroupProd K₂ h₂ f := by
  subst heq; exact sortedSemigroupProd_congr_aux K₁ h₁ fun _ _ ↦ rfl

@[to_additive blockListAddEval_comm_collapse]
private lemma blockListEval_comm_collapse {S : Type*} [CommSemigroup S] :
    ∀ (bs : List (Finset ℕ+)) (hne : bs ≠ []) (hmem : ∀ K ∈ bs, K.Nonempty),
      (bs.Pairwise fun K₁ K₂ ↦ ∀ x ∈ K₁, ∀ y ∈ K₂, x < y) →
      ∀ (a : Fin (bs.length + 1) → S) (f : ℕ+ → S),
      blockListEval bs hmem a f =
        blockCoeffProd bs a *
          Finset.sortedSemigroupProd (bs.foldr (· ∪ ·) (∅ : Finset ℕ+))
            (foldr_union_nonempty bs hne hmem) f := by
  intro bs
  induction bs with
  | nil => intro hne; exact absurd rfl hne
  | cons K Ks ih =>
    intro hne hmem hpair a f
    cases Ks with
    | nil =>
      simp only [blockListEval_cons, blockListEval_nil, blockCoeffProd_cons, blockCoeffProd_nil]
      have hfK : [K].foldr (· ∪ ·) (∅ : Finset ℕ+) = K := Finset.union_empty K
      have hpr := sortedSemigroupProd_congr_set hfK
        (foldr_union_nonempty [K] hne hmem) (hmem K (by simp)) f
      rw [hpr]
      change (a 0 * Finset.sortedSemigroupProd K _ f) * a (Fin.succ 0) =
        (a 0 * a (Fin.succ 0)) * Finset.sortedSemigroupProd K _ f
      ac_rfl
    | cons K' Ks' =>
      have hne' : K' :: Ks' ≠ [] := List.cons_ne_nil K' Ks'
      have hmem' : ∀ L ∈ K' :: Ks', L.Nonempty := fun L hL ↦ hmem L (by simp [hL])
      have hpair' : (K' :: Ks').Pairwise fun K₁ K₂ ↦ ∀ x ∈ K₁, ∀ y ∈ K₂, x < y :=
        (List.pairwise_cons.mp hpair).2
      have ih' := ih hne' hmem' hpair' (fun i ↦ a i.succ) f
      have hU' : (List.foldr (· ∪ ·) (∅ : Finset ℕ+) (K' :: Ks')).Nonempty :=
        foldr_union_nonempty (K' :: Ks') hne' hmem'
      have hlt_tail : ∀ x ∈ K, ∀ y ∈ (K' :: Ks').foldr (· ∪ ·) (∅ : Finset ℕ+), x < y := by
        intro x hx y hy
        have hy' : ∃ L ∈ K' :: Ks', y ∈ L := by
          have hmem_foldr : ∀ (l : List (Finset ℕ+)),
              y ∈ l.foldr (· ∪ ·) (∅ : Finset ℕ+) → ∃ L ∈ l, y ∈ L := by
            intro l hl
            induction l with
            | nil => simp at hl
            | cons L Ls ihL =>
              simp only [List.foldr_cons, Finset.mem_union] at hl
              rcases hl with hl | hl
              · exact ⟨L, by simp, hl⟩
              · obtain ⟨L', hL', hyL'⟩ := ihL hl
                exact ⟨L', by simp [hL'], hyL'⟩
          exact hmem_foldr (K' :: Ks') hy
        obtain ⟨L, hL, hyL⟩ := hy'
        exact (List.pairwise_cons.mp hpair).1 L hL x hx y hyL
      rw [blockListEval_cons, ih']
      change (a 0 * Finset.sortedSemigroupProd K (hmem K (by simp)) f) *
          (blockCoeffProd (K' :: Ks') (fun i ↦ a i.succ) *
            Finset.sortedSemigroupProd ((K' :: Ks').foldr (· ∪ ·) (∅ : Finset ℕ+)) hU' f) =
        (a 0 * blockCoeffProd (K' :: Ks') (fun i ↦ a i.succ)) *
          Finset.sortedSemigroupProd (K ∪ (K' :: Ks').foldr (· ∪ ·) (∅ : Finset ℕ+)) _ f
      rw [Finset.sortedSemigroupProd_union_of_lt (hmem K (by simp)) hU' hlt_tail f]
      ac_rfl

/-- In a commutative semigroup, `blockSeqEval bs a f` collapses to `c * ∏_{t ∈ bs.unionFinset} f t`
with `c` independent of `f`. -/
@[to_additive blockSeqAddEval_eq_blockCoeffSum_add
  /-- In an additive commutative semigroup, `blockSeqAddEval bs a f` collapses to
  `c + ∑_{t ∈ bs.unionFinset} f t` with `c` independent of `f`. -/]
theorem blockSeqEval_eq_blockCoeffProd_mul {S : Type*} [CommSemigroup S]
    (bs : BlockSeq) (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    blockSeqEval bs a f =
      blockCoeffProd bs.blocks a *
        Finset.sortedSemigroupProd bs.unionFinset bs.unionFinset_nonempty f := by
  have hpair : bs.blocks.Pairwise fun K₁ K₂ ↦ ∀ x ∈ K₁, ∀ y ∈ K₂, x < y := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact bs.chain_lt_of_lt hi hj hij
  exact blockListEval_comm_collapse bs.blocks bs.blocks_ne_nil bs.mem_nonempty hpair a f

/-- Set of block sequences `bs : BlockSeq` for which there exists a coefficient vector `a` sending
every `f ∈ F` into `A` under `blockSeqEval bs a f`. -/
@[to_additive blockAddEvalSet
  /-- Set of block sequences `bs : BlockSeq` for which there exists a coefficient vector `a` sending
  every `f ∈ F` into `A` under `blockSeqAddEval bs a f`. -/]
def blockEvalSet {S : Type*} [Mul S] (A : Set S) (F : Finset (ℕ+ → S)) : Set BlockSeq :=
  {bs : BlockSeq | ∃ a : Fin (bs.blocks.length + 1) → S, ∀ f ∈ F, blockSeqEval bs a f ∈ A}

@[to_additive mem_blockAddEvalSet_iff]
theorem mem_blockEvalSet_iff {S : Type*} [Mul S] {A : Set S} {F : Finset (ℕ+ → S)}
    {bs : BlockSeq} :
    bs ∈ blockEvalSet A F ↔
      ∃ a : Fin (bs.blocks.length + 1) → S, ∀ f ∈ F, blockSeqEval bs a f ∈ A := Iff.rfl

end BlockEvaluations

/-! ### 3. Hindman--Strauss Lemmas 14.8.2--14.8.3 -/

open scoped PaperLib.UltrafilterSemigroup Hindman.UltrafilterPartialSemigroup

section HindmanStraussKeyLemma

private instance instPiIsRightTopologicalSemigroup {ι : Type*} {Y : ι → Type*}
    [∀ i, Semigroup (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsRightTopologicalSemigroup (Y i)] :
    IsRightTopologicalSemigroup (∀ i, Y i) where
  continuous_mul_right y :=
    continuous_pi fun i ↦ (IsRightTopologicalSemigroup.continuous_mul_right (y i)).comp
      (continuous_apply i)

private lemma mem_topologicalCentre_pi {ι S : Type*} [Semigroup S]
    (s : ι → S) :
    (fun i ↦ (pure (s i) : Ultrafilter S)) ∈ topologicalCentre (ι → Ultrafilter S) := by
  rw [mem_topologicalCentre_iff]
  exact continuous_pi fun i ↦
    (Ultrafilter.continuous_pure_mul (s i)).comp (continuous_apply i)

private lemma blockEvalSet_mem_of_isPiecewiseSyndeticSet_nonempty {S : Type*} [Semigroup S]
    {A : Set S} (hA : Set.IsPiecewiseSyndeticSet A) {F : Finset (ℕ+ → S)} (hF : F.Nonempty)
    {p : Ultrafilter BlockSeq}
    (hp_idem : PartialSemigroup.pmul p p = some p) :
    blockEvalSet A F ∈ p := by
  classical
  have hS_ne : Nonempty S :=
    let ⟨s, _⟩ := (Set.isPiecewiseSyndeticSet_iff.mp hA).choose_spec.2 ∅
    ⟨s⟩
  have hF_ne : Nonempty ↥F := hF.to_subtype
  let Y := ↥F → Ultrafilter S
  let D : Set Y := Set.range fun s : S ↦ fun _ : ↥F ↦ (pure s : Ultrafilter S)
  let J : Set BlockSeq → Set Y := fun U ↦
    {y : Y | ∃ bs ∈ U, ∃ a : Fin (bs.blocks.length + 1) → S,
      ∀ f : ↥F, y f = pure (blockSeqEval bs a f.val)}
  let Ip : Set Y := ⋂ U : {U : Set BlockSeq // U ∈ p}, closure (J U.val)
  let Ep : Set Y := closure D ∪ Ip
  have hIp_closed : IsClosed Ip := isClosed_iInter fun _ ↦ isClosed_closure
  have hEp_closed : IsClosed Ep := isClosed_closure.union hIp_closed
  have hU_ne : Nonempty {U : Set BlockSeq // U ∈ p} := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  have hIp_ne : Ip.Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun U : {U : Set BlockSeq // U ∈ p} ↦ closure (J U.val)) ?_ ?_
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    · intro U₁ U₂
      refine ⟨⟨U₁.val ∩ U₂.val, Filter.inter_mem U₁.property U₂.property⟩,
        closure_mono fun y ⟨bs, hbs, a, hy⟩ ↦ ⟨bs, hbs.1, a, hy⟩,
        closure_mono fun y ⟨bs, hbs, a, hy⟩ ↦ ⟨bs, hbs.2, a, hy⟩⟩
    · intro U
      obtain ⟨bs, hbs⟩ := Ultrafilter.nonempty_of_mem U.property
      let s₀ : S := Classical.arbitrary S
      exact ⟨fun f ↦ pure (blockSeqEval bs (fun _ ↦ s₀) f.val),
        subset_closure ⟨bs, hbs, fun _ ↦ s₀, fun _ ↦ rfl⟩⟩
  have hD_mul_D : ∀ x ∈ closure D, ∀ y ∈ closure D, x * y ∈ closure D := by
    have hD_left : ∀ s : S, ∀ y ∈ closure D,
        (fun _ : ↥F ↦ (pure s : Ultrafilter S)) * y ∈ closure D := fun s y hy ↦
      ((isClosed_closure.preimage (mem_topologicalCentre_iff.mp
          (mem_topologicalCentre_pi fun _ ↦ s))).closure_subset_iff.mpr <| by
        rintro _ ⟨t, rfl⟩
        exact subset_closure ⟨s * t, funext fun _ ↦ (Ultrafilter.pure_mul_pure s t).symm⟩) hy
    intro x hx y hy
    exact ((isClosed_closure.preimage
        (IsRightTopologicalSemigroup.continuous_mul_right y)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact hD_left s y hy) hx
  have hD_mul_Ip : ∀ x ∈ closure D, ∀ y ∈ Ip, x * y ∈ Ip := by
    have hD_left : ∀ s : S, ∀ y ∈ Ip,
        (fun _ : ↥F ↦ (pure s : Ultrafilter S)) * y ∈ Ip := fun s y hy ↦
      Set.mem_iInter.mpr fun U ↦
        ((isClosed_closure.preimage (mem_topologicalCentre_iff.mp
            (mem_topologicalCentre_pi fun _ ↦ s))).closure_subset_iff.mpr <| by
          rintro u ⟨bs, hbs, a, hu⟩
          refine subset_closure ⟨bs, hbs, fun i ↦ if i = 0 then s * a 0 else a i, fun f ↦ ?_⟩
          change (pure s : Ultrafilter S) * u f = _
          rw [hu f, Ultrafilter.pure_mul_pure, mul_blockSeqEval]) (Set.mem_iInter.mp hy U)
    intro x hx y hy
    exact ((hIp_closed.preimage
        (IsRightTopologicalSemigroup.continuous_mul_right y)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact hD_left s y hy) hx
  have hIp_mul_D : ∀ y ∈ Ip, ∀ x ∈ closure D, y * x ∈ Ip := by
    intro y hy x hx
    refine Set.mem_iInter.mpr fun U ↦ mem_closure_iff.mpr fun O hOo hOyx ↦ ?_
    obtain ⟨O₁, hO₁sub, hO₁o, hO₁y⟩ := mem_nhds_iff.mp
      ((hOo.preimage (IsRightTopologicalSemigroup.continuous_mul_right x)).mem_nhds hOyx)
    obtain ⟨u, huO₁, bs, hbsU, a, hu⟩ :=
      mem_closure_iff.mp (Set.mem_iInter.mp hy U) O₁ hO₁o hO₁y
    have hu_eq : u = fun f : ↥F ↦ (pure (blockSeqEval bs a f.val) : Ultrafilter S) := funext hu
    have hcont_u : Continuous (u * ·) := by
      have hc := mem_topologicalCentre_iff.mp
        (mem_topologicalCentre_pi fun f : ↥F ↦ blockSeqEval bs a f.val)
      simpa [← hu_eq] using hc
    obtain ⟨O₂, hO₂sub, hO₂o, hO₂x⟩ :=
      mem_nhds_iff.mp ((hOo.preimage hcont_u).mem_nhds (hO₁sub huO₁))
    obtain ⟨d, hdO₂, s, rfl⟩ := mem_closure_iff.mp hx O₂ hO₂o hO₂x
    refine ⟨u * (fun _ ↦ pure s), hO₂sub hdO₂, bs, hbsU,
      fun i ↦ if i.val = bs.blocks.length then a i * s else a i, fun f ↦ ?_⟩
    change u f * pure s = _
    rw [hu f, Ultrafilter.pure_mul_pure, blockSeqEval_mul]
  have hIp_mul_Ip : ∀ y ∈ Ip, ∀ z ∈ Ip, y * z ∈ Ip := by
    intro y hy z hz
    refine Set.mem_iInter.mpr fun U ↦ mem_closure_iff.mpr fun O hOo hOyz ↦ ?_
    let Ustar : Set BlockSeq := {bs ∈ U.val | PartialSemigroup.leftPreimage bs U.val ∈ p}
    have hUstar_mem : Ustar ∈ p := Filter.inter_mem U.property
      ((UltrafilterPartialSemigroup.mem_of_pmul_eq_some hp_idem).mp U.property)
    obtain ⟨O₁, hO₁sub, hO₁o, hO₁y⟩ := mem_nhds_iff.mp
      ((hOo.preimage (IsRightTopologicalSemigroup.continuous_mul_right z)).mem_nhds hOyz)
    obtain ⟨u, huO₁, bs₁, hbs₁, a, hu⟩ :=
      mem_closure_iff.mp (Set.mem_iInter.mp hy ⟨Ustar, hUstar_mem⟩) O₁ hO₁o hO₁y
    have hu_eq : u = fun f : ↥F ↦ (pure (blockSeqEval bs₁ a f.val) : Ultrafilter S) := funext hu
    have hcont_u : Continuous (u * ·) := by
      have hc := mem_topologicalCentre_iff.mp
        (mem_topologicalCentre_pi fun f : ↥F ↦ blockSeqEval bs₁ a f.val)
      simpa [← hu_eq] using hc
    obtain ⟨v, hvO₂, bs₂, hbs₂, b, hv⟩ := mem_closure_iff.mp
      (Set.mem_iInter.mp hz ⟨_, hbs₁.2⟩) _ (hOo.preimage hcont_u) (hO₁sub huO₁)
    obtain ⟨r, hrU, hmul⟩ := PartialSemigroup.mem_leftPreimage_iff_exists.mp hbs₂
    obtain ⟨hlt, rfl⟩ := BlockSeq.partialMul_eq_some_iff.mp hmul
    obtain ⟨c, hc⟩ := blockSeqEval_append bs₁ bs₂ hlt a b
    refine ⟨u * v, hvO₂, bs₁.append bs₂ hlt, hrU, c, fun f ↦ ?_⟩
    change u f * v f = _
    rw [hu f, hv f, Ultrafilter.pure_mul_pure, hc f.val]
  have hEp_mul : ∀ x ∈ Ep, ∀ y ∈ Ep, x * y ∈ Ep := by
    rintro x (hx | hx) y (hy | hy)
    · exact Or.inl (hD_mul_D x hx y hy)
    · exact Or.inr (hD_mul_Ip x hx y hy)
    · exact Or.inr (hIp_mul_D x hx y hy)
    · exact Or.inr (hIp_mul_Ip x hx y hy)
  let Esub : Subsemigroup Y := ⟨Ep, fun hx hy ↦ hEp_mul _ hx _ hy⟩
  have _ : CompactSpace Esub := isCompact_iff_compactSpace.mp hEp_closed.isCompact
  have _ : IsRightTopologicalSemigroup Esub :=
    ⟨fun y ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((IsRightTopologicalSemigroup.continuous_mul_right y.val).comp continuous_subtypeVal)⟩
  let Isub : Set Esub := Subtype.val ⁻¹' Ip
  have hIsub_ne : Isub.Nonempty := let ⟨y, hy⟩ := hIp_ne; ⟨⟨y, Or.inr hy⟩, hy⟩
  have hIsub_ideal : Semigroup.IsTwoSidedIdeal Isub :=
    ⟨fun x y hy ↦ x.property.elim (fun hx ↦ hD_mul_Ip x.val hx y.val hy)
        (fun hx ↦ hIp_mul_Ip x.val hx y.val hy),
     fun y x hy ↦ x.property.elim (fun hx ↦ hIp_mul_D y.val hy x.val hx)
         (fun hx ↦ hIp_mul_Ip y.val hy x.val hx)⟩
  obtain ⟨q, hqK, hqA⟩ := PaperLib.Set.isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hA
  obtain ⟨L, hL, hqL⟩ := Semigroup.mem_minimalIdeal_iff.mp hqK
  obtain ⟨e, heL, he_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL
  have he_min : Semigroup.IsMinimalIdempotentElem e :=
    Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL heL he_idem
  obtain ⟨t, htq⟩ := Semigroup.mem_principalLeftIdeal_iff.mp
    ((Semigroup.principalLeftIdeal_eq_of_isMinimalLeftIdeal hL heL).symm ▸ hqL)
  let diag : Ultrafilter S → Y := fun r _ ↦ r
  have hdiag_mem : ∀ r : Ultrafilter S, diag r ∈ closure D := fun r ↦
    ((isClosed_closure.preimage (continuous_pi fun _ ↦ continuous_id)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact subset_closure ⟨s, rfl⟩)
      (denseRange_pure.closure_eq ▸ Set.mem_univ r)
  have he_idem_E : IsIdempotentElem (⟨diag e, Or.inl (hdiag_mem e)⟩ : Esub) :=
    Subtype.ext (funext fun _ ↦ he_idem.eq)
  obtain ⟨m, hm_min, hm_le⟩ := Semigroup.exists_isMinimalIdempotentElem_idempotentLE he_idem_E
  have hm_I : m ∈ Isub := Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal hIsub_ideal hIsub_ne
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hm_min).1
  have hm_eq : m = ⟨diag e, Or.inl (hdiag_mem e)⟩ := Subtype.ext <| funext fun f ↦
    he_min.eq_of_idempotentLE (congrFun (congrArg Subtype.val hm_min.isIdempotentElem.eq) f)
      ⟨congrFun (congrArg Subtype.val hm_le.mul_right) f,
        congrFun (congrArg Subtype.val hm_le.mul_left) f⟩
  have hdiag_q_Ip : diag q ∈ Ip := by
    have hmul : diag t * diag e = diag q := funext fun _ ↦ htq
    rw [← hmul]
    exact hD_mul_Ip (diag t) (hdiag_mem t) (diag e) (by
      have hm_eq' : m.val = diag e := congrArg Subtype.val hm_eq
      exact hm_eq' ▸ hm_I)
  let O : Set Y := {y : Y | ∀ f : ↥F, A ∈ y f}
  have hOo : IsOpen O := by
    have hOeq : O = ⋂ f : ↥F, (fun y : Y ↦ y f) ⁻¹' {r : Ultrafilter S | A ∈ r} := by
      ext y; simp [O]
    rw [hOeq]
    exact isOpen_iInter_of_finite fun f ↦ (ultrafilter_isOpen_basic A).preimage (continuous_apply f)
  by_contra hnot
  obtain ⟨u, huO, bs, hbs, a, hu⟩ := mem_closure_iff.mp
    (Set.mem_iInter.mp hdiag_q_Ip ⟨_, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩) O hOo fun _ ↦ hqA
  exact hbs ⟨a, fun f hf ↦ by have h := huO ⟨f, hf⟩; rwa [hu ⟨f, hf⟩, Ultrafilter.mem_pure] at h⟩

/-- **Hindman--Strauss Lemma 14.8.3 (multiplicative)**: for any piecewise syndetic subset `A ⊆ S`
of a semigroup `S`, any finite set `F` of sequences `ℕ+ → S`, and any idempotent
`p : Ultrafilter BlockSeq` with `PartialSemigroup.pmul p p = some p` (in particular any
idempotent in `δ(BlockSeq)`), the set `blockEvalSet A F` belongs to `p`. -/
theorem blockEvalSet_mem_of_isPiecewiseSyndeticSet {S : Type*} [Semigroup S]
    {A : Set S} (hA : Set.IsPiecewiseSyndeticSet A) (F : Finset (ℕ+ → S))
    {p : Ultrafilter BlockSeq} (hp_idem : PartialSemigroup.pmul p p = some p) :
    blockEvalSet A F ∈ p := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · obtain ⟨s, _⟩ := (Set.isPiecewiseSyndeticSet_iff.mp hA).choose_spec.2 ∅
    have huniv : blockEvalSet A (∅ : Finset (ℕ+ → S)) = Set.univ := by
      ext bs
      simp only [mem_blockEvalSet_iff, Set.mem_univ, iff_true]
      exact ⟨fun _ ↦ s, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    rw [huniv]
    exact Filter.univ_mem
  · exact blockEvalSet_mem_of_isPiecewiseSyndeticSet_nonempty hA hF hp_idem

private lemma isPiecewiseSyndeticSet_multiplicative_of_isAddPiecewiseSyndeticSet {S : Type*}
    [AddSemigroup S] {A : Set S} (hA : Set.IsAddPiecewiseSyndeticSet A) :
    Set.IsPiecewiseSyndeticSet (Multiplicative.toAdd ⁻¹' A) := by
  classical
  rw [Set.isPiecewiseSyndeticSet_iff]
  obtain ⟨G, hGne, hT⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp hA
  refine ⟨G.image Multiplicative.ofAdd, hGne.image _, ?_⟩
  rw [Set.isThickSet_iff]
  intro H
  obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hT (H.image Multiplicative.toAdd)
  refine ⟨Multiplicative.ofAdd s, fun t htH ↦ ?_⟩
  obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp (hs t.toAdd (Finset.mem_image_of_mem _ htH))
  rw [Set.mem_leftAddPreimageSet_iff] at hgs
  exact Set.mem_iUnion₂.mpr ⟨Multiplicative.ofAdd g, Finset.mem_image_of_mem _ hgG,
    Set.mem_leftPreimageSet_iff.mpr hgs⟩

private lemma finset_peel_min_split {ι : Type*} [LinearOrder ι] {K : Finset ι} (hK : K.Nonempty)
    (hne1 : K.card ≠ 1) :
    let x := K.min' hK
    let K' := K.erase x
    K'.Nonempty ∧ K'.card < K.card ∧ (∀ a ∈ ({x} : Finset ι), ∀ b ∈ K', a < b) ∧
      ({x} ∪ K' = K) := by
  classical
  intro x K'
  have hx : x ∈ K := Finset.min'_mem K hK
  have hK'_ne : K'.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    exact hne1 (by rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
  refine ⟨hK'_ne, Finset.card_erase_lt_of_mem hx, fun a ha b hb ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at ha; subst ha
    exact lt_of_le_of_ne (Finset.min'_le K b (Finset.erase_subset _ _ hb))
      (Finset.ne_of_mem_erase hb).symm
  · ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro (rfl | ⟨_, hy⟩)
      · exact hx
      · exact hy
    · by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyx, hy⟩

private lemma sortedAddSemigroupSum_eq_toAdd_sortedSemigroupProd {S ι : Type*} [AddSemigroup S]
    [LinearOrder ι] (K : Finset ι) (hK : K.Nonempty) (f : ι → S) :
    Finset.sortedAddSemigroupSum K hK f =
      Multiplicative.toAdd (Finset.sortedSemigroupProd K hK (Multiplicative.ofAdd ∘ f)) := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι, K.card = n → (hK : K.Nonempty) →
      Finset.sortedAddSemigroupSum K hK f =
        Multiplicative.toAdd (Finset.sortedSemigroupProd K hK (Multiplicative.ofAdd ∘ f)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sortedAddSemigroupSum_singleton, Finset.sortedSemigroupProd_singleton]; rfl
      · obtain ⟨hK'_ne, hcard', hlt, hU⟩ := finset_peel_min_split hK hne1
        have hsum := Finset.sortedAddSemigroupSum_union_of_lt
          (Finset.singleton_nonempty (K.min' hK)) hK'_ne hlt f
        have hprod := Finset.sortedSemigroupProd_union_of_lt
          (Finset.singleton_nonempty (K.min' hK)) hK'_ne hlt (Multiplicative.ofAdd ∘ f)
        simp only [hU, Finset.sortedAddSemigroupSum_singleton,
          Finset.sortedSemigroupProd_singleton] at hsum hprod
        rw [hsum, hprod, toAdd_mul, ih _ (hcard ▸ hcard') _ rfl hK'_ne]; rfl
  exact hrec K.card K rfl hK

private lemma blockSeqAddEval_eq_toAdd_blockSeqEval {S : Type*} [AddSemigroup S] (bs : BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    blockSeqAddEval bs a f =
      Multiplicative.toAdd
        (blockSeqEval bs (Multiplicative.ofAdd ∘ a) (Multiplicative.ofAdd ∘ f)) := by
  have hlist : ∀ (l : List (Finset ℕ+)) (hmem : ∀ K ∈ l, K.Nonempty)
      (a : Fin (l.length + 1) → S),
      blockListAddEval l hmem a f =
        Multiplicative.toAdd (blockListEval l hmem (Multiplicative.ofAdd ∘ a)
          (Multiplicative.ofAdd ∘ f)) := by
    intro l
    induction l with
    | nil => intro hmem a; rfl
    | cons K Ks ih =>
      intro hmem a
      rw [blockListAddEval_cons, blockListEval_cons, toAdd_mul, toAdd_mul,
        sortedAddSemigroupSum_eq_toAdd_sortedSemigroupProd]
      congr 1
  exact hlist bs.blocks bs.mem_nonempty a

/-- **Hindman--Strauss Lemma 14.8.3 (additive)**: for any additively piecewise syndetic subset
`A ⊆ S` of an additive semigroup `S`, any finite set `F` of sequences `ℕ+ → S`, and any
idempotent `p : Ultrafilter BlockSeq` with `PartialSemigroup.pmul p p = some p` (in particular
any idempotent in `δ(BlockSeq)`), the set `blockAddEvalSet A F` belongs to `p`. -/
theorem blockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : Set.IsAddPiecewiseSyndeticSet A) (F : Finset (ℕ+ → S))
    {p : Ultrafilter BlockSeq} (hp_idem : PartialSemigroup.pmul p p = some p) :
    blockAddEvalSet A F ∈ p := by
  classical
  have hAm : Set.IsPiecewiseSyndeticSet (Multiplicative.toAdd ⁻¹' A) :=
    isPiecewiseSyndeticSet_multiplicative_of_isAddPiecewiseSyndeticSet hA
  have hmem := blockEvalSet_mem_of_isPiecewiseSyndeticSet hAm
    (F.image fun f ↦ Multiplicative.ofAdd ∘ f) hp_idem
  refine Filter.mem_of_superset hmem fun bs ⟨a, ha⟩ ↦ ⟨Multiplicative.toAdd ∘ a, fun f hf ↦ ?_⟩
  have hfa := ha (Multiplicative.ofAdd ∘ f) (Finset.mem_image_of_mem _ hf)
  have ha' : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ a) = a := rfl
  rw [blockSeqAddEval_eq_toAdd_blockSeqEval, ha']
  exact hfa

end HindmanStraussKeyLemma

end Hindman

/-! ### 4. Stronger Central Sets Theorem and Furstenberg Central Sets Theorem -/

section StrongerCentralSets

open Hindman
open scoped PaperLib.UltrafilterSemigroup Hindman.UltrafilterPartialSemigroup

@[to_additive]
private lemma sortedSemigroupProd_image_orderEmbedding {S ι₁ ι₂ : Type*} [Semigroup S]
    [LinearOrder ι₁] [LinearOrder ι₂] [DecidableEq ι₂] (e : ι₁ ↪o ι₂) (K : Finset ι₁)
    (hK : K.Nonempty) (g : ι₂ → S) :
    Finset.sortedSemigroupProd (K.image e) (hK.image e) g =
      Finset.sortedSemigroupProd K hK (g ∘ e) := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι₁, K.card = n → (hK : K.Nonempty) →
      Finset.sortedSemigroupProd (K.image e) (hK.image e) g =
        Finset.sortedSemigroupProd K hK (g ∘ e) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [Finset.image_singleton, Finset.sortedSemigroupProd_singleton]
        rfl
      · obtain ⟨hK'_ne, hcard', hlt, hU⟩ := finset_peel_min_split hK hne1
        have hlt_e : ∀ a ∈ ({e (K.min' hK)} : Finset ι₂),
            ∀ b ∈ (K.erase (K.min' hK)).image e, a < b := by
          intro a ha b hb
          rw [Finset.mem_singleton] at ha; subst ha
          obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
          exact e.lt_iff_lt.mpr (hlt _ (Finset.mem_singleton_self _) b₀ hb₀)
        have hUe : ({e (K.min' hK)} : Finset ι₂) ∪ (K.erase (K.min' hK)).image e = K.image e := by
          rw [← Finset.image_singleton (f := e), ← Finset.image_union, hU]
        have h1 := Finset.sortedSemigroupProd_union_of_lt
          (Finset.singleton_nonempty (K.min' hK)) hK'_ne hlt (g ∘ e)
        have h2 := Finset.sortedSemigroupProd_union_of_lt
          (Finset.singleton_nonempty (e (K.min' hK))) (hK'_ne.image e) hlt_e g
        simp only [hU, hUe, Finset.sortedSemigroupProd_singleton, Function.comp_apply] at h1 h2
        rw [h1, h2, ih _ (hcard ▸ hcard') _ rfl hK'_ne]
  exact hrec K.card K rfl hK

@[to_additive]
private lemma sortedSemigroupProd_univ_castSucc {S : Type*} [Semigroup S] (k : ℕ)
    (g : Fin (k + 2) → S) :
    Finset.sortedSemigroupProd (Finset.univ : Finset (Fin (k + 2))) Finset.univ_nonempty g =
      Finset.sortedSemigroupProd (Finset.univ : Finset (Fin (k + 1))) Finset.univ_nonempty
        (g ∘ Fin.castSucc) * g (Fin.last (k + 1)) := by
  let e : Fin (k + 1) ↪o Fin (k + 2) :=
    ⟨Fin.castSuccEmb, fun {_ _} ↦ Fin.castSucc_le_castSucc_iff⟩
  have hlt : ∀ a ∈ (Finset.univ : Finset (Fin (k + 1))).image e,
      ∀ b ∈ ({Fin.last (k + 1)} : Finset (Fin (k + 2))), a < b := by
    intro a ha b hb; rw [Finset.mem_singleton] at hb; subst hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact Fin.castSucc_lt_last i
  have hU : (Finset.univ : Finset (Fin (k + 1))).image e ∪ {Fin.last (k + 1)} =
      Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine iff_true_intro ?_
    rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hlt'
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨i.val, hlt'⟩, rfl⟩
  have h := Finset.sortedSemigroupProd_union_of_lt
    ((Finset.univ_nonempty (α := Fin (k + 1))).image e)
    (Finset.singleton_nonempty (Fin.last (k + 1))) hlt g
  simp only [hU, Finset.sortedSemigroupProd_singleton] at h
  rw [h]; congr 1
  exact sortedSemigroupProd_image_orderEmbedding e Finset.univ Finset.univ_nonempty g

private noncomputable def pickBlockSum {S : Type*} [AddCommSemigroup S] {C : Set S}
    {q : Ultrafilter S} (hq : AddSemigroup.IsMinimalIdempotentElem q) (hCq : C ∈ q)
    {p : Ultrafilter BlockSeq} (hp_delta : p ∈ Hindman.deltaSet BlockSeq)
    (hp_idem : PartialSemigroup.pmul p p = some p)
    (MF : Finset S) (hMF : ∀ x ∈ MF, x ∈ Ultrafilter.betaAddStar q C)
    (F : Finset (ℕ+ → S)) (maxPrev : ℕ+) :
    {pr : S × Finset ℕ+ // ∃ hL : pr.2.Nonempty, maxPrev < pr.2.min' hL ∧
      (∀ f ∈ F, pr.1 + Finset.sortedAddSemigroupSum pr.2 hL f ∈ Ultrafilter.betaAddStar q C) ∧
      (∀ x ∈ MF, ∀ f ∈ F,
        x + (pr.1 + Finset.sortedAddSemigroupSum pr.2 hL f) ∈ Ultrafilter.betaAddStar q C)} := by
  classical
  have _ : Nonempty S := let ⟨s, _⟩ := Ultrafilter.nonempty_of_mem hCq; ⟨s⟩
  let Cstar := Ultrafilter.betaAddStar q C
  have hCstar_mem : Cstar ∈ q := Ultrafilter.betaAddStar_mem_of_add_self hq.add_self hCq
  have hqK : q ∈ AddSemigroup.minimalIdeal (Ultrafilter S) :=
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq).1
  let BF : Set S := Cstar ∩ ⋂ x ∈ MF, Set.leftAddPreimageSet x Cstar
  have hBF_mem : BF ∈ q := Filter.inter_mem hCstar_mem
    ((Filter.biInter_finset_mem MF).mpr fun x hx ↦
      Ultrafilter.leftAddPreimageSet_betaAddStar_mem hq.add_self (hMF x hx))
  have hBF_ps : Set.IsAddPiecewiseSyndeticSet BF :=
    PaperLib.Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨q, hqK, hBF_mem⟩
  have hinter : (blockAddEvalSet BF F ∩ {bs : BlockSeq | maxPrev < bs.minElem}) ∈ p :=
    Filter.inter_mem (blockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet hBF_ps F hp_idem)
      (BlockSeq.mem_deltaSet_iff_forall_minElem_gt.mp hp_delta maxPrev)
  let bs : BlockSeq := (Ultrafilter.nonempty_of_mem hinter).some
  have hbs_spec : bs ∈ blockAddEvalSet BF F ∧ maxPrev < bs.minElem :=
    (Ultrafilter.nonempty_of_mem hinter).some_mem
  let a := Classical.choose hbs_spec.1
  have ha_spec := Classical.choose_spec hbs_spec.1
  refine ⟨(blockCoeffSum bs.blocks a, bs.unionFinset), bs.unionFinset_nonempty,
    bs.minElem_unionFinset.symm ▸ hbs_spec.2, fun f hf ↦ ?_, fun x hx f hf ↦ ?_⟩
  · change blockCoeffSum bs.blocks a +
      Finset.sortedAddSemigroupSum bs.unionFinset bs.unionFinset_nonempty f ∈
      Ultrafilter.betaAddStar q C
    rw [← blockSeqAddEval_eq_blockCoeffSum_add bs a f]
    exact (ha_spec f hf).1
  · have hpre := Set.mem_iInter₂.mp (ha_spec f hf).2 x hx
    rw [Set.mem_leftAddPreimageSet_iff] at hpre
    change x + (blockCoeffSum bs.blocks a +
      Finset.sortedAddSemigroupSum bs.unionFinset bs.unionFinset_nonempty f) ∈
      Ultrafilter.betaAddStar q C
    rwa [← blockSeqAddEval_eq_blockCoeffSum_add bs a f]

private def chainSum {S : Type*} [AddSemigroup S] {k : ℕ}
    (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
    (G : Fin (k + 1) → Finset (ℕ+ → S)) (hHne : ∀ i, (H (G i)).Nonempty)
    (f : Fin (k + 1) → ℕ+ → S) : S :=
  Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
    (fun i : Fin (k + 1) ↦ α (G i) + Finset.sortedAddSemigroupSum (H (G i)) (hHne i) (f i))

private lemma card_add_one_le_of_strictMono {S : Type*} {k : ℕ} (G : Fin k → Finset (ℕ+ → S))
    (hGne : ∀ i, (G i).Nonempty) (hG : StrictMono G) :
    ∀ i : Fin k, i.val + 1 ≤ (G i).card := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact (hGne ⟨0, hi⟩).card_pos
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
      (Finset.card_lt_card (hG (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))))

private lemma chainSum_congr {S : Type*} [AddSemigroup S] {k : ℕ}
    {α α' : Finset (ℕ+ → S) → S} {H H' : Finset (ℕ+ → S) → Finset ℕ+}
    (G : Fin (k + 1) → Finset (ℕ+ → S)) (hHne : ∀ i, (H (G i)).Nonempty)
    (hHne' : ∀ i, (H' (G i)).Nonempty)
    (hα : ∀ i, α (G i) = α' (G i)) (hH : ∀ i, H (G i) = H' (G i))
    (f : Fin (k + 1) → ℕ+ → S) :
    chainSum α H G hHne f = chainSum α' H' G hHne' f := by
  refine sortedAddSemigroupSum_congr_aux Finset.univ Finset.univ_nonempty fun i _ ↦ ?_
  rw [hα i]; congr 1
  exact sortedAddSemigroupSum_congr_set (hH i) _ _ (f i)

private structure StrongerStep (S : Type*) (Cstar : Set S) (n : ℕ) [AddCommSemigroup S] :
    Type _ where
  alpha : Finset (ℕ+ → S) → S
  blocks : Finset (ℕ+ → S) → Finset ℕ+
  blocks_ne : ∀ F : Finset (ℕ+ → S), (blocks F).Nonempty
  strict_mono_blocks : ∀ {F G : Finset (ℕ+ → S)}, F.Nonempty → G.Nonempty →
    G.card ≤ n → F ⊂ G → (blocks F).max' (blocks_ne F) < (blocks G).min' (blocks_ne G)
  chain_mem : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → S)), (∀ i, (G i).Nonempty) →
    (G (Fin.last k)).card ≤ n → StrictMono G →
    ∀ (f : Fin (k + 1) → ℕ+ → S), (∀ i, f i ∈ G i) →
    chainSum alpha blocks G (fun i ↦ blocks_ne (G i)) f ∈ Cstar

private noncomputable def strongerStepZero {S : Type*} [AddCommSemigroup S] (Cstar : Set S)
    (s₀ : S) : StrongerStep S Cstar 0 where
  alpha := fun _ ↦ s₀
  blocks := fun _ ↦ {1}
  blocks_ne _ := Finset.singleton_nonempty 1
  strict_mono_blocks hF _ hcard hFG := by
    have := hF.card_pos; have := Finset.card_lt_card hFG; omega
  chain_mem _ G hGne hGcard _ _ _ := absurd (hGne (Fin.last _)).card_pos (by omega)

private lemma max'_congr_set {ι : Type*} [LinearOrder ι] {K₁ K₂ : Finset ι} (heq : K₁ = K₂)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : K₁.max' h₁ = K₂.max' h₂ := by
  subst heq; rfl

private lemma min'_congr_set {ι : Type*} [LinearOrder ι] {K₁ K₂ : Finset ι} (heq : K₁ = K₂)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : K₁.min' h₁ = K₂.min' h₂ := by
  subst heq; rfl

private noncomputable def strongerStepAtF {S : Type*} [AddCommSemigroup S] {C : Set S}
    {q : Ultrafilter S} (hq : AddSemigroup.IsMinimalIdempotentElem q) (hCq : C ∈ q)
    {p : Ultrafilter BlockSeq} (hp_delta : p ∈ Hindman.deltaSet BlockSeq)
    (hp_idem : PartialSemigroup.pmul p p = some p)
    (n : ℕ) (prev : StrongerStep S (Ultrafilter.betaAddStar q C) n)
    (F : Finset (ℕ+ → S)) (hFc : F.card = n + 1) :
    {pr : S × Finset ℕ+ // ∃ hL : pr.2.Nonempty,
      (∀ (G : Finset (ℕ+ → S)), G.Nonempty → G ⊂ F →
        (prev.blocks G).max' (prev.blocks_ne G) < pr.2.min' hL) ∧
      (∀ f ∈ F, pr.1 + Finset.sortedAddSemigroupSum pr.2 hL f ∈ Ultrafilter.betaAddStar q C) ∧
      (∀ (k : Fin n) (G : Fin (k.val + 1) → Finset (ℕ+ → S)), (∀ i, (G i).Nonempty) →
        (∀ i, G i ⊂ F) → StrictMono G → ∀ (g : Fin (k.val + 1) → ℕ+ → S),
        (∀ i, g i ∈ G i) → ∀ f ∈ F,
        chainSum prev.alpha prev.blocks G (fun i ↦ prev.blocks_ne (G i)) g +
          (pr.1 + Finset.sortedAddSemigroupSum pr.2 hL f) ∈ Ultrafilter.betaAddStar q C)} := by
  classical
  let SubF := {G : Finset (ℕ+ → S) // G.Nonempty ∧ G ⊂ F}
  let toSS : SubF → {G : Finset (ℕ+ → S) // G ∈ F.ssubsets} := fun G ↦
    ⟨G.val, Finset.mem_ssubsets.mpr G.property.2⟩
  have htoSS : Function.Injective toSS := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {G : Finset (ℕ+ → S) // G ∈ F.ssubsets} → _) h)
  have _ : Fintype SubF := Fintype.ofInjective toSS htoSS
  let Chain (k : Fin n) := {G : Fin (k.val + 1) → SubF // StrictMono (fun i ↦ (G i).val)}
  let Choice (k : Fin n) (c : Chain k) := ∀ i : Fin (k.val + 1), (c.val i).val
  let evalChain (k : Fin n) (z : Σ c : Chain k, Choice k c) : S :=
    chainSum prev.alpha prev.blocks (fun i : Fin (k.val + 1) ↦ (z.1.val i).val)
      (fun i ↦ prev.blocks_ne _) (fun i ↦ (z.2 i).val)
  let MF : Finset S := Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.image (evalChain k)
  have hMF : ∀ x ∈ MF, x ∈ Ultrafilter.betaAddStar q C := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨z, _, rfl⟩
    exact prev.chain_mem k.val (fun i ↦ (z.1.val i).val) (fun i ↦ (z.1.val i).property.1)
      (Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (z.1.val
          (Fin.last k.val)).property.2) hFc))
      z.1.property (fun i ↦ (z.2 i).val) (fun i ↦ (z.2 i).property)
  let maxPrev : ℕ+ :=
    (Finset.univ : Finset SubF).sup fun G ↦ (prev.blocks G.val).max' (prev.blocks_ne G.val)
  let picked := pickBlockSum hq hCq hp_delta hp_idem MF hMF F maxPrev
  refine ⟨picked.val, picked.property.choose, fun G hG hGF ↦ ?_, picked.property.choose_spec.2.1,
      ?_⟩
  · exact lt_of_le_of_lt (Finset.le_sup (f := fun X : SubF ↦ (prev.blocks X.val).max' _)
      (Finset.mem_univ ⟨G, hG, hGF⟩)) picked.property.choose_spec.1
  · intro k G hGne hGF hG g hg f hf
    let c : Chain k := ⟨fun i ↦ ⟨G i, hGne i, hGF i⟩, hG⟩
    let ch : Choice k c := fun i ↦ ⟨g i, hg i⟩
    have hxMF : evalChain k ⟨c, ch⟩ ∈ MF :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact picked.property.choose_spec.2.2 _ hxMF f hf

private noncomputable def strongerStepSucc {S : Type*} [AddCommSemigroup S] {C : Set S}
    {q : Ultrafilter S} (hq : AddSemigroup.IsMinimalIdempotentElem q) (hCq : C ∈ q)
    {p : Ultrafilter BlockSeq} (hp_delta : p ∈ Hindman.deltaSet BlockSeq)
    (hp_idem : PartialSemigroup.pmul p p = some p)
    (n : ℕ) (prev : StrongerStep S (Ultrafilter.betaAddStar q C) n) :
    {next : StrongerStep S (Ultrafilter.betaAddStar q C) (n + 1) //
      ∀ F : Finset (ℕ+ → S), F.card ≤ n →
        next.alpha F = prev.alpha F ∧ next.blocks F = prev.blocks F} := by
  classical
  let alpha' : Finset (ℕ+ → S) → S := fun F ↦
    if hFc : F.card = n + 1 then (strongerStepAtF hq hCq hp_delta hp_idem n prev F hFc).val.1
    else prev.alpha F
  let blocks' : Finset (ℕ+ → S) → Finset ℕ+ := fun F ↦
    if hFc : F.card = n + 1 then (strongerStepAtF hq hCq hp_delta hp_idem n prev F hFc).val.2
    else prev.blocks F
  have hag : ∀ F : Finset (ℕ+ → S), F.card ≤ n →
      alpha' F = prev.alpha F ∧ blocks' F = prev.blocks F := fun F hFc ↦ by
    have hnot : F.card ≠ n + 1 := by omega
    exact ⟨dite_eq_right hnot, dite_eq_right hnot⟩
  have hblocks_ne : ∀ F : Finset (ℕ+ → S), (blocks' F).Nonempty := fun F ↦ by
    by_cases hFc : F.card = n + 1
    · dsimp only [blocks']; rw [dite_eq_left hFc]
      exact (strongerStepAtF hq hCq hp_delta hp_idem n prev F hFc).property.choose
    · dsimp only [blocks']; rw [dite_eq_right hFc]; exact prev.blocks_ne F
  have hstrict : ∀ {F G : Finset (ℕ+ → S)}, F.Nonempty → G.Nonempty → G.card ≤ n + 1 →
      F ⊂ G → (blocks' F).max' (hblocks_ne F) < (blocks' G).min' (hblocks_ne G) := by
    intro F G hF hG hcard hFG
    have hFeq := (hag F (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hFG) hcard))).2
    rcases Nat.lt_or_eq_of_le hcard with hGlt | hGeq
    · have hlt := prev.strict_mono_blocks hF hG (Nat.le_of_lt_succ hGlt) hFG
      have hGeq' := (hag G (Nat.le_of_lt_succ hGlt)).2
      rwa [max'_congr_set hFeq (hblocks_ne F) (prev.blocks_ne F),
        min'_congr_set hGeq' (hblocks_ne G) (prev.blocks_ne G)]
    · let hstep := strongerStepAtF hq hCq hp_delta hp_idem n prev G hGeq
      have hlt := hstep.property.choose_spec.1 F hF hFG
      have hGe : blocks' G = hstep.val.2 := by
        change (if hFc : G.card = n + 1 then _ else _) = _; rw [dite_eq_left hGeq]
      rwa [max'_congr_set hFeq (hblocks_ne F) (prev.blocks_ne F),
        min'_congr_set hGe (hblocks_ne G) hstep.property.choose]
  have hchain : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → S)), (∀ i, (G i).Nonempty) →
      (G (Fin.last k)).card ≤ n + 1 → StrictMono G →
      ∀ (f : Fin (k + 1) → ℕ+ → S), (∀ i, f i ∈ G i) →
      chainSum alpha' blocks' G (fun i ↦ hblocks_ne (G i)) f ∈ Ultrafilter.betaAddStar q C := by
    intro k G hGne hGcard hG f hf
    rcases Nat.lt_or_eq_of_le hGcard with hlt | hlast_eq
    · have hG_le : ∀ i, (G i).card ≤ n := fun i ↦ by
        by_cases hlast : i = Fin.last k
        · subst hlast; exact Nat.le_of_lt_succ hlt
        · exact Nat.le_of_lt_succ (lt_trans
            (Finset.card_lt_card (hG (lt_of_le_of_ne (Fin.le_last i) hlast))) hlt)
      rw [chainSum_congr G _ _ (fun i ↦ (hag (G i) (hG_le i)).1)
        (fun i ↦ (hag (G i) (hG_le i)).2) f]
      exact prev.chain_mem k G hGne (Nat.le_of_lt_succ hlt) hG f hf
    · let F := G (Fin.last k)
      let hstep := strongerStepAtF hq hCq hp_delta hp_idem n prev F hlast_eq
      have hF_alpha : alpha' F = hstep.val.1 := by
        change (if hFc : F.card = n + 1 then _ else _) = _; rw [dite_eq_left hlast_eq]
      have hF_blocks : blocks' F = hstep.val.2 := by
        change (if hFc : F.card = n + 1 then _ else _) = _; rw [dite_eq_left hlast_eq]
      cases k with
      | zero =>
        have hs1 : chainSum alpha' blocks' G (fun i ↦ hblocks_ne (G i)) f =
            hstep.val.1 + Finset.sortedAddSemigroupSum hstep.val.2 hstep.property.choose (f 0) := by
          change Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty _ = _
          have huniq : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by
            ext i; simp [Fin.eq_zero i]
          have h1 : ∀ (s : Finset (Fin 1)) (hs : s.Nonempty) (g : Fin 1 → S),
              s = {0} → Finset.sortedAddSemigroupSum s hs g = g 0 := by
            rintro s hs g rfl; exact Finset.sortedAddSemigroupSum_singleton _ g
          rw [h1 _ _ _ huniq]
          change alpha' F + Finset.sortedAddSemigroupSum (blocks' F) (hblocks_ne F) (f 0) = _
          rw [hF_alpha]; congr 1
          exact sortedAddSemigroupSum_congr_set hF_blocks _ _ (f 0)
        rw [hs1]; exact hstep.property.choose_spec.2.1 (f 0) (hf 0)
      | succ k' =>
        have hcle := card_add_one_le_of_strictMono G hGne hG (Fin.last (k' + 1))
        have hkn : k' < n := by simp only [Fin.val_last] at hcle; omega
        let G0 : Fin (k' + 1) → Finset (ℕ+ → S) := fun i ↦ G i.castSucc
        let f0 : Fin (k' + 1) → ℕ+ → S := fun i ↦ f i.castSucc
        have hG0_ssub : ∀ i : Fin (k' + 1), G0 i ⊂ F := fun i ↦ hG (Fin.castSucc_lt_last i)
        have hG0_card : ∀ i : Fin (k' + 1), (G0 i).card ≤ n := fun i ↦
          Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (hG0_ssub i)) hlast_eq)
        have hsplit : chainSum alpha' blocks' G (fun i ↦ hblocks_ne (G i)) f =
            chainSum prev.alpha prev.blocks G0 (fun i ↦ prev.blocks_ne (G0 i)) f0 +
              (hstep.val.1 + Finset.sortedAddSemigroupSum hstep.val.2 hstep.property.choose
                (f (Fin.last (k' + 1)))) := by
          change Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty _ = _
          rw [sortedAddSemigroupSum_univ_castSucc]; congr 1
          · exact chainSum_congr G0 _ _ (fun i ↦ (hag (G0 i) (hG0_card i)).1)
              (fun i ↦ (hag (G0 i) (hG0_card i)).2) f0
          · change alpha' F +
              Finset.sortedAddSemigroupSum (blocks' F) _ (f (Fin.last (k' + 1))) = _
            rw [hF_alpha]; congr 1
            exact sortedAddSemigroupSum_congr_set hF_blocks _ _ (f (Fin.last (k' + 1)))
        rw [hsplit]
        exact hstep.property.choose_spec.2.2 ⟨k', hkn⟩ G0 (fun i ↦ hGne _) hG0_ssub
          (hG.comp Fin.strictMono_castSucc) f0 (fun i ↦ hf _) (f (Fin.last (k' + 1))) (hf _)
  exact ⟨⟨alpha', blocks', hblocks_ne, @hstrict, hchain⟩, hag⟩

end StrongerCentralSets

/-! #### De--Hindman--Strauss Stronger Central Sets Theorem and Furstenberg CST -/

section PublicTheorems

open Hindman
open scoped PaperLib.UltrafilterSemigroup Hindman.UltrafilterPartialSemigroup

namespace Set.IsAddCentralSet

/-- **Stronger Central Sets Theorem** (De--Hindman--Strauss, Theorem 2.2): for any commutative
additive semigroup `(S, +)` and any additively central set `C ⊆ S`, there exist functions
`α : Finset (ℕ+ → S) → S` and `H : Finset (ℕ+ → S) → Finset ℕ+` taking nonempty finite blocks
such that:
1. For all nonempty `F ⊂ G` in `Finset (ℕ+ → S)`, `max (H F) < min (H G)`.
2. For every `m : ℕ+`, strictly increasing chain `G₁ ⊂ G₂ ⊂ … ⊂ Gₘ` of nonempty finite sets of
   sequences, and choices `fᵢ ∈ Gᵢ`, `∑ i, (α (Gᵢ) + ∑ t ∈ H (Gᵢ), fᵢ t) ∈ C`. -/
theorem exists_stronger {S : Type*} [AddCommSemigroup S]
    {C : Set S} (hC : PaperLib.Set.IsAddCentralSet C) :
    ∃ (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → S)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → S)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → S), (∀ i, f i ∈ G i) →
        Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ C) := by
  classical
  obtain ⟨q, hq, hCq⟩ := (PaperLib.Set.isAddCentralSet_def C).mp hC
  let s₀ : S := (Ultrafilter.nonempty_of_mem hCq).some
  obtain ⟨p, hp_delta, hp_idem⟩ :=
    UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet BlockSeq
  let step : ∀ n : ℕ, StrongerStep S (Ultrafilter.betaAddStar q C) n :=
    Nat.rec (strongerStepZero (Ultrafilter.betaAddStar q C) s₀)
      fun n prev ↦ (strongerStepSucc hq hCq hp_delta hp_idem n prev).val
  have hstep_agree : ∀ (n k : ℕ) (F : Finset (ℕ+ → S)), F.card ≤ n → n ≤ k →
      (step k).alpha F = (step n).alpha F ∧ (step k).blocks F = (step n).blocks F := by
    intro n k F hFn hnk
    induction hnk with
    | refl => exact ⟨rfl, rfl⟩
    | step hle ih =>
      have hsucc := (strongerStepSucc hq hCq hp_delta hp_idem _ (step _)).property F
          (le_trans hFn hle)
      exact ⟨hsucc.1.trans ih.1, hsucc.2.trans ih.2⟩
  let α : Finset (ℕ+ → S) → S := fun F ↦ (step F.card).alpha F
  let H : Finset (ℕ+ → S) → Finset ℕ+ := fun F ↦ (step F.card).blocks F
  have hHne : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty :=
    fun F _ ↦ (step F.card).blocks_ne F
  refine ⟨α, H, hHne, ?_, ?_⟩
  · intro F G hF hG hFG
    have hHF : H F = (step G.card).blocks F :=
      (hstep_agree F.card G.card F le_rfl (Finset.card_lt_card hFG).le).2.symm
    have hlt := (step G.card).strict_mono_blocks hF hG le_rfl hFG
    rwa [max'_congr_set hHF (hHne F hF) ((step G.card).blocks_ne F)]
  · intro m G hGne hG f hf
    let k : ℕ := (m : ℕ) - 1
    have hkm : k + 1 = (m : ℕ) := Nat.sub_add_cancel m.pos
    let e : Fin (k + 1) ≃o Fin m := Fin.castOrderIso hkm
    let G' : Fin (k + 1) → Finset (ℕ+ → S) := fun i ↦ G (e i)
    let f' : Fin (k + 1) → ℕ+ → S := fun i ↦ f (e i)
    let n := (G' (Fin.last k)).card
    have hle : ∀ i : Fin (k + 1), (G' i).card ≤ n := fun i ↦ by
      by_cases hlast : i = Fin.last k
      · subst hlast; exact le_rfl
      · exact (Finset.card_lt_card (hG (e.strictMono (lt_of_le_of_ne (Fin.le_last i) hlast)))).le
    have hmem := (step n).chain_mem k G' (fun i ↦ hGne _) le_rfl (hG.comp e.strictMono)
      f' (fun i ↦ hf _)
    have himg : (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin (k + 1))).image e.toOrderEmbedding := by
      ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have hreidx : Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) =
        chainSum α H G' (fun i ↦ hHne (G' i) (hGne _)) f' := by
      refine (sortedAddSemigroupSum_congr_set himg Finset.univ_nonempty
        (Finset.univ_nonempty.image e.toOrderEmbedding) _).trans ?_
      rw [sortedAddSemigroupSum_image_orderEmbedding e.toOrderEmbedding Finset.univ
        Finset.univ_nonempty]
      exact sortedAddSemigroupSum_congr_aux Finset.univ Finset.univ_nonempty fun _ _ ↦ rfl
    have heq : chainSum α H G' (fun i ↦ hHne (G' i) (hGne _)) f' =
        chainSum (step n).alpha (step n).blocks G' (fun i ↦ (step n).blocks_ne (G' i)) f' :=
      chainSum_congr G' _ _ (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).1.symm)
        (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).2.symm) f'
    exact Ultrafilter.betaAddStar_subset q C (hreidx ▸ heq ▸ hmem)

/-- **Central Sets Theorem** (Furstenberg, Theorem 8.21) for an arbitrary commutative additive
semigroup `(S, +)`: for any additively central set `C ⊆ S` and finitely many sequences
`x₀, …, x_{l-1} : ℕ+ → S`, there exist `b : ℕ+ → S` and nonempty finite blocks `K : ℕ+ → Finset ℕ+`
with `max (K m) < min (K (m + 1))` such that all nonempty finite sums
`∑ m ∈ H, (b m + ∑ t ∈ K m, x i t)` lie in `C`. -/
theorem exists_centralSetsTheorem {S : Type*} [AddCommSemigroup S]
    {C : Set S} (hC : PaperLib.Set.IsAddCentralSet C) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (b : ℕ+ → S) (K : ℕ+ → Finset ℕ+) (hKne : ∀ m : ℕ+, (K m).Nonempty),
      (∀ m : ℕ+, (K m).max' (hKne m) < (K (m + 1)).min' (hKne (m + 1))) ∧
      (∀ (i : Fin l) (H : Finset ℕ+) (hH : H.Nonempty),
        Finset.sortedAddSemigroupSum H hH
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i)) ∈ C) := by
  classical
  obtain ⟨q, _, hCq⟩ := (PaperLib.Set.isAddCentralSet_def C).mp hC
  obtain ⟨s₀, hs₀⟩ := Ultrafilter.nonempty_of_mem hCq
  rcases eq_or_ne l 0 with rfl | hl0
  · exact ⟨fun _ ↦ s₀, fun m ↦ {m}, fun _ ↦ Finset.singleton_nonempty _,
      fun m ↦ by simp [PNat.lt_add_right m 1], fun i ↦ Fin.elim0 i⟩
  · rcases subsingleton_or_nontrivial S with _hsub | _hnt
    · refine ⟨fun _ ↦ s₀, fun m ↦ {m}, fun _ ↦ Finset.singleton_nonempty _,
        fun m ↦ by simp [PNat.lt_add_right m 1], fun _ _ _ ↦ ?_⟩
      convert hs₀
    · obtain ⟨s₁, s₂, hs₁₂⟩ := exists_pair_ne S
      let d : ℕ → (ℕ+ → S) := fun n k ↦ if (k : ℕ) = n + 1 then s₁ else s₂
      have hd_inj : Function.Injective d := fun m n hmn ↦ by
        have h := congrFun hmn ⟨m + 1, Nat.succ_pos m⟩
        simp only [d, PNat.mk_coe, ↓reduceIte, Nat.add_right_cancel_iff] at h
        by_contra hne; exact hs₁₂ (by simpa [hne] using h)
      have hex : ∀ F : Finset (ℕ+ → S), ∃ k : ℕ, d k ∉ F := fun F ↦ by
        by_contra hno; push Not at hno
        have hinf : (Set.range d).Infinite := Set.infinite_range_of_injective hd_inj
        exact hinf (F.finite_toSet.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hno k)
      let step : ℕ → {F : Finset (ℕ+ → S) // Finset.univ.image x ⊆ F} :=
        Nat.rec ⟨Finset.univ.image x, Subset.rfl⟩ fun _ ⟨F, hF⟩ ↦
          ⟨insert (d (hex F).choose) F, hF.trans (Finset.subset_insert _ _)⟩
      let G : ℕ → Finset (ℕ+ → S) := fun n ↦ (step n).val
      have hGne : ∀ n, (G n).Nonempty := fun n ↦
        ⟨x ⟨0, Nat.pos_of_ne_zero hl0⟩,
          (step n).property (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have hGmono : StrictMono G := strictMono_nat_of_lt_succ fun n ↦
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, fun heq ↦
          (hex (G n)).choose_spec (by
            have hm : d (hex (G n)).choose ∈ G (n + 1) := Finset.mem_insert_self _ _
            rwa [← heq] at hm)⟩
      obtain ⟨α, H, hHne, hHmono, hHmem⟩ := exists_stronger hC
      let b : ℕ+ → S := fun m ↦ α (G ((m : ℕ) - 1))
      let K : ℕ+ → Finset ℕ+ := fun m ↦ H (G ((m : ℕ) - 1))
      have hKne : ∀ m : ℕ+, (K m).Nonempty := fun m ↦ hHne _ (hGne _)
      refine ⟨b, K, hKne, ?_, ?_⟩
      · intro m
        exact hHmono (hGne _) (hGne _)
          (hGmono (show (m : ℕ) - 1 < ((m + 1 : ℕ+) : ℕ) - 1 by simp))
      · intro i H₀ hH₀
        let e : Fin H₀.card ≃o H₀ := H₀.orderIsoOfFin rfl
        let e' : Fin H₀.card ↪o ℕ+ := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
        have himg : (Finset.univ : Finset (Fin H₀.card)).image e' = H₀ := by
          ext t
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun ht ↦ ⟨e.symm ⟨t, ht⟩, ?_⟩⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
        let G' : Fin H₀.card → Finset (ℕ+ → S) := fun j ↦ G ((e' j : ℕ) - 1)
        have hG'mono : StrictMono G' := hGmono.comp fun j₁ j₂ hj ↦ by
          have h1 := (e' j₁).pos; have h2 := (e' j₂).pos
          have hlt : (e' j₁ : ℕ) < (e' j₂ : ℕ) := e'.strictMono hj
          omega
        have hmem := hHmem ⟨H₀.card, hH₀.card_pos⟩ G' (fun _ ↦ hGne _) hG'mono (fun _ ↦ x i)
          fun j ↦ (step _).property (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have huniv_ne : (Finset.univ : Finset (Fin H₀.card)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH₀.card_pos)
        have heq := sortedAddSemigroupSum_image_orderEmbedding e' Finset.univ huniv_ne
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i))
        have hc := sortedAddSemigroupSum_congr_set himg (huniv_ne.image e') hH₀
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i))
        have hcongr : Finset.sortedAddSemigroupSum Finset.univ huniv_ne
              ((fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i)) ∘ ⇑e') =
            Finset.sortedAddSemigroupSum Finset.univ huniv_ne
              (fun j : Fin H₀.card ↦ α (G' j) +
                Finset.sortedAddSemigroupSum (H (G' j)) (hHne (G' j) (hGne _)) (x i)) :=
          sortedAddSemigroupSum_congr_aux Finset.univ huniv_ne fun _ _ ↦ rfl
        rw [← hc, heq, hcongr]
        exact hmem

/-- **Central Sets Theorem** on `ℕ+` (`PNat`) with `l : ℕ+` sequences. -/
theorem exists_centralSetsTheorem_pnat {A : Set ℕ+}
    (hA : PaperLib.Set.IsAddCentralSet A) (l : ℕ+) (x : Fin l → ℕ+ → ℕ+) :
    ∃ (b : ℕ+ → ℕ+) (K : ℕ+ → Finset ℕ+) (hKne : ∀ m : ℕ+, (K m).Nonempty),
      (∀ m : ℕ+, (K m).max' (hKne m) < (K (m + 1)).min' (hKne (m + 1))) ∧
      (∀ (i : Fin l) (H : Finset ℕ+) (hH : H.Nonempty),
        Finset.sortedAddSemigroupSum H hH
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i)) ∈ A) :=
  exists_centralSetsTheorem hA (l : ℕ) x

end Set.IsAddCentralSet

namespace Hindman

/-- Concrete `[Nontrivial]` witnesses for `BlockSeq`, `exists_stronger`, and
`exists_centralSetsTheorem_pnat` on `ℕ+` using `{x : ℕ+ | Even (x : ℕ)}` and
`{x : ℕ+ | Odd (x : ℕ)}`. -/
theorem exists_nontrivial_strongerTheorem_witnesses :
    (Nontrivial BlockSeq ∧
      PartialSemigroup.pmul (BlockSeq.single {1} (Finset.singleton_nonempty 1))
        (BlockSeq.single {1} (Finset.singleton_nonempty 1)) = none) ∧
    (PaperLib.Set.IsAddCentralSet {x : ℕ+ | Even (x : ℕ)} ∧ {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ) ∧
    (¬ PaperLib.Set.IsAddCentralSet {x : ℕ+ | Odd (x : ℕ)}) := by
  refine ⟨⟨⟨BlockSeq.single {1} (Finset.singleton_nonempty 1),
      BlockSeq.single {2} (Finset.singleton_nonempty 2), fun h ↦ by
        have := congrArg BlockSeq.blocks h; simp at this⟩, ?_⟩,
    PaperLib.Set.isAddCentralSet_even_pnat, PaperLib.Set.not_isAddCentralSet_odd_pnat⟩
  classical
  change (if hlt : _ then _ else none) = none
  rw [dite_eq_right (by simp)]

end Hindman

end PublicTheorems

