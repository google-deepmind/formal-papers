/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.IntrinsicDifference
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# System Integrated Information and Directional Partitions

Directional system partitions, partitioned cause and effect repertoires, minimum-information
partition normalization, and system integrated information $\varphi_s$ for finite binary
substrates (Albantakis et al., *PLOS Comput. Biol.* 19(10) (2023), e1011465, Eqs. 19--26):

1. **Directional system partitions**: `InformationTheory.BlockCutMode` (`inputs`, `outputs`,
   `both`), `InformationTheory.SystemPartition`, `SystemPartition.blockOf`,
   `SystemPartition.cutSet`, `SystemPartition.cutCount`,
   `SystemPartition.cutCount_le_card_mul_pred`, `SystemPartition.ofTwoBlocks`, and
   `SystemPartition.ofThreeBlocks`.
2. **Partitioned repertoires**: `InformationTheory.unitCutSet`, `InformationTheory.sysPartUnitTpm`,
   `sysEffectRep`, `sysPartEffectRep`, `sysPhiEffect`, `sysCauseLikelihood`,
   `sysPartCauseLikelihood`, `sysCauseRep`, `sysPartCauseRep`, `sysPhiCause`, and `sysPhiPart`,
   together with unconditional nonnegativity (`sysPhiEffect_nonneg`, `sysPhiCause_nonneg`,
   `sysPhiPart_nonneg`).
3. **System integrated information and complexes**: `InformationTheory.sysPhi`,
   `InformationTheory.IsComplex`, `sysPhi_eq_zero_of_card_le_one`, `sysPhi_nonneg`,
   `sysPhi_le_of_witness`, and `four_le_sysPhi_of_floors`.
4. **Deterministic $\mathbb{F}_2$-affine closed forms**: `InformationTheory.cutLinearMap`,
   `InformationTheory.uncutUnits`, `InformationTheory.uncutLinearMap`,
   `sysPhiEffect_ofDeterministic`, and `sysPhiCause_ofDeterministic`.
5. **Benchmark witnesses**: `InformationTheory.threeUnit_twoBlock_vs_threeBlock_cutCount_witness`
   and `InformationTheory.twoUnit_copy_sysPhi_witness`.

## Main declarations

- `InformationTheory.BlockCutMode`, `InformationTheory.instFintypeBlockCutMode`,
  `InformationTheory.BlockCutMode.univ_eq`, `InformationTheory.BlockCutMode.card`.
- `InformationTheory.SystemPartition`, `InformationTheory.SystemPartition.ext`,
  `InformationTheory.instDecidableEqSystemPartition`,
  `InformationTheory.instFintypeSystemPartition`,
  `InformationTheory.SystemPartition.blockOf`, `InformationTheory.SystemPartition.cutSet`,
  `InformationTheory.SystemPartition.cutSet_subset_sdiff`,
  `InformationTheory.SystemPartition.notMem_cutSet_self`,
  `InformationTheory.SystemPartition.cutCount`,
  `InformationTheory.SystemPartition.cutCount_le_card_mul_pred`,
  `InformationTheory.SystemPartition.ofTwoBlocks`,
  `InformationTheory.SystemPartition.cutCount_ofTwoBlocks_inputs_outputs`,
  `InformationTheory.SystemPartition.cutCount_ofTwoBlocks_outputs_inputs`,
  `InformationTheory.SystemPartition.ofThreeBlocks`,
  `InformationTheory.SystemPartition.cutCount_ofThreeBlocks_both_outputs_inputs`.
- `InformationTheory.unitCutSet`, `InformationTheory.sysPartUnitTpm`,
  `InformationTheory.sysEffectRep`, `InformationTheory.sysPartEffectRep`,
  `InformationTheory.sysPhiEffect`, `InformationTheory.sysPhiEffect_nonneg`,
  `InformationTheory.sysCauseLikelihood`, `InformationTheory.sysPartCauseLikelihood`,
  `InformationTheory.sysCauseRep`, `InformationTheory.sysPartCauseRep`,
  `InformationTheory.sysPhiCause`, `InformationTheory.sysPhiCause_nonneg`,
  `InformationTheory.sysPhiPart`, `InformationTheory.sysPhiPart_nonneg`.
- `InformationTheory.sysPhi`, `InformationTheory.sysPhi_eq_zero_of_card_le_one`,
  `InformationTheory.sysPhi_nonneg`, `InformationTheory.sysPhi_le_of_witness`,
  `InformationTheory.four_le_sysPhi_of_floors`, `InformationTheory.IsComplex`.
- `InformationTheory.cutLinearMap`, `InformationTheory.uncutUnits`,
  `InformationTheory.uncutLinearMap`, `InformationTheory.sysPhiEffect_ofDeterministic`,
  `InformationTheory.sysPhiCause_ofDeterministic`,
  `InformationTheory.sysPhiCause_ofDeterministic_of_not_exists`.
- `InformationTheory.threeUnit_twoBlock_vs_threeBlock_cutCount_witness`,
  `InformationTheory.twoUnit_copy_sysPhi_witness`.

## References

* A. Mayeux, *Existence of an infinite family of substrates satisfying all the postulates of
  integrated information theory, exclusion included, with arbitrarily large integrated
  information*, arXiv:2610.02219 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset

namespace InformationTheory

noncomputable section

/-! ### 1. Directional System Partitions and Cut Sets -/

/-- Directional cut mode assigned to a block of a system partition: incoming connections cut
(`inputs`), outgoing connections cut (`outputs`), or both (`both`). -/
inductive BlockCutMode : Type
  | inputs
  | outputs
  | both
  deriving DecidableEq, Repr

instance instFintypeBlockCutMode : Fintype BlockCutMode where
  elems := {.inputs, .outputs, .both}
  complete m := by cases m <;> simp

/-- Explicit enumeration of `Finset.univ : Finset BlockCutMode`. -/
lemma BlockCutMode.univ_eq :
    (Finset.univ : Finset BlockCutMode) = {.inputs, .outputs, .both} := rfl

/-- Cardinality of `BlockCutMode`. -/
@[simp, grind =]
lemma BlockCutMode.card : Fintype.card BlockCutMode = 3 := rfl

/-- A directional partition of a finite unit set `S` into at least two nonempty blocks, each
equipped with a `BlockCutMode` (canonicalized to `.inputs` outside `part.parts`). -/
structure SystemPartition {V : Type*} [DecidableEq V] (S : Finset V) where
  /-- Underlying finite set partition of `S`. -/
  part : Finpartition S
  /-- A system partition has at least two blocks. -/
  two_le_parts : 2 ≤ part.parts.card
  /-- Cut mode assigned to each block. -/
  mode : Finset V → BlockCutMode
  /-- Canonical default value of `mode` outside `part.parts`. -/
  mode_of_notMem : ∀ p ∉ part.parts, mode p = .inputs

namespace SystemPartition

variable {V : Type*} [DecidableEq V] {S : Finset V}

/-- Extensionality for `SystemPartition`: two directional partitions of `S` are equal if they
have the same underlying `Finpartition` and agree on `mode` across all blocks. -/
@[ext]
theorem ext {θ₁ θ₂ : SystemPartition S} (hpart : θ₁.part = θ₂.part)
    (hmode : ∀ p ∈ θ₁.part.parts, θ₁.mode p = θ₂.mode p) : θ₁ = θ₂ := by
  have hmode_eq : θ₁.mode = θ₂.mode := by
    ext p; by_cases hp : p ∈ θ₁.part.parts
    · exact hmode p hp
    · rw [θ₁.mode_of_notMem p hp, θ₂.mode_of_notMem p (hpart ▸ hp)]
  cases θ₁; cases θ₂; simp only [mk.injEq]; exact ⟨hpart, hmode_eq⟩

instance instDecidableEqSystemPartition (S : Finset V) : DecidableEq (SystemPartition S) :=
  fun θ₁ θ₂ ↦
    if hpart : θ₁.part = θ₂.part then
      if hmode : ∀ p ∈ θ₁.part.parts, θ₁.mode p = θ₂.mode p then isTrue (ext hpart hmode)
      else isFalse fun h ↦ hmode fun _ _ ↦ h ▸ rfl
    else isFalse fun h ↦ hpart (congrArg part h)

instance instFintypeSystemPartition (S : Finset V) : Fintype (SystemPartition S) := by
  let encode : SystemPartition S → S.powerset.powerset × (S.powerset → BlockCutMode) := fun θ ↦
    (⟨θ.part.parts, Finset.mem_powerset.2 fun p hp ↦ Finset.mem_powerset.2 (θ.part.le hp)⟩,
     fun p ↦ θ.mode p.val)
  refine Fintype.ofInjective encode fun θ₁ θ₂ h ↦ ?_
  have hp_sets : θ₁.part.parts = θ₂.part.parts := congrArg Subtype.val (congrArg Prod.fst h)
  exact ext (Finpartition.ext hp_sets) fun p hp ↦
    congrFun (congrArg Prod.snd h) ⟨p, Finset.mem_powerset.2 (θ₁.part.le hp)⟩

/-- The unique block `p ∈ θ.part.parts` containing the unit `j : S`. -/
def blockOf (θ : SystemPartition S) (j : S) : Finset V := θ.part.part j.val
/-- Definitional unfolding of `SystemPartition.blockOf`. -/
lemma blockOf_def (θ : SystemPartition S) (j : S) : θ.blockOf j = θ.part.part j.val := by rfl
/-- The block `θ.blockOf j` belongs to `θ.part.parts`. -/
lemma blockOf_mem_parts (θ : SystemPartition S) (j : S) : θ.blockOf j ∈ θ.part.parts :=
  θ.part.part_mem.2 j.property
/-- Every unit `j : S` lies in its assigned block `θ.blockOf j`. -/
lemma mem_blockOf (θ : SystemPartition S) (j : S) : j.val ∈ θ.blockOf j :=
  θ.part.mem_part j.property
/-- Uniqueness of `θ.blockOf j`: any block `p ∈ θ.part.parts` with `j.1 ∈ p` equals `θ.blockOf j`.
-/
lemma blockOf_eq_of_mem (θ : SystemPartition S) {p : Finset V} (hp : p ∈ θ.part.parts)
    {j : S} (hj : j.val ∈ p) : θ.blockOf j = p :=
  θ.part.part_eq_of_mem hp hj
/-- Each block `θ.blockOf j` is a subset of `S`. -/
lemma blockOf_subset (θ : SystemPartition S) (j : S) : θ.blockOf j ⊆ S :=
  θ.part.le (θ.blockOf_mem_parts j)
/-- Source units in `S \ p` whose directed connections into block `p` are severed by `θ`. -/
def cutSet (θ : SystemPartition S) (p : Finset V) : Finset V :=
  match θ.mode p with
  | .inputs | .both => S \ p
  | .outputs => (θ.part.parts.erase p).biUnion fun q ↦
      match θ.mode q with | .outputs | .both => q | .inputs => ∅
/-- Definitional unfolding of `SystemPartition.cutSet`. -/
lemma cutSet_def (θ : SystemPartition S) (p : Finset V) :
    θ.cutSet p = match θ.mode p with
      | .inputs | .both => S \ p
      | .outputs => (θ.part.parts.erase p).biUnion fun q ↦
          match θ.mode q with | .outputs | .both => q | .inputs => ∅ := by rfl
/-- Evaluation of `cutSet` on a block with mode `.inputs`. -/
@[simp, grind =]
lemma cutSet_inputs (θ : SystemPartition S) {p : Finset V} (hm : θ.mode p = .inputs) :
    θ.cutSet p = S \ p := by simp [cutSet_def, hm]
/-- Evaluation of `cutSet` on a block with mode `.both`. -/
@[simp, grind =]
lemma cutSet_both (θ : SystemPartition S) {p : Finset V} (hm : θ.mode p = .both) :
    θ.cutSet p = S \ p := by simp [cutSet_def, hm]
/-- Evaluation of `cutSet` on a block with mode `.outputs`. -/
@[simp, grind =]
lemma cutSet_outputs (θ : SystemPartition S) {p : Finset V} (hm : θ.mode p = .outputs) :
    θ.cutSet p = (θ.part.parts.erase p).biUnion fun q ↦
      match θ.mode q with | .outputs | .both => q | .inputs => ∅ := by simp [cutSet_def, hm]
/-- Every directional cut set `θ.cutSet p` is contained in `S \ p`. -/
lemma cutSet_subset_sdiff (θ : SystemPartition S) (p : Finset V) : θ.cutSet p ⊆ S \ p := by
  cases hm : θ.mode p
  · rw [cutSet_inputs θ hm]
  · by_cases hp : p ∈ θ.part.parts
    · rw [cutSet_outputs θ hm]; intro x hx
      obtain ⟨q, hq_erase, hxq⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hq_ne, hq⟩ := Finset.mem_erase.1 hq_erase
      have hxq_mem : x ∈ q := by
        cases hmq : θ.mode q <;> rw [hmq] at hxq <;> dsimp only at hxq
        · exact absurd hxq (Finset.notMem_empty x)
        · exact hxq
        · exact hxq
      exact Finset.mem_sdiff.2
        ⟨θ.part.le hq hxq_mem, fun hxp ↦ hq_ne (θ.part.eq_of_mem_parts hq hp hxq_mem hxp)⟩
    · have hin := θ.mode_of_notMem p hp; rw [hm] at hin; cases hin
  · rw [cutSet_both θ hm]
/-- No element of `p` belongs to `θ.cutSet p`. -/
lemma notMem_cutSet_self (θ : SystemPartition S) (p : Finset V) {x : V} (hx : x ∈ p) :
    x ∉ θ.cutSet p := fun hxc ↦ (Finset.mem_sdiff.1 (θ.cutSet_subset_sdiff p hxc)).2 hx
/-- Total number of directed edges severed across all blocks of `θ`. -/
def cutCount (θ : SystemPartition S) : ℕ := ∑ p ∈ θ.part.parts, p.card * (θ.cutSet p).card
/-- Definitional unfolding of `SystemPartition.cutCount`. -/
lemma cutCount_def (θ : SystemPartition S) :
    θ.cutCount = ∑ p ∈ θ.part.parts, p.card * (θ.cutSet p).card := by rfl

/-- Universal upper bound `θ.cutCount ≤ S.card * (S.card - 1)` on severed directed edges. -/
theorem cutCount_le_card_mul_pred (θ : SystemPartition S) :
    θ.cutCount ≤ S.card * (S.card - 1) := by
  rw [cutCount_def]
  calc ∑ p ∈ θ.part.parts, p.card * (θ.cutSet p).card
      ≤ ∑ p ∈ θ.part.parts, p.card * (S.card - 1) := by
        refine Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left p.card ?_
        have hp_pos : 1 ≤ p.card := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hp)
        calc (θ.cutSet p).card ≤ (S \ p).card := Finset.card_le_card (θ.cutSet_subset_sdiff p)
          _ = S.card - p.card := Finset.card_sdiff_of_subset (θ.part.le hp)
          _ ≤ S.card - 1 := Nat.sub_le_sub_left hp_pos S.card
    _ = (∑ p ∈ θ.part.parts, p.card) * (S.card - 1) := (Finset.sum_mul _ _ _).symm
    _ = S.card * (S.card - 1) := by rw [θ.part.sum_card_parts]

private lemma twoBlocks_ne {P : Finset V} (hPne : P.Nonempty) : P ≠ S \ P := by
  intro h; obtain ⟨x, hx⟩ := hPne; exact (Finset.mem_sdiff.1 (h ▸ hx)).2 hx

/-- Construct a two-block directional system partition `{P, S \ P}` with modes `m₁, m₂`. -/
def ofTwoBlocks {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty) (hPcne : (S \ P).Nonempty)
    (m₁ m₂ : BlockCutMode) : SystemPartition S where
  part :=
    { parts := {P, S \ P}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact disjoint_sdiff
        · exact disjoint_sdiff.symm
        · exact (hab rfl).elim
      sup_parts := by
        rw [Finset.sup_insert, Finset.sup_singleton, id, id, Finset.union_sdiff_of_subset hP]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hPne.ne_empty.symm, hPcne.ne_empty.symm⟩ }
  two_le_parts := by rw [Finset.card_pair (twoBlocks_ne hPne)]
  mode q := if q = P then m₁ else if q = S \ P then m₂ else .inputs
  mode_of_notMem q hq := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; simp [hq.1, hq.2]

/-- Definitional unfolding of `SystemPartition.ofTwoBlocks`. -/
lemma ofTwoBlocks_def {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty) (hPcne : (S \ P).Nonempty)
    (m₁ m₂ : BlockCutMode) : (ofTwoBlocks hP hPne hPcne m₁ m₂).part.parts = {P, S \ P} := by rfl

/-- Mode assigned to `P` in `ofTwoBlocks`. -/
@[simp, grind =]
lemma ofTwoBlocks_mode_left {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty)
    (hPcne : (S \ P).Nonempty) (m₁ m₂ : BlockCutMode) :
    (ofTwoBlocks hP hPne hPcne m₁ m₂).mode P = m₁ := by simp [ofTwoBlocks]

/-- Mode assigned to `S \ P` in `ofTwoBlocks`. -/
@[simp, grind =]
lemma ofTwoBlocks_mode_right {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty)
    (hPcne : (S \ P).Nonempty) (m₁ m₂ : BlockCutMode) :
    (ofTwoBlocks hP hPne hPcne m₁ m₂).mode (S \ P) = m₂ := by
  have hne : S \ P ≠ P := (twoBlocks_ne hPne).symm; simp [ofTwoBlocks, hne]

/-- Exact cut count of a two-block partition `{P, S \ P}` with modes `(.inputs, .outputs)`. -/
theorem cutCount_ofTwoBlocks_inputs_outputs {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty)
    (hPcne : (S \ P).Nonempty) :
    (ofTwoBlocks hP hPne hPcne .inputs .outputs).cutCount = P.card * (S \ P).card := by
  set θ := ofTwoBlocks hP hPne hPcne .inputs .outputs
  have hne : P ≠ S \ P := twoBlocks_ne hPne
  have herase : θ.part.parts.erase (S \ P) = {P} := by
    rw [ofTwoBlocks_def, Finset.pair_comm,
      Finset.erase_insert (Finset.notMem_singleton.2 hne.symm)]
  have hcut1 : θ.cutSet P = S \ P := cutSet_inputs θ (ofTwoBlocks_mode_left hP hPne hPcne _ _)
  have hcut2 : θ.cutSet (S \ P) = ∅ := by
    rw [cutSet_outputs θ (ofTwoBlocks_mode_right hP hPne hPcne _ _), herase,
      Finset.singleton_biUnion, ofTwoBlocks_mode_left]
  rw [cutCount_def, ofTwoBlocks_def, Finset.sum_pair hne, hcut1, hcut2, Finset.card_empty,
    mul_zero, add_zero]

/-- Exact cut count of a two-block partition `{P, S \ P}` with modes `(.outputs, .inputs)`. -/
theorem cutCount_ofTwoBlocks_outputs_inputs {P : Finset V} (hP : P ⊆ S) (hPne : P.Nonempty)
    (hPcne : (S \ P).Nonempty) :
    (ofTwoBlocks hP hPne hPcne .outputs .inputs).cutCount = (S \ P).card * P.card := by
  set θ := ofTwoBlocks hP hPne hPcne .outputs .inputs
  have hne : P ≠ S \ P := twoBlocks_ne hPne
  have herase : θ.part.parts.erase P = {S \ P} := by
    rw [ofTwoBlocks_def, Finset.erase_insert (Finset.notMem_singleton.2 hne)]
  have hcut1 : θ.cutSet P = ∅ := by
    rw [cutSet_outputs θ (ofTwoBlocks_mode_left hP hPne hPcne _ _), herase,
      Finset.singleton_biUnion, ofTwoBlocks_mode_right]
  have hcut2 : θ.cutSet (S \ P) = P := by
    rw [cutSet_inputs θ (ofTwoBlocks_mode_right hP hPne hPcne _ _), Finset.sdiff_sdiff_eq_self hP]
  rw [cutCount_def, ofTwoBlocks_def, Finset.sum_pair hne, hcut1, hcut2, Finset.card_empty,
    mul_zero, zero_add]

omit [DecidableEq V] in
private lemma ne_of_nonempty_disjoint {A B : Finset V} (hA : A.Nonempty) (hAB : Disjoint A B) :
    A ≠ B := by
  intro h; subst h; obtain ⟨x, hx⟩ := hA; exact Finset.disjoint_left.1 hAB hx hx

/-- Construct a three-block directional system partition `{B₁, B₂, B₃}` with modes `m₁, m₂, m₃`.
-/
def ofThreeBlocks {B₁ B₂ B₃ : Finset V} (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty)
    (h₃ : B₃.Nonempty) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) (m₁ m₂ m₃ : BlockCutMode) : SystemPartition S where
  part :=
    { parts := {B₁, B₂, B₃}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact h₁₂
        · exact h₁₃
        · exact h₁₂.symm
        · exact (hab rfl).elim
        · exact h₂₃
        · exact h₁₃.symm
        · exact h₂₃.symm
        · exact (hab rfl).elim
      sup_parts := by
        rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, id, id, id,
          ← Finset.union_assoc, hcov]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h₁.ne_empty.symm, h₂.ne_empty.symm, h₃.ne_empty.symm⟩ }
  two_le_parts := by
    have hnot1 : B₁ ∉ ({B₂, B₃} : Finset (Finset V)) := by
      simp [ne_of_nonempty_disjoint h₁ h₁₂, ne_of_nonempty_disjoint h₁ h₁₃]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (ne_of_nonempty_disjoint h₂ h₂₃)]
    decide
  mode q := if q = B₁ then m₁ else if q = B₂ then m₂ else if q = B₃ then m₃ else .inputs
  mode_of_notMem q hq := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; simp [hq.1, hq.2.1, hq.2.2]

/-- Definitional unfolding of `SystemPartition.ofThreeBlocks`. -/
lemma ofThreeBlocks_def {B₁ B₂ B₃ : Finset V} (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty)
    (h₃ : B₃.Nonempty) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) (m₁ m₂ m₃ : BlockCutMode) :
    (ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov m₁ m₂ m₃).part.parts = {B₁, B₂, B₃} := by rfl
/-- Mode assigned to `B₁` in `ofThreeBlocks`. -/
@[simp, grind =]
lemma ofThreeBlocks_mode_first {B₁ B₂ B₃ : Finset V} (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty)
    (h₃ : B₃.Nonempty) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) (m₁ m₂ m₃ : BlockCutMode) :
    (ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov m₁ m₂ m₃).mode B₁ = m₁ := by simp [ofThreeBlocks]
/-- Mode assigned to `B₂` in `ofThreeBlocks`. -/
@[simp, grind =]
lemma ofThreeBlocks_mode_second {B₁ B₂ B₃ : Finset V} (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty)
    (h₃ : B₃.Nonempty) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) (m₁ m₂ m₃ : BlockCutMode) :
    (ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov m₁ m₂ m₃).mode B₂ = m₂ := by
  have hne : B₂ ≠ B₁ := (ne_of_nonempty_disjoint h₁ h₁₂).symm; simp [ofThreeBlocks, hne]
/-- Mode assigned to `B₃` in `ofThreeBlocks`. -/
@[simp, grind =]
lemma ofThreeBlocks_mode_third {B₁ B₂ B₃ : Finset V} (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty)
    (h₃ : B₃.Nonempty) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) (m₁ m₂ m₃ : BlockCutMode) :
    (ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov m₁ m₂ m₃).mode B₃ = m₃ := by
  have hne₁ : B₃ ≠ B₁ := (ne_of_nonempty_disjoint h₁ h₁₃).symm
  have hne₂ : B₃ ≠ B₂ := (ne_of_nonempty_disjoint h₂ h₂₃).symm
  simp [ofThreeBlocks, hne₁, hne₂]

/-- Exact cut count of `{B₁, B₂, B₃}` with modes `(.both, .outputs, .inputs)`. -/
theorem cutCount_ofThreeBlocks_both_outputs_inputs {B₁ B₂ B₃ : Finset V}
    (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty) (h₃ : B₃.Nonempty)
    (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃)
    (hcov : B₁ ∪ B₂ ∪ B₃ = S) :
    (ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov .both .outputs .inputs).cutCount =
      B₁.card * (B₂.card + B₃.card) + B₂.card * B₁.card + B₃.card * (B₁.card + B₂.card) := by
  set θ := ofThreeBlocks h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov .both .outputs .inputs
  have hne₁₂ : B₁ ≠ B₂ := ne_of_nonempty_disjoint h₁ h₁₂
  have hne₁₃ : B₁ ≠ B₃ := ne_of_nonempty_disjoint h₁ h₁₃
  have hne₂₃ : B₂ ≠ B₃ := ne_of_nonempty_disjoint h₂ h₂₃
  have hnot1 : B₁ ∉ ({B₂, B₃} : Finset (Finset V)) := by simp [hne₁₂, hne₁₃]
  have hsdiff1 : S \ B₁ = B₂ ∪ B₃ := by
    rw [← hcov, Finset.union_assoc,
      Finset.union_sdiff_cancel_left (Finset.disjoint_union_right.2 ⟨h₁₂, h₁₃⟩)]
  have hsdiff3 : S \ B₃ = B₁ ∪ B₂ := by
    rw [← hcov, Finset.union_sdiff_cancel_right (Finset.disjoint_union_left.2 ⟨h₁₃, h₂₃⟩)]
  have herase2 : θ.part.parts.erase B₂ = {B₁, B₃} := by
    rw [ofThreeBlocks_def]; ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq2, h⟩ ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h2 ↦ (hq2 h2).elim) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hne₁₂, Or.inl h1⟩)
        (fun h3 ↦ ⟨h3 ▸ hne₂₃.symm, Or.inr (Or.inr h3)⟩)⟩
  have hcut1 : θ.cutSet B₁ = B₂ ∪ B₃ := by
    rw [cutSet_both θ (ofThreeBlocks_mode_first h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov _ _ _), hsdiff1]
  have hcut2 : θ.cutSet B₂ = B₁ := by
    rw [cutSet_outputs θ (ofThreeBlocks_mode_second h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov _ _ _), herase2,
      Finset.biUnion_insert, Finset.singleton_biUnion, ofThreeBlocks_mode_first,
      ofThreeBlocks_mode_third, Finset.union_empty]
  have hcut3 : θ.cutSet B₃ = B₁ ∪ B₂ := by
    rw [cutSet_inputs θ (ofThreeBlocks_mode_third h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hcov _ _ _), hsdiff3]
  rw [cutCount_def, ofThreeBlocks_def, Finset.sum_insert hnot1, Finset.sum_pair hne₂₃,
    hcut1, hcut2, hcut3, Finset.card_union_of_disjoint h₂₃, Finset.card_union_of_disjoint h₁₂]
  ring

end SystemPartition

/-! ### 2. Partitioned Effect and Cause Repertoires -/

section Repertoires

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Set of units in `S` whose directed connections into unit `j : S` are severed by `θ`. -/
def unitCutSet (θ : SystemPartition (Finset.univ : Finset S)) (j : S) : Finset S :=
  θ.cutSet (θ.blockOf ⟨j, Finset.mem_univ j⟩)
/-- Definitional unfolding of `InformationTheory.unitCutSet`. -/
lemma unitCutSet_def (θ : SystemPartition (Finset.univ : Finset S)) (j : S) :
    unitCutSet θ j = θ.cutSet (θ.blockOf ⟨j, Finset.mem_univ j⟩) := by rfl
/-- A unit `j` never lies in its own cut set `unitCutSet θ j`. -/
lemma notMem_unitCutSet_self (θ : SystemPartition (Finset.univ : Finset S)) (j : S) :
    j ∉ unitCutSet θ j :=
  θ.notMem_cutSet_self (θ.blockOf ⟨j, Finset.mem_univ j⟩) (θ.mem_blockOf ⟨j, Finset.mem_univ j⟩)

/-- Partitioned single-unit activation probability obtained by marginalizing `subS.tpm j` over
uniform independent noise on `unitCutSet θ j`. -/
def sysPartUnitTpm (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) : ℝ :=
  ((1 / 2 : ℝ) ^ (unitCutSet θ j).card) *
    ∑ z : (unitCutSet θ j) → Bool,
      subS.tpm j (BinarySubstrate.extendSubState (unitCutSet θ j) z sS)
/-- Definitional unfolding of `InformationTheory.sysPartUnitTpm`. -/
lemma sysPartUnitTpm_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) :
    sysPartUnitTpm subS θ j sS = ((1 / 2 : ℝ) ^ (unitCutSet θ j).card) *
      ∑ z : (unitCutSet θ j) → Bool,
        subS.tpm j (BinarySubstrate.extendSubState (unitCutSet θ j) z sS) := by rfl
omit [Fintype S] in
private lemma half_pow_mul_sum_one (C : Finset S) :
    ((1 / 2 : ℝ) ^ C.card) * ∑ _z : C → Bool, (1 : ℝ) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
/-- Partitioned single-unit activation probabilities are nonnegative. -/
lemma sysPartUnitTpm_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) :
    0 ≤ sysPartUnitTpm subS θ j sS :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun z _ ↦ subS.tpm_nonneg j _)
/-- Partitioned single-unit activation probabilities are at most `1`. -/
lemma sysPartUnitTpm_le_one (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) :
    sysPartUnitTpm subS θ j sS ≤ 1 := by
  rw [sysPartUnitTpm_def]
  calc ((1 / 2 : ℝ) ^ (unitCutSet θ j).card) *
        ∑ z : (unitCutSet θ j) → Bool,
          subS.tpm j (BinarySubstrate.extendSubState (unitCutSet θ j) z sS)
      ≤ ((1 / 2 : ℝ) ^ (unitCutSet θ j).card) * ∑ _z : (unitCutSet θ j) → Bool, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ subS.tpm_le_one j _)
          (pow_nonneg (by norm_num) _)
    _ = 1 := half_pow_mul_sum_one (unitCutSet θ j)
/-- Partitioned Bernoulli mass `probBit (sysPartUnitTpm subS θ j sS) b` equals the uniform
average of `subS.unitProb j _ b` over cut configurations. -/
lemma probBit_sysPartUnitTpm_eq (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) (b : Bool) :
    BinarySubstrate.probBit (sysPartUnitTpm subS θ j sS) b =
      ((1 / 2 : ℝ) ^ (unitCutSet θ j).card) *
        ∑ z : (unitCutSet θ j) → Bool,
          subS.unitProb j (BinarySubstrate.extendSubState (unitCutSet θ j) z sS) b := by
  cases b
  · have h1 := (half_pow_mul_sum_one (unitCutSet θ j)).symm
    rw [BinarySubstrate.probBit_false, sysPartUnitTpm_def]; conv_lhs => arg 1; rw [h1]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; rfl
  · rw [BinarySubstrate.probBit_true, sysPartUnitTpm_def]; rfl
/-- Total Bernoulli mass of `probBit (sysPartUnitTpm subS θ j sS)` over `Bool` equals `1`. -/
lemma sum_probBit_sysPartUnitTpm (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) :
    ∑ b : Bool, BinarySubstrate.probBit (sysPartUnitTpm subS θ j sS) b = 1 :=
  BinarySubstrate.sum_probBit _

/-- Unpartitioned effect repertoire `P(Y = yS | X = sS)` on `S`. -/
def sysEffectRep (subS : BinarySubstrate S) (sS yS : S → Bool) : ℝ :=
  subS.jointProb Finset.univ sS yS
omit [DecidableEq S] in
/-- Definitional unfolding of `InformationTheory.sysEffectRep`. -/
lemma sysEffectRep_def (subS : BinarySubstrate S) (sS yS : S → Bool) :
    sysEffectRep subS sS yS = subS.jointProb Finset.univ sS yS := by rfl
omit [DecidableEq S] in
/-- Nonnegativity of `sysEffectRep`. -/
lemma sysEffectRep_nonneg (subS : BinarySubstrate S) (sS yS : S → Bool) :
    0 ≤ sysEffectRep subS sS yS := subS.jointProb_nonneg Finset.univ sS yS
/-- Normalization of `sysEffectRep` over all future states `yS : S → Bool`. -/
theorem sum_sysEffectRep (subS : BinarySubstrate S) (sS : S → Bool) :
    ∑ yS : S → Bool, sysEffectRep subS sS yS = 1 := subS.sum_jointProb_univ_eq_one sS

/-- Partitioned effect repertoire under directional partition `θ`. -/
def sysPartEffectRep (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS yS : S → Bool) : ℝ :=
  ∏ j : S, BinarySubstrate.probBit (sysPartUnitTpm subS θ j sS) (yS j)
/-- Definitional unfolding of `InformationTheory.sysPartEffectRep`. -/
lemma sysPartEffectRep_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS yS : S → Bool) :
    sysPartEffectRep subS θ sS yS =
      ∏ j : S, BinarySubstrate.probBit (sysPartUnitTpm subS θ j sS) (yS j) := by rfl
/-- Nonnegativity of `sysPartEffectRep`. -/
lemma sysPartEffectRep_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS yS : S → Bool) :
    0 ≤ sysPartEffectRep subS θ sS yS :=
  Finset.prod_nonneg fun j _ ↦
    BinarySubstrate.probBit_nonneg (sysPartUnitTpm_nonneg subS θ j sS)
      (sysPartUnitTpm_le_one subS θ j sS) (yS j)
/-- Normalization of `sysPartEffectRep` over all future states `yS : S → Bool`. -/
theorem sum_sysPartEffectRep (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    ∑ yS : S → Bool, sysPartEffectRep subS θ sS yS = 1 := by
  simp only [sysPartEffectRep_def, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ sum_probBit_sysPartUnitTpm subS θ j sS

private lemma sysPartUnitProb_pos_of_unitProb_ne_zero (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (sS : S → Bool) (b : Bool)
    (hb : subS.unitProb j sS b ≠ 0) :
    0 < BinarySubstrate.probBit (sysPartUnitTpm subS θ j sS) b := by
  rw [probBit_sysPartUnitTpm_eq]; refine mul_pos (pow_pos (by norm_num) _) ?_
  let z₀ : (unitCutSet θ j) → Bool := fun k ↦ sS k.val
  have hz₀_ext : BinarySubstrate.extendSubState (unitCutSet θ j) z₀ sS = sS := by
    rw [BinarySubstrate.extendSubState_restrict, BinarySubstrate.patchState_self]
  have hterm : 0 < subS.unitProb j (BinarySubstrate.extendSubState (unitCutSet θ j) z₀ sS) b := by
    rw [hz₀_ext]; exact lt_of_le_of_ne (subS.unitProb_nonneg j sS b) (Ne.symm hb)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun z : (unitCutSet θ j) → Bool ↦
      subS.unitProb j (BinarySubstrate.extendSubState (unitCutSet θ j) z sS) b)
    (fun z _ ↦ subS.unitProb_nonneg j _ b) (Finset.mem_univ z₀))

/-- Absolute continuity of the effect repertoire with respect to the partitioned effect
repertoire: positive unpartitioned probability implies strictly positive partitioned probability.
-/
lemma sysPartEffectRep_pos_of_sysEffectRep_ne_zero (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS yS : S → Bool)
    (h : sysEffectRep subS sS yS ≠ 0) : 0 < sysPartEffectRep subS θ sS yS := by
  rw [sysPartEffectRep_def]
  refine Finset.prod_pos fun j _ ↦ sysPartUnitProb_pos_of_unitProb_ne_zero subS θ j sS (yS j) ?_
  intro hj; apply h; rw [sysEffectRep_def, BinarySubstrate.jointProb_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- Effect integrated information $\varphi_e(\theta) = \mathrm{id}(p_e, p_e^\theta)$ under
directional partition `θ`. -/
def sysPhiEffect (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) : ℝ :=
  intrinsicDiff (sysEffectRep subS sS) (sysPartEffectRep subS θ sS)
/-- Definitional unfolding of `InformationTheory.sysPhiEffect`. -/
lemma sysPhiEffect_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    sysPhiEffect subS θ sS =
      intrinsicDiff (sysEffectRep subS sS) (sysPartEffectRep subS θ sS) := by rfl
/-- Nonnegativity of effect integrated information `sysPhiEffect`. -/
theorem sysPhiEffect_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    0 ≤ sysPhiEffect subS θ sS :=
  intrinsicDiff_nonneg (sysEffectRep_nonneg subS sS) (sysPartEffectRep_nonneg subS θ sS)
    (sum_sysEffectRep subS sS) (sum_sysPartEffectRep subS θ sS)
    (sysPartEffectRep_pos_of_sysEffectRep_ne_zero subS θ sS)

/-- Unpartitioned cause likelihood `P(X' = sS | X = xS)` of candidate cause state `xS`. -/
def sysCauseLikelihood (subS : BinarySubstrate S) (sS xS : S → Bool) : ℝ :=
  subS.jointProb Finset.univ xS sS
omit [DecidableEq S] in
/-- Definitional unfolding of `InformationTheory.sysCauseLikelihood`. -/
lemma sysCauseLikelihood_def (subS : BinarySubstrate S) (sS xS : S → Bool) :
    sysCauseLikelihood subS sS xS = subS.jointProb Finset.univ xS sS := by rfl
omit [DecidableEq S] in
/-- Nonnegativity of `sysCauseLikelihood`. -/
lemma sysCauseLikelihood_nonneg (subS : BinarySubstrate S) (sS xS : S → Bool) :
    0 ≤ sysCauseLikelihood subS sS xS := subS.jointProb_nonneg Finset.univ xS sS

/-- Partitioned cause likelihood `∏ j : S, probBit (sysPartUnitTpm subS θ j xS) (sS j)`. -/
def sysPartCauseLikelihood (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) : ℝ :=
  ∏ j : S, BinarySubstrate.probBit (sysPartUnitTpm subS θ j xS) (sS j)
/-- Definitional unfolding of `InformationTheory.sysPartCauseLikelihood`. -/
lemma sysPartCauseLikelihood_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) :
    sysPartCauseLikelihood subS θ sS xS =
      ∏ j : S, BinarySubstrate.probBit (sysPartUnitTpm subS θ j xS) (sS j) := by rfl
/-- Nonnegativity of `sysPartCauseLikelihood`. -/
lemma sysPartCauseLikelihood_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) :
    0 ≤ sysPartCauseLikelihood subS θ sS xS :=
  Finset.prod_nonneg fun j _ ↦
    BinarySubstrate.probBit_nonneg (sysPartUnitTpm_nonneg subS θ j xS)
      (sysPartUnitTpm_le_one subS θ j xS) (sS j)

/-- Absolute continuity of cause likelihoods: `sysCauseLikelihood subS sS xS ≠ 0` implies
`0 < sysPartCauseLikelihood subS θ sS xS`. -/
lemma sysPartCauseLikelihood_pos_of_sysCauseLikelihood_ne_zero (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool)
    (h : sysCauseLikelihood subS sS xS ≠ 0) : 0 < sysPartCauseLikelihood subS θ sS xS := by
  rw [sysPartCauseLikelihood_def]
  refine Finset.prod_pos fun j _ ↦ sysPartUnitProb_pos_of_unitProb_ne_zero subS θ j xS (sS j) ?_
  intro hj; apply h; rw [sysCauseLikelihood_def, BinarySubstrate.jointProb_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- Normalized Bayesian cause repertoire under a uniform cause prior (`0` when `Z = 0`). -/
def sysCauseRep (subS : BinarySubstrate S) (sS xS : S → Bool) : ℝ :=
  let Z := ∑ x' : S → Bool, sysCauseLikelihood subS sS x'
  if Z = 0 then 0 else sysCauseLikelihood subS sS xS / Z
/-- Definitional unfolding of `InformationTheory.sysCauseRep`. -/
lemma sysCauseRep_def (subS : BinarySubstrate S) (sS xS : S → Bool) :
    sysCauseRep subS sS xS = let Z := ∑ x' : S → Bool, sysCauseLikelihood subS sS x'
      if Z = 0 then 0 else sysCauseLikelihood subS sS xS / Z := by rfl
/-- Nonnegativity of `sysCauseRep`. -/
lemma sysCauseRep_nonneg (subS : BinarySubstrate S) (sS xS : S → Bool) :
    0 ≤ sysCauseRep subS sS xS := by
  rw [sysCauseRep_def]; dsimp only; split_ifs with hZ
  · exact le_rfl
  · exact div_nonneg (sysCauseLikelihood_nonneg subS sS xS)
      (Finset.sum_nonneg fun x' _ ↦ sysCauseLikelihood_nonneg subS sS x')

/-- Normalized partitioned cause repertoire under directional partition `θ` (`0` when `Z = 0`). -/
def sysPartCauseRep (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) : ℝ :=
  let Z := ∑ x' : S → Bool, sysPartCauseLikelihood subS θ sS x'
  if Z = 0 then 0 else sysPartCauseLikelihood subS θ sS xS / Z
/-- Definitional unfolding of `InformationTheory.sysPartCauseRep`. -/
lemma sysPartCauseRep_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) :
    sysPartCauseRep subS θ sS xS = let Z := ∑ x' : S → Bool, sysPartCauseLikelihood subS θ sS x'
      if Z = 0 then 0 else sysPartCauseLikelihood subS θ sS xS / Z := by rfl
/-- Nonnegativity of `sysPartCauseRep`. -/
lemma sysPartCauseRep_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS xS : S → Bool) :
    0 ≤ sysPartCauseRep subS θ sS xS := by
  rw [sysPartCauseRep_def]; dsimp only; split_ifs with hZ
  · exact le_rfl
  · exact div_nonneg (sysPartCauseLikelihood_nonneg subS θ sS xS)
      (Finset.sum_nonneg fun x' _ ↦ sysPartCauseLikelihood_nonneg subS θ sS x')

/-- Cause integrated information $\varphi_c(\theta) = \mathrm{id}(p_c, p_c^\theta)$ under
directional partition `θ`. -/
def sysPhiCause (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) : ℝ :=
  intrinsicDiff (sysCauseRep subS sS) (sysPartCauseRep subS θ sS)
/-- Definitional unfolding of `InformationTheory.sysPhiCause`. -/
lemma sysPhiCause_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    sysPhiCause subS θ sS =
      intrinsicDiff (sysCauseRep subS sS) (sysPartCauseRep subS θ sS) := by rfl

/-- Nonnegativity of cause integrated information `sysPhiCause`. -/
theorem sysPhiCause_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    0 ≤ sysPhiCause subS θ sS := by
  by_cases hZ : ∑ x' : S → Bool, sysCauseLikelihood subS sS x' = 0
  · have hzero : sysCauseRep subS sS = fun _ ↦ 0 := by ext x; simp [sysCauseRep_def, hZ]
    rw [sysPhiCause_def, hzero]
    by_cases hne : Nonempty (S → Bool)
    · rw [intrinsicDiff_eq_sup']
      exact le_trans (by simp) (Finset.le_sup' (f := fun y ↦
        if (0 : ℝ) = 0 then 0 else (0 : ℝ) * Real.logb 2 (0 / sysPartCauseRep subS θ sS y))
        (Finset.mem_univ (fun _ ↦ false)))
    · rw [intrinsicDiff_of_not_nonempty hne]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S → Bool, sysCauseLikelihood subS sS x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hZ (Finset.sum_eq_zero fun x' _ ↦ hall x')
    have hZp_pos : 0 < ∑ x' : S → Bool, sysPartCauseLikelihood subS θ sS x' :=
      lt_of_lt_of_le (sysPartCauseLikelihood_pos_of_sysCauseLikelihood_ne_zero subS θ sS x₀ hx₀)
        (Finset.single_le_sum (fun x' _ ↦ sysPartCauseLikelihood_nonneg subS θ sS x')
          (Finset.mem_univ x₀))
    have hsum_p : ∑ x' : S → Bool, sysCauseRep subS sS x' = 1 := by
      simp only [sysCauseRep_def, hZ, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hZ
    have hsum_q : ∑ x' : S → Bool, sysPartCauseRep subS θ sS x' = 1 := by
      simp only [sysPartCauseRep_def, hZp_pos.ne', ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hZp_pos.ne'
    rw [sysPhiCause_def]
    refine intrinsicDiff_nonneg (sysCauseRep_nonneg subS sS) (sysPartCauseRep_nonneg subS θ sS)
      hsum_p hsum_q fun x hx ↦ ?_
    have hlik_ne : sysCauseLikelihood subS sS x ≠ 0 := fun h0 ↦
      hx (by simp [sysCauseRep_def, hZ, h0])
    simp only [sysPartCauseRep_def, hZp_pos.ne', ↓reduceIte]
    exact div_pos (sysPartCauseLikelihood_pos_of_sysCauseLikelihood_ne_zero subS θ sS x hlik_ne)
      hZp_pos

/-- Partition integrated information $\varphi(\theta) = \min\{\varphi_e(\theta),
\varphi_c(\theta)\}$ for directional partition `θ`. -/
def sysPhiPart (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) : ℝ :=
  min (sysPhiEffect subS θ sS) (sysPhiCause subS θ sS)
/-- Definitional unfolding of `InformationTheory.sysPhiPart`. -/
lemma sysPhiPart_def (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    sysPhiPart subS θ sS = min (sysPhiEffect subS θ sS) (sysPhiCause subS θ sS) := by rfl
/-- Nonnegativity of partition integrated information `sysPhiPart`. -/
theorem sysPhiPart_nonneg (subS : BinarySubstrate S)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    0 ≤ sysPhiPart subS θ sS :=
  le_min (sysPhiEffect_nonneg subS θ sS) (sysPhiCause_nonneg subS θ sS)

end Repertoires

/-! ### 3. System Integrated Information and Complexes -/

section SysPhiAndComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma exists_pos_cutCount_of_two_le {S : Finset V} (hS : 2 ≤ S.card) :
    ∃ θ : SystemPartition (Finset.univ : Finset S), 0 < θ.cutCount := by
  have huniv_card : 2 ≤ (Finset.univ : Finset S).card := by simpa using hS
  obtain ⟨j₀, _⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) huniv_card)
  let P : Finset S := {j₀}
  have hP : P ⊆ (Finset.univ : Finset S) := Finset.subset_univ P
  have hPne : P.Nonempty := ⟨j₀, Finset.mem_singleton_self j₀⟩
  have hPc_card : 1 ≤ ((Finset.univ : Finset S) \ P).card := by
    rw [Finset.card_sdiff_of_subset hP, Finset.card_singleton]; omega
  have hPcne : ((Finset.univ : Finset S) \ P).Nonempty := Finset.card_pos.1 hPc_card
  refine ⟨SystemPartition.ofTwoBlocks hP hPne hPcne .inputs .outputs, ?_⟩
  rw [SystemPartition.cutCount_ofTwoBlocks_inputs_outputs, Finset.card_singleton, one_mul]
  exact hPc_card

/-- System integrated information $\varphi_s(S, s)$ of candidate subsystem `S` in state `s` with
background state `u`: returns `0` when `|S| < 2`, and otherwise evaluates the supremum of
unnormalized $\varphi(\theta)$ over directional partitions minimizing the cut-normalized ratio
$\varphi(\theta) / |\theta|$ among partitions with $|\theta| > 0$. -/
def sysPhi (sub : BinarySubstrate V) (u : V → Bool) (S : Finset V) (s : V → Bool) : ℝ :=
  if hS : 2 ≤ S.card then
    let subS := sub.condSubstrate S u; let sS : S → Bool := fun j ↦ s j.val
    let valid := Finset.univ.filter
      (fun θ : SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
    have hvalid : valid.Nonempty := by
      obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_of_two_le hS
      exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
    let minRatio := valid.inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ)
    let argMin := valid.filter fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ) = minRatio
    have hargMin : argMin.Nonempty := by
      obtain ⟨θs, hθs_mem, hθs_eq⟩ :=
        Finset.exists_mem_eq_inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ)
      exact ⟨θs, Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩⟩
    argMin.sup' hargMin fun θ ↦ sysPhiPart subS θ sS
  else 0

omit [Fintype V] in
/-- Definitional unfolding of `InformationTheory.sysPhi`. -/
lemma sysPhi_def (sub : BinarySubstrate V) (u : V → Bool) (S : Finset V) (s : V → Bool) :
    sysPhi sub u S s = if hS : 2 ≤ S.card then
      let subS := sub.condSubstrate S u; let sS : S → Bool := fun j ↦ s j.val
      let valid := Finset.univ.filter
        (fun θ : SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
      have hvalid : valid.Nonempty := by
        obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_of_two_le hS
        exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
      let minRatio := valid.inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ)
      let argMin := valid.filter fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ) = minRatio
      have hargMin : argMin.Nonempty := by
        obtain ⟨θs, hθs_mem, hθs_eq⟩ :=
          Finset.exists_mem_eq_inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ)
        exact ⟨θs, Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩⟩
      argMin.sup' hargMin fun θ ↦ sysPhiPart subS θ sS
    else 0 := by rfl

omit [Fintype V] in
/-- System integrated information vanishes on empty and singleton subsystems (`S.card ≤ 1`). -/
@[simp, grind =]
theorem sysPhi_eq_zero_of_card_le_one (sub : BinarySubstrate V) (u : V → Bool)
    {S : Finset V} (hS : S.card ≤ 1) (s : V → Bool) : sysPhi sub u S s = 0 := by
  rw [sysPhi_def, dite_eq_right (by omega : ¬ 2 ≤ S.card)]

omit [Fintype V] in
/-- System integrated information `sysPhi` is always nonnegative. -/
theorem sysPhi_nonneg (sub : BinarySubstrate V) (u : V → Bool) (S : Finset V) (s : V → Bool) :
    0 ≤ sysPhi sub u S s := by
  rw [sysPhi_def]; split_ifs with hS
  · dsimp only
    let valid := Finset.univ.filter
      (fun θ : SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
    have hvalid : valid.Nonempty := by
      obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_of_two_le hS
      exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
    obtain ⟨θs, hmem, heq⟩ := Finset.exists_mem_eq_inf' hvalid fun θ ↦
      sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val) / (θ.cutCount : ℝ)
    exact le_trans (sysPhiPart_nonneg _ θs _) (Finset.le_sup'
      (f := fun θ ↦ sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val))
      (Finset.mem_filter.2 ⟨hmem, heq.symm⟩))
  · exact le_rfl

omit [Fintype V] in
/-- Upper bound on `sysPhi sub u S s` from any witness partition `θw` with positive cut count. -/
theorem sysPhi_le_of_witness (sub : BinarySubstrate V) (u : V → Bool)
    {S : Finset V} (hS : 2 ≤ S.card) (s : V → Bool)
    (θw : SystemPartition (Finset.univ : Finset S)) (hw : 0 < θw.cutCount) :
    sysPhi sub u S s ≤ (S.card * (S.card - 1) : ℝ) *
      (sysPhiPart (sub.condSubstrate S u) θw (fun j ↦ s j.val) / (θw.cutCount : ℝ)) := by
  rw [sysPhi_def, dite_eq_left hS]; dsimp only
  refine Finset.sup'_le _ _ fun θ hθ ↦ ?_
  obtain ⟨hθ_valid, hθ_ratio⟩ := Finset.mem_filter.1 hθ
  have hθ_pos : (0 : ℝ) < θ.cutCount := Nat.cast_pos.2 (Finset.mem_filter.1 hθ_valid).2
  have hratio_le : sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val) / (θ.cutCount : ℝ) ≤
      sysPhiPart (sub.condSubstrate S u) θw (fun j ↦ s j.val) / (θw.cutCount : ℝ) := by
    rw [hθ_ratio]; exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ θw, hw⟩)
  have hpart_le : sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val) ≤ (θ.cutCount : ℝ) *
      (sysPhiPart (sub.condSubstrate S u) θw (fun j ↦ s j.val) / (θw.cutCount : ℝ)) :=
    (div_le_iff₀' hθ_pos).1 hratio_le
  have hcut_real : (θ.cutCount : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hcast : (θ.cutCount : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (by simpa using θ.cutCount_le_card_mul_pred)
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - (1 : ℕ) :=
      Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hS)
    simpa [Nat.cast_mul, hsub] using hcast
  exact le_trans hpart_le (mul_le_mul_of_nonneg_right hcut_real
    (div_nonneg (sysPhiPart_nonneg _ θw _) (Nat.cast_nonneg _)))

omit [Fintype V] in
/-- Discrete MIP-floor certificate for `4 ≤ sysPhi sub u S s`: if every positive-cut partition
has integer-valued `sysPhiPart` given by `dmg θ : ℕ`, and some witness `θw` strictly beats the
normalized ratio of every partition with `dmg θ ≤ 3`, then `4 ≤ sysPhi sub u S s`. -/
theorem four_le_sysPhi_of_floors (sub : BinarySubstrate V) (u : V → Bool)
    {S : Finset V} (hS : 2 ≤ S.card) (s : V → Bool)
    (dmg : SystemPartition (Finset.univ : Finset S) → ℕ)
    (hdmg : ∀ θ, 0 < θ.cutCount →
      sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val) = (dmg θ : ℝ))
    (hw : ∃ θw, 0 < θw.cutCount ∧ ∀ θ, 0 < θ.cutCount → dmg θ ≤ 3 →
      (dmg θw : ℝ) / (θw.cutCount : ℝ) < (dmg θ : ℝ) / (θ.cutCount : ℝ)) :
    4 ≤ sysPhi sub u S s := by
  obtain ⟨θw, hθw_pos, hθw_strict⟩ := hw
  rw [sysPhi_def, dite_eq_left hS]; dsimp only
  let valid := Finset.univ.filter
    (fun θ : SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
  have hvalid : valid.Nonempty := ⟨θw, Finset.mem_filter.2 ⟨Finset.mem_univ θw, hθw_pos⟩⟩
  obtain ⟨θs, hθs_valid, hθs_eq⟩ := Finset.exists_mem_eq_inf' hvalid fun θ ↦
    sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val) / (θ.cutCount : ℝ)
  have hθs_pos : 0 < θs.cutCount := (Finset.mem_filter.1 hθs_valid).2
  have hratio_le : sysPhiPart (sub.condSubstrate S u) θs (fun j ↦ s j.val) / (θs.cutCount : ℝ) ≤
      sysPhiPart (sub.condSubstrate S u) θw (fun j ↦ s j.val) / (θw.cutCount : ℝ) := by
    rw [← hθs_eq]; exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ θw, hθw_pos⟩)
  rw [hdmg θs hθs_pos, hdmg θw hθw_pos] at hratio_le
  have hfour : 4 ≤ dmg θs := by
    by_contra hlt4; exact not_lt_of_ge hratio_le (hθw_strict θs hθs_pos (by omega))
  have hfour_real : (4 : ℝ) ≤ sysPhiPart (sub.condSubstrate S u) θs (fun j ↦ s j.val) := by
    rw [hdmg θs hθs_pos]; exact_mod_cast hfour
  exact le_trans hfour_real (Finset.le_sup'
    (f := fun θ ↦ sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.val))
    (Finset.mem_filter.2 ⟨hθs_valid, hθs_eq.symm⟩))

/-- A nonempty subsystem `S ⊆ U` in state `s` (with external state `u`) is a *complex* if
`sysPhi sub u S' s < sysPhi sub u S s` for every distinct overlapping nonempty subsystem
`S' ⊆ U`. -/
def IsComplex (sub : BinarySubstrate V) (u : V → Bool) (U S : Finset V) (s : V → Bool) : Prop :=
  S ⊆ U ∧ S.Nonempty ∧ ∀ S' ⊆ U, S'.Nonempty → S' ≠ S → (S ∩ S').Nonempty →
    sysPhi sub u S' s < sysPhi sub u S s
omit [Fintype V] in
/-- Definitional unfolding of `InformationTheory.IsComplex`. -/
lemma IsComplex_def (sub : BinarySubstrate V) (u : V → Bool) (U S : Finset V) (s : V → Bool) :
    IsComplex sub u U S s = (S ⊆ U ∧ S.Nonempty ∧ ∀ S' ⊆ U, S'.Nonempty → S' ≠ S →
      (S ∩ S').Nonempty → sysPhi sub u S' s < sysPhi sub u S s) := by rfl
omit [Fintype V] in
/-- Characterization of `InformationTheory.IsComplex`. -/
@[simp, grind =]
lemma IsComplex_iff (sub : BinarySubstrate V) (u : V → Bool) (U S : Finset V) (s : V → Bool) :
    IsComplex sub u U S s ↔ S ⊆ U ∧ S.Nonempty ∧ ∀ S' ⊆ U, S'.Nonempty → S' ≠ S →
      (S ∩ S').Nonempty → sysPhi sub u S' s < sysPhi sub u S s := by rfl

end SysPhiAndComplex

/-! ### 4. Deterministic $\mathbb{F}_2$-Affine Closed Forms -/

section DeterministicAffine

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Restriction of an $\mathbb{F}_2$-linear transition map `T : (S → ZMod 2) →ₗ[ZMod 2]
(S → ZMod 2)` to the cut coordinates `unitCutSet θ j` and output coordinate `j : S`. -/
def cutLinearMap (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) :
    (unitCutSet θ j → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun w := T (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else 0) j
  map_add' w₁ w₂ := by
    have h : (fun i ↦ if h : i ∈ unitCutSet θ j then (w₁ + w₂) ⟨i, h⟩ else 0) =
        (fun i ↦ if h : i ∈ unitCutSet θ j then w₁ ⟨i, h⟩ else 0) +
        (fun i ↦ if h : i ∈ unitCutSet θ j then w₂ ⟨i, h⟩ else 0) := by
      ext i; by_cases hi : i ∈ unitCutSet θ j <;> simp [hi]
    rw [h, map_add, Pi.add_apply]
  map_smul' c w := by
    have h : (fun i ↦ if h : i ∈ unitCutSet θ j then (c • w) ⟨i, h⟩ else 0) =
        c • (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else 0) := by
      ext i; by_cases hi : i ∈ unitCutSet θ j <;> simp [hi]
    rw [h, map_smul, Pi.smul_apply, RingHom.id_apply]
/-- Definitional unfolding of `InformationTheory.cutLinearMap`. -/
lemma cutLinearMap_def (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (w : unitCutSet θ j → ZMod 2) :
    cutLinearMap T θ j w = T (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else 0) j := by rfl
/-- Evaluation of `InformationTheory.cutLinearMap`. -/
@[simp, grind =]
lemma cutLinearMap_apply (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (w : unitCutSet θ j → ZMod 2) :
    cutLinearMap T θ j w = T (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else 0) j := by rfl

/-- When `cutLinearMap T θ j = 0`, its kernel has $\mathbb{F}_2$-dimension
`(unitCutSet θ j).card`. -/
lemma finrank_ker_cutLinearMap_eq_card_of_eq_zero (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (h0 : cutLinearMap T θ j = 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (cutLinearMap T θ j)) = (unitCutSet θ j).card := by
  have hker : LinearMap.ker (cutLinearMap T θ j) = ⊤ := by rw [h0, LinearMap.ker_zero]
  rw [hker, finrank_top, Module.finrank_pi, Fintype.card_coe]

/-- When `cutLinearMap T θ j ≠ 0`, its kernel is a hyperplane of $\mathbb{F}_2$-dimension
`(unitCutSet θ j).card - 1`. -/
lemma finrank_ker_cutLinearMap_eq_sub_one_of_ne_zero (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (hne : cutLinearMap T θ j ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (cutLinearMap T θ j)) =
      (unitCutSet θ j).card - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w, hw⟩ : ∃ w, cutLinearMap T θ j w ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  have hw1 : cutLinearMap T θ j w = 1 := by
    generalize hz : cutLinearMap T θ j w = z at hw ⊢
    fin_cases z
    · exact absurd rfl hw
    · rfl
  let e : (ZMod 2 × LinearMap.ker (cutLinearMap T θ j)) ≃ₗ[ZMod 2]
      (unitCutSet θ j → ZMod 2) :=
    { toFun := fun p ↦ p.1 • w + p.2.val
      invFun := fun u ↦ (cutLinearMap T θ j u,
        ⟨u - cutLinearMap T θ j u • w, by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hw1, mul_one, sub_self]⟩)
      left_inv := fun ⟨c, v⟩ ↦ by
        ext <;> simp [map_add, map_smul, hw1, LinearMap.mem_ker.1 v.property]
      right_inv := fun u ↦ by simp
      map_add' := fun p₁ p₂ ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [mul_smul, smul_add] }
  have hfr := LinearEquiv.finrank_eq e
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_coe] at hfr
  omega

/-- Units `j : S` whose update map does not depend on any severed input in `unitCutSet θ j`. -/
def uncutUnits (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) : Finset S := by
  classical exact Finset.univ.filter fun j : S ↦ cutLinearMap T θ j = 0
/-- Definitional unfolding of `InformationTheory.uncutUnits`. -/
lemma uncutUnits_def (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) :
    uncutUnits T θ =
      by classical exact Finset.univ.filter fun j : S ↦ cutLinearMap T θ j = 0 := by rfl
/-- Membership characterization for `InformationTheory.uncutUnits`. -/
@[simp, grind =]
lemma mem_uncutUnits_iff (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) :
    j ∈ uncutUnits T θ ↔ cutLinearMap T θ j = 0 := by classical simp [uncutUnits_def]

/-- Restriction of `T` to the uncut output coordinates `uncutUnits T θ`. -/
def uncutLinearMap (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) :
    (S → ZMod 2) →ₗ[ZMod 2] (uncutUnits T θ → ZMod 2) where
  toFun v j := T v j.val
  map_add' v₁ v₂ := by ext j; simp
  map_smul' c v := by ext j; simp
/-- Definitional unfolding of `InformationTheory.uncutLinearMap`. -/
lemma uncutLinearMap_def (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (v : S → ZMod 2) :
    uncutLinearMap T θ v = fun j : uncutUnits T θ ↦ T v j.val := by rfl
/-- Coordinatewise evaluation of `InformationTheory.uncutLinearMap`. -/
@[simp, grind =]
lemma uncutLinearMap_apply (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (v : S → ZMod 2) (j : uncutUnits T θ) :
    uncutLinearMap T θ v j = T v j.val := by rfl

private lemma det_extend_affine (F : (S → Bool) → (S → Bool))
    (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2)) (b : S → ZMod 2)
    (hF : ∀ x, piBoolZModEquiv S (F x) = T (piBoolZModEquiv S x) + b)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S)
    (z : unitCutSet θ j → Bool) (xS : S → Bool) :
    boolZModEquiv (F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j) =
      cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) +
        (T (fun i ↦ if i ∈ unitCutSet θ j then 0 else piBoolZModEquiv S xS i) j + b j) := by
  have hvec : piBoolZModEquiv S (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) =
      (fun i ↦ if h : i ∈ unitCutSet θ j then piBoolZModEquiv (unitCutSet θ j) z ⟨i, h⟩ else 0) +
      (fun i ↦ if i ∈ unitCutSet θ j then 0 else piBoolZModEquiv S xS i) := by
    ext i; by_cases hi : i ∈ unitCutSet θ j <;> simp [hi]
  have hcoord := congrFun (hF (BinarySubstrate.extendSubState (unitCutSet θ j) z xS)) j
  simp only [piBoolZModEquiv_apply, Pi.add_apply] at hcoord
  have hbool : (if F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j then (1 : ZMod 2)
      else 0) = boolZModEquiv (F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j) := rfl
  rw [hbool] at hcoord
  rw [hcoord, hvec, map_add, Pi.add_apply, cutLinearMap_apply, add_assoc]

private lemma cutLinearMap_ne_zero_card_pos (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2))
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S)
    (hcut : cutLinearMap T θ j ≠ 0) : 1 ≤ (unitCutSet θ j).card := by
  by_contra h0
  have hemp : unitCutSet θ j = ∅ := Finset.card_eq_zero.1 (by omega)
  refine absurd (LinearMap.ext fun w ↦ ?_) hcut
  have hw0 : (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else (0 : ZMod 2)) = 0 := by
    ext i; simp [hemp]
  simp [cutLinearMap_apply, hw0]

private lemma det_part_unit_prob (F : (S → Bool) → (S → Bool))
    (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2)) (b : S → ZMod 2)
    (hF : ∀ x, piBoolZModEquiv S (F x) = T (piBoolZModEquiv S x) + b)
    (θ : SystemPartition (Finset.univ : Finset S)) (j : S) (xS : S → Bool) (y : Bool) :
    BinarySubstrate.probBit (sysPartUnitTpm (BinarySubstrate.ofDeterministic F) θ j xS) y =
      by classical exact if cutLinearMap T θ j = 0 then if F xS j = y then 1 else 0 else 1 / 2 := by
  classical
  rw [probBit_sysPartUnitTpm_eq]; simp only [BinarySubstrate.unitProb_ofDeterministic]
  let c₀ : ZMod 2 :=
    T (fun i ↦ if i ∈ unitCutSet θ j then 0 else piBoolZModEquiv S xS i) j + b j
  have hpred : ∀ z : unitCutSet θ j → Bool,
      (F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j = y) ↔
      (cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ = boolZModEquiv y) :=
    fun z ↦ by rw [← boolZModEquiv.injective.eq_iff, det_extend_affine F T b hF θ j z xS]
  have hsum : (∑ z : unitCutSet θ j → Bool,
      if F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j = y then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun z : unitCutSet θ j → Bool ↦
        cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ = boolZModEquiv y).card :
        ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : F (BinarySubstrate.extendSubState (unitCutSet θ j) z xS) j = y
    · rw [ite_eq_left hz, ite_eq_left ((hpred z).1 hz), Nat.cast_one]
    · have hz' : ¬ cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ =
          boolZModEquiv y := fun h ↦ hz ((hpred z).2 h)
      rw [ite_eq_right hz, ite_eq_right hz', Nat.cast_zero]
  rw [hsum]
  by_cases hcut : cutLinearMap T θ j = 0
  · rw [ite_eq_left hcut]
    have hc₀ : c₀ = boolZModEquiv (F xS j) := by
      let z₀ : unitCutSet θ j → Bool := fun k ↦ xS k.val
      have hz₀ : BinarySubstrate.extendSubState (unitCutSet θ j) z₀ xS = xS := by
        rw [BinarySubstrate.extendSubState_restrict, BinarySubstrate.patchState_self]
      have h0 := det_extend_affine F T b hF θ j z₀ xS
      rw [hz₀, hcut, LinearMap.zero_apply, zero_add] at h0; exact h0.symm
    by_cases hFy : F xS j = y
    · have hfilt : (Finset.univ.filter fun z : unitCutSet θ j → Bool ↦
          cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ = boolZModEquiv y) =
          Finset.univ := by ext z; simp [hcut, hc₀, hFy]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), ite_eq_left hFy]
    · have hfilt : (Finset.univ.filter fun z : unitCutSet θ j → Bool ↦
          cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ = boolZModEquiv y) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, hcut, LinearMap.zero_apply, zero_add, hc₀, boolZModEquiv.injective.eq_iff]
        exact hFy
      rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero, ite_eq_right hFy]
  · rw [ite_eq_right hcut]
    let L : (unitCutSet θ j → ZMod 2) →ₗ[ZMod 2] (Unit → ZMod 2) :=
      LinearMap.pi fun _ : Unit ↦ cutLinearMap T θ j
    let b' : Unit → ZMod 2 := fun _ ↦ c₀; let y' : Unit → ZMod 2 := fun _ ↦ boolZModEquiv y
    have hex_w : ∃ w : unitCutSet θ j → ZMod 2, L w + b' = y' := by
      obtain ⟨w₀, hw₀⟩ : ∃ w₀, cutLinearMap T θ j w₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hcut (LinearMap.ext hall)
      refine ⟨((boolZModEquiv y - c₀) * (cutLinearMap T θ j w₀)⁻¹) • w₀, ?_⟩
      ext u
      simp only [L, b', y', map_smul, LinearMap.pi_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hinv : (cutLinearMap T θ j w₀)⁻¹ * cutLinearMap T θ j w₀ = 1 := by
        generalize hz : cutLinearMap T θ j w₀ = z at hw₀ ⊢
        fin_cases z
        · exact absurd rfl hw₀
        · exact inv_mul_cancel₀ one_ne_zero
      rw [mul_assoc, hinv, mul_one, sub_add_cancel]
    have hker_eq : LinearMap.ker L = LinearMap.ker (cutLinearMap T θ j) := by
      ext w; simp [L, LinearMap.mem_ker, funext_iff]
    have hbij_card : (Finset.univ.filter fun z : unitCutSet θ j → Bool ↦
          cutLinearMap T θ j (piBoolZModEquiv (unitCutSet θ j) z) + c₀ = boolZModEquiv y).card =
        (Finset.univ.filter fun w : unitCutSet θ j → ZMod 2 ↦ L w + b' = y').card := by
      refine Finset.card_bij (fun z _ ↦ piBoolZModEquiv (unitCutSet θ j) z)
        (fun z hz ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          funext fun _ ↦ (Finset.mem_filter.1 hz).2⟩)
        (fun _ _ _ _ h ↦ (piBoolZModEquiv (unitCutSet θ j)).injective h)
        (fun w hw ↦ ⟨(piBoolZModEquiv (unitCutSet θ j)).symm w,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [(piBoolZModEquiv (unitCutSet θ j)).apply_symm_apply]
            exact congrFun (Finset.mem_filter.1 hw).2 ()⟩,
          (piBoolZModEquiv (unitCutSet θ j)).apply_symm_apply w⟩)
    have hpos_cut := cutLinearMap_ne_zero_card_pos T θ j hcut
    rw [hbij_card, card_affine_fiber_zmod_two L b' y' hex_w, hker_eq,
      finrank_ker_cutLinearMap_eq_sub_one_of_ne_zero T θ j hcut, Nat.cast_pow, Nat.cast_ofNat]
    have hpow_split : (2 : ℝ) ^ (unitCutSet θ j).card =
        2 * (2 : ℝ) ^ ((unitCutSet θ j).card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos_cut, pow_succ']
    rw [one_div, inv_pow, hpow_split, mul_inv, mul_comm (2⁻¹ : ℝ), mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- Exact closed form of effect integrated information `sysPhiEffect` on a deterministic
boolean network induced by an $\mathbb{F}_2$-affine map `x ↦ T x + b`. -/
theorem sysPhiEffect_ofDeterministic (F : (S → Bool) → (S → Bool))
    (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2)) (b : S → ZMod 2)
    (hF : ∀ x, piBoolZModEquiv S (F x) = T (piBoolZModEquiv S x) + b)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) :
    sysPhiEffect (BinarySubstrate.ofDeterministic F) θ sS =
      ∑ j : S, (((unitCutSet θ j).card -
        Module.finrank (ZMod 2) (LinearMap.ker (cutLinearMap T θ j)) : ℕ) : ℝ) := by
  let subS := BinarySubstrate.ofDeterministic F
  have hp0 : sysEffectRep subS sS (F sS) = 1 := by
    rw [sysEffectRep_def, BinarySubstrate.jointProb_ofDeterministic]; simp
  have hp_ne : ∀ yS ≠ F sS, sysEffectRep subS sS yS = 0 := fun yS hyS ↦ by
    rw [sysEffectRep_def, BinarySubstrate.jointProb_ofDeterministic]
    exact ite_eq_right fun hall ↦ hyS (funext fun j ↦ (hall j (Finset.mem_univ j)).symm)
  let d : S → ℕ := fun j ↦
    (unitCutSet θ j).card - Module.finrank (ZMod 2) (LinearMap.ker (cutLinearMap T θ j))
  have hq0 : sysPartEffectRep subS θ sS (F sS) = (1 / 2 : ℝ) ^ (∑ j : S, d j) := by
    rw [sysPartEffectRep_def, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [det_part_unit_prob F T b hF θ j sS (F sS j)]
    by_cases hcut : cutLinearMap T θ j = 0
    · have hd0 : d j = 0 := by
        dsimp [d]; rw [finrank_ker_cutLinearMap_eq_card_of_eq_zero T θ j hcut, Nat.sub_self]
      rw [ite_eq_left hcut, ite_eq_left rfl, hd0, pow_zero]
    · have hd1 : d j = 1 := by
        dsimp [d]; rw [finrank_ker_cutLinearMap_eq_sub_one_of_ne_zero T θ j hcut]
        have := cutLinearMap_ne_zero_card_pos T θ j hcut; omega
      rw [ite_eq_right hcut, hd1, pow_one]
  rw [sysPhiEffect_def,
    intrinsicDiff_dirac_two_pow _ _ (F sS) (∑ j : S, d j) hp0 hp_ne hq0, Nat.cast_sum]

/-- Exact closed form of cause integrated information `sysPhiCause` on a deterministic boolean
network induced by an $\mathbb{F}_2$-affine map `x ↦ T x + b` when `sS` has a preimage. -/
theorem sysPhiCause_ofDeterministic (F : (S → Bool) → (S → Bool))
    (T : (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2)) (b : S → ZMod 2)
    (hF : ∀ x, piBoolZModEquiv S (F x) = T (piBoolZModEquiv S x) + b)
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) (hsS : ∃ x, F x = sS) :
    sysPhiCause (BinarySubstrate.ofDeterministic F) θ sS =
      (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) *
        ((Module.finrank (ZMod 2) (LinearMap.ker (uncutLinearMap T θ)) : ℝ) -
          (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ)) := by
  classical
  let subS := BinarySubstrate.ofDeterministic F
  let A : Finset (S → Bool) := Finset.univ.filter fun xS : S → Bool ↦ F xS = sS
  let B : Finset (S → Bool) :=
    Finset.univ.filter fun xS : S → Bool ↦ ∀ j ∈ uncutUnits T θ, F xS j = sS j
  obtain ⟨x₀, hx₀⟩ := hsS
  have hA_ne : A.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ x₀, hx₀⟩⟩
  have hAB : A ⊆ B := fun xS hxS ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun j _ ↦ congrFun (Finset.mem_filter.1 hxS).2 j⟩
  have hA_card : A.card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) :=
    card_bool_affine_fiber F T b hF sS ⟨x₀, hx₀⟩
  let F_uncut : (S → Bool) → (uncutUnits T θ → Bool) := fun xS j ↦ F xS j.val
  let b_uncut : uncutUnits T θ → ZMod 2 := fun j ↦ b j.val
  have hF_uncut : ∀ x, piBoolZModEquiv (uncutUnits T θ) (F_uncut x) =
      uncutLinearMap T θ (piBoolZModEquiv S x) + b_uncut := fun x ↦
    funext fun j ↦ congrFun (hF x) j.val
  let s_uncut : uncutUnits T θ → Bool := fun j ↦ sS j.val
  have hB_eq : B = Finset.univ.filter fun xS : S → Bool ↦ F_uncut xS = s_uncut := by
    ext xS; simp [B, F_uncut, s_uncut, funext_iff]
  have hB_card : B.card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (uncutLinearMap T θ)) := by
    rw [hB_eq]; exact card_bool_affine_fiber F_uncut (uncutLinearMap T θ) b_uncut hF_uncut s_uncut
      ⟨x₀, funext fun j ↦ congrFun hx₀ j.val⟩
  have hA_pos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA_ne).ne'
  have hB_pos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 (hA_ne.mono hAB)).ne'
  have hlik_cause : ∀ xS : S → Bool,
      sysCauseLikelihood subS sS xS = if xS ∈ A then 1 else 0 := fun xS ↦ by
    rw [sysCauseLikelihood_def, BinarySubstrate.jointProb_ofDeterministic]
    by_cases hxA : xS ∈ A
    · simp [hxA, (Finset.mem_filter.1 hxA).2]
    · have hnot : ¬ ∀ j ∈ (Finset.univ : Finset S), F xS j = sS j := fun hall ↦
        hxA (Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun j ↦ hall j (Finset.mem_univ j)⟩)
      rw [ite_eq_right hnot, ite_eq_right hxA]
  have hsum_cause : ∑ x' : S → Bool, sysCauseLikelihood subS sS x' = (A.card : ℝ) := by
    simp_rw [hlik_cause]; rw [← Finset.sum_filter, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]
  have hp_eq : sysCauseRep subS sS = fun xS ↦
      if xS ∈ A then (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) else 0 := by
    ext xS; rw [sysCauseRep_def]; dsimp only
    rw [hsum_cause, ite_eq_right hA_pos, hlik_cause, hA_card]; split_ifs with hxA <;> simp [one_div]
  let J_cut : Finset S := Finset.univ.filter fun j : S ↦ cutLinearMap T θ j ≠ 0
  have hlik_part : ∀ xS : S → Bool, sysPartCauseLikelihood subS θ sS xS =
      if xS ∈ B then (1 / 2 : ℝ) ^ J_cut.card else 0 := fun xS ↦ by
    rw [sysPartCauseLikelihood_def]; simp_rw [subS, det_part_unit_prob F T b hF θ _ xS]
    by_cases hxB : xS ∈ B
    · rw [ite_eq_left hxB]
      have hB_all := (Finset.mem_filter.1 hxB).2
      have hprod_rhs : (∏ j ∈ J_cut, (1 / 2 : ℝ)) = ∏ j ∈ J_cut,
          if cutLinearMap T θ j = 0 then (if F xS j = sS j then (1 : ℝ) else 0) else 1 / 2 :=
        Finset.prod_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_filter.1 hj).2).symm
      have hprod : (∏ j : S, if cutLinearMap T θ j = 0 then (if F xS j = sS j then (1 : ℝ) else 0)
          else 1 / 2) = ∏ j ∈ J_cut, (1 / 2 : ℝ) := by
        rw [hprod_rhs]
        refine (Finset.prod_subset (Finset.subset_univ J_cut) fun j _ hj_not ↦ ?_).symm
        have hcut0 : cutLinearMap T θ j = 0 := by simpa [J_cut] using hj_not
        simp [hcut0, hB_all j ((mem_uncutUnits_iff T θ j).2 hcut0)]
      rw [hprod, Finset.prod_const]
    · rw [ite_eq_right hxB]
      obtain ⟨j₀, hj₀_uncut, hj₀_ne⟩ : ∃ j ∈ uncutUnits T θ, F xS j ≠ sS j := by
        by_contra hall; push Not at hall
        exact hxB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp [(mem_uncutUnits_iff T θ j₀).1 hj₀_uncut, hj₀_ne])
  have hsum_part : ∑ x' : S → Bool, sysPartCauseLikelihood subS θ sS x' =
      (B.card : ℝ) * (1 / 2 : ℝ) ^ J_cut.card := by
    simp_rw [hlik_part]; rw [← Finset.sum_filter, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
  have hZp_ne : ∑ x' : S → Bool, sysPartCauseLikelihood subS θ sS x' ≠ 0 := by
    rw [hsum_part]; exact mul_ne_zero hB_pos (pow_ne_zero _ (by norm_num))
  have hq_eq : sysPartCauseRep subS θ sS = fun xS ↦ if xS ∈ B then
      (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker (uncutLinearMap T θ)) else 0 := by
    ext xS; rw [sysPartCauseRep_def]; dsimp only
    rw [ite_eq_right hZp_ne, hsum_part, hlik_part, hB_card]
    split_ifs with hxB
    · have hpow_ne : ((1 / 2 : ℝ) ^ J_cut.card) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_mul_inv, mul_inv, mul_left_comm, mul_inv_cancel₀ hpow_ne, mul_one,
        Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ← one_div]
    · simp
  rw [sysPhiCause_def]
  exact intrinsicDiff_uniform_two_pow hAB hA_ne hA_card hB_card hp_eq hq_eq

/-- When `sS` has no preimage under `F`, `sysPhiCause (BinarySubstrate.ofDeterministic F) θ sS`
vanishes. -/
theorem sysPhiCause_ofDeterministic_of_not_exists (F : (S → Bool) → (S → Bool))
    (θ : SystemPartition (Finset.univ : Finset S)) (sS : S → Bool) (hsS : ¬ ∃ x, F x = sS) :
    sysPhiCause (BinarySubstrate.ofDeterministic F) θ sS = 0 := by
  have hzero : sysCauseRep (BinarySubstrate.ofDeterministic F) sS = fun _ ↦ 0 := by
    ext xS; have hlik : sysCauseLikelihood (BinarySubstrate.ofDeterministic F) sS xS = 0 := by
      rw [sysCauseLikelihood_def, BinarySubstrate.jointProb_ofDeterministic]
      exact ite_eq_right fun hall ↦ hsS ⟨xS, funext fun j ↦ hall j (Finset.mem_univ j)⟩
    simp [sysCauseRep_def, hlik]
  rw [sysPhiCause_def, hzero]
  by_cases hne : Nonempty (S → Bool)
  · rw [intrinsicDiff_eq_sup']; refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by simp) ?_
    refine le_trans (by simp) (Finset.le_sup' (f := fun y ↦ if (0 : ℝ) = 0 then 0 else
      (0 : ℝ) * Real.logb 2 (0 / sysPartCauseRep (BinarySubstrate.ofDeterministic F) θ sS y))
      (Finset.mem_univ (fun _ ↦ false)))
  · rw [intrinsicDiff_of_not_nonempty hne]

end DeterministicAffine

/-! ### 5. Benchmark Witnesses -/

section Witnesses

/-- Three-unit partition benchmark on `Fin 3`: comparing the cut edge count of a two-block
`(.inputs, .outputs)` partition against a three-block `(.both, .outputs, .inputs)` partition. -/
theorem threeUnit_twoBlock_vs_threeBlock_cutCount_witness :
    (SystemPartition.ofTwoBlocks (S := (Finset.univ : Finset (Fin 3)))
      (P := ({0} : Finset (Fin 3))) (Finset.subset_univ _) ⟨0, Finset.mem_singleton_self 0⟩
      ⟨1, by decide⟩ .inputs .outputs).cutCount = 2 ∧
    (SystemPartition.ofThreeBlocks (S := (Finset.univ : Finset (Fin 3)))
      (B₁ := ({0} : Finset (Fin 3))) (B₂ := ({1} : Finset (Fin 3)))
      (B₃ := ({2} : Finset (Fin 3))) ⟨0, Finset.mem_singleton_self 0⟩
      ⟨1, Finset.mem_singleton_self 1⟩ ⟨2, Finset.mem_singleton_self 2⟩
      (by decide) (by decide) (by decide) (by decide) .both .outputs .inputs).cutCount = 5 :=
  ⟨(SystemPartition.cutCount_ofTwoBlocks_inputs_outputs (S := (Finset.univ : Finset (Fin 3)))
      (P := ({0} : Finset (Fin 3))) (Finset.subset_univ _) ⟨0, Finset.mem_singleton_self 0⟩
      ⟨1, by decide⟩).trans (by decide),
   (SystemPartition.cutCount_ofThreeBlocks_both_outputs_inputs
      (S := (Finset.univ : Finset (Fin 3))) (B₁ := ({0} : Finset (Fin 3)))
      (B₂ := ({1} : Finset (Fin 3))) (B₃ := ({2} : Finset (Fin 3)))
      ⟨0, Finset.mem_singleton_self 0⟩ ⟨1, Finset.mem_singleton_self 1⟩
      ⟨2, Finset.mem_singleton_self 2⟩ (by decide) (by decide) (by decide)
      (by decide)).trans (by decide)⟩

/-- Two-unit deterministic copy-loop benchmark on `Fin 2`: for the bidirectional copy map
`F s i = s (i + 1)`, the full system `S = Finset.univ` achieves `sysPhi = 2` bits and forms a
complex (`IsComplex`). -/
theorem twoUnit_copy_sysPhi_witness :
    let F : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i ↦ s (i + 1)
    let sub := BinarySubstrate.ofDeterministic F
    let u : Fin 2 → Bool := fun _ ↦ false
    let s : Fin 2 → Bool := fun _ ↦ true
    sysPhi sub u Finset.univ s = 2 ∧ IsComplex sub u Finset.univ Finset.univ s := by
  intro F sub u s
  let U₂ := ↥(Finset.univ : Finset (Fin 2))
  let subS := sub.condSubstrate (Finset.univ : Finset (Fin 2)) u
  let sS : U₂ → Bool := fun j ↦ s j.val
  let F_S : (U₂ → Bool) → (U₂ → Bool) :=
    BinarySubstrate.restrictDet F (Finset.univ : Finset (Fin 2)) u
  have hsubS : subS = BinarySubstrate.ofDeterministic F_S :=
    BinarySubstrate.condSubstrate_ofDeterministic F _ u
  let j₀ : U₂ := ⟨0, Finset.mem_univ 0⟩; let j₁ : U₂ := ⟨1, Finset.mem_univ 1⟩
  have hj_cases : ∀ j : U₂, j = j₀ ∨ j = j₁ := fun j ↦ by fin_cases j <;> simp [j₀, j₁]
  have hj_ne : j₀ ≠ j₁ := by decide
  let other : U₂ → U₂ := fun j ↦ ⟨j.val + 1, Finset.mem_univ _⟩
  have hother0 : other j₀ = j₁ := by decide
  have hother1 : other j₁ = j₀ := by decide
  let T : (U₂ → ZMod 2) →ₗ[ZMod 2] (U₂ → ZMod 2) :=
    { toFun := fun v j ↦ v (other j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hF_S : ∀ x, piBoolZModEquiv U₂ (F_S x) = T (piBoolZModEquiv U₂ x) + 0 := fun x ↦ by
    ext j; simp [F_S, F, BinarySubstrate.restrictDet_apply, T, other]
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [eq_bot_iff]; intro v hv; ext j; rcases hj_cases j with rfl | rfl
    · simpa [T, hother1] using congrFun (LinearMap.mem_ker.1 hv) j₁
    · simpa [T, hother0] using congrFun (LinearMap.mem_ker.1 hv) j₀
  have hfinrankT : Module.finrank (ZMod 2) (LinearMap.ker T) = 0 := by rw [hkerT, finrank_bot]
  have hex_pre : ∃ x : U₂ → Bool, F_S x = sS := ⟨fun _ ↦ true, by
    ext j; simp [F_S, F, sS, s, BinarySubstrate.restrictDet_apply]⟩
  have hpart_eval : ∀ θ : SystemPartition (Finset.univ : Finset U₂),
      sysPhiPart subS θ sS = (θ.cutCount : ℝ) := by
    intro θ
    have hparts_card : θ.part.parts.card = 2 := by
      have hle := θ.part.card_parts_le_card; have hge := θ.two_le_parts
      have hc : (Finset.univ : Finset U₂).card = 2 := by decide
      omega
    have hparts_eq : θ.part.parts = {{j₀}, {j₁}} := by
      have hsub : θ.part.parts ⊆ ({{j₀}, {j₁}} : Finset (Finset U₂)) := by
        intro p hp
        have hp_lt2 : p.card < 2 := by
          by_contra hge2
          have hcardU₂ : Fintype.card U₂ = 2 := by decide
          have hp_leU₂ : p.card ≤ Fintype.card U₂ := Finset.card_le_univ p
          have hp_univ : p = Finset.univ := Finset.eq_univ_of_card p (by omega)
          have hcard_le : θ.part.parts.card ≤ 1 := by
            rw [Finset.card_le_one]; intro a ha b hb
            have hall_u : ∀ c ∈ θ.part.parts, c = Finset.univ := fun c hc ↦ by
              by_contra hne_c
              have hd := θ.part.disjoint hc hp (fun h ↦ hne_c (h.trans hp_univ))
              rw [hp_univ] at hd; obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hc
              exact Finset.disjoint_left.1 hd hx (Finset.mem_univ x)
            exact (hall_u a ha).trans (hall_u b hb).symm
          omega
        have hp_pos : 0 < p.card := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hp)
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 (by omega : p.card = 1)
        rcases hj_cases y with rfl | rfl <;> simp
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [hparts_card, Finset.card_pair (by decide : ({j₀} : Finset U₂) ≠ {j₁})]
    have hb_eq : ∀ j : U₂, θ.blockOf ⟨j, Finset.mem_univ j⟩ = {j} := fun j ↦
      θ.blockOf_eq_of_mem (by rcases hj_cases j with rfl | rfl <;> simp [hparts_eq])
        (Finset.mem_singleton_self j)
    have hcut_count : θ.cutCount = (unitCutSet θ j₀).card + (unitCutSet θ j₁).card := by
      rw [SystemPartition.cutCount_def, hparts_eq,
        Finset.sum_pair (by decide : ({j₀} : Finset U₂) ≠ {j₁})]
      simp [unitCutSet_def, hb_eq j₀, hb_eq j₁]
    have hcut_cases : ∀ j : U₂, unitCutSet θ j = ∅ ∨ unitCutSet θ j = {other j} := fun j ↦ by
      refine Finset.subset_singleton_iff.1 fun x hx ↦ ?_
      rw [unitCutSet_def, hb_eq] at hx
      have hne_xj : x ≠ j := fun h ↦ by
        subst h
        exact (Finset.mem_sdiff.1 (θ.cutSet_subset_sdiff {x} hx)).2 (Finset.mem_singleton_self x)
      rcases hj_cases j with rfl | rfl <;> rcases hj_cases x with rfl | rfl <;> simp_all
    have hcut_iff : ∀ j : U₂, cutLinearMap T θ j = 0 ↔ unitCutSet θ j = ∅ := fun j ↦ by
      rcases hcut_cases j with hc | hc
      · refine ⟨fun _ ↦ hc, fun _ ↦ LinearMap.ext fun w ↦ ?_⟩
        have hw : (fun i ↦ if h : i ∈ unitCutSet θ j then w ⟨i, h⟩ else (0 : ZMod 2)) = 0 := by
          ext i; simp [hc]
        simp [cutLinearMap_apply, hw]
      · refine ⟨fun h0 ↦ ?_, fun hemp ↦ by rw [hc] at hemp; simp at hemp⟩
        have h1 := DFunLike.congr_fun h0 (fun _ ↦ 1); simp [cutLinearMap_apply, T, hc] at h1
    have hcut_ker : ∀ j : U₂,
        Module.finrank (ZMod 2) (LinearMap.ker (cutLinearMap T θ j)) = 0 := fun j ↦ by
      rcases hcut_cases j with hc | hc
      · rw [finrank_ker_cutLinearMap_eq_card_of_eq_zero T θ j ((hcut_iff j).2 hc), hc,
          Finset.card_empty]
      · rw [finrank_ker_cutLinearMap_eq_sub_one_of_ne_zero T θ j (mt (hcut_iff j).1
          (by rw [hc]; simp)), hc, Finset.card_singleton]
    have heff : sysPhiEffect subS θ sS = (θ.cutCount : ℝ) := by
      rw [hsubS, sysPhiEffect_ofDeterministic F_S T 0 hF_S θ sS, hcut_count, Nat.cast_add]
      have huniv : (Finset.univ : Finset U₂) = {j₀, j₁} := by decide
      rw [huniv, Finset.sum_pair hj_ne, hcut_ker j₀, hcut_ker j₁, Nat.sub_zero, Nat.sub_zero]
    have hsingle : ∀ a b : U₂, a ≠ b → other a = b → a ∈ uncutUnits T θ → b ∉ uncutUnits T θ →
        Module.finrank (ZMod 2) (LinearMap.ker (uncutLinearMap T θ)) = θ.cutCount := by
      intro a b hab hoth ha hb
      have hca := (hcut_iff a).1 ((mem_uncutUnits_iff T θ a).1 ha)
      have hcb : unitCutSet θ b = {other b} := (hcut_cases b).resolve_left
        (mt (hcut_iff b).2 (mt (mem_uncutUnits_iff T θ b).2 hb))
      have hba : ∀ j : U₂, j ≠ a → j = b := fun j hja ↦ by
        rcases hj_cases a with rfl | rfl <;> rcases hj_cases b with rfl | rfl <;>
          rcases hj_cases j with rfl | rfl <;> simp_all
      let e : ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker (uncutLinearMap T θ) :=
        { toFun := fun c ↦ ⟨fun j ↦ if j = a then c else 0, by
            rw [LinearMap.mem_ker]; ext ⟨j, hj⟩
            have hja : j = a := by by_contra hne; exact hb (hba j hne ▸ hj)
            subst hja; simp [uncutLinearMap_apply, T, hoth, hab.symm]⟩
          invFun := fun v ↦ v.val a, left_inv := fun _ ↦ by simp
          right_inv := fun v ↦ by
            ext j; by_cases hja : j = a
            · simp [hja]
            · have hvb : v.val b = 0 := by
                simpa [uncutLinearMap_apply, T, hoth] using
                  congrFun (LinearMap.mem_ker.1 v.property) ⟨a, ha⟩
              dsimp only; rw [ite_eq_right hja, hba j hja, hvb]
          map_add' := fun _ _ ↦ by ext j; by_cases hj : j = a <;> simp [hj]
          map_smul' := fun _ _ ↦ by ext j; by_cases hj : j = a <;> simp [hj] }
      have hsum_ab : (unitCutSet θ j₀).card + (unitCutSet θ j₁).card = 1 := by
        rcases hj_cases a with rfl | rfl <;> rcases hj_cases b with rfl | rfl <;> simp_all
      rw [hcut_count, hsum_ab, ← LinearEquiv.finrank_eq e, Module.finrank_self]
    have huncut_ker : Module.finrank (ZMod 2) (LinearMap.ker (uncutLinearMap T θ)) =
        θ.cutCount := by
      by_cases hu0 : j₀ ∈ uncutUnits T θ <;> by_cases hu1 : j₁ ∈ uncutUnits T θ
      · have hc0 := (hcut_iff j₀).1 ((mem_uncutUnits_iff T θ j₀).1 hu0)
        have hc1 := (hcut_iff j₁).1 ((mem_uncutUnits_iff T θ j₁).1 hu1)
        have hker_bot : LinearMap.ker (uncutLinearMap T θ) = ⊥ := by
          rw [eq_bot_iff]; intro v hv; rw [← hkerT, LinearMap.mem_ker]
          ext j; rcases hj_cases j with rfl | rfl
          · exact congrFun (LinearMap.mem_ker.1 hv) ⟨j₀, hu0⟩
          · exact congrFun (LinearMap.mem_ker.1 hv) ⟨j₁, hu1⟩
        rw [hcut_count, hc0, hc1, Finset.card_empty, hker_bot, finrank_bot]
      · exact hsingle j₀ j₁ hj_ne hother0 hu0 hu1
      · exact hsingle j₁ j₀ hj_ne.symm hother1 hu1 hu0
      · have hc0 : unitCutSet θ j₀ = {other j₀} := (hcut_cases j₀).resolve_left
          (mt (hcut_iff j₀).2 (mt (mem_uncutUnits_iff T θ j₀).2 hu0))
        have hc1 : unitCutSet θ j₁ = {other j₁} := (hcut_cases j₁).resolve_left
          (mt (hcut_iff j₁).2 (mt (mem_uncutUnits_iff T θ j₁).2 hu1))
        have hker_top : LinearMap.ker (uncutLinearMap T θ) = ⊤ := by
          rw [eq_top_iff]; intro v _; rw [LinearMap.mem_ker]
          ext ⟨j, hj⟩; rcases hj_cases j with rfl | rfl
          · exact (hu0 hj).elim
          · exact (hu1 hj).elim
        rw [hcut_count, hc0, hc1, Finset.card_singleton, hker_top, finrank_top, Module.finrank_pi]
        decide
    have hcause : sysPhiCause subS θ sS = (θ.cutCount : ℝ) := by
      rw [hsubS, sysPhiCause_ofDeterministic F_S T 0 hF_S θ sS hex_pre, hfinrankT, huncut_ker]; simp
    rw [sysPhiPart_def, heff, hcause, min_self]
  let P : Finset U₂ := {j₀}
  have hP_card : P.card = 1 := Finset.card_singleton j₀
  have hPc_card : ((Finset.univ : Finset U₂) \ P).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe,
      Finset.card_univ, Fintype.card_fin, hP_card]
  have hPcne : ((Finset.univ : Finset U₂) \ P).Nonempty := Finset.card_pos.1 (by omega)
  have hne_P : P ≠ (Finset.univ : Finset U₂) \ P := by
    intro h; have hm : j₀ ∈ (Finset.univ : Finset U₂) \ P := h ▸ Finset.mem_singleton_self j₀
    exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_singleton_self j₀)
  let θ_both := SystemPartition.ofTwoBlocks (Finset.subset_univ P)
    (Finset.singleton_nonempty j₀) hPcne .both .both
  have hθ_both_cut : θ_both.cutCount = 2 := by
    rw [SystemPartition.cutCount_def]
    dsimp only [θ_both]
    rw [SystemPartition.ofTwoBlocks_def, Finset.sum_pair hne_P,
      SystemPartition.cutSet_both _ (SystemPartition.ofTwoBlocks_mode_left _ _ _ _ _),
      SystemPartition.cutSet_both _ (SystemPartition.ofTwoBlocks_mode_right _ _ _ _ _),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ P), hP_card, hPc_card]
  have hsysPhi_eq : sysPhi sub u Finset.univ s = 2 := by
    rw [sysPhi_def, dite_eq_left (by decide : 2 ≤ (Finset.univ : Finset (Fin 2)).card)]; dsimp only
    set valid := Finset.univ.filter
      (fun θ : SystemPartition (Finset.univ : Finset U₂) ↦ 0 < θ.cutCount)
    have hvalid : valid.Nonempty := ⟨θ_both, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
    have hratio_one : ∀ θ ∈ valid, sysPhiPart subS θ sS / (θ.cutCount : ℝ) = 1 := fun θ hθ ↦ by
      rw [hpart_eval θ]; exact div_self (Nat.cast_ne_zero.2 (Finset.mem_filter.1 hθ).2.ne')
    have hmin_one : (valid.inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ)) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun θ hθ ↦ (hratio_one θ hθ).ge)
      obtain ⟨θ₀, hθ₀⟩ := hvalid; exact (Finset.inf'_le _ hθ₀).trans_eq (hratio_one θ₀ hθ₀)
    have hmem : θ_both ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have hθ_both_arg : θ_both ∈ valid.filter fun θ ↦
        sysPhiPart subS θ sS / (θ.cutCount : ℝ) =
          valid.inf' hvalid fun θ ↦ sysPhiPart subS θ sS / (θ.cutCount : ℝ) :=
      Finset.mem_filter.2 ⟨hmem, (hratio_one θ_both hmem).trans hmin_one.symm⟩
    refine le_antisymm ?_ (le_trans (by rw [hpart_eval θ_both, hθ_both_cut]; norm_num)
      (Finset.le_sup' _ hθ_both_arg))
    refine Finset.sup'_le _ _ fun θ _ ↦ ?_
    rw [hpart_eval θ]
    have h1 := θ.cutCount_le_card_mul_pred
    have hc : (Finset.univ : Finset U₂).card = 2 := by decide
    rw [hc] at h1; exact_mod_cast (by omega : θ.cutCount ≤ 2)
  refine ⟨hsysPhi_eq, Finset.Subset.refl _, Finset.univ_nonempty, fun S' _ _ hne _ ↦ ?_⟩
  have hS'_lt : S'.card < 2 := by
    by_contra hge2
    have hcard_le : S'.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ S'
    have hcard_two : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    exact hne (Finset.eq_univ_of_card S' (by omega))
  rw [sysPhi_eq_zero_of_card_le_one sub u (by omega) s, hsysPhi_eq]; norm_num

end Witnesses

end

end InformationTheory
