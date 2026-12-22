module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Partition.Finpartition

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Finite Exchangeable Set Partitions, Multiplicity Counts, and EPPF Consistency

This module develops the finite combinatorial and measure-theoretic theory of exchangeable random
set partitions on `Fin n`, including projective prefix restriction, the exact partition-type
multiplicity count $C(\lambda)$, the canonical exchangeable partition probability function (EPPF),
one-step projective EPPF consistency, and converse measure reconstruction.

## Main definitions

- `PaperLib.ProbabilityTheory.finpartitionUnivEquivSetoid`: bijection between set partitions of
  `Fin n` and `Setoid (Fin n)`.
- `PaperLib.Finpartition.restrictFinLE`, `PaperLib.Finpartition.perm`,
  `PaperLib.Finpartition.permEquiv`, `PaperLib.Finpartition.toNatPartition`: projective prefix
  restriction, permutation action, and block-size integer partition type.
- `PaperLib.Nat.Partition.insertOne`, `PaperLib.Nat.Partition.succPart`,
  `PaperLib.Nat.Partition.partMultiplicity`, `PaperLib.Nat.Partition.setPartitionCount`:
  one-step integer-partition operations and exact partition-type multiplicity $C(\lambda)$.
- `PaperLib.ProbabilityTheory.IsExchangeableFinPartition`,
  `PaperLib.ProbabilityTheory.finPartitionEPPF`,
  `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF`: finite exchangeability, canonical EPPF,
  and converse measure reconstruction.

## Main results

- `PaperLib.Nat.Partition.partMultiplicity_dvd_factorial`,
  `PaperLib.Nat.Partition.setPartitionCount_pos`, `PaperLib.Nat.Partition.sum_setPartitionCount`,
  `PaperLib.Finpartition.card_filter_toNatPartition_eq`: divisibility, positivity, Bell summation,
  and exact fiber counting for $C(\lambda)$.
- `PaperLib.ProbabilityTheory.measureReal_singleton_eq_finPartitionEPPF`,
  `PaperLib.ProbabilityTheory.sum_setPartitionCount_mul_finPartitionEPPF`,
  `PaperLib.ProbabilityTheory.measureReal_card_parts_eq_sum_finPartitionEPPF`: singleton,
  normalization, and cluster-count mass formulas.
- `PaperLib.ProbabilityTheory.eppf_consistency`: one-step projective EPPF consistency relation.
- `PaperLib.ProbabilityTheory.finPartitionEPPF_finPartitionMeasureOfEPPF`,
  `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF_finPartitionEPPF`: bijection between
  finite exchangeable partition laws and normalized EPPFs.

## References

- J. F. C. Kingman, *The Representation of Partition Structures*, J. London Math. Soc. s2-18
  (1978), 374–380. DOI: 10.1112/jlms/s2-18.2.374.
- J. Pitman, *Exchangeable and partially exchangeable random partitions*, Probab. Theory Related
  Fields 102 (1995), 145–158. DOI: 10.1007/bf01213386.
- O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Probability and Its
  Applications, Springer, New York, 2005. DOI: 10.1007/0-387-28861-9.
- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  Berlin, 2006. DOI: 10.1007/b11601500.
* Theodore Zhu, *The distribution of the number of distinct values in a finite exchangeable
  sequence*, arXiv:2103.07518 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Finset

/-! ### 1. Finite set partitions, restrictions, permutation actions, and part sizes -/

namespace PaperLib.Finpartition

/-- Discrete measurable space on `Finpartition s` for any finite set `s : Finset α`, scoped to
`PaperLib.Finpartition`. -/
scoped instance instMeasurableSpace {α : Type*} [DecidableEq α] {s : Finset α} :
    MeasurableSpace (Finpartition s) := ⊤

/-- Every subset of `Finpartition s` is measurable under the discrete $\sigma$-algebra, scoped to
`PaperLib.Finpartition`. -/
scoped instance instDiscreteMeasurableSpace {α : Type*} [DecidableEq α] {s : Finset α} :
    DiscreteMeasurableSpace (Finpartition s) := ⟨fun _ ↦ trivial⟩

end PaperLib.Finpartition

namespace PaperLib.ProbabilityTheory

/-- Canonical bijection between finite set partitions of `Finset.univ : Finset (Fin n)` and
equivalence relations (`Setoid (Fin n)`). -/
noncomputable def finpartitionUnivEquivSetoid (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃ Setoid (Fin n) where
  toFun P := Setoid.ker P.part
  invFun r := by classical exact _root_.Finpartition.ofSetoid r
  left_inv P := by
    classical
    refine _root_.Finpartition.ext_of_part fun a _ ↦ Finset.ext fun b ↦ ?_
    rw [_root_.Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
      P.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a), eq_comm]
  right_inv r := by
    classical
    refine Setoid.ext fun a b ↦ ?_
    rw [Setoid.ker_def, ← (_root_.Finpartition.ofSetoid r).mem_part_iff_part_eq_part
      (Finset.mem_univ a) (Finset.mem_univ b), _root_.Finpartition.mem_part_ofSetoid_iff_rel,
      Setoid.comm']

/-- Forward evaluation of `PaperLib.ProbabilityTheory.finpartitionUnivEquivSetoid`. -/
@[simp] theorem finpartitionUnivEquivSetoid_apply (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionUnivEquivSetoid n P = Setoid.ker P.part := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.finpartitionUnivEquivSetoid`. -/
@[simp] theorem finpartitionUnivEquivSetoid_symm_apply (n : ℕ) (r : Setoid (Fin n))
    [DecidableRel r.r] :
    (finpartitionUnivEquivSetoid n).symm r = _root_.Finpartition.ofSetoid r :=
  congrArg (@_root_.Finpartition.ofSetoid (Fin n) _ _ r) (Subsingleton.elim _ _)

/-- Equivalence-relation characterization of
`PaperLib.ProbabilityTheory.finpartitionUnivEquivSetoid`. -/
@[simp] theorem finpartitionUnivEquivSetoid_r_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    (finpartitionUnivEquivSetoid n P).r i j ↔ P.part i = P.part j := Iff.rfl

/-- Block-membership characterization of `(finpartitionUnivEquivSetoid n).symm r`. -/
@[simp] theorem mem_part_finpartitionUnivEquivSetoid_symm_iff {n : ℕ} (r : Setoid (Fin n))
    (i j : Fin n) : j ∈ ((finpartitionUnivEquivSetoid n).symm r).part i ↔ r.r i j := by
  classical
  rw [finpartitionUnivEquivSetoid_symm_apply, _root_.Finpartition.mem_part_ofSetoid_iff_rel]

end PaperLib.ProbabilityTheory

namespace PaperLib.Finpartition

/-- Projective restriction of a finite set partition `P` of `Fin n` to `Fin m` (`m ≤ n`) along
`Fin.castLE hmn`, intersecting each block with the image of `Fin.castLE hmn` and dropping empty
traces. -/
def restrictFinLE {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin m)) :=
  _root_.Finpartition.ofErase
    (P.parts.image fun C ↦ Finset.univ.filter fun i : Fin m ↦ Fin.castLE hmn i ∈ C)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
      obtain ⟨CA, hCA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨CB, hCB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      refine Finset.disjoint_left.mpr fun i hiA hiB ↦ hAB ?_
      dsimp only [id_eq] at hiA hiB; rw [Finset.mem_filter] at hiA hiB
      rw [P.eq_of_mem_parts hCA hCB hiA.2 hiB.2])
    (Finset.ext fun i ↦ by
      simp only [Finset.mem_sup, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨C, hC, hiC⟩ := P.exists_mem (Finset.mem_univ (Fin.castLE hmn i))
      exact ⟨Finset.univ.filter fun j : Fin m ↦ Fin.castLE hmn j ∈ C, ⟨C, hC, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩⟩)

/-- Parts of `PaperLib.Finpartition.restrictFinLE`. -/
@[simp] theorem parts_restrictFinLE {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (restrictFinLE hmn P).parts =
      (P.parts.image fun C ↦ Finset.univ.filter fun i : Fin m ↦ Fin.castLE hmn i ∈ C).erase ∅ := by
  rfl

/-- Block containing `i : Fin m` in `restrictFinLE hmn P`. -/
@[simp, grind =] theorem part_restrictFinLE {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin m) :
    (restrictFinLE hmn P).part i =
      Finset.univ.filter fun j : Fin m ↦ Fin.castLE hmn j ∈ P.part (Fin.castLE hmn i) := by
  have hi : i ∈ Finset.univ.filter fun j : Fin m ↦ Fin.castLE hmn j ∈ P.part (Fin.castLE hmn i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, P.mem_part (Finset.mem_univ _)⟩
  refine _root_.Finpartition.part_eq_of_mem _ ?_ hi
  rw [parts_restrictFinLE, Finset.mem_erase, Finset.mem_image]
  exact ⟨Finset.Nonempty.ne_empty ⟨i, hi⟩, P.part (Fin.castLE hmn i),
    P.part_mem.mpr (Finset.mem_univ _), rfl⟩

/-- Membership characterization for blocks of `restrictFinLE hmn P`. -/
@[grind =] theorem mem_part_restrictFinLE_iff {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin m) :
    j ∈ (restrictFinLE hmn P).part i ↔ Fin.castLE hmn j ∈ P.part (Fin.castLE hmn i) := by
  rw [part_restrictFinLE, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]

/-- Restriction along `n ≤ n` is the identity on `Finpartition (Finset.univ : Finset (Fin n))`. -/
@[simp, grind =] theorem restrictFinLE_refl {n : ℕ} (hnn : n ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : restrictFinLE hnn P = P := by
  refine _root_.Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ ?_
  have hcast : ∀ k : Fin n, Fin.castLE hnn k = k := fun _ ↦ Fin.ext rfl
  simp only [mem_part_restrictFinLE_iff, hcast]

/-- Projective restrictions compose transitively for `l ≤ m ≤ k`. -/
theorem restrictFinLE_trans {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    restrictFinLE hlm (restrictFinLE hmk P) = restrictFinLE (hlm.trans hmk) P :=
  _root_.Finpartition.ext_of_part fun _ _ ↦ Finset.ext fun _ ↦ by
    simp only [mem_part_restrictFinLE_iff, Fin.castLE_castLE]

/-- Restriction from `Fin (n + 1)` to `Fin m` (`m ≤ n`) factors through the one-step restriction
`Fin (n + 1) → Fin n`. -/
theorem restrictFinLE_succ {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    restrictFinLE hmn (restrictFinLE (Nat.le_succ n) P) =
      restrictFinLE (Nat.le_succ_of_le hmn) P :=
  restrictFinLE_trans hmn (Nat.le_succ n) P

private lemma mem_part_restrictFinLE_succ_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (i j : Fin n) :
    j ∈ (restrictFinLE (Nat.le_succ n) P).part i ↔ j.castSucc ∈ P.part i.castSucc :=
  mem_part_restrictFinLE_iff (Nat.le_succ n) P i j

/-- Left action of a permutation `σ : Equiv.Perm α` on `Finpartition (Finset.univ : Finset α)`,
mapping each block `C ∈ P.parts` to `C.map σ.toEmbedding`. -/
def perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) :
    Finpartition (Finset.univ : Finset α) where
  parts := P.parts.map ⟨fun C ↦ C.map σ.toEmbedding, Finset.map_injective σ.toEmbedding⟩
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    obtain ⟨CA, hCA, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
    obtain ⟨CB, hCB, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB)
    refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨a, haCA, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, hbCB, hab⟩ := Finset.mem_map.mp hxB
    exact Finset.disjoint_left.mp (P.disjoint hCA hCB (fun h ↦ hAB (congrArg _ h))) haCA
      (σ.injective hab ▸ hbCB)
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.mem_sup, Finset.mem_map, id_eq, Function.Embedding.coeFn_mk, Finset.mem_univ,
      iff_true]
    obtain ⟨C, hC, hxC⟩ := P.exists_mem (Finset.mem_univ (σ.symm x))
    exact ⟨C.map σ.toEmbedding, ⟨C, hC, rfl⟩,
      Finset.mem_map.mpr ⟨σ.symm x, hxC, σ.apply_symm_apply x⟩⟩
  bot_notMem h := by
    obtain ⟨C, hC, hCe⟩ := Finset.mem_map.mp h
    rw [Finset.bot_eq_empty] at hCe
    exact P.ne_empty hC (Finset.map_eq_empty.mp hCe)

/-- Parts of `perm σ P`. -/
@[simp, grind =] theorem parts_perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : (perm σ P).parts =
      P.parts.map ⟨fun C ↦ C.map σ.toEmbedding, Finset.map_injective σ.toEmbedding⟩ := by rfl

/-- Left permutation action preserves the number of blocks `#P.parts`. -/
@[grind =] theorem card_parts_perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : #(perm σ P).parts = #P.parts := by
  rw [parts_perm, Finset.card_map]

/-- Left permutation action preserves the multiset of block cardinalities. -/
@[grind =] theorem map_card_parts_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P : Finpartition (Finset.univ : Finset α)) :
    (perm σ P).parts.val.map Finset.card = P.parts.val.map Finset.card := by
  rw [parts_perm, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ Finset.card_map σ.toEmbedding

/-- The block of `i` in `perm σ P` is the image of `P.part (σ.symm i)` under `σ`. -/
@[simp, grind =] theorem part_perm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) (i : α) :
    (perm σ P).part i = (P.part (σ.symm i)).map σ.toEmbedding := by
  refine _root_.Finpartition.part_eq_of_mem _ ?_ (Finset.mem_map.mpr
    ⟨σ.symm i, P.mem_part (Finset.mem_univ _), σ.apply_symm_apply i⟩)
  rw [parts_perm, Finset.mem_map]
  exact ⟨P.part (σ.symm i), P.part_mem.mpr (Finset.mem_univ _), rfl⟩

/-- Membership characterization for blocks of `perm σ P`. -/
@[grind =] theorem mem_part_perm_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P : Finpartition (Finset.univ : Finset α)) (i j : α) :
    j ∈ (perm σ P).part i ↔ σ.symm j ∈ P.part (σ.symm i) := by
  rw [part_perm, Finset.mem_map]
  exact ⟨fun ⟨_, hk, hkj⟩ ↦ by subst hkj; simpa using hk,
    fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩⟩

/-- Acting by `1 : Equiv.Perm α` fixes every finite partition. -/
@[simp, grind =] theorem perm_one {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : perm 1 P = P :=
  _root_.Finpartition.ext_of_part fun _ _ ↦ Finset.ext fun _ ↦ by rw [mem_part_perm_iff]; rfl

/-- Composition law for the left permutation action `PaperLib.Finpartition.perm`. -/
theorem perm_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : perm (σ * τ) P = perm σ (perm τ P) :=
  _root_.Finpartition.ext_of_part fun _ _ ↦ Finset.ext fun _ ↦ by
    simp only [mem_part_perm_iff]; rfl

/-- Left `MulAction` of `Equiv.Perm α` on `Finpartition (Finset.univ : Finset α)`, scoped to
`PaperLib.Finpartition`. -/
scoped instance instMulActionPermFinpartition {α : Type*} [Fintype α] [DecidableEq α] :
    MulAction (Equiv.Perm α) (Finpartition (Finset.univ : Finset α)) where
  smul σ P := perm σ P
  one_smul := perm_one
  mul_smul := perm_mul

/-- Bundled equivalence `Finpartition (Finset.univ : Finset α) ≃ Finpartition (Finset.univ :
Finset α)` induced by `σ : Equiv.Perm α`. -/
def permEquiv {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Finpartition (Finset.univ : Finset α) ≃ Finpartition (Finset.univ : Finset α) where
  toFun P := perm σ P
  invFun P := perm σ.symm P
  left_inv P := by dsimp only; rw [← perm_mul]; change perm (σ⁻¹ * σ) P = P; simp
  right_inv P := by dsimp only; rw [← perm_mul]; change perm (σ * σ⁻¹) P = P; simp

/-- Forward evaluation of `PaperLib.Finpartition.permEquiv`. -/
@[simp] theorem permEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : permEquiv σ P = perm σ P := by rfl

/-- Inverse evaluation of `PaperLib.Finpartition.permEquiv`. -/
@[simp] theorem permEquiv_symm_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : (permEquiv σ).symm P = perm σ.symm P := by rfl

private def extendPermFinLE {m n : ℕ} (hmn : m ≤ n) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) where
  toFun k := if hk : k.val < m then Fin.castLE hmn (τ ⟨k.val, hk⟩) else k
  invFun k := if hk : k.val < m then Fin.castLE hmn (τ.symm ⟨k.val, hk⟩) else k
  left_inv k := by by_cases hk : k.val < m <;> simp [hk]
  right_inv k := by by_cases hk : k.val < m <;> simp [hk]

private lemma restrictFinLE_perm_extend {m n : ℕ} (hmn : m ≤ n) (τ : Equiv.Perm (Fin m))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    restrictFinLE hmn (perm (extendPermFinLE hmn τ) P) = perm τ (restrictFinLE hmn P) := by
  refine _root_.Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ ?_
  have hsymm (k : Fin m) :
      (extendPermFinLE hmn τ).symm (Fin.castLE hmn k) = Fin.castLE hmn (τ.symm k) := by
    change (extendPermFinLE hmn τ).invFun (Fin.castLE hmn k) = _
    simp [extendPermFinLE, k.isLt]
  simp only [mem_part_restrictFinLE_iff, mem_part_perm_iff, hsymm]

/-- The cluster-size integer partition `Nat.Partition n` associated to a finite set partition `P`
of `Finset.univ : Finset (Fin n)`, formed by the multiset `{#C | C ∈ P.parts}`. -/
@[expose] def toNatPartition {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Nat.Partition n where
  parts := P.parts.val.map Finset.card
  parts_pos {j} hj := by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hj
    exact (P.nonempty_of_mem_parts (Finset.mem_def.mp hC)).card_pos
  parts_sum := by
    rw [← Finset.sum_eq_multiset_sum, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]

/-- Definitional unfolding of `PaperLib.Finpartition.toNatPartition`. -/
theorem toNatPartition_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toNatPartition P = ⟨P.parts.val.map Finset.card, (toNatPartition P).parts_pos,
      (toNatPartition P).parts_sum⟩ := rfl

/-- The multiset of parts of `toNatPartition P` is `{#C | C ∈ P.parts}`. -/
@[simp, grind =] theorem parts_toNatPartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (toNatPartition P).parts = P.parts.val.map Finset.card := rfl

/-- The number of parts of `toNatPartition P` equals `#P.parts`. -/
@[grind =] theorem card_parts_toNatPartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (toNatPartition P).parts.card = #P.parts := by
  rw [parts_toNatPartition, Multiset.card_map, Finset.card_def]

/-- Permutation invariance of the cluster-size partition
`PaperLib.Finpartition.toNatPartition`. -/
@[simp, grind =] theorem toNatPartition_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toNatPartition (perm σ P) = toNatPartition P :=
  Nat.Partition.ext (map_card_parts_perm σ P)

private lemma card_filter_parts_card_eq {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (k : ℕ) :
    Fintype.card {C : P.parts // #C.val = k} = (P.parts.val.map Finset.card).count k := by
  rw [Fintype.card_subtype]
  have hbi : #{C : P.parts | #C.val = k} = #{C ∈ P.parts | k = #C} :=
    Finset.card_bij (fun C _ ↦ C.val)
      (fun C hC ↦ Finset.mem_filter.mpr ⟨C.property, (Finset.mem_filter.mp hC).2.symm⟩)
      (fun _ _ _ _ hC ↦ Subtype.ext hC)
      (fun C hC ↦ ⟨⟨C, (Finset.mem_filter.mp hC).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hC).2.symm⟩, rfl⟩)
  rw [hbi, ← Finset.card_val, Finset.filter_val, Multiset.count_map]

/-- Any two finite set partitions of `Fin n` with the same cluster-size integer partition lie in
the same orbit of `Equiv.Perm (Fin n)`. -/
theorem exists_perm_eq_of_toNatPartition_eq {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (h : toNatPartition P = toNatPartition Q) : ∃ σ : Equiv.Perm (Fin n), perm σ P = Q := by
  classical
  have hcount : ∀ k : ℕ,
      Fintype.card {C : P.parts // #C.val = k} = Fintype.card {D : Q.parts // #D.val = k} :=
        fun k ↦ by
    rw [card_filter_parts_card_eq, card_filter_parts_card_eq]
    exact congrArg (fun p : Nat.Partition n ↦ p.parts.count k) h
  let ek : ∀ k : ℕ, {C : P.parts // #C.val = k} ≃ {D : Q.parts // #D.val = k} :=
    fun k ↦ Fintype.equivOfCardEq (hcount k)
  let eParts : P.parts ≃ Q.parts :=
    ((Equiv.sigmaFiberEquiv (fun C : P.parts ↦ #C.val)).symm.trans
      (Equiv.sigmaCongrRight ek)).trans (Equiv.sigmaFiberEquiv (fun D : Q.parts ↦ #D.val))
  have heCard : ∀ C : P.parts, #(eParts C).val = #C.val := fun C ↦ (ek (#C.val) ⟨C, rfl⟩).property
  let g : ∀ C : P.parts, C.val ≃ (eParts C).val := fun C ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, heCard C])
  let eFin : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ : Equiv.Perm (Fin n) :=
    (eFin.symm.trans (P.equivSigmaParts.trans (Equiv.sigmaCongr eParts g))).trans
      (Q.equivSigmaParts.symm.trans eFin)
  have hmap_eq : ∀ C : P.parts, C.val.map σ.toEmbedding = (eParts C).val := fun C ↦ by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_map, heCard C])
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_map.mp hy
    have hpart := P.part_eq_of_mem C.property hxC
    have hP : P.equivSigmaParts ⟨x, Finset.mem_univ x⟩ = ⟨C, ⟨x, hxC⟩⟩ :=
      Sigma.ext (Subtype.ext hpart) ((Subtype.heq_iff_coe_eq fun z ↦ by
        simp [_root_.Finpartition.equivSigmaParts, hpart]).mpr rfl)
    have hσx : σ x = (g C ⟨x, hxC⟩).val := by
      dsimp only [σ, Equiv.trans_apply]
      rw [show eFin.symm x = ⟨x, Finset.mem_univ x⟩ from rfl, hP]
      rfl
    dsimp only [Equiv.coe_toEmbedding]
    rw [hσx]
    exact (g C ⟨x, hxC⟩).property
  refine ⟨σ, _root_.Finpartition.ext (Finset.ext fun D ↦ ?_)⟩
  rw [parts_perm, Finset.mem_map]
  refine ⟨fun ⟨C, hC, hCD⟩ ↦ ?_, fun hD ↦ ⟨(eParts.symm ⟨D, hD⟩).val, (eParts.symm ⟨D,
    hD⟩).property,
    ?_⟩⟩
  · dsimp only [Function.Embedding.coeFn_mk] at hCD
    rw [← hCD, hmap_eq ⟨C, hC⟩]; exact (eParts ⟨C, hC⟩).property
  · dsimp only [Function.Embedding.coeFn_mk]
    rw [hmap_eq (eParts.symm ⟨D, hD⟩), eParts.apply_symm_apply]

end PaperLib.Finpartition

namespace PaperLib.ProbabilityTheory

/-- Compatibility of `PaperLib.Finpartition.restrictFinLE` with `Setoid.comap (Fin.castLE hmn)`. -/
theorem finpartitionUnivEquivSetoid_restrictFinLE {m n : ℕ} (hmn : m ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionUnivEquivSetoid m (Finpartition.restrictFinLE hmn P) =
      (finpartitionUnivEquivSetoid n P).comap (Fin.castLE hmn) := by
  refine Setoid.ext fun i j ↦ ?_
  rw [finpartitionUnivEquivSetoid_r_iff,
    ← (Finpartition.restrictFinLE hmn P).mem_part_iff_part_eq_part
      (Finset.mem_univ i) (Finset.mem_univ j),
    Finpartition.mem_part_restrictFinLE_iff,
    P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  rfl

/-- Compatibility of the one-step restriction `Fin (n + 1) → Fin n` with
`Setoid.comap Fin.castSucc`. -/
theorem finpartitionUnivEquivSetoid_restrictFinLE_succ {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    finpartitionUnivEquivSetoid n (Finpartition.restrictFinLE (Nat.le_succ n) P) =
      (finpartitionUnivEquivSetoid (n + 1) P).comap Fin.castSucc :=
  finpartitionUnivEquivSetoid_restrictFinLE (Nat.le_succ n) P

/-- Compatibility of `PaperLib.Finpartition.perm` with `Setoid.comap σ.symm`. -/
theorem finpartitionUnivEquivSetoid_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionUnivEquivSetoid n (Finpartition.perm σ P) =
      (finpartitionUnivEquivSetoid n P).comap σ.symm := by
  refine Setoid.ext fun i j ↦ ?_
  rw [finpartitionUnivEquivSetoid_r_iff,
    ← (Finpartition.perm σ P).mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j),
    Finpartition.mem_part_perm_iff,
    P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  rfl

end PaperLib.ProbabilityTheory

/-! ### 2. Integer-partition operations, multiplicities, and set-partition counts -/

namespace PaperLib.Nat.Partition

/-- Adjoin a singleton part `1` to an integer partition of `n`, yielding an integer partition
of `n + 1`. -/
@[expose] def insertOne {n : ℕ} (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos {j} hj := by
    rcases Multiset.mem_cons.mp hj with rfl | hj'
    exacts [Nat.one_pos, p.parts_pos hj']
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum, add_comm]

/-- Definitional unfolding of `PaperLib.Nat.Partition.insertOne`. -/
theorem insertOne_def {n : ℕ} (p : Nat.Partition n) :
    insertOne p = ⟨1 ::ₘ p.parts, (insertOne p).parts_pos, (insertOne p).parts_sum⟩ := rfl

/-- The parts of `insertOne p` are `1 ::ₘ p.parts`. -/
@[simp, grind =] theorem parts_insertOne {n : ℕ} (p : Nat.Partition n) :
    (insertOne p).parts = 1 ::ₘ p.parts := rfl

/-- Replace one copy of `j` in `p.parts` with `j + 1` when `j ∈ p.parts` (defaulting to
`insertOne p` when `j ∉ p.parts`), yielding an integer partition of `n + 1`. -/
def succPart {n : ℕ} (p : Nat.Partition n) (j : ℕ) : Nat.Partition (n + 1) :=
  if hj : j ∈ p.parts then
    { parts := (j + 1) ::ₘ p.parts.erase j
      parts_pos := fun {k} hk ↦ by
        rcases Multiset.mem_cons.mp hk with rfl | hk'
        exacts [Nat.succ_pos j, p.parts_pos (Multiset.mem_of_mem_erase hk')]
      parts_sum := by
        have hs : j + (p.parts.erase j).sum = n := by
          simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hj)
        rw [Multiset.sum_cons]; omega }
  else insertOne p

/-- When `j ∈ p.parts`, `succPart p j` replaces one copy of `j` with `j + 1`. -/
@[simp, grind =] theorem parts_succPart_of_mem {n : ℕ} {p : Nat.Partition n} {j : ℕ}
    (hj : j ∈ p.parts) : (succPart p j).parts = (j + 1) ::ₘ p.parts.erase j := by
  simp [succPart, hj]

/-- When `j ∉ p.parts`, `succPart p j` reduces to `insertOne p`. -/
theorem succPart_of_notMem {n : ℕ} {p : Nat.Partition n} {j : ℕ} (hj : j ∉ p.parts) :
    succPart p j = insertOne p := by simp [succPart, hj]

/-- The denominator $M(\lambda) = \prod_{j \in \lambda.\mathrm{parts}.\mathrm{toFinset}}
(j!)^{s_j}\, s_j!$ (where $s_j = \lambda.\mathrm{parts}.\mathrm{count}\; j$) in the multinomial
count of set partitions of type $\lambda$. -/
def partMultiplicity {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ j ∈ p.parts.toFinset, j.factorial ^ p.parts.count j * (p.parts.count j).factorial

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultiplicity`. -/
theorem partMultiplicity_def {n : ℕ} (p : Nat.Partition n) :
    partMultiplicity p =
      ∏ j ∈ p.parts.toFinset, j.factorial ^ p.parts.count j * (p.parts.count j).factorial := by
  rfl

/-- Positivity of `PaperLib.Nat.Partition.partMultiplicity`. -/
theorem partMultiplicity_pos {n : ℕ} (p : Nat.Partition n) : 0 < partMultiplicity p :=
  Finset.prod_pos fun j _ ↦
    Nat.mul_pos (Nat.pow_pos j.factorial_pos) (p.parts.count j).factorial_pos

/-- Product expression for `PaperLib.Nat.Partition.partMultiplicity` over `Finset.Icc 1 n`. -/
theorem partMultiplicity_eq_prod_Icc {n : ℕ} (p : Nat.Partition n) :
    partMultiplicity p =
      ∏ j ∈ Finset.Icc 1 n, j.factorial ^ p.parts.count j * (p.parts.count j).factorial := by
  rw [partMultiplicity_def]
  refine Finset.prod_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)
  · have hmem : j ∈ p.parts := Multiset.mem_toFinset.mp hj
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩
  · simp [Multiset.count_eq_zero.mpr (fun h ↦ hj (Multiset.mem_toFinset.mpr h))]

private theorem multiset_bell_mul_partMultiplicity {n : ℕ} (p : Nat.Partition n) :
    p.parts.bell * partMultiplicity p = n.factorial := by
  have h0 : (0 : ℕ) ∉ p.parts.toFinset := fun h ↦
    (p.parts_pos (Multiset.mem_toFinset.mp h)).ne' rfl
  have hbell := Multiset.bell_mul_eq p.parts
  rw [Finset.erase_eq_of_notMem h0, p.parts_sum, mul_assoc, Finset.prod_multiset_map_count,
    ← Finset.prod_mul_distrib] at hbell
  exact hbell

/-- Exact divisibility: `partMultiplicity p ∣ n.factorial`. -/
theorem partMultiplicity_dvd_factorial {n : ℕ} (p : Nat.Partition n) :
    partMultiplicity p ∣ n.factorial :=
  ⟨p.parts.bell, (multiset_bell_mul_partMultiplicity p).symm.trans (mul_comm _ _)⟩

/-- The number $C(\lambda) = n! / M(\lambda)$ of finite set partitions of `[n]` whose
cluster sizes form the integer partition $\lambda$. -/
def setPartitionCount {n : ℕ} (p : Nat.Partition n) : ℕ := n.factorial / partMultiplicity p

/-- Definitional unfolding of `PaperLib.Nat.Partition.setPartitionCount`. -/
theorem setPartitionCount_def {n : ℕ} (p : Nat.Partition n) :
    setPartitionCount p = n.factorial / partMultiplicity p := by rfl

/-- Exact product identity `setPartitionCount p * partMultiplicity p = n.factorial`. -/
theorem setPartitionCount_mul_partMultiplicity {n : ℕ} (p : Nat.Partition n) :
    setPartitionCount p * partMultiplicity p = n.factorial :=
  Nat.div_mul_cancel (partMultiplicity_dvd_factorial p)

/-- Agreement between `PaperLib.Nat.Partition.setPartitionCount` and `Multiset.bell p.parts`. -/
theorem setPartitionCount_eq_multiset_bell {n : ℕ} (p : Nat.Partition n) :
    setPartitionCount p = p.parts.bell :=
  Nat.eq_of_mul_eq_mul_right (partMultiplicity_pos p)
    ((setPartitionCount_mul_partMultiplicity p).trans
      (multiset_bell_mul_partMultiplicity p).symm)

/-- Positivity of `PaperLib.Nat.Partition.setPartitionCount`. -/
theorem setPartitionCount_pos {n : ℕ} (p : Nat.Partition n) : 0 < setPartitionCount p := by
  by_contra! hle; have h0 : setPartitionCount p = 0 := Nat.eq_zero_of_le_zero hle
  have hmul := setPartitionCount_mul_partMultiplicity p; rw [h0, zero_mul] at hmul
  exact n.factorial_ne_zero hmul.symm

/-- The sum of `setPartitionCount p` over all integer partitions `p : Nat.Partition n` equals the
$n$-th Bell number `n.bell`. -/
theorem sum_setPartitionCount (n : ℕ) :
    ∑ p : Nat.Partition n, setPartitionCount p = n.bell := by
  simp_rw [setPartitionCount_eq_multiset_bell]; exact (Nat.bell_eq_sum_partition n).symm

end PaperLib.Nat.Partition

namespace PaperLib.Finpartition

private lemma multiset_factorial_prod_cons (m : Multiset ℕ) (a : ℕ) :
    ((a ::ₘ m).map Nat.factorial).prod *
        ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial =
      (m.count a + 1) *
        (a.factorial * ((m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial)) := by
  have hprod : ((a ::ₘ m).map Nat.factorial).prod = a.factorial * (m.map Nat.factorial).prod := by
    rw [Multiset.map_cons, Multiset.prod_cons]
  have hcount : ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial =
      (m.count a + 1) * ∏ j ∈ m.toFinset, (m.count j).factorial := by
    by_cases ha : a ∈ m.toFinset
    · have hto : (a ::ₘ m).toFinset = m.toFinset := by
        rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem ha]
      rw [hto, ← Finset.mul_prod_erase m.toFinset (fun j ↦ ((a ::ₘ m).count j).factorial) ha]
      have herase : ∏ j ∈ m.toFinset.erase a, ((a ::ₘ m).count j).factorial =
          ∏ j ∈ m.toFinset.erase a, (m.count j).factorial := Finset.prod_congr rfl fun j hj ↦ by
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]
      rw [herase, Multiset.count_cons_self, Nat.factorial_succ, mul_assoc,
        Finset.mul_prod_erase m.toFinset (fun j ↦ (m.count j).factorial) ha]
    · have ha_not : a ∉ m := fun h ↦ ha (Multiset.mem_toFinset.mpr h)
      rw [Multiset.toFinset_cons, Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha_not, zero_add, Nat.factorial_one]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦
        by rw [Multiset.count_cons_of_ne (fun (h : j = a) ↦ ha (h ▸ hj))]
  rw [hprod, hcount]; ring

private lemma card_filter_map_card_mul {α : Type*} [DecidableEq α] :
    ∀ (l : Multiset ℕ), (∀ a ∈ l, 0 < a) → ∀ (s : Finset α), #s = l.sum →
      #{P : Finpartition s | P.parts.val.map Finset.card = l} *
        ((l.map Nat.factorial).prod * ∏ j ∈ l.toFinset, (l.count j).factorial) =
          (#s).factorial := by
  classical
  intro l; induction l using Multiset.induction_on with
  | empty =>
    intro _ s hs; obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    have hfilt : ({P : Finpartition (∅ : Finset α) | P.parts.val.map Finset.card = 0} :
        Finset _) = Finset.univ := by ext P; simp [Unique.uniq _ P]
    rw [hfilt, Finset.card_univ, Fintype.card_unique]; simp
  | cons a m ih =>
    intro hl s hs
    have ha_pos : 0 < a := hl a (Multiset.mem_cons_self a m)
    have hm_pos : ∀ b ∈ m, 0 < b := fun b hb ↦ hl b (Multiset.mem_cons_of_mem hb)
    have hs_sum : #s = a + m.sum := by simpa [Multiset.sum_cons] using hs
    have ha_le : a ≤ #s := by omega
    let F : Finset (Finpartition s) :=
      {P : Finpartition s | P.parts.val.map Finset.card = a ::ₘ m}
    have hsigma_left : Fintype.card (Σ P : F, ↥(P.val.parts.filter fun A ↦ a = #A)) =
        #F * (m.count a + 1) := by
      rw [Fintype.card_sigma]
      have hconst : ∀ P : F,
          Fintype.card ↥(P.val.parts.filter fun A ↦ a = #A) = m.count a + 1 := fun P ↦ by
        rw [Fintype.card_coe, ← Finset.card_val, Finset.filter_val, ← Multiset.count_map]
        rw [(Finset.mem_filter.mp P.property).2, Multiset.count_cons_self]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    let R := Σ A : s.powersetCard a, {Q : Finpartition (s \ A.val) // Q.parts.val.map Finset.card =
      m}
    let eBij : (Σ P : F, ↥(P.val.parts.filter fun A ↦ a = #A)) ≃ R :=
      { toFun := fun ⟨⟨P, hP⟩, ⟨A, hAf⟩⟩ ↦
          have hAP : A ∈ P.parts := (Finset.mem_filter.mp hAf).1
          have hAcard : #A = a := (Finset.mem_filter.mp hAf).2.symm
          have hsup : (P.parts.erase A).sup id = s \ A := by
            ext x; simp only [Finset.mem_sup, Finset.mem_erase, id_eq, Finset.mem_sdiff]
            refine ⟨fun ⟨B, ⟨hBA, hBP⟩, hxB⟩ ↦
              ⟨P.le hBP hxB, fun hxA ↦ hBA (P.eq_of_mem_parts hBP hAP hxB hxA)⟩, ?_⟩
            rintro ⟨hxs, hxA⟩; obtain ⟨B, hBP, hxB⟩ := P.exists_mem hxs
            exact ⟨B, ⟨fun hBA ↦ hxA (hBA ▸ hxB), hBP⟩, hxB⟩
          have hQmap : (P.ofSubset (Finset.erase_subset A P.parts) hsup).parts.val.map Finset.card =
              m := by
            have hmap := congrArg (Multiset.map Finset.card) (Multiset.cons_erase hAP)
            rw [Multiset.map_cons, hAcard, (Finset.mem_filter.mp hP).2] at hmap
            simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · a) hmap
          ⟨⟨A, Finset.mem_powersetCard.mpr ⟨P.le hAP, hAcard⟩⟩, ⟨_, hQmap⟩⟩
        invFun := fun ⟨⟨A, hAs⟩, ⟨Q, hQ⟩⟩ ↦
          have hAsub : A ⊆ s := (Finset.mem_powersetCard.mp hAs).1
          have hAcard : #A = a := (Finset.mem_powersetCard.mp hAs).2
          have hAne : A ≠ ∅ := Finset.Nonempty.ne_empty (Finset.card_pos.mp (hAcard ▸ ha_pos))
          have hAnot : A ∉ Q.parts := fun hAQ ↦ by
            obtain ⟨x, hxA⟩ := Finset.card_pos.mp (hAcard ▸ ha_pos)
            exact (Finset.mem_sdiff.mp (Q.le hAQ hxA)).2 hxA
          let P := Q.extend hAne Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hAsub)
          have hPmap : P.parts.val.map Finset.card = a ::ₘ m := by
            rw [show P.parts = insert A Q.parts from Q.extend_parts _ _ _,
              Finset.insert_val_of_notMem hAnot, Multiset.map_cons, hAcard, hQ]
          ⟨⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPmap⟩⟩,
            ⟨A, Finset.mem_filter.mpr
              ⟨by rw [Q.extend_parts]; exact Finset.mem_insert_self A Q.parts, hAcard.symm⟩⟩⟩
        left_inv := fun ⟨⟨P, _⟩, ⟨A, hAf⟩⟩ ↦ by
          have hAP : A ∈ P.parts := (Finset.mem_filter.mp hAf).1
          refine Sigma.ext (Subtype.ext (_root_.Finpartition.ext (Finset.insert_erase hAP))) ?_
          refine (Subtype.heq_iff_coe_eq fun B ↦ ?_).mpr rfl
          simp only [Finset.mem_filter, _root_.Finpartition.extend_parts,
            _root_.Finpartition.ofSubset_parts, Finset.insert_erase hAP]
        right_inv := fun ⟨⟨A, hAs⟩, ⟨Q, _⟩⟩ ↦ by
          have hAcard : #A = a := (Finset.mem_powersetCard.mp hAs).2
          have hAnot : A ∉ Q.parts := fun hAQ ↦ by
            obtain ⟨x, hxA⟩ := Finset.card_pos.mp (hAcard ▸ ha_pos)
            exact (Finset.mem_sdiff.mp (Q.le hAQ hxA)).2 hxA
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (_root_.Finpartition.ext ?_)))
          change (insert A Q.parts).erase A = Q.parts; exact Finset.erase_insert hAnot }
    have hsigma_right : Fintype.card R = ∑ A ∈ s.powersetCard a,
        #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (s.powersetCard a)]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.card_subtype]
    let Dm := (m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial
    have hmul_eq := congrArg (· * (a.factorial * Dm))
      (show #F * (m.count a + 1) = _ from by
        rw [← hsigma_left, Fintype.card_congr eBij, hsigma_right])
    have hlhs : #F * (m.count a + 1) * (a.factorial * Dm) = #F *
        (((a ::ₘ m).map Nat.factorial).prod *
          ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial) := by
      rw [multiset_factorial_prod_cons m a]; ring
    have hrhs : (∑ A ∈ s.powersetCard a,
          #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m}) *
        (a.factorial * Dm) = (#s).factorial := by
      rw [Finset.sum_mul]
      have hterm : ∀ A ∈ s.powersetCard a,
          #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * (a.factorial * Dm) =
            a.factorial * m.sum.factorial := fun A hA ↦ by
        obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
        have hsA : #(s \ A) = m.sum := by
          rw [Finset.card_sdiff_of_subset hAsub, hs_sum, hAcard]; omega
        calc #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * (a.factorial * Dm)
            = a.factorial *
                (#{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * Dm) := by ring
          _ = a.factorial * m.sum.factorial := by rw [ih hm_pos (s \ A) hsA, hsA]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        ← mul_assoc, ← (by omega : #s - a = m.sum), Nat.choose_mul_factorial_mul_factorial ha_le]
    exact hlhs.symm.trans (hmul_eq.trans hrhs)

/-- Exact partition-type counting theorem: the number of finite set partitions of
`Finset.univ : Finset (Fin n)` with cluster-size partition `p : Nat.Partition n` equals
`PaperLib.Nat.Partition.setPartitionCount p`. -/
theorem card_filter_toNatPartition_eq {n : ℕ} (p : Nat.Partition n) :
    #{P : Finpartition (Finset.univ : Finset (Fin n)) | toNatPartition P = p} =
      Nat.Partition.setPartitionCount p := by
  have hfilt :
      ({P : Finpartition (Finset.univ : Finset (Fin n)) | toNatPartition P = p} : Finset _) =
        ({P : Finpartition (Finset.univ : Finset (Fin n)) |
          P.parts.val.map Finset.card = p.parts} : Finset _) := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.Nat.Partition.ext_iff,
      parts_toNatPartition]
  have hs : #(Finset.univ : Finset (Fin n)) = p.parts.sum := by
    rw [Finset.card_univ, Fintype.card_fin, p.parts_sum]
  have hmul := card_filter_map_card_mul p.parts (fun _ ↦ p.parts_pos) Finset.univ hs
  rw [← hfilt, Finset.card_univ, Fintype.card_fin, Finset.prod_multiset_map_count,
    ← Finset.prod_mul_distrib, ← Nat.Partition.partMultiplicity_def p] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.Partition.partMultiplicity_pos p)
    (hmul.trans (Nat.Partition.setPartitionCount_mul_partMultiplicity p).symm)

/-- Existence of at least one finite set partition of `Finset.univ : Finset (Fin n)` realizing any
given integer partition `p : Nat.Partition n`. -/
theorem exists_toNatPartition_eq {n : ℕ} (p : Nat.Partition n) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), toNatPartition P = p := by
  obtain ⟨P, hP⟩ := Finset.card_pos.mp
    (card_filter_toNatPartition_eq p ▸ Nat.Partition.setPartitionCount_pos p)
  exact ⟨P, (Finset.mem_filter.mp hP).2⟩

end PaperLib.Finpartition

/-! ### 3. Finite exchangeable random partitions, EPPF consistency, and reconstruction -/

namespace PaperLib.Finpartition

private lemma map_castSucc_disjoint_of_ne {n : ℕ} {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (A.map Fin.castSuccEmb) (B.map Fin.castSuccEmb) := by
  rw [Finset.disjoint_left]; intro x hxA hxB
  obtain ⟨a, haA, rfl⟩ := Finset.mem_map.mp hxA
  obtain ⟨b, hbB, hab⟩ := Finset.mem_map.mp hxB
  exact Finset.disjoint_left.mp h haA (Fin.castSuccEmb.injective hab ▸ hbB)

private lemma last_notMem_map_castSucc {n : ℕ} (C : Finset (Fin n)) :
    Fin.last n ∉ C.map Fin.castSuccEmb := by
  rw [Finset.mem_map]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi

private def extendFinSuccSingleton {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := insert {Fin.last n}
    (P.parts.map ⟨fun C ↦ C.map Fin.castSuccEmb, Finset.map_injective Fin.castSuccEmb⟩)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, fun A hA _ ↦ ?_⟩
    · intro A hA B hB hAB
      obtain ⟨CA, hCA, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
      obtain ⟨CB, hCB, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB)
      exact map_castSucc_disjoint_of_ne (P.disjoint hCA hCB (fun h ↦ hAB (congrArg _ h)))
    · obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
      exact (Finset.disjoint_singleton_right.mpr (last_notMem_map_castSucc C)).symm
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_insert, Finset.mem_union, Finset.mem_singleton, id_eq, Finset.mem_sup,
      Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, iff_true]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · obtain ⟨C, hC, hiC⟩ := P.exists_mem (Finset.mem_univ i)
      exact Or.inr ⟨C.map Fin.castSuccEmb, ⟨C, hC, rfl⟩, Finset.mem_map.mpr ⟨i, hiC, rfl⟩⟩
    · exact Or.inl rfl
  bot_notMem h := by
    rw [Finset.mem_insert, Finset.mem_map] at h
    rcases h with h0 | ⟨C, hC, hCe⟩
    · exact (Finset.singleton_nonempty (Fin.last n)).ne_empty h0.symm
    · rw [Finset.bot_eq_empty] at hCe; exact P.ne_empty hC (Finset.map_eq_empty.mp hCe)

private def adjoinFinLast {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (C : P.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := insert (insert (Fin.last n) (C.val.map Fin.castSuccEmb))
    ((P.parts.erase C.val).map
      ⟨fun B ↦ B.map Fin.castSuccEmb, Finset.map_injective Fin.castSuccEmb⟩)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, fun A hA _ ↦ ?_⟩
    · intro A hA B hB hAB
      obtain ⟨BA, hBA, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
      obtain ⟨BB, hBB, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB)
      exact map_castSucc_disjoint_of_ne (P.disjoint (Finset.mem_of_mem_erase hBA)
        (Finset.mem_of_mem_erase hBB) (fun h ↦ hAB (congrArg _ h)))
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
      obtain ⟨hBC, hBP⟩ := Finset.mem_erase.mp hB
      exact (Finset.disjoint_insert_right.mpr
        ⟨last_notMem_map_castSucc B,
          map_castSucc_disjoint_of_ne (P.disjoint hBP C.property hBC)⟩).symm
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_map, id_eq,
      Finset.mem_sup, Finset.mem_erase, Function.Embedding.coeFn_mk, Finset.mem_univ, iff_true]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · by_cases hiC : i ∈ C.val
      · exact Or.inl (Or.inr ⟨i, hiC, rfl⟩)
      · exact Or.inr ⟨(P.part i).map Fin.castSuccEmb,
          ⟨P.part i, ⟨fun hEq ↦ hiC (hEq ▸ P.mem_part (Finset.mem_univ i)),
            P.part_mem.mpr (Finset.mem_univ i)⟩, rfl⟩,
          Finset.mem_map.mpr ⟨i, P.mem_part (Finset.mem_univ i), rfl⟩⟩
    · exact Or.inl (Or.inl rfl)
  bot_notMem h := by
    rw [Finset.mem_insert, Finset.mem_map] at h
    rcases h with h0 | ⟨B, hB, hBe⟩
    · exact (Finset.insert_nonempty _ _).ne_empty h0.symm
    · rw [Finset.bot_eq_empty] at hBe
      exact P.ne_empty (Finset.mem_of_mem_erase hB) (Finset.map_eq_empty.mp hBe)

private lemma part_extendFinSuccSingleton_last {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (extendFinSuccSingleton P).part (Fin.last n) = {Fin.last n} :=
  _root_.Finpartition.part_eq_of_mem _ (by simp [extendFinSuccSingleton])
    (Finset.mem_singleton_self _)

private lemma part_adjoinFinLast_last {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (C : P.parts) :
    (adjoinFinLast P C).part (Fin.last n) = insert (Fin.last n) (C.val.map Fin.castSuccEmb) :=
  _root_.Finpartition.part_eq_of_mem _ (by simp [adjoinFinLast]) (Finset.mem_insert_self _ _)

private lemma restrictFinLE_extendFinSuccSingleton {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    restrictFinLE (Nat.le_succ n) (extendFinSuccSingleton P) = P := by
  refine _root_.Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ ?_
  rw [mem_part_restrictFinLE_succ_iff, _root_.Finpartition.mem_part_iff_exists]
  simp only [extendFinSuccSingleton, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun hj ↦ ⟨(P.part i).map Fin.castSuccEmb, Or.inr ⟨P.part i,
    P.part_mem.mpr (Finset.mem_univ i), rfl⟩, Finset.mem_map.mpr ⟨j, hj, rfl⟩,
    Finset.mem_map.mpr ⟨i, P.mem_part (Finset.mem_univ i), rfl⟩⟩⟩
  rintro ⟨B, (rfl | ⟨C, _, rfl⟩), hj, hi⟩
  · rw [Finset.mem_singleton] at hi; exact absurd hi (Fin.castSucc_ne_last i)
  · obtain ⟨j', hj', hjj'⟩ := Finset.mem_map.mp hj; obtain ⟨i', hi', hii'⟩ := Finset.mem_map.mp hi
    rw [← Fin.castSuccEmb.injective hjj', ← Fin.castSuccEmb.injective hii']
    exact P.mem_part_iff_exists.mpr ⟨C, ‹_›, hj', hi'⟩

private lemma restrictFinLE_adjoinFinLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (C : P.parts) :
    restrictFinLE (Nat.le_succ n) (adjoinFinLast P C) = P := by
  refine _root_.Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ ?_
  rw [mem_part_restrictFinLE_succ_iff, _root_.Finpartition.mem_part_iff_exists]
  simp only [adjoinFinLast, Finset.mem_insert, Finset.mem_map, Finset.mem_erase]
  constructor
  · rintro ⟨B, (rfl | ⟨D, ⟨_, hDP⟩, rfl⟩), hj, hi⟩
    · rw [Finset.mem_insert, Finset.mem_map] at hj hi
      rcases hj with hjl | ⟨j', hj', hjj'⟩; · exact absurd hjl (Fin.castSucc_ne_last j)
      rcases hi with hil | ⟨i', hi', hii'⟩; · exact absurd hil (Fin.castSucc_ne_last i)
      rw [← Fin.castSuccEmb.injective hjj', ← Fin.castSuccEmb.injective hii']
      exact P.mem_part_iff_exists.mpr ⟨C.val, C.property, hj', hi'⟩
    · obtain ⟨j', hj', hjj'⟩ := Finset.mem_map.mp hj; obtain ⟨i', hi', hii'⟩ := Finset.mem_map.mp hi
      rw [← Fin.castSuccEmb.injective hjj', ← Fin.castSuccEmb.injective hii']
      exact P.mem_part_iff_exists.mpr ⟨D, hDP, hj', hi'⟩
  · intro hj; by_cases hiC : i ∈ C.val
    · have hjC : j ∈ C.val := (P.part_eq_of_mem C.property hiC) ▸ hj
      exact ⟨insert (Fin.last n) (C.val.map Fin.castSuccEmb), Or.inl rfl,
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hjC, rfl⟩),
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiC, rfl⟩)⟩
    · have hne : P.part i ≠ C.val := fun hEq ↦ hiC (hEq ▸ P.mem_part (Finset.mem_univ i))
      exact ⟨(P.part i).map Fin.castSuccEmb,
        Or.inr ⟨P.part i, ⟨hne, P.part_mem.mpr (Finset.mem_univ i)⟩, rfl⟩,
        Finset.mem_map.mpr ⟨j, hj, rfl⟩,
        Finset.mem_map.mpr ⟨i, P.mem_part (Finset.mem_univ i), rfl⟩⟩

private lemma toNatPartition_extendFinSuccSingleton {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toNatPartition (extendFinSuccSingleton P) = Nat.Partition.insertOne (toNatPartition P) := by
  refine _root_.Nat.Partition.ext ?_
  have hnot : ({Fin.last n} : Finset (Fin (n + 1))) ∉
      P.parts.map ⟨fun C ↦ C.map Fin.castSuccEmb, Finset.map_injective Fin.castSuccEmb⟩ := by
    rw [Finset.mem_map]; rintro ⟨C, _, hCeq⟩
    exact last_notMem_map_castSucc C
      ((congrArg (Fin.last n ∈ ·) hCeq).mpr (Finset.mem_singleton_self _))
  rw [parts_toNatPartition, extendFinSuccSingleton, Finset.insert_val_of_notMem hnot,
    Multiset.map_cons, Finset.card_singleton, Nat.Partition.parts_insertOne,
    parts_toNatPartition, Finset.map_val, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun _ _ ↦ Finset.card_map Fin.castSuccEmb

private lemma toNatPartition_adjoinFinLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (C : P.parts) :
    toNatPartition (adjoinFinLast P C) = Nat.Partition.succPart (toNatPartition P) (#C.val) := by
  refine _root_.Nat.Partition.ext ?_
  have hmem : #C.val ∈ (toNatPartition P).parts := Multiset.mem_map.mpr ⟨C.val, C.property, rfl⟩
  have hnot : insert (Fin.last n) (C.val.map Fin.castSuccEmb) ∉ (P.parts.erase C.val).map
      ⟨fun B ↦ B.map Fin.castSuccEmb, Finset.map_injective Fin.castSuccEmb⟩ := by
    rw [Finset.mem_map]; rintro ⟨B, _, hBeq⟩
    exact last_notMem_map_castSucc B
      ((congrArg (Fin.last n ∈ ·) hBeq).mpr (Finset.mem_insert_self _ _))
  have hcons : #C.val ::ₘ (P.parts.erase C.val).val.map Finset.card = (toNatPartition P).parts := by
    rw [parts_toNatPartition, ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase C.property]
  have herase :
      (P.parts.erase C.val).val.map Finset.card = (toNatPartition P).parts.erase (#C.val) := by
    simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · (#C.val)) hcons
  rw [parts_toNatPartition, adjoinFinLast, Finset.insert_val_of_notMem hnot, Multiset.map_cons,
    Finset.card_insert_of_notMem (last_notMem_map_castSucc C.val), Finset.card_map,
    Nat.Partition.parts_succPart_of_mem hmem, Finset.map_val, Multiset.map_map]
  congr 1; rw [← herase]; exact Multiset.map_congr rfl fun _ _ ↦ Finset.card_map Fin.castSuccEmb

private lemma extendFinSuccSingleton_ne_adjoinFinLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (C : P.parts) :
    extendFinSuccSingleton P ≠ adjoinFinLast P C := by
  intro hEq; have hpart := congrArg (fun Q ↦ #(Q.part (Fin.last n))) hEq
  rw [part_extendFinSuccSingleton_last, part_adjoinFinLast_last, Finset.card_singleton,
    Finset.card_insert_of_notMem (last_notMem_map_castSucc C.val), Finset.card_map] at hpart
  have hCpos : 0 < #C.val := (P.nonempty_of_mem_parts C.property).card_pos; omega

private lemma adjoinFinLast_injective {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Function.Injective (adjoinFinLast P) := by
  intro C₁ C₂ hEq; have hpart := congrArg (fun Q ↦ Q.part (Fin.last n)) hEq
  rw [part_adjoinFinLast_last, part_adjoinFinLast_last] at hpart
  refine Subtype.ext (Finset.ext fun i ↦ ?_)
  have hi_iff : ∀ C : Finset (Fin n),
      i.castSucc ∈ insert (Fin.last n) (C.map Fin.castSuccEmb) ↔ i ∈ C := fun C ↦ by
    rw [Finset.mem_insert, Finset.mem_map]
    exact ⟨by rintro (h | ⟨j, hj, hj'⟩); exacts [absurd h (Fin.castSucc_ne_last i),
      Fin.castSuccEmb.injective hj' ▸ hj], fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
  rw [← hi_iff C₁.val, hpart, hi_iff C₂.val]

private lemma ext_restrictFinLE_succ {n : ℕ}
    {Q₁ Q₂ : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    (hres : restrictFinLE (Nat.le_succ n) Q₁ = restrictFinLE (Nat.le_succ n) Q₂)
    (hlast : Q₁.part (Fin.last n) = Q₂.part (Fin.last n)) : Q₁ = Q₂ := by
  refine _root_.Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last y with ⟨j, rfl⟩ | rfl
    · simpa only [mem_part_restrictFinLE_succ_iff, eq_iff_iff] using
        congrArg (fun R ↦ j ∈ R.part i) hres
    · rw [_root_.Finpartition.mem_part_comm, hlast, ← _root_.Finpartition.mem_part_comm]
  · rw [hlast]

private lemma eq_extend_or_adjoin_of_restrictFinLE_succ {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))}
    {Q : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    (hQ : restrictFinLE (Nat.le_succ n) Q = P) :
    Q = extendFinSuccSingleton P ∨ ∃ C : P.parts, Q = adjoinFinLast P C := by
  by_cases hlast : Q.part (Fin.last n) = {Fin.last n}
  · exact Or.inl (ext_restrictFinLE_succ (hQ.trans (restrictFinLE_extendFinSuccSingleton P).symm)
      (hlast.trans (part_extendFinSuccSingleton_last P).symm))
  · have hne : ∃ i : Fin n, i.castSucc ∈ Q.part (Fin.last n) := by
      by_contra! hno; apply hlast; refine Finset.ext fun x ↦ ?_; rw [Finset.mem_singleton]
      rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
      · exact ⟨fun h ↦ absurd h (hno i), fun h ↦ absurd h (Fin.castSucc_ne_last i)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ Q.mem_part (Finset.mem_univ _)⟩
    obtain ⟨i₀, hi₀⟩ := hne
    have hpart_i₀ : Q.part (Fin.last n) = Q.part i₀.castSucc :=
      (Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ (Fin.last n))) hi₀).symm
    let C₀ : P.parts := ⟨P.part i₀, P.part_mem.mpr (Finset.mem_univ i₀)⟩
    refine Or.inr ⟨C₀, ext_restrictFinLE_succ (hQ.trans (restrictFinLE_adjoinFinLast P C₀).symm) ?_⟩
    rw [part_adjoinFinLast_last]; refine Finset.ext fun y ↦ ?_
    rw [Finset.mem_insert, Finset.mem_map]
    rcases Fin.eq_castSucc_or_eq_last y with ⟨j, rfl⟩ | rfl
    · have hj : j ∈ C₀.val ↔ j.castSucc ∈ Q.part (Fin.last n) := by
        change j ∈ P.part i₀ ↔ _; rw [← hQ, mem_part_restrictFinLE_succ_iff, ← hpart_i₀]
      exact ⟨fun hy ↦ Or.inr ⟨j, hj.mpr hy, rfl⟩, by
        rintro (hbad | ⟨k, hk, hkj⟩)
        · exact absurd hbad (Fin.castSucc_ne_last j)
        · exact hj.mp (Fin.castSuccEmb.injective hkj ▸ hk)⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Q.mem_part (Finset.mem_univ _)⟩

end PaperLib.Finpartition

namespace PaperLib.ProbabilityTheory

open MeasureTheory
open scoped PaperLib.Finpartition

/-- A measure `μ` on `Finpartition (Finset.univ : Finset (Fin n))` is **exchangeable** if its
pushforward under `PaperLib.Finpartition.perm σ` equals `μ` for every permutation
`σ : Equiv.Perm (Fin n)`. -/
def IsExchangeableFinPartition (n : ℕ)
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Measure.map (Finpartition.perm σ) μ = μ

/-- Unfolding formula for `PaperLib.ProbabilityTheory.IsExchangeableFinPartition`. -/
theorem isExchangeableFinPartition_def (n : ℕ)
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) :
    IsExchangeableFinPartition n μ =
      (∀ σ : Equiv.Perm (Fin n), Measure.map (Finpartition.perm σ) μ = μ) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsExchangeableFinPartition`. -/
@[grind =] theorem isExchangeableFinPartition_iff {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))} :
    IsExchangeableFinPartition n μ ↔
      ∀ σ : Equiv.Perm (Fin n), Measure.map (Finpartition.perm σ) μ = μ := Iff.rfl

/-- Singleton invariance under permutations for an exchangeable finite random partition. -/
theorem IsExchangeableFinPartition.measure_singleton_perm {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))}
    (hμ : IsExchangeableFinPartition n μ) (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : μ {Finpartition.perm σ P} = μ {P} := by
  have hpre : Finpartition.perm σ ⁻¹' {Finpartition.perm σ P} = {P} := by
    ext Q; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (Finpartition.permEquiv σ).injective.eq_iff
  nth_rw 1 [← hμ σ]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]

/-- For an exchangeable finite random partition, singletons with the same cluster-size partition
receive equal real probability mass. -/
theorem IsExchangeableFinPartition.measureReal_singleton_eq_of_toNatPartition_eq {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))}
    (hμ : IsExchangeableFinPartition n μ) {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (h : Finpartition.toNatPartition P = Finpartition.toNatPartition Q) :
    μ.real {P} = μ.real {Q} := by
  obtain ⟨σ, rfl⟩ := Finpartition.exists_perm_eq_of_toNatPartition_eq h
  simp only [measureReal_def, hμ.measure_singleton_perm σ P]

/-- Characterization of exchangeability by constancy on cluster-size fibers. -/
theorem isExchangeableFinPartition_iff_forall_toNatPartition_eq {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))} :
    IsExchangeableFinPartition n μ ↔ ∀ P Q : Finpartition (Finset.univ : Finset (Fin n)),
      Finpartition.toNatPartition P = Finpartition.toNatPartition Q → μ {P} = μ {Q} := by
  refine ⟨fun hμ P Q h ↦ by
    obtain ⟨σ, rfl⟩ := Finpartition.exists_perm_eq_of_toNatPartition_eq h
    exact (hμ.measure_singleton_perm σ P).symm, fun h σ ↦ Measure.ext_of_singleton fun P ↦ ?_⟩
  have hpre : Finpartition.perm σ ⁻¹' {P} = {Finpartition.perm σ.symm P} := by
    ext Q; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ((Finpartition.permEquiv σ).eq_symm_apply).symm
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]
  exact h (Finpartition.perm σ.symm P) P (Finpartition.toNatPartition_perm σ.symm P)

/-- Exchangeability is preserved under projective restriction
`PaperLib.Finpartition.restrictFinLE`. -/
theorem IsExchangeableFinPartition.restrictFinLE {m n : ℕ} (hmn : m ≤ n)
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))}
    (hμ : IsExchangeableFinPartition n μ) :
    IsExchangeableFinPartition m (μ.map (Finpartition.restrictFinLE hmn)) := fun τ ↦ by
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomp : Finpartition.perm τ ∘ Finpartition.restrictFinLE hmn =
      Finpartition.restrictFinLE hmn ∘ Finpartition.perm (Finpartition.extendPermFinLE hmn τ) :=
    funext fun P ↦ (Finpartition.restrictFinLE_perm_extend hmn τ P).symm
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hμ _]

/-- Exchangeability is preserved under the one-step restriction `Fin (n + 1) → Fin n`. -/
theorem IsExchangeableFinPartition.restrictFinLE_succ {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin (n + 1))))}
    (hμ : IsExchangeableFinPartition (n + 1) μ) :
    IsExchangeableFinPartition n (μ.map (Finpartition.restrictFinLE (Nat.le_succ n))) :=
  hμ.restrictFinLE (Nat.le_succ n)

/-- Canonical **exchangeable partition probability function (EPPF)** associated to a measure `μ`
on `Finpartition (Finset.univ : Finset (Fin n))`, normalized by
`PaperLib.Nat.Partition.setPartitionCount p`. -/
noncomputable def finPartitionEPPF {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) (p : Nat.Partition n) : ℝ :=
  μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) | Finpartition.toNatPartition P = p} /
    (Nat.Partition.setPartitionCount p : ℝ)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.finPartitionEPPF`. -/
theorem finPartitionEPPF_def {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) (p : Nat.Partition n) :
    finPartitionEPPF μ p =
      μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) | Finpartition.toNatPartition P = p} /
        (Nat.Partition.setPartitionCount p : ℝ) := by rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.finPartitionEPPF`. -/
theorem finPartitionEPPF_nonneg {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) (p : Nat.Partition n) :
    0 ≤ finPartitionEPPF μ p := by rw [finPartitionEPPF_def]; positivity

/-- Upper bound `finPartitionEPPF μ p ≤ 1` for any probability measure `μ`. -/
theorem finPartitionEPPF_le_one {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) [IsProbabilityMeasure μ]
    (p : Nat.Partition n) : finPartitionEPPF μ p ≤ 1 := by
  rw [finPartitionEPPF_def]
  have hle : μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) |
      Finpartition.toNatPartition P = p} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hc : (1 : ℝ) ≤ (Nat.Partition.setPartitionCount p : ℝ) := by
    exact_mod_cast Nat.Partition.setPartitionCount_pos p
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hc)).mpr (hle.trans hc)

private lemma measureReal_toNatPartition_eq_sum {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) [IsFiniteMeasure μ]
    (p : Nat.Partition n) :
    μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) | Finpartition.toNatPartition P = p} =
      ∑ P ∈ Finset.univ with Finpartition.toNatPartition P = p, μ.real {P} := by
  have hcoe : ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      Finpartition.toNatPartition P = p : Finset _) :
      Set (Finpartition (Finset.univ : Finset (Fin n)))) =
        {P | Finpartition.toNatPartition P = p} := by
    ext P; simp
  rw [← hcoe, sum_measureReal_singleton]

/-- Fiber mass formula `(Nat.Partition.setPartitionCount p : ℝ) * finPartitionEPPF μ p =
μ.real {P | Finpartition.toNatPartition P = p}`. -/
theorem setPartitionCount_mul_finPartitionEPPF {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) (p : Nat.Partition n) :
    (Nat.Partition.setPartitionCount p : ℝ) * finPartitionEPPF μ p =
      μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) |
        Finpartition.toNatPartition P = p} := by
  rw [finPartitionEPPF_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.Partition.setPartitionCount_pos p).ne')]

/-- Under exchangeability on a finite measure space, the singleton probability `μ.real {P}`
equals `finPartitionEPPF μ (Finpartition.toNatPartition P)`. -/
theorem measureReal_singleton_eq_finPartitionEPPF {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))} [IsFiniteMeasure μ]
    (hμ : IsExchangeableFinPartition n μ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    μ.real {P} = finPartitionEPPF μ (Finpartition.toNatPartition P) := by
  have hsum : μ.real {Q : Finpartition (Finset.univ : Finset (Fin n)) |
      Finpartition.toNatPartition Q = Finpartition.toNatPartition P} =
      (Nat.Partition.setPartitionCount (Finpartition.toNatPartition P) : ℝ) * μ.real {P} := by
    rw [measureReal_toNatPartition_eq_sum]
    have hconst : ∀ Q ∈ Finset.univ.filter
        (fun Q : Finpartition (Finset.univ : Finset (Fin n)) ↦
          Finpartition.toNatPartition Q = Finpartition.toNatPartition P),
        μ.real {Q} = μ.real {P} := fun Q hQ ↦
      hμ.measureReal_singleton_eq_of_toNatPartition_eq (Finset.mem_filter.mp hQ).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finpartition.card_filter_toNatPartition_eq]
  rw [finPartitionEPPF_def, hsum, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Nat.Partition.setPartitionCount_pos _).ne')]

/-- Total probability mass normalization: `∑ λ, C(λ) * finPartitionEPPF μ λ = 1` for every
probability measure `μ`. -/
theorem sum_setPartitionCount_mul_finPartitionEPPF {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) [IsProbabilityMeasure μ] :
    ∑ p : Nat.Partition n, (Nat.Partition.setPartitionCount p : ℝ) * finPartitionEPPF μ p = 1 := by
  simp_rw [setPartitionCount_mul_finPartitionEPPF, measureReal_toNatPartition_eq_sum]
  rw [Finset.sum_fiberwise Finset.univ Finpartition.toNatPartition fun P ↦ μ.real {P},
    sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Cluster-count mass formula: for any finite measure `μ` and any `k : ℕ`,
`μ.real {P | #P.parts = k} = ∑ λ with λ.parts.card = k, C(λ) * finPartitionEPPF μ λ`. -/
theorem measureReal_card_parts_eq_sum_finPartitionEPPF {n : ℕ}
    (μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real {P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts = k} =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.parts.card = k),
        (Nat.Partition.setPartitionCount p : ℝ) * finPartitionEPPF μ p := by
  simp_rw [setPartitionCount_mul_finPartitionEPPF, measureReal_toNatPartition_eq_sum]
  let S := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ #P.parts = k
  let T := Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.card = k
  have hcongr : ∀ p ∈ T, (∑ P ∈ Finset.univ with Finpartition.toNatPartition P = p, μ.real {P}) =
      ∑ P ∈ S with Finpartition.toNatPartition P = p, μ.real {P} := fun p hp ↦ by
    congr 1; ext P; have hp' : p.parts.card = k := (Finset.mem_filter.mp hp).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hP ↦ ⟨by rw [← Finpartition.card_parts_toNatPartition, hP, hp'], hP⟩, fun h ↦ h.2⟩
  have hfib : ∑ p ∈ T, ∑ P ∈ S with Finpartition.toNatPartition P = p, μ.real {P} =
      ∑ P ∈ S, μ.real {P} :=
    Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := Finpartition.toNatPartition)
      (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finpartition.card_parts_toNatPartition]; exact (Finset.mem_filter.mp hP).2⟩) _
  have hcoe : (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) = {P | #P.parts = k} := by
    ext P; simp [S]
  rw [Finset.sum_congr rfl hcongr, hfib, sum_measureReal_singleton, hcoe]

/-- **EPPF consistency relation**: if `μ` is an exchangeable finite measure on
`Finpartition (Finset.univ : Finset (Fin (n + 1)))` and
`ν := μ.map (Finpartition.restrictFinLE (Nat.le_succ n))` is its restriction to `Fin n`, then
for every `p : Nat.Partition n`,
`finPartitionEPPF ν p = finPartitionEPPF μ (Nat.Partition.insertOne p) + (p.parts.map fun j ↦
finPartitionEPPF μ (Nat.Partition.succPart p j)).sum`. -/
theorem eppf_consistency {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin (n + 1))))} [IsFiniteMeasure μ]
    (hμ : IsExchangeableFinPartition (n + 1) μ) (p : Nat.Partition n) :
    finPartitionEPPF (μ.map (Finpartition.restrictFinLE (Nat.le_succ n))) p =
      finPartitionEPPF μ (Nat.Partition.insertOne p) +
        (p.parts.map fun j ↦ finPartitionEPPF μ (Nat.Partition.succPart p j)).sum := by
  obtain ⟨P, rfl⟩ := Finpartition.exists_toNatPartition_eq p
  let ν := μ.map (Finpartition.restrictFinLE (Nat.le_succ n))
  have hν_eppf : finPartitionEPPF ν (Finpartition.toNatPartition P) = ν.real {P} :=
    (measureReal_singleton_eq_finPartitionEPPF hμ.restrictFinLE_succ P).symm
  have hpre : ((Finpartition.restrictFinLE (Nat.le_succ n) ⁻¹' {P} :
      Set (Finpartition (Finset.univ : Finset (Fin (n + 1)))))) =
      ((insert (Finpartition.extendFinSuccSingleton P)
        (Finset.univ.image (Finpartition.adjoinFinLast P)) : Finset _) :
        Set (Finpartition (Finset.univ : Finset (Fin (n + 1))))) := by
    ext Q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hQ ↦ (Finpartition.eq_extend_or_adjoin_of_restrictFinLE_succ hQ).imp id
      (Exists.imp fun _ h ↦ h.symm), ?_⟩
    rintro (rfl | ⟨C, rfl⟩)
    exacts [Finpartition.restrictFinLE_extendFinSuccSingleton P,
      Finpartition.restrictFinLE_adjoinFinLast P C]
  have hnotMem : Finpartition.extendFinSuccSingleton P ∉
      Finset.univ.image (Finpartition.adjoinFinLast P) := by
    rw [Finset.mem_image]; rintro ⟨C, _, hC⟩
    exact Finpartition.extendFinSuccSingleton_ne_adjoinFinLast P C hC.symm
  dsimp only [ν] at hν_eppf
  rw [hν_eppf, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
    ← sum_measureReal_singleton, Finset.sum_insert hnotMem,
    Finset.sum_image fun C₁ _ C₂ _ h ↦ Finpartition.adjoinFinLast_injective P h,
    measureReal_singleton_eq_finPartitionEPPF hμ (Finpartition.extendFinSuccSingleton P),
    Finpartition.toNatPartition_extendFinSuccSingleton]
  congr 1
  have hterm : ∀ C : P.parts, μ.real {Finpartition.adjoinFinLast P C} =
      finPartitionEPPF μ (Nat.Partition.succPart (Finpartition.toNatPartition P) (#C.val)) :=
    fun C ↦ by
      rw [measureReal_singleton_eq_finPartitionEPPF hμ, Finpartition.toNatPartition_adjoinFinLast]
  rw [Finset.sum_congr rfl fun C _ ↦ hterm C, Finset.sum_coe_sort P.parts
    fun C ↦ finPartitionEPPF μ (Nat.Partition.succPart (Finpartition.toNatPartition P) (#C)),
    Finset.sum_eq_multiset_sum, Finpartition.parts_toNatPartition, Multiset.map_map]; rfl

/-- Converse reconstruction: given any function `p : Nat.Partition n → ℝ`, construct the measure on
`Finpartition (Finset.univ : Finset (Fin n))` assigning weight
`ENNReal.ofReal (p (Finpartition.toNatPartition P))` to each finite set partition `P`. -/
noncomputable def finPartitionMeasureOfEPPF {n : ℕ} (p : Nat.Partition n → ℝ) :
    Measure (Finpartition (Finset.univ : Finset (Fin n))) :=
  Measure.sum fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
    ENNReal.ofReal (p (Finpartition.toNatPartition P)) • Measure.dirac P

/-- Unfolding formula for `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF`. -/
theorem finPartitionMeasureOfEPPF_def {n : ℕ} (p : Nat.Partition n → ℝ) :
    finPartitionMeasureOfEPPF p =
      Measure.sum fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        ENNReal.ofReal (p (Finpartition.toNatPartition P)) • Measure.dirac P := by rfl

/-- Singleton mass of `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF`. -/
@[simp] theorem finPartitionMeasureOfEPPF_singleton {n : ℕ} (p : Nat.Partition n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finPartitionMeasureOfEPPF p {P} = ENNReal.ofReal (p (Finpartition.toNatPartition P)) :=
  Measure.sum_smul_dirac_singleton

private lemma finPartitionMeasureOfEPPF_univ {n : ℕ} (p : Nat.Partition n → ℝ) :
    finPartitionMeasureOfEPPF p Set.univ =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        ENNReal.ofReal (p (Finpartition.toNatPartition P)) := by
  rw [finPartitionMeasureOfEPPF_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]

/-- `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF p` is always a finite measure. -/
instance isFiniteMeasure_finPartitionMeasureOfEPPF {n : ℕ} (p : Nat.Partition n → ℝ) :
    IsFiniteMeasure (finPartitionMeasureOfEPPF p) := ⟨by
  rw [finPartitionMeasureOfEPPF_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- Every measure constructed by `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF` is
exchangeable. -/
theorem isExchangeableFinPartition_finPartitionMeasureOfEPPF {n : ℕ} (p : Nat.Partition n → ℝ) :
    IsExchangeableFinPartition n (finPartitionMeasureOfEPPF p) := by
  rw [isExchangeableFinPartition_iff_forall_toNatPartition_eq]; intro P Q h
  rw [finPartitionMeasureOfEPPF_singleton, finPartitionMeasureOfEPPF_singleton, h]

/-- If `p : Nat.Partition n → ℝ` is nonnegative and satisfies `∑ λ, C(λ) * p λ = 1`, then
`PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF p` is a probability measure. -/
theorem isProbabilityMeasure_finPartitionMeasureOfEPPF {n : ℕ} {p : Nat.Partition n → ℝ}
    (hp0 : ∀ q : Nat.Partition n, 0 ≤ p q)
    (hp1 : ∑ q : Nat.Partition n, (Nat.Partition.setPartitionCount q : ℝ) * p q = 1) :
    IsProbabilityMeasure (finPartitionMeasureOfEPPF p) := by
  refine ⟨?_⟩; rw [finPartitionMeasureOfEPPF_univ,
    ← Finset.sum_fiberwise Finset.univ Finpartition.toNatPartition
      fun P ↦ ENNReal.ofReal (p (Finpartition.toNatPartition P))]
  have hfib : ∀ q : Nat.Partition n,
      (∑ P ∈ Finset.univ with Finpartition.toNatPartition P = q,
        ENNReal.ofReal (p (Finpartition.toNatPartition P))) =
        ENNReal.ofReal ((Nat.Partition.setPartitionCount q : ℝ) * p q) := fun q ↦ by
    have hconst : ∀ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          Finpartition.toNatPartition P = q),
        ENNReal.ofReal (p (Finpartition.toNatPartition P)) = ENNReal.ofReal (p q) :=
      fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finpartition.card_filter_toNatPartition_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  simp_rw [hfib]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp0 q), hp1,
    ENNReal.ofReal_one]

/-- Recovery of the EPPF: if `0 ≤ p q`, then
`finPartitionEPPF (finPartitionMeasureOfEPPF p) q = p q`. -/
theorem finPartitionEPPF_finPartitionMeasureOfEPPF {n : ℕ} {p : Nat.Partition n → ℝ}
    (q : Nat.Partition n) (hp0 : 0 ≤ p q) :
    finPartitionEPPF (finPartitionMeasureOfEPPF p) q = p q := by
  rw [finPartitionEPPF_def, measureReal_toNatPartition_eq_sum]
  have hreal : ∀ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      Finpartition.toNatPartition P = q),
      (finPartitionMeasureOfEPPF p).real {P} = p q := fun P hP ↦ by
    rw [measureReal_def, finPartitionMeasureOfEPPF_singleton, (Finset.mem_filter.mp hP).2,
      ENNReal.toReal_ofReal hp0]
  rw [Finset.sum_congr rfl hreal, Finset.sum_const, nsmul_eq_mul,
    Finpartition.card_filter_toNatPartition_eq,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.Partition.setPartitionCount_pos q).ne')]

/-- Uniqueness of reconstruction: any finite exchangeable measure on
`Finpartition (Finset.univ : Finset (Fin n))` equals
`finPartitionMeasureOfEPPF (finPartitionEPPF μ)`. -/
theorem finPartitionMeasureOfEPPF_finPartitionEPPF {n : ℕ}
    {μ : Measure (Finpartition (Finset.univ : Finset (Fin n)))} [IsFiniteMeasure μ]
    (hμ : IsExchangeableFinPartition n μ) : finPartitionMeasureOfEPPF (finPartitionEPPF μ) = μ := by
  refine Measure.ext_of_singleton fun P ↦ ?_
  rw [finPartitionMeasureOfEPPF_singleton, ← measureReal_singleton_eq_finPartitionEPPF hμ P,
    ofReal_measureReal (measure_ne_top μ {P})]

end PaperLib.ProbabilityTheory

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin 3` and `Fin 4` -/

namespace PaperLib.ProbabilityTheory

open MeasureTheory
open scoped PaperLib.Finpartition

private def p3_21 : Nat.Partition 3 := _root_.Nat.Partition.ofSums 3 {2, 1} rfl

private def p4_31 : Nat.Partition 4 := _root_.Nat.Partition.ofSums 4 {3, 1} rfl

private def p4_22 : Nat.Partition 4 := _root_.Nat.Partition.ofSums 4 {2, 2} rfl

private def p4_211 : Nat.Partition 4 := _root_.Nat.Partition.ofSums 4 {2, 1, 1} rfl

private lemma p3_21_parts : p3_21.parts = {2, 1} := by simp [p3_21, Multiset.filter_eq_self]

private lemma p4_31_parts : p4_31.parts = {3, 1} := by simp [p4_31, Multiset.filter_eq_self]

private lemma p4_22_parts : p4_22.parts = {2, 2} := by simp [p4_22, Multiset.filter_eq_self]

private lemma p4_211_parts : p4_211.parts = {2, 1, 1} := by simp [p4_211, Multiset.filter_eq_self]

private lemma setPartitionCount_ofSums_eq {n : ℕ} (l : Multiset ℕ) (hl : l.sum = n)
    (hpos : ∀ x ∈ l, x ≠ 0) :
    Nat.Partition.setPartitionCount (_root_.Nat.Partition.ofSums n l hl) =
      n.factorial / ∏ j ∈ l.toFinset, j.factorial ^ l.count j * (l.count j).factorial := by
  rw [Nat.Partition.setPartitionCount_def, Nat.Partition.partMultiplicity_def,
    _root_.Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr hpos]

private lemma card_filter_ofSums_eq {n : ℕ} (l : Multiset ℕ) (hl : l.sum = n)
    (hpos : ∀ x ∈ l, x ≠ 0) :
    #{P : Finpartition (Finset.univ : Finset (Fin n)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums n l hl} =
      n.factorial / ∏ j ∈ l.toFinset, j.factorial ^ l.count j * (l.count j).factorial := by
  rw [Finpartition.card_filter_toNatPartition_eq, setPartitionCount_ofSums_eq l hl hpos]

private theorem finiteEPPF_count_witness_three_four :
    #{P : Finpartition (Finset.univ : Finset (Fin 3)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.indiscrete 3} = 1 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 3)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 3 {2, 1} rfl} = 3 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 3)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 3 {1, 1, 1} rfl} = 1 ∧
      ∑ p : Nat.Partition 3, Nat.Partition.setPartitionCount p = 5 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.indiscrete 4} = 1 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 4 {3, 1} rfl} = 4 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 4 {2, 2} rfl} = 3 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 4 {2, 1, 1} rfl} = 6 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
        Finpartition.toNatPartition P = _root_.Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl} = 1 ∧
      ∑ p : Nat.Partition 4, Nat.Partition.setPartitionCount p = 15 := by
  have hb3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hb4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hb3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finpartition.card_filter_toNatPartition_eq, Nat.Partition.setPartitionCount_def,
      Nat.Partition.partMultiplicity_def, _root_.Nat.Partition.indiscrete_parts (by decide)]; decide
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (Nat.Partition.sum_setPartitionCount 3).trans hb3
  · rw [Finpartition.card_filter_toNatPartition_eq, Nat.Partition.setPartitionCount_def,
      Nat.Partition.partMultiplicity_def, _root_.Nat.Partition.indiscrete_parts (by decide)]; decide
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (card_filter_ofSums_eq _ _ (by decide)).trans (by decide)
  · exact (Nat.Partition.sum_setPartitionCount 4).trans hb4

private def fin3PairPartition : Finpartition (Finset.univ : Finset (Fin 3)) where
  parts := {{0, 1}, {2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      first | exact absurd rfl hAB | decide
  sup_parts := by decide
  bot_notMem := by decide

private lemma fin3PairPartition_parts : fin3PairPartition.parts = {{0, 1}, {2}} := rfl

private lemma fin3PairPartition_perm_ne :
    fin3PairPartition ≠ Finpartition.perm (Equiv.swap 1 2) fin3PairPartition := by
  intro h
  have hmem : ({0, 1} : Finset (Fin 3)) ∈
      (Finpartition.perm (Equiv.swap 1 2) fin3PairPartition).parts := by
    rw [← h, fin3PairPartition_parts]; decide
  rw [Finpartition.parts_perm, Finset.mem_map] at hmem
  rcases hmem with ⟨C, hC, hCeq⟩; rw [fin3PairPartition_parts] at hC
  fin_cases hC <;> revert hCeq <;> decide

private theorem finiteEPPF_consistency_and_sharpness_witness :
    (∃ μ : Measure (Finpartition (Finset.univ : Finset (Fin 4))),
        IsProbabilityMeasure μ ∧ IsExchangeableFinPartition 4 μ ∧
          IsExchangeableFinPartition 3 (μ.map (Finpartition.restrictFinLE (Nat.le_succ 3))) ∧
          finPartitionEPPF (μ.map (Finpartition.restrictFinLE (Nat.le_succ 3)))
            (_root_.Nat.Partition.ofSums 3 {2, 1} rfl) = 7 / 24 ∧
          (μ.map (Finpartition.restrictFinLE (Nat.le_succ 3))).real
            {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 7 / 8) ∧
      (∃ (μ₀ : Measure (Finpartition (Finset.univ : Finset (Fin 3))))
          (P₀ Q₀ : Finpartition (Finset.univ : Finset (Fin 3))),
        IsProbabilityMeasure μ₀ ∧ ¬ IsExchangeableFinPartition 3 μ₀ ∧
          Finpartition.toNatPartition P₀ = Finpartition.toNatPartition Q₀ ∧
          μ₀.real {Q₀} ≠ finPartitionEPPF μ₀ (Finpartition.toNatPartition Q₀)) := by
  classical
  have hc22 : Nat.Partition.setPartitionCount p4_22 = 3 :=
    (setPartitionCount_ofSums_eq _ _ (by decide)).trans (by decide)
  have hc31 : Nat.Partition.setPartitionCount p4_31 = 4 :=
    (setPartitionCount_ofSums_eq _ _ (by decide)).trans (by decide)
  have hc21 : Nat.Partition.setPartitionCount p3_21 = 3 :=
    (setPartitionCount_ofSums_eq _ _ (by decide)).trans (by decide)
  have hne : p4_22 ≠ p4_31 := fun h ↦ by
    have := congrArg (fun q : Nat.Partition 4 ↦ q.parts.count 2) h
    simp [p4_22_parts, p4_31_parts] at this
  let p : Nat.Partition 4 → ℝ := fun q ↦
    if q = p4_22 then 1 / 6 else if q = p4_31 then 1 / 8 else 0
  have hp0 : ∀ q : Nat.Partition 4, 0 ≤ p q := fun q ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∑ q : Nat.Partition 4, (Nat.Partition.setPartitionCount q : ℝ) * p q = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ {p4_22, p4_31}) (fun q _ hnotin ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin
      simp [p, hnotin.1, hnotin.2]), Finset.sum_pair hne]
    simp only [p, ite_true, hne.symm, ite_false, hc22, hc31]; norm_num
  let μ := finPartitionMeasureOfEPPF p
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_finPartitionMeasureOfEPPF hp0 hp1
  have hexch : IsExchangeableFinPartition 4 μ :=
    isExchangeableFinPartition_finPartitionMeasureOfEPPF p
  let ν := μ.map (Finpartition.restrictFinLE (Nat.le_succ 3))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have heppf21 : finPartitionEPPF ν p3_21 = 7 / 24 := by
    rw [eppf_consistency hexch p3_21]
    have hins : Nat.Partition.insertOne p3_21 = p4_211 := _root_.Nat.Partition.ext (by
      rw [Nat.Partition.parts_insertOne, p3_21_parts, p4_211_parts]
      exact Multiset.cons_swap 1 2 {1})
    have hs2 : Nat.Partition.succPart p3_21 2 = p4_31 := _root_.Nat.Partition.ext (by
      rw [Nat.Partition.parts_succPart_of_mem (by rw [p3_21_parts]; simp),
        p3_21_parts, p4_31_parts]; rfl)
    have hs1 : Nat.Partition.succPart p3_21 1 = p4_22 := _root_.Nat.Partition.ext (by
      rw [Nat.Partition.parts_succPart_of_mem (by rw [p3_21_parts]; simp),
        p3_21_parts, p4_22_parts]; simp)
    have hmap_sum :
        (p3_21.parts.map fun j ↦ finPartitionEPPF μ (Nat.Partition.succPart p3_21 j)).sum =
          finPartitionEPPF μ p4_31 + finPartitionEPPF μ p4_22 := by
      rw [p3_21_parts, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, hs2, hs1]
    have h211_ne22 : p4_211 ≠ p4_22 := fun h ↦ by
      have := congrArg (fun q : Nat.Partition 4 ↦ q.parts.count 1) h
      simp [p4_211_parts, p4_22_parts] at this
    have h211_ne31 : p4_211 ≠ p4_31 := fun h ↦ by
      have := congrArg (fun q : Nat.Partition 4 ↦ q.parts.count 2) h
      simp [p4_211_parts, p4_31_parts] at this
    rw [hins, hmap_sum, finPartitionEPPF_finPartitionMeasureOfEPPF p4_211 (hp0 p4_211),
      finPartitionEPPF_finPartitionMeasureOfEPPF p4_31 (hp0 p4_31),
      finPartitionEPPF_finPartitionMeasureOfEPPF p4_22 (hp0 p4_22)]
    simp only [p, ite_true, h211_ne22, h211_ne31, hne.symm, ite_false]; norm_num
  have hcards :
      ν.real {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 7 / 8 := by
    rw [measureReal_card_parts_eq_sum_finPartitionEPPF ν 2]
    have hfilt2 : (Finset.univ.filter fun q : Nat.Partition 3 ↦ q.parts.card = 2) = {p3_21} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcard; obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
        have ha : 0 < a := q.parts_pos (hab ▸ Multiset.mem_cons_self a _)
        have hb : 0 < b :=
          q.parts_pos (hab ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
        have hsum := q.parts_sum
        rw [hab, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        refine _root_.Nat.Partition.ext ?_; rw [p3_21_parts, hab]
        rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, Multiset.cons_swap 1 2 0]
      · rintro rfl; rw [p3_21_parts]; decide
    rw [hfilt2, Finset.sum_singleton, hc21, heppf21]; norm_num
  refine ⟨⟨μ, hprob, hexch, hexch.restrictFinLE_succ, heppf21, hcards⟩, ?_⟩
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let P₀ := fin3PairPartition
  let Q₀ := Finpartition.perm σ₀ P₀
  have hP₀_type : Finpartition.toNatPartition P₀ = p3_21 := by
    refine _root_.Nat.Partition.ext ?_
    rw [Finpartition.parts_toNatPartition, fin3PairPartition_parts, p3_21_parts]
    have hne012 : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide
    rw [Finset.insert_val_of_notMem (by simp [hne012])]; decide
  let μ₀ : Measure (Finpartition (Finset.univ : Finset (Fin 3))) := Measure.dirac P₀
  have hP₀_notMem : P₀ ∉ ({Q₀} : Set (Finpartition (Finset.univ : Finset (Fin 3)))) :=
    fun h ↦ fin3PairPartition_perm_ne h
  have hnot_exch : ¬ IsExchangeableFinPartition 3 μ₀ := fun hex ↦ by
    have hsing := hex.measure_singleton_perm σ₀ P₀
    have hdir₁ : μ₀ {Q₀} = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hP₀_notMem]
    have hdir₂ : μ₀ {P₀} = 1 := by simp [μ₀]
    change μ₀ {Q₀} = μ₀ {P₀} at hsing; rw [hdir₁, hdir₂] at hsing; exact zero_ne_one hsing
  have hQ₀_type : Finpartition.toNatPartition P₀ = Finpartition.toNatPartition Q₀ :=
    (Finpartition.toNatPartition_perm σ₀ P₀).symm
  have hμ₀_Q₀ : μ₀.real {Q₀} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem hP₀_notMem, ENNReal.toReal_zero]
  have heppf_Q₀ : finPartitionEPPF μ₀ (Finpartition.toNatPartition Q₀) = 1 / 3 := by
    rw [finPartitionEPPF_def, ← hQ₀_type, hP₀_type, hc21, measureReal_def,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem]
    · simp
    · exact hP₀_type
  refine ⟨μ₀, P₀, Q₀, inferInstance, hnot_exch, hQ₀_type, ?_⟩
  rw [hμ₀_Q₀, heppf_Q₀]; norm_num

end PaperLib.ProbabilityTheory
