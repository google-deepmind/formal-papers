module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coarsening, Two-Block Merging, and Kernel Partitions

Refinement and strict-coarsening characterizations for finite partitions (`Finpartition`) in
bounded-below modular lattices and finite sets, the elementary two-block merge operation
`Finpartition.mergeParts`, and kernel partitions `Finpartition.ker` of finite index tuples together
with block-representative extraction `Finpartition.partRep`, the block-constant equivalence
`Finpartition.constOnPartsEquiv`, and fiberwise sum-product factorizations.

## Main declarations

- `Finpartition.lt_top_of_two_le_card_parts`, `Finpartition.lt_top_iff_two_le_card_parts`:
  characterization `P < ⊤ ↔ 2 ≤ #P.parts` on any lattice with `⊥`.
- `Finpartition.card_parts_lt_of_lt`: strict coarsening `P < Q` strictly decreases `#Q.parts` in
  any modular lattice with `⊥`.
- `Finpartition.le_iff_sup_filter_eq`, `Finpartition.le_iff_eq_biUnion`: characterization of
  refinement `P ≤ Q` via partwise suprema in modular lattices and partwise unions on finsets.
- `Finpartition.bot_lt_of_card_parts_lt`, `Finpartition.bot_lt_iff_card_parts_lt`:
  characterization `⊥ < Q ↔ #Q.parts < #s` on finsets.
- `Finpartition.sup_insert_sup_erase_erase`, `Finpartition.bot_notMem_insert_sup_erase_erase`,
  `Finpartition.supIndep_insert_sup_erase_erase`, `Finpartition.mergeParts`,
  `Finpartition.mergeParts_def`, `Finpartition.parts_mergeParts`, `Finpartition.mergeParts_self`,
  `Finpartition.mergeParts_comm`: coarsening of `Q` obtained by merging two parts `I, J ∈ Q.parts`
  into `I ⊔ J`.
- `Finpartition.le_mergeParts`, `Finpartition.card_parts_mergeParts_add_one`,
  `Finpartition.lt_mergeParts`, `Finpartition.exists_lt_mergeParts_fin_three`,
  `Finpartition.nontrivial_fin_three`: refinement, part-count decrement, strict coarsening for
  distinct blocks, and nontrivial `Fin 3` separation witnesses.
- `Finpartition.partRep`, `Finpartition.partRep_def`, `Finpartition.partRep_mem`,
  `Finpartition.part_partRep`: chosen element of a block `B ∈ P.parts`.
- `Finpartition.ker`, `Finpartition.ker_def`, `Finpartition.mem_part_ker_iff`,
  `Finpartition.part_ker_eq_filter`, `Finpartition.mem_parts_ker_iff`,
  `Finpartition.eq_of_mem_parts_ker`, `Finpartition.mem_of_mem_parts_ker_iff`,
  `Finpartition.ne_of_mem_parts_ker_of_ne`: kernel partition of `univ` induced by `s : ι → α`.
- `Finpartition.le_ker_iff`, `Finpartition.apply_eq_apply_partRep_of_le_ker`,
  `Finpartition.le_ker_comp_part`, `Finpartition.constOnPartsEquiv`,
  `Finpartition.constOnPartsEquiv_apply`, `Finpartition.constOnPartsEquiv_symm_apply`:
  refinement characterization `P ≤ ker s` and equivalence
  `{s : ι → α // P ≤ ker s} ≃ (P.parts → α)`.
- `Finpartition.sum_fiberwise_ker`, `Finpartition.sum_univ_ker`,
  `Finpartition.sum_prod_of_le_ker_eq_prod_sum`, `Finpartition.sum_prod_of_ker_eq_le_prod_sum`:
  fiberwise decompositions and sum-product factorizations over kernel partitions.
- `Finpartition.exists_lt_ker_lt_top_fin_three`, `Finpartition.exists_not_le_ker_fin_three`:
  positive and negative kernel-partition refinement witnesses on `Fin 3`.
-/

public section

open Finset

namespace Finpartition

section Indiscrete

variable {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]

/-- Every finite partition `P` of `a` in a lattice with `⊥` having at least two parts is strictly
finer than the indiscrete partition `⊤`. -/
theorem lt_top_of_two_le_card_parts (P : Finpartition a) (hP : 2 ≤ #P.parts) : P < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hle : #P.parts ≤ 1 := by
    rw [heq]
    exact (card_le_card (parts_top_subset a)).trans_eq (card_singleton a)
  omega

/-- A finite partition `P` of `a` in a lattice with `⊥` is strictly finer than `⊤` if and only if
`P` has at least two parts. -/
theorem lt_top_iff_two_le_card_parts {P : Finpartition a} : P < ⊤ ↔ 2 ≤ #P.parts := by
  refine ⟨fun hlt ↦ ?_, P.lt_top_of_two_le_card_parts⟩
  by_contra hlt2
  obtain h0 | h1 : #P.parts = 0 ∨ #P.parts = 1 := by omega
  · obtain rfl : a = ⊥ := parts_eq_empty_iff.mp (card_eq_zero.mp h0)
    exact hlt.ne (Subsingleton.elim P ⊤)
  · have ha : a ≠ ⊥ := by
      rintro rfl
      simp [parts_eq_empty_iff.mpr rfl] at h1
    exact hlt.ne ((card_parts_eq_one_iff ha).mp h1)

end Indiscrete

section ModularStrictCoarsening

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a : α}

/-- In a modular lattice with `⊥`, if `Q` is strictly coarser than `P` (`P < Q`), then `Q` has
strictly fewer parts than `P`. -/
theorem card_parts_lt_of_lt {P Q : Finpartition a} (hPQ : P < Q) :
    #Q.parts < #P.parts := by
  classical
  refine lt_of_le_of_ne (card_mono hPQ.le) fun hcard ↦ hPQ.ne ?_
  have hex : ∀ C : Q.parts, ∃ B ∈ P.parts, B ≤ C.val := fun C ↦ exists_le_of_le hPQ.le C.property
  choose f hf_mem hf_le using hex
  have hinj : Set.InjOn f Q.parts.attach := fun C₁ _ C₂ _ heq ↦
    Subtype.ext (Q.disjoint.elim C₁.property C₂.property fun hdisj ↦
      P.ne_bot (hf_mem C₁) (disjoint_self.1 (hdisj.mono (hf_le C₁) (heq.le.trans (hf_le C₂)))))
  have himg : Q.parts.attach.image f = P.parts :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun C _ ↦ hf_mem C)
      (by rw [card_image_of_injOn hinj, card_attach, hcard])
  refine le_antisymm hPQ.le fun C hC ↦ ⟨f ⟨C, hC⟩, hf_mem ⟨C, hC⟩, ?_⟩
  have hsup : P.parts.sup id ≤ f ⟨C, hC⟩ ⊔ (Q.parts.erase C).sup id := by
    rw [← himg, sup_image]
    refine Finset.sup_le fun C' _ ↦ ?_
    rcases eq_or_ne C' ⟨C, hC⟩ with rfl | hne
    · exact le_sup_left
    · exact (hf_le C').trans (le_sup_right.trans'
        (le_sup (f := id) (mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne, C'.property⟩)))
  rw [P.sup_parts] at hsup
  have hdisj : Disjoint C ((Q.parts.erase C).sup id) :=
    Q.supIndep (erase_subset _ _) hC (notMem_erase _ _)
  exact (eq_of_le_of_inf_le_of_le_sup (hf_le ⟨C, hC⟩)
    (hdisj.le_bot.trans bot_le) ((Q.le hC).trans hsup)).ge

end ModularStrictCoarsening

section ModularRefinement

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableLE α] {a : α}

/-- In a modular lattice with `⊥` and decidable order, `P` refines `Q` (`P ≤ Q`) if and only if
every part `C ∈ Q.parts` equals the supremum of the parts of `P` bounded above by `C`. -/
theorem le_iff_sup_filter_eq {P Q : Finpartition a} :
    P ≤ Q ↔ ∀ C ∈ Q.parts, (P.parts.filter (· ≤ C)).sup id = C := by
  classical
  constructor
  · intro hPQ C hC
    have hle : (P.parts.filter (· ≤ C)).sup id ≤ C :=
      Finset.sup_le fun B hB ↦ (mem_filter.mp hB).2
    have hsup_rest : (P.parts.filter (¬ · ≤ C)).sup id ≤ (Q.parts.erase C).sup id := by
      refine Finset.sup_le fun B hB ↦ ?_
      obtain ⟨hBm, hBnot⟩ := mem_filter.mp hB
      obtain ⟨C', hC', hBC'⟩ := hPQ hBm
      exact hBC'.trans (le_sup (f := id)
        (mem_erase.mpr ⟨fun heq ↦ hBnot (heq ▸ hBC'), hC'⟩))
    have hcov : C ≤ (P.parts.filter (· ≤ C)).sup id ⊔ (Q.parts.erase C).sup id := by
      calc C ≤ a := Q.le hC
        _ = P.parts.sup id := P.sup_parts.symm
        _ = (P.parts.filter (· ≤ C) ∪ P.parts.filter (¬ · ≤ C)).sup id := by
            rw [filter_union_filter_not_eq]
        _ = (P.parts.filter (· ≤ C)).sup id ⊔ (P.parts.filter (¬ · ≤ C)).sup id := sup_union
        _ ≤ (P.parts.filter (· ≤ C)).sup id ⊔ (Q.parts.erase C).sup id :=
            sup_le_sup_left hsup_rest _
    have hdisj : Disjoint C ((Q.parts.erase C).sup id) :=
      Q.supIndep (erase_subset _ _) hC (notMem_erase _ _)
    exact eq_of_le_of_inf_le_of_le_sup hle (hdisj.le_bot.trans bot_le) hcov
  · intro h B hB
    by_contra hnot
    push Not at hnot
    have hdisj : Disjoint B (Q.parts.sup id) := by
      have heq : Q.parts.sup id = Q.parts.sup (fun C ↦ (P.parts.filter (· ≤ C)).sup id) :=
        sup_congr rfl fun C hC ↦ (h C hC).symm
      rw [heq, ← sup_biUnion]
      refine P.supIndep (biUnion_subset.mpr fun C _ ↦ filter_subset _ _) hB ?_
      rw [mem_biUnion]
      rintro ⟨C, hC, hBf⟩
      exact hnot C hC (mem_filter.mp hBf).2
    rw [Q.sup_parts] at hdisj
    exact P.ne_bot hB (hdisj.eq_bot_of_le (P.le hB))

end ModularRefinement

section FinsetCoarsening

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- For finite partitions `P` and `Q` of a finset `s`, `P` refines `Q` (`P ≤ Q`) if and only if
every block `C ∈ Q.parts` equals the union of the blocks of `P` contained in `C`. -/
theorem le_iff_eq_biUnion {P Q : Finpartition s} :
    P ≤ Q ↔ ∀ C ∈ Q.parts, (P.parts.filter (· ⊆ C)).biUnion id = C := by
  simpa only [sup_eq_biUnion] using (le_iff_sup_filter_eq (P := P) (Q := Q))

/-- Every finite partition `Q` of a finset `s` with strictly fewer than `#s` blocks is strictly
coarser than the discrete singleton partition `⊥`. -/
theorem bot_lt_of_card_parts_lt (Q : Finpartition s) (hQ : #Q.parts < #s) : ⊥ < Q := by
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  have hbot : #(⊥ : Finpartition s).parts = #s := card_bot s
  rw [heq] at hbot
  omega

/-- A finite partition `Q` of a finset `s` is strictly coarser than the discrete singleton
partition `⊥` if and only if `#Q.parts < #s`. -/
theorem bot_lt_iff_card_parts_lt {Q : Finpartition s} : ⊥ < Q ↔ #Q.parts < #s :=
  ⟨fun hlt ↦ (card_parts_lt_of_lt hlt).trans_eq (card_bot s), Q.bot_lt_of_card_parts_lt⟩

end FinsetCoarsening

section TwoBlockMergeHelpers

variable {α : Type*} [Lattice α] [OrderBot α] [DecidableEq α] {a : α}

/-- Replacing two parts `I, J ∈ Q.parts` of a finite partition `Q` of `a` by `I ⊔ J` preserves the
supremum `a` of the parts. -/
theorem sup_insert_sup_erase_erase (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    (insert (I ⊔ J) ((Q.parts.erase I).erase J)).sup id = a := by
  refine Eq.trans ?_ Q.sup_parts
  rw [sup_insert, id_eq]
  refine le_antisymm (sup_le (sup_le (le_sup (f := id) hI) (le_sup (f := id) hJ))
    (sup_mono ((erase_subset _ _).trans (erase_subset _ _)))) (Finset.sup_le fun K hK ↦ ?_)
  rcases eq_or_ne K I with rfl | hKI
  · exact le_sup_left.trans le_sup_left
  · rcases eq_or_ne K J with rfl | hKJ
    · exact le_sup_right.trans le_sup_left
    · exact (le_sup (f := id) (mem_erase.mpr ⟨hKJ, mem_erase.mpr ⟨hKI, hK⟩⟩)).trans le_sup_right

/-- For any `I ∈ Q.parts` and any element `J : α`, adjoining `I ⊔ J` to
`(Q.parts.erase I).erase J` does not introduce `⊥` as a part. -/
theorem bot_notMem_insert_sup_erase_erase (Q : Finpartition a) {I J : α} (hI : I ∈ Q.parts) :
    ⊥ ∉ insert (I ⊔ J) ((Q.parts.erase I).erase J) := by
  rw [mem_insert, not_or]
  exact ⟨(ne_bot_of_le_ne_bot (Q.ne_bot hI) le_sup_left).symm,
    fun h ↦ Q.bot_notMem (mem_of_mem_erase (mem_of_mem_erase h))⟩

end TwoBlockMergeHelpers

section TwoBlockMerge

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α] {a : α}

/-- In a modular lattice with `⊥`, replacing two parts `I, J ∈ Q.parts` of `Q` by `I ⊔ J`
preserves supremum independence. -/
theorem supIndep_insert_sup_erase_erase (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    (insert (I ⊔ J) ((Q.parts.erase I).erase J)).SupIndep id := by
  refine (Q.supIndep.subset ((erase_subset _ _).trans (erase_subset _ _))).insert ?_
  have hI_disj : Disjoint I (((Q.parts.erase I).erase J).sup id) :=
    Q.supIndep ((erase_subset _ _).trans (erase_subset _ _)) hI
      fun h ↦ notMem_erase I Q.parts (mem_of_mem_erase h)
  rcases eq_or_ne I J with rfl | hIJ
  · simpa only [sup_idem, id_eq] using hI_disj
  · have hsub : insert I ((Q.parts.erase I).erase J) ⊆ Q.parts :=
      insert_subset hI ((erase_subset _ _).trans (erase_subset _ _))
    have hJ_notMem : J ∉ insert I ((Q.parts.erase I).erase J) := fun h ↦
      (mem_insert.mp h).elim hIJ.symm (notMem_erase _ _)
    have hJ_disj : Disjoint J (I ⊔ ((Q.parts.erase I).erase J).sup id) := by
      simpa only [sup_insert, id_eq] using Q.supIndep hsub hJ hJ_notMem
    simpa only [sup_comm, id_eq] using
      hI_disj.disjoint_sup_left_of_disjoint_sup_right hJ_disj

/-- Coarsened finite partition of `a` in a modular lattice with `⊥` obtained from `Q` by merging
two parts `I, J ∈ Q.parts` into their supremum `I ⊔ J` and leaving all remaining parts
unchanged. -/
def mergeParts (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) : Finpartition a where
  parts := insert (I ⊔ J) ((Q.parts.erase I).erase J)
  supIndep := Q.supIndep_insert_sup_erase_erase hI hJ
  sup_parts := Q.sup_insert_sup_erase_erase hI hJ
  bot_notMem := Q.bot_notMem_insert_sup_erase_erase hI

/-- Explicit constructor formula for `Finpartition.mergeParts`. -/
theorem mergeParts_def (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    Q.mergeParts hI hJ =
      ⟨insert (I ⊔ J) ((Q.parts.erase I).erase J),
        Q.supIndep_insert_sup_erase_erase hI hJ,
        Q.sup_insert_sup_erase_erase hI hJ,
        Q.bot_notMem_insert_sup_erase_erase hI⟩ := by
  rfl

/-- The parts of `Q.mergeParts hI hJ` are `insert (I ⊔ J) ((Q.parts.erase I).erase J)`. -/
@[simp, grind =]
theorem parts_mergeParts (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    (Q.mergeParts hI hJ).parts = insert (I ⊔ J) ((Q.parts.erase I).erase J) := by
  rfl

/-- Merging a part `I ∈ Q.parts` with itself returns `Q`. -/
@[simp, grind =]
theorem mergeParts_self (Q : Finpartition a) {I : α} (hI : I ∈ Q.parts) :
    Q.mergeParts hI hI = Q := by
  ext K
  simp only [parts_mergeParts, sup_idem, erase_idem, insert_erase hI]

/-- Two-block merging is symmetric in the two merged parts. -/
theorem mergeParts_comm (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    Q.mergeParts hI hJ = Q.mergeParts hJ hI := by
  ext K
  simp only [parts_mergeParts, sup_comm, erase_right_comm]

/-- Merging any two parts `I, J ∈ Q.parts` produces a coarsening of `Q`. -/
theorem le_mergeParts (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) :
    Q ≤ Q.mergeParts hI hJ := by
  intro K hK
  rw [parts_mergeParts]
  rcases eq_or_ne K I with rfl | hKI
  · exact ⟨K ⊔ J, mem_insert_self _ _, le_sup_left⟩
  · rcases eq_or_ne K J with rfl | hKJ
    · exact ⟨I ⊔ K, mem_insert_self _ _, le_sup_right⟩
    · exact ⟨K, mem_insert_of_mem (mem_erase.mpr ⟨hKJ, mem_erase.mpr ⟨hKI, hK⟩⟩), le_rfl⟩

/-- Merging two distinct parts `I ≠ J` of `Q` decreases the number of parts by `1`. -/
theorem card_parts_mergeParts_add_one (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) (hIJ : I ≠ J) :
    #(Q.mergeParts hI hJ).parts + 1 = #Q.parts := by
  have hnotMem : I ⊔ J ∉ (Q.parts.erase I).erase J := by
    rw [mem_erase, mem_erase]
    rintro ⟨-, hneI, hmem⟩
    exact Q.ne_bot hI (disjoint_self.mp ((Q.disjoint hI hmem hneI.symm).mono_right le_sup_left))
  rw [parts_mergeParts, card_insert_of_notMem hnotMem]
  have h1 := card_erase_add_one (mem_erase.mpr ⟨hIJ.symm, hJ⟩)
  have h2 := card_erase_add_one hI
  omega

/-- Merging two distinct parts `I ≠ J` of `Q` produces a strictly coarser partition. -/
theorem lt_mergeParts (Q : Finpartition a) {I J : α}
    (hI : I ∈ Q.parts) (hJ : J ∈ Q.parts) (hIJ : I ≠ J) :
    Q < Q.mergeParts hI hJ := by
  refine lt_of_le_of_ne (Q.le_mergeParts hI hJ) fun heq ↦ ?_
  have hcard := Q.card_parts_mergeParts_add_one hI hJ hIJ
  rw [← heq] at hcard
  omega

end TwoBlockMerge

/-- Concrete witness on `Fin 3` exhibiting two finite partitions `Q < Q'` obtained via two-block
merging whose part counts differ by `1`. -/
theorem exists_lt_mergeParts_fin_three :
    ∃ (Q Q' : Finpartition (univ : Finset (Fin 3))),
      Q < Q' ∧ #Q'.parts + 1 = #Q.parts := by
  let Q : Finpartition (univ : Finset (Fin 3)) := ⊥
  have h0 : ({0} : Finset (Fin 3)) ∈ Q.parts := mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩
  have h1 : ({1} : Finset (Fin 3)) ∈ Q.parts := mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩
  have hne : ({0} : Finset (Fin 3)) ≠ {1} := by decide
  exact ⟨Q, Q.mergeParts h0 h1, Q.lt_mergeParts h0 h1 hne,
    Q.card_parts_mergeParts_add_one h0 h1 hne⟩

/-- Non-vacuity witness showing that the type of finite partitions of `univ : Finset (Fin 3)` is
nontrivial. -/
theorem nontrivial_fin_three : Nontrivial (Finpartition (univ : Finset (Fin 3))) := by
  obtain ⟨Q, Q', hlt, -⟩ := exists_lt_mergeParts_fin_three
  exact ⟨⟨Q, Q', hlt.ne⟩⟩

section PartRep

variable {ι : Type*} [DecidableEq ι] {u : Finset ι}

/-- Chosen representative element of a block `B ∈ P.parts` of a finite partition `P`. -/
noncomputable def partRep (P : Finpartition u) {B : Finset ι} (hB : B ∈ P.parts) : ι :=
  (P.nonempty_of_mem_parts hB).choose

/-- Definitional formula for `Finpartition.partRep`. -/
theorem partRep_def (P : Finpartition u) {B : Finset ι} (hB : B ∈ P.parts) :
    P.partRep hB = (P.nonempty_of_mem_parts hB).choose := by
  rfl

/-- The chosen representative `P.partRep hB` belongs to `B`. -/
@[simp, grind .]
theorem partRep_mem (P : Finpartition u) {B : Finset ι} (hB : B ∈ P.parts) :
    P.partRep hB ∈ B :=
  (P.nonempty_of_mem_parts hB).choose_spec

/-- The block of `P` containing `P.partRep hB` is `B` itself. -/
@[simp, grind =]
theorem part_partRep (P : Finpartition u) {B : Finset ι} (hB : B ∈ P.parts) :
    P.part (P.partRep hB) = B :=
  P.part_eq_of_mem hB (P.partRep_mem hB)

end PartRep

section KernelPartition

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Kernel partition of `univ : Finset ι` induced by a tuple `s : ι → α`, placing `i` and `j` in
the same block if and only if `s i = s j`. -/
def ker (s : ι → α) : Finpartition (univ : Finset ι) :=
  ofSetoid (Setoid.ker s)

/-- Definitional formula for `Finpartition.ker` via `Finpartition.ofSetoid` and `Setoid.ker`. -/
theorem ker_def (s : ι → α) : ker s = ofSetoid (Setoid.ker s) := by
  rfl

/-- An index `j` belongs to `(ker s).part i` if and only if `s i = s j`. -/
@[simp, grind =]
theorem mem_part_ker_iff {s : ι → α} {i j : ι} : j ∈ (ker s).part i ↔ s i = s j := by
  simpa only [ker_def, Setoid.ker_def] using
    mem_part_ofSetoid_iff_rel (s := Setoid.ker s) (a := i) (b := j)

/-- The block of `ker s` containing `i` is the fiber `{j ∈ univ | s i = s j}`. -/
theorem part_ker_eq_filter (s : ι → α) (i : ι) :
    (ker s).part i = univ.filter (fun j ↦ s i = s j) := by
  ext j
  simp

/-- A finset `B` is a block of `ker s` if and only if it is the fiber `{j ∈ univ | s i = s j}` for
some `i : ι`. -/
theorem mem_parts_ker_iff {s : ι → α} {B : Finset ι} :
    B ∈ (ker s).parts ↔ ∃ i : ι, B = univ.filter (fun j ↦ s i = s j) := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (ker s).nonempty_of_mem_parts hB
    exact ⟨i, by rw [← (ker s).part_eq_of_mem hB hi, part_ker_eq_filter]⟩
  · rintro ⟨i, rfl⟩
    rw [← part_ker_eq_filter]
    exact (ker s).part_mem.2 (mem_univ i)

/-- Any two indices belonging to the same block of `ker s` take equal values under `s`. -/
theorem eq_of_mem_parts_ker {s : ι → α} {B : Finset ι} (hB : B ∈ (ker s).parts)
    {i j : ι} (hi : i ∈ B) (hj : j ∈ B) : s i = s j := by
  rw [← (ker s).part_eq_of_mem hB hi] at hj
  exact mem_part_ker_iff.1 hj

/-- Given `i ∈ B` for a block `B ∈ (ker s).parts`, an index `j` belongs to `B` if and only if
`s i = s j`. -/
theorem mem_of_mem_parts_ker_iff {s : ι → α} {B : Finset ι} (hB : B ∈ (ker s).parts)
    {i j : ι} (hi : i ∈ B) : j ∈ B ↔ s i = s j := by
  rw [← (ker s).part_eq_of_mem hB hi, mem_part_ker_iff]

/-- Indices belonging to distinct blocks of `ker s` take distinct values under `s`. -/
theorem ne_of_mem_parts_ker_of_ne {s : ι → α} {B B' : Finset ι}
    (hB : B ∈ (ker s).parts) (hB' : B' ∈ (ker s).parts) (hne : B ≠ B')
    {i j : ι} (hi : i ∈ B) (hj : j ∈ B') : s i ≠ s j :=
  fun hij ↦ hne ((ker s).eq_of_mem_parts hB hB' ((mem_of_mem_parts_ker_iff hB hi).2 hij) hj)

/-- A partition `P` of `univ` refines `ker s` if and only if `s` is constant on every block of
`P`. -/
theorem le_ker_iff {P : Finpartition (univ : Finset ι)} {s : ι → α} :
    P ≤ ker s ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, s i = s j := by
  refine ⟨fun hP B hB i hi j hj ↦ ?_, fun h B hB ↦ ?_⟩
  · obtain ⟨K, hK, hBK⟩ := hP hB
    exact eq_of_mem_parts_ker hK (hBK hi) (hBK hj)
  · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    exact ⟨(ker s).part i, (ker s).part_mem.2 (mem_univ i),
      fun j hj ↦ mem_part_ker_iff.2 (h B hB i hi j hj)⟩

/-- If `P ≤ ker s`, then `s i = s (P.partRep hB)` for every `i ∈ B` and `B ∈ P.parts`. -/
theorem apply_eq_apply_partRep_of_le_ker {P : Finpartition (univ : Finset ι)} {s : ι → α}
    (hP : P ≤ ker s) {B : Finset ι} (hB : B ∈ P.parts) {i : ι} (hi : i ∈ B) :
    s i = s (P.partRep hB) :=
  le_ker_iff.1 hP B hB i hi (P.partRep hB) (P.partRep_mem hB)

/-- Composing any block assignment `f : P.parts → α` with the block-lookup map of `P` produces a
tuple whose kernel partition is coarser than `P`. -/
theorem le_ker_comp_part (P : Finpartition (univ : Finset ι)) (f : P.parts → α) :
    P ≤ ker (fun i ↦ f ⟨P.part i, P.part_mem.2 (mem_univ i)⟩) := by
  rw [le_ker_iff]
  intro B hB i hi j hj
  exact congrArg f (Subtype.ext ((P.part_eq_of_mem hB hi).trans (P.part_eq_of_mem hB hj).symm))

/-- Equivalence between tuples `s : ι → α` constant on the blocks of `P` (`P ≤ ker s`) and block
assignments `P.parts → α`. -/
noncomputable def constOnPartsEquiv (P : Finpartition (univ : Finset ι)) :
    {s : ι → α // P ≤ ker s} ≃ (P.parts → α) where
  toFun s B := s.val (P.partRep B.property)
  invFun f := ⟨fun i ↦ f ⟨P.part i, P.part_mem.2 (mem_univ i)⟩, P.le_ker_comp_part f⟩
  left_inv s := Subtype.ext <| funext fun i ↦ (apply_eq_apply_partRep_of_le_ker s.property
    (P.part_mem.2 (mem_univ i)) (P.mem_part (mem_univ i))).symm
  right_inv f := funext fun B ↦ congrArg f (Subtype.ext (P.part_partRep B.property))

/-- Forward evaluation of `Finpartition.constOnPartsEquiv` at a block `B : P.parts`. -/
@[simp, grind =]
theorem constOnPartsEquiv_apply (P : Finpartition (univ : Finset ι))
    (s : {s : ι → α // P ≤ ker s}) (B : P.parts) :
    P.constOnPartsEquiv s B = s.val (P.partRep B.property) := by
  rfl

/-- Inverse evaluation of `Finpartition.constOnPartsEquiv` at an index `i : ι`. -/
@[simp, grind =]
theorem constOnPartsEquiv_symm_apply (P : Finpartition (univ : Finset ι))
    (f : P.parts → α) (i : ι) :
    (P.constOnPartsEquiv.symm f).val i = f ⟨P.part i, P.part_mem.2 (mem_univ i)⟩ := by
  rfl

/-- Fiberwise decomposition of a sum over a finset `F` of tuples `s : ι → α` indexed by their
kernel partition `ker s`. -/
theorem sum_fiberwise_ker {β : Type*} [AddCommMonoid β] (F : Finset (ι → α)) (f : (ι → α) → β) :
    ∑ s ∈ F, f s = ∑ κ : Finpartition (univ : Finset ι), ∑ s ∈ F with ker s = κ, f s := by
  simpa only [mem_univ, ↓reduceIte] using
    (sum_fiberwise_of_maps_to (s := F) (t := univ) (g := ker) (fun _ _ ↦ mem_univ _) f).symm

/-- Decomposition of a full sum over `s : ι → α` into fibers indexed by `ker s`. -/
theorem sum_univ_ker [Fintype α] {β : Type*} [AddCommMonoid β] (f : (ι → α) → β) :
    ∑ s : ι → α, f s = ∑ κ : Finpartition (univ : Finset ι), ∑ s : ι → α with ker s = κ, f s :=
  sum_fiberwise_ker univ f

/-- For `T : Finset α` and a partition `κ` of `univ : Finset ι`, summing a blockwise product over
all tuples `s ∈ Fintype.piFinset (fun _ ↦ T)` satisfying `κ ≤ ker s` factors as the product over
blocks of `κ` of the sum over `T`. -/
theorem sum_prod_of_le_ker_eq_prod_sum {β : Type*} [CommSemiring β] (T : Finset α)
    (κ : Finpartition (univ : Finset ι)) (g : Finset ι → α → β) :
    ∑ s ∈ (Fintype.piFinset fun _ : ι ↦ T).filter (fun s ↦ κ ≤ ker s),
        (∏ K ∈ κ.parts.attach, g K.val (s (κ.partRep K.property))) =
      ∏ K ∈ κ.parts.attach, ∑ a ∈ T, g K.val a := by
  have hpi := (Finset.sum_prod_piFinset (ι := κ.parts) T (fun K a ↦ g K.val a)).symm
  rw [univ_eq_attach] at hpi
  rw [hpi]
  refine sum_bij (fun s _ K ↦ s (κ.partRep K.property)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun s hs ↦ Fintype.mem_piFinset.2 fun K ↦
      (Fintype.mem_piFinset.1 (mem_filter.1 hs).1) (κ.partRep K.property)
  · intro s₁ hs₁ s₂ hs₂ h
    ext i
    have hi : i ∈ κ.part i := κ.mem_part (mem_univ i)
    have hmem : κ.part i ∈ κ.parts := κ.part_mem.2 (mem_univ i)
    rw [apply_eq_apply_partRep_of_le_ker (mem_filter.1 hs₁).2 hmem hi,
      apply_eq_apply_partRep_of_le_ker (mem_filter.1 hs₂).2 hmem hi]
    exact congrFun h ⟨κ.part i, hmem⟩
  · intro f hf
    refine ⟨(κ.constOnPartsEquiv.symm f).val,
      mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, (κ.constOnPartsEquiv.symm f).property⟩, ?_⟩
    · simpa only [constOnPartsEquiv_symm_apply] using
        Fintype.mem_piFinset.1 hf ⟨κ.part i, κ.part_mem.2 (mem_univ i)⟩
    · ext K
      simp

/-- For nonnegative block factors `g`, the sum over tuples `s ∈ Fintype.piFinset (fun _ ↦ T)` with
exact kernel `ker s = κ` is bounded above by the factored product over blocks of `κ`. -/
theorem sum_prod_of_ker_eq_le_prod_sum {β : Type*} [CommSemiring β] [PartialOrder β]
    [IsOrderedRing β] (T : Finset α) (κ : Finpartition (univ : Finset ι)) (g : Finset ι → α → β)
    (hg : ∀ K ∈ κ.parts, ∀ a ∈ T, 0 ≤ g K a) :
    ∑ s ∈ (Fintype.piFinset fun _ : ι ↦ T).filter (fun s ↦ ker s = κ),
        (∏ K ∈ κ.parts.attach, g K.val (s (κ.partRep K.property))) ≤
      ∏ K ∈ κ.parts.attach, ∑ a ∈ T, g K.val a := by
  rw [← sum_prod_of_le_ker_eq_prod_sum]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun s hs _ ↦ ?_)
  · exact mem_filter.2 ⟨(mem_filter.1 hs).1, (mem_filter.1 hs).2.symm.le⟩
  · exact prod_induction _ (0 ≤ ·) (fun _ _ ha hb ↦ mul_nonneg ha hb) zero_le_one fun K _ ↦
      hg K.val K.property _ (Fintype.mem_piFinset.1 (mem_filter.1 hs).1 (κ.partRep K.property))

end KernelPartition

/-- Positive strict-coarsening witness for kernel partitions on `Fin 3`: for `s i = decide (i = 2)`,
`ker s` lies strictly between `⊥` and `⊤` (`⊥ < ker s` and `ker s < ⊤`). -/
theorem exists_lt_ker_lt_top_fin_three :
    ∃ s : Fin 3 → Bool,
      (⊥ : Finpartition (univ : Finset (Fin 3))) < ker s ∧ ker s < ⊤ := by
  let s : Fin 3 → Bool := fun i ↦ decide (i = 2)
  refine ⟨s, lt_of_le_of_ne bot_le fun heq ↦ ?_, lt_of_le_of_ne le_top fun heq ↦ ?_⟩
  · have hmem : (ker s).part 0 ∈ (⊥ : Finpartition (univ : Finset (Fin 3))).parts := by
      rw [heq]
      exact (ker s).part_mem.2 (mem_univ 0)
    obtain ⟨x, -, hx⟩ := mem_bot_iff.mp hmem
    have h0 : (0 : Fin 3) = x := mem_singleton.mp (hx ▸ (ker s).mem_part (mem_univ 0))
    have h1 : (1 : Fin 3) = x :=
      mem_singleton.mp (hx ▸ mem_part_ker_iff.mpr (by decide : s 0 = s 1))
    exact absurd (h0.trans h1.symm) (by decide)
  · obtain ⟨B, hB, -⟩ := (⊤ : Finpartition (univ : Finset (Fin 3))).exists_mem (mem_univ 0)
    have hBuniv : B = univ := mem_singleton.mp (parts_top_subset _ hB)
    have hs : s 0 = s 2 :=
      le_ker_iff.mp heq.ge B hB 0 (hBuniv ▸ mem_univ 0) 2 (hBuniv ▸ mem_univ 2)
    exact absurd hs (by decide)

/-- Negative refinement witness for kernel partitions on `Fin 3`: the indiscrete partition `⊤` does
not refine `ker s` for a non-constant tuple `s : Fin 3 → Bool`. -/
theorem exists_not_le_ker_fin_three :
    ∃ (P : Finpartition (univ : Finset (Fin 3))) (s : Fin 3 → Bool), ¬ (P ≤ ker s) := by
  obtain ⟨s, -, hlt⟩ := exists_lt_ker_lt_top_fin_three
  exact ⟨⊤, s, fun hle ↦ hlt.not_ge hle⟩

end Finpartition
