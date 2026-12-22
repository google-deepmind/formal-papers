module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import TauCeti.Order.Partition.Finpartition

/-!
# Block-Fixing and Element-Peeling Equivalences for Finite Set Partitions

Structural equivalences for finite set partitions `Finpartition s` on a `Finset α`:

1. **Block-fixing equivalence**: restricting a partition `P : Finpartition s` containing a nonempty
   block `D ∈ P.parts` to `s \ D` deletes `D` (`Finpartition.parts_restrict_sdiff_of_mem`), yielding
   a canonical bijection `Finpartition.extendBlockEquiv` between `Finpartition (s \ D)` and
   `{P : Finpartition s // D ∈ P.parts}`.
2. **Element-peeling equivalence**: for a fresh element `x ∉ s`, adjoining `{x}` via
   `Finpartition.extendSingleton` and inserting `x` into an existing block via
   `Finpartition.insertIntoBlock` yields a canonical bijection `Finpartition.peelEquiv` from
   `Finpartition s ⊕ (Σ Q : Finpartition s, Q.parts)` to `Finpartition (insert x s)`, together
   with the summation splitting identity `Finpartition.sum_peelEquiv`.

## Main declarations

- `Finpartition.parts_restrict_sdiff_of_mem`, `Finpartition.extendBlockEquiv`,
  `Finpartition.extendBlockEquiv_def`, `Finpartition.parts_extendBlockEquiv`,
  `Finpartition.card_parts_extendBlockEquiv`, `Finpartition.extendBlockEquiv_symm_apply`
- `Finpartition.extendSingleton`, `Finpartition.extendSingleton_def`,
  `Finpartition.parts_extendSingleton`, `Finpartition.card_parts_extendSingleton`,
  `Finpartition.singleton_mem_extendSingleton`, `Finpartition.restrict_extendSingleton`
- `Finpartition.insertIntoBlock`, `Finpartition.insertIntoBlock_def`,
  `Finpartition.parts_insertIntoBlock`, `Finpartition.card_parts_insertIntoBlock`,
  `Finpartition.singleton_notMem_insertIntoBlock`, `Finpartition.part_insertIntoBlock_self`,
  `Finpartition.restrict_insertIntoBlock`
- `Finpartition.peelEquiv`, `Finpartition.peelEquiv_inl`, `Finpartition.peelEquiv_inr`,
  `Finpartition.sum_peelEquiv`

## References

* Yongjiang Wu, Lihua Feng, *Random partition for Tokushige's $r$-wise intersecting conjecture*,
  arXiv:2606.31075 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finpartition

section BlockEquiv

variable {α : Type*} [DecidableEq α]

/-- Restricting a finite partition `P : Finpartition s` containing `D ∈ P.parts` to the complement
`s \ D` erases the block `D` from `P.parts`. -/
theorem parts_restrict_sdiff_of_mem {s D : Finset α} {P : Finpartition s} (hDP : D ∈ P.parts) :
    (P.restrict (Finset.sdiff_subset : s \ D ≤ s)).parts = P.parts.erase D := by
  have hsub : ∀ {B : Finset α}, B ∈ P.parts → B ≠ D → B ⊆ s \ D := by
    intro B hBP hBD x hxB
    have hxnot : x ∉ D := Finset.disjoint_left.1 (P.disjoint hBP hDP hBD) hxB
    exact Finset.mem_sdiff.2 ⟨P.le hBP hxB, hxnot⟩
  ext B
  simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty]
  refine ⟨?_, fun ⟨hBD, hBP⟩ ↦ ⟨P.ne_empty hBP, B, hBP, Finset.inter_eq_left.2 (hsub hBP hBD)⟩⟩
  rintro ⟨hBne, C, hCP, rfl⟩
  rcases eq_or_ne C D with rfl | hCD
  · exact absurd (Finset.inter_sdiff_self C s) hBne
  · have hCeq : C ⊓ (s \ D) = C := Finset.inter_eq_left.2 (hsub hCP hCD)
    rw [hCeq]
    exact ⟨hCD, hCP⟩

/-- Canonical equivalence between set partitions of `s \ D` and set partitions of `s` containing
the nonempty subset `D ⊆ s` as a block, given by adjoining `D` and restricting to `s \ D`. -/
def extendBlockEquiv {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty) :
    Finpartition (s \ D) ≃ {P : Finpartition s // D ∈ P.parts} where
  toFun Q := ⟨Q.extend hD.ne_empty Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hDs),
    by rw [extend_parts]; exact Finset.mem_insert_self D Q.parts⟩
  invFun P := P.val.restrict Finset.sdiff_subset
  left_inv Q := Finpartition.restrict_extend Q hD.ne_empty Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset hDs)
  right_inv P := Subtype.ext <| Finpartition.ext <| by
    rw [extend_parts, parts_restrict_sdiff_of_mem P.property, Finset.insert_erase P.property]

/-- Unfolding characterization of the forward map of `Finpartition.extendBlockEquiv`. -/
theorem extendBlockEquiv_def {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (Q : Finpartition (s \ D)) :
    (extendBlockEquiv hDs hD Q).val =
      Q.extend hD.ne_empty Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hDs) := by
  rfl

/-- The blocks of `Finpartition.extendBlockEquiv hDs hD Q` equal `insert D Q.parts`. -/
@[simp, grind =]
theorem parts_extendBlockEquiv {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (Q : Finpartition (s \ D)) :
    (extendBlockEquiv hDs hD Q).val.parts = insert D Q.parts := by
  rfl

/-- Adjoining `D` via `Finpartition.extendBlockEquiv` increases the block count by `1`. -/
@[grind =]
theorem card_parts_extendBlockEquiv {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (Q : Finpartition (s \ D)) :
    #(extendBlockEquiv hDs hD Q).val.parts = #Q.parts + 1 := by
  rw [extendBlockEquiv_def]
  exact card_extend Q D s

/-- The inverse of `Finpartition.extendBlockEquiv` restricts `P.1` to `s \ D`. -/
@[simp, grind =]
theorem extendBlockEquiv_symm_apply {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (P : {P : Finpartition s // D ∈ P.parts}) :
    (extendBlockEquiv hDs hD).symm P = P.val.restrict Finset.sdiff_subset := by
  rfl

end BlockEquiv

section ElementPeeling

variable {α : Type*} [DecidableEq α]

/-- Adjoining a fresh element `x ∉ s` as a singleton block `{x}` to a partition `Q` of `s`. -/
def extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    Finpartition (insert x s) :=
  Q.extend (Finset.singleton_nonempty x).ne_empty (Finset.disjoint_singleton_right.2 hx)
    (by rw [Finset.union_comm, Finset.singleton_union])

/-- Unfolding characterization of `Finpartition.extendSingleton`. -/
theorem extendSingleton_def {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    extendSingleton hx Q =
      Q.extend (Finset.singleton_nonempty x).ne_empty (Finset.disjoint_singleton_right.2 hx)
        (by rw [Finset.union_comm, Finset.singleton_union]) := by
  rfl

/-- The blocks of `Finpartition.extendSingleton hx Q` equal `insert {x} Q.parts`. -/
@[simp, grind =]
theorem parts_extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    (extendSingleton hx Q).parts = insert {x} Q.parts := by
  rfl

/-- Extending `Q` by the singleton block `{x}` increases the block count by `1`. -/
@[grind =]
theorem card_parts_extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    #(extendSingleton hx Q).parts = #Q.parts + 1 := by
  rw [extendSingleton_def]
  exact card_extend Q {x} (insert x s)

/-- The singleton block `{x}` belongs to `Finpartition.extendSingleton hx Q`. -/
theorem singleton_mem_extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    {x} ∈ (extendSingleton hx Q).parts := by
  rw [parts_extendSingleton]
  exact Finset.mem_insert_self {x} Q.parts

/-- Restricting `Finpartition.extendSingleton hx Q` back to `s` recovers `Q`. -/
@[simp, grind =]
theorem restrict_extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    (extendSingleton hx Q).restrict (Finset.subset_insert x s) = Q := by
  rw [extendSingleton_def]
  exact Finpartition.restrict_extend Q (Finset.singleton_nonempty x).ne_empty
    (Finset.disjoint_singleton_right.2 hx)
    (by rw [Finset.union_comm, Finset.singleton_union])

/-- Inserting a fresh element `x ∉ s` into an existing block `C ∈ Q.parts` of a finite partition
`Q` of `s`. -/
def insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : Finpartition (insert x s) where
  parts := insert (insert x C) (Q.parts.erase C)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset C Q.parts)),
      fun B hB _ ↦ ?_⟩
    obtain ⟨hBC, hBQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hB)
    exact Finset.disjoint_insert_left.2 ⟨fun hxB ↦ hx (Q.le hBQ hxB), Q.disjoint hC hBQ hBC.symm⟩
  sup_parts := calc
    (insert (insert x C) (Q.parts.erase C)).sup id
        = insert x C ⊔ (Q.parts.erase C).sup id := Finset.sup_insert
    _ = insert x (C ⊔ (Q.parts.erase C).sup id) := Finset.insert_union x C _
    _ = insert x ((insert C (Q.parts.erase C)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert x s := by rw [Finset.insert_erase hC, Q.sup_parts]
  bot_notMem := by
    rw [Finset.mem_insert]
    rintro (h | h)
    exacts [(Finset.insert_nonempty x C).ne_empty h.symm, Q.bot_notMem (Finset.mem_of_mem_erase h)]

/-- Unfolding characterization of `Finpartition.insertIntoBlock`. -/
theorem insertIntoBlock_def {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (insertIntoBlock hx Q C hC).parts = insert (insert x C) (Q.parts.erase C) := by
  rfl

/-- The blocks of `Finpartition.insertIntoBlock hx Q C hC` equal
`insert (insert x C) (Q.parts.erase C)`. -/
@[simp, grind =]
theorem parts_insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (insertIntoBlock hx Q C hC).parts = insert (insert x C) (Q.parts.erase C) := by
  rfl

/-- Inserting `x ∉ s` into an existing block `C ∈ Q.parts` preserves the block count `#Q.parts`. -/
@[grind =]
theorem card_parts_insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    #(insertIntoBlock hx Q C hC).parts = #Q.parts := by
  have hnotMem : insert x C ∉ Q.parts.erase C := fun h ↦
    hx (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self x C))
  rw [parts_insertIntoBlock, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hC]

/-- The singleton `{x}` is never a block of `Finpartition.insertIntoBlock hx Q C hC`. -/
theorem singleton_notMem_insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    {x} ∉ (insertIntoBlock hx Q C hC).parts := by
  rw [parts_insertIntoBlock, Finset.mem_insert]
  rintro (heq | hmem)
  · obtain ⟨y, hyC⟩ := Q.nonempty_of_mem_parts hC
    have hyx : y = x := Finset.mem_singleton.1 (heq ▸ Finset.mem_insert_of_mem hyC)
    exact hx (hyx ▸ Q.le hC hyC)
  · exact hx (Q.le (Finset.mem_of_mem_erase hmem) (Finset.mem_singleton_self x))

/-- The block containing `x` in `Finpartition.insertIntoBlock hx Q C hC` is `insert x C`. -/
@[simp, grind =]
theorem part_insertIntoBlock_self {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (insertIntoBlock hx Q C hC).part x = insert x C :=
  part_eq_of_mem _ (by rw [parts_insertIntoBlock]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self x C)

/-- Restricting `Finpartition.insertIntoBlock hx Q C hC` back to `s` recovers `Q`. -/
@[simp, grind =]
theorem restrict_insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (insertIntoBlock hx Q C hC).restrict (Finset.subset_insert x s) = Q := by
  ext B
  rw [parts_restrict, parts_insertIntoBlock, Finset.image_insert]
  have hC_inter : insert x C ⊓ s = C := Finset.ext fun y ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hy, hys⟩ ↦ hy.resolve_left (fun hyx ↦ hx (hyx ▸ hys)),
      fun hyC ↦ ⟨Or.inr hyC, Q.le hC hyC⟩⟩
  have herase_img : (Q.parts.erase C).image (· ⊓ s) = Q.parts.erase C :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.2 (Q.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  rw [hC_inter, herase_img, Finset.insert_erase hC, Finset.erase_eq_of_notMem Q.bot_notMem]

private lemma parts_restrict_subset_insert_of_singleton_notMem {s : Finset α} {x : α}
    (P : Finpartition (insert x s)) (hxP : {x} ∉ P.parts) :
    (P.restrict (Finset.subset_insert x s)).parts =
      insert (P.part x ∩ s) (P.parts.erase (P.part x)) := by
  have hx_part : x ∈ P.part x := P.mem_part (Finset.mem_insert_self x s)
  have hPx_mem : P.part x ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self x s)
  have hPx_ne : P.part x ≠ {x} := fun heq ↦ hxP (heq ▸ hPx_mem)
  have hC_ne : P.part x ∩ s ≠ ∅ := fun hC0 ↦ hPx_ne <| Finset.ext fun y ↦ by
    simp only [Finset.mem_singleton]
    exact ⟨fun hy ↦ (Finset.mem_insert.1 (P.part_subset x hy)).resolve_right fun hys ↦
      Finset.notMem_empty y (hC0 ▸ Finset.mem_inter.2 ⟨hy, hys⟩), fun hyx ↦ hyx ▸ hx_part⟩
  have hsubD : ∀ {D : Finset α}, D ∈ P.parts → D ≠ P.part x → D ⊆ s := fun hD hDne y hy ↦
    (Finset.mem_insert.1 (P.le hD hy)).resolve_left fun hyx ↦
      hDne (P.eq_of_mem_parts hD hPx_mem (hyx ▸ hy) hx_part)
  ext B
  simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty,
    Finset.mem_insert]
  refine ⟨fun ⟨_, D, hD, hDB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hDB
    rcases eq_or_ne D (P.part x) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ s = P.part x ∩ s ∨ D ∩ s ≠ P.part x ∧ D ∩ s ∈ P.parts
      rw [Finset.inter_eq_left.2 (hsubD hD hDne)]
      exact Or.inr ⟨hDne, hD⟩
  · rcases hB with rfl | ⟨hBne, hB⟩
    exacts [⟨hC_ne, P.part x, hPx_mem, rfl⟩,
      ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsubD hB hBne)⟩]

private lemma parts_restrict_subset_insert_of_singleton_mem {s : Finset α} {x : α} (hx : x ∉ s)
    {P : Finpartition (insert x s)} (hxP : {x} ∈ P.parts) :
    (P.restrict (Finset.subset_insert x s)).parts = P.parts.erase {x} := by
  have hs_eq : (insert x s) \ {x} = s := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne, fun hys ↦ ⟨Or.inr hys, fun hyx ↦ hx (hyx ▸ hys)⟩⟩
  have hrestrict_eq : (P.restrict (Finset.subset_insert x s)).parts =
      (P.restrict (Finset.sdiff_subset : (insert x s) \ {x} ≤ insert x s)).parts := by
    simp only [parts_restrict, hs_eq]
  rw [hrestrict_eq, parts_restrict_sdiff_of_mem hxP]

private def peelEquivInv {s : Finset α} {x : α} (P : Finpartition (insert x s)) :
    Finpartition s ⊕ (Σ Q : Finpartition s, Q.parts) :=
  if hxP : {x} ∈ P.parts then
    .inl (P.restrict (Finset.subset_insert x s))
  else
    .inr ⟨P.restrict (Finset.subset_insert x s), ⟨P.part x ∩ s, by
      rw [parts_restrict_subset_insert_of_singleton_notMem P hxP]
      exact Finset.mem_insert_self _ _⟩⟩

private lemma sigma_parts_ext {s : Finset α} {Q₁ Q₂ : Finpartition s}
    {C₁ : Q₁.parts} {C₂ : Q₂.parts} (hQ : Q₁ = Q₂) (hC : C₁.val = C₂.val) :
    (⟨Q₁, C₁⟩ : Σ Q : Finpartition s, Q.parts) = ⟨Q₂, C₂⟩ := by
  cases hQ
  exact congrArg (Sigma.mk Q₁) (Subtype.ext hC)

/-- Bijective element-peeling decomposition for `x ∉ s`: set partitions of `insert x s` split
canonically into singleton extensions `extendSingleton hx Q` (`{x} ∈ P.parts`) and block
insertions `insertIntoBlock hx Q C hC` (`{x} ∉ P.parts`). -/
def peelEquiv {s : Finset α} {x : α} (hx : x ∉ s) :
    Finpartition s ⊕ (Σ Q : Finpartition s, Q.parts) ≃ Finpartition (insert x s) where
  toFun
    | .inl Q => extendSingleton hx Q
    | .inr ⟨Q, ⟨C, hC⟩⟩ => insertIntoBlock hx Q C hC
  invFun := peelEquivInv
  left_inv
    | .inl Q => by
      dsimp only [peelEquivInv]
      rw [dite_eq_left (singleton_mem_extendSingleton hx Q), restrict_extendSingleton]
    | .inr ⟨Q, ⟨C, hC⟩⟩ => by
      dsimp only [peelEquivInv]
      rw [dite_eq_right (singleton_notMem_insertIntoBlock hx Q C hC)]
      congr 1
      refine sigma_parts_ext (restrict_insertIntoBlock hx Q C hC) ?_
      dsimp only
      rw [part_insertIntoBlock_self hx Q C hC]
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hys⟩ ↦ hy.resolve_left (fun hyx ↦ hx (hyx ▸ hys)),
        fun hyC ↦ ⟨Or.inr hyC, Q.le hC hyC⟩⟩
  right_inv P := by
    dsimp only [peelEquivInv]
    by_cases hxP : {x} ∈ P.parts
    · rw [dite_eq_left hxP]
      ext B
      rw [parts_extendSingleton, parts_restrict_subset_insert_of_singleton_mem hx hxP,
        Finset.insert_erase hxP]
    · rw [dite_eq_right hxP]
      set Q := P.restrict (Finset.subset_insert x s)
      set C := P.part x ∩ s
      have hx_part : x ∈ P.part x := P.mem_part (Finset.mem_insert_self x s)
      have hPx_mem : P.part x ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self x s)
      have hC_ins : insert x C = P.part x := Finset.ext fun y ↦ by
        simp only [C, Finset.mem_insert, Finset.mem_inter]
        exact ⟨by rintro (rfl | ⟨hy, _⟩); exacts [hx_part, hy],
          fun hy ↦ (Finset.mem_insert.1 (P.part_subset x hy)).imp id fun hys ↦ ⟨hy, hys⟩⟩
      have hQ_parts : Q.parts = insert C (P.parts.erase (P.part x)) :=
        parts_restrict_subset_insert_of_singleton_notMem P hxP
      have hC_mem : C ∈ Q.parts := hQ_parts ▸ Finset.mem_insert_self C _
      have hC_notMem : C ∉ P.parts.erase (P.part x) := fun hCm ↦ by
        obtain ⟨hC_ne_Px, hC_in_P⟩ := Finset.mem_erase.1 hCm
        obtain ⟨y, hyC⟩ := Q.nonempty_of_mem_parts hC_mem
        exact hC_ne_Px (P.eq_of_mem_parts hC_in_P hPx_mem hyC (Finset.inter_subset_left hyC))
      ext B
      rw [parts_insertIntoBlock, hC_ins, hQ_parts, Finset.erase_insert hC_notMem,
        Finset.insert_erase hPx_mem]

/-- Evaluating `Finpartition.peelEquiv` on the left summand `.inl Q` yields
`Finpartition.extendSingleton hx Q`. -/
@[simp, grind =]
theorem peelEquiv_inl {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) :
    peelEquiv hx (.inl Q) = extendSingleton hx Q := by
  rfl

/-- Evaluating `Finpartition.peelEquiv` on the right summand `.inr ⟨Q, C⟩` yields
`Finpartition.insertIntoBlock hx Q C.1 C.2`. -/
@[simp, grind =]
theorem peelEquiv_inr {s : Finset α} {x : α} (hx : x ∉ s) (Q : Finpartition s) (C : Q.parts) :
    peelEquiv hx (.inr ⟨Q, C⟩) = insertIntoBlock hx Q C.val C.property := by
  rfl

/-- Splitting a finite sum over `Finpartition (insert x s)` along `Finpartition.peelEquiv` when
`x ∉ s`. -/
theorem sum_peelEquiv {M : Type*} [AddCommMonoid M] {s : Finset α} {x : α} (hx : x ∉ s)
    (g : Finpartition (insert x s) → M) :
    (∑ P : Finpartition (insert x s), g P) =
      (∑ Q : Finpartition s, g (extendSingleton hx Q)) +
        ∑ Q : Finpartition s, ∑ C : Q.parts, g (insertIntoBlock hx Q C.val C.property) := by
  rw [← (peelEquiv hx).sum_comp, ← Finset.univ_disjSum_univ, Finset.sum_disjSum,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp

end ElementPeeling

end Finpartition
