module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Order.Partition.Finpartition

/-!
# Partial Finite Partitions, Symmetry, and Self-Dual Orthogonal Partitions

Partial finite set partitions (`PartialFinpartition s`), their bijection with pointed total
partitions of `s ⊔ {none}` and Stirling/Bell enumeration, block-fixed and swap-symmetric partial
partitions on `α × α` via `Sym2 α`, and self-dual matching-orthogonal partitions of `α × Bool`
(OEIS A075497).

## Main declarations

- `PartialFinpartition`, `PartialFinpartition.parts_injective`, `PartialFinpartition.instFintype`,
  `PartialFinpartition.mem_parts`, `PartialFinpartition.le`,
  `PartialFinpartition.nonempty_of_mem_parts`, `PartialFinpartition.ne_empty`,
  `PartialFinpartition.disjoint`, `PartialFinpartition.eq_of_mem_parts`,
  `PartialFinpartition.exists_mem_of_mem_sup`, `PartialFinpartition.empty`,
  `PartialFinpartition.toFinpartition`, `Finpartition.toPartialFinpartition`,
  `PartialFinpartition.card_parts_le_card`: partial finite partitions and basic API.
- `PartialFinpartition.equivPointedFinpartition`,
  `PartialFinpartition.card_filter_card_parts_eq`, `PartialFinpartition.card_eq_bell`,
  `PartialFinpartition.card_filter_one_le_card_parts`,
  `PartialFinpartition.card_filter_one_le_card_parts_eq_sum`: pointed bijection and enumeration.
- `PartialFinpartition.IsBlockFixed`, `PartialFinpartition.isBlockFixed_iff`,
  `PartialFinpartition.IsSymm`, `PartialFinpartition.isSymm_iff`,
  `PartialFinpartition.symmEquivSym2`, `PartialFinpartition.card_filter_isSymm_card_parts_eq`,
  `PartialFinpartition.card_filter_isSymm`: block-fixed and swap-symmetric partial partitions.
- `Finpartition.IsSelfDualOrthogonal`, `Finpartition.isSelfDualOrthogonal_iff`,
  `Finpartition.IsSelfDualOrthogonal.even_card_parts`,
  `Finpartition.card_filter_isSelfDualOrthogonal_card_parts_eq`,
  `Finpartition.card_filter_isSelfDualOrthogonal`, `Nat.selfDualOrthogonalCount`,
  `Nat.selfDualOrthogonalCount_zero_zero`, `Nat.selfDualOrthogonalCount_zero_succ`,
  `Nat.selfDualOrthogonalCount_succ_zero`, `Nat.selfDualOrthogonalCount_succ_succ`,
  `Nat.selfDualOrthogonalCount_eq`: self-dual matching-orthogonal partitions (OEIS A075497).
- `PartialFinpartition.partialPartition_witnesses`: concrete non-vacuity and sharpness witnesses.

## References

* IGOR DOLINKA, D. G. FITZGERALD, JAMES D. MITCHELL, *Semirigidity and the enumeration of
  nilpotent semigroups of index three*, arXiv:2411.00466 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset

/-! ### Partial finite partitions (`PartialFinpartition`) -/

/-- A partial finite partition of `s : Finset α` is a finite collection of pairwise disjoint
nonempty subsets of `s` whose union lies inside `s`. -/
@[ext]
structure PartialFinpartition {α : Type*} [DecidableEq α] (s : Finset α) where
  /-- The blocks of the partial finite partition. -/
  parts : Finset (Finset α)
  /-- The blocks are supremum-independent (pairwise disjoint). -/
  protected supIndep : parts.SupIndep id
  /-- The union of the blocks is contained in `s`. -/
  sup_le : parts.sup id ≤ s
  /-- The empty set is not a block. -/
  bot_notMem : ⊥ ∉ parts

namespace PartialFinpartition

section Basic
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Equality of partial partitions reduces to equality of their `parts` finsets. -/
theorem parts_injective :
    Function.Injective (parts : PartialFinpartition s → Finset (Finset α)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl; rfl

/-- Extensionality for `PartialFinpartition s` on block membership. -/
@[ext]
theorem ext_parts {P Q : PartialFinpartition s} (h : ∀ b, b ∈ P.parts ↔ b ∈ Q.parts) : P = Q :=
  parts_injective (Finset.ext h)

/-- Decidable equality on `PartialFinpartition s` induced by `Finset` equality on `parts`. -/
instance instDecidableEq : DecidableEq (PartialFinpartition s) :=
  fun P Q ↦ decidable_of_iff (P.parts = Q.parts) ⟨fun h ↦ parts_injective h, congrArg parts⟩

/-- Fintype instance on `PartialFinpartition s` constructed directly from `s.powerset.powerset`. -/
instance instFintype (s : Finset α) : Fintype (PartialFinpartition s) where
  elems := s.powerset.powerset.image fun ps ↦
    if h : ps.SupIndep id ∧ ps.sup id ≤ s ∧ ⊥ ∉ ps then ⟨ps, h.1, h.2.1, h.2.2⟩
    else ⟨∅, Finset.supIndep_empty _, bot_le, Finset.notMem_empty ⊥⟩
  complete P := Finset.mem_image.mpr ⟨P.parts,
    Finset.mem_powerset.mpr fun _ hb ↦ Finset.mem_powerset.mpr ((Finset.le_sup hb).trans P.sup_le),
    by simp [P.supIndep, P.sup_le, P.bot_notMem, -Finset.bot_eq_empty]⟩

/-- Block membership `b ∈ P` means `b ∈ P.parts`. -/
instance instMembership : Membership (Finset α) (PartialFinpartition s) where mem P b := b ∈ P.parts

@[simp]
theorem mem_parts {P : PartialFinpartition s} {b : Finset α} : b ∈ P ↔ b ∈ P.parts := Iff.rfl

variable (P : PartialFinpartition s)

/-- Every block of a partial partition of `s` is a subset of `s`. -/
protected theorem le {b : Finset α} (hb : b ∈ P.parts) : b ≤ s := (Finset.le_sup hb).trans P.sup_le

/-- Every block of a partial finite partition is nonempty (not equal to `∅`). -/
theorem ne_empty {b : Finset α} (hb : b ∈ P.parts) : b ≠ ∅ :=
  fun h ↦ P.bot_notMem (by rw [Finset.bot_eq_empty, ← h]; exact hb)

/-- Every block of a partial finite partition is `Finset.Nonempty`. -/
theorem nonempty_of_mem_parts {b : Finset α} (hb : b ∈ P.parts) : b.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 (P.ne_empty hb)

@[simp]
theorem empty_notMem_parts : ∅ ∉ P.parts := P.bot_notMem

/-- Distinct blocks of a partial finite partition are pairwise disjoint. -/
protected theorem disjoint : (P.parts : Set (Finset α)).PairwiseDisjoint id :=
  P.supIndep.pairwiseDisjoint

/-- Two blocks of a partial finite partition sharing an element are equal. -/
theorem eq_of_mem_parts {t u : Finset α} {a : α} (ht : t ∈ P.parts) (hu : u ∈ P.parts)
    (hat : a ∈ t) (hau : a ∈ u) : t = u :=
  P.disjoint.elim ht hu <| Finset.not_disjoint_iff.2 ⟨a, hat, hau⟩

/-- Any element in the support `P.parts.sup id` lies in some block of `P`. -/
theorem exists_mem_of_mem_sup {a : α} (ha : a ∈ P.parts.sup id) : ∃ t ∈ P.parts, a ∈ t :=
  Finset.mem_sup.1 ha

/-- The empty partial partition of `s`, having no blocks. -/
@[simps]
protected def empty (s : Finset α) : PartialFinpartition s where
  parts := ∅; supIndep := Finset.supIndep_empty _; sup_le := bot_le
  bot_notMem := Finset.notMem_empty ⊥

/-- Default inhabited instance given by `PartialFinpartition.empty s`. -/
instance instInhabited (s : Finset α) : Inhabited (PartialFinpartition s) :=
  ⟨PartialFinpartition.empty s⟩

@[simp]
theorem default_eq_empty (s : Finset α) :
    (default : PartialFinpartition s) = PartialFinpartition.empty s := rfl

@[simp]
theorem parts_eq_empty_iff {P : PartialFinpartition s} :
    P.parts = ∅ ↔ P = PartialFinpartition.empty s :=
  ⟨fun h ↦ ext_parts (by simp [h]), fun h ↦ by simp [h]⟩

/-- View a partial partition `P` of `s` as a total `Finpartition` of its support
`P.parts.sup id`. -/
@[simps]
def toFinpartition (P : PartialFinpartition s) : Finpartition (P.parts.sup id) where
  parts := P.parts; supIndep := P.supIndep; sup_parts := rfl; bot_notMem := P.bot_notMem

end Basic

end PartialFinpartition

namespace Finpartition

/-- View a total partition `P` of `s` as a partial partition of `s`. -/
@[simps]
def toPartialFinpartition {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    PartialFinpartition s where
  parts := P.parts; supIndep := P.supIndep; sup_le := P.sup_parts.le; bot_notMem := P.bot_notMem

end Finpartition

namespace PartialFinpartition

section Basic
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- A partial finite partition of `s` has at most `#s` blocks. -/
theorem card_parts_le_card (P : PartialFinpartition s) : #P.parts ≤ #s :=
  P.toFinpartition.card_parts_le_card.trans (Finset.card_le_card P.sup_le)

end Basic

/-! ### Canonical bijection with pointed total partitions and enumeration -/

section PointedEquiv
variable {α : Type*} [DecidableEq α]

private lemma pointedBlock_notMem_image (s : Finset α) (P : PartialFinpartition s) :
    insert (none : Option α) ((s \ P.parts.sup id).image some) ∉
      P.parts.image (Finset.image some) := by
  intro hmem; obtain ⟨B, -, hB⟩ := Finset.mem_image.1 hmem
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hB ▸ Finset.mem_insert_self (none : Option α) _)
  exact Option.some_ne_none x hx

private lemma mem_filter_some_image_some {s B : Finset α} (hB : B ≤ s) :
    (s.filter fun a ↦ some a ∈ B.image some) = B := by
  ext a; simp only [Finset.mem_filter, Finset.mem_image, Option.some.injEq, exists_eq_right]
  exact ⟨fun h ↦ h.2, fun ha ↦ ⟨hB ha, ha⟩⟩

private lemma image_some_filter_some {s : Finset α} {D : Finset (Option α)}
    (hDs : D ⊆ insert (none : Option α) (s.image some)) (hnone : none ∉ D) :
    (s.filter fun a ↦ some a ∈ D).image some = D := by
  ext x; cases x with
  | none => simp [hnone]
  | some a =>
    simp only [Finset.mem_image, Finset.mem_filter, Option.some.injEq, exists_eq_right,
      and_iff_right_iff_imp]
    intro haD; rcases Finset.mem_insert.1 (hDs haD) with h | himg
    · exact False.elim (Option.some_ne_none a h)
    · obtain ⟨a', ha', haeq⟩ := Finset.mem_image.1 himg; exact Option.some.inj haeq ▸ ha'

/-- Canonical equivalence between `PartialFinpartition s` and pointed total partitions
`Finpartition (insert none (s.image some))`, pairing `none` with `(s \ P.parts.sup id).image some`
and sending each block `B ∈ P.parts` to `B.image some`. -/
def equivPointedFinpartition (s : Finset α) :
    PartialFinpartition s ≃ Finpartition (insert (none : Option α) (s.image some)) where
  toFun P :=
    { parts := insert (insert (none : Option α) ((s \ P.parts.sup id).image some))
        (P.parts.image (Finset.image some))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun C hC _ ↦ ?_⟩
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
          refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hx₁
          obtain ⟨a₂, ha₂, haeq⟩ := Finset.mem_image.1 hx₂
          rw [P.eq_of_mem_parts hB₁ hB₂ ha₁ (Option.some.inj haeq ▸ ha₂)]
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
          refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
          obtain ⟨a, haB, rfl⟩ := Finset.mem_image.1 hx₂
          rcases Finset.mem_insert.1 hx₁ with hnone | hxs
          · exact Option.some_ne_none a hnone
          · obtain ⟨a', ha', haeq⟩ := Finset.mem_image.1 hxs
            exact (Finset.mem_sdiff.1 ha').2
              (Finset.mem_sup.2 ⟨B, hB, Option.some.inj haeq ▸ haB⟩)
      sup_parts := by
        ext x; simp only [Finset.sup_insert, id_eq, Finset.sup_image, Function.id_comp,
          Finset.mem_union, Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
        cases x with
        | none => simp
        | some a =>
          simp only [Option.some.injEq, exists_eq_right, reduceCtorEq, false_or]
          refine ⟨by rintro (⟨ha, -⟩ | ⟨B, hB, haB⟩); exacts [ha, P.le hB haB], fun has ↦ ?_⟩
          by_cases hsup : ∃ B ∈ P.parts, a ∈ B
          · exact Or.inr hsup
          · exact Or.inl ⟨has, hsup⟩
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_insert]; rintro (hemp | himg)
        · exact (Finset.insert_nonempty _ _).ne_empty hemp.symm
        · obtain ⟨B, hB, hBe⟩ := Finset.mem_image.1 himg
          obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
          exact Finset.notMem_empty (some a) (hBe ▸ Finset.mem_image_of_mem some ha) }
  invFun Q :=
    { parts := (Q.parts.erase (Q.part none)).image fun C ↦ s.filter fun a ↦ some a ∈ C
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
        refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
        rw [Q.eq_of_mem_parts (Finset.mem_of_mem_erase hC₁) (Finset.mem_of_mem_erase hC₂)
          (Finset.mem_filter.1 ha₁).2 (Finset.mem_filter.1 ha₂).2]
      sup_le := Finset.sup_le fun _ hB ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hB; exact Finset.filter_subset _ _
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨C, hC, hCemp⟩
        obtain ⟨hCne, hCQ⟩ := Finset.mem_erase.1 hC
        obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hCQ
        cases x with
        | none =>
          exact hCne (Q.eq_of_mem_parts hCQ (Q.part_mem.2 (Finset.mem_insert_self _ _)) hx
            (Q.mem_part (Finset.mem_insert_self _ _)))
        | some a =>
          rcases Finset.mem_insert.1 (Q.le hCQ hx) with h | himg
          · exact Option.some_ne_none a h
          · obtain ⟨a', ha', haeq⟩ := Finset.mem_image.1 himg
            exact Finset.notMem_empty a
              (hCemp ▸ Finset.mem_filter.2 ⟨Option.some.inj haeq ▸ ha', hx⟩) }
  left_inv P := ext_parts fun B ↦ by
    dsimp only
    rw [Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _),
      Finset.erase_insert (pointedBlock_notMem_image s P), Finset.image_image, Finset.mem_image]
    exact ⟨fun ⟨A, hA, hAB⟩ ↦ by
        change (s.filter fun a ↦ some a ∈ A.image some) = B at hAB
        rwa [← hAB, mem_filter_some_image_some (P.le hA)],
      fun hB ↦ ⟨B, hB, mem_filter_some_image_some (P.le hB)⟩⟩
  right_inv Q := Finpartition.ext <| Finset.ext fun C ↦ by
    have hnone_mem : (none : Option α) ∈ Q.part none := Q.mem_part (Finset.mem_insert_self _ _)
    have hQnone_mem : Q.part none ∈ Q.parts := Q.part_mem.2 (Finset.mem_insert_self _ _)
    have hnone_not : ∀ D ∈ Q.parts.erase (Q.part none), none ∉ D := fun D hD hnoneD ↦
      (Finset.mem_erase.1 hD).1
        (Q.eq_of_mem_parts (Finset.mem_erase.1 hD).2 hQnone_mem hnoneD hnone_mem)
    have hsup : insert (none : Option α) ((s \ ((Q.parts.erase (Q.part none)).image
        fun D ↦ s.filter fun a ↦ some a ∈ D).sup id).image some) = Q.part none := by
      ext x; cases x with
      | none => simp [hnone_mem]
      | some a =>
        simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_sup, id_eq, Finset.mem_erase, Option.some.injEq, exists_eq_right, false_or,
          not_exists, not_and]
        refine ⟨fun ⟨has, hnot⟩ ↦ ?_, fun haQ ↦ ?_⟩
        · obtain ⟨D, hDQ, haD⟩ := Q.exists_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some has))
          by_cases hD : D = Q.part none
          · exact hD ▸ haD
          · exact False.elim (hnot _ ⟨D, ⟨hD, hDQ⟩, rfl⟩ (Finset.mem_filter.2 ⟨has, haD⟩))
        · rcases Finset.mem_insert.1 (Q.le hQnone_mem haQ) with h | himg
          · exact False.elim (Option.some_ne_none a h)
          · obtain ⟨a', ha', haeq⟩ := Finset.mem_image.1 himg
            refine ⟨Option.some.inj haeq ▸ ha', fun _ ⟨D, ⟨hDne, hDQ⟩, hDeq⟩ haD ↦ ?_⟩
            subst hDeq
            exact hDne (Q.eq_of_mem_parts hDQ hQnone_mem (Finset.mem_filter.1 haD).2 haQ)
    have himg : ((Q.parts.erase (Q.part none)).image
        fun D ↦ s.filter fun a ↦ some a ∈ D).image (Finset.image some) =
        Q.parts.erase (Q.part none) := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun D hD ↦
        image_some_filter_some (Q.le (Finset.mem_of_mem_erase hD)) (hnone_not D hD)).trans
        Finset.image_id
    dsimp only; rw [hsup, himg]; simp only [Finset.mem_insert, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, hC⟩); exacts [hQnone_mem, hC],
      fun hC ↦ (eq_or_ne C (Q.part none)).imp id fun hne ↦ ⟨hne, hC⟩⟩

@[simp]
theorem parts_equivPointedFinpartition (s : Finset α) (P : PartialFinpartition s) :
    (equivPointedFinpartition s P).parts =
      insert (insert (none : Option α) ((s \ P.parts.sup id).image some))
        (P.parts.image (Finset.image some)) := rfl

@[simp]
theorem part_none_equivPointedFinpartition (s : Finset α) (P : PartialFinpartition s) :
    (equivPointedFinpartition s P).part none =
      insert (none : Option α) ((s \ P.parts.sup id).image some) :=
  Finpartition.part_eq_of_mem _
    (by rw [parts_equivPointedFinpartition]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self _ _)

@[simp]
theorem parts_equivPointedFinpartition_symm (s : Finset α)
    (Q : Finpartition (insert (none : Option α) (s.image some))) :
    ((equivPointedFinpartition s).symm Q).parts =
      (Q.parts.erase (Q.part none)).image fun C ↦ s.filter fun a ↦ some a ∈ C := rfl

/-- `equivPointedFinpartition s` increases the block count by `1`. -/
theorem card_parts_equivPointedFinpartition (s : Finset α) (P : PartialFinpartition s) :
    #(equivPointedFinpartition s P).parts = #P.parts + 1 := by
  rw [parts_equivPointedFinpartition, Finset.card_insert_of_notMem (pointedBlock_notMem_image s P),
    Finset.card_image_of_injective _ (Finset.image_injective (Option.some_injective α))]

/-- `(equivPointedFinpartition s).symm` decreases the block count by `1`. -/
theorem card_parts_equivPointedFinpartition_symm (s : Finset α)
    (Q : Finpartition (insert (none : Option α) (s.image some))) :
    #((equivPointedFinpartition s).symm Q).parts = #Q.parts - 1 := by
  have h := card_parts_equivPointedFinpartition s ((equivPointedFinpartition s).symm Q)
  rw [(equivPointedFinpartition s).apply_symm_apply] at h; omega

@[simp]
theorem equivPointedFinpartition_empty (s : Finset α) :
    equivPointedFinpartition s (PartialFinpartition.empty s) = ⊤ := by
  ext C; rw [parts_equivPointedFinpartition,
    Finpartition.parts_top (Finset.insert_nonempty _ _).ne_empty,
    empty_parts, Finset.sup_empty, Finset.bot_eq_empty, Finset.sdiff_empty, Finset.image_empty]
  simp

@[simp]
theorem equivPointedFinpartition_symm_top (s : Finset α) :
    (equivPointedFinpartition s).symm ⊤ = PartialFinpartition.empty s := by
  rw [← equivPointedFinpartition_empty s, Equiv.symm_apply_apply]

private lemma card_insert_none_image_some (s : Finset α) :
    #(insert (none : Option α) (s.image some)) = #s + 1 := by
  have hnot : (none : Option α) ∉ s.image some := fun h ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h; exact Option.some_ne_none x hx
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective s (Option.some_injective α)]

/-- The number of partial finite partitions of `s` with exactly `k` blocks equals
`(#s + 1).stirlingSecond (k + 1)`. -/
theorem card_filter_card_parts_eq (s : Finset α) (k : ℕ) :
    #{P : PartialFinpartition s | #P.parts = k} = (#s + 1).stirlingSecond (k + 1) := by
  rw [← card_insert_none_image_some s, ← Finpartition.card_filter_card_parts_eq]
  refine Finset.card_bij (fun P _ ↦ equivPointedFinpartition s P)
    (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ (equivPointedFinpartition s).injective h) fun Q hQ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rw [card_parts_equivPointedFinpartition, hP]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    refine ⟨(equivPointedFinpartition s).symm Q, ?_,
      (equivPointedFinpartition s).apply_symm_apply Q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      card_parts_equivPointedFinpartition_symm, hQ]; omega

/-- The total number of partial finite partitions of `s` equals `(#s + 1).bell`. -/
theorem card_eq_bell (s : Finset α) : Fintype.card (PartialFinpartition s) = (#s + 1).bell := by
  rw [Fintype.card_congr (equivPointedFinpartition s), Finpartition.card_finpartition,
    card_insert_none_image_some s]

/-- The number of nonempty partial finite partitions of `s` (`1 ≤ #P.parts`) equals
`(#s + 1).bell - 1`. -/
theorem card_filter_one_le_card_parts (s : Finset α) :
    #{P : PartialFinpartition s | 1 ≤ #P.parts} = (#s + 1).bell - 1 := by
  have hzero : #{P : PartialFinpartition s | ¬ 1 ≤ #P.parts} = 1 := by
    have hset : ({P : PartialFinpartition s | ¬ 1 ≤ #P.parts} : Finset _) =
        {PartialFinpartition.empty s} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff,
        Finset.card_eq_zero, parts_eq_empty_iff, Finset.mem_singleton]
    rw [hset, Finset.card_singleton]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (PartialFinpartition s))) (fun P ↦ 1 ≤ #P.parts)
  rw [Finset.card_univ, card_eq_bell s, hzero] at htot; omega

/-- The number of nonempty partial finite partitions of `s` equals
`∑ k ∈ Finset.Icc 1 (#s), (#s + 1).stirlingSecond (k + 1)`. -/
theorem card_filter_one_le_card_parts_eq_sum (s : Finset α) :
    #{P : PartialFinpartition s | 1 ≤ #P.parts} =
      ∑ k ∈ Finset.Icc 1 (#s), (#s + 1).stirlingSecond (k + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.Icc 1 (#s))
    fun P hP ↦ Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hP).2, P.card_parts_le_card⟩]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← card_filter_card_parts_eq s k]; congr 1; ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_Icc.1 hk).1, h⟩⟩

end PointedEquiv

/-! ### Involution-symmetric and swap-symmetric partial partitions -/

section BlockFixed
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- A partial finite partition `P` is block-fixed under a permutation `f : Equiv.Perm α` if every
block `B ∈ P.parts` satisfies `B.image f = B`. -/
def IsBlockFixed (f : Equiv.Perm α) {s : Finset α} (P : PartialFinpartition s) : Prop :=
  ∀ B ∈ P.parts, B.image f = B

/-- Definitional unfolding of `PartialFinpartition.IsBlockFixed`. -/
theorem isBlockFixed_def (f : Equiv.Perm α) (P : PartialFinpartition s) :
    P.IsBlockFixed f = ∀ B ∈ P.parts, B.image f = B := rfl

@[simp, grind =]
theorem isBlockFixed_iff {f : Equiv.Perm α} {P : PartialFinpartition s} :
    P.IsBlockFixed f ↔ ∀ B ∈ P.parts, B.image f = B := Iff.rfl

/-- Decidability of `PartialFinpartition.IsBlockFixed`. -/
instance instDecidableIsBlockFixed (f : Equiv.Perm α) (P : PartialFinpartition s) :
    Decidable (P.IsBlockFixed f) := decidable_of_iff' _ isBlockFixed_iff

/-- Every partial finite partition is block-fixed under the identity permutation `1`. -/
theorem isBlockFixed_one (P : PartialFinpartition s) : P.IsBlockFixed 1 := fun _ _ ↦ by simp

/-- The empty partial finite partition is block-fixed under every permutation. -/
theorem isBlockFixed_empty (f : Equiv.Perm α) (s : Finset α) :
    (PartialFinpartition.empty s).IsBlockFixed f := fun _ hB ↦ False.elim (Finset.notMem_empty _ hB)

/-- Block-fixing permutations of `P` are closed under composition. -/
theorem isBlockFixed_mul {f g : Equiv.Perm α} {P : PartialFinpartition s}
    (hf : P.IsBlockFixed f) (hg : P.IsBlockFixed g) : P.IsBlockFixed (f * g) := fun B hB ↦ by
  rw [Equiv.Perm.coe_mul, ← Finset.image_image, hg B hB, hf B hB]

/-- Block-fixing permutations of `P` are closed under inversion. -/
theorem isBlockFixed_inv {f : Equiv.Perm α} {P : PartialFinpartition s}
    (hf : P.IsBlockFixed f) : P.IsBlockFixed f⁻¹ := fun B hB ↦ by
  have h := congrArg (Finset.image (f⁻¹ : Equiv.Perm α)) (hf B hB)
  rw [Finset.image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
    Finset.image_id] at h
  exact h.symm

end BlockFixed

section SwapSymm
variable {α : Type*} [DecidableEq α] {s : Finset (α × α)}

/-- A partial finite partition `P` of `s : Finset (α × α)` is swap-symmetric if every block
`B ∈ P.parts` satisfies `B.image Prod.swap = B`. -/
def IsSymm {s : Finset (α × α)} (P : PartialFinpartition s) : Prop :=
  ∀ B ∈ P.parts, B.image Prod.swap = B

/-- Definitional unfolding of `PartialFinpartition.IsSymm`. -/
theorem isSymm_def (P : PartialFinpartition s) :
    P.IsSymm = ∀ B ∈ P.parts, B.image Prod.swap = B := rfl

@[simp, grind =]
theorem isSymm_iff {P : PartialFinpartition s} :
    P.IsSymm ↔ ∀ B ∈ P.parts, B.image Prod.swap = B := Iff.rfl

/-- Swap symmetry is `IsBlockFixed` for the coordinate-swap permutation `Equiv.prodComm α α`. -/
theorem isSymm_iff_isBlockFixed {P : PartialFinpartition s} :
    P.IsSymm ↔ P.IsBlockFixed (Equiv.prodComm α α) := Iff.rfl

/-- Decidability of `PartialFinpartition.IsSymm`. -/
instance instDecidableIsSymm (P : PartialFinpartition s) : Decidable P.IsSymm :=
  decidable_of_iff' _ isSymm_iff

/-- The empty partial finite partition of `s : Finset (α × α)` is swap-symmetric. -/
theorem isSymm_empty (s : Finset (α × α)) : (PartialFinpartition.empty s).IsSymm :=
  fun _ hB ↦ False.elim (Finset.notMem_empty _ hB)

end SwapSymm

section Sym2Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma image_mk_filter_sym2 (C : Finset (Sym2 α)) :
    (Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ C).image Sym2.mk.uncurry = C := by
  ext z; induction z with | _ x y =>
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.uncurry_apply_pair, Prod.exists]
  exact ⟨fun ⟨_, _, hab, heq⟩ ↦ heq ▸ hab, fun h ↦ ⟨x, y, h, rfl⟩⟩

private lemma filter_sym2_image_mk {B : Finset (α × α)} (hB : B.image Prod.swap = B) :
    (Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ B.image Sym2.mk.uncurry) = B := by
  ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Function.uncurry_apply_pair, Prod.exists, Sym2.eq_iff]
  refine ⟨?_, fun hxy ↦ ⟨x, y, hxy, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hab
  · rw [← hB]; exact Finset.mem_image.2 ⟨(a, b), hab, rfl⟩

/-- Canonical equivalence between swap-symmetric partial partitions of `α × α` and partial
partitions of `Sym2 α`. -/
def symmEquivSym2 :
    {P : PartialFinpartition (Finset.univ : Finset (α × α)) // P.IsSymm} ≃
      PartialFinpartition (Finset.univ : Finset (Sym2 α)) where
  toFun P :=
    { parts := P.val.parts.image (Finset.image Sym2.mk.uncurry)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
        refine Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ hne ?_; induction z with | _ x y =>
        have h₁ : (x, y) ∈ Finset.univ.filter fun p : α × α ↦
            s(p.1, p.2) ∈ B₁.image Sym2.mk.uncurry := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₁⟩
        have h₂ : (x, y) ∈ Finset.univ.filter fun p : α × α ↦
            s(p.1, p.2) ∈ B₂.image Sym2.mk.uncurry := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₂⟩
        rw [filter_sym2_image_mk (P.property B₁ hB₁)] at h₁
        rw [filter_sym2_image_mk (P.property B₂ hB₂)] at h₂
        rw [P.val.eq_of_mem_parts hB₁ hB₂ h₁ h₂]
      sup_le := Finset.subset_univ _
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
        obtain ⟨p, hp⟩ := P.val.nonempty_of_mem_parts hB
        exact Finset.notMem_empty s(p.1, p.2) (hBe ▸ Finset.mem_image_of_mem Sym2.mk.uncurry hp) }
  invFun Q :=
    ⟨{ parts := Q.parts.image fun C ↦ Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ C
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
         obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
         obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
         refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
         rw [Q.eq_of_mem_parts hC₁ hC₂ (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2]
       sup_le := Finset.subset_univ _
       bot_notMem := by
         rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨C, hC, hCe⟩
         obtain ⟨z, hz⟩ := Q.nonempty_of_mem_parts hC; induction z with | _ x y =>
         exact Finset.notMem_empty (x, y) (hCe ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩) },
      fun B hB ↦ by
        obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hB; ext ⟨x, y⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq]
        refine ⟨fun ⟨_, _, hab, hy, hx⟩ ↦ ?_, fun hxy ↦ ⟨y, x, ?_, rfl, rfl⟩⟩
        · subst hy hx; rwa [Sym2.eq_swap] at hab
        · rwa [Sym2.eq_swap] ⟩
  left_inv P := Subtype.ext <| ext_parts fun B ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]
    exact ⟨fun ⟨A, hA, hAB⟩ ↦ by
        change (Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ A.image Sym2.mk.uncurry) = B
          at hAB
        rwa [← hAB, filter_sym2_image_mk (P.property A hA)],
      fun hB ↦ ⟨B, hB, filter_sym2_image_mk (P.property B hB)⟩⟩
  right_inv Q := ext_parts fun C ↦ by
    dsimp only; rw [Finset.image_image]
    simp only [Finset.mem_image, Function.comp_apply, image_mk_filter_sym2]
    exact ⟨fun ⟨D, hD, hDC⟩ ↦ hDC ▸ hD, fun hC ↦ ⟨C, hC, rfl⟩⟩

@[simp]
theorem parts_symmEquivSym2
    (P : {P : PartialFinpartition (Finset.univ : Finset (α × α)) // P.IsSymm}) :
    (symmEquivSym2 P).parts = P.val.parts.image (Finset.image Sym2.mk.uncurry) := rfl

@[simp]
theorem parts_symmEquivSym2_symm (Q : PartialFinpartition (Finset.univ : Finset (Sym2 α))) :
    ((symmEquivSym2 (α := α)).symm Q).val.parts =
      Q.parts.image fun C ↦ Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ C := rfl

/-- `symmEquivSym2` preserves the number of blocks. -/
theorem card_parts_symmEquivSym2
    (P : {P : PartialFinpartition (Finset.univ : Finset (α × α)) // P.IsSymm}) :
    #(symmEquivSym2 P).parts = #P.val.parts := by
  rw [parts_symmEquivSym2]; refine Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_
  have h := congrArg (fun C ↦ Finset.univ.filter fun p : α × α ↦ s(p.1, p.2) ∈ C) hEq
  rwa [filter_sym2_image_mk (P.property B₁ hB₁), filter_sym2_image_mk (P.property B₂ hB₂)] at h

/-- `(symmEquivSym2).symm` preserves the number of blocks. -/
theorem card_parts_symmEquivSym2_symm (Q : PartialFinpartition (Finset.univ : Finset (Sym2 α))) :
    #((symmEquivSym2 (α := α)).symm Q).val.parts = #Q.parts := by
  have h := card_parts_symmEquivSym2 ((symmEquivSym2 (α := α)).symm Q)
  rw [(symmEquivSym2 (α := α)).apply_symm_apply] at h; exact h.symm

omit [DecidableEq α] in
private lemma card_univ_sym2 :
    #(Finset.univ : Finset (Sym2 α)) = Fintype.card α * (Fintype.card α + 1) / 2 := by
  rw [Finset.card_univ, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- For a finite type `α` of cardinality `r`, the number of swap-symmetric partial partitions of
`Finset.univ : Finset (α × α)` with `k` blocks equals
`(r * (r + 1) / 2 + 1).stirlingSecond (k + 1)`. -/
theorem card_filter_isSymm_card_parts_eq (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (α × α)) | P.IsSymm ∧ #P.parts = k} =
      (Fintype.card α * (Fintype.card α + 1) / 2 + 1).stirlingSecond (k + 1) := by
  rw [← card_univ_sym2, ← card_filter_card_parts_eq (Finset.univ : Finset (Sym2 α)) k]
  refine Finset.card_bij (fun P hP ↦ symmEquivSym2 ⟨P, (Finset.mem_filter.1 hP).2.1⟩)
    (fun P hP ↦ ?_)
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val ((symmEquivSym2 (α := α)).injective hEq))
    fun Q hQ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rw [card_parts_symmEquivSym2, hP.2]
  · refine ⟨((symmEquivSym2 (α := α)).symm Q).val, ?_, (symmEquivSym2 (α := α)).apply_symm_apply Q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    exact ⟨((symmEquivSym2 (α := α)).symm Q).property, (card_parts_symmEquivSym2_symm Q).trans hQ⟩

/-- For a finite type `α` of cardinality `r`, the total number of swap-symmetric partial partitions
of `Finset.univ : Finset (α × α)` equals `(r * (r + 1) / 2 + 1).bell`. -/
theorem card_filter_isSymm :
    #{P : PartialFinpartition (Finset.univ : Finset (α × α)) | P.IsSymm} =
      (Fintype.card α * (Fintype.card α + 1) / 2 + 1).bell := by
  rw [← card_univ_sym2, ← card_eq_bell (Finset.univ : Finset (Sym2 α)), ← Fintype.card_subtype]
  exact Fintype.card_congr (symmEquivSym2 (α := α))

end Sym2Equiv

end PartialFinpartition

/-! ### Self-dual matching-orthogonal partitions (OEIS A075497) -/

namespace Finpartition

section SelfDualOrthogonalHelpers
variable {α : Type*}

private lemma dual_dual_eq [DecidableEq α] (B : Finset (α × Bool)) :
    (B.image (Prod.map id not)).image (Prod.map id not) = B := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun x _ ↦ by cases x; simp).trans Finset.image_id

private lemma even_card_of_fpf_invol {β : Type*} :
    ∀ (n : ℕ) (s : Finset β) (g : β → β), #s = n →
      (∀ x ∈ s, g x ∈ s) → (∀ x ∈ s, g (g x) = x) → (∀ x ∈ s, g x ≠ x) → Even #s := by
  classical
  intro n; refine Nat.strong_induction_on n fun n ih s g _ hmem hinvol hne ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hgx : g x ∈ s.erase x := Finset.mem_erase.2 ⟨hne x hx, hmem x hx⟩
    have hcard : #s = #((s.erase x).erase (g x)) + 2 := by
      have h1 := Finset.card_erase_add_one hx; have h2 := Finset.card_erase_add_one hgx; omega
    have hmem' : ∀ y ∈ (s.erase x).erase (g x), g y ∈ (s.erase x).erase (g x) := fun y hy ↦ by
      have hy1 := Finset.mem_erase.1 hy; have hy2 := Finset.mem_erase.1 hy1.2
      refine Finset.mem_erase.2 ⟨fun h ↦ hy2.1 ?_, Finset.mem_erase.2 ⟨fun h ↦ hy1.1 ?_,
        hmem y hy2.2⟩⟩
      · rw [← hinvol y hy2.2, h, hinvol x hx]
      · rw [← hinvol y hy2.2, h]
    rw [hcard]
    exact (ih #((s.erase x).erase (g x)) (by omega) ((s.erase x).erase (g x)) g rfl hmem'
      (fun y hy ↦ hinvol y (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2)
      (fun y hy ↦ hne y (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2)).add (by decide)

private def extBool [DecidableEq α] (A : Finset α) (r : α) (g : A.erase r → Bool) (a : α) : Bool :=
  if h : a ∈ A.erase r then g ⟨a, h⟩ else false

private lemma extBool_self [DecidableEq α] (A : Finset α) (r : α) (g : A.erase r → Bool) :
    extBool A r g r = false := by simp [extBool]

private lemma extBool_of_mem_erase [DecidableEq α] {A : Finset α} {r : α} (g : A.erase r → Bool)
    {a : α} (ha : a ∈ A.erase r) : extBool A r g a = g ⟨a, ha⟩ := by simp [extBool, ha]

private def orientBlock [DecidableEq α] (A : Finset α) (r : α) (g : A.erase r → Bool)
    (sgn : Bool) : Finset (α × Bool) :=
  A.image fun a ↦ (a, xor sgn (extBool A r g a))

private lemma mem_orientBlock [DecidableEq α] {A : Finset α} {r : α} {g : A.erase r → Bool}
    {sgn : Bool} {a : α} {b : Bool} :
    (a, b) ∈ orientBlock A r g sgn ↔ a ∈ A ∧ b = xor sgn (extBool A r g a) := by
  simp only [orientBlock, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨x, hx, hxa, hxb⟩ ↦ ⟨hxa ▸ hx, hxa ▸ hxb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨a, ha, rfl, hb.symm⟩⟩

private lemma image_dual_orientBlock [DecidableEq α] (A : Finset α) (r : α) (g : A.erase r → Bool)
    (sgn : Bool) : (orientBlock A r g sgn).image (Prod.map id not) = orientBlock A r g (!sgn) := by
  rw [orientBlock, orientBlock, Finset.image_image]; refine Finset.image_congr fun a _ ↦ ?_
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  cases sgn <;> cases extBool A r g a <;> rfl

private lemma image_fst_orientBlock [DecidableEq α] (A : Finset α) (r : α) (g : A.erase r → Bool)
    (sgn : Bool) : (orientBlock A r g sgn).image Prod.fst = A := by
  rw [orientBlock, Finset.image_image]
  exact (Finset.image_congr fun _ _ ↦ rfl).trans (Finset.image_id (s := A))

end SelfDualOrthogonalHelpers

section SelfDualOrthogonal
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A partition `P` of `Finset.univ : Finset (α × Bool)` is self-dual matching-orthogonal if `P` is
preserved setwise under coordinatewise Boolean negation `Prod.map id not` and no block of `P`
contains both `(a, false)` and `(a, true)` for any `a : α`. -/
def IsSelfDualOrthogonal (P : Finpartition (Finset.univ : Finset (α × Bool))) : Prop :=
  (∀ B ∈ P.parts, B.image (Prod.map id not) ∈ P.parts) ∧
    (∀ B ∈ P.parts, ∀ a : α, ¬ ((a, false) ∈ B ∧ (a, true) ∈ B))

/-- Definitional unfolding of `Finpartition.IsSelfDualOrthogonal`. -/
theorem isSelfDualOrthogonal_def (P : Finpartition (Finset.univ : Finset (α × Bool))) :
    P.IsSelfDualOrthogonal =
      ((∀ B ∈ P.parts, B.image (Prod.map id not) ∈ P.parts) ∧
        (∀ B ∈ P.parts, ∀ a : α, ¬ ((a, false) ∈ B ∧ (a, true) ∈ B))) := rfl

@[simp, grind =]
theorem isSelfDualOrthogonal_iff {P : Finpartition (Finset.univ : Finset (α × Bool))} :
    P.IsSelfDualOrthogonal ↔
      (∀ B ∈ P.parts, B.image (Prod.map id not) ∈ P.parts) ∧
        (∀ B ∈ P.parts, ∀ a : α, ¬ ((a, false) ∈ B ∧ (a, true) ∈ B)) := Iff.rfl

/-- Decidability of `Finpartition.IsSelfDualOrthogonal`. -/
instance instDecidableIsSelfDualOrthogonal
    (P : Finpartition (Finset.univ : Finset (α × Bool))) : Decidable P.IsSelfDualOrthogonal :=
  decidable_of_iff' _ isSelfDualOrthogonal_iff

private lemma dual_ne_self_of_isSelfDualOrthogonal
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal)
    {B : Finset (α × Bool)} (hB : B ∈ P.parts) : B.image (Prod.map id not) ≠ B := by
  intro heq; obtain ⟨⟨a, b⟩, hab⟩ := P.nonempty_of_mem_parts hB
  have hswap : (a, !b) ∈ B := by rw [← heq]; exact Finset.mem_image.2 ⟨(a, b), hab, rfl⟩
  cases b with
  | false => exact hP.2 B hB a ⟨hab, hswap⟩
  | true => exact hP.2 B hB a ⟨hswap, hab⟩

/-- Every self-dual matching-orthogonal partition of `α × Bool` has an even number of blocks. -/
theorem IsSelfDualOrthogonal.even_card_parts
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal) :
    Even #P.parts :=
  even_card_of_fpf_invol #P.parts P.parts (Finset.image (Prod.map id not)) rfl
    (fun _ hB ↦ hP.1 _ hB) (fun B _ ↦ dual_dual_eq B)
    (fun _ hB ↦ dual_ne_self_of_isSelfDualOrthogonal hP hB)

private lemma isSelfDualOrthogonal_eq_or_dual_of_fst_mem
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal)
    {B₁ B₂ : Finset (α × Bool)} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) {a : α}
    (ha₁ : a ∈ B₁.image Prod.fst) (ha₂ : a ∈ B₂.image Prod.fst) :
    B₂ = B₁ ∨ B₂ = B₁.image (Prod.map id not) := by
  obtain ⟨⟨a₁, b₁⟩, h₁, haeq₁⟩ := Finset.mem_image.1 ha₁
  obtain ⟨⟨a₂, b₂⟩, h₂, haeq₂⟩ := Finset.mem_image.1 ha₂
  dsimp only at haeq₁ haeq₂; have ha12 : a₂ = a₁ := haeq₂.trans haeq₁.symm; subst ha12
  cases b₁ <;> cases b₂
  · exact Or.inl (P.eq_of_mem_parts hB₂ hB₁ h₂ h₁)
  · exact Or.inr (P.eq_of_mem_parts hB₂ (hP.1 B₁ hB₁) h₂
      (Finset.mem_image.2 ⟨(a₂, false), h₁, rfl⟩))
  · exact Or.inr (P.eq_of_mem_parts hB₂ (hP.1 B₁ hB₁) h₂
      (Finset.mem_image.2 ⟨(a₂, true), h₁, rfl⟩))
  · exact Or.inl (P.eq_of_mem_parts hB₂ hB₁ h₂ h₁)

private def projBase {P : Finpartition (Finset.univ : Finset (α × Bool))}
    (hP : P.IsSelfDualOrthogonal) : Finpartition (Finset.univ : Finset α) where
  parts := P.parts.image (Finset.image Prod.fst)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₁)
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₂)
    refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
    rcases isSelfDualOrthogonal_eq_or_dual_of_fst_mem hP hB₁ hB₂ ha₁ ha₂ with rfl | rfl
    · rfl
    · rw [Finset.image_image]; exact (Finset.image_congr fun _ _ ↦ rfl).symm
  sup_parts := by
    ext a; simp only [Finset.sup_image, Finset.mem_sup, Finset.mem_univ, iff_true]
    obtain ⟨B, hB, haB⟩ := P.exists_mem (Finset.mem_univ (a, false))
    exact ⟨B, hB, Finset.mem_image.2 ⟨(a, false), haB, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
    exact Finset.notMem_empty p.1 (hBe ▸ Finset.mem_image_of_mem Prod.fst hp)

private lemma card_parts_eq_two_mul_projBase
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal) :
    #P.parts = 2 * #(projBase hP).parts := by
  rw [Finset.card_eq_sum_card_fiberwise (t := (projBase hP).parts)
    (fun B (hB : B ∈ P.parts) ↦ Finset.mem_image_of_mem _ hB)]
  have hfib : ∀ A ∈ (projBase hP).parts, #{B ∈ P.parts | B.image Prod.fst = A} = 2 := by
    intro A hA; obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.1 hA
    have hset : {B ∈ P.parts | B.image Prod.fst = B₀.image Prod.fst} =
        {B₀, B₀.image (Prod.map id not)} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hB, hfst⟩ ↦ ?_, ?_⟩
      · obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
        exact isSelfDualOrthogonal_eq_or_dual_of_fst_mem hP hB₀ hB
          (hfst ▸ Finset.mem_image_of_mem Prod.fst hp) (Finset.mem_image_of_mem Prod.fst hp)
      · rintro (rfl | rfl)
        · exact ⟨hB₀, rfl⟩
        · refine ⟨hP.1 B₀ hB₀, ?_⟩; rw [Finset.image_image]; exact Finset.image_congr fun _ _ ↦ rfl
    rw [hset, Finset.card_pair (dual_ne_self_of_isSelfDualOrthogonal hP hB₀).symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private noncomputable def blockRep (Q : Finpartition (Finset.univ : Finset α)) (A : Q.parts) : α :=
  (Q.nonempty_of_mem_parts A.property).choose

private lemma blockRep_mem (Q : Finpartition (Finset.univ : Finset α)) (A : Q.parts) :
    blockRep Q A ∈ A.val := (Q.nonempty_of_mem_parts A.property).choose_spec

private noncomputable def liftSDOPart (Q : Finpartition (Finset.univ : Finset α))
    (f : ∀ A : Q.parts, A.val.erase (blockRep Q A) → Bool) :
    Finpartition (Finset.univ : Finset (α × Bool)) where
  parts := (Q.parts.attach ×ˢ Finset.univ).image fun p ↦
    orientBlock p.1.val (blockRep Q p.1) (f p.1) p.2
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨⟨A₁, s₁⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨⟨A₂, s₂⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun ⟨a, b⟩ hp₁ hp₂ ↦ hne ?_
    have hA : A₁ = A₂ := Subtype.ext (Q.eq_of_mem_parts A₁.property A₂.property
      (image_fst_orientBlock A₁.val (blockRep Q A₁)
          (f A₁) s₁ ▸ Finset.mem_image_of_mem Prod.fst hp₁)
      (image_fst_orientBlock A₂.val (blockRep Q A₂)
          (f A₂) s₂ ▸ Finset.mem_image_of_mem Prod.fst hp₂))
    subst hA
    have h12 := (mem_orientBlock.1 hp₁).2.symm.trans (mem_orientBlock.1 hp₂).2
    dsimp only at h12
    have hs : s₁ = s₂ := by
      cases s₁ <;> cases s₂ <;> cases hex : extBool A₁.val (blockRep Q A₁) (f A₁) a <;>
        simp only [hex, Bool.false_xor, Bool.true_xor] at h12 <;> first | rfl | cases h12
    subst hs; rfl
  sup_parts := by
    ext ⟨a, b⟩; simp only [Finset.sup_image, Finset.mem_sup, Finset.mem_product, Finset.mem_attach,
      Finset.mem_univ, true_and, and_true, Prod.exists, iff_true]
    obtain ⟨A, hA, haA⟩ := Q.exists_mem (Finset.mem_univ a); let A' : Q.parts := ⟨A, hA⟩
    refine ⟨A', xor b (extBool A'.val (blockRep Q A') (f A') a), ?_⟩
    dsimp only [Function.comp_apply, id_eq]; rw [mem_orientBlock]; refine ⟨haA, ?_⟩
    cases b <;> cases extBool A'.val (blockRep Q A') (f A') a <;> rfl
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨⟨A, s⟩, -, hBe⟩
    have hfst := congrArg (Finset.image Prod.fst) hBe
    rw [image_fst_orientBlock, Finset.image_empty] at hfst; exact Q.ne_empty A.property hfst

private lemma mem_parts_liftSDOPart (Q : Finpartition (Finset.univ : Finset α))
    (f : ∀ A : Q.parts, A.val.erase (blockRep Q A) → Bool) (A : Q.parts) (s : Bool) :
    orientBlock A.val (blockRep Q A) (f A) s ∈ (liftSDOPart Q f).parts :=
  Finset.mem_image.2 ⟨(A, s), Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩

private lemma liftSDOPart_isSDO (Q : Finpartition (Finset.univ : Finset α))
    (f : ∀ A : Q.parts, A.val.erase (blockRep Q A) → Bool) :
    (liftSDOPart Q f).IsSelfDualOrthogonal := by
  refine ⟨fun B hB ↦ ?_, fun B hB a ⟨hfalse, htrue⟩ ↦ ?_⟩
  · obtain ⟨⟨A, s⟩, -, rfl⟩ := Finset.mem_image.1 hB
    rw [image_dual_orientBlock]; exact mem_parts_liftSDOPart Q f A (!s)
  · obtain ⟨⟨A, s⟩, -, rfl⟩ := Finset.mem_image.1 hB
    exact absurd ((mem_orientBlock.1 hfalse).2.trans (mem_orientBlock.1 htrue).2.symm) (by decide)

private lemma projBase_liftSDOPart (Q : Finpartition (Finset.univ : Finset α))
    (f : ∀ A : Q.parts, A.val.erase (blockRep Q A) → Bool) :
    projBase (liftSDOPart_isSDO Q f) = Q := by
  ext A; simp only [projBase, Finset.mem_image]
  refine ⟨?_, fun hA ↦ ⟨_, mem_parts_liftSDOPart Q f ⟨A, hA⟩ false, image_fst_orientBlock _ _ _ _⟩⟩
  rintro ⟨B, hB, rfl⟩; obtain ⟨⟨A', s⟩, -, rfl⟩ := Finset.mem_image.1 hB
  rw [image_fst_orientBlock]; exact A'.property

private lemma mem_sdo_block_iff
    {P : Finpartition (Finset.univ : Finset (α × Bool))} (hP : P.IsSelfDualOrthogonal)
    {B₀ : Finset (α × Bool)} (hB₀ : B₀ ∈ P.parts) {A : Finset α}
    (hB₀_fst : B₀.image Prod.fst = A) {x : α} {y : Bool} :
    (x, y) ∈ B₀ ↔ x ∈ A ∧ y = decide ((x, true) ∈ B₀) := by
  refine ⟨fun hxy ↦ ⟨hB₀_fst ▸ Finset.mem_image_of_mem Prod.fst hxy, ?_⟩, fun ⟨hxA, hy⟩ ↦ ?_⟩
  · cases y with
    | true => simp [hxy]
    | false => have hnt : (x, true) ∉ B₀ := fun ht ↦ hP.2 B₀ hB₀ x ⟨hxy, ht⟩; simp [hnt]
  · obtain ⟨⟨x', y'⟩, hx'B, hx'eq⟩ := Finset.mem_image.1 (hB₀_fst ▸ hxA)
    dsimp only at hx'eq; rw [hx'eq] at hx'B
    cases y' with
    | true => exact (by simpa [hx'B] using hy : y = true) ▸ hx'B
    | false =>
      have hnt : (x, true) ∉ B₀ := fun ht ↦ hP.2 B₀ hB₀ x ⟨hx'B, ht⟩
      exact (by simpa [hnt] using hy : y = false) ▸ hx'B

private noncomputable def sdoFiberEquiv (Q : Finpartition (Finset.univ : Finset α)) :
    {P : Finpartition (Finset.univ : Finset (α × Bool)) //
        ∃ hP : P.IsSelfDualOrthogonal, projBase hP = Q} ≃
      (∀ A : Q.parts, A.val.erase (blockRep Q A) → Bool) where
  toFun P A x := decide ((x.val, true) ∈ P.val.part (blockRep Q A, false))
  invFun f := ⟨liftSDOPart Q f, liftSDOPart_isSDO Q f, projBase_liftSDOPart Q f⟩
  left_inv P := Subtype.ext <| Finpartition.ext_of_part fun ⟨a, b⟩ _ ↦ by
    obtain ⟨hP, hPQ⟩ := P.property
    let A : Q.parts := ⟨Q.part a, Q.part_mem.2 (Finset.mem_univ a)⟩
    let r := blockRep Q A; have haA : a ∈ A.val := Q.mem_part (Finset.mem_univ a)
    let B₀ := P.val.part (r, false)
    have hB₀_mem : B₀ ∈ P.val.parts := P.val.part_mem.2 (Finset.mem_univ (r, false))
    have hr_false : (r, false) ∈ B₀ := P.val.mem_part (Finset.mem_univ (r, false))
    have hB₀_fst : B₀.image Prod.fst = A.val :=
      Q.eq_of_mem_parts (hPQ ▸ Finset.mem_image_of_mem _ hB₀_mem) A.property
        (Finset.mem_image_of_mem Prod.fst hr_false) (blockRep_mem Q A)
    let f : A.val.erase r → Bool := fun x ↦ decide ((x.val, true) ∈ B₀)
    have hB₀_eq : B₀ = orientBlock A.val r f false := by
      ext ⟨x, y⟩; rw [mem_sdo_block_iff hP hB₀_mem hB₀_fst, mem_orientBlock]
      refine and_congr_right fun hxA ↦ ?_
      by_cases hxr : x = r
      · rw [hxr]; have hnt : (r, true) ∉ B₀ := fun ht ↦ hP.2 B₀ hB₀_mem r ⟨hr_false, ht⟩
        simp [extBool_self, hnt]
      · simp [extBool_of_mem_erase f (Finset.mem_erase.2 ⟨hxr, hxA⟩), f]
    have hB₁_eq : B₀.image (Prod.map id not) = orientBlock A.val r f true := by
      rw [hB₀_eq, image_dual_orientBlock]; rfl
    let L := liftSDOPart Q (fun A' x' ↦ decide ((x'.val, true) ∈ P.val.part (blockRep Q A', false)))
    by_cases hb : b = xor false (extBool A.val r f a)
    · have hab1 : (a, b) ∈ orientBlock A.val r f false := mem_orientBlock.2 ⟨haA, hb⟩
      rw [Finpartition.part_eq_of_mem L (mem_parts_liftSDOPart Q _ A false) hab1,
        Finpartition.part_eq_of_mem (a := (a, b)) P.val hB₀_mem (hB₀_eq ▸ hab1), hB₀_eq]
    · have hb' : b = xor true (extBool A.val r f a) := by
        cases b <;> cases hx : extBool A.val r f a <;> simp [hx] at hb ⊢
      have hab1 : (a, b) ∈ orientBlock A.val r f true := mem_orientBlock.2 ⟨haA, hb'⟩
      rw [Finpartition.part_eq_of_mem L (mem_parts_liftSDOPart Q _ A true) hab1,
        Finpartition.part_eq_of_mem (a := (a, b)) P.val (hP.1 B₀ hB₀_mem) (hB₁_eq ▸ hab1), hB₁_eq]
  right_inv f := funext fun A ↦ funext fun x ↦ by
    have hr_mem : (blockRep Q A, false) ∈ orientBlock A.val (blockRep Q A) (f A) false :=
      mem_orientBlock.2 ⟨blockRep_mem Q A, by rw [extBool_self]; rfl⟩
    have hpart : (liftSDOPart Q f).part (blockRep Q A, false) =
        orientBlock A.val (blockRep Q A) (f A) false :=
      Finpartition.part_eq_of_mem (liftSDOPart Q f) (mem_parts_liftSDOPart Q f A false) hr_mem
    have hxA : x.val ∈ A.val := (Finset.mem_erase.1 x.property).2
    simp only [hpart, mem_orientBlock, hxA, extBool_of_mem_erase (f A) x.property, true_and]
    cases hfx : f A x <;> decide

/-- For any finite type `α` of cardinality `p` and any `q : ℕ`, the number of self-dual
matching-orthogonal partitions of `Finset.univ : Finset (α × Bool)` into `2 * q` blocks equals
`2 ^ (p - q) * p.stirlingSecond q`. -/
theorem card_filter_isSelfDualOrthogonal_card_parts_eq (q : ℕ) :
    #{P : Finpartition (Finset.univ : Finset (α × Bool)) |
        P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q} =
      2 ^ (Fintype.card α - q) * (Fintype.card α).stirlingSecond q := by
  classical
  let F : Finset (Finpartition (Finset.univ : Finset (α × Bool))) :=
    {P | P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q}
  let T : Finset (Finpartition (Finset.univ : Finset α)) := {Q | #Q.parts = q}
  let proj : Finpartition (Finset.univ : Finset (α × Bool)) →
      Finpartition (Finset.univ : Finset α) := fun P ↦
    if hP : P.IsSelfDualOrthogonal then projBase hP else ⊥
  have hmaps : ∀ P ∈ F, proj P ∈ T := fun P hP ↦ by
    obtain ⟨hSDO, hcard⟩ := (Finset.mem_filter.1 hP).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [proj, hSDO, ↓reduceDIte]
    have h2 := card_parts_eq_two_mul_projBase hSDO; omega
  rw [show #{P : Finpartition (Finset.univ : Finset (α × Bool)) |
      P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q} = #F from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ Q ∈ T, #{P ∈ F | proj P = Q} = 2 ^ (Fintype.card α - q) := fun Q hQ ↦ by
    have hQcard : #Q.parts = q := (Finset.mem_filter.1 hQ).2
    have heq_sub : #{P ∈ F | proj P = Q} =
        Fintype.card {P : Finpartition (Finset.univ : Finset (α × Bool)) //
          ∃ hP : P.IsSelfDualOrthogonal, projBase hP = Q} := by
      rw [← Fintype.card_coe ({P ∈ F | proj P = Q} : Finset _)]
      refine Fintype.card_congr
        { toFun := fun ⟨P, hP⟩ ↦ ⟨P, by
            have h1 := Finset.mem_filter.1 hP; have h2 := (Finset.mem_filter.1 h1.1).2
            have hproj := h1.2; simp only [proj, h2.1, ↓reduceDIte] at hproj; exact ⟨h2.1, hproj⟩⟩
          invFun := fun p ↦ ⟨p.val, by
            obtain ⟨hSDO, hproj⟩ := p.property
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSDO, ?_⟩, ?_⟩
            · rw [card_parts_eq_two_mul_projBase hSDO, hproj, hQcard]
            · simp only [proj, hSDO, ↓reduceDIte, hproj]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq_sub, Fintype.card_congr (sdoFiberEquiv Q), Fintype.card_pi]
    have hterm : ∀ A : Q.parts,
        Fintype.card (A.val.erase (blockRep Q A) → Bool) = 2 ^ (#A.val - 1) := fun A ↦ by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_erase_of_mem (blockRep_mem Q A)]
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
    have hsum_add : (∑ A : Q.parts, (#A.val - 1)) + #Q.parts = Fintype.card α := by
      calc (∑ A : Q.parts, (#A.val - 1)) + #Q.parts
          = ∑ A : Q.parts, (#A.val - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              smul_eq_mul, mul_one]
        _ = ∑ A : Q.parts, #A.val := Finset.sum_congr rfl fun A _ ↦
            Nat.sub_add_cancel (Q.nonempty_of_mem_parts A.property).card_pos
        _ = ∑ A ∈ Q.parts, #A := Finset.sum_coe_sort Q.parts (fun A ↦ #A)
        _ = Fintype.card α := by rw [Q.sum_card_parts, Finset.card_univ]
    rw [hQcard] at hsum_add
    rw [show ∑ A : Q.parts, (#A.val - 1) = Fintype.card α - q by omega]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, mul_comm, smul_eq_mul]
  congr 1; simpa [T] using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset α) q

/-- For any finite type `α` of cardinality `p`, the total number of self-dual matching-orthogonal
partitions of `Finset.univ : Finset (α × Bool)` equals
`∑ q ∈ Finset.range (p + 1), 2 ^ (p - q) * p.stirlingSecond q`. -/
theorem card_filter_isSelfDualOrthogonal :
    #{P : Finpartition (Finset.univ : Finset (α × Bool)) | P.IsSelfDualOrthogonal} =
      ∑ q ∈ Finset.range (Fintype.card α + 1),
        2 ^ (Fintype.card α - q) * (Fintype.card α).stirlingSecond q := by
  have hmaps : ∀ P ∈ ({P : Finpartition (Finset.univ : Finset (α × Bool)) |
      P.IsSelfDualOrthogonal} : Finset _), #P.parts / 2 ∈ Finset.range (Fintype.card α + 1) := by
    intro P _; rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle := P.card_parts_le_card
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hle; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← card_filter_isSelfDualOrthogonal_card_parts_eq q]; congr 1; ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hP, hdiv⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, heq⟩ ↦ ⟨hP, by omega⟩⟩
  obtain ⟨m, hm⟩ := hP.even_card_parts; omega

end SelfDualOrthogonal

end Finpartition

namespace Nat

/-- The number `selfDualOrthogonalCount p q` of self-dual matching-orthogonal partitions of
`Fin p × Bool` into `2 * q` blocks (OEIS A075497). -/
def selfDualOrthogonalCount (p q : ℕ) : ℕ :=
  #{P : Finpartition (Finset.univ : Finset (Fin p × Bool)) |
    P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q}

/-- Definitional unfolding of `Nat.selfDualOrthogonalCount`. -/
theorem selfDualOrthogonalCount_def (p q : ℕ) :
    selfDualOrthogonalCount p q =
      #{P : Finpartition (Finset.univ : Finset (Fin p × Bool)) |
        P.IsSelfDualOrthogonal ∧ #P.parts = 2 * q} := rfl

/-- Closed form `selfDualOrthogonalCount p q = 2 ^ (p - q) * p.stirlingSecond q`
(OEIS A075497). -/
theorem selfDualOrthogonalCount_eq (p q : ℕ) :
    selfDualOrthogonalCount p q = 2 ^ (p - q) * p.stirlingSecond q := by
  rw [selfDualOrthogonalCount_def, Finpartition.card_filter_isSelfDualOrthogonal_card_parts_eq,
    Fintype.card_fin]

/-- Base value `selfDualOrthogonalCount 0 0 = 1`. -/
@[simp, grind =]
theorem selfDualOrthogonalCount_zero_zero : selfDualOrthogonalCount 0 0 = 1 := by
  simp [selfDualOrthogonalCount_eq]

/-- Boundary vanishing `selfDualOrthogonalCount 0 (q + 1) = 0`. -/
@[simp, grind =]
theorem selfDualOrthogonalCount_zero_succ (q : ℕ) : selfDualOrthogonalCount 0 (q + 1) = 0 := by
  simp [selfDualOrthogonalCount_eq]

/-- Boundary vanishing `selfDualOrthogonalCount (p + 1) 0 = 0`. -/
@[simp, grind =]
theorem selfDualOrthogonalCount_succ_zero (p : ℕ) : selfDualOrthogonalCount (p + 1) 0 = 0 := by
  simp [selfDualOrthogonalCount_eq]

/-- Triangular recurrence
`a(p + 1, q + 1) = 2 * (q + 1) * a(p, q + 1) + a(p, q)` for `Nat.selfDualOrthogonalCount`. -/
theorem selfDualOrthogonalCount_succ_succ (p q : ℕ) :
    selfDualOrthogonalCount (p + 1) (q + 1) =
      2 * (q + 1) * selfDualOrthogonalCount p (q + 1) + selfDualOrthogonalCount p q := by
  simp only [selfDualOrthogonalCount_eq, Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ]
  rcases lt_or_ge p (q + 1) with hpq | hpq
  · simp [Nat.stirlingSecond_eq_zero_of_lt hpq]
  · have hsub : p - q = (p - (q + 1)) + 1 := by omega
    rw [mul_add, hsub, pow_succ]; ring

end Nat

/-! ### Non-vacuity and sharpness witnesses -/

namespace PartialFinpartition

/-- Concrete non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`:
verifies partial-partition counts, swap-symmetric and non-swap-symmetric partial partitions on
`Fin 2 × Fin 2`, small OEIS A075497 values (`2, 1` for `p = 2` and `4, 6, 1` for `p = 3`), and
explicit partitions satisfying and failing `Finpartition.IsSelfDualOrthogonal`. -/
theorem partialPartition_witnesses :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      Fintype.card (PartialFinpartition (Finset.univ : Finset (Fin 2))) = 5 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2)) | #P.parts = 1} = 3 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2)) | 1 ≤ #P.parts} = 4 ∧
      Fintype.card (PartialFinpartition (Finset.univ : Finset (Fin 3))) = 15 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 6 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          P.IsSymm ∧ #P.parts = 1} = 7 ∧
      (∃ P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)), ¬ P.IsSymm) ∧
      Nat.selfDualOrthogonalCount 2 1 = 2 ∧
      Nat.selfDualOrthogonalCount 2 2 = 1 ∧
      Nat.selfDualOrthogonalCount 3 1 = 4 ∧
      Nat.selfDualOrthogonalCount 3 2 = 6 ∧
      Nat.selfDualOrthogonalCount 3 3 = 1 ∧
      (∃ P : Finpartition (Finset.univ : Finset (Fin 2 × Bool)), P.IsSelfDualOrthogonal) ∧
      (∃ P : Finpartition (Finset.univ : Finset (Fin 2 × Bool)), ¬ P.IsSelfDualOrthogonal) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_eq_bell, Finset.card_univ, Fintype.card_fin, Nat.bell_eq_sum_stirlingSecond]; decide
  · rw [card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]; decide
  · rw [card_filter_one_le_card_parts, Finset.card_univ, Fintype.card_fin,
      Nat.bell_eq_sum_stirlingSecond]; decide
  · rw [card_eq_bell, Finset.card_univ, Fintype.card_fin, Nat.bell_eq_sum_stirlingSecond]; decide
  · rw [card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]; decide
  · rw [card_filter_isSymm_card_parts_eq, Fintype.card_fin]; decide
  · refine ⟨⟨{{((0 : Fin 2), (1 : Fin 2))}}, Finset.supIndep_singleton _ _,
        Finset.subset_univ _, by decide⟩, fun h ↦ ?_⟩
    have hmem := h {((0 : Fin 2), (1 : Fin 2))} (Finset.mem_singleton_self _)
    have h01 : ((1 : Fin 2), (0 : Fin 2)) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset _) := by
      rw [← hmem]
      exact Finset.mem_image.2 ⟨((0 : Fin 2), (1 : Fin 2)), Finset.mem_singleton_self _, rfl⟩
    exact absurd h01 (by decide)
  · rw [Nat.selfDualOrthogonalCount_eq]; decide
  · rw [Nat.selfDualOrthogonalCount_eq]; decide
  · rw [Nat.selfDualOrthogonalCount_eq]; decide
  · rw [Nat.selfDualOrthogonalCount_eq]; decide
  · rw [Nat.selfDualOrthogonalCount_eq]; decide
  · refine ⟨⊥, Finpartition.isSelfDualOrthogonal_iff.2 ⟨fun B hB ↦ ?_, fun B hB a ⟨h1, h2⟩ ↦ ?_⟩⟩
    · obtain ⟨⟨x, b⟩, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
      exact Finpartition.mem_bot_iff.2 ⟨(x, !b), Finset.mem_univ _, by simp⟩
    · obtain ⟨⟨x, b⟩, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact absurd (h1.2.trans h2.2.symm) (by decide)
  · refine ⟨⊤, fun h ↦ ?_⟩
    have htop : (Finset.univ : Finset (Fin 2 × Bool)) ∈
        (⊤ : Finpartition (Finset.univ : Finset (Fin 2 × Bool))).parts := by
      have hne : (Finset.univ : Finset (Fin 2 × Bool)) ≠ ∅ := by decide
      rw [Finpartition.parts_top hne]; exact Finset.mem_singleton_self _
    exact h.2 _ htop 0 ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end PartialFinpartition
