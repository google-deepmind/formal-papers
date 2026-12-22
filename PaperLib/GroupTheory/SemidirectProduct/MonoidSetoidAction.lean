module

public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.SetoidRank
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Symmetric Group Action, Block-Size Partitions, and Coarsening on Equivalence Relations

Order isomorphism between equivalence relations (`Setoid α`) and finite partitions
(`Finpartition (Finset.univ : Finset α)`) on finite types, the left action of the symmetric group
`Equiv.Perm α` on `Setoid α` by lattice automorphisms, the block-size integer partition invariants
`Setoid.blockPartition` and `Setoid.finBlockPartition` characterizing `Equiv.Perm`-orbits, canonical
partition representatives `Nat.Partition.canonicalSetoid`, and the multiset-merging coarsening
partial order `Nat.Partition.IsCoarser` lifting refinement in `Setoid (Fin n)`.

## Main declarations

- `Finpartition.toUnivSetoid`, `Finpartition.toUnivSetoid_def`, `Finpartition.toUnivSetoid_rel_iff`,
  `Finpartition.toUnivSetoid_le_toUnivSetoid_iff`: equivalence relation induced by a finite
  partition of `Finset.univ`.
- `Setoid.finpartitionOrderIso`, `Setoid.finpartitionOrderIso_def`,
  `Setoid.finpartitionOrderIso_symm_apply`, `Setoid.mem_part_finpartitionOrderIso_iff`,
  `Setoid.finpartitionOrderIso_bot`, `Setoid.finpartitionOrderIso_top`,
  `Setoid.card_parts_finpartitionOrderIso`: order isomorphism
  `Setoid α ≃o Finpartition (Finset.univ : Finset α)`.
- `Equiv.Perm.setoidOrderIso`, `Setoid.instMulActionPerm`, `Setoid.smul_def`,
  `Setoid.smul_rel_iff`, `Setoid.smul_bot`, `Setoid.smul_top`, `Setoid.smul_sup`,
  `Setoid.smul_inf`, `Setoid.smul_le_smul_iff`, `Setoid.numClasses_smul`,
  `Setoid.part_finpartitionOrderIso_smul`, `Setoid.parts_finpartitionOrderIso_smul`:
  left action of `Equiv.Perm α` on `Setoid α` by order automorphisms.
- `Setoid.blockPartition`, `Setoid.finBlockPartition`, `Setoid.parts_blockPartition`,
  `Setoid.parts_finBlockPartition`, `Setoid.parts_finBlockPartition_eq_parts_blockPartition`,
  `Setoid.mem_parts_finBlockPartition_iff`, `Setoid.card_parts_finBlockPartition`,
  `Setoid.finBlockPartition_bot`, `Setoid.finBlockPartition_eq_ones_iff`,
  `Setoid.finBlockPartition_top`, `Setoid.finBlockPartition_eq_indiscrete_iff`,
  `Setoid.blockPartition_smul`, `Setoid.finBlockPartition_smul`:
  block-size integer partitions of equivalence relations.
- `Setoid.blockPartition_eq_iff_exists_perm_smul`,
  `Setoid.finBlockPartition_eq_iff_exists_perm_smul`, `Nat.Partition.blockIndex`,
  `Nat.Partition.canonicalSetoid`, `Nat.Partition.finBlockPartition_canonicalSetoid`,
  `Setoid.finBlockPartition_surjective`:
  symmetric-group orbit characterization and canonical section on `Fin n`.
- `Nat.Partition.IsCoarser`, `Nat.Partition.isCoarser_def`, `Nat.Partition.isCoarser_iff`,
  `Setoid.isCoarser_finBlockPartition_of_le`, `Nat.Partition.exists_setoid_le_of_isCoarser`,
  `Nat.Partition.exists_setoid_ge_of_isCoarser`, `Nat.Partition.isCoarser_iff_exists_setoid_le`,
  `Nat.Partition.IsCoarser.refl`, `Nat.Partition.IsCoarser.trans`,
  `Nat.Partition.IsCoarser.antisymm`, `Nat.Partition.IsCoarser.card_parts_le`,
  `Nat.Partition.isCoarser_ones`, `Nat.Partition.ones_isCoarser_iff`,
  `Nat.Partition.indiscrete_isCoarser`, `Nat.Partition.isCoarser_indiscrete_iff`,
  `Nat.Partition.exists_strict_isCoarser_fin_four`,
  `Nat.Partition.exists_incomparable_isCoarser_fin_four`:
  integer-partition coarsening order, setoid lifting, and `n = 4` diamond witnesses.
-/

@[expose] public section

open scoped Finset

namespace Finpartition

section ToUnivSetoid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Equivalence relation on a finite type `α` induced by a finite partition `P` of `Finset.univ`,
relating `x` and `y` when `P.part x = P.part y`. -/
def toUnivSetoid (P : Finpartition (Finset.univ : Finset α)) : Setoid α :=
  Setoid.ker P.part

/-- Definitional formula for `Finpartition.toUnivSetoid` as `Setoid.ker P.part`. -/
theorem toUnivSetoid_def (P : Finpartition (Finset.univ : Finset α)) :
    P.toUnivSetoid = Setoid.ker P.part :=
  rfl

/-- Two elements are related by `P.toUnivSetoid` if and only if they lie in the same part of `P`.
-/
@[simp]
theorem toUnivSetoid_rel_iff {P : Finpartition (Finset.univ : Finset α)} {x y : α} :
    P.toUnivSetoid x y ↔ P.part x = P.part y :=
  Iff.rfl

/-- Two elements `x` and `y` are related by `P.toUnivSetoid` if and only if `y ∈ P.part x`. -/
theorem toUnivSetoid_rel_iff_mem_part {P : Finpartition (Finset.univ : Finset α)} {x y : α} :
    P.toUnivSetoid x y ↔ y ∈ P.part x := by
  rw [toUnivSetoid_rel_iff, eq_comm,
    P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)]

/-- `Finpartition.toUnivSetoid` reflects and preserves the refinement order. -/
@[simp]
theorem toUnivSetoid_le_toUnivSetoid_iff {P Q : Finpartition (Finset.univ : Finset α)} :
    P.toUnivSetoid ≤ Q.toUnivSetoid ↔ P ≤ Q := by
  rw [le_iff_forall_part_subset]
  refine ⟨fun h x y hy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · exact toUnivSetoid_rel_iff_mem_part.mp (h (toUnivSetoid_rel_iff_mem_part.mpr hy))
  · exact toUnivSetoid_rel_iff_mem_part.mpr (h x (toUnivSetoid_rel_iff_mem_part.mp hxy))

end ToUnivSetoid

end Finpartition

namespace Setoid

section FinpartitionOrderIso

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Order isomorphism between equivalence relations on a finite type `α` and finite partitions of
`Finset.univ : Finset α`, sending `r` to its partition into equivalence classes and `P` to
`P.toUnivSetoid`. -/
noncomputable def finpartitionOrderIso :
    Setoid α ≃o Finpartition (Finset.univ : Finset α) where
  toFun r := @Finpartition.ofSetoid α _ _ r (Classical.decRel r.r)
  invFun := Finpartition.toUnivSetoid
  left_inv r := by
    ext x y
    rw [Finpartition.toUnivSetoid_rel_iff_mem_part,
      @Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r (Classical.decRel r.r) y]
  right_inv P := by
    refine Finpartition.ext_of_part fun x _ ↦ ?_
    ext y
    rw [@Finpartition.mem_part_ofSetoid_iff_rel α _ x _ P.toUnivSetoid
      (Classical.decRel P.toUnivSetoid.r) y, Finpartition.toUnivSetoid_rel_iff_mem_part]
  map_rel_iff' {r₁ r₂} := by
    rw [Finpartition.le_iff_forall_part_subset]
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hy ↦ ?_⟩
    · exact (@Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r₂ (Classical.decRel r₂.r) y).mp
        (h x ((@Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r₁
          (Classical.decRel r₁.r) y).mpr hxy))
    · exact (@Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r₂ (Classical.decRel r₂.r) y).mpr
        (h ((@Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r₁
          (Classical.decRel r₁.r) y).mp hy))

/-- Definitional formula for the forward map of `Setoid.finpartitionOrderIso`. -/
theorem finpartitionOrderIso_def (r : Setoid α) :
    Setoid.finpartitionOrderIso r = @Finpartition.ofSetoid α _ _ r (Classical.decRel r.r) :=
  rfl

/-- The inverse of `Setoid.finpartitionOrderIso` evaluates to `Finpartition.toUnivSetoid`. -/
@[simp, grind =]
theorem finpartitionOrderIso_symm_apply (P : Finpartition (Finset.univ : Finset α)) :
    Setoid.finpartitionOrderIso.symm P = P.toUnivSetoid :=
  rfl

/-- Applying `Finpartition.toUnivSetoid` after `Setoid.finpartitionOrderIso` recovers `r`. -/
@[simp]
theorem toUnivSetoid_finpartitionOrderIso (r : Setoid α) :
    (Setoid.finpartitionOrderIso r).toUnivSetoid = r :=
  Setoid.finpartitionOrderIso.symm_apply_apply r

/-- Applying `Setoid.finpartitionOrderIso` after `Finpartition.toUnivSetoid` recovers `P`. -/
@[simp]
theorem finpartitionOrderIso_toUnivSetoid (P : Finpartition (Finset.univ : Finset α)) :
    Setoid.finpartitionOrderIso P.toUnivSetoid = P :=
  Setoid.finpartitionOrderIso.apply_symm_apply P

/-- An element `y` belongs to the part of `Setoid.finpartitionOrderIso r` containing `x` if and
only if `r x y`. -/
@[simp, grind =]
theorem mem_part_finpartitionOrderIso_iff {r : Setoid α} {x y : α} :
    y ∈ (Setoid.finpartitionOrderIso r).part x ↔ r x y :=
  @Finpartition.mem_part_ofSetoid_iff_rel α _ x _ r (Classical.decRel r.r) y

/-- `Setoid.finpartitionOrderIso` maps the discrete equivalence relation `⊥` to `⊥`. -/
@[grind =]
theorem finpartitionOrderIso_bot :
    Setoid.finpartitionOrderIso (⊥ : Setoid α) = ⊥ :=
  Setoid.finpartitionOrderIso.map_bot

/-- `Setoid.finpartitionOrderIso` maps the indiscrete equivalence relation `⊤` to `⊤`. -/
@[grind =]
theorem finpartitionOrderIso_top :
    Setoid.finpartitionOrderIso (⊤ : Setoid α) = ⊤ :=
  Setoid.finpartitionOrderIso.map_top

/-- The number of parts of `Setoid.finpartitionOrderIso r` equals `r.numClasses`. -/
@[simp, grind =]
theorem card_parts_finpartitionOrderIso (r : Setoid α) :
    #(Setoid.finpartitionOrderIso r).parts = r.numClasses := by
  let P := Setoid.finpartitionOrderIso r
  let f : Quotient r → P.parts :=
    Quotient.lift (fun x : α ↦ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) fun x y hxy ↦
      Subtype.ext ((P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).mp
        (mem_part_finpartitionOrderIso_iff.mpr hxy)).symm
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ heq
      induction q₁ using Quotient.ind with | _ x =>
      induction q₂ using Quotient.ind with | _ y =>
      have hpart : P.part x = P.part y := congrArg Subtype.val heq
      exact Quotient.sound (mem_part_finpartitionOrderIso_iff.mp
        (P.mem_part_of_part_eq_part (Finset.mem_univ x) hpart))
    · rintro ⟨B, hB⟩
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      exact ⟨Quotient.mk r x, Subtype.ext (P.part_eq_of_mem hB hx)⟩
  rw [r.numClasses_def, Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

end FinpartitionOrderIso

end Setoid

namespace Equiv.Perm

section SetoidOrderIso

variable {α : Type*}

/-- Order automorphism of `Setoid α` induced by a permutation `σ : Equiv.Perm α`, relating `x` and
`y` under `σ.setoidOrderIso r` if and only if `r (σ.symm x) (σ.symm y)`. -/
def setoidOrderIso (σ : Equiv.Perm α) : Setoid α ≃o Setoid α where
  toFun r := r.comap σ.symm
  invFun r := r.comap σ
  left_inv r := by
    ext x y
    rw [Setoid.comap_rel, Setoid.comap_rel, σ.symm_apply_apply, σ.symm_apply_apply]
  right_inv r := by
    ext x y
    rw [Setoid.comap_rel, Setoid.comap_rel, σ.apply_symm_apply, σ.apply_symm_apply]
  map_rel_iff' {r₁ r₂} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h hxy⟩
    have h₁ : r₁ (σ.symm (σ x)) (σ.symm (σ y)) := by
      rwa [σ.symm_apply_apply, σ.symm_apply_apply]
    have h₂ : r₂ (σ.symm (σ x)) (σ.symm (σ y)) := h h₁
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h₂

/-- Definitional formula for `Equiv.Perm.setoidOrderIso` via `Setoid.comap σ.symm`. -/
theorem setoidOrderIso_def (σ : Equiv.Perm α) (r : Setoid α) :
    σ.setoidOrderIso r = r.comap σ.symm :=
  rfl

/-- Relational characterization of `Equiv.Perm.setoidOrderIso`. -/
@[simp]
theorem setoidOrderIso_rel_iff {σ : Equiv.Perm α} {r : Setoid α} {x y : α} :
    σ.setoidOrderIso r x y ↔ r (σ.symm x) (σ.symm y) :=
  Iff.rfl

/-- The inverse order isomorphism of `σ.setoidOrderIso` is `(σ⁻¹).setoidOrderIso`. -/
@[simp, grind =]
theorem setoidOrderIso_symm (σ : Equiv.Perm α) :
    σ.setoidOrderIso.symm = (σ⁻¹).setoidOrderIso :=
  rfl

end SetoidOrderIso

end Equiv.Perm

namespace Setoid

section PermAction

variable {α : Type*}

/-- Left action of `Equiv.Perm α` on `Setoid α` by order automorphisms via
`Equiv.Perm.setoidOrderIso`. -/
scoped instance instMulActionPerm : MulAction (Equiv.Perm α) (Setoid α) where
  smul σ r := σ.setoidOrderIso r
  one_smul _ := Setoid.ext fun _ _ ↦ Iff.rfl
  mul_smul _ _ _ := Setoid.ext fun _ _ ↦ Iff.rfl

/-- Definitional formula for the `Equiv.Perm α`-action on `Setoid α`. -/
theorem smul_def (σ : Equiv.Perm α) (r : Setoid α) :
    σ • r = σ.setoidOrderIso r :=
  rfl

/-- Relational characterization of `(σ • r) x y` as `r (σ.symm x) (σ.symm y)`. -/
theorem smul_rel_iff {σ : Equiv.Perm α} {r : Setoid α} {x y : α} :
    (σ • r) x y ↔ r (σ.symm x) (σ.symm y) :=
  Iff.rfl

private lemma smul_rel_iff_inv {σ : Equiv.Perm α} {r : Setoid α} {x y : α} :
    (σ • r) x y ↔ r (σ⁻¹ x) (σ⁻¹ y) :=
  Iff.rfl

/-- Every permutation fixes the discrete equivalence relation `⊥ : Setoid α`. -/
@[scoped simp]
theorem smul_bot (σ : Equiv.Perm α) : σ • (⊥ : Setoid α) = ⊥ :=
  σ.setoidOrderIso.map_bot

/-- Every permutation fixes the indiscrete equivalence relation `⊤ : Setoid α`. -/
@[scoped simp]
theorem smul_top (σ : Equiv.Perm α) : σ • (⊤ : Setoid α) = ⊤ :=
  σ.setoidOrderIso.map_top

/-- The `Equiv.Perm α`-action on `Setoid α` distributes over binary joins `⊔`. -/
@[scoped simp]
theorem smul_sup (σ : Equiv.Perm α) (r₁ r₂ : Setoid α) :
    σ • (r₁ ⊔ r₂) = σ • r₁ ⊔ σ • r₂ :=
  σ.setoidOrderIso.map_sup r₁ r₂

/-- The `Equiv.Perm α`-action on `Setoid α` distributes over binary meets `⊓`. -/
@[scoped simp]
theorem smul_inf (σ : Equiv.Perm α) (r₁ r₂ : Setoid α) :
    σ • (r₁ ⊓ r₂) = σ • r₁ ⊓ σ • r₂ :=
  σ.setoidOrderIso.map_inf r₁ r₂

/-- Acting by `σ : Equiv.Perm α` preserves and reflects the refinement order on `Setoid α`. -/
@[scoped simp]
theorem smul_le_smul_iff {σ : Equiv.Perm α} {r₁ r₂ : Setoid α} :
    σ • r₁ ≤ σ • r₂ ↔ r₁ ≤ r₂ :=
  σ.setoidOrderIso.le_iff_le

/-- Acting by `σ : Equiv.Perm α` preserves the number of equivalence classes. -/
@[scoped simp]
theorem numClasses_smul (σ : Equiv.Perm α) (r : Setoid α) :
    (σ • r).numClasses = r.numClasses := by
  let e : Quotient (σ • r) ≃ Quotient r :=
    { toFun := Quotient.map' (⇑σ⁻¹) fun _ _ h ↦ smul_rel_iff_inv.mp h
      invFun := Quotient.map' (⇑σ) fun x y h ↦ by
        rw [smul_rel_iff, σ.symm_apply_apply, σ.symm_apply_apply]
        exact h
      left_inv := Quotient.ind fun x ↦ by
        simp only [Quotient.map'_mk'', Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      right_inv := Quotient.ind fun x ↦ by
        simp only [Quotient.map'_mk'', Equiv.Perm.inv_def, Equiv.symm_apply_apply] }
  rw [numClasses_def, numClasses_def]
  exact Nat.card_congr e

end PermAction

open scoped Setoid

section PermFinpartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Under `Setoid.finpartitionOrderIso`, the `(σ • r)`-part containing `x` is the `σ`-image of the
`r`-part containing `σ⁻¹ x`. -/
theorem part_finpartitionOrderIso_smul (σ : Equiv.Perm α) (r : Setoid α) (x : α) :
    (Setoid.finpartitionOrderIso (σ • r)).part x =
      ((Setoid.finpartitionOrderIso r).part (σ⁻¹ x)).map σ.toEmbedding := by
  ext y
  rw [mem_part_finpartitionOrderIso_iff, smul_rel_iff_inv, Finset.mem_map_equiv,
    Equiv.Perm.inv_def, mem_part_finpartitionOrderIso_iff]

/-- Under `Setoid.finpartitionOrderIso`, acting on `r` by `σ` maps every block of `r` via
`σ.toEmbedding`. -/
theorem parts_finpartitionOrderIso_smul (σ : Equiv.Perm α) (r : Setoid α) :
    (Setoid.finpartitionOrderIso (σ • r)).parts =
      (Setoid.finpartitionOrderIso r).parts.image (fun B ↦ B.map σ.toEmbedding) := by
  ext C
  rw [Finset.mem_image]
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (Setoid.finpartitionOrderIso (σ • r)).nonempty_of_mem_parts hC
    refine ⟨(Setoid.finpartitionOrderIso r).part (σ⁻¹ x),
      (Setoid.finpartitionOrderIso r).part_mem.2 (Finset.mem_univ _), ?_⟩
    rw [← part_finpartitionOrderIso_smul,
      (Setoid.finpartitionOrderIso (σ • r)).part_eq_of_mem hC hx]
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨z, hz⟩ := (Setoid.finpartitionOrderIso r).nonempty_of_mem_parts hB
    have hpart : (Setoid.finpartitionOrderIso (σ • r)).part (σ z) = B.map σ.toEmbedding := by
      rw [part_finpartitionOrderIso_smul, Equiv.Perm.inv_def, σ.symm_apply_apply,
        (Setoid.finpartitionOrderIso r).part_eq_of_mem hB hz]
    rw [← hpart]
    exact (Setoid.finpartitionOrderIso (σ • r)).part_mem.2 (Finset.mem_univ _)

end PermFinpartition

section BlockPartition

/-- Integer partition of `Fintype.card α` recording the block sizes of an equivalence relation
`r : Setoid α` on a finite type `α`. -/
noncomputable def blockPartition {α : Type*} [Fintype α] (r : Setoid α) :
    (Fintype.card α).Partition :=
  let dec : DecidableEq α := Classical.decEq α
  let P := @Setoid.finpartitionOrderIso α _ dec r
  { parts := P.parts.val.map Finset.card
    parts_pos := fun {k} hk ↦ by
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hk
      exact Finset.card_pos.mpr (@Finpartition.nonempty_of_mem_parts α dec _ P B hB)
    parts_sum := by
      change @Finset.sum (Finset α) ℕ _ P.parts Finset.card = Fintype.card α
      rw [@Finpartition.sum_card_parts α dec _ P, Finset.card_univ] }

/-- Multiset of parts of `r.blockPartition` expressed via `Setoid.finpartitionOrderIso r`. -/
@[simp, grind =]
theorem parts_blockPartition {α : Type*} [Fintype α] [DecidableEq α] (r : Setoid α) :
    r.blockPartition.parts = (Setoid.finpartitionOrderIso r).parts.val.map Finset.card :=
  congrArg
    (fun d : DecidableEq α ↦ (@Setoid.finpartitionOrderIso α _ d r).parts.val.map Finset.card)
    (Subsingleton.elim (Classical.decEq α) ‹DecidableEq α›)

/-- Explicit constructor formula for `Setoid.blockPartition`. -/
theorem blockPartition_def {α : Type*} [Fintype α] [DecidableEq α] (r : Setoid α) :
    r.blockPartition =
      ⟨(Setoid.finpartitionOrderIso r).parts.val.map Finset.card,
        fun {k} hk ↦ by
          obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hk
          exact Finset.card_pos.mpr ((Setoid.finpartitionOrderIso r).nonempty_of_mem_parts hB),
        by
          change ∑ B ∈ (Setoid.finpartitionOrderIso r).parts, #B = Fintype.card α
          rw [(Setoid.finpartitionOrderIso r).sum_card_parts, Finset.card_univ]⟩ := by
  ext1
  exact parts_blockPartition r

/-- Membership of `k` in `r.blockPartition.parts` means some block of `r` has cardinality `k`. -/
theorem mem_parts_blockPartition_iff {α : Type*} [Fintype α] [DecidableEq α]
    {r : Setoid α} {k : ℕ} :
    k ∈ r.blockPartition.parts ↔ ∃ B ∈ (Setoid.finpartitionOrderIso r).parts, #B = k := by
  rw [parts_blockPartition, Multiset.mem_map]
  rfl

/-- The number of parts of `r.blockPartition` equals `r.numClasses`. -/
@[simp]
theorem card_parts_blockPartition {α : Type*} [Fintype α] (r : Setoid α) :
    r.blockPartition.parts.card = r.numClasses := by
  classical
  simp

/-- Integer partition of `n` recording the block sizes of an equivalence relation `r` on
`Fin n`. -/
noncomputable def finBlockPartition {n : ℕ} (r : Setoid (Fin n)) : n.Partition where
  parts := (Setoid.finpartitionOrderIso r).parts.val.map Finset.card
  parts_pos := by
    intro k hk
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hk
    exact Finset.card_pos.mpr ((Setoid.finpartitionOrderIso r).nonempty_of_mem_parts hB)
  parts_sum := by
    change ∑ B ∈ (Setoid.finpartitionOrderIso r).parts, #B = n
    rw [(Setoid.finpartitionOrderIso r).sum_card_parts, Finset.card_univ, Fintype.card_fin]

/-- Explicit constructor formula for `Setoid.finBlockPartition`. -/
theorem finBlockPartition_def {n : ℕ} (r : Setoid (Fin n)) :
    r.finBlockPartition =
      ⟨(Setoid.finpartitionOrderIso r).parts.val.map Finset.card,
        fun {k} hk ↦ by
          obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hk
          exact Finset.card_pos.mpr ((Setoid.finpartitionOrderIso r).nonempty_of_mem_parts hB),
        by
          change ∑ B ∈ (Setoid.finpartitionOrderIso r).parts, #B = n
          rw [(Setoid.finpartitionOrderIso r).sum_card_parts, Finset.card_univ,
            Fintype.card_fin]⟩ :=
  rfl

/-- Multiset of parts of `r.finBlockPartition` via `Setoid.finpartitionOrderIso r`. -/
@[simp, grind =]
theorem parts_finBlockPartition {n : ℕ} (r : Setoid (Fin n)) :
    r.finBlockPartition.parts = (Setoid.finpartitionOrderIso r).parts.val.map Finset.card :=
  rfl

/-- `Setoid.finBlockPartition` and `Setoid.blockPartition` have identical multisets of parts on
`Fin n`. -/
theorem parts_finBlockPartition_eq_parts_blockPartition {n : ℕ} (r : Setoid (Fin n)) :
    r.finBlockPartition.parts = r.blockPartition.parts := by
  rw [parts_finBlockPartition, parts_blockPartition]

/-- A natural number `k` belongs to `r.finBlockPartition.parts` if and only if `r` has a block of
cardinality `k`. -/
theorem mem_parts_finBlockPartition_iff {n : ℕ} {r : Setoid (Fin n)} {k : ℕ} :
    k ∈ r.finBlockPartition.parts ↔ ∃ B ∈ (Setoid.finpartitionOrderIso r).parts, #B = k := by
  rw [parts_finBlockPartition, Multiset.mem_map]
  rfl

/-- The number of parts of `r.finBlockPartition` equals `r.numClasses`. -/
@[grind =]
theorem card_parts_finBlockPartition {n : ℕ} (r : Setoid (Fin n)) :
    r.finBlockPartition.parts.card = r.numClasses := by
  simp

/-- The discrete equivalence relation `⊥ : Setoid α` has block-size partition `ones`. -/
@[simp]
theorem blockPartition_bot {α : Type*} [Fintype α] :
    (⊥ : Setoid α).blockPartition = TauCeti.Nat.Partition.ones (Fintype.card α) := by
  classical
  ext1
  rw [parts_blockPartition, finpartitionOrderIso_bot, Finpartition.parts_bot,
    TauCeti.Nat.Partition.ones_parts, Finset.map_val, Multiset.map_map]
  have h1 : (Finset.card ∘ (⟨singleton, Finset.singleton_injective⟩ : α ↪ Finset α)) =
      fun _ ↦ 1 := by
    ext x
    exact Finset.card_singleton x
  rw [h1, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- On `Fin n`, the discrete equivalence relation `⊥` has block-size partition `ones n`. -/
@[simp]
theorem finBlockPartition_bot {n : ℕ} :
    (⊥ : Setoid (Fin n)).finBlockPartition = TauCeti.Nat.Partition.ones n := by
  ext1
  rw [parts_finBlockPartition_eq_parts_blockPartition, blockPartition_bot,
    TauCeti.Nat.Partition.ones_parts, TauCeti.Nat.Partition.ones_parts, Fintype.card_fin]

/-- `r.blockPartition` equals `ones (Fintype.card α)` if and only if `r = ⊥`. -/
theorem blockPartition_eq_ones_iff {α : Type*} [Fintype α] {r : Setoid α} :
    r.blockPartition = TauCeti.Nat.Partition.ones (Fintype.card α) ↔ r = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ blockPartition_bot⟩
  have hcard := congrArg (fun p ↦ p.parts.card) h
  rw [card_parts_blockPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate] at hcard
  exact numClasses_eq_card_iff.mp hcard

/-- `r.finBlockPartition` equals `ones n` if and only if `r = ⊥`. -/
theorem finBlockPartition_eq_ones_iff {n : ℕ} {r : Setoid (Fin n)} :
    r.finBlockPartition = TauCeti.Nat.Partition.ones n ↔ r = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ finBlockPartition_bot⟩
  have hcard := congrArg (fun p ↦ p.parts.card) h
  rw [card_parts_finBlockPartition, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate] at hcard
  exact numClasses_eq_card_iff.mp (hcard.trans (Fintype.card_fin n).symm)

/-- The indiscrete equivalence relation `⊤ : Setoid α` has block-size partition `indiscrete`. -/
@[simp]
theorem blockPartition_top {α : Type*} [Fintype α] :
    (⊤ : Setoid α).blockPartition = Nat.Partition.indiscrete (Fintype.card α) := by
  classical
  rcases isEmpty_or_nonempty α with hEmpty | hNonempty
  · have hcard : Fintype.card α = 0 := Fintype.card_eq_zero
    ext1
    rw [parts_blockPartition, finpartitionOrderIso_top]
    have hempty : (Finset.univ : Finset α) = ∅ := Finset.univ_eq_empty
    have hparts : (⊤ : Finpartition (Finset.univ : Finset α)).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr hempty
    have hzero : (Nat.Partition.indiscrete (Fintype.card α)).parts = 0 := by
      rw [hcard]
      exact Nat.Partition.partition_zero_parts _
    rw [hparts, hzero]
    rfl
  · have hpos : Fintype.card α ≠ 0 := Fintype.card_ne_zero
    have huniv : (Finset.univ : Finset α) ≠ ⊥ := Finset.univ_nonempty.ne_empty
    ext1
    rw [parts_blockPartition, finpartitionOrderIso_top, Finpartition.parts_top huniv,
      Nat.Partition.indiscrete_parts hpos, Finset.singleton_val, Multiset.map_singleton,
      Finset.card_univ]

/-- On `Fin n`, the indiscrete equivalence relation `⊤` has block-size partition `indiscrete n`. -/
@[simp]
theorem finBlockPartition_top {n : ℕ} :
    (⊤ : Setoid (Fin n)).finBlockPartition = Nat.Partition.indiscrete n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · ext1
    rw [parts_finBlockPartition_eq_parts_blockPartition, blockPartition_top,
      Nat.Partition.indiscrete_parts hn.ne',
      Nat.Partition.indiscrete_parts (by rw [Fintype.card_fin]; exact hn.ne'), Fintype.card_fin]

/-- `r.blockPartition` equals `indiscrete (Fintype.card α)` if and only if `r = ⊤`. -/
theorem blockPartition_eq_indiscrete_iff {α : Type*} [Fintype α] {r : Setoid α} :
    r.blockPartition = Nat.Partition.indiscrete (Fintype.card α) ↔ r = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ blockPartition_top⟩
  rcases isEmpty_or_nonempty α with hEmpty | hNonempty
  · ext x
    exact IsEmpty.elim hEmpty x
  · have hcard := congrArg (fun p ↦ p.parts.card) h
    rw [card_parts_blockPartition, Nat.Partition.indiscrete_parts Fintype.card_ne_zero,
      Multiset.card_singleton] at hcard
    exact numClasses_eq_one_iff.mp hcard

/-- `r.finBlockPartition` equals `indiscrete n` if and only if `r = ⊤`. -/
theorem finBlockPartition_eq_indiscrete_iff {n : ℕ} {r : Setoid (Fin n)} :
    r.finBlockPartition = Nat.Partition.indiscrete n ↔ r = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ finBlockPartition_top⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    exact x.elim0
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcard := congrArg (fun p ↦ p.parts.card) h
    rw [card_parts_finBlockPartition, Nat.Partition.indiscrete_parts hn.ne',
      Multiset.card_singleton] at hcard
    exact numClasses_eq_one_iff.mp hcard

/-- Acting by a permutation preserves `Setoid.blockPartition`. -/
@[simp]
theorem blockPartition_smul {α : Type*} [Fintype α] (σ : Equiv.Perm α) (r : Setoid α) :
    (σ • r).blockPartition = r.blockPartition := by
  classical
  ext1
  rw [parts_blockPartition, parts_blockPartition, parts_finpartitionOrderIso_smul]
  have hinj : Function.Injective (fun B : Finset α ↦ B.map σ.toEmbedding) :=
    Finset.map_injective σ.toEmbedding
  rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
  have hcard : (Finset.card ∘ fun B : Finset α ↦ B.map σ.toEmbedding) = Finset.card := by
    ext B
    exact Finset.card_map σ.toEmbedding
  rw [hcard]

/-- Acting by a permutation on `Fin n` preserves `Setoid.finBlockPartition`. -/
@[simp]
theorem finBlockPartition_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Setoid (Fin n)) :
    (σ • r).finBlockPartition = r.finBlockPartition := by
  ext1
  rw [parts_finBlockPartition_eq_parts_blockPartition,
    parts_finBlockPartition_eq_parts_blockPartition, blockPartition_smul]

end BlockPartition

section OrbitCharacterization

private lemma equiv_of_finset_val_map_eq {β₁ β₂ γ : Type*} {f : β₁ → γ} {g : β₂ → γ} :
    ∀ (s₁ : Finset β₁) (s₂ : Finset β₂),
      s₁.val.map f = s₂.val.map g → ∃ e : s₁ ≃ s₂, ∀ x : s₁, g (e x) = f x := by
  classical
  intro s₁
  induction s₁ using Finset.induction with
  | empty =>
      intro s₂ h
      have hs₂ : s₂ = ∅ := by
        simpa only [Finset.empty_val, Multiset.map_zero, eq_comm, Multiset.map_eq_zero,
          Finset.val_eq_zero] using h
      subst hs₂
      exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ False.elim (Finset.notMem_empty x.val x.property)⟩
  | @insert a s₁ ha ih =>
      intro s₂ h
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
      have hmem : f a ∈ s₂.val.map g := by
        rw [← h]
        exact Multiset.mem_cons_self _ _
      obtain ⟨b, hb_mem, hb_eq⟩ := Multiset.mem_map.mp hmem
      have hs₂_val : s₂.val = b ::ₘ (s₂.erase b).val := by
        conv_lhs => rw [← Finset.insert_erase hb_mem]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase b s₂)
      rw [hs₂_val, Multiset.map_cons, hb_eq, Multiset.cons_inj_right] at h
      obtain ⟨e', he'⟩ := ih (s₂.erase b) h
      let e : {x // x ∈ insert a s₁} ≃ {y // y ∈ s₂} :=
        { toFun := fun x ↦
            if hxa : x.val = a then ⟨b, hb_mem⟩
            else ⟨(e' ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩).val,
              Finset.mem_of_mem_erase (e' ⟨x.val,
                  (Finset.mem_insert.mp x.property).resolve_left hxa⟩).property⟩
          invFun := fun y ↦
            if hyb : y.val = b then ⟨a, Finset.mem_insert_self a s₁⟩
            else ⟨(e'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩).val,
              Finset.mem_insert_of_mem
                  (e'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩).property⟩
          left_inv := fun x ↦ by
            by_cases hxa : x.val = a
            · simp only [hxa, ↓reduceDIte]
              exact Subtype.ext hxa.symm
            · have hx₁ : x.val ∈ s₁ := (Finset.mem_insert.mp x.property).resolve_left hxa
              have hneb : (e' ⟨x.val, hx₁⟩).val ≠ b :=
                (Finset.mem_erase.mp (e' ⟨x.val, hx₁⟩).property).1
              simp only [hxa, hneb, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun y ↦ by
            by_cases hyb : y.val = b
            · simp only [hyb, ↓reduceDIte]
              exact Subtype.ext hyb.symm
            · have hy_er : y.val ∈ s₂.erase b := Finset.mem_erase.mpr ⟨hyb, y.property⟩
              have hnea : (e'.symm ⟨y.val, hy_er⟩).val ≠ a :=
                fun hEq ↦ ha (hEq ▸ (e'.symm ⟨y.val, hy_er⟩).property)
              simp only [hyb, hnea, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
      refine ⟨e, fun x ↦ ?_⟩
      by_cases hxa : x.val = a
      · simp only [e, Equiv.coe_fn_mk, hxa, ↓reduceDIte, hb_eq]
      · simp only [e, Equiv.coe_fn_mk, hxa, ↓reduceDIte]
        exact he' ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩

/-- Two equivalence relations on a finite type `α` have the same block-size partition if and only
if they lie in the same `Equiv.Perm α`-orbit. -/
theorem blockPartition_eq_iff_exists_perm_smul {α : Type*} [Fintype α] {r₁ r₂ : Setoid α} :
    r₁.blockPartition = r₂.blockPartition ↔ ∃ σ : Equiv.Perm α, σ • r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · classical
    let P₁ := Setoid.finpartitionOrderIso r₁
    let P₂ := Setoid.finpartitionOrderIso r₂
    have hparts : P₁.parts.val.map Finset.card = P₂.parts.val.map Finset.card := by
      simpa only [parts_blockPartition] using congrArg Nat.Partition.parts h
    obtain ⟨eB, heB⟩ := equiv_of_finset_val_map_eq P₁.parts P₂.parts hparts
    let eElt (B : P₁.parts) : B.val ≃ (eB B).val :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, heB B])
    let eUniv : α ≃ (Finset.univ : Finset α) :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let σ : Equiv.Perm α :=
      ((eUniv.trans P₁.equivSigmaParts).trans (eB.sigmaCongr eElt)).trans
        (P₂.equivSigmaParts.symm.trans eUniv.symm)
    have hpart_apply : ∀ z : α,
        P₂.part (σ z) = (eB ⟨P₁.part z, P₁.part_mem.2 (Finset.mem_univ z)⟩).val := fun z ↦ by
      let Bz : P₁.parts := ⟨P₁.part z, P₁.part_mem.2 (Finset.mem_univ z)⟩
      let yz : (eB Bz).val := eElt Bz ⟨z, P₁.mem_part (Finset.mem_univ z)⟩
      exact P₂.part_eq_of_mem (eB Bz).property yz.property
    refine ⟨σ, ?_⟩
    ext x y
    rw [smul_rel_iff, ← Setoid.toUnivSetoid_finpartitionOrderIso r₁,
      ← Setoid.toUnivSetoid_finpartitionOrderIso r₂, Finpartition.toUnivSetoid_rel_iff,
      Finpartition.toUnivSetoid_rel_iff]
    conv_rhs => rw [← σ.apply_symm_apply x, ← σ.apply_symm_apply y]
    rw [hpart_apply, hpart_apply, ← Subtype.ext_iff, eB.injective.eq_iff, Subtype.ext_iff]
  · rintro ⟨σ, rfl⟩
    exact (blockPartition_smul σ r₁).symm

/-- Two equivalence relations on `Fin n` have the same `Setoid.finBlockPartition` if and only if
they lie in the same `Equiv.Perm (Fin n)`-orbit. -/
theorem finBlockPartition_eq_iff_exists_perm_smul {n : ℕ} {r₁ r₂ : Setoid (Fin n)} :
    r₁.finBlockPartition = r₂.finBlockPartition ↔ ∃ σ : Equiv.Perm (Fin n), σ • r₁ = r₂ := by
  rw [← blockPartition_eq_iff_exists_perm_smul, Nat.Partition.ext_iff, Nat.Partition.ext_iff,
    parts_finBlockPartition_eq_parts_blockPartition,
    parts_finBlockPartition_eq_parts_blockPartition]

end OrbitCharacterization

end Setoid

open scoped Setoid

namespace Nat.Partition

section CanonicalSetoid

/-- Zero-based index of the contiguous interval of lengths `L` containing `i : ℕ`. -/
def blockIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: L, i => if i < p then 0 else blockIndex L (i - p) + 1

/-- Definitional evaluation of `Nat.Partition.blockIndex` on the empty list. -/
@[simp, grind =]
theorem blockIndex_nil (i : ℕ) : blockIndex [] i = 0 :=
  rfl

/-- Definitional evaluation of `Nat.Partition.blockIndex` on `p :: L`. -/
@[simp, grind =]
theorem blockIndex_cons (p : ℕ) (L : List ℕ) (i : ℕ) :
    blockIndex (p :: L) i = if i < p then 0 else blockIndex L (i - p) + 1 :=
  rfl

private def kerBlockSetoid (L : List ℕ) (m : ℕ) : Setoid (Fin m) :=
  Setoid.ker fun x : Fin m ↦ blockIndex L x.val

private lemma kerBlockSetoid_rel_iff {L : List ℕ} {m : ℕ} {x y : Fin m} :
    kerBlockSetoid L m x y ↔ blockIndex L x.val = blockIndex L y.val :=
  Iff.rfl

private lemma parts_finBlockPartition_kerBlockSetoid_congr (L : List ℕ) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) :
    (kerBlockSetoid L m₁).finBlockPartition.parts =
      (kerBlockSetoid L m₂).finBlockPartition.parts := by
  subst hm
  rfl

private lemma parts_finBlockPartition_kerBlockSetoid_cons (p m : ℕ) (hp : 0 < p) (L : List ℕ) :
    (kerBlockSetoid (p :: L) (p + m)).finBlockPartition.parts =
      p ::ₘ (kerBlockSetoid L m).finBlockPartition.parts := by
  let e := finSumFinEquiv (m := p) (n := m)
  let inlEmb : Fin p ↪ Fin (p + m) := Function.Embedding.inl.trans e.toEmbedding
  let inrEmb : Fin m ↪ Fin (p + m) := Function.Embedding.inr.trans e.toEmbedding
  let P := Setoid.finpartitionOrderIso (kerBlockSetoid (p :: L) (p + m))
  let PL := Setoid.finpartitionOrderIso (kerBlockSetoid L m)
  have hinl_val : ∀ x : Fin p, blockIndex (p :: L) (e (Sum.inl x)).val = 0 := fun x ↦ by
    have hx : (e (Sum.inl x)).val < p := by
      simpa only [e, finSumFinEquiv_apply_left, Fin.val_castAdd] using x.isLt
    rw [blockIndex_cons]
    simp only [hx, ↓reduceIte]
  have hinr_val : ∀ y : Fin m,
      blockIndex (p :: L) (e (Sum.inr y)).val = blockIndex L y.val + 1 := fun y ↦ by
    have hy : (e (Sum.inr y)).val = p + y.val := by
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have hnp : ¬ p + y.val < p := by omega
    rw [hy, blockIndex_cons]
    simp only [hnp, ↓reduceIte, Nat.add_sub_cancel_left]
  have hpart_inl : ∀ x : Fin p, P.part (e (Sum.inl x)) = Finset.univ.map inlEmb := fun x ↦ by
    ext z
    rw [Setoid.mem_part_finpartitionOrderIso_iff, kerBlockSetoid_rel_iff]
    obtain ⟨x' | y', rfl⟩ := e.surjective z
    · rw [hinl_val, hinl_val]
      simp only [inlEmb, Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.coe_toEmbedding, e.injective.eq_iff, Sum.inl.injEq,
        true_and, exists_eq]
    · rw [hinl_val, hinr_val]
      simp only [inlEmb, Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.coe_toEmbedding, e.injective.eq_iff, reduceCtorEq,
        and_false, exists_false]
  have hpart_inr : ∀ y : Fin m, P.part (e (Sum.inr y)) = (PL.part y).map inrEmb := fun y ↦ by
    ext z
    rw [Setoid.mem_part_finpartitionOrderIso_iff, kerBlockSetoid_rel_iff]
    obtain ⟨x' | y', rfl⟩ := e.surjective z
    · rw [hinr_val, hinl_val]
      simp only [inrEmb, Finset.mem_map, Function.Embedding.trans_apply,
        Function.Embedding.inr_apply, Equiv.coe_toEmbedding, e.injective.eq_iff, reduceCtorEq,
        and_false, exists_false]
    · rw [hinr_val, hinr_val, Nat.add_right_cancel_iff, ← kerBlockSetoid_rel_iff]
      simp only [inrEmb, Finset.mem_map, Function.Embedding.trans_apply,
        Function.Embedding.inr_apply, Equiv.coe_toEmbedding, e.injective.eq_iff, Sum.inr.injEq,
        exists_eq_right, PL, Setoid.mem_part_finpartitionOrderIso_iff]
  have hparts : P.parts =
      insert (Finset.univ.map inlEmb)
        (PL.parts.map ⟨fun C ↦ C.map inrEmb, Finset.map_injective inrEmb⟩) := by
    ext B
    rw [Finset.mem_insert, Finset.mem_map]
    refine ⟨fun hB ↦ ?_, ?_⟩
    · obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨x | y, rfl⟩ := e.surjective z
      · left
        rw [← P.part_eq_of_mem hB hz, hpart_inl x]
      · right
        refine ⟨PL.part y, PL.part_mem.2 (Finset.mem_univ y), ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [← hpart_inr y, P.part_eq_of_mem hB hz]
    · rintro (rfl | ⟨C, hC, rfl⟩)
      · rw [← hpart_inl ⟨0, hp⟩]
        exact P.part_mem.2 (Finset.mem_univ _)
      · obtain ⟨y, hy⟩ := PL.nonempty_of_mem_parts hC
        dsimp only [Function.Embedding.coeFn_mk]
        rw [← PL.part_eq_of_mem hC hy, ← hpart_inr y]
        exact P.part_mem.2 (Finset.mem_univ _)
  have hnotMem : Finset.univ.map inlEmb ∉
      PL.parts.map ⟨fun C ↦ C.map inrEmb, Finset.map_injective inrEmb⟩ := by
    rw [Finset.mem_map]
    rintro ⟨C, _, hEq⟩
    dsimp only [Function.Embedding.coeFn_mk] at hEq
    have hmem : inlEmb ⟨0, hp⟩ ∈ Finset.univ.map inlEmb :=
      Finset.mem_map_of_mem inlEmb (Finset.mem_univ _)
    rw [← hEq, Finset.mem_map] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    exact Sum.inr_ne_inl (e.injective hy)
  rw [Setoid.parts_finBlockPartition, hparts, Finset.insert_val_of_notMem hnotMem,
    Multiset.map_cons, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.map_val,
    Multiset.map_map]
  have hcard :
      (Finset.card ∘
        (⟨fun C ↦ C.map inrEmb, Finset.map_injective inrEmb⟩ :
          Finset (Fin m) ↪ Finset (Fin (p + m)))) = Finset.card := by
    ext C
    exact Finset.card_map inrEmb
  rw [hcard, ← Setoid.parts_finBlockPartition]

private lemma parts_finBlockPartition_kerBlockSetoid :
    ∀ (L : List ℕ), (∀ p ∈ L, 0 < p) →
      (kerBlockSetoid L L.sum).finBlockPartition.parts = (L : Multiset ℕ)
  | [], _ => by
      rw [parts_finBlockPartition_kerBlockSetoid_congr [] List.sum_nil,
        Setoid.parts_finBlockPartition]
      have hempty : (Setoid.finpartitionOrderIso (kerBlockSetoid [] 0)).parts = ∅ :=
        Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
      rw [hempty]
      rfl
  | p :: L, hpos => by
      have hp : 0 < p := hpos p List.mem_cons_self
      have hL : ∀ q ∈ L, 0 < q := fun q hq ↦ hpos q (List.mem_cons_of_mem p hq)
      rw [parts_finBlockPartition_kerBlockSetoid_congr (p :: L) List.sum_cons,
        parts_finBlockPartition_kerBlockSetoid_cons p L.sum hp L,
        parts_finBlockPartition_kerBlockSetoid L hL]
      rfl

/-- Canonical equivalence relation on `Fin n` realizing an integer partition `μ : n.Partition`,
relating `x` and `y` when `x.val` and `y.val` lie in the same contiguous interval of lengths
`μ.parts.sort (· ≥ ·)`. -/
def canonicalSetoid {n : ℕ} (μ : n.Partition) : Setoid (Fin n) :=
  Setoid.ker fun x : Fin n ↦ blockIndex (μ.parts.sort (· ≥ ·)) x.val

/-- Definitional formula for `Nat.Partition.canonicalSetoid` as the kernel of
`Nat.Partition.blockIndex` along `μ.parts.sort (· ≥ ·)`. -/
theorem canonicalSetoid_def {n : ℕ} (μ : n.Partition) :
    μ.canonicalSetoid = Setoid.ker (fun x : Fin n ↦ blockIndex (μ.parts.sort (· ≥ ·)) x.val) :=
  rfl

/-- Relational characterization of `Nat.Partition.canonicalSetoid`. -/
@[simp]
theorem canonicalSetoid_rel_iff {n : ℕ} {μ : n.Partition} {x y : Fin n} :
    μ.canonicalSetoid x y ↔
      blockIndex (μ.parts.sort (· ≥ ·)) x.val = blockIndex (μ.parts.sort (· ≥ ·)) y.val :=
  Iff.rfl

/-- The block-size partition of `Nat.Partition.canonicalSetoid μ` recovers `μ`. -/
@[simp]
theorem finBlockPartition_canonicalSetoid {n : ℕ} (μ : n.Partition) :
    (Nat.Partition.canonicalSetoid μ).finBlockPartition = μ := by
  ext1
  change (kerBlockSetoid (μ.parts.sort (· ≥ ·)) n).finBlockPartition.parts = μ.parts
  rw [parts_finBlockPartition_kerBlockSetoid_congr _ (Nat.Partition.sum_sort_parts μ).symm,
    parts_finBlockPartition_kerBlockSetoid _
      (fun p hp ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hp)),
    Multiset.sort_eq]

end CanonicalSetoid

end Nat.Partition

namespace Setoid

/-- `Setoid.finBlockPartition` is surjective onto `n.Partition`. -/
theorem finBlockPartition_surjective {n : ℕ} :
    Function.Surjective (@Setoid.finBlockPartition n) :=
  fun μ ↦ ⟨Nat.Partition.canonicalSetoid μ, Nat.Partition.finBlockPartition_canonicalSetoid μ⟩

/-- `Setoid.blockPartition` is surjective onto `(Fintype.card α).Partition` for any finite type
`α`. -/
theorem blockPartition_surjective {α : Type*} [Fintype α] :
    Function.Surjective (@Setoid.blockPartition α _) := by
  intro μ
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let r₀ : Setoid (Fin (Fintype.card α)) := Nat.Partition.canonicalSetoid μ
  refine ⟨r₀.comap e, ?_⟩
  classical
  ext1
  rw [parts_blockPartition, ← Nat.Partition.finBlockPartition_canonicalSetoid μ,
    parts_finBlockPartition]
  have hpart : ∀ x : α,
      (Setoid.finpartitionOrderIso (r₀.comap e)).part x =
        ((Setoid.finpartitionOrderIso r₀).part (e x)).map e.symm.toEmbedding := fun x ↦ by
    ext y
    rw [mem_part_finpartitionOrderIso_iff, Setoid.comap_rel, Finset.mem_map_equiv,
      Equiv.symm_symm, mem_part_finpartitionOrderIso_iff]
  have hparts : (Setoid.finpartitionOrderIso (r₀.comap e)).parts =
      (Setoid.finpartitionOrderIso r₀).parts.map
        ⟨fun B ↦ B.map e.symm.toEmbedding, Finset.map_injective e.symm.toEmbedding⟩ := by
    ext C
    rw [Finset.mem_map]
    refine ⟨fun hC ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (Setoid.finpartitionOrderIso (r₀.comap e)).nonempty_of_mem_parts hC
      refine ⟨(Setoid.finpartitionOrderIso r₀).part (e x),
        (Setoid.finpartitionOrderIso r₀).part_mem.2 (Finset.mem_univ _), ?_⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [← hpart x, (Setoid.finpartitionOrderIso (r₀.comap e)).part_eq_of_mem hC hx]
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨z, hz⟩ := (Setoid.finpartitionOrderIso r₀).nonempty_of_mem_parts hB
      dsimp only [Function.Embedding.coeFn_mk]
      rw [← (Setoid.finpartitionOrderIso r₀).part_eq_of_mem hB hz, ← e.apply_symm_apply z,
        ← hpart (e.symm z)]
      exact (Setoid.finpartitionOrderIso (r₀.comap e)).part_mem.2 (Finset.mem_univ _)
  rw [hparts, Finset.map_val, Multiset.map_map]
  have hcard :
      (Finset.card ∘
        (⟨fun B ↦ B.map e.symm.toEmbedding, Finset.map_injective e.symm.toEmbedding⟩ :
          Finset (Fin (Fintype.card α)) ↪ Finset α)) = Finset.card := by
    ext B
    exact Finset.card_map e.symm.toEmbedding
  rw [hcard]

end Setoid

namespace Nat.Partition

section IsCoarserDefs

/-- An integer partition `μ` of `n` is coarser than `ν` (`μ.IsCoarser ν`) if `ν.parts` can be
grouped into nonempty sub-multisets whose sums form `μ.parts`. -/
def IsCoarser {n : ℕ} (μ ν : n.Partition) : Prop :=
  ∃ G : Multiset (Multiset ℕ),
    (∀ g ∈ G, g ≠ 0) ∧ G.join = ν.parts ∧ G.map Multiset.sum = μ.parts

/-- Definitional formula for `Nat.Partition.IsCoarser`. -/
theorem isCoarser_def {n : ℕ} (μ ν : n.Partition) :
    μ.IsCoarser ν =
      ∃ G : Multiset (Multiset ℕ),
        (∀ g ∈ G, g ≠ 0) ∧ G.join = ν.parts ∧ G.map Multiset.sum = μ.parts :=
  rfl

/-- Characterization of `Nat.Partition.IsCoarser` via nonempty multiset groupings. -/
@[grind =]
theorem isCoarser_iff {n : ℕ} {μ ν : n.Partition} :
    μ.IsCoarser ν ↔
      ∃ G : Multiset (Multiset ℕ),
        (∀ g ∈ G, g ≠ 0) ∧ G.join = ν.parts ∧ G.map Multiset.sum = μ.parts :=
  Iff.rfl

end IsCoarserDefs

end Nat.Partition

namespace Setoid

section IsCoarserOfLE

/-- If `d ≤ e` in `Setoid α` on a finite type `α`, then `e.blockPartition` is coarser than
`d.blockPartition`. -/
theorem isCoarser_blockPartition_of_le {α : Type*} [Fintype α] {d e : Setoid α} (h : d ≤ e) :
    e.blockPartition.IsCoarser d.blockPartition := by
  classical
  let Q := Setoid.finpartitionOrderIso d
  let P := Setoid.finpartitionOrderIso e
  have hQP : Q ≤ P := Setoid.finpartitionOrderIso.monotone h
  let F : P.parts → Finset Q.parts :=
    fun A ↦ Finset.univ.filter (fun B : Q.parts ↦ Finpartition.refinementParent hQP B = A)
  let g : P.parts → Multiset ℕ := fun A ↦ (F A).val.map (fun B : Q.parts ↦ #B.val)
  refine ⟨(Finset.univ : Finset P.parts).val.map g, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨A, -, rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨B, hB, hBA⟩ := Finpartition.exists_le_of_le hQP A.property
    have hmem : (⟨B, hB⟩ : Q.parts) ∈ F A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finpartition.refinementParent_eq_iff hQP).mpr hBA⟩
    exact Multiset.ne_zero_iff_exists_mem.mpr ⟨#B, Multiset.mem_map_of_mem _ hmem⟩
  · have hjoin : ((Finset.univ : Finset P.parts).val.map (fun A ↦ (F A).val)).join =
        (Finset.univ : Finset Q.parts).val := by
      refine Multiset.ext.mpr fun B ↦ ?_
      let A₀ : P.parts := Finpartition.refinementParent hQP B
      have hsplit : (Finset.univ : Finset P.parts).val =
          A₀ ::ₘ ((Finset.univ : Finset P.parts).erase A₀).val := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ A₀)]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase A₀ _)
      have hB_A₀ : B ∈ F A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ B, rfl⟩
      have hB_not : B ∉ (((Finset.univ : Finset P.parts).erase A₀).val.map
          (fun A ↦ (F A).val)).join := by
        rw [Multiset.mem_join]
        rintro ⟨s, hs, hBs⟩
        obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.mp hs
        exact (Finset.mem_erase.mp hA).1 ((Finset.mem_filter.mp hBs).2.symm)
      rw [hsplit, Multiset.map_cons, Multiset.join_cons, Multiset.count_add,
        Multiset.count_eq_one_of_mem (F A₀).nodup hB_A₀,
        Multiset.count_eq_zero_of_notMem hB_not,
        Multiset.count_eq_one_of_mem (Finset.univ : Finset Q.parts).nodup (Finset.mem_univ B)]
    have hmap : ((Finset.univ : Finset P.parts).val.map g).join =
        (((Finset.univ : Finset P.parts).val.map (fun A ↦ (F A).val)).join).map
          (fun B : Q.parts ↦ #B.val) := by
      rw [Multiset.map_join, Multiset.map_map]
      rfl
    rw [hmap, hjoin, Finset.univ_eq_attach, parts_blockPartition]
    have hatt : Q.parts.attach.val.map (fun B : Q.parts ↦ #B.val) =
        (Q.parts.attach.val.map Subtype.val).map Finset.card := by
      rw [Multiset.map_map]
      rfl
    rw [hatt, Finset.attach_val, Multiset.attach_map_val]
  · rw [Multiset.map_map]
    have hsum : (Multiset.sum ∘ g) = fun A : P.parts ↦ #A.val := by
      ext A
      exact Finpartition.sum_card_filter_refinementParent_eq hQP A
    rw [hsum, Finset.univ_eq_attach, parts_blockPartition]
    have hatt : P.parts.attach.val.map (fun A : P.parts ↦ #A.val) =
        (P.parts.attach.val.map Subtype.val).map Finset.card := by
      rw [Multiset.map_map]
      rfl
    rw [hatt, Finset.attach_val, Multiset.attach_map_val]

/-- If `d ≤ e` in `Setoid (Fin n)`, then `e.finBlockPartition` is coarser than
`d.finBlockPartition`. -/
theorem isCoarser_finBlockPartition_of_le {n : ℕ} {d e : Setoid (Fin n)} (h : d ≤ e) :
    e.finBlockPartition.IsCoarser d.finBlockPartition := by
  rw [Nat.Partition.isCoarser_iff, parts_finBlockPartition_eq_parts_blockPartition,
    parts_finBlockPartition_eq_parts_blockPartition]
  exact isCoarser_blockPartition_of_le h

end IsCoarserOfLE

end Setoid

namespace Nat.Partition

section IsCoarserLifting

private lemma blockIndex_append_lt :
    ∀ (l m : List ℕ) {i : ℕ}, i < l.sum → blockIndex (l ++ m) i < l.length
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | p :: l, m, i, hi => by
      rw [List.cons_append, blockIndex_cons, List.length_cons]
      split_ifs with hip
      · exact Nat.zero_lt_succ _
      · have hi' : i - p < l.sum := by
          rw [List.sum_cons] at hi
          omega
        exact Nat.add_lt_add_right (blockIndex_append_lt l m hi') 1

private lemma blockIndex_append_ge :
    ∀ (l m : List ℕ) {i : ℕ}, l.sum ≤ i →
      blockIndex (l ++ m) i = l.length + blockIndex m (i - l.sum)
  | [], m, i, _ => by
      simp only [List.nil_append, List.length_nil, zero_add, List.sum_nil, Nat.sub_zero]
  | p :: l, m, i, hi => by
      have hip : ¬ i < p := by
        rw [List.sum_cons] at hi
        omega
      have hi' : l.sum ≤ i - p := by
        rw [List.sum_cons] at hi
        omega
      rw [List.cons_append, blockIndex_cons]
      simp only [hip, ↓reduceIte, blockIndex_append_ge l m hi', List.length_cons, List.sum_cons,
        Nat.sub_sub]
      omega

private lemma blockIndex_map_sum_eq_of_flatten_eq :
    ∀ (LG : List (List ℕ)) {i j : ℕ},
      blockIndex LG.flatten i = blockIndex LG.flatten j →
        blockIndex (LG.map List.sum) i = blockIndex (LG.map List.sum) j
  | [], _, _, _ => rfl
  | l :: ls, i, j, hij => by
      rw [List.flatten_cons] at hij
      rw [List.map_cons, blockIndex_cons, blockIndex_cons]
      by_cases hi : i < l.sum <;> by_cases hj : j < l.sum
      · simp only [hi, hj, ↓reduceIte]
      · exfalso
        have hlt := blockIndex_append_lt l ls.flatten hi
        have hge := blockIndex_append_ge l ls.flatten (Nat.not_lt.mp hj)
        omega
      · exfalso
        have hge := blockIndex_append_ge l ls.flatten (Nat.not_lt.mp hi)
        have hlt := blockIndex_append_lt l ls.flatten hj
        omega
      · simp only [hi, hj, ↓reduceIte]
        rw [blockIndex_append_ge l ls.flatten (Nat.not_lt.mp hi),
          blockIndex_append_ge l ls.flatten (Nat.not_lt.mp hj)] at hij
        exact congrArg (· + 1)
          (blockIndex_map_sum_eq_of_flatten_eq ls (Nat.add_left_cancel hij))

private lemma sum_flatten_eq_sum_map_sum :
    ∀ (LG : List (List ℕ)), LG.flatten.sum = (LG.map List.sum).sum
  | [] => rfl
  | l :: ls => by
      rw [List.flatten_cons, List.sum_append, List.map_cons, List.sum_cons,
        sum_flatten_eq_sum_map_sum ls]

private lemma exists_list_list_eq (G : Multiset (Multiset ℕ)) :
    ∃ LG : List (List ℕ),
      (LG.map ((↑) : List ℕ → Multiset ℕ) : Multiset (Multiset ℕ)) = G := by
  induction G using Quotient.inductionOn with | _ L₁ =>
  suffices ∃ LG : List (List ℕ), LG.map ((↑) : List ℕ → Multiset ℕ) = L₁ by
    obtain ⟨LG, hLG⟩ := this
    exact ⟨LG, congrArg ((↑) : List (Multiset ℕ) → Multiset (Multiset ℕ)) hLG⟩
  induction L₁ with
  | nil => exact ⟨[], rfl⟩
  | cons g L₁ ih =>
      induction g using Quotient.inductionOn with | _ l =>
      obtain ⟨LG, rfl⟩ := ih
      exact ⟨l :: LG, rfl⟩

/-- An integer partition `μ` of `n` is coarser than `ν` if and only if there exist equivalence
relations `d ≤ e` on `Fin n` with `d.finBlockPartition = ν` and `e.finBlockPartition = μ`. -/
theorem isCoarser_iff_exists_setoid_le {n : ℕ} {μ ν : n.Partition} :
    μ.IsCoarser ν ↔
      ∃ d e : Setoid (Fin n), d ≤ e ∧ d.finBlockPartition = ν ∧ e.finBlockPartition = μ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨G, _, hjoin, hsum⟩ := h
    obtain ⟨LG, rfl⟩ := exists_list_list_eq G
    have hflat_coe : (LG.flatten : Multiset ℕ) = ν.parts := by
      rw [← Multiset.coe_join, hjoin]
    have hmap_coe : (LG.map List.sum : Multiset ℕ) = μ.parts := by
      have h1 :
          ((LG.map ((↑) : List ℕ → Multiset ℕ) : Multiset (Multiset ℕ)).map Multiset.sum) =
            (LG.map List.sum : Multiset ℕ) := by
        rw [Multiset.map_coe, List.map_map]
        exact congrArg ((↑) : List ℕ → Multiset ℕ)
          (List.map_congr_left fun l _ ↦ Multiset.sum_coe l)
      rw [← h1, hsum]
    have hflat_sum : LG.flatten.sum = n := by
      rw [← Multiset.sum_coe, hflat_coe, ν.parts_sum]
    have hmap_sum : (LG.map List.sum).sum = n := by
      rw [← sum_flatten_eq_sum_map_sum, hflat_sum]
    let d₀ : Setoid (Fin n) := kerBlockSetoid LG.flatten n
    let e₀ : Setoid (Fin n) := kerBlockSetoid (LG.map List.sum) n
    have hd₀_le_e₀ : d₀ ≤ e₀ := fun _ _ hxy ↦ blockIndex_map_sum_eq_of_flatten_eq LG hxy
    have hd₀_parts : d₀.finBlockPartition = ν := by
      ext1
      rw [parts_finBlockPartition_kerBlockSetoid_congr _ hflat_sum.symm,
        parts_finBlockPartition_kerBlockSetoid _
          (fun p hp ↦ ν.parts_pos (hflat_coe ▸ Multiset.mem_coe.mpr hp)),
        hflat_coe]
    have he₀_parts : e₀.finBlockPartition = μ := by
      ext1
      rw [parts_finBlockPartition_kerBlockSetoid_congr _ hmap_sum.symm,
        parts_finBlockPartition_kerBlockSetoid _
          (fun p hp ↦ μ.parts_pos (hmap_coe ▸ Multiset.mem_coe.mpr hp)),
        hmap_coe]
    exact ⟨d₀, e₀, hd₀_le_e₀, hd₀_parts, he₀_parts⟩
  · rintro ⟨d, e, hle, rfl, rfl⟩
    exact Setoid.isCoarser_finBlockPartition_of_le hle

/-- If `μ.IsCoarser ν` and `e : Setoid (Fin n)` has block-size partition `μ`, then there exists a
refinement `d ≤ e` with block-size partition `ν`. -/
theorem exists_setoid_le_of_isCoarser {n : ℕ} {μ ν : n.Partition} (h : μ.IsCoarser ν)
    {e : Setoid (Fin n)} (he : e.finBlockPartition = μ) :
    ∃ d : Setoid (Fin n), d ≤ e ∧ d.finBlockPartition = ν := by
  obtain ⟨d₀, e₀, hle, hd₀, he₀⟩ := isCoarser_iff_exists_setoid_le.mp h
  obtain ⟨σ, rfl⟩ :=
    Setoid.finBlockPartition_eq_iff_exists_perm_smul.mp (he₀.trans he.symm)
  exact ⟨σ • d₀, Setoid.smul_le_smul_iff.mpr hle,
    (Setoid.finBlockPartition_smul σ d₀).trans hd₀⟩

/-- If `μ.IsCoarser ν` and `d : Setoid (Fin n)` has block-size partition `ν`, then there exists a
coarsening `e ≥ d` with block-size partition `μ`. -/
theorem exists_setoid_ge_of_isCoarser {n : ℕ} {μ ν : n.Partition} (h : μ.IsCoarser ν)
    {d : Setoid (Fin n)} (hd : d.finBlockPartition = ν) :
    ∃ e : Setoid (Fin n), d ≤ e ∧ e.finBlockPartition = μ := by
  obtain ⟨d₀, e₀, hle, hd₀, he₀⟩ := isCoarser_iff_exists_setoid_le.mp h
  obtain ⟨σ, rfl⟩ :=
    Setoid.finBlockPartition_eq_iff_exists_perm_smul.mp (hd₀.trans hd.symm)
  exact ⟨σ • e₀, Setoid.smul_le_smul_iff.mpr hle,
    (Setoid.finBlockPartition_smul σ e₀).trans he₀⟩

end IsCoarserLifting

section IsCoarserOrder

/-- `Nat.Partition.IsCoarser` is reflexive. -/
theorem IsCoarser.refl {n : ℕ} (μ : n.Partition) : μ.IsCoarser μ := by
  simpa only [finBlockPartition_canonicalSetoid] using
    Setoid.isCoarser_finBlockPartition_of_le (le_rfl : μ.canonicalSetoid ≤ μ.canonicalSetoid)

/-- `Nat.Partition.IsCoarser` is transitive. -/
theorem IsCoarser.trans {n : ℕ} {μ ν ρ : n.Partition}
    (h₁ : μ.IsCoarser ν) (h₂ : ν.IsCoarser ρ) : μ.IsCoarser ρ := by
  obtain ⟨d, hd_le, hd_part⟩ :=
    exists_setoid_le_of_isCoarser h₁ (finBlockPartition_canonicalSetoid μ)
  obtain ⟨c, hc_le, hc_part⟩ := exists_setoid_le_of_isCoarser h₂ hd_part
  exact isCoarser_iff_exists_setoid_le.mpr
    ⟨c, μ.canonicalSetoid, hc_le.trans hd_le, hc_part, finBlockPartition_canonicalSetoid μ⟩

/-- If `μ.IsCoarser ν`, then `μ` has at most as many parts as `ν`. -/
theorem IsCoarser.card_parts_le {n : ℕ} {μ ν : n.Partition} (h : μ.IsCoarser ν) :
    μ.parts.card ≤ ν.parts.card := by
  obtain ⟨d, e, hle, rfl, rfl⟩ := isCoarser_iff_exists_setoid_le.mp h
  rw [Setoid.card_parts_finBlockPartition, Setoid.card_parts_finBlockPartition]
  exact Setoid.numClasses_anti hle

/-- Between partitions of `n` with the same number of parts, `IsCoarser` holds if and only if they
are equal. -/
theorem isCoarser_iff_eq_of_card_parts_eq {n : ℕ} {μ ν : n.Partition}
    (hcard : μ.parts.card = ν.parts.card) :
    μ.IsCoarser ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsCoarser.refl μ⟩
  obtain ⟨d, e, hle, rfl, rfl⟩ := isCoarser_iff_exists_setoid_le.mp h
  rw [Setoid.card_parts_finBlockPartition, Setoid.card_parts_finBlockPartition] at hcard
  rw [(Setoid.numClasses_eq_iff_eq_of_le hle).mp hcard]

/-- `Nat.Partition.IsCoarser` is antisymmetric. -/
theorem IsCoarser.antisymm {n : ℕ} {μ ν : n.Partition}
    (h₁ : μ.IsCoarser ν) (h₂ : ν.IsCoarser μ) : μ = ν :=
  (isCoarser_iff_eq_of_card_parts_eq
    (le_antisymm h₁.card_parts_le h₂.card_parts_le)).mp h₁

/-- Every partition `μ` of `n` is coarser than `TauCeti.Nat.Partition.ones n`. -/
@[simp]
theorem isCoarser_ones {n : ℕ} (μ : n.Partition) :
    μ.IsCoarser (TauCeti.Nat.Partition.ones n) := by
  simpa only [finBlockPartition_canonicalSetoid, Setoid.finBlockPartition_bot] using
    Setoid.isCoarser_finBlockPartition_of_le (bot_le : (⊥ : Setoid (Fin n)) ≤ μ.canonicalSetoid)

/-- `TauCeti.Nat.Partition.ones n` is coarser than `μ` if and only if `μ = ones n`. -/
@[simp]
theorem ones_isCoarser_iff {n : ℕ} {μ : n.Partition} :
    (TauCeti.Nat.Partition.ones n).IsCoarser μ ↔ μ = TauCeti.Nat.Partition.ones n :=
  ⟨fun h ↦ h.antisymm (isCoarser_ones μ) |>.symm, fun h ↦ h ▸ IsCoarser.refl _⟩

/-- `Nat.Partition.indiscrete n` is coarser than every partition `μ` of `n`. -/
@[simp]
theorem indiscrete_isCoarser {n : ℕ} (μ : n.Partition) :
    (Nat.Partition.indiscrete n).IsCoarser μ := by
  simpa only [finBlockPartition_canonicalSetoid, Setoid.finBlockPartition_top] using
    Setoid.isCoarser_finBlockPartition_of_le (le_top : μ.canonicalSetoid ≤ (⊤ : Setoid (Fin n)))

/-- A partition `μ` of `n` is coarser than `Nat.Partition.indiscrete n` if and only if
`μ = indiscrete n`. -/
@[simp]
theorem isCoarser_indiscrete_iff {n : ℕ} {μ : n.Partition} :
    μ.IsCoarser (Nat.Partition.indiscrete n) ↔ μ = Nat.Partition.indiscrete n :=
  ⟨fun h ↦ h.antisymm (indiscrete_isCoarser μ), fun h ↦ h ▸ IsCoarser.refl _⟩

end IsCoarserOrder

section Witnesses

/-- Concrete positive strict-coarsening witness on `n = 4`: the partition `(2, 2)` is strictly
coarser than `(2, 1, 1)` under `Nat.Partition.IsCoarser`. -/
theorem exists_strict_isCoarser_fin_four :
    ∃ μ ν : (4 : ℕ).Partition,
      μ.parts = {2, 2} ∧ ν.parts = {2, 1, 1} ∧ μ.IsCoarser ν ∧ ¬ ν.IsCoarser μ := by
  let μ : (4 : ℕ).Partition := ⟨{2, 2}, by decide, rfl⟩
  let ν : (4 : ℕ).Partition := ⟨{2, 1, 1}, by decide, rfl⟩
  refine ⟨μ, ν, rfl, rfl, ?_, ?_⟩
  · refine ⟨({{2}, {1, 1}} : Multiset (Multiset ℕ)), by decide, ?_, ?_⟩
    · decide
    · decide
  · intro h
    have hle := h.card_parts_le
    have hν : ν.parts.card = 3 := rfl
    have hμ : μ.parts.card = 2 := rfl
    omega

/-- Concrete negative incomparability witness on `n = 4`: the partitions `(3, 1)` and `(2, 2)` are
incomparable under `Nat.Partition.IsCoarser`. -/
theorem exists_incomparable_isCoarser_fin_four :
    ∃ μ ν : (4 : ℕ).Partition,
      μ.parts = {3, 1} ∧ ν.parts = {2, 2} ∧ ¬ μ.IsCoarser ν ∧ ¬ ν.IsCoarser μ := by
  let μ : (4 : ℕ).Partition := ⟨{3, 1}, by decide, rfl⟩
  let ν : (4 : ℕ).Partition := ⟨{2, 2}, by decide, rfl⟩
  have hcard : μ.parts.card = ν.parts.card := rfl
  have hne : μ ≠ ν := by
    intro heq
    have h3 : (3 : ℕ) ∈ ν.parts := by
      rw [← heq]
      decide
    exact absurd h3 (by decide)
  exact ⟨μ, ν, rfl, rfl,
    fun h ↦ hne ((isCoarser_iff_eq_of_card_parts_eq hcard).mp h),
    fun h ↦ hne.symm ((isCoarser_iff_eq_of_card_parts_eq hcard.symm).mp h)⟩

end Witnesses

end Nat.Partition
