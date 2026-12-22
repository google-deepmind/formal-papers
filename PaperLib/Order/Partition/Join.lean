module

public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.Noncrossing
public import PaperLib.Order.Partition.SetoidRank

/-!
# Equivalence-Relation Isomorphism and the Partition Join Lattice

This module establishes the canonical order isomorphism `Finpartition.orderIsoSetoid` between
finite set partitions `Finpartition s` of an arbitrary finite set `s : Finset α` and equivalence
relations `Setoid ↥s` on the subtype `↥s`, transports the supremum of equivalence relations to
equip `Finpartition s` with `SemilatticeSup` and `Lattice` instances compatible (with zero
diamonds) with `Mathlib`'s `PartialOrder`, `SemilatticeInf`, `OrderBot`, and `OrderTop` instances,
bridges equivalence-class counts `Setoid.numClasses` and covering relations `CovBy` across
`Finpartition.toSetoid`, and identifies the modular two-block merge `Finpartition.mergeParts` with
the lattice join `P ⊔ Finpartition.pairPartition s x y hxy`.

## Main declarations

- `Finpartition.toSetoid`, `Finpartition.toSetoid_def`, `Finpartition.toSetoid_r_iff`,
  `Finpartition.instDecidableRelToSetoid`, `Finpartition.toSetoid_le_iff`,
  `Finpartition.toSetoid_injective`: equivalence relation on `↥s` induced by
  `Finpartition.SameBlock` together with decidability, refinement reflection, and injectivity.
- `Finpartition.subtypeClass`, `Finpartition.ofSubtypeSetoid`, `Finpartition.ofSubtypeSetoid_def`,
  `Finpartition.parts_ofSubtypeSetoid`, `Finpartition.mem_parts_ofSubtypeSetoid_iff`,
  `Finpartition.toSetoid_ofSubtypeSetoid`, `Finpartition.ofSubtypeSetoid_toSetoid`: finite
  partition of `s` induced by an equivalence relation `r : Setoid ↥s` and mutual inverse identities
  with `Finpartition.toSetoid`.
- `Finpartition.orderIsoSetoid`, `Finpartition.orderIsoSetoid_apply`,
  `Finpartition.orderIsoSetoid_symm_apply`, `Finpartition.quotientToSetoidEquivParts`,
  `Finpartition.numClasses_toSetoid`, `Finpartition.card_parts_ofSubtypeSetoid`,
  `Finpartition.covBy_iff_toSetoid_covBy`: canonical order isomorphism
  `Finpartition s ≃o Setoid ↥s`, quotient-to-parts bijection, rank equality
  `P.toSetoid.numClasses = #P.parts`, and covering-relation equivalence.
- `Finpartition.instSemilatticeSup`, `Finpartition.instLattice`, `Finpartition.sup_def`,
  `Finpartition.toSetoid_sup`, `Finpartition.orderIsoSetoid_sup`,
  `Finpartition.orderIsoSetoid_inf`, `Finpartition.sameBlock_sup_iff`,
  `Finpartition.sameBlock_sup_iff_forall`, `Finpartition.sup_le_iff_toSetoid`,
  `Finpartition.sup_le_iff_sameBlock`, `Finpartition.le_sup_iff_toSetoid`,
  `Finpartition.le_sup_iff_sameBlock`, `Finpartition.card_parts_add_card_parts_le`: diamond-free
  join-semilattice and lattice instances on `Finpartition s`, transitive-closure and universal
  characterizations of `(P ⊔ Q).SameBlock`, refinement criteria, and Sylvester submodularity for
  part counts.
- `Finpartition.toSetoid_pairPartition`, `Finpartition.sup_pairPartition_eq_left`,
  `Finpartition.sameBlock_sup_pairPartition_iff`, `Finpartition.mergeParts_eq_sup_pairPartition`,
  `Finpartition.mergeParts_part_eq_sup_pairPartition`,
  `Finpartition.card_parts_sup_pairPartition_add_one`: setoid image of `Finpartition.pairPartition`,
  identification `P.mergeParts hI hJ = P ⊔ pairPartition s x y hxy`, and one-step part-count
  decrement.
- `Finpartition.pairPartition_zero_one_sup_one_two_fin_three`,
  `Finpartition.exists_sup_eq_top_of_lt_top_fin_three`,
  `Finpartition.card_parts_pairPartition_zero_one_sup_two_three_fin_four`,
  `Finpartition.pairPartition_zero_one_sup_two_three_lt_top_fin_four`,
  `Finpartition.exists_bot_lt_sup_lt_top_fin_four`: concrete join witnesses on `Fin 3` and `Fin 4`.

## References

* Brendan Mallery, Adélie Garin, Justin Curry, *A Lattice-Theoretic Perspective on the
  Persistence Map*, arXiv:2203.00643 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Finpartition

section SubtypeClass
variable {α : Type*}

/-- The equivalence class in `s` of `a : ↥s` under an equivalence relation `r : Setoid ↥s`,
realized as a `Finset α` via subtype embedding of the `r a`-fiber of `s.attach`. -/
noncomputable def subtypeClass (s : Finset α) (r : Setoid ↥s) (a : ↥s) : Finset α :=
  (@Finset.filter (↥s) (r a) (Classical.decPred (r a)) s.attach).map
    (Function.Embedding.subtype _)

/-- Definitional formula for `Finpartition.subtypeClass`. -/
theorem subtypeClass_def (s : Finset α) (r : Setoid ↥s) (a : ↥s) :
    subtypeClass s r a =
      (@Finset.filter (↥s) (r a) (Classical.decPred (r a)) s.attach).map
        (Function.Embedding.subtype _) := rfl

/-- An element `x : α` belongs to `subtypeClass s r a` if and only if `x ∈ s` and `r a ⟨x, hx⟩`. -/
@[simp, grind =] theorem mem_subtypeClass_iff {s : Finset α} {r : Setoid ↥s} {a : ↥s} {x : α} :
    x ∈ subtypeClass s r a ↔ ∃ hx : x ∈ s, r a ⟨x, hx⟩ := by
  simp [subtypeClass, @Finset.mem_filter _ _ (Classical.decPred (r a))]

/-- For `a, b : ↥s`, the underlying element `b.1` belongs to `subtypeClass s r a` iff `r a b`. -/
@[grind =] theorem coe_mem_subtypeClass_iff {s : Finset α} {r : Setoid ↥s} {a b : ↥s} :
    b.val ∈ subtypeClass s r a ↔ r a b :=
  mem_subtypeClass_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨b.property, h⟩⟩

/-- Every equivalence class `subtypeClass s r a` is a subset of `s`. -/
theorem subtypeClass_subset (s : Finset α) (r : Setoid ↥s) (a : ↥s) : subtypeClass s r a ⊆ s :=
  fun _ hx ↦ (mem_subtypeClass_iff.mp hx).1

/-- Every equivalence class `subtypeClass s r a` contains `a.1` and is therefore nonempty. -/
theorem subtypeClass_nonempty (s : Finset α) (r : Setoid ↥s) (a : ↥s) :
    (subtypeClass s r a).Nonempty := ⟨a.val, coe_mem_subtypeClass_iff.mpr (r.refl' a)⟩

/-- Two equivalence classes `subtypeClass s r a` and `subtypeClass s r b` coincide iff `r a b`. -/
theorem subtypeClass_eq_iff {s : Finset α} {r : Setoid ↥s} {a b : ↥s} :
    subtypeClass s r a = subtypeClass s r b ↔ r a b := by
  refine ⟨fun h ↦ coe_mem_subtypeClass_iff.mp (h ▸ coe_mem_subtypeClass_iff.mpr (r.refl' b)),
    fun hab ↦ ?_⟩
  ext x; simp only [mem_subtypeClass_iff]
  exact ⟨fun ⟨hx, hax⟩ ↦ ⟨hx, r.trans' (r.symm' hab) hax⟩,
    fun ⟨hx, hbx⟩ ↦ ⟨hx, r.trans' hab hbx⟩⟩

end SubtypeClass

section ToSetoid
variable {α : Type*} [DecidableEq α]

section ImplicitSet
variable {s : Finset α}

/-- Equivalence relation on the subtype `↥s` induced by a finite partition `P : Finpartition s`,
relating `a` and `b` when they lie in the same block of `P`. -/
def toSetoid (P : Finpartition s) : Setoid ↥s where
  r a b := P.SameBlock a.val b.val
  iseqv := ⟨fun a ↦ P.sameBlock_refl a.property, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional formula for `Finpartition.toSetoid`. -/
theorem toSetoid_def (P : Finpartition s) :
    P.toSetoid = ⟨fun a b ↦ P.SameBlock a.val b.val,
      ⟨fun a ↦ P.sameBlock_refl a.property, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩ := rfl

/-- Two elements `a, b : ↥s` are related by `P.toSetoid` if and only if `P.SameBlock a.1 b.1`. -/
@[simp] theorem toSetoid_r_iff (P : Finpartition s) (a b : ↥s) :
    P.toSetoid a b ↔ P.SameBlock a.val b.val := Iff.rfl

/-- Decidability of the equivalence relation `P.toSetoid` when equality on `α` is decidable. -/
instance instDecidableRelToSetoid (P : Finpartition s) : DecidableRel P.toSetoid :=
  fun a b ↦ inferInstanceAs (Decidable (P.SameBlock a.val b.val))

/-- `P.toSetoid ≤ Q.toSetoid` in `Setoid ↥s` if and only if `P ≤ Q` in `Finpartition s`. -/
@[simp, grind =] theorem toSetoid_le_iff {P Q : Finpartition s} :
    P.toSetoid ≤ Q.toSetoid ↔ P ≤ Q := by
  rw [le_iff_sameBlock]
  exact ⟨fun h i hi j hj hij ↦ @h ⟨i, hi⟩ ⟨j, hj⟩ hij, fun h a b hab ↦ h a.val a.property b.val
      b.property hab⟩

/-- `P.toSetoid < Q.toSetoid` in `Setoid ↥s` if and only if `P < Q` in `Finpartition s`. -/
@[simp, grind =] theorem toSetoid_lt_iff {P Q : Finpartition s} :
    P.toSetoid < Q.toSetoid ↔ P < Q := by simp only [lt_iff_le_not_ge, toSetoid_le_iff]

/-- `Finpartition.toSetoid` is injective on `Finpartition s`. -/
theorem toSetoid_injective : Function.Injective (toSetoid (s := s)) :=
  fun _ _ h ↦ le_antisymm (toSetoid_le_iff.mp h.le) (toSetoid_le_iff.mp h.ge)

/-- Two finite partitions of `s` have equal induced setoids on `↥s` iff they are equal. -/
@[simp, grind =] theorem toSetoid_inj {P Q : Finpartition s} :
    P.toSetoid = Q.toSetoid ↔ P = Q := toSetoid_injective.eq_iff

/-- Two elements `x, y : α` lie in the same block of `P ⊓ Q` if and only if they lie in the same
block of `P` and in the same block of `Q`. -/
theorem sameBlock_inf_iff (P Q : Finpartition s) (x y : α) :
    (P ⊓ Q).SameBlock x y ↔ P.SameBlock x y ∧ Q.SameBlock x y := by
  rw [sameBlock_iff_mem_part, part_inf, mem_inter, ← sameBlock_iff_mem_part,
    ← sameBlock_iff_mem_part]

/-- `Finpartition.toSetoid` preserves binary meets: `(P ⊓ Q).toSetoid = P.toSetoid ⊓ Q.toSetoid`. -/
@[simp, grind =] theorem toSetoid_inf (P Q : Finpartition s) :
    (P ⊓ Q).toSetoid = P.toSetoid ⊓ Q.toSetoid := by
        ext a b; exact sameBlock_inf_iff P Q a.val b.val

end ImplicitSet

/-- The discrete partition `⊥ : Finpartition s` induces the discrete setoid `⊥ : Setoid ↥s`. -/
@[simp, grind =] theorem toSetoid_bot (s : Finset α) : (⊥ : Finpartition s).toSetoid = ⊥ := by
  ext a b; rw [toSetoid_r_iff, Setoid.bot_def]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ (⊥ : Finpartition s).sameBlock_refl a.property⟩
  by_contra hne; exact not_sameBlock_bot_of_ne hne h

/-- The indiscrete partition `⊤ : Finpartition s` induces the universal setoid `⊤ : Setoid ↥s`. -/
@[simp, grind =] theorem toSetoid_top (s : Finset α) : (⊤ : Finpartition s).toSetoid = ⊤ := by
  ext a b
  simpa only [toSetoid_r_iff, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, iff_true] using
    sameBlock_top a.property b.property

/-- When `r` carries a `DecidableRel` instance, `subtypeClass s r a` equals the image under
`Subtype.val` of `s.attach.filter (r a)`. -/
theorem subtypeClass_eq_image_filter (s : Finset α) (r : Setoid ↥s) [DecidableRel r] (a : ↥s) :
    subtypeClass s r a = (s.attach.filter (r a)).image Subtype.val := by
  ext x; simp [mem_subtypeClass_iff]

/-- Finite partition of `s` induced by an equivalence relation `r : Setoid ↥s`, whose parts are
the equivalence classes `subtypeClass s r a` for `a ∈ s.attach`. -/
noncomputable def ofSubtypeSetoid (s : Finset α) (r : Setoid ↥s) : Finpartition s :=
  ofExistsUnique (s.attach.image (subtypeClass s r))
    (fun _ hB ↦ by obtain ⟨a, -, rfl⟩ := mem_image.mp hB; exact subtypeClass_subset s r a)
    (fun x hx ↦ by
      refine ⟨subtypeClass s r ⟨x, hx⟩, ⟨mem_image_of_mem _ (mem_attach s ⟨x, hx⟩),
        coe_mem_subtypeClass_iff.mpr (r.refl' ⟨x, hx⟩)⟩, ?_⟩
      rintro B ⟨hB, hxB⟩; obtain ⟨a, -, rfl⟩ := mem_image.mp hB
      exact subtypeClass_eq_iff.mpr ((coe_mem_subtypeClass_iff (a := a) (b := ⟨x, hx⟩)).mp hxB))
    (fun hempty ↦ by
      obtain ⟨a, -, ha⟩ := mem_image.mp hempty; exact (subtypeClass_nonempty s r a).ne_empty ha)

/-- Definitional formula for the parts of `Finpartition.ofSubtypeSetoid`. -/
theorem ofSubtypeSetoid_def (s : Finset α) (r : Setoid ↥s) :
    (ofSubtypeSetoid s r).parts = s.attach.image (subtypeClass s r) := rfl

/-- The parts of `ofSubtypeSetoid s r` are `s.attach.image (subtypeClass s r)`. -/
theorem parts_ofSubtypeSetoid (s : Finset α) (r : Setoid ↥s) :
    (ofSubtypeSetoid s r).parts = s.attach.image (subtypeClass s r) := rfl

/-- When `r` carries a `DecidableRel` instance, the parts of `ofSubtypeSetoid s r` are obtained by
filtering `s.attach` by `r a` and projecting via `Subtype.val`. -/
theorem parts_ofSubtypeSetoid_eq_image_filter (s : Finset α) (r : Setoid ↥s) [DecidableRel r] :
    (ofSubtypeSetoid s r).parts =
      s.attach.image fun a ↦ (s.attach.filter (r a)).image Subtype.val :=
  (parts_ofSubtypeSetoid s r).trans (image_congr fun a _ ↦ subtypeClass_eq_image_filter s r a)

/-- For `a : ↥s`, the block of `ofSubtypeSetoid s r` containing `a.1` is `subtypeClass s r a`. -/
theorem part_ofSubtypeSetoid (s : Finset α) (r : Setoid ↥s) (a : ↥s) :
    (ofSubtypeSetoid s r).part a.val = subtypeClass s r a :=
  (ofSubtypeSetoid s r).part_eq_of_mem (mem_image_of_mem _ (mem_attach s a))
    (coe_mem_subtypeClass_iff.mpr (r.refl' a))

section OfSubtypeSetoidProps
variable {s : Finset α}

/-- A finset `B` belongs to `(ofSubtypeSetoid s r).parts` if and only if `B = subtypeClass s r a`
for some `a : ↥s`. -/
theorem mem_parts_ofSubtypeSetoid_iff_subtypeClass {r : Setoid ↥s} {B : Finset α} :
    B ∈ (ofSubtypeSetoid s r).parts ↔ ∃ a : ↥s, subtypeClass s r a = B := by
  simp [parts_ofSubtypeSetoid]

/-- A finset `B` is a block of `ofSubtypeSetoid s r` if and only if `B ⊆ s` and `B` is the
`r`-equivalence class of some `a : ↥s`. -/
@[simp, grind =] theorem mem_parts_ofSubtypeSetoid_iff {r : Setoid ↥s} {B : Finset α} :
    B ∈ (ofSubtypeSetoid s r).parts ↔ ∃ a : ↥s, B ⊆ s ∧ ∀ b : ↥s, b.val ∈ B ↔ r a b := by
  rw [mem_parts_ofSubtypeSetoid_iff_subtypeClass]
  refine ⟨fun ⟨a, hB⟩ ↦ ⟨a, hB ▸ subtypeClass_subset s r a, fun b ↦ ?_⟩,
    fun ⟨a, hBs, hrel⟩ ↦ ⟨a, ?_⟩⟩
  · rw [← hB, coe_mem_subtypeClass_iff]
  · ext x; rw [mem_subtypeClass_iff]
    exact ⟨fun ⟨hx, hax⟩ ↦ (hrel ⟨x, hx⟩).mpr hax,
      fun hxB ↦ ⟨hBs hxB, (hrel ⟨x, hBs hxB⟩).mp hxB⟩⟩

/-- For `a, b : ↥s`, `a.1` lies in `(ofSubtypeSetoid s r).part b.1` if and only if `r a b`. -/
@[simp, grind =] theorem mem_part_ofSubtypeSetoid_iff {r : Setoid ↥s} {a b : ↥s} :
    a.val ∈ (ofSubtypeSetoid s r).part b.val ↔ r a b := by
  rw [part_ofSubtypeSetoid, coe_mem_subtypeClass_iff, r.comm']

/-- For `a, b : ↥s`, `(ofSubtypeSetoid s r).SameBlock a.1 b.1` holds if and only if `r a b`. -/
@[grind =] theorem sameBlock_ofSubtypeSetoid_iff {r : Setoid ↥s} {a b : ↥s} :
    (ofSubtypeSetoid s r).SameBlock a.val b.val ↔ r a b := by
  rw [sameBlock_iff_mem_part, mem_part_ofSubtypeSetoid_iff]

end OfSubtypeSetoidProps

/-- The induced setoid of `ofSubtypeSetoid s r` recovers `r`. -/
@[simp, grind =] theorem toSetoid_ofSubtypeSetoid (s : Finset α) (r : Setoid ↥s) :
    (ofSubtypeSetoid s r).toSetoid = r := by ext a b; exact sameBlock_ofSubtypeSetoid_iff

/-- Constructing `ofSubtypeSetoid` from `P.toSetoid` recovers `P`. -/
@[simp] theorem ofSubtypeSetoid_toSetoid {s : Finset α} (P : Finpartition s) :
    ofSubtypeSetoid s P.toSetoid = P := toSetoid_injective (toSetoid_ofSubtypeSetoid s P.toSetoid)

/-- `Finpartition.ofSubtypeSetoid s` is injective. -/
theorem ofSubtypeSetoid_injective (s : Finset α) : Function.Injective (ofSubtypeSetoid s) :=
  Function.LeftInverse.injective (toSetoid_ofSubtypeSetoid s)

/-- `ofSubtypeSetoid s r₁ = ofSubtypeSetoid s r₂` if and only if `r₁ = r₂`. -/
@[simp, grind =] theorem ofSubtypeSetoid_inj {s : Finset α} {r₁ r₂ : Setoid ↥s} :
    ofSubtypeSetoid s r₁ = ofSubtypeSetoid s r₂ ↔ r₁ = r₂ := (ofSubtypeSetoid_injective s).eq_iff

/-- `ofSubtypeSetoid s r₁ ≤ ofSubtypeSetoid s r₂` if and only if `r₁ ≤ r₂`. -/
@[simp, grind =] theorem ofSubtypeSetoid_le_iff {s : Finset α} {r₁ r₂ : Setoid ↥s} :
    ofSubtypeSetoid s r₁ ≤ ofSubtypeSetoid s r₂ ↔ r₁ ≤ r₂ := by
  rw [← toSetoid_le_iff, toSetoid_ofSubtypeSetoid, toSetoid_ofSubtypeSetoid]

/-- `ofSubtypeSetoid s ⊥` is the discrete partition `⊥`. -/
@[simp, grind =] theorem ofSubtypeSetoid_bot (s : Finset α) : ofSubtypeSetoid s ⊥ = ⊥ :=
  toSetoid_injective (by rw [toSetoid_ofSubtypeSetoid, toSetoid_bot])

/-- `ofSubtypeSetoid s ⊤` is the indiscrete partition `⊤`. -/
@[simp, grind =] theorem ofSubtypeSetoid_top (s : Finset α) : ofSubtypeSetoid s ⊤ = ⊤ :=
  toSetoid_injective (by rw [toSetoid_ofSubtypeSetoid, toSetoid_top])

/-- `ofSubtypeSetoid s` preserves binary meets. -/
@[simp, grind =] theorem ofSubtypeSetoid_inf (s : Finset α) (r₁ r₂ : Setoid ↥s) :
    ofSubtypeSetoid s (r₁ ⊓ r₂) = ofSubtypeSetoid s r₁ ⊓ ofSubtypeSetoid s r₂ :=
  toSetoid_injective (by simp)

/-- Canonical order isomorphism `Finpartition s ≃o Setoid ↥s` sending a finite partition `P` of `s`
to `P.toSetoid` and an equivalence relation `r : Setoid ↥s` to `ofSubtypeSetoid s r`. -/
noncomputable def orderIsoSetoid (s : Finset α) : Finpartition s ≃o Setoid ↥s where
  toFun := toSetoid
  invFun := ofSubtypeSetoid s
  left_inv := ofSubtypeSetoid_toSetoid
  right_inv := toSetoid_ofSubtypeSetoid s
  map_rel_iff' := toSetoid_le_iff

/-- Definitional formula for `Finpartition.orderIsoSetoid`. -/
theorem orderIsoSetoid_def (s : Finset α) :
    orderIsoSetoid s =
      { toFun := toSetoid, invFun := ofSubtypeSetoid s, left_inv := ofSubtypeSetoid_toSetoid,
        right_inv := toSetoid_ofSubtypeSetoid s, map_rel_iff' := toSetoid_le_iff } := rfl

/-- Evaluation of `orderIsoSetoid s` at `P` is `P.toSetoid`. -/
@[simp, grind =] theorem orderIsoSetoid_apply {s : Finset α} (P : Finpartition s) :
    orderIsoSetoid s P = P.toSetoid := rfl

/-- Evaluation of `(orderIsoSetoid s).symm` at `r` is `ofSubtypeSetoid s r`. -/
@[simp, grind =] theorem orderIsoSetoid_symm_apply {s : Finset α} (r : Setoid ↥s) :
    (orderIsoSetoid s).symm r = ofSubtypeSetoid s r := rfl

/-- `orderIsoSetoid s` maps `⊥` to `⊥`. -/
theorem orderIsoSetoid_bot (s : Finset α) : orderIsoSetoid s ⊥ = ⊥ := map_bot (orderIsoSetoid s)

/-- `orderIsoSetoid s` maps `⊤` to `⊤`. -/
theorem orderIsoSetoid_top (s : Finset α) : orderIsoSetoid s ⊤ = ⊤ := map_top (orderIsoSetoid s)

/-- `orderIsoSetoid s` preserves binary meets `⊓`. -/
theorem orderIsoSetoid_inf {s : Finset α} (P Q : Finpartition s) :
    orderIsoSetoid s (P ⊓ Q) = orderIsoSetoid s P ⊓ orderIsoSetoid s Q :=
  map_inf (orderIsoSetoid s) P Q

section RankAndCovers
variable {s : Finset α}

/-- Canonical bijection between the quotient `Quotient P.toSetoid` and the blocks `P.parts` of a
finite partition `P : Finpartition s`. -/
noncomputable def quotientToSetoidEquivParts (P : Finpartition s) :
    Quotient P.toSetoid ≃ P.parts where
  toFun := Quotient.lift (fun a : ↥s ↦ ⟨P.part a.val, P.part_mem.mpr a.property⟩) fun _ b hab ↦
    Subtype.ext ((sameBlock_iff_part_eq b.property).mp hab)
  invFun B := Quotient.mk P.toSetoid ⟨P.partRep B.property, P.le B.property
      (P.partRep_mem B.property)⟩
  left_inv q := by
    induction q using Quotient.ind with | _ a
    exact Quotient.sound ((P.sameBlock_iff _ _).mpr
      ⟨P.part a.val, P.part_mem.mpr a.property, P.partRep_mem
          (P.part_mem.mpr a.property), P.mem_part a.property⟩)
  right_inv B := Subtype.ext (P.part_partRep B.property)

/-- Definitional formula for the forward map of `Finpartition.quotientToSetoidEquivParts`. -/
theorem quotientToSetoidEquivParts_def (P : Finpartition s) (q : Quotient P.toSetoid) :
    P.quotientToSetoidEquivParts q =
      Quotient.lift (fun a : ↥s ↦ ⟨P.part a.val, P.part_mem.mpr a.property⟩)
        (fun _ b hab ↦ Subtype.ext ((sameBlock_iff_part_eq b.property).mp hab)) q := rfl

/-- `quotientToSetoidEquivParts` maps the class of `a : ↥s` to `P.part a.1`. -/
@[simp] theorem quotientToSetoidEquivParts_mk (P : Finpartition s) (a : ↥s) :
    (P.quotientToSetoidEquivParts (Quotient.mk P.toSetoid a)).val = P.part a.val := rfl

/-- `quotientToSetoidEquivParts.symm` sends `B : P.parts` to the class of `P.partRep B.2`. -/
@[simp] theorem quotientToSetoidEquivParts_symm_apply (P : Finpartition s) (B : P.parts) :
    P.quotientToSetoidEquivParts.symm B =
      Quotient.mk P.toSetoid ⟨P.partRep B.property, P.le B.property
          (P.partRep_mem B.property)⟩ := rfl

/-- The number of equivalence classes of `P.toSetoid` equals `#P.parts`. -/
@[simp] theorem numClasses_toSetoid (P : Finpartition s) : P.toSetoid.numClasses = #P.parts := by
  rw [Setoid.numClasses_def, Nat.card_congr P.quotientToSetoidEquivParts, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- `Q` covers `P` in `Finpartition s` if and only if `Q.toSetoid` covers `P.toSetoid` in
`Setoid ↥s`. -/
theorem covBy_iff_toSetoid_covBy {P Q : Finpartition s} : P ⋖ Q ↔ P.toSetoid ⋖ Q.toSetoid := by
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨toSetoid_lt_iff.mpr hlt, fun r hPr hrQ ↦ ?_⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨toSetoid_lt_iff.mp hlt, fun R hPR hRQ ↦
      hcov (toSetoid_lt_iff.mpr hPR) (toSetoid_lt_iff.mpr hRQ)⟩⟩
  rw [← toSetoid_ofSubtypeSetoid s r] at hPr hrQ
  exact hcov (toSetoid_lt_iff.mp hPr) (toSetoid_lt_iff.mp hrQ)

/-- `Q.toSetoid` covers `P.toSetoid` in `Setoid ↥s` if and only if `Q` covers `P` in
`Finpartition s`. -/
@[simp, grind =] theorem toSetoid_covBy_toSetoid_iff {P Q : Finpartition s} :
    P.toSetoid ⋖ Q.toSetoid ↔ P ⋖ Q := covBy_iff_toSetoid_covBy.symm

end RankAndCovers

/-- The number of parts of `ofSubtypeSetoid s r` equals `r.numClasses`. -/
@[simp, grind =] theorem card_parts_ofSubtypeSetoid (s : Finset α) (r : Setoid ↥s) :
    #(ofSubtypeSetoid s r).parts = r.numClasses := by
  rw [← numClasses_toSetoid, toSetoid_ofSubtypeSetoid]

end ToSetoid

section JoinLattice
variable {α : Type*} [DecidableEq α]

/-- Join-semilattice structure on `Finpartition s`, transporting the join `⊔` of equivalence
relations across `Finpartition.orderIsoSetoid` while sharing `Mathlib`'s `PartialOrder`. -/
noncomputable instance instSemilatticeSup (s : Finset α) : SemilatticeSup (Finpartition s) :=
  { (inferInstance : PartialOrder (Finpartition s)) with
    sup P Q := ofSubtypeSetoid s (P.toSetoid ⊔ Q.toSetoid)
    le_sup_left P Q := by rw [← toSetoid_le_iff, toSetoid_ofSubtypeSetoid]; exact le_sup_left
    le_sup_right P Q := by rw [← toSetoid_le_iff, toSetoid_ofSubtypeSetoid]; exact le_sup_right
    sup_le P Q R hPR hQR := by
      rw [← toSetoid_le_iff, toSetoid_ofSubtypeSetoid]
      exact sup_le (toSetoid_le_iff.mpr hPR) (toSetoid_le_iff.mpr hQR) }

/-- Lattice structure on `Finpartition s` combining `Mathlib`'s `SemilatticeInf` (definitionally
unchanged) with `Finpartition.instSemilatticeSup`. -/
noncomputable instance instLattice (s : Finset α) : Lattice (Finpartition s) :=
  { (inferInstance : SemilatticeInf (Finpartition s)), instSemilatticeSup s with }

section JoinProps
variable {s : Finset α}

/-- Definitional formula for the join `P ⊔ Q` of two finite partitions of `s`. -/
theorem sup_def (P Q : Finpartition s) : P ⊔ Q = ofSubtypeSetoid s (P.toSetoid ⊔ Q.toSetoid) := rfl

/-- `Finpartition.toSetoid` preserves binary joins: `(P ⊔ Q).toSetoid = P.toSetoid ⊔ Q.toSetoid`. -/
@[simp, grind =] theorem toSetoid_sup (P Q : Finpartition s) :
    (P ⊔ Q).toSetoid = P.toSetoid ⊔ Q.toSetoid :=
  toSetoid_ofSubtypeSetoid s (P.toSetoid ⊔ Q.toSetoid)

/-- `orderIsoSetoid s` preserves binary joins `⊔`. -/
theorem orderIsoSetoid_sup (P Q : Finpartition s) :
    orderIsoSetoid s (P ⊔ Q) = orderIsoSetoid s P ⊔ orderIsoSetoid s Q :=
  map_sup (orderIsoSetoid s) P Q

private lemma eq_or_sameBlock_sup_of_eqvGen {P Q : Finpartition s} {x y : α}
    (h : Relation.EqvGen (fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v) x y) :
    x = y ∨ (P ⊔ Q).SameBlock x y := by
  induction h with
  | rel _ _ huv =>
      exact Or.inr (huv.elim (fun hP ↦ hP.mono le_sup_left) (fun hQ ↦ hQ.mono le_sup_right))
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm SameBlock.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      · exact ih₂.elim (fun h₂ ↦ h₂ ▸ Or.inr h₁) fun h₂ ↦ Or.inr (h₁.trans h₂)

private lemma eqvGen_val_of_eqvGen_subtype {P Q : Finpartition s} {a b : ↥s}
    (h : Relation.EqvGen (fun u v : ↥s ↦ P.SameBlock u.val v.val ∨ Q.SameBlock u.val v.val) a b) :
    Relation.EqvGen (fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v) a.val b.val := by
  induction h with
  | rel u v huv => exact Relation.EqvGen.rel u.val v.val huv
  | refl u => exact Relation.EqvGen.refl u.val
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Two elements `x, y : α` lie in the same block of `P ⊔ Q` if and only if `x ∈ s` and `(x, y)`
belongs to the equivalence closure of `fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v`. -/
theorem sameBlock_sup_iff (P Q : Finpartition s) (x y : α) :
    (P ⊔ Q).SameBlock x y ↔
      x ∈ s ∧ Relation.EqvGen (fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v) x y := by
  refine ⟨fun h ↦ ⟨h.fst_mem, ?_⟩, fun ⟨hx, hgen⟩ ↦ ?_⟩
  · have hsetoid : (P.toSetoid ⊔ Q.toSetoid) ⟨x, h.fst_mem⟩ ⟨y, h.snd_mem⟩ := by
      rwa [← toSetoid_sup, toSetoid_r_iff]
    rw [Setoid.sup_eq_eqvGen] at hsetoid
    exact eqvGen_val_of_eqvGen_subtype hsetoid
  · exact (eq_or_sameBlock_sup_of_eqvGen hgen).elim (fun h ↦ h ▸ (P ⊔ Q).sameBlock_refl hx) id

/-- For `x ∈ s`, `x` and `y` lie in the same block of `P ⊔ Q` iff `(x, y)` belongs to the
equivalence closure of `fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v`. -/
theorem sameBlock_sup_iff_of_mem (P Q : Finpartition s) {x y : α} (hx : x ∈ s) :
    (P ⊔ Q).SameBlock x y ↔
      Relation.EqvGen (fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v) x y := by
  rw [sameBlock_sup_iff, and_iff_right hx]

/-- Universal characterization of `(P ⊔ Q).SameBlock`: two elements `x, y : α` lie in the same
block of `P ⊔ Q` if and only if they lie in the same block of every common coarsening `R` of `P`
and `Q`. -/
theorem sameBlock_sup_iff_forall (P Q : Finpartition s) (x y : α) :
    (P ⊔ Q).SameBlock x y ↔ ∀ R : Finpartition s, P ≤ R → Q ≤ R → R.SameBlock x y :=
  ⟨fun h _ hPR hQR ↦ h.mono (sup_le hPR hQR), fun h ↦ h (P ⊔ Q) le_sup_left le_sup_right⟩

/-- Characterization of `P ⊔ Q ≤ R` in terms of `Finpartition.toSetoid`. -/
theorem sup_le_iff_toSetoid {P Q R : Finpartition s} :
    P ⊔ Q ≤ R ↔ P.toSetoid ≤ R.toSetoid ∧ Q.toSetoid ≤ R.toSetoid := by
  rw [sup_le_iff, toSetoid_le_iff, toSetoid_le_iff]

/-- Characterization of `P ⊔ Q ≤ R` in terms of `Finpartition.SameBlock`: a partition `R` coarsens
`P ⊔ Q` iff `R` merges all `P`-equivalent pairs and all `Q`-equivalent pairs in `s`. -/
theorem sup_le_iff_sameBlock {P Q R : Finpartition s} :
    P ⊔ Q ≤ R ↔
      (∀ i ∈ s, ∀ j ∈ s, P.SameBlock i j → R.SameBlock i j) ∧
        (∀ i ∈ s, ∀ j ∈ s, Q.SameBlock i j → R.SameBlock i j) := by
  rw [sup_le_iff, le_iff_sameBlock, le_iff_sameBlock]

/-- Characterization of `R ≤ P ⊔ Q` in terms of `Finpartition.toSetoid`. -/
theorem le_sup_iff_toSetoid {P Q R : Finpartition s} :
    R ≤ P ⊔ Q ↔ R.toSetoid ≤ P.toSetoid ⊔ Q.toSetoid := by rw [← toSetoid_le_iff, toSetoid_sup]

/-- Characterization of `R ≤ P ⊔ Q` in terms of `Finpartition.SameBlock` and `Relation.EqvGen`. -/
theorem le_sup_iff_sameBlock {P Q R : Finpartition s} :
    R ≤ P ⊔ Q ↔
      ∀ i ∈ s, ∀ j ∈ s, R.SameBlock i j →
        Relation.EqvGen (fun u v ↦ P.SameBlock u v ∨ Q.SameBlock u v) i j := by
  rw [le_iff_sameBlock]
  exact forall₂_congr fun i hi ↦ forall₂_congr fun j _ ↦
    imp_congr_right fun _ ↦ sameBlock_sup_iff_of_mem P Q hi

/-- **Sylvester inequality for finite partitions**: for any `P, Q : Finpartition s`,
`#P.parts + #Q.parts ≤ #(P ⊔ Q).parts + #s`. -/
theorem card_parts_add_card_parts_le (P Q : Finpartition s) :
    #P.parts + #Q.parts ≤ #(P ⊔ Q).parts + #s := by
  rw [← numClasses_toSetoid P, ← numClasses_toSetoid Q, ← numClasses_toSetoid (P ⊔ Q),
    toSetoid_sup, ← Fintype.card_coe s]
  exact Setoid.numClasses_add_numClasses_le P.toSetoid Q.toSetoid

end JoinProps

/-- `ofSubtypeSetoid s` preserves binary joins `⊔`. -/
@[simp, grind =] theorem ofSubtypeSetoid_sup (s : Finset α) (r₁ r₂ : Setoid ↥s) :
    ofSubtypeSetoid s (r₁ ⊔ r₂) = ofSubtypeSetoid s r₁ ⊔ ofSubtypeSetoid s r₂ :=
  toSetoid_injective (by simp)

end JoinLattice

section MergePartsAndPairPartition
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The induced setoid of `pairPartition s x y hxy` on `↥s` equals `Setoid.pairSetoid` on the
corresponding subtype elements. -/
theorem toSetoid_pairPartition {x y : α} (hxy : {x, y} ⊆ s) :
    (pairPartition s x y hxy).toSetoid =
      Setoid.pairSetoid ⟨x, hxy (mem_insert_self x {y})⟩
        ⟨y, hxy (mem_insert_of_mem (mem_singleton_self y))⟩ := by
  ext a b; rw [toSetoid_r_iff, Setoid.pairSetoid_iff, sameBlock_iff]
  constructor
  · rintro ⟨B, hB, haB, hbB⟩
    rcases mem_parts_pairPartition.mp hB with rfl | ⟨k, -, rfl⟩
    · simp only [mem_insert, mem_singleton] at haB hbB
      rcases haB with ha | ha <;> rcases hbB with hb | hb
      · exact Or.inl (Subtype.ext (ha.trans hb.symm))
      · exact Or.inr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
      · exact Or.inl (Subtype.ext (ha.trans hb.symm))
    · rw [mem_singleton] at haB hbB; exact Or.inl (Subtype.ext (haB.trans hbB.symm))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ((pairPartition s x y hxy).sameBlock_iff a.val a.val).mp
        ((pairPartition s x y hxy).sameBlock_refl a.property)
    · exact ⟨{x, y}, mem_parts_pairPartition.mpr (Or.inl rfl),
        mem_insert_self x {y}, mem_insert_of_mem (mem_singleton_self y)⟩
    · exact ⟨{x, y}, mem_parts_pairPartition.mpr (Or.inl rfl),
        mem_insert_of_mem (mem_singleton_self y), mem_insert_self x {y}⟩

/-- Joining `P` with `pairPartition s x y hxy` leaves `P` unchanged iff `P.SameBlock x y`. -/
theorem sup_pairPartition_eq_left {P : Finpartition s} {x y : α} {hxy : {x, y} ⊆ s} :
    P ⊔ pairPartition s x y hxy = P ↔ P.SameBlock x y :=
  sup_eq_left.trans <| pairPartition_le_iff.trans <|
    mem_part_comm.trans (P.sameBlock_iff_mem_part x y).symm

/-- Explicit `SameBlock` formula for `P ⊔ pairPartition s x y hxy`. -/
theorem sameBlock_sup_pairPartition_iff (P : Finpartition s) {x y : α} (hxy : {x, y} ⊆ s)
    (a b : α) :
    (P ⊔ pairPartition s x y hxy).SameBlock a b ↔
      P.SameBlock a b ∨ (P.SameBlock a x ∧ P.SameBlock b y) ∨
        (P.SameBlock a y ∧ P.SameBlock b x) := by
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ s
    · have hrel := Setoid.sup_pairSetoid_r_iff P.toSetoid
        ⟨x, hxy (mem_insert_self x {y})⟩ ⟨y, hxy (mem_insert_of_mem (mem_singleton_self y))⟩
        ⟨a, ha⟩ ⟨b, hb⟩
      rwa [← toSetoid_pairPartition hxy, ← toSetoid_sup, toSetoid_r_iff] at hrel
    · exact iff_of_false (fun h ↦ hb h.snd_mem) (by
        rintro (h | ⟨-, h⟩ | ⟨-, h⟩) <;> exact hb (by first | exact h.snd_mem | exact h.fst_mem))
  · exact iff_of_false (fun h ↦ ha h.fst_mem) (by
      rintro (h | ⟨h, -⟩ | ⟨h, -⟩) <;> exact ha h.fst_mem)

/-- Merging two blocks `I, J ∈ P.parts` containing `x ∈ I` and `y ∈ J` coincides with the lattice
join `P ⊔ pairPartition s x y hxy`. -/
theorem mergeParts_eq_sup_pairPartition (P : Finpartition s) {I J : Finset α}
    (hI : I ∈ P.parts) (hJ : J ∈ P.parts) {x y : α} (hx : x ∈ I) (hy : y ∈ J)
    (hxy : {x, y} ⊆ s) : P.mergeParts hI hJ = P ⊔ pairPartition s x y hxy := by
  apply toSetoid_injective; ext a b
  rw [toSetoid_r_iff, toSetoid_r_iff, sameBlock_sup_pairPartition_iff]
  constructor
  · intro h
    obtain ⟨K, hK, haK, hbK⟩ := ((P.mergeParts hI hJ).sameBlock_iff a.val b.val).mp h
    rw [parts_mergeParts, mem_insert] at hK
    rcases hK with rfl | hK
    · simp only [mem_union] at haK hbK
      rcases haK with haI | haJ <;> rcases hbK with hbI | hbJ
      · exact Or.inl ((P.sameBlock_iff _ _).mpr ⟨I, hI, haI, hbI⟩)
      · exact Or.inr (Or.inl ⟨(P.sameBlock_iff _ _).mpr ⟨I, hI, haI, hx⟩,
          (P.sameBlock_iff _ _).mpr ⟨J, hJ, hbJ, hy⟩⟩)
      · exact Or.inr (Or.inr ⟨(P.sameBlock_iff _ _).mpr ⟨J, hJ, haJ, hy⟩,
          (P.sameBlock_iff _ _).mpr ⟨I, hI, hbI, hx⟩⟩)
      · exact Or.inl ((P.sameBlock_iff _ _).mpr ⟨J, hJ, haJ, hbJ⟩)
    · exact Or.inl ((P.sameBlock_iff _ _).mpr
        ⟨K, mem_of_mem_erase (mem_of_mem_erase hK), haK, hbK⟩)
  · rintro (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩)
    · exact hab.mono (P.le_mergeParts hI hJ)
    · obtain ⟨I', hI', haI', hxI'⟩ := (P.sameBlock_iff _ _).mp hax
      obtain ⟨J', hJ', hbJ', hyJ'⟩ := (P.sameBlock_iff _ _).mp hby
      obtain rfl := P.eq_of_mem_parts hI hI' hx hxI'; obtain rfl := P.eq_of_mem_parts hJ hJ' hy hyJ'
      exact ((P.mergeParts hI hJ).sameBlock_iff _ _).mpr
        ⟨I ∪ J, by rw [parts_mergeParts]; exact mem_insert_self _ _,
          mem_union_left J haI', mem_union_right I hbJ'⟩
    · obtain ⟨J', hJ', haJ', hyJ'⟩ := (P.sameBlock_iff _ _).mp hay
      obtain ⟨I', hI', hbI', hxI'⟩ := (P.sameBlock_iff _ _).mp hbx
      obtain rfl := P.eq_of_mem_parts hJ hJ' hy hyJ'; obtain rfl := P.eq_of_mem_parts hI hI' hx hxI'
      exact ((P.mergeParts hI hJ).sameBlock_iff _ _).mpr
        ⟨I ∪ J, by rw [parts_mergeParts]; exact mem_insert_self _ _,
          mem_union_right I haJ', mem_union_left J hbI'⟩

/-- Merging the blocks `P.part x` and `P.part y` for `{x, y} ⊆ s` equals
`P ⊔ pairPartition s x y hxy`. -/
theorem mergeParts_part_eq_sup_pairPartition (P : Finpartition s) {x y : α} (hxy : {x, y} ⊆ s) :
    P.mergeParts (P.part_mem.mpr (hxy (mem_insert_self x {y})))
      (P.part_mem.mpr (hxy (mem_insert_of_mem (mem_singleton_self y)))) =
      P ⊔ pairPartition s x y hxy :=
  P.mergeParts_eq_sup_pairPartition _ _ (P.mem_part (hxy (mem_insert_self x {y})))
    (P.mem_part (hxy (mem_insert_of_mem (mem_singleton_self y)))) hxy

/-- Joining `P` with `pairPartition s x y hxy` for `¬ P.SameBlock x y` decreases the number of
parts by `1`. -/
theorem card_parts_sup_pairPartition_add_one {P : Finpartition s} {x y : α}
    (hxy : {x, y} ⊆ s) (hnot : ¬ P.SameBlock x y) :
    #(P ⊔ pairPartition s x y hxy).parts + 1 = #P.parts := by
  have hnot_setoid : ¬ P.toSetoid ⟨x, hxy (mem_insert_self x {y})⟩
      ⟨y, hxy (mem_insert_of_mem (mem_singleton_self y))⟩ := hnot
  have hdec := Setoid.numClasses_sup_pairSetoid_add_one hnot_setoid
  rwa [← toSetoid_pairPartition hxy, ← toSetoid_sup, numClasses_toSetoid,
    numClasses_toSetoid] at hdec

/-- Joining `P` with any `pairPartition s x y hxy` decreases `#P.parts` by at most `1`. -/
theorem card_parts_le_card_parts_sup_pairPartition_add_one (P : Finpartition s) {x y : α}
    (hxy : {x, y} ⊆ s) : #P.parts ≤ #(P ⊔ pairPartition s x y hxy).parts + 1 := by
  by_cases h : P.SameBlock x y
  · rw [sup_pairPartition_eq_left.mpr h]; exact Nat.le_succ _
  · exact (card_parts_sup_pairPartition_add_one hxy h).ge

end MergePartsAndPairPartition

section Witnesses

/-- On `Fin 3`, the join of the pair partitions merging `{0, 1}` and `{1, 2}` is the indiscrete
top partition `⊤`. -/
theorem pairPartition_zero_one_sup_one_two_fin_three :
    pairPartition (univ : Finset (Fin 3)) 0 1 (subset_univ _) ⊔
      pairPartition (univ : Finset (Fin 3)) 1 2 (subset_univ _) = ⊤ := by
  let P₀₁ := pairPartition (univ : Finset (Fin 3)) 0 1 (subset_univ _)
  let P₁₂ := pairPartition (univ : Finset (Fin 3)) 1 2 (subset_univ _)
  rw [eq_top_iff, le_iff_sameBlock]; intro i _ j _ _
  have h01 : (P₀₁ ⊔ P₁₂).SameBlock 0 1 :=
    SameBlock.mono le_sup_left
      ((P₀₁.sameBlock_iff_mem_part 1 0).mpr (pairPartition_le_iff.mp le_rfl)).symm
  have h12 : (P₀₁ ⊔ P₁₂).SameBlock 1 2 :=
    SameBlock.mono le_sup_right
      ((P₁₂.sameBlock_iff_mem_part 2 1).mpr (pairPartition_le_iff.mp le_rfl)).symm
  have h0 : ∀ a : Fin 3, (P₀₁ ⊔ P₁₂).SameBlock 0 a := fun a ↦ by
    rcases a with ⟨_ | _ | _ | _, ha⟩
    · exact (P₀₁ ⊔ P₁₂).sameBlock_refl (mem_univ 0)
    · exact h01
    · exact h01.trans h12
    · omega
  exact (h0 i).symm.trans (h0 j)

/-- Witness on `Fin 3` exhibiting two distinct partitions strictly finer than `⊤` whose join is `⊤`.
-/
theorem exists_sup_eq_top_of_lt_top_fin_three :
    ∃ P Q : Finpartition (univ : Finset (Fin 3)),
      ⊥ < P ∧ P < ⊤ ∧ ⊥ < Q ∧ Q < ⊤ ∧ P ≠ Q ∧ P ⊔ Q = ⊤ := by
  let P := pairPartition (univ : Finset (Fin 3)) 0 1 (subset_univ _)
  let Q := pairPartition (univ : Finset (Fin 3)) 1 2 (subset_univ _)
  have hu3 : #(univ : Finset (Fin 3)) = 3 := by decide
  have hP_card : #P.parts = 2 := by
    have hnot : ¬ (⊥ : Finpartition (univ : Finset (Fin 3))).SameBlock 0 1 :=
      not_sameBlock_bot_of_ne (by decide)
    have hdec := card_parts_sup_pairPartition_add_one (P := ⊥) (subset_univ {0, 1}) hnot
    rw [bot_sup_eq, card_bot, hu3] at hdec; change #P.parts + 1 = 3 at hdec; omega
  have hQ_card : #Q.parts = 2 := by
    have hnot : ¬ (⊥ : Finpartition (univ : Finset (Fin 3))).SameBlock 1 2 :=
      not_sameBlock_bot_of_ne (by decide)
    have hdec := card_parts_sup_pairPartition_add_one (P := ⊥) (subset_univ {1, 2}) hnot
    rw [bot_sup_eq, card_bot, hu3] at hdec; change #Q.parts + 1 = 3 at hdec; omega
  refine ⟨P, Q, P.bot_lt_of_card_parts_lt (by omega), P.lt_top_of_two_le_card_parts (by omega),
    Q.bot_lt_of_card_parts_lt (by omega), Q.lt_top_of_two_le_card_parts (by omega), fun heq ↦ ?_,
    pairPartition_zero_one_sup_one_two_fin_three⟩
  have h01 : Q.SameBlock 0 1 :=
    heq ▸ ((P.sameBlock_iff_mem_part 1 0).mpr (pairPartition_le_iff.mp (le_rfl : P ≤ P))).symm
  obtain ⟨B, hB, h0B, h1B⟩ := (Q.sameBlock_iff 0 1).mp h01
  have hB12 : B = {1, 2} := eq_pair_of_mem_parts_pairPartition hB h0B h1B (by decide)
  exact absurd (hB12 ▸ h0B : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) (by decide)

/-- On `Fin 4`, the join of the pair partitions merging `{0, 1}` and `{2, 3}` has `2` blocks. -/
theorem card_parts_pairPartition_zero_one_sup_two_three_fin_four :
    #(pairPartition (univ : Finset (Fin 4)) 0 1 (subset_univ _) ⊔
        pairPartition (univ : Finset (Fin 4)) 2 3 (subset_univ _)).parts = 2 := by
  let P₀₁ := pairPartition (univ : Finset (Fin 4)) 0 1 (subset_univ _)
  let P₂₃ := pairPartition (univ : Finset (Fin 4)) 2 3 (subset_univ _)
  have hu4 : #(univ : Finset (Fin 4)) = 4 := by decide
  have hP₀₁_card : #P₀₁.parts = 3 := by
    have hnot : ¬ (⊥ : Finpartition (univ : Finset (Fin 4))).SameBlock 0 1 :=
      not_sameBlock_bot_of_ne (by decide)
    have hdec := card_parts_sup_pairPartition_add_one (P := ⊥) (subset_univ {0, 1}) hnot
    rw [bot_sup_eq, card_bot, hu4] at hdec; change #P₀₁.parts + 1 = 4 at hdec; omega
  have hnot23 : ¬ P₀₁.SameBlock 2 3 := fun h23 ↦ by
    obtain ⟨B, hB, h2B, h3B⟩ := (P₀₁.sameBlock_iff 2 3).mp h23
    have hB01 : B = {0, 1} := eq_pair_of_mem_parts_pairPartition hB h2B h3B (by decide)
    exact absurd (hB01 ▸ h2B : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) (by decide)
  have hdec := card_parts_sup_pairPartition_add_one (P := P₀₁) (subset_univ {2, 3}) hnot23
  change #(P₀₁ ⊔ P₂₃).parts + 1 = #P₀₁.parts at hdec
  change #(P₀₁ ⊔ P₂₃).parts = 2; omega

/-- On `Fin 4`, the join of the disjoint pair partitions merging `{0, 1}` and `{2, 3}` is strictly
finer than `⊤`. -/
theorem pairPartition_zero_one_sup_two_three_lt_top_fin_four :
    pairPartition (univ : Finset (Fin 4)) 0 1 (subset_univ _) ⊔
      pairPartition (univ : Finset (Fin 4)) 2 3 (subset_univ _) < ⊤ :=
  lt_top_of_two_le_card_parts _
    (by rw [card_parts_pairPartition_zero_one_sup_two_three_fin_four])

/-- Witness on `Fin 4` exhibiting two distinct nontrivial partitions whose join lies strictly
between `⊥` and `⊤`. -/
theorem exists_bot_lt_sup_lt_top_fin_four :
    ∃ P Q : Finpartition (univ : Finset (Fin 4)),
      ⊥ < P ∧ ⊥ < Q ∧ P ≠ Q ∧ ⊥ < P ⊔ Q ∧ P ⊔ Q < ⊤ := by
  let P := pairPartition (univ : Finset (Fin 4)) 0 1 (subset_univ _)
  let Q := pairPartition (univ : Finset (Fin 4)) 2 3 (subset_univ _)
  have hP : ⊥ < P := bot_lt_iff_ne_bot.mpr (pairPartition_eq_bot_iff.not.mpr (by decide))
  have hQ : ⊥ < Q := bot_lt_iff_ne_bot.mpr (pairPartition_eq_bot_iff.not.mpr (by decide))
  refine ⟨P, Q, hP, hQ, fun heq ↦ ?_, hP.trans_le le_sup_left,
    pairPartition_zero_one_sup_two_three_lt_top_fin_four⟩
  have h01 : Q.SameBlock 0 1 :=
    heq ▸ ((P.sameBlock_iff_mem_part 1 0).mpr (pairPartition_le_iff.mp (le_rfl : P ≤ P))).symm
  obtain ⟨B, hB, h0B, h1B⟩ := (Q.sameBlock_iff 0 1).mp h01
  have hB23 : B = {2, 3} := eq_pair_of_mem_parts_pairPartition hB h0B h1B (by decide)
  exact absurd (hB23 ▸ h0B : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4))) (by decide)

end Witnesses

end Finpartition
