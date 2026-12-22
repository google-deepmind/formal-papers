module

public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Extensional Relations, the Mostowski Collapse, and Rigidity of Transitive Sets

This module formalizes extensional binary relations, the universe-polymorphic Mostowski collapse
of set-like well-founded relations into `ZFSet`, the equivalence between extensionality of a
set-like well-founded relation and injectivity of its Mostowski collapse, Mostowski uniqueness,
rigidity of transitive sets under membership isomorphisms, and canonical collapses of ordinals,
ZFC sets, and two-element benchmark structures.

## Main declarations

- `Relation.IsExtensional`: extensionality of a binary relation `r : α → α → Prop`.
- `Relation.isExtensional_iff`, `Relation.not_isExtensional_iff`, `Relation.IsExtensional.ext_iff`:
  predecessor characterizations of `Relation.IsExtensional`.
- `Relation.instIsExtensionalOfSubsingleton`, `Subrel.isExtensional_of_downwardClosed`,
  `Subrel.instSmallPredecessors`, `RelEmbedding.isExtensional_of_downwardClosed_range`,
  `RelIso.isExtensional`, `RelIso.isExtensional_iff`: subsingleton, downward-closed subrelation,
  predecessor smallness, and embedding/isomorphism transfer results for `Relation.IsExtensional`.
- `Relation.isExtensional_of_trichotomous_of_irrefl`, `ZFSet.instIsExtensionalMem`,
  `ZFSet.isExtensional_subrel_of_transitive`, `ZFSet.IsTransitive.isExtensional_subrel`:
  extensionality instances and transitive-subrelation criteria.
- `ZFSet.mostowskiCollapse`, `ZFSet.mostowskiCollapseSet`: the Mostowski collapse map on any
  set-like well-founded relation and the collapsed transitive `ZFSet` of a small carrier.
- `ZFSet.mostowskiCollapse_injective`, `ZFSet.mostowskiCollapse_injective_iff_isExtensional`,
  `ZFSet.mostowskiCollapseRelIso`: equivalence of injectivity and extensionality, and the induced
  relation isomorphism onto the collapsed transitive set.
- `ZFSet.eq_mostowskiCollapse_iff`, `ZFSet.eq_and_class_eq_range_mostowskiCollapse_of_relIso`,
  `ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso`: Mostowski's recursion uniqueness and
  isomorphism uniqueness theorems.
- `ZFSet.IsTransitive.eq_and_relIso_apply_eq`, `ZFSet.IsTransitive.relIso_self_eq_refl`,
  `ZFSet.IsTransitive.subsingleton_relIso`: rigidity of transitive ZFC sets and triviality of
  their membership automorphisms.
- `ZFSet.mostowskiCollapse_ordinal_lt`, `ZFSet.mostowskiCollapse_zfset_mem`,
  `ZFSet.mostowskiCollapseSet_fin_two_lt`, `ZFSet.mostowskiCollapseSet_fin_two_false`:
  canonical collapses of `(Ordinal, <)`, `(ZFSet, ∈)`, and `Fin 2` benchmark relations.
-/

@[expose] public section

universe u v

namespace Relation

/-- A binary relation `r` on `α` is *extensional* if elements with the same `r`-predecessors are
equal: `(∀ c, r c a ↔ r c b) → a = b`. -/
class IsExtensional {α : Type*} (r : α → α → Prop) : Prop where
  /-- Elements having identical `r`-predecessors are equal. -/
  extensional : ∀ ⦃a b : α⦄, (∀ c : α, r c a ↔ r c b) → a = b

/-- Characterization of `Relation.IsExtensional` by predecessor extensionality. -/
@[simp, grind =]
theorem isExtensional_iff {α : Type*} {r : α → α → Prop} :
    IsExtensional r ↔ ∀ ⦃a b : α⦄, (∀ c : α, r c a ↔ r c b) → a = b :=
  ⟨fun h ↦ h.extensional, fun h ↦ ⟨h⟩⟩

/-- Negated characterization of `Relation.IsExtensional`: a binary relation fails to be extensional
if and only if two distinct elements share the same `r`-predecessors. -/
theorem not_isExtensional_iff {α : Type*} {r : α → α → Prop} :
    ¬ IsExtensional r ↔ ∃ a b : α, (∀ c : α, r c a ↔ r c b) ∧ a ≠ b := by
  rw [isExtensional_iff]
  push Not
  rfl

/-- Under an extensional relation `r`, two elements have identical `r`-predecessors if and only if
they are equal. -/
theorem IsExtensional.ext_iff {α : Type*} {r : α → α → Prop} [IsExtensional r] {a b : α} :
    (∀ c : α, r c a ↔ r c b) ↔ a = b :=
  ⟨fun h ↦ IsExtensional.extensional h, fun h _ ↦ by rw [h]⟩

/-- Every binary relation on a subsingleton type is vacuously extensional. -/
instance instIsExtensionalOfSubsingleton {α : Type*} [Subsingleton α] (r : α → α → Prop) :
    IsExtensional r where
  extensional _ _ _ := Subsingleton.elim _ _

/-- Restricting an extensional relation `r` to a downward `r`-closed predicate `p` yields an
extensional relation `Subrel r p`. -/
theorem _root_.Subrel.isExtensional_of_downwardClosed {α : Type*} {r : α → α → Prop}
    [IsExtensional r] {p : α → Prop} (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    IsExtensional (Subrel r p) where
  extensional a b h := Subtype.ext <| IsExtensional.extensional (r := r) fun c ↦
    ⟨fun hca ↦ (h ⟨c, hp a.property hca⟩).mp hca, fun hcb ↦ (h ⟨c, hp b.property hcb⟩).mpr hcb⟩

/-- Predecessor fibers of a subrelation `Subrel r p` inherit `Small.{u}` from the ambient relation
`r`. -/
instance _root_.Subrel.instSmallPredecessors {α : Type v} (r : α → α → Prop)
    [∀ a : α, Small.{u} {b : α // r b a}] (p : α → Prop) (a : Subtype p) :
    Small.{u} {b : Subtype p // Subrel r p b a} :=
  small_of_injective (β := {b : α // r b a.val}) (f := fun b ↦ ⟨b.val.val, b.property⟩) fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

/-- Pulling back an extensional relation `s` along a relation embedding `f : r ↪r s` with downward
`s`-closed range yields an extensional relation `r`. -/
theorem _root_.RelEmbedding.isExtensional_of_downwardClosed_range {α β : Type*}
    {r : α → α → Prop} {s : β → β → Prop} (f : r ↪r s) [IsExtensional s]
    (hrange : ∀ ⦃b⦄, b ∈ Set.range f → ∀ ⦃c⦄, s c b → c ∈ Set.range f) :
    IsExtensional r where
  extensional a b h := f.injective <| IsExtensional.extensional (r := s) fun c ↦ by
    constructor
    · intro hca
      obtain ⟨d, rfl⟩ := hrange ⟨a, rfl⟩ hca
      exact f.map_rel_iff.mpr ((h d).mp (f.map_rel_iff.mp hca))
    · intro hcb
      obtain ⟨d, rfl⟩ := hrange ⟨b, rfl⟩ hcb
      exact f.map_rel_iff.mpr ((h d).mpr (f.map_rel_iff.mp hcb))

/-- Pull back extensionality along a relation isomorphism `r ≃r s`. -/
theorem _root_.RelIso.isExtensional {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) [IsExtensional s] : IsExtensional r :=
  e.toRelEmbedding.isExtensional_of_downwardClosed_range fun _ _ c _ ↦ ⟨e.symm c, by simp⟩

/-- Extensionality is invariant under relation isomorphism. -/
theorem _root_.RelIso.isExtensional_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) : IsExtensional r ↔ IsExtensional s :=
  ⟨fun h ↦ @RelIso.isExtensional _ _ _ _ e.symm h, fun h ↦ @RelIso.isExtensional _ _ _ _ e h⟩

/-- Every irreflexive trichotomous binary relation is extensional. -/
instance isExtensional_of_trichotomous_of_irrefl {α : Type*} (r : α → α → Prop)
    [Std.Trichotomous r] [Std.Irrefl r] : IsExtensional r where
  extensional a b h := by
    rcases trichotomous_of r a b with hab | hab | hba
    · exact False.elim (irrefl_of r a ((h a).mpr hab))
    · exact hab
    · exact False.elim (irrefl_of r b ((h b).mp hba))

/-- Set membership on `ZFSet` is extensional. -/
instance _root_.ZFSet.instIsExtensionalMem :
    IsExtensional ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) :=
  ⟨fun _ _ h ↦ ZFSet.ext h⟩

/-- Restricting membership `∈` to any transitive class `M : Set ZFSet` yields an extensional
relation. -/
theorem _root_.ZFSet.isExtensional_subrel_of_transitive {M : Set ZFSet.{u}}
    (hM : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) :
    IsExtensional (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ M)) :=
  Subrel.isExtensional_of_downwardClosed fun x hx y hy ↦ hM x hx y hy

/-- Restricting membership `∈` to a transitive `ZFSet` yields an extensional relation. -/
theorem _root_.ZFSet.IsTransitive.isExtensional_subrel {T : ZFSet.{u}} (hT : T.IsTransitive) :
    IsExtensional (Subrel (· ∈ ·) (· ∈ T)) :=
  ZFSet.isExtensional_subrel_of_transitive (M := T) fun _ hx _ hy ↦ hT.mem_trans hy hx

/-- The empty binary relation `fun _ _ ↦ False` on any type is well-founded. -/
instance instWellFoundedFalse {α : Type*} : WellFounded (fun _ _ : α ↦ False) :=
  emptyWf.wf

/-- On any nontrivial carrier, the empty binary relation is not extensional. -/
theorem not_isExtensional_false_of_nontrivial {α : Type*} [Nontrivial α] :
    ¬ IsExtensional (fun _ _ : α ↦ False) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact hab (h.extensional fun _ ↦ Iff.rfl)

/-- Positive benchmark on `Fin 2`: the strict order `<` is extensional. -/
theorem isExtensional_fin_two_lt : IsExtensional ((· < ·) : Fin 2 → Fin 2 → Prop) :=
  inferInstance

/-- Negative benchmark on `Fin 2`: the empty relation is well-founded but not extensional. -/
theorem not_isExtensional_fin_two_false : ¬ IsExtensional (fun _ _ : Fin 2 ↦ False) :=
  not_isExtensional_false_of_nontrivial

/-- Non-vacuity witness: there exists a nontrivial well-founded extensional relation. -/
theorem exists_wellFounded_and_isExtensional_nontrivial :
    ∃ (α : Type) (_ : Nontrivial α) (r : α → α → Prop), WellFounded r ∧ IsExtensional r :=
  ⟨Fin 2, inferInstance, (· < ·), inferInstance, inferInstance⟩

/-- Non-tautology witness: there exists a nontrivial well-founded relation that is not
extensional. -/
theorem exists_wellFounded_and_not_isExtensional_nontrivial :
    ∃ (α : Type) (_ : Nontrivial α) (r : α → α → Prop), WellFounded r ∧ ¬ IsExtensional r :=
  ⟨Fin 2, inferInstance, fun _ _ ↦ False, inferInstance, not_isExtensional_fin_two_false⟩

end Relation

namespace Ordinal

/-- The subtype of ordinals strictly below `o` is `u`-small. -/
instance instSmallSubtypeLt (o : Ordinal.{u}) :
    Small.{u} {a : Ordinal.{u} // a < o} :=
  Ordinal.small_Iio o

end Ordinal

namespace ZFSet

/-- For any class `M : Set ZFSet.{u}` and `a : M`, the subtype of `∈`-predecessors of `a` inside
`M` is `u`-small. -/
instance instSmallSubtypeSubrelMem (M : Set ZFSet.{u}) (a : M) :
    Small.{u} {b : M // Subrel (· ∈ ·) (· ∈ M) b a} :=
  small_of_injective (β := a.val) (f := fun b ↦ ⟨b.val.val, b.property⟩) fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Collapse

variable {α : Type v}

/-- The *Mostowski collapse* $\pi_r : \alpha \to V$ of a set-like well-founded binary relation `r`,
defined by well-founded recursion via $\pi_r(a) = \{\pi_r(b) \mid r\,b\,a\}$. -/
noncomputable def mostowskiCollapse (r : α → α → Prop) [wf : WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] (a : α) : ZFSet.{u} :=
  wf.fix (fun x ih ↦ ZFSet.range fun b : {b : α // r b x} ↦ ih b.val b.property) a

/-- Recursive unfolding equation for `ZFSet.mostowskiCollapse`. -/
theorem mostowskiCollapse_def (r : α → α → Prop) [wf : WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] (a : α) :
    mostowskiCollapse.{u, v} r a =
      ZFSet.range fun b : {b : α // r b a} ↦ mostowskiCollapse.{u, v} r b.val :=
  wf.fix_eq _ a

section SetLike

variable {r : α → α → Prop} [WellFounded r] [∀ a : α, Small.{u} {b : α // r b a}]

/-- Membership in `mostowskiCollapse r a` holds if and only if the element is of the form
`mostowskiCollapse r b` for some `r`-predecessor `b` of `a`. -/
@[simp, grind =]
theorem mem_mostowskiCollapse_iff {a : α} {y : ZFSet.{u}} :
    y ∈ mostowskiCollapse.{u, v} r a ↔ ∃ b : α, r b a ∧ mostowskiCollapse.{u, v} r b = y := by
  rw [mostowskiCollapse_def, mem_range]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b.val, b.property, hb⟩, fun ⟨b, hba, hb⟩ ↦ ⟨⟨b, hba⟩, hb⟩⟩

/-- Related elements map to `∈`-related sets under `ZFSet.mostowskiCollapse`. -/
theorem mostowskiCollapse_mem_of_rel {a b : α} (h : r b a) :
    mostowskiCollapse.{u, v} r b ∈ mostowskiCollapse.{u, v} r a :=
  mem_mostowskiCollapse_iff.mpr ⟨b, h, rfl⟩

/-- The range class of `ZFSet.mostowskiCollapse` is transitive under `∈`. -/
theorem isTransitive_range_mostowskiCollapse :
    ∀ x ∈ Set.range (mostowskiCollapse.{u, v} r),
      ∀ y ∈ x, y ∈ Set.range (mostowskiCollapse.{u, v} r) := by
  rintro _ ⟨a, rfl⟩ y hy
  obtain ⟨b, _, rfl⟩ := mem_mostowskiCollapse_iff.mp hy
  exact ⟨b, rfl⟩

/-- If `r` is extensional, then its Mostowski collapse `ZFSet.mostowskiCollapse r` is injective. -/
theorem mostowskiCollapse_injective [Relation.IsExtensional r] :
    Function.Injective (mostowskiCollapse.{u, v} r) := by
  intro a
  induction a using (inferInstance : WellFounded r).induction with
  | h a ih =>
    intro b hab
    refine Relation.IsExtensional.extensional (r := r) fun c ↦ ⟨fun hca ↦ ?_, fun hcb ↦ ?_⟩
    · have hc : mostowskiCollapse.{u, v} r c ∈ mostowskiCollapse.{u, v} r b :=
        hab ▸ mostowskiCollapse_mem_of_rel hca
      obtain ⟨d, hdb, hdc⟩ := mem_mostowskiCollapse_iff.mp hc
      exact ih c hca hdc.symm ▸ hdb
    · have hc : mostowskiCollapse.{u, v} r c ∈ mostowskiCollapse.{u, v} r a :=
        hab.symm ▸ mostowskiCollapse_mem_of_rel hcb
      obtain ⟨d, hda, hdc⟩ := mem_mostowskiCollapse_iff.mp hc
      exact ih d hda hdc ▸ hda

/-- For any set-like well-founded relation `r`, the Mostowski collapse `mostowskiCollapse r` is
injective if and only if `r` is extensional. -/
theorem mostowskiCollapse_injective_iff_isExtensional :
    Function.Injective (mostowskiCollapse.{u, v} r) ↔ Relation.IsExtensional r := by
  refine ⟨fun hinj ↦ ⟨fun a b h ↦ hinj <| ZFSet.ext fun y ↦ ?_⟩,
    fun _ ↦ mostowskiCollapse_injective⟩
  simp only [mem_mostowskiCollapse_iff]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦ h c

/-- Equality of collapsed values under an extensional relation `r` reduces to equality in `α`. -/
@[simp]
theorem mostowskiCollapse_inj [Relation.IsExtensional r] {a b : α} :
    mostowskiCollapse.{u, v} r a = mostowskiCollapse.{u, v} r b ↔ a = b :=
  mostowskiCollapse_injective.eq_iff

/-- When `r` is extensional, `mostowskiCollapse r` embeds `r` faithfully into set membership `∈`. -/
@[simp high, grind =]
theorem mostowskiCollapse_mem_mostowskiCollapse_iff [Relation.IsExtensional r] {a b : α} :
    mostowskiCollapse.{u, v} r b ∈ mostowskiCollapse.{u, v} r a ↔ r b a :=
  ⟨fun h ↦ by
    obtain ⟨c, hca, hcb⟩ := mem_mostowskiCollapse_iff.mp h
    exact mostowskiCollapse_injective hcb ▸ hca,
    mostowskiCollapse_mem_of_rel⟩

/-- Mostowski uniqueness for recursion equations: a map `f : α → ZFSet` equals
`mostowskiCollapse r` if and only if for every `a`, the members of `f a` are precisely the values
`f b` with `r b a`. -/
theorem eq_mostowskiCollapse_iff {f : α → ZFSet.{u}} :
    f = mostowskiCollapse.{u, v} r ↔
      ∀ a : α, ∀ y : ZFSet.{u}, y ∈ f a ↔ ∃ b : α, r b a ∧ f b = y := by
  refine ⟨?_, fun hf ↦ funext fun a ↦ ?_⟩
  · rintro rfl a y
    exact mem_mostowskiCollapse_iff
  · induction a using (inferInstance : WellFounded r).induction with
    | h a ih =>
      ext y
      rw [hf a y, mem_mostowskiCollapse_iff]
      exact exists_congr fun b ↦ and_congr_right fun hba ↦ by rw [ih b hba]

/-- Mostowski uniqueness for relational isomorphisms onto a transitive class `M : Set ZFSet`:
any isomorphism `e : r ≃r Subrel (· ∈ ·) (· ∈ M)` coincides pointwise with `mostowskiCollapse r`
and identifies `M` with `Set.range (mostowskiCollapse r)`. -/
theorem eq_and_class_eq_range_mostowskiCollapse_of_relIso {M : Set ZFSet.{u}}
    (hM : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) (e : r ≃r Subrel (· ∈ ·) (· ∈ M)) :
    M = Set.range (mostowskiCollapse.{u, v} r) ∧
      ∀ a : α, (e a : ZFSet.{u}) = mostowskiCollapse.{u, v} r a := by
  have he : (fun a ↦ (e a : ZFSet.{u})) = mostowskiCollapse.{u, v} r := by
    rw [eq_mostowskiCollapse_iff]
    intro a y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hyM : y ∈ M := hM (e a).val (e a).property y hy
      refine ⟨e.symm ⟨y, hyM⟩, ?_, ?_⟩
      · rw [← e.map_rel_iff, e.apply_symm_apply]
        exact hy
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyM⟩)
    · rintro ⟨b, hba, rfl⟩
      exact e.map_rel_iff.mpr hba
  have hfeq : ∀ a : α, (e a : ZFSet.{u}) = mostowskiCollapse.{u, v} r a := congr_fun he
  refine ⟨Set.ext fun z ↦ ⟨fun hz ↦ ⟨e.symm ⟨z, hz⟩, ?_⟩, ?_⟩, hfeq⟩
  · rw [← hfeq, e.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    rw [← hfeq]
    exact (e a).property

end SetLike

/-- The *Mostowski collapsed set* $M_r = \{\pi_r(a) \mid a \in \alpha\}$ of a `u`-small
well-founded binary relation `r`. -/
noncomputable def mostowskiCollapseSet (r : α → α → Prop) [WellFounded r] [Small.{u} α] :
    ZFSet.{u} :=
  ZFSet.range (mostowskiCollapse.{u, v} r)

/-- Unfolding equation for `ZFSet.mostowskiCollapseSet`. -/
theorem mostowskiCollapseSet_def (r : α → α → Prop) [WellFounded r] [Small.{u} α] :
    mostowskiCollapseSet.{u, v} r = ZFSet.range (mostowskiCollapse.{u, v} r) :=
  rfl

section SmallCarrier

variable {r : α → α → Prop} [WellFounded r] [Small.{u} α]

/-- Membership in `mostowskiCollapseSet r` holds if and only if the element lies in the range of
`mostowskiCollapse r`. -/
@[simp, grind =]
theorem mem_mostowskiCollapseSet_iff {y : ZFSet.{u}} :
    y ∈ mostowskiCollapseSet.{u, v} r ↔ ∃ a : α, mostowskiCollapse.{u, v} r a = y :=
  mem_range

/-- Every collapsed value `mostowskiCollapse r a` belongs to `mostowskiCollapseSet r`. -/
theorem mostowskiCollapse_mem_mostowskiCollapseSet (a : α) :
    mostowskiCollapse.{u, v} r a ∈ mostowskiCollapseSet.{u, v} r :=
  mem_range_self a

/-- Coercing `mostowskiCollapseSet r` to `Set ZFSet` yields `Set.range (mostowskiCollapse r)`. -/
@[simp, norm_cast]
theorem coe_mostowskiCollapseSet :
    (mostowskiCollapseSet.{u, v} r : Set ZFSet.{u}) = Set.range (mostowskiCollapse.{u, v} r) :=
  coe_range _

/-- The Mostowski collapsed set `mostowskiCollapseSet r` is transitive. -/
theorem isTransitive_mostowskiCollapseSet : (mostowskiCollapseSet.{u, v} r).IsTransitive := by
  intro x hx y hy
  rw [← SetLike.mem_coe, coe_mostowskiCollapseSet] at hx ⊢
  exact isTransitive_range_mostowskiCollapse x hx y hy

/-- The cardinality of `mostowskiCollapseSet r` is at most the cardinality of `Shrink α`. -/
theorem card_mostowskiCollapseSet_le :
    (mostowskiCollapseSet.{u, v} r).card ≤ Cardinal.mk (Shrink.{u} α) := by
  have hsurj : Function.Surjective fun s : Shrink.{u} α ↦
      (⟨mostowskiCollapse.{u, v} r ((equivShrink.{u} α).symm s),
        mostowskiCollapse_mem_mostowskiCollapseSet _⟩ : mostowskiCollapseSet.{u, v} r) := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := mem_mostowskiCollapseSet_iff.mp hy
    exact ⟨equivShrink.{u} α a, Subtype.ext (by simp)⟩
  exact Cardinal.mk_le_of_surjective
    (f := fun s : Shrink.{u} α ↦ equivShrink (mostowskiCollapseSet.{u, v} r)
      ⟨mostowskiCollapse.{u, v} r ((equivShrink.{u} α).symm s),
        mostowskiCollapse_mem_mostowskiCollapseSet _⟩)
    ((equivShrink (mostowskiCollapseSet.{u, v} r)).surjective.comp hsurj)

/-- Mostowski uniqueness for relational isomorphisms onto a transitive `ZFSet`: if `T` is
transitive and `e : r ≃r Subrel (· ∈ ·) (· ∈ T)`, then `T = mostowskiCollapseSet r` and `e` agrees
pointwise with `mostowskiCollapse r`. -/
theorem eq_and_set_eq_mostowskiCollapseSet_of_relIso {T : ZFSet.{u}} (hT : T.IsTransitive)
    (e : r ≃r Subrel (· ∈ ·) (· ∈ T)) :
    T = mostowskiCollapseSet.{u, v} r ∧
      ∀ a : α, (e a : ZFSet.{u}) = mostowskiCollapse.{u, v} r a := by
  obtain ⟨hset, hfun⟩ := eq_and_class_eq_range_mostowskiCollapse_of_relIso
    (M := T) (fun _ hx _ hy ↦ hT.mem_trans hy hx) e
  exact ⟨SetLike.coe_injective (hset.trans coe_mostowskiCollapseSet.symm), hfun⟩

end SmallCarrier

/-- The canonical relational isomorphism from a `u`-small extensional well-founded relation `r`
onto `(mostowskiCollapseSet r, ∈)`. -/
noncomputable def mostowskiCollapseRelIso (r : α → α → Prop) [WellFounded r] [Small.{u} α]
    [Relation.IsExtensional r] :
    r ≃r Subrel (· ∈ ·) (· ∈ mostowskiCollapseSet.{u, v} r) where
  toFun a := ⟨mostowskiCollapse.{u, v} r a, mostowskiCollapse_mem_mostowskiCollapseSet a⟩
  invFun y := (mem_mostowskiCollapseSet_iff.mp y.property).choose
  left_inv a := mostowskiCollapse_injective
    (mem_mostowskiCollapseSet_iff.mp (mostowskiCollapse_mem_mostowskiCollapseSet a)).choose_spec
  right_inv y := Subtype.ext (mem_mostowskiCollapseSet_iff.mp y.property).choose_spec
  map_rel_iff' := mostowskiCollapse_mem_mostowskiCollapse_iff

section SmallExtensional

variable {r : α → α → Prop} [WellFounded r] [Small.{u} α] [Relation.IsExtensional r]

/-- Forward evaluation of `mostowskiCollapseRelIso r` coerced to `ZFSet`. -/
@[simp]
theorem mostowskiCollapseRelIso_apply_coe (a : α) :
    ((mostowskiCollapseRelIso.{u, v} r a : mostowskiCollapseSet.{u, v} r) : ZFSet.{u}) =
      mostowskiCollapse.{u, v} r a :=
  rfl

/-- Applying `mostowskiCollapse r` to `(mostowskiCollapseRelIso r).symm y` recovers `y.1`. -/
@[simp]
theorem mostowskiCollapse_mostowskiCollapseRelIso_symm (y : mostowskiCollapseSet.{u, v} r) :
    mostowskiCollapse.{u, v} r ((mostowskiCollapseRelIso.{u, v} r).symm y) = y.val := by
  rw [← mostowskiCollapseRelIso_apply_coe, RelIso.apply_symm_apply]

/-- Inverse evaluation of `mostowskiCollapseRelIso r` on a collapsed element. -/
@[simp]
theorem mostowskiCollapseRelIso_symm_apply (a : α)
    (ha : mostowskiCollapse.{u, v} r a ∈ mostowskiCollapseSet.{u, v} r) :
    (mostowskiCollapseRelIso.{u, v} r).symm ⟨mostowskiCollapse.{u, v} r a, ha⟩ = a :=
  (mostowskiCollapseRelIso.{u, v} r).symm_apply_eq.mpr (Subtype.ext rfl)

/-- When `r` is extensional, the cardinality of `mostowskiCollapseSet r` equals
`Cardinal.mk (Shrink α)`. -/
theorem card_mostowskiCollapseSet_eq :
    (mostowskiCollapseSet.{u, v} r).card = Cardinal.mk (Shrink.{u} α) :=
  Cardinal.mk_congr <|
    (equivShrink (mostowskiCollapseSet.{u, v} r)).symm.trans
      ((mostowskiCollapseRelIso.{u, v} r).toEquiv.symm.trans (equivShrink.{u} α))

end SmallExtensional

end Collapse

section SameUniverse

variable {α : Type u} {r : α → α → Prop} [WellFounded r]

/-- For a carrier `α : Type u` in the same universe, `(mostowskiCollapseSet r).card ≤ #α`. -/
theorem card_mostowskiCollapseSet_le_mk :
    (mostowskiCollapseSet.{u, u} r).card ≤ Cardinal.mk α :=
  card_mostowskiCollapseSet_le.trans_eq (Cardinal.mk_congr (equivShrink.{u} α).symm)

/-- For an extensional well-founded relation on `α : Type u`, `(mostowskiCollapseSet r).card = #α`.
-/
theorem card_mostowskiCollapseSet_eq_mk [Relation.IsExtensional r] :
    (mostowskiCollapseSet.{u, u} r).card = Cardinal.mk α :=
  card_mostowskiCollapseSet_eq.trans (Cardinal.mk_congr (equivShrink.{u} α).symm)

end SameUniverse

section Rigidity

/-- The Mostowski collapse of a transitive `ZFSet` under `∈` acts as the subtype coercion. -/
theorem IsTransitive.mostowskiCollapse_subrel {T : ZFSet.{u}} (hT : T.IsTransitive) (x : T) :
    mostowskiCollapse.{u, u + 1} (Subrel (· ∈ ·) (· ∈ T)) x = x.val :=
  ((eq_and_set_eq_mostowskiCollapseSet_of_relIso hT
    (RelIso.refl (Subrel (· ∈ ·) (· ∈ T)))).2 x).symm

/-- The Mostowski collapsed set of a transitive `ZFSet` under `∈` equals `T` itself. -/
theorem IsTransitive.mostowskiCollapseSet_subrel {T : ZFSet.{u}} (hT : T.IsTransitive) :
    mostowskiCollapseSet.{u, u + 1} (Subrel (· ∈ ·) (· ∈ T)) = T :=
  (eq_and_set_eq_mostowskiCollapseSet_of_relIso hT
    (RelIso.refl (Subrel (· ∈ ·) (· ∈ T)))).1.symm

/-- Rigidity of transitive sets: any `∈`-isomorphism between transitive sets `T₁` and `T₂` forces
`T₁ = T₂` and acts as the identity on every element of `T₁`. -/
theorem IsTransitive.eq_and_relIso_apply_eq {T₁ T₂ : ZFSet.{u}} (h₁ : T₁.IsTransitive)
    (h₂ : T₂.IsTransitive) (e : Subrel (· ∈ ·) (· ∈ T₁) ≃r Subrel (· ∈ ·) (· ∈ T₂)) :
    T₁ = T₂ ∧ ∀ x : T₁, (e x : ZFSet.{u}) = x.val := by
  obtain ⟨hT₂, he⟩ := eq_and_set_eq_mostowskiCollapseSet_of_relIso h₂ e
  exact ⟨h₁.mostowskiCollapseSet_subrel.symm.trans hT₂.symm,
    fun x ↦ (he x).trans (h₁.mostowskiCollapse_subrel x)⟩

/-- Every `∈`-automorphism of a transitive `ZFSet` equals the identity isomorphism. -/
theorem IsTransitive.relIso_self_eq_refl {T : ZFSet.{u}} (hT : T.IsTransitive)
    (e : Subrel (· ∈ ·) (· ∈ T) ≃r Subrel (· ∈ ·) (· ∈ T)) :
    e = RelIso.refl _ :=
  RelIso.ext fun x ↦ Subtype.ext ((hT.eq_and_relIso_apply_eq hT e).2 x)

/-- At most one `∈`-isomorphism can exist between any two transitive ZFC sets. -/
theorem IsTransitive.subsingleton_relIso {T₁ T₂ : ZFSet.{u}} (h₁ : T₁.IsTransitive)
    (h₂ : T₂.IsTransitive) :
    Subsingleton (Subrel (· ∈ ·) (· ∈ T₁) ≃r Subrel (· ∈ ·) (· ∈ T₂)) :=
  ⟨fun e₁ e₂ ↦ RelIso.ext fun x ↦ Subtype.ext <|
    ((h₁.eq_and_relIso_apply_eq h₂ e₁).2 x).trans ((h₁.eq_and_relIso_apply_eq h₂ e₂).2 x).symm⟩

end Rigidity

section CanonicalCollapses

/-- The Mostowski collapse of `(Ordinal, <)` is the von Neumann ordinal representation
`Ordinal.toZFSet`. -/
@[simp]
theorem mostowskiCollapse_ordinal_lt (o : Ordinal.{u}) :
    mostowskiCollapse.{u, u + 1} ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) o = o.toZFSet :=
  congr_fun (eq_mostowskiCollapse_iff.mpr fun _ _ ↦ Ordinal.mem_toZFSet_iff).symm o

/-- The Mostowski collapse of `(ZFSet, ∈)` is the identity map. -/
@[simp]
theorem mostowskiCollapse_zfset_mem (x : ZFSet.{u}) :
    mostowskiCollapse.{u, u + 1} ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) x = x :=
  congr_fun (eq_mostowskiCollapse_iff.mpr fun _ _ ↦ exists_eq_right.symm).symm x

/-- Under the empty relation `fun _ _ ↦ False`, every element collapses to `∅`. -/
@[simp]
theorem mostowskiCollapse_false {α : Type v} (a : α) :
    mostowskiCollapse.{u, v} (fun _ _ : α ↦ False) a = ∅ :=
  (eq_empty _).mpr fun _ hy ↦ by
    obtain ⟨_, h, _⟩ := mem_mostowskiCollapse_iff.mp hy
    exact h

/-- For any nonempty `u`-small carrier, the collapsed set of the empty relation is `{∅}`. -/
theorem mostowskiCollapseSet_false_of_nonempty {α : Type v} [Small.{u} α] [Nonempty α] :
    mostowskiCollapseSet.{u, v} (fun _ _ : α ↦ False) = {∅} := by
  ext y
  simp [eq_comm]

/-- Under `<` on `Fin 2`, `0` collapses to `∅`. -/
@[simp]
theorem mostowskiCollapse_fin_two_lt_zero :
    mostowskiCollapse.{u, 0} ((· < ·) : Fin 2 → Fin 2 → Prop) 0 = ∅ :=
  (eq_empty _).mpr fun _ hy ↦ by
    obtain ⟨b, hb, _⟩ := mem_mostowskiCollapse_iff.mp hy
    exact Fin.not_lt_zero b hb

/-- Under `<` on `Fin 2`, `1` collapses to `{∅}`. -/
@[simp]
theorem mostowskiCollapse_fin_two_lt_one :
    mostowskiCollapse.{u, 0} ((· < ·) : Fin 2 → Fin 2 → Prop) 1 = {∅} := by
  ext y
  rw [mem_mostowskiCollapse_iff, mem_singleton]
  refine ⟨?_, fun hy ↦ ⟨0, Fin.zero_lt_one, hy ▸ mostowskiCollapse_fin_two_lt_zero⟩⟩
  rintro ⟨b, hb, rfl⟩
  obtain rfl : b = 0 := Fin.ext (Nat.lt_one_iff.mp hb)
  exact mostowskiCollapse_fin_two_lt_zero

/-- Concrete `Fin 2` evaluation: the Mostowski collapsed set of `(Fin 2, <)` equals `V_ 2`. -/
theorem mostowskiCollapseSet_fin_two_lt :
    mostowskiCollapseSet.{u, 0} ((· < ·) : Fin 2 → Fin 2 → Prop) = (V_ 2 : ZFSet.{u}) := by
  ext y
  have hv2 : (V_ 2 : ZFSet.{u}) = powerset (powerset ∅) := by
    have h2 : (2 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 + 1 := by
      rw [zero_add, one_add_one_eq_two]
    rw [h2, vonNeumann_add_one, vonNeumann_add_one, vonNeumann_zero]
  rw [mem_mostowskiCollapseSet_iff, Fin.exists_fin_two, mostowskiCollapse_fin_two_lt_zero,
    mostowskiCollapse_fin_two_lt_one, hv2, mem_powerset]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro (h | h) <;> subst h <;> intro z hz
    · exact (notMem_empty z hz).elim
    · rw [mem_singleton.mp hz, mem_powerset]
  · rcases eq_empty_or_nonempty y with rfl | ⟨w, hw⟩
    · exact Or.inl rfl
    · refine Or.inr (ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
      · rw [mem_singleton.mp hz]
        have hw0 : w = ∅ := (eq_empty w).mpr fun u hu ↦ notMem_empty u (mem_powerset.mp (hy hw) hu)
        exact hw0 ▸ hw
      · exact mem_singleton.mpr <| (eq_empty z).mpr fun u hu ↦
          notMem_empty u (mem_powerset.mp (hy hz) hu)

/-- Concrete `Fin 2` evaluation: the Mostowski collapsed set of `(Fin 2, fun _ _ ↦ False)` equals
`{∅}`. -/
theorem mostowskiCollapseSet_fin_two_false :
    mostowskiCollapseSet.{u, 0} (fun _ _ : Fin 2 ↦ False) = ({∅} : ZFSet.{u}) :=
  mostowskiCollapseSet_false_of_nonempty

end CanonicalCollapses

end ZFSet

end
