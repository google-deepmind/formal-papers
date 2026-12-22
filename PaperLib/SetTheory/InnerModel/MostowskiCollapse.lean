module

public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
public import PaperLib.SetTheory.InnerModel.Defs

/-!
# Extensional Binary Relations and the Mostowski Transitive Collapse

This module extends the universe-polymorphic theory of extensional binary relations
(`Relation.IsExtensional`) and Mostowski's transitive collapse (`ZFSet.mostowskiCollapse`,
`ZFSet.mostowskiCollapseSet`, `ZFSet.mostowskiCollapseRelIso`), re-exported from
`PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse`, with inner-model class-level,
first-order $\mathcal{L}_{\in}$, rank, and well-order theory over `ZFSet.{u}` and `ZFClass.{u}`:

1. **Universe-polymorphic separation and satisfiability witnesses**: parametric witnesses
   `Relation.exists_wellFounded_not_isExtensional` and
   `Relation.exists_wellFounded_and_isExtensional` on arbitrary carriers `α : Type v`.
2. **Mostowski image class, empty-set criteria, and isomorphism invariance**: the range class
   `ZFSet.mostowskiImage`, subset/emptiness criteria (`ZFSet.mostowskiCollapse_subset_iff`,
   `ZFSet.mostowskiCollapse_eq_empty_iff`, `ZFSet.mostowskiImage_eq_empty_iff`,
   `ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage`, `ZFSet.mostowskiCollapseSet_eq_empty_iff`),
   and invariance under relation isomorphisms (`RelIso.mostowskiCollapse_apply`,
   `RelIso.mostowskiImage_eq`, `RelIso.mostowskiCollapseSet_eq`).
3. **Transitivity and foundation rank**: class-level transitivity of `ZFSet.mostowskiImage`
   (`ZFSet.mem_mostowskiImage_of_mem`, `ZFSet.isTransitiveClass_mostowskiImage`,
   `ZFSet.sUnion_mostowskiImage_subset`), transitivity of individual collapsed sets under
   transitive relations (`ZFSet.isTransitive_mostowskiCollapse_of_isTrans`), and equality of
   foundation rank with well-founded relation rank (`ZFSet.lift_rank_mostowskiCollapse`,
   `ZFSet.rank_mostowskiCollapse`, `ZFSet.rank_mostowskiCollapseSet`).
4. **Class/$\mathcal{L}_{\in}$ Mostowski isomorphism and converse characterization**: the bundled
   relation embedding `ZFSet.mostowskiRelEmbedding`, class relation isomorphism
   `ZFSet.mostowskiRelIso`, first-order $\mathcal{L}_{\in}$-isomorphisms
   `ZFSet.mostowskiLanguageEquiv` and `ZFSet.mostowskiCollapseSetLanguageEquiv`, formula-realization
   transfer (`ZFSet.realize_boundedFormula_mostowskiCollapse_iff`,
   `ZFSet.realize_formula_mostowskiCollapse_iff`), converse criteria
   (`ZFSet.wellFounded_of_rel_imp_mem`, `ZFSet.small_predecessors_of_injective_of_rel_imp_mem`,
   `ZFSet.isExtensional_of_range_transitive`), exact characterization equivalences for relations
   isomorphic to transitive classes and sets (`ZFSet.nonempty_relIso_transitive_zfClass_iff`,
   `ZFSet.nonempty_relIso_transitive_zfSet_iff`), and sharpness of range transitivity
   (`ZFSet.exists_injective_rel_iff_mem_not_isExtensional`).
5. **Uniqueness and identity on transitive classes**: uniqueness of transitive
   membership-preserving collapses (`ZFSet.eq_mostowskiCollapse_of_range_transitive`,
   `ZFSet.range_eq_mostowskiImage_of_range_transitive`) proved without assuming extensionality of
   `r` beforehand, and class fixed-point identities (`ZFSet.mostowskiImage_zfSet`,
   `ZFSet.mostowskiCollapse_subrel_zfClass`, `ZFSet.mostowskiImage_subrel_zfClass`).
6. **Collapse of strict well-orders onto von Neumann ordinals**: ordinality of
   `ZFSet.mostowskiCollapse` and `ZFSet.mostowskiCollapseSet` for strict well-orders
   (`ZFSet.isOrdinal_mostowskiCollapse`, `ZFSet.isOrdinal_mostowskiCollapseSet`), rank-type laws,
   and exact identifications with `(Ordinal.typein r a).toZFSet` and `(Ordinal.type r).toZFSet`.

## Main declarations

* `Relation.exists_wellFounded_not_isExtensional`, `Relation.exists_wellFounded_and_isExtensional`:
  universe-polymorphic separation and satisfiability witnesses (`Relation.IsExtensional`,
  `ZFSet.mostowskiCollapse`, `ZFSet.mostowskiCollapseSet`, and `ZFSet.mostowskiCollapseRelIso` are
  re-exported from `PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse`).
* `ZFSet.mostowskiCollapse_subset_iff`, `ZFSet.mostowskiCollapse_eq_empty_iff`,
  `ZFSet.mostowskiImage`, `ZFSet.mostowskiImage_def`, `ZFSet.mem_mostowskiImage_iff`,
  `ZFSet.mostowskiCollapse_mem_mostowskiImage`, `ZFSet.mostowskiImage_eq_empty_iff`,
  `ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage`, `ZFSet.mostowskiCollapseSet_eq_empty_iff`,
  `RelIso.mostowskiCollapse_apply`, `RelIso.mostowskiImage_eq`, `RelIso.mostowskiCollapseSet_eq`:
  Mostowski's image class, emptiness characterizations, and isomorphism invariance.
* `ZFSet.mem_mostowskiImage_of_mem`, `ZFSet.isTransitiveClass_mostowskiImage`,
  `ZFSet.sUnion_mostowskiImage_subset`, `ZFSet.isTransitive_mostowskiCollapse_of_isTrans`,
  `ZFSet.lift_rank_mostowskiCollapse`, `ZFSet.rank_mostowskiCollapse`,
  `ZFSet.rank_mostowskiCollapseSet`: transitivity of the collapsed range and equality of
  set-theoretic foundation rank with well-founded relation rank.
* `ZFSet.mostowskiRelEmbedding`, `ZFSet.mostowskiRelIso`, `ZFSet.mostowskiLanguageEquiv`,
  `ZFSet.mostowskiCollapseSetLanguageEquiv`, `ZFSet.realize_boundedFormula_mostowskiCollapse_iff`,
  `ZFSet.realize_formula_mostowskiCollapse_iff`, `ZFSet.wellFounded_of_rel_imp_mem`,
  `ZFSet.small_predecessors_of_injective_of_rel_imp_mem`,
  `ZFSet.isExtensional_of_range_transitive`, `ZFSet.nonempty_relIso_transitive_zfClass_iff`,
  `ZFSet.nonempty_relIso_transitive_zfSet_iff`,
  `ZFSet.exists_injective_rel_iff_mem_not_isExtensional`: Mostowski's relation and
  $\mathcal{L}_{\in}$ isomorphism theorems, formula-realization transfer, and exact converse
  characterizations.
* `ZFSet.eq_mostowskiCollapse_of_range_transitive`,
  `ZFSet.range_eq_mostowskiImage_of_range_transitive`, `ZFSet.mostowskiImage_zfSet`,
  `ZFSet.mostowskiCollapse_subrel_zfClass`, `ZFSet.mostowskiImage_subrel_zfClass`: uniqueness of
  transitive collapses and identity on transitive classes.
* `ZFSet.isOrdinal_mostowskiCollapse`, `ZFSet.isOrdinal_mostowskiCollapseSet`,
  `ZFSet.lift_rank_mostowskiCollapse_of_isWellOrder`, `ZFSet.mostowskiCollapse_eq_toZFSet_typein`,
  `ZFSet.mostowskiCollapseSet_eq_toZFSet_type`,
  `ZFSet.lift_rank_mostowskiCollapseSet_of_isWellOrder`: collapse of strict well-orders onto von
  Neumann ordinals.
-/

@[expose] public section

universe u v w

/-! ### Extensional binary relations: parametric witnesses -/

/-- Every nontrivial type carries a well-founded relation that is not extensional. -/
theorem Relation.exists_wellFounded_not_isExtensional (α : Type v) [Nontrivial α] :
    ∃ r : α → α → Prop, WellFounded r ∧ ¬ Relation.IsExtensional r :=
  ⟨fun _ _ ↦ False, inferInstance, Relation.not_isExtensional_false_of_nontrivial⟩

/-- Every type `α` carries a binary relation that is simultaneously well-founded and extensional
(for example `WellOrderingRel`). -/
theorem Relation.exists_wellFounded_and_isExtensional (α : Type v) :
    ∃ r : α → α → Prop, WellFounded r ∧ Relation.IsExtensional r :=
  ⟨WellOrderingRel, inferInstance, inferInstance⟩

/-! ### Mostowski collapse image class and emptiness criteria -/

namespace ZFSet

section CollapseDefs

variable {α : Type v}

/-- Subset characterization for `ZFSet.mostowskiCollapse`. -/
theorem mostowskiCollapse_subset_iff {r : α → α → Prop} [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {a : α} {x : ZFSet.{u}} :
    mostowskiCollapse.{u} r a ⊆ x ↔ ∀ b, r b a → mostowskiCollapse.{u} r b ∈ x := by
  rw [subset_def]
  constructor
  · intro h b hba
    exact h (mostowskiCollapse_mem_of_rel hba)
  · intro h z hz
    obtain ⟨b, hba, rfl⟩ := mem_mostowskiCollapse_iff.mp hz
    exact h b hba

@[simp]
theorem mostowskiCollapse_eq_empty_iff {r : α → α → Prop} [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {a : α} :
    mostowskiCollapse.{u} r a = ∅ ↔ ∀ b, ¬ r b a := by
  rw [eq_empty]
  constructor
  · intro h b hba
    exact h _ (mostowskiCollapse_mem_of_rel hba)
  · intro h z hz
    obtain ⟨b, hba, -⟩ := mem_mostowskiCollapse_iff.mp hz
    exact h b hba

/-- The *Mostowski image class* `ZFSet.mostowskiImage r` of `(α, r)`, defined as the range class
`Set.range (mostowskiCollapse r) : ZFClass.{u}`. -/
noncomputable def mostowskiImage (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] : ZFClass.{u} :=
  Set.range (mostowskiCollapse.{u} r)

/-- Unfolding equation for `ZFSet.mostowskiImage`. -/
theorem mostowskiImage_def (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] :
    mostowskiImage.{u} r = Set.range (mostowskiCollapse.{u} r) :=
  rfl

@[simp, grind =]
theorem mem_mostowskiImage_iff {r : α → α → Prop} [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {z : ZFSet.{u}} :
    z ∈ mostowskiImage.{u} r ↔ ∃ a, mostowskiCollapse.{u} r a = z :=
  Iff.rfl

/-- Every collapsed value `mostowskiCollapse r a` belongs to `mostowskiImage r`. -/
theorem mostowskiCollapse_mem_mostowskiImage (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] (a : α) :
    mostowskiCollapse.{u} r a ∈ mostowskiImage.{u} r :=
  ⟨a, rfl⟩

@[simp]
theorem mostowskiImage_eq_empty_iff (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] :
    mostowskiImage.{u} r = ∅ ↔ IsEmpty α :=
  Set.range_eq_empty_iff

/-- Coercing `ZFSet.mostowskiCollapseSet r` to `ZFClass.{u}` recovers `ZFSet.mostowskiImage r`. -/
theorem coe_mostowskiCollapseSet_eq_mostowskiImage (r : α → α → Prop) [WellFounded r]
    [Small.{u} α] :
    (mostowskiCollapseSet.{u} r : ZFClass.{u}) = mostowskiImage.{u} r :=
  coe_mostowskiCollapseSet

@[simp]
theorem mostowskiCollapseSet_eq_empty_iff (r : α → α → Prop) [WellFounded r] [Small.{u} α] :
    mostowskiCollapseSet.{u} r = ∅ ↔ IsEmpty α := by
  rw [← SetLike.coe_set_eq, coe_mostowskiCollapseSet_eq_mostowskiImage, coe_empty,
    mostowskiImage_eq_empty_iff]

end CollapseDefs

/-! ### Invariance along relation isomorphisms -/

/-- Any relation isomorphism `e : r ≃r s` between well-founded locally `Small.{u}` relations
commutes with `ZFSet.mostowskiCollapse`, without requiring extensionality. -/
theorem _root_.RelIso.mostowskiCollapse_apply {α : Type v} {β : Type w}
    {r : α → α → Prop} {s : β → β → Prop} [hwf : WellFounded r] [WellFounded s]
    [∀ a, Small.{u} {a' : α // r a' a}] [∀ b, Small.{u} {b' : β // s b' b}]
    (e : r ≃r s) (a : α) :
    mostowskiCollapse.{u} s (e a) = mostowskiCollapse.{u} r a := by
  induction a using hwf.induction with | _ a ih => ?_
  ext z
  simp only [mem_mostowskiCollapse_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b', hb', rfl⟩
    refine ⟨e.symm b', ?_, ?_⟩
    · rwa [← e.map_rel_iff, e.apply_symm_apply]
    · simpa using (ih (e.symm b') (by rwa [← e.map_rel_iff, e.apply_symm_apply])).symm
  · rintro ⟨a', ha', rfl⟩
    exact ⟨e a', e.map_rel_iff.mpr ha', ih a' ha'⟩

/-- Isomorphic well-founded locally `Small.{u}` relations have equal Mostowski image classes. -/
theorem _root_.RelIso.mostowskiImage_eq {α : Type v} {β : Type w}
    {r : α → α → Prop} {s : β → β → Prop} [WellFounded r] [WellFounded s]
    [∀ a, Small.{u} {a' : α // r a' a}] [∀ b, Small.{u} {b' : β // s b' b}]
    (e : r ≃r s) :
    mostowskiImage.{u} r = mostowskiImage.{u} s := by
  ext z
  simp only [mem_mostowskiImage_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, (e.mostowskiCollapse_apply a).trans ha⟩,
    fun ⟨b, hb⟩ ↦ ⟨e.symm b, ((e.mostowskiCollapse_apply (e.symm b)).symm.trans
      (by simpa using hb))⟩⟩

/-- Isomorphic `Small.{u}` well-founded relations have equal Mostowski collapse sets. -/
theorem _root_.RelIso.mostowskiCollapseSet_eq {α : Type v} {β : Type w}
    {r : α → α → Prop} {s : β → β → Prop} [WellFounded r] [WellFounded s]
    [Small.{u} α] [Small.{u} β] (e : r ≃r s) :
    mostowskiCollapseSet.{u} r = mostowskiCollapseSet.{u} s := by
  rw [← SetLike.coe_set_eq, coe_mostowskiCollapseSet_eq_mostowskiImage,
    coe_mostowskiCollapseSet_eq_mostowskiImage]
  exact e.mostowskiImage_eq

/-! ### Transitivity and foundation rank -/

section TransitivityAndRank

variable {α : Type v}

/-- The Mostowski image class `mostowskiImage r` is a transitive class: if `x ∈ mostowskiImage r`
and `y ∈ x`, then `y ∈ mostowskiImage r`. -/
theorem mem_mostowskiImage_of_mem {r : α → α → Prop} [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {x y : ZFSet.{u}}
    (hx : x ∈ mostowskiImage.{u} r) (hy : y ∈ x) :
    y ∈ mostowskiImage.{u} r := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := mem_mostowskiCollapse_iff.mp hy
  exact ⟨b, rfl⟩

/-- The Mostowski image class `ZFSet.mostowskiImage r` satisfies `ZFClass.IsTransitiveClass`. -/
theorem isTransitiveClass_mostowskiImage (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] :
    ZFClass.IsTransitiveClass (mostowskiImage.{u} r) :=
  fun _ hx _ hy ↦ mem_mostowskiImage_of_mem hx hy

/-- Class-union formulation of transitivity of `ZFSet.mostowskiImage r`. -/
theorem sUnion_mostowskiImage_subset (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] :
    ZFClass.sUnion (mostowskiImage.{u} r) ⊆ mostowskiImage.{u} r := by
  rintro y hy
  obtain ⟨x, hx, hyx⟩ := ZFClass.mem_sUnion.mp hy
  exact mem_mostowskiImage_of_mem hx hyx

/-- When `r` is a transitive well-founded locally `Small.{u}` relation, every individual collapsed
set `mostowskiCollapse r a` is transitive. -/
theorem isTransitive_mostowskiCollapse_of_isTrans (r : α → α → Prop) [WellFounded r] [IsTrans α r]
    [∀ a, Small.{u} {b : α // r b a}] (a : α) :
    (mostowskiCollapse.{u} r a).IsTransitive := by
  rw [isTransitive_iff_mem_trans]
  intro z y hzy hya
  obtain ⟨b, hba, rfl⟩ := mem_mostowskiCollapse_iff.mp hya
  obtain ⟨c, hcb, rfl⟩ := mem_mostowskiCollapse_iff.mp hzy
  exact mostowskiCollapse_mem_of_rel (_root_.trans hcb hba)

/-- Universe-polymorphic foundation-rank identity: for every well-founded locally `Small.{u}`
relation `r` on `α : Type v` and every `a : α`, the foundation rank of `mostowskiCollapse r a`
coincides with `WellFounded.rank r a` after lifting to `Ordinal.{max u v}`. -/
theorem lift_rank_mostowskiCollapse (r : α → α → Prop) [hwf : WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] (a : α) :
    Ordinal.lift.{v} (mostowskiCollapse.{u} r a).rank =
      Ordinal.lift.{u} (WellFounded.rank r a) := by
  induction a using hwf.induction with | _ a ih => ?_
  apply le_antisymm
  · refine le_of_forall_lt fun x hx ↦ ?_
    obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.mp hx
    obtain ⟨y, hy, hoy⟩ := lt_rank_iff.mp ho
    obtain ⟨b, hba, rfl⟩ := mem_mostowskiCollapse_iff.mp hy
    calc
      Ordinal.lift.{v} o ≤ Ordinal.lift.{v} (mostowskiCollapse.{u} r b).rank :=
        Ordinal.lift_le.mpr hoy
      _ = Ordinal.lift.{u} (WellFounded.rank r b) := ih b hba
      _ < Ordinal.lift.{u} (WellFounded.rank r a) :=
        Ordinal.lift_lt.mpr (WellFounded.rank_lt_of_rel hba)
  · refine le_of_forall_lt fun x hx ↦ ?_
    obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.mp hx
    rw [WellFounded.rank_eq, Ordinal.lt_iSup_iff] at ho
    obtain ⟨⟨b, hba⟩, hob⟩ := ho
    rw [Order.lt_succ_iff] at hob
    calc
      Ordinal.lift.{u} o ≤ Ordinal.lift.{u} (WellFounded.rank r b) :=
        Ordinal.lift_le.mpr hob
      _ = Ordinal.lift.{v} (mostowskiCollapse.{u} r b).rank := (ih b hba).symm
      _ < Ordinal.lift.{v} (mostowskiCollapse.{u} r a).rank :=
        Ordinal.lift_lt.mpr (rank_lt_of_mem (mostowskiCollapse_mem_of_rel hba))

/-- Same-universe foundation-rank identity: for any well-founded relation `r` on `α : Type u`, the
foundation rank of `mostowskiCollapse r a` equals `WellFounded.rank r a`. -/
@[simp]
theorem rank_mostowskiCollapse {α : Type u} (r : α → α → Prop) [WellFounded r] (a : α) :
    (mostowskiCollapse.{u} r a).rank = WellFounded.rank r a := by
  simpa using lift_rank_mostowskiCollapse.{u, u} r a

/-- For any well-founded relation `r` on `α : Type u`, the foundation rank of
`mostowskiCollapseSet r` is `⨆ a : α, Order.succ (WellFounded.rank r a)`. -/
@[simp]
theorem rank_mostowskiCollapseSet {α : Type u} (r : α → α → Prop) [WellFounded r] :
    (mostowskiCollapseSet.{u} r).rank = ⨆ a : α, Order.succ (WellFounded.rank r a) := by
  simp [mostowskiCollapseSet_def]

end TransitivityAndRank

/-! ### Mostowski isomorphism and converse characterization -/

section MostowskiIsomorphism

variable {α : Type v}

/-- Bundled relation embedding of an extensional well-founded locally `Small.{u}` relation `(α, r)`
into `(ZFSet.{u}, (· ∈ ·))` via `ZFSet.mostowskiCollapse`. -/
noncomputable def mostowskiRelEmbedding (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] :
    r ↪r (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) where
  toFun := mostowskiCollapse.{u} r
  inj' := mostowskiCollapse_injective
  map_rel_iff' := mostowskiCollapse_mem_mostowskiCollapse_iff

@[simp]
theorem mostowskiRelEmbedding_apply (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (a : α) :
    mostowskiRelEmbedding.{u} r a = mostowskiCollapse.{u} r a :=
  rfl

/-- **Mostowski's isomorphism theorem (class form)**: for any extensional, well-founded, locally
`Small.{u}` relation `r` on `α`, corestricting `mostowskiCollapse r` onto its transitive range
class `mostowskiImage r` gives a relation isomorphism `r ≃r Subrel (· ∈ ·) (· ∈ mostowskiImage r)`.
-/
noncomputable def mostowskiRelIso (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] :
    r ≃r Subrel (· ∈ ·) (· ∈ mostowskiImage.{u} r) where
  toEquiv := Equiv.ofInjective (mostowskiCollapse.{u} r) mostowskiCollapse_injective
  map_rel_iff' := mostowskiCollapse_mem_mostowskiCollapse_iff

@[simp]
theorem mostowskiRelIso_apply (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (a : α) :
    mostowskiRelIso.{u} r a =
      ⟨mostowskiCollapse.{u} r a, mostowskiCollapse_mem_mostowskiImage r a⟩ :=
  rfl

@[simp]
theorem mostowskiRelIso_symm_apply (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (a : α)
    {ha : mostowskiCollapse.{u} r a ∈ mostowskiImage.{u} r} :
    (mostowskiRelIso.{u} r).symm ⟨mostowskiCollapse.{u} r a, ha⟩ = a :=
  Equiv.ofInjective_symm_apply mostowskiCollapse_injective a

@[simp]
theorem mostowskiCollapse_mostowskiRelIso_symm (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (z : mostowskiImage.{u} r) :
    mostowskiCollapse.{u} r ((mostowskiRelIso.{u} r).symm z) = z.val :=
  congrArg Subtype.val ((mostowskiRelIso.{u} r).apply_symm_apply z)

/-- **Mostowski's $\mathcal{L}_{\in}$-isomorphism theorem (class form)**: for any extensional,
well-founded, locally `Small.{u}` binary relation `r` on `α`, corestricting `mostowskiCollapse r`
defines a first-order isomorphism `(α, setStructureOfRel r) ≃[Language.set] (mostowskiImage r, ∈)`.
-/
noncomputable def mostowskiLanguageEquiv (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] :
    @FirstOrder.Language.Equiv FirstOrder.Language.set α (mostowskiImage.{u} r)
      (FirstOrder.Language.setStructureOfRel r) inferInstance := by
  let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
  exact
    { toEquiv := (mostowskiRelIso.{u} r).toEquiv
      map_rel' := @fun _ R _ ↦ by cases R; exact mostowskiCollapse_mem_mostowskiCollapse_iff }

@[simp]
theorem mostowskiLanguageEquiv_apply (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (a : α) :
    (let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
     (mostowskiLanguageEquiv.{u} r a : mostowskiImage.{u} r)) =
      ⟨mostowskiCollapse.{u} r a, mostowskiCollapse_mem_mostowskiImage r a⟩ :=
  rfl

@[simp]
theorem mostowskiLanguageEquiv_symm_apply (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] (a : α)
    {ha : mostowskiCollapse.{u} r a ∈ mostowskiImage.{u} r} :
    (let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
     (mostowskiLanguageEquiv.{u} r).symm ⟨mostowskiCollapse.{u} r a, ha⟩) = a :=
  mostowskiRelIso_symm_apply r a

/-- **Mostowski's $\mathcal{L}_{\in}$-isomorphism theorem (set form)**: when `α` is `Small.{u}` and
`r` is extensional and well-founded, corestricting `mostowskiCollapse r` defines a first-order
isomorphism `(α, setStructureOfRel r) ≃[Language.set] (mostowskiCollapseSet r, ∈)`. -/
noncomputable def mostowskiCollapseSetLanguageEquiv (r : α → α → Prop) [WellFounded r]
    [Small.{u} α] [Relation.IsExtensional r] :
    @FirstOrder.Language.Equiv FirstOrder.Language.set α (mostowskiCollapseSet.{u} r)
      (FirstOrder.Language.setStructureOfRel r) inferInstance := by
  let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
  exact
    { toEquiv := (mostowskiCollapseRelIso.{u} r).toEquiv
      map_rel' := @fun _ R _ ↦ by cases R; exact mostowskiCollapse_mem_mostowskiCollapse_iff }

@[simp]
theorem mostowskiCollapseSetLanguageEquiv_apply (r : α → α → Prop) [WellFounded r] [Small.{u} α]
    [Relation.IsExtensional r] (a : α) :
    (let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
     (mostowskiCollapseSetLanguageEquiv.{u} r a : mostowskiCollapseSet.{u} r)) =
      ⟨mostowskiCollapse.{u} r a, mostowskiCollapse_mem_mostowskiCollapseSet a⟩ :=
  rfl

@[simp]
theorem mostowskiCollapseSetLanguageEquiv_symm_apply (r : α → α → Prop) [WellFounded r]
    [Small.{u} α] [Relation.IsExtensional r] (a : α)
    {ha : mostowskiCollapse.{u} r a ∈ mostowskiCollapseSet.{u} r} :
    (let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
     (mostowskiCollapseSetLanguageEquiv.{u} r).symm ⟨mostowskiCollapse.{u} r a, ha⟩) = a :=
  mostowskiCollapseRelIso_symm_apply a ha

/-- First-order bounded-formula realization transfer along `ZFSet.mostowskiCollapse`: a bounded
$\mathcal{L}_{\in}$-formula holds in `(mostowskiImage r, ∈)` on collapsed parameters and tuples if
and only if it holds in `(α, setStructureOfRel r)`. -/
theorem realize_boundedFormula_mostowskiCollapse_iff (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} {n : ℕ} (φ : FirstOrder.Language.set.BoundedFormula β n)
    (v : β → α) (xs : Fin n → α) :
    φ.Realize (mostowskiRelIso.{u} r ∘ v) (mostowskiRelIso.{u} r ∘ xs) ↔
      @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.set α
        (FirstOrder.Language.setStructureOfRel r) β n φ v xs := by
  let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
  exact FirstOrder.Language.StrongHomClass.realize_boundedFormula (mostowskiLanguageEquiv.{u} r) φ

/-- First-order formula realization transfer along `ZFSet.mostowskiCollapse`: an
$\mathcal{L}_{\in}$-formula with parameters holds in `(mostowskiImage r, ∈)` if and only if it
holds in `(α, setStructureOfRel r)`. -/
theorem realize_formula_mostowskiCollapse_iff (r : α → α → Prop) [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} (φ : FirstOrder.Language.set.Formula β) (v : β → α) :
    FirstOrder.Language.Formula.Realize φ (mostowskiRelIso.{u} r ∘ v) ↔
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.set α
        (FirstOrder.Language.setStructureOfRel r) β φ v := by
  let _ : FirstOrder.Language.set.Structure α := FirstOrder.Language.setStructureOfRel r
  exact FirstOrder.Language.StrongHomClass.realize_formula (mostowskiLanguageEquiv.{u} r) φ

/-- Any binary relation `r` admitting a homomorphism `f : α → ZFSet.{u}` into set membership
(`r a b → f a ∈ f b`) is well-founded. -/
theorem wellFounded_of_rel_imp_mem {r : α → α → Prop} {f : α → ZFSet.{u}}
    (hmem : ∀ ⦃a b⦄, r a b → f a ∈ f b) :
    WellFounded r :=
  RelHomClass.wellFounded (⟨f, fun h ↦ hmem h⟩ : r →r (· ∈ ·)) mem_wf

/-- If `f : α → ZFSet.{u}` is injective and maps `r` into membership (`r a b → f a ∈ f b`), then
every `r`-predecessor fiber `{b : α // r b a}` is `Small.{u}`. -/
theorem small_predecessors_of_injective_of_rel_imp_mem {r : α → α → Prop} {f : α → ZFSet.{u}}
    (hf : Function.Injective f) (hmem : ∀ ⦃a b⦄, r a b → f a ∈ f b) (a : α) :
    Small.{u} {b : α // r b a} :=
  small_of_injective (β := f a) (f := fun b ↦ ⟨f b.val, hmem b.property⟩) fun _ _ hxy ↦
    Subtype.ext (hf (congrArg Subtype.val hxy))

/-- If `f : α → ZFSet.{u}` is injective, has transitive range, and satisfies `r a b ↔ f a ∈ f b`,
then `r` is extensional. -/
theorem isExtensional_of_range_transitive {r : α → α → Prop} {f : α → ZFSet.{u}}
    (hf : Function.Injective f) (htrans : ∀ x ∈ Set.range f, ∀ y ∈ x, y ∈ Set.range f)
    (hmem : ∀ a b, r a b ↔ f a ∈ f b) :
    Relation.IsExtensional r := by
  let emb : r ↪r (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) :=
    ⟨⟨f, hf⟩, fun {a b} ↦ (hmem a b).symm⟩
  exact emb.isExtensional_of_downwardClosed_range fun x hx y hy ↦ htrans x hx y hy

/-- Necessary and sufficient criterion for `(α, r)` to be relation-isomorphic to a transitive class
`M : ZFClass.{u}` under restricted membership: `r` is well-founded, locally `Small.{u}`, and
extensional. -/
theorem nonempty_relIso_transitive_zfClass_iff {r : α → α → Prop} :
    (∃ M : ZFClass.{u}, (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧
        Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M))) ↔
      WellFounded r ∧ (∀ a, Small.{u} {b : α // r b a}) ∧ Relation.IsExtensional r := by
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    have hwf : WellFounded r := e.toRelEmbedding.wellFounded'
    have hsmall : ∀ a, Small.{u} {b : α // r b a} :=
      small_predecessors_of_injective_of_rel_imp_mem
        (f := fun a ↦ (e a).val)
        (Subtype.val_injective.comp e.injective)
        (fun a b hab ↦ e.map_rel_iff.mpr hab)
    have hext : Relation.IsExtensional r := by
      have : Relation.IsExtensional (Subrel (· ∈ ·) (· ∈ M)) :=
        isExtensional_subrel_of_transitive hM
      exact e.isExtensional
    exact ⟨hwf, hsmall, hext⟩
  · rintro ⟨hwf, hsmall, hext⟩
    exact ⟨@mostowskiImage.{u} α r hwf hsmall,
      fun x hx y hy ↦ @mem_mostowskiImage_of_mem.{u} α r hwf hsmall x y hx hy,
      ⟨@mostowskiRelIso.{u} α r hwf hsmall hext⟩⟩

/-- Necessary and sufficient criterion for `(α, r)` to be relation-isomorphic to a transitive ZFC
set `x : ZFSet.{u}` under restricted membership: `r` is well-founded, `α` is `Small.{u}`, and `r`
is extensional. -/
theorem nonempty_relIso_transitive_zfSet_iff {r : α → α → Prop} :
    (∃ x : ZFSet.{u}, x.IsTransitive ∧ Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ x))) ↔
      WellFounded r ∧ Small.{u} α ∧ Relation.IsExtensional r := by
  constructor
  · rintro ⟨x, hx, ⟨e⟩⟩
    have hwf : WellFounded r := e.toRelEmbedding.wellFounded'
    have hsmall : Small.{u} α := small_of_injective (β := x) e.injective
    have hext : Relation.IsExtensional r := by
      have : Relation.IsExtensional (Subrel (· ∈ ·) (· ∈ x)) := hx.isExtensional_subrel
      exact e.isExtensional
    exact ⟨hwf, hsmall, hext⟩
  · rintro ⟨hwf, hsmall, hext⟩
    exact ⟨@mostowskiCollapseSet.{u} α r hwf hsmall,
      @isTransitive_mostowskiCollapseSet.{u} α r hwf hsmall,
      ⟨@mostowskiCollapseRelIso.{u} α r hwf hsmall hext⟩⟩

/-- Transitivity of `Set.range f` is essential in `ZFSet.isExtensional_of_range_transitive`:
mapping `false ↦ ∅` and `true ↦ {{∅}}` gives an injective map `f : Bool → ZFSet.{u}` embedding the
empty relation into `(ZFSet.{u}, (· ∈ ·))`, yet the empty relation on `Bool` is not extensional. -/
theorem exists_injective_rel_iff_mem_not_isExtensional :
    ∃ (r : Bool → Bool → Prop) (f : Bool → ZFSet.{u}),
      Function.Injective f ∧ (∀ a b, r a b ↔ f a ∈ f b) ∧ ¬ Relation.IsExtensional r := by
  refine ⟨fun _ _ ↦ False, fun b ↦ cond b {{∅}} ∅, ?_, ?_,
    Relation.not_isExtensional_false_of_nontrivial⟩
  · intro a b hab
    cases a <;> cases b
    · rfl
    · simp only [Bool.cond_false, Bool.cond_true] at hab
      exact False.elim (not_nonempty_empty (hab ▸ singleton_nonempty {∅}))
    · simp only [Bool.cond_false, Bool.cond_true] at hab
      exact False.elim (not_nonempty_empty (hab.symm ▸ singleton_nonempty {∅}))
    · rfl
  · intro a b
    cases a <;> cases b
    · simp
    · simp only [Bool.cond_false, Bool.cond_true, mem_singleton, false_iff]
      exact fun h ↦ not_nonempty_empty (h ▸ singleton_nonempty ∅)
    · simp
    · simp [mem_irrefl]

end MostowskiIsomorphism

/-! ### Uniqueness of transitive collapses and fixed-point identities -/

section UniquenessAndFixedPoint

variable {α : Type v}

/-- **Uniqueness of transitive Mostowski collapse**: if `f : α → ZFSet.{u}` has transitive range
and satisfies `r a b ↔ f a ∈ f b` for all `a, b : α`, then `f = mostowskiCollapse r` (without
assuming `Relation.IsExtensional r` or `Function.Injective f` beforehand). -/
theorem eq_mostowskiCollapse_of_range_transitive {r : α → α → Prop} [hwf : WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {f : α → ZFSet.{u}}
    (htrans : ∀ x ∈ Set.range f, ∀ y ∈ x, y ∈ Set.range f)
    (hmem : ∀ a b, r a b ↔ f a ∈ f b) :
    f = mostowskiCollapse.{u} r := by
  funext b
  induction b using hwf.induction with | _ b ih => ?_
  ext z
  simp only [mem_mostowskiCollapse_iff]
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := htrans (f b) ⟨b, rfl⟩ z hz
    have hab : r a b := (hmem a b).mpr hz
    exact ⟨a, hab, (ih a hab).symm⟩
  · rintro ⟨a, hab, rfl⟩
    rw [← ih a hab]
    exact (hmem a b).mp hab

/-- Under the hypotheses of `ZFSet.eq_mostowskiCollapse_of_range_transitive`, the range class
`Set.range f` coincides with `mostowskiImage r`. -/
theorem range_eq_mostowskiImage_of_range_transitive {r : α → α → Prop} [WellFounded r]
    [∀ a, Small.{u} {b : α // r b a}] {f : α → ZFSet.{u}}
    (htrans : ∀ x ∈ Set.range f, ∀ y ∈ x, y ∈ Set.range f)
    (hmem : ∀ a b, r a b ↔ f a ∈ f b) :
    Set.range f = mostowskiImage.{u} r := by
  rw [eq_mostowskiCollapse_of_range_transitive htrans hmem, mostowskiImage_def]

/-- The Mostowski image class of `(ZFSet.{u}, (· ∈ ·))` is the universal class `Set.univ`. -/
@[simp]
theorem mostowskiImage_zfSet :
    mostowskiImage.{u} (α := ZFSet.{u}) (· ∈ ·) = Set.univ := by
  ext x
  simp

/-- For any transitive class `M : ZFClass.{u}`, the Mostowski collapse of `(M, Subrel (· ∈ ·)
(· ∈ M))` acts as the subtype coercion `m ↦ m.1`. -/
theorem mostowskiCollapse_subrel_zfClass {M : ZFClass.{u}} (hM : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (m : M) :
    mostowskiCollapse.{u} (Subrel (· ∈ ·) (· ∈ M)) m = m.val := by
  have hsub : (Subtype.val : M → ZFSet.{u}) = mostowskiCollapse.{u} (Subrel (· ∈ ·) (· ∈ M)) :=
    eq_mostowskiCollapse_of_range_transitive
      (by
        rintro x ⟨a, rfl⟩ y hy
        exact ⟨⟨y, hM a.val a.property y hy⟩, rfl⟩)
      (fun _ _ ↦ Iff.rfl)
  exact congrFun hsub.symm m

/-- For any transitive class `M : ZFClass.{u}`, the Mostowski image class of `(M, Subrel (· ∈ ·)
(· ∈ M))` equals `M`. -/
theorem mostowskiImage_subrel_zfClass {M : ZFClass.{u}} (hM : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) :
    mostowskiImage.{u} (Subrel (· ∈ ·) (· ∈ M)) = M := by
  ext z
  simp [mostowskiCollapse_subrel_zfClass hM]

end UniquenessAndFixedPoint

/-! ### Collapse of strict well-orders onto von Neumann ordinals -/

section WellOrderCollapse

variable {α : Type v}

/-- For any locally `Small.{u}` strict well-order `r` on `α`, every collapsed element
`mostowskiCollapse r a` is a von Neumann ordinal. -/
theorem isOrdinal_mostowskiCollapse (r : α → α → Prop) [IsWellOrder α r]
    [∀ a, Small.{u} {b : α // r b a}] (a : α) :
    (mostowskiCollapse.{u} r a).IsOrdinal := by
  have hwf : WellFounded r := inferInstance
  induction a using hwf.induction with | _ a ih => ?_
  rw [isOrdinal_iff_forall_mem_isOrdinal]
  refine ⟨isTransitive_mostowskiCollapse_of_isTrans r a, ?_⟩
  intro y hy
  obtain ⟨b, hba, rfl⟩ := mem_mostowskiCollapse_iff.mp hy
  exact ih b hba

/-- When `α` is `Small.{u}` and `r` is a strict well-order on `α`, the Mostowski collapse set
`mostowskiCollapseSet r` is a von Neumann ordinal. -/
theorem isOrdinal_mostowskiCollapseSet (r : α → α → Prop) [IsWellOrder α r] [Small.{u} α] :
    (mostowskiCollapseSet.{u} r).IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isOrdinal]
  refine ⟨isTransitive_mostowskiCollapseSet, ?_⟩
  intro y hy
  obtain ⟨a, rfl⟩ := mem_mostowskiCollapseSet_iff.mp hy
  exact isOrdinal_mostowskiCollapse r a

/-- Universe-polymorphic rank-typein law: for any locally `Small.{u}` strict well-order `r` on
`α : Type v`, the foundation rank of `mostowskiCollapse r a` lifts to `Ordinal.typein r a`. -/
theorem lift_rank_mostowskiCollapse_of_isWellOrder (r : α → α → Prop) [IsWellOrder α r]
    [∀ a, Small.{u} {b : α // r b a}] (a : α) :
    Ordinal.lift.{v} (mostowskiCollapse.{u} r a).rank = Ordinal.lift.{u} (Ordinal.typein r a) := by
  rw [lift_rank_mostowskiCollapse, WellFounded.rank_eq_typein]

/-- For any strict well-order `r` on `α : Type u` and any `a : α`, `mostowskiCollapse r a` equals
the von Neumann ordinal `(Ordinal.typein r a).toZFSet`. -/
theorem mostowskiCollapse_eq_toZFSet_typein {α : Type u} (r : α → α → Prop) [IsWellOrder α r]
    (a : α) :
    mostowskiCollapse.{u} r a = (Ordinal.typein r a).toZFSet := by
  have hord : (mostowskiCollapse.{u} r a).IsOrdinal := isOrdinal_mostowskiCollapse r a
  rw [← hord.toZFSet_rank_eq, rank_mostowskiCollapse, WellFounded.rank_eq_typein]

/-- For any strict well-order `r` on `α : Type u`, the Mostowski collapse set
`mostowskiCollapseSet r` equals the von Neumann ordinal `(Ordinal.type r).toZFSet`. -/
theorem mostowskiCollapseSet_eq_toZFSet_type {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
    mostowskiCollapseSet.{u} r = (Ordinal.type r).toZFSet := by
  ext z
  simp only [mem_mostowskiCollapseSet_iff, mostowskiCollapse_eq_toZFSet_typein,
    Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a, rfl⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨a, rfl⟩ := Ordinal.typein_surj r ho
    exact ⟨a, rfl⟩

/-- Universe-polymorphic order-type law: when `α : Type v` is `Small.{u}` and `r` is a strict
well-order on `α`, the foundation rank of `mostowskiCollapseSet r` lifts to `Ordinal.type r`. -/
theorem lift_rank_mostowskiCollapseSet_of_isWellOrder (r : α → α → Prop) [IsWellOrder α r]
    [Small.{u} α] :
    Ordinal.lift.{v} (mostowskiCollapseSet.{u} r).rank = Ordinal.lift.{u} (Ordinal.type r) := by
  let s : Shrink.{u} α → Shrink.{u} α → Prop := (equivShrink.{u} α).symm ⁻¹'o r
  have hs : mostowskiCollapseSet.{u} s = mostowskiCollapseSet.{u} r :=
    (RelIso.preimage (equivShrink.{u} α).symm r).mostowskiCollapseSet_eq
  rw [← hs, mostowskiCollapseSet_eq_toZFSet_type s, Ordinal.rank_toZFSet]
  exact Ordinal.type_lift_preimage r (equivShrink.{u} α).symm

end WellOrderCollapse

end ZFSet
