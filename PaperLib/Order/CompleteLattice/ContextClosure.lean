module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Order.Concept

/-!
# Context Closure Operators, Closed-Set Isomorphisms, and Dense Generating Maps

This module develops closure-operator characterizations and canonical representations of formal
concept lattices (`Concept α β r`, `extentClosure r`, and `intentClosure r`) on arbitrary binary
relations `r : α → β → Prop` across universe levels:

1. **Membership and closed-set characterizations**: explicit element-wise formulas for
   `extentClosure r` and `intentClosure r` (`Concept.mem_extentClosure_iff`,
   `Concept.mem_intentClosure_iff`) and identifications between `(extentClosure r).Closeds`,
   `Order.IsExtent r`, `(intentClosure r).Closeds`, and `Order.IsIntent r`
   (`Order.mem_closeds_extentClosure_iff`, `Order.mem_closeds_intentClosure_iff`,
   `Order.isClosed_extentClosure_iff_isExtent`, `Order.isClosed_intentClosure_iff_isIntent`).
2. **Three-way order isomorphism triangle**: canonical order isomorphisms among the three
   representations of a concept lattice:
   - `Concept.conceptOrderIsoExtentCloseds`: `Concept α β r ≃o (extentClosure r).Closeds`;
   - `Concept.conceptOrderIsoIntentClosedsDual`:
     `Concept α β r ≃o ((intentClosure r).Closeds)ᵒᵈ`;
   - `Order.extentClosedsOrderIsoIntentClosedsDual`:
     `(extentClosure r).Closeds ≃o ((intentClosure r).Closeds)ᵒᵈ`,
   together with triangle compatibility `Concept.conceptOrderIsoExtentCloseds_trans`.
3. **Join- and meet-density and the Basic Theorem of Formal Concept Analysis**: proves that every
   concept is the join of its object concepts `Concept.ofObject r a` (`Concept.eq_biSup_ofObject`)
   and the meet of its attribute concepts `Concept.ofAttribute r b`
   (`Concept.eq_biInf_ofAttribute`), that `Set.range (Concept.ofObject r)` is join-dense and
   `Set.range (Concept.ofAttribute r)` is meet-dense (`Concept.isSupDense_range_ofObject`,
   `Concept.isInfDense_range_ofAttribute`), and reconstructs any complete lattice `L` equipped with
   maps `f : α → L`, `g : β → L` having join-dense and meet-dense ranges as
   `L ≃o Concept α β (fun a b ↦ f a ≤ g b)` (`Concept.orderIsoOfDenseMaps`).
4. **Non-vacuity witnesses**: concrete instances verifying density and closed-set
   identifications on Boolean contexts.

## Main declarations

- `Concept.mem_extentClosure_iff`, `Concept.mem_intentClosure_iff`
- `Order.mem_closeds_extentClosure_iff`, `Order.mem_closeds_intentClosure_iff`,
  `Order.isClosed_extentClosure_iff_isExtent`, `Order.isClosed_intentClosure_iff_isIntent`
- `Order.extentClosedsOrderIsoIntentClosedsDual`,
  `Order.extentClosedsOrderIsoIntentClosedsDual_apply`,
  `Order.extentClosedsOrderIsoIntentClosedsDual_symm_apply`
- `Concept.conceptOrderIsoExtentCloseds`, `Concept.conceptOrderIsoExtentCloseds_apply`,
  `Concept.conceptOrderIsoExtentCloseds_symm_apply`
- `Concept.conceptOrderIsoIntentClosedsDual`, `Concept.conceptOrderIsoIntentClosedsDual_apply`,
  `Concept.conceptOrderIsoIntentClosedsDual_symm_apply`,
  `Concept.conceptOrderIsoExtentCloseds_trans`
- `Concept.eq_biSup_ofObject`, `Concept.eq_biInf_ofAttribute`,
  `Concept.isSupDense_range_ofObject`, `Concept.isInfDense_range_ofAttribute`
- `Concept.orderIsoOfDenseMaps`, `Concept.orderIsoOfDenseMaps_apply_extent`,
  `Concept.orderIsoOfDenseMaps_apply_intent`, `Concept.orderIsoOfDenseMaps_apply_left`,
  `Concept.orderIsoOfDenseMaps_apply_right`, `Concept.orderIsoOfDenseMaps_symm_apply`,
  `Concept.orderIsoOfDenseMaps_symm_apply_eq_sInf`

## References

* Tein van der Lugt, *An order-theoretic circuit syntax and characterisation of the concept
  lattice*, arXiv:2507.05428 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open OrderDual Set

/-! ### 1. Membership and closed sets of context closure operators -/

namespace Concept

section PolarMembership

variable {α β : Type*} (r : α → β → Prop)

/-- Element-wise membership in the extent closure of `s : Set α`: `a ∈ extentClosure r s` if
and only if `a` is `r`-related to every `b : β` that is `r`-related to all of `s`. -/
theorem mem_extentClosure_iff (s : Set α) (a : α) :
    a ∈ extentClosure r s ↔ ∀ b : β, (∀ ⦃x : α⦄, x ∈ s → r x b) → r a b := Iff.rfl

/-- Element-wise membership in the intent closure of `t : Set β`: `b ∈ intentClosure r t` if
and only if every `a : α` that is `r`-related to all of `t` is also `r`-related to `b`. -/
theorem mem_intentClosure_iff (t : Set β) (b : β) :
    b ∈ intentClosure r t ↔ ∀ a : α, (∀ ⦃y : β⦄, y ∈ t → r a y) → r a b := Iff.rfl

end PolarMembership

end Concept

namespace Order

section ClosedSets

variable {α β : Type*} (r : α → β → Prop)

/-- A set `s : Set α` is closed for `extentClosure r` if and only if
`lowerPolar r (upperPolar r s) = s`. -/
theorem mem_closeds_extentClosure_iff (s : Set α) :
    (extentClosure r).IsClosed s ↔ lowerPolar r (upperPolar r s) = s := Iff.rfl

/-- A set `t : Set β` is closed for `intentClosure r` if and only if
`upperPolar r (lowerPolar r t) = t`. -/
theorem mem_closeds_intentClosure_iff (t : Set β) :
    (intentClosure r).IsClosed t ↔ upperPolar r (lowerPolar r t) = t := Iff.rfl

/-- `s : Set α` is closed for `extentClosure r` if and only if `Order.IsExtent r s`. -/
theorem isClosed_extentClosure_iff_isExtent (s : Set α) :
    (extentClosure r).IsClosed s ↔ IsExtent r s :=
  isExtent_iff.symm

/-- `t : Set β` is closed for `intentClosure r` if and only if `Order.IsIntent r t`. -/
theorem isClosed_intentClosure_iff_isIntent (t : Set β) :
    (intentClosure r).IsClosed t ↔ IsIntent r t :=
  isIntent_iff.symm

/-! ### 2. Three-way order isomorphism among concept lattice representations -/

/-- Order isomorphism between `(extentClosure r).Closeds` (ordered by inclusion) and
`((intentClosure r).Closeds)ᵒᵈ` (ordered by reverse inclusion) induced by the polar pair
`(upperPolar r, lowerPolar r)`. -/
def extentClosedsOrderIsoIntentClosedsDual :
    (extentClosure r).Closeds ≃o ((intentClosure r).Closeds)ᵒᵈ where
  toFun s := OrderDual.toDual ⟨upperPolar r s.val, upperPolar_lowerPolar_upperPolar r s.val⟩
  invFun t :=
    ⟨lowerPolar r (OrderDual.ofDual t).val,
      lowerPolar_upperPolar_lowerPolar r (OrderDual.ofDual t).val⟩
  left_inv s := Subtype.ext s.property
  right_inv t := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (OrderDual.ofDual t).property
  map_rel_iff' {s₁ s₂} := by
    change upperPolar r s₂.val ⊆ upperPolar r s₁.val ↔ (s₁ : Set α) ⊆ s₂.val
    rw [subset_upperPolar_iff_subset_lowerPolar]
    have hs₂ : lowerPolar r (upperPolar r s₂.val) = s₂.val := s₂.property
    rw [hs₂]

@[simp, grind =]
theorem extentClosedsOrderIsoIntentClosedsDual_apply (s : (extentClosure r).Closeds) :
    OrderDual.ofDual (extentClosedsOrderIsoIntentClosedsDual r s) =
      ⟨upperPolar r s.val, upperPolar_lowerPolar_upperPolar r s.val⟩ := rfl

@[simp, grind =]
theorem extentClosedsOrderIsoIntentClosedsDual_symm_apply
    (t : ((intentClosure r).Closeds)ᵒᵈ) :
    (extentClosedsOrderIsoIntentClosedsDual r).symm t =
      ⟨lowerPolar r (OrderDual.ofDual t).val,
        lowerPolar_upperPolar_lowerPolar r (OrderDual.ofDual t).val⟩ := rfl

end ClosedSets

end Order

namespace Concept

section ThreeConceptLattices

variable {α β : Type*} (r : α → β → Prop)

/-- Canonical order isomorphism `Concept α β r ≃o (extentClosure r).Closeds` projecting each
concept to its extent. -/
def conceptOrderIsoExtentCloseds :
    Concept α β r ≃o (extentClosure r).Closeds where
  toFun c := ⟨c.extent, c.isExtent_extent.eq⟩
  invFun s := Concept.ofIsExtent r s.val (Order.isExtent_iff.2 s.property)
  left_inv _ := Concept.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem conceptOrderIsoExtentCloseds_apply (c : Concept α β r) :
    (conceptOrderIsoExtentCloseds r c : Set α) = c.extent := rfl

@[simp, grind =]
theorem conceptOrderIsoExtentCloseds_symm_apply (s : (extentClosure r).Closeds) :
    (conceptOrderIsoExtentCloseds r).symm s =
      Concept.ofIsExtent r s.val (Order.isExtent_iff.2 s.property) := rfl

/-- Canonical order isomorphism `Concept α β r ≃o ((intentClosure r).Closeds)ᵒᵈ` projecting each
concept to its intent in the dual order. -/
def conceptOrderIsoIntentClosedsDual :
    Concept α β r ≃o ((intentClosure r).Closeds)ᵒᵈ where
  toFun c := OrderDual.toDual ⟨c.intent, c.isIntent_intent.eq⟩
  invFun t :=
    Concept.ofIsIntent r (OrderDual.ofDual t).val (Order.isIntent_iff.2
      (OrderDual.ofDual t).property)
  left_inv _ := Concept.ext' rfl
  right_inv _ := rfl
  map_rel_iff' {c₁ c₂} := by
    change c₂.intent ⊆ c₁.intent ↔ c₁ ≤ c₂
    exact Concept.intent_subset_intent_iff

@[simp, grind =]
theorem conceptOrderIsoIntentClosedsDual_apply (c : Concept α β r) :
    ((OrderDual.ofDual (conceptOrderIsoIntentClosedsDual r c) :
      (intentClosure r).Closeds) : Set β) = c.intent := rfl

@[simp, grind =]
theorem conceptOrderIsoIntentClosedsDual_symm_apply (t : ((intentClosure r).Closeds)ᵒᵈ) :
    (conceptOrderIsoIntentClosedsDual r).symm t =
      Concept.ofIsIntent r (OrderDual.ofDual t).val
        (Order.isIntent_iff.2 (OrderDual.ofDual t).property) := rfl

/-- Compatibility of the three concept lattice representations: composing
`Concept.conceptOrderIsoExtentCloseds r` with `Order.extentClosedsOrderIsoIntentClosedsDual r`
equals `Concept.conceptOrderIsoIntentClosedsDual r`. -/
theorem conceptOrderIsoExtentCloseds_trans :
    (conceptOrderIsoExtentCloseds r).trans (Order.extentClosedsOrderIsoIntentClosedsDual r) =
      conceptOrderIsoIntentClosedsDual r := by
  refine RelIso.ext fun c ↦ ?_
  apply OrderDual.ofDual.injective
  exact Subtype.ext c.upperPolar_extent

end ThreeConceptLattices

/-! ### 3. Join- and meet-density of object and attribute concepts -/

section JoinMeetDensity

variable {α β : Type*} {r : α → β → Prop}

/-- Every concept `c : Concept α β r` is the join of the object concepts `ofObject r a` for
`a ∈ c.extent`. -/
theorem eq_biSup_ofObject (c : Concept α β r) :
    c = ⨆ a ∈ c.extent, ofObject r a := by
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ofObjects_le_iff.2 (singleton_subset_iff.2 ha))
  rw [← extent_subset_extent_iff]
  intro a ha
  exact ((ofObjects_le_iff (r := r)).1
    (le_iSup (fun x ↦ ⨆ (_ : x ∈ c.extent), ofObject r x) a |>.trans'
      (le_iSup (fun (_ : a ∈ c.extent) ↦ ofObject r a) ha))) rfl

/-- Every concept `c : Concept α β r` is the meet of the attribute concepts `ofAttribute r b` for
`b ∈ c.intent`. -/
theorem eq_biInf_ofAttribute (c : Concept α β r) :
    c = ⨅ b ∈ c.intent, ofAttribute r b := by
  refine le_antisymm (le_iInf₂ fun b hb ↦ le_ofAttributes_iff.2 (singleton_subset_iff.2 hb)) ?_
  rw [← intent_subset_intent_iff]
  intro b hb
  exact ((le_ofAttributes_iff (r := r)).1
    ((iInf_le (fun y ↦ ⨅ (_ : y ∈ c.intent), ofAttribute r y) b).trans
      (iInf_le (fun (_ : b ∈ c.intent) ↦ ofAttribute r b) hb))) rfl

/-- The set of all object concepts `Set.range (Concept.ofObject r)` is join-dense in
`Concept α β r`. -/
theorem isSupDense_range_ofObject (r : α → β → Prop) :
    IsSupDense (Set.range (ofObject r)) := by
  refine (isSupDense_iff_eq_sSup).2 fun c ↦ ?_
  refine le_antisymm ?_ (sSup_le fun d hd ↦ hd.2)
  calc
    c = ⨆ a ∈ c.extent, ofObject r a := eq_biSup_ofObject c
    _ ≤ sSup {d : Concept α β r | d ∈ Set.range (ofObject r) ∧ d ≤ c} := by
      refine iSup₂_le fun a ha ↦ le_sSup ?_
      exact ⟨⟨a, rfl⟩, ofObjects_le_iff.2 (singleton_subset_iff.2 ha)⟩

/-- The set of all attribute concepts `Set.range (Concept.ofAttribute r)` is meet-dense in
`Concept α β r`. -/
theorem isInfDense_range_ofAttribute (r : α → β → Prop) :
    IsInfDense (Set.range (ofAttribute r)) := by
  refine (isInfDense_iff_eq_sInf).2 fun c ↦ ?_
  refine le_antisymm (le_sInf fun d hd ↦ hd.2) ?_
  calc
    sInf {d : Concept α β r | d ∈ Set.range (ofAttribute r) ∧ c ≤ d}
        ≤ ⨅ b ∈ c.intent, ofAttribute r b := by
      refine le_iInf₂ fun b hb ↦ sInf_le ?_
      exact ⟨⟨b, rfl⟩, le_ofAttributes_iff.2 (singleton_subset_iff.2 hb)⟩
    _ = c := (eq_biInf_ofAttribute c).symm

end JoinMeetDensity

/-! ### 4. Reconstruction from join-dense and meet-dense generating maps -/

section DenseGeneratingMaps

variable {L α β : Type*} [CompleteLattice L] (f : α → L) (g : β → L)

/-- **Basic Theorem of Formal Concept Analysis (generating-map form)**: given a complete lattice `L`
and maps `f : α → L`, `g : β → L` whose ranges are join-dense and meet-dense in `L`, `L` is
canonically order-isomorphic to `Concept α β (fun a b ↦ f a ≤ g b)`, sending `f a` to
`Concept.ofObject _ a` and `g b` to `Concept.ofAttribute _ b`. -/
def orderIsoOfDenseMaps (hf : IsSupDense (Set.range f)) (hg : IsInfDense (Set.range g)) :
    L ≃o Concept α β (fun a b ↦ f a ≤ g b) where
  toFun z :=
    { extent := {a : α | f a ≤ z}
      intent := {b : β | z ≤ g b}
      upperPolar_extent := by
        ext b
        simp only [mem_upperPolar_iff, mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h a ha ↦ ha.trans h⟩
        rw [hf.eq_sSup z]
        refine sSup_le ?_
        rintro x ⟨⟨a, rfl⟩, hfz⟩
        exact h hfz
      lowerPolar_intent := by
        ext a
        simp only [mem_lowerPolar_iff, mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h b hb ↦ h.trans hb⟩
        rw [hg.eq_sInf z]
        refine le_sInf ?_
        rintro y ⟨⟨b, rfl⟩, hzg⟩
        exact h hzg }
  invFun c := ⨆ a ∈ c.extent, f a
  left_inv z := by
    change (⨆ a ∈ {a : α | f a ≤ z}, f a) = z
    have hEq : (⨆ a ∈ {a : α | f a ≤ z}, f a) = sSup {x ∈ Set.range f | x ≤ z} := by
      refine le_antisymm (iSup₂_le fun a ha ↦ le_sSup ⟨⟨a, rfl⟩, ha⟩) (sSup_le ?_)
      rintro x ⟨⟨a, rfl⟩, ha⟩
      exact (le_iSup (fun x ↦ ⨆ (_ : f x ≤ z), f x) a).trans' (le_iSup (fun (_ : f a ≤ z) ↦ f a) ha)
    rw [hEq, ← hf.eq_sSup z]
  right_inv c := by
    apply Concept.ext
    ext a
    change f a ≤ (⨆ x ∈ c.extent, f x) ↔ a ∈ c.extent
    refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
    · have hEq : (⨆ a ∈ c.extent, f a) = ⨅ b ∈ c.intent, g b := by
        refine le_antisymm (iSup₂_le fun a' ha' ↦ le_iInf₂ fun b hb ↦ c.rel_extent_intent ha' hb) ?_
        refine hg.le_iff.2 ?_
        rintro y ⟨b, rfl⟩ hbound
        have hbc : b ∈ c.intent := by
          rw [← c.upperPolar_extent]
          intro a' ha'
          exact ((le_iSup (fun x ↦ ⨆ (_ : x ∈ c.extent), f x) a').trans'
            (le_iSup (fun (_ : a' ∈ c.extent) ↦ f a') ha')).trans hbound
        exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ c.intent), g y) b).trans
          (iInf_le (fun (_ : b ∈ c.intent) ↦ g b) hbc)
      rw [hEq] at h
      rw [← c.lowerPolar_intent]
      intro b hb
      exact h.trans ((iInf_le (fun y ↦ ⨅ (_ : y ∈ c.intent), g y) b).trans
        (iInf_le (fun (_ : b ∈ c.intent) ↦ g b) hb))
    · exact (le_iSup (fun x ↦ ⨆ (_ : x ∈ c.extent), f x) a).trans'
        (le_iSup (fun (_ : a ∈ c.extent) ↦ f a) ha)
  map_rel_iff' {z₁ z₂} := by
    change {a : α | f a ≤ z₁} ⊆ {a : α | f a ≤ z₂} ↔ z₁ ≤ z₂
    refine ⟨fun h ↦ hf.le_iff.2 ?_, fun hz a ha ↦ ha.trans hz⟩
    rintro x ⟨a, rfl⟩ haz
    exact h haz

@[simp, grind =]
theorem orderIsoOfDenseMaps_apply_extent (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (z : L) :
    (orderIsoOfDenseMaps f g hf hg z).extent = {a : α | f a ≤ z} := rfl

@[simp, grind =]
theorem orderIsoOfDenseMaps_apply_intent (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (z : L) :
    (orderIsoOfDenseMaps f g hf hg z).intent = {b : β | z ≤ g b} := rfl

/-- `Concept.orderIsoOfDenseMaps` sends every generator `f a` to the object concept
`Concept.ofObject (fun x y ↦ f x ≤ g y) a`. -/
theorem orderIsoOfDenseMaps_apply_left (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (a : α) :
    orderIsoOfDenseMaps f g hf hg (f a) = ofObject (fun x y ↦ f x ≤ g y) a := by
  apply Concept.ext'
  ext b
  simp [orderIsoOfDenseMaps_apply_intent, mem_upperPolar_singleton]

/-- `Concept.orderIsoOfDenseMaps` sends every generator `g b` to the attribute concept
`Concept.ofAttribute (fun x y ↦ f x ≤ g y) b`. -/
theorem orderIsoOfDenseMaps_apply_right (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (b : β) :
    orderIsoOfDenseMaps f g hf hg (g b) = ofAttribute (fun x y ↦ f x ≤ g y) b := by
  apply Concept.ext
  ext a
  simp [orderIsoOfDenseMaps_apply_extent, mem_lowerPolar_singleton]

@[simp, grind =]
theorem orderIsoOfDenseMaps_symm_apply (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (c : Concept α β (fun a b ↦ f a ≤ g b)) :
    (orderIsoOfDenseMaps f g hf hg).symm c = ⨆ a ∈ c.extent, f a := rfl

/-- The inverse of `Concept.orderIsoOfDenseMaps` also equals the infimum `⨅ b ∈ c.intent, g b`. -/
theorem orderIsoOfDenseMaps_symm_apply_eq_sInf (hf : IsSupDense (Set.range f))
    (hg : IsInfDense (Set.range g)) (c : Concept α β (fun a b ↦ f a ≤ g b)) :
    (orderIsoOfDenseMaps f g hf hg).symm c = ⨅ b ∈ c.intent, g b := by
  rw [orderIsoOfDenseMaps_symm_apply]
  refine le_antisymm (iSup₂_le fun a ha ↦ le_iInf₂ fun b hb ↦ c.rel_extent_intent ha hb) ?_
  refine hg.le_iff.2 ?_
  rintro y ⟨b, rfl⟩ hbound
  have hbc : b ∈ c.intent := by
    rw [← c.upperPolar_extent]
    intro a ha
    exact ((le_iSup (fun x ↦ ⨆ (_ : x ∈ c.extent), f x) a).trans'
      (le_iSup (fun (_ : a ∈ c.extent) ↦ f a) ha)).trans hbound
  exact (iInf_le (fun y ↦ ⨅ (_ : y ∈ c.intent), g y) b).trans
    (iInf_le (fun (_ : b ∈ c.intent) ↦ g b) hbc)

end DenseGeneratingMaps

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: the range of `Concept.ofObject (fun x y : Bool ↦ x ≤ y)` is join-dense
in `Concept Bool Bool (· ≤ ·)`. -/
theorem isSupDense_range_ofObject_bool :
    IsSupDense (Set.range (Concept.ofObject (fun x y : Bool ↦ x ≤ y))) :=
  Concept.isSupDense_range_ofObject _

/-- Non-vacuity witness: the range of `Concept.ofAttribute (fun x y : Bool ↦ x ≤ y)` is meet-dense
in `Concept Bool Bool (· ≤ ·)`. -/
theorem isInfDense_range_ofAttribute_bool :
    IsInfDense (Set.range (Concept.ofAttribute (fun x y : Bool ↦ x ≤ y))) :=
  Concept.isInfDense_range_ofAttribute _

end Witnesses

end Concept

namespace Order

/-- Concrete closed-set witness: `{false}` is a closed extent of `(Bool, Bool, ≤)` while
`{true}` is not a closed extent. -/
theorem mem_closeds_extentClosure_le_bool :
    (extentClosure (fun x y : Bool ↦ x ≤ y)).IsClosed ({false} : Set Bool) ∧
      ¬ (extentClosure (fun x y : Bool ↦ x ≤ y)).IsClosed ({true} : Set Bool) := by
  refine ⟨?_, ?_⟩
  · ext x
    cases x <;> simp [upperPolar, lowerPolar]
  · intro h
    have hmem : false ∈ lowerPolar (fun x y : Bool ↦ x ≤ y)
        (upperPolar (fun x y : Bool ↦ x ≤ y) {true}) := by
      intro y hy
      cases y
      · have hle : true ≤ false := hy (Set.mem_singleton true)
        exact absurd hle (by decide)
      · exact Bool.false_le _
    change lowerPolar (fun x y : Bool ↦ x ≤ y)
        (upperPolar (fun x y : Bool ↦ x ≤ y) {true}) = {true} at h
    rw [h] at hmem
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 hmem)

end Order
