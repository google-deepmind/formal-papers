module

public import PaperLib.Order.Lattice.Trellis.Basic

/-!
# Transitive, Associative, and Distributive Elements in Trellises

Elementwise counterparts of transitivity, associativity, and distributivity in pseudo-ordered sets
(**psosets**) and **trellises** (Skala 1971, 1972; Fried and Grätzer 1973), together with
reachability collapse, singleton-cycle collapse, monotonicity, the equivalence of meet- and
join-distributivity, sharpness counterexamples, and Skala's `Ass = tr` theorem on modular trellises
and pseudo-chains.

## Main declarations

- **Transitive elements in psosets**: `PaperLib.Order.Psoset.IsRightTransitive`,
  `PaperLib.Order.Psoset.IsLeftTransitive`, `PaperLib.Order.Psoset.IsMiddleTransitive`,
  `PaperLib.Order.Psoset.IsTransitiveElem`, `PaperLib.Order.Psoset.rightTransitiveSet`,
  `PaperLib.Order.Psoset.leftTransitiveSet`, `PaperLib.Order.Psoset.middleTransitiveSet`,
  `PaperLib.Order.Psoset.transitiveSet`, `PaperLib.Order.Psoset.IsRightTransitive.le_of_reach`,
  `PaperLib.Order.Psoset.IsLeftTransitive.le_of_reach`,
  `PaperLib.Order.Psoset.IsCycle.eq_singleton_of_right_or_left`,
  `PaperLib.Order.Psoset.IsCoatom.isRightTransitive`.
- **Associative and distributive elements in trellises**: `PaperLib.Order.IsMeetAssocTriple`,
  `PaperLib.Order.IsJoinAssocTriple`, `PaperLib.Order.IsMeetDistribTriple`,
  `PaperLib.Order.IsJoinDistribTriple`, `PaperLib.Order.IsMeetAssocElem`,
  `PaperLib.Order.IsJoinAssocElem`, `PaperLib.Order.IsAssocElem`,
  `PaperLib.Order.IsMeetDistribElem`, `PaperLib.Order.IsJoinDistribElem`,
  `PaperLib.Order.IsDistribElem`, `PaperLib.Order.IsDistributiveTrellis`,
  `PaperLib.Order.meetAssocSet`, `PaperLib.Order.joinAssocSet`, `PaperLib.Order.assocSet`,
  `PaperLib.Order.distribSet`, `PaperLib.Order.BoundedPsoset.subtypeBot`,
  `PaperLib.Order.BoundedPsoset.subtypeTop`, `PaperLib.Order.BoundedPsoset.subtype`.
- **Hierarchy, distributivity equivalence & counterexamples**:
  `PaperLib.Order.IsMeetAssocElem.isTransitiveElem`,
  `PaperLib.Order.IsJoinAssocElem.isTransitiveElem`,
  `PaperLib.Order.isMeetDistribElem_iff_isJoinDistribElem`,
  `PaperLib.Order.IsDistribElem.isAssocElem`, `PaperLib.Order.IsDistributiveTrellis.trans`,
  `PaperLib.Order.IsDistributiveTrellis.toDistribLattice`, `PaperLib.Order.SixTrellis`,
  `PaperLib.Order.DiamondTrellis`.
- **Coincidence of associative and transitive elements (`Ass = tr`)**:
  `PaperLib.Order.IsModularTrellis.isAssocElem_iff_isTransitiveElem`,
  `PaperLib.Order.Psoset.IsPseudoChainType.isAssocElem_iff_isTransitiveElem`.

## References

- H. Skala, *Trellis theory*, Algebra Universalis 1 (1971), 218–233, `doi:10.1007/bf02944982`.
- H. L. Skala, *Trellis theory*, Mem. Amer. Math. Soc. 121 (1972), `doi:10.1090/memo/0121`.
- E. Fried and G. Grätzer, *Some examples of weakly associative lattices*, Colloq. Math. 27
  (1973), 215–221, `doi:10.4064/cm-27-2-215-221`.
* Lemnaouar Zedam, Bernard De Baets, *Triangular norms on bounded trellises*, arXiv:2212.02655
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Order

/-! ### 1. Transitive Elements in Psosets -/

namespace Psoset

private lemma reflTransGen_swap {β : Type*} {r : β → β → Prop} {u v : β}
    (h : Relation.ReflTransGen (fun x y ↦ r y x) u v) : Relation.ReflTransGen r v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep).trans ih

section ElemPredicates
variable {α : Type*} [LE α] {a : α}

/-- An element `a` of a psoset is **right-transitive** if `a ≤ x` and `x ≤ y` imply `a ≤ y`. -/
@[expose] def IsRightTransitive (a : α) : Prop := ∀ ⦃x y : α⦄, a ≤ x → x ≤ y → a ≤ y

lemma isRightTransitive_iff : IsRightTransitive a ↔ ∀ ⦃x y : α⦄, a ≤ x → x ≤ y → a ≤ y := Iff.rfl

/-- An element `a` of a psoset is **left-transitive** if `x ≤ y` and `y ≤ a` imply `x ≤ a`. -/
@[expose] def IsLeftTransitive (a : α) : Prop := ∀ ⦃x y : α⦄, x ≤ y → y ≤ a → x ≤ a

lemma isLeftTransitive_iff : IsLeftTransitive a ↔ ∀ ⦃x y : α⦄, x ≤ y → y ≤ a → x ≤ a := Iff.rfl

/-- An element `a` of a psoset is **middle-transitive** if `x ≤ a` and `a ≤ y` imply `x ≤ y`. -/
@[expose] def IsMiddleTransitive (a : α) : Prop := ∀ ⦃x y : α⦄, x ≤ a → a ≤ y → x ≤ y

lemma isMiddleTransitive_iff : IsMiddleTransitive a ↔ ∀ ⦃x y : α⦄, x ≤ a → a ≤ y → x ≤ y := Iff.rfl

/-- An element `a` of a psoset is **transitive** if it is right-, left-, and middle-transitive. -/
@[expose] def IsTransitiveElem (a : α) : Prop :=
  IsRightTransitive a ∧ IsLeftTransitive a ∧ IsMiddleTransitive a

lemma isTransitiveElem_iff :
    IsTransitiveElem a ↔ IsRightTransitive a ∧ IsLeftTransitive a ∧ IsMiddleTransitive a := Iff.rfl

lemma IsTransitiveElem.isRightTransitive (ha : IsTransitiveElem a) : IsRightTransitive a := ha.1

lemma IsTransitiveElem.isLeftTransitive (ha : IsTransitiveElem a) : IsLeftTransitive a := ha.2.1

lemma IsTransitiveElem.isMiddleTransitive (ha : IsTransitiveElem a) : IsMiddleTransitive a := ha.2.2
end ElemPredicates

/-- The set `X^{\mathrm{rtr}}` of right-transitive elements of a psoset `α`. -/
@[expose] def rightTransitiveSet (α : Type*) [LE α] : Set α := {a | IsRightTransitive a}

lemma rightTransitiveSet_def (α : Type*) [LE α] :
    rightTransitiveSet α = {a | IsRightTransitive a} := rfl

/-- The set `X^{\mathrm{ltr}}` of left-transitive elements of a psoset `α`. -/
@[expose] def leftTransitiveSet (α : Type*) [LE α] : Set α := {a | IsLeftTransitive a}

lemma leftTransitiveSet_def (α : Type*) [LE α] :
    leftTransitiveSet α = {a | IsLeftTransitive a} := rfl

/-- The set `X^{\mathrm{mtr}}` of middle-transitive elements of a psoset `α`. -/
@[expose] def middleTransitiveSet (α : Type*) [LE α] : Set α := {a | IsMiddleTransitive a}

lemma middleTransitiveSet_def (α : Type*) [LE α] :
    middleTransitiveSet α = {a | IsMiddleTransitive a} := rfl

/-- The set `X^{\mathrm{tr}}` of transitive elements of a psoset `α`. -/
@[expose] def transitiveSet (α : Type*) [LE α] : Set α := {a | IsTransitiveElem a}

lemma transitiveSet_def (α : Type*) [LE α] : transitiveSet α = {a | IsTransitiveElem a} := rfl

lemma transitiveSet_eq_inter (α : Type*) [LE α] :
    transitiveSet α = rightTransitiveSet α ∩ (leftTransitiveSet α ∩ middleTransitiveSet α) := rfl

section ReachAndDual
variable {α : Type*} [LE α] {s : Set α} {a b : α}

@[simp, grind =] lemma mem_rightTransitiveSet :
    a ∈ rightTransitiveSet α ↔ IsRightTransitive a := Iff.rfl

@[simp, grind =] lemma mem_leftTransitiveSet :
    a ∈ leftTransitiveSet α ↔ IsLeftTransitive a := Iff.rfl

@[simp, grind =] lemma mem_middleTransitiveSet :
    a ∈ middleTransitiveSet α ↔ IsMiddleTransitive a := Iff.rfl

@[simp, grind =] lemma mem_transitiveSet : a ∈ transitiveSet α ↔ IsTransitiveElem a := Iff.rfl

@[simp] lemma isRightTransitive_toDual_iff :
    IsRightTransitive (OrderDual.toDual a) ↔ IsLeftTransitive a :=
  ⟨fun h _ _ hxy hya ↦ h hya hxy, fun h _ _ hay hyx ↦ h hyx hay⟩

@[simp] lemma isLeftTransitive_toDual_iff :
    IsLeftTransitive (OrderDual.toDual a) ↔ IsRightTransitive a :=
  ⟨fun h _ _ hax hxy ↦ h hxy hax, fun h _ _ hyx hax ↦ h hax hyx⟩

@[simp] lemma isMiddleTransitive_toDual_iff :
    IsMiddleTransitive (OrderDual.toDual a) ↔ IsMiddleTransitive a :=
  ⟨fun h _ _ hxa hay ↦ h hay hxa, fun h _ _ hay hxa ↦ h hxa hay⟩

@[simp] lemma isTransitiveElem_toDual_iff :
    IsTransitiveElem (OrderDual.toDual a) ↔ IsTransitiveElem a := by
  simp only [IsTransitiveElem, isRightTransitive_toDual_iff, isLeftTransitive_toDual_iff,
    isMiddleTransitive_toDual_iff]; tauto

@[simp] lemma reach_toDual_iff : Reach (OrderDual.toDual a) (OrderDual.toDual b) ↔ Reach b a :=
  ⟨reflTransGen_swap, reflTransGen_swap⟩

@[simp] lemma reachIn_preimage_ofDual_iff :
    ReachIn (OrderDual.ofDual ⁻¹' s) (OrderDual.toDual a) (OrderDual.toDual b) ↔ ReachIn s b a :=
  ⟨fun h ↦ Relation.ReflTransGen.mono (fun _ _ ⟨hy, hx, hxy⟩ ↦ ⟨hx, hy, hxy⟩) b a
      (reflTransGen_swap (r := fun u v ↦ v ∈ s ∧ u ∈ s ∧ u ≤ v) h),
   fun h ↦ Relation.ReflTransGen.mono (fun _ _ ⟨hy, hx, hxy⟩ ↦ ⟨hx, hy, hxy⟩) a b
      (reflTransGen_swap (r := fun u v ↦ v ∈ s ∧ u ∈ s ∧ v ≤ u) h)⟩

lemma isCycle_preimage_ofDual_iff : IsCycle (OrderDual.ofDual ⁻¹' s) ↔ IsCycle s := by
  refine ⟨fun hs u hu v hv ↦ ?_, fun hs u hu v hv ↦ ?_⟩
  · have h := hs (OrderDual.toDual u) hu (OrderDual.toDual v) hv
    rwa [reachIn_preimage_ofDual_iff, reachIn_preimage_ofDual_iff, and_comm] at h
  · change ReachIn (OrderDual.ofDual ⁻¹' s) (OrderDual.toDual (OrderDual.ofDual u))
        (OrderDual.toDual (OrderDual.ofDual v)) ∧
      ReachIn (OrderDual.ofDual ⁻¹' s) (OrderDual.toDual (OrderDual.ofDual v))
        (OrderDual.toDual (OrderDual.ofDual u))
    rw [reachIn_preimage_ofDual_iff, reachIn_preimage_ofDual_iff, and_comm]
    exact hs (OrderDual.ofDual u) hu (OrderDual.ofDual v) hv

lemma isPseudoChainType_orderDual_iff :
    IsPseudoChainType (OrderDual α) ↔ IsPseudoChainType α := by
  simp only [isPseudoChainType_iff]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [reach_toDual_iff] using h (OrderDual.toDual v) (OrderDual.toDual u)
  · change Reach (OrderDual.toDual (OrderDual.ofDual u)) (OrderDual.toDual (OrderDual.ofDual v)) ∨
      Reach (OrderDual.toDual (OrderDual.ofDual v)) (OrderDual.toDual (OrderDual.ofDual u))
    simpa only [reach_toDual_iff] using h (OrderDual.ofDual v) (OrderDual.ofDual u)
end ReachAndDual

section ReachAndCycles
variable {α : Type*} [LE α] [LT α] [Psoset α] {s : Set α} {a b x : α}

/-- Reachability from a right-transitive element collapses to a single `≤` step. -/
theorem IsRightTransitive.le_of_reach (ha : IsRightTransitive a) (h : Reach a x) : a ≤ x := by
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact ha ih hstep

/-- For a right-transitive element `a`, `Reach a x` is equivalent to `a ≤ x`. -/
theorem IsRightTransitive.reach_iff_le (ha : IsRightTransitive a) : Reach a x ↔ a ≤ x :=
  ⟨ha.le_of_reach, Reach.single⟩

/-- For a right-transitive `a ∈ s` and `x ∈ s`, `ReachIn s a x` is equivalent to `a ≤ x`. -/
theorem IsRightTransitive.reachIn_iff_le (ha : IsRightTransitive a) (has : a ∈ s) (hxs : x ∈ s) :
    ReachIn s a x ↔ a ≤ x := ⟨fun h ↦ ha.le_of_reach h.reach, ReachIn.single has hxs⟩

/-- Reachability into a left-transitive element collapses to a single `≤` step. -/
theorem IsLeftTransitive.le_of_reach (ha : IsLeftTransitive a) (h : Reach x a) : x ≤ a :=
  (isRightTransitive_toDual_iff.mpr ha).le_of_reach (reach_toDual_iff.mpr h)

lemma IsLeftTransitive.reach_iff_le (ha : IsLeftTransitive a) : Reach x a ↔ x ≤ a :=
  ⟨ha.le_of_reach, Reach.single⟩

lemma IsLeftTransitive.reachIn_iff_le (ha : IsLeftTransitive a) (hxs : x ∈ s) (has : a ∈ s) :
    ReachIn s x a ↔ x ≤ a := ⟨fun h ↦ ha.le_of_reach h.reach, ReachIn.single hxs has⟩

/-- Every cycle in a psoset containing a right-transitive element is a singleton. -/
theorem IsCycle.eq_singleton_of_isRightTransitive (hs : IsCycle s) (has : a ∈ s)
    (ha : IsRightTransitive a) : s = {a} := by
  ext u; rw [Set.mem_singleton_iff]
  refine ⟨fun hus ↦ ?_, fun h ↦ h ▸ has⟩
  have hrec : ∀ {v : α}, ReachIn s v a → v ∈ s → v = a := by
    intro v hva
    induction hva using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ ↦ rfl
    | head hstep _ ih =>
      exact fun hvs ↦ Psoset.le_antisymm _ a (ih hstep.2.1 ▸ hstep.2.2)
        (ha.le_of_reach (hs a has _ hvs).1.reach)
  exact hrec (hs u hus a has).1 hus

/-- Every cycle in a psoset containing a left-transitive element is a singleton. -/
theorem IsCycle.eq_singleton_of_isLeftTransitive (hs : IsCycle s) (has : a ∈ s)
    (ha : IsLeftTransitive a) : s = {a} := by
  have hdual := (isCycle_preimage_ofDual_iff.mpr hs).eq_singleton_of_isRightTransitive
    (a := OrderDual.toDual a) has (isRightTransitive_toDual_iff.mpr ha)
  ext u; simpa using Set.ext_iff.mp hdual (OrderDual.toDual u)

/-- Every cycle in a psoset containing a right- or left-transitive element is a singleton. -/
theorem IsCycle.eq_singleton_of_right_or_left (hs : IsCycle s) (has : a ∈ s)
    (ha : IsRightTransitive a ∨ IsLeftTransitive a) : s = {a} :=
  ha.elim (hs.eq_singleton_of_isRightTransitive has) (hs.eq_singleton_of_isLeftTransitive has)
end ReachAndCycles

section BoundedLE
variable {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α]

@[simp] lemma isRightTransitive_bot : IsRightTransitive (⊥ : α) :=
  fun _ _ _ _ ↦ BoundedPsoset.bot_le _

@[simp] lemma isLeftTransitive_top : IsLeftTransitive (⊤ : α) :=
  fun _ _ _ _ ↦ BoundedPsoset.le_top _

lemma bot_mem_rightTransitiveSet : (⊥ : α) ∈ rightTransitiveSet α := isRightTransitive_bot

lemma top_mem_leftTransitiveSet : (⊤ : α) ∈ leftTransitiveSet α := isLeftTransitive_top

lemma isLUB_empty : IsLUB (∅ : Set α) (⊥ : α) :=
  ⟨fun _ h ↦ h.elim, fun b _ ↦ BoundedPsoset.bot_le b⟩

lemma isGLB_empty : IsGLB (∅ : Set α) (⊤ : α) :=
  ⟨fun _ h ↦ h.elim, fun b _ ↦ BoundedPsoset.le_top b⟩
end BoundedLE

section BoundedAndCoatoms
variable {α : Type*} [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α] {a : α}

/-- Every coatom of a bounded psoset is right-transitive. -/
theorem IsCoatom.isRightTransitive (ha : IsCoatom a) : IsRightTransitive a := fun x _ hax hxy ↦ by
  by_cases hxa : x = a
  · exact hxa ▸ hxy
  · have hxtop : x = ⊤ := ((isCoatom_iff a).mp ha).2 x (lt_of_le_of_ne hax (Ne.symm hxa))
    exact BoundedPsoset.top_le_iff.mp (hxtop ▸ hxy) ▸ BoundedPsoset.le_top a

@[simp] lemma isLeftTransitive_bot : IsLeftTransitive (⊥ : α) :=
  fun _ _ hxy hyb ↦ BoundedPsoset.le_bot_iff.mp hyb ▸ hxy

@[simp] lemma isMiddleTransitive_bot : IsMiddleTransitive (⊥ : α) :=
  fun _ _ hxb _ ↦ BoundedPsoset.le_bot_iff.mp hxb ▸ BoundedPsoset.bot_le _

@[simp] lemma isTransitiveElem_bot : IsTransitiveElem (⊥ : α) :=
  ⟨isRightTransitive_bot, isLeftTransitive_bot, isMiddleTransitive_bot⟩

@[simp] lemma isRightTransitive_top : IsRightTransitive (⊤ : α) :=
  fun _ _ htx hxy ↦ BoundedPsoset.top_le_iff.mp htx ▸ hxy

@[simp] lemma isMiddleTransitive_top : IsMiddleTransitive (⊤ : α) :=
  fun _ _ _ hty ↦ BoundedPsoset.top_le_iff.mp hty ▸ BoundedPsoset.le_top _

@[simp] lemma isTransitiveElem_top : IsTransitiveElem (⊤ : α) :=
  ⟨isRightTransitive_top, isLeftTransitive_top, isMiddleTransitive_top⟩

lemma bot_mem_leftTransitiveSet : (⊥ : α) ∈ leftTransitiveSet α := isLeftTransitive_bot

lemma bot_mem_middleTransitiveSet : (⊥ : α) ∈ middleTransitiveSet α := isMiddleTransitive_bot

lemma bot_mem_transitiveSet : (⊥ : α) ∈ transitiveSet α := isTransitiveElem_bot

lemma top_mem_rightTransitiveSet : (⊤ : α) ∈ rightTransitiveSet α := isRightTransitive_top

lemma top_mem_middleTransitiveSet : (⊤ : α) ∈ middleTransitiveSet α := isMiddleTransitive_top

lemma top_mem_transitiveSet : (⊤ : α) ∈ transitiveSet α := isTransitiveElem_top
end BoundedAndCoatoms

/-- If `a` is right-transitive and `a ≤ x`, then `a ⊔ y ≤ x ⊔ y` in a join-semitrellis. -/
theorem IsRightTransitive.sup_le_sup_right {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]
    {a x : α} (ha : IsRightTransitive a) (hax : a ≤ x) (y : α) : a ⊔ y ≤ x ⊔ y :=
  JoinSemiTrellis.sup_le a y (x ⊔ y)
    (ha hax (JoinSemiTrellis.le_sup_left x y)) (JoinSemiTrellis.le_sup_right x y)

lemma IsRightTransitive.sup_le_sup_left {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]
    {a x : α} (ha : IsRightTransitive a) (hax : a ≤ x) (y : α) : y ⊔ a ≤ y ⊔ x := by
  rw [JoinSemiTrellis.sup_comm y a, JoinSemiTrellis.sup_comm y x]; exact ha.sup_le_sup_right hax y

/-- If `a` is left-transitive and `x ≤ a`, then `x ⊓ y ≤ a ⊓ y` in a meet-semitrellis. -/
theorem IsLeftTransitive.inf_le_inf_right {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    {a x : α} (ha : IsLeftTransitive a) (hxa : x ≤ a) (y : α) : x ⊓ y ≤ a ⊓ y :=
  (isRightTransitive_toDual_iff.mpr ha).sup_le_sup_right hxa (OrderDual.toDual y)

lemma IsLeftTransitive.inf_le_inf_left {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    {a x : α} (ha : IsLeftTransitive a) (hxa : x ≤ a) (y : α) : y ⊓ x ≤ y ⊓ a := by
  rw [MeetSemiTrellis.inf_comm y x, MeetSemiTrellis.inf_comm y a]; exact ha.inf_le_inf_right hxa y

/-- Equivalence of `IsTrans α (· ≤ ·)` in a psoset with each special transitive set equaling
`Set.univ`. -/
theorem specialSet_univ_tfae (α : Type*) [LE α] :
    List.TFAE [IsTrans α (· ≤ ·), rightTransitiveSet α = Set.univ, leftTransitiveSet α = Set.univ,
      middleTransitiveSet α = Set.univ, transitiveSet α = Set.univ] := by
  tfae_have 1 → 5 := fun h ↦ Set.eq_univ_of_forall fun _ ↦
    ⟨fun _ _ ↦ h.trans _ _ _, fun _ _ ↦ h.trans _ _ _, fun _ _ ↦ h.trans _ _ _⟩
  tfae_have 5 → 2 := fun h ↦ Set.eq_univ_of_forall fun a ↦ (Set.eq_univ_iff_forall.mp h a).1
  tfae_have 5 → 3 := fun h ↦ Set.eq_univ_of_forall fun a ↦ (Set.eq_univ_iff_forall.mp h a).2.1
  tfae_have 5 → 4 := fun h ↦ Set.eq_univ_of_forall fun a ↦ (Set.eq_univ_iff_forall.mp h a).2.2
  tfae_have 2 → 1 := fun h ↦ ⟨fun a _ _ hab hbc ↦ (Set.eq_univ_iff_forall.mp h a) hab hbc⟩
  tfae_have 3 → 1 := fun h ↦ ⟨fun _ _ c hab hbc ↦ (Set.eq_univ_iff_forall.mp h c) hab hbc⟩
  tfae_have 4 → 1 := fun h ↦ ⟨fun _ b _ hab hbc ↦ (Set.eq_univ_iff_forall.mp h b) hab hbc⟩
  tfae_finish

end Psoset

/-! ### 2. Associative and Distributive Triples, Elements, and Subsets -/

section MeetAssocDefs
variable {α : Type*} [Min α] {a : α}

/-- A 3-tuple `(x, y, z)` in a meet-semitrellis is **meet-associative** if
`(x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)`. -/
@[expose] def IsMeetAssocTriple (x y z : α) : Prop := (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)

lemma isMeetAssocTriple_iff {x y z : α} :
    IsMeetAssocTriple x y z ↔ (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) := Iff.rfl

/-- An element `a` of a meet-semitrellis is **meet-associative** if every 3-tuple containing `a`
is meet-associative. -/
@[expose] def IsMeetAssocElem (a : α) : Prop :=
  ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsMeetAssocTriple x y z

lemma isMeetAssocElem_def (a : α) :
    IsMeetAssocElem a ↔ ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsMeetAssocTriple x y z := Iff.rfl

lemma IsMeetAssocElem.assoc_left (ha : IsMeetAssocElem a) (x y : α) :
    (a ⊓ x) ⊓ y = a ⊓ (x ⊓ y) := ha a x y (Or.inl rfl)

lemma IsMeetAssocElem.assoc_mid (ha : IsMeetAssocElem a) (x y : α) :
    (x ⊓ a) ⊓ y = x ⊓ (a ⊓ y) := ha x a y (Or.inr (Or.inl rfl))

lemma IsMeetAssocElem.assoc_right (ha : IsMeetAssocElem a) (x y : α) :
    (x ⊓ y) ⊓ a = x ⊓ (y ⊓ a) := ha x y a (Or.inr (Or.inr rfl))
end MeetAssocDefs

/-- The set `X^{\mathrm{m\text{-}ass}}` of meet-associative elements of `α`. -/
@[expose] def meetAssocSet (α : Type*) [Min α] : Set α := {a | IsMeetAssocElem a}

lemma meetAssocSet_def (α : Type*) [Min α] : meetAssocSet α = {a | IsMeetAssocElem a} := rfl

@[simp, grind =] lemma mem_meetAssocSet {α : Type*} [Min α] {a : α} :
    a ∈ meetAssocSet α ↔ IsMeetAssocElem a := Iff.rfl

section MeetAssocProps
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {a : α}

/-- By commutativity of `⊓`, `IsMeetAssocElem a` reduces to `(a ⊓ x) ⊓ y = a ⊓ (x ⊓ y)`. -/
theorem isMeetAssocElem_iff : IsMeetAssocElem a ↔ ∀ x y : α, (a ⊓ x) ⊓ y = a ⊓ (x ⊓ y) := by
  refine ⟨fun ha x y ↦ ha a x y (Or.inl rfl), fun ha ↦ ?_⟩
  have hmid : ∀ x z : α, (x ⊓ a) ⊓ z = x ⊓ (a ⊓ z) := fun x z ↦ by
    rw [MeetSemiTrellis.inf_comm x a, ha x z, MeetSemiTrellis.inf_comm x z, ← ha z x,
      MeetSemiTrellis.inf_comm (a ⊓ z) x]
  intro x y z hmem; rcases hmem with rfl | rfl | rfl
  · exact ha y z
  · exact hmid x z
  · change (x ⊓ y) ⊓ a = x ⊓ (y ⊓ a)
    rw [MeetSemiTrellis.inf_comm (x ⊓ y) a, ← ha x y, MeetSemiTrellis.inf_comm a x, hmid x y,
      MeetSemiTrellis.inf_comm a y]
end MeetAssocProps

section JoinAssocDefs
variable {α : Type*} [Max α] {a : α}

/-- A 3-tuple `(x, y, z)` in a join-semitrellis is **join-associative** if
`(x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)`. -/
@[expose] def IsJoinAssocTriple (x y z : α) : Prop := (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)

lemma isJoinAssocTriple_iff {x y z : α} :
    IsJoinAssocTriple x y z ↔ (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) := Iff.rfl

/-- An element `a` of a join-semitrellis is **join-associative** if every 3-tuple containing `a`
is join-associative. -/
@[expose] def IsJoinAssocElem (a : α) : Prop :=
  ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsJoinAssocTriple x y z

lemma isJoinAssocElem_def (a : α) :
    IsJoinAssocElem a ↔ ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsJoinAssocTriple x y z := Iff.rfl

@[simp] lemma isMeetAssocElem_toDual_iff :
    IsMeetAssocElem (OrderDual.toDual a) ↔ IsJoinAssocElem a := Iff.rfl

@[simp] lemma isJoinAssocElem_toDual_iff {β : Type*} [Min β] {b : β} :
    IsJoinAssocElem (OrderDual.toDual b) ↔ IsMeetAssocElem b := Iff.rfl

lemma IsJoinAssocElem.assoc_left (ha : IsJoinAssocElem a) (x y : α) :
    (a ⊔ x) ⊔ y = a ⊔ (x ⊔ y) := ha a x y (Or.inl rfl)

lemma IsJoinAssocElem.assoc_mid (ha : IsJoinAssocElem a) (x y : α) :
    (x ⊔ a) ⊔ y = x ⊔ (a ⊔ y) := ha x a y (Or.inr (Or.inl rfl))

lemma IsJoinAssocElem.assoc_right (ha : IsJoinAssocElem a) (x y : α) :
    (x ⊔ y) ⊔ a = x ⊔ (y ⊔ a) := ha x y a (Or.inr (Or.inr rfl))
end JoinAssocDefs

/-- The set `X^{\mathrm{j\text{-}ass}}` of join-associative elements of `α`. -/
@[expose] def joinAssocSet (α : Type*) [Max α] : Set α := {a | IsJoinAssocElem a}

lemma joinAssocSet_def (α : Type*) [Max α] : joinAssocSet α = {a | IsJoinAssocElem a} := rfl

@[simp, grind =] lemma mem_joinAssocSet {α : Type*} [Max α] {a : α} :
    a ∈ joinAssocSet α ↔ IsJoinAssocElem a := Iff.rfl

section JoinAssocProps
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] {a : α}

/-- By commutativity of `⊔`, `IsJoinAssocElem a` reduces to `(a ⊔ x) ⊔ y = a ⊔ (x ⊔ y)`. -/
theorem isJoinAssocElem_iff : IsJoinAssocElem a ↔ ∀ x y : α, (a ⊔ x) ⊔ y = a ⊔ (x ⊔ y) :=
  isMeetAssocElem_iff (α := OrderDual α) (a := OrderDual.toDual a)
end JoinAssocProps

section TrellisAssocAndDistribDefs
variable {α : Type*} [Min α] [Max α] {a : α}

/-- An element `a` of a trellis is **associative** if it is both meet- and join-associative. -/
@[expose] def IsAssocElem (a : α) : Prop := IsMeetAssocElem a ∧ IsJoinAssocElem a

lemma isAssocElem_iff : IsAssocElem a ↔ IsMeetAssocElem a ∧ IsJoinAssocElem a := Iff.rfl

@[simp] lemma isAssocElem_toDual_iff : IsAssocElem (OrderDual.toDual a) ↔ IsAssocElem a := and_comm

/-- A 3-tuple `(x, y, z)` in a trellis is **meet-distributive** if
`(x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z)`. -/
@[expose] def IsMeetDistribTriple (x y z : α) : Prop := (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z)

lemma isMeetDistribTriple_iff {x y z : α} :
    IsMeetDistribTriple x y z ↔ (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := Iff.rfl

/-- A 3-tuple `(x, y, z)` in a trellis is **join-distributive** if
`(x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z)`. -/
@[expose] def IsJoinDistribTriple (x y z : α) : Prop := (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z)

lemma isJoinDistribTriple_iff {x y z : α} :
    IsJoinDistribTriple x y z ↔ (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) := Iff.rfl

/-- An element `a` of a trellis is **meet-distributive** if every 3-tuple containing `a` is
meet-distributive. -/
@[expose] def IsMeetDistribElem (a : α) : Prop :=
  ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsMeetDistribTriple x y z

lemma isMeetDistribElem_def (a : α) :
    IsMeetDistribElem a ↔ ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsMeetDistribTriple x y z :=
  Iff.rfl

/-- An element `a` of a trellis is **join-distributive** if every 3-tuple containing `a` is
join-distributive. -/
@[expose] def IsJoinDistribElem (a : α) : Prop :=
  ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsJoinDistribTriple x y z

lemma isJoinDistribElem_def (a : α) :
    IsJoinDistribElem a ↔ ∀ x y z : α, (a = x ∨ a = y ∨ a = z) → IsJoinDistribTriple x y z :=
  Iff.rfl

@[simp] lemma isMeetDistribElem_toDual_iff :
    IsMeetDistribElem (OrderDual.toDual a) ↔ IsJoinDistribElem a := Iff.rfl

@[simp] lemma isJoinDistribElem_toDual_iff :
    IsJoinDistribElem (OrderDual.toDual a) ↔ IsMeetDistribElem a := Iff.rfl

/-- An element `a` of a trellis is **distributive** if it is meet- or join-distributive. -/
@[expose] def IsDistribElem (a : α) : Prop := IsMeetDistribElem a ∨ IsJoinDistribElem a

lemma isDistribElem_iff : IsDistribElem a ↔ IsMeetDistribElem a ∨ IsJoinDistribElem a := Iff.rfl

@[simp] lemma isDistribElem_toDual_iff :
    IsDistribElem (OrderDual.toDual a) ↔ IsDistribElem a := or_comm
end TrellisAssocAndDistribDefs

section TrellisAssocAndDistribProps
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] {a : α}

/-- Simplified two-law characterization of `IsMeetDistribElem a`. -/
theorem isMeetDistribElem_iff :
    IsMeetDistribElem a ↔ (∀ y z : α, (a ⊓ y) ⊔ z = (a ⊔ z) ⊓ (y ⊔ z)) ∧
      (∀ x y : α, (x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a)) := by
  refine ⟨fun ha ↦ ⟨fun y z ↦ ha a y z (Or.inl rfl), fun x y ↦ ha x y a (Or.inr (Or.inr rfl))⟩,
    fun ⟨h1, h2⟩ x y z hmem ↦ ?_⟩
  rcases hmem with rfl | rfl | rfl
  · exact h1 y z
  · change (x ⊓ a) ⊔ z = (x ⊔ z) ⊓ (a ⊔ z)
    rw [MeetSemiTrellis.inf_comm x a, h1 x z, MeetSemiTrellis.inf_comm (a ⊔ z) (x ⊔ z)]
  · exact h2 x y

/-- Simplified two-law characterization of `IsJoinDistribElem a`. -/
theorem isJoinDistribElem_iff :
    IsJoinDistribElem a ↔ (∀ y z : α, (a ⊔ y) ⊓ z = (a ⊓ z) ⊔ (y ⊓ z)) ∧
      (∀ x y : α, (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a)) :=
  isMeetDistribElem_iff (α := OrderDual α) (a := OrderDual.toDual a)

lemma isJoinDistribElem_iff_left :
    IsJoinDistribElem a ↔ (∀ x y : α, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y)) ∧
      (∀ x y : α, x ⊓ (a ⊔ y) = (x ⊓ a) ⊔ (x ⊓ y)) := by
  rw [isJoinDistribElem_iff, and_comm]
  refine and_congr ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ ⟨fun h x y ↦ ?_, fun h y z ↦ ?_⟩
  · simpa only [MeetSemiTrellis.inf_comm _ a] using h x y
  · simpa only [MeetSemiTrellis.inf_comm a _] using h x y
  · simpa only [MeetSemiTrellis.inf_comm _ x] using h y x
  · simpa only [MeetSemiTrellis.inf_comm z _] using h z y
end TrellisAssocAndDistribProps

/-- A trellis is **distributive** if every element is distributive. -/
class IsDistributiveTrellis (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] : Prop where
  /-- Every element of a distributive trellis is distributive. -/
  isDistribElem : ∀ a : α, IsDistribElem a

/-- The set `X^{\mathrm{ass}}` of associative elements of a trellis `α`. -/
@[expose] def assocSet (α : Type*) [Min α] [Max α] : Set α := {a | IsAssocElem a}

lemma assocSet_def (α : Type*) [Min α] [Max α] : assocSet α = {a | IsAssocElem a} := rfl

@[simp, grind =] lemma mem_assocSet {α : Type*} [Min α] [Max α] {a : α} :
    a ∈ assocSet α ↔ IsAssocElem a := Iff.rfl

lemma assocSet_eq_inter (α : Type*) [Min α] [Max α] :
    assocSet α = meetAssocSet α ∩ joinAssocSet α := rfl

/-- The set `X^{\mathrm{dis}}` of distributive elements of a trellis `α`. -/
@[expose] def distribSet (α : Type*) [Min α] [Max α] : Set α := {a | IsDistribElem a}

lemma distribSet_def (α : Type*) [Min α] [Max α] : distribSet α = {a | IsDistribElem a} := rfl

@[simp, grind =] lemma mem_distribSet {α : Type*} [Min α] [Max α] {a : α} :
    a ∈ distribSet α ↔ IsDistribElem a := Iff.rfl

/-- Induced `Bot` element on a subset `s : Set α` containing `⊥`. -/
@[expose, instance_reducible]
def BoundedPsoset.subtypeBot {α : Type*} [Bot α] {s : Set α} (hbot : (⊥ : α) ∈ s) : Bot s :=
  ⟨⟨⊥, hbot⟩⟩

/-- Induced `Top` element on a subset `s : Set α` containing `⊤`. -/
@[expose, instance_reducible]
def BoundedPsoset.subtypeTop {α : Type*} [Top α] {s : Set α} (htop : (⊤ : α) ∈ s) : Top s :=
  ⟨⟨⊤, htop⟩⟩

/-- Induced `BoundedPsoset` structure on a subset `s : Set α` containing `⊥` and `⊤`. -/
theorem BoundedPsoset.subtype {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α]
    {s : Set α} (hbot : (⊥ : α) ∈ s) (htop : (⊤ : α) ∈ s) :
    @BoundedPsoset s _ (BoundedPsoset.subtypeBot hbot) (BoundedPsoset.subtypeTop htop) :=
  let _ : Bot s := BoundedPsoset.subtypeBot hbot
  let _ : Top s := BoundedPsoset.subtypeTop htop
  { bot_le := fun a ↦ BoundedPsoset.bot_le a.val
    le_top := fun a ↦ BoundedPsoset.le_top a.val }

section BoundedMeet
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
@[simp] lemma isMeetAssocElem_bot : IsMeetAssocElem (⊥ : α) := by
  rw [isMeetAssocElem_iff]; intro _ _; simp

@[simp] lemma isMeetAssocElem_top : IsMeetAssocElem (⊤ : α) := by
  rw [isMeetAssocElem_iff]; intro _ _; simp

lemma bot_mem_meetAssocSet : (⊥ : α) ∈ meetAssocSet α := isMeetAssocElem_bot

lemma top_mem_meetAssocSet : (⊤ : α) ∈ meetAssocSet α := isMeetAssocElem_top

/-- `Bot` instance on `meetAssocSet α`. -/
instance instBotMeetAssocSet : Bot (meetAssocSet α) :=
  BoundedPsoset.subtypeBot bot_mem_meetAssocSet

/-- `Top` instance on `meetAssocSet α`. -/
instance instTopMeetAssocSet : Top (meetAssocSet α) :=
  BoundedPsoset.subtypeTop top_mem_meetAssocSet

/-- `BoundedPsoset` structure on `meetAssocSet α`. -/
instance instBoundedPsosetMeetAssocSet : BoundedPsoset (meetAssocSet α) :=
  BoundedPsoset.subtype bot_mem_meetAssocSet top_mem_meetAssocSet
end BoundedMeet

section BoundedJoin
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
@[simp] lemma isJoinAssocElem_bot : IsJoinAssocElem (⊥ : α) := by
  rw [isJoinAssocElem_iff]; intro _ _; simp

@[simp] lemma isJoinAssocElem_top : IsJoinAssocElem (⊤ : α) := by
  rw [isJoinAssocElem_iff]; intro _ _; simp

lemma bot_mem_joinAssocSet : (⊥ : α) ∈ joinAssocSet α := isJoinAssocElem_bot

lemma top_mem_joinAssocSet : (⊤ : α) ∈ joinAssocSet α := isJoinAssocElem_top

/-- `Bot` instance on `joinAssocSet α`. -/
instance instBotJoinAssocSet : Bot (joinAssocSet α) :=
  BoundedPsoset.subtypeBot bot_mem_joinAssocSet

/-- `Top` instance on `joinAssocSet α`. -/
instance instTopJoinAssocSet : Top (joinAssocSet α) :=
  BoundedPsoset.subtypeTop top_mem_joinAssocSet

/-- `BoundedPsoset` structure on `joinAssocSet α`. -/
instance instBoundedPsosetJoinAssocSet : BoundedPsoset (joinAssocSet α) :=
  BoundedPsoset.subtype bot_mem_joinAssocSet top_mem_joinAssocSet
end BoundedJoin

section BoundedPsosetLESets
variable {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α]
/-- `Bot` instance on `Psoset.rightTransitiveSet α`. -/
instance instBotRightTransitiveSet : Bot (Psoset.rightTransitiveSet α) :=
  BoundedPsoset.subtypeBot Psoset.bot_mem_rightTransitiveSet

/-- `Top` instance on `Psoset.leftTransitiveSet α`. -/
instance instTopLeftTransitiveSet : Top (Psoset.leftTransitiveSet α) :=
  BoundedPsoset.subtypeTop Psoset.top_mem_leftTransitiveSet
end BoundedPsosetLESets

section BoundedPsosetSets
variable {α : Type*} [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α]
/-- `Top` instance on `Psoset.rightTransitiveSet α`. -/
instance instTopRightTransitiveSet : Top (Psoset.rightTransitiveSet α) :=
  BoundedPsoset.subtypeTop Psoset.top_mem_rightTransitiveSet

/-- `BoundedPsoset` structure on `Psoset.rightTransitiveSet α`. -/
instance instBoundedPsosetRightTransitiveSet : BoundedPsoset (Psoset.rightTransitiveSet α) :=
  BoundedPsoset.subtype Psoset.bot_mem_rightTransitiveSet Psoset.top_mem_rightTransitiveSet

/-- `Bot` instance on `Psoset.leftTransitiveSet α`. -/
instance instBotLeftTransitiveSet : Bot (Psoset.leftTransitiveSet α) :=
  BoundedPsoset.subtypeBot Psoset.bot_mem_leftTransitiveSet

/-- `BoundedPsoset` structure on `Psoset.leftTransitiveSet α`. -/
instance instBoundedPsosetLeftTransitiveSet : BoundedPsoset (Psoset.leftTransitiveSet α) :=
  BoundedPsoset.subtype Psoset.bot_mem_leftTransitiveSet Psoset.top_mem_leftTransitiveSet

/-- `Bot` instance on `Psoset.middleTransitiveSet α`. -/
instance instBotMiddleTransitiveSet : Bot (Psoset.middleTransitiveSet α) :=
  BoundedPsoset.subtypeBot Psoset.bot_mem_middleTransitiveSet

/-- `Top` instance on `Psoset.middleTransitiveSet α`. -/
instance instTopMiddleTransitiveSet : Top (Psoset.middleTransitiveSet α) :=
  BoundedPsoset.subtypeTop Psoset.top_mem_middleTransitiveSet

/-- `BoundedPsoset` structure on `Psoset.middleTransitiveSet α`. -/
instance instBoundedPsosetMiddleTransitiveSet : BoundedPsoset (Psoset.middleTransitiveSet α) :=
  BoundedPsoset.subtype Psoset.bot_mem_middleTransitiveSet Psoset.top_mem_middleTransitiveSet

/-- `Bot` instance on `Psoset.transitiveSet α`. -/
instance instBotTransitiveSet : Bot (Psoset.transitiveSet α) :=
  BoundedPsoset.subtypeBot Psoset.bot_mem_transitiveSet

/-- `Top` instance on `Psoset.transitiveSet α`. -/
instance instTopTransitiveSet : Top (Psoset.transitiveSet α) :=
  BoundedPsoset.subtypeTop Psoset.top_mem_transitiveSet

/-- `BoundedPsoset` structure on `Psoset.transitiveSet α`. -/
instance instBoundedPsosetTransitiveSet : BoundedPsoset (Psoset.transitiveSet α) :=
  BoundedPsoset.subtype Psoset.bot_mem_transitiveSet Psoset.top_mem_transitiveSet
end BoundedPsosetSets

section BoundedTrellisSets
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α] [BoundedPsoset α]
@[simp] lemma isAssocElem_bot : IsAssocElem (⊥ : α) := ⟨isMeetAssocElem_bot, isJoinAssocElem_bot⟩

@[simp] lemma isAssocElem_top : IsAssocElem (⊤ : α) := ⟨isMeetAssocElem_top, isJoinAssocElem_top⟩

lemma bot_mem_assocSet : (⊥ : α) ∈ assocSet α := isAssocElem_bot

lemma top_mem_assocSet : (⊤ : α) ∈ assocSet α := isAssocElem_top

@[simp] lemma isMeetDistribElem_bot : IsMeetDistribElem (⊥ : α) := by
  rw [isMeetDistribElem_iff]; refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

@[simp] lemma isMeetDistribElem_top : IsMeetDistribElem (⊤ : α) := by
  rw [isMeetDistribElem_iff]; refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

@[simp] lemma isJoinDistribElem_bot : IsJoinDistribElem (⊥ : α) :=
  isMeetDistribElem_toDual_iff.mp (isMeetDistribElem_top (α := OrderDual α))

@[simp] lemma isJoinDistribElem_top : IsJoinDistribElem (⊤ : α) :=
  isMeetDistribElem_toDual_iff.mp (isMeetDistribElem_bot (α := OrderDual α))

@[simp] lemma isDistribElem_bot : IsDistribElem (⊥ : α) := Or.inl isMeetDistribElem_bot

@[simp] lemma isDistribElem_top : IsDistribElem (⊤ : α) := Or.inl isMeetDistribElem_top

lemma bot_mem_distribSet : (⊥ : α) ∈ distribSet α := isDistribElem_bot

lemma top_mem_distribSet : (⊤ : α) ∈ distribSet α := isDistribElem_top

/-- `Bot` instance on `assocSet α`. -/
instance instBotAssocSet : Bot (assocSet α) :=
  BoundedPsoset.subtypeBot bot_mem_assocSet

/-- `Top` instance on `assocSet α`. -/
instance instTopAssocSet : Top (assocSet α) :=
  BoundedPsoset.subtypeTop top_mem_assocSet

/-- `BoundedPsoset` structure on `assocSet α`. -/
instance instBoundedPsosetAssocSet : BoundedPsoset (assocSet α) :=
  BoundedPsoset.subtype bot_mem_assocSet top_mem_assocSet

/-- `Bot` instance on `distribSet α`. -/
instance instBotDistribSet : Bot (distribSet α) :=
  BoundedPsoset.subtypeBot bot_mem_distribSet

/-- `Top` instance on `distribSet α`. -/
instance instTopDistribSet : Top (distribSet α) :=
  BoundedPsoset.subtypeTop top_mem_distribSet

/-- `BoundedPsoset` structure on `distribSet α`. -/
instance instBoundedPsosetDistribSet : BoundedPsoset (distribSet α) :=
  BoundedPsoset.subtype bot_mem_distribSet top_mem_distribSet
end BoundedTrellisSets

/-! ### 3. Monotonicity, Hierarchy Inclusions, Distributivity Equivalence, and Witnesses -/

/-- If `a` is meet-associative, then `a ⊓ ·` is monotone: `x ≤ y → a ⊓ x ≤ a ⊓ y`. -/
theorem IsMeetAssocElem.inf_le_inf_left {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    {a x y : α} (ha : IsMeetAssocElem a) (hxy : x ≤ y) : a ⊓ x ≤ a ⊓ y := by
  have h1 : (a ⊓ x) ⊓ y = a ⊓ x := by rw [ha.assoc_left, MeetSemiTrellis.inf_eq_left_iff.mpr hxy]
  exact MeetSemiTrellis.le_inf _ a y (MeetSemiTrellis.inf_le_left a x)
    (MeetSemiTrellis.inf_eq_left_iff.mp h1)

lemma IsMeetAssocElem.inf_le_inf_right {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    {a x y : α} (ha : IsMeetAssocElem a) (hxy : x ≤ y) : x ⊓ a ≤ y ⊓ a := by
  rw [MeetSemiTrellis.inf_comm x a, MeetSemiTrellis.inf_comm y a]; exact ha.inf_le_inf_left hxy

/-- If `a` is join-associative, then `a ⊔ ·` is monotone: `x ≤ y → a ⊔ x ≤ a ⊔ y`. -/
theorem IsJoinAssocElem.sup_le_sup_left {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]
    {a x y : α} (ha : IsJoinAssocElem a) (hxy : x ≤ y) : a ⊔ x ≤ a ⊔ y :=
  (isMeetAssocElem_toDual_iff.mpr ha).inf_le_inf_left hxy

lemma IsJoinAssocElem.sup_le_sup_right {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]
    {a x y : α} (ha : IsJoinAssocElem a) (hxy : x ≤ y) : x ⊔ a ≤ y ⊔ a :=
  (isMeetAssocElem_toDual_iff.mpr ha).inf_le_inf_right hxy

/-- Every meet-associative element of a meet-semitrellis is transitive. -/
theorem IsMeetAssocElem.isTransitiveElem {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    {a : α} (ha : IsMeetAssocElem a) : Psoset.IsTransitiveElem a := by
  refine ⟨fun x y hax hxy ↦ ?_, fun x y hxy hya ↦ ?_, fun x y hxa hay ↦ ?_⟩
  · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hax hxy ⊢; rw [← hax, ha.assoc_left x y, hxy]
  · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxy hya ⊢; rw [← hxy, ha.assoc_right x y, hya]
  · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxa hay ⊢; rw [← hxa, ha.assoc_mid x y, hay]

/-- Every join-associative element of a join-semitrellis is transitive. -/
theorem IsJoinAssocElem.isTransitiveElem {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α]
    {a : α} (ha : IsJoinAssocElem a) : Psoset.IsTransitiveElem a :=
  Psoset.isTransitiveElem_toDual_iff.mp (isMeetAssocElem_toDual_iff.mpr ha).isTransitiveElem

/-- Every associative element of a trellis is transitive. -/
theorem IsAssocElem.isTransitiveElem {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]
    {a : α} (ha : IsAssocElem a) : Psoset.IsTransitiveElem a := ha.1.isTransitiveElem

section DistributivityEquivalence
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] {a : α}

private lemma isJoinDistribElem_to_assoc_meetDistrib (ha : IsJoinDistribElem a) :
    IsMeetAssocElem a ∧ IsMeetDistribElem a := by
  obtain ⟨hd1, hd2⟩ := isJoinDistribElem_iff_left.mp ha
  have htr : Psoset.IsTransitiveElem a := by
    refine ⟨fun y z hay hyz ↦ ?_, fun x y hxy hya ↦ ?_, fun x z hxa haz ↦ ?_⟩
    · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hay ⊢
      rw [← JoinSemiTrellis.sup_eq_right_iff.mpr hyz, hd1, hay, Trellis.sup_inf_self_left]
    · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxy ⊢
      rw [← JoinSemiTrellis.sup_eq_left_iff.mpr hya, hd2, hxy, Trellis.inf_left_sup_self]
    · rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxa ⊢
      rw [← JoinSemiTrellis.sup_eq_right_iff.mpr haz, hd2, hxa, Trellis.sup_inf_self_left]
  have hinf_mono : ∀ {x y : α}, x ≤ y → a ⊓ x ≤ a ⊓ y := fun hxy ↦ by
    rw [JoinSemiTrellis.le_iff_sup_eq_right, ← hd1, JoinSemiTrellis.sup_eq_right_iff.mpr hxy]
  have hsup_mono : ∀ {x y : α}, x ≤ y → a ⊔ x ≤ a ⊔ y := fun {x y} hxy ↦ by
    refine JoinSemiTrellis.sup_le a x (a ⊔ y) (JoinSemiTrellis.le_sup_left a y) ?_
    rw [MeetSemiTrellis.le_iff_inf_eq_left, hd2, MeetSemiTrellis.inf_eq_left_iff.mpr hxy,
      Trellis.inf_left_sup_self]
  have hproj : ∀ {w x : α}, w ≤ a ⊓ x → w ≤ a → w ≤ x := fun {w x} hwax hwa ↦ by
    have hwx_le : w ⊔ x ≤ x ⊔ a := JoinSemiTrellis.sup_le w x (x ⊔ a)
      (htr.2.2 hwa (JoinSemiTrellis.le_sup_right x a)) (JoinSemiTrellis.le_sup_left x a)
    have hmod1 : a ⊓ (w ⊔ x) = a ⊓ x := by
      rw [hd1, MeetSemiTrellis.inf_eq_right_iff.mpr hwa, JoinSemiTrellis.sup_eq_right_iff.mpr hwax]
    have hmod2 : w ⊔ x = x := calc
      w ⊔ x = (w ⊔ x) ⊓ (a ⊔ x) := by
        rw [JoinSemiTrellis.sup_comm a x]; exact (MeetSemiTrellis.inf_eq_left_iff.mpr hwx_le).symm
      _ = x := by
        rw [hd2 (w ⊔ x) x, MeetSemiTrellis.inf_comm (w ⊔ x) a, hmod1, Trellis.sup_inf_self_right,
          JoinSemiTrellis.sup_eq_right_iff.mpr (MeetSemiTrellis.inf_le_right a x)]
    exact JoinSemiTrellis.sup_eq_right_iff.mp hmod2
  have hmass : IsMeetAssocElem a := isMeetAssocElem_iff.mpr fun x y ↦ by
    apply Psoset.le_antisymm
    · have hua : (a ⊓ x) ⊓ y ≤ a :=
        htr.2.1 (MeetSemiTrellis.inf_le_left (a ⊓ x) y) (MeetSemiTrellis.inf_le_left a x)
      exact MeetSemiTrellis.le_inf _ a (x ⊓ y) hua (MeetSemiTrellis.le_inf _ x y
        (hproj (MeetSemiTrellis.inf_le_left (a ⊓ x) y) hua) (MeetSemiTrellis.inf_le_right _ y))
    · exact MeetSemiTrellis.le_inf _ (a ⊓ x) y (hinf_mono (MeetSemiTrellis.inf_le_left x y))
        (hproj (hinf_mono (MeetSemiTrellis.inf_le_right x y)) (MeetSemiTrellis.inf_le_left a _))
  refine ⟨hmass, isMeetDistribElem_iff.mpr ⟨fun y z ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hzy : z ⊔ (a ⊓ y) ≤ a ⊔ z := JoinSemiTrellis.sup_le z (a ⊓ y) (a ⊔ z)
      (JoinSemiTrellis.le_sup_right a z)
      (htr.2.2 (MeetSemiTrellis.inf_le_left a y) (JoinSemiTrellis.le_sup_left a z))
    calc
      (a ⊓ y) ⊔ z = (z ⊔ (a ⊓ y)) ⊓ (a ⊔ z) := by
        rw [JoinSemiTrellis.sup_comm _ z, MeetSemiTrellis.inf_eq_left_iff.mpr hzy]
      _ = (a ⊓ (z ⊔ (a ⊓ y))) ⊔ z := by
        rw [hd2 _ z, MeetSemiTrellis.inf_comm _ a, Trellis.sup_left_inf_self]
      _ = (a ⊓ (z ⊔ y)) ⊔ z := by
        rw [hd1, MeetSemiTrellis.inf_eq_right_iff.mpr (MeetSemiTrellis.inf_le_left a y), ← hd1]
      _ = ((z ⊔ y) ⊓ a) ⊔ ((z ⊔ y) ⊓ z) := by
        rw [MeetSemiTrellis.inf_comm a, Trellis.sup_left_inf_self]
      _ = (a ⊔ z) ⊓ (y ⊔ z) := by
        rw [← hd2 (z ⊔ y) z, MeetSemiTrellis.inf_comm, JoinSemiTrellis.sup_comm z y]
  · rw [JoinSemiTrellis.sup_comm (x ⊓ y) a, JoinSemiTrellis.sup_comm x a,
      JoinSemiTrellis.sup_comm y a]
    apply Psoset.le_antisymm
    · exact MeetSemiTrellis.le_inf _ (a ⊔ x) (a ⊔ y)
        (hsup_mono (MeetSemiTrellis.inf_le_left x y))
        (hsup_mono (MeetSemiTrellis.inf_le_right x y))
    · have hcalc : (a ⊔ x) ⊓ (a ⊔ y) = a ⊔ ((a ⊓ y) ⊔ (x ⊓ y)) := by
        rw [hd2 (a ⊔ x) y, Trellis.sup_left_inf_self, MeetSemiTrellis.inf_comm (a ⊔ x) y,
          hd2 y x, MeetSemiTrellis.inf_comm y a, MeetSemiTrellis.inf_comm y x]
      rw [hcalc]
      refine JoinSemiTrellis.sup_le a _ (a ⊔ (x ⊓ y)) (JoinSemiTrellis.le_sup_left _ _) ?_
      exact JoinSemiTrellis.sup_le _ _ (a ⊔ (x ⊓ y))
        (htr.2.2 (MeetSemiTrellis.inf_le_left a y) (JoinSemiTrellis.le_sup_left a (x ⊓ y)))
        (JoinSemiTrellis.le_sup_right a (x ⊓ y))

/-- In any trellis, an element is meet-distributive if and only if it is join-distributive. -/
theorem isMeetDistribElem_iff_isJoinDistribElem : IsMeetDistribElem a ↔ IsJoinDistribElem a :=
  ⟨fun h ↦ isMeetDistribElem_toDual_iff.mp
      (isJoinDistribElem_to_assoc_meetDistrib (isJoinDistribElem_toDual_iff.mpr h)).2,
   fun h ↦ (isJoinDistribElem_to_assoc_meetDistrib h).2⟩

lemma isDistribElem_iff_isMeetDistribElem : IsDistribElem a ↔ IsMeetDistribElem a := by
  rw [isDistribElem_iff, ← isMeetDistribElem_iff_isJoinDistribElem, or_self]

lemma isDistribElem_iff_isJoinDistribElem : IsDistribElem a ↔ IsJoinDistribElem a := by
  rw [isDistribElem_iff_isMeetDistribElem, isMeetDistribElem_iff_isJoinDistribElem]

/-- Every distributive element of a trellis is associative. -/
theorem IsDistribElem.isAssocElem (ha : IsDistribElem a) : IsAssocElem a :=
  ⟨(isJoinDistribElem_to_assoc_meetDistrib (isDistribElem_iff_isJoinDistribElem.mp ha)).1,
   isMeetAssocElem_toDual_iff.mp (isJoinDistribElem_to_assoc_meetDistrib
     (isJoinDistribElem_toDual_iff.mpr (isDistribElem_iff_isMeetDistribElem.mp ha))).1⟩

lemma IsDistribElem.isTransitiveElem (ha : IsDistribElem a) : Psoset.IsTransitiveElem a :=
  ha.isAssocElem.isTransitiveElem
end DistributivityEquivalence

/-- Every distributive trellis has a transitive order relation (hence is a lattice). -/
theorem IsDistributiveTrellis.trans (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [IsDistributiveTrellis α] (a b c : α) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  (IsDistributiveTrellis.isDistribElem a).isTransitiveElem.1 hab hbc

/-- `IsTrans` instance on any distributive trellis. -/
scoped instance IsDistributiveTrellis.instIsTrans (α : Type*) [LE α] [LT α] [Min α] [Max α]
    [Trellis α] [IsDistributiveTrellis α] : IsTrans α (· ≤ ·) := ⟨IsDistributiveTrellis.trans α⟩

/-- Canonical `DistribLattice` structure on a distributive trellis. -/
@[expose, instance_reducible]
def IsDistributiveTrellis.toDistribLattice (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [IsDistributiveTrellis α] : DistribLattice α :=
  { Trellis.toLattice (IsDistributiveTrellis.trans α) with
    le_sup_inf x y z := by
      have hx := isDistribElem_iff_isMeetDistribElem.mp (IsDistributiveTrellis.isDistribElem x)
      have heq : (x ⊔ y) ⊓ (x ⊔ z) = x ⊔ (y ⊓ z) := by
        rw [JoinSemiTrellis.sup_comm x y, JoinSemiTrellis.sup_comm x z,
          ← (isMeetDistribElem_iff.mp hx).2 y z, JoinSemiTrellis.sup_comm _ x]
      exact heq ▸ Psoset.le_rfl }

lemma distribSet_subset_assocSet (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    distribSet α ⊆ assocSet α :=
  fun _ ha ↦ ha.isAssocElem

lemma assocSet_subset_meetAssocSet (α : Type*) [Min α] [Max α] : assocSet α ⊆ meetAssocSet α :=
  fun _ ha ↦ ha.1

lemma assocSet_subset_joinAssocSet (α : Type*) [Min α] [Max α] : assocSet α ⊆ joinAssocSet α :=
  fun _ ha ↦ ha.2

lemma meetAssocSet_subset_transitiveSet (α : Type*) [LE α] [LT α] [Min α] [MeetSemiTrellis α] :
    meetAssocSet α ⊆ Psoset.transitiveSet α := fun _ ha ↦ ha.isTransitiveElem

lemma joinAssocSet_subset_transitiveSet (α : Type*) [LE α] [LT α] [Max α] [JoinSemiTrellis α] :
    joinAssocSet α ⊆ Psoset.transitiveSet α := fun _ ha ↦ ha.isTransitiveElem

lemma transitiveSet_subset_rightTransitiveSet (α : Type*) [LE α] :
    Psoset.transitiveSet α ⊆ Psoset.rightTransitiveSet α := fun _ ha ↦ ha.1

lemma transitiveSet_subset_leftTransitiveSet (α : Type*) [LE α] :
    Psoset.transitiveSet α ⊆ Psoset.leftTransitiveSet α := fun _ ha ↦ ha.2.1

lemma transitiveSet_subset_middleTransitiveSet (α : Type*) [LE α] :
    Psoset.transitiveSet α ⊆ Psoset.middleTransitiveSet α := fun _ ha ↦ ha.2.2

/-- Six-element proper trellis `{bot, a, c, d, e, top}` with `bot < a < c < {d, e} < top`,
`a ≤ e`, and `¬ a ≤ d`: `e` is transitive and join-associative yet not meet-associative. -/
inductive SixTrellis : Type | bot | a | c | d | e | top

namespace SixTrellis
/-- Natural-number index of a `SixTrellis` element. -/
@[expose] def toNat : SixTrellis → Nat
  | .bot => 0 | .a => 1 | .c => 2 | .d => 3 | .e => 4 | .top => 5

/-- Computable decidable equality on `SixTrellis`. -/
instance instDecidableEq : DecidableEq SixTrellis :=
  fun x y ↦ decidable_of_iff (x.toNat = y.toNat) (by cases x <;> cases y <;> simp [toNat])

/-- Boolean-valued order relation on `SixTrellis`. -/
@[expose] def leBool : SixTrellis → SixTrellis → Bool
  | .bot, _ | _, .top | .a, .a | .a, .c | .a, .e | .c, .c | .c, .d | .c, .e | .d, .d | .e, .e =>
    true
  | _, _ => false

/-- Decidable `≤` relation on `SixTrellis`. -/
instance instLE : LE SixTrellis := ⟨fun x y ↦ leBool x y = true⟩

/-- Decidable `<` relation on `SixTrellis`. -/
instance instLT : LT SixTrellis := ⟨fun x y ↦ x ≤ y ∧ x ≠ y⟩

/-- `DecidableRel (· ≤ ·)` instance on `SixTrellis`. -/
instance instDecidableLE : DecidableRel (α := SixTrellis) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Meet operation on `SixTrellis`. -/
instance instMin : Min SixTrellis where
  min
    | .bot, _ | _, .bot | .a, .d | .d, .a => .bot | .top, y => y | x, .top => x
    | .a, .a | .a, .c | .c, .a | .a, .e | .e, .a => .a
    | .c, .c | .c, .d | .d, .c | .c, .e | .e, .c | .d, .e | .e, .d => .c
    | .d, .d => .d | .e, .e => .e

/-- Join operation on `SixTrellis`. -/
instance instMax : Max SixTrellis where
  max
    | .top, _ | _, .top | .a, .d | .d, .a | .d, .e | .e, .d => .top | .bot, y => y | x, .bot => x
    | .a, .a => .a | .a, .c | .c, .a | .c, .c => .c | .c, .d | .d, .c | .d, .d => .d
    | .a, .e | .e, .a | .c, .e | .e, .c | .e, .e => .e

/-- `Trellis` instance on `SixTrellis`. -/
instance instTrellis : Trellis SixTrellis where
  le_refl x := by cases x <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, leBool]
  lt_iff_le_ne _ _ := Iff.rfl
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min]
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, max]

/-- `SixTrellis.e` is transitive and join-associative yet not meet-associative. -/
theorem isTransitiveElem_and_not_meetAssoc_e :
    Psoset.IsTransitiveElem SixTrellis.e ∧ IsJoinAssocElem SixTrellis.e ∧
      ¬ IsMeetAssocElem SixTrellis.e := by
  refine ⟨⟨?_, ?_, ?_⟩, isJoinAssocElem_iff.mpr fun x y ↦ ?_, fun h ↦ nomatch h.assoc_left .d .a⟩
  · intro x y h1 h2; cases x <;> cases y <;> simp_all [LE.le, leBool]
  · intro x y h1 h2; cases x <;> cases y <;> simp_all [LE.le, leBool]
  · intro x y h1 h2; cases x <;> cases y <;> simp_all [LE.le, leBool]
  · cases x <;> cases y <;> decide
end SixTrellis

/-- Five-element modular diamond lattice `M₃` (`{bot, a, b, c, top}`) viewed as a trellis,
witnessing associative elements that are not distributive. -/
inductive DiamondTrellis : Type | bot | a | b | c | top

namespace DiamondTrellis
/-- Natural-number index of a `DiamondTrellis` element. -/
@[expose] def toNat : DiamondTrellis → Nat | .bot => 0 | .a => 1 | .b => 2 | .c => 3 | .top => 4

/-- Computable decidable equality on `DiamondTrellis`. -/
instance instDecidableEq : DecidableEq DiamondTrellis :=
  fun x y ↦ decidable_of_iff (x.toNat = y.toNat) (by cases x <;> cases y <;> simp [toNat])

/-- Boolean-valued order relation on `DiamondTrellis`. -/
@[expose] def leBool : DiamondTrellis → DiamondTrellis → Bool
  | .bot, _ | _, .top | .a, .a | .b, .b | .c, .c => true | _, _ => false

/-- Decidable `≤` relation on `DiamondTrellis`. -/
instance instLE : LE DiamondTrellis := ⟨fun x y ↦ leBool x y = true⟩

/-- Decidable `<` relation on `DiamondTrellis`. -/
instance instLT : LT DiamondTrellis := ⟨fun x y ↦ x ≤ y ∧ x ≠ y⟩

/-- `DecidableRel (· ≤ ·)` instance on `DiamondTrellis`. -/
instance instDecidableLE : DecidableRel (α := DiamondTrellis) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Meet operation on `DiamondTrellis`. -/
instance instMin : Min DiamondTrellis where
  min | .top, y => y | x, .top => x | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .bot

/-- Join operation on `DiamondTrellis`. -/
instance instMax : Max DiamondTrellis where
  max | .bot, y => y | x, .bot => x | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .top

/-- `Trellis` instance on `DiamondTrellis`. -/
instance instTrellis : Trellis DiamondTrellis where
  le_refl x := by cases x <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, leBool]
  lt_iff_le_ne _ _ := Iff.rfl
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min]
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, max]

/-- `DiamondTrellis.a` is associative yet not distributive. -/
theorem isAssocElem_and_not_distribElem_a :
    IsAssocElem DiamondTrellis.a ∧ ¬ IsDistribElem DiamondTrellis.a := by
  refine ⟨⟨isMeetAssocElem_iff.mpr fun x y ↦ ?_, isJoinAssocElem_iff.mpr fun x y ↦ ?_⟩, ?_⟩
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> decide
  · rw [isDistribElem_iff_isMeetDistribElem, isMeetDistribElem_iff]; rintro ⟨_, h2⟩
    exact nomatch h2 .b .c
end DiamondTrellis

/-! ### 4. Coincidence of Associative and Transitive Elements (`Ass = tr`) -/

namespace IsModularTrellis
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [IsModularTrellis α] {a : α}

private lemma local_inf_le_of_le {x y z : α} (hxz : x ≤ z) (hz_sup : z ≤ x ⊔ y)
    (hinf_sup : x ⊓ y ≤ x ⊔ y) : x ⊓ y ≤ z := by
  have hz_eq : z = x ⊔ (y ⊓ z) := calc
    z = (x ⊔ y) ⊓ z := (MeetSemiTrellis.inf_eq_right_iff.mpr hz_sup).symm
    _ = x ⊔ (y ⊓ z) := (IsModularTrellis.sup_inf_assoc_of_le hxz).symm
  have hxy_le_yz : x ⊓ y ≤ y ⊓ z := by
    rw [JoinSemiTrellis.le_iff_sup_eq_right, JoinSemiTrellis.sup_comm _ _,
      IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_left y z),
      JoinSemiTrellis.sup_comm, ← hz_eq, MeetSemiTrellis.inf_comm z y]
  have hy_inter : ((x ⊓ y) ⊔ z) ⊓ y = y ⊓ z := by
    rw [← IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_right x y),
      MeetSemiTrellis.inf_comm z y, JoinSemiTrellis.sup_eq_right_iff.mpr hxy_le_yz]
  have hx_le_sup : x ≤ (x ⊓ y) ⊔ z := by
    rw [MeetSemiTrellis.le_iff_inf_eq_right,
      ← IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_left x y),
      MeetSemiTrellis.inf_comm z x, MeetSemiTrellis.inf_eq_left_iff.mpr hxz,
      Trellis.inf_left_sup_self]
  have hsup_le : (x ⊓ y) ⊔ z ≤ x ⊔ y := JoinSemiTrellis.sup_le _ _ _ hinf_sup hz_sup
  rw [JoinSemiTrellis.le_iff_sup_eq_right]
  calc
    (x ⊓ y) ⊔ z = (x ⊔ y) ⊓ ((x ⊓ y) ⊔ z) := (MeetSemiTrellis.inf_eq_right_iff.mpr hsup_le).symm
    _ = x ⊔ (y ⊓ z) := by
      rw [← IsModularTrellis.sup_inf_assoc_of_le hx_le_sup, MeetSemiTrellis.inf_comm y, hy_inter]
    _ = z := hz_eq.symm

private lemma inf_le_of_le_of_rtr_mtr {p q : α} (hrtr : Psoset.IsRightTransitive a)
    (hmtr : Psoset.IsMiddleTransitive a) (hpq : p ≤ q) : a ⊓ p ≤ q := by
  let z := p ⊔ (a ⊓ q)
  have hz_eq : z = (p ⊔ a) ⊓ q := IsModularTrellis.sup_inf_assoc_of_le hpq
  have hzq : z ≤ q := hz_eq ▸ MeetSemiTrellis.inf_le_right (p ⊔ a) q
  have hap_le_z : a ⊓ p ≤ z := by
    rw [MeetSemiTrellis.inf_comm a p]
    exact local_inf_le_of_le (JoinSemiTrellis.le_sup_left p (a ⊓ q))
      (hz_eq ▸ MeetSemiTrellis.inf_le_left (p ⊔ a) q)
      (hmtr (MeetSemiTrellis.inf_le_right p a) (JoinSemiTrellis.le_sup_right p a))
  have hmod1 : (q ⊔ (a ⊓ p)) ⊓ (a ⊔ p) = z := by
    rw [JoinSemiTrellis.sup_comm q,
      ← IsModularTrellis.sup_inf_assoc_of_le
        (hmtr (MeetSemiTrellis.inf_le_left a p) (JoinSemiTrellis.le_sup_left a p)),
      MeetSemiTrellis.inf_comm q (a ⊔ p), JoinSemiTrellis.sup_comm a p, ← hz_eq,
      JoinSemiTrellis.sup_eq_right_iff.mpr hap_le_z]
  have hqap_bound : q ⊔ (a ⊓ p) ≤ q ⊔ (a ⊔ p) := JoinSemiTrellis.sup_le q (a ⊓ p) _
    (JoinSemiTrellis.le_sup_left q _)
    (hmtr (MeetSemiTrellis.inf_le_left a p)
      (hrtr (JoinSemiTrellis.le_sup_left a p) (JoinSemiTrellis.le_sup_right q _)))
  rw [JoinSemiTrellis.le_iff_sup_eq_left]
  calc
    q ⊔ (a ⊓ p) = (q ⊔ (a ⊔ p)) ⊓ (q ⊔ (a ⊓ p)) :=
      (MeetSemiTrellis.inf_eq_right_iff.mpr hqap_bound).symm
    _ = q := by
      rw [← IsModularTrellis.sup_inf_assoc_of_le (JoinSemiTrellis.le_sup_left q (a ⊓ p)),
        MeetSemiTrellis.inf_comm (a ⊔ p), hmod1, JoinSemiTrellis.sup_eq_left_iff.mpr hzq]

private lemma isMeetAssocElem_of_isTransitiveElem (ha : Psoset.IsTransitiveElem a) :
    IsMeetAssocElem a := isMeetAssocElem_iff.mpr fun x y ↦ by
  apply Psoset.le_antisymm
  · have hua : (a ⊓ x) ⊓ y ≤ a :=
      ha.2.1 (MeetSemiTrellis.inf_le_left (a ⊓ x) y) (MeetSemiTrellis.inf_le_left a x)
    have hux_bound : ((a ⊓ x) ⊓ y) ⊔ x ≤ x ⊔ a := JoinSemiTrellis.sup_le _ x (x ⊔ a)
      (ha.2.2 hua (JoinSemiTrellis.le_sup_right x a)) (JoinSemiTrellis.le_sup_left x a)
    have hmod_a : (((a ⊓ x) ⊓ y) ⊔ x) ⊓ a = a ⊓ x := by
      rw [← IsModularTrellis.sup_inf_assoc_of_le hua, MeetSemiTrellis.inf_comm x a,
        JoinSemiTrellis.sup_eq_right_iff.mpr (MeetSemiTrellis.inf_le_left (a ⊓ x) y)]
    have hux_eq : ((a ⊓ x) ⊓ y) ⊔ x = x := calc
      ((a ⊓ x) ⊓ y) ⊔ x = (x ⊔ a) ⊓ (((a ⊓ x) ⊓ y) ⊔ x) :=
        (MeetSemiTrellis.inf_eq_right_iff.mpr hux_bound).symm
      _ = x := by
        rw [← IsModularTrellis.sup_inf_assoc_of_le (JoinSemiTrellis.le_sup_right _ x),
          MeetSemiTrellis.inf_comm a, hmod_a,
          JoinSemiTrellis.sup_eq_left_iff.mpr (MeetSemiTrellis.inf_le_right a x)]
    exact MeetSemiTrellis.le_inf _ a (x ⊓ y) hua
      (MeetSemiTrellis.le_inf _ x y (JoinSemiTrellis.sup_eq_right_iff.mp hux_eq)
        (MeetSemiTrellis.inf_le_right (a ⊓ x) y))
  · exact MeetSemiTrellis.le_inf _ (a ⊓ x) y
      (MeetSemiTrellis.le_inf _ a x (MeetSemiTrellis.inf_le_left a _)
        (inf_le_of_le_of_rtr_mtr ha.1 ha.2.2 (MeetSemiTrellis.inf_le_left x y)))
      (inf_le_of_le_of_rtr_mtr ha.1 ha.2.2 (MeetSemiTrellis.inf_le_right x y))

lemma isMeetAssocElem_iff_isTransitiveElem : IsMeetAssocElem a ↔ Psoset.IsTransitiveElem a :=
  ⟨IsMeetAssocElem.isTransitiveElem, isMeetAssocElem_of_isTransitiveElem⟩

lemma isJoinAssocElem_iff_isTransitiveElem : IsJoinAssocElem a ↔ Psoset.IsTransitiveElem a := by
  rw [← isMeetAssocElem_toDual_iff, isMeetAssocElem_iff_isTransitiveElem,
    Psoset.isTransitiveElem_toDual_iff]

/-- **Skala's `Ass = tr` theorem for modular trellises**: an element of a modular trellis is
associative if and only if it is transitive. -/
theorem isAssocElem_iff_isTransitiveElem : IsAssocElem a ↔ Psoset.IsTransitiveElem a := by
  rw [isAssocElem_iff, isMeetAssocElem_iff_isTransitiveElem,
    isJoinAssocElem_iff_isTransitiveElem, and_self]

lemma assocSet_eq_transitiveSet : assocSet α = Psoset.transitiveSet α :=
  Set.ext fun _ ↦ isAssocElem_iff_isTransitiveElem

lemma meetAssocSet_eq_transitiveSet : meetAssocSet α = Psoset.transitiveSet α :=
  Set.ext fun _ ↦ isMeetAssocElem_iff_isTransitiveElem

lemma joinAssocSet_eq_transitiveSet : joinAssocSet α = Psoset.transitiveSet α :=
  Set.ext fun _ ↦ isJoinAssocElem_iff_isTransitiveElem

lemma assocSet_eq_meetAssocSet : assocSet α = meetAssocSet α :=
  assocSet_eq_transitiveSet.trans meetAssocSet_eq_transitiveSet.symm

lemma meetAssocSet_eq_joinAssocSet : meetAssocSet α = joinAssocSet α :=
  meetAssocSet_eq_transitiveSet.trans joinAssocSet_eq_transitiveSet.symm
end IsModularTrellis

namespace Psoset.IsPseudoChainType
section PseudoChainPsoset
variable {α : Type*} [LE α] [LT α] [Psoset α] {a : α}

private lemma le_or_ge_of_isTransitiveElem (h : Psoset.IsPseudoChainType α)
    (ha : Psoset.IsTransitiveElem a) (x : α) : a ≤ x ∨ x ≤ a :=
  ((Psoset.isPseudoChainType_iff α).mp h a x).imp ha.1.le_of_reach ha.2.1.le_of_reach
end PseudoChainPsoset

section PseudoChainMeet
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {a : α}

private lemma isMeetAssocElem_of_isTransitiveElem (h : Psoset.IsPseudoChainType α)
    (ha : Psoset.IsTransitiveElem a) : IsMeetAssocElem a :=
  isMeetAssocElem_iff.mpr fun x y ↦ by
    rcases h.le_or_ge_of_isTransitiveElem ha x with hax | hxa <;>
      rcases h.le_or_ge_of_isTransitiveElem ha y with hay | hya
    · rw [MeetSemiTrellis.inf_eq_left_iff.mpr hax, MeetSemiTrellis.inf_eq_left_iff.mpr hay,
        MeetSemiTrellis.inf_eq_left_iff.mpr (MeetSemiTrellis.le_inf a x y hax hay)]
    · rw [MeetSemiTrellis.inf_eq_left_iff.mpr hax,
        MeetSemiTrellis.inf_eq_right_iff.mpr (ha.2.2 hya hax),
        MeetSemiTrellis.inf_eq_right_iff.mpr hya]
    · rw [MeetSemiTrellis.inf_eq_right_iff.mpr hxa,
        MeetSemiTrellis.inf_eq_left_iff.mpr (ha.2.2 hxa hay),
        MeetSemiTrellis.inf_eq_right_iff.mpr hxa]
    · rw [MeetSemiTrellis.inf_eq_right_iff.mpr hxa,
        MeetSemiTrellis.inf_eq_right_iff.mpr (ha.2.1 (MeetSemiTrellis.inf_le_left x y) hxa)]

lemma isMeetAssocElem_iff_isTransitiveElem (h : Psoset.IsPseudoChainType α) :
    IsMeetAssocElem a ↔ Psoset.IsTransitiveElem a :=
  ⟨IsMeetAssocElem.isTransitiveElem, h.isMeetAssocElem_of_isTransitiveElem⟩

lemma meetAssocSet_eq_transitiveSet (h : Psoset.IsPseudoChainType α) :
    meetAssocSet α = Psoset.transitiveSet α :=
  Set.ext fun _ ↦ h.isMeetAssocElem_iff_isTransitiveElem
end PseudoChainMeet

section PseudoChainJoin
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] {a : α}

lemma isJoinAssocElem_iff_isTransitiveElem (h : Psoset.IsPseudoChainType α) :
    IsJoinAssocElem a ↔ Psoset.IsTransitiveElem a := by
  rw [← isMeetAssocElem_toDual_iff,
    (Psoset.isPseudoChainType_orderDual_iff.mpr h).isMeetAssocElem_iff_isTransitiveElem,
    Psoset.isTransitiveElem_toDual_iff]

lemma joinAssocSet_eq_transitiveSet (h : Psoset.IsPseudoChainType α) :
    joinAssocSet α = Psoset.transitiveSet α :=
  Set.ext fun _ ↦ h.isJoinAssocElem_iff_isTransitiveElem
end PseudoChainJoin

section PseudoChainTrellis
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] {a : α}

/-- **Skala's `Ass = tr` theorem for pseudo-chain trellises**: an element of a pseudo-chain trellis
is associative if and only if it is transitive. -/
theorem isAssocElem_iff_isTransitiveElem (h : Psoset.IsPseudoChainType α) :
    IsAssocElem a ↔ Psoset.IsTransitiveElem a := by
  rw [isAssocElem_iff, h.isMeetAssocElem_iff_isTransitiveElem,
    h.isJoinAssocElem_iff_isTransitiveElem, and_self]

lemma assocSet_eq_transitiveSet (h : Psoset.IsPseudoChainType α) :
    assocSet α = Psoset.transitiveSet α := Set.ext fun _ ↦ h.isAssocElem_iff_isTransitiveElem

lemma assocSet_eq_meetAssocSet (h : Psoset.IsPseudoChainType α) : assocSet α = meetAssocSet α :=
  h.assocSet_eq_transitiveSet.trans h.meetAssocSet_eq_transitiveSet.symm

lemma meetAssocSet_eq_joinAssocSet (h : Psoset.IsPseudoChainType α) :
    meetAssocSet α = joinAssocSet α :=
  h.meetAssocSet_eq_transitiveSet.trans h.joinAssocSet_eq_transitiveSet.symm
end PseudoChainTrellis
end Psoset.IsPseudoChainType

end Order

end PaperLib
