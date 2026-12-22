/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Data.W.Basic

/-!
# The Plump Ordering on Well-Founded Trees (`WType`)

This module defines and develops Taylor and Shulman's *plump ordering* (`WType.PlumpLt` and
`WType.PlumpLe`) on arbitrary Martin-Löf well-founded trees `WType β` at full universe generality
`{α : Type u} {β : α → Type v}`, proved under standard Lean axioms (with well-foundedness
established constructively without excluded middle or choice):

- mutual inductive definitions `WType.PlumpLt` and `WType.PlumpLe` characterized by
  `t < ⟨a, f⟩ ↔ ∃ x : β a, t ≤ f x` and `⟨a, f⟩ ≤ t ↔ ∀ x : β a, f x < t`;
- reflexivity of `WType.PlumpLe`, triple structural transitivity (`Le/Le`, `Lt/Le`, `Le/Lt`),
  `WType.PlumpLt x y → WType.PlumpLe x y`, and transitivity of `WType.PlumpLt`;
- constructive well-foundedness `WType.wellFounded_plumpLt`, yielding irreflexivity, asymmetry,
  and consistency (`WType.plumpLe_not_lt`, `WType.plumpLt_not_le`);
- upper-bound property of every tree over its immediate subtrees (`WType.child_plumpLt`), inclusion
  of `WType.IsChild` and its transitive closure in `WType.PlumpLt`, invariance under signature
  equivalences (`WType.mapEquiv`), and concrete non-trivial separation witnesses on binary-and-leaf
  trees (`WType.plumpExampleLeaf`, `WType.plumpExampleNode`).

## Main definitions

- `WType.PlumpLt`, `WType.PlumpLe`: mutually inductive strict and weak plump orderings on
  `WType β`.
- `WType.plumpExampleArity`, `WType.plumpExampleLeaf`, `WType.plumpExampleNode`: nullary-and-binary
  signature and witness trees for non-degenerate plump-order separation.

## Main results

- `WType.plumpLt_mk_iff`, `WType.plumpLe_mk_iff`, `WType.plumpLt_iff`, `WType.plumpLe_iff`:
  constructor and head/child characterizations of `WType.PlumpLt` and `WType.PlumpLe`.
- `WType.plumpLe_refl`, `WType.plumpLe_trans`, `WType.plumpLt_of_lt_of_le`,
  `WType.plumpLt_of_le_of_lt`, `WType.plumpLe_of_lt`, `WType.plumpLt_trans`: preorder and strict
  order transitivity laws.
- `WType.wellFounded_plumpLt`, `WType.plumpLt_irrefl`, `WType.plumpLt_asymm`,
  `WType.plumpLt_not_le`, `WType.plumpLe_not_lt`, `WType.isPreorder_plumpLe`: unconditional
  well-foundedness and antisymmetric compatibility.
- `WType.child_plumpLt`, `WType.child_plumpLt_mk`, `WType.isChild_subrelation_plumpLt`,
  `WType.transGen_isChild_subrelation_plumpLt`, `WType.mapEquiv_plumpLt_iff`,
  `WType.mapEquiv_plumpLe_iff`: relationship to `WType.child`, `WType.IsChild`, and
  `WType.mapEquiv`.
- `WType.plumpExampleLeaf_plumpLt_node`, `WType.not_plumpLe_plumpExampleNode_leaf`: non-degenerate
  separation witnesses on binary-and-leaf trees.

## References

- P. Taylor, *Intuitionistic sets and ordinals*, Journal of Symbolic Logic 61(3), 1996, 705–744.
  DOI: `10.2307/2275781`.
- P. Taylor, *Practical Foundations of Mathematics*, Cambridge Studies in Advanced Mathematics 59,
  Cambridge University Press, 1999. ISBN: `0-521-63107-6`, MR `1694820`.
- N. Kraus, F. Nordvall Forsberg, and C. Xu, *Connecting Constructive Notions of Ordinals in
  Homotopy Type Theory*, 46th International Symposium on Mathematical Foundations of Computer
  Science (MFCS 2021), LIPIcs 202. DOI: `10.4230/lipics.mfcs.2021.70`.
* Andrew M. Pitts, S. C. Steenkamp, *Constructing Initial Algebras Using Inflationary
  Iteration*, arXiv:2105.03252 (2021) (source licensed under CC BY 4.0).

## Tags

W-type, well-founded tree, plump ordering, plump ordinal, well-foundedness
-/

public section

universe u v u' v'

namespace WType

section PlumpDefinitions

variable {α : Type u} {β : α → Type v}

mutual
  /-- Strict plump ordering on well-founded trees `WType β`: `t` is strictly plump-below
  `⟨a, f⟩` if `t` is weakly plump-below `f x` for some immediate subtree index `x : β a`. -/
  inductive PlumpLt : WType β → WType β → Prop
    | intro {t : WType β} {a : α} {f : β a → WType β} (x : β a) :
        PlumpLe t (f x) → PlumpLt t ⟨a, f⟩

  /-- Weak plump ordering on well-founded trees `WType β`: `⟨a, f⟩` is weakly plump-below `t`
  if every immediate child `f x` is strictly plump-below `t`. -/
  inductive PlumpLe : WType β → WType β → Prop
    | intro {a : α} {f : β a → WType β} {t : WType β} :
        (∀ x : β a, PlumpLt (f x) t) → PlumpLe ⟨a, f⟩ t
end

/-- Constructor characterization of `WType.PlumpLt`: `PlumpLt t ⟨a, f⟩` holds if and only if
`PlumpLe t (f x)` for some `x : β a`. -/
@[simp, grind =]
theorem plumpLt_mk_iff (t : WType β) (a : α) (f : β a → WType β) :
    PlumpLt t ⟨a, f⟩ ↔ ∃ x : β a, PlumpLe t (f x) :=
  ⟨fun h ↦ by cases h with | intro x hx => exact ⟨x, hx⟩,
   fun ⟨x, hx⟩ ↦ PlumpLt.intro x hx⟩

/-- Constructor characterization of `WType.PlumpLe`: `PlumpLe ⟨a, f⟩ t` holds if and only if
`PlumpLt (f x) t` for all `x : β a`. -/
@[simp, grind =]
theorem plumpLe_mk_iff (a : α) (f : β a → WType β) (t : WType β) :
    PlumpLe ⟨a, f⟩ t ↔ ∀ x : β a, PlumpLt (f x) t :=
  ⟨fun h ↦ by cases h with | intro hx => exact hx,
   fun hx ↦ PlumpLe.intro hx⟩

/-- Head-and-child unfolding characterization of `WType.PlumpLt`. -/
theorem plumpLt_iff (t w : WType β) :
    PlumpLt t w ↔ ∃ x : β w.head, PlumpLe t (w.child x) := by
  cases w
  exact plumpLt_mk_iff t _ _

/-- Head-and-child unfolding characterization of `WType.PlumpLe`. -/
theorem plumpLe_iff (w t : WType β) :
    PlumpLe w t ↔ ∀ x : β w.head, PlumpLt (w.child x) t := by
  cases w
  exact plumpLe_mk_iff _ _ t

end PlumpDefinitions

section PreorderAndWellFounded

variable {α : Type u} {β : α → Type v}

/-- Reflexivity of the weak plump ordering `WType.PlumpLe`. -/
theorem plumpLe_refl (t : WType β) : PlumpLe t t := by
  induction t with
  | mk a f ih => exact PlumpLe.intro fun x ↦ PlumpLt.intro x (ih x)

private theorem plump_trans_aux (x : WType β) : ∀ y z : WType β,
    (PlumpLe x y → PlumpLe y z → PlumpLe x z) ∧
    (PlumpLt x y → PlumpLe y z → PlumpLt x z) ∧
    (PlumpLe x y → PlumpLt y z → PlumpLt x z) := by
  induction x with
  | mk a f ihx =>
    intro y z
    induction y generalizing z with
    | mk b g ihy =>
      induction z with
      | mk c h ihz =>
        refine ⟨fun hxy hyz ↦ ?_, fun hxy hyz ↦ ?_, fun hxy hyz ↦ ?_⟩
        · rw [plumpLe_mk_iff] at hxy ⊢
          exact fun i ↦ (ihx i ⟨b, g⟩ ⟨c, h⟩).2.1 (hxy i) hyz
        · obtain ⟨j, hxj⟩ := (plumpLt_mk_iff ⟨a, f⟩ b g).mp hxy
          have hgj : PlumpLt (g j) ⟨c, h⟩ := ((plumpLe_mk_iff b g ⟨c, h⟩).mp hyz) j
          exact (ihy j ⟨c, h⟩).2.2 hxj hgj
        · obtain ⟨k, hyk⟩ := (plumpLt_mk_iff ⟨b, g⟩ c h).mp hyz
          exact PlumpLt.intro k ((ihz k).1 hxy hyk)

/-- Transitivity of the weak plump ordering `WType.PlumpLe`. -/
theorem plumpLe_trans {x y z : WType β} (hxy : PlumpLe x y) (hyz : PlumpLe y z) :
    PlumpLe x z :=
  (plump_trans_aux x y z).1 hxy hyz

/-- Mixed transitivity: `PlumpLt x y` and `PlumpLe y z` yield `PlumpLt x z`. -/
theorem plumpLt_of_lt_of_le {x y z : WType β} (hxy : PlumpLt x y) (hyz : PlumpLe y z) :
    PlumpLt x z :=
  (plump_trans_aux x y z).2.1 hxy hyz

/-- Mixed transitivity: `PlumpLe x y` and `PlumpLt y z` yield `PlumpLt x z`. -/
theorem plumpLt_of_le_of_lt {x y z : WType β} (hxy : PlumpLe x y) (hyz : PlumpLt y z) :
    PlumpLt x z :=
  (plump_trans_aux x y z).2.2 hxy hyz

/-- Every strict plump relation implies the corresponding weak plump relation. -/
theorem plumpLe_of_lt {x y : WType β} (hxy : PlumpLt x y) : PlumpLe x y := by
  induction y generalizing x with
  | mk b g ih =>
    obtain ⟨j, hxj⟩ := (plumpLt_mk_iff x b g).mp hxy
    cases x with
    | mk a f =>
      refine PlumpLe.intro fun i ↦ ?_
      exact PlumpLt.intro j (ih j ((plumpLe_mk_iff a f (g j)).mp hxj i))

/-- Transitivity of the strict plump ordering `WType.PlumpLt`. -/
theorem plumpLt_trans {x y z : WType β} (hxy : PlumpLt x y) (hyz : PlumpLt y z) :
    PlumpLt x z :=
  plumpLt_of_le_of_lt (plumpLe_of_lt hxy) hyz

/-- Constructive well-foundedness of the strict plump ordering `WType.PlumpLt` on `WType β`
for any branching signature `(α, β)` without classical choice. -/
theorem wellFounded_plumpLt : WellFounded (PlumpLt (β := β)) := by
  refine ⟨fun y ↦ ?_⟩
  induction y with
  | mk b g ih =>
    refine Acc.intro _ fun x hx ↦ ?_
    obtain ⟨j, hxj⟩ := (plumpLt_mk_iff x b g).mp hx
    exact Acc.intro x fun z hzx ↦ (ih j).inv (plumpLt_of_lt_of_le hzx hxj)

/-- Irreflexivity of the strict plump ordering `WType.PlumpLt`. -/
theorem plumpLt_irrefl (x : WType β) : ¬ PlumpLt x x :=
  wellFounded_plumpLt.irrefl.irrefl x

/-- Asymmetry of the strict plump ordering `WType.PlumpLt`. -/
theorem plumpLt_asymm {x y : WType β} (h : PlumpLt x y) : ¬ PlumpLt y x :=
  fun hyx ↦ plumpLt_irrefl x (plumpLt_trans h hyx)

/-- If `x` is strictly plump-below `y`, then `y` cannot be weakly plump-below `x`. -/
theorem plumpLt_not_le {x y : WType β} (h : PlumpLt x y) : ¬ PlumpLe y x :=
  fun hyx ↦ plumpLt_irrefl y (plumpLt_of_le_of_lt hyx h)

/-- If `x` is weakly plump-below `y`, then `y` cannot be strictly plump-below `x`. -/
theorem plumpLe_not_lt {x y : WType β} (h : PlumpLe x y) : ¬ PlumpLt y x :=
  fun hyx ↦ plumpLt_not_le hyx h

/-- The weak plump ordering `WType.PlumpLe` is a preorder on `WType β`. -/
theorem isPreorder_plumpLe : IsPreorder (WType β) PlumpLe where
  refl := plumpLe_refl
  trans _ _ _ := plumpLe_trans

end PreorderAndWellFounded

section ChildrenAndEquiv

variable {α : Type u} {β : α → Type v} {α' : Type u'} {β' : α' → Type v'}

/-- Every immediate child `w.child i` of a tree `w : WType β` is strictly plump-below `w`. -/
theorem child_plumpLt (w : WType β) (i : β w.head) : PlumpLt (w.child i) w := by
  cases w with
  | mk a f => exact PlumpLt.intro i (plumpLe_refl (f i))

/-- Constructor form of `WType.child_plumpLt`: every branch `f i` is strictly plump-below
`WType.mk a f`. -/
theorem child_plumpLt_mk (a : α) (f : β a → WType β) (i : β a) :
    PlumpLt (f i) ⟨a, f⟩ :=
  PlumpLt.intro i (plumpLe_refl (f i))

/-- The direct child relation `WType.IsChild` refines the strict plump ordering `WType.PlumpLt`. -/
theorem isChild_subrelation_plumpLt : Subrelation (IsChild (β := β)) (PlumpLt (β := β)) := by
  intro x y h
  obtain ⟨i, rfl⟩ := h
  exact child_plumpLt y i

/-- The transitive proper-subtree relation `Relation.TransGen WType.IsChild` refines
`WType.PlumpLt`. -/
theorem transGen_isChild_subrelation_plumpLt :
    Subrelation (Relation.TransGen (IsChild (β := β))) (PlumpLt (β := β)) := by
  intro x y h
  induction h with
  | single hxy => exact isChild_subrelation_plumpLt hxy
  | tail _ hyz ih => exact plumpLt_trans ih (isChild_subrelation_plumpLt hyz)

private theorem mapEquiv_plump_iff_aux (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (x y : WType β) :
    (PlumpLe (mapEquiv eα eβ x) (mapEquiv eα eβ y) ↔ PlumpLe x y) ∧
    (PlumpLt (mapEquiv eα eβ x) (mapEquiv eα eβ y) ↔ PlumpLt x y) := by
  induction x generalizing y with
  | mk a f ihx =>
    induction y with
    | mk b g ihy =>
      constructor
      · simp only [mapEquiv_mk, plumpLe_mk_iff]
        refine ⟨fun h i ↦ (ihx i ⟨b, g⟩).2.mp ?_,
          fun h j ↦ (ihx ((eβ a).symm j) ⟨b, g⟩).2.mpr (h ((eβ a).symm j))⟩
        simpa using h (eβ a i)
      · simp only [mapEquiv_mk, plumpLt_mk_iff]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨(eβ b).symm j, (ihy ((eβ b).symm j)).1.mp hj⟩,
          fun ⟨i, hi⟩ ↦ ⟨eβ b i, ?_⟩⟩
        simpa using (ihy i).1.mpr hi

/-- Signature equivalences `WType.mapEquiv` reflect and preserve `WType.PlumpLt`. -/
theorem mapEquiv_plumpLt_iff (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (x y : WType β) :
    PlumpLt (mapEquiv eα eβ x) (mapEquiv eα eβ y) ↔ PlumpLt x y :=
  (mapEquiv_plump_iff_aux eα eβ x y).2

/-- Signature equivalences `WType.mapEquiv` reflect and preserve `WType.PlumpLe`. -/
theorem mapEquiv_plumpLe_iff (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (x y : WType β) :
    PlumpLe (mapEquiv eα eβ x) (mapEquiv eα eβ y) ↔ PlumpLe x y :=
  (mapEquiv_plump_iff_aux eα eβ x y).1

end ChildrenAndEquiv

section IntendedDomainWitness

/-- Canonical branching family over `Bool` with one nullary leaf symbol (`false`) and one binary
node symbol (`true`). -/
@[expose] def plumpExampleArity : Bool → Type
  | false => PEmpty
  | true => Bool

/-- Leaf tree in the nullary-and-binary witness signature `WType.plumpExampleArity`. -/
@[expose] def plumpExampleLeaf : WType plumpExampleArity :=
  ⟨false, PEmpty.elim⟩

/-- Binary node combining two trees in `WType.plumpExampleArity`. -/
@[expose] def plumpExampleNode (l r : WType plumpExampleArity) : WType plumpExampleArity :=
  ⟨true, fun b ↦ match b with | true => l | false => r⟩

/-- The leaf tree lies strictly plump-below any binary node built from two leaves. -/
theorem plumpExampleLeaf_plumpLt_node :
    PlumpLt plumpExampleLeaf (plumpExampleNode plumpExampleLeaf plumpExampleLeaf) :=
  child_plumpLt_mk (β := plumpExampleArity) true
    (fun b : plumpExampleArity true ↦
      match b with | true => plumpExampleLeaf | false => plumpExampleLeaf)
    (true : Bool)

/-- A binary node over leaves is not weakly plump-below the leaf tree. -/
theorem not_plumpLe_plumpExampleNode_leaf :
    ¬ PlumpLe (plumpExampleNode plumpExampleLeaf plumpExampleLeaf) plumpExampleLeaf :=
  plumpLt_not_le plumpExampleLeaf_plumpLt_node

end IntendedDomainWitness

end WType
