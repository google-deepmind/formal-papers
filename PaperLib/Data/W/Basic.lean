module

public import Mathlib.Data.W.Basic
public import Mathlib.SetTheory.ZFC.PSet

/-!
# Root Projections, Direct Subtrees, Signature Morphisms, and Pre-Set Equivalence for `WType`

This module develops foundational structural operations on Martin-Löf well-founded trees `WType β`
at full universe generality `{α : Type u} {β : α → Type v}`:

- root-label and child-family projections `WType.head` and `WType.child` with constructor-eta
  expansion `WType.mk_head_child`;
- the direct subtree relation `WType.IsChild`, unconditional well-foundedness
  `WType.wellFounded_isChild` (without finiteness hypotheses on the branching family `β`),
  `WellFoundedRelation (WType β)`, irreflexivity, asymmetry, and well-foundedness of the transitive
  proper-subtree closure `Relation.TransGen WType.IsChild`;
- contravariant-arity polynomial signature morphisms `WType.map`, functoriality under identity and
  composition, and signature equivalences `WType.mapEquiv`;
- the canonical equivalence `WType.equivPSet : WType (id : Type u → Type u) ≃ PSet.{u}` identifying
  type-indexed trees with ZFC pre-sets.

## Main declarations

- `WType.head`, `WType.child`, `WType.mk_head_child`: root-label and immediate-subtree projections
  and eta identity.
- `WType.IsChild`, `WType.wellFounded_isChild`, `WType.instWellFoundedIsChild`,
  `WType.instWellFoundedRelation`, `WType.isChild_irrefl`, `WType.isChild_asymm`,
  `WType.wellFounded_transGen_isChild`: direct child relation and unconditional well-foundedness.
- `WType.map`, `WType.map_id`, `WType.map_comp`, `WType.mapEquiv`: polynomial functor change of
  signature and induced tree equivalences.
- `WType.equivPSet`: canonical equivalence `WType (id : Type u → Type u) ≃ PSet.{u}`.

## References

* Håkon Robbestad Gylterud, *From Multisets to Sets in Homotopy Type Theory*, arXiv:1612.05468
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u' v' u'' v''

namespace WType

section ProjectionsAndSubtrees

variable {α : Type u} {β : α → Type v}

/-- The root node label of a well-founded tree `w : WType β`. -/
def head : WType β → α
  | ⟨a, _⟩ => a

/-- Definitional characterization of `WType.head`. -/
lemma head_def (w : WType β) :
    w.head = match w with | ⟨a, _⟩ => a :=
  rfl

@[simp, grind =]
lemma head_mk (a : α) (f : β a → WType β) : (WType.mk a f).head = a :=
  rfl

/-- The immediate subtree family of `w : WType β`, indexed by `β w.head`. -/
def child : (w : WType β) → β w.head → WType β
  | ⟨_, f⟩ => f

/-- Definitional characterization of `WType.child`. -/
lemma child_def (w : WType β) :
    w.child = match w with | ⟨_, f⟩ => f :=
  rfl

@[simp, grind =]
lemma child_mk (a : α) (f : β a → WType β) (i : β a) : (WType.mk a f).child i = f i :=
  rfl

/-- Eta-expansion reconstructing any `w : WType β` from `w.head` and `w.child`. -/
@[simp, grind =]
theorem mk_head_child : ∀ w : WType β, WType.mk w.head w.child = w
  | ⟨_, _⟩ => rfl

/-- Direct child relation on `WType β`: `IsChild x y` holds if and only if `x` is equal to
`y.child i` for some arity index `i : β y.head`. -/
def IsChild (x y : WType β) : Prop :=
  ∃ i : β y.head, y.child i = x

/-- Unfolding characterization of `WType.IsChild`. -/
lemma isChild_def (x y : WType β) :
    IsChild x y ↔ ∃ i : β y.head, y.child i = x :=
  Iff.rfl

@[simp, grind =]
lemma isChild_mk_iff (x : WType β) (a : α) (f : β a → WType β) :
    IsChild x (WType.mk a f) ↔ ∃ i : β a, f i = x :=
  Iff.rfl

/-- Every immediate subtree `w.child i` stands in the `WType.IsChild` relation to `w`. -/
lemma isChild_child (w : WType β) (i : β w.head) : IsChild (w.child i) w :=
  ⟨i, rfl⟩

/-- The direct child relation `WType.IsChild` is unconditionally well-founded on `WType β` without
any finiteness assumption on the branching types `β a`. -/
theorem wellFounded_isChild : WellFounded (IsChild (β := β)) := by
  refine ⟨fun w ↦ ?_⟩
  induction w with
  | mk a f ih =>
    refine Acc.intro _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := (isChild_mk_iff x a f).mp hx
    exact ih i

/-- Typeclass instance registering unconditional well-foundedness of `WType.IsChild`. -/
instance instWellFoundedIsChild : WellFounded (IsChild (β := β)) :=
  wellFounded_isChild

/-- Well-founded relation instance on `WType β` induced by `WType.IsChild`. -/
instance instWellFoundedRelation : WellFoundedRelation (WType β) :=
  ⟨IsChild, wellFounded_isChild⟩

/-- No `W`-tree is a direct child of itself. -/
theorem isChild_irrefl (w : WType β) : ¬ IsChild w w :=
  irrefl_of IsChild w

/-- The direct child relation on `WType β` is asymmetric. -/
theorem isChild_asymm {x y : WType β} (h : IsChild x y) : ¬ IsChild y x :=
  asymm_of IsChild h

/-- The transitive proper-subtree relation `Relation.TransGen WType.IsChild` is well-founded on
`WType β`. -/
theorem wellFounded_transGen_isChild : WellFounded (Relation.TransGen (IsChild (β := β))) :=
  wellFounded_isChild.transGen

end ProjectionsAndSubtrees

section SignatureMap

variable {α : Type u} {β : α → Type v} {α' : Type u'} {β' : α' → Type v'}
  {α'' : Type u''} {β'' : α'' → Type v''}

/-- Change-of-signature map between `W`-types induced by a covariant map `f : α → α'` on node
labels and contravariant arity reindexing maps `g a : β' (f a) → β a`. -/
def map (f : α → α') (g : ∀ a : α, β' (f a) → β a) : WType β → WType β'
  | ⟨a, c⟩ => ⟨f a, fun j ↦ map f g (c (g a j))⟩

/-- Structural unfolding of `WType.map` in terms of `WType.head` and `WType.child`. -/
lemma map_def (f : α → α') (g : ∀ a : α, β' (f a) → β a) (w : WType β) :
    w.map f g = WType.mk (f w.head) (fun j ↦ (w.child (g w.head j)).map f g) := by
  cases w
  rfl

@[simp, grind =]
lemma map_mk (f : α → α') (g : ∀ a : α, β' (f a) → β a) (a : α) (c : β a → WType β) :
    (WType.mk a c).map f g = WType.mk (f a) (fun j ↦ (c (g a j)).map f g) :=
  rfl

@[simp, grind =]
lemma head_map (f : α → α') (g : ∀ a : α, β' (f a) → β a) (w : WType β) :
    (w.map f g).head = f w.head := by
  cases w
  rfl

/-- Mapping along identity label and arity maps acts as the identity on `WType β`. -/
@[simp, grind =]
theorem map_id (w : WType β) : w.map id (fun _ ↦ id) = w := by
  induction w with
  | mk a c ih =>
    simp [ih]

/-- Functorial composition law for `WType.map` across two signature morphisms. -/
theorem map_comp (f₂ : α' → α'') (g₂ : ∀ a' : α', β'' (f₂ a') → β' a')
    (f₁ : α → α') (g₁ : ∀ a : α, β' (f₁ a) → β a) (w : WType β) :
    (w.map f₁ g₁).map f₂ g₂ = w.map (f₂ ∘ f₁) (fun a j ↦ g₁ a (g₂ (f₁ a) j)) := by
  induction w with
  | mk a c ih =>
    simp [ih]

private lemma mk_map_aux {a₁ a : α} (c : β a → WType β) (g₁ : β a₁ → β a) (h : a₁ = a)
    (hg : ∀ i : β a₁, g₁ i = h ▸ i) :
    WType.mk a₁ (fun i ↦ c (g₁ i)) = WType.mk a c := by
  subst h
  congr
  funext i
  exact congrArg c (hg i)

private lemma map_eq_self {f₀ : α → α} {g₀ : ∀ a : α, β (f₀ a) → β a}
    (hf : ∀ a : α, f₀ a = a) (hg : ∀ (a : α) (i : β (f₀ a)), g₀ a i = hf a ▸ i)
    (w : WType β) : w.map f₀ g₀ = w := by
  induction w with
  | mk a c ih =>
    rw [map_mk]
    simp only [ih]
    exact mk_map_aux c (g₀ a) (hf a) (hg a)

private lemma symm_cast_apply {a₁ a : α} (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a))
    (h₁ : a₁ = a) (h₂ : eα a₁ = eα a) (i : β a₁) :
    (eβ a).symm (h₂ ▸ eβ a₁ i) = h₁ ▸ i := by
  subst h₁
  have h₂_rfl : h₂ = rfl := Subsingleton.elim h₂ rfl
  rw [h₂_rfl]
  exact (eβ a₁).symm_apply_apply i

/-- Equivalence `WType β ≃ WType β'` induced by an equivalence `eα : α ≃ α'` on node labels and
fiberwise equivalences `eβ a : β a ≃ β' (eα a)` on branching types. -/
def mapEquiv (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a)) : WType β ≃ WType β' where
  toFun := map eα (fun a ↦ (eβ a).symm)
  invFun := map eα.symm (fun a' i ↦ eα.apply_symm_apply a' ▸ eβ (eα.symm a') i)
  left_inv w := by
    rw [map_comp]
    refine map_eq_self eα.symm_apply_apply (fun a i ↦ ?_) w
    exact symm_cast_apply eα eβ (eα.symm_apply_apply a) (eα.apply_symm_apply (eα a)) i
  right_inv w' := by
    rw [map_comp]
    refine map_eq_self eα.apply_symm_apply (fun a' j ↦ ?_) w'
    change eα.apply_symm_apply a' ▸ eβ (eα.symm a') ((eβ (eα.symm a')).symm j) =
      eα.apply_symm_apply a' ▸ j
    rw [(eβ (eα.symm a')).apply_symm_apply j]

@[simp, grind =]
lemma mapEquiv_apply (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a)) (w : WType β) :
    mapEquiv eα eβ w = w.map eα (fun a ↦ (eβ a).symm) :=
  rfl

@[simp, grind =]
lemma mapEquiv_symm_apply (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a)) (w' : WType β') :
    (mapEquiv eα eβ).symm w' =
      w'.map eα.symm (fun a' i ↦ eα.apply_symm_apply a' ▸ eβ (eα.symm a') i) :=
  rfl

/-- Constructor evaluation formula for `WType.mapEquiv` in terms of recursive `WType.mapEquiv`
applications. -/
lemma mapEquiv_mk (eα : α ≃ α') (eβ : ∀ a : α, β a ≃ β' (eα a)) (a : α) (c : β a → WType β) :
    mapEquiv eα eβ (WType.mk a c) =
      WType.mk (eα a) (fun j ↦ mapEquiv eα eβ (c ((eβ a).symm j))) :=
  rfl

end SignatureMap

section EquivPSet

/-- Recursive conversion of a well-founded tree in `WType (id : Type u → Type u)` to a pre-set
`PSet.{u}`. -/
def toPSet : WType (id : Type u → Type u) → PSet.{u}
  | ⟨α, f⟩ => ⟨α, fun a ↦ toPSet (f a)⟩

lemma toPSet_mk (α : Type u) (f : α → WType (id : Type u → Type u)) :
    toPSet (WType.mk α f) = PSet.mk α (fun a ↦ toPSet (f a)) :=
  rfl

/-- Recursive conversion of a pre-set `PSet.{u}` to a well-founded tree in
`WType (id : Type u → Type u)`. -/
def ofPSet : PSet.{u} → WType (id : Type u → Type u)
  | ⟨α, A⟩ => ⟨α, fun a ↦ ofPSet (A a)⟩

lemma ofPSet_mk (α : Type u) (A : α → PSet.{u}) :
    ofPSet (PSet.mk α A) = WType.mk α (fun a ↦ ofPSet (A a)) :=
  rfl

/-- `WType.ofPSet` is a left inverse to `WType.toPSet`. -/
theorem ofPSet_toPSet : ∀ w : WType (id : Type u → Type u), ofPSet (toPSet w) = w
  | ⟨α, f⟩ => by
    dsimp [toPSet, ofPSet]
    congr
    funext a
    exact ofPSet_toPSet (f a)

/-- `WType.toPSet` is a left inverse to `WType.ofPSet`. -/
theorem toPSet_ofPSet : ∀ p : PSet.{u}, toPSet (ofPSet p) = p
  | ⟨α, A⟩ => by
    dsimp [toPSet, ofPSet]
    congr
    funext a
    exact toPSet_ofPSet (A a)

/-- Canonical equivalence between the type-indexed `W`-type `WType (id : Type u → Type u)` and the
type `PSet.{u}` of ZFC pre-sets in universe `u`. -/
def equivPSet : WType (id : Type u → Type u) ≃ PSet.{u} where
  toFun := toPSet
  invFun := ofPSet
  left_inv := ofPSet_toPSet
  right_inv := toPSet_ofPSet

lemma equivPSet_apply (w : WType (id : Type u → Type u)) : equivPSet w = toPSet w :=
  rfl

lemma equivPSet_symm_apply (p : PSet.{u}) : equivPSet.symm p = ofPSet p :=
  rfl

@[simp, grind =]
lemma equivPSet_mk (α : Type u) (f : α → WType (id : Type u → Type u)) :
    equivPSet (WType.mk α f) = PSet.mk α (fun a ↦ equivPSet (f a)) :=
  rfl

@[simp, grind =]
lemma equivPSet_symm_mk (α : Type u) (A : α → PSet.{u}) :
    equivPSet.symm (PSet.mk α A) = WType.mk α (fun a ↦ equivPSet.symm (A a)) :=
  rfl

@[simp, grind =]
lemma equivPSet_type (w : WType (id : Type u → Type u)) :
    (equivPSet w).«Type» = w.head := by
  cases w
  rfl

@[simp, grind =]
lemma head_equivPSet_symm (p : PSet.{u}) :
    (equivPSet.symm p).head = p.«Type» := by
  cases p
  rfl

@[simp, grind =]
lemma equivPSet_func (w : WType (id : Type u → Type u)) (i : (equivPSet w).«Type») :
    (equivPSet w).Func i = equivPSet (w.child (equivPSet_type w ▸ i)) := by
  cases w
  rfl

@[simp, grind =]
lemma child_equivPSet_symm (p : PSet.{u}) (i : (equivPSet.symm p).head) :
    (equivPSet.symm p).child i = equivPSet.symm (p.Func (head_equivPSet_symm p ▸ i)) := by
  cases p
  rfl

end EquivPSet

end WType
