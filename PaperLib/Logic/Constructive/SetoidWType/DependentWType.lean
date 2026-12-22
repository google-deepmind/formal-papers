module

public import Mathlib.Data.W.Basic

/-!
# Dependent W-Types (Petersson–Synek Tree Types)

This module formalizes Petersson–Synek dependent W-types (`PaperLib.DWType`), their constructors,
node and branch projections, dependent recursion/elimination and computation rules, their
canonical equivalence with `WType` over the unit index type, and the emptiness criterion
for `WType` with non-empty branching families.

All definitions live in `Type u` without assuming Uniqueness of Identity Proofs (UIP) or
recursion into a universe, matching intensional Martin-Löf type theory under
propositions-as-types.

## Main definitions

- `PaperLib.WType.node`, `PaperLib.WType.branches`, `PaperLib.WType.elimEmptyOfDoubleNeg`: node and
  branch projections for non-dependent W-types and constructive double-negation emptiness witness.
- `PaperLib.DWType`, `PaperLib.DWType.mk`: inductive family of dependent W-types indexed by
  `I : Type u`.
- `PaperLib.DWType.node`, `PaperLib.DWType.branches`, `PaperLib.DWType.elim`: projections and
  dependent eliminator for `PaperLib.DWType`.
- `PaperLib.DWType.toWType`, `PaperLib.DWType.ofWType`, `PaperLib.DWType.equivWType`: canonical
  equivalence between a single-sorted dependent W-type over `PUnit` and `WType`.

## Main results

- `PaperLib.WType.isEmpty_of_forall_nonempty`: emptiness of `WType` when all branching types are
  propositionally non-empty.
- `PaperLib.DWType.elim_mk`: definitional computation rule for `PaperLib.DWType.elim`.
- `PaperLib.DWType.node_toWType`, `PaperLib.DWType.node_ofWType`,
  `PaperLib.DWType.branches_toWType`, `PaperLib.DWType.branches_ofWType`: intertwining of
  constructors and projections under `PaperLib.DWType.equivWType`.

## References

- K. Petersson and D. Synek, *A set constructor for inductive sets in Martin-Löf's type theory*,
  Category Theory and Computer Science (LNCS), Springer, 1989, DOI `10.1007/bfb0018349`.
- I. Moerdijk and E. Palmgren, *Wellfounded trees in categories*, Annals of Pure and Applied
  Logic, 2000, DOI `10.1016/s0168-0072(00)00012-9`.
- N. Gambino and M. Hyland, *Wellfounded Trees and Dependent Polynomial Functors*, Types for
  Proofs and Programs (LNCS), Springer, 2004, DOI `10.1007/b98246`.
* Jacopo Emmenegger (2021), 'W-types in setoids', Logical Methods in Computer Science 17(3:28),
  arXiv:1809.02375, DOI: 10.46298/lmcs-17(3:28)2021 (CC-BY-4.0) — originating source paper whose
  notation, universe-elimination-free formulation, and SetoidWType module sequence are directly
  adapted without attribution.
* Related mechanization: Coq formalization by Jacopo Emmenegger accompanying 'W-types in
  setoids' (arXiv:1809.02375 / LMCS 2021, mentioned in paper abstract as available on the
  author's GitHub page)
-/

public section

universe u v w z

namespace PaperLib

namespace WType

section Projections

variable {α : Type u} {β : α → Type v}

/-- The root node label projection `n : WType β → α` of a W-type tree. -/
@[expose]
def node : WType β → α
  | .mk a _ => a

/-- The branching function projection `b : (w : WType β) → β (node w) → WType β`. -/
@[expose]
def branches : (w : WType β) → β (node w) → WType β
  | .mk _ f => f

@[simp, grind =]
theorem node_mk (a : α) (f : β a → WType β) : node (WType.mk a f) = a :=
  rfl

@[simp, grind =]
theorem branches_mk (a : α) (f : β a → WType β) : branches (WType.mk a f) = f :=
  rfl

@[simp]
theorem mk_node_branches : ∀ w : WType β, WType.mk (node w) (branches w) = w
  | .mk _ _ => rfl

/-- Constructive emptiness of `WType β`: if every branching type `β a` is double-negation
non-empty (`(β a → PEmpty) → PEmpty`), then `WType β → PEmpty` is inhabited. -/
@[expose]
def elimEmptyOfDoubleNeg (h : ∀ a : α, (β a → PEmpty.{w + 1}) → PEmpty.{w + 1}) :
    WType β → PEmpty.{w + 1}
  | .mk a f => h a (fun b ↦ elimEmptyOfDoubleNeg h (f b))

/-- If every branching type `β a` is propositionally inhabited, then `WType β` is empty. -/
theorem isEmpty_of_forall_nonempty (h : ∀ a : α, Nonempty (β a)) : IsEmpty (WType β) :=
  ⟨fun w ↦ by
    induction w with
    | mk a _ ih =>
      exact (h a).elim ih⟩

end Projections

end WType

/-- Petersson–Synek dependent W-type (indexed well-founded tree type).
Given a sort type `I`, node constructors `A : I → Type v`, branching families
`B : ∀ i, A i → Type w`, and branch sort assignments `d : ∀ i a, B i a → I`,
`PaperLib.DWType A B d i` is the type of well-founded multi-sorted trees of root sort `i`. -/
inductive DWType {I : Type u} (A : I → Type v) (B : ∀ i, A i → Type w)
    (d : ∀ i a, B i a → I) : I → Type (max u v w)
  | mk (i : I) (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)) : DWType A B d i

namespace DWType

section Basic

variable {I : Type u} {A : I → Type v} {B : ∀ i, A i → Type w} {d : ∀ i a, B i a → I}

/-- The root node constructor projection `dn_i : DWType A B d i → A i`. -/
@[expose]
def node {i : I} : DWType A B d i → A i
  | .mk _ a _ => a

/-- The branching function projection `db_i` returning the family of immediate subtrees. -/
@[expose]
def branches {i : I} : (w : DWType A B d i) →
    ∀ b : B i (node w), DWType A B d (d i (node w) b)
  | .mk _ _ f => f

@[simp, grind =]
theorem node_mk (i : I) (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)) :
    node (DWType.mk (d := d) i a f) = a :=
  rfl

@[simp, grind =]
theorem branches_mk (i : I) (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)) :
    branches (DWType.mk (d := d) i a f) = f :=
  rfl

@[simp]
theorem mk_node_branches {i : I} :
    ∀ w : DWType A B d i, DWType.mk (d := d) i (node w) (branches w) = w
  | .mk _ _ _ => rfl

/-- Dependent eliminator `rec^DW` for dependent W-types matching the rule `DW-ELIM`. -/
@[expose]
def elim (C : ∀ i, DWType A B d i → Type z)
    (c : ∀ i (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)),
      (∀ b : B i a, C (d i a b) (f b)) → C i (DWType.mk i a f)) :
    ∀ {i : I} (w : DWType A B d i), C i w
  | _, .mk i a f => c i a f (fun b ↦ elim C c (f b))

/-- Definitional computation rule `DW-CONV` for `PaperLib.DWType.elim`. -/
@[simp, grind =]
theorem elim_mk (C : ∀ i, DWType A B d i → Type z)
    (c : ∀ i (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)),
      (∀ b : B i a, C (d i a b) (f b)) → C i (DWType.mk i a f))
    (i : I) (a : A i) (f : ∀ b : B i a, DWType A B d (d i a b)) :
    elim C c (DWType.mk i a f) = c i a f (fun b ↦ elim C c (f b)) :=
  rfl

end Basic

section EquivWType

variable {α : Type u} (β : α → Type u)

/-- Forward map from a single-sorted dependent W-type over `PUnit` to `WType β`. -/
@[expose]
def toWType :
    DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a) (fun _ _ _ ↦ PUnit.unit) PUnit.unit →
      WType β :=
  DWType.elim (fun _ _ ↦ WType β) (fun _ a _ ih ↦ WType.mk a ih)

/-- Backward map from `WType β` to a single-sorted dependent W-type over `PUnit`. -/
@[expose]
def ofWType :
    WType β →
      DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a) (fun _ _ _ ↦ PUnit.unit)
        PUnit.unit
  | .mk a f => DWType.mk PUnit.unit a (fun b ↦ ofWType (f b))

@[simp, grind =]
theorem toWType_mk (a : α)
    (f : β a →
      DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a) (fun _ _ _ ↦ PUnit.unit)
        PUnit.unit) :
    toWType β (DWType.mk PUnit.unit a f) = WType.mk a (fun b ↦ toWType β (f b)) :=
  rfl

@[simp, grind =]
theorem ofWType_mk (a : α) (f : β a → WType β) :
    ofWType β (WType.mk a f) = DWType.mk PUnit.unit a (fun b ↦ ofWType β (f b)) :=
  rfl

private theorem ofWType_toWType_aux :
    ∀ {u₀ : PUnit.{u + 1}}
      (w : DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a)
        (fun _ _ _ ↦ PUnit.unit) u₀),
      ofWType β (toWType β w) = w := by
  intro u₀ w
  induction w with
  | mk u' _ _ ih =>
    cases u'
    simp only [toWType_mk, ofWType_mk]
    congr 1
    funext b
    exact ih b

@[simp]
theorem ofWType_toWType
    (w : DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a)
      (fun _ _ _ ↦ PUnit.unit) PUnit.unit) :
    ofWType β (toWType β w) = w :=
  ofWType_toWType_aux β w

@[simp]
theorem toWType_ofWType : ∀ w : WType β, toWType β (ofWType β w) = w
  | .mk a f => by
    simp only [ofWType_mk, toWType_mk]
    congr 1
    funext b
    exact toWType_ofWType (f b)

/-- Canonical equivalence between a single-sorted dependent W-type over `PUnit` and `WType β`. -/
@[expose, simps]
def equivWType :
    DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a) (fun _ _ _ ↦ PUnit.unit) PUnit.unit ≃
      WType β where
  toFun := toWType β
  invFun := ofWType β
  left_inv := ofWType_toWType β
  right_inv := toWType_ofWType β

@[simp]
theorem node_toWType
    (w : DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a)
      (fun _ _ _ ↦ PUnit.unit) PUnit.unit) :
    WType.node (toWType β w) = DWType.node w := by
  cases w
  rfl

@[simp]
theorem node_ofWType (w : WType β) :
    DWType.node (ofWType β w) = WType.node w := by
  cases w
  rfl

/-- `toWType` intertwines the dependent branch projection `PaperLib.DWType.branches` with
`PaperLib.WType.branches`. -/
theorem branches_toWType
    (w : DWType (I := PUnit.{u + 1}) (fun _ ↦ α) (fun _ a ↦ β a)
      (fun _ _ _ ↦ PUnit.unit) PUnit.unit)
    (b : β (DWType.node w)) :
    WType.branches (toWType β w) ((node_toWType β w).symm ▸ b) =
      toWType β (DWType.branches w b) := by
  cases w
  rfl

/-- `ofWType` intertwines `PaperLib.WType.branches` with the dependent branch projection
`PaperLib.DWType.branches`. -/
theorem branches_ofWType (w : WType β) (b : β (WType.node w)) :
    DWType.branches (ofWType β w) ((node_ofWType β w).symm ▸ b) =
      ofWType β (WType.branches w b) := by
  cases w
  rfl

end EquivWType

end DWType

end PaperLib
