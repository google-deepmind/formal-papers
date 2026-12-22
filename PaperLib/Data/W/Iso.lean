module

public import PaperLib.Data.W.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finite.Perm

/-!
# Tree Isomorphism Groupoids, Child Occurrences, Groupoid Yoneda, and Extensional `W`-Trees

This module develops the proof-relevant isomorphism groupoid `WType.Iso`, the child-occurrence
probe bifunctor `WType.ChildOcc`, the Groupoid Yoneda (multiset extensionality) equivalence, and
the theory of hereditarily extensional (`Set`-like) `W`-trees at full universe generality
`{α : Type u} {β : α → Type v}`:

- `WType.Iso`: recursive tree isomorphism type `Iso x y : Type (max u v)` with projections
  `Iso.indexEquiv` and `Iso.childIso`, constructor `Iso.mkIso`, extensionality `Iso.ext`,
  sigma-decomposition `WType.isoEquivSigma`, full groupoid structure (`Iso.refl`, `Iso.symm`,
  `Iso.trans`, `Iso.symmEquiv`), and isomorphism setoid `WType.isoSetoid`;
- `WType.ChildOcc`: immediate-subtree occurrences `ChildOcc z x` of a probe tree `z` inside `x`,
  right probe transport `ChildOcc.transIso`, probe congruence `ChildOcc.congrLeft`, and left
  tree-isomorphism pushforward `Iso.childOccEquiv`;
- `WType.IsIsoNatural` and `WType.isoEquivNaturalChildOcc`: the Groupoid Yoneda equivalence
  identifying tree isomorphisms `Iso x y` with right-equivariant families of equivalences
  `∀ z, ChildOcc z x ≃ ChildOcc z y`, together with an algebraic finite-cardinality counterexample
  (`6` vs `720` on `WType.finNestedStar3`) proving sharpness of `WType.IsIsoNatural`;
- `WType.IsChildEmbedding`, `WType.ExtensionalWitness`, and `WType.IsExtensional`: hereditarily
  extensional `W`-trees, proof-irrelevance of `ExtensionalWitness`, rigidity
  `IsExtensional.subsingleton_iso`, pairwise child non-isomorphism characterization
  `WType.isChildEmbedding_iff_forall_iso_imp_eq`, and automatic iso-naturality yielding the
  unconstrained Yoneda equivalence `IsExtensional.isoEquivForallChildOcc`.

## Main declarations

- `WType.Iso`, `WType.Iso.indexEquiv`, `WType.Iso.childIso`, `WType.Iso.mkIso`, `WType.Iso.ext`,
  `WType.isoEquivSigma`, `WType.Iso.refl`, `WType.Iso.symm`, `WType.Iso.trans`,
  `WType.Iso.symmEquiv`, `WType.isoSetoid`: tree isomorphism groupoid and setoid.
- `WType.ChildOcc`, `WType.ChildOcc.transIso`, `WType.ChildOcc.congrLeft`,
  `WType.Iso.childOccEquiv`: child-occurrence bifunctoriality.
- `WType.IsIsoNatural`, `WType.Iso.isIsoNatural_childOccEquiv`, `WType.isoEquivNaturalChildOcc`:
  Groupoid Yoneda / multiset extensionality equivalence.
- `WType.finLeaf`, `WType.finStar3`, `WType.finNestedStar3`, `WType.natCard_iso_finNestedStar3`,
  `WType.natCard_childOccEquiv_finNestedStar3`,
  `WType.not_nonempty_iso_equiv_forall_childOccEquiv_finNestedStar3`: sharpness of
  `WType.IsIsoNatural`.
- `WType.IsChildEmbedding`, `WType.ExtensionalWitness`, `WType.IsExtensional`,
  `WType.instSubsingletonExtensionalWitness`, `WType.nonempty_extensionalWitness_iff`,
  `WType.IsExtensional.subsingleton_iso`, `WType.isChildEmbedding_iff_forall_iso_imp_eq`,
  `WType.IsExtensional.isoEquivForallChildOcc`: hereditarily extensional `W`-trees and collapse of
  naturality.

## References

* Håkon Robbestad Gylterud, *From Multisets to Sets in Homotopy Type Theory*, arXiv:1612.05468
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace WType

section IsoGroupoid

variable {α : Type u} {β : α → Type v}

/-- Proof-relevant tree isomorphism groupoid on `WType β`: an isomorphism between `⟨a, f⟩` and
`⟨b, g⟩` consists of an equivalence `e : β a ≃ β b` of root branching types together with recursive
tree isomorphisms `Iso (f i) (g (e i))` for every `i : β a`. Note that root node labels `a` and `b`
need not be equal. -/
def Iso : WType β → WType β → Type (max u v)
  | ⟨a, f⟩, ⟨b, g⟩ => Σ e : β a ≃ β b, ∀ i : β a, Iso (f i) (g (e i))

/-- The root arity equivalence `β x.head ≃ β y.head` underlying a tree isomorphism `p : Iso x y`. -/
def Iso.indexEquiv : {x y : WType β} → Iso x y → (β x.head ≃ β y.head)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨e, _⟩ => e

/-- The recursive child isomorphism `Iso (x.child i) (y.child (p.indexEquiv i))` induced by
`p : Iso x y` at root branching index `i : β x.head`. -/
def Iso.childIso : {x y : WType β} → (p : Iso x y) → (i : β x.head) →
    Iso (x.child i) (y.child (p.indexEquiv i))
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, h⟩, i => h i

/-- Assemble a tree isomorphism `Iso x y` from a root branching equivalence
`e : β x.head ≃ β y.head` and a family of child isomorphisms
`h : ∀ i, Iso (x.child i) (y.child (e i))`. -/
def Iso.mkIso : {x y : WType β} → (e : β x.head ≃ β y.head) →
    (∀ i : β x.head, Iso (x.child i) (y.child (e i))) → Iso x y
  | ⟨_, _⟩, ⟨_, _⟩, e, h => ⟨e, h⟩

/-- Two tree isomorphisms `p, q : Iso x y` are equal when their root branching equivalences agree
and their child isomorphisms are heterogeneously equal at every index `i : β x.head`. -/
@[ext]
theorem Iso.ext {x y : WType β} {p q : Iso x y}
    (h₁ : p.indexEquiv = q.indexEquiv)
    (h₂ : ∀ i : β x.head, HEq (p.childIso i) (q.childIso i)) : p = q := by
  rcases x with ⟨a, f⟩
  rcases y with ⟨b, g⟩
  rcases p with ⟨e₁, c₁⟩
  rcases q with ⟨e₂, c₂⟩
  change e₁ = e₂ at h₁
  subst h₁
  congr
  funext i
  exact eq_of_heq (h₂ i)

@[simp, grind =]
lemma Iso.indexEquiv_mkIso {x y : WType β} (e : β x.head ≃ β y.head)
    (h : ∀ i : β x.head, Iso (x.child i) (y.child (e i))) :
    (Iso.mkIso e h).indexEquiv = e := by
  cases x; cases y; rfl

@[simp, grind =]
lemma Iso.childIso_mkIso {x y : WType β} (e : β x.head ≃ β y.head)
    (h : ∀ i : β x.head, Iso (x.child i) (y.child (e i))) (i : β x.head) :
    (Iso.mkIso e h).childIso i =
      congrArg y.child (DFunLike.congr_fun (Iso.indexEquiv_mkIso e h).symm i) ▸ h i := by
  cases x; cases y; rfl

@[simp, grind =]
theorem Iso.mkIso_eta {x y : WType β} (p : Iso x y) :
    Iso.mkIso p.indexEquiv p.childIso = p := by
  cases x; cases y; cases p; rfl

/-- Canonical sigma-type decomposition of `Iso x y` into a root arity equivalence
`e : β x.head ≃ β y.head` and a family of child isomorphisms. -/
def isoEquivSigma (x y : WType β) :
    Iso x y ≃ Σ e : β x.head ≃ β y.head, ∀ i : β x.head, Iso (x.child i) (y.child (e i)) where
  toFun p := ⟨p.indexEquiv, p.childIso⟩
  invFun s := Iso.mkIso s.1 s.2
  left_inv := Iso.mkIso_eta
  right_inv := fun ⟨_, _⟩ ↦ by cases x; cases y; rfl

@[simp, grind =]
lemma isoEquivSigma_apply (x y : WType β) (p : Iso x y) :
    isoEquivSigma x y p = ⟨p.indexEquiv, p.childIso⟩ :=
  rfl

@[simp, grind =]
lemma isoEquivSigma_symm_apply (x y : WType β)
    (s : Σ e : β x.head ≃ β y.head, ∀ i : β x.head, Iso (x.child i) (y.child (e i))) :
    (isoEquivSigma x y).symm s = Iso.mkIso s.1 s.2 :=
  rfl

/-- The identity tree automorphism `Iso x x`. -/
def Iso.refl : ∀ x : WType β, Iso x x
  | ⟨a, f⟩ => ⟨Equiv.refl (β a), fun i ↦ Iso.refl (f i)⟩

/-- The inverse tree isomorphism `Iso y x` of `p : Iso x y`. -/
def Iso.symm : {x y : WType β} → Iso x y → Iso y x
  | ⟨_, f⟩, ⟨_, g⟩, ⟨e, h⟩ =>
    ⟨e.symm, fun j ↦
      Eq.mp (congrArg (fun k ↦ Iso (g k) (f (e.symm j))) (e.apply_symm_apply j))
        (h (e.symm j)).symm⟩

/-- Diagrammatic composition of tree isomorphisms `p : Iso x y` and `q : Iso y z`. -/
def Iso.trans : {x y z : WType β} → Iso x y → Iso y z → Iso x z
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ =>
    ⟨e₁.trans e₂, fun i ↦ (h₁ i).trans (h₂ (e₁ i))⟩

@[simp, grind =]
lemma Iso.indexEquiv_refl (x : WType β) :
    (Iso.refl x).indexEquiv = Equiv.refl (β x.head) := by
  cases x; rfl

@[simp, grind =]
lemma Iso.indexEquiv_symm {x y : WType β} (p : Iso x y) :
    p.symm.indexEquiv = p.indexEquiv.symm := by
  cases x; cases y; cases p; rfl

@[simp, grind =]
lemma Iso.indexEquiv_trans {x y z : WType β} (p : Iso x y) (q : Iso y z) :
    (p.trans q).indexEquiv = p.indexEquiv.trans q.indexEquiv := by
  cases x; cases y; cases z; cases p; cases q; rfl

/-- Left identity law for composition of tree isomorphisms. -/
@[simp, grind =]
theorem Iso.refl_trans {x y : WType β} (p : Iso x y) :
    (Iso.refl x).trans p = p := by
  induction x generalizing y with
  | mk a f ih =>
    rcases y with ⟨b, g⟩
    rcases p with ⟨e, h⟩
    exact Iso.ext rfl fun i ↦ heq_of_eq (ih i (h i))

/-- Right identity law for composition of tree isomorphisms. -/
@[simp, grind =]
theorem Iso.trans_refl {x y : WType β} (p : Iso x y) :
    p.trans (Iso.refl y) = p := by
  induction x generalizing y with
  | mk a f ih =>
    rcases y with ⟨b, g⟩
    rcases p with ⟨e, h⟩
    exact Iso.ext rfl fun i ↦ heq_of_eq (ih i (h i))

/-- Associativity of composition of tree isomorphisms. -/
@[simp, grind =]
theorem Iso.trans_assoc {w x y z : WType β} (p : Iso w x) (q : Iso x y) (r : Iso y z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction w generalizing x y z with
  | mk a f ih =>
    rcases x with ⟨b, g⟩
    rcases y with ⟨c, k⟩
    rcases z with ⟨d, m⟩
    rcases p with ⟨e₁, h₁⟩
    rcases q with ⟨e₂, h₂⟩
    rcases r with ⟨e₃, h₃⟩
    exact Iso.ext rfl fun i ↦ heq_of_eq (ih i (h₁ i) (h₂ (e₁ i)) (h₃ (e₂ (e₁ i))))

private lemma symm_trans_child_heq {x₀ : WType β} {b : α} (g : β b → WType β) {j' j : β b}
    (hj : j' = j) (q : Iso x₀ (g j')) (hq : q.symm.trans q = Iso.refl (g j')) :
    HEq ((Eq.mp (congrArg (fun k ↦ Iso (g k) x₀) hj) q.symm).trans q) (Iso.refl (g j)) := by
  subst hj
  exact heq_of_eq hq

/-- Left inverse law `p.symm.trans p = Iso.refl y` in the tree isomorphism groupoid. -/
@[simp, grind =]
theorem Iso.symm_trans {x y : WType β} (p : Iso x y) :
    p.symm.trans p = Iso.refl y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with
    | mk b g =>
      cases p with
      | mk e h =>
        refine Iso.ext (Equiv.ext fun j ↦ e.apply_symm_apply j) fun j ↦ ?_
        exact symm_trans_child_heq g (e.apply_symm_apply j) (h (e.symm j))
          (ih (e.symm j) (h (e.symm j)))

/-- Right inverse law `p.trans p.symm = Iso.refl x` in the tree isomorphism groupoid. -/
@[simp, grind =]
theorem Iso.trans_symm {x y : WType β} (p : Iso x y) :
    p.trans p.symm = Iso.refl x := by
  calc
    p.trans p.symm
      = (Iso.refl x).trans (p.trans p.symm) := (Iso.refl_trans _).symm
    _ = (p.symm.symm.trans p.symm).trans (p.trans p.symm) := by rw [Iso.symm_trans p.symm]
    _ = p.symm.symm.trans (p.symm.trans (p.trans p.symm)) := Iso.trans_assoc _ _ _
    _ = p.symm.symm.trans ((p.symm.trans p).trans p.symm) := by rw [Iso.trans_assoc p.symm p]
    _ = p.symm.symm.trans ((Iso.refl y).trans p.symm) := by rw [Iso.symm_trans p]
    _ = p.symm.symm.trans p.symm := by rw [Iso.refl_trans]
    _ = Iso.refl x := Iso.symm_trans p.symm

/-- Involution law `p.symm.symm = p` for tree isomorphism inversion. -/
@[simp, grind =]
theorem Iso.symm_symm {x y : WType β} (p : Iso x y) :
    p.symm.symm = p := by
  calc
    p.symm.symm
      = p.symm.symm.trans (Iso.refl y) := (Iso.trans_refl _).symm
    _ = p.symm.symm.trans (p.symm.trans p) := by rw [Iso.symm_trans p]
    _ = (p.symm.symm.trans p.symm).trans p := (Iso.trans_assoc _ _ _).symm
    _ = (Iso.refl x).trans p := by rw [Iso.symm_trans p.symm]
    _ = p := Iso.refl_trans p

@[simp, grind =]
lemma Iso.symm_refl (x : WType β) : (Iso.refl x).symm = Iso.refl x := by
  calc
    (Iso.refl x).symm
      = (Iso.refl x).trans (Iso.refl x).symm := (Iso.refl_trans _).symm
    _ = Iso.refl x := Iso.trans_symm (Iso.refl x)

/-- Contravariance of `Iso.symm` over `Iso.trans`. -/
@[simp, grind =]
theorem Iso.symm_trans_rev {x y z : WType β} (p : Iso x y) (q : Iso y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  calc
    (p.trans q).symm
      = (p.trans q).symm.trans (Iso.refl x) := (Iso.trans_refl _).symm
    _ = (p.trans q).symm.trans (p.trans p.symm) := by rw [Iso.trans_symm p]
    _ = (p.trans q).symm.trans ((p.trans (Iso.refl y)).trans p.symm) := by rw [Iso.trans_refl p]
    _ = (p.trans q).symm.trans ((p.trans (q.trans q.symm)).trans p.symm) := by
          rw [Iso.trans_symm q]
    _ = (p.trans q).symm.trans (((p.trans q).trans q.symm).trans p.symm) := by
          rw [Iso.trans_assoc p q q.symm]
    _ = (p.trans q).symm.trans ((p.trans q).trans (q.symm.trans p.symm)) := by
          rw [Iso.trans_assoc (p.trans q) q.symm p.symm]
    _ = ((p.trans q).symm.trans (p.trans q)).trans (q.symm.trans p.symm) :=
          (Iso.trans_assoc _ _ _).symm
    _ = (Iso.refl z).trans (q.symm.trans p.symm) := by rw [Iso.symm_trans (p.trans q)]
    _ = q.symm.trans p.symm := Iso.refl_trans _

/-- Inversion equivalence `Iso x y ≃ Iso y x` in the tree isomorphism groupoid. -/
def Iso.symmEquiv (x y : WType β) : Iso x y ≃ Iso y x where
  toFun := Iso.symm
  invFun := Iso.symm
  left_inv := Iso.symm_symm
  right_inv := Iso.symm_symm

@[simp, grind =]
lemma Iso.symmEquiv_apply (x y : WType β) (p : Iso x y) :
    Iso.symmEquiv x y p = p.symm :=
  rfl

@[simp, grind =]
lemma Iso.symmEquiv_symm_apply (x y : WType β) (q : Iso y x) :
    (Iso.symmEquiv x y).symm q = q.symm :=
  rfl

variable (β) in
/-- Setoid on `WType β` identifying two trees when their isomorphism type `Iso x y` is nonempty. -/
def isoSetoid : Setoid (WType β) where
  r x y := Nonempty (Iso x y)
  iseqv :=
    { refl := fun x ↦ ⟨Iso.refl x⟩
      symm := fun ⟨p⟩ ↦ ⟨p.symm⟩
      trans := fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.trans q⟩ }

@[simp, grind =]
lemma isoSetoid_rel_iff {x y : WType β} :
    (isoSetoid β).r x y ↔ Nonempty (Iso x y) :=
  Iff.rfl

end IsoGroupoid

section ChildOcc

variable {α : Type u} {β : α → Type v}

/-- Type of occurrences of a probe tree `z : WType β` as an immediate child of `x : WType β` up to
tree isomorphism: an element of `ChildOcc z x` pairs a root branching index `i : β x.head` with a
tree isomorphism `Iso (x.child i) z`. -/
def ChildOcc (z x : WType β) : Type (max u v) :=
  Σ i : β x.head, Iso (x.child i) z

/-- Definitional characterization of `WType.ChildOcc`. -/
lemma childOcc_def (z x : WType β) :
    ChildOcc z x = (Σ i : β x.head, Iso (x.child i) z) :=
  rfl

/-- Construct a child occurrence `ChildOcc z x` from a branching index `i : β x.head` and a tree
isomorphism `p : Iso (x.child i) z`. -/
def ChildOcc.mkOcc {z x : WType β} (i : β x.head) (p : Iso (x.child i) z) : ChildOcc z x :=
  ⟨i, p⟩

/-- The root branching index `i : β x.head` of a child occurrence `occ : ChildOcc z x`. -/
def ChildOcc.index {z x : WType β} (occ : ChildOcc z x) : β x.head :=
  occ.1

/-- The witnessing tree isomorphism `Iso (x.child occ.index) z` of `occ : ChildOcc z x`. -/
def ChildOcc.iso {z x : WType β} (occ : ChildOcc z x) : Iso (x.child occ.index) z :=
  occ.2

@[simp, grind =]
lemma ChildOcc.index_mkOcc {z x : WType β} (i : β x.head) (p : Iso (x.child i) z) :
    (ChildOcc.mkOcc i p).index = i :=
  rfl

@[simp, grind =]
lemma ChildOcc.iso_mkOcc {z x : WType β} (i : β x.head) (p : Iso (x.child i) z) :
    (ChildOcc.mkOcc i p).iso = p :=
  rfl

@[simp, grind =]
lemma ChildOcc.mkOcc_eta {z x : WType β} (occ : ChildOcc z x) :
    ChildOcc.mkOcc occ.index occ.iso = occ := by
  cases occ
  rfl

/-- Extensionality for child occurrences `ChildOcc z x`. -/
@[ext]
theorem ChildOcc.ext {z x : WType β} {u v : ChildOcc z x}
    (h₁ : u.index = v.index) (h₂ : HEq u.iso v.iso) : u = v :=
  Sigma.ext h₁ h₂

/-- Right covariant transport of a child occurrence `occ : ChildOcc z₁ x` along a probe isomorphism
`q : Iso z₁ z₂`. -/
def ChildOcc.transIso {z₁ z₂ x : WType β} (occ : ChildOcc z₁ x) (q : Iso z₁ z₂) : ChildOcc z₂ x :=
  ⟨occ.index, occ.iso.trans q⟩

/-- Unfolding characterization of `WType.ChildOcc.transIso`. -/
lemma ChildOcc.transIso_def {z₁ z₂ x : WType β} (occ : ChildOcc z₁ x) (q : Iso z₁ z₂) :
    occ.transIso q = ChildOcc.mkOcc occ.index (occ.iso.trans q) :=
  rfl

@[simp, grind =]
lemma ChildOcc.index_transIso {z₁ z₂ x : WType β} (occ : ChildOcc z₁ x) (q : Iso z₁ z₂) :
    (occ.transIso q).index = occ.index :=
  rfl

@[simp, grind =]
lemma ChildOcc.iso_transIso {z₁ z₂ x : WType β} (occ : ChildOcc z₁ x) (q : Iso z₁ z₂) :
    (occ.transIso q).iso = occ.iso.trans q :=
  rfl

@[simp, grind =]
lemma ChildOcc.mkOcc_transIso {z₁ z₂ x : WType β} (i : β x.head) (r : Iso (x.child i) z₁)
    (q : Iso z₁ z₂) :
    (ChildOcc.mkOcc i r).transIso q = ChildOcc.mkOcc i (r.trans q) :=
  rfl

@[simp, grind =]
theorem ChildOcc.transIso_refl {z x : WType β} (occ : ChildOcc z x) :
    occ.transIso (Iso.refl z) = occ := by
  refine ChildOcc.ext rfl ?_
  exact heq_of_eq (Iso.trans_refl occ.iso)

@[simp, grind =]
theorem ChildOcc.transIso_trans {z₁ z₂ z₃ x : WType β} (occ : ChildOcc z₁ x) (q₁ : Iso z₁ z₂)
    (q₂ : Iso z₂ z₃) :
    (occ.transIso q₁).transIso q₂ = occ.transIso (q₁.trans q₂) := by
  refine ChildOcc.ext rfl ?_
  exact heq_of_eq (Iso.trans_assoc occ.iso q₁ q₂)

/-- Probe-change equivalence `ChildOcc z₁ x ≃ ChildOcc z₂ x` induced by `q : Iso z₁ z₂`. -/
def ChildOcc.congrLeft {z₁ z₂ : WType β} (q : Iso z₁ z₂) (x : WType β) :
    ChildOcc z₁ x ≃ ChildOcc z₂ x where
  toFun occ := occ.transIso q
  invFun occ := occ.transIso q.symm
  left_inv occ := by simp
  right_inv occ := by simp

@[simp, grind =]
lemma ChildOcc.congrLeft_apply {z₁ z₂ : WType β} (q : Iso z₁ z₂) (x : WType β)
    (occ : ChildOcc z₁ x) :
    ChildOcc.congrLeft q x occ = occ.transIso q :=
  rfl

@[simp, grind =]
lemma ChildOcc.congrLeft_symm_apply {z₁ z₂ : WType β} (q : Iso z₁ z₂) (x : WType β)
    (occ : ChildOcc z₂ x) :
    (ChildOcc.congrLeft q x).symm occ = occ.transIso q.symm :=
  rfl

private lemma pushChildOcc_refl {x z : WType β} (occ : ChildOcc z x) :
    ChildOcc.mkOcc ((Iso.refl x).indexEquiv occ.index)
      (((Iso.refl x).childIso occ.index).symm.trans occ.iso) = occ := by
  rcases x with ⟨a, f⟩
  rcases occ with ⟨i, r⟩
  change β a at i
  change Iso (f i) z at r
  refine ChildOcc.ext rfl ?_
  change HEq ((Iso.refl (f i)).symm.trans r) r
  exact heq_of_eq (by rw [Iso.symm_refl, Iso.refl_trans])

private lemma pushChildOcc_trans {w x y z : WType β} (p : Iso w x) (q : Iso x y)
    (occ : ChildOcc z w) :
    ChildOcc.mkOcc (q.indexEquiv (p.indexEquiv occ.index))
      ((q.childIso (p.indexEquiv occ.index)).symm.trans
        ((p.childIso occ.index).symm.trans occ.iso)) =
      ChildOcc.mkOcc ((p.trans q).indexEquiv occ.index)
        (((p.trans q).childIso occ.index).symm.trans occ.iso) := by
  rcases w with ⟨a, f⟩
  rcases x with ⟨b, g⟩
  rcases y with ⟨c, k⟩
  rcases p with ⟨e₁, h₁⟩
  rcases q with ⟨e₂, h₂⟩
  rcases occ with ⟨i, r⟩
  change β a at i
  change Iso (f i) z at r
  refine ChildOcc.ext rfl ?_
  change HEq
    ((h₂ (e₁ i)).symm.trans ((h₁ i).symm.trans r))
    (((h₁ i).trans (h₂ (e₁ i))).symm.trans r)
  exact heq_of_eq (by rw [Iso.symm_trans_rev, Iso.trans_assoc])

/-- Left pushforward equivalence `ChildOcc z x ≃ ChildOcc z y` along a tree isomorphism
`p : Iso x y`, mapping `⟨i, r⟩` to `⟨p.indexEquiv i, (p.childIso i).symm.trans r⟩`. -/
def Iso.childOccEquiv {x y : WType β} (p : Iso x y) (z : WType β) :
    ChildOcc z x ≃ ChildOcc z y where
  toFun occ := ChildOcc.mkOcc (p.indexEquiv occ.index) ((p.childIso occ.index).symm.trans occ.iso)
  invFun occ :=
    ChildOcc.mkOcc (p.symm.indexEquiv occ.index) ((p.symm.childIso occ.index).symm.trans occ.iso)
  left_inv occ := by
    dsimp only [ChildOcc.index_mkOcc, ChildOcc.iso_mkOcc]
    rw [pushChildOcc_trans p p.symm occ, Iso.trans_symm, pushChildOcc_refl]
  right_inv occ := by
    dsimp only [ChildOcc.index_mkOcc, ChildOcc.iso_mkOcc]
    rw [pushChildOcc_trans p.symm p occ, Iso.symm_trans, pushChildOcc_refl]

@[simp, grind =]
lemma Iso.index_childOccEquiv {x y : WType β} (p : Iso x y) (z : WType β) (occ : ChildOcc z x) :
    (p.childOccEquiv z occ).index = p.indexEquiv occ.index :=
  rfl

@[simp, grind =]
lemma Iso.iso_childOccEquiv {x y : WType β} (p : Iso x y) (z : WType β) (occ : ChildOcc z x) :
    (p.childOccEquiv z occ).iso = (p.childIso occ.index).symm.trans occ.iso :=
  rfl

@[simp, grind =]
lemma Iso.childOccEquiv_mkOcc {x y : WType β} (p : Iso x y) (z : WType β) (i : β x.head)
    (r : Iso (x.child i) z) :
    p.childOccEquiv z (ChildOcc.mkOcc i r) =
      ChildOcc.mkOcc (p.indexEquiv i) ((p.childIso i).symm.trans r) :=
  rfl

@[simp, grind =]
lemma Iso.childOccEquiv_symm {x y : WType β} (p : Iso x y) (z : WType β) :
    (p.childOccEquiv z).symm = p.symm.childOccEquiv z := by
  ext occ : 1
  rfl

@[simp, grind =]
lemma Iso.childOccEquiv_refl (x z : WType β) :
    (Iso.refl x).childOccEquiv z = Equiv.refl (ChildOcc z x) := by
  ext occ : 1
  exact pushChildOcc_refl occ

/-- Functoriality of `Iso.childOccEquiv` under composition of tree isomorphisms. -/
theorem Iso.childOccEquiv_trans {w x y : WType β} (p : Iso w x) (q : Iso x y) (z : WType β) :
    (p.trans q).childOccEquiv z = (p.childOccEquiv z).trans (q.childOccEquiv z) := by
  ext occ : 1
  exact (pushChildOcc_trans p q occ).symm

end ChildOcc

section Yoneda

variable {α : Type u} {β : α → Type v}

/-- Right-equivariance (iso-naturality) condition on a probe-indexed family of child-occurrence
equivalences `F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y`: transporting occurrences along any
probe isomorphism `q : Iso z₁ z₂` commutes with `F`. -/
def IsIsoNatural {x y : WType β} (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) : Prop :=
  ∀ ⦃z₁ z₂ : WType β⦄ (q : Iso z₁ z₂) (occ : ChildOcc z₁ x),
    F z₂ (occ.transIso q) = (F z₁ occ).transIso q

/-- Unfolding characterization of `WType.IsIsoNatural`. -/
lemma isIsoNatural_iff {x y : WType β} (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) :
    IsIsoNatural F ↔
      ∀ ⦃z₁ z₂ : WType β⦄ (q : Iso z₁ z₂) (occ : ChildOcc z₁ x),
        F z₂ (occ.transIso q) = (F z₁ occ).transIso q :=
  Iff.rfl

/-- Every tree isomorphism `p : Iso x y` induces an iso-natural family of child-occurrence
equivalences `p.childOccEquiv`. -/
theorem Iso.isIsoNatural_childOccEquiv {x y : WType β} (p : Iso x y) :
    IsIsoNatural p.childOccEquiv := by
  intro z₁ z₂ q occ
  refine ChildOcc.ext rfl ?_
  exact heq_of_eq (Iso.trans_assoc (p.childIso occ.index).symm occ.iso q).symm

/-- Pointwise inversion preserves `WType.IsIsoNatural`. -/
theorem IsIsoNatural.symm {x y : WType β} {F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y}
    (hF : IsIsoNatural F) : IsIsoNatural (fun z ↦ (F z).symm) := by
  intro z₁ z₂ q occ'
  apply (F z₂).injective
  rw [(F z₂).apply_symm_apply, hF q ((F z₁).symm occ'), (F z₁).apply_symm_apply]

private lemma inv_index_of_isIsoNatural {x y : WType β}
    {F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y} (hF : IsIsoNatural F) (i : β x.head) :
    (let u := ChildOcc.mkOcc i (Iso.refl (x.child i))
     let j := (F (x.child i) u).index
     ((F (y.child j)).symm (ChildOcc.mkOcc j (Iso.refl (y.child j)))).index) = i := by
  dsimp only
  set u : ChildOcc (x.child i) x := ChildOcc.mkOcc i (Iso.refl (x.child i))
  set v : ChildOcc (x.child i) y := F (x.child i) u
  set w : ChildOcc (y.child v.index) y := ChildOcc.mkOcc v.index (Iso.refl (y.child v.index))
  have hwv : w.transIso v.iso = v := by
    refine ChildOcc.ext rfl ?_
    exact heq_of_eq (by simp [w])
  have key : ((F (y.child v.index)).symm w).transIso v.iso = u := by
    rw [← hF.symm v.iso w, hwv]
    exact (F (x.child i)).symm_apply_apply u
  simpa [u] using congrArg ChildOcc.index key

/-- Root branching equivalence `β x.head ≃ β y.head` extracted from an iso-natural family of
child-occurrence equivalences `F : ∀ z, ChildOcc z x ≃ ChildOcc z y`. -/
def indexEquivOfNatural {x y : WType β}
    (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) (hF : IsIsoNatural F) :
    β x.head ≃ β y.head where
  toFun i := (F (x.child i) (ChildOcc.mkOcc i (Iso.refl (x.child i)))).index
  invFun j := ((F (y.child j)).symm (ChildOcc.mkOcc j (Iso.refl (y.child j)))).index
  left_inv i := by exact inv_index_of_isIsoNatural hF i
  right_inv j := by exact inv_index_of_isIsoNatural hF.symm j

/-- Tree isomorphism `Iso x y` reconstructed from an iso-natural family of child-occurrence
equivalences `F : ∀ z, ChildOcc z x ≃ ChildOcc z y`. -/
def isoOfNatural {x y : WType β}
    (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) (hF : IsIsoNatural F) : Iso x y :=
  Iso.mkIso (indexEquivOfNatural F hF)
    (fun i ↦ (F (x.child i) (ChildOcc.mkOcc i (Iso.refl (x.child i)))).iso.symm)

/-- **Groupoid Yoneda Equivalence (Multiset Extensionality for `W`-Trees):** tree isomorphisms
`Iso x y` are canonically equivalent to iso-natural families of probe equivalences
`∀ z : WType β, ChildOcc z x ≃ ChildOcc z y`. -/
def isoEquivNaturalChildOcc (x y : WType β) :
    Iso x y ≃ { F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y // IsIsoNatural F } where
  toFun p := ⟨p.childOccEquiv, p.isIsoNatural_childOccEquiv⟩
  invFun F := isoOfNatural F.val F.property
  left_inv p := by
    cases x with
    | mk a f =>
      cases y with
      | mk b g =>
        cases p with
        | mk e h =>
          refine Iso.ext rfl fun i ↦ ?_
          change HEq ((h i).symm.trans (Iso.refl (f i))).symm (h i)
          exact heq_of_eq (by rw [Iso.trans_refl, Iso.symm_symm])
  right_inv F := by
    rcases F with ⟨F, hF⟩
    apply Subtype.ext
    funext z
    ext occ : 1
    cases x with
    | mk a f =>
      cases y with
      | mk b g =>
        let i : β a := occ.index
        let r : Iso (f i) z := occ.iso
        have hdecomp :
            occ = (ChildOcc.mkOcc (x := WType.mk a f) i (Iso.refl (f i))).transIso r := by
          refine ChildOcc.ext rfl ?_
          change HEq r ((Iso.refl (f i)).trans r)
          exact heq_of_eq (Iso.refl_trans r).symm
        change (isoOfNatural F hF).childOccEquiv z occ = F z occ
        conv_rhs => rw [hdecomp, hF r]
        refine ChildOcc.ext rfl ?_
        change HEq
          ((F (f i) (ChildOcc.mkOcc i (Iso.refl (f i)))).iso.symm.symm.trans r)
          ((F (f i) (ChildOcc.mkOcc i (Iso.refl (f i)))).iso.trans r)
        exact heq_of_eq (by rw [Iso.symm_symm])

@[simp, grind =]
lemma isoEquivNaturalChildOcc_apply_coe {x y : WType β} (p : Iso x y) (z : WType β) :
    (isoEquivNaturalChildOcc x y p).val z = p.childOccEquiv z :=
  rfl

@[simp, grind =]
lemma indexEquiv_isoEquivNaturalChildOcc_symm_apply {x y : WType β}
    (F : { F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y // IsIsoNatural F }) (i : β x.head) :
    ((isoEquivNaturalChildOcc x y).symm F).indexEquiv i =
      (F.val (x.child i) (ChildOcc.mkOcc i (Iso.refl (x.child i)))).index := by
  cases x; cases y; rfl

@[simp, grind =]
lemma indexEquiv_symm_isoEquivNaturalChildOcc_symm_apply {x y : WType β}
    (F : { F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y // IsIsoNatural F }) (j : β y.head) :
    ((isoEquivNaturalChildOcc x y).symm F).indexEquiv.symm j =
      ((F.val (y.child j)).symm (ChildOcc.mkOcc j (Iso.refl (y.child j)))).index := by
  cases x; cases y; rfl

end Yoneda

section YonedaSharpness

/-- The empty-branching leaf `WType.mk 0 Fin.elim0` in `WType Fin` (representing `∅`). -/
def finLeaf : WType Fin :=
  WType.mk 0 Fin.elim0

/-- Definitional characterization of `WType.finLeaf`. -/
lemma finLeaf_def : finLeaf = WType.mk 0 Fin.elim0 :=
  rfl

/-- The height-`1` three-leaf star `WType.mk 3 (fun _ ↦ finLeaf)` in `WType Fin` (representing the
multiset `{∅, ∅, ∅}`). -/
def finStar3 : WType Fin :=
  WType.mk 3 (fun _ ↦ finLeaf)

/-- Definitional characterization of `WType.finStar3`. -/
lemma finStar3_def : finStar3 = WType.mk 3 (fun _ ↦ WType.mk 0 Fin.elim0) :=
  rfl

/-- The height-`2` unary wrapper `WType.mk 1 (fun _ ↦ finStar3)` in `WType Fin` (representing
`{{∅, ∅, ∅}}`), witnessing failure of the unconstrained Yoneda equivalence when `IsIsoNatural` is
omitted. -/
def finNestedStar3 : WType Fin :=
  WType.mk 1 (fun _ ↦ finStar3)

/-- Definitional characterization of `WType.finNestedStar3`. -/
lemma finNestedStar3_def :
    finNestedStar3 = WType.mk 1 (fun _ ↦ WType.mk 3 (fun _ ↦ WType.mk 0 Fin.elim0)) :=
  rfl

/-- The leaf `WType.finLeaf` has a unique self-isomorphism. -/
instance instUniqueIsoFinLeaf : Unique (Iso finLeaf finLeaf) where
  default := Iso.refl finLeaf
  uniq p :=
    Iso.ext (p := p) (q := Iso.refl finLeaf) (Equiv.ext fun i ↦ Fin.elim0 i) fun i ↦ Fin.elim0 i

/-- Automorphisms of `WType.finStar3` are canonically equivalent to `Equiv.Perm (Fin 3)`. -/
def isoFinStar3EquivPerm : Iso finStar3 finStar3 ≃ Equiv.Perm (Fin 3) where
  toFun p := p.indexEquiv
  invFun σ := Iso.mkIso σ (Function.const _ (Iso.refl finLeaf))
  left_inv p := by
    refine Iso.ext rfl fun i ↦ ?_
    exact heq_of_eq (@Subsingleton.elim (Iso finLeaf finLeaf) inferInstance
      (Iso.refl finLeaf) (p.childIso i))
  right_inv := by
    intro σ
    rfl

/-- Automorphisms of `WType.finNestedStar3` are canonically equivalent to `Equiv.Perm (Fin 3)`. -/
def isoFinNestedStar3EquivPerm : Iso finNestedStar3 finNestedStar3 ≃ Equiv.Perm (Fin 3) :=
  (show Iso finNestedStar3 finNestedStar3 ≃ Iso finStar3 finStar3 from
    { toFun := fun p ↦ p.childIso (0 : Fin 1)
      invFun := fun q ↦ Iso.mkIso (Equiv.refl (Fin 1)) (Function.const _ q)
      left_inv := fun p ↦ by
        refine Iso.ext (Equiv.ext fun (i : Fin 1) ↦ Subsingleton.elim (α := Fin 1) _ _)
          fun (i : Fin 1) ↦ ?_
        have hi : i = (0 : Fin 1) := Subsingleton.elim i (0 : Fin 1)
        subst hi
        rfl
      right_inv := by
        intro q
        rfl }).trans
    isoFinStar3EquivPerm

/-- Child occurrences `ChildOcc finStar3 finNestedStar3` are canonically equivalent to
`Equiv.Perm (Fin 3)`. -/
def childOccFinStar3FinNestedStar3EquivPerm :
    ChildOcc finStar3 finNestedStar3 ≃ Equiv.Perm (Fin 3) :=
  (show ChildOcc finStar3 finNestedStar3 ≃ Iso finStar3 finStar3 from
    { toFun := fun occ ↦ occ.iso
      invFun := fun q ↦ ChildOcc.mkOcc (0 : Fin 1) q
      left_inv := fun occ ↦ by
        have hidx : occ.index = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) occ.index (0 : Fin 1)
        refine ChildOcc.ext hidx.symm ?_
        rfl
      right_inv := by
        intro q
        rfl }).trans
    isoFinStar3EquivPerm

/-- Self-equivalences of `ChildOcc finStar3 finNestedStar3` are canonically equivalent to
`Equiv.Perm (Equiv.Perm (Fin 3))`. -/
def childOccEquivFinStar3FinNestedStar3EquivPermPerm :
    (ChildOcc finStar3 finNestedStar3 ≃ ChildOcc finStar3 finNestedStar3) ≃
      Equiv.Perm (Equiv.Perm (Fin 3)) :=
  Equiv.permCongr childOccFinStar3FinNestedStar3EquivPerm

/-- The tree `finNestedStar3 = mk 1 (fun _ ↦ mk 3 (fun _ ↦ mk 0 Fin.elim0))` has exactly
`3! = 6` tree automorphisms. -/
theorem natCard_iso_finNestedStar3 :
    Nat.card (Iso finNestedStar3 finNestedStar3) = 6 := by
  rw [Nat.card_congr isoFinNestedStar3EquivPerm, Nat.card_perm, Nat.card_fin]
  rfl

/-- At probe `finStar3 = mk 3 (fun _ ↦ mk 0 Fin.elim0)`, the type of unconstrained child-occurrence
self-equivalences on `finNestedStar3` has cardinality `6! = 720`. -/
theorem natCard_childOccEquiv_finNestedStar3 :
    Nat.card (ChildOcc finStar3 finNestedStar3 ≃ ChildOcc finStar3 finNestedStar3) = 720 := by
  rw [Nat.card_congr childOccEquivFinStar3FinNestedStar3EquivPermPerm, Nat.card_perm,
    Nat.card_perm, Nat.card_fin]
  rfl

/-- **Sharpness of `WType.IsIsoNatural`:** on `finNestedStar3`, dropping the iso-naturality
condition destroys the Groupoid Yoneda equivalence (`6` tree automorphisms vs at least `720`
families of probe equivalences). -/
theorem not_nonempty_iso_equiv_forall_childOccEquiv_finNestedStar3 :
    ¬ Nonempty
        (Iso finNestedStar3 finNestedStar3 ≃
          ∀ z : WType Fin, ChildOcc z finNestedStar3 ≃ ChildOcc z finNestedStar3) := by
  rintro ⟨e⟩
  classical
  let extendEquiv :
      (ChildOcc finStar3 finNestedStar3 ≃ ChildOcc finStar3 finNestedStar3) →
        (∀ z : WType Fin, ChildOcc z finNestedStar3 ≃ ChildOcc z finNestedStar3) :=
    fun π z ↦ if h : z = finStar3 then h ▸ π else Equiv.refl (ChildOcc z finNestedStar3)
  have hext_inj : Function.Injective extendEquiv := by
    intro π₁ π₂ h
    have hz := congrFun h finStar3
    simpa [extendEquiv] using hz
  have _ : Finite (Iso finNestedStar3 finNestedStar3) :=
    Finite.of_equiv _ isoFinNestedStar3EquivPerm.symm
  have hle :
      Nat.card (ChildOcc finStar3 finNestedStar3 ≃ ChildOcc finStar3 finNestedStar3) ≤
        Nat.card (Iso finNestedStar3 finNestedStar3) :=
    Nat.card_le_card_of_injective (e.symm ∘ extendEquiv) (e.symm.injective.comp hext_inj)
  rw [natCard_childOccEquiv_finNestedStar3, natCard_iso_finNestedStar3] at hle
  omega

end YonedaSharpness

section Extensional

variable {α : Type u} {β : α → Type v}

/-- A `W`-tree `w` has the child-embedding property when every probe tree `z : WType β` has at most
one child occurrence in `w`. -/
def IsChildEmbedding (w : WType β) : Prop :=
  ∀ z : WType β, Subsingleton (ChildOcc z w)

/-- Unfolding characterization of `WType.IsChildEmbedding`. -/
lemma isChildEmbedding_iff (w : WType β) :
    IsChildEmbedding w ↔ ∀ z : WType β, Subsingleton (ChildOcc z w) :=
  Iff.rfl

/-- Tree isomorphisms preserve `WType.IsChildEmbedding`. -/
theorem IsChildEmbedding.of_iso {x y : WType β} (hx : IsChildEmbedding x) (p : Iso x y) :
    IsChildEmbedding y :=
  fun z ↦ @Equiv.subsingleton _ _ (p.childOccEquiv z).symm (hx z)

/-- Whenever the target `y` satisfies `WType.IsChildEmbedding`, there is at most one tree
isomorphism `Iso x y`. -/
theorem IsChildEmbedding.subsingleton_iso {x y : WType β} (hy : IsChildEmbedding y) :
    Subsingleton (Iso x y) := by
  have : ∀ z : WType β, Subsingleton (ChildOcc z y) := hy
  exact (isoEquivNaturalChildOcc x y).injective.subsingleton

/-- Proof-relevant witness type certifying that a `W`-tree is hereditarily extensional (`Set`-like),
storing a `PLift` of `IsChildEmbedding` at each node together with witnesses for all children. -/
def ExtensionalWitness : WType β → Type (max u v)
  | ⟨a, f⟩ => PLift (IsChildEmbedding ⟨a, f⟩) × ∀ i : β a, ExtensionalWitness (f i)

/-- Recursive proposition stating that a `W`-tree is hereditarily extensional (`Set`-like): the root
satisfies `IsChildEmbedding` and every immediate child is hereditarily extensional. -/
def IsExtensional : WType β → Prop
  | ⟨a, f⟩ => IsChildEmbedding ⟨a, f⟩ ∧ ∀ i : β a, IsExtensional (f i)

/-- Every `WType.ExtensionalWitness w` is proof-irrelevant (`Subsingleton`). -/
instance instSubsingletonExtensionalWitness (w : WType β) :
    Subsingleton (ExtensionalWitness w) := by
  induction w with
  | mk a f ih =>
    change Subsingleton (PLift (IsChildEmbedding ⟨a, f⟩) × ∀ i : β a, ExtensionalWitness (f i))
    infer_instance

/-- `WType.ExtensionalWitness w` is nonempty if and only if `WType.IsExtensional w` holds. -/
theorem nonempty_extensionalWitness_iff (w : WType β) :
    Nonempty (ExtensionalWitness w) ↔ IsExtensional w := by
  induction w with
  | mk a f ih =>
    constructor
    · rintro ⟨⟨⟨hce⟩, hw⟩⟩
      exact ⟨hce, fun i ↦ (ih i).mp ⟨hw i⟩⟩
    · rintro ⟨hce, hx⟩
      exact ⟨⟨⟨hce⟩, fun i ↦ ((ih i).mpr (hx i)).some⟩⟩

/-- Unfolding characterization of `WType.IsExtensional` in terms of `WType.head` and
`WType.child`. -/
theorem isExtensional_iff (w : WType β) :
    IsExtensional w ↔ IsChildEmbedding w ∧ ∀ i : β w.head, IsExtensional (w.child i) := by
  cases w
  rfl

@[simp, grind =]
lemma isExtensional_mk_iff (a : α) (f : β a → WType β) :
    IsExtensional (WType.mk a f) ↔
      IsChildEmbedding (WType.mk a f) ∧ ∀ i : β a, IsExtensional (f i) :=
  Iff.rfl

/-- Hereditary extensionality is invariant along tree isomorphisms `p : Iso x y`. -/
theorem IsExtensional.of_iso {x y : WType β} (hx : IsExtensional x) (p : Iso x y) :
    IsExtensional y := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with
    | mk b g =>
      obtain ⟨hce, hch⟩ := (isExtensional_mk_iff a f).mp hx
      refine (isExtensional_mk_iff b g).mpr ⟨hce.of_iso p, fun j ↦ ?_⟩
      exact ih (p.symm.indexEquiv j) (hch (p.symm.indexEquiv j)) (p.symm.childIso j).symm

/-- Two isomorphic `W`-trees satisfy `WType.IsExtensional` simultaneously. -/
theorem isExtensional_iff_of_iso {x y : WType β} (p : Iso x y) :
    IsExtensional x ↔ IsExtensional y :=
  ⟨fun hx ↦ hx.of_iso p, fun hy ↦ hy.of_iso p.symm⟩

/-- Every tree occurring up to isomorphism as a child of a hereditarily extensional tree is itself
hereditarily extensional. -/
theorem IsExtensional.of_childOcc {z w : WType β} (hw : IsExtensional w) (occ : ChildOcc z w) :
    IsExtensional z :=
  (((isExtensional_iff w).mp hw).2 occ.index).of_iso occ.iso

private lemma child_iso_heq_of_subsingleton {x₀ : WType β} {b : α} (g : β b → WType β)
    {j₁ j₂ : β b} (hj : j₁ = j₂) (p₁ : Iso x₀ (g j₁)) (p₂ : Iso x₀ (g j₂))
    (hsub : Subsingleton (Iso x₀ (g j₁))) : HEq p₁ p₂ := by
  subst hj
  exact heq_of_eq (@Subsingleton.elim _ hsub p₁ p₂)

/-- **Rigidity of Extensional `W`-Trees:** between any two hereditarily extensional trees `x` and
`y`, there is at most one tree isomorphism (`Subsingleton (Iso x y)`). -/
theorem IsExtensional.subsingleton_iso {x y : WType β} (hx : IsExtensional x)
    (hy : IsExtensional y) : Subsingleton (Iso x y) := by
  induction x generalizing y with
  | mk a f ih =>
    cases y with
    | mk b g =>
      obtain ⟨_, hfx⟩ := (isExtensional_mk_iff a f).mp hx
      obtain ⟨hcey, hgy⟩ := (isExtensional_mk_iff b g).mp hy
      refine ⟨fun p q ↦ ?_⟩
      have he : p.indexEquiv = q.indexEquiv := by
        ext i
        have hocc :
            ChildOcc.mkOcc (x := WType.mk b g) (p.indexEquiv i) (p.childIso i).symm =
              ChildOcc.mkOcc (x := WType.mk b g) (q.indexEquiv i) (q.childIso i).symm :=
          @Subsingleton.elim _ (hcey (f i)) _ _
        exact congrArg ChildOcc.index hocc
      refine Iso.ext he fun i ↦ ?_
      exact child_iso_heq_of_subsingleton g (DFunLike.congr_fun he i) (p.childIso i)
        (q.childIso i) (ih i (hfx i) (hgy (p.indexEquiv i)))

/-- When every immediate child of `w` is hereditarily extensional, `w` satisfies
`WType.IsChildEmbedding` if and only if pairwise isomorphic children of `w` occur at equal root
branching indices. -/
theorem isChildEmbedding_iff_forall_iso_imp_eq {w : WType β}
    (hch : ∀ i : β w.head, IsExtensional (w.child i)) :
    IsChildEmbedding w ↔
      ∀ i₁ i₂ : β w.head, Nonempty (Iso (w.child i₁) (w.child i₂)) → i₁ = i₂ := by
  constructor
  · intro hw i₁ i₂ ⟨p⟩
    have hocc :
        ChildOcc.mkOcc i₁ p = ChildOcc.mkOcc i₂ (Iso.refl (w.child i₂)) :=
      @Subsingleton.elim _ (hw (w.child i₂)) _ _
    exact congrArg ChildOcc.index hocc
  · intro hinj z
    refine ⟨fun u v ↦ ?_⟩
    have hidx : u.index = v.index := hinj u.index v.index ⟨u.iso.trans v.iso.symm⟩
    rcases u with ⟨i₁, p₁⟩
    rcases v with ⟨i₂, p₂⟩
    change i₁ = i₂ at hidx
    subst hidx
    have hz : IsExtensional z := (hch i₁).of_iso p₁
    have hsub : Subsingleton (Iso (w.child i₁) z) := (hch i₁).subsingleton_iso hz
    refine ChildOcc.ext rfl ?_
    exact heq_of_eq (@Subsingleton.elim _ hsub p₁ p₂)

/-- Whenever the target tree `y` is hereditarily extensional, every probe-indexed family of
child-occurrence equivalences `F : ∀ z, ChildOcc z x ≃ ChildOcc z y` is automatically
iso-natural. -/
theorem IsExtensional.isIsoNatural {x y : WType β} (hy : IsExtensional y)
    (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) : IsIsoNatural F := by
  intro z₁ z₂ q occ
  have hcey : IsChildEmbedding y := ((isExtensional_iff y).mp hy).1
  exact @Subsingleton.elim _ (hcey z₂) (F z₂ (occ.transIso q)) ((F z₁ occ).transIso q)

/-- **Unconstrained Yoneda Equivalence for Extensional `W`-Trees:** when `y` is hereditarily
extensional, `Iso x y` is canonically equivalent to the full unconstrained product
`∀ z : WType β, ChildOcc z x ≃ ChildOcc z y`. -/
def IsExtensional.isoEquivForallChildOcc {x y : WType β} (hy : IsExtensional y) :
    Iso x y ≃ (∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) :=
  (isoEquivNaturalChildOcc x y).trans (Equiv.subtypeUnivEquiv hy.isIsoNatural)

@[simp, grind =]
lemma IsExtensional.isoEquivForallChildOcc_apply {x y : WType β} (hy : IsExtensional y)
    (p : Iso x y) (z : WType β) :
    hy.isoEquivForallChildOcc p z = p.childOccEquiv z :=
  rfl

@[simp, grind =]
lemma IsExtensional.indexEquiv_isoEquivForallChildOcc_symm_apply {x y : WType β}
    (hy : IsExtensional y) (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) (i : β x.head) :
    (hy.isoEquivForallChildOcc.symm F).indexEquiv i =
      (F (x.child i) (ChildOcc.mkOcc i (Iso.refl (x.child i)))).index := by
  cases x; cases y; rfl

@[simp, grind =]
lemma IsExtensional.indexEquiv_symm_isoEquivForallChildOcc_symm_apply {x y : WType β}
    (hy : IsExtensional y) (F : ∀ z : WType β, ChildOcc z x ≃ ChildOcc z y) (j : β y.head) :
    (hy.isoEquivForallChildOcc.symm F).indexEquiv.symm j =
      ((F (y.child j)).symm (ChildOcc.mkOcc j (Iso.refl (y.child j)))).index := by
  cases x; cases y; rfl

end Extensional

end WType
