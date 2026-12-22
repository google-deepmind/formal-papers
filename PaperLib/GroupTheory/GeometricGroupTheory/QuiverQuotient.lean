module

public import Mathlib.Combinatorics.Quiver.Arborescence
public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import PaperLib.GroupTheory.GeometricGroupTheory.UnfoldingTree
public import TauCeti.Combinatorics.Quiver.Reachable

import Mathlib.Data.Fintype.Sigma

/-!
# Non-Edge-Collapsing Equivalence Relations, Quiver Quotients, and Unfolding Isomorphisms

This module develops rooted quiver isomorphisms, non-edge-collapsing equivalence relations,
quotient quivers, and the unfolding-tree isomorphism criterion for arbitrary universe-polymorphic
quivers (`Quiver.{v} V`):

1. **Quiver and rooted quiver isomorphisms (`Quiver.Equiv`, `Quiver.RootedEquiv`,
   `Quiver.RootedConnected.ofRootedEquiv`, `Quiver.IsSourceFree`)**: composition, underlying
   simple-graph isomorphisms, outgoing-star bijectivity, rootedness (`Quiver.RootedConnected`),
   source-freeness, and strong-connectivity bridges.
2. **Non-edge-collapsing relations and quotients (`Quiver.NonEdgeCollapsingRel`,
   `Quiver.NecQuotient`, `Quiver.IsNonRedundant`)**: quotient quiver `NecQuotient rel` with
   outgoing-star bijective projection `NecQuotient.proj rel`, preservation of rootedness,
   sink-freeness, and source-freeness, and the factorisation theorem for star-bijective
   epimorphisms (`Quiver.necQuotientEquivOfSurjectiveStarBij`).
3. **Coarsest n.e.c. relation and unfolding equivalence (`Quiver.UnfoldingEquivRel`,
   `Quiver.coarsestNecRel`, `Quiver.unfolding_iso_iff_exists_necQuotient_iso`,
   `Quiver.isNonRedundant_iff_unfolding_injective`,
   `Quiver.exists_rootPreserving_nonRedundant_necQuotient`)**: two rooted graphs have isomorphic
   unfolding trees iff they admit isomorphic rooted n.e.c. quotients, a quiver is non-redundant
   iff distinct vertices have non-isomorphic unfolding trees, and isolating a root with no incoming
   arrows yields a quotient non-redundant away from the root.
4. **Concrete witnesses (`Quiver.twoCycleNecQuotient_equiv_oneLoop`,
   `Quiver.twoLoopQuiver_isNonRedundant`)**: quotient collapse of a 2-vertex directed cycle onto
   a 1-vertex single-loop quiver and non-redundancy of a disconnected 2-loop quiver.

## Main declarations

* `Quiver.homCongr`, `Quiver.starTransport`, `Quiver.Equiv.comp`,
  `Quiver.Equiv.underlyingGraphIso`, `Quiver.Equiv.star_bijective`.
* `Quiver.RootedEquiv`, `Quiver.RootedEquiv.refl`, `Quiver.RootedEquiv.symm`,
  `Quiver.RootedEquiv.trans`.
* `Quiver.RootedConnected.ofRootedEquiv`, `Quiver.IsSourceFree`,
  `Quiver.hasNoSinks_iff_nonempty_star`,
  `Quiver.subsingleton_weaklyConnectedComponent_of_isStronglyConnected`,
  `Quiver.IsStronglyConnected.isSourceFree_of_hasNoSinks`.
* `Quiver.NonEdgeCollapsingRel`, `Quiver.NonEdgeCollapsingRel.id`, `Quiver.NecQuotient`,
  `Quiver.NecQuotient.proj`, `Quiver.NecQuotient.proj_star_bijective`, `Quiver.IsNonRedundant`,
  `Quiver.necQuotientEquivOfSurjectiveStarBij`.
* `Quiver.unfoldingEquivOfStarBij`, `Quiver.unfoldingEquivOfNecQuotient`,
  `Quiver.unfoldingEquivOfRootedEquiv`, `Quiver.UnfoldingEquivRel`, `Quiver.coarsestNecRel`,
  `Quiver.unfolding_iso_iff_exists_necQuotient_iso`,
  `Quiver.isNonRedundant_iff_unfolding_injective`,
  `Quiver.isNonRedundant_necQuotient_coarsestNecRel`,
  `Quiver.exists_rootPreserving_nonRedundant_necQuotient`.
* `Quiver.twoCycleNecQuotient_equiv_oneLoop`, `Quiver.twoLoopQuiver_isNonRedundant`.

## Source notes

None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u u₁ u₂ u₃ v v₁ v₂ v₃

namespace Quiver

/-! ### 1. Quiver and Rooted Quiver Equivalences, Rootedness, and Source-Freeness -/

section EquivalencesAndPredicates

/-- Transport of quiver hom-types along endpoint equalities. -/
def homCongr {V : Type u} [Quiver.{v} V] {a a' b b' : V}
    (ha : a = a') (hb : b = b') : (a ⟶ b) ≃ (a' ⟶ b') where
  toFun f := homOfEq f ha hb
  invFun g := homOfEq g ha.symm hb.symm
  left_inv _ := by subst ha hb; rfl
  right_inv _ := by subst ha hb; rfl

/-- Transport of outgoing stars along vertex equality. -/
def starTransport {V : Type u} [Quiver.{v} V] {x y : V} (h : x = y) :
    Star x ≃ Star y where
  toFun s := ⟨s.1, homOfEq s.2 h rfl⟩
  invFun t := ⟨t.1, homOfEq t.2 h.symm rfl⟩
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

namespace Equiv

variable {V : Type u₁} {W : Type u₂} {Z : Type u₃}
  [Quiver.{v₁} V] [Quiver.{v₂} W] [Quiver.{v₃} Z]

/-- Underlying vertex equivalence of `e.symm`. -/
@[simp] theorem symm_objEquiv (e : Quiver.Equiv V W) : e.symm.objEquiv = e.objEquiv.symm := rfl

/-- Composition of two quiver isomorphisms. -/
def comp (e₁ : Quiver.Equiv V W) (e₂ : Quiver.Equiv W Z) : Quiver.Equiv V Z where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv := e₁.homEquiv.trans e₂.homEquiv

/-- Underlying vertex equivalence of `e₁.comp e₂`. -/
@[simp] theorem comp_objEquiv (e₁ : Quiver.Equiv V W) (e₂ : Quiver.Equiv W Z) :
    (e₁.comp e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

/-- Simple-graph isomorphism between the underlying undirected graphs induced by a
`Quiver.Equiv`. -/
def underlyingGraphIso (e : Quiver.Equiv V W) :
    TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph W where
  toEquiv := e.objEquiv
  map_rel_iff' := by
    simp only [TauCeti.Quiver.underlyingGraph_adj, ← e.homEquiv.nonempty_congr]
    exact and_congr_left fun _ ↦ not_congr e.objEquiv.injective.eq_iff

/-- Underlying vertex map of `e.underlyingGraphIso`. -/
@[simp] theorem underlyingGraphIso_apply (e : Quiver.Equiv V W) (x : V) :
    e.underlyingGraphIso x = e.objEquiv x := rfl

/-- A quiver isomorphism induces a bijection on outgoing stars at every vertex. -/
theorem star_bijective (e : Quiver.Equiv V W) (x : V) :
    Function.Bijective (e.toPrefunctor.star x) := by
  constructor
  · rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ h
    obtain rfl : y₁ = y₂ := e.objEquiv.injective (congrArg Sigma.fst h)
    have ha : e.homEquiv a₁ = e.homEquiv a₂ := eq_of_heq (Sigma.ext_iff.mp h).2
    rw [e.homEquiv.injective ha]
  · rintro ⟨z, b⟩
    refine ⟨⟨e.objEquiv.symm z,
        e.homEquiv.symm (homOfEq b rfl (e.objEquiv.apply_symm_apply z).symm)⟩,
      Sigma.ext (e.objEquiv.apply_symm_apply z) ?_⟩
    change e.homEquiv (e.homEquiv.symm (homOfEq b rfl (e.objEquiv.apply_symm_apply z).symm)) ≍ b
    rw [e.homEquiv.apply_symm_apply]
    exact homOfEq_heq rfl (e.objEquiv.apply_symm_apply z).symm b

end Equiv

/-- A rooted quiver isomorphism between `(V, R)` and `(W, S)`, extending `Quiver.Equiv V W` by
requiring `objEquiv R = S`. -/
@[ext]
structure RootedEquiv (V : Type u₁) (R : V) (W : Type u₂) (S : W)
    [Quiver.{v₁} V] [Quiver.{v₂} W] extends Quiver.Equiv V W where
  /-- Root preservation condition. -/
  map_root : objEquiv R = S

namespace RootedEquiv

variable {V : Type u₁} {W : Type u₂} {Z : Type u₃}
  [Quiver.{v₁} V] [Quiver.{v₂} W] [Quiver.{v₃} Z]

/-- Forward root preservation. -/
@[simp] theorem apply_root {R : V} {S : W} (e : RootedEquiv V R W S) : e.objEquiv R = S :=
  e.map_root

/-- Inverse root preservation. -/
@[simp] theorem symm_apply_root {R : V} {S : W} (e : RootedEquiv V R W S) :
    e.objEquiv.symm S = R :=
  (congrArg e.objEquiv.symm e.map_root.symm).trans (e.objEquiv.symm_apply_apply R)

/-- Identity rooted quiver isomorphism on `(V, R)`. -/
def refl (V : Type u₁) (R : V) [Quiver.{v₁} V] : RootedEquiv V R V R :=
  ⟨.refl V, rfl⟩

/-- Underlying vertex equivalence of `RootedEquiv.refl`. -/
@[simp] theorem refl_objEquiv (V : Type u₁) (R : V) [Quiver.{v₁} V] :
    (refl V R).objEquiv = _root_.Equiv.refl V := rfl

/-- Inverse of a rooted quiver isomorphism. -/
def symm {R : V} {S : W} (e : RootedEquiv V R W S) : RootedEquiv W S V R :=
  ⟨e.toEquiv.symm, e.symm_apply_root⟩

/-- Underlying vertex equivalence of `e.symm`. -/
@[simp] theorem symm_objEquiv {R : V} {S : W} (e : RootedEquiv V R W S) :
    e.symm.objEquiv = e.objEquiv.symm := rfl

/-- Composition of two rooted quiver isomorphisms. -/
def trans {R : V} {S : W} {T : Z}
    (e₁ : RootedEquiv V R W S) (e₂ : RootedEquiv W S Z T) :
    RootedEquiv V R Z T :=
  ⟨e₁.toEquiv.comp e₂.toEquiv, by simp [e₁.map_root, e₂.map_root]⟩

/-- Underlying vertex equivalence of `e₁.trans e₂`. -/
@[simp] theorem trans_objEquiv {R : V} {S : W} {T : Z}
    (e₁ : RootedEquiv V R W S) (e₂ : RootedEquiv W S Z T) :
    (e₁.trans e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

end RootedEquiv

/-- Rooted-connectedness is invariant under rooted quiver isomorphism. -/
theorem RootedConnected.ofRootedEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {R : V} {S : W}
    (e : RootedEquiv V R W S) (h : RootedConnected S) : RootedConnected R :=
  ⟨fun w ↦ by
    obtain ⟨p⟩ := h.nonempty_path (e.objEquiv w)
    exact ⟨Path.cast e.symm_apply_root (e.objEquiv.symm_apply_apply w)
      (e.symm.toEquiv.toPrefunctor.mapPath p)⟩⟩

/-- A quiver `V` is *source-free* if every vertex `v : V` receives at least one incoming arrow. -/
def IsSourceFree (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ v : V, Nonempty (Costar v)

/-- Definitional unfolding of `Quiver.IsSourceFree`. -/
lemma isSourceFree_def (V : Type u) [Quiver.{v} V] :
    IsSourceFree V = ∀ v : V, Nonempty (Costar v) := rfl

/-- Characterization of `Quiver.IsSourceFree`. -/
@[simp, grind =] theorem isSourceFree_iff (V : Type u) [Quiver.{v} V] :
    IsSourceFree V ↔ ∀ v : V, Nonempty (Costar v) := Iff.rfl

/-- `V` is source-free iff no vertex is a source (`TauCeti.Quiver.IsSource`). -/
theorem isSourceFree_iff_not_isSource (V : Type u) [Quiver.{v} V] :
    IsSourceFree V ↔ ∀ v : V, ¬ TauCeti.Quiver.IsSource v := by
  simp only [isSourceFree_iff, isSource_iff_isEmpty_costar, not_isEmpty_iff]

/-- Source-freeness is preserved under quiver isomorphism. -/
theorem IsSourceFree.ofEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (e : Quiver.Equiv V W) (h : IsSourceFree V) :
    IsSourceFree W := fun w ↦
  let ⟨u, f⟩ := (h (e.objEquiv.symm w)).some
  ⟨⟨e.objEquiv u, homOfEq (e.homEquiv f) rfl (e.objEquiv.apply_symm_apply w)⟩⟩

/-- `HasNoSinks V` holds iff every vertex has a nonempty outgoing star. -/
theorem hasNoSinks_iff_nonempty_star (V : Type u) [Quiver.{v} V] :
    HasNoSinks V ↔ ∀ v : V, Nonempty (Star v) := by
  simp only [hasNoSinks_iff, not_isSink_iff_nonempty_star]

/-- Sink-freeness is preserved under quiver isomorphism. -/
theorem HasNoSinks.ofEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (e : Quiver.Equiv V W) (h : HasNoSinks V) :
    HasNoSinks W :=
  (hasNoSinks_iff_nonempty_star W).mpr fun w ↦
    let ⟨u, f⟩ := ((hasNoSinks_iff_nonempty_star V).mp h (e.objEquiv.symm w)).some
    ⟨⟨e.objEquiv u, homOfEq (e.homEquiv f) (e.objEquiv.apply_symm_apply w) rfl⟩⟩

/-- Every strongly connected quiver has a single weakly connected component. -/
theorem subsingleton_weaklyConnectedComponent_of_isStronglyConnected
    {V : Type u} [Quiver.{v} V] (hSC : IsStronglyConnected V) :
    Subsingleton (WeaklyConnectedComponent V) := by
  refine ⟨fun x y ↦ ?_⟩
  rcases Quotient.exists_rep x with ⟨vx, rfl⟩
  rcases Quotient.exists_rep y with ⟨vy, rfl⟩
  obtain ⟨p⟩ := (isStronglyConnected_iff V).mp hSC vx vy
  exact (WeaklyConnectedComponent.eq vx vy).mpr
    ⟨(⟨id, fun e ↦ Sum.inl e⟩ : V ⥤q Symmetrify V).mapPath p⟩

private lemma costar_nonempty_of_ne_of_path {V : Type u} [Quiver.{v} V] {w v : V}
    (h : w ≠ v) (p : Path w v) : Nonempty (Costar v) := by
  cases p with
  | nil => exact (h rfl).elim
  | @cons b _ _ e => exact ⟨⟨b, e⟩⟩

/-- Every strongly connected sink-free quiver is source-free. -/
theorem IsStronglyConnected.isSourceFree_of_hasNoSinks {V : Type u} [Quiver.{v} V]
    (hSC : IsStronglyConnected V) (hNS : HasNoSinks V) : IsSourceFree V := fun v ↦ by
  obtain ⟨⟨w, ew⟩⟩ := (hasNoSinks_iff_nonempty_star V).mp hNS v
  by_cases hw : w = v
  · subst hw; exact ⟨⟨w, ew⟩⟩
  · obtain ⟨p⟩ := (isStronglyConnected_iff V).mp hSC w v
    exact costar_nonempty_of_ne_of_path hw p

end EquivalencesAndPredicates

/-! ### 2. Non-Edge-Collapsing Equivalence Relations, Quotients, and Factorisation -/

section NonEdgeCollapsing

/-- A *non-edge-collapsing* (n.e.c.) equivalence relation on a quiver `V`: a vertex setoid
`vertSetoid` equipped with a coherent family of outgoing-star bijections `starEquiv h` for
`vertSetoid.r u w` that preserve target equivalence classes. -/
structure NonEdgeCollapsingRel (V : Type u) [Quiver.{v} V] where
  /-- Equivalence relation on vertices. -/
  vertSetoid : Setoid V
  /-- Outgoing-star bijection between equivalent vertices. -/
  starEquiv : ∀ {u w : V}, vertSetoid.r u w → Star u ≃ Star w
  /-- Reflexivity coherence: `starEquiv` on `refl` is the identity equivalence. -/
  starEquiv_refl : ∀ u : V, starEquiv (vertSetoid.iseqv.refl u) = _root_.Equiv.refl (Star u)
  /-- Transitivity coherence: `starEquiv` composes along transitivity. -/
  starEquiv_trans : ∀ {u w z : V} (huw : vertSetoid.r u w) (hwz : vertSetoid.r w z)
    (s : Star u), starEquiv (vertSetoid.iseqv.trans huw hwz) s = starEquiv hwz (starEquiv huw s)
  /-- Target compatibility: equivalent outgoing arrows terminate in equivalent vertices. -/
  target_rel : ∀ {u w : V} (h : vertSetoid.r u w) (s : Star u),
    vertSetoid.r s.1 (starEquiv h s).1

namespace NonEdgeCollapsingRel

/-- Symmetry coherence deduced from reflexivity and transitivity. -/
theorem starEquiv_symm {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    {u w : V} (h : rel.vertSetoid.r u w) (t : Star w) :
    rel.starEquiv (rel.vertSetoid.iseqv.symm h) t = (rel.starEquiv h).symm t := by
  apply (rel.starEquiv h).injective
  rw [_root_.Equiv.apply_symm_apply, ← rel.starEquiv_trans, rel.starEquiv_refl]
  rfl

/-- Target compatibility for `(starEquiv h).symm`. -/
theorem target_rel_symm {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    {u w : V} (h : rel.vertSetoid.r u w) (t : Star w) :
    rel.vertSetoid.r ((rel.starEquiv h).symm t).1 t.1 := by
  simpa using rel.target_rel h ((rel.starEquiv h).symm t)

/-- The identity non-edge-collapsing equivalence relation on `V`. -/
def id (V : Type u) [Quiver.{v} V] : NonEdgeCollapsingRel V where
  vertSetoid := Setoid.mk (· = ·) ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  starEquiv {u w} h := by subst h; exact _root_.Equiv.refl _
  starEquiv_refl _ := rfl
  starEquiv_trans {u w z} huw hwz _ := by subst huw hwz; rfl
  target_rel {u w} h _ := by subst h; rfl

end NonEdgeCollapsingRel

/-- The vertex type of the quotient quiver `V / rel` by a non-edge-collapsing relation. -/
def NecQuotient {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) : Type u :=
  Quotient rel.vertSetoid

namespace NecQuotient

/-- Canonical vertex projection `V → NecQuotient rel`. -/
def mk {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) (u : V) : NecQuotient rel :=
  Quotient.mk rel.vertSetoid u

/-- Equality characterization for `NecQuotient.mk`. -/
@[simp] theorem mk_eq_iff {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    {u w : V} : mk rel u = mk rel w ↔ rel.vertSetoid.r u w := Quotient.eq

/-- Surjectivity of `NecQuotient.mk rel`. -/
theorem mk_surjective {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) :
    Function.Surjective (mk rel) := Quotient.mk_surjective

/-- Equivalence relation on outgoing stars across `rel`-equivalent vertices defining arrows in
`NecQuotient rel`. -/
def starQuotSetoid {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    (x y : NecQuotient rel) :
    Setoid { p : Σ u : V, Star u // mk rel p.1 = x ∧ mk rel p.2.1 = y } where
  r p q := ∃ h : rel.vertSetoid.r p.val.1 q.val.1, rel.starEquiv h p.val.2 = q.val.2
  iseqv :=
    { refl p := ⟨rel.vertSetoid.iseqv.refl p.val.1, by simp [rel.starEquiv_refl]⟩
      symm {p q} := fun ⟨h, hs⟩ ↦ ⟨rel.vertSetoid.iseqv.symm h, by
        rw [rel.starEquiv_symm (u := p.val.1) (w :=
            q.val.1) h, ← hs, _root_.Equiv.symm_apply_apply]⟩
      trans {p q r} := fun ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩ ↦ ⟨rel.vertSetoid.iseqv.trans h₁ h₂, by
        rw [rel.starEquiv_trans (u := p.val.1) (w := q.val.1) (z := r.val.1) h₁ h₂, hs₁, hs₂]⟩ }

/-- Quiver instance on `NecQuotient rel`. -/
instance instQuiver {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) :
    Quiver.{max u v} (NecQuotient rel) where
  Hom x y := Quotient (starQuotSetoid rel x y)

/-- Finiteness of vertices in `NecQuotient rel`. -/
instance instFinite {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) [Finite V] :
    Finite (NecQuotient rel) := Finite.of_surjective _ (mk_surjective rel)

/-- `Fintype` instance on vertices of `NecQuotient rel`. -/
noncomputable instance instFintype {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    [Fintype V] : Fintype (NecQuotient rel) := by classical exact Fintype.ofFinite _

/-- Canonical quotient prefunctor `V ⥤q NecQuotient rel`. -/
def proj {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) : V ⥤q NecQuotient rel where
  obj := mk rel
  map {u _} e := Quotient.mk (starQuotSetoid rel (mk rel u) (mk rel _)) ⟨⟨u, ⟨_, e⟩⟩, rfl, rfl⟩

/-- Vertex action of `NecQuotient.proj`. -/
@[simp] theorem proj_obj {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) (u : V) :
    (proj rel).obj u = mk rel u := rfl

private lemma star_heq_elim {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    {u : V} {y₁ y₂ : NecQuotient rel} (hy : y₁ = y₂)
    (a : { p : Σ w : V, Star w // mk rel p.1 = mk rel u ∧ mk rel p.2.1 = y₁ })
    (b : { p : Σ w : V, Star w // mk rel p.1 = mk rel u ∧ mk rel p.2.1 = y₂ })
    (h : HEq (Quotient.mk (starQuotSetoid rel (mk rel u) y₁) a)
      (Quotient.mk (starQuotSetoid rel (mk rel u) y₂) b)) :
    (starQuotSetoid rel (mk rel u) y₁).r a ⟨b.val, b.property.1, hy ▸ b.property.2⟩ := by
  subst hy; exact Quotient.exact (eq_of_heq h)

/-- The quotient prefunctor `proj rel` is bijective on outgoing stars at every vertex. -/
theorem proj_star_bijective {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    (u : V) : Function.Bijective ((proj rel).star u) := by
  constructor
  · rintro ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ h
    obtain ⟨_, hs⟩ := star_heq_elim rel (congrArg Sigma.fst h) ⟨⟨u, ⟨w₁, e₁⟩⟩, rfl, rfl⟩
      ⟨⟨u, ⟨w₂, e₂⟩⟩, rfl, rfl⟩ (Sigma.ext_iff.mp h).2
    simpa [rel.starEquiv_refl] using hs
  · rintro ⟨y, α⟩
    refine Quotient.inductionOn (s := starQuotSetoid rel (mk rel u) y) α fun ⟨⟨w, s⟩, hwx, hwy⟩ ↦ ?_
    have hwu : rel.vertSetoid.r w u := (mk_eq_iff rel).mp hwx
    let t := rel.starEquiv hwu s
    have hty : mk rel t.1 = y :=
      (mk_eq_iff rel).mpr (rel.vertSetoid.iseqv.symm (rel.target_rel hwu s)) |>.trans hwy
    refine ⟨t, Sigma.ext hty ?_⟩
    change HEq (Quotient.mk (starQuotSetoid rel (mk rel u) (mk rel t.1)) ⟨⟨u, t⟩, rfl, rfl⟩)
      (Quotient.mk (starQuotSetoid rel (mk rel u) y) ⟨⟨w, s⟩, hwx, hwy⟩)
    cases hty
    refine heq_of_eq (Quotient.sound ⟨rel.vertSetoid.iseqv.symm hwu, ?_⟩)
    dsimp [t]; rw [rel.starEquiv_symm (u := w) (w := u) hwu]
    exact _root_.Equiv.symm_apply_apply _ s

/-- Outgoing-star bijection `Star u ≃ Star (mk rel u)` induced by `proj rel`. -/
noncomputable def starEquiv {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) (u : V) :
    Star u ≃ Star (mk rel u) :=
  _root_.Equiv.ofBijective ((proj rel).star u) (proj_star_bijective rel u)

/-- Application of `NecQuotient.starEquiv`. -/
@[simp] theorem starEquiv_apply {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    (u : V) (s : Star u) : starEquiv rel u s = (proj rel).star u s := rfl

/-- Outgoing stars of `NecQuotient rel` are finite whenever outgoing stars of `V` are finite. -/
instance instFiniteStar {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Star u)]
    (rel : NonEdgeCollapsingRel V) (x : NecQuotient rel) : Finite (Star x) := by
  obtain ⟨u, rfl⟩ := mk_surjective rel x
  exact Finite.of_equiv _ (starEquiv rel u)

/-- Hom-types of `NecQuotient rel` are finite whenever outgoing stars of `V` are finite. -/
instance instFiniteHom {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Star u)]
    (rel : NonEdgeCollapsingRel V) (x y : NecQuotient rel) : Finite (x ⟶ y) :=
  Finite.of_injective (fun α : x ⟶ y ↦ (⟨y, α⟩ : Star x))
    fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2

/-- `Fintype` instance on hom-types of `NecQuotient rel`. -/
noncomputable instance instFintypeHom {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Star u)]
    (rel : NonEdgeCollapsingRel V) (x y : NecQuotient rel) : Fintype (x ⟶ y) := by
  classical exact Fintype.ofFinite (x ⟶ y)

/-- If `(V, R)` is rooted-connected, then `(NecQuotient rel, mk rel R)` is rooted-connected. -/
theorem rootedConnected {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V) {R : V}
    (hR : RootedConnected R) : RootedConnected (mk rel R) :=
  ⟨Quotient.ind fun w ↦ ⟨(proj rel).mapPath (hR.nonempty_path w).some⟩⟩

/-- If `V` has no sinks, then `NecQuotient rel` has no sinks. -/
theorem hasNoSinks {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    (hNS : HasNoSinks V) : HasNoSinks (NecQuotient rel) :=
  (hasNoSinks_iff_nonempty_star _).mpr <| Quotient.ind fun v ↦
    ⟨(proj rel).star v ((hasNoSinks_iff_nonempty_star V).mp hNS v).some⟩

/-- If `V` is source-free, then `NecQuotient rel` is source-free. -/
theorem isSourceFree {V : Type u} [Quiver.{v} V] (rel : NonEdgeCollapsingRel V)
    (hSrc : IsSourceFree V) : IsSourceFree (NecQuotient rel) :=
  Quotient.ind fun v ↦ let ⟨⟨u, e⟩⟩ := hSrc v; ⟨⟨mk rel u, (proj rel).map e⟩⟩

end NecQuotient

/-- A quiver `V` is *non-redundant* if every non-edge-collapsing equivalence relation on `V` is
trivial on vertices. -/
def IsNonRedundant (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ rel : NonEdgeCollapsingRel V, ∀ u w : V, rel.vertSetoid.r u w → u = w

/-- Definitional unfolding of `Quiver.IsNonRedundant`. -/
lemma isNonRedundant_def (V : Type u) [Quiver.{v} V] :
    IsNonRedundant V = ∀ rel : NonEdgeCollapsingRel V, ∀ u w : V, rel.vertSetoid.r u w → u = w :=
  rfl

/-- Characterization of `Quiver.IsNonRedundant`. -/
@[simp, grind =] theorem isNonRedundant_iff (V : Type u) [Quiver.{v} V] :
    IsNonRedundant V ↔ ∀ rel : NonEdgeCollapsingRel V, ∀ u w : V, rel.vertSetoid.r u w → u = w :=
  Iff.rfl

/-- Canonical non-edge-collapsing equivalence relation on `V` induced by any prefunctor `φ : V ⥤q W`
whose star map `φ.star u` is bijective for every `u : V`. -/
noncomputable def necRelOfStarBij {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W)
    (hbij : ∀ u : V, Function.Bijective (φ.star u)) : NonEdgeCollapsingRel V where
  vertSetoid := Setoid.ker φ.obj
  starEquiv {u w} h := (_root_.Equiv.ofBijective (φ.star u) (hbij u)).trans
    ((starTransport h).trans (_root_.Equiv.ofBijective (φ.star w) (hbij w)).symm)
  starEquiv_refl u := by
    ext s : 1; dsimp [_root_.Equiv.trans, starTransport]
    exact (_root_.Equiv.ofBijective (φ.star u) (hbij u)).left_inv s
  starEquiv_trans {u w z} huw hwz s := by
    apply (_root_.Equiv.ofBijective (φ.star z) (hbij z)).injective
    simp only [_root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply]
    refine Sigma.ext rfl ((homOfEq_heq (huw.trans hwz) rfl (φ.star u s).2).trans
      ((homOfEq_heq hwz rfl _).trans (homOfEq_heq huw rfl (φ.star u s).2)).symm)
  target_rel {u w} h s := (congrArg Sigma.fst (_root_.Equiv.apply_symm_apply
    (_root_.Equiv.ofBijective (φ.star w) (hbij w))
    (starTransport h ((_root_.Equiv.ofBijective (φ.star u) (hbij u)) s)))).symm

/-- Canonical map from quotient arrows to target arrows induced by a star-bijective prefunctor. -/
noncomputable def starQuotLift {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W)
    (hbij : ∀ u : V, Function.Bijective (φ.star u))
    (x y : NecQuotient (necRelOfStarBij φ hbij)) :
    (x ⟶ y) → (Quotient.lift φ.obj (fun _ _ h ↦ h) x ⟶
      Quotient.lift φ.obj (fun _ _ h ↦ h) y) :=
  Quotient.lift (fun p ↦ homOfEq (φ.map p.val.2.2)
    (congrArg (Quotient.lift φ.obj (fun _ _ h ↦ h)) p.property.1)
    (congrArg (Quotient.lift φ.obj (fun _ _ h ↦ h)) p.property.2)) <| by
      rintro ⟨⟨u₁, y₁, e₁⟩, _, _⟩ ⟨⟨u₂, y₂, e₂⟩, _, _⟩ ⟨h, hs⟩
      have hstar : φ.star u₂ ((necRelOfStarBij φ hbij).starEquiv h ⟨y₁, e₁⟩) =
          starTransport h (φ.star u₁ ⟨y₁, e₁⟩) :=
        _root_.Equiv.apply_symm_apply (_root_.Equiv.ofBijective (φ.star u₂) (hbij u₂)) _
      have hsnd : φ.map e₂ ≍ φ.map e₁ := (Sigma.ext_iff.mp (by simpa [hs] using hstar :
        φ.star u₂ ⟨y₂, e₂⟩ = starTransport h (φ.star u₁ ⟨y₁, e₁⟩))).2.trans
        (by simpa [starTransport, Prefunctor.star] using homOfEq_heq h rfl (φ.map e₁))
      exact eq_of_heq ((homOfEq_heq _ _ (φ.map e₁)).trans
        (hsnd.symm.trans (homOfEq_heq _ _ (φ.map e₂)).symm))

/-- `starQuotLift φ hbij x y` is bijective for every pair of quotient vertices `x, y`. -/
theorem starQuotLift_bijective {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W)
    (hbij : ∀ u : V, Function.Bijective (φ.star u))
    (x y : NecQuotient (necRelOfStarBij φ hbij)) :
    Function.Bijective (starQuotLift φ hbij x y) := by
  refine Quotient.inductionOn₂ x y fun u v ↦ ⟨fun α β h ↦ ?_, fun g ↦ ?_⟩
  · refine Quotient.inductionOn₂ α β (fun p q h ↦ ?_) h
    obtain ⟨⟨u₁, y₁, e₁⟩, hu₁, hy₁⟩ := p
    obtain ⟨⟨u₂, y₂, e₂⟩, hu₂, hy₂⟩ := q
    have hu₁u : φ.obj u₁ = φ.obj u := (NecQuotient.mk_eq_iff _).mp hu₁
    have hy₁v : φ.obj y₁ = φ.obj v := (NecQuotient.mk_eq_iff _).mp hy₁
    have hu₂u : φ.obj u₂ = φ.obj u := (NecQuotient.mk_eq_iff _).mp hu₂
    have hy₂v : φ.obj y₂ = φ.obj v := (NecQuotient.mk_eq_iff _).mp hy₂
    have heq₁ : φ.map e₁ ≍ φ.map e₂ := (homOfEq_heq hu₁u hy₁v (φ.map e₁)).symm.trans
      (h.heq.trans (homOfEq_heq hu₂u hy₂v (φ.map e₂)))
    refine Quotient.sound ⟨hu₁u.trans hu₂u.symm,
      (_root_.Equiv.ofBijective (φ.star u₂) (hbij u₂)).injective ?_⟩
    have happ : φ.star u₂ ((_root_.Equiv.ofBijective (φ.star u₂) (hbij u₂)).symm
        (starTransport (hu₁u.trans hu₂u.symm) (φ.star u₁ ⟨y₁, e₁⟩))) =
        starTransport (hu₁u.trans hu₂u.symm) (φ.star u₁ ⟨y₁, e₁⟩) :=
      _root_.Equiv.apply_symm_apply (_root_.Equiv.ofBijective (φ.star u₂) (hbij u₂)) _
    change φ.star u₂ ((_root_.Equiv.ofBijective (φ.star u₂) (hbij u₂)).symm
      (starTransport (hu₁u.trans hu₂u.symm) (φ.star u₁ ⟨y₁, e₁⟩))) = φ.star u₂ ⟨y₂, e₂⟩
    rw [happ]
    exact Sigma.ext (hy₁v.trans hy₂v.symm)
      ((homOfEq_heq (hu₁u.trans hu₂u.symm) rfl (φ.map e₁)).trans heq₁)
  · obtain ⟨⟨w, e⟩, hwe⟩ := (hbij u).2 ⟨φ.obj v, g⟩
    have hwf : φ.obj w = φ.obj v := congrArg Sigma.fst hwe
    refine ⟨Quotient.mk (NecQuotient.starQuotSetoid (necRelOfStarBij φ hbij)
      (NecQuotient.mk _ u) (NecQuotient.mk _ v))
      ⟨⟨u, w, e⟩, rfl, (NecQuotient.mk_eq_iff _).mpr hwf⟩, ?_⟩
    exact eq_of_heq ((homOfEq_heq rfl hwf (φ.map e)).trans (Sigma.ext_iff.mp hwe).2)

/-- Equivalence on quotient arrows induced by a star-bijective prefunctor `φ : V ⥤q W`. -/
noncomputable def homEquivOfStarBij {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W)
    (hbij : ∀ u : V, Function.Bijective (φ.star u))
    (x y : NecQuotient (necRelOfStarBij φ hbij)) :
    (x ⟶ y) ≃ (Quotient.lift φ.obj (fun _ _ h ↦ h) x ⟶
      Quotient.lift φ.obj (fun _ _ h ↦ h) y) :=
  _root_.Equiv.ofBijective (starQuotLift φ hbij x y) (starQuotLift_bijective φ hbij x y)

/-- Given a vertex-surjective prefunctor `φ : V ⥤q W` whose outgoing-star map `φ.star u` is
bijective for every `u : V`, there exist a non-edge-collapsing relation `rel` on `V` and a
quiver isomorphism `ψ : Quiver.Equiv (NecQuotient rel) W` commuting with `φ` on vertices and
arrows. -/
noncomputable def necQuotientEquivOfSurjectiveStarBij {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W) (hsurj : Function.Surjective φ.obj)
    (hbij : ∀ u : V, Function.Bijective (φ.star u)) :
    Σ' (rel : NonEdgeCollapsingRel V) (ψ : Quiver.Equiv (NecQuotient rel) W)
      (hobj : ∀ u : V, ψ.objEquiv (NecQuotient.mk rel u) = φ.obj u),
      (∀ {a b : V} (e : a ⟶ b),
        ψ.toPrefunctor.map ((NecQuotient.proj rel).map e) =
          homOfEq (φ.map e) (hobj a).symm (hobj b).symm) := by
  let rel := necRelOfStarBij φ hbij
  let eqObj := _root_.Equiv.ofBijective
    (Quotient.lift φ.obj (fun _ _ h ↦ h) : NecQuotient rel → W)
    ⟨fun x y h ↦ Quotient.inductionOn₂ x y (fun _ _ h' ↦ Quotient.sound h') h,
      fun w ↦ by obtain ⟨u, rfl⟩ := hsurj w; exact ⟨NecQuotient.mk rel u, rfl⟩⟩
  exact ⟨rel, ⟨eqObj, fun {x y} ↦ homEquivOfStarBij φ hbij x y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end NonEdgeCollapsing

/-! ### 3. Unfolding Isomorphisms and the Coarsest N.E.C. Quotient -/

section UnfoldingAndCoarsest

/-- Heterogeneous congruence for `Path.cons` along target equality and arrow `HEq`. -/
theorem path_cons_heq {V : Type u} [Quiver.{v} V] {a b c₁ c₂ : V}
    (p : Path a b) (e₁ : b ⟶ c₁) (e₂ : b ⟶ c₂) (hc : c₁ = c₂) (he : e₁ ≍ e₂) :
    p.cons e₁ ≍ p.cons e₂ := by
  subst hc; rw [eq_of_heq he]

/-- Any prefunctor `φ : V ⥤q W` whose outgoing-star map `φ.star x` is bijective for every `x : V`
induces a canonical rooted quiver isomorphism between the unfolding trees rooted at `u` and
`φ.obj u`. -/
noncomputable def unfoldingEquivOfStarBij {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (φ : V ⥤q W)
    (hbij : ∀ x : V, Function.Bijective (φ.star x)) (u : V) :
    RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (φ.obj u)) (unfoldingRoot (φ.obj u)) := by
  classical
  let eqPS := _root_.Equiv.ofBijective (φ.pathStar u) (Prefunctor.pathStar_bijective φ hbij u)
  let toV : UnfoldingVertex u → UnfoldingVertex (φ.obj u) :=
    fun p ↦ ⟨φ.obj p.target, φ.mapPath p.path⟩
  let invV : UnfoldingVertex (φ.obj u) → UnfoldingVertex u :=
    fun q ↦ ⟨(eqPS.symm ⟨q.target, q.path⟩).1, (eqPS.symm ⟨q.target, q.path⟩).2⟩
  refine
    { objEquiv :=
        { toFun := toV
          invFun := invV
          left_inv := fun ⟨t, p⟩ ↦ UnfoldingVertex.ext
            (congrArg Sigma.fst (eqPS.left_inv ⟨t, p⟩)) (Sigma.ext_iff.mp (eqPS.left_inv ⟨t, p⟩)).2
          right_inv := fun ⟨w, q⟩ ↦ UnfoldingVertex.ext
            (congrArg Sigma.fst (eqPS.right_inv ⟨w, q⟩))
            (Sigma.ext_iff.mp (eqPS.right_inv ⟨w, q⟩)).2 }
      homEquiv := fun {p₁ p₂} ↦
        ⟨fun e ↦ ULift.up ⟨φ.map e.down.arrow, by
            dsimp [toV]; rw [← Prefunctor.mapPath_cons, e.down.eq_cons]⟩,
          fun f ↦
            let eqS := _root_.Equiv.ofBijective (φ.star p₁.target) (hbij p₁.target)
            let de := eqS.symm ⟨φ.obj p₂.target, f.down.arrow⟩
            have hde : φ.star p₁.target de = ⟨φ.obj p₂.target, f.down.arrow⟩ :=
              eqS.apply_symm_apply _
            have hde1 : φ.obj de.1 = φ.obj p₂.target := congrArg Sigma.fst hde
            have hcomp : φ.pathStar u ⟨de.1, p₁.path.cons de.2⟩ =
                φ.pathStar u ⟨p₂.target, p₂.path⟩ :=
              Sigma.ext hde1 (by
                change φ.mapPath (p₁.path.cons de.2) ≍ φ.mapPath p₂.path
                rw [Prefunctor.mapPath_cons]
                exact (path_cons_heq (φ.mapPath p₁.path) (φ.map de.2) f.down.arrow
                  hde1 (Sigma.ext_iff.mp hde).2).trans
                    (heq_of_eq f.down.eq_cons.symm))
            have hinj := (Prefunctor.pathStar_bijective φ hbij u).1 hcomp
            have hdp : de.1 = p₂.target := congrArg Sigma.fst hinj
            ULift.up ⟨homOfEq de.2 rfl hdp, eq_of_heq ((Sigma.ext_iff.mp hinj).2.symm.trans
              (path_cons_heq p₁.path de.2 (homOfEq de.2 rfl hdp) hdp
                (homOfEq_heq rfl hdp de.2).symm))⟩,
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      map_root := rfl }

/-- Quotienting by a non-edge-collapsing relation preserves the unfolding tree up to rooted quiver
isomorphism. -/
noncomputable def unfoldingEquivOfNecQuotient {V : Type u} [Quiver.{v} V]
    (rel : NonEdgeCollapsingRel V) (u : V) :
    RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (NecQuotient.mk rel u)) (unfoldingRoot (NecQuotient.mk rel u)) :=
  unfoldingEquivOfStarBij (NecQuotient.proj rel) (NecQuotient.proj_star_bijective rel) u

/-- Transport of unfolding-tree rooted equivalence along equality of base vertices. -/
def unfoldingRootCast {V : Type u} [Quiver.{v} V] {R₁ R₂ : V} (hR : R₁ = R₂) :
    RootedEquiv (UnfoldingVertex R₁) (unfoldingRoot R₁)
      (UnfoldingVertex R₂) (unfoldingRoot R₂) := by
  subst hR; exact RootedEquiv.refl _ _

/-- Any rooted quiver isomorphism `V ≃rq W` induces an isomorphism of unfolding trees. -/
noncomputable def unfoldingEquivOfRootedEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {R : V} {S : W} (e : RootedEquiv V R W S) :
    RootedEquiv (UnfoldingVertex R) (unfoldingRoot R)
      (UnfoldingVertex S) (unfoldingRoot S) :=
  (unfoldingEquivOfStarBij e.toEquiv.toPrefunctor (e.toEquiv.star_bijective) R).trans
    (unfoldingRootCast e.map_root)

/-- Canonical equivalence `Star u ≃ Star (unfoldingRoot u)` sending an outgoing arrow `e : u ⟶ w`
to the length-1 unfolding vertex `⟨w, .nil.cons e⟩`. -/
def unfoldingRootStarEquiv {V : Type u} [Quiver.{v} V] (u : V) :
    Star u ≃ Star (unfoldingRoot u) where
  toFun s := ⟨⟨s.1, Path.nil.cons s.2⟩, ULift.up ⟨s.2, rfl⟩⟩
  invFun t := ⟨t.1.target, t.2.down.arrow⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨⟨arr, hp⟩⟩⟩; dsimp at arr hp; subst hp; rfl

private def unfoldingExtendPath {V : Type u} [Quiver.{v} V] {u r : V} (p : Path u r) :
    ∀ {z : V} (q : Path r z), Path (⟨r, p⟩ : UnfoldingVertex u) ⟨z, p.comp q⟩
  | _, .nil => .nil
  | _, .cons q₀ e => (unfoldingExtendPath p q₀).cons (ULift.up ⟨e, by rw [Path.comp_cons]⟩)

private def unfoldingFactorPath {V : Type u} [Quiver.{v} V] {u : V}
    {a b : UnfoldingVertex u} :
    Path a b → Σ' r : Path a.target b.target, b.path = a.path.comp r
  | .nil => ⟨.nil, (Path.comp_nil _).symm⟩
  | .cons π₀ g =>
    let ⟨r₀, hr₀⟩ := unfoldingFactorPath π₀
    ⟨r₀.cons g.down.arrow, by rw [g.down.eq_cons, hr₀, Path.comp_cons]⟩

private lemma unfoldingVertex_eq_of_comp {V : Type u} [Quiver.{v} V] {u r : V}
    {p : Path u r} {a b : UnfoldingVertex r}
    (h : (⟨a.target, p.comp a.path⟩ : UnfoldingVertex u) = ⟨b.target, p.comp b.path⟩) :
    a = b := by
  have htar : a.target = b.target :=
    congrArg (UnfoldingVertex.target : UnfoldingVertex u → V) h
  have hpath : p.comp a.path ≍ p.comp b.path := (UnfoldingVertex.mk.injEq _ _ _ _).mp h |>.2
  rcases a with ⟨atar, ap⟩; rcases b with ⟨btar, bp⟩; dsimp at htar hpath; subst htar
  exact congrArg (UnfoldingVertex.mk _) (Path.comp_inj_right.mp (eq_of_heq hpath))

private noncomputable def unfoldingSubtreeEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {u : V} {w : W}
    (e : RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex w) (unfoldingRoot w))
    {p₁ : UnfoldingVertex u} {p₂ : UnfoldingVertex w} (hp : e.objEquiv p₁ = p₂) :
    RootedEquiv (UnfoldingVertex p₁.target) (unfoldingRoot p₁.target)
      (UnfoldingVertex p₂.target) (unfoldingRoot p₂.target) := by
  classical
  have hto : ∀ q : UnfoldingVertex p₁.target,
      Nonempty (Path p₂ (e.objEquiv ⟨q.target, p₁.path.comp q.path⟩)) := fun q ↦
    ⟨Path.cast hp rfl (e.toEquiv.toPrefunctor.mapPath (unfoldingExtendPath p₁.path q.path))⟩
  have hinv : ∀ q' : UnfoldingVertex p₂.target,
      Nonempty (Path p₁ (e.objEquiv.symm ⟨q'.target, p₂.path.comp q'.path⟩)) := fun q' ↦
    ⟨Path.cast (by change e.objEquiv.symm p₂ = p₁; rw [← hp, e.objEquiv.symm_apply_apply]) rfl
      (e.symm.toEquiv.toPrefunctor.mapPath (unfoldingExtendPath p₂.path q'.path))⟩
  let toV : UnfoldingVertex p₁.target → UnfoldingVertex p₂.target := fun q ↦
    ⟨(e.objEquiv ⟨q.target, p₁.path.comp q.path⟩).target, (unfoldingFactorPath (hto q).some).1⟩
  let invV : UnfoldingVertex p₂.target → UnfoldingVertex p₁.target := fun q' ↦
    ⟨(e.objEquiv.symm ⟨q'.target, p₂.path.comp q'.path⟩).target,
      (unfoldingFactorPath (hinv q').some).1⟩
  have hto_eq : ∀ q : UnfoldingVertex p₁.target,
      ⟨(toV q).target, p₂.path.comp (toV q).path⟩ = e.objEquiv ⟨q.target, p₁.path.comp q.path⟩ :=
    fun q ↦ UnfoldingVertex.ext rfl (heq_of_eq (unfoldingFactorPath (hto q).some).2.symm)
  have hinv_eq : ∀ q' : UnfoldingVertex p₂.target,
      ⟨(invV q').target, p₁.path.comp (invV q').path⟩ =
        e.objEquiv.symm ⟨q'.target, p₂.path.comp q'.path⟩ :=
    fun q' ↦ UnfoldingVertex.ext rfl (heq_of_eq (unfoldingFactorPath (hinv q').some).2.symm)
  refine
    { objEquiv :=
        { toFun := toV
          invFun := invV
          left_inv := fun q ↦ unfoldingVertex_eq_of_comp
            (by rw [hinv_eq, hto_eq]; exact e.objEquiv.symm_apply_apply _)
          right_inv := fun q' ↦ unfoldingVertex_eq_of_comp
            (by rw [hto_eq, hinv_eq]; exact e.objEquiv.apply_symm_apply _) }
      homEquiv := fun {q₁ q₂} ↦
        ⟨fun a ↦
          let b' := homCongr (hto_eq q₁).symm (hto_eq q₂).symm
            (e.homEquiv (ULift.up ⟨a.down.arrow, by rw [a.down.eq_cons, Path.comp_cons]⟩))
          ULift.up ⟨b'.down.arrow, Path.comp_injective_right p₂.path
            (by simpa [Path.comp_cons] using b'.down.eq_cons)⟩,
          fun b ↦
          let hb : (toV q₂).path = (toV q₁).path.cons b.down.arrow := b.down.eq_cons
          let d' : e.symm.objEquiv (e.objEquiv ⟨q₁.target, p₁.path.comp q₁.path⟩) ⟶
              e.symm.objEquiv (e.objEquiv ⟨q₂.target, p₁.path.comp q₂.path⟩) :=
            e.symm.homEquiv (homCongr (hto_eq q₁) (hto_eq q₂)
              (ULift.up ⟨b.down.arrow, by rw [hb, Path.comp_cons]⟩))
          let a' := homCongr (e.objEquiv.symm_apply_apply _) (e.objEquiv.symm_apply_apply _) d'
          ULift.up ⟨a'.down.arrow, Path.comp_injective_right p₁.path
            (by simpa [Path.comp_cons] using a'.down.eq_cons)⟩,
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      map_root := unfoldingVertex_eq_of_comp (p := p₂.path) (by
        change UnfoldingVertex.mk (toV (unfoldingRoot p₁.target)).target
          (p₂.path.comp (toV (unfoldingRoot p₁.target)).path) = _
        rw [hto_eq]
        change e.objEquiv ⟨p₁.target, p₁.path.comp .nil⟩ = ⟨p₂.target, p₂.path.comp .nil⟩
        rw [Path.comp_nil, Path.comp_nil, hp]) }

/-- Outgoing-star isomorphism between the roots of two isomorphic unfolding trees. -/
noncomputable def unfoldingRootStarIso {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {u : V} {w : W}
    (e : RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex w) (unfoldingRoot w)) :
    Star (unfoldingRoot u) ≃ Star (unfoldingRoot w) where
  toFun p := ⟨e.objEquiv p.1, homOfEq (e.homEquiv p.2) e.map_root rfl⟩
  invFun q := ⟨e.objEquiv.symm q.1, homOfEq (e.symm.homEquiv (homOfEq q.2 e.map_root.symm
    (e.objEquiv.apply_symm_apply q.1).symm)) (e.objEquiv.symm_apply_apply _)
    (e.objEquiv.symm_apply_apply _)⟩
  left_inv := fun ⟨p₁, _⟩ ↦ Sigma.ext (e.objEquiv.symm_apply_apply p₁)
    ((_root_.Equiv.cast_eq_iff_heq (congrArg (Hom (unfoldingRoot u))
      (e.objEquiv.symm_apply_apply p₁))).mp (Subsingleton.elim _ _))
  right_inv := fun ⟨q₁, _⟩ ↦ Sigma.ext (e.objEquiv.apply_symm_apply q₁)
    ((_root_.Equiv.cast_eq_iff_heq (congrArg (Hom (unfoldingRoot w))
      (e.objEquiv.apply_symm_apply q₁))).mp (Subsingleton.elim _ _))

/-- Outgoing-star equivalence `Star u ≃ Star w` induced by an isomorphism of their unfolding
trees. -/
noncomputable def unfoldingRootHomStarEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {u : V} {w : W}
    (e : RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex w) (unfoldingRoot w)) :
    Star u ≃ Star w :=
  (unfoldingRootStarEquiv u).trans ((unfoldingRootStarIso e).trans (unfoldingRootStarEquiv w).symm)

/-- Two vertices `u, w : V` are *unfolding-equivalent* if their unfolding trees are isomorphic as
rooted quivers. -/
def UnfoldingEquivRel (V : Type u) [Quiver.{v} V] : Setoid V where
  r u w := Nonempty (RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
    (UnfoldingVertex w) (unfoldingRoot w))
  iseqv := ⟨fun _ ↦ ⟨RootedEquiv.refl _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Canonical unfolding equivalence between a vertex `u` and its chosen class representative. -/
noncomputable def unfoldingRepEquiv {V : Type u} [Quiver.{v} V] (u : V) :
    RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (Quotient.mk (UnfoldingEquivRel V) u).out)
      (unfoldingRoot (Quotient.mk (UnfoldingEquivRel V) u).out) :=
  Classical.choice (Quotient.exact (Quotient.out_eq (Quotient.mk (UnfoldingEquivRel V) u)).symm)

private lemma unfoldingRootHomStarEquiv_child_eq {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {u : V} {w : W}
    (e : RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex w) (unfoldingRoot w)) (s : Star u) :
    e.objEquiv (unfoldingRootStarEquiv u s).1 =
      (unfoldingRootStarEquiv w (unfoldingRootHomStarEquiv e s)).1 := by
  simp [unfoldingRootHomStarEquiv, unfoldingRootStarIso]

/-- The coarsest non-edge-collapsing equivalence relation on `V`, identifying vertices iff their
unfolding trees are isomorphic as rooted quivers. -/
noncomputable def coarsestNecRel (V : Type u) [Quiver.{v} V] : NonEdgeCollapsingRel V where
  vertSetoid := UnfoldingEquivRel V
  starEquiv {u w} h :=
    let hq : (Quotient.mk (UnfoldingEquivRel V) u).out =
        (Quotient.mk (UnfoldingEquivRel V) w).out := congrArg Quotient.out (Quotient.sound h)
    (unfoldingRootHomStarEquiv (unfoldingRepEquiv u)).trans
      ((starTransport hq).trans (unfoldingRootHomStarEquiv (unfoldingRepEquiv w)).symm)
  starEquiv_refl u := by
    ext s : 1; dsimp [_root_.Equiv.trans, starTransport]
    exact (unfoldingRootHomStarEquiv (unfoldingRepEquiv u)).left_inv s
  starEquiv_trans {u w z} huw hwz s := by
    apply (unfoldingRootHomStarEquiv (unfoldingRepEquiv z)).injective
    simp only [_root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply]
    have h₁ : (Quotient.mk (UnfoldingEquivRel V) u).out =
        (Quotient.mk (UnfoldingEquivRel V) w).out := congrArg Quotient.out (Quotient.sound huw)
    have h₂ : (Quotient.mk (UnfoldingEquivRel V) w).out =
        (Quotient.mk (UnfoldingEquivRel V) z).out := congrArg Quotient.out (Quotient.sound hwz)
    have hcomp : ∀ {a b c : V} (hab : a = b) (hbc : b = c) (hac : a = c) (t : Star a),
        starTransport hac t = starTransport hbc (starTransport hab t) := by
      rintro a _ _ rfl rfl _ _; rfl
    exact hcomp h₁ h₂ _ _
  target_rel {u w} h s := by
    have hq : (Quotient.mk (UnfoldingEquivRel V) u).out =
        (Quotient.mk (UnfoldingEquivRel V) w).out := congrArg Quotient.out (Quotient.sound h)
    let eu := unfoldingRepEquiv u
    let ew := unfoldingRepEquiv w
    let staru := unfoldingRootHomStarEquiv eu
    let starw := unfoldingRootHomStarEquiv ew
    have h1 : (UnfoldingEquivRel V).r s.1 (staru s).1 :=
      ⟨unfoldingSubtreeEquiv eu (unfoldingRootHomStarEquiv_child_eq eu s)⟩
    let t' := starw.symm (starTransport hq (staru s))
    have hchild : ew.objEquiv (unfoldingRootStarEquiv w t').1 =
        (unfoldingRootStarEquiv _ (starTransport hq (staru s))).1 := by
      rw [unfoldingRootHomStarEquiv_child_eq ew t']
      exact congrArg (fun x ↦ (unfoldingRootStarEquiv _ x).1) (starw.apply_symm_apply _)
    exact (UnfoldingEquivRel V).iseqv.trans h1 ((UnfoldingEquivRel V).iseqv.trans
      ⟨unfoldingRootCast rfl⟩ ((UnfoldingEquivRel V).iseqv.symm ⟨unfoldingSubtreeEquiv ew hchild⟩))

private noncomputable def unfoldingQuotEquivOfIso {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {R : V} {S : W}
    (hR : RootedConnected R) (hS : RootedConnected S)
    (e : RootedEquiv (UnfoldingVertex R) (unfoldingRoot R)
      (UnfoldingVertex S) (unfoldingRoot S)) :
    RootedEquiv (NecQuotient (coarsestNecRel V)) (NecQuotient.mk (coarsestNecRel V) R)
      (NecQuotient (coarsestNecRel W)) (NecQuotient.mk (coarsestNecRel W) S) := by
  classical
  let fV : V → NecQuotient (coarsestNecRel W) :=
    fun u ↦ NecQuotient.mk (coarsestNecRel W) (e.objEquiv ⟨u, (hR.nonempty_path u).some⟩).target
  let fW : W → NecQuotient (coarsestNecRel V) :=
    fun w ↦ NecQuotient.mk (coarsestNecRel V)
      (e.objEquiv.symm ⟨w, (hS.nonempty_path w).some⟩).target
  have hsubV : ∀ u : V, RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (e.objEquiv ⟨u, (hR.nonempty_path u).some⟩).target)
      (unfoldingRoot (e.objEquiv ⟨u, (hR.nonempty_path u).some⟩).target) :=
    fun u ↦ unfoldingSubtreeEquiv e (p₁ := ⟨u, (hR.nonempty_path u).some⟩) rfl
  have hsubW : ∀ w : W, RootedEquiv (UnfoldingVertex w) (unfoldingRoot w)
      (UnfoldingVertex (e.objEquiv.symm ⟨w, (hS.nonempty_path w).some⟩).target)
      (unfoldingRoot (e.objEquiv.symm ⟨w, (hS.nonempty_path w).some⟩).target) :=
    fun w ↦ unfoldingSubtreeEquiv e.symm (p₁ := ⟨w, (hS.nonempty_path w).some⟩) rfl
  let toV : NecQuotient (coarsestNecRel V) → NecQuotient (coarsestNecRel W) :=
    Quotient.lift fV fun u₁ u₂ ⟨eu⟩ ↦
      (NecQuotient.mk_eq_iff _).mpr ⟨((hsubV u₁).symm.trans eu).trans (hsubV u₂)⟩
  let invV : NecQuotient (coarsestNecRel W) → NecQuotient (coarsestNecRel V) :=
    Quotient.lift fW fun w₁ w₂ ⟨ew⟩ ↦
      (NecQuotient.mk_eq_iff _).mpr ⟨((hsubW w₁).symm.trans ew).trans (hsubW w₂)⟩
  have hleft : Function.LeftInverse invV toV := Quotient.ind fun u ↦
    (NecQuotient.mk_eq_iff _).mpr ⟨((hsubV u).trans (hsubW _)).symm⟩
  have hright : Function.RightInverse invV toV := Quotient.ind fun w ↦
    (NecQuotient.mk_eq_iff _).mpr ⟨((hsubW w).trans (hsubV _)).symm⟩
  let outV : NecQuotient (coarsestNecRel V) → V :=
    fun x ↦ Quotient.out (x : Quotient (coarsestNecRel V).vertSetoid)
  let outW : NecQuotient (coarsestNecRel W) → W :=
    fun y ↦ Quotient.out (y : Quotient (coarsestNecRel W).vertSetoid)
  have houtV : ∀ x, NecQuotient.mk (coarsestNecRel V) (outV x) = x := fun x ↦ Quotient.out_eq x
  have houtW : ∀ y, NecQuotient.mk (coarsestNecRel W) (outW y) = y := fun y ↦ Quotient.out_eq y
  have hrep_eq : ∀ x : NecQuotient (coarsestNecRel V), Nonempty (RootedEquiv
      (UnfoldingVertex (outV x)) (unfoldingRoot (outV x))
      (UnfoldingVertex (outW (toV x))) (unfoldingRoot (outW (toV x)))) :=
    Quotient.ind fun u ↦ by
      have h1 : (UnfoldingEquivRel V).r (outV (NecQuotient.mk (coarsestNecRel V) u)) u :=
        Quotient.exact (Quotient.out_eq _)
      have h2 : (UnfoldingEquivRel W).r (e.objEquiv ⟨u, (hR.nonempty_path u).some⟩).target
          (outW (toV (NecQuotient.mk (coarsestNecRel V) u))) :=
        Quotient.exact (Quotient.out_eq _).symm
      exact ⟨(h1.some.trans (hsubV u)).trans h2.some⟩
  let eqStar : ∀ x : NecQuotient (coarsestNecRel V), Star x ≃ Star (toV x) :=
    fun x ↦ (starTransport (houtV x).symm).trans
      ((NecQuotient.starEquiv (coarsestNecRel V) (outV x)).symm.trans
        ((unfoldingRootHomStarEquiv (hrep_eq x).some).trans
          ((NecQuotient.starEquiv (coarsestNecRel W) (outW (toV x))).trans
            (starTransport (houtW (toV x))))))
  have hstar_target : ∀ (x : NecQuotient (coarsestNecRel V)) (s : Star x),
      toV s.1 = (eqStar x s).1 := fun x ⟨y, α⟩ ↦ by
    let s₀ : Star (outV x) := (NecQuotient.starEquiv (coarsestNecRel V) (outV x)).symm
      (starTransport (houtV x).symm ⟨y, α⟩)
    have hs₀_tar : NecQuotient.mk (coarsestNecRel V) s₀.1 = y :=
      congrArg Sigma.fst ((NecQuotient.starEquiv (coarsestNecRel V) (outV x)).apply_symm_apply
        (starTransport (houtV x).symm ⟨y, α⟩))
    have heq_tar : (eqStar x ⟨y, α⟩).1 =
        NecQuotient.mk (coarsestNecRel W) ((unfoldingRootHomStarEquiv (hrep_eq x).some) s₀).1 := rfl
    rw [heq_tar]; change toV y = _
    rw [← hs₀_tar]; exact (NecQuotient.mk_eq_iff _).mpr ⟨(hsubV s₀.1).symm.trans
      (unfoldingSubtreeEquiv (hrep_eq x).some (unfoldingRootHomStarEquiv_child_eq _ s₀))⟩
  let starLift (x y : NecQuotient (coarsestNecRel V)) (α : x ⟶ y) : toV x ⟶ toV y :=
    homOfEq (eqStar x ⟨y, α⟩).2 rfl (hstar_target x ⟨y, α⟩).symm
  let starLiftInv (x y : NecQuotient (coarsestNecRel V)) (β : toV x ⟶ toV y) : x ⟶ y :=
    let t := (eqStar x).symm ⟨toV y, β⟩
    homOfEq t.2 rfl (hleft.injective ((hstar_target x t).trans
      (congrArg Sigma.fst ((eqStar x).apply_symm_apply ⟨toV y, β⟩))))
  refine
    { objEquiv := ⟨toV, invV, hleft, hright⟩
      homEquiv := fun {x y} ↦ ⟨starLift x y, starLiftInv x y,
        fun α ↦ by
          have hs₁ : (⟨toV y, starLift x y α⟩ : Star (toV x)) = eqStar x ⟨y, α⟩ :=
            Sigma.ext (hstar_target x ⟨y, α⟩)
              (homOfEq_heq rfl (hstar_target x ⟨y, α⟩).symm (eqStar x ⟨y, α⟩).2)
          have hsym : (eqStar x).symm ⟨toV y, starLift x y α⟩ = ⟨y, α⟩ := by
            rw [hs₁]; exact (eqStar x).left_inv ⟨y, α⟩
          have h2 : (⟨y, starLiftInv x y (starLift x y α)⟩ : Star x) =
              (eqStar x).symm ⟨toV y, starLift x y α⟩ :=
            Sigma.ext (congrArg Sigma.fst hsym).symm
              (homOfEq_heq rfl _ ((eqStar x).symm ⟨toV y, starLift x y α⟩).2)
          exact eq_of_heq (Sigma.ext_iff.mp (h2.trans hsym)).2,
        fun β ↦ by
          have h2 : (⟨y, starLiftInv x y β⟩ : Star x) = (eqStar x).symm ⟨toV y, β⟩ :=
            Sigma.ext (hleft.injective ((hstar_target x _).trans
              (congrArg Sigma.fst ((eqStar x).apply_symm_apply ⟨toV y, β⟩)))).symm
              (homOfEq_heq rfl _ ((eqStar x).symm ⟨toV y, β⟩).2)
          have h3 : eqStar x ⟨y, starLiftInv x y β⟩ = ⟨toV y, β⟩ := by
            rw [h2]; exact (eqStar x).right_inv ⟨toV y, β⟩
          exact eq_of_heq (Sigma.ext_iff.mp (Sigma.ext
            ((hstar_target x _).trans (congrArg Sigma.fst h3))
            ((homOfEq_heq rfl (hstar_target x _).symm _).trans
              (Sigma.ext_iff.mp h3).2) :
            (⟨toV y, starLift x y (starLiftInv x y β)⟩ : Star (toV x)) = ⟨toV y, β⟩)).2⟩
      map_root := (NecQuotient.mk_eq_iff _).mpr ⟨(e.symm.trans (hsubV R)).symm⟩ }

/-- Two rooted graphs `(V, R)` and `(W, S)` have isomorphic unfolding trees if and only if there
exist non-edge-collapsing equivalence relations `relV` on `V` and `relW` on `W` yielding isomorphic
rooted quotients `NecQuotient relV ≃rq NecQuotient relW`. -/
theorem unfolding_iso_iff_exists_necQuotient_iso {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {R : V} {S : W}
    (hR : RootedConnected R) (hS : RootedConnected S) :
    Nonempty (RootedEquiv (UnfoldingVertex R) (unfoldingRoot R)
      (UnfoldingVertex S) (unfoldingRoot S)) ↔
      ∃ (relV : NonEdgeCollapsingRel V) (relW : NonEdgeCollapsingRel W),
        Nonempty (RootedEquiv (NecQuotient relV) (NecQuotient.mk relV R)
          (NecQuotient relW) (NecQuotient.mk relW S)) :=
  ⟨fun ⟨e⟩ ↦ ⟨coarsestNecRel V, coarsestNecRel W, ⟨unfoldingQuotEquivOfIso hR hS e⟩⟩,
    fun ⟨relV, relW, ⟨q⟩⟩ ↦ ⟨((unfoldingEquivOfNecQuotient relV R).trans
      (unfoldingEquivOfRootedEquiv q)).trans (unfoldingEquivOfNecQuotient relW S).symm⟩⟩

/-- A quiver `V` is non-redundant if and only if distinct vertices have non-isomorphic unfolding
trees. -/
theorem isNonRedundant_iff_unfolding_injective (V : Type u) [Quiver.{v} V] :
    IsNonRedundant V ↔ ∀ u w : V,
      Nonempty (RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
        (UnfoldingVertex w) (unfoldingRoot w)) → u = w :=
  ⟨fun hNR u w h ↦ hNR (coarsestNecRel V) u w h, fun hinj rel u w h ↦ hinj u w
    ⟨(unfoldingEquivOfNecQuotient rel u).trans
      ((unfoldingRootCast ((NecQuotient.mk_eq_iff rel).mpr h)).trans
        (unfoldingEquivOfNecQuotient rel w).symm)⟩⟩

/-- Non-redundancy is invariant under quiver isomorphism. -/
theorem IsNonRedundant.ofEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] (e : Quiver.Equiv V W) (hNR : IsNonRedundant W) :
    IsNonRedundant V :=
  (isNonRedundant_iff_unfolding_injective V).mpr fun u w ⟨eu⟩ ↦
    e.objEquiv.injective ((isNonRedundant_iff_unfolding_injective W).mp hNR _ _
      ⟨((unfoldingEquivOfStarBij e.toPrefunctor (e.star_bijective) u).symm.trans eu).trans
        (unfoldingEquivOfStarBij e.toPrefunctor (e.star_bijective) w)⟩)

/-- The quotient `NecQuotient (coarsestNecRel V)` is non-redundant for every quiver `V`. -/
theorem isNonRedundant_necQuotient_coarsestNecRel (V : Type u) [Quiver.{v} V] :
    IsNonRedundant (NecQuotient (coarsestNecRel V)) :=
  (isNonRedundant_iff_unfolding_injective _).mpr fun x y ⟨exy⟩ ↦ by
    obtain ⟨u, rfl⟩ := NecQuotient.mk_surjective (coarsestNecRel V) x
    obtain ⟨w, rfl⟩ := NecQuotient.mk_surjective (coarsestNecRel V) y
    exact (NecQuotient.mk_eq_iff (coarsestNecRel V)).mpr
      ⟨((unfoldingEquivOfNecQuotient (coarsestNecRel V) u).trans exy).trans
        (unfoldingEquivOfNecQuotient (coarsestNecRel V) w).symm⟩

/-- Equivalence relation isolating `R` while quotienting `V \ {R}` by unfolding equivalence. -/
def rootPreservingSetoid {V : Type u} [Quiver.{v} V] (R : V) : Setoid V where
  r u w := (u = R ∧ w = R) ∨ (u ≠ R ∧ w ≠ R ∧ (UnfoldingEquivRel V).r u w)
  iseqv :=
    { refl u := by by_cases hu : u = R <;> simp [hu]
      symm := fun | Or.inl ⟨h₁, h₂⟩ => Or.inl ⟨h₂, h₁⟩
                  | Or.inr ⟨hu, hw, h⟩ => Or.inr ⟨hw, hu, (UnfoldingEquivRel V).iseqv.symm h⟩
      trans := fun
        | Or.inl ⟨hu, _⟩, Or.inl ⟨_, hz⟩ => Or.inl ⟨hu, hz⟩
        | Or.inl ⟨_, hw⟩, Or.inr ⟨hw', _, _⟩ => (hw' hw).elim
        | Or.inr ⟨_, hw, _⟩, Or.inl ⟨hw', _⟩ => (hw hw').elim
        | Or.inr ⟨hu, _, h₁⟩, Or.inr ⟨_, hz, h₂⟩ =>
            Or.inr ⟨hu, hz, (UnfoldingEquivRel V).iseqv.trans h₁ h₂⟩ }

/-- `rootPreservingSetoid R` refines `UnfoldingEquivRel V`. -/
theorem rootPreservingSetoid_le {V : Type u} [Quiver.{v} V] {R u w : V}
    (h : (rootPreservingSetoid R).r u w) : (UnfoldingEquivRel V).r u w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, _, heq⟩
  exacts [(UnfoldingEquivRel V).iseqv.refl _, heq]

/-- For any vertex `R : V` with no incoming arrows, isolating `R` while quotienting `V \ {R}`
by unfolding equivalence produces a non-edge-collapsing quotient whose non-root vertices are
mutually non-equivalent and whose root remains isolated. -/
noncomputable def rootPreservingNonRedundantRel {V : Type u} [Quiver.{v} V]
    (R : V) (hnoin : ∀ a : V, IsEmpty (a ⟶ R)) : NonEdgeCollapsingRel V where
  vertSetoid := rootPreservingSetoid R
  starEquiv h := (coarsestNecRel V).starEquiv (rootPreservingSetoid_le h)
  starEquiv_refl u := (coarsestNecRel V).starEquiv_refl u
  starEquiv_trans _ _ s := (coarsestNecRel V).starEquiv_trans _ _ s
  target_rel {u w} h s := Or.inr ⟨fun hsR ↦ (hnoin u).false (hsR ▸ s.2),
    fun hsR ↦ (hnoin w).false (hsR ▸
      ((coarsestNecRel V).starEquiv (rootPreservingSetoid_le h) s).2),
    (coarsestNecRel V).target_rel (rootPreservingSetoid_le h) s⟩

/-- Existence of a root-preserving non-edge-collapsing quotient whose non-root vertices are
pairwise unfolding-inequivalent (`IsNonRedundant` away from the root) and whose root has no
incoming arrows. -/
theorem exists_rootPreserving_nonRedundant_necQuotient {V : Type u} [Quiver.{v} V]
    (R : V) (hnoin : ∀ a : V, IsEmpty (a ⟶ R)) :
    ∃ rel : NonEdgeCollapsingRel V,
      (∀ u : V, NecQuotient.mk rel u = NecQuotient.mk rel R ↔ u = R) ∧
      (∀ a : NecQuotient rel, IsEmpty (a ⟶ NecQuotient.mk rel R)) ∧
      Nonempty (Star (NecQuotient.mk rel R) ≃ Star R) ∧
      (∀ x y : NecQuotient rel, x ≠ NecQuotient.mk rel R → y ≠ NecQuotient.mk rel R →
        Nonempty (RootedEquiv (UnfoldingVertex x) (unfoldingRoot x)
          (UnfoldingVertex y) (unfoldingRoot y)) → x = y) := by
  let rel := rootPreservingNonRedundantRel R hnoin
  have hmk_root : ∀ u : V, NecQuotient.mk rel u = NecQuotient.mk rel R ↔ u = R := fun u ↦ by
    rw [NecQuotient.mk_eq_iff]
    exact ⟨fun | Or.inl ⟨hu, _⟩ => hu | Or.inr ⟨_, hR, _⟩ => (hR rfl).elim,
      fun hu ↦ Or.inl ⟨hu, rfl⟩⟩
  refine ⟨rel, hmk_root, fun a ↦ ⟨fun α ↦ ?_⟩, ⟨(NecQuotient.starEquiv rel R).symm⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := NecQuotient.mk_surjective rel a
    let t := (NecQuotient.starEquiv rel u).symm ⟨NecQuotient.mk rel R, α⟩
    have happ : NecQuotient.mk rel t.1 = NecQuotient.mk rel R := congrArg Sigma.fst
      ((NecQuotient.starEquiv rel u).apply_symm_apply ⟨NecQuotient.mk rel R, α⟩)
    exact (hnoin u).false (((hmk_root t.1).mp happ) ▸ t.2)
  · intro x y hx hy ⟨e⟩
    obtain ⟨u, rfl⟩ := NecQuotient.mk_surjective rel x
    obtain ⟨w, rfl⟩ := NecQuotient.mk_surjective rel y
    rw [NecQuotient.mk_eq_iff]
    exact Or.inr ⟨fun h ↦ hx (h ▸ rfl), fun h ↦ hy (h ▸ rfl),
      ⟨((unfoldingEquivOfNecQuotient rel u).trans e).trans
        (unfoldingEquivOfNecQuotient rel w).symm⟩⟩

end UnfoldingAndCoarsest

/-! ### 4. Concrete Base-Case and Sharpness Witnesses -/

section QuotientWitnesses

/-- Base-case witness: the 2-vertex directed cycle `false → true → false` is reducible
(`¬ IsNonRedundant`) and admits a non-edge-collapsing quotient isomorphic (`Quiver.Equiv`) to the
1-vertex single-loop quiver on `Unit` (which is `IsNonRedundant`). -/
theorem twoCycleNecQuotient_equiv_oneLoop :
    ∃ (V W : Type) (_ : Quiver.{0} V) (_ : Quiver.{0} W) (_ : Fintype V) (_ : Fintype W)
      (rel : NonEdgeCollapsingRel V),
      ¬ IsNonRedundant V ∧ IsNonRedundant W ∧ Nonempty (Quiver.Equiv (NecQuotient rel) W) := by
  let qTwo : Quiver.{0} Bool :=
    { Hom := fun a b ↦ match a, b with
        | false, true => Unit
        | true, false => Unit
        | _, _ => PEmpty.{1} }
  let qOne : Quiver.{0} Unit := { Hom := fun _ _ ↦ Unit }
  let φ : @Prefunctor Bool qTwo Unit qOne :=
    { obj := fun _ ↦ ()
      map := fun {a b} e ↦ match a, b, e with
        | false, true, () => ()
        | true, false, () => ()
        | false, false, e => PEmpty.elim e
        | true, true, e => PEmpty.elim e }
  have hbij : ∀ u : Bool, Function.Bijective (φ.star u) := fun u ↦ by
    cases u with
    | false =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | _, e₁⟩ ⟨_ | _, e₂⟩ _
        · exact PEmpty.elim e₁
        · exact PEmpty.elim e₁
        · exact PEmpty.elim e₂
        · cases e₁; cases e₂; rfl
      · rintro ⟨⟨⟩, ⟨⟩⟩
        exact ⟨⟨true, ()⟩, rfl⟩
    | true =>
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | _, e₁⟩ ⟨_ | _, e₂⟩ _
        · cases e₁; cases e₂; rfl
        · exact PEmpty.elim e₂
        · exact PEmpty.elim e₁
        · exact PEmpty.elim e₁
      · rintro ⟨⟨⟩, ⟨⟩⟩
        exact ⟨⟨false, ()⟩, rfl⟩
  let : Quiver.{0} Bool := qTwo
  let : Quiver.{0} Unit := qOne
  obtain ⟨rel, ψ, hobj, _⟩ :=
    necQuotientEquivOfSurjectiveStarBij φ (fun | () => ⟨false, rfl⟩) hbij
  have hnotNR : ¬ IsNonRedundant Bool := fun hNR ↦ by
    have hmk : NecQuotient.mk rel false = NecQuotient.mk rel true :=
      ψ.objEquiv.injective (by simp [hobj])
    exact Bool.false_ne_true (hNR rel false true ((NecQuotient.mk_eq_iff rel).mp hmk))
  have hNRW : IsNonRedundant Unit := fun _ u w _ ↦ by cases u; cases w; rfl
  exact ⟨Bool, Unit, qTwo, qOne, inferInstance, inferInstance, rel, hnotNR, hNRW, ⟨ψ⟩⟩

/-- Sharpness witness: non-redundancy (`IsNonRedundant`) does not require connectedness or equal
out-degrees; the disconnected 2-vertex quiver with `2` loops at `false` and `1` loop at `true` is
`IsNonRedundant`. -/
theorem twoLoopQuiver_isNonRedundant :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V),
      IsNonRedundant V ∧ ¬ Subsingleton (WeaklyConnectedComponent V) := by
  let qSkew : Quiver.{0} Bool :=
    { Hom := fun a b ↦ match a, b with
        | false, false => Bool
        | true, true => Unit
        | _, _ => PEmpty.{1} }
  let : Quiver.{0} Bool := qSkew
  have : ∀ a b : Bool, Fintype (a ⟶ b) := fun a b ↦ by
    cases a <;> cases b
    · exact inferInstanceAs (Fintype Bool)
    · exact inferInstanceAs (Fintype PEmpty.{1})
    · exact inferInstanceAs (Fintype PEmpty.{1})
    · exact inferInstanceAs (Fintype Unit)
  have hcardF : Fintype.card (Star false) = 2 := by
    simpa using Fintype.card_congr
      (⟨fun | ⟨false, b⟩ => b | ⟨true, e⟩ => PEmpty.elim e, fun b ↦ ⟨false, b⟩,
        fun | ⟨false, _⟩ => rfl | ⟨true, e⟩ => PEmpty.elim e, fun _ ↦ rfl⟩ :
          Star false ≃ Bool)
  have hcardT : Fintype.card (Star true) = 1 := by
    simpa using Fintype.card_congr
      (⟨fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, ()⟩ => (), fun () ↦ ⟨true, ()⟩,
        fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, ()⟩ => rfl, fun () ↦ rfl⟩ :
          Star true ≃ Unit)
  have hNR : IsNonRedundant Bool := fun rel u w h ↦ by
    rcases u with _ | _ <;> rcases w with _ | _
    · rfl
    · have hc := Fintype.card_congr (rel.starEquiv h); omega
    · have hc := Fintype.card_congr (rel.starEquiv h); omega
    · rfl
  have hnotW : ¬ Subsingleton (WeaklyConnectedComponent Bool) := fun hsub ↦ by
    obtain ⟨p⟩ := (WeaklyConnectedComponent.eq false true).mp (hsub.elim _ _)
    have aux : ∀ {x y : Bool}, @Path (Symmetrify Bool) _ x y → x = y := by
      intro x y q
      induction q with
      | nil => rfl
      | @cons c d _ e ih =>
        rw [ih]
        rcases c with _ | _ <;> rcases d with _ | _ <;>
          rcases e with f | f <;> first | rfl | exact PEmpty.elim f
    exact Bool.false_ne_true (aux p)
  exact ⟨Bool, qSkew, inferInstance, hNR, hnotW⟩

end QuotientWitnesses

end Quiver
