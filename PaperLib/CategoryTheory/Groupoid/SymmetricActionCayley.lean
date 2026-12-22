/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Symmetric Groupoids, Groupoid Actions, Cayley Digraphs, and Equivariant Bijections

This module develops the general theory of groupoid actions via functors into the symmetric
groupoid $\mathcal{S}(\mathbb{X})$ of subsets and bijections on a type $\mathbb{X}$:

1. **Symmetric groupoid $\mathcal{S}(\mathbb{X})$**: `SymmGroupoidObj 𝕏` (subsets of `𝕏`),
   morphisms `SymmGroupoidHom S T` (bijections `↥S.carrier ≃ ↥T.carrier`), the groupoid
   instance `instGroupoidSymmGroupoidObj`, and application/extensionality API `symmHomApply`.
2. **Groupoid actions and Cayley digraphs**: `SymmGroupoidAction 𝒢 𝕏 := 𝒢 ⥤ SymmGroupoidObj 𝕏`,
   the Cayley digraph `cayleyDigraph F : Digraph 𝕏`, automatic symmetry
   `isSymmetric_cayleyDigraph`, orbit equivalence `OrbitRel F` and orbits `orbitSet F x₀`,
   restriction to an orbit `SymmGroupoidAction.restrictOrbit`, and transitivity
   `IsTransitiveAction F`.
3. **Equivariant bijections and Cayley digraph isomorphisms**: induced symmetric-groupoid
   transport `symmGroupoidMap ω`, `IsEquivariantBijection F B ω` (commutativity up to transport
   by `ω : 𝕏 ≃ 𝕐`), `Digraph.Iso` transport `IsEquivariantBijection.toDigraphIso`,
   orbit/transitivity invariance, and a nontrivial transitive witness on `Bool`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `CategoryTheory.SymmGroupoidObj`, `CategoryTheory.SymmGroupoidHom`,
  `CategoryTheory.instGroupoidSymmGroupoidObj`, `CategoryTheory.symmHomApply`: the symmetric
  groupoid $\mathcal{S}(\mathbb{X})$ of subsets and bijections on `𝕏`.
- `CategoryTheory.SymmGroupoidAction`, `CategoryTheory.cayleyDigraph`,
  `CategoryTheory.OrbitRel`, `CategoryTheory.orbitSet`, `CategoryTheory.IsTransitiveAction`,
  `CategoryTheory.SymmGroupoidAction.restrictOrbit`: groupoid actions, Cayley digraphs, orbits,
  transitivity, and orbit restrictions.
- `CategoryTheory.subtypeImageEquiv`, `CategoryTheory.symmGroupoidMap`,
  `CategoryTheory.IsEquivariantBijection`, `CategoryTheory.IsEquivariantBijection.toDigraphIso`:
  transport functors, equivariant bijections, and induced Cayley digraph isomorphisms.
- `CategoryTheory.boolSwapAction`: transitive action of the cyclic group of order two on `Bool`.

## Main results

- `CategoryTheory.symmGroupoidAction_map_inv`, `CategoryTheory.isSymmetric_cayleyDigraph`,
  `CategoryTheory.orbitRel_symm`, `CategoryTheory.orbitSet_eq_of_mem`,
  `CategoryTheory.isTransitiveAction_restrictOrbit`: functorial inversion, symmetry of Cayley
  digraphs, orbit equivalence, and transitivity of orbit restrictions.
- `CategoryTheory.IsEquivariantBijection.symm`, `CategoryTheory.IsEquivariantBijection.trans`,
  `CategoryTheory.IsEquivariantBijection.orbitRel_iff`,
  `CategoryTheory.IsEquivariantBijection.orbitSet_image`,
  `CategoryTheory.IsEquivariantBijection.isTransitiveAction_iff`: closure of equivariant
  bijections under inversion and composition, and invariance of orbits and transitivity.
- `CategoryTheory.isTransitiveAction_boolSwapAction`: transitivity of `boolSwapAction`.

## References

- Ronald Brown, *Topology and Groupoids*, BookSurge (2006).
- Ronald Brown, *From Groups to Groupoids: a Brief Survey*, Bull. London Math. Soc. **19**
  (1987), 113–134, doi:10.1112/blms/19.2.113.
- Philip J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold Mathematical
  Studies **32** (1971).
* Ian M. Musson, *Young diagrams, deformed Calogero-Moser systems and Cayley graphs*,
  arXiv:2412.16259 (2024) (source licensed under CC BY 4.0).

## Tags

symmetric groupoid, groupoid action, Cayley digraph, orbit, equivariant bijection
-/

public section

namespace CategoryTheory

section SymmetricGroupoid

universe u v w

/-- Objects of the symmetric groupoid $\mathcal{S}(\mathbb{X})$ on a type $\mathbb{X}$,
consisting of subsets `carrier : Set 𝕏`. -/
@[ext]
structure SymmGroupoidObj (𝕏 : Type u) where
  /-- The underlying subset of `𝕏`. -/
  carrier : Set 𝕏

/-- Morphisms between objects `S` and `T` of the symmetric groupoid $\mathcal{S}(\mathbb{X})$,
given by bijections `↥S.carrier ≃ ↥T.carrier`. -/
@[ext]
structure SymmGroupoidHom {𝕏 : Type u} (S T : SymmGroupoidObj 𝕏) where
  /-- The underlying bijection between subtypes. -/
  toEquiv : ↥S.carrier ≃ ↥T.carrier

instance instCoeFunSymmGroupoidHom {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏} :
    CoeFun (SymmGroupoidHom S T) (fun _ ↦ ↥S.carrier → ↥T.carrier) where
  coe f := f.toEquiv

/-- Groupoid structure on `SymmGroupoidObj 𝕏` whose morphisms `S ⟶ T` are bijections
`SymmGroupoidHom S T`. -/
@[expose, instance_reducible]
def instGroupoidSymmGroupoidObj (𝕏 : Type u) : Groupoid.{u} (SymmGroupoidObj 𝕏) where
  Hom S T := SymmGroupoidHom S T
  id S := ⟨Equiv.refl ↥S.carrier⟩
  comp f g := ⟨f.toEquiv.trans g.toEquiv⟩
  inv f := ⟨f.toEquiv.symm⟩
  id_comp f := SymmGroupoidHom.ext (Equiv.refl_trans f.toEquiv)
  comp_id f := SymmGroupoidHom.ext (Equiv.trans_refl f.toEquiv)
  assoc f g h := SymmGroupoidHom.ext (Equiv.trans_assoc f.toEquiv g.toEquiv h.toEquiv)
  inv_comp f := SymmGroupoidHom.ext (Equiv.symm_trans_self f.toEquiv)
  comp_inv f := SymmGroupoidHom.ext (Equiv.self_trans_symm f.toEquiv)

attribute [instance] instGroupoidSymmGroupoidObj

/-- Apply a morphism in `SymmGroupoidObj 𝕏` to an element of the source subtype. -/
def symmHomApply {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏} (f : S ⟶ T) (x : ↥S.carrier) :
    ↥T.carrier :=
  (f : SymmGroupoidHom S T).toEquiv x

/-- Definitional unfolding of `symmHomApply`. -/
theorem symmHomApply_def {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏}
    (f : S ⟶ T) (x : ↥S.carrier) :
    symmHomApply f x = (f : SymmGroupoidHom S T).toEquiv x := by rfl

/-- Evaluation of `symmHomApply` on a `SymmGroupoidHom` constructor. -/
@[simp, grind =]
theorem symmHomApply_mk {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏}
    (e : ↥S.carrier ≃ ↥T.carrier) (x : ↥S.carrier) :
    symmHomApply ({ toEquiv := e } : SymmGroupoidHom S T) x = e x := by rfl

/-- Extensionality for morphisms in `SymmGroupoidObj 𝕏`. -/
@[ext]
theorem symmHom_ext {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏} {f g : S ⟶ T}
    (h : ∀ x : ↥S.carrier, symmHomApply f x = symmHomApply g x) : f = g :=
  SymmGroupoidHom.ext (Equiv.ext h)

/-- Identity morphism in `SymmGroupoidObj 𝕏`. -/
@[simp, grind =]
theorem symmHomApply_id {𝕏 : Type u} (S : SymmGroupoidObj 𝕏) (x : ↥S.carrier) :
    symmHomApply (𝟙 S) x = x := by rfl

/-- Composition of morphisms in `SymmGroupoidObj 𝕏`. -/
@[simp, grind =]
theorem symmHomApply_comp {𝕏 : Type u} {R S T : SymmGroupoidObj 𝕏}
    (f : R ⟶ S) (g : S ⟶ T) (x : ↥R.carrier) :
    symmHomApply (f ≫ g) x = symmHomApply g (symmHomApply f x) := by rfl

/-- Inverse of a morphism in `SymmGroupoidObj 𝕏`. -/
theorem symmHomApply_inv {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏}
    (f : S ⟶ T) (y : ↥T.carrier) :
    symmHomApply (inv f) y = (f : SymmGroupoidHom S T).toEquiv.symm y := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Round-trip of `symmHomApply (inv f)` and `symmHomApply f`. -/
@[simp, grind =]
theorem symmHomApply_inv_apply {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏}
    (f : S ⟶ T) (x : ↥S.carrier) :
    symmHomApply (inv f) (symmHomApply f x) = x := by
  rw [symmHomApply_inv]
  exact (f : SymmGroupoidHom S T).toEquiv.symm_apply_apply x

/-- Round-trip of `symmHomApply f` and `symmHomApply (inv f)`. -/
@[simp, grind =]
theorem symmHomApply_apply_inv {𝕏 : Type u} {S T : SymmGroupoidObj 𝕏}
    (f : S ⟶ T) (y : ↥T.carrier) :
    symmHomApply f (symmHomApply (inv f) y) = y := by
  rw [symmHomApply_inv]
  exact (f : SymmGroupoidHom S T).toEquiv.apply_symm_apply y

end SymmetricGroupoid

section SymmGroupoidActionsAndCayley

universe u v w

/-- An action of a groupoid `𝒢` on a type `𝕏` is a functor `𝒢 ⥤ SymmGroupoidObj 𝕏` into the
symmetric groupoid of `𝕏`. -/
abbrev SymmGroupoidAction (𝒢 : Type u) [Groupoid.{v} 𝒢] (𝕏 : Type w) : Type max u v w :=
  𝒢 ⥤ SymmGroupoidObj 𝕏

/-- The Cayley digraph $\Gamma(F)$ of a groupoid action `F : SymmGroupoidAction 𝒢 𝕏`: vertices are
elements of `𝕏`, with a directed arc `x ⟶ y` whenever there exist objects `a b : 𝒢`, a morphism
`s : a ⟶ b`, and `hx : x ∈ (F.obj a).carrier` such that `symmHomApply (F.map s) ⟨x, hx⟩ = y`. -/
def cayleyDigraph {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) : Digraph 𝕏 where
  Adj x y :=
    ∃ (a b : 𝒢) (s : a ⟶ b) (hx : x ∈ (F.obj a).carrier),
      (symmHomApply (F.map s) ⟨x, hx⟩).val = y

/-- Definitional unfolding of `cayleyDigraph`. -/
theorem cayleyDigraph_def {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) :
    cayleyDigraph F =
      ⟨fun x y ↦ ∃ (a b : 𝒢) (s : a ⟶ b) (hx : x ∈ (F.obj a).carrier),
        (symmHomApply (F.map s) ⟨x, hx⟩).val = y⟩ := by rfl

/-- Characterization of directed arcs in `cayleyDigraph F`. -/
@[simp, grind =]
theorem cayleyDigraph_adj {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x y : 𝕏) :
    (cayleyDigraph F).Adj x y ↔
      ∃ (a b : 𝒢) (s : a ⟶ b) (hx : x ∈ (F.obj a).carrier),
        (symmHomApply (F.map s) ⟨x, hx⟩).val = y := Iff.rfl

/-- Every functor `F : 𝒢 ⥤ SymmGroupoidObj 𝕏` preserves `Groupoid.inv`. -/
theorem symmGroupoidAction_map_inv {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) {a b : 𝒢} (s : a ⟶ b) :
    F.map (Groupoid.inv s) = Groupoid.inv (F.map s) := by
  simpa only [Groupoid.inv_eq_inv] using F.map_inv s

/-- Every Cayley digraph `cayleyDigraph F` is symmetric, because `𝒢` is a groupoid. -/
theorem isSymmetric_cayleyDigraph {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) : (cayleyDigraph F).IsSymmetric := by
  intro x y ⟨a, b, s, hx, hxy⟩
  refine ⟨b, a, Groupoid.inv s, hxy ▸ (symmHomApply (F.map s) ⟨x, hx⟩).property, ?_⟩
  have hy : (⟨y, hxy ▸ (symmHomApply (F.map s) ⟨x, hx⟩).property⟩ : ↥(F.obj b).carrier) =
      symmHomApply (F.map s) ⟨x, hx⟩ := Subtype.ext hxy.symm
  rw [hy, symmGroupoidAction_map_inv, Groupoid.inv_eq_inv, symmHomApply_inv_apply]

/-- Reachability (orbit equivalence) in `cayleyDigraph F`. -/
def OrbitRel {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x y : 𝕏) : Prop :=
  Relation.ReflTransGen (cayleyDigraph F).Adj x y

/-- Unfolding of `OrbitRel`. -/
theorem orbitRel_def {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x y : 𝕏) :
    OrbitRel F x y ↔ Relation.ReflTransGen (cayleyDigraph F).Adj x y := Iff.rfl

/-- `OrbitRel F` is reflexive. -/
@[simp]
theorem orbitRel_refl {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x : 𝕏) : OrbitRel F x x :=
  Relation.ReflTransGen.refl

/-- `OrbitRel F` is symmetric. -/
theorem orbitRel_symm {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) {x y : 𝕏} (h : OrbitRel F x y) : OrbitRel F y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact (Relation.ReflTransGen.single (isSymmetric_cayleyDigraph F hab)).trans ih

/-- Symmetry equivalence for `OrbitRel F`. -/
theorem orbitRel_comm {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) {x y : 𝕏} : OrbitRel F x y ↔ OrbitRel F y x :=
  ⟨orbitRel_symm F, orbitRel_symm F⟩

/-- `OrbitRel F` is transitive. -/
theorem orbitRel_trans {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) {x y z : 𝕏} (h1 : OrbitRel F x y) (h2 : OrbitRel F y z) :
    OrbitRel F x z :=
  h1.trans h2

/-- The `𝒢`-orbit of `x₀ : 𝕏` under `F : SymmGroupoidAction 𝒢 𝕏`. -/
def orbitSet {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) : Set 𝕏 :=
  { x : 𝕏 | OrbitRel F x₀ x }

/-- Definitional unfolding of `orbitSet`. -/
theorem orbitSet_def {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) :
    orbitSet F x₀ = { x : 𝕏 | OrbitRel F x₀ x } := by rfl

/-- Membership in `orbitSet F x₀`. -/
@[simp, grind =]
theorem mem_orbitSet_iff {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ x : 𝕏) :
    x ∈ orbitSet F x₀ ↔ OrbitRel F x₀ x := Iff.rfl

/-- Every element belongs to its own `𝒢`-orbit. -/
theorem mem_orbitSet_self {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) :
    x₀ ∈ orbitSet F x₀ :=
  orbitRel_refl F x₀

/-- Two points in the same `𝒢`-orbit generate equal `orbitSet`s. -/
theorem orbitSet_eq_of_mem {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) {x₀ x₁ : 𝕏} (hx : x₁ ∈ orbitSet F x₀) :
    orbitSet F x₁ = orbitSet F x₀ := by
  ext y
  exact ⟨fun hy ↦ orbitRel_trans F hx hy, fun hy ↦ orbitRel_trans F (orbitRel_symm F hx) hy⟩

/-- A groupoid action `F : SymmGroupoidAction 𝒢 𝕏` is transitive if `𝕏` forms a single `𝒢`-orbit. -/
def IsTransitiveAction {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) : Prop :=
  ∀ x y : 𝕏, OrbitRel F x y

/-- Unfolding of `IsTransitiveAction`. -/
theorem isTransitiveAction_iff {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) :
    IsTransitiveAction F ↔ ∀ x y : 𝕏, OrbitRel F x y := Iff.rfl

/-- An action with a full orbit `orbitSet F x₀ = Set.univ` is transitive. -/
theorem isTransitiveAction_of_orbitSet_eq_univ {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    {F : SymmGroupoidAction 𝒢 𝕏} {x₀ : 𝕏} (h : orbitSet F x₀ = Set.univ) :
    IsTransitiveAction F := by
  intro x y
  have hx : x ∈ orbitSet F x₀ := h ▸ Set.mem_univ x
  have hy : y ∈ orbitSet F x₀ := h ▸ Set.mem_univ y
  exact orbitRel_trans F (orbitRel_symm F hx) hy

/-- Restrict a groupoid action `F : SymmGroupoidAction 𝒢 𝕏` to the orbit `orbitSet F x₀`. -/
def SymmGroupoidAction.restrictOrbit {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) : SymmGroupoidAction 𝒢 ↥(orbitSet F x₀) where
  obj a := ⟨{ z : ↥(orbitSet F x₀) | z.val ∈ (F.obj a).carrier }⟩
  map {a b} s :=
    { toEquiv :=
        { toFun := fun z ↦
            ⟨⟨(symmHomApply (F.map s) ⟨z.val.val, z.property⟩).val,
              orbitRel_trans F z.val.property
                  (Relation.ReflTransGen.single ⟨a, b, s, z.property, rfl⟩)⟩,
             (symmHomApply (F.map s) ⟨z.val.val, z.property⟩).property⟩
          invFun := fun z ↦
            ⟨⟨(symmHomApply (F.map (Groupoid.inv s)) ⟨z.val.val, z.property⟩).val,
              orbitRel_trans F z.val.property
                (Relation.ReflTransGen.single ⟨b, a, Groupoid.inv s, z.property, rfl⟩)⟩,
             (symmHomApply (F.map (Groupoid.inv s)) ⟨z.val.val, z.property⟩).property⟩
          left_inv := fun z ↦ Subtype.ext <| Subtype.ext <| by
            have hinv : F.map (Groupoid.inv s) = inv (F.map s) :=
              (symmGroupoidAction_map_inv F s).trans (Groupoid.inv_eq_inv _)
            simp only [hinv]
            exact congrArg Subtype.val (symmHomApply_inv_apply (F.map s) ⟨z.val.val, z.property⟩)
          right_inv := fun z ↦ Subtype.ext <| Subtype.ext <| by
            have hinv : F.map (Groupoid.inv s) = inv (F.map s) :=
              (symmGroupoidAction_map_inv F s).trans (Groupoid.inv_eq_inv _)
            simp only [hinv]
            exact congrArg Subtype.val (symmHomApply_apply_inv
                (F.map s) ⟨z.val.val, z.property⟩) } }
  map_id a := by
    refine symmHom_ext fun z ↦ Subtype.ext <| Subtype.ext ?_
    simp only [F.map_id, symmHomApply_id]
    rfl
  map_comp {a b c} f g := by
    refine symmHom_ext fun z ↦ Subtype.ext <| Subtype.ext ?_
    simp only [F.map_comp, symmHomApply_comp]
    rfl

/-- Object action of `SymmGroupoidAction.restrictOrbit`. -/
@[simp, grind =]
theorem SymmGroupoidAction.restrictOrbit_obj {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) (a : 𝒢) :
    (F.restrictOrbit x₀).obj a = ⟨{ z : ↥(orbitSet F x₀) | z.val ∈ (F.obj a).carrier }⟩ := by rfl

/-- Evaluation of the morphism action of `SymmGroupoidAction.restrictOrbit`. -/
@[simp, grind =]
theorem SymmGroupoidAction.restrictOrbit_map_apply {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) {a b : 𝒢} (s : a ⟶ b)
    (z : ↥((F.restrictOrbit x₀).obj a).carrier) (hz : z.val.val ∈ (F.obj a).carrier) :
    (symmHomApply ((F.restrictOrbit x₀).map s) z).val.val =
      (symmHomApply (F.map s) ⟨z.val.val, hz⟩).val := by rfl

/-- The restricted action `F.restrictOrbit x₀` is transitive on `orbitSet F x₀`. -/
theorem isTransitiveAction_restrictOrbit {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w}
    (F : SymmGroupoidAction 𝒢 𝕏) (x₀ : 𝕏) :
    IsTransitiveAction (F.restrictOrbit x₀) := by
  have hbase : ∀ y : ↥(orbitSet F x₀),
      OrbitRel (F.restrictOrbit x₀) ⟨x₀, orbitRel_refl F x₀⟩ y := by
    rintro ⟨y, hy⟩
    induction hy with
    | refl => exact orbitRel_refl _ _
    | @tail u v hu0 huv ih =>
      rcases huv with ⟨a, b, s, hu, huv'⟩
      have hu' : (⟨u, hu0⟩ : ↥(orbitSet F x₀)) ∈ ((F.restrictOrbit x₀).obj a).carrier := hu
      exact orbitRel_trans _ ih (Relation.ReflTransGen.single ⟨a, b, s, hu', Subtype.ext huv'⟩)
  intro x y
  exact orbitRel_trans _ (orbitRel_symm _ (hbase x)) (hbase y)

end SymmGroupoidActionsAndCayley

section EquivariantBijections

universe u v w w'

/-- Induced bijection `↥S ≃ ↥(ω '' S)` from an equivalence `ω : 𝕏 ≃ 𝕐`. -/
def subtypeImageEquiv {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐) (S : Set 𝕏) :
    ↥S ≃ ↥(ω '' S) :=
  Equiv.image ω S

/-- Unfolding of `subtypeImageEquiv` on the forward map. -/
@[simp, grind =]
theorem subtypeImageEquiv_apply {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐) (S : Set 𝕏) (x : ↥S) :
    (subtypeImageEquiv ω S x).val = ω x.val := by rfl

/-- Unfolding of `subtypeImageEquiv` on the inverse map. -/
@[simp, grind =]
theorem subtypeImageEquiv_symm_apply {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐) (S : Set 𝕏)
    (y : ↥(ω '' S)) :
    ((subtypeImageEquiv ω S).symm y).val = ω.symm y.val :=
  Equiv.image_symm_apply_coe ω S y

/-- A bijection `ω : 𝕏 ≃ 𝕐` induces a functor `SymmGroupoidObj 𝕏 ⥤ SymmGroupoidObj 𝕐`
between symmetric groupoids. -/
def symmGroupoidMap {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐) :
    SymmGroupoidObj 𝕏 ⥤ SymmGroupoidObj 𝕐 where
  obj S := ⟨ω '' S.carrier⟩
  map {S T} f :=
    { toEquiv :=
        (subtypeImageEquiv ω S.carrier).symm.trans
          ((f : SymmGroupoidHom S T).toEquiv.trans (subtypeImageEquiv ω T.carrier)) }
  map_id S := by
    refine symmHom_ext fun y ↦ Subtype.ext ?_
    simp only [symmHomApply_mk, symmHomApply_id, Equiv.trans_apply, subtypeImageEquiv_apply]
    exact congrArg Subtype.val ((subtypeImageEquiv ω S.carrier).apply_symm_apply y)
  map_comp {R S T} f g := by
    refine symmHom_ext fun y ↦ Subtype.ext ?_
    simp only [symmHomApply_comp, symmHomApply_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

/-- Definitional object action of `symmGroupoidMap`. -/
@[simp, grind =]
theorem symmGroupoidMap_obj {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐) (S : SymmGroupoidObj 𝕏) :
    (symmGroupoidMap ω).obj S = ⟨ω '' S.carrier⟩ := by rfl

/-- Evaluation of `(symmGroupoidMap ω).map f` on `ω x`. -/
theorem symmGroupoidMap_map_apply {𝕏 : Type u} {𝕐 : Type v} (ω : 𝕏 ≃ 𝕐)
    {S T : SymmGroupoidObj 𝕏} (f : S ⟶ T) (x : ↥S.carrier)
    (hy : ω x.val ∈ ((symmGroupoidMap ω).obj S).carrier) :
    (symmHomApply ((symmGroupoidMap ω).map f) ⟨ω x.val, hy⟩).val =
      ω (symmHomApply f x).val := by
  have hinv : (subtypeImageEquiv ω S.carrier).symm ⟨ω x.val, hy⟩ = x :=
    Subtype.ext (by simp)
  simp only [symmGroupoidMap, Equiv.trans_apply, subtypeImageEquiv_apply, hinv, symmHomApply_def]

/-- A bijection `ω : 𝕏 ≃ 𝕐` is `𝒢`-equivariant between actions `F : SymmGroupoidAction 𝒢 𝕏` and
`B : SymmGroupoidAction 𝒢 𝕐` if `ω '' (F.obj a).carrier = (B.obj a).carrier` for every object
`a : 𝒢` and `ω(F(s)(x)) = B(s)(ω(x))` for every morphism `s : a ⟶ b`. -/
structure IsEquivariantBijection {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w} {𝕐 : Type w'}
    (F : SymmGroupoidAction 𝒢 𝕏) (B : SymmGroupoidAction 𝒢 𝕐) (ω : 𝕏 ≃ 𝕐) : Prop where
  /-- Domain compatibility on objects: `ω '' F(a) = B(a)`. -/
  map_obj : ∀ a : 𝒢, ω '' (F.obj a).carrier = (B.obj a).carrier
  /-- Action equivariance on morphisms: `ω(F(s)(x)) = B(s)(ω(x))`. -/
  map_mor : ∀ {a b : 𝒢} (s : a ⟶ b) (x : 𝕏) (hx : x ∈ (F.obj a).carrier),
    ω (symmHomApply (F.map s) ⟨x, hx⟩).val =
      (symmHomApply (B.map s) ⟨ω x, map_obj a ▸ Set.mem_image_of_mem ω hx⟩).val

/-- Inversion of an equivariant bijection `ω : 𝕏 ≃ 𝕐` to `ω.symm : 𝕐 ≃ 𝕏`. -/
theorem IsEquivariantBijection.symm {𝒢 : Type u} [Groupoid.{v} 𝒢] {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) :
    IsEquivariantBijection B F ω.symm where
  map_obj a := by
    rw [← h.map_obj a]
    exact ω.symm_image_image _
  map_mor {a b} s y hy := by
    have hx : ω.symm y ∈ (F.obj a).carrier := by
      rcases h.map_obj a ▸ hy with ⟨x, hx, rfl⟩
      simpa using hx
    apply ω.injective
    rw [ω.apply_symm_apply]
    have hmem : (⟨ω (ω.symm y), h.map_obj a ▸ Set.mem_image_of_mem ω hx⟩ :
        ↥(B.obj a).carrier) = ⟨y, hy⟩ := Subtype.ext (ω.apply_symm_apply y)
    rw [h.map_mor s (ω.symm y) hx, hmem]

/-- Composition of two equivariant bijections. -/
theorem IsEquivariantBijection.trans {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'} {ℤ' : Type*}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {C : SymmGroupoidAction 𝒢 ℤ'}
    {ω₁ : 𝕏 ≃ 𝕐} {ω₂ : 𝕐 ≃ ℤ'}
    (h₁ : IsEquivariantBijection F B ω₁) (h₂ : IsEquivariantBijection B C ω₂) :
    IsEquivariantBijection F C (ω₁.trans ω₂) where
  map_obj a := by
    rw [Equiv.coe_trans, Set.image_comp, h₁.map_obj a, h₂.map_obj a]
  map_mor {a b} s x hx := by
    simp only [Equiv.trans_apply]
    rw [h₁.map_mor s x hx]
    exact h₂.map_mor s (ω₁ x) (h₁.map_obj a ▸ Set.mem_image_of_mem ω₁ hx)

/-- A `𝒢`-equivariant bijection `ω : 𝕏 ≃ 𝕐` induces an isomorphism of Cayley digraphs
`Digraph.Iso (cayleyDigraph F) (cayleyDigraph B)`. -/
def IsEquivariantBijection.toDigraphIso {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) :
    Digraph.Iso (cayleyDigraph F) (cayleyDigraph B) where
  toEquiv := ω
  map_rel_iff' {x y} := by
    constructor
    · rintro ⟨a, b, s, hx', hxy'⟩
      have hx : x ∈ (F.obj a).carrier := by
        rcases h.map_obj a ▸ hx' with ⟨x₀, hx₀, hxx₀⟩
        exact ω.injective hxx₀ ▸ hx₀
      refine ⟨a, b, s, hx, ω.injective ?_⟩
      rw [h.map_mor s x hx]
      exact hxy'
    · rintro ⟨a, b, s, hx, hxy⟩
      refine ⟨a, b, s, h.map_obj a ▸ Set.mem_image_of_mem ω hx, ?_⟩
      rw [← h.map_mor s x hx, hxy]

/-- Underlying equivalence of `IsEquivariantBijection.toDigraphIso`. -/
@[simp, grind =]
theorem IsEquivariantBijection.toDigraphIso_apply {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) (x : 𝕏) :
    h.toDigraphIso x = ω x := by rfl

private theorem IsEquivariantBijection.orbitRel_map {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) {x₀ x₁ : 𝕏} (hrel : OrbitRel F x₀ x₁) :
    OrbitRel B (ω x₀) (ω x₁) := by
  induction hrel with
  | refl => exact orbitRel_refl B (ω x₀)
  | @tail u v _ huv ih =>
    exact orbitRel_trans B ih
      (Relation.ReflTransGen.single (h.toDigraphIso.map_rel_iff.mpr huv))

/-- Orbit equivalence is preserved under a `𝒢`-equivariant bijection. -/
theorem IsEquivariantBijection.orbitRel_iff {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) (x₀ x₁ : 𝕏) :
    OrbitRel B (ω x₀) (ω x₁) ↔ OrbitRel F x₀ x₁ :=
  ⟨fun hrel ↦ by simpa only [Equiv.symm_apply_apply] using h.symm.orbitRel_map hrel,
    h.orbitRel_map⟩

/-- The image of `orbitSet F x₀` under an equivariant bijection `ω` equals `orbitSet B (ω x₀)`. -/
theorem IsEquivariantBijection.orbitSet_image {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) (x₀ : 𝕏) :
    ω '' orbitSet F x₀ = orbitSet B (ω x₀) := by
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.orbitRel_iff x₀ x).mpr hx
  · intro hy
    simp only [mem_orbitSet_iff] at hy ⊢
    refine ⟨ω.symm y, ?_, ω.apply_symm_apply y⟩
    rw [← h.orbitRel_iff x₀ (ω.symm y), ω.apply_symm_apply]
    exact hy

/-- Transitivity is invariant under `𝒢`-equivariant bijections. -/
theorem IsEquivariantBijection.isTransitiveAction_iff {𝒢 : Type u} [Groupoid.{v} 𝒢]
    {𝕏 : Type w} {𝕐 : Type w'}
    {F : SymmGroupoidAction 𝒢 𝕏} {B : SymmGroupoidAction 𝒢 𝕐} {ω : 𝕏 ≃ 𝕐}
    (h : IsEquivariantBijection F B ω) :
    IsTransitiveAction F ↔ IsTransitiveAction B := by
  constructor
  · intro hF y₁ y₂
    have h12 := (h.orbitRel_iff (ω.symm y₁) (ω.symm y₂)).mpr (hF (ω.symm y₁) (ω.symm y₂))
    simpa only [Equiv.apply_symm_apply] using h12
  · intro hB x₁ x₂
    exact (h.orbitRel_iff x₁ x₂).mp (hB (ω x₁) (ω x₂))

end EquivariantBijections

section NontrivialWitness

private def boolFlip (k : ZMod 2) (b : Bool) : Bool :=
  if k = 0 then b else !b

private theorem boolFlip_add (k₁ k₂ : ZMod 2) (b : Bool) :
    boolFlip (k₁ + k₂) b = boolFlip k₁ (boolFlip k₂ b) := by
  fin_cases k₁ <;> fin_cases k₂ <;> cases b <;> rfl

/-- Nontrivial base-case witness: the single-object groupoid `SingleObj (Multiplicative (ZMod 2))`
acting on `Bool` via boolean negation. -/
def boolSwapAction : SymmGroupoidAction (SingleObj (Multiplicative (ZMod 2))) Bool where
  obj _ := ⟨Set.univ⟩
  map f :=
    { toEquiv :=
        { toFun := fun b ↦ ⟨boolFlip (Multiplicative.toAdd f) b.val, Set.mem_univ _⟩
          invFun := fun b ↦ ⟨boolFlip (Multiplicative.toAdd f) b.val, Set.mem_univ _⟩
          left_inv := fun b ↦ Subtype.ext <| by
            simp only [boolFlip]
            split_ifs <;> simp
          right_inv := fun b ↦ Subtype.ext <| by
            simp only [boolFlip]
            split_ifs <;> simp } }
  map_id _ := by
    refine symmHom_ext fun b ↦ Subtype.ext ?_
    change boolFlip (Multiplicative.toAdd (1 : Multiplicative (ZMod 2))) b.val = b.val
    simp [boolFlip]
  map_comp {x y z} f g := by
    refine symmHom_ext fun b ↦ Subtype.ext ?_
    have hcomp : Multiplicative.toAdd ((f ≫ g : x ⟶ z) : Multiplicative (ZMod 2)) =
        Multiplicative.toAdd (g : Multiplicative (ZMod 2)) +
          Multiplicative.toAdd (f : Multiplicative (ZMod 2)) := by
      rw [SingleObj.comp_as_mul]
      exact toAdd_mul _ _
    change boolFlip (Multiplicative.toAdd ((f ≫ g : x ⟶ z) : Multiplicative (ZMod 2))) b.val =
      boolFlip (Multiplicative.toAdd (g : Multiplicative (ZMod 2)))
        (boolFlip (Multiplicative.toAdd (f : Multiplicative (ZMod 2))) b.val)
    rw [hcomp, boolFlip_add]

/-- Base-case sanity theorem: `boolSwapAction` acts transitively on `Bool`, connecting distinct
vertices via the generator of `ZMod 2`. -/
theorem isTransitiveAction_boolSwapAction : IsTransitiveAction boolSwapAction := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact orbitRel_refl boolSwapAction x
  · let star : SingleObj (Multiplicative (ZMod 2)) := ()
    let gen : star ⟶ star := Multiplicative.ofAdd (1 : ZMod 2)
    refine Relation.ReflTransGen.single ⟨star, star, gen, Set.mem_univ _, ?_⟩
    simp only [boolSwapAction, symmHomApply_mk, Equiv.coe_fn_mk, gen, toAdd_ofAdd, boolFlip]
    have h10 : ((1 : ZMod 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte]
    cases x <;> cases y <;> first | exact absurd rfl hxy | rfl

end NontrivialWitness

end CategoryTheory
