/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Separation.LocallyHausdorff
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.WithTopology

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Universal Hausdorff Reflection and Maximal Hausdorff Quotient

This module provides the universal Hausdorff reflection API
(`PaperLib.TopologicalSpace.HausdorffQuotient`, an abbreviation for Mathlib's `T2Quotient`) of an
arbitrary topological space $X : \mathrm{Type}\ u$ without bumping the universe level, bridges the
small-indexed Hausdorff quotient relation (`hausdorffInseparableSetoid`) to `t2Setoid`, packages
bundled `ContinuousMap` universal lifts (`hausdorffQuotientLift`), functoriality, homeomorphism
invariance, and topological permanence instances directly on `T2Quotient`, and verifies canonical
benchmarks on `LineWithTwoOrigins` and indiscrete spaces, all under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.HausdorffQuotientIndex`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.setoid`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.topology`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.ofContinuousMap`:
  small indexing in $\mathrm{Type}\ u$ of Hausdorff quotients `(setoid, topology)` of $X$ and
  factoring of any continuous map $f : C(X, Z)$ ($Z : \mathrm{Type}\ v$ Hausdorff) through
  `Quotient (Setoid.ker f)`.
- `PaperLib.TopologicalSpace.hausdorffInseparableSetoid`:
  abbreviation for `t2Setoid X`, characterized via `HausdorffQuotientIndex X`.
- `PaperLib.TopologicalSpace.HausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientEval`,
  `PaperLib.TopologicalSpace.instTopologicalSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientEquivT2Quotient`:
  the universal Hausdorff reflection $X_{\mathrm{H}}$ (consolidated onto Mathlib's `T2Quotient X`),
  canonical evaluation into the product of all small Hausdorff quotients, and definitional
  homeomorphism with `T2Quotient X`.
- `PaperLib.TopologicalSpace.hausdorffQuotientLift`,
  `PaperLib.TopologicalSpace.hausdorffQuotientContinuousMapEquiv`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap`,
  `PaperLib.TopologicalSpace.hausdorffQuotientHomeomorph`,
  `PaperLib.Homeomorph.hausdorffQuotientCongr`:
  universal lift, functoriality, homeomorphism transport, and canonical homeomorphism
  $X \simeq_t X_{\mathrm{H}}$ when $X$ is Hausdorff.
- `PaperLib.TopologicalSpace.lineWithTwoOriginsHausdorffQuotientHomeomorph`:
  explicit homeomorphism $L_{\mathrm{H}} \simeq_t \mathbb{R}$ for the line with two origins.
- `PaperLib.TopologicalSpace.homeoQuotientOfLift`:
  compact-to-Hausdorff quotient homeomorphism `Quotient s ≃ₜ Y` induced by a continuous
  surjection `f : X → Y` whose fibers equal the equivalence classes of `s`.

## Main results

- `PaperLib.TopologicalSpace.eq_of_hausdorffInseparableSetoid`,
  `PaperLib.TopologicalSpace.instT2SpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk_surjective`,
  `PaperLib.TopologicalSpace.isQuotientMap_hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk_eq_iff`:
  unconditional $T_2$ separation, quotient-map property of `hausdorffQuotientMk`, and
  characterization of identified points.
- `PaperLib.TopologicalSpace.hausdorffQuotient_ext`,
  `PaperLib.TopologicalSpace.existsUnique_continuousMap_comp_hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap_id`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap_comp`:
  universal property for continuous maps into any Hausdorff space in any universe, epimorphism
  property, and functorial identities.
- `PaperLib.TopologicalSpace.instNonemptyHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instCompactSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instPreconnectedSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instConnectedSpaceHausdorffQuotient`:
  preservation of topological properties under `T2Quotient`.
- `PaperLib.TopologicalSpace.lineWithTwoOrigins_hausdorffQuotientMk_origins`,
  `PaperLib.TopologicalSpace.subsingleton_hausdorffQuotient_top`:
  collapse of the two origins of `LineWithTwoOrigins` and subsingleton collapse on indiscrete
  spaces.
- `PaperLib.TopologicalSpace.homeoQuotientOfLift_mk`:
  evaluation of the compact-to-Hausdorff quotient homeomorphism on `Quotient.mk s x`.

## References

- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris / Addison-Wesley
  Publishing Co., Reading, MA, 1966, Zbl 0301.54001.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4, Zbl 0684.54001.
- R. Sharpe, M. Beattie, and J. Marsden, *A universal factorization theorem in topology*, Canad.
  Math. Bull. 9 (1966), no. 2, 201–207, doi:10.4153/cmb-1966-027-3.
* Rodion N. Déev, *Compact fibrations with hyperk\"ahler fibers*, arXiv:1511.05332 (2015)
  (source licensed under CC BY 4.0).

## Tags

Hausdorff quotient, Hausdorff reflection, T2 quotient, universal property, separation
-/

public section

universe u v w

namespace PaperLib

namespace TopologicalSpace

open Set Topology

section SmallIndexing

variable (X : Type u) [TopologicalSpace X]

/-- Small index type in `Type u` parametrizing equivalence relations `quotSetoid` on `X` together
with a Hausdorff (`T2Space`) topology `quotTopology` on `Quotient quotSetoid` making
`Quotient.mk quotSetoid` continuous. -/
structure HausdorffQuotientIndex : Type u where
  /-- The underlying equivalence relation on `X`. -/
  quotSetoid : Setoid X
  /-- The underlying topology on `Quotient quotSetoid`. -/
  quotTopology : TopologicalSpace (Quotient quotSetoid)
  /-- Continuity of the quotient projection `Quotient.mk quotSetoid`. -/
  continuous_quotient_mk :
    @Continuous X (Quotient quotSetoid) _ quotTopology (Quotient.mk quotSetoid)
  /-- Hausdorffness of `Quotient quotSetoid` with respect to `quotTopology`. -/
  t2Space_quotient : @T2Space (Quotient quotSetoid) quotTopology

variable {X}

/-- The equivalence relation on `X` carried by a small Hausdorff quotient index `i`. -/
@[expose, instance_reducible] def HausdorffQuotientIndex.setoid
    (i : HausdorffQuotientIndex X) : Setoid X :=
  i.quotSetoid

/-- The Hausdorff topology on `Quotient i.setoid` carried by `i : HausdorffQuotientIndex X`. -/
@[expose, instance_reducible] def HausdorffQuotientIndex.topology
    (i : HausdorffQuotientIndex X) : TopologicalSpace (Quotient i.setoid) :=
  i.quotTopology

/-- Continuity of `Quotient.mk i.setoid` with respect to `i.topology`. -/
theorem HausdorffQuotientIndex.continuous_mk (i : HausdorffQuotientIndex X) :
    @Continuous X (Quotient i.setoid) _ i.topology (Quotient.mk i.setoid) :=
  i.continuous_quotient_mk

/-- Hausdorffness of `Quotient i.setoid` with respect to `i.topology`. -/
theorem HausdorffQuotientIndex.t2Space (i : HausdorffQuotientIndex X) :
    @T2Space (Quotient i.setoid) i.topology :=
  i.t2Space_quotient

/-- Factoring any continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space
`Z : Type v` through `Quotient (Setoid.ker f)` with the topology induced by `Setoid.kerLift f`
produces a small Hausdorff quotient index in `HausdorffQuotientIndex X`. -/
def HausdorffQuotientIndex.ofContinuousMap {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) : HausdorffQuotientIndex X where
  quotSetoid := Setoid.ker f
  quotTopology := _root_.TopologicalSpace.induced (Setoid.kerLift f) inferInstance
  continuous_quotient_mk := continuous_induced_rng.mpr f.continuous
  t2Space_quotient :=
    let _ : TopologicalSpace (Quotient (Setoid.ker f)) :=
      _root_.TopologicalSpace.induced (Setoid.kerLift f) inferInstance
    T2Space.of_injective_continuous (Setoid.kerLift_injective f) continuous_induced_dom

/-- The equivalence relation of `HausdorffQuotientIndex.ofContinuousMap f` is `Setoid.ker f`. -/
@[simp, grind =]
theorem HausdorffQuotientIndex.ofContinuousMap_setoid {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (HausdorffQuotientIndex.ofContinuousMap f).setoid = Setoid.ker f := by
  rfl

variable (X)

/-- The Hausdorff inseparability equivalence relation on `X`, consolidated onto Mathlib's
`t2Setoid X` (coinciding with equality in every small Hausdorff quotient of `X`). -/
abbrev hausdorffInseparableSetoid : Setoid X :=
  t2Setoid X

/-- Characterization of the relation of `hausdorffInseparableSetoid`. -/
theorem hausdorffInseparableSetoid_r_iff (x y : X) :
    (hausdorffInseparableSetoid X).r x y ↔
      ∀ i : HausdorffQuotientIndex X, Quotient.mk i.setoid x = Quotient.mk i.setoid y := by
  constructor
  · intro h i
    exact @T2Quotient.compatible X (Quotient i.setoid) _ i.topology i.t2Space
      (Quotient.mk i.setoid) i.continuous_mk x y h
  · intro h
    change (t2Setoid X).r x y
    rw [← Quotient.eq (r := t2Setoid X)]
    change T2Quotient.mk x = T2Quotient.mk y
    rw [T2Quotient.mk_eq]
    intro s hs
    let i : HausdorffQuotientIndex X := ⟨s, inferInstance, continuous_quotient_mk', hs⟩
    exact Quotient.exact (h i)

/-- Explicit unfolding of the relation of `hausdorffInseparableSetoid`. -/
theorem hausdorffInseparableSetoid_rel_def (x y : X) :
    (hausdorffInseparableSetoid X).r x y =
      (∀ i : HausdorffQuotientIndex X, Quotient.mk i.setoid x = Quotient.mk i.setoid y) :=
  propext (hausdorffInseparableSetoid_r_iff X x y)

variable {X}

/-- Any continuous map `f : C(X, Z)` into a Hausdorff space `Z : Type v` (in any universe `v`)
takes equal values on points related by `hausdorffInseparableSetoid X`. -/
theorem eq_of_hausdorffInseparableSetoid {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) {x y : X} (h : (hausdorffInseparableSetoid X).r x y) :
    f x = f y :=
  T2Quotient.compatible f.continuous x y h

end SmallIndexing

section DefinitionAndBasic

variable (X : Type u) [TopologicalSpace X]

/-- The universal Hausdorff reflection (maximal Hausdorff quotient) $X_{\mathrm{H}}$ of a
topological space $X : \mathrm{Type}\ u$, consolidated onto Mathlib's `T2Quotient X`. -/
abbrev HausdorffQuotient : Type u :=
  T2Quotient X

variable {X}

/-- Canonical evaluation embedding from `HausdorffQuotient X` into the product of all small
Hausdorff quotients of `X`. -/
@[expose] def hausdorffQuotientEval :
    HausdorffQuotient X →
      ∀ i : HausdorffQuotientIndex X, WithTopology (Quotient i.setoid) i.topology :=
  Quotient.lift
    (fun x i ↦ WithTopology.toTopology i.topology (Quotient.mk i.setoid x))
    fun _ _ h ↦ funext fun i ↦ congrArg (WithTopology.toTopology i.topology)
      ((hausdorffInseparableSetoid_r_iff X _ _).mp h i)

/-- The canonical evaluation map `hausdorffQuotientEval` is injective. -/
theorem hausdorffQuotientEval_injective :
    Function.Injective (hausdorffQuotientEval (X := X)) := by
  intro q₁ q₂ h
  refine T2Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ Quotient.sound ?_) h
  exact (hausdorffInseparableSetoid_r_iff X x y).mpr fun i ↦
    WithTopology.toTopology_injective i.topology (congrFun hxy i)

/-- The quotient topology on `HausdorffQuotient X` (`T2Quotient.instTopologicalSpace`). -/
@[expose, instance_reducible]
def instTopologicalSpaceHausdorffQuotient : TopologicalSpace (HausdorffQuotient X) :=
  T2Quotient.instTopologicalSpace

/-- The evaluation map `hausdorffQuotientEval` is continuous. -/
@[fun_prop]
theorem continuous_hausdorffQuotientEval :
    Continuous (hausdorffQuotientEval (X := X)) := by
  refine continuous_pi fun i ↦ isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  exact continuous_def.mpr fun s hs ↦
    (continuous_def.mp i.continuous_mk) (WithTopology.toTopology i.topology ⁻¹' s)
      ((WithTopology.isOpen_iff i.topology).mp hs)

/-- The universal Hausdorff reflection `HausdorffQuotient X` is unconditionally Hausdorff
(`T2Space`). -/
theorem instT2SpaceHausdorffQuotient : T2Space (HausdorffQuotient X) :=
  T2Quotient.instT2Space

/-- Induction principle for `HausdorffQuotient X`. -/
@[elab_as_elim]
protected theorem HausdorffQuotient.inductionOn {motive : HausdorffQuotient X → Prop}
    (q : HausdorffQuotient X)
    (h : ∀ x : X, motive (Quotient.mk (hausdorffInseparableSetoid X) x)) :
    motive q :=
  Quotient.inductionOn q h

/-- The canonical continuous surjection $q_X : X \to X_{\mathrm{H}}$ from a topological space $X$
onto its universal Hausdorff reflection. -/
@[expose] def hausdorffQuotientMk : C(X, HausdorffQuotient X) where
  toFun := T2Quotient.mk
  continuous_toFun := T2Quotient.continuous_mk X

/-- Explicit unfolding of `hausdorffQuotientMk` as a quotient projection. -/
theorem hausdorffQuotientMk_def :
    (hausdorffQuotientMk (X := X) : X → HausdorffQuotient X) =
      Quotient.mk (hausdorffInseparableSetoid X) := by
  rfl

/-- The canonical map `hausdorffQuotientMk : X → HausdorffQuotient X` is surjective. -/
theorem hausdorffQuotientMk_surjective :
    Function.Surjective (hausdorffQuotientMk (X := X)) :=
  T2Quotient.surjective_mk X

/-- Induction along `hausdorffQuotientMk` for `HausdorffQuotient X`. -/
@[elab_as_elim]
theorem hausdorffQuotient_ind {motive : HausdorffQuotient X → Prop}
    (h : ∀ x : X, motive (hausdorffQuotientMk x)) (q : HausdorffQuotient X) : motive q :=
  Quotient.inductionOn q h

/-- Any continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space `Z : Type v`
agrees on points having equal image in `HausdorffQuotient X`. -/
theorem eq_of_hausdorffQuotientMk_eq {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) {x y : X} (h : hausdorffQuotientMk x = hausdorffQuotientMk y) :
    f x = f y :=
  eq_of_hausdorffInseparableSetoid f (Quotient.exact h)

/-- Two points `x, y : X` are identified in `HausdorffQuotient X` if and only if every continuous
map from `X` into a Hausdorff space `Z : Type u` agrees on `x` and `y`. -/
theorem hausdorffQuotientMk_eq_iff {x y : X} :
    hausdorffQuotientMk x = hausdorffQuotientMk y ↔
      ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)), f x = f y :=
  ⟨fun h _ _ _ f ↦ eq_of_hausdorffQuotientMk_eq f h,
    fun h ↦ h (HausdorffQuotient X) hausdorffQuotientMk⟩

end DefinitionAndBasic

section UniversalProperty

variable {X : Type u} [TopologicalSpace X]

/-- Universal lift of a continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space
`Z : Type v` along `hausdorffQuotientMk`. -/
@[expose] def hausdorffQuotientLift {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    C(HausdorffQuotient X, Z) where
  toFun := T2Quotient.lift f.continuous
  continuous_toFun := T2Quotient.continuous_lift f.continuous

/-- Explicit unfolding of `hausdorffQuotientLift` as a quotient lift. -/
theorem hausdorffQuotientLift_def {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    (hausdorffQuotientLift f : HausdorffQuotient X → Z) =
      Quotient.lift f fun _ _ h ↦ eq_of_hausdorffInseparableSetoid f h := by
  rfl

/-- Evaluating `hausdorffQuotientLift f` on `hausdorffQuotientMk x` recovers `f x`. -/
@[simp, grind =]
theorem hausdorffQuotientLift_mk {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) (x : X) :
    hausdorffQuotientLift f (hausdorffQuotientMk x) = f x :=
  T2Quotient.lift_mk f.continuous x

/-- Precomposing `hausdorffQuotientLift f` with `hausdorffQuotientMk` recovers `f`. -/
@[simp, grind =]
theorem hausdorffQuotientLift_comp_mk {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (hausdorffQuotientLift f).comp hausdorffQuotientMk = f :=
  ContinuousMap.ext fun x ↦ hausdorffQuotientLift_mk f x

/-- Epimorphism property: two continuous maps out of `HausdorffQuotient X` into any topological
space `Z : Type v` agree whenever their precompositions with `hausdorffQuotientMk` agree. -/
theorem hausdorffQuotient_ext {Z : Type v} [TopologicalSpace Z]
    {g₁ g₂ : C(HausdorffQuotient X, Z)}
    (h : g₁.comp hausdorffQuotientMk = g₂.comp hausdorffQuotientMk) :
    g₁ = g₂ := by
  ext q
  obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
  exact DFunLike.congr_fun h x

/-- Universal property of `HausdorffQuotient X`: every continuous map `f : C(X, Z)` into an
arbitrary-universe Hausdorff space `Z : Type v` factors uniquely through `hausdorffQuotientMk`. -/
theorem existsUnique_continuousMap_comp_hausdorffQuotientMk
    {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    ∃! g : C(HausdorffQuotient X, Z), g.comp hausdorffQuotientMk = f :=
  ⟨hausdorffQuotientLift f, hausdorffQuotientLift_comp_mk f,
    fun _ hg ↦ hausdorffQuotient_ext (hg.trans (hausdorffQuotientLift_comp_mk f).symm)⟩

/-- Canonical bijection between continuous maps `HausdorffQuotient X → Z` and continuous maps
`X → Z` for any Hausdorff space `Z : Type v`. -/
def hausdorffQuotientContinuousMapEquiv {Z : Type v} [TopologicalSpace Z] [T2Space Z] :
    C(HausdorffQuotient X, Z) ≃ C(X, Z) where
  toFun g := g.comp hausdorffQuotientMk
  invFun f := hausdorffQuotientLift f
  left_inv _ := hausdorffQuotient_ext (hausdorffQuotientLift_comp_mk _)
  right_inv f := hausdorffQuotientLift_comp_mk f

/-- Explicit unfolding of `hausdorffQuotientContinuousMapEquiv`. -/
theorem hausdorffQuotientContinuousMapEquiv_def {Z : Type v} [TopologicalSpace Z] [T2Space Z] :
    (hausdorffQuotientContinuousMapEquiv : C(HausdorffQuotient X, Z) ≃ C(X, Z)).toFun =
      fun g ↦ g.comp hausdorffQuotientMk := by
  rfl

/-- Applying `hausdorffQuotientContinuousMapEquiv` precomposes with `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientContinuousMapEquiv_apply {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (g : C(HausdorffQuotient X, Z)) :
    hausdorffQuotientContinuousMapEquiv g = g.comp hausdorffQuotientMk := by
  rfl

/-- Applying `hausdorffQuotientContinuousMapEquiv.symm` lifts along `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientContinuousMapEquiv_symm_apply {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (hausdorffQuotientContinuousMapEquiv (X := X) (Z := Z)).symm f = hausdorffQuotientLift f := by
  rfl

/-- The canonical surjection `hausdorffQuotientMk : X → HausdorffQuotient X` is a topological
quotient map. -/
theorem isQuotientMap_hausdorffQuotientMk :
    IsQuotientMap (hausdorffQuotientMk (X := X)) :=
  isQuotientMap_quotient_mk'

/-- A subset `U ⊆ HausdorffQuotient X` is open if and only if its preimage under
`hausdorffQuotientMk` is open in `X`. -/
theorem isOpen_hausdorffQuotient_iff {U : Set (HausdorffQuotient X)} :
    IsOpen U ↔ IsOpen (hausdorffQuotientMk ⁻¹' U) :=
  (isQuotientMap_hausdorffQuotientMk (X := X)).isOpen_preimage.symm

/-- A subset `F ⊆ HausdorffQuotient X` is closed if and only if its preimage under
`hausdorffQuotientMk` is closed in `X`. -/
theorem isClosed_hausdorffQuotient_iff {F : Set (HausdorffQuotient X)} :
    IsClosed F ↔ IsClosed (hausdorffQuotientMk ⁻¹' F) :=
  (isQuotientMap_hausdorffQuotientMk (X := X)).isClosed_preimage.symm

/-- Canonical homeomorphism between `HausdorffQuotient X` and Mathlib's `T2Quotient X`. -/
@[expose] def hausdorffQuotientEquivT2Quotient : HausdorffQuotient X ≃ₜ T2Quotient X :=
  Homeomorph.refl (T2Quotient X)

/-- Evaluating `hausdorffQuotientEquivT2Quotient` at `hausdorffQuotientMk x` yields
`T2Quotient.mk x`. -/
@[simp, grind =]
theorem hausdorffQuotientEquivT2Quotient_mk (x : X) :
    hausdorffQuotientEquivT2Quotient (hausdorffQuotientMk x) = T2Quotient.mk x := by
  rfl

/-- Evaluating `hausdorffQuotientEquivT2Quotient.symm` at `T2Quotient.mk x` yields
`hausdorffQuotientMk x`. -/
@[simp, grind =]
theorem hausdorffQuotientEquivT2Quotient_symm_mk (x : X) :
    hausdorffQuotientEquivT2Quotient.symm (T2Quotient.mk x) = hausdorffQuotientMk x := by
  rfl

end UniversalProperty

section FunctorialityAndPermanence

/-- Functorial action of `HausdorffQuotient` on a continuous map `φ : C(X, Y)` across arbitrary
universes. -/
def hausdorffQuotientMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) : C(HausdorffQuotient X, HausdorffQuotient Y) :=
  hausdorffQuotientLift (hausdorffQuotientMk.comp φ)

/-- Explicit unfolding of `hausdorffQuotientMap`. -/
theorem hausdorffQuotientMap_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) :
    hausdorffQuotientMap φ = hausdorffQuotientLift (hausdorffQuotientMk.comp φ) := by
  rfl

/-- Naturality of `hausdorffQuotientMk` under `hausdorffQuotientMap φ`. -/
@[simp, grind =]
theorem hausdorffQuotientMap_mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (x : X) :
    hausdorffQuotientMap φ (hausdorffQuotientMk x) = hausdorffQuotientMk (φ x) := by
  rfl

/-- Diagrammatic naturality: precomposing `hausdorffQuotientMap φ` with `hausdorffQuotientMk` equals
`hausdorffQuotientMk.comp φ`. -/
@[simp, grind =]
theorem hausdorffQuotientMap_comp_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) :
    (hausdorffQuotientMap φ).comp hausdorffQuotientMk = hausdorffQuotientMk.comp φ :=
  hausdorffQuotientLift_comp_mk (hausdorffQuotientMk.comp φ)

/-- Functoriality on the identity continuous map. -/
@[simp, grind =]
theorem hausdorffQuotientMap_id (X : Type u) [TopologicalSpace X] :
    hausdorffQuotientMap (ContinuousMap.id X) = ContinuousMap.id (HausdorffQuotient X) :=
  hausdorffQuotient_ext (by simp)

/-- Functoriality on composition of continuous maps. -/
@[simp, grind =]
theorem hausdorffQuotientMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (ψ : C(Y, Z)) (φ : C(X, Y)) :
    hausdorffQuotientMap (ψ.comp φ) = (hausdorffQuotientMap ψ).comp (hausdorffQuotientMap φ) :=
  hausdorffQuotient_ext (by ext x; simp)

section Permanence

variable {X : Type u} [TopologicalSpace X]

/-- Nonemptiness is preserved by `T2Quotient`. -/
instance instNonemptyHausdorffQuotient [Nonempty X] : Nonempty (HausdorffQuotient X) :=
  Nonempty.map T2Quotient.mk ‹_›

/-- Inhabitation is preserved by `T2Quotient`. -/
instance instInhabitedHausdorffQuotient [Inhabited X] : Inhabited (HausdorffQuotient X) :=
  ⟨T2Quotient.mk default⟩

/-- Subsingleton spaces have subsingleton universal Hausdorff reflection `T2Quotient`. -/
instance instSubsingletonHausdorffQuotient [Subsingleton X] :
    Subsingleton (HausdorffQuotient X) :=
  (T2Quotient.surjective_mk X).subsingleton

/-- Compactness is preserved by `T2Quotient`. -/
instance instCompactSpaceHausdorffQuotient [CompactSpace X] :
    CompactSpace (HausdorffQuotient X) :=
  (T2Quotient.surjective_mk X).compactSpace (T2Quotient.continuous_mk X)

/-- Preconnectedness is preserved by `T2Quotient`. -/
instance instPreconnectedSpaceHausdorffQuotient [PreconnectedSpace X] :
    PreconnectedSpace (HausdorffQuotient X) :=
  ⟨by
    rw [← (T2Quotient.surjective_mk X).range_eq, ← Set.image_univ]
    exact isPreconnected_univ.image _ (T2Quotient.continuous_mk X).continuousOn⟩

/-- Connectedness is preserved by `T2Quotient`. -/
instance instConnectedSpaceHausdorffQuotient [ConnectedSpace X] :
    ConnectedSpace (HausdorffQuotient X) :=
  (T2Quotient.surjective_mk X).connectedSpace (T2Quotient.continuous_mk X)

/-- When `X` is already Hausdorff (`T2Space`), the canonical surjection `hausdorffQuotientMk` is
a homeomorphism `X ≃ₜ HausdorffQuotient X`. -/
def hausdorffQuotientHomeomorph [T2Space X] : X ≃ₜ HausdorffQuotient X where
  toFun := hausdorffQuotientMk
  invFun := hausdorffQuotientLift (ContinuousMap.id X)
  left_inv x := hausdorffQuotientLift_mk (ContinuousMap.id X) x
  right_inv q := by
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
    simp
  continuous_toFun := hausdorffQuotientMk.continuous
  continuous_invFun := (hausdorffQuotientLift (ContinuousMap.id X)).continuous

/-- Evaluating `hausdorffQuotientHomeomorph` applies `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientHomeomorph_apply [T2Space X] (x : X) :
    hausdorffQuotientHomeomorph x = hausdorffQuotientMk x := by
  rfl

/-- Evaluating `hausdorffQuotientHomeomorph.symm` on `hausdorffQuotientMk x` yields `x`. -/
@[simp, grind =]
theorem hausdorffQuotientHomeomorph_symm_mk [T2Space X] (x : X) :
    hausdorffQuotientHomeomorph.symm (hausdorffQuotientMk x) = x := by
  exact hausdorffQuotientLift_mk (ContinuousMap.id X) x

/-- As a continuous map, `hausdorffQuotientHomeomorph` equals `hausdorffQuotientMk`. -/
theorem hausdorffQuotientHomeomorph_coe_continuousMap [T2Space X] :
    (hausdorffQuotientHomeomorph (X := X)).toContinuousMap = hausdorffQuotientMk := by
  rfl

end Permanence

end FunctorialityAndPermanence

end TopologicalSpace

section HomeomorphCongr

/-- Any homeomorphism `e : X ≃ₜ Y` induces a canonical homeomorphism between universal Hausdorff
reflections `HausdorffQuotient X ≃ₜ HausdorffQuotient Y`. -/
def Homeomorph.hausdorffQuotientCongr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.HausdorffQuotient X ≃ₜ TopologicalSpace.HausdorffQuotient Y where
  toFun := TopologicalSpace.hausdorffQuotientMap e.toContinuousMap
  invFun := TopologicalSpace.hausdorffQuotientMap e.symm.toContinuousMap
  left_inv q := by
    obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
    simp
  right_inv q := by
    obtain ⟨y, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
    simp
  continuous_toFun := (TopologicalSpace.hausdorffQuotientMap e.toContinuousMap).continuous
  continuous_invFun := (TopologicalSpace.hausdorffQuotientMap e.symm.toContinuousMap).continuous

/-- Evaluating `Homeomorph.hausdorffQuotientCongr e` on `hausdorffQuotientMk x` yields
`hausdorffQuotientMk (e x)`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Homeomorph.hausdorffQuotientCongr e (TopologicalSpace.hausdorffQuotientMk x) =
      TopologicalSpace.hausdorffQuotientMk (e x) := by
  rfl

/-- Inversion compatibility for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_symm {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (Homeomorph.hausdorffQuotientCongr e).symm = Homeomorph.hausdorffQuotientCongr e.symm := by
  rfl

/-- Identity homeomorphism invariance for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_refl (X : Type u) [TopologicalSpace X] :
    Homeomorph.hausdorffQuotientCongr (Homeomorph.refl X) =
      Homeomorph.refl (TopologicalSpace.HausdorffQuotient X) := by
  ext q
  obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
  simp

/-- Composition compatibility for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    Homeomorph.hausdorffQuotientCongr (e₁.trans e₂) =
      (Homeomorph.hausdorffQuotientCongr e₁).trans (Homeomorph.hausdorffQuotientCongr e₂) := by
  ext q
  obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
  simp

end HomeomorphCongr

namespace TopologicalSpace

open Set Topology
open _root_.TopologicalSpace (LineWithTwoOrigins)

section Benchmarks

/-- Although `LineWithTwoOrigins.origin false ≠ LineWithTwoOrigins.origin true`, the universal
Hausdorff reflection identifies the two origins. -/
theorem lineWithTwoOrigins_hausdorffQuotientMk_origins :
    LineWithTwoOrigins.origin false ≠ LineWithTwoOrigins.origin true ∧
      hausdorffQuotientMk (LineWithTwoOrigins.origin false) =
        hausdorffQuotientMk (LineWithTwoOrigins.origin true) := by
  refine ⟨LineWithTwoOrigins.origin_false_ne_origin_true, ?_⟩
  rw [hausdorffQuotientMk_eq_iff]
  intro Z _ _ f
  by_contra hne
  rcases t2_separation hne with ⟨U, V, hUo, hVo, hfa, hfb, hdisj⟩
  have hW : IsOpen (LineWithTwoOrigins.chart false ⁻¹' (f ⁻¹' U) ∩
      LineWithTwoOrigins.chart true ⁻¹' (f ⁻¹' V)) :=
    ((hUo.preimage f.continuous).preimage (LineWithTwoOrigins.continuous_chart false)).inter
      ((hVo.preimage f.continuous).preimage (LineWithTwoOrigins.continuous_chart true))
  have h0 : (0 : ℝ) ∈ LineWithTwoOrigins.chart false ⁻¹' (f ⁻¹' U) ∩
      LineWithTwoOrigins.chart true ⁻¹' (f ⁻¹' V) := by
    refine ⟨?_, ?_⟩
    · simpa [LineWithTwoOrigins.chart_zero] using hfa
    · simpa [LineWithTwoOrigins.chart_zero] using hfb
  rcases Metric.isOpen_iff.mp hW 0 h0 with ⟨ε, hε, hball⟩
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hε
  obtain ⟨htU, htV⟩ := hball ht_mem
  have hchart : LineWithTwoOrigins.chart false (ε / 2) =
      LineWithTwoOrigins.chart true (ε / 2) :=
    LineWithTwoOrigins.chart_eq_of_ne_zero ht_pos.ne' false true
  exact Set.disjoint_left.mp hdisj htU (hchart ▸ htV)

/-- Explicit homeomorphism identifying the universal Hausdorff reflection of `LineWithTwoOrigins`
with the Euclidean line `ℝ`. -/
def lineWithTwoOriginsHausdorffQuotientHomeomorph :
    HausdorffQuotient LineWithTwoOrigins ≃ₜ ℝ where
  toFun := hausdorffQuotientLift
    ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩
  invFun x := hausdorffQuotientMk (LineWithTwoOrigins.chart false x)
  left_inv q := by
    obtain ⟨p, rfl⟩ := hausdorffQuotientMk_surjective q
    induction p using Quotient.inductionOn with
    | h xb =>
      rcases xb with ⟨x, b⟩
      rw [hausdorffQuotientLift_mk, ← LineWithTwoOrigins.mk_def (x, b)]
      change hausdorffQuotientMk (LineWithTwoOrigins.chart false
          (LineWithTwoOrigins.proj (LineWithTwoOrigins.mk (x, b)))) =
        hausdorffQuotientMk (LineWithTwoOrigins.mk (x, b))
      rw [LineWithTwoOrigins.proj_mk, ← LineWithTwoOrigins.chart_def]
      by_cases hx : x = 0
      · subst hx
        cases b
        · rfl
        · simpa [LineWithTwoOrigins.chart_zero] using
            lineWithTwoOrigins_hausdorffQuotientMk_origins.2
      · rw [LineWithTwoOrigins.chart_eq_of_ne_zero hx false b]
  right_inv x := LineWithTwoOrigins.proj_chart false x
  continuous_toFun :=
    (hausdorffQuotientLift ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩).continuous
  continuous_invFun :=
    hausdorffQuotientMk.continuous.comp (LineWithTwoOrigins.continuous_chart false)

/-- Evaluating `lineWithTwoOriginsHausdorffQuotientHomeomorph` on `hausdorffQuotientMk p` computes
the coordinate projection `LineWithTwoOrigins.proj p`. -/
@[simp, grind =]
theorem lineWithTwoOriginsHausdorffQuotientHomeomorph_mk (p : LineWithTwoOrigins) :
    lineWithTwoOriginsHausdorffQuotientHomeomorph (hausdorffQuotientMk p) =
      LineWithTwoOrigins.proj p := by
  exact hausdorffQuotientLift_mk ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩ p

/-- Evaluating `lineWithTwoOriginsHausdorffQuotientHomeomorph.symm` at `x : ℝ` gives the image of
`LineWithTwoOrigins.chart false x` in the Hausdorff reflection. -/
@[simp, grind =]
theorem lineWithTwoOriginsHausdorffQuotientHomeomorph_symm_apply (x : ℝ) :
    lineWithTwoOriginsHausdorffQuotientHomeomorph.symm x =
      hausdorffQuotientMk (LineWithTwoOrigins.chart false x) := by
  rfl

/-- The universal Hausdorff reflection of any topological space with an indiscrete topology is a
subsingleton. -/
instance instSubsingletonHausdorffQuotientOfIndiscreteTopology (X : Type u) [TopologicalSpace X]
    [IndiscreteTopology X] : Subsingleton (HausdorffQuotient X) where
  allEq q₁ q₂ := by
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q₁
    obtain ⟨y, rfl⟩ := hausdorffQuotientMk_surjective q₂
    rw [hausdorffQuotientMk_eq_iff]
    intro Z _ _ f
    exact ((Inseparable.all x y).map f.continuous).eq

/-- The universal Hausdorff reflection of `(X, ⊤)` (indiscrete topology) is a subsingleton. -/
theorem subsingleton_hausdorffQuotient_top (X : Type u) :
    Subsingleton (@HausdorffQuotient X ⊤) :=
  @instSubsingletonHausdorffQuotientOfIndiscreteTopology X ⊤ inferInstance

end Benchmarks

section CompactQuotient

/-- Compact-to-Hausdorff quotient homeomorphism induced by a continuous surjection whose fibers
equal the equivalence classes of `s`. -/
noncomputable def homeoQuotientOfLift {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (s : Setoid X) (f : X → Y)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_eq : ∀ a b, f a = f b ↔ s.r a b) : Quotient s ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift f fun a b hab ↦ (hf_eq a b).mpr hab)
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
      (fun x y h' ↦ Quotient.sound ((hf_eq x y).mp h')) hab,
     fun y ↦ by obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨⟦x⟧, rfl⟩⟩)
    (continuous_quot_lift _ hf_cont)

/-- Evaluating `homeoQuotientOfLift` at a quotient class `Quotient.mk s x` recovers `f x`. -/
@[simp] theorem homeoQuotientOfLift_mk {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (s : Setoid X) (f : X → Y) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_eq : ∀ a b, f a = f b ↔ s.r a b) (x : X) :
    homeoQuotientOfLift s f hf_cont hf_surj hf_eq (Quotient.mk s x) = f x := by
  rfl

end CompactQuotient

end TopologicalSpace

end PaperLib
