/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.Quotient

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Complex Tori, Analytic and Integral Representations, and Isomorphisms

This module defines complex tori `X = V / Λ`, where `V` is a finite-dimensional complex normed
vector space and `Λ ⊆ V` is a full-rank discrete `ℤ`-submodule (`IsZLattice ℝ Λ`), equips `X`
with its compact connected Hausdorff complex Lie group structure, and establishes the analytic and
integral representation theorems (`Hom.analyticRep`, `analyticRepEquiv`, `Hom.integralRep`),
Shimizu's rank bound `finrank ℤ (X.Hom Y) ≤ 2 * X.dim * Y.dim`, rational homomorphisms and
endomorphism algebras (`RatHom`, `RatEnd`, `ratAnalyticRep`, `ratEndAnalyticAlgHom`,
`realEndAnalyticAlgHom`), and bundled isomorphisms (`ComplexTorus.Iso`).

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus`, `PaperLib.AlgebraicGeometry.ComplexTorus.Quotient`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.dim`, `PaperLib.AlgebraicGeometry.ComplexTorus.mk`:
  complex tori and their compact connected complex Lie group structure.
- `PaperLib.AlgebraicGeometry.ComplexTorus.Hom`, `PaperLib.AlgebraicGeometry.ComplexTorus.End`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.ofAnalytic`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.analyticRep`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.analyticRepEquiv`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.integralRep`: holomorphic homomorphisms and their
  analytic and integral representations.
- `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hom_le`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_le`: Shimizu's rank bounds.
- `PaperLib.AlgebraicGeometry.ComplexTorus.RatHom`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.RatEnd`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.ratAnalyticRep`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.ratEndAnalyticAlgHom`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.realEndAnalyticAlgHom`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Iso`: rational homomorphisms, injective complex and real
  analytic representations, and bundled isomorphisms.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped Manifold ContDiff TensorProduct

universe u v w z

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Complex tori and their complex Lie group structure -/

/-- A **complex torus** `X = (V, Λ)` consists of a finite-dimensional complex normed vector space
`V` (`space`) together with a discrete `ℤ`-submodule `Λ ⊆ V` (`lattice`) spanning `V` over `ℝ`
(`IsZLattice ℝ Λ`). Coercing `X` to a type yields the quotient complex Lie group `V / Λ`. -/
structure ComplexTorus : Type (u + 1) where
  /-- Construct a complex torus from a complex normed space and a full-rank discrete lattice. -/
  ofSpaceLattice ::
  /-- The ambient finite-dimensional complex normed vector space `V`. -/
  space : Type u
  /-- The normed additive commutative group structure on `space`. -/
  [normedAddCommGroup : NormedAddCommGroup space]
  /-- The complex normed space structure on `space`. -/
  [normedSpace : NormedSpace ℂ space]
  /-- Finite-dimensionality of `space` over `ℂ`. -/
  [finiteDimensional : FiniteDimensional ℂ space]
  /-- The full-rank discrete period lattice `Λ ⊆ V`. -/
  lattice : Submodule ℤ space
  /-- Discreteness of `lattice` in the norm topology of `space`. -/
  [discreteTopology : DiscreteTopology lattice]
  /-- Full real rank `span ℝ lattice = ⊤` of `lattice` in `space`. -/
  [isZLattice : IsZLattice ℝ lattice]

attribute [instance] ComplexTorus.normedAddCommGroup ComplexTorus.normedSpace
  ComplexTorus.finiteDimensional ComplexTorus.discreteTopology ComplexTorus.isZLattice

namespace ComplexTorus

/-- The ambient vector space of a complex torus is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalRealSpace (X : ComplexTorus.{u}) : FiniteDimensional ℝ X.space :=
  FiniteDimensional.trans ℝ ℂ X.space

/-- Discreteness of the additive subgroup underlying `X.lattice`. -/
instance instDiscreteTopologyToAddSubgroup (X : ComplexTorus.{u}) :
    DiscreteTopology X.lattice.toAddSubgroup :=
  inferInstanceAs (DiscreteTopology X.lattice)

/-- The period lattice of a complex torus is a finitely generated `ℤ`-module. -/
instance instModuleFiniteLattice (X : ComplexTorus.{u}) : Module.Finite ℤ X.lattice :=
  ZLattice.module_finite ℝ X.lattice

/-- The period lattice of a complex torus is a free `ℤ`-module. -/
instance instModuleFreeLattice (X : ComplexTorus.{u}) : Module.Free ℤ X.lattice :=
  ZLattice.module_free ℝ X.lattice

/-- The complex dimension `g = dim_ℂ V` of a complex torus `X = (V, Λ)`. -/
@[expose] def dim (X : ComplexTorus.{u}) : ℕ := Module.finrank ℂ X.space

theorem dim_def (X : ComplexTorus.{u}) : X.dim = Module.finrank ℂ X.space := rfl

/-- The real dimension of the ambient space `V` equals `2 * X.dim`. -/
theorem finrank_real_space (X : ComplexTorus.{u}) : Module.finrank ℝ X.space = 2 * X.dim := by
  have hC : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  rw [dim_def, ← Module.finrank_mul_finrank ℝ ℂ X.space, hC]

/-- The `ℤ`-rank of the period lattice `Λ` equals `2 * X.dim`. -/
theorem finrank_lattice (X : ComplexTorus.{u}) : Module.finrank ℤ X.lattice = 2 * X.dim := by
  rw [ZLattice.rank ℝ X.lattice, X.finrank_real_space]

/-- The underlying point carrier `V ⧸ Λ` of a complex torus `X = (V, Λ)`, defined as a distinct
type synonym (`def`, not `abbrev`) so its manifold and Lie group instances resolve cleanly. -/
@[expose] def Quotient (X : ComplexTorus.{u}) : Type u :=
  X.space ⧸ X.lattice.toAddSubgroup

/-- Coercion from a `ComplexTorus` to its underlying quotient group `X.Quotient`. -/
instance instCoeSort : CoeSort ComplexTorus.{u} (Type u) := ⟨ComplexTorus.Quotient⟩

/-- Additive commutative group structure on a complex torus `X = V ⧸ Λ`. -/
instance instAddCommGroup (X : ComplexTorus.{u}) : AddCommGroup X :=
  inferInstanceAs (AddCommGroup (X.space ⧸ X.lattice.toAddSubgroup))

/-- Quotient topology on a complex torus `X = V ⧸ Λ`. -/
instance instTopologicalSpace (X : ComplexTorus.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace (X.space ⧸ X.lattice.toAddSubgroup))

/-- A complex torus is a topological additive group. -/
instance instIsTopologicalAddGroup (X : ComplexTorus.{u}) : IsTopologicalAddGroup X :=
  inferInstanceAs (IsTopologicalAddGroup (X.space ⧸ X.lattice.toAddSubgroup))

/-- A complex torus is Hausdorff (`T2Space`) because its period lattice is discrete and closed. -/
instance instT2Space (X : ComplexTorus.{u}) : T2Space X := by
  have : IsClosed (X.lattice.toAddSubgroup : Set X.space) :=
    X.lattice.toAddSubgroup.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space (X.space ⧸ X.lattice.toAddSubgroup))

/-- The canonical additive quotient projection `π_X : V →+ X` of a complex torus `X = (V, Λ)`. -/
@[expose] def mk (X : ComplexTorus.{u}) : X.space →+ X :=
  QuotientAddGroup.mk' X.lattice.toAddSubgroup

/-- The canonical additive group isomorphism between `X` and `X.space ⧸ X.lattice.toAddSubgroup`. -/
@[expose] def quotientAddEquiv (X : ComplexTorus.{u}) : X ≃+ (X.space ⧸ X.lattice.toAddSubgroup) :=
  AddEquiv.refl (X.space ⧸ X.lattice.toAddSubgroup)

@[simp, grind =] theorem quotientAddEquiv_mk (X : ComplexTorus.{u}) (v : X.space) :
    X.quotientAddEquiv (X.mk v) = QuotientAddGroup.mk v := rfl

@[simp, grind =] theorem quotientAddEquiv_symm_mk (X : ComplexTorus.{u}) (v : X.space) :
    X.quotientAddEquiv.symm (QuotientAddGroup.mk v) = X.mk v := rfl

/-- The quotient projection `X.mk : X.space →+ X` is surjective. -/
theorem mk_surjective (X : ComplexTorus.{u}) : Surjective X.mk := QuotientAddGroup.mk_surjective

@[simp, grind =] theorem mk_eq_zero {X : ComplexTorus.{u}} {v : X.space} :
    X.mk v = 0 ↔ v ∈ X.lattice :=
  QuotientAddGroup.eq_zero_iff (N := X.lattice.toAddSubgroup) (x := v)

/-- Two vectors project to the same point of `X` iff their difference lies in `X.lattice`. -/
theorem mk_eq_mk_iff {X : ComplexTorus.{u}} {v w : X.space} :
    X.mk v = X.mk w ↔ v - w ∈ X.lattice := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

/-- Continuity of the canonical projection `X.mk : X.space → X`. -/
theorem continuous_mk (X : ComplexTorus.{u}) : Continuous X.mk := continuous_quotient_mk'

/-- The canonical projection `X.mk : X.space → X` is an open map. -/
theorem isOpenMap_mk (X : ComplexTorus.{u}) : IsOpenMap X.mk := QuotientAddGroup.isOpenMap_coe

/-- The canonical projection `X.mk : X.space → X` is a local homeomorphism. -/
theorem isLocalHomeomorph_mk (X : ComplexTorus.{u}) : IsLocalHomeomorph X.mk :=
  AddSubgroup.isLocalHomeomorph_quotientMk X.lattice.toAddSubgroup

/-- A complex torus is compact, as the periodic image of a compact fundamental domain. -/
instance instCompactSpace (X : ComplexTorus.{u}) : CompactSpace X := by
  refine isCompact_univ_iff.mp ?_
  rw [← Set.range_eq_univ.mpr X.mk_surjective]
  refine IsZLattice.isCompact_range_of_periodic X.lattice X.mk X.continuous_mk fun z w hw ↦ ?_
  rw [map_add, mk_eq_zero.mpr hw, add_zero]

/-- A complex torus is path-connected as a continuous surjective image of `X.space`. -/
instance instPathConnectedSpace (X : ComplexTorus.{u}) : PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_univ, ← Set.image_univ_of_surjective X.mk_surjective]
  exact isPathConnected_univ.image X.continuous_mk

/-- A complex torus is a connected space. -/
instance instConnectedSpace (X : ComplexTorus.{u}) : ConnectedSpace X := inferInstance

/-- Charted space structure on `X` modelled on `X.space`, pushed forward along `X.mk`. -/
instance instChartedSpace (X : ComplexTorus.{u}) : ChartedSpace X.space X :=
  X.isLocalHomeomorph_mk.chartedSpace X.mk_surjective

private theorem mk_smooth_deck (X : ComplexTorus.{u}) (n : ℕ∞ω) :
    ContMDiffTransitions 𝓘(ℂ, X.space) n X.mk := by
  intro z w h
  have hmem : w - z ∈ X.lattice := X.mk_eq_mk_iff.mp h.symm
  refine ⟨fun x ↦ x + (w - z), add_sub_cancel _ _,
    (contMDiff_id.add contMDiff_const).contMDiffAt, Eventually.of_forall fun x ↦ ?_⟩
  change X.mk (x + (w - z)) = X.mk x
  rw [map_add, mk_eq_zero.mpr hmem, add_zero]

/-- Complex manifold structure of arbitrary smoothness order `n : ℕ∞ω` on `X`. -/
instance instIsManifold (X : ComplexTorus.{u}) (n : ℕ∞ω) : IsManifold 𝓘(ℂ, X.space) n X :=
  X.isLocalHomeomorph_mk.isManifold X.mk_surjective (X.mk_smooth_deck n)

/-- The canonical projection `X.mk : X.space → X` is a `C^n` local diffeomorphism over `ℂ`. -/
theorem isLocalDiffeomorph_mk (X : ComplexTorus.{u}) (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℂ, X.space) 𝓘(ℂ, X.space) n X.mk :=
  X.isLocalHomeomorph_mk.isLocalDiffeomorph_chartedSpaceOfRightInverse
    X.mk_surjective.hasRightInverse.choose_spec (X.mk_smooth_deck n)

/-- The canonical projection `X.mk : X.space → X` is `C^n` over `ℂ` for every `n : ℕ∞ω`. -/
theorem contMDiff_mk (X : ComplexTorus.{u}) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, X.space) 𝓘(ℂ, X.space) n X.mk :=
  (X.isLocalDiffeomorph_mk n).contMDiff

/-- The canonical projection `X.mk : X.space → X` is holomorphic (`MDifferentiable`). -/
theorem mdifferentiable_mk (X : ComplexTorus.{u}) :
    MDifferentiable 𝓘(ℂ, X.space) 𝓘(ℂ, X.space) X.mk :=
  (X.contMDiff_mk ω).mdifferentiable (by simp)

/-- Every complex torus is a complex Lie group (`LieAddGroup 𝓘(ℂ, X.space) n X`). -/
instance instLieAddGroup (X : ComplexTorus.{u}) (n : ℕ∞ω) : LieAddGroup 𝓘(ℂ, X.space) n X :=
  (X.isLocalDiffeomorph_mk n).lieAddGroup X.mk X.mk_surjective

/-! ### 2. Holomorphic homomorphisms, analytic & integral representations, and Shimizu's bound -/

/-- A **homomorphism of complex tori** `f : X.Hom Y` is an additive group homomorphism `X →+ Y`
that is holomorphic (`MDifferentiable 𝓘(ℂ, X.space) 𝓘(ℂ, Y.space)`). -/
structure Hom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) extends X →+ Y where
  /-- Holomorphicity of the underlying group homomorphism. -/
  mdifferentiable' : MDifferentiable 𝓘(ℂ, X.space) 𝓘(ℂ, Y.space) toFun

/-- The endomorphism ring carrier `End(X) = Hom(X, X)` of a complex torus. -/
abbrev End (X : ComplexTorus.{u}) : Type u := X.Hom X

namespace Hom

section Basic

variable {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {Z : ComplexTorus.{w}} {W : ComplexTorus.{z}}

/-- `FunLike` instance on `ComplexTorus.Hom`. -/
instance instFunLike : FunLike (X.Hom Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance on `ComplexTorus.Hom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (X.Hom Y) X Y where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

@[simp, grind =] theorem coe_toAddMonoidHom (f : X.Hom Y) : ⇑f.toAddMonoidHom = f := rfl

@[simp, grind =] theorem toAddMonoidHom_apply (f : X.Hom Y) (x : X) :
    f.toAddMonoidHom x = f x := rfl

@[ext] theorem ext {f g : X.Hom Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- Two homomorphisms of complex tori are equal as soon as they agree on `X.mk v` for all `v`. -/
theorem ext_mk {f g : X.Hom Y} (h : ∀ v : X.space, f (X.mk v) = g (X.mk v)) : f = g := by
  ext x; obtain ⟨v, rfl⟩ := X.mk_surjective x; exact h v

/-- Every homomorphism of complex tori is holomorphic. -/
theorem mdifferentiable (f : X.Hom Y) : MDifferentiable 𝓘(ℂ, X.space) 𝓘(ℂ, Y.space) f :=
  f.mdifferentiable'

/-- Every homomorphism of complex tori is `C^n` over `ℂ` for all `n : ℕ∞ω` (including `ω`). -/
theorem contMDiff (f : X.Hom Y) (n : ℕ∞ω) : ContMDiff 𝓘(ℂ, X.space) 𝓘(ℂ, Y.space) n f :=
  have := FiniteDimensional.completeSpace ℂ Y.space
  f.mdifferentiable.contMDiff

/-- Every homomorphism of complex tori is continuous. -/
theorem continuous (f : X.Hom Y) : Continuous f := (f.contMDiff 1).continuous

/-- The identity homomorphism of a complex torus `X`. -/
@[expose] def id (X : ComplexTorus.{u}) : X.Hom X := ⟨AddMonoidHom.id X, mdifferentiable_id⟩

@[simp, grind =] theorem id_apply (x : X) : Hom.id X x = x := rfl

/-- Composition of homomorphisms of complex tori. -/
@[expose] def comp (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z :=
  ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, g.mdifferentiable.comp f.mdifferentiable⟩

@[simp, grind =] theorem comp_apply (g : Y.Hom Z) (f : X.Hom Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem id_comp (f : X.Hom Y) : (Hom.id Y).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : X.Hom Y) : f.comp (Hom.id X) = f := ext fun _ ↦ rfl

theorem comp_assoc (h : Z.Hom W) (g : Y.Hom Z) (f : X.Hom Y) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Zero homomorphism between complex tori. -/
instance instZero : Zero (X.Hom Y) := ⟨⟨0, mdifferentiable_const⟩⟩

@[simp, grind =] theorem zero_apply (x : X) : (0 : X.Hom Y) x = 0 := rfl

/-- Pointwise sum of homomorphisms of complex tori. -/
instance instAdd : Add (X.Hom Y) where
  add f g := ⟨f.toAddMonoidHom + g.toAddMonoidHom,
    ((f.contMDiff 1).add (g.contMDiff 1)).mdifferentiable one_ne_zero⟩

@[simp, grind =] theorem add_apply (f g : X.Hom Y) (x : X) : (f + g) x = f x + g x := rfl

/-- Pointwise negation of a homomorphism of complex tori. -/
instance instNeg : Neg (X.Hom Y) where
  neg f := ⟨-f.toAddMonoidHom, (f.contMDiff 1).neg.mdifferentiable one_ne_zero⟩

@[simp, grind =] theorem neg_apply (f : X.Hom Y) (x : X) : (-f) x = -f x := rfl

/-- Pointwise subtraction of homomorphisms of complex tori. -/
instance instSub : Sub (X.Hom Y) where
  sub f g := ⟨f.toAddMonoidHom - g.toAddMonoidHom,
    ((f.contMDiff 1).sub (g.contMDiff 1)).mdifferentiable one_ne_zero⟩

@[simp, grind =] theorem sub_apply (f g : X.Hom Y) (x : X) : (f - g) x = f x - g x := rfl

/-- Natural-number scalar multiplication on `X.Hom Y`. -/
instance instSMulNat : SMul ℕ (X.Hom Y) where
  smul n f := ⟨n • f.toAddMonoidHom, by
    have h : (n • f.toAddMonoidHom).toFun = (fun y : Y ↦ (n : ℤ) • y) ∘ f := by ext x; simp
    rw [h]
    exact ((TauCeti.contMDiff_zsmul (I := 𝓘(ℂ, Y.space)) (n := 1) (n : ℤ)).comp
      (f.contMDiff 1)).mdifferentiable one_ne_zero⟩

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : X.Hom Y) (x : X) : (n • f) x = n • f x := rfl

/-- Integer scalar multiplication on `X.Hom Y`. -/
instance instSMulInt : SMul ℤ (X.Hom Y) where
  smul n f := ⟨n • f.toAddMonoidHom, by
    have h : (n • f.toAddMonoidHom).toFun = (fun y : Y ↦ n • y) ∘ f := by ext x; simp
    rw [h]
    exact ((TauCeti.contMDiff_zsmul (I := 𝓘(ℂ, Y.space)) (n := 1) n).comp
      (f.contMDiff 1)).mdifferentiable one_ne_zero⟩

@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : X.Hom Y) (x : X) : (n • f) x = n • f x := rfl

/-- Pointwise additive commutative group structure on `X.Hom Y`. -/
instance instAddCommGroup : AddCommGroup (X.Hom Y) :=
  Function.Injective.addCommGroup toAddMonoidHom
    (fun _ _ h ↦ ext fun x ↦ congrArg (fun φ : X →+ Y ↦ φ x) h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem zero_comp (f : X.Hom Y) : (0 : Y.Hom Z).comp f = 0 := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_zero (g : Y.Hom Z) : g.comp (0 : X.Hom Y) = 0 :=
  ext fun _ ↦ map_zero g

@[simp, grind =] theorem add_comp (g₁ g₂ : Y.Hom Z) (f : X.Hom Y) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_add (g : Y.Hom Z) (f₁ f₂ : X.Hom Y) :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := ext fun x ↦ map_add g (f₁ x) (f₂ x)

end Basic

end Hom

/-- Unital associative ring structure on `X.End = X.Hom X`, with `1 = Hom.id X` and
`f * g = f.comp g`. -/
instance instRingEnd (X : ComplexTorus.{u}) : Ring X.End where
  __ := (Hom.instAddCommGroup : AddCommGroup (X.Hom X))
  one := Hom.id X
  mul := Hom.comp
  mul_assoc := Hom.comp_assoc
  one_mul := Hom.id_comp
  mul_one := Hom.comp_id
  left_distrib := Hom.comp_add
  right_distrib := Hom.add_comp
  zero_mul := Hom.zero_comp
  mul_zero := Hom.comp_zero

theorem End.one_def (X : ComplexTorus.{u}) : (1 : X.End) = Hom.id X := rfl

theorem End.mul_def {X : ComplexTorus.{u}} (f g : X.End) : f * g = f.comp g := rfl

/-! #### Analytic representation (Birkenhake–Lange, Proposition 1.2.1) -/

/-- Radius around `0` in `X.space` containing no nonzero lattice points of `X.lattice`. -/
theorem exists_ball_inter_lattice_eq_zero (X : ComplexTorus.{u}) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ X.lattice, ‖v‖ < r → v = 0 := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set X.lattice)) 0 (Set.mem_singleton 0)
  refine ⟨ε, hε, fun v hv hnorm ↦ ?_⟩
  have hmem : (⟨v, hv⟩ : X.lattice) ∈ Metric.ball (0 : X.lattice) ε := by
    simpa [Metric.mem_ball, Subtype.dist_eq] using hnorm
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (hball hmem))

namespace Hom

/-- Construct a holomorphic homomorphism `X.Hom Y` from a `ℂ`-linear map `A : X.space →ₗ[ℂ] Y.space`
preserving the period lattices (`A(Λ_X) ⊆ Λ_Y`). -/
@[expose] def ofAnalytic {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (A : X.space →ₗ[ℂ] Y.space)
    (hA : ∀ v ∈ X.lattice, A v ∈ Y.lattice) : X.Hom Y where
  toAddMonoidHom :=
    QuotientAddGroup.map X.lattice.toAddSubgroup Y.lattice.toAddSubgroup A.toAddMonoidHom hA
  mdifferentiable' := by
    let φ : X →+ Y :=
      QuotientAddGroup.map X.lattice.toAddSubgroup Y.lattice.toAddSubgroup A.toAddMonoidHom hA
    have hcomm : (φ : X → Y) ∘ X.mk = (Y.mk : Y.space → Y) ∘ A :=
      funext fun v ↦ QuotientAddGroup.map_mk' X.lattice.toAddSubgroup Y.lattice.toAddSubgroup
        A.toAddMonoidHom hA v
    have hcomp : ContMDiff 𝓘(ℂ, X.space) 𝓘(ℂ, Y.space) ω ((φ : X → Y) ∘ X.mk) := by
      rw [hcomm]
      exact (Y.contMDiff_mk ω).comp A.toContinuousLinearMap.contDiff.contMDiff
    exact ((X.isLocalDiffeomorph_mk ω).contMDiff_comp_iff X.mk_surjective le_rfl
      |>.mp hcomp).mdifferentiable (by simp)

@[simp, grind =] theorem ofAnalytic_mk {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (A : X.space →ₗ[ℂ] Y.space) (hA : ∀ v ∈ X.lattice, A v ∈ Y.lattice) (v : X.space) :
    ofAnalytic A hA (X.mk v) = Y.mk (A v) := rfl

/-- Existence of the `ℂ`-linear lift of any holomorphic homomorphism `f : X.Hom Y`
(Birkenhake–Lange, Proposition 1.2.1). -/
theorem exists_analytic_lift {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    ∃ A : X.space →ₗ[ℂ] Y.space, ∀ w : X.space, f (X.mk w) = Y.mk (A w) := by
  have hπY := Y.isLocalDiffeomorph_mk ω (0 : Y.space)
  set e : Y → Y.space := ⇑hπY.localInverse
  have he0 : e 0 = 0 := by
    simpa only [Function.comp_apply, id_eq, map_zero] using
      hπY.localInverse_eventuallyEq_left.eq_of_nhds
  have he_right : (Y.mk : Y.space → Y) ∘ e =ᶠ[𝓝 (0 : Y)] _root_.id := by
    simpa only [map_zero] using hπY.localInverse_eventuallyEq_right
  have he_diff : MDifferentiableAt 𝓘(ℂ, Y.space) 𝓘(ℂ, Y.space) e 0 := by
    simpa only [map_zero] using hπY.mdifferentiableAt_localInverse (by simp)
  set g : X.space → Y.space := fun v ↦ e (f (X.mk v))
  have hg0 : g 0 = 0 := by simp [g, he0]
  have hg_diff : DifferentiableAt ℂ g 0 := mdifferentiableAt_iff_differentiableAt.mp <|
    MDifferentiableAt.comp 0 (by simpa [map_zero] using he_diff)
      ((f.mdifferentiable (X.mk 0)).comp 0 (X.mdifferentiable_mk 0))
  obtain ⟨r₀, hr₀, hlat⟩ := Y.exists_ball_inter_lattice_eq_zero
  let r : ℝ := r₀ / 3
  have hr : 0 < r := by positivity
  have hU : ∀ᶠ y : Y in 𝓝 0, Y.mk (e y) = y ∧ ‖e y‖ < r := by
    filter_upwards [he_right, he_diff.continuousAt.eventually_mem
      (by simpa [he0] using Metric.ball_mem_nhds (0 : Y.space) hr)] with y hy1 hy2
    exact ⟨hy1, by simpa using hy2⟩
  have hV : ∀ᶠ v : X.space in 𝓝 0, Y.mk (g v) = f (X.mk v) ∧ ‖g v‖ < r :=
    ((f.continuous.comp X.continuous_mk).continuousAt.tendsto.mono_right (by simp)).eventually hU
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp hV
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hball2 : ∀ v : X.space, ‖v‖ < 2 * δ → Y.mk (g v) = f (X.mk v) ∧ ‖g v‖ < r := by
    intro v hv
    refine hball₀ v (Metric.mem_ball.mpr ?_)
    simpa [dist_zero_right] using (by linarith [show 2 * δ = δ₀ by ring] : ‖v‖ < δ₀)
  have hg_add : ∀ x y : X.space, ‖x‖ < δ → ‖y‖ < δ → g (x + y) = g x + g y := by
    intro x y hx hy
    have hxy : ‖x + y‖ < 2 * δ := by linarith [norm_add_le x y]
    have hx' := hball2 x (by linarith)
    have hy' := hball2 y (by linarith)
    have hxy' := hball2 (x + y) hxy
    have hmk_eq : Y.mk (g (x + y)) = Y.mk (g x + g y) := by
      rw [hxy'.1, map_add, map_add, ← hx'.1, ← hy'.1, ← map_add]
    have hnorm : ‖g (x + y) - (g x + g y)‖ < r₀ := by
      linarith [norm_sub_le (g (x + y)) (g x + g y), norm_add_le (g x) (g y), hx'.2, hy'.2,
        hxy'.2, show 3 * r = r₀ by ring]
    exact sub_eq_zero.mp (hlat _ (Y.mk_eq_mk_iff.mp hmk_eq) hnorm)
  have hg_nsmul : ∀ (u : X.space) (m : ℕ), (∀ j ≤ m, ‖j • u‖ < δ) → g (m • u) = m • g u := by
    intro u m
    induction m with
    | zero => intro _; simp [hg0]
    | succ k ih =>
      intro hbound
      rw [succ_nsmul, hg_add (k • u) u (hbound k (Nat.le_succ k))
        (by simpa using hbound 1 (by omega)), ih fun j hj ↦ hbound j (Nat.le_succ_of_le hj),
        succ_nsmul]
  set A : X.space →L[ℂ] Y.space := fderiv ℂ g 0
  have hA_ball : ∀ v : X.space, ‖v‖ < δ → g v = A v := by
    intro v hv
    have hderiv : HasDerivAt (fun t : ℝ ↦ g (t • v)) (A v) 0 := by
      have hR : HasFDerivAt g (A.restrictScalars ℝ) ((0 : ℝ) • v) := by
        simpa using hg_diff.hasFDerivAt.restrictScalars ℝ
      exact hR.comp_hasDerivAt (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (t • v) - g 0)) (𝓝[>] 0) (𝓝 (A v)) := by
      simpa using hderiv.tendsto_slope_zero_right
    set seq : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
    have hseq_nhdsWithin : Tendsto seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
          Eventually.of_forall fun k ↦ by change 0 < ((k + 1 : ℕ) : ℝ)⁻¹; positivity⟩
    have hcomp_lim := htend.comp hseq_nhdsWithin
    have hconst : (fun k : ℕ ↦ ((fun t : ℝ ↦ t⁻¹ • (g (t • v) - g 0)) ∘ seq) k) =
        fun _ ↦ g v := by
      ext k
      set m : ℕ := k + 1
      have hm_pos : (0 : ℝ) < m := by positivity
      set u : X.space := (m : ℝ)⁻¹ • v
      have hmu : m • u = v := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
      have hbound : ∀ j ≤ m, ‖j • u‖ < δ := fun j hj ↦ by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hle : (j : ℝ) * (m : ℝ)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hm_pos]; exact_mod_cast hj
        linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg v)]
      change (((m : ℝ)⁻¹)⁻¹) • (g u - g 0) = g v
      rw [hg0, sub_zero, inv_inv, Nat.cast_smul_eq_nsmul, ← hg_nsmul u m hbound, hmu]
    change Tendsto (fun k : ℕ ↦ ((fun t : ℝ ↦ t⁻¹ • (g (t • v) - g 0)) ∘ seq) k) atTop (𝓝 (A v))
      at hcomp_lim
    rw [hconst] at hcomp_lim
    exact tendsto_nhds_unique tendsto_const_nhds hcomp_lim
  refine ⟨A.toLinearMap, fun w ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (‖w‖ / δ)
  set N : ℕ := k + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  set v : X.space := (N : ℝ)⁻¹ • w
  have hv_norm : ‖v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), ← div_eq_inv_mul,
      div_lt_iff₀ hN_pos]
    have hlt : ‖w‖ / δ < (N : ℝ) := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
    linarith [(div_lt_iff₀ hδ).mp hlt]
  have hNw : N • v = w := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
  calc f (X.mk w) = N • f (X.mk v) := by rw [← hNw, map_nsmul, map_nsmul]
    _ = N • Y.mk (g v) := by rw [(hball2 v (by linarith)).1]
    _ = N • Y.mk (A v) := by rw [hA_ball v hv_norm]
    _ = Y.mk (A.toLinearMap w) := by rw [← map_nsmul, ← hNw, map_nsmul A.toLinearMap N v]; rfl

/-- Uniqueness of any `ℂ`-linear lift of a homomorphism of complex tori: a `ℂ`-linear map sending
`X.space` into `Y.lattice` must vanish identically. -/
theorem eq_of_mk_comp_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {A₁ A₂ : X.space →ₗ[ℂ] Y.space} (h : ∀ v : X.space, Y.mk (A₁ v) = Y.mk (A₂ v)) :
    A₁ = A₂ := by
  ext v
  by_contra hne
  set d : Y.space := (A₁ - A₂) v
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr, hlat⟩ := Y.exists_ball_inter_lattice_eq_zero
  set t : ℝ := r / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos zero_lt_two (norm_pos_iff.mpr hd_ne))
  have hmem : (A₁ - A₂) ((t : ℂ) • v) ∈ Y.lattice := Y.mk_eq_mk_iff.mp (h ((t : ℂ) • v))
  have hnorm : ‖(A₁ - A₂) ((t : ℂ) • v)‖ < r := by
    rw [LinearMap.map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    change t * ‖d‖ < r
    have htd : t * ‖d‖ = r / 2 := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hd_ne]
    linarith
  rcases smul_eq_zero.mp (LinearMap.map_smul (A₁ - A₂) (t : ℂ) v ▸ hlat _ hmem hnorm) with ht0 | hv0
  · exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
  · exact hd_ne hv0

end Hom

/-- The **analytic representation** `ρ_a : X.Hom Y →+ (X.space →ₗ[ℂ] Y.space)`, sending each
holomorphic homomorphism `f : X.Hom Y` to its unique `ℂ`-linear lift on universal covers. -/
@[expose] def Hom.analyticRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} :
    X.Hom Y →+ (X.space →ₗ[ℂ] Y.space) where
  toFun f := f.exists_analytic_lift.choose
  map_zero' := Hom.eq_of_mk_comp_eq fun v ↦ by
    simpa using ((Hom.exists_analytic_lift (0 : X.Hom Y)).choose_spec v).symm
  map_add' f g := Hom.eq_of_mk_comp_eq fun v ↦ by
    rw [LinearMap.add_apply, map_add, ← f.exists_analytic_lift.choose_spec v,
      ← g.exists_analytic_lift.choose_spec v, ← Hom.add_apply,
      (f + g).exists_analytic_lift.choose_spec v]

@[simp, grind =] theorem mk_analyticRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) (v : X.space) : Y.mk (f.analyticRep v) = f (X.mk v) :=
  (f.exists_analytic_lift.choose_spec v).symm

/-- Every `ℂ`-linear map satisfying `∀ v, Y.mk (A v) = f (X.mk v)` equals `f.analyticRep`. -/
theorem Hom.analyticRep_unique {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y)
    {A : X.space →ₗ[ℂ] Y.space} (hA : ∀ v : X.space, Y.mk (A v) = f (X.mk v)) :
    A = f.analyticRep :=
  Hom.eq_of_mk_comp_eq fun v ↦ (hA v).trans (mk_analyticRep f v).symm

/-- The analytic representation carries `X.lattice` into `Y.lattice`. -/
theorem analyticRep_mem_lattice {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y)
    {v : X.space} (hv : v ∈ X.lattice) : f.analyticRep v ∈ Y.lattice := by
  rw [← Y.mk_eq_zero, mk_analyticRep, X.mk_eq_zero.mpr hv, map_zero]

/-- The analytic representation `Hom.analyticRep` is injective. -/
theorem analyticRep_injective (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Injective (Hom.analyticRep (X := X) (Y := Y)) := fun _ _ h ↦
  Hom.ext_mk fun v ↦ by rw [← mk_analyticRep, ← mk_analyticRep, h]

@[simp, grind =] theorem analyticRep_ofAnalytic {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (A : X.space →ₗ[ℂ] Y.space) (hA : ∀ v ∈ X.lattice, A v ∈ Y.lattice) :
    (Hom.ofAnalytic A hA).analyticRep = A :=
  ((Hom.ofAnalytic A hA).analyticRep_unique fun _ ↦ by simp).symm

@[simp, grind =] theorem ofAnalytic_analyticRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : Hom.ofAnalytic f.analyticRep (fun _ hv ↦ analyticRep_mem_lattice f hv) = f :=
  analyticRep_injective X Y (analyticRep_ofAnalytic _ _)

@[simp, grind =] theorem analyticRep_id (X : ComplexTorus.{u}) :
    (Hom.id X).analyticRep = LinearMap.id :=
  ((Hom.id X).analyticRep_unique fun _ ↦ by simp).symm

@[simp, grind =] theorem analyticRep_comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).analyticRep = g.analyticRep.comp f.analyticRep :=
  ((g.comp f).analyticRep_unique fun _ ↦ by simp).symm

/-- Additive commutative group structure on the subtype of `ℂ`-linear maps preserving lattices. -/
instance instAddCommGroupLatticePreserving (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    AddCommGroup { A : X.space →ₗ[ℂ] Y.space // ∀ v ∈ X.lattice, A v ∈ Y.lattice } :=
  let S : AddSubgroup (X.space →ₗ[ℂ] Y.space) :=
    { carrier := { A | ∀ v ∈ X.lattice, A v ∈ Y.lattice }
      zero_mem' := fun _ _ ↦ Y.lattice.zero_mem
      add_mem' := fun hA hB v hv ↦ Y.lattice.add_mem (hA v hv) (hB v hv)
      neg_mem' := fun hA v hv ↦ Y.lattice.neg_mem (hA v hv) }
  inferInstanceAs (AddCommGroup S)

/-- The canonical additive equivalence `Hom(X, Y) ≃+ { A : V_X →ₗ[ℂ] V_Y // A(Λ_X) ⊆ Λ_Y }`
(Birkenhake–Lange, Proposition 1.2.1). -/
@[expose] def analyticRepEquiv (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    X.Hom Y ≃+ { A : X.space →ₗ[ℂ] Y.space // ∀ v ∈ X.lattice, A v ∈ Y.lattice } where
  toFun f := ⟨f.analyticRep, fun _ hv ↦ analyticRep_mem_lattice f hv⟩
  invFun A := Hom.ofAnalytic A.val A.property
  left_inv := ofAnalytic_analyticRep
  right_inv A := Subtype.ext (analyticRep_ofAnalytic A.val A.property)
  map_add' f g := Subtype.ext (map_add Hom.analyticRep f g)

@[simp, grind =] theorem coe_analyticRepEquiv_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : (analyticRepEquiv X Y f : X.space →ₗ[ℂ] Y.space) = f.analyticRep := rfl

@[simp, grind =] theorem analyticRepEquiv_symm_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (A : { A : X.space →ₗ[ℂ] Y.space // ∀ v ∈ X.lattice, A v ∈ Y.lattice }) :
    (analyticRepEquiv X Y).symm A = Hom.ofAnalytic A.val A.property := rfl

/-- The analytic representation as an injective ring homomorphism
`X.End →+* Module.End ℂ X.space`. -/
@[expose] def analyticEndRingHom (X : ComplexTorus.{u}) : X.End →+* Module.End ℂ X.space where
  toFun f := f.analyticRep
  map_one' := analyticRep_id X
  map_mul' := analyticRep_comp
  map_zero' := map_zero Hom.analyticRep
  map_add' := map_add Hom.analyticRep

@[simp, grind =] theorem analyticEndRingHom_apply {X : ComplexTorus.{u}} (f : X.End) :
    analyticEndRingHom X f = f.analyticRep := rfl

theorem analyticEndRingHom_injective (X : ComplexTorus.{u}) : Injective (analyticEndRingHom X) :=
  analyticRep_injective X X

/-! #### Integral representation and Shimizu's rank bound -/

/-- The **integral representation** `ρ_r : X.Hom Y →+ (X.lattice →ₗ[ℤ] Y.lattice)`, restricting
`f.analyticRep` to the period lattices. -/
@[expose] def Hom.integralRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} :
    X.Hom Y →+ (X.lattice →ₗ[ℤ] Y.lattice) where
  toFun f :=
    { toFun x := ⟨f.analyticRep x.val, analyticRep_mem_lattice f x.property⟩
      map_add' x y := Subtype.ext (map_add f.analyticRep x.val y.val)
      map_smul' n x := Subtype.ext (map_zsmul f.analyticRep n x.val) }
  map_zero' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem coe_integralRep_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) (x : X.lattice) : (f.integralRep x : Y.space) = f.analyticRep x := rfl

@[simp, grind =] theorem integralRep_id (X : ComplexTorus.{u}) :
    (Hom.id X).integralRep = LinearMap.id := LinearMap.ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem integralRep_comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).integralRep = g.integralRep.comp f.integralRep :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The integral representation as an injective ring homomorphism
`X.End →+* Module.End ℤ X.lattice`. -/
@[expose] def integralEndRingHom (X : ComplexTorus.{u}) : X.End →+* Module.End ℤ X.lattice where
  toFun f := f.integralRep
  map_one' := integralRep_id X
  map_mul' := integralRep_comp
  map_zero' := map_zero Hom.integralRep
  map_add' := map_add Hom.integralRep

@[simp, grind =] theorem integralEndRingHom_apply {X : ComplexTorus.{u}} (f : X.End) :
    integralEndRingHom X f = f.integralRep := rfl

/-- The integral representation `Hom.integralRep` is injective because `X.lattice` spans `X.space`
over `ℝ`. -/
theorem integralRep_injective (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Injective (Hom.integralRep (X := X) (Y := Y)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hker : (X.lattice : Set X.space) ⊆ LinearMap.ker (f.analyticRep.restrictScalars ℝ) :=
    fun v hv ↦ by simpa using congrArg Subtype.val (LinearMap.congr_fun hf ⟨v, hv⟩)
  have htop : (⊤ : Submodule ℝ X.space) ≤ LinearMap.ker (f.analyticRep.restrictScalars ℝ) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := X.lattice)]
    exact Submodule.span_le.mpr hker
  exact analyticRep_injective X Y
    ((LinearMap.ext fun v ↦ htop Submodule.mem_top).trans (map_zero Hom.analyticRep).symm)

theorem integralEndRingHom_injective (X : ComplexTorus.{u}) : Injective (integralEndRingHom X) :=
  integralRep_injective X X

/-- `X.Hom Y` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteHom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Module.Finite ℤ (X.Hom Y) :=
  Module.Finite.of_injective (Hom.integralRep (X := X) (Y := Y)).toIntLinearMap
    (integralRep_injective X Y)

/-- `X.Hom Y` is a free `ℤ`-module. -/
instance instModuleFreeHom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Module.Free ℤ (X.Hom Y) :=
  Module.Free.of_equiv
    (LinearEquiv.ofInjective (Hom.integralRep (X := X) (Y := Y)).toIntLinearMap
      (integralRep_injective X Y)).symm

/-- The period lattice of a complex torus spans the ambient space over `ℂ`. -/
theorem span_complex_lattice (X : ComplexTorus.{u}) :
    Submodule.span ℂ (X.lattice : Set X.space) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have htop : v ∈ (⊤ : Submodule ℝ X.space) := Submodule.mem_top
  rw [← IsZLattice.span_top (K := ℝ) (L := X.lattice)] at htop
  exact Submodule.span_le (p := (Submodule.span ℂ (X.lattice : Set X.space)).restrictScalars ℝ).mpr
    (Submodule.subset_span (R := ℂ)) htop

/-- Every complex torus `X` admits a `ℂ`-basis of `X.space` indexed by `Fin X.dim` whose vectors
belong to `X.lattice`. -/
theorem exists_complexBasis_mem_lattice (X : ComplexTorus.{u}) :
    ∃ b : Module.Basis (Fin X.dim) ℂ X.space, ∀ i, b i ∈ X.lattice := by
  obtain ⟨t, ht_sub, hspan, hli⟩ := exists_linearIndependent ℂ (X.lattice : Set X.space)
  rw [X.span_complex_lattice] at hspan
  let b₀ : Module.Basis t ℂ X.space :=
    Module.Basis.mk hli (by simpa [Subtype.range_coe] using hspan.ge)
  let _ : Fintype t := FiniteDimensional.fintypeBasisIndex b₀
  have hcard : Fintype.card t = X.dim := (Module.finrank_eq_card_basis b₀).symm
  refine ⟨b₀.reindex (Fintype.equivFinOfCardEq hcard), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact ht_sub ((Fintype.equivFinOfCardEq hcard).symm i).property

/-- A chosen `ℂ`-basis of `X.space` indexed by `Fin X.dim` consisting of vectors in `X.lattice`. -/
@[expose] def latticeComplexBasis (X : ComplexTorus.{u}) : Module.Basis (Fin X.dim) ℂ X.space :=
  X.exists_complexBasis_mem_lattice.choose

/-- Every basis vector of `X.latticeComplexBasis` belongs to `X.lattice`. -/
theorem latticeComplexBasis_mem (X : ComplexTorus.{u}) (i : Fin X.dim) :
    X.latticeComplexBasis i ∈ X.lattice :=
  X.exists_complexBasis_mem_lattice.choose_spec i

/-- **Shimizu's rank bound**: for any complex tori `X` and `Y`,
`finrank ℤ (X.Hom Y) ≤ 2 * X.dim * Y.dim`. -/
theorem finrank_hom_le (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Module.finrank ℤ (X.Hom Y) ≤ 2 * X.dim * Y.dim := by
  let b := X.latticeComplexBasis
  let evalMap : X.Hom Y →ₗ[ℤ] (Fin X.dim → Y.lattice) :=
    { toFun f i := f.integralRep ⟨b i, X.latticeComplexBasis_mem i⟩
      map_add' _ _ := funext fun _ ↦ by simp
      map_smul' _ _ := funext fun _ ↦ by simp }
  have hinj : Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hA0 : f.analyticRep = 0 := b.ext fun i ↦ by
      simpa [evalMap] using congrArg (fun u : Fin X.dim → Y.lattice ↦ (u i : Y.space)) hf
    exact analyticRep_injective X Y (hA0.trans (map_zero Hom.analyticRep).symm)
  calc Module.finrank ℤ (X.Hom Y)
      ≤ Module.finrank ℤ (Fin X.dim → Y.lattice) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = X.dim * Module.finrank ℤ Y.lattice := by simp [Module.finrank_pi_fintype]
    _ = 2 * X.dim * Y.dim := by rw [Y.finrank_lattice]; ring

/-- **Shimizu's endomorphism rank bound**: `finrank ℤ X.End ≤ 2 * X.dim ^ 2`. -/
theorem finrank_end_le (X : ComplexTorus.{u}) : Module.finrank ℤ X.End ≤ 2 * X.dim ^ 2 := by
  simpa [sq, mul_assoc] using finrank_hom_le X X

/-! #### Rational homomorphisms, endomorphism algebras, and scalar extensions -/

/-- Rational normed space structure on `X.space`, induced by restriction of scalars from `ℂ`. -/
instance instNormedSpaceRatSpace (X : ComplexTorus.{u}) : NormedSpace ℚ X.space :=
  NormedSpace.restrictScalars ℚ ℂ X.space

/-- The `ℚ`-vector space `Hom_ℚ(X, Y) = ℚ ⊗[ℤ] Hom(X, Y)` of rational homomorphisms. -/
abbrev RatHom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : Type (max u v) :=
  ℚ ⊗[ℤ] X.Hom Y

/-- The finite-dimensional `ℚ`-algebra `End_ℚ(X) = ℚ ⊗[ℤ] End(X)` of rational endomorphisms. -/
abbrev RatEnd (X : ComplexTorus.{u}) : Type u := ℚ ⊗[ℤ] X.End

/-- `X.RatHom Y` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalRatHom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    FiniteDimensional ℚ (X.RatHom Y) :=
  Module.Finite.of_basis ((Module.Free.chooseBasis ℤ (X.Hom Y)).baseChange ℚ)

/-- The `ℚ`-dimension of `X.RatHom Y` equals the `ℤ`-rank of `X.Hom Y`. -/
theorem finrank_ratHom (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Module.finrank ℚ (X.RatHom Y) = Module.finrank ℤ (X.Hom Y) := by
  let b := Module.Free.chooseBasis ℤ (X.Hom Y)
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (b.baseChange ℚ)]

/-- The `ℚ`-dimension of `X.RatEnd` equals the `ℤ`-rank of `X.End`. -/
theorem finrank_ratEnd (X : ComplexTorus.{u}) :
    Module.finrank ℚ X.RatEnd = Module.finrank ℤ X.End := finrank_ratHom X X

/-- The canonical additive embedding `f ↦ 1 ⊗ₜ f` of `X.Hom Y` into `X.RatHom Y`. -/
@[expose] def toRatHom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} : X.Hom Y →+ X.RatHom Y :=
  (TensorProduct.mk ℤ ℚ (X.Hom Y) 1).toAddMonoidHom

@[simp, grind =] theorem toRatHom_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : toRatHom f = (1 : ℚ) ⊗ₜ[ℤ] f := rfl

/-- The canonical ring homomorphism `f ↦ 1 ⊗ₜ f` from `X.End` into `X.RatEnd`. -/
@[expose] def toRatEnd (X : ComplexTorus.{u}) : X.End →+* X.RatEnd :=
  (Algebra.TensorProduct.includeRight : X.End →ₐ[ℤ] X.RatEnd).toRingHom

@[simp, grind =] theorem toRatEnd_apply {X : ComplexTorus.{u}} (f : X.End) :
    toRatEnd X f = (1 : ℚ) ⊗ₜ[ℤ] f := rfl

/-- `toRatHom : X.Hom Y →+ X.RatHom Y` is injective because `X.Hom Y` is a free `ℤ`-module. -/
theorem toRatHom_injective (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Injective (toRatHom (X := X) (Y := Y)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let b := Module.Free.chooseBasis ℤ (X.Hom Y)
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  have hcoord : (b.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] f) i = (b.repr f i : ℚ) := by
    conv_lhs => rw [← b.linearCombination_repr f]
    simp [Finsupp.linearCombination_apply]
  have hzero : (b.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] f) i = 0 := by
    rw [← toRatHom_apply, hf, map_zero, zero_apply]
  simpa using Int.cast_eq_zero.mp (hcoord.symm.trans hzero)

/-- `toRatEnd X : X.End →+* X.RatEnd` is injective. -/
theorem toRatEnd_injective (X : ComplexTorus.{u}) : Injective (toRatEnd X) :=
  fun _ _ h ↦ toRatHom_injective X X h

/-- Clearing denominators in `X.RatHom Y`: every rational homomorphism has a positive integer
multiple in the image of `toRatHom`. -/
theorem exists_nat_smul_eq_toRatHom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (φ : X.RatHom Y) : ∃ (n : ℕ) (f : X.Hom Y), 0 < n ∧ (n : ℚ) • φ = toRatHom f := by
  induction φ using TensorProduct.inductionOn with
  | tmul q g =>
    refine ⟨q.den, q.num • g, q.den_pos, ?_⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
    rw [TensorProduct.smul_tmul', smul_eq_mul, hq, toRatHom_apply, ← TensorProduct.smul_tmul,
      zsmul_one]
  | add φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨n₁, f₁, hn₁, h₁⟩ := ih₁
    obtain ⟨n₂, f₂, hn₂, h₂⟩ := ih₂
    refine ⟨n₁ * n₂, n₂ • f₁ + n₁ • f₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    have t1 : ((n₁ * n₂ : ℕ) : ℚ) • φ₁ = toRatHom (n₂ • f₁) := by
      rw [Nat.cast_mul, mul_comm, mul_smul, h₁, map_nsmul, Nat.cast_smul_eq_nsmul]
    have t2 : ((n₁ * n₂ : ℕ) : ℚ) • φ₂ = toRatHom (n₁ • f₂) := by
      rw [Nat.cast_mul, mul_smul, h₂, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [smul_add, t1, t2, map_add]

/-- The rationalized analytic representation `X.RatHom Y →ₗ[ℚ] (X.space →ₗ[ℂ] Y.space)`. -/
@[expose] def ratAnalyticRep (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    X.RatHom Y →ₗ[ℚ] (X.space →ₗ[ℂ] Y.space) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun q := q • (Hom.analyticRep (X := X) (Y := Y)).toIntLinearMap
      map_add' _ _ := by ext _ _; simp [add_smul]
      map_smul' _ _ := by ext _ _; simp [mul_smul] }

@[simp, grind =] theorem ratAnalyticRep_tmul {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (q : ℚ) (f : X.Hom Y) : ratAnalyticRep X Y (q ⊗ₜ[ℤ] f) = q • f.analyticRep := rfl

@[grind =] theorem ratAnalyticRep_toRatHom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : ratAnalyticRep X Y (toRatHom f) = f.analyticRep := by simp [toRatHom_apply]

/-- The rationalized analytic representation `ratAnalyticRep X Y` is injective. -/
theorem ratAnalyticRep_injective (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Injective (ratAnalyticRep X Y) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  obtain ⟨n, f, hn, hnf⟩ := exists_nat_smul_eq_toRatHom φ
  have hfA : f.analyticRep = 0 := by rw [← ratAnalyticRep_toRatHom, ← hnf, map_smul, hφ, smul_zero]
  have hf0 : f = 0 := analyticRep_injective X Y (hfA.trans (map_zero Hom.analyticRep).symm)
  exact (smul_eq_zero.mp (by rw [hnf, hf0, map_zero] : (n : ℚ) • φ = 0)).resolve_left
    (Nat.cast_ne_zero.mpr hn.ne')

/-- The rationalized analytic representation as an injective `ℚ`-algebra homomorphism
`X.RatEnd →ₐ[ℚ] Module.End ℂ X.space`. -/
@[expose] def ratEndAnalyticAlgHom (X : ComplexTorus.{u}) : X.RatEnd →ₐ[ℚ] Module.End ℂ X.space :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (Module.End ℂ X.space))
    (analyticEndRingHom X).toIntAlgHom fun q f ↦ by
      rw [Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_left q ((analyticEndRingHom X).toIntAlgHom f)

@[simp, grind =] theorem ratEndAnalyticAlgHom_tmul {X : ComplexTorus.{u}} (q : ℚ) (f : X.End) :
    ratEndAnalyticAlgHom X (q ⊗ₜ[ℤ] f) = q • f.analyticRep := by
  rw [ratEndAnalyticAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    RingHom.toIntAlgHom_apply, analyticEndRingHom_apply, Algebra.smul_def]

theorem ratEndAnalyticAlgHom_eq_ratAnalyticRep (X : ComplexTorus.{u}) (φ : X.RatEnd) :
    ratEndAnalyticAlgHom X φ = ratAnalyticRep X X φ := by
  induction φ using TensorProduct.inductionOn with
  | tmul q f => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]

@[grind =] theorem ratEndAnalyticAlgHom_toRatEnd {X : ComplexTorus.{u}} (f : X.End) :
    ratEndAnalyticAlgHom X (toRatEnd X f) = f.analyticRep := by simp [toRatEnd_apply]

/-- `ratEndAnalyticAlgHom X` is injective. -/
theorem ratEndAnalyticAlgHom_injective (X : ComplexTorus.{u}) :
    Injective (ratEndAnalyticAlgHom X) := fun _ _ h ↦ ratAnalyticRep_injective X X <| by
  rwa [← ratEndAnalyticAlgHom_eq_ratAnalyticRep, ← ratEndAnalyticAlgHom_eq_ratAnalyticRep]

/-- The `ℝ`-scalar extension `ℝ ⊗[ℚ] X.RatHom Y →ₗ[ℝ] (X.space →ₗ[ℂ] Y.space)` of the rational
analytic representation. -/
@[expose] def realRatAnalyticRep (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    ℝ ⊗[ℚ] X.RatHom Y →ₗ[ℝ] (X.space →ₗ[ℂ] Y.space) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun r :=
        { toFun φ := r • ratAnalyticRep X Y φ
          map_add' _ _ := by simp [smul_add]
          map_smul' q _ := by simp [smul_comm r q] }
      map_add' _ _ := by ext _ _; simp [add_smul]
      map_smul' _ _ := by ext _ _; simp [mul_smul] }

@[simp, grind =] theorem realRatAnalyticRep_tmul {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (r : ℝ) (φ : X.RatHom Y) :
    realRatAnalyticRep X Y (r ⊗ₜ[ℚ] φ) = r • ratAnalyticRep X Y φ := rfl

/-- `realRatAnalyticRep X Y` is injective: evaluating on a `ℂ`-basis of `X.space` in `X.lattice`
and expanding in a `ℤ`-basis of `Y.lattice` embeds `X.RatHom Y` over `ℚ` and base-changes to `ℝ`. -/
theorem realRatAnalyticRep_injective (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Injective (realRatAnalyticRep X Y) := by
  classical
  let bC := X.latticeComplexBasis
  let bZ := Module.Free.chooseBasis ℤ Y.lattice
  let bR := bZ.ofZLatticeBasis ℝ Y.lattice
  let idx := Fin X.dim × Module.Free.ChooseBasisIndex ℤ Y.lattice
  let U₀ : X.Hom Y →ₗ[ℤ] (idx → ℚ) :=
    { toFun f p := (bZ.repr (f.integralRep ⟨bC p.1, X.latticeComplexBasis_mem p.1⟩) p.2 : ℚ)
      map_add' _ _ := funext fun _ ↦ by simp
      map_smul' _ _ := funext fun _ ↦ by simp }
  let U : X.RatHom Y →ₗ[ℚ] (idx → ℚ) := TensorProduct.AlgebraTensorModule.lift
    { toFun q := q • U₀
      map_add' _ _ := by ext _ _; simp [add_smul]
      map_smul' _ _ := by ext _ _; simp [mul_smul] }
  have hU_inj : Injective U := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    obtain ⟨n, f, hn, hnf⟩ := exists_nat_smul_eq_toRatHom φ
    have hUf : U (toRatHom f) = 0 := by rw [← hnf, map_smul, hφ, smul_zero]
    have hfA : f.analyticRep = 0 := bC.ext fun i ↦ by
      have hy0 : f.integralRep ⟨bC i, X.latticeComplexBasis_mem i⟩ = 0 :=
        bZ.repr.injective (Finsupp.ext fun j ↦ by
          simpa [U, U₀, toRatHom_apply] using congrFun hUf (i, j))
      simpa using congrArg Subtype.val hy0
    have hf0 : f = 0 := analyticRep_injective X Y (hfA.trans (map_zero Hom.analyticRep).symm)
    exact (smul_eq_zero.mp (by rw [hnf, hf0, map_zero] : (n : ℚ) • φ = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨L, hLU⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU_inj)
  let UR : (X.space →ₗ[ℂ] Y.space) →ₗ[ℝ] (idx → ℝ) :=
    { toFun A p := bR.repr (A (bC p.1)) p.2
      map_add' _ _ := funext fun _ ↦ by simp
      map_smul' _ _ := funext fun _ ↦ by simp }
  let ψ : ℝ ⊗[ℚ] (idx → ℚ) →ₗ[ℝ] (idx → ℝ) := TensorProduct.AlgebraTensorModule.lift
    { toFun r :=
        { toFun h p := r * (h p : ℝ)
          map_add' _ _ := funext fun _ ↦ by simp [mul_add]
          map_smul' q h := funext fun p ↦ by
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
            change r * ((q : ℝ) * (h p : ℝ)) = (q : ℝ) * (r * (h p : ℝ)); ring }
      map_add' _ _ := by ext _ _; simp [add_mul]
      map_smul' _ _ := by ext _ _; simp [mul_assoc] }
  have hψ_inj : Injective ψ := by
    let ψ_inv : (idx → ℝ) → (ℝ ⊗[ℚ] (idx → ℚ)) := fun g ↦ ∑ p : idx, g p ⊗ₜ[ℚ] Pi.single p 1
    refine LeftInverse.injective (g := ψ_inv) fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul r h =>
      have hh : (∑ p : idx, h p • Pi.single p (1 : ℚ)) = h := funext fun p ↦ by
        simp [Pi.single_apply]
      calc ψ_inv (ψ (r ⊗ₜ[ℚ] h))
          = ∑ p : idx, (r * (h p : ℝ)) ⊗ₜ[ℚ] Pi.single p (1 : ℚ) := rfl
        _ = ∑ p : idx, r ⊗ₜ[ℚ] (h p • Pi.single p (1 : ℚ)) :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [show r * (h p : ℝ) = h p • r by rw [Rat.smul_def, mul_comm],
                TensorProduct.smul_tmul]
        _ = r ⊗ₜ[ℚ] h := by rw [← TensorProduct.tmul_sum r Finset.univ _, hh]
    | add x y ihx ihy =>
      simp only [map_add, ψ_inv, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ihx ihy
  have hcomm : UR.comp (realRatAnalyticRep X Y) = ψ.comp (U.baseChange ℝ) := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul r φ =>
      induction φ using TensorProduct.inductionOn with
      | tmul q f =>
        ext p
        simp only [LinearMap.coe_comp, Function.comp_apply, realRatAnalyticRep_tmul,
          ratAnalyticRep_tmul, LinearMap.baseChange_tmul, UR, ψ, U, U₀,
          TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
        have hsmul : r • q • f.analyticRep (bC p.1) =
            (r * (q : ℝ)) • f.analyticRep (bC p.1) := by
          rw [← algebraMap_smul ℝ q (f.analyticRep (bC p.1)), smul_smul]; rfl
        have hrepr := bZ.ofZLatticeBasis_repr_apply ℝ Y.lattice
          (f.integralRep ⟨bC p.1, X.latticeComplexBasis_mem p.1⟩) p.2
        have hval : f.analyticRep (bC p.1) =
            ((f.integralRep ⟨bC p.1, X.latticeComplexBasis_mem p.1⟩ : Y.lattice) : Y.space) :=
          rfl
        change bR.repr (r • q • f.analyticRep (bC p.1)) p.2 =
          r * ((q * (bZ.repr (f.integralRep ⟨bC p.1, X.latticeComplexBasis_mem p.1⟩) p.2 :
            ℚ) : ℚ) : ℝ)
        rw [hsmul, map_smul, smul_apply, smul_eq_mul, hval, hrepr]; push_cast; ring
      | add x y ihx ihy =>
        ext p; simp only [TensorProduct.tmul_add, map_add, Pi.add_apply]
        exact congrArg₂ (· + ·) (congrFun ihx p) (congrFun ihy p)
    | add x y ihx ihy =>
      ext p; simp only [map_add, Pi.add_apply]
      exact congrArg₂ (· + ·) (congrFun ihx p) (congrFun ihy p)
  have hbase_inj : Injective (U.baseChange ℝ) := by
    have hid : (L.baseChange ℝ).comp (U.baseChange ℝ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hLU, LinearMap.baseChange_id]
    exact LeftInverse.injective fun z ↦ LinearMap.congr_fun hid z
  exact Injective.of_comp (f := UR)
    (by rw [← LinearMap.coe_comp, hcomm]; exact hψ_inj.comp hbase_inj)

/-- `ℚ`-algebra structure on `RestrictScalars ℝ ℂ (Module.End ℂ X.space)` by restriction from
`ℝ`. -/
instance instAlgebraRatRestrictScalarsEnd (X : ComplexTorus.{u}) :
    Algebra ℚ (RestrictScalars ℝ ℂ (Module.End ℂ X.space)) :=
  Algebra.restrictScalars ℚ ℝ (RestrictScalars ℝ ℂ (Module.End ℂ X.space))

/-- Scalar tower `ℚ → ℝ → RestrictScalars ℝ ℂ (Module.End ℂ X.space)`. -/
instance instIsScalarTowerRatRealRestrictScalarsEnd (X : ComplexTorus.{u}) :
    IsScalarTower ℚ ℝ (RestrictScalars ℝ ℂ (Module.End ℂ X.space)) :=
  IsScalarTower.restrictScalars ℚ ℝ (RestrictScalars ℝ ℂ (Module.End ℂ X.space))

/-- The `ℝ`-scalar extension `ℝ ⊗[ℚ] X.RatEnd →ₐ[ℝ] RestrictScalars ℝ ℂ (Module.End ℂ X.space)`
of the rational analytic endomorphism representation. -/
@[expose] def realEndAnalyticAlgHom (X : ComplexTorus.{u}) :
    ℝ ⊗[ℚ] X.RatEnd →ₐ[ℝ] RestrictScalars ℝ ℂ (Module.End ℂ X.space) :=
  let e := (RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space)).symm
  let ιQ : X.RatEnd →ₐ[ℚ] RestrictScalars ℝ ℂ (Module.End ℂ X.space) :=
    { toFun φ := e (ratEndAnalyticAlgHom X φ)
      map_one' := by simp [e]
      map_mul' _ _ := by simp [e]
      map_zero' := by simp [e]
      map_add' _ _ := by simp [e]
      commutes' q := by
        apply (RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space)).injective
        rw [RingEquiv.apply_symm_apply, AlgHom.commutes]
        exact LinearMap.ext fun v ↦ by
          change (algebraMap ℚ ℂ q) • v = (algebraMap ℝ ℂ (algebraMap ℚ ℝ q)) • v; simp }
  Algebra.TensorProduct.lift (Algebra.ofId ℝ (RestrictScalars ℝ ℂ (Module.End ℂ X.space))) ιQ
    fun r z ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left r (ιQ z)

@[simp, grind =] theorem realEndAnalyticAlgHom_tmul {X : ComplexTorus.{u}} (r : ℝ)
    (φ : X.RatEnd) :
    RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space)
      (realEndAnalyticAlgHom X (r ⊗ₜ[ℚ] φ)) = r • ratEndAnalyticAlgHom X φ := by
  rw [realEndAnalyticAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_mul,
    RestrictScalars.ringEquiv_algebraMap]
  change algebraMap ℝ (Module.End ℂ X.space) r *
      (RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space))
        ((RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space)).symm (ratEndAnalyticAlgHom X φ)) =
    r • ratEndAnalyticAlgHom X φ
  rw [RingEquiv.apply_symm_apply, Algebra.smul_def]

/-- `realEndAnalyticAlgHom X` is injective. -/
theorem realEndAnalyticAlgHom_injective (X : ComplexTorus.{u}) :
    Injective (realEndAnalyticAlgHom X) := by
  intro z₁ z₂ hz
  apply realRatAnalyticRep_injective X X
  have hval : ∀ z : ℝ ⊗[ℚ] X.RatEnd,
      RestrictScalars.ringEquiv ℝ ℂ (Module.End ℂ X.space) (realEndAnalyticAlgHom X z) =
        realRatAnalyticRep X X z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r φ =>
      rw [realEndAnalyticAlgHom_tmul, realRatAnalyticRep_tmul,
        ratEndAnalyticAlgHom_eq_ratAnalyticRep]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  rw [← hval z₁, ← hval z₂, hz]

/-- Bilinear `ℤ`-linear composition `Y.Hom Z →ₗ[ℤ] X.Hom Y →ₗ[ℤ] X.Hom Z`. -/
@[expose]
def Hom.compBilinear (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) (Z : ComplexTorus.{w}) :
    Y.Hom Z →ₗ[ℤ] X.Hom Y →ₗ[ℤ] X.Hom Z :=
  LinearMap.mk₂ ℤ Hom.comp Hom.add_comp (fun _ _ _ ↦ Hom.ext fun _ ↦ rfl) Hom.comp_add
    (fun n g f ↦ Hom.ext fun x ↦ map_zsmul g n (f x))

/-- Bilinear `ℚ`-linear composition `Y.RatHom Z →ₗ[ℚ] X.RatHom Y →ₗ[ℚ] X.RatHom Z`. -/
@[expose] def RatHom.comp (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) (Z : ComplexTorus.{w}) :
    Y.RatHom Z →ₗ[ℚ] X.RatHom Y →ₗ[ℚ] X.RatHom Z :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun q₁ := q₁ •
        { toFun g := (Hom.compBilinear X Y Z g).baseChange ℚ
          map_add' g₁ g₂ := LinearMap.ext fun φ ↦ by
            induction φ using TensorProduct.inductionOn with
            | tmul q₂ f => simp [Hom.compBilinear]
            | add x y ihx ihy =>
              simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢
              rw [ihx, ihy]
          map_smul' n g := LinearMap.ext fun φ ↦ by
            induction φ using TensorProduct.inductionOn with
            | tmul q₂ f => simp [Hom.compBilinear]
            | add x y ihx ihy =>
              simp only [map_add, RingHom.id_apply, LinearMap.smul_apply] at ihx ihy ⊢
              rw [ihx, ihy] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_smul] }

@[simp, grind =] theorem RatHom.comp_tmul {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (q₁ q₂ : ℚ) (g : Y.Hom Z) (f : X.Hom Y) :
    RatHom.comp X Y Z (q₁ ⊗ₜ[ℤ] g) (q₂ ⊗ₜ[ℤ] f) = (q₁ * q₂) ⊗ₜ[ℤ] g.comp f := by
  simp [RatHom.comp, Hom.compBilinear, TensorProduct.smul_tmul']

@[grind =] theorem RatHom.comp_toRatHom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (g : Y.Hom Z) (f : X.Hom Y) :
    RatHom.comp X Y Z (toRatHom g) (toRatHom f) = toRatHom (g.comp f) := by
  simp [toRatHom_apply]

@[simp, grind =] theorem ratAnalyticRep_comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (ψ : Y.RatHom Z) (φ : X.RatHom Y) :
    ratAnalyticRep X Z (RatHom.comp X Y Z ψ φ) =
      (ratAnalyticRep Y Z ψ).comp (ratAnalyticRep X Y φ) := by
  induction ψ using TensorProduct.inductionOn with
  | tmul q₁ g =>
    induction φ using TensorProduct.inductionOn with
    | tmul q₂ f => ext v; simp [mul_smul]
    | add x y ihx ihy => simp [map_add, ihx, ihy, LinearMap.comp_add]
  | add x y ihx ihy => simp [map_add, ihx, ihy, LinearMap.add_comp]

/-! #### Bundled isomorphisms of complex tori -/

/-- An **isomorphism of complex tori** `e : X.Iso Y` consists of mutually inverse holomorphic
group homomorphisms `hom : X.Hom Y` and `inv : Y.Hom X`. -/
structure Iso (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) where
  /-- The forward holomorphic homomorphism `X → Y`. -/
  hom : X.Hom Y
  /-- The inverse holomorphic homomorphism `Y → X`. -/
  inv : Y.Hom X
  /-- Left-inverse identity `inv ∘ hom = id_X`. -/
  inv_comp_hom : inv.comp hom = Hom.id X
  /-- Right-inverse identity `hom ∘ inv = id_Y`. -/
  hom_comp_inv : hom.comp inv = Hom.id Y

namespace Iso

attribute [simp, grind =] inv_comp_hom hom_comp_inv

@[ext] theorem ext {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {e₁ e₂ : X.Iso Y}
    (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  have hinv : e₁.inv = e₂.inv := by
    calc e₁.inv = e₁.inv.comp (e₂.hom.comp e₂.inv) := by rw [e₂.hom_comp_inv, Hom.comp_id]
      _ = (e₁.inv.comp e₁.hom).comp e₂.inv := by rw [← Hom.comp_assoc, h]
      _ = e₂.inv := by rw [e₁.inv_comp_hom, Hom.id_comp]
  cases e₁; cases e₂; congr

/-- Identity isomorphism of a complex torus. -/
@[expose]
def refl (X : ComplexTorus.{u}) : X.Iso X := ⟨Hom.id X, Hom.id X, Hom.id_comp _, Hom.id_comp _⟩

/-- Inverse of an isomorphism of complex tori. -/
@[expose] def symm {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) : Y.Iso X :=
  ⟨e.inv, e.hom, e.hom_comp_inv, e.inv_comp_hom⟩

/-- Composition of isomorphisms of complex tori. -/
@[expose] def trans {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {Z : ComplexTorus.{w}}
    (e₁ : X.Iso Y) (e₂ : Y.Iso Z) : X.Iso Z where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₂.inv, e₂.inv_comp_hom, Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₁.hom, e₁.hom_comp_inv, Hom.id_comp, e₂.hom_comp_inv]

@[simp, grind =] theorem refl_hom (X : ComplexTorus.{u}) : (Iso.refl X).hom = Hom.id X := rfl

@[simp, grind =] theorem symm_hom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    e.symm.hom = e.inv := rfl

@[simp, grind =] theorem symm_inv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    e.symm.inv = e.hom := rfl

@[simp, grind =] theorem trans_hom {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (e₁ : X.Iso Y) (e₂ : Y.Iso Z) :
    (e₁.trans e₂).hom = e₂.hom.comp e₁.hom := rfl

@[simp, grind =] theorem inv_hom_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y)
    (x : X) : e.inv (e.hom x) = x := DFunLike.congr_fun e.inv_comp_hom x

@[simp, grind =] theorem hom_inv_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y)
    (y : Y) : e.hom (e.inv y) = y := DFunLike.congr_fun e.hom_comp_inv y

/-- Construct an isomorphism of complex tori from a `ℂ`-linear equivalence
`e : X.space ≃ₗ[ℂ] Y.space` carrying `X.lattice` onto `Y.lattice`. -/
@[expose]
def ofAnalyticEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.space ≃ₗ[ℂ] Y.space)
    (h₁ : ∀ v ∈ X.lattice, e v ∈ Y.lattice) (h₂ : ∀ w ∈ Y.lattice, e.symm w ∈ X.lattice) :
    X.Iso Y where
  hom := Hom.ofAnalytic e.toLinearMap h₁
  inv := Hom.ofAnalytic e.symm.toLinearMap h₂
  inv_comp_hom := analyticRep_injective X X (by ext v; simp)
  hom_comp_inv := analyticRep_injective Y Y (by ext w; simp)

@[simp, grind =] theorem analyticRep_ofAnalyticEquiv_hom {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (e : X.space ≃ₗ[ℂ] Y.space) (h₁ : ∀ v ∈ X.lattice, e v ∈ Y.lattice)
    (h₂ : ∀ w ∈ Y.lattice, e.symm w ∈ X.lattice) :
    (ofAnalyticEquiv e h₁ h₂).hom.analyticRep = e.toLinearMap :=
  analyticRep_ofAnalytic e.toLinearMap h₁

/-- The `ℂ`-linear equivalence `X.space ≃ₗ[ℂ] Y.space` induced by an isomorphism `e : X.Iso Y`. -/
@[expose] def analyticLinearEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.space ≃ₗ[ℂ] Y.space :=
  LinearEquiv.ofLinearMap e.hom.analyticRep e.inv.analyticRep
    (by rw [← analyticRep_comp, e.hom_comp_inv, analyticRep_id])
    (by rw [← analyticRep_comp, e.inv_comp_hom, analyticRep_id])

@[simp, grind =] theorem analyticLinearEquiv_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (e : X.Iso Y) (v : X.space) : e.analyticLinearEquiv v = e.hom.analyticRep v := rfl

/-- The `ℤ`-linear equivalence `X.lattice ≃ₗ[ℤ] Y.lattice` induced by `e : X.Iso Y`. -/
@[expose] def latticeEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.lattice ≃ₗ[ℤ] Y.lattice :=
  LinearEquiv.ofLinearMap e.hom.integralRep e.inv.integralRep
    (by rw [← integralRep_comp, e.hom_comp_inv, integralRep_id])
    (by rw [← integralRep_comp, e.inv_comp_hom, integralRep_id])

@[simp, grind =] theorem latticeEquiv_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (e : X.Iso Y) (x : X.lattice) : e.latticeEquiv x = e.hom.integralRep x := rfl

/-- Isomorphic complex tori have the same dimension. -/
theorem dim_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) : X.dim = Y.dim :=
  e.analyticLinearEquiv.finrank_eq

/-- Additive equivalence `(X₁.Hom Y₁) ≃+ (X₂.Hom Y₂)` induced by isomorphisms. -/
@[expose] def homAddEquiv {X₁ : ComplexTorus.{u}} {X₂ : ComplexTorus.{v}} {Y₁ : ComplexTorus.{w}}
    {Y₂ : ComplexTorus.{z}} (eX : X₁.Iso X₂) (eY : Y₁.Iso Y₂) :
    (X₁.Hom Y₁) ≃+ (X₂.Hom Y₂) where
  toFun f := (eY.hom.comp f).comp eX.inv
  invFun g := (eY.inv.comp g).comp eX.hom
  left_inv _ := Hom.ext fun x ↦ by simp
  right_inv _ := Hom.ext fun x ↦ by simp
  map_add' _ _ := Hom.ext fun x ↦ by simp

/-- Ring isomorphism `X.End ≃+* Y.End` induced by conjugation along `e : X.Iso Y`. -/
@[expose] def endRingEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.End ≃+* Y.End :=
  { homAddEquiv e e with
    map_mul' f₁ f₂ := Hom.ext fun x ↦ by
      change (e.hom.comp (f₁.comp f₂)).comp e.inv x =
        ((e.hom.comp f₁).comp e.inv) (((e.hom.comp f₂).comp e.inv) x)
      simp }

/-- `ℚ`-algebra isomorphism `X.RatEnd ≃ₐ[ℚ] Y.RatEnd` induced by `e : X.Iso Y`. -/
@[expose] def ratEndAlgEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.RatEnd ≃ₐ[ℚ] Y.RatEnd :=
  Algebra.TensorProduct.congr AlgEquiv.refl e.endRingEquiv.toIntAlgEquiv

end Iso

end ComplexTorus

end PaperLib.AlgebraicGeometry
