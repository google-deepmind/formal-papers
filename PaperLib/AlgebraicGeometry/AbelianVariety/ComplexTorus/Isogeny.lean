/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.ZLattice.Prod.Basic

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Algebra.Module.ZLattice.Ker
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Rank

/-!
# Products, Complex Subtori, Isogenies, Simplicity, and Complex Multiplication

This module develops finite products and powers of complex tori (`zero`, `prod`, `finPi`, `pow`)
together with their additive and rational universal properties, complex subtori defined by
`IsSubtorusSubspace` (including kernel and image subtori `Hom.kerSubtorus`, `Hom.rangeSubtorus`),
isogenies (`Hom.IsIsogeny`), isogeny degrees and unique dual isogenies (`Hom.IsIsogeny.dual`),
simplicity (`IsSimple`) and the division-ring structure `IsSimple.divisionRingRatEnd`, and elliptic
curves and complex multiplication (`IsEllipticCurve`, `HasComplexMultiplication`) with concrete CM
(`τ = i`) and non-CM (`τ = 2^(1/3) i`) upper-half-plane witnesses.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.zero`, `PaperLib.AlgebraicGeometry.ComplexTorus.prod`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finPi`, `PaperLib.AlgebraicGeometry.ComplexTorus.pow`:
  zero torus, binary and finite indexed products, and powers with additive and rational universal
  properties.
- `PaperLib.AlgebraicGeometry.ComplexTorus.IsSubtorusSubspace`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.subtorus`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.kerSubtorus`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.rangeSubtorus`: complex subtori and kernel/image
  subtori.
- `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.IsIsogeny`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.isogenyDegree`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.IsIsogeny.dual`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.AreIsogenous`: isogenies, degrees, unique dual isogenies,
  and isogeny invariance of rational endomorphism algebras.
- `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple.divisionRingRatEnd`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsEllipticCurve`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasComplexMultiplication`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.ofUpperHalfPlane`: simplicity, elliptic curves, complex
  multiplication, and concrete CM / non-CM upper-half-plane witnesses.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped TensorProduct

universe u v w z

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! #### 1. Zero torus, binary products, finite indexed products, and powers -/

/-- The `0`-dimensional complex torus on `PUnit`. -/
@[expose] def zero : ComplexTorus.{u} where
  space := PUnit.{u + 1}
  lattice := ⊤
  isZLattice := ⟨Subsingleton.elim _ _⟩

@[simp, grind =] theorem dim_zero : (zero.{u}).dim = 0 :=
  have _ : Subsingleton (zero.{u}).space := inferInstanceAs (Subsingleton PUnit.{u + 1})
  Module.finrank_zero_of_subsingleton

/-- Binary product `X × Y` of two complex tori. -/
@[expose] def prod (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : ComplexTorus.{max u v} where
  space := X.space × Y.space
  lattice := X.lattice.prod Y.lattice

@[simp, grind =] theorem dim_prod (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (X.prod Y).dim = X.dim + Y.dim := by
  simp [dim_def, prod]

/-- First projection `(X.prod Y).Hom X`. -/
@[expose] def fst (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : (X.prod Y).Hom X :=
  Hom.ofAnalytic (LinearMap.fst ℂ X.space Y.space) fun _ hv ↦ hv.1

/-- Second projection `(X.prod Y).Hom Y`. -/
@[expose] def snd (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : (X.prod Y).Hom Y :=
  Hom.ofAnalytic (LinearMap.snd ℂ X.space Y.space) fun _ hv ↦ hv.2

/-- First coordinate inclusion `X.Hom (X.prod Y)`. -/
@[expose] def inl (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : X.Hom (X.prod Y) :=
  Hom.ofAnalytic (LinearMap.inl ℂ X.space Y.space) fun _ hv ↦ ⟨hv, Y.lattice.zero_mem⟩

/-- Second coordinate inclusion `Y.Hom (X.prod Y)`. -/
@[expose] def inr (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : Y.Hom (X.prod Y) :=
  Hom.ofAnalytic (LinearMap.inr ℂ X.space Y.space) fun _ hv ↦ ⟨X.lattice.zero_mem, hv⟩

@[simp, grind =] theorem analyticRep_fst (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (fst X Y).analyticRep = LinearMap.fst ℂ X.space Y.space := analyticRep_ofAnalytic _ _

@[simp, grind =] theorem analyticRep_snd (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (snd X Y).analyticRep = LinearMap.snd ℂ X.space Y.space := analyticRep_ofAnalytic _ _

@[simp, grind =] theorem analyticRep_inl (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (inl X Y).analyticRep = LinearMap.inl ℂ X.space Y.space := analyticRep_ofAnalytic _ _

@[simp, grind =] theorem analyticRep_inr (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (inr X Y).analyticRep = LinearMap.inr ℂ X.space Y.space := analyticRep_ofAnalytic _ _

@[simp, grind =] theorem fst_comp_inl (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (fst X Y).comp (inl X Y) = Hom.id X :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_fst, analyticRep_inl, analyticRep_id]
    rfl

@[simp, grind =] theorem fst_comp_inr (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (fst X Y).comp (inr X Y) = 0 :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_fst, analyticRep_inr, map_zero]
    rfl

@[simp, grind =] theorem snd_comp_inl (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (snd X Y).comp (inl X Y) = 0 :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_snd, analyticRep_inl, map_zero]
    rfl

@[simp, grind =] theorem snd_comp_inr (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    (snd X Y).comp (inr X Y) = Hom.id Y :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_snd, analyticRep_inr, analyticRep_id]
    rfl

@[simp, grind =] theorem inl_comp_fst_add_inr_comp_snd (X : ComplexTorus.{u})
    (Y : ComplexTorus.{v}) :
    (inl X Y).comp (fst X Y) + (inr X Y).comp (snd X Y) = Hom.id (X.prod Y) :=
  analyticRep_injective _ _ <| LinearMap.ext fun v ↦ by
    rw [map_add, LinearMap.add_apply, analyticRep_comp, analyticRep_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, analyticRep_inl, analyticRep_fst, analyticRep_inr, analyticRep_snd,
      analyticRep_id]
    change (v.1, (0 : Y.space)) + ((0 : X.space), v.2) = v
    exact Prod.ext (add_zero _) (zero_add _)

/-- Pairing of homomorphisms `Z → X` and `Z → Y` into `Z → X × Y`. -/
@[expose] def Hom.prodMk {Z : ComplexTorus.{w}} {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : Z.Hom X) (g : Z.Hom Y) : Z.Hom (X.prod Y) :=
  Hom.ofAnalytic (f.analyticRep.prod g.analyticRep)
    fun _ hv ↦ ⟨analyticRep_mem_lattice f hv, analyticRep_mem_lattice g hv⟩

@[simp, grind =] theorem analyticRep_prodMk {Z : ComplexTorus.{w}} {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (f : Z.Hom X) (g : Z.Hom Y) :
    (Hom.prodMk f g).analyticRep = f.analyticRep.prod g.analyticRep :=
  analyticRep_ofAnalytic _ _

/-- Copairing `(f, g) ↦ f ∘ fst + g ∘ snd` of homomorphisms out of `X.prod Y`. -/
@[expose] def Hom.coprod {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {Z : ComplexTorus.{w}}
    (f : X.Hom Z) (g : Y.Hom Z) : (X.prod Y).Hom Z :=
  f.comp (fst X Y) + g.comp (snd X Y)

/-- Product of two homomorphisms `f : X₁.Hom Y₁` and `g : X₂.Hom Y₂`. -/
@[expose] def Hom.prodMap {X₁ : ComplexTorus.{u}} {Y₁ : ComplexTorus.{v}} {X₂ : ComplexTorus.{w}}
    {Y₂ : ComplexTorus.{z}} (f : X₁.Hom Y₁) (g : X₂.Hom Y₂) :
    (X₁.prod X₂).Hom (Y₁.prod Y₂) :=
  Hom.prodMk (f.comp (fst X₁ X₂)) (g.comp (snd X₁ X₂))

@[simp, grind =] theorem fst_comp_prodMk {Z : ComplexTorus.{w}} {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (f : Z.Hom X) (g : Z.Hom Y) :
    (fst X Y).comp (Hom.prodMk f g) = f :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_fst, analyticRep_prodMk]
    rfl

@[simp, grind =] theorem snd_comp_prodMk {Z : ComplexTorus.{w}} {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (f : Z.Hom X) (g : Z.Hom Y) :
    (snd X Y).comp (Hom.prodMk f g) = g :=
  analyticRep_injective _ _ <| LinearMap.ext fun _ ↦ by
    rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_snd, analyticRep_prodMk]
    rfl

@[simp, grind =] theorem analyticRep_prodMap {X₁ : ComplexTorus.{u}} {Y₁ : ComplexTorus.{v}}
    {X₂ : ComplexTorus.{w}} {Y₂ : ComplexTorus.{z}} (f : X₁.Hom Y₁) (g : X₂.Hom Y₂) :
    (Hom.prodMap f g).analyticRep =
      (f.analyticRep.prodMap g.analyticRep : (X₁.prod X₂).space →ₗ[ℂ] (Y₁.prod Y₂).space) :=
  LinearMap.ext fun v ↦ by
    let v' : X₁.space × X₂.space := v
    rw [Hom.prodMap, analyticRep_prodMk]
    refine Prod.ext ?_ ?_
    · change (f.comp (fst X₁ X₂)).analyticRep v = f.analyticRep v'.1
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_fst]; rfl
    · change (g.comp (snd X₁ X₂)).analyticRep v = g.analyticRep v'.2
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_snd]; rfl

/-- Universal property `Z.Hom (X.prod Y) ≃+ Z.Hom X × Z.Hom Y`. -/
@[expose]
def homProdRightEquiv (Z : ComplexTorus.{w}) (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Z.Hom (X.prod Y) ≃+ (Z.Hom X × Z.Hom Y) where
  toFun h := ((fst X Y).comp h, (snd X Y).comp h)
  invFun fg := Hom.prodMk fg.1 fg.2
  left_inv h := analyticRep_injective _ _ <| LinearMap.ext fun v ↦ by
    let w : X.space × Y.space := h.analyticRep v
    rw [analyticRep_prodMk]
    refine Prod.ext ?_ ?_
    · change ((fst X Y).comp h).analyticRep v = w.1
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_fst]; rfl
    · change ((snd X Y).comp h).analyticRep v = w.2
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_snd]; rfl
  right_inv fg := Prod.ext (fst_comp_prodMk fg.1 fg.2) (snd_comp_prodMk fg.1 fg.2)
  map_add' _ _ := Prod.ext (Hom.comp_add _ _ _) (Hom.comp_add _ _ _)

/-- Universal property `(X.prod Y).Hom Z ≃+ X.Hom Z × Y.Hom Z`. -/
@[expose]
def homProdLeftEquiv (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) (Z : ComplexTorus.{w}) :
    (X.prod Y).Hom Z ≃+ (X.Hom Z × Y.Hom Z) where
  toFun h := (h.comp (inl X Y), h.comp (inr X Y))
  invFun fg := Hom.coprod fg.1 fg.2
  left_inv h := by
    change (h.comp (inl X Y)).comp (fst X Y) + (h.comp (inr X Y)).comp (snd X Y) = h
    rw [Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_add, inl_comp_fst_add_inr_comp_snd, Hom.comp_id]
  right_inv fg := Prod.ext
    (by simp [Hom.coprod, Hom.add_comp, Hom.comp_assoc])
    (by simp [Hom.coprod, Hom.add_comp, Hom.comp_assoc])
  map_add' _ _ := Prod.ext (Hom.add_comp _ _ _) (Hom.add_comp _ _ _)

/-- Rational universal property `Z.RatHom (X.prod Y) ≃ₗ[ℚ] Z.RatHom X × Z.RatHom Y`. -/
@[expose]
def ratHomProdRightEquiv (Z : ComplexTorus.{w}) (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) :
    Z.RatHom (X.prod Y) ≃ₗ[ℚ] (Z.RatHom X × Z.RatHom Y) :=
  ((homProdRightEquiv Z X Y).toIntLinearEquiv.baseChange ℤ ℚ (Z.Hom (X.prod Y))
    (Z.Hom X × Z.Hom Y)).trans (TensorProduct.prodRight ℤ ℚ ℚ (Z.Hom X) (Z.Hom Y))

/-- Rational universal property `(X.prod Y).RatHom Z ≃ₗ[ℚ] X.RatHom Z × Y.RatHom Z`. -/
@[expose]
def ratHomProdLeftEquiv (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) (Z : ComplexTorus.{w}) :
    (X.prod Y).RatHom Z ≃ₗ[ℚ] (X.RatHom Z × Y.RatHom Z) :=
  ((homProdLeftEquiv X Y Z).toIntLinearEquiv.baseChange ℤ ℚ ((X.prod Y).Hom Z)
    (X.Hom Z × Y.Hom Z)).trans (TensorProduct.prodRight ℤ ℚ ℚ (X.Hom Z) (Y.Hom Z))

theorem discreteTopology_pi_lattice {I : Type v} [Finite I] (X : I → ComplexTorus.{u}) :
    DiscreteTopology (Submodule.pi Set.univ fun i : I ↦ (X i).lattice) :=
  DiscreteTopology.of_continuous_injective
    (f := fun x : Submodule.pi Set.univ (fun i : I ↦ (X i).lattice) ↦
      fun i : I ↦ (⟨x.val i, x.property i trivial⟩ : (X i).lattice))
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _)
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

theorem isZLattice_pi_lattice {I : Type v} [Fintype I] (X : I → ComplexTorus.{u}) :
    let _ : DiscreteTopology (Submodule.pi Set.univ fun i : I ↦ (X i).lattice) :=
      discreteTopology_pi_lattice X
    IsZLattice ℝ (Submodule.pi Set.univ fun i : I ↦ (X i).lattice) := by
  let _ : DiscreteTopology (Submodule.pi Set.univ fun i : I ↦ (X i).lattice) :=
    discreteTopology_pi_lattice X
  refine ⟨?_⟩
  classical
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : I, Pi.single i (v i) := (Finset.univ_sum_single v).symm
  rw [hv]
  refine sum_mem fun i _ ↦ ?_
  have hvi : v i ∈ Submodule.span ℝ ((X i).lattice : Set (X i).space) := by
    rw [IsZLattice.span_top]; trivial
  have hmap : Submodule.map (LinearMap.single ℝ (fun j ↦ (X j).space) i)
      (Submodule.span ℝ ((X i).lattice : Set (X i).space)) ≤
      Submodule.span ℝ (Submodule.pi Set.univ (fun j : I ↦ (X j).lattice) : Set _) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨w, hw, rfl⟩ j -
    by_cases hj : j = i
    · subst hj; simpa using hw
    · simp [Pi.single_eq_of_ne hj]
  exact hmap (Submodule.mem_map_of_mem hvi)

/-- Finite indexed product `∏ i : I, X i` of complex tori (`prop:ag-complex-torus-isogeny`(a)). -/
@[expose]
def finPi {I : Type v} [Fintype I] (X : I → ComplexTorus.{u}) : ComplexTorus.{max u v} where
  space := ∀ i : I, (X i).space
  lattice := Submodule.pi Set.univ fun i : I ↦ (X i).lattice
  discreteTopology := discreteTopology_pi_lattice X
  isZLattice := isZLattice_pi_lattice X

@[simp, grind =] theorem dim_finPi {I : Type v} [Fintype I] (X : I → ComplexTorus.{u}) :
    (finPi X).dim = ∑ i : I, (X i).dim := by
  simpa [dim_def, finPi] using
    (Module.finrank_pi_fintype ℂ : Module.finrank ℂ (∀ i, (X i).space) = _)

/-- `i`-th coordinate projection `(finPi X).Hom (X i)`. -/
@[expose] def finPiProj {I : Type v} [Fintype I] (X : I → ComplexTorus.{u}) (i : I) :
    (finPi X).Hom (X i) :=
  Hom.ofAnalytic (LinearMap.proj i) fun _ hv ↦ hv i trivial

@[simp, grind =] theorem analyticRep_finPiProj {I : Type v} [Fintype I] (X : I → ComplexTorus.{u})
    (i : I) :
    (finPiProj X i).analyticRep = (LinearMap.proj i : (finPi X).space →ₗ[ℂ] (X i).space) :=
  analyticRep_ofAnalytic _ _

/-- `i`-th coordinate inclusion `(X i).Hom (finPi X)`. -/
@[expose]
def finPiSingle {I : Type v} [Fintype I] (X : I → ComplexTorus.{u}) [DecidableEq I] (i : I) :
    (X i).Hom (finPi X) :=
  Hom.ofAnalytic (LinearMap.single ℂ (fun j ↦ (X j).space) i) fun v hv j _ ↦ by
    change Pi.single (M := fun k ↦ (X k).space) i v j ∈ (X j).lattice
    by_cases hj : j = i
    · subst hj; simpa using hv
    · simp [Pi.single_eq_of_ne hj]

@[simp, grind =] theorem analyticRep_finPiSingle {I : Type v} [Fintype I]
    (X : I → ComplexTorus.{u}) [DecidableEq I] (i : I) :
    (finPiSingle X i).analyticRep =
      (LinearMap.single ℂ (fun j ↦ (X j).space) i : (X i).space →ₗ[ℂ] (finPi X).space) :=
  analyticRep_ofAnalytic _ _

/-- Indexed product of homomorphisms `f i : (X i).Hom (Y i)` as a homomorphism
`(finPi X).Hom (finPi Y)`. -/
@[expose]
def Hom.finPiMap {I : Type v} [Fintype I] {X : I → ComplexTorus.{u}} {Y : I → ComplexTorus.{w}}
    (f : ∀ i : I, (X i).Hom (Y i)) : (finPi X).Hom (finPi Y) :=
  Hom.ofAnalytic
    { toFun v i := (f i).analyticRep (v i)
      map_add' v w := funext fun i ↦ map_add (f i).analyticRep (v i) (w i)
      map_smul' c v := funext fun i ↦ map_smul (f i).analyticRep c (v i) }
    fun _ hv i _ ↦ analyticRep_mem_lattice (f i) (hv i trivial)

theorem analyticRep_finPiMap_apply {I : Type v} [Fintype I]
    {X : I → ComplexTorus.{u}} {Y : I → ComplexTorus.{w}} (f : ∀ i : I, (X i).Hom (Y i))
    (v : (finPi X).space) (i : I) :
    (Hom.finPiMap f).analyticRep v i = (f i).analyticRep (v i) := by
  have h : (Hom.finPiMap f).analyticRep =
      { toFun v i := (f i).analyticRep (v i)
        map_add' v w := funext fun i ↦ map_add (f i).analyticRep (v i) (w i)
        map_smul' c v := funext fun i ↦ map_smul (f i).analyticRep c (v i) } :=
    analyticRep_ofAnalytic _ _
  exact congrFun (α := I) (β := fun j ↦ (Y j).space) (LinearMap.congr_fun h v) i

/-- Universal property `Z.Hom (finPi X) ≃+ ∀ i, Z.Hom (X i)`. -/
@[expose] def homFinPiRightEquiv {I : Type v} [Fintype I] (Z : ComplexTorus.{w})
    (X : I → ComplexTorus.{u}) : Z.Hom (finPi X) ≃+ (∀ i : I, Z.Hom (X i)) where
  toFun h i := (finPiProj X i).comp h
  invFun f := Hom.ofAnalytic (LinearMap.pi fun i ↦ (f i).analyticRep)
    fun _ hv i _ ↦ analyticRep_mem_lattice (f i) hv
  left_inv h := Hom.ext_mk fun v ↦ by
    change (finPi X).mk (fun i ↦ ((finPiProj X i).comp h).analyticRep v) = h (Z.mk v)
    rw [← mk_analyticRep h v]
    exact congrArg (finPi X).mk <| funext fun i ↦ by
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_finPiProj]; rfl
  right_inv f := funext fun i ↦ Hom.ext_mk fun v ↦ mk_analyticRep (f i) v
  map_add' _ _ := funext fun _ ↦ Hom.comp_add _ _ _

/-- Universal property `(finPi X).Hom Z ≃+ ∀ i, (X i).Hom Z`. -/
@[expose] def homFinPiLeftEquiv {I : Type v} [Fintype I] (X : I → ComplexTorus.{u})
    (Z : ComplexTorus.{w}) : (finPi X).Hom Z ≃+ (∀ i : I, (X i).Hom Z) := by
  classical
  exact
    { toFun h i := h.comp (finPiSingle X i)
      invFun f := ∑ i : I, (f i).comp (finPiProj X i)
      left_inv h := analyticRep_injective _ _ <| LinearMap.ext fun v ↦ by
        let v' : ∀ i : I, (X i).space := v
        have hv : (∑ i : I, Pi.single (M := fun k ↦ (X k).space) i (v' i)) = v' :=
          Finset.univ_sum_single v'
        have hsum : (∑ i : I, h.analyticRep
            (Pi.single (M := fun k ↦ (X k).space) i (v' i))) = h.analyticRep v := by
          calc (∑ i : I, h.analyticRep (Pi.single (M := fun k ↦ (X k).space) i (v' i)))
              = h.analyticRep (∑ i : I, Pi.single (M := fun k ↦ (X k).space) i (v' i)) :=
                (map_sum _ _ _).symm
            _ = h.analyticRep v := congrArg h.analyticRep hv
        rw [map_sum, LinearMap.sum_apply]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
        rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_comp, LinearMap.comp_apply,
          analyticRep_finPiProj, analyticRep_finPiSingle]
        rfl
      right_inv f := funext fun j ↦ analyticRep_injective _ _ <| LinearMap.ext fun v ↦ by
        rw [analyticRep_comp, LinearMap.comp_apply, map_sum, LinearMap.sum_apply,
          Finset.sum_eq_single j]
        · rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_finPiProj,
            analyticRep_finPiSingle]
          change (f j).analyticRep (Pi.single (M := fun k ↦ (X k).space) j v j) =
            (f j).analyticRep v
          rw [Pi.single_eq_same]
        · intro i _ hij
          rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_finPiProj,
            analyticRep_finPiSingle]
          change (f i).analyticRep (Pi.single (M := fun k ↦ (X k).space) j v i) = 0
          rw [Pi.single_eq_of_ne hij, map_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      map_add' _ _ := funext fun _ ↦ Hom.add_comp _ _ _ }

/-- Rational universal property `Z.RatHom (finPi X) ≃ₗ[ℚ] ∀ i, Z.RatHom (X i)`. -/
@[expose] def ratHomFinPiRightEquiv {I : Type v} [Fintype I] (Z : ComplexTorus.{w})
    (X : I → ComplexTorus.{u}) : Z.RatHom (finPi X) ≃ₗ[ℚ] (∀ i : I, Z.RatHom (X i)) := by
  classical
  exact ((homFinPiRightEquiv Z X).toIntLinearEquiv.baseChange ℤ ℚ (Z.Hom (finPi X))
    (∀ i : I, Z.Hom (X i))).trans (TensorProduct.piRight ℤ ℚ ℚ fun i : I ↦ Z.Hom (X i))

/-- Rational universal property `(finPi X).RatHom Z ≃ₗ[ℚ] ∀ i, (X i).RatHom Z`. -/
@[expose] def ratHomFinPiLeftEquiv {I : Type v} [Fintype I] (X : I → ComplexTorus.{u})
    (Z : ComplexTorus.{w}) : (finPi X).RatHom Z ≃ₗ[ℚ] (∀ i : I, (X i).RatHom Z) := by
  classical
  exact ((homFinPiLeftEquiv X Z).toIntLinearEquiv.baseChange ℤ ℚ ((finPi X).Hom Z)
    (∀ i : I, (X i).Hom Z)).trans (TensorProduct.piRight ℤ ℚ ℚ fun i : I ↦ (X i).Hom Z)

/-- `k`-fold power `X^k` of a complex torus `X`. -/
@[expose] def pow (X : ComplexTorus.{u}) (k : ℕ) : ComplexTorus.{u} :=
  finPi fun _ : Fin k ↦ X

@[simp, grind =] theorem dim_pow (X : ComplexTorus.{u}) (k : ℕ) : (X.pow k).dim = k * X.dim := by
  simp [pow]

/-! #### 2. Complex subtori, kernels, and images (`prop:ag-complex-torus-isogeny`(b)) -/

/-- A `ℂ`-subspace `W ⊆ X.space` defines a **complex subtorus** of `X` if `(W ∩ X.lattice)` spans
`W` over `ℝ`. -/
@[expose] def IsSubtorusSubspace (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) : Prop :=
  Submodule.span ℝ ((W : Set X.space) ∩ X.lattice) = W.restrictScalars ℝ

theorem isSubtorusSubspace_def (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) :
    X.IsSubtorusSubspace W =
      (Submodule.span ℝ ((W : Set X.space) ∩ X.lattice) = W.restrictScalars ℝ) := rfl

@[simp, grind =] theorem isSubtorusSubspace_iff (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) :
    X.IsSubtorusSubspace W ↔
      Submodule.span ℝ ((W : Set X.space) ∩ X.lattice) = W.restrictScalars ℝ := Iff.rfl

private instance instDiscreteTopologyComapSubtype (X : ComplexTorus.{u})
    (W : Submodule ℂ X.space) : DiscreteTopology (ZLattice.comap ℂ X.lattice W.subtype) :=
  ZLattice.instDiscreteTopologyComapSubtype X.lattice W

/-- `X.IsSubtorusSubspace W` holds iff `W ∩ X.lattice` is a full `ℤ`-lattice in `W`. -/
theorem isSubtorusSubspace_iff_isZLattice (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) :
    X.IsSubtorusSubspace W ↔ IsZLattice ℝ (ZLattice.comap ℂ X.lattice W.subtype) := by
  let LW : Submodule ℤ W := ZLattice.comap ℂ X.lattice W.subtype
  let incl : W →ₗ[ℝ] X.space := W.subtype.restrictScalars ℝ
  have himage : incl '' (LW : Set W) = (W : Set X.space) ∩ X.lattice := by
    ext x
    simp only [LW, incl, Set.mem_image, SetLike.mem_coe, LinearMap.coe_restrictScalars,
      Submodule.coe_subtype, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨y, hyW⟩, hyL, rfl⟩; exact ⟨hyW, hyL⟩
    · rintro ⟨hxW, hxL⟩; exact ⟨⟨x, hxW⟩, hxL, rfl⟩
  constructor
  · intro hW
    refine ⟨eq_top_iff.mpr fun w _ ↦ ?_⟩
    have hw : (w : X.space) ∈ Submodule.span ℝ ((W : Set X.space) ∩ X.lattice) := by
      rw [hW]; exact w.property
    rw [← himage, ← Submodule.map_span] at hw
    obtain ⟨w', hw', hval⟩ := Submodule.mem_map.mp hw
    exact Subtype.ext hval ▸ hw'
  · intro hL
    apply le_antisymm
    · exact Submodule.span_le.mpr Set.inter_subset_left
    · intro x hx
      have htop : (⟨x, hx⟩ : W) ∈ Submodule.span ℝ (LW : Set W) := by
        rw [hL.span_top]; trivial
      have hmem : x ∈ Submodule.map incl (Submodule.span ℝ (LW : Set W)) :=
        Submodule.mem_map_of_mem htop
      rw [Submodule.map_span, himage] at hmem
      exact hmem

/-- The **complex subtorus** `W / (W ∩ Λ)` associated to `hW : X.IsSubtorusSubspace W`. -/
@[expose]
def subtorus (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) :
    ComplexTorus.{u} where
  space := W
  lattice := ZLattice.comap ℂ X.lattice W.subtype
  isZLattice := (X.isSubtorusSubspace_iff_isZLattice W).mp hW

@[simp, grind =] theorem dim_subtorus (X : ComplexTorus.{u}) (W : Submodule ℂ X.space)
    (hW : X.IsSubtorusSubspace W) : (X.subtorus W hW).dim = Module.finrank ℂ W := by
  simp [dim_def, subtorus]

/-- Canonical injective homomorphism `(X.subtorus W hW).Hom X` induced by `W.subtype`. -/
@[expose]
def subtorusIncl (X : ComplexTorus.{u}) (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) :
    (X.subtorus W hW).Hom X :=
  Hom.ofAnalytic (W.subtype : W →ₗ[ℂ] X.space) fun _ hv ↦ hv

@[simp, grind =] theorem analyticRep_subtorusIncl (X : ComplexTorus.{u})
    (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) :
    (X.subtorusIncl W hW).analyticRep = (W.subtype : W →ₗ[ℂ] X.space) :=
  analyticRep_ofAnalytic _ _

theorem subtorusIncl_injective (X : ComplexTorus.{u}) (W : Submodule ℂ X.space)
    (hW : X.IsSubtorusSubspace W) : Injective (X.subtorusIncl W hW) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨w, rfl⟩ := (X.subtorus W hW).mk_surjective y
  have hmem : ((W.subtype : W →ₗ[ℂ] X.space) w) ∈ X.lattice := X.mk_eq_zero.mp hy
  exact (X.subtorus W hW).mk_eq_zero.mpr hmem

theorem isSubtorusSubspace_bot (X : ComplexTorus.{u}) :
    X.IsSubtorusSubspace (⊥ : Submodule ℂ X.space) := by
  rw [isSubtorusSubspace_iff]
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun x hx ↦ ?_
  rw [Submodule.restrictScalars_mem, Submodule.mem_bot] at hx
  simp [hx]

theorem isSubtorusSubspace_top (X : ComplexTorus.{u}) :
    X.IsSubtorusSubspace (⊤ : Submodule ℂ X.space) := by
  rw [isSubtorusSubspace_iff]
  have hinter : ((⊤ : Submodule ℂ X.space) : Set X.space) ∩ X.lattice = X.lattice := by
    ext x; simp
  rw [hinter, IsZLattice.span_top]; rfl

/-- The kernel `ker(ρ_a(f))` of any homomorphism `f : X.Hom Y` defines a complex subtorus of `X`. -/
theorem Hom.isSubtorusSubspace_ker {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    X.IsSubtorusSubspace (LinearMap.ker f.analyticRep) := by
  rw [isSubtorusSubspace_iff_isZLattice]
  exact ZLattice.isZLattice_comap_ker_subtype X.lattice (L' := Y.lattice) f.analyticRep
    (by rintro _ ⟨v, hv, rfl⟩; exact analyticRep_mem_lattice f hv)

/-- The image `range(ρ_a(f))` of any homomorphism `f : X.Hom Y` defines a complex subtorus of
`Y`. -/
theorem Hom.isSubtorusSubspace_range {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    Y.IsSubtorusSubspace (LinearMap.range f.analyticRep) := by
  let A := f.analyticRep
  let g := A.restrictScalars ℤ
  let Lim : Submodule ℤ Y.space := X.lattice.map g
  have hLim_le : Lim ≤ Y.lattice := by rintro _ ⟨v, hv, rfl⟩; exact analyticRep_mem_lattice f hv
  have hLim_disc : DiscreteTopology Lim := DiscreteTopology.of_subset Y.discreteTopology hLim_le
  have _ : Module.Finite ℤ Lim := Module.Finite.map X.lattice g
  have hLim_rank : Module.finrank ℤ Lim = Module.finrank ℝ (Submodule.span ℝ (Lim : Set Y.space)) :=
    (TauCeti.discreteTopology_iff_finrank_eq_finrank_span (L := Lim)).mp hLim_disc
  let gL : X.lattice →ₗ[ℤ] Lim := g.restrict fun _ hv ↦ Submodule.mem_map_of_mem hv
  have hgL_range : LinearMap.range gL = ⊤ := eq_top_iff.mpr fun ⟨_, v, hv, rfl⟩ _ ↦ ⟨⟨v, hv⟩, rfl⟩
  let K := X.subtorus (LinearMap.ker A) f.isSubtorusSubspace_ker
  let eKer : LinearMap.ker gL ≃ₗ[ℤ] K.lattice :=
    { toFun x := ⟨⟨x.val.val, by
          change A x.val.val = 0
          exact congrArg Subtype.val x.property⟩, x.val.property⟩
      invFun y :=
        let y' : LinearMap.ker A := y.val
        ⟨⟨y'.val, y.property⟩, Subtype.ext y'.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker_rank : Module.finrank ℤ (LinearMap.ker gL) =
      Module.finrank ℝ ((LinearMap.ker A).restrictScalars ℝ) := by
    rw [eKer.finrank_eq, K.finrank_lattice, ← K.finrank_real_space]; rfl
  have hZ := LinearMap.finrank_range_add_finrank_ker gL
  rw [hgL_range, finrank_top, hker_rank, X.finrank_lattice, ← X.finrank_real_space] at hZ
  have hR := LinearMap.finrank_range_add_finrank_ker (A.restrictScalars ℝ)
  have heq_ker : LinearMap.ker (A.restrictScalars ℝ) = (LinearMap.ker A).restrictScalars ℝ := rfl
  have heq_ran :
      LinearMap.range (A.restrictScalars ℝ) = (LinearMap.range A).restrictScalars ℝ := rfl
  rw [heq_ker, heq_ran] at hR
  have hfinrank_eq : Module.finrank ℝ (Submodule.span ℝ (Lim : Set Y.space)) =
      Module.finrank ℝ ((LinearMap.range A).restrictScalars ℝ) := by omega
  have hsub1 : Submodule.span ℝ (Lim : Set Y.space) ≤
      Submodule.span ℝ ((LinearMap.range A : Set Y.space) ∩ Y.lattice) :=
    Submodule.span_mono <| by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, rfl⟩, analyticRep_mem_lattice f hv⟩
  have hsub2 : Submodule.span ℝ ((LinearMap.range A : Set Y.space) ∩ Y.lattice) ≤
      (LinearMap.range A).restrictScalars ℝ := Submodule.span_le.mpr Set.inter_subset_left
  have htop_eq := Submodule.eq_of_le_of_finrank_le (hsub1.trans hsub2) hfinrank_eq.symm.le
  exact le_antisymm hsub2 (htop_eq ▸ hsub1)

/-- The kernel subtorus `ker(ρ_a(f)) / (Λ_X ∩ ker(ρ_a(f)))` of `f : X.Hom Y`. -/
@[expose] def Hom.kerSubtorus {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    ComplexTorus.{u} :=
  X.subtorus (LinearMap.ker f.analyticRep) f.isSubtorusSubspace_ker

/-- The image subtorus `range(ρ_a(f)) / (Λ_Y ∩ range(ρ_a(f)))` of `f : X.Hom Y`. -/
@[expose] def Hom.rangeSubtorus {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    ComplexTorus.{v} :=
  Y.subtorus (LinearMap.range f.analyticRep) f.isSubtorusSubspace_range

/-! #### 3. Isogenies, degree, and dual isogeny (`prop:ag-complex-torus-isogeny`(c)) -/

/-- A complex torus is finite as a set if and only if its complex dimension is zero. -/
theorem finite_iff_dim_eq_zero (X : ComplexTorus.{u}) : Finite X ↔ X.dim = 0 := by
  constructor
  · intro hfin
    by_contra hdim
    have hpos : 0 < Module.finrank ℂ X.space := Nat.pos_of_ne_zero hdim
    have : Nontrivial X.space := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : X.space)
    obtain ⟨r, hr, hlat⟩ := X.exists_ball_inter_lattice_eq_zero
    let w : ℕ → X.space := fun n ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * (r / (3 * ‖v‖))) • v
    have hw_norm : ∀ n : ℕ, ‖w n‖ < r / 2 := fun n ↦ by
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
      have hrv : r / (3 * ‖v‖) * ‖v‖ = r / 3 := by field_simp [norm_ne_zero_iff.mpr hv]
      rw [hrv]
      linarith [mul_le_mul_of_nonneg_right hinv (show (0 : ℝ) ≤ r / 3 by positivity)]
    have hinj : Injective fun n : ℕ ↦ X.mk (w n) := fun m n hmn ↦ by
      have hmem : w m - w n ∈ X.lattice := X.mk_eq_mk_iff.mp hmn
      have hlt : ‖w m - w n‖ < r := by linarith [norm_sub_le (w m) (w n), hw_norm m, hw_norm n]
      have heq : w m = w n := sub_eq_zero.mp (hlat _ hmem hlt)
      have hsc : ((m + 1 : ℕ) : ℝ)⁻¹ * (r / (3 * ‖v‖)) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (r / (3 * ‖v‖)) := smul_left_injective ℝ hv heq
      have hinv_eq : ((m + 1 : ℕ) : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ :=
        mul_right_cancel₀ (by positivity) hsc
      exact Nat.succ_injective (by exact_mod_cast inv_injective hinv_eq)
    have : Infinite X := Infinite.of_injective _ hinj
    exact not_finite X
  · intro hdim
    have : Subsingleton X.space := finrank_zero_iff.mp hdim
    have : Subsingleton X := Function.Surjective.subsingleton X.mk_surjective
    infer_instance

/-- An **isogeny** `f : X.Hom Y` of complex tori is a surjective holomorphic homomorphism with
finite kernel. -/
@[expose] def Hom.IsIsogeny {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) : Prop :=
  Surjective f ∧ Finite (AddMonoidHom.ker f.toAddMonoidHom)

theorem Hom.isIsogeny_def {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    f.IsIsogeny = (Surjective f ∧ Finite (AddMonoidHom.ker f.toAddMonoidHom)) := rfl

@[simp, grind =] theorem Hom.isIsogeny_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : f.IsIsogeny ↔ Surjective f ∧ Finite (AddMonoidHom.ker f.toAddMonoidHom) :=
  Iff.rfl

private lemma lattice_countable (X : ComplexTorus.{u}) : Countable X.lattice := by
  let b := Module.Free.chooseBasis ℤ X.lattice
  exact b.repr.toEquiv.trans Finsupp.equivFunOnFinite |>.countable_iff.mpr inferInstance

/-- A holomorphic homomorphism `f : X.Hom Y` is an isogeny iff its analytic representation
`f.analyticRep : X.space →ₗ[ℂ] Y.space` is bijective. -/
theorem Hom.isIsogeny_iff_bijective_analyticRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) : f.IsIsogeny ↔ Bijective f.analyticRep := by
  let A := f.analyticRep
  constructor
  · rintro ⟨hsurj, hfin⟩
    refine ⟨?_, ?_⟩
    · let ι : f.kerSubtorus.Hom X := X.subtorusIncl (LinearMap.ker A) f.isSubtorusSubspace_ker
      have hι_ker : ∀ z : f.kerSubtorus, ι z ∈ AddMonoidHom.ker f.toAddMonoidHom := fun z ↦ by
        obtain ⟨w, rfl⟩ := f.kerSubtorus.mk_surjective z
        change f (ι (f.kerSubtorus.mk w)) = 0
        let w' : LinearMap.ker A := w
        have hw : A w'.val = 0 := w'.property
        have hmk : ι (f.kerSubtorus.mk w) = X.mk w'.val := rfl
        rw [hmk, ← mk_analyticRep]
        simp [A, hw]
      let toKer : f.kerSubtorus → AddMonoidHom.ker f.toAddMonoidHom := fun z ↦ ⟨ι z, hι_ker z⟩
      have htoKer_inj : Injective toKer := fun _ _ h ↦
        X.subtorusIncl_injective _ _ (congrArg Subtype.val h)
      have hfinK : Finite f.kerSubtorus := Finite.of_injective toKer htoKer_inj
      have hdim0 : Module.finrank ℂ (LinearMap.ker A) = 0 := by
        have hzd := (finite_iff_dim_eq_zero f.kerSubtorus).mp hfinK
        simpa [Hom.kerSubtorus, dim_subtorus] using hzd
      have hsub : Subsingleton (LinearMap.ker A) := finrank_zero_iff.mp hdim0
      exact LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton
    · rw [← LinearMap.range_eq_top]
      by_contra hran_ne
      let W := LinearMap.range A
      have hcov : Surjective (fun μ : Y.lattice ↦ W.mkQ (μ : Y.space)) := fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W q
        obtain ⟨x, hx⟩ := hsurj (Y.mk y)
        obtain ⟨v, rfl⟩ := X.mk_surjective x
        rw [← mk_analyticRep] at hx
        refine ⟨⟨y - A v, Y.mk_eq_mk_iff.mp hx.symm⟩, ?_⟩
        simp [W, map_sub, (Submodule.Quotient.mk_eq_zero W).mpr ⟨v, rfl⟩]
      have : Countable Y.lattice := Y.lattice_countable
      have : Countable (Y.space ⧸ W) := hcov.countable
      have hex : ∃ y : Y.space, y ∉ W := by
        by_contra hall; push Not at hall; exact hran_ne (eq_top_iff.mpr fun y _ ↦ hall y)
      obtain ⟨y₀, hy₀⟩ := hex
      have hq₀ : W.mkQ y₀ ≠ 0 := fun h0 ↦ hy₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
      have hinjR : Injective (fun r : ℝ ↦ (r : ℂ) • W.mkQ y₀) := fun _ _ hr ↦
        Complex.ofReal_injective (smul_left_injective ℂ hq₀ hr)
      have : Countable ℝ := hinjR.countable
      exact not_countable_univ (Set.countable_univ_iff.mpr this)
  · intro hbij
    refine ⟨fun y ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := Y.mk_surjective y
      obtain ⟨v, rfl⟩ := hbij.2 w
      exact ⟨X.mk v, (mk_analyticRep f v).symm⟩
    · have hclosed : IsClosed (AddMonoidHom.ker f.toAddMonoidHom : Set X) :=
        isClosed_singleton.preimage f.continuous
      have hcomp_ker : IsCompact (AddMonoidHom.ker f.toAddMonoidHom : Set X) := hclosed.isCompact
      have hdisc : DiscreteTopology (AddMonoidHom.ker f.toAddMonoidHom) := by
        rw [discreteTopology_iff_isOpen_singleton]
        rintro ⟨x, hx⟩
        obtain ⟨v, rfl⟩ := X.mk_surjective x
        obtain ⟨φX, hvX, hφX⟩ := X.isLocalHomeomorph_mk v
        obtain ⟨φY, hvY, hφY⟩ := Y.isLocalHomeomorph_mk (A v)
        let ev : X.space ≃L[ℂ] Y.space := (LinearEquiv.ofBijective A hbij).toContinuousLinearEquiv
        let U : Set X.space := φX.source ∩ ev ⁻¹' φY.source
        have hU_open : IsOpen U := φX.open_source.inter (φY.open_source.preimage ev.continuous)
        have hvU : v ∈ U := ⟨hvX, hvY⟩
        rw [isOpen_induced_iff]
        refine ⟨X.mk '' U, X.isOpenMap_mk U hU_open, ?_⟩
        ext ⟨z, hz⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff, Subtype.ext_iff]
        constructor
        · rintro ⟨u, huU, rfl⟩
          have hf_eq : Y.mk (A u) = Y.mk (A v) := by
            rw [mk_analyticRep, mk_analyticRep]
            exact hz.trans hx.symm
          have hev_eq : (ev u) = A u := rfl
          have hAu : A u = A v := φY.injOn (by simpa [hev_eq] using huU.2) hvY
            (by simpa [hφY] using hf_eq)
          rw [hbij.1 hAu]
        · rintro rfl; exact ⟨v, hvU, rfl⟩
      have _ : DiscreteTopology (AddMonoidHom.ker f.toAddMonoidHom) := hdisc
      have _ : CompactSpace (AddMonoidHom.ker f.toAddMonoidHom) :=
        isCompact_iff_compactSpace.mp hcomp_ker
      exact finite_of_compact_of_discrete

/-- `f : X.Hom Y` is an isogeny iff `X.dim = Y.dim` and `f.analyticRep` is injective. -/
theorem Hom.isIsogeny_iff_dim_eq_and_injective_analyticRep {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    f.IsIsogeny ↔ X.dim = Y.dim ∧ Injective f.analyticRep := by
  rw [isIsogeny_iff_bijective_analyticRep]
  exact ⟨fun h ↦ ⟨(LinearEquiv.ofBijective f.analyticRep h).finrank_eq, h.1⟩,
    fun ⟨hd, hinj⟩ ↦ ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd |>.mp hinj⟩⟩

/-- `f : X.Hom Y` is an isogeny iff `X.dim = Y.dim` and `f.analyticRep` is surjective. -/
theorem Hom.isIsogeny_iff_dim_eq_and_surjective_analyticRep {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    f.IsIsogeny ↔ X.dim = Y.dim ∧ Surjective f.analyticRep := by
  rw [isIsogeny_iff_bijective_analyticRep]
  exact ⟨fun h ↦ ⟨(LinearEquiv.ofBijective f.analyticRep h).finrank_eq, h.2⟩, fun ⟨hd, hsurj⟩ ↦
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsurj, hsurj⟩⟩

/-- The identity homomorphism of any complex torus is an isogeny. -/
theorem Hom.isIsogeny_id (X : ComplexTorus.{u}) : (Hom.id X).IsIsogeny := by
  rw [isIsogeny_iff_bijective_analyticRep, analyticRep_id]; exact bijective_id

/-- Composition of two isogenies is an isogeny. -/
theorem Hom.IsIsogeny.comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {Z : ComplexTorus.{w}}
    {g : Y.Hom Z} {f : X.Hom Y} (hg : g.IsIsogeny) (hf : f.IsIsogeny) : (g.comp f).IsIsogeny := by
  rw [isIsogeny_iff_bijective_analyticRep, analyticRep_comp]
  exact (g.isIsogeny_iff_bijective_analyticRep.mp hg).comp
    (f.isIsogeny_iff_bijective_analyticRep.mp hf)

/-- Product of two isogenies is an isogeny. -/
theorem Hom.IsIsogeny.prodMap {X₁ : ComplexTorus.{u}} {Y₁ : ComplexTorus.{v}}
    {X₂ : ComplexTorus.{w}} {Y₂ : ComplexTorus.{z}} {f : X₁.Hom Y₁} {g : X₂.Hom Y₂}
    (hf : f.IsIsogeny) (hg : g.IsIsogeny) : (Hom.prodMap f g).IsIsogeny := by
  rw [isIsogeny_iff_bijective_analyticRep, analyticRep_prodMap]
  exact Bijective.prodMap (f.isIsogeny_iff_bijective_analyticRep.mp hf)
    (g.isIsogeny_iff_bijective_analyticRep.mp hg)

/-- Finite indexed product of isogenies is an isogeny. -/
theorem Hom.IsIsogeny.finPiMap {I : Type v} [Fintype I] {X : I → ComplexTorus.{u}}
    {Y : I → ComplexTorus.{w}} {f : ∀ i : I, (X i).Hom (Y i)} (hf : ∀ i, (f i).IsIsogeny) :
    (Hom.finPiMap f).IsIsogeny := by
  rw [Hom.isIsogeny_iff_bijective_analyticRep]
  have hbij : ∀ i, Bijective (f i).analyticRep :=
    fun i ↦ (f i).isIsogeny_iff_bijective_analyticRep.mp (hf i)
  refine ⟨fun v w h ↦ funext fun i ↦ (hbij i).1 ?_, fun w ↦ ?_⟩
  · have h' : ((Hom.finPiMap f).analyticRep v : ∀ j, (Y j).space) =
        (Hom.finPiMap f).analyticRep w := h
    have hi := congrFun h' i
    rwa [analyticRep_finPiMap_apply, analyticRep_finPiMap_apply] at hi
  · let v : (finPi X).space := fun i ↦ ((hbij i).2 (w i)).choose
    refine ⟨v, funext fun i ↦ ?_⟩
    rw [analyticRep_finPiMap_apply]
    exact ((hbij i).2 (w i)).choose_spec

/-- An isogeny preserves dimension (`X.dim = Y.dim`). -/
theorem Hom.IsIsogeny.dim_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) : X.dim = Y.dim :=
  (f.isIsogeny_iff_dim_eq_and_injective_analyticRep.mp hf).1

/-- The **degree** `deg(f) = |ker f|` of a homomorphism `f : X.Hom Y`. -/
@[expose] def Hom.isogenyDegree {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) : ℕ :=
  Nat.card (AddMonoidHom.ker f.toAddMonoidHom)

theorem Hom.isogenyDegree_def {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    f.isogenyDegree = Nat.card (AddMonoidHom.ker f.toAddMonoidHom) := rfl

/-- The degree of an isogeny is strictly positive (`0 < f.isogenyDegree`). -/
theorem Hom.IsIsogeny.isogenyDegree_pos {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : 0 < f.isogenyDegree :=
  let _ := hf.2; Nat.card_pos

/-- The **dual isogeny** `g : Y.Hom X` of `hf : f.IsIsogeny`, with analytic representation
`deg(f) • (ρ_a(f))⁻¹`. -/
@[expose] def Hom.IsIsogeny.dual {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) : Y.Hom X :=
  let e : X.space ≃ₗ[ℂ] Y.space :=
    LinearEquiv.ofBijective f.analyticRep (f.isIsogeny_iff_bijective_analyticRep.mp hf)
  Hom.ofAnalytic (f.isogenyDegree • e.symm.toLinearMap) fun w hw ↦ by
    have hx_ker : X.mk (e.symm w) ∈ AddMonoidHom.ker f.toAddMonoidHom := by
      change f (X.mk (e.symm w)) = 0
      rw [← mk_analyticRep]
      have hew : f.analyticRep (e.symm w) = w := e.apply_symm_apply w
      rw [hew, Y.mk_eq_zero]
      exact hw
    have hnsmul : f.isogenyDegree • (⟨X.mk (e.symm w), hx_ker⟩ :
        AddMonoidHom.ker f.toAddMonoidHom) = 0 := card_nsmul_eq_zero'
    have hmk0 : X.mk (f.isogenyDegree • e.symm w) = 0 := by
      rw [map_nsmul]; exact congrArg Subtype.val hnsmul
    simpa using X.mk_eq_zero.mp hmk0

@[simp, grind =] theorem Hom.IsIsogeny.dual_analyticRep {X : ComplexTorus.{u}}
    {Y : ComplexTorus.{v}} {f : X.Hom Y} (hf : f.IsIsogeny) :
    hf.dual.analyticRep =
      f.isogenyDegree • (LinearEquiv.ofBijective f.analyticRep
        (f.isIsogeny_iff_bijective_analyticRep.mp hf)).symm.toLinearMap :=
  analyticRep_ofAnalytic _ _

@[simp, grind =] theorem Hom.IsIsogeny.dual_comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : hf.dual.comp f = f.isogenyDegree • Hom.id X :=
  analyticRep_injective X X <| LinearMap.ext fun v ↦ by
    let e := LinearEquiv.ofBijective f.analyticRep (f.isIsogeny_iff_bijective_analyticRep.mp hf)
    rw [analyticRep_comp, LinearMap.comp_apply, hf.dual_analyticRep, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, show e.symm (f.analyticRep v) =
          v from e.symm_apply_apply v, map_nsmul,
      LinearMap.smul_apply, analyticRep_id, LinearMap.id_apply]

@[simp, grind =] theorem Hom.IsIsogeny.comp_dual {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : f.comp hf.dual = f.isogenyDegree • Hom.id Y :=
  analyticRep_injective Y Y <| LinearMap.ext fun w ↦ by
    let e := LinearEquiv.ofBijective f.analyticRep (f.isIsogeny_iff_bijective_analyticRep.mp hf)
    rw [analyticRep_comp, LinearMap.comp_apply, hf.dual_analyticRep, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, map_nsmul, show f.analyticRep (e.symm w) =
          w from e.apply_symm_apply w,
      map_nsmul, LinearMap.smul_apply, analyticRep_id, LinearMap.id_apply]

/-- The dual of an isogeny is itself an isogeny. -/
theorem Hom.IsIsogeny.dual_isIsogeny {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) : hf.dual.IsIsogeny := by
  rw [isIsogeny_iff_bijective_analyticRep, hf.dual_analyticRep]
  let e := LinearEquiv.ofBijective f.analyticRep (f.isIsogeny_iff_bijective_analyticRep.mp hf)
  have hc : (f.isogenyDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.isogenyDegree_pos.ne'
  refine ⟨fun w₁ w₂ h ↦ ?_, fun v ↦ ?_⟩
  · have h' : (f.isogenyDegree : ℂ) • e.symm w₁ = (f.isogenyDegree : ℂ) • e.symm w₂ := by
      simpa [Nat.cast_smul_eq_nsmul] using h
    exact e.symm.injective (smul_right_injective _ hc h')
  · refine ⟨(f.isogenyDegree : ℂ)⁻¹ • e v, ?_⟩
    simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul, ←
        Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    rw [e.symm_apply_apply, inv_mul_cancel₀ hc, one_smul]

/-- Uniqueness of the dual isogeny: any `g : Y.Hom X` with `g ∘ f = deg(f) • id_X` equals
`hf.dual`. -/
theorem Hom.IsIsogeny.dual_unique {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) {g : Y.Hom X} (hg : g.comp f = f.isogenyDegree • Hom.id X) :
    g = hf.dual := by
  ext y
  obtain ⟨x, rfl⟩ := hf.1 y
  exact DFunLike.congr_fun (hg.trans hf.dual_comp.symm) x

/-- Existence and uniqueness of the dual isogeny (`prop:ag-complex-torus-isogeny`(c)). -/
theorem Hom.IsIsogeny.existsUnique_dual {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) :
    ∃! g : Y.Hom X, g.IsIsogeny ∧ g.comp f = f.isogenyDegree • Hom.id X ∧
      f.comp g = f.isogenyDegree • Hom.id Y :=
  ⟨hf.dual, ⟨hf.dual_isIsogeny, hf.dual_comp, hf.comp_dual⟩, fun _ hg ↦ hf.dual_unique hg.2.1⟩

private lemma smul_ratAnalyticRep {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (q : ℚ)
    (φ : X.RatHom Y) (v : X.space) :
    ratAnalyticRep X Y (q • φ) v = q • ratAnalyticRep X Y φ v := by
  rw [map_smul, LinearMap.smul_apply]

private lemma linearMap_rat_smul {A : ComplexTorus.{u}} {B : ComplexTorus.{v}}
    (L : A.space →ₗ[ℂ] B.space) (q : ℚ) (x : A.space) : L (q • x) = q • L x := by
  rw [← algebraMap_smul ℂ q x, ← algebraMap_smul ℂ q (L x), LinearMap.map_smul]

private lemma analyticRep_comp_dual_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) (w : Y.space) :
    f.analyticRep (hf.dual.analyticRep w) = (f.isogenyDegree : ℚ) • w := by
  have h := congrArg (fun u : Y.End ↦ u.analyticRep w) hf.comp_dual
  rw [analyticRep_comp, LinearMap.comp_apply, map_nsmul, LinearMap.smul_apply, analyticRep_id,
    LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

private lemma analyticRep_dual_comp_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) (v : X.space) :
    hf.dual.analyticRep (f.analyticRep v) = (f.isogenyDegree : ℚ) • v := by
  have h := congrArg (fun u : X.End ↦ u.analyticRep v) hf.dual_comp
  rw [analyticRep_comp, LinearMap.comp_apply, map_nsmul, LinearMap.smul_apply, analyticRep_id,
    LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

/-- Post-composition by an isogeny `f : X.Hom Y` induces a `ℚ`-linear isomorphism
`Z.RatHom X ≃ₗ[ℚ] Z.RatHom Y`. -/
@[expose]
def Hom.IsIsogeny.ratHomEquivRight {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) (Z : ComplexTorus.{w}) : Z.RatHom X ≃ₗ[ℚ] Z.RatHom Y :=
  let N : ℚ := f.isogenyDegree
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hf.isogenyDegree_pos.ne'
  LinearEquiv.ofLinearMap (RatHom.comp Z X Y (toRatHom f))
    (N⁻¹ • RatHom.comp Z Y X (toRatHom hf.dual))
    (LinearMap.ext fun φ ↦ ratAnalyticRep_injective Z Y <| LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply, smul_ratAnalyticRep,
        ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        linearMap_rat_smul f.analyticRep, analyticRep_comp_dual_apply hf, smul_smul,
        inv_mul_cancel₀ hN, one_smul])
    (LinearMap.ext fun ψ ↦ ratAnalyticRep_injective Z X <| LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [smul_ratAnalyticRep, ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        analyticRep_dual_comp_apply hf, smul_smul, inv_mul_cancel₀ hN, one_smul])

/-- Pre-composition by an isogeny `f : X.Hom Y` induces a `ℚ`-linear isomorphism
`Y.RatHom Z ≃ₗ[ℚ] X.RatHom Z`. -/
@[expose]
def Hom.IsIsogeny.ratHomEquivLeft {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) (Z : ComplexTorus.{w}) : Y.RatHom Z ≃ₗ[ℚ] X.RatHom Z :=
  let N : ℚ := f.isogenyDegree
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hf.isogenyDegree_pos.ne'
  LinearEquiv.ofLinearMap ((RatHom.comp X Y Z).flip (toRatHom f))
    (N⁻¹ • (RatHom.comp Y X Z).flip (toRatHom hf.dual))
    (LinearMap.ext fun φ ↦ ratAnalyticRep_injective X Z <| LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        LinearMap.id_apply]
      rw [ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply, smul_ratAnalyticRep,
        ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        analyticRep_dual_comp_apply hf, linearMap_rat_smul (ratAnalyticRep X Z φ), smul_smul,
        inv_mul_cancel₀ hN, one_smul])
    (LinearMap.ext fun ψ ↦ ratAnalyticRep_injective Y Z <| LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        LinearMap.id_apply]
      rw [smul_ratAnalyticRep, ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        ratAnalyticRep_comp, ratAnalyticRep_toRatHom, LinearMap.comp_apply,
        analyticRep_comp_dual_apply hf, linearMap_rat_smul (ratAnalyticRep Y Z ψ), smul_smul,
        inv_mul_cancel₀ hN, one_smul])

private lemma ratEnd_mul_eq_comp {X : ComplexTorus.{u}} (φ ψ : X.RatEnd) :
    φ * ψ = RatHom.comp X X X φ ψ := by
  induction φ using TensorProduct.inductionOn with
  | tmul q₁ f =>
    induction ψ using TensorProduct.inductionOn with
    | tmul q₂ g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, RatHom.comp_tmul, End.mul_def]
    | add x y ihx ihy => simp [mul_add, map_add, ihx, ihy]
  | add x y ihx ihy => simp [add_mul, map_add, ihx, ihy]

/-- An isogeny `f : X.Hom Y` induces a `ℚ`-algebra isomorphism `X.RatEnd ≃ₐ[ℚ] Y.RatEnd` via
`φ ↦ deg(f)⁻¹ • (f ∘ φ ∘ f̂)`. -/
@[expose]
def Hom.IsIsogeny.ratEndAlgEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) : X.RatEnd ≃ₐ[ℚ] Y.RatEnd :=
  let N : ℚ := f.isogenyDegree
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hf.isogenyDegree_pos.ne'
  let fwd : X.RatEnd →ₗ[ℚ] Y.RatEnd :=
    N⁻¹ • ((RatHom.comp Y X Y).flip (toRatHom hf.dual)).comp (RatHom.comp X X Y (toRatHom f))
  let bwd : Y.RatEnd →ₗ[ℚ] X.RatEnd :=
    N⁻¹ • ((RatHom.comp X Y X).flip (toRatHom f)).comp (RatHom.comp Y Y X (toRatHom hf.dual))
  have hfwd_rep : ∀ (φ : X.RatEnd) (w : Y.space),
      ratAnalyticRep Y Y (fwd φ) w =
        N⁻¹ • f.analyticRep (ratAnalyticRep X X φ (hf.dual.analyticRep w)) := fun φ w ↦ by
    simp only [fwd, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [smul_ratAnalyticRep, ratAnalyticRep_comp, LinearMap.comp_apply, ratAnalyticRep_comp,
      LinearMap.comp_apply, ratAnalyticRep_toRatHom, ratAnalyticRep_toRatHom]
  have hbwd_rep : ∀ (ψ : Y.RatEnd) (v : X.space),
      ratAnalyticRep X X (bwd ψ) v =
        N⁻¹ • hf.dual.analyticRep (ratAnalyticRep Y Y ψ (f.analyticRep v)) := fun ψ v ↦ by
    simp only [bwd, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [smul_ratAnalyticRep, ratAnalyticRep_comp, LinearMap.comp_apply, ratAnalyticRep_comp,
      LinearMap.comp_apply, ratAnalyticRep_toRatHom, ratAnalyticRep_toRatHom]
  let eqv : X.RatEnd ≃ₗ[ℚ] Y.RatEnd :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun ψ ↦ ratAnalyticRep_injective Y Y <| LinearMap.ext fun w ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hfwd_rep, hbwd_rep, linearMap_rat_smul f.analyticRep,
          analyticRep_comp_dual_apply hf, analyticRep_comp_dual_apply hf,
          linearMap_rat_smul (ratAnalyticRep Y Y ψ), smul_smul, smul_smul, smul_smul]
        have hN2 : N⁻¹ * N⁻¹ * (f.isogenyDegree : ℚ) * (f.isogenyDegree : ℚ) = 1 := by
          change N⁻¹ * N⁻¹ * N * N = 1; field_simp [hN]
        rw [hN2, one_smul])
      (LinearMap.ext fun φ ↦ ratAnalyticRep_injective X X <| LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hbwd_rep, hfwd_rep, linearMap_rat_smul hf.dual.analyticRep,
          analyticRep_dual_comp_apply hf, analyticRep_dual_comp_apply hf,
          linearMap_rat_smul (ratAnalyticRep X X φ), smul_smul, smul_smul, smul_smul]
        have hN2 : N⁻¹ * N⁻¹ * (f.isogenyDegree : ℚ) * (f.isogenyDegree : ℚ) = 1 := by
          change N⁻¹ * N⁻¹ * N * N = 1; field_simp [hN]
        rw [hN2, one_smul])
  AlgEquiv.ofLinearEquiv eqv fun φ₁ φ₂ ↦ ratAnalyticRep_injective Y Y <| by
    rw [ratEnd_mul_eq_comp, ratEnd_mul_eq_comp]
    refine LinearMap.ext fun w ↦ ?_
    change ratAnalyticRep Y Y (fwd (RatHom.comp X X X φ₁ φ₂)) w =
      ratAnalyticRep Y Y (RatHom.comp Y Y Y (fwd φ₁) (fwd φ₂)) w
    rw [hfwd_rep, ratAnalyticRep_comp, LinearMap.comp_apply, ratAnalyticRep_comp,
      LinearMap.comp_apply, hfwd_rep, hfwd_rep, linearMap_rat_smul hf.dual.analyticRep,
      linearMap_rat_smul (ratAnalyticRep X X φ₁), linearMap_rat_smul f.analyticRep,
      analyticRep_dual_comp_apply hf, linearMap_rat_smul (ratAnalyticRep X X φ₁),
      linearMap_rat_smul f.analyticRep, smul_smul, smul_smul]
    have hN1 : N⁻¹ * N⁻¹ * (f.isogenyDegree : ℚ) = N⁻¹ := by
      change N⁻¹ * N⁻¹ * N = N⁻¹; field_simp [hN]
    rw [hN1]

/-- Two complex tori `X` and `Y` are **isogenous** if there exists an isogeny `f : X.Hom Y`. -/
@[expose] def AreIsogenous (X : ComplexTorus.{u}) (Y : ComplexTorus.{v}) : Prop :=
  ∃ f : X.Hom Y, f.IsIsogeny

@[refl] theorem AreIsogenous.refl (X : ComplexTorus.{u}) : X.AreIsogenous X :=
  ⟨Hom.id X, Hom.isIsogeny_id X⟩

@[symm] theorem AreIsogenous.symm {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} :
    X.AreIsogenous Y → Y.AreIsogenous X := fun ⟨_, hf⟩ ↦ ⟨hf.dual, hf.dual_isIsogeny⟩

@[trans] theorem AreIsogenous.trans {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} : X.AreIsogenous Y → Y.AreIsogenous Z → X.AreIsogenous Z :=
  fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hg.comp hf⟩

/-- Binary products preserve isogeny. -/
theorem AreIsogenous.prod {X₁ : ComplexTorus.{u}} {Y₁ : ComplexTorus.{v}} {X₂ : ComplexTorus.{w}}
    {Y₂ : ComplexTorus.{z}} (h₁ : X₁.AreIsogenous Y₁) (h₂ : X₂.AreIsogenous Y₂) :
    (X₁.prod X₂).AreIsogenous (Y₁.prod Y₂) :=
  let ⟨_, hf₁⟩ := h₁; let ⟨_, hf₂⟩ := h₂; ⟨_, hf₁.prodMap hf₂⟩

/-- Finite indexed products preserve isogeny. -/
theorem AreIsogenous.finPi {I : Type v} [Fintype I] {X : I → ComplexTorus.{u}}
    {Y : I → ComplexTorus.{w}} (h : ∀ i, (X i).AreIsogenous (Y i)) :
    (finPi X).AreIsogenous (finPi Y) :=
  ⟨Hom.finPiMap fun i ↦ (h i).choose, Hom.IsIsogeny.finPiMap fun i ↦ (h i).choose_spec⟩

/-- Powers preserve isogeny. -/
theorem AreIsogenous.pow {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (h : X.AreIsogenous Y)
    (k : ℕ) : (X.pow k).AreIsogenous (Y.pow k) :=
  AreIsogenous.finPi fun _ : Fin k ↦ h

/-- Isomorphic complex tori are isogenous. -/
theorem Iso.areIsogenous {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.AreIsogenous Y :=
  ⟨e.hom, (e.hom.isIsogeny_iff_bijective_analyticRep).mpr e.analyticLinearEquiv.bijective⟩

/-- Isogenous complex tori have equal dimension. -/
theorem AreIsogenous.dim_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} :
    X.AreIsogenous Y → X.dim = Y.dim :=
  fun ⟨_, hf⟩ ↦ hf.dim_eq

/-- Isogeny invariance of `finrank ℤ (X.Hom Y)`. -/
theorem AreIsogenous.finrank_hom_eq {X₁ : ComplexTorus.{u}} {X₂ : ComplexTorus.{v}}
    {Y₁ : ComplexTorus.{w}} {Y₂ : ComplexTorus.{z}}
    (hX : X₁.AreIsogenous X₂) (hY : Y₁.AreIsogenous Y₂) :
    Module.finrank ℤ (X₁.Hom Y₁) = Module.finrank ℤ (X₂.Hom Y₂) := by
  obtain ⟨_, hfX⟩ := hX; obtain ⟨_, hfY⟩ := hY
  rw [← finrank_ratHom, ← finrank_ratHom]
  exact ((hfX.ratHomEquivLeft Y₁).symm.trans (hfY.ratHomEquivRight X₂)).finrank_eq

/-- Isogeny invariance of `finrank ℤ X.End`. -/
theorem AreIsogenous.finrank_end_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : Module.finrank ℤ X.End = Module.finrank ℤ Y.End :=
  AreIsogenous.finrank_hom_eq h h

/-- Isogenous complex tori have isomorphic `ℚ`-endomorphism algebras. -/
theorem AreIsogenous.nonempty_ratEndAlgEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : Nonempty (X.RatEnd ≃ₐ[ℚ] Y.RatEnd) :=
  let ⟨_, hf⟩ := h; ⟨hf.ratEndAlgEquiv⟩

/-! #### 4. Simplicity and division-ring structure on `End_ℚ(X)` -/

/-- A complex torus `X` is **simple** if `0 < X.dim` and `X` has no proper nonzero complex
subtori. -/
@[expose] def IsSimple (X : ComplexTorus.{u}) : Prop :=
  0 < X.dim ∧ ∀ W : Submodule ℂ X.space, X.IsSubtorusSubspace W → W = ⊥ ∨ W = ⊤

theorem isSimple_def (X : ComplexTorus.{u}) :
    X.IsSimple = (0 < X.dim ∧ ∀ W : Submodule ℂ X.space, X.IsSubtorusSubspace W → W = ⊥ ∨ W = ⊤) :=
  rfl

@[grind =] theorem isSimple_iff (X : ComplexTorus.{u}) :
    X.IsSimple ↔ 0 < X.dim ∧ ∀ W : Submodule ℂ X.space, X.IsSubtorusSubspace W → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Equivalent dimension characterization of simplicity (`¬ (0 < finrank ℂ W < X.dim)`). -/
theorem isSimple_iff_dim (X : ComplexTorus.{u}) :
    X.IsSimple ↔ 0 < X.dim ∧ ∀ W : Submodule ℂ X.space, X.IsSubtorusSubspace W →
      ¬ (0 < Module.finrank ℂ W ∧ Module.finrank ℂ W < X.dim) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun W _ ↦ ?_
  constructor
  · rintro (rfl | rfl) ⟨hpos, hlt⟩
    · simp at hpos
    · simp [dim_def] at hlt
  · intro h
    by_cases h0 : Module.finrank ℂ W = 0
    · have : Subsingleton W := finrank_zero_iff.mp h0
      exact Or.inl Submodule.eq_bot_of_subsingleton
    · right
      have hle : Module.finrank ℂ W ≤ X.dim := Submodule.finrank_le W
      have heq : Module.finrank ℂ W = X.dim := by have := Nat.pos_of_ne_zero h0; omega
      exact Submodule.eq_top_of_finrank_eq heq

/-- Every nonzero homomorphism between simple complex tori is an isogeny. -/
theorem Hom.isIsogeny_of_isSimple {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (hX : X.IsSimple) (hY : Y.IsSimple) {f : X.Hom Y} (hf : f ≠ 0) : f.IsIsogeny := by
  have hA_ne : f.analyticRep ≠ 0 := fun h0 ↦
    hf (analyticRep_injective X Y (h0.trans (map_zero Hom.analyticRep).symm))
  have hker : LinearMap.ker f.analyticRep = ⊥ :=
    (hX.2 _ f.isSubtorusSubspace_ker).resolve_right fun htop ↦ hA_ne (LinearMap.ker_eq_top.mp htop)
  have hran : LinearMap.range f.analyticRep = ⊤ :=
    (hY.2 _ f.isSubtorusSubspace_range).resolve_left fun hbot ↦
      hA_ne (LinearMap.range_eq_bot.mp hbot)
  exact f.isIsogeny_iff_bijective_analyticRep.mpr
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩

private lemma isSimple_of_isIsogeny {A : ComplexTorus.{u}} {B : ComplexTorus.{v}}
    {h : A.Hom B} (hh : h.IsIsogeny) (hA : A.IsSimple) : B.IsSimple := by
  refine ⟨hh.dim_eq ▸ hA.1, fun W hW ↦ ?_⟩
  let e : A.space ≃ₗ[ℂ] B.space :=
    LinearEquiv.ofBijective h.analyticRep (h.isIsogeny_iff_bijective_analyticRep.mp hh)
  let W' : Submodule ℂ A.space := W.map e.symm.toLinearMap
  have hW' : A.IsSubtorusSubspace W' := by
    refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun x hx ↦ ?_
    have himg : (e.symm.toLinearMap.restrictScalars ℝ) '' ((W : Set B.space) ∩ B.lattice) ⊆
        Submodule.span ℝ ((W' : Set A.space) ∩ A.lattice) := by
      rintro _ ⟨w, ⟨hwW, hwL⟩, rfl⟩
      have hN_ne : (h.isogenyDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.isogenyDegree_pos.ne'
      have hmemW' : (h.isogenyDegree : ℝ) • e.symm w ∈ W' := by
        rw [Nat.cast_smul_eq_nsmul]
        exact ⟨h.isogenyDegree • w, W.nsmul_mem hwW _, map_nsmul e.symm _ _⟩
      have hmemL : (h.isogenyDegree : ℝ) • e.symm w ∈ A.lattice := by
        rw [Nat.cast_smul_eq_nsmul, ← show hh.dual.analyticRep w = h.isogenyDegree • e.symm w by
          simp [e]]
        exact analyticRep_mem_lattice hh.dual hwL
      have hspan : (h.isogenyDegree : ℝ) • e.symm w ∈
          Submodule.span ℝ ((W' : Set A.space) ∩ A.lattice) :=
        Submodule.subset_span ⟨hmemW', hmemL⟩
      simpa [smul_smul, inv_mul_cancel₀ hN_ne] using
        Submodule.smul_mem (Submodule.span ℝ ((W' : Set A.space) ∩ A.lattice))
          (h.isogenyDegree : ℝ)⁻¹ hspan
    have hmap_le := Submodule.span_le.mpr himg
    rw [← Submodule.map_span, hW] at hmap_le
    obtain ⟨w, hw, rfl⟩ := hx
    exact hmap_le ⟨w, hw, rfl⟩
  have hmap_W' : W'.map e.toLinearMap = W := by
    rw [← Submodule.map_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun w ↦ e.apply_symm_apply w, Submodule.map_id]
  rcases hA.2 W' hW' with hbot | htop
  · left; simpa [hmap_W'] using congrArg (Submodule.map e.toLinearMap) hbot
  · right
    have hmap := congrArg (Submodule.map e.toLinearMap) htop
    rwa [hmap_W', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at hmap

/-- Simplicity is preserved along any isogeny. -/
theorem Hom.IsIsogeny.isSimple_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} {f : X.Hom Y}
    (hf : f.IsIsogeny) : X.IsSimple ↔ Y.IsSimple :=
  ⟨isSimple_of_isIsogeny hf, isSimple_of_isIsogeny hf.dual_isIsogeny⟩

/-- Simplicity is an isogeny invariant. -/
theorem AreIsogenous.isSimple_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : X.IsSimple ↔ Y.IsSimple :=
  let ⟨_, hf⟩ := h; hf.isSimple_iff

/-- Every complex torus of positive dimension has a nontrivial rational endomorphism algebra. -/
theorem nontrivial_ratEnd_of_dim_pos {X : ComplexTorus.{u}} (hX : 0 < X.dim) :
    Nontrivial X.RatEnd := by
  have : Nontrivial X.space := Module.nontrivial_of_finrank_pos hX
  refine ⟨1, 0, fun h10 ↦ one_ne_zero (α := Module.End ℂ X.space) ?_⟩
  simpa using congrArg (ratEndAnalyticAlgHom X) h10

/-- Every nonzero element of `X.RatEnd` on a simple complex torus `X` is a two-sided unit. -/
theorem IsSimple.isUnit_of_ne_zero {X : ComplexTorus.{u}} (hX : X.IsSimple) {φ : X.RatEnd}
    (hφ : φ ≠ 0) : IsUnit φ := by
  obtain ⟨n, f, hn, hnf⟩ := exists_nat_smul_eq_toRatHom φ
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf_ne : f ≠ 0 := fun hf0 ↦ hφ <|
    (smul_eq_zero.mp (by rw [hnf, hf0, map_zero] : (n : ℚ) • φ = 0)).resolve_left hnQ
  have hf_isog : f.IsIsogeny := Hom.isIsogeny_of_isSimple hX hX hf_ne
  let N : ℚ := f.isogenyDegree
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hf_isog.isogenyDegree_pos.ne'
  let ψ : X.RatEnd := ((n : ℚ) * N⁻¹) • toRatEnd X hf_isog.dual
  have hcn : (n : ℚ) * ((n : ℚ)⁻¹ * N) = N := by field_simp [hnQ]
  have hcancel : ((n : ℚ) * N⁻¹) * ((n : ℚ)⁻¹ * N) = 1 := by field_simp [hnQ, hN]
  have hmul1 : φ * ψ = 1 := by
    have h1 : φ * toRatEnd X hf_isog.dual = ((n : ℚ)⁻¹ * N) • (1 : X.RatEnd) := by
      apply smul_right_injective X.RatEnd hnQ
      have hmul_smul : (n : ℚ) • (φ * toRatEnd X hf_isog.dual) =
          toRatEnd X f * toRatEnd X hf_isog.dual := by rw [← smul_mul_assoc, hnf]; rfl
      change (n : ℚ) • (φ * toRatEnd X hf_isog.dual) =
        (n : ℚ) • (((n : ℚ)⁻¹ * N) • (1 : X.RatEnd))
      rw [hmul_smul, ← map_mul, End.mul_def, hf_isog.comp_dual, map_nsmul, ← End.one_def, map_one,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hcn]
    rw [mul_smul_comm, h1, smul_smul, hcancel, one_smul]
  have hmul2 : ψ * φ = 1 := by
    have h2 : toRatEnd X hf_isog.dual * φ = ((n : ℚ)⁻¹ * N) • (1 : X.RatEnd) := by
      apply smul_right_injective X.RatEnd hnQ
      have hmul_smul : (n : ℚ) • (toRatEnd X hf_isog.dual * φ) =
          toRatEnd X hf_isog.dual * toRatEnd X f := by rw [← mul_smul_comm, hnf]; rfl
      change (n : ℚ) • (toRatEnd X hf_isog.dual * φ) =
        (n : ℚ) • (((n : ℚ)⁻¹ * N) • (1 : X.RatEnd))
      rw [hmul_smul, ← map_mul, End.mul_def, hf_isog.dual_comp, map_nsmul, ← End.one_def, map_one,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hcn]
    rw [smul_mul_assoc, h2, smul_smul, hcancel, one_smul]
  exact ⟨⟨φ, ψ, hmul1, hmul2⟩, rfl⟩

/-- On a simple complex torus `X`, `X.RatEnd` is a division ring whose `ℚ`-scalar action agrees
definitionally with the tensor-product `ℚ`-module structure. -/
@[expose, instance_reducible]
def IsSimple.divisionRingRatEnd {X : ComplexTorus.{u}} (hX : X.IsSimple) :
    DivisionRing X.RatEnd :=
  let _ : Nontrivial X.RatEnd := nontrivial_ratEnd_of_dim_pos hX.1
  let G0 := groupWithZeroOfIsUnitOrEqZero fun φ : X.RatEnd ↦
    or_iff_not_imp_right.mpr hX.isUnit_of_ne_zero
  { (inferInstance : Ring X.RatEnd) with
    inv := G0.inv
    mul_inv_cancel := G0.mul_inv_cancel
    inv_zero := G0.inv_zero
    exists_pair_ne := ⟨1, 0, one_ne_zero⟩
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    ratCast := algebraMap ℚ X.RatEnd
    ratCast_def := fun q ↦ by
      let d : X.RatEnd := (q.den : X.RatEnd)
      have hd_eq : d = algebraMap ℚ X.RatEnd (q.den : ℚ) := by simp [d]
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hmul_inv : d * algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ = 1 := by
        rw [hd_eq, ← map_mul, mul_inv_cancel₀ hden_ne, map_one]
      have hd_ne : d ≠ 0 := fun h0 ↦ zero_ne_one (α := X.RatEnd) (by simp [h0] at hmul_inv)
      have hG0_inv : d * G0.inv d = 1 := G0.mul_inv_cancel d hd_ne
      have hinv_eq : G0.inv d = algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ := by
        have hleft : algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ * d = 1 := by
          rw [hd_eq, ← map_mul, inv_mul_cancel₀ hden_ne, map_one]
        calc G0.inv d = (algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ * d) * G0.inv d := by
              rw [hleft, one_mul]
          _ = algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ * (d * G0.inv d) := mul_assoc _ _ _
          _ = algebraMap ℚ X.RatEnd (q.den : ℚ)⁻¹ := by rw [hG0_inv, mul_one]
      change algebraMap ℚ X.RatEnd q = (q.num : X.RatEnd) * G0.inv d
      rw [hinv_eq, show (q.num : X.RatEnd) = algebraMap ℚ X.RatEnd q.num by simp,
        ← map_mul, ← div_eq_mul_inv, Rat.num_div_den]
    qsmul := (· • ·)
    qsmul_def := Algebra.smul_def }

/-! #### 5. Elliptic curves, complex multiplication, and upper-half-plane benchmarks -/

/-- An **elliptic curve** (analytic model) is a `1`-dimensional complex torus (`X.dim = 1`). -/
@[expose] def IsEllipticCurve (X : ComplexTorus.{u}) : Prop := X.dim = 1

theorem isEllipticCurve_def (X : ComplexTorus.{u}) : X.IsEllipticCurve = (X.dim = 1) := rfl

@[simp, grind =] theorem isEllipticCurve_iff (X : ComplexTorus.{u}) :
    X.IsEllipticCurve ↔ X.dim = 1 := Iff.rfl

/-- Every `1`-dimensional complex torus is simple (`prop:ag-complex-torus-isogeny`(e)). -/
theorem IsEllipticCurve.isSimple {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) : E.IsSimple := by
  rw [isSimple_iff_dim, E.isEllipticCurve_iff.mp hE]
  exact ⟨Nat.one_pos, fun _ _ ⟨h1, h2⟩ ↦ by omega⟩

/-- On an elliptic curve `E`, `1 ≤ finrank ℤ E.End`. -/
theorem IsEllipticCurve.one_le_finrank_end {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) :
    1 ≤ Module.finrank ℤ E.End := by
  rw [← finrank_ratEnd]
  have : Nontrivial E.RatEnd := nontrivial_ratEnd_of_dim_pos (hE ▸ Nat.one_pos)
  exact Module.finrank_pos

/-- On an elliptic curve `E`, `finrank ℤ E.End ≤ 2`. -/
theorem IsEllipticCurve.finrank_end_le_two {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) :
    Module.finrank ℤ E.End ≤ 2 := by
  have h1 := E.isEllipticCurve_iff.mp hE
  simpa [h1] using E.finrank_end_le

/-- An elliptic curve `E` has **complex multiplication** if `finrank ℤ E.End = 2`. -/
@[expose] def HasComplexMultiplication (E : ComplexTorus.{u}) : Prop :=
  E.IsEllipticCurve ∧ Module.finrank ℤ E.End = 2

theorem hasComplexMultiplication_def (E : ComplexTorus.{u}) :
    E.HasComplexMultiplication = (E.IsEllipticCurve ∧ Module.finrank ℤ E.End = 2) := rfl

@[simp, grind =] theorem hasComplexMultiplication_iff (E : ComplexTorus.{u}) :
    E.HasComplexMultiplication ↔ E.IsEllipticCurve ∧ Module.finrank ℤ E.End = 2 := Iff.rfl

/-- Equivalently, `E` has complex multiplication iff `E` is an elliptic curve with
`1 < finrank ℤ E.End`. -/
theorem hasComplexMultiplication_iff_lt (E : ComplexTorus.{u}) :
    E.HasComplexMultiplication ↔ E.IsEllipticCurve ∧ 1 < Module.finrank ℤ E.End :=
  ⟨fun ⟨hE, hr⟩ ↦ ⟨hE, by omega⟩, fun ⟨hE, hlt⟩ ↦ ⟨hE, by have := hE.finrank_end_le_two; omega⟩⟩

/-- Isogeny invariance of `IsEllipticCurve`. -/
theorem AreIsogenous.isEllipticCurve_iff {E₁ : ComplexTorus.{u}} {E₂ : ComplexTorus.{v}}
    (h : E₁.AreIsogenous E₂) :
    E₁.IsEllipticCurve ↔ E₂.IsEllipticCurve := by simp [IsEllipticCurve, h.dim_eq]

/-- Isogeny invariance of `HasComplexMultiplication`. -/
theorem AreIsogenous.hasComplexMultiplication_iff {E₁ : ComplexTorus.{u}} {E₂ : ComplexTorus.{v}}
    (h : E₁.AreIsogenous E₂) :
    E₁.HasComplexMultiplication ↔ E₂.HasComplexMultiplication := by
  simp only [HasComplexMultiplication, h.finrank_end_eq]
  rw [h.isEllipticCurve_iff]

/-! #### Concrete `1`-dimensional upper-half-plane tori `ℂ / (ℤ τ + ℤ)` and CM benchmarks -/

/-- The `ℝ`-basis `(τ, 1)` of `ℂ` associated to any `τ : ℂ` with `τ.im ≠ 0`. -/
@[expose] def upperHalfPlaneBasis (τ : ℂ) (hτ : τ.im ≠ 0) : Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun
    { toFun z := ![z.im / τ.im, z.re - z.im * τ.re / τ.im]
      invFun c := (c 0 : ℂ) * τ + (c 1 : ℂ)
      left_inv z := Complex.ext
        (by simp; field_simp [hτ]; ring)
        (by simp; field_simp [hτ])
      right_inv c := by
        ext i; fin_cases i
        · simp [hτ]
        · simp; field_simp [hτ]; ring
      map_add' z₁ z₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r z := by ext i; fin_cases i <;> simp <;> ring }

@[simp] theorem upperHalfPlaneBasis_zero (τ : ℂ) (hτ : τ.im ≠ 0) :
    upperHalfPlaneBasis τ hτ 0 = τ := by
  simp [upperHalfPlaneBasis, Module.Basis.ofEquivFun]

@[simp] theorem upperHalfPlaneBasis_one (τ : ℂ) (hτ : τ.im ≠ 0) :
    upperHalfPlaneBasis τ hτ 1 = 1 := by
  simp [upperHalfPlaneBasis, Module.Basis.ofEquivFun]

/-- The period lattice `ℤ τ + ℤ = span ℤ {τ, 1}` in `ℂ`. -/
@[expose] def upperHalfPlaneLattice (τ : ℂ) : Submodule ℤ ℂ :=
  Submodule.span ℤ ({τ, 1} : Set ℂ)

private lemma range_upperHalfPlaneBasis (τ : ℂ) (hτ : τ.im ≠ 0) :
    Set.range (upperHalfPlaneBasis τ hτ) = {τ, 1} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, upperHalfPlaneBasis_zero, upperHalfPlaneBasis_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_congr eq_comm eq_comm

/-- Membership characterization `z ∈ upperHalfPlaneLattice τ ↔ ∃ a b : ℤ, z = a * τ + b`. -/
theorem mem_upperHalfPlaneLattice_iff {τ z : ℂ} (hτ : τ.im ≠ 0) :
    z ∈ upperHalfPlaneLattice τ ↔ ∃ a b : ℤ, z = (a : ℂ) * τ + (b : ℂ) := by
  let b := upperHalfPlaneBasis τ hτ
  have hlat : upperHalfPlaneLattice τ = Submodule.span ℤ (Set.range b) := by
    rw [upperHalfPlaneLattice, range_upperHalfPlaneBasis τ hτ]
  rw [hlat, b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨c, hc⟩ := h 1
    refine ⟨a, c, ?_⟩
    conv_lhs => rw [← b.sum_repr z]
    simp [Fin.sum_univ_two, b, ← ha, ← hc, Complex.real_smul]
  · rintro ⟨a, c, rfl⟩ i
    have h0 : (a : ℝ) • b 0 + (c : ℝ) • b 1 = (a : ℂ) * τ + (c : ℂ) := by
      simp [b, Complex.real_smul]
    fin_cases i
    · exact ⟨a, by rw [← h0, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; simp⟩
    · exact ⟨c, by rw [← h0, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; simp⟩

/-- The `1`-dimensional complex torus `ℂ / (ℤ τ + ℤ)` for any `τ : ℂ` with `τ.im ≠ 0`. -/
@[expose] def ofUpperHalfPlane (τ : ℂ) (hτ : τ.im ≠ 0) : ComplexTorus.{0} :=
  let b := upperHalfPlaneBasis τ hτ
  have hlat : upperHalfPlaneLattice τ = Submodule.span ℤ (Set.range b) := by
    rw [upperHalfPlaneLattice, range_upperHalfPlaneBasis τ hτ]
  let _ : DiscreteTopology (upperHalfPlaneLattice τ) :=
    hlat ▸ (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range b)))
  { space := ℂ
    lattice := upperHalfPlaneLattice τ
    isZLattice := ⟨by rw [hlat, Submodule.span_span_of_tower, b.span_eq]⟩ }

@[simp, grind =] theorem dim_ofUpperHalfPlane (τ : ℂ) (hτ : τ.im ≠ 0) :
    (ofUpperHalfPlane τ hτ).dim = 1 := by
  simp [dim_def, ofUpperHalfPlane]

theorem isEllipticCurve_ofUpperHalfPlane (τ : ℂ) (hτ : τ.im ≠ 0) :
    (ofUpperHalfPlane τ hτ).IsEllipticCurve := dim_ofUpperHalfPlane τ hτ

/-- **Positive CM witness**: the Gaussian elliptic curve `ℂ / (ℤ i + ℤ)` has complex
multiplication (`finrank ℤ End = 2`, generated by `1` and multiplication by `i`). -/
theorem hasComplexMultiplication_ofUpperHalfPlane_I :
    (ofUpperHalfPlane Complex.I (by simp)).HasComplexMultiplication := by
  let E := ofUpperHalfPlane Complex.I (by simp)
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane Complex.I (by simp)
  refine ⟨hE, le_antisymm hE.finrank_end_le_two ?_⟩
  have hmI : ∀ v ∈ E.lattice, (LinearMap.mulLeft ℂ Complex.I) v ∈ E.lattice := by
    intro v hv
    obtain ⟨a, b, rfl⟩ := (mem_upperHalfPlaneLattice_iff (τ := Complex.I) (by simp)).mp hv
    refine (mem_upperHalfPlaneLattice_iff (τ := Complex.I) (by simp)).mpr ⟨b, -a, ?_⟩
    simp only [LinearMap.mulLeft_apply, Int.cast_neg]
    calc Complex.I * ((a : ℂ) * Complex.I + (b : ℂ))
        = (a : ℂ) * (Complex.I * Complex.I) + (b : ℂ) * Complex.I := by ring
      _ = (b : ℂ) * Complex.I + -(a : ℂ) := by rw [Complex.I_mul_I]; ring
  let mulI : E.End := Hom.ofAnalytic (LinearMap.mulLeft ℂ Complex.I : ℂ →ₗ[ℂ] ℂ) hmI
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] E.End :=
    { toFun c := c 0 • mulI + c 1 • Hom.id E
      map_add' c₁ c₂ := by simp [add_smul]; abel
      map_smul' n c := by simp [mul_smul, smul_add] }
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : (φ c).analyticRep = 0 := by rw [hc, map_zero]
    have h1 : (φ c).analyticRep (1 : ℂ) = 0 := by rw [h0]; rfl
    have hadd : φ c = c 0 • mulI + c 1 • Hom.id E := rfl
    have hmulI_rep : mulI.analyticRep = LinearMap.mulLeft ℂ Complex.I :=
      analyticRep_ofAnalytic _ _
    have hval : (c 0 : ℂ) * Complex.I + (c 1 : ℂ) = 0 := by
      rw [hadd, map_add, map_zsmul, map_zsmul, hmulI_rep, analyticRep_id] at h1
      change (c 0 : ℤ) • (Complex.I * 1) + (c 1 : ℤ) • (1 : ℂ) = 0 at h1
      simpa [zsmul_eq_mul] using h1
    have hc0 : c 0 = 0 := by simpa using congrArg Complex.im hval
    have hc1 : c 1 = 0 := by simpa using congrArg Complex.re hval
    ext i; fin_cases i <;> assumption
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private lemma int_cube_eq_neg_four_mul_cube_imp_zero :
    ∀ n : ℕ, ∀ a d : ℤ, a.natAbs = n → d ^ 3 = -4 * a ^ 3 → a = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a d hn heq
    by_cases ha0 : a = 0
    · exact ha0
    · exfalso
      have heven : ∀ k m : ℤ, k ^ 3 = 2 * m → ∃ k₁ : ℤ, k = 2 * k₁ := fun k m hkm ↦ by
        rcases Int.even_or_odd k with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩
        · exact ⟨k₁, by ring⟩
        · have : (2 * k₁ + 1) ^ 3 = 2 * (4 * k₁ ^ 3 + 6 * k₁ ^ 2 + 3 * k₁) + 1 := by ring
          omega
      obtain ⟨d₁, rfl⟩ := heven d (-2 * a ^ 3) (by omega)
      have ha_cube : a ^ 3 = -2 * d₁ ^ 3 := by
        have h8 : (2 * d₁) ^ 3 = 8 * d₁ ^ 3 := by ring
        rw [h8] at heq; omega
      obtain ⟨a₁, rfl⟩ := heven a (-d₁ ^ 3) (by omega)
      have hd1_cube : d₁ ^ 3 = -4 * a₁ ^ 3 := by
        have h8 : (2 * a₁) ^ 3 = 8 * a₁ ^ 3 := by ring
        rw [h8] at ha_cube; omega
      have ha1_ne : a₁ ≠ 0 := fun h0 ↦ ha0 (by simp [h0])
      exact ha1_ne (ih a₁.natAbs (by omega) a₁ d₁ rfl hd1_cube)

/-- **Negative non-CM witness**: for `τ = 2^(1/3) i`, the elliptic curve `ℂ / (ℤ τ + ℤ)` has
`finrank ℤ End = 1` (`End ≅ ℤ`) and therefore does **not** have complex multiplication. -/
theorem not_hasComplexMultiplication_ofUpperHalfPlane_cbrt_two_mul_I :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ¬ (ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I)
        hτ).HasComplexMultiplication := by
  intro hτ hCM
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hr3 : r ^ 3 = 2 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul zero_le_two]; norm_num
  set τ : ℂ := (r : ℂ) * Complex.I
  let E := ofUpperHalfPlane τ hτ
  have h1_mem : (1 : ℂ) ∈ E.lattice := (mem_upperHalfPlaneLattice_iff hτ).mpr ⟨0, 1, by simp⟩
  have hτ_mem : τ ∈ E.lattice := (mem_upperHalfPlaneLattice_iff hτ).mpr ⟨1, 0, by simp⟩
  have hEnd_eq_zsmul : ∀ f : E.End, ∃ b : ℤ, f = b • Hom.id E := fun f ↦ by
    obtain ⟨a, b, hab⟩ := (mem_upperHalfPlaneLattice_iff hτ).mp (analyticRep_mem_lattice f h1_mem)
    let fA : ℂ →ₗ[ℂ] ℂ := f.analyticRep
    have hA_mul : ∀ z : ℂ, fA z = fA 1 * z := fun z ↦ by
      have hs : fA (z • (1 : ℂ)) = z • fA 1 := fA.map_smul z 1
      simpa [smul_eq_mul, mul_comm] using hs
    obtain ⟨c, d, hcd⟩ := (mem_upperHalfPlaneLattice_iff hτ).mp (analyticRep_mem_lattice f hτ_mem)
    change fA τ = (c : ℂ) * τ + (d : ℂ) at hcd
    change fA 1 = (a : ℂ) * τ + (b : ℂ) at hab
    rw [hA_mul τ, hab] at hcd
    have hre := congrArg Complex.re hcd
    have hre_lhs : (((a : ℂ) * τ + (b : ℂ)) * τ).re = -(a : ℝ) * r ^ 2 := by
      simp [τ, Complex.mul_re]; ring
    have hre_rhs : ((c : ℂ) * τ + (d : ℂ)).re = (d : ℝ) := by simp [τ]
    have had_real : (a : ℝ) * r ^ 2 = -(d : ℝ) := by linarith [hre, hre_lhs, hre_rhs]
    have had_cube_R : ((a : ℝ) * r ^ 2) ^ 3 = (-(d : ℝ)) ^ 3 := congrArg (· ^ 3) had_real
    have hr6 : (r ^ 2) ^ 3 = 4 := by rw [show (r ^ 2) ^ 3 = (r ^ 3) ^ 2 by ring, hr3]; norm_num
    have had_int_R : (d : ℝ) ^ 3 = -4 * (a : ℝ) ^ 3 := by
      have : (a : ℝ) ^ 3 * (r ^ 2) ^ 3 = -(d : ℝ) ^ 3 := by linear_combination had_cube_R
      rw [hr6] at this; linarith
    have had_int : d ^ 3 = -4 * a ^ 3 := by exact_mod_cast had_int_R
    have ha0 : a = 0 := int_cube_eq_neg_four_mul_cube_imp_zero a.natAbs a d rfl had_int
    refine ⟨b, analyticRep_injective E E <| LinearMap.ext fun (z : ℂ) ↦ ?_⟩
    change fA z = ((b • Hom.id E).analyticRep : ℂ →ₗ[ℂ] ℂ) z
    rw [hA_mul z, hab, ha0, map_zsmul, analyticRep_id]
    change ((0 : ℤ) * τ + (b : ℂ)) * z = b • z
    simp [zsmul_eq_mul]
  let zMap : ℤ →ₗ[ℤ] E.End :=
    { toFun b := b • Hom.id E
      map_add' a b := add_zsmul (Hom.id E) a b
      map_smul' a b := mul_zsmul (Hom.id E) a b }
  have hsurj : LinearMap.range zMap = ⊤ := eq_top_iff.mpr fun f _ ↦ by
    obtain ⟨b, rfl⟩ := hEnd_eq_zsmul f; exact ⟨b, rfl⟩
  have hrank_le : Module.finrank ℤ E.End ≤ 1 := by
    calc Module.finrank ℤ E.End = Module.finrank ℤ (LinearMap.range zMap) := by
          rw [hsurj, finrank_top]
      _ ≤ Module.finrank ℤ ℤ := LinearMap.finrank_range_le zMap
      _ = 1 := Module.finrank_self ℤ
  exact absurd (hCM.2.symm.le.trans hrank_le) (by decide)

end ComplexTorus

end PaperLib.AlgebraicGeometry
