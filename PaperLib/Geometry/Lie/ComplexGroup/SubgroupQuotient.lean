/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.ProductCarriers
public import Mathlib.Algebra.Lie.Quotient
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Center
public import TauCeti.Geometry.Lie.Subgroup.ChartedSpace
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.Gluing.Basic

import TauCeti.Geometry.Lie.Exponential.Product.Chart
import TauCeti.Geometry.Lie.Subgroup.LocalSeparation
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Closed Complex Lie Subgroups and Quotient Complex Lie Groups

Closed complex Lie subgroups and quotient complex Lie groups for finite-dimensional complex
analytic Lie groups `[LieGroup 𝓘(ℂ, E) ω G]` under standard Lean axioms.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section
open Filter Function Manifold Set Topology TauCeti.Lie
open scoped ContDiff Manifold Pointwise Topology
noncomputable section
namespace LieGroup

section ExpNaturality
variable {E G E' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']

private lemma eval_realDeriv (Z : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := .of_le le_top
    let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := .of_le le_top
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G))
      (realificationDerivationEquiv Z) : E) = (Z : E) := by
  let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := .of_le le_top
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := .of_le le_top
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E; dsimp only
  rw [realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G)),
    LieEquiv.apply_symm_apply, restrictScalarsLieEquiv_apply,
    TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply, AddEquiv.apply_symm_apply]; rfl

private lemma lieMap_realDeriv
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
    _root_.lieMap (({ toMonoidHom := f, continuous_toFun := hf.continuous } : G →ₜ* G')
        |>.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E')) (realificationDerivationEquiv X) =
      realificationDerivationEquiv
        ((tangentSpaceCast 𝓘(ℂ, E') (f 1) 1) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1 X)) := by
  let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, E') ω G' := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := .of_le le_top
  let _ : LieGroup 𝓘(ℝ, E') (minSmoothness ℝ 3) G' := .of_le le_top
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'; dsimp only
  let φ := ({ toMonoidHom := f, continuous_toFun := hf.continuous } : G →ₜ* G')
    |>.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E')
  have hφ_coe : (φ : G → G') = f := by ext; simp [φ]; rfl
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G))
  let eG' := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E')) (G := G')
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E')) (n := ∞) (by simp) (1 : G'))
  apply eG'.injective
  have hcast : (eG' (_root_.lieMap φ (realificationDerivationEquiv X)) : E') =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (f : G → G') 1 (eG (realificationDerivationEquiv X)) : E') := by
    have h1 := congrArg (fun u : GroupLieAlgebra 𝓘(ℝ, E') G' ↦ (u : E'))
      (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ (realificationDerivationEquiv X))
    rwa [← hφ_coe]
  exact hcast.trans ((congrArg (fun v : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (f : G → G') 1 v : E'))
    (eval_realDeriv X)).trans ((congrArg (fun v : TangentSpace 𝓘(ℝ, E') (f 1) ↦ (v : E'))
      ((hf 1).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ X)).trans
        (eval_realDeriv _).symm))

/-- Holomorphic group homomorphisms intertwine `complexLieExp` via `mfderiv` at `1`. -/
theorem map_complexLieExp
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    f (complexLieExp X) =
      complexLieExp ((tangentSpaceCast 𝓘(ℂ, E') (f 1) 1) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1 X)) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ := t2Space_of_complexLieGroup (E := E') (n := ω) (G := G')
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : BoundarylessManifold 𝓘(ℝ, E') G' := ContMDiffMul.boundarylessManifold
  let φ := ({ toMonoidHom := f, continuous_toFun := hf.continuous } : G →ₜ* G')
    |>.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E')
  have hφ (g : G) : φ g = f g := by simp [φ]; rfl
  rw [complexLieExp_def, complexLieExp_def, ← hφ, _root_.map_lieExp φ, lieMap_realDeriv f hf X]

/-- `ℂ`-Lie algebra homomorphism induced by `mfderiv` at `1` of a holomorphic homomorphism. -/
def complexLieHomOfHolomorphic (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) :
    GroupLieAlgebra 𝓘(ℂ, E) G →ₗ⁅ℂ⁆ GroupLieAlgebra 𝓘(ℂ, E') G' where
  toFun X := (tangentSpaceCast 𝓘(ℂ, E') (f 1) 1) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1 X)
  map_add' X Y := by simp [map_add]
  map_smul' c X := by simp [map_smul]
  map_lie' {X Y} := by
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := .of_le le_top
    let _ : LieGroup 𝓘(ℂ, E') (minSmoothness ℂ 3) G' := .of_le le_top
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
    apply (realificationDerivationEquiv (E := E') (G := G')).injective
    rw [← lieMap_realDeriv f hf ⁅X, Y⁆, realificationDerivationEquiv_lie,
      realificationDerivationEquiv_lie, LieHom.map_lie, lieMap_realDeriv f hf X,
      lieMap_realDeriv f hf Y]

@[simp] theorem complexLieHomOfHolomorphic_apply
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    complexLieHomOfHolomorphic f hf X =
      (tangentSpaceCast 𝓘(ℂ, E') (f 1) 1) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1 X) := by
  simp [complexLieHomOfHolomorphic]

/-- Reformulation of `map_complexLieExp` via `complexLieHomOfHolomorphic`. -/
theorem map_complexLieExp_hom
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    f (complexLieExp X) = complexLieExp (complexLieHomOfHolomorphic f hf X) := by
  rw [complexLieHomOfHolomorphic_apply]; exact map_complexLieExp f hf X
end ExpNaturality

section SubgroupDefs
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- Closed subgroup `H ≤ G` whose real one-parameter subgroups extend over `ℂ`. -/
def IsComplexLieSubgroup (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ ∀ X : GroupLieAlgebra 𝓘(ℂ, E) G,
    (∀ t : ℝ, complexLieExp (t • X) ∈ H) → ∀ z : ℂ, complexLieExp (z • X) ∈ H

private lemma mem_realLieSubalgebra_iff {H : Subgroup G} (hclosed : IsClosed (H : Set G))
    (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    realificationDerivationEquiv X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) H ↔
      ∀ t : ℝ, complexLieExp (t • X) ∈ H := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  dsimp only; rw [mem_lieSubalgebraOfSubgroup hclosed]
  exact forall_congr' fun _ ↦ by rw [complexLieExp_def, map_smul]

/-- The `ℂ`-Lie subalgebra of `GroupLieAlgebra 𝓘(ℂ, E) G` of a closed complex Lie subgroup `H`. -/
def complexLieSubalgebra (H : Subgroup G) (hH : IsComplexLieSubgroup E H) :
    LieSubalgebra ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) where
  carrier := {X | ∀ z : ℂ, complexLieExp (z • X) ∈ H}
  zero_mem' _ := by simp [H.one_mem]
  add_mem' {X Y} hX hY := by
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    refine hH.2 _ ((mem_realLieSubalgebra_iff E hH.1 _).mp ?_); rw [map_add]
    exact (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) H).add_mem
      ((mem_realLieSubalgebra_iff E hH.1 X).mpr fun t ↦ by simpa [Complex.real_smul] using hX t)
      ((mem_realLieSubalgebra_iff E hH.1 Y).mpr fun t ↦ by simpa [Complex.real_smul] using hY t)
  smul_mem' w {_} hX z := by rw [smul_smul]; exact hX (z * w)
  lie_mem' {X Y} hX hY := by
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := .of_le le_top
    let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    refine hH.2 _ ((mem_realLieSubalgebra_iff E hH.1 _).mp ?_)
    rw [realificationDerivationEquiv_lie]
    exact (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) H).lie_mem
      ((mem_realLieSubalgebra_iff E hH.1 X).mpr fun t ↦ by simpa [Complex.real_smul] using hX t)
      ((mem_realLieSubalgebra_iff E hH.1 Y).mpr fun t ↦ by simpa [Complex.real_smul] using hY t)
end SubgroupDefs

section Subgroups
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- Definitional unfolding of `LieGroup.IsComplexLieSubgroup`. -/
theorem isComplexLieSubgroup_def (H : Subgroup G) :
    IsComplexLieSubgroup E H = (IsClosed (H : Set G) ∧ ∀ X : GroupLieAlgebra 𝓘(ℂ, E) G,
      (∀ t : ℝ, complexLieExp (t • X) ∈ H) → ∀ z : ℂ, complexLieExp (z • X) ∈ H) := by rfl

/-- Characterization of `LieGroup.IsComplexLieSubgroup`. -/
@[simp, grind =] theorem isComplexLieSubgroup_iff {H : Subgroup G} :
    IsComplexLieSubgroup E H ↔ IsClosed (H : Set G) ∧ ∀ X : GroupLieAlgebra 𝓘(ℂ, E) G,
      (∀ t : ℝ, complexLieExp (t • X) ∈ H) → ∀ z : ℂ, complexLieExp (z • X) ∈ H := Iff.rfl

@[simp] theorem mem_complexLieSubalgebra_iff {H : Subgroup G} {hH : IsComplexLieSubgroup E H}
    {X : GroupLieAlgebra 𝓘(ℂ, E) G} :
    X ∈ complexLieSubalgebra E H hH ↔ ∀ z : ℂ, complexLieExp (z • X) ∈ H := Iff.rfl

/-- Membership in `complexLieSubalgebra` is equivalent to real one-parameter membership. -/
theorem mem_complexLieSubalgebra_iff_real {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    {X : GroupLieAlgebra 𝓘(ℂ, E) G} :
    X ∈ complexLieSubalgebra E H hH ↔ ∀ t : ℝ, complexLieExp (t • X) ∈ H :=
  ⟨fun h t ↦ by simpa [Complex.real_smul] using h t, hH.2 X⟩

namespace IsComplexLieSubgroup
/-- Closed `ℂ`-submodule of `E` corresponding to `complexLieSubalgebra E H hH`. -/
def modelSubmodule {H : Subgroup G} (hH : IsComplexLieSubgroup E H) : Submodule ℂ E :=
  (complexLieSubalgebra E H hH).toSubmodule.comap
    (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearMap

@[simp] theorem mem_modelSubmodule_iff {H : Subgroup G} (hH : IsComplexLieSubgroup E H) {v : E} :
    v ∈ hH.modelSubmodule ↔
      (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm v ∈ complexLieSubalgebra E H hH := Iff.rfl

/-- `hH.modelSubmodule` is closed in `E`, equipping `E ⧸ hH.modelSubmodule` with a norm. -/
instance instIsClosedModelSubmodule {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    IsClosed (hH.modelSubmodule : Set E) := hH.modelSubmodule.isClosed_of_finiteDimensional
end IsComplexLieSubgroup

/-- The whole group `⊤ : Subgroup G` is a closed complex Lie subgroup. -/
theorem isComplexLieSubgroup_top : IsComplexLieSubgroup E (⊤ : Subgroup G) :=
  ⟨isClosed_univ, fun _ _ _ ↦ Subgroup.mem_top _⟩

/-- Every closed discrete subgroup of a complex Lie group is a closed complex Lie subgroup. -/
theorem isComplexLieSubgroup_of_discrete {H : Subgroup G} (hclosed : IsClosed (H : Set G))
    [DiscreteTopology H] : IsComplexLieSubgroup E H := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  refine ⟨hclosed, fun X hX z ↦ ?_⟩
  have hbot := (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := 𝓘(ℝ, E)) hclosed).mp
    inferInstance
  have hmem := (mem_realLieSubalgebra_iff E hclosed X).mpr hX
  rw [hbot, LieSubalgebra.mem_bot] at hmem
  simp [(realificationDerivationEquiv (E := E) (G := G)).injective
    (hmem.trans (map_zero _).symm), H.one_mem]

/-- The trivial subgroup `⊥ : Subgroup G` is a closed complex Lie subgroup. -/
theorem isComplexLieSubgroup_bot : IsComplexLieSubgroup E (⊥ : Subgroup G) :=
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  isComplexLieSubgroup_of_discrete (by simp)

/-- Arbitrary intersections of closed complex Lie subgroups are closed complex Lie subgroups. -/
theorem isComplexLieSubgroup_sInf {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, IsComplexLieSubgroup E H) : IsComplexLieSubgroup E (sInf S) :=
  ⟨Subgroup.coe_sInf S ▸ isClosed_biInter fun H hH ↦ (hS H hH).1, fun X hX z ↦
    Subgroup.mem_sInf.mpr fun H hH ↦ (hS H hH).2 X (fun t ↦ Subgroup.mem_sInf.mp (hX t) H hH) z⟩

/-- Binary intersection of closed complex Lie subgroups is a closed complex Lie subgroup. -/
theorem IsComplexLieSubgroup.inf {H₁ H₂ : Subgroup G} (h₁ : IsComplexLieSubgroup E H₁)
    (h₂ : IsComplexLieSubgroup E H₂) : IsComplexLieSubgroup E (H₁ ⊓ H₂) :=
  ⟨h₁.1.inter h₂.1, fun X hX z ↦ ⟨h₁.2 X (fun t ↦ (hX t).1) z, h₂.2 X (fun t ↦ (hX t).2) z⟩⟩

/-- Preimage of a closed complex Lie subgroup under a holomorphic group homomorphism. -/
theorem IsComplexLieSubgroup.comap {E' G' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    {H' : Subgroup G'} (hH' : IsComplexLieSubgroup E' H') (f : G →* G')
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) : IsComplexLieSubgroup E (H'.comap f) := by
  refine ⟨hH'.1.preimage hf.continuous, fun X hX z ↦ Subgroup.mem_comap.mpr ?_⟩
  let df := complexLieHomOfHolomorphic f hf
  have hreal (t : ℝ) : complexLieExp (t • df X) ∈ H' := by
    have ht := Subgroup.mem_comap.mp (hX t)
    have hlin : df (t • X) = t • df X := by simpa [Complex.real_smul] using map_smul df (t : ℂ) X
    rwa [map_complexLieExp_hom f hf (t • X), hlin] at ht
  have hz := hH'.2 (df X) hreal z
  rwa [← map_smul df z X, ← map_complexLieExp_hom f hf (z • X)] at hz

/-- Kernel of a holomorphic group homomorphism is a closed complex Lie subgroup. -/
theorem isComplexLieSubgroup_ker {E' G' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) : IsComplexLieSubgroup E f.ker :=
  (isComplexLieSubgroup_bot (E := E') (G := G')).comap f hf

/-- On a preconnected complex Lie group `G`, `Subgroup.center G` is `(adjointRepComplex).ker`. -/
theorem center_eq_ker_adjointRepComplex [PreconnectedSpace G] :
    Subgroup.center G = (adjointRepComplex (E := E) (G := G)).ker := by
  let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := .of_le le_top
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := .of_le le_top
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := .of_le le_top
  ext g
  rw [mem_center_iff_forall_Ad_apply_eq_self (I := 𝓘(ℝ, E)), MonoidHom.mem_ker, Units.ext_iff]
  have hint (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
      Ad (I := 𝓘(ℝ, E)) g (realificationDerivationEquiv X) =
        realificationDerivationEquiv (adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g X) := by
    let h1 := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G)
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G) h1
    apply e.injective
    have he1 (Z : GroupLieAlgebra 𝓘(ℝ, E) G) : e (tangentToLeftInvariantDerivation Z) = Z := by
      rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply h1]
      exact LieEquiv.apply_symm_apply _ _
    rw [← tangentAd_apply (I := 𝓘(ℂ, E)) g X, realificationDerivationEquiv_apply,
      realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
      realificationDerivationLieEquiv_apply]
    change e (Ad (I := 𝓘(ℝ, E)) g (tangentToLeftInvariantDerivation _)) =
      e (tangentToLeftInvariantDerivation _)
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, he1, he1]
    exact (restrictScalarsLieEquiv_tangentAd ℝ (E := E) (G := G) g X).symm
  refine ⟨fun hAd ↦ ?_, fun hg D ↦ ?_⟩
  · ext v; simp only [coe_adjointRepComplex_apply, Units.val_one, one_apply_eq_self]
    exact congrArg (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G))
      ((realificationDerivationEquiv (E := E) (G := G)).injective
        ((hint ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm v)).symm.trans (hAd _)))
  · obtain ⟨X, rfl⟩ := (realificationDerivationEquiv (E := E) (G := G)).surjective D
    rw [hint]; congr 1
    exact DFunLike.congr_fun (by simpa [coe_adjointRepComplex_apply] using hg) X

/-- On a preconnected complex Lie group `G`, `Subgroup.center G` is a complex Lie subgroup. -/
theorem isComplexLieSubgroup_center [PreconnectedSpace G] :
    IsComplexLieSubgroup E (Subgroup.center G) :=
  let _ : CompleteSpace (E →L[ℂ] E) := FiniteDimensional.completeSpace ℂ _
  center_eq_ker_adjointRepComplex (E := E) (G := G) ▸
    isComplexLieSubgroup_ker (adjointRepComplex (E := E) (G := G))
      (mdifferentiable_adjointRepComplex (E := E) (G := G))
end Subgroups

section EmbeddedSubgroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

private def expModel (v : E) : G := complexLieExp ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm v)

@[simp] private lemma expModel_zero : expModel (E := E) (G := G) 0 = 1 := by simp [expModel]

private lemma contMDiff_expModel : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (expModel (E := E) (G := G)) :=
  (mdifferentiable_complexLieExp (E := E) (G := G)).contMDiff (n := ω)

private def prodExp {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (F' : Submodule ℂ E) (p : hH.modelSubmodule × F') : G :=
  expModel (G := G) p.1.val * expModel (G := G) p.2.val

private lemma contMDiff_prodExp {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (F' : Submodule ℂ E) : ContMDiff 𝓘(ℂ, hH.modelSubmodule × F') 𝓘(ℂ, E) ω (prodExp hH F') :=
  (contMDiff_expModel.comp (hH.modelSubmodule.subtypeL.contDiff.comp contDiff_fst).contMDiff).mul
    (contMDiff_expModel.comp (F'.subtypeL.contDiff.comp contDiff_snd).contMDiff)

private theorem exists_sliceChart {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    {F' : Submodule ℂ E} (hcompl : IsCompl hH.modelSubmodule F') :
    ∃ Φ : OpenPartialHomeomorph G (hH.modelSubmodule × F'), (1 : G) ∈ Φ.source ∧ Φ 1 = 0 ∧
      (∀ w ∈ Φ.target, Φ.symm w = prodExp hH F' w) ∧
      TauCeti.IsSliceChart Φ ((Set.univ : Set hH.modelSubmodule) ×ˢ ({0} : Set F')) (H : Set G) ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, hH.modelSubmodule × F') ω Φ Φ.source ∧
      ContMDiffOn 𝓘(ℂ, hH.modelSubmodule × F') 𝓘(ℂ, E) ω Φ.symm Φ.target := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let W := hH.modelSubmodule × F'
  let L0 : E ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv.restrictScalars ℝ |>.trans
      (realificationDerivationEquiv (E := E) (G := G))
  let pR := (hH.modelSubmodule.restrictScalars ℝ).map L0.toLinearMap
  let qR := (F'.restrictScalars ℝ).map L0.toLinearMap
  have hcomplR : IsCompl pR qR := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr fun D _ ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      simp [Submodule.disjoint_def.mp hcompl.disjoint u hu (L0.injective huv.symm ▸ hv)]
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
        (show L0.symm D ∈ hH.modelSubmodule ⊔ F' by rw [hcompl.sup_eq_top]; trivial)
      exact Submodule.mem_sup.mpr ⟨L0 u, ⟨u, hu, rfl⟩, L0 v, ⟨v, hv, rfl⟩,
        by rw [← map_add, huv, L0.apply_symm_apply]⟩
  let eProd : W ≃L[ℝ] (pR × qR) :=
    ((L0.submoduleMap (hH.modelSubmodule.restrictScalars ℝ)).prodCongr
      (L0.submoduleMap (F'.restrictScalars ℝ))).toContinuousLinearEquiv
  have hcomp_eq : prodExp hH F' = Submodule.lieExpMulLieExp pR qR ∘ eProd := by
    ext ⟨u, v⟩; rw [Function.comp_apply, Submodule.lieExpMulLieExp_apply, prodExp,
      expModel, expModel, complexLieExp_def, complexLieExp_def]; rfl
  have hdR0 := Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl
    (I := 𝓘(ℝ, E)) (G := G) pR qR hcomplR
  have hdR : IsLocalDiffeomorphAt 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ (prodExp hH F') 0 := hcomp_eq ▸
    ((eProd.toDiffeomorph.isLocalDiffeomorph 0).comp_iff_right).mpr
      (by simpa using hdR0)
  have hcdiff := contMDiff_prodExp hH F'
  have hres :=
    ((hcdiff.mdifferentiable (by simp)) 0).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ
  have hbijC : Function.Bijective (mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) (prodExp hH F') 0) :=
    (funext fun z ↦ (hres z).symm :
      (mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) (prodExp hH F') 0 : TangentSpace 𝓘(ℂ, W) (0 : W) → _) =
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) (prodExp hH F') 0 : _ → E)) ▸
      (hdR.mfderivToContinuousLinearEquiv (by simp)).bijective
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, W) (0 : W)) :=
    inferInstanceAs (FiniteDimensional ℂ W)
  let _ : NormedAddCommGroup (TangentSpace 𝓘(ℂ, W) (0 : W)) :=
    inferInstanceAs (NormedAddCommGroup W)
  let _ : NormedSpace ℂ (TangentSpace 𝓘(ℂ, W) (0 : W)) := inferInstanceAs (NormedSpace ℂ W)
  let _ : NormedAddCommGroup (TangentSpace 𝓘(ℂ, E) (prodExp hH F' 0)) :=
    inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℂ (TangentSpace 𝓘(ℂ, E) (prodExp hH F' 0)) :=
    inferInstanceAs (NormedSpace ℂ E)
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ, W) 𝓘(ℂ, E) ω (prodExp hH F') 0 :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hcdiff.contMDiffOn isOpen_univ (Set.mem_univ 0)
      BoundarylessManifold.isInteriorPoint (by simp) (e := (LinearEquiv.ofBijective
        (mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) (prodExp hH F') 0).toLinearMap hbijC
        |>.toContinuousLinearEquiv)) rfl
  have hdisj : Disjoint qR (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) H).toSubmodule := by
    rw [Submodule.disjoint_def]; rintro _ ⟨v, hvF', rfl⟩ hmem
    have hvF : v ∈ hH.modelSubmodule := by
      rw [IsComplexLieSubgroup.mem_modelSubmodule_iff, mem_complexLieSubalgebra_iff_real hH]
      exact (mem_realLieSubalgebra_iff E hH.1 _).mp hmem
    simp [Submodule.disjoint_def.mp hcompl.symm.disjoint v hvF' hvF]
  obtain ⟨ε₀, hε₀, hsepR⟩ :=
    exists_pos_forall_norm_lt_lieExp_mem_iff_eq_zero_of_disjoint (I := 𝓘(ℝ, E)) hH.1 qR hdisj
  let L0_clm : E →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G := L0.toLinearMap.toContinuousLinearMap
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    ((L0_clm.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε₀))
  have hsep (v : F') (hv : ‖v‖ < ε) : expModel (G := G) v.val ∈ H ↔ v = 0 := by
    have hnormL : ‖L0 v.val‖ < ε₀ := by
      simpa [Metric.mem_ball, dist_zero_right, L0_clm] using
        hε_sub (by simpa [Metric.mem_ball, dist_zero_right] using hv)
    rw [expModel, complexLieExp_def]; change lieExp (I := 𝓘(ℝ, E)) (L0 v.val) ∈ H ↔ v = 0
    rw [hsepR (L0 v.val) ⟨v.val, v.property, rfl⟩ hnormL]
    exact ⟨fun h0 ↦ Subtype.ext (L0.injective (h0.trans (map_zero L0).symm)),
      fun h0 ↦ by simp [h0]⟩
  let Φ₀ := hf.localInverse.toOpenPartialHomeomorph
  have hprod0 : prodExp hH F' 0 = 1 := by simp [prodExp]
  have hΦ₀_symm (w) (hw : w ∈ Φ₀.target) : Φ₀.symm w = prodExp hH F' w := by
    have hr := hf.localInverse_right_inv (Φ₀.map_target hw)
    change prodExp hH F' (Φ₀ (Φ₀.symm w)) = Φ₀.symm w at hr
    rw [Φ₀.right_inv hw] at hr; exact hr.symm
  let e := Φ₀.symm.restrOpen (Φ₀.target ∩ (Set.univ ×ˢ Metric.ball (0 : F') ε))
    (Φ₀.open_target.inter (isOpen_univ.prod Metric.isOpen_ball))
  let Φ := e.symm
  have h0_e : (0 : W) ∈ e.source :=
    ⟨hf.localInverse_mem_target, hf.localInverse_mem_target, trivial, Metric.mem_ball_self hε⟩
  have he0 : e 0 = 1 := (hΦ₀_symm 0 hf.localInverse_mem_target).trans hprod0
  refine ⟨Φ, he0 ▸ e.map_source h0_e, he0 ▸ e.left_inv h0_e, fun w hw ↦ hΦ₀_symm w hw.1,
    TauCeti.isSliceChart_iff.2 fun x hx ↦ ?_,
    hf.localInverse.contMDiffOn_toFun.mono fun x hx ↦
      e.right_inv hx ▸ Φ₀.map_target (e.map_target hx).1,
    hf.localInverse.contMDiffOn_invFun.mono fun _ hw ↦ hw.1⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff, SetLike.mem_coe]
  have hw := Φ.map_source hx
  have hright : prodExp hH F' (Φ x) = x := (hΦ₀_symm (Φ x) hw.1).symm.trans (e.right_inv hx)
  have huH : expModel (G := G) (Φ x).1.val ∈ H := by simpa [expModel] using (Φ x).1.property (1 : ℂ)
  refine ⟨fun hxH ↦ (hsep (Φ x).2 (by simpa [Metric.mem_ball, dist_zero_right] using hw.2.2.2)).mp
    (eq_inv_mul_iff_mul_eq.2 hright ▸ H.mul_mem (H.inv_mem huH) hxH),
    fun hv0 ↦ by rw [← hright, prodExp, hv0]; simpa using huH⟩

namespace IsComplexLieSubgroup
private def sliceCompl {H : Subgroup G} (hH : IsComplexLieSubgroup E H) : Submodule ℂ E :=
  (Submodule.exists_isCompl hH.modelSubmodule).choose

private lemma sliceCompl_isCompl {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    IsCompl hH.modelSubmodule hH.sliceCompl :=
  (Submodule.exists_isCompl hH.modelSubmodule).choose_spec

private def sliceChart {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    OpenPartialHomeomorph G (hH.modelSubmodule × hH.sliceCompl) :=
  (exists_sliceChart hH hH.sliceCompl_isCompl).choose

private lemma sliceChart_spec {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    (1 : G) ∈ hH.sliceChart.source ∧ hH.sliceChart 1 = 0 ∧
    (∀ w ∈ hH.sliceChart.target, hH.sliceChart.symm w = prodExp hH hH.sliceCompl w) ∧
    TauCeti.IsSliceChart hH.sliceChart
      ((Set.univ : Set hH.modelSubmodule) ×ˢ ({0} : Set hH.sliceCompl)) (H : Set G) ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, hH.modelSubmodule × hH.sliceCompl) ω
      hH.sliceChart hH.sliceChart.source ∧
    ContMDiffOn 𝓘(ℂ, hH.modelSubmodule × hH.sliceCompl) 𝓘(ℂ, E) ω
      hH.sliceChart.symm hH.sliceChart.target :=
  (exists_sliceChart hH hH.sliceCompl_isCompl).choose_spec

private lemma contMDiffAt_mul_symm {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (g : G) {y : hH.modelSubmodule} (hy : (y, (0 : hH.sliceCompl)) ∈ hH.sliceChart.target) :
    ContMDiffAt 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) ω
      (fun z : hH.modelSubmodule ↦ g * hH.sliceChart.symm (z, 0)) y :=
  have hzero : ContMDiff 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, hH.modelSubmodule × hH.sliceCompl) ω
      (fun z ↦ (z, (0 : hH.sliceCompl))) := (contDiff_id.prodMk contDiff_const).contMDiff
  contMDiff_mul_left.contMDiffAt.comp y
    ((hH.sliceChart_spec.2.2.2.2.2.contMDiffAt (hH.sliceChart.open_target.mem_nhds hy)).comp y
      hzero.contMDiffAt)

/-- Canonical `ChartedSpace hH.modelSubmodule H` on a closed complex Lie subgroup `H ≤ G`. -/
@[instance_reducible] def chartedSpace {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    ChartedSpace hH.modelSubmodule H :=
  let _ := continuousMul_of_contMDiffMul 𝓘(ℂ, E) ω (G := G)
  Subgroup.chartedSpaceOfIsSliceChart H hH.sliceChart hH.sliceChart_spec.2.2.2.1
    hH.sliceChart_spec.1

/-- Canonical complex analytic (`C^ω`) manifold structure on a closed complex Lie subgroup `H`. -/
theorem isManifold {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := hH.chartedSpace; IsManifold 𝓘(ℂ, hH.modelSubmodule) ω H := by
  let _ := continuousMul_of_contMDiffMul 𝓘(ℂ, E) ω (G := G); let _ := hH.chartedSpace
  dsimp only; obtain ⟨h1, _, _, hslice, he, _⟩ := hH.sliceChart_spec
  refine isManifold_of_contDiffOn 𝓘(ℂ, hH.modelSubmodule) ω H ?_
  rw [Subgroup.chartedSpaceOfIsSliceChart_atlas H hH.sliceChart hslice h1]
  rintro _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def,
    id_eq, preimage_id_eq, range_id, inter_univ]
  intro y hy; rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have hyt : (y, (0 : hH.sliceCompl)) ∈ hH.sliceChart.target := by
    rw [Subgroup.preferredSliceChart_target] at hy; exact hy.1
  let pG := Subgroup.preferredSliceChart H hH.sliceChart hslice g
  have hzs : (k : G)⁻¹ * ((g : G) * hH.sliceChart.symm (y, 0)) ∈ hH.sliceChart.source := by
    have hd : (k : G)⁻¹ * ((↑(pG.symm y) : G)) ∈ hH.sliceChart.source := by
      simpa only [pG, Subgroup.preferredSliceChart_source,
        Homeomorph.transOpenPartialHomeomorph_source, Set.mem_preimage,
        Homeomorph.smul_symm_apply, smul_eq_mul] using hy.2
    rwa [Subgroup.coe_preferredSliceChart_symm_apply H hH.sliceChart hslice g hyt] at hd
  have hcoord := (he.contMDiffAt (hH.sliceChart.open_source.mem_nhds hzs)).comp y
    (contMDiff_mul_left.contMDiffAt.comp y (hH.contMDiffAt_mul_symm g hyt))
  exact hcoord.contDiffAt.fst.contDiffWithinAt.congr_of_mem
    (fun z hz ↦ Subgroup.preferredSliceChart_transition_apply H hH.sliceChart hslice g k hz) hy

/-- The subgroup inclusion `Subtype.val : H → G` is complex analytic (`C^ω`). -/
theorem contMDiff_subtypeVal {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := hH.chartedSpace
    ContMDiff 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) ω (Subtype.val : H → G) := by
  let _ := continuousMul_of_contMDiffMul 𝓘(ℂ, E) ω (G := G); let _ := hH.chartedSpace
  dsimp only; obtain ⟨h1, _, _, hslice, _, _⟩ := hH.sliceChart_spec
  intro g; rw [contMDiffAt_iff_source]
  let pChart := Subgroup.preferredSliceChart H hH.sliceChart hslice g
  have hchart := Subgroup.chartedSpaceOfIsSliceChart_chartAt H hH.sliceChart hslice h1 g
  have hgt : pChart g ∈ pChart.target := by
    have hg := mem_extChartAt_target (I := 𝓘(ℂ, hH.modelSubmodule)) g
    rw [extChartAt, hchart, OpenPartialHomeomorph.extend_target] at hg; exact hg.1
  have hgt' : (pChart g, (0 : hH.sliceCompl)) ∈ hH.sliceChart.target := by
    simpa only [pChart, Subgroup.preferredSliceChart_target, Set.mem_preimage] using hgt
  have hbase : extChartAt 𝓘(ℂ, hH.modelSubmodule) g g = pChart g := by
    simp [extChartAt, hchart, pChart]
  rw [hbase]; refine (hH.contMDiffAt_mul_symm g
    hgt').contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨_, rfl⟩
  filter_upwards [nhdsWithin_le_nhds (pChart.open_target.mem_nhds hgt)] with y hy
  simpa [extChartAt, hchart, pChart, hy] using Subgroup.coe_preferredSliceChart_symm_apply H
    hH.sliceChart hslice g (by simpa [pChart, Subgroup.preferredSliceChart_target] using hy)

/-- The subgroup inclusion `Subtype.val : H → G` is holomorphic. -/
theorem mdifferentiable_subtypeVal {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := hH.chartedSpace
    MDifferentiable 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) (Subtype.val : H → G) :=
  let _ := hH.chartedSpace; hH.contMDiff_subtypeVal.mdifferentiable (by simp)

/-- `f : M → H` is holomorphic iff `Subtype.val ∘ f : M → G` is holomorphic. -/
theorem mdifferentiable_into_iff {E₀ H₀ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H) {f : M → H} :
    let _ := hH.chartedSpace; MDifferentiable J 𝓘(ℂ, hH.modelSubmodule) f ↔
      MDifferentiable J 𝓘(ℂ, E) ((Subtype.val : H → G) ∘ f) := by
  let _ := continuousMul_of_contMDiffMul 𝓘(ℂ, E) ω (G := G); let _ := hH.chartedSpace
  let _ : IsManifold 𝓘(ℂ, hH.modelSubmodule) ω H := hH.isManifold
  let _ : IsManifold 𝓘(ℂ, hH.modelSubmodule) 1 H := .of_le le_top
  dsimp only; obtain ⟨h1, _, _, hslice, he, _⟩ := hH.sliceChart_spec
  refine ⟨fun hf ↦ hH.mdifferentiable_subtypeVal.comp hf, fun hf x ↦ ?_⟩
  have hfc : Continuous f := hf.continuous.subtype_mk fun y ↦ (f y).property
  rw [mdifferentiableAt_iff_target_of_mem_source (mem_chart_source hH.modelSubmodule (f x))]
  refine ⟨hfc.continuousAt, ?_⟩
  have htr : MDifferentiableAt J 𝓘(ℂ, E) (fun y ↦ ((f x : H) : G)⁻¹ * (f y : G)) x :=
    ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := ((f x : H) : G)⁻¹)).mdifferentiable
      (by simp) _).comp x (hf x)
  have h1' : ((f x : H) : G)⁻¹ * (f x : G) ∈ hH.sliceChart.source := by simpa using h1
  have he1 := (he.contMDiffAt (hH.sliceChart.open_source.mem_nhds h1')).mdifferentiableAt (by simp)
  have hcoord : MDifferentiableAt J 𝓘(ℂ, hH.modelSubmodule)
      (fun y ↦ (hH.sliceChart (((f x : H) : G)⁻¹ * (f y : G))).1) x :=
    ((contDiff_fst.contMDiff (n := ω)).mdifferentiable (by simp) _).comp x (he1.comp x htr)
  let pChart := Subgroup.preferredSliceChart H hH.sliceChart hslice (f x)
  have hfx : f x ∈ pChart.source := by
    dsimp only [pChart]
    rw [← Subgroup.chartedSpaceOfIsSliceChart_chartAt H hH.sliceChart hslice h1]
    exact mem_chart_source hH.modelSubmodule (f x)
  refine hcoord.congr_of_eventuallyEq ?_
  filter_upwards [hfc.continuousAt (pChart.open_source.mem_nhds hfx)] with _ _
  simp [extChartAt, Subgroup.chartedSpaceOfIsSliceChart_chartAt]

/-- Canonical complex analytic Lie group structure on a closed complex Lie subgroup `H ≤ G`. -/
theorem lieGroup {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := hH.chartedSpace; LieGroup 𝓘(ℂ, hH.modelSubmodule) ω H := by
  let _ := hH.chartedSpace; let _ : IsManifold 𝓘(ℂ, hH.modelSubmodule) ω H := hH.isManifold
  dsimp only
  have hmul := (hH.mdifferentiable_into_iff (f := fun p : H × H ↦ p.1 * p.2)).mpr
    (((hH.contMDiff_subtypeVal.comp contMDiff_fst).mul
      (hH.contMDiff_subtypeVal.comp contMDiff_snd)).mdifferentiable (by simp))
  have hinv := (hH.mdifferentiable_into_iff (f := fun x : H ↦ x⁻¹)).mpr
    (((_root_.contMDiff_inv 𝓘(ℂ, E) ω).comp hH.contMDiff_subtypeVal).mdifferentiable (by simp))
  exact { contMDiff_mul := hmul.contMDiff, contMDiff_inv := hinv.contMDiff }

/-- Inclusion `Subtype.val : H → G` of a closed complex Lie subgroup is a closed embedding. -/
theorem isClosedEmbedding_subtypeVal {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    Topology.IsClosedEmbedding (Subtype.val : H → G) := hH.1.isClosedEmbedding_subtypeVal

/-- The differential of `Subtype.val : H → G` is injective at every point `k : H`. -/
theorem injective_mfderiv_subtypeVal {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (k : H) :
    let _ := hH.chartedSpace
    Function.Injective (mfderiv 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) (Subtype.val : H → G) k) := by
  let _ := continuousMul_of_contMDiffMul 𝓘(ℂ, E) ω (G := G); let _ := hH.chartedSpace
  let _ : IsManifold 𝓘(ℂ, hH.modelSubmodule) ω H := hH.isManifold
  let _ : IsManifold 𝓘(ℂ, hH.modelSubmodule) 1 H := .of_le le_top
  dsimp only; obtain ⟨h1, _, _, hslice, he, _⟩ := hH.sliceChart_spec
  let r : G → hH.modelSubmodule := fun x ↦ (hH.sliceChart ((k : G)⁻¹ * x)).1
  have hr : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, hH.modelSubmodule) r (k : G) :=
    (((contDiff_fst.contMDiff (n := ω)).contMDiffAt.comp _
      ((he.contMDiffAt (hH.sliceChart.open_source.mem_nhds (by simpa using h1))).comp _
        contMDiff_mul_left.contMDiffAt)).mdifferentiableAt (by simp))
  have hcomp : r ∘ (Subtype.val : H → G) = ⇑(chartAt hH.modelSubmodule k) := by
    funext x; rw [Subgroup.chartedSpaceOfIsSliceChart_chartAt H hH.sliceChart hslice h1 k,
      Subgroup.preferredSliceChart_apply]; rfl
  intro v w hvw; have hmf := mfderiv_comp k hr (hH.mdifferentiable_subtypeVal k)
  rw [hcomp, mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source hH.modelSubmodule k)] at hmf
  have hid (u : TangentSpace 𝓘(ℂ, hH.modelSubmodule) k) :
      u = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, hH.modelSubmodule) r (k : G)
        (mfderiv 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) Subtype.val k u) :=
    (tangentCoordChange_self (I := 𝓘(ℂ, hH.modelSubmodule)) (v := u)
      (mem_extChartAt_source k)).symm.trans (DFunLike.congr_fun hmf u)
  exact (hid v).trans
    ((congrArg (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, hH.modelSubmodule) r (k : G)) hvw).trans (hid w).symm)

/-- Every closed complex Lie subgroup of a Stein complex Lie group is a Stein manifold. -/
theorem isSteinManifold {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    [AlgebraicGeometry.IsSteinManifold E G] :
    let _ := hH.chartedSpace; AlgebraicGeometry.IsSteinManifold hH.modelSubmodule H :=
  let _ := hH.chartedSpace
  AlgebraicGeometry.isSteinManifold_closed_holomorphic_immersion hH.mdifferentiable_subtypeVal
    hH.isClosedEmbedding_subtypeVal hH.injective_mfderiv_subtypeVal

private lemma mem_connComp_exp {H : Subgroup G} {X : GroupLieAlgebra 𝓘(ℂ, E) G}
    (hX : ∀ w : ℂ, complexLieExp (w • X) ∈ H) (z : ℂ) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
    complexLieExp (z • X) ∈ (Subgroup.connectedComponentOfOne H).map H.subtype := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  have heq : (fun w : ℂ ↦ complexLieExp (w • X)) =
      fun w : ℂ ↦ expModel (G := G) (w • tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) X) := by
    ext w; simp [expModel, map_smul]
  have hcont : Continuous (fun w : ℂ ↦ complexLieExp (w • X)) := by
    rw [heq]; exact contMDiff_expModel.continuous.comp (continuous_id.smul continuous_const)
  let γ : ℂ → H := fun w ↦ ⟨complexLieExp (w • X), hX w⟩
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
  have hmem : γ z ∈ connectedComponent (1 : H) := by
    rw [← hγ0]; exact (hcont.subtype_mk hX).mapsTo_connectedComponent 0
      (PreconnectedSpace.connectedComponent_eq_univ (0 : ℂ) ▸ Set.mem_univ z)
  exact Subgroup.mem_map.mpr ⟨γ z, hmem, rfl⟩

/-- The identity component of `H` in `G` is itself a closed complex Lie subgroup of `G`. -/
theorem connectedComponentOfOne {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
    IsComplexLieSubgroup E ((Subgroup.connectedComponentOfOne H).map H.subtype) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  refine ⟨Subgroup.coe_map H.subtype _ ▸
    hH.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
    fun X hX z ↦ mem_connComp_exp (hH.2 X fun t ↦ ?_) z⟩
  rcases Subgroup.mem_map.mp (hX t) with ⟨y, _, hy⟩; exact hy ▸ y.property

/-- The identity component of `H` is an open subgroup inside `H`. -/
theorem isOpen_connectedComponentOfOne {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
    IsOpen (Subgroup.connectedComponentOfOne H : Set H) :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G); let _ := hH.chartedSpace
  let _ : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace hH.modelSubmodule H
  isOpen_connectedComponent

/-- The identity component of `H` has the exact same complex Lie subalgebra as `H`. -/
theorem complexLieSubalgebra_connectedComponentOfOne {H : Subgroup G}
    (hH : IsComplexLieSubgroup E H) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
    complexLieSubalgebra E ((Subgroup.connectedComponentOfOne H).map H.subtype)
      hH.connectedComponentOfOne = complexLieSubalgebra E H hH := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  dsimp only; ext X; refine ⟨fun hX z ↦ ?_, mem_connComp_exp⟩
  rcases Subgroup.mem_map.mp (hX z) with ⟨y, _, hy⟩; exact hy ▸ y.property

/-- If `H` is normal in `G`, then `(Subgroup.connectedComponentOfOne H).map H.subtype` is normal. -/
theorem normal_connectedComponentOfOne {H : Subgroup G} [hN : H.Normal]
    (_hH : IsComplexLieSubgroup E H) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
    ((Subgroup.connectedComponentOfOne H).map H.subtype).Normal := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  refine ⟨fun n hn g ↦ ?_⟩; rcases Subgroup.mem_map.mp hn with ⟨k, hk, rfl⟩
  let cg : H → H := fun y ↦ ⟨g * y.val * g⁻¹, hN.conj_mem y.val y.property g⟩
  have hc : Continuous cg :=
    (((continuous_const.mul continuous_subtypeVal).mul continuous_const)).subtype_mk _
  have h1 : cg 1 = 1 := Subtype.ext (by simp [cg])
  have hm : cg k ∈ connectedComponent (1 : H) := by
    rw [← h1]; exact hc.mapsTo_connectedComponent 1 hk
  exact Subgroup.mem_map.mpr ⟨cg k, hm, rfl⟩

section Quotient
private def qSecEquiv {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    (E ⧸ hH.modelSubmodule) ≃L[ℂ] hH.sliceCompl :=
  (hH.modelSubmodule.quotientEquivOfIsCompl hH.sliceCompl hH.sliceCompl_isCompl)
    |>.toContinuousLinearEquiv

private theorem exists_qBall {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    ∃ δ > 0, (∀ v ∈ Metric.ball (0 : hH.sliceCompl) δ,
        ((0 : hH.modelSubmodule), v) ∈ hH.sliceChart.target) ∧
      (∀ v₁ ∈ Metric.ball (0 : hH.sliceCompl) δ, ∀ v₂ ∈ Metric.ball (0 : hH.sliceCompl) δ,
        expModel (G := G) v₂.val * (expModel (G := G) v₁.val)⁻¹ ∈ hH.sliceChart.source ∧
        ((hH.sliceChart (expModel (G := G) v₂.val * (expModel (G := G) v₁.val)⁻¹)).1, v₁) ∈
          hH.sliceChart.target) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  obtain ⟨h1, h0, _, _, _, _⟩ := hH.sliceChart_spec
  have h0t : (0 : hH.modelSubmodule × hH.sliceCompl) ∈ hH.sliceChart.target :=
    h0 ▸ hH.sliceChart.map_source h1
  have ht1 : (fun v : hH.sliceCompl ↦ ((0 : hH.modelSubmodule), v)) ⁻¹' hH.sliceChart.target ∈
      𝓝 0 := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hH.sliceChart.open_target.mem_nhds h0t)
  let dExp : hH.sliceCompl × hH.sliceCompl → G :=
    fun p ↦ expModel (G := G) p.2.val * (expModel (G := G) p.1.val)⁻¹
  have hdc : Continuous dExp :=
    (contMDiff_expModel.continuous.comp
      (hH.sliceCompl.subtypeL.continuous.comp continuous_snd)).mul
      (contMDiff_expModel.continuous.comp
        (hH.sliceCompl.subtypeL.continuous.comp continuous_fst)).inv
  have hd0 : dExp 0 = 1 := by simp [dExp]
  have h1s := hH.sliceChart.open_source.mem_nhds (hd0.symm ▸ h1)
  have hsn := hdc.continuousAt.preimage_mem_nhds h1s
  have hpc : ContinuousAt (fun p : hH.sliceCompl × hH.sliceCompl ↦
      ((hH.sliceChart (dExp p)).1, p.1)) 0 :=
    (continuous_fst.continuousAt.comp
      ((hH.sliceChart.continuousOn.continuousAt h1s).comp hdc.continuousAt)).prodMk
      continuousAt_fst
  have hp0 : ((hH.sliceChart (dExp 0)).1, (0 : hH.sliceCompl)) = 0 := by simp [hd0, h0]
  obtain ⟨δ₁, hδ₁, hs₁⟩ := Metric.mem_nhds_iff.mp ht1
  obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsn
    (hpc.preimage_mem_nhds (hH.sliceChart.open_target.mem_nhds (hp0.symm ▸ h0t))))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun v hv ↦ hs₁ (Metric.ball_subset_ball (min_le_left _ _) hv), fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have hp : (v₁, v₂) ∈ Metric.ball (0 : hH.sliceCompl × hH.sliceCompl) δ₂ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hv₁ (min_le_right _ _)) (lt_of_lt_of_le hv₂ (min_le_right _ _))
  exact ⟨(hs₂ hp).1, (hs₂ hp).2⟩

private def qDom {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    TopologicalSpace.Opens (E ⧸ hH.modelSubmodule) where
  carrier := hH.qSecEquiv ⁻¹' Metric.ball 0 (exists_qBall hH).choose
  is_open' := Metric.isOpen_ball.preimage hH.qSecEquiv.continuous

private lemma zero_mem_qDom {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    (0 : E ⧸ hH.modelSubmodule) ∈ hH.qDom := by
  change hH.qSecEquiv 0 ∈ Metric.ball 0 (exists_qBall hH).choose
  rw [map_zero]; exact Metric.mem_ball_self (exists_qBall hH).choose_spec.1

private def liftDom {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (g : G) (q : hH.qDom) : G :=
  g * expModel (G := G) (hH.qSecEquiv q.val).val

private lemma contMDiff_liftDom {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (g : G) :
    ContMDiff 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) ω (hH.liftDom g) :=
  contMDiff_mul_left.comp (contMDiff_expModel.comp
    ((hH.sliceCompl.subtypeL.contDiff.comp hH.qSecEquiv.contDiff).contMDiff.comp
      _root_.contMDiff_subtypeVal))

private def qPiece {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) (g : G)
    (q : hH.qDom) : G ⧸ H := QuotientGroup.mk' H (hH.liftDom g q)

private lemma isOpenEmb_qPiece {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (g : G) : IsOpenEmbedding (hH.qPiece g) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω (G := G)
  obtain ⟨_, hb0, hb2⟩ := (exists_qBall hH).choose_spec
  obtain ⟨_, _, hsymm, hslice, _, _⟩ := hH.sliceChart_spec
  let s0 : hH.qDom → G ⧸ H := hH.qPiece 1
  suffices hs0 : IsOpenEmbedding s0 by
    have heq : hH.qPiece g = Homeomorph.mulLeft (QuotientGroup.mk' H g) ∘ s0 := by
      ext q; simp [qPiece, liftDom, s0, map_mul]
    exact heq ▸ (Homeomorph.mulLeft (QuotientGroup.mk' H g)).isOpenEmbedding.comp hs0
  have hinj : Function.Injective s0 := by
    intro q₁ q₂ hq
    set v₁ := hH.qSecEquiv q₁.val; set v₂ := hH.qSecEquiv q₂.val
    set e₁ := expModel (G := G) v₁.val; set e₂ := expModel (G := G) v₂.val
    have hmk : QuotientGroup.mk' H e₁ = QuotientGroup.mk' H e₂ := by
      simpa [s0, qPiece, liftDom, v₁, v₂, e₁, e₂] using hq
    have hrel : e₂ * e₁⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, ← hmk,
        mul_inv_cancel]
    obtain ⟨hsrc, htgt⟩ := hb2 v₁ q₁.property v₂ q₂.property
    have hsm := ((TauCeti.isSliceChart_iff.mp hslice) _ hsrc).mp hrel
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff] at hsm
    set u := (hH.sliceChart (e₂ * e₁⁻¹)).1
    have hu0 : (u, (0 : hH.sliceCompl)) ∈ hH.sliceChart.target :=
      (Prod.ext rfl hsm : hH.sliceChart (e₂ * e₁⁻¹) = (u, 0)) ▸ hH.sliceChart.map_source hsrc
    have he21 : e₂ * e₁⁻¹ = expModel (G := G) u.val := by
      have hs := hH.sliceChart.left_inv hsrc
      rw [show hH.sliceChart (e₂ * e₁⁻¹) = (u, 0) from Prod.ext rfl hsm,
        hsymm (u, 0) hu0, prodExp] at hs; simpa using hs.symm
    have heqs : hH.sliceChart.symm (u, v₁) = hH.sliceChart.symm (0, v₂) := by
      rw [hsymm (u, v₁) htgt, hsymm (0, v₂) (hb0 v₂ q₂.property), prodExp, prodExp, ← he21]
      simp [e₁, e₂]
    have hp := (hH.sliceChart.right_inv htgt).symm.trans
      ((congrArg hH.sliceChart heqs).trans (hH.sliceChart.right_inv (hb0 v₂ q₂.property)))
    exact Subtype.ext (hH.qSecEquiv.injective (congrArg Prod.snd hp))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (QuotientGroup.continuous_mk.comp (hH.contMDiff_liftDom 1).continuous) hinj fun O hO ↦ ?_
  let O' : Set hH.sliceCompl := hH.qSecEquiv.symm ⁻¹' ((Subtype.val : hH.qDom → _) '' O)
  let W_O := hH.sliceChart.target ∩ (Set.univ ×ˢ O')
  have hopen : IsOpen (hH.sliceChart.symm '' W_O) :=
    hH.sliceChart.symm.isOpen_image_of_subset_source (hH.sliceChart.open_target.inter
      (isOpen_univ.prod ((hH.qDom.isOpenEmbedding'.isOpenMap O hO).preimage
        hH.qSecEquiv.symm.continuous))) fun _ hw ↦ hw.1
  have himg : s0 '' O = QuotientGroup.mk' H '' (hH.sliceChart.symm '' W_O) := by
    ext y; simp only [Set.mem_image]; constructor
    · rintro ⟨q, hqO, rfl⟩
      refine ⟨hH.sliceChart.symm (0, hH.qSecEquiv q.val),
        ⟨(0, hH.qSecEquiv q.val), ⟨hb0 _ q.property, trivial, by simp [O', hqO]⟩, rfl⟩, ?_⟩
      rw [hsymm _ (hb0 _ q.property), prodExp]; simp [s0, qPiece, liftDom]
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨huv, _, q, hqO, hveq⟩, rfl⟩, rfl⟩
      refine ⟨q, hqO, ?_⟩
      rw [hsymm (u, v) huv, prodExp, map_mul, show v = hH.qSecEquiv q.val by
        simpa using congrArg hH.qSecEquiv hveq.symm]
      have hmu : QuotientGroup.mk' H (expModel (G := G) u.val) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (by simpa [expModel] using u.property (1 : ℂ))
      simp [s0, qPiece, liftDom, hmu]
  rw [himg]; exact QuotientGroup.isOpenMap_coe _ hopen

private lemma qPiece_cover {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (x : G ⧸ H) : ∃ (g : G) (q : hH.qDom), hH.qPiece g q = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
  exact ⟨g, ⟨0, hH.zero_mem_qDom⟩, by simp [qPiece, liftDom]⟩

private lemma exists_lift_qDom {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M]
    {α : M → G} {x₀ : M} (hα : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ω α x₀)
    (hsrc : α x₀ ∈ hH.sliceChart.source)
    (hdom : hH.qSecEquiv.symm (hH.sliceChart (α x₀)).2 ∈ hH.qDom) (g : G) :
    ∃ T : M → hH.qDom, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω T x₀ ∧
      ∀ᶠ x in 𝓝 x₀, hH.qPiece g (T x) = QuotientGroup.mk' H (g * α x) := by
  let _ := Classical.propDecidable; obtain ⟨_, _, hsymm, _, he, _⟩ := hH.sliceChart_spec
  let rawT : M → E ⧸ hH.modelSubmodule := fun x ↦ hH.qSecEquiv.symm (hH.sliceChart (α x)).2
  have hraw : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω rawT x₀ :=
    hH.qSecEquiv.symm.contDiff.contMDiff.contMDiffAt.comp x₀
      (contDiff_snd.contMDiff.contMDiffAt.comp x₀
        ((he.contMDiffAt (hH.sliceChart.open_source.mem_nhds hsrc)).comp x₀ hα))
  let T : M → hH.qDom := fun x ↦
    if h : rawT x ∈ (hH.qDom : Set _) then ⟨rawT x, h⟩ else ⟨0, hH.zero_mem_qDom⟩
  have hmem := Filter.inter_mem
    (hraw.continuousAt.preimage_mem_nhds (hH.qDom.isOpen.mem_nhds hdom))
    (hα.continuousAt.preimage_mem_nhds (hH.sliceChart.open_source.mem_nhds hsrc))
  have hTx {x : M} (hx : rawT x ∈ (hH.qDom : Set _)) : (T x).val = rawT x := by
    dsimp only [T]; split_ifs; rfl
  refine ⟨T, ?_, ?_⟩
  · rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff hH.qDom]
    refine hraw.congr_of_eventuallyEq ?_; filter_upwards [hmem] with x hx; exact hTx hx.1
  · filter_upwards [hmem] with x ⟨hxd, hxs⟩
    simp only [qPiece, liftDom, hTx hxd, rawT, ContinuousLinearEquiv.apply_symm_apply]
    have hsx := hH.sliceChart.left_inv hxs
    rw [hsymm _ (hH.sliceChart.map_source hxs), prodExp] at hsx
    have hmu : QuotientGroup.mk' H (expModel (G := G) (hH.sliceChart (α x)).1.val) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (by simpa [expModel] using (hH.sliceChart (α x)).1.property (1 : ℂ))
    have hmod := congrArg (QuotientGroup.mk' H) hsx
    simp only [map_mul, hmu, one_mul] at hmod
    simpa [← map_mul, ← mul_assoc] using congrArg (fun z : G ⧸ H ↦ QuotientGroup.mk' H g * z) hmod

private lemma qPiece_deck {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (g₁ g₂ : G) (q₁ q₂ : hH.qDom) (hxy : hH.qPiece g₁ q₁ = hH.qPiece g₂ q₂) :
    ∃ T : hH.qDom → hH.qDom,
      ContMDiffAt 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω T q₁ ∧
      hH.qPiece g₂ ∘ T =ᶠ[𝓝 q₁] hH.qPiece g₁ := by
  obtain ⟨_, hb0, _⟩ := (exists_qBall hH).choose_spec
  obtain ⟨_, _, hsymm, _, _, _⟩ := hH.sliceChart_spec
  let e_of := hH.liftDom 1; let h₀ : G := (g₂⁻¹ * (g₁ * e_of q₁)) * (e_of q₂)⁻¹
  have hh₀H : h₀ ∈ H := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
    have h12 : QuotientGroup.mk' H g₁ * QuotientGroup.mk' H (e_of q₁) =
        QuotientGroup.mk' H g₂ * QuotientGroup.mk' H (e_of q₂) := by
      simpa [qPiece, liftDom, e_of, map_mul] using hxy
    simp only [h₀, map_mul, map_inv]; rw [h12]; group
  let α : hH.qDom → G := fun q ↦ h₀⁻¹ * (g₂⁻¹ * (g₁ * e_of q))
  have hαs : ContMDiff 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) ω α :=
    contMDiff_mul_left.comp (contMDiff_mul_left.comp
      (contMDiff_mul_left.comp (hH.contMDiff_liftDom 1)))
  have hα1 : α q₁ = hH.sliceChart.symm (0, hH.qSecEquiv q₂.val) := by
    rw [hsymm _ (hb0 _ q₂.property), prodExp]; simp [α, h₀, e_of, liftDom, mul_assoc]
  have hdom : hH.qSecEquiv.symm (hH.sliceChart (α q₁)).2 ∈ hH.qDom := by
    simp [hα1, hH.sliceChart.right_inv (hb0 _ q₂.property), q₂.property]
  obtain ⟨T, hT, heq⟩ := hH.exists_lift_qDom (hαs q₁)
    (hα1 ▸ hH.sliceChart.map_target (hb0 _ q₂.property)) hdom g₂
  refine ⟨T, hT, heq.mono fun q hq ↦ hq.trans ?_⟩
  have hm0 : QuotientGroup.mk' H h₀⁻¹ = 1 := (QuotientGroup.eq_one_iff _).mpr (H.inv_mem hh₀H)
  simp [α, e_of, qPiece, liftDom, map_mul, hm0]

/-- Canonical `ChartedSpace (E ⧸ hH.modelSubmodule) (G ⧸ H)` for normal `H ◁ G`. -/
@[instance_reducible] def quotientChartedSpace {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) : ChartedSpace (E ⧸ hH.modelSubmodule) (G ⧸ H) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding hH.isOpenEmb_qPiece hH.qPiece_cover

/-- Canonical complex analytic (`C^ω`) manifold structure on `G ⧸ H`. -/
theorem isManifold_quotient {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace; IsManifold 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω (G ⧸ H) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding hH.isOpenEmb_qPiece hH.qPiece_cover
    hH.qPiece_deck

/-- The quotient projection `QuotientGroup.mk' H : G →* G ⧸ H` is complex analytic (`C^ω`). -/
theorem contMDiff_quotientMk {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω (QuotientGroup.mk' H) := by
  let _ := hH.quotientChartedSpace; dsimp only; obtain ⟨h1, h0, _, _, _, _⟩ := hH.sliceChart_spec
  intro g₀
  have hp := TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding hH.isOpenEmb_qPiece
    hH.qPiece_cover hH.qPiece_deck g₀
  have hdom : hH.qSecEquiv.symm (hH.sliceChart (g₀⁻¹ * g₀)).2 ∈ hH.qDom := by
    simp [h0, hH.zero_mem_qDom]
  obtain ⟨T, hT, heq⟩ := hH.exists_lift_qDom
    (contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := g₀⁻¹) g₀) (by simpa using h1) hdom g₀
  exact ((hp (T g₀)).comp g₀ hT).congr_of_eventuallyEq
    (heq.mono fun _ hx ↦ (hx.trans (by simp)).symm)

/-- The quotient projection `QuotientGroup.mk' H : G →* G ⧸ H` is holomorphic. -/
theorem mdifferentiable_quotientMk {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) (QuotientGroup.mk' H) :=
  let _ := hH.quotientChartedSpace; hH.contMDiff_quotientMk.mdifferentiable (by simp)

private theorem exists_cMDiff_sec {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) (q : G ⧸ H) :
    let _ := hH.quotientChartedSpace
    ∃ (U : Set (G ⧸ H)) (s : G ⧸ H → G), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) ω s U ∧
      ∀ y ∈ U, QuotientGroup.mk (s y) = y := by
  let _ := hH.quotientChartedSpace; obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective H q
  have _ : Nonempty hH.qDom := ⟨⟨0, hH.zero_mem_qDom⟩⟩
  let ho := hH.isOpenEmb_qPiece g₀
  have hψ := TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding hH.isOpenEmb_qPiece
    hH.qPiece_cover hH.qPiece_deck g₀
  exact ⟨Set.range (hH.qPiece g₀),
    hH.liftDom g₀ ∘ (ho.toOpenPartialHomeomorph (hH.qPiece g₀)).symm, ho.isOpen_range,
    ⟨⟨0, hH.zero_mem_qDom⟩, by simp [qPiece, liftDom]⟩,
    (hH.contMDiff_liftDom g₀).comp_contMDiffOn hψ,
    fun y hy ↦ ho.toOpenPartialHomeomorph_right_inv _ hy⟩

/-- Every coset `q : G ⧸ H` admits a holomorphic local section `s` on an open neighborhood `U`. -/
theorem exists_holomorphic_localSection {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) (q : G ⧸ H) :
    let _ := hH.quotientChartedSpace
    ∃ (U : Set (G ⧸ H)) (s : G ⧸ H → G), IsOpen U ∧ q ∈ U ∧
      MDifferentiableOn 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) s U ∧
      ∀ y ∈ U, QuotientGroup.mk (s y) = y := by
  let _ := hH.quotientChartedSpace; obtain ⟨U, s, hU, hq, hs, hsec⟩ := hH.exists_cMDiff_sec q
  exact ⟨U, s, hU, hq, hs.mdifferentiableOn (by simp), hsec⟩

/-- `f : G ⧸ H → N` is holomorphic iff `f ∘ QuotientGroup.mk' H : G → N` is holomorphic. -/
theorem mdifferentiable_quotient_iff {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℂ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) {f : G ⧸ H → N} :
    let _ := hH.quotientChartedSpace; MDifferentiable 𝓘(ℂ, E ⧸ hH.modelSubmodule) J f ↔
      MDifferentiable 𝓘(ℂ, E) J (f ∘ QuotientGroup.mk' H) := by
  let _ := hH.quotientChartedSpace; dsimp only
  refine ⟨fun hf ↦ hf.comp hH.mdifferentiable_quotientMk, fun hf x ↦ ?_⟩
  obtain ⟨U, s, hU, hxU, hs, hsec⟩ := hH.exists_holomorphic_localSection x
  refine ((hf (s x)).comp x ((hs x hxU).mdifferentiableAt
    (hU.mem_nhds hxU))).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy; exact congrArg f (hsec y hy).symm

/-- Canonical complex analytic Lie group structure on `G ⧸ H` for normal `H ◁ G`. -/
theorem quotientLieGroup {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace; LieGroup 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω (G ⧸ H) := by
  let _ := hH.quotientChartedSpace
  let _ : IsManifold 𝓘(ℂ, E ⧸ hH.modelSubmodule) ω (G ⧸ H) := hH.isManifold_quotient; dsimp only
  have hinv := (hH.mdifferentiable_quotient_iff (f := fun q : G ⧸ H ↦ q⁻¹)).mpr
    (((hH.contMDiff_quotientMk.comp (_root_.contMDiff_inv 𝓘(ℂ, E) ω)).congr
      fun g ↦ (map_inv (QuotientGroup.mk' H) g).symm).mdifferentiable (by simp))
  refine { contMDiff_mul := ?_, contMDiff_inv := hinv.contMDiff }; rintro ⟨q₁, q₂⟩
  obtain ⟨U₁, s₁, hU₁, hq₁, hs₁, hsec₁⟩ := hH.exists_cMDiff_sec q₁
  obtain ⟨U₂, s₂, hU₂, hq₂, hs₂, hsec₂⟩ := hH.exists_cMDiff_sec q₂
  have hp : ContMDiffAt (𝓘(ℂ, E ⧸ hH.modelSubmodule).prod 𝓘(ℂ, E ⧸ hH.modelSubmodule))
      𝓘(ℂ, E) ω (fun p : (G ⧸ H) × (G ⧸ H) ↦ s₁ p.1 * s₂ p.2) (q₁, q₂) :=
    (((hs₁ q₁ hq₁).contMDiffAt (hU₁.mem_nhds hq₁)).comp (q₁, q₂) contMDiffAt_fst).mul
      (((hs₂ q₂ hq₂).contMDiffAt (hU₂.mem_nhds hq₂)).comp (q₁, q₂) contMDiffAt_snd)
  refine ((hH.contMDiff_quotientMk (s₁ q₁ * s₂ q₂)).comp (q₁, q₂) hp).congr_of_eventuallyEq ?_
  filter_upwards [(hU₁.prod hU₂).mem_nhds ⟨hq₁, hq₂⟩] with p hp'
  change p.1 * p.2 = QuotientGroup.mk (s₁ p.1) * QuotientGroup.mk (s₂ p.2)
  rw [hsec₁ p.1 hp'.1, hsec₂ p.2 hp'.2]

/-- The complex differential of `QuotientGroup.mk' H : G →* G ⧸ H` at `1` is surjective. -/
theorem surjective_mfderiv_quotientMk_one {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace
    Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) (QuotientGroup.mk' H) 1) := by
  let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup; dsimp only
  obtain ⟨U, s, hUo, h1U, hsh, hss⟩ := hH.exists_holomorphic_localSection 1
  let s₁ : G ⧸ H → G := fun y ↦ (s 1)⁻¹ * s y
  have hs₁ : MDifferentiableAt 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) s₁ 1 :=
    ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := (s 1)⁻¹)).mdifferentiable
      (by simp) _).comp 1 ((hsh 1 h1U).mdifferentiableAt (hUo.mem_nhds h1U))
  have hs1 : s₁ 1 = 1 := inv_mul_cancel (s 1)
  have hev : (QuotientGroup.mk' H : G → G ⧸ H) ∘ s₁ =ᶠ[𝓝 1] id := by
    filter_upwards [hUo.mem_nhds h1U] with y hy
    change (QuotientGroup.mk (s 1))⁻¹ * QuotientGroup.mk (s y) = y
    rw [hss 1 h1U, hss y hy, inv_one, one_mul]
  have hmf := mfderiv_comp (1 : G ⧸ H) (hs1.symm ▸ hH.mdifferentiable_quotientMk 1) hs₁
  have hid := (Filter.EventuallyEq.mfderiv_eq hev).trans
    (mfderiv_id (I := 𝓘(ℂ, E ⧸ hH.modelSubmodule)))
  have hcast : ∀ {p : G} (_ : p = 1) (v : TangentSpace 𝓘(ℂ, E) p),
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) (QuotientGroup.mk' H) 1
        (tangentSpaceCast 𝓘(ℂ, E) p 1 v) : E ⧸ hH.modelSubmodule) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) (QuotientGroup.mk' H) p v : _) := by
    rintro _ rfl _; rfl
  exact fun w ↦ ⟨tangentSpaceCast 𝓘(ℂ, E) (s₁ 1) 1
    (mfderiv 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, E) s₁ 1 w),
    (hcast hs1 _).trans (DFunLike.congr_fun (hmf.symm.trans hid) w)⟩

/-- `LinearMap.ker (complexLieHomOfHolomorphic (QuotientGroup.mk' H))` equals
`(complexLieSubalgebra E H hH).toSubmodule`. -/
theorem ker_mfderiv_quotientMk_one {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup
    LinearMap.ker (complexLieHomOfHolomorphic (QuotientGroup.mk' H)
      hH.mdifferentiable_quotientMk).toLinearMap =
      (complexLieSubalgebra E H hH).toSubmodule := by
  let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup; dsimp only
  let dπ := complexLieHomOfHolomorphic (QuotientGroup.mk' H) hH.mdifferentiable_quotientMk
  ext X; rw [LinearMap.mem_ker, LieSubalgebra.mem_toSubmodule, mem_complexLieSubalgebra_iff]
  refine ⟨fun hX0 z ↦ ?_, fun hX ↦ ?_⟩
  · rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
      map_complexLieExp_hom (QuotientGroup.mk' H) hH.mdifferentiable_quotientMk (z • X),
      map_smul, show dπ X = 0 from hX0, smul_zero, complexLieExp_zero]
  · have hd := isLocalDiffeomorphAt_complexLieExp_zero (E := E ⧸ hH.modelSubmodule) (G := G ⧸ H)
    let Y := tangentSpaceCastModel 𝓘(ℂ, E ⧸ hH.modelSubmodule) (1 : G ⧸ H) (dπ X)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      (((continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • Y).continuousAt
        (x := 0)).preimage_mem_nhds
        (by simpa using hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target))
    let t₀ : ℝ := δ / 2; have ht₀ : 0 < t₀ := half_pos hδ
    have hmem : t₀ • Y ∈ hd.localInverse.target := hsub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀]; exact half_lt_self hδ
    have hexp : complexLieExp (t₀ • dπ X) =
        complexLieExp (E := E ⧸ hH.modelSubmodule) (G := G ⧸ H) 0 := by
      have hlin : dπ ((t₀ : ℂ) • X) = t₀ • dπ X := by
        simpa [Complex.real_smul] using map_smul dπ (t₀ : ℂ) X
      rw [complexLieExp_zero, ← hlin, ← map_complexLieExp_hom (QuotientGroup.mk' H)
        hH.mdifferentiable_quotientMk ((t₀ : ℂ) • X), QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]; exact hX t₀
    have hinj := (hd.localInverse_left_inv hmem).symm.trans ((congrArg hd.localInverse hexp).trans
      (hd.localInverse_left_inv hd.localInverse_mem_target))
    exact (tangentSpaceCastModel 𝓘(ℂ, E ⧸ hH.modelSubmodule) (1 : G ⧸ H)).injective
      (((smul_eq_zero.mp hinj).resolve_left ht₀.ne').trans (map_zero _).symm)

/-- When `[H.Normal]`, `complexLieSubalgebra E H hH` is a `ℂ`-Lie ideal. -/
def complexLieIdeal {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    LieIdeal ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup
  { (complexLieSubalgebra E H hH).toSubmodule with
    lie_mem := fun {X Y} hY ↦ by
      let dπ := complexLieHomOfHolomorphic (QuotientGroup.mk' H) hH.mdifferentiable_quotientMk
      have h0 : dπ Y = 0 := LinearMap.mem_ker.mp (hH.ker_mfderiv_quotientMk_one.symm ▸ hY)
      have hXY : dπ ⁅X, Y⁆ = 0 := by rw [dπ.map_lie, h0, lie_zero]
      exact hH.ker_mfderiv_quotientMk_one ▸ LinearMap.mem_ker.mpr hXY }

@[simp] theorem mem_complexLieIdeal_iff {H : Subgroup G} [H.Normal]
    (hH : IsComplexLieSubgroup E H) {X : GroupLieAlgebra 𝓘(ℂ, E) G} :
    X ∈ hH.complexLieIdeal ↔ X ∈ complexLieSubalgebra E H hH := Iff.rfl

/-- Canonical `ℂ`-Lie algebra isomorphism `(GroupLieAlgebra 𝓘(ℂ, E) G ⧸ hH.complexLieIdeal) ≃ₗ⁅ℂ⁆
GroupLieAlgebra 𝓘(ℂ, E ⧸ hH.modelSubmodule) (G ⧸ H)` induced by the quotient projection. -/
def quotientLieAlgebraEquiv {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H) :
    let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup
    (GroupLieAlgebra 𝓘(ℂ, E) G ⧸ hH.complexLieIdeal) ≃ₗ⁅ℂ⁆
      GroupLieAlgebra 𝓘(ℂ, E ⧸ hH.modelSubmodule) (G ⧸ H) := by
  let _ := hH.quotientChartedSpace; let _ := hH.quotientLieGroup; dsimp only
  let dπ := complexLieHomOfHolomorphic (QuotientGroup.mk' H) hH.mdifferentiable_quotientMk
  have hker : hH.complexLieIdeal.toSubmodule = LinearMap.ker dπ.toLinearMap :=
    hH.ker_mfderiv_quotientMk_one.symm
  have hsurj : Function.Surjective dπ.toLinearMap := fun Z ↦ by
    obtain ⟨X, hX⟩ := hH.surjective_mfderiv_quotientMk_one Z; refine ⟨X, ?_⟩
    change (tangentSpaceCast 𝓘(ℂ, E ⧸ hH.modelSubmodule) 1 1)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hH.modelSubmodule) (QuotientGroup.mk' H) 1 X) = Z
    simpa [tangentSpaceCast] using hX
  let eL := (Submodule.quotEquivOfEq _ _ hker).trans
    (dπ.toLinearMap.quotKerEquivOfSurjective hsurj)
  exact
    { eL with
      map_lie' := fun {x y} ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact dπ.map_lie a b }
end Quotient
end IsComplexLieSubgroup
end EmbeddedSubgroup
end LieGroup
