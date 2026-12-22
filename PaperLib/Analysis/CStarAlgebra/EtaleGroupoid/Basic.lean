/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.CategoryTheory.Etale
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

import Mathlib.Topology.UrysohnsLemma

/-!
# Topological Étale Groupoids, Bisections, and Partitions of Unity

Foundational point-set and categorical infrastructure for topological and étale groupoids on
`Quiver.Total G`, building on `TauCeti.IsTopologicalGroupoid`:

1. **Geometric operations and étale groupoids**: `gunit`, `ginv`, `gmul` (geometric order
   `α.left = β.right`), `gsetMul`, and `IsEtaleGroupoid` (source map is a local homeomorphism).
2. **Unit space and object-space inheritance**: `unitSpace G`, `unitHomeomorph`, clopenness of
   the unit space in Hausdorff étale groupoids, and object-space inheritance from `Quiver.Total G`.
3. **Canonical étale groupoid instances**: `Discrete X`, `SingleObj Γ`, `ActionCategory Γ X`,
   products `G × H`, open and saturated full restrictions, and non-vacuity checks on
   `SingleObj (FreeGroup (Fin 2))` and `ActionCategory (Multiplicative ℤ) Bool`.
4. **Fibers, open bisections, uniform finiteness, and partitions of unity**: closed discrete fibers
   with inversion/translation bijections, `IsOpenBisection` basis and algebraic closure, uniform
   fiber finiteness `exists_ncard_inter_fiber_le`, and `C_c(Quiver.Total G, ℝ)` partitions of
   unity `exists_bisection_partitionOfUnity`.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.gunit`, `CStarAlgebra.EtaleGroupoid.ginv`,
  `CStarAlgebra.EtaleGroupoid.gmul`, `CStarAlgebra.EtaleGroupoid.gsetMul`,
  `CStarAlgebra.EtaleGroupoid.sourceFiber`, `CStarAlgebra.EtaleGroupoid.rangeFiber`,
  `CStarAlgebra.EtaleGroupoid.sourceFiberEquivRangeFiber`,
  `CStarAlgebra.EtaleGroupoid.sourceFiberEquivOfArrow`,
  `CStarAlgebra.EtaleGroupoid.rangeFiberEquivOfArrow`,
  `CStarAlgebra.EtaleGroupoid.sourceFiberEquivRangeFiberOfArrow`.
* `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid`,
  `CStarAlgebra.EtaleGroupoid.isEtaleGroupoid_def`,
  `CStarAlgebra.EtaleGroupoid.isEtaleGroupoid_iff`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.isLocalHomeomorph_target`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.isOpenMap_source`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.isOpenMap_target`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.continuous_gmul`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.continuous_ginv`.
* `CStarAlgebra.EtaleGroupoid.unitSpace`, `CStarAlgebra.EtaleGroupoid.unitHomeomorph`,
  `CStarAlgebra.EtaleGroupoid.isClosedEmbedding_gunit`,
  `CStarAlgebra.EtaleGroupoid.isClopen_range_gunit`, `CStarAlgebra.EtaleGroupoid.t2Space_obj`,
  `CStarAlgebra.EtaleGroupoid.locallyCompactSpace_obj`,
  `CStarAlgebra.EtaleGroupoid.secondCountableTopology_obj`,
  `CStarAlgebra.EtaleGroupoid.sigmaCompactSpace_obj`,
  `CStarAlgebra.EtaleGroupoid.compactSpace_obj`.
* `CStarAlgebra.EtaleGroupoid.instIsEtaleGroupoidDiscrete`,
  `CStarAlgebra.EtaleGroupoid.instIsEtaleGroupoidSingleObj`,
  `CStarAlgebra.EtaleGroupoid.instIsEtaleGroupoidActionCategory`,
  `CStarAlgebra.EtaleGroupoid.instIsEtaleGroupoidProd`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.fullSubcategory_of_isOpen`,
  `CStarAlgebra.EtaleGroupoid.IsEtaleGroupoid.fullSubcategory_of_isClosedUnderIsomorphisms`.
* `CStarAlgebra.EtaleGroupoid.IsOpenBisection`, `CStarAlgebra.EtaleGroupoid.IsOpenBisection.mul`,
  `CStarAlgebra.EtaleGroupoid.exists_isOpenBisection_mem_subset`,
  `CStarAlgebra.EtaleGroupoid.isTopologicalBasis_isOpenBisection`,
  `CStarAlgebra.EtaleGroupoid.exists_ncard_inter_fiber_le`,
  `CStarAlgebra.EtaleGroupoid.exists_bisection_partitionOfUnity`.

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Set Topology
open scoped BigOperators CompactlySupported

namespace CStarAlgebra.EtaleGroupoid

/-! ### Section 1: Geometric Operations and Étale Groupoids -/

section GeometricOps

variable {G : Type*} [Category G]

/-- The unit total arrow at an object `x : G`. -/
def gunit (x : G) : Quiver.Total G := ⟨x, x, 𝟙 x⟩

/-- Definitional formula for `gunit`. -/
theorem gunit_def (x : G) : gunit x = ⟨x, x, 𝟙 x⟩ := rfl

/-- Source endpoint of a unit arrow. -/
@[simp, grind =] theorem gunit_left (x : G) : (gunit x).left = x := rfl

/-- Target endpoint of a unit arrow. -/
@[simp, grind =] theorem gunit_right (x : G) : (gunit x).right = x := rfl

/-- Underlying identity morphism of a unit arrow. -/
@[simp, grind =] theorem gunit_hom (x : G) : (gunit x).hom = 𝟙 x := rfl

/-- The unit embedding `gunit` is injective. -/
theorem gunit_injective : Function.Injective (gunit : G → Quiver.Total G) :=
  fun _ _ h ↦ congrArg Quiver.Total.left h

/-- Injectivity characterization for `gunit`. -/
@[simp] theorem gunit_inj {x y : G} : gunit x = gunit y ↔ x = y := gunit_injective.eq_iff

section Inv

variable [IsGroupoid G]

/-- The inverse of a total arrow `γ : Quiver.Total G`. -/
noncomputable def ginv (γ : Quiver.Total G) : Quiver.Total G :=
  ⟨γ.right, γ.left, CategoryTheory.inv γ.hom⟩

/-- Definitional formula for `ginv`. -/
theorem ginv_def (γ : Quiver.Total G) :
    ginv γ = ⟨γ.right, γ.left, CategoryTheory.inv γ.hom⟩ := rfl

/-- Source of `ginv γ` is the target of `γ`. -/
@[simp, grind =] theorem ginv_left (γ : Quiver.Total G) : (ginv γ).left = γ.right := rfl

/-- Target of `ginv γ` is the source of `γ`. -/
@[simp, grind =] theorem ginv_right (γ : Quiver.Total G) : (ginv γ).right = γ.left := rfl

/-- Underlying morphism of `ginv γ`. -/
@[simp, grind =] theorem ginv_hom (γ : Quiver.Total G) :
    (ginv γ).hom = CategoryTheory.inv γ.hom := rfl

/-- Inversion is an involution on total arrows. -/
@[simp, grind =] theorem ginv_ginv (γ : Quiver.Total G) : ginv (ginv γ) = γ := by
  cases γ; simp [ginv_def]

/-- Inversion fixes every unit arrow. -/
@[simp, grind =] theorem ginv_gunit (x : G) : ginv (gunit x) = gunit x := by
  simp [ginv_def, gunit_def]

/-- Inversion `ginv` on total arrows is injective. -/
theorem ginv_injective : Function.Injective (ginv : Quiver.Total G → Quiver.Total G) :=
  fun _ _ h ↦ by simpa using congrArg ginv h

/-- Injectivity characterization for `ginv`. -/
@[simp] theorem ginv_inj {α β : Quiver.Total G} : ginv α = ginv β ↔ α = β :=
  ginv_injective.eq_iff

end Inv

section Mul

/-- Geometric multiplication `α β` of total arrows with `s(α) = r(β)` (`α.left = β.right`). -/
def gmul (α β : Quiver.Total G) (h : α.left = β.right) : Quiver.Total G :=
  β.comp α h.symm

/-- Definitional formula for `gmul`. -/
theorem gmul_def (α β : Quiver.Total G) (h : α.left = β.right) :
    gmul α β h = β.comp α h.symm := rfl

/-- Source of a geometric product `gmul α β h` is `β.left`. -/
@[simp, grind =] theorem gmul_left (α β : Quiver.Total G) (h : α.left = β.right) :
    (gmul α β h).left = β.left := by rw [gmul_def, Quiver.Total.comp_left]

/-- Target of a geometric product `gmul α β h` is `α.right`. -/
@[simp, grind =] theorem gmul_right (α β : Quiver.Total G) (h : α.left = β.right) :
    (gmul α β h).right = α.right := by rw [gmul_def, Quiver.Total.comp_right]

/-- Geometric multiplication of explicit `Quiver.Total.mk` arrows. -/
@[simp] theorem gmul_mk {x y z : G} (f : y ⟶ z) (g : x ⟶ y) :
    gmul ⟨y, z, f⟩ ⟨x, y, g⟩ rfl = ⟨x, z, g ≫ f⟩ := by simp [gmul_def]

/-- Geometric multiplication depends only on the two arrows, not on the composability proof. -/
theorem gmul_congr {α α' β β' : Quiver.Total G} (hα : α = α') (hβ : β = β')
    (h : α.left = β.right) (h' : α'.left = β'.right) :
    gmul α β h = gmul α' β' h' := by subst hα hβ; rfl

/-- Right unit law for geometric multiplication. -/
@[simp, grind =] theorem gmul_gunit (γ : Quiver.Total G) {x : G} (h : γ.left = x) :
    gmul γ (gunit x) h = γ := by
  obtain ⟨y, z, f⟩ := γ; dsimp only at h; subst h; simp [gmul_def, gunit_def]

/-- Left unit law for geometric multiplication. -/
@[grind =] theorem gunit_gmul (γ : Quiver.Total G) {x : G} (h : x = γ.right) :
    gmul (gunit x) γ h = γ := by
  obtain ⟨y, z, f⟩ := γ; dsimp only at h; subst h; simp [gmul_def, gunit_def]

/-- Geometric multiplication is associative on composable triples. -/
theorem gmul_assoc (α β γ : Quiver.Total G) (h₁ : α.left = β.right) (h₂ : β.left = γ.right) :
    gmul (gmul α β h₁) γ ((gmul_left α β h₁).trans h₂) =
      gmul α (gmul β γ h₂) (h₁.trans (gmul_right β γ h₂).symm) := by
  obtain ⟨x, y, f⟩ := γ; obtain ⟨y', z, g⟩ := β; obtain ⟨z', w, k⟩ := α
  dsimp only at h₁ h₂; subst h₁ h₂; simp [gmul_mk]

section GroupoidLaws

variable [IsGroupoid G]

/-- Right inverse cancellation `γ * γ⁻¹ = r(γ)`. -/
@[simp, grind =] theorem gmul_ginv_cancel (γ : Quiver.Total G) :
    gmul γ (ginv γ) rfl = gunit γ.right := by obtain ⟨x, y, f⟩ := γ; simp [ginv_def, gunit_def]

/-- Left inverse cancellation `γ⁻¹ * γ = s(γ)`. -/
@[simp, grind =] theorem ginv_gmul_cancel (γ : Quiver.Total G) :
    gmul (ginv γ) γ rfl = gunit γ.left := by obtain ⟨x, y, f⟩ := γ; simp [ginv_def, gunit_def]

/-- Inversion reverses the order of geometric multiplication. -/
theorem ginv_gmul (α β : Quiver.Total G) (h : α.left = β.right) :
    ginv (gmul α β h) = gmul (ginv β) (ginv α) h.symm := by
  obtain ⟨x, y, g⟩ := β; obtain ⟨y', z, f⟩ := α; dsimp only at h; subst h; simp [ginv_def]

/-- Canceling the left factor `α` in `gmul α β h = γ` solves for `β`. -/
theorem gmul_eq_cancel_left {α β γ : Quiver.Total G} {h : α.left = β.right}
    (hγ : gmul α β h = γ) : β = gmul (ginv α) γ (by simp [← hγ]) := by
  subst hγ; obtain ⟨a, b, f⟩ := α; obtain ⟨c, d, g⟩ := β
  dsimp only at h; subst h; simp [ginv_def]

/-- Canceling the right factor `β` in `gmul α β h = γ` solves for `α`. -/
theorem gmul_eq_cancel_right {α β γ : Quiver.Total G} {h : α.left = β.right}
    (hγ : gmul α β h = γ) : α = gmul γ (ginv β) (by simp [← hγ]) := by
  subst hγ; obtain ⟨a, b, f⟩ := α; obtain ⟨c, d, g⟩ := β
  dsimp only at h; subst h; simp [ginv_def]

/-- Left cancellation for geometric multiplication. -/
theorem gmul_left_cancel {α β β' : Quiver.Total G} {h : α.left = β.right}
    {h' : α.left = β'.right} (heq : gmul α β h = gmul α β' h') : β = β' := by
  obtain ⟨a, b, f⟩ := α; obtain ⟨c, d, g⟩ := β; obtain ⟨e, k, p⟩ := β'
  dsimp only at h h'; subst h h'; simp only [gmul_mk, Quiver.Total.mk.injEq] at heq
  rcases heq with ⟨rfl, _, he⟩; simp only [heq_iff_eq] at he
  rw [(cancel_mono f).mp he]

/-- Right cancellation for geometric multiplication. -/
theorem gmul_right_cancel {α α' β : Quiver.Total G} {h : α.left = β.right}
    {h' : α'.left = β.right} (heq : gmul α β h = gmul α' β h') : α = α' := by
  obtain ⟨a, b, f⟩ := α; obtain ⟨c, d, g⟩ := α'; obtain ⟨e, k, p⟩ := β
  dsimp only at h h'; subst h h'; simp only [gmul_mk, Quiver.Total.mk.injEq] at heq
  rcases heq with ⟨_, rfl, he⟩; simp only [heq_iff_eq] at he
  rw [(cancel_epi p).mp he]

end GroupoidLaws

end Mul

/-- Geometric set product `A * B = {gmul α β h | α ∈ A, β ∈ B, α.left = β.right}`. -/
def gsetMul (A B : Set (Quiver.Total G)) : Set (Quiver.Total G) :=
  {c | ∃ α ∈ A, ∃ β ∈ B, ∃ h : α.left = β.right, gmul α β h = c}

/-- Definitional formula for `gsetMul`. -/
theorem gsetMul_def (A B : Set (Quiver.Total G)) :
    gsetMul A B = {c | ∃ α ∈ A, ∃ β ∈ B, ∃ h : α.left = β.right, gmul α β h = c} := rfl

/-- Membership characterization for `gsetMul`. -/
@[simp, grind =] theorem mem_gsetMul_iff {A B : Set (Quiver.Total G)} {c : Quiver.Total G} :
    c ∈ gsetMul A B ↔ ∃ α ∈ A, ∃ β ∈ B, ∃ h : α.left = β.right, gmul α β h = c := Iff.rfl

/-- An element `gmul α β h` belongs to `gsetMul A B` whenever `α ∈ A` and `β ∈ B`. -/
theorem gmul_mem_gsetMul {A B : Set (Quiver.Total G)} {α β : Quiver.Total G}
    (hα : α ∈ A) (hβ : β ∈ B) (h : α.left = β.right) : gmul α β h ∈ gsetMul A B :=
  ⟨α, hα, β, hβ, h, rfl⟩

end GeometricOps

/-- A topological groupoid is **étale** if its source map `Quiver.Total.left` is a local
homeomorphism. -/
class IsEtaleGroupoid (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] : Prop extends TauCeti.IsTopologicalGroupoid G where
  /-- The source map from total arrows to objects is a local homeomorphism. -/
  isLocalHomeomorph_source : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total G → G)

section BasicMaps

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

section TopologicalGroupoid

variable [TauCeti.IsTopologicalGroupoid G]

/-- The source map `Quiver.Total.left` of a topological groupoid is continuous. -/
@[fun_prop] theorem continuous_source : Continuous (Quiver.Total.left : Quiver.Total G → G) :=
  TauCeti.IsTopologicalGroupoid.continuous_source

/-- The target map `Quiver.Total.right` of a topological groupoid is continuous. -/
@[fun_prop] theorem continuous_target : Continuous (Quiver.Total.right : Quiver.Total G → G) :=
  TauCeti.IsTopologicalGroupoid.continuous_target

/-- The unit map `gunit : G → Quiver.Total G` is continuous. -/
@[fun_prop] theorem continuous_gunit : Continuous (gunit : G → Quiver.Total G) :=
  TauCeti.IsTopologicalGroupoid.continuous_unit

/-- The inversion map `ginv : Quiver.Total G → Quiver.Total G` is continuous. -/
@[fun_prop] theorem continuous_ginv : Continuous (ginv : Quiver.Total G → Quiver.Total G) :=
  TauCeti.IsTopologicalGroupoid.continuous_inverse

variable (G) in
/-- Inversion on `Quiver.Total G` is a homeomorphism. -/
noncomputable def inverseHomeomorph : Quiver.Total G ≃ₜ Quiver.Total G where
  toFun := ginv
  invFun := ginv
  left_inv := ginv_ginv
  right_inv := ginv_ginv
  continuous_toFun := continuous_ginv
  continuous_invFun := continuous_ginv

/-- Forward application of `inverseHomeomorph`. -/
@[simp] theorem inverseHomeomorph_apply (γ : Quiver.Total G) :
    inverseHomeomorph G γ = ginv γ := rfl

/-- Inverse application of `inverseHomeomorph`. -/
@[simp] theorem inverseHomeomorph_symm_apply (γ : Quiver.Total G) :
    (inverseHomeomorph G).symm γ = ginv γ := rfl

/-- Geometric multiplication is continuous on the subspace of composable pairs. -/
@[fun_prop] theorem continuous_gmul :
    Continuous fun p : {p : Quiver.Total G × Quiver.Total G // p.1.left = p.2.right} ↦
      gmul p.val.1 p.val.2 p.property :=
  TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    (((continuous_snd.comp continuous_subtypeVal).prodMk
      (continuous_fst.comp continuous_subtypeVal)).subtype_mk fun p ↦ p.property.symm)

end TopologicalGroupoid

/-- Definitional characterization of `IsEtaleGroupoid`. -/
theorem isEtaleGroupoid_def :
    IsEtaleGroupoid G ↔
      TauCeti.IsTopologicalGroupoid G ∧
        IsLocalHomeomorph (Quiver.Total.left : Quiver.Total G → G) :=
  ⟨fun h ↦ ⟨h.toIsTopologicalGroupoid, h.isLocalHomeomorph_source⟩,
   fun ⟨h1, h2⟩ ↦ @IsEtaleGroupoid.mk G _ _ _ _ h1 h2⟩

/-- Explicit characterization of `IsEtaleGroupoid` in terms of geometric structure maps. -/
theorem isEtaleGroupoid_iff :
    IsEtaleGroupoid G ↔
      Continuous (Quiver.Total.left : Quiver.Total G → G) ∧
      Continuous (Quiver.Total.right : Quiver.Total G → G) ∧
      Continuous (gunit : G → Quiver.Total G) ∧
      Continuous (ginv : Quiver.Total G → Quiver.Total G) ∧
      Continuous (fun p : {p : Quiver.Total G × Quiver.Total G // p.1.left = p.2.right} ↦
        gmul p.val.1 p.val.2 p.property) ∧
      IsLocalHomeomorph (Quiver.Total.left : Quiver.Total G → G) := by
  refine ⟨fun h ↦ ⟨continuous_source, continuous_target, continuous_gunit,
      continuous_ginv, continuous_gmul, IsEtaleGroupoid.isLocalHomeomorph_source⟩, ?_⟩
  rintro ⟨hs, ht, hu, hi, hm, hl⟩
  exact
    { continuous_source := hs, continuous_target := ht, continuous_unit := hu
      continuous_inverse := hi
      continuous_comp := hm.comp (((continuous_snd.comp continuous_subtypeVal).prodMk
        (continuous_fst.comp continuous_subtypeVal)).subtype_mk fun p ↦ p.property.symm)
      isLocalHomeomorph_source := hl }

/-- A topological groupoid is étale if and only if its target map is a local homeomorphism. -/
theorem isEtaleGroupoid_iff_target :
    IsEtaleGroupoid G ↔
      TauCeti.IsTopologicalGroupoid G ∧
        IsLocalHomeomorph (Quiver.Total.right : Quiver.Total G → G) :=
  ⟨fun h ↦ ⟨h.toIsTopologicalGroupoid,
      (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target G).mp
        h.isLocalHomeomorph_source⟩,
   fun ⟨h1, h2⟩ ↦ @IsEtaleGroupoid.mk G _ _ _ _ h1
      ((TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target G).mpr h2)⟩

namespace IsEtaleGroupoid

variable [IsEtaleGroupoid G]

/-- The target map `Quiver.Total.right` of an étale groupoid is a local homeomorphism. -/
theorem isLocalHomeomorph_target :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total G → G) :=
  (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target G).mp
    IsEtaleGroupoid.isLocalHomeomorph_source

/-- The source map of an étale groupoid is an open map. -/
theorem isOpenMap_source : IsOpenMap (Quiver.Total.left : Quiver.Total G → G) :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isOpenMap

/-- The target map of an étale groupoid is an open map. -/
theorem isOpenMap_target : IsOpenMap (Quiver.Total.right : Quiver.Total G → G) :=
  isLocalHomeomorph_target.isOpenMap

/-- Geometric multiplication in an étale groupoid is continuous on composable pairs. -/
@[fun_prop] theorem continuous_gmul :
    Continuous fun p : {p : Quiver.Total G × Quiver.Total G // p.1.left = p.2.right} ↦
      gmul p.val.1 p.val.2 p.property := CStarAlgebra.EtaleGroupoid.continuous_gmul

/-- Inversion in an étale groupoid is continuous. -/
@[fun_prop] theorem continuous_ginv : Continuous (ginv : Quiver.Total G → Quiver.Total G) :=
  CStarAlgebra.EtaleGroupoid.continuous_ginv

end IsEtaleGroupoid

/-- The geometric product of two open subsets of an étale groupoid is open. -/
theorem isOpen_gsetMul [IsEtaleGroupoid G]
    {U V : Set (Quiver.Total G)} (hU : IsOpen U) (hV : IsOpen V) : IsOpen (gsetMul U V) := by
  refine isOpen_iff_mem_nhds.mpr fun γ ⟨α, hα, β, hβ, h, hγ⟩ ↦ ?_
  subst hγ
  have hev := TauCeti.eventually_exists_comp_eq IsEtaleGroupoid.isOpenMap_source h.symm
    (hV.mem_nhds hβ) (hU.mem_nhds hα)
  exact hev.mono fun δ ⟨β', hβ', α', hα', h', hcomp⟩ ↦ ⟨α', hα', β', hβ', h'.symm, hcomp⟩

end BasicMaps

/-! ### Section 2: Unit Space and Object-Space Inheritance -/

section UnitSpace

variable {G : Type*} [Category G]

variable (G) in
/-- The unit space `G^{(0)}` of a groupoid, realized as the range of `gunit`. -/
def unitSpace : Set (Quiver.Total G) := Set.range gunit

/-- Definitional formula for `unitSpace`. -/
theorem unitSpace_def : unitSpace G = Set.range gunit := rfl

/-- Membership characterization for `unitSpace`. -/
@[simp, grind =] theorem mem_unitSpace_iff {γ : Quiver.Total G} :
    γ ∈ unitSpace G ↔ ∃ x : G, gunit x = γ := Iff.rfl

/-- Every unit arrow belongs to `unitSpace`. -/
theorem gunit_mem_unitSpace (x : G) : gunit x ∈ unitSpace G := ⟨x, rfl⟩

/-- Any arrow in the unit space equals the unit at its source. -/
theorem eq_gunit_left_of_mem_unitSpace {γ : Quiver.Total G} (hγ : γ ∈ unitSpace G) :
    γ = gunit γ.left := by obtain ⟨x, rfl⟩ := hγ; rfl

/-- Inversion preserves membership in the unit space. -/
theorem ginv_mem_unitSpace_iff [IsGroupoid G] {γ : Quiver.Total G} :
    ginv γ ∈ unitSpace G ↔ γ ∈ unitSpace G := by
  constructor
  · rintro ⟨x, hx⟩; have := congrArg ginv hx
    simp only [ginv_gunit, ginv_ginv] at this; exact ⟨x, this⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, (ginv_gunit x).symm⟩

section Topological

variable [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [TauCeti.IsTopologicalGroupoid G]

variable (G) in
/-- The canonical homeomorphism between objects `G` and `unitSpace G`. -/
def unitHomeomorph : G ≃ₜ unitSpace G where
  toFun x := ⟨gunit x, x, rfl⟩
  invFun γ := γ.val.left
  left_inv _ := rfl
  right_inv := by rintro ⟨_, x, rfl⟩; rfl
  continuous_toFun := continuous_gunit.subtype_mk _
  continuous_invFun := continuous_source.comp continuous_subtypeVal

/-- Forward application of `unitHomeomorph`. -/
@[simp] theorem unitHomeomorph_apply (x : G) : (unitHomeomorph G x).val = gunit x := rfl

/-- Inverse application of `unitHomeomorph`. -/
@[simp] theorem unitHomeomorph_symm_apply (γ : unitSpace G) :
    (unitHomeomorph G).symm γ = γ.val.left := rfl

/-- When the arrow space is Hausdorff, `gunit` is a closed embedding. -/
theorem isClosedEmbedding_gunit [T2Space (Quiver.Total G)] :
    IsClosedEmbedding (gunit : G → Quiver.Total G) :=
  ⟨TauCeti.IsTopologicalGroupoid.isEmbedding_unit (C := G),
    TauCeti.isClosed_range_unit continuous_gunit continuous_source⟩

/-- When the arrow space is Hausdorff, the unit space is closed in the arrow space. -/
theorem isClosed_unitSpace [T2Space (Quiver.Total G)] : IsClosed (unitSpace G) :=
  isClosedEmbedding_gunit.isClosed_range

/-- If the arrow space is Hausdorff, the object space is Hausdorff. -/
theorem t2Space_obj [T2Space (Quiver.Total G)] : T2Space G :=
  (TauCeti.IsTopologicalGroupoid.isEmbedding_unit (C := G)).t2Space

/-- If the arrow space is second countable, the object space is second countable. -/
theorem secondCountableTopology_obj [SecondCountableTopology (Quiver.Total G)] :
    SecondCountableTopology G :=
  (TauCeti.IsTopologicalGroupoid.isEmbedding_unit (C := G)).isInducing.secondCountableTopology

/-- If the arrow space is $\sigma$-compact, the object space is $\sigma$-compact. -/
theorem sigmaCompactSpace_obj [SigmaCompactSpace (Quiver.Total G)] : SigmaCompactSpace G := by
  have hsurj : Set.range (Quiver.Total.left : Quiver.Total G → G) = Set.univ :=
    Set.range_eq_univ.mpr fun x ↦ ⟨gunit x, rfl⟩
  exact isSigmaCompact_univ_iff.mp (hsurj ▸ isSigmaCompact_range continuous_source)

/-- If the arrow space is compact, the object space is compact. -/
theorem compactSpace_obj [CompactSpace (Quiver.Total G)] : CompactSpace G := by
  have hsurj : Set.range (Quiver.Total.left : Quiver.Total G → G) = Set.univ :=
    Set.range_eq_univ.mpr fun x ↦ ⟨gunit x, rfl⟩
  exact isCompact_univ_iff.mp (hsurj ▸ isCompact_range continuous_source)

end Topological

section Etale

variable [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [IsEtaleGroupoid G]

/-- In an étale groupoid, `gunit : G → Quiver.Total G` is an open embedding. -/
theorem isOpenEmbedding_gunit : IsOpenEmbedding (gunit : G → Quiver.Total G) :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isOpenEmbedding_of_comp
    IsOpenEmbedding.id continuous_gunit

/-- In an étale groupoid, `unitSpace G` is open in the arrow space. -/
theorem isOpen_unitSpace : IsOpen (unitSpace G) := isOpenEmbedding_gunit.isOpen_range

/-- In a Hausdorff étale groupoid, `unitSpace G` is clopen. -/
theorem isClopen_unitSpace [T2Space (Quiver.Total G)] : IsClopen (unitSpace G) :=
  ⟨isClosed_unitSpace, isOpen_unitSpace⟩

/-- In a Hausdorff étale groupoid, `Set.range gunit` is clopen. -/
theorem isClopen_range_gunit [T2Space (Quiver.Total G)] :
    IsClopen (Set.range (gunit : G → Quiver.Total G)) := isClopen_unitSpace

/-- In an étale groupoid, local compactness of the arrow space passes to the object space. -/
theorem locallyCompactSpace_obj [LocallyCompactSpace (Quiver.Total G)] :
    LocallyCompactSpace G := isOpenEmbedding_gunit.locallyCompactSpace

end Etale

end UnitSpace

/-! ### Section 3: Canonical Étale Groupoid Instances -/

section Instances

/-- The unit groupoid `Discrete X` on any topological space is étale. -/
instance instIsEtaleGroupoidDiscrete (X : Type*) [TopologicalSpace X] :
    IsEtaleGroupoid (Discrete X) where
  isLocalHomeomorph_source := by
    have hcomp : (Quiver.Total.left : Quiver.Total (Discrete X) → Discrete X) =
        (TauCeti.UnitGroupoid.objectHomeomorph X).symm ∘
          TauCeti.UnitGroupoid.arrowHomeomorph X := by
      funext a; apply (TauCeti.UnitGroupoid.objectHomeomorph X).injective; simp
    rw [hcomp]
    exact (TauCeti.UnitGroupoid.objectHomeomorph X).symm.isLocalHomeomorph.comp
      (TauCeti.UnitGroupoid.arrowHomeomorph X).isLocalHomeomorph

/-- The one-object groupoid `SingleObj Γ` of a discrete topological group is étale. -/
instance instIsEtaleGroupoidSingleObj (Γ : Type*) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [DiscreteTopology Γ] :
    IsEtaleGroupoid (SingleObj Γ) where
  isLocalHomeomorph_source := by
    have hdisc : DiscreteTopology (Quiver.Total (SingleObj Γ)) :=
      (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).discreteTopology_iff.mpr inferInstance
    refine IsLocalHomeomorph.mk _ fun a ↦ ⟨{
      toFun := fun _ ↦ SingleObj.star Γ, invFun := fun _ ↦ a
      source := {a}, target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _, map_target' := fun _ _ ↦ rfl
      left_inv' := fun _ hb ↦ (Set.mem_singleton_iff.mp hb).symm
      right_inv' := fun x _ ↦ Subsingleton.elim _ x
      open_source := isOpen_discrete {a}, open_target := isOpen_univ
      continuousOn_toFun := continuous_const.continuousOn
      continuousOn_invFun := continuous_const.continuousOn
    }, rfl, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The action groupoid `ActionCategory Γ X` of a continuous action of a discrete group is
étale. -/
instance instIsEtaleGroupoidActionCategory (Γ X : Type*) [Group Γ] [MulAction Γ X]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace X] [ContinuousSMul Γ X] : IsEtaleGroupoid (ActionCategory Γ X) where
  isLocalHomeomorph_source := TauCeti.ActionGroupoid.isLocalHomeomorph_source Γ X

/-- The product of two étale groupoids is an étale groupoid. -/
instance instIsEtaleGroupoidProd {G H : Type*} [Category G] [IsGroupoid G] [Category H]
    [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsEtaleGroupoid G] [IsEtaleGroupoid H] : IsEtaleGroupoid (G × H) where
  isLocalHomeomorph_source := TauCeti.isLocalHomeomorph_source_prod
    IsEtaleGroupoid.isLocalHomeomorph_source IsEtaleGroupoid.isLocalHomeomorph_source

/-- The full restriction of an étale groupoid to an open set of objects is étale. -/
theorem IsEtaleGroupoid.fullSubcategory_of_isOpen {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
    (P : ObjectProperty G) (hP : IsOpen {x : G | P x}) : IsEtaleGroupoid P.FullSubcategory where
  isLocalHomeomorph_source := TauCeti.isLocalHomeomorph_source_fullSubcategory hP
    IsEtaleGroupoid.isLocalHomeomorph_source continuous_target

/-- The full restriction of an étale groupoid to a saturated property of objects is étale. -/
instance IsEtaleGroupoid.fullSubcategory_of_isClosedUnderIsomorphisms {G : Type*} [Category G]
    [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
    (P : ObjectProperty G) [P.IsClosedUnderIsomorphisms] :
    IsEtaleGroupoid P.FullSubcategory where
  isLocalHomeomorph_source :=
    TauCeti.isLocalHomeomorph_source_fullSubcategory_of_isClosedUnderIsomorphisms
      IsEtaleGroupoid.isLocalHomeomorph_source

end Instances

/-! ### Section 4: Source and Range Fibers -/

section Fibers

variable {G : Type*} [Category G]

variable (G) in
/-- The source fiber `G_x = {γ | γ.left = x}` as a subset of `Quiver.Total G`. -/
def sourceFiber (x : G) : Set (Quiver.Total G) := {γ | γ.left = x}

variable (G) in
/-- The range fiber `G^x = {γ | γ.right = x}` as a subset of `Quiver.Total G`. -/
def rangeFiber (x : G) : Set (Quiver.Total G) := {γ | γ.right = x}

/-- Definitional formula for `sourceFiber`. -/
theorem sourceFiber_def (x : G) : sourceFiber G x = {γ | γ.left = x} := rfl

/-- Definitional formula for `rangeFiber`. -/
theorem rangeFiber_def (x : G) : rangeFiber G x = {γ | γ.right = x} := rfl

/-- Membership characterization for `sourceFiber`. -/
@[simp, grind =] theorem mem_sourceFiber_iff {γ : Quiver.Total G} {x : G} :
    γ ∈ sourceFiber G x ↔ γ.left = x := Iff.rfl

/-- Membership characterization for `rangeFiber`. -/
@[simp, grind =] theorem mem_rangeFiber_iff {γ : Quiver.Total G} {x : G} :
    γ ∈ rangeFiber G x ↔ γ.right = x := Iff.rfl

variable (G) in
/-- The source fiber `G_x = {γ : Quiver.Total G // γ.left = x}` as a subtype. -/
abbrev SourceFiber (x : G) : Type _ := {γ : Quiver.Total G // γ.left = x}

variable (G) in
/-- The range fiber `G^x = {γ : Quiver.Total G // γ.right = x}` as a subtype. -/
abbrev RangeFiber (x : G) : Type _ := {γ : Quiver.Total G // γ.right = x}

section FiberEquivs

variable [IsGroupoid G]

/-- Inversion maps source fibers to range fibers. -/
@[grind =] theorem ginv_mem_rangeFiber_iff {γ : Quiver.Total G} {x : G} :
    ginv γ ∈ rangeFiber G x ↔ γ ∈ sourceFiber G x := Iff.rfl

/-- Inversion maps range fibers to source fibers. -/
@[grind =] theorem ginv_mem_sourceFiber_iff {γ : Quiver.Total G} {x : G} :
    ginv γ ∈ sourceFiber G x ↔ γ ∈ rangeFiber G x := Iff.rfl

/-- Inversion identifies the source fiber `G_x` with the range fiber `G^x`. -/
noncomputable def sourceFiberEquivRangeFiber (x : G) : SourceFiber G x ≃ RangeFiber G x where
  toFun γ := ⟨ginv γ.val, γ.property⟩
  invFun γ := ⟨ginv γ.val, γ.property⟩
  left_inv γ := Subtype.ext (ginv_ginv γ.val)
  right_inv γ := Subtype.ext (ginv_ginv γ.val)

/-- Forward application of `sourceFiberEquivRangeFiber`. -/
@[simp] theorem sourceFiberEquivRangeFiber_apply (x : G) (γ : SourceFiber G x) :
    (sourceFiberEquivRangeFiber x γ).val = ginv γ.val := rfl

/-- Inverse application of `sourceFiberEquivRangeFiber`. -/
@[simp] theorem sourceFiberEquivRangeFiber_symm_apply (x : G) (γ : RangeFiber G x) :
    ((sourceFiberEquivRangeFiber x).symm γ).val = ginv γ.val := rfl

/-- Right multiplication by an arrow `η` identifies `G_{r(η)}` with `G_{s(η)}`. -/
noncomputable def sourceFiberEquivOfArrow (η : Quiver.Total G) :
    SourceFiber G η.right ≃ SourceFiber G η.left where
  toFun α := ⟨gmul α.val η α.property, gmul_left _ _ _⟩
  invFun β := ⟨gmul β.val (ginv η) β.property, gmul_left _ _ _⟩
  left_inv α := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hα⟩ := α; obtain ⟨c, d, g⟩ := η
    dsimp only at hα; subst hα; simp [ginv_def]
  right_inv β := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hβ⟩ := β; obtain ⟨c, d, g⟩ := η
    dsimp only at hβ; subst hβ; simp [ginv_def]

/-- Forward application of `sourceFiberEquivOfArrow`. -/
@[simp] theorem sourceFiberEquivOfArrow_apply (η : Quiver.Total G)
    (α : SourceFiber G η.right) : (sourceFiberEquivOfArrow η α).val = gmul α.val η α.property := rfl

/-- Inverse application of `sourceFiberEquivOfArrow`. -/
@[simp] theorem sourceFiberEquivOfArrow_symm_apply (η : Quiver.Total G)
    (β : SourceFiber G η.left) :
    ((sourceFiberEquivOfArrow η).symm β).val = gmul β.val (ginv η) β.property := rfl

/-- Left multiplication by an arrow `η` identifies `G^{s(η)}` with `G^{r(η)}`. -/
noncomputable def rangeFiberEquivOfArrow (η : Quiver.Total G) :
    RangeFiber G η.left ≃ RangeFiber G η.right where
  toFun α := ⟨gmul η α.val α.property.symm, gmul_right _ _ _⟩
  invFun β := ⟨gmul (ginv η) β.val β.property.symm, gmul_right _ _ _⟩
  left_inv α := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hα⟩ := α; obtain ⟨c, d, g⟩ := η
    dsimp only at hα; subst hα; simp [ginv_def]
  right_inv β := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hβ⟩ := β; obtain ⟨c, d, g⟩ := η
    dsimp only at hβ; subst hβ; simp [ginv_def]

/-- Forward application of `rangeFiberEquivOfArrow`. -/
@[simp] theorem rangeFiberEquivOfArrow_apply (η : Quiver.Total G)
    (α : RangeFiber G η.left) : (rangeFiberEquivOfArrow η α).val = gmul η α.val α.property.symm :=
      rfl

/-- Inverse application of `rangeFiberEquivOfArrow`. -/
@[simp] theorem rangeFiberEquivOfArrow_symm_apply (η : Quiver.Total G)
    (β : RangeFiber G η.right) :
    ((rangeFiberEquivOfArrow η).symm β).val = gmul (ginv η) β.val β.property.symm := rfl

/-- For an arrow `γ`, the map `η ↦ γ η⁻¹` identifies `G_{s(γ)}` with `G^{r(γ)}`. -/
noncomputable def sourceFiberEquivRangeFiberOfArrow (γ : Quiver.Total G) :
    SourceFiber G γ.left ≃ RangeFiber G γ.right where
  toFun η := ⟨gmul γ (ginv η.val) η.property.symm, gmul_right _ _ _⟩
  invFun α := ⟨gmul (ginv α.val) γ α.property, gmul_left _ _ _⟩
  left_inv η := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hη⟩ := η; obtain ⟨c, d, g⟩ := γ
    dsimp only at hη; subst hη; simp [ginv_def]
  right_inv α := Subtype.ext <| by
    obtain ⟨⟨a, b, f⟩, hα⟩ := α; obtain ⟨c, d, g⟩ := γ
    dsimp only at hα; subst hα; simp [ginv_def]

/-- Forward application of `sourceFiberEquivRangeFiberOfArrow`. -/
@[simp] theorem sourceFiberEquivRangeFiberOfArrow_apply (γ : Quiver.Total G)
    (η : SourceFiber G γ.left) :
    (sourceFiberEquivRangeFiberOfArrow γ η).val = gmul γ (ginv η.val) η.property.symm := rfl

/-- Inverse application of `sourceFiberEquivRangeFiberOfArrow`. -/
@[simp] theorem sourceFiberEquivRangeFiberOfArrow_symm_apply (γ : Quiver.Total G)
    (α : RangeFiber G γ.right) :
    ((sourceFiberEquivRangeFiberOfArrow γ).symm α).val = gmul (ginv α.val) γ α.property := rfl

end FiberEquivs

section FiberTopology

variable [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

/-- In a Hausdorff topological groupoid, every source fiber is closed. -/
theorem isClosed_sourceFiber [TauCeti.IsTopologicalGroupoid G] [T2Space (Quiver.Total G)]
    (x : G) : IsClosed (sourceFiber G x) :=
  have := t2Space_obj (G := G); isClosed_singleton.preimage continuous_source

/-- In a Hausdorff topological groupoid, every range fiber is closed. -/
theorem isClosed_rangeFiber [TauCeti.IsTopologicalGroupoid G] [T2Space (Quiver.Total G)]
    (x : G) : IsClosed (rangeFiber G x) :=
  have := t2Space_obj (G := G); isClosed_singleton.preimage continuous_target

/-- In an étale groupoid, every source fiber is discrete as a subset. -/
theorem isDiscrete_sourceFiber [IsEtaleGroupoid G] (x : G) : IsDiscrete (sourceFiber G x) :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective.isDiscrete_preimage_singleton x

/-- In an étale groupoid, every source fiber carries the discrete topology. -/
theorem discreteTopology_sourceFiber [IsEtaleGroupoid G] (x : G) :
    DiscreteTopology (SourceFiber G x) := (isDiscrete_sourceFiber x).to_subtype

/-- In an étale groupoid, every range fiber is discrete as a subset. -/
theorem isDiscrete_rangeFiber [IsEtaleGroupoid G] (x : G) : IsDiscrete (rangeFiber G x) :=
  IsEtaleGroupoid.isLocalHomeomorph_target.isLocallyInjective.isDiscrete_preimage_singleton x

/-- In an étale groupoid, every range fiber carries the discrete topology. -/
theorem discreteTopology_rangeFiber [IsEtaleGroupoid G] (x : G) :
    DiscreteTopology (RangeFiber G x) := (isDiscrete_rangeFiber x).to_subtype

end FiberTopology

end Fibers

/-! ### Section 5: Open Bisections, Basis, Uniform Finiteness, and Partitions of Unity -/

section OpenBisections

section Definition

variable {G : Type*} [Quiver G] [TopologicalSpace (Quiver.Total G)]

/-- An **open bisection** is an open subset `B` of total arrows on which both the source and
target maps are injective. -/
def IsOpenBisection (B : Set (Quiver.Total G)) : Prop :=
  IsOpen B ∧ Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B

/-- Definitional formula for `IsOpenBisection`. -/
theorem isOpenBisection_def (B : Set (Quiver.Total G)) :
    IsOpenBisection B ↔
      IsOpen B ∧ Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B := Iff.rfl

/-- Characterization of `IsOpenBisection`. -/
@[simp, grind =] theorem isOpenBisection_iff (B : Set (Quiver.Total G)) :
    IsOpenBisection B ↔
      IsOpen B ∧ Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B := Iff.rfl

/-- An open bisection is open in the arrow space. -/
theorem IsOpenBisection.isOpen {B : Set (Quiver.Total G)} (hB : IsOpenBisection B) :
    IsOpen B := hB.1

/-- The source map is injective on an open bisection. -/
theorem IsOpenBisection.injOn_left {B : Set (Quiver.Total G)} (hB : IsOpenBisection B) :
    Set.InjOn Quiver.Total.left B := hB.2.1

/-- The target map is injective on an open bisection. -/
theorem IsOpenBisection.injOn_right {B : Set (Quiver.Total G)} (hB : IsOpenBisection B) :
    Set.InjOn Quiver.Total.right B := hB.2.2

/-- The empty set is an open bisection. -/
theorem isOpenBisection_empty : IsOpenBisection (∅ : Set (Quiver.Total G)) :=
  ⟨isOpen_empty, Set.injOn_empty _, Set.injOn_empty _⟩

/-- Any open subset of an open bisection is an open bisection. -/
theorem IsOpenBisection.subset_of_isOpen {B U : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) (hU : IsOpen U) (hUB : U ⊆ B) : IsOpenBisection U :=
  ⟨hU, hB.injOn_left.mono hUB, hB.injOn_right.mono hUB⟩

/-- The intersection of two open bisections is an open bisection. -/
theorem IsOpenBisection.inter {B₁ B₂ : Set (Quiver.Total G)}
    (h₁ : IsOpenBisection B₁) (h₂ : IsOpenBisection B₂) : IsOpenBisection (B₁ ∩ B₂) :=
  h₁.subset_of_isOpen (h₁.isOpen.inter h₂.isOpen) Set.inter_subset_left

/-- An open bisection meets every source fiber in at most one arrow. -/
theorem IsOpenBisection.subsingleton_inter_sourceFiber {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) (x : G) : (B ∩ Quiver.Total.left ⁻¹' {x}).Subsingleton :=
  fun _ ⟨hαB, hαx⟩ _ ⟨hβB, hβx⟩ ↦ hB.injOn_left hαB hβB (hαx.trans hβx.symm)

/-- An open bisection meets every range fiber in at most one arrow. -/
theorem IsOpenBisection.subsingleton_inter_rangeFiber {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) (x : G) : (B ∩ Quiver.Total.right ⁻¹' {x}).Subsingleton :=
  fun _ ⟨hαB, hαx⟩ _ ⟨hβB, hβx⟩ ↦ hB.injOn_right hαB hβB (hαx.trans hβx.symm)

end Definition

section EtaleOperations

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- The inverse image `ginv '' B` of an open bisection is an open bisection. -/
theorem IsOpenBisection.inv [TauCeti.IsTopologicalGroupoid G] {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpenBisection (ginv '' B) :=
  ⟨(inverseHomeomorph G).isOpenMap _ hB.isOpen,
    by rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h; exact congrArg ginv (hB.injOn_right hα hβ h),
    by rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h; exact congrArg ginv (hB.injOn_left hα hβ h)⟩

variable [IsEtaleGroupoid G]

/-- In an étale groupoid, the source map restricts to an open embedding on an open bisection. -/
theorem IsOpenBisection.isOpenEmbedding_left {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpenEmbedding (B.domRestrict Quiver.Total.left) :=
  .of_continuous_injective_isOpenMap (continuous_source.comp continuous_subtypeVal)
    (Set.injOn_iff_injective.mp hB.injOn_left)
    (IsEtaleGroupoid.isOpenMap_source.comp hB.isOpen.isOpenMap_subtypeVal)

/-- In an étale groupoid, the target map restricts to an open embedding on an open bisection. -/
theorem IsOpenBisection.isOpenEmbedding_right {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpenEmbedding (B.domRestrict Quiver.Total.right) :=
  .of_continuous_injective_isOpenMap (continuous_target.comp continuous_subtypeVal)
    (Set.injOn_iff_injective.mp hB.injOn_right)
    (IsEtaleGroupoid.isOpenMap_target.comp hB.isOpen.isOpenMap_subtypeVal)

/-- In an étale groupoid, the source image of an open bisection is open. -/
theorem IsOpenBisection.image_left_isOpen {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpen (Quiver.Total.left '' B) :=
  IsEtaleGroupoid.isOpenMap_source B hB.isOpen

/-- In an étale groupoid, the target image of an open bisection is open. -/
theorem IsOpenBisection.image_right_isOpen {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpen (Quiver.Total.right '' B) :=
  IsEtaleGroupoid.isOpenMap_target B hB.isOpen

/-- Equivalence between `IsOpenBisection` and open-embedding restrictions in étale groupoids. -/
theorem isOpenBisection_iff_isOpenEmbedding {B : Set (Quiver.Total G)} :
    IsOpenBisection B ↔ IsOpen B ∧ IsOpenEmbedding (B.domRestrict Quiver.Total.left) ∧
      IsOpenEmbedding (B.domRestrict Quiver.Total.right) :=
  ⟨fun hB ↦ ⟨hB.isOpen, hB.isOpenEmbedding_left, hB.isOpenEmbedding_right⟩,
   fun ⟨hB, hl, hr⟩ ↦ ⟨hB, Set.injOn_iff_injective.mpr hl.injective,
      Set.injOn_iff_injective.mpr hr.injective⟩⟩

/-- In an étale groupoid, the unit space is an open bisection. -/
theorem isOpenBisection_unitSpace : IsOpenBisection (unitSpace G) :=
  ⟨isOpen_unitSpace, by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg gunit h,
    by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg gunit h⟩

/-- The geometric product of two open bisections in an étale groupoid is an open bisection. -/
theorem IsOpenBisection.mul {B₁ B₂ : Set (Quiver.Total G)}
    (h₁ : IsOpenBisection B₁) (h₂ : IsOpenBisection B₂) :
    IsOpenBisection {c | ∃ α ∈ B₁, ∃ β ∈ B₂, ∃ h : α.left = β.right, gmul α β h = c} := by
  refine ⟨isOpen_gsetMul h₁.isOpen h₂.isOpen, ?_, ?_⟩
  · rintro _ ⟨α₁, hα₁, β₁, hβ₁, h1, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h2, rfl⟩ hl
    have hβ : β₁ = β₂ := h₂.injOn_left hβ₁ hβ₂ (by simpa [gmul_left] using hl)
    exact gmul_congr (h₁.injOn_left hα₁ hα₂
      (h1.trans ((congrArg Quiver.Total.right hβ).trans h2.symm))) hβ h1 h2
  · rintro _ ⟨α₁, hα₁, β₁, hβ₁, h1, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h2, rfl⟩ hr
    have hα : α₁ = α₂ := h₁.injOn_right hα₁ hα₂ (by simpa [gmul_right] using hr)
    exact gmul_congr hα (h₂.injOn_right hβ₁ hβ₂
      (h1.symm.trans ((congrArg Quiver.Total.left hα).trans h2))) h1 h2

/-- The geometric set product `gsetMul B₁ B₂` of two open bisections is an open bisection. -/
theorem IsOpenBisection.gsetMul {B₁ B₂ : Set (Quiver.Total G)}
    (h₁ : IsOpenBisection B₁) (h₂ : IsOpenBisection B₂) : IsOpenBisection (gsetMul B₁ B₂) :=
  h₁.mul h₂

/-- Every open neighborhood of an arrow in an étale groupoid contains an open bisection. -/
theorem exists_isOpenBisection_mem_subset {U : Set (Quiver.Total G)}
    (hU : IsOpen U) {γ : Quiver.Total G} (hγ : γ ∈ U) :
    ∃ B : Set (Quiver.Total G), IsOpenBisection B ∧ γ ∈ B ∧ B ⊆ U := by
  obtain ⟨V₁, hV₁, hγ₁, hinj₁⟩ := IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective γ
  obtain ⟨V₂, hV₂, hγ₂, hinj₂⟩ := IsEtaleGroupoid.isLocalHomeomorph_target.isLocallyInjective γ
  exact ⟨U ∩ (V₁ ∩ V₂), ⟨hU.inter (hV₁.inter hV₂),
    hinj₁.mono (Set.inter_subset_right.trans Set.inter_subset_left),
    hinj₂.mono (Set.inter_subset_right.trans Set.inter_subset_right)⟩,
    ⟨hγ, hγ₁, hγ₂⟩, Set.inter_subset_left⟩

/-- Open bisections form a topological basis for the arrow space of an étale groupoid. -/
theorem isTopologicalBasis_isOpenBisection :
    TopologicalSpace.IsTopologicalBasis {B : Set (Quiver.Total G) | IsOpenBisection B} :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hB ↦ hB.isOpen)
    fun _ _ hγU hU ↦ exists_isOpenBisection_mem_subset hU hγU

/-- In a locally compact Hausdorff étale groupoid, every open neighborhood of an arrow contains
a relatively compact open bisection whose closure lies inside the neighborhood. -/
theorem exists_compact_closure_isOpenBisection_subset
    [LocallyCompactSpace (Quiver.Total G)] [T2Space (Quiver.Total G)]
    {U : Set (Quiver.Total G)} (hU : IsOpen U) {γ : Quiver.Total G} (hγ : γ ∈ U) :
    ∃ B : Set (Quiver.Total G),
      IsOpenBisection B ∧ γ ∈ B ∧ IsCompact (closure B) ∧ closure B ⊆ U := by
  obtain ⟨V, hVo, hγV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU
      (Set.singleton_subset_iff.mpr hγ)
  obtain ⟨B, hB, hγB, hBV⟩ := exists_isOpenBisection_mem_subset hVo (hγV rfl)
  exact ⟨B, hB, hγB, hVc.of_isClosed_subset isClosed_closure (closure_mono hBV),
    (closure_mono hBV).trans hVU⟩

end EtaleOperations

section FiberFiniteness

private lemma finite_and_ncard_le_of_cover_subsingleton {G : Type*} [Quiver G]
    {K : Set (Quiver.Total G)} {n : ℕ} {B : Fin n → Set (Quiver.Total G)}
    (hKB : K ⊆ ⋃ i, B i) {p : Quiver.Total G → G} {x : G}
    (hsub : ∀ i, (B i ∩ p ⁻¹' {x}).Subsingleton) :
    (K ∩ p ⁻¹' {x}).Finite ∧ (K ∩ p ⁻¹' {x}).ncard ≤ n := by
  classical
  let f : ↑(K ∩ p ⁻¹' {x}) → Fin n :=
    fun γ ↦ Classical.choose (Set.mem_iUnion.mp (hKB γ.property.1))
  have hf_inj : Function.Injective f := fun γ₁ γ₂ hfeq ↦ by
    have h1 : γ₁.val ∈ B (f γ₁) := Classical.choose_spec (Set.mem_iUnion.mp (hKB γ₁.property.1))
    have h2 : γ₂.val ∈ B (f γ₂) := Classical.choose_spec (Set.mem_iUnion.mp (hKB γ₂.property.1))
    rw [← hfeq] at h2; exact Subtype.ext (hsub (f γ₁) ⟨h1, γ₁.property.2⟩ ⟨h2, γ₂.property.2⟩)
  have hfin : Finite ↑(K ∩ p ⁻¹' {x}) := Finite.of_injective f hf_inj
  refine ⟨Set.toFinite _, ?_⟩; rw [← Nat.card_coe_set_eq]
  simpa using Nat.card_le_card_of_injective f hf_inj

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]

private lemma exists_openBisection_cover {K : Set (Quiver.Total G)} (hK : IsCompact K) :
    ∃ (n : ℕ) (B : Fin n → Set (Quiver.Total G)),
      (∀ i, IsOpenBisection (B i)) ∧ K ⊆ ⋃ i, B i := by
  classical
  choose B hB_bis hB_mem using fun γ : K ↦
    exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ γ.val)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun γ : K ↦ B γ) (fun γ ↦ (hB_bis γ).isOpen)
    fun γ hγ ↦ Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (hB_mem ⟨γ, hγ⟩).1⟩
  let e := t.equivFin
  refine ⟨t.card, fun i ↦ B (e.symm i), fun i ↦ hB_bis _, fun γ hγ ↦ ?_⟩
  obtain ⟨a, ha, hγa⟩ := Set.mem_iUnion₂.mp (ht hγ)
  exact Set.mem_iUnion.mpr ⟨e ⟨a, ha⟩, by simpa using hγa⟩

/-- Every compact subset of an étale groupoid meets each source fiber in a finite set. -/
theorem IsCompact.finite_inter_sourceFiber {K : Set (Quiver.Total G)} (hK : IsCompact K)
    (x : G) : (K ∩ sourceFiber G x).Finite := by
  obtain ⟨_, B, hB, hKB⟩ := exists_openBisection_cover hK
  exact (finite_and_ncard_le_of_cover_subsingleton hKB
    (fun i ↦ (hB i).subsingleton_inter_sourceFiber x)).1

/-- Every compact subset of an étale groupoid meets each range fiber in a finite set. -/
theorem IsCompact.finite_inter_rangeFiber {K : Set (Quiver.Total G)} (hK : IsCompact K)
    (x : G) : (K ∩ rangeFiber G x).Finite := by
  obtain ⟨_, B, hB, hKB⟩ := exists_openBisection_cover hK
  exact (finite_and_ncard_le_of_cover_subsingleton hKB
    (fun i ↦ (hB i).subsingleton_inter_rangeFiber x)).1

/-- **Uniform fiber finiteness on compact sets**: for every compact set `K` in an étale groupoid,
there is a uniform bound `N ≥ 1` on `|K ∩ G_x|` and `|K ∩ G^x|`. -/
theorem exists_ncard_inter_fiber_le {K : Set (Quiver.Total G)} (hK : IsCompact K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : G,
      (K ∩ sourceFiber G x).Finite ∧ (K ∩ sourceFiber G x).ncard ≤ N ∧
      (K ∩ rangeFiber G x).Finite ∧ (K ∩ rangeFiber G x).ncard ≤ N := by
  obtain ⟨n, B, hB, hKB⟩ := exists_openBisection_cover hK
  refine ⟨max n 1, le_max_right n 1, fun x ↦ ?_⟩
  have hs := finite_and_ncard_le_of_cover_subsingleton hKB
    (fun i ↦ (hB i).subsingleton_inter_sourceFiber x)
  have hr := finite_and_ncard_le_of_cover_subsingleton hKB
    (fun i ↦ (hB i).subsingleton_inter_rangeFiber x)
  exact ⟨hs.1, hs.2.trans (le_max_left n 1), hr.1, hr.2.trans (le_max_left n 1)⟩

end FiberFiniteness

section PartitionOfUnity

/-- **Partition of unity subordinate to a finite open cover** on a locally compact Hausdorff
space, returning functions in `C_c(X, ℝ)`. -/
theorem exists_partitionOfUnity_of_isOpen {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [Fintype ι] {K : Set X} (hK : IsCompact K) (B : ι → Set X)
    (hB : ∀ i, IsOpen (B i)) (hKB : K ⊆ ⋃ i, B i) :
    ∃ χ : ι → C_c(X, ℝ), (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧ (∀ i, tsupport (χ i) ⊆ B i) ∧
      (∀ x ∈ K, ∑ i, χ i x = 1) ∧ (∀ x, ∑ i, χ i x ≤ 1) := by
  classical
  have hshrink : ∀ x : K, ∃ (i : ι) (V : Set X),
      IsOpen V ∧ x.val ∈ V ∧ closure V ⊆ B i ∧ IsCompact (closure V) := by
    intro x; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hKB x.property)
    obtain ⟨V, hVo, hxV, hVB, hVc⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton (hB i) (Set.singleton_subset_iff.mpr hxi)
    exact ⟨i, V, hVo, hxV rfl, hVB, hVc⟩
  choose idx V hVo hxV hVB hVc using hshrink
  obtain ⟨S, hSK⟩ := hK.elim_finite_subcover (fun x : K ↦ V x) hVo
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  let W : ι → Set X := fun i ↦ ⋃ x ∈ S.filter (fun y ↦ idx y = i), V x
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ isOpen_biUnion fun x _ ↦ hVo x
  have hKW : K ⊆ ⋃ i, W i := fun x hx ↦ by
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hSK hx)
    exact Set.mem_iUnion.mpr ⟨idx y, Set.mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, rfl⟩, hxy⟩⟩
  have hWc : ∀ i, IsCompact (closure (W i)) ∧ closure (W i) ⊆ B i := fun i ↦ by
    rw [(S.filter (fun y ↦ idx y = i)).closure_biUnion fun x ↦ V x]
    exact ⟨(S.filter (fun y ↦ idx y = i)).isCompact_biUnion fun x _ ↦ hVc x,
      Set.iUnion₂_subset fun x hx ↦ (Finset.mem_filter.mp hx).2 ▸ hVB x⟩
  choose φ hφ1 hφc hφB hφ01 using fun i ↦
    exists_continuousMap_one_of_isCompact_subset_isOpen (hWc i).1 (hB i) (hWc i).2
  obtain ⟨ψ, hψ1, _, hψW, hψ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK (isOpen_iUnion hWo) hKW
  let φ₀ : C(X, ℝ) := 1 - ψ
  have hφ₀01 : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1 := fun x ↦
    ⟨sub_nonneg.mpr (hψ01 x).2, sub_le_self 1 (hψ01 x).1⟩
  have hφ₀K : ∀ x ∈ K, φ₀ x = 0 := fun x hx ↦ by simp [φ₀, hψ1 hx]
  have hφ₀W : ∀ x, x ∉ ⋃ i, W i → φ₀ x = 1 := fun x hx ↦ by
    have hns : x ∉ Function.support ψ := fun hs ↦ hx (hψW (subset_tsupport ψ hs))
    rw [Function.notMem_support] at hns; simp [φ₀, hns]
  let Φ : C(X, ℝ) := φ₀ + ∑ i, φ i
  have hΦ_ge : ∀ x, 1 ≤ Φ x := fun x ↦ by
    have hsn : 0 ≤ ∑ i, φ i x := Finset.sum_nonneg fun i _ ↦ (hφ01 i x).1
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
      have h1 : 1 ≤ ∑ i, φ i x := (hφ1 i₀ (subset_closure hi₀)).symm.le.trans
        (Finset.single_le_sum (fun i _ ↦ (hφ01 i x).1) (Finset.mem_univ i₀))
      simpa [Φ] using add_le_add (hφ₀01 x).1 h1
    · simpa [Φ, hφ₀W x hx] using le_add_of_nonneg_right (a := (1 : ℝ)) hsn
  have hΦ_ne : ∀ x, Φ x ≠ 0 := fun x ↦ (zero_lt_one.trans_le (hΦ_ge x)).ne'
  have hχ_supp : ∀ i, HasCompactSupport (fun x ↦ φ i x / Φ x) ∧
      tsupport (fun x ↦ φ i x / Φ x) ⊆ B i := fun i ↦ by
    have hsupp : Function.support (fun x ↦ φ i x / Φ x) = Function.support (φ i) := by
      ext x; simp [Function.mem_support, hΦ_ne x]
    have hts : tsupport (fun x ↦ φ i x / Φ x) = tsupport (φ i) := by simp only [tsupport, hsupp]
    rw [HasCompactSupport, hts]; exact ⟨hφc i, hφB i⟩
  let χ : ι → C_c(X, ℝ) := fun i ↦
    ⟨⟨fun x ↦ φ i x / Φ x, (φ i).continuous.div Φ.continuous hΦ_ne⟩, (hχ_supp i).1⟩
  refine ⟨χ, ?_, fun i ↦ (hχ_supp i).2, ?_, ?_⟩
  · intro i x; have hΦpos : 0 < Φ x := zero_lt_one.trans_le (hΦ_ge x)
    have hleΦ : φ i x ≤ Φ x := by
      simpa [Φ] using le_add_of_nonneg_of_le (hφ₀01 x).1
        (Finset.single_le_sum (fun j _ ↦ (hφ01 j x).1) (Finset.mem_univ i))
    exact ⟨div_nonneg (hφ01 i x).1 hΦpos.le, (div_le_one hΦpos).mpr hleΦ⟩
  · intro x hx
    have hsum : ∑ i, χ i x = (∑ i, φ i x) * (Φ x)⁻¹ := by
      simp [χ, div_eq_mul_inv, Finset.sum_mul]
    have hΦeq : Φ x = ∑ i, φ i x := by simp [Φ, hφ₀K x hx]
    rw [hsum, ← div_eq_mul_inv, hΦeq]; exact div_self (hΦeq ▸ hΦ_ne x)
  · intro x; have hΦpos : 0 < Φ x := zero_lt_one.trans_le (hΦ_ge x)
    have hsum : ∑ i, χ i x = (∑ i, φ i x) * (Φ x)⁻¹ := by
      simp [χ, div_eq_mul_inv, Finset.sum_mul]
    rw [hsum, ← div_eq_mul_inv, div_le_one hΦpos]
    simpa [Φ] using le_add_of_nonneg_left (a := ∑ i, φ i x) (hφ₀01 x).1

/-- **Partition of unity subordinate to a finite open bisection cover** in a locally compact
Hausdorff étale groupoid. -/
theorem exists_bisection_partitionOfUnity {G ι : Type*} [Quiver G]
    [TopologicalSpace (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]
    [T2Space (Quiver.Total G)] [Fintype ι] {K : Set (Quiver.Total G)} (hK : IsCompact K)
    (B : ι → Set (Quiver.Total G)) (hB : ∀ i, IsOpenBisection (B i)) (hKB : K ⊆ ⋃ i, B i) :
    ∃ χ : ι → C_c(Quiver.Total G, ℝ), (∀ i γ, 0 ≤ χ i γ ∧ χ i γ ≤ 1) ∧
      (∀ i, tsupport (χ i) ⊆ B i) ∧ (∀ γ ∈ K, ∑ i, χ i γ = 1) ∧ (∀ γ, ∑ i, χ i γ ≤ 1) :=
  exists_partitionOfUnity_of_isOpen hK B (fun i ↦ (hB i).isOpen) hKB

end PartitionOfUnity

end OpenBisections

/-! ### Section 6: Concrete Non-Vacuity Checks -/

section NonVacuity

private lemma locallyCompactSpace_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : LocallyCompactSpace X :=
  ⟨fun x _ hx ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hx), isCompact_singleton⟩⟩

/-- Parity-flip action of `Multiplicative ℤ` on `Bool` for concrete non-vacuity checks. -/
@[instance_reducible] def intFlipAction : MulAction (Multiplicative ℤ) Bool where
  smul k b := if Even k.toAdd then b else !b
  one_smul b := by
    change (if Even (1 : Multiplicative ℤ).toAdd then b else !b) = b
    simp [toAdd_one, Even.zero]
  mul_smul k₁ k₂ b := by
    change (if Even (k₁ * k₂).toAdd then b else !b) =
      if Even k₁.toAdd then (if Even k₂.toAdd then b else !b)
      else !(if Even k₂.toAdd then b else !b)
    simp only [toAdd_mul]
    by_cases h₁ : Even k₁.toAdd <;> by_cases h₂ : Even k₂.toAdd <;>
      simp [Int.even_add, h₁, h₂]

/-- Evaluation formula for `intFlipAction` scalar multiplication. -/
@[simp] theorem intFlipAction_smul (k : Multiplicative ℤ) (b : Bool) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ intFlipAction.toSMul) k b =
      if Even k.toAdd then b else !b := rfl

/-- The one-object groupoid of `FreeGroup (Fin 2)` with the discrete topology is a locally
compact Hausdorff étale groupoid with nontrivial source fiber. -/
theorem freeGroupFinTwo_singleObj_isEtaleGroupoid :
    ∃ (_ : TopologicalSpace (FreeGroup (Fin 2)))
      (_ : IsTopologicalGroup (FreeGroup (Fin 2)))
      (_ : DiscreteTopology (FreeGroup (Fin 2))),
      IsEtaleGroupoid (SingleObj (FreeGroup (Fin 2))) ∧
        T2Space (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) ∧
        LocallyCompactSpace (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) ∧
        Nontrivial (SourceFiber (SingleObj (FreeGroup (Fin 2)))
          (SingleObj.star (FreeGroup (Fin 2)))) := by
  let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have hdisc : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  have htop : IsTopologicalGroup (FreeGroup (Fin 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hlcBase : LocallyCompactSpace (FreeGroup (Fin 2)) := locallyCompactSpace_of_discreteTopology
  have ht2 : T2Space (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))).symm.t2Space
  have hlc : LocallyCompactSpace (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph
      (FreeGroup (Fin 2))).isClosedEmbedding.locallyCompactSpace
  have hnt : Nontrivial (SourceFiber (SingleObj (FreeGroup (Fin 2)))
      (SingleObj.star (FreeGroup (Fin 2)))) := by
    refine ⟨⟨⟨gunit (SingleObj.star (FreeGroup (Fin 2))), rfl⟩,
      ⟨⟨SingleObj.star _, SingleObj.star _, FreeGroup.of 0⟩, rfl⟩, fun h ↦ ?_⟩⟩
    have hf : (1 : FreeGroup (Fin 2)) = FreeGroup.of 0 := congrArg (fun x ↦ x.val.hom) h
    let φ : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
    exact absurd (toAdd_one.symm.trans (congrArg (fun g ↦ (φ g).toAdd) hf)) (by decide)
  exact ⟨inferInstance, htop, hdisc, inferInstance, ht2, hlc, hnt⟩

/-- The parity-flip action of `Multiplicative ℤ` on `Bool` yields a locally compact Hausdorff
étale action groupoid with a nontrivial open bisection. -/
theorem actionCategory_int_bool_isEtaleGroupoid :
    let _ := intFlipAction
    IsEtaleGroupoid (ActionCategory (Multiplicative ℤ) Bool) ∧
      T2Space (Quiver.Total (ActionCategory (Multiplicative ℤ) Bool)) ∧
      LocallyCompactSpace (Quiver.Total (ActionCategory (Multiplicative ℤ) Bool)) ∧
      IsOpenBisection {γ : Quiver.Total (ActionCategory (Multiplicative ℤ) Bool) |
        γ.hom.hom = Multiplicative.ofAdd (1 : ℤ)} := by
  let _ := intFlipAction
  have hsmul : ContinuousSMul (Multiplicative ℤ) Bool := ⟨continuous_of_discreteTopology⟩
  have hlcZ : LocallyCompactSpace (Multiplicative ℤ) := locallyCompactSpace_of_discreteTopology
  have hlcB : LocallyCompactSpace Bool := locallyCompactSpace_of_discreteTopology
  refine ⟨inferInstance, inferInstance,
    (TauCeti.ActionGroupoid.arrowHomeomorph
      (Multiplicative ℤ) Bool).isClosedEmbedding.locallyCompactSpace,
    ⟨?_, ?_, ?_⟩⟩
  · change IsOpen ((fun f : Quiver.Total (ActionCategory (Multiplicative ℤ) Bool) ↦ f.hom.hom) ⁻¹'
      {Multiplicative.ofAdd (1 : ℤ)})
    exact (isOpen_discrete _).preimage
      (TauCeti.ActionGroupoid.continuous_label (Multiplicative ℤ) Bool)
  · intro α hα β hβ hlr
    exact (TauCeti.ActionGroupoid.arrowHomeomorph (Multiplicative ℤ) Bool).injective <| by
      simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply]
      exact Prod.ext (hα.trans hβ.symm) (congrArg ActionCategory.back hlr)
  · intro α hα β hβ hlr
    exact (TauCeti.ActionGroupoid.arrowHomeomorph (Multiplicative ℤ) Bool).injective <| by
      simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply]
      refine Prod.ext (hα.trans hβ.symm) ?_
      have h1 : α.hom.hom • α.left.back = α.right.back := α.hom.map_val
      have h2 : β.hom.hom • β.left.back = β.right.back := β.hom.map_val
      rw [hα] at h1
      rw [hβ] at h2
      have hs : Multiplicative.ofAdd (1 : ℤ) • α.left.back =
          Multiplicative.ofAdd (1 : ℤ) • β.left.back :=
        h1.trans ((congrArg ActionCategory.back hlr).trans h2.symm)
      have hodd : ¬ Even (1 : ℤ) := by decide
      simp only [intFlipAction_smul, toAdd_ofAdd, hodd, ↓reduceIte] at hs
      simpa using congrArg Bool.not hs

end NonVacuity

end CStarAlgebra.EtaleGroupoid
