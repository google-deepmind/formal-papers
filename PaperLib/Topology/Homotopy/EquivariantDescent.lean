module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Homotopy.Quotient

import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Equivariant Homotopy Equivalences, Fixed-Point Functors, and Orbit Descent

This module develops bundled $G$-equivariant homotopy equivalences (`EquivariantHomotopyEquiv`),
subgroup fixed-point functors ($X \mapsto X^H$, $f \mapsto f^H$), orbit space universal descent and
homotopy invariance ($X \mapsto X / G$), and the homogeneous orbit--fixed-point adjunction
$\mathrm{Map}_G((G / H) \times A, X) \simeq C(A, X^H)$ (`MulAction.OrbitProd`,
`EquivariantMap.orbitProdAdjEquiv`).

## Main declarations

- `EquivariantHomotopyEquiv`, `EquivariantHomotopyEquiv.refl`, `EquivariantHomotopyEquiv.symm`,
  `EquivariantHomotopyEquiv.trans`, `EquivariantHomotopyEquiv.ofEquivariantHomeomorph`,
  `EquivariantHomotopyEquiv.toHomotopyEquiv`, `EquivariantHomotopyClasses.equivOfHomotopyEquivLeft`,
  `EquivariantHomotopyClasses.equivOfHomotopyEquivRight`: bundled $G$-equivariant homotopy
  equivalences and their induced bijections on equivariant homotopy classes $[X, Y]^G$.
- `MulAction.mem_fixedPoints_subgroup_iff_le_stabilizer`, `MulAction.isClosed_fixedPoints_subgroup`,
  `EquivariantMap.fixedPointMap`, `EquivariantHomeomorph.fixedPointHomeomorph`,
  `EquivariantHomotopy.fixedPointHomotopy`, `EquivariantHomotopyEquiv.fixedPointHomotopyEquiv`:
  stabilizer and closedness properties of subgroup fixed points $X^H$ and functorial restriction of
  equivariant maps, homeomorphisms, homotopies, and homotopy equivalences.
- `MulAction.orbitProj`, `MulAction.orbitLift`, `EquivariantMap.orbitMap`,
  `EquivariantHomeomorph.orbitHomeomorph`, `EquivariantHomotopy.orbitHomotopy`,
  `EquivariantHomotopyEquiv.orbitHomotopyEquiv`: orbit quotient descent and induced homeomorphisms,
  homotopies, and homotopy equivalences on $X / G$.
- `MulAction.OrbitProd`, `EquivariantMap.orbitProdAdjEquiv`: the homogeneous product
  $(G / H) \times A$ with discrete left coset space $G / H$ and trivial $G$-action on $A$, and the
  evaluation bijection $\mathrm{Map}_G((G / H) \times A, X) \simeq C(A, X^H)$.
-/

@[expose] public section

open Topology
open scoped unitInterval ContinuousMap

/-! ### 1. Equivariant Homotopy Equivalences and Subgroup Fixed-Point Functors -/

/-- A bundled `G`-equivariant homotopy equivalence between topological `G`-spaces `X` and `Y`. -/
structure EquivariantHomotopyEquiv (G X Y : Type*) [Monoid G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] where
  /-- Forward `G`-equivariant continuous map `X → Y`. -/
  toFun : EquivariantMap G X Y
  /-- Inverse `G`-equivariant continuous map `Y → X`. -/
  invFun : EquivariantMap G Y X
  /-- `invFun.comp toFun` is `G`-equivariantly homotopic to `EquivariantMap.id G X`. -/
  left_inv : EquivariantHomotopic (invFun.comp toFun) (EquivariantMap.id G X)
  /-- `toFun.comp invFun` is `G`-equivariantly homotopic to `EquivariantMap.id G Y`. -/
  right_inv : EquivariantHomotopic (toFun.comp invFun) (EquivariantMap.id G Y)

namespace EquivariantHomotopyEquiv
section Basic
variable {G X Y Z : Type*} [Monoid G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Coercion of an `EquivariantHomotopyEquiv` to functions `X → Y`. -/
instance instCoeFun : CoeFun (EquivariantHomotopyEquiv G X Y) (fun _ ↦ X → Y) where
  coe e := ⇑e.toFun

/-- Scalar equivariance of the forward map of an `EquivariantHomotopyEquiv`. -/
@[grind =]
theorem map_smul (e : EquivariantHomotopyEquiv G X Y) (g : G) (x : X) :
    e (g • x) = g • e x :=
  e.toFun.map_smul g x

/-- Continuity of the forward map of an `EquivariantHomotopyEquiv`. -/
protected theorem continuous (e : EquivariantHomotopyEquiv G X Y) : Continuous e :=
  e.toFun.continuous

variable (G X) in
/-- The reflexive `EquivariantHomotopyEquiv` on a topological `G`-space `X`. -/
def refl : EquivariantHomotopyEquiv G X X where
  toFun := EquivariantMap.id G X
  invFun := EquivariantMap.id G X
  left_inv := EquivariantHomotopic.refl (EquivariantMap.id G X)
  right_inv := EquivariantHomotopic.refl (EquivariantMap.id G X)

/-- Forward map of `EquivariantHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_toFun : (refl G X).toFun = EquivariantMap.id G X := rfl

/-- Inverse map of `EquivariantHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_invFun : (refl G X).invFun = EquivariantMap.id G X := rfl

/-- Evaluation of `EquivariantHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : X) : EquivariantHomotopyEquiv.refl G X x = x := rfl

/-- Symmetry of `EquivariantHomotopyEquiv`. -/
def symm (e : EquivariantHomotopyEquiv G X Y) : EquivariantHomotopyEquiv G Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Forward map of `e.symm` equals `e.invFun`. -/
@[simp, grind =]
theorem symm_toFun (e : EquivariantHomotopyEquiv G X Y) : e.symm.toFun = e.invFun := rfl

/-- Inverse map of `e.symm` equals `e.toFun`. -/
@[simp, grind =]
theorem symm_invFun (e : EquivariantHomotopyEquiv G X Y) : e.symm.invFun = e.toFun := rfl

/-- Involution law for `EquivariantHomotopyEquiv.symm`. -/
@[simp, grind =] theorem symm_symm (e : EquivariantHomotopyEquiv G X Y) : e.symm.symm = e := rfl

/-- Transitivity (composition) of `EquivariantHomotopyEquiv`s. -/
def trans (e₁ : EquivariantHomotopyEquiv G X Y) (e₂ : EquivariantHomotopyEquiv G Y Z) :
    EquivariantHomotopyEquiv G X Z where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    have h₁ :
        EquivariantHomotopic ((e₁.invFun.comp e₂.invFun).comp (e₂.toFun.comp e₁.toFun))
          (e₁.invFun.comp ((e₂.invFun.comp e₂.toFun).comp e₁.toFun)) :=
      EquivariantHomotopic.refl _
    have h₂ :
        EquivariantHomotopic (e₁.invFun.comp ((e₂.invFun.comp e₂.toFun).comp e₁.toFun))
          (e₁.invFun.comp ((EquivariantMap.id G Y).comp e₁.toFun)) :=
      (e₂.left_inv.comp_right e₁.toFun).comp_left e₁.invFun
    rw [EquivariantMap.id_comp] at h₂
    exact (h₁.trans h₂).trans e₁.left_inv
  right_inv := by
    have h₁ :
        EquivariantHomotopic ((e₂.toFun.comp e₁.toFun).comp (e₁.invFun.comp e₂.invFun))
          (e₂.toFun.comp ((e₁.toFun.comp e₁.invFun).comp e₂.invFun)) :=
      EquivariantHomotopic.refl _
    have h₂ :
        EquivariantHomotopic (e₂.toFun.comp ((e₁.toFun.comp e₁.invFun).comp e₂.invFun))
          (e₂.toFun.comp ((EquivariantMap.id G Y).comp e₂.invFun)) :=
      (e₁.right_inv.comp_right e₂.invFun).comp_left e₂.toFun
    rw [EquivariantMap.id_comp] at h₂
    exact (h₁.trans h₂).trans e₂.right_inv

/-- Forward map of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_toFun (e₁ : EquivariantHomotopyEquiv G X Y) (e₂ : EquivariantHomotopyEquiv G Y Z) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := rfl

/-- Inverse map of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_invFun (e₁ : EquivariantHomotopyEquiv G X Y) (e₂ : EquivariantHomotopyEquiv G Y Z) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := rfl

/-- Evaluation of `e₁.trans e₂` on a point `x : X`. -/
@[simp, grind =]
theorem trans_apply (e₁ : EquivariantHomotopyEquiv G X Y) (e₂ : EquivariantHomotopyEquiv G Y Z)
    (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Viewing an `EquivariantHomeomorph` as an `EquivariantHomotopyEquiv`. -/
def ofEquivariantHomeomorph (e : EquivariantHomeomorph G X Y) :
    EquivariantHomotopyEquiv G X Y where
  toFun := e.toEquivariantMap
  invFun := e.symm.toEquivariantMap
  left_inv := e.symm_toEquivariantMap_comp.symm ▸ EquivariantHomotopic.refl _
  right_inv := e.toEquivariantMap_comp_symm.symm ▸ EquivariantHomotopic.refl _

/-- Forward map of `EquivariantHomotopyEquiv.ofEquivariantHomeomorph e`. -/
@[simp, grind =]
theorem ofEquivariantHomeomorph_toFun (e : EquivariantHomeomorph G X Y) :
    (ofEquivariantHomeomorph e).toFun = e.toEquivariantMap := rfl

/-- Inverse map of `EquivariantHomotopyEquiv.ofEquivariantHomeomorph e`. -/
@[simp, grind =]
theorem ofEquivariantHomeomorph_invFun (e : EquivariantHomeomorph G X Y) :
    (ofEquivariantHomeomorph e).invFun = e.symm.toEquivariantMap := rfl

/-- Evaluation of `EquivariantHomotopyEquiv.ofEquivariantHomeomorph e`. -/
@[simp, grind =]
theorem ofEquivariantHomeomorph_apply (e : EquivariantHomeomorph G X Y) (x : X) :
    ofEquivariantHomeomorph e x = e x := rfl

/-- Forgetting the `G`-action sends an `EquivariantHomotopyEquiv` to a
`ContinuousMap.HomotopyEquiv`. -/
def toHomotopyEquiv (e : EquivariantHomotopyEquiv G X Y) : X ≃ₕ Y where
  toFun := e.toFun.toContinuousMap
  invFun := e.invFun.toContinuousMap
  left_inv := e.left_inv.toHomotopic
  right_inv := e.right_inv.toHomotopic

/-- Forward map of `e.toHomotopyEquiv`. -/
@[simp, grind =]
theorem toHomotopyEquiv_toFun (e : EquivariantHomotopyEquiv G X Y) :
    e.toHomotopyEquiv.toFun = e.toFun.toContinuousMap := rfl

/-- Inverse map of `e.toHomotopyEquiv`. -/
@[simp, grind =]
theorem toHomotopyEquiv_invFun (e : EquivariantHomotopyEquiv G X Y) :
    e.toHomotopyEquiv.invFun = e.invFun.toContinuousMap := rfl
end Basic
end EquivariantHomotopyEquiv

namespace EquivariantHomotopyClasses
variable {G X X' Y Y' : Type*} [Monoid G]
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [MulAction G X] [MulAction G X'] [MulAction G Y] [MulAction G Y']

/-- Bijection `[X, Y]^G ≃ [X', Y]^G` induced by an `EquivariantHomotopyEquiv` `e : X ≃ₕ_G X'`. -/
def equivOfHomotopyEquivLeft (e : EquivariantHomotopyEquiv G X X') :
    EquivariantHomotopyClasses G X Y ≃ EquivariantHomotopyClasses G X' Y where
  toFun := precomp e.invFun
  invFun := precomp e.toFun
  left_inv c := by
    induction c using ind with
    | h f =>
      simp only [precomp_mk, mk_eq_mk_iff]
      have hcomp :
          EquivariantHomotopic (f.comp (e.invFun.comp e.toFun))
            (f.comp (EquivariantMap.id G X)) :=
        e.left_inv.comp_left f
      rwa [EquivariantMap.comp_id] at hcomp
  right_inv c := by
    induction c using ind with
    | h f =>
      simp only [precomp_mk, mk_eq_mk_iff]
      have hcomp :
          EquivariantHomotopic (f.comp (e.toFun.comp e.invFun))
            (f.comp (EquivariantMap.id G X')) :=
        e.right_inv.comp_left f
      rwa [EquivariantMap.comp_id] at hcomp

/-- Forward action of `equivOfHomotopyEquivLeft` by precomposition with `e.invFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivLeft_apply (e : EquivariantHomotopyEquiv G X X')
    (c : EquivariantHomotopyClasses G X Y) :
    equivOfHomotopyEquivLeft (Y := Y) e c = precomp e.invFun c := rfl

/-- Inverse action of `equivOfHomotopyEquivLeft` by precomposition with `e.toFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivLeft_symm_apply (e : EquivariantHomotopyEquiv G X X')
    (c : EquivariantHomotopyClasses G X' Y) :
    (equivOfHomotopyEquivLeft (Y := Y) e).symm c = precomp e.toFun c := rfl

/-- Bijection `[X, Y]^G ≃ [X, Y']^G` induced by an `EquivariantHomotopyEquiv` `e : Y ≃ₕ_G Y'`. -/
def equivOfHomotopyEquivRight (e : EquivariantHomotopyEquiv G Y Y') :
    EquivariantHomotopyClasses G X Y ≃ EquivariantHomotopyClasses G X Y' where
  toFun := postcomp e.toFun
  invFun := postcomp e.invFun
  left_inv c := by
    induction c using ind with
    | h f =>
      simp only [postcomp_mk, mk_eq_mk_iff]
      have hcomp :
          EquivariantHomotopic ((e.invFun.comp e.toFun).comp f)
            ((EquivariantMap.id G Y).comp f) :=
        e.left_inv.comp_right f
      rwa [EquivariantMap.id_comp] at hcomp
  right_inv c := by
    induction c using ind with
    | h f =>
      simp only [postcomp_mk, mk_eq_mk_iff]
      have hcomp :
          EquivariantHomotopic ((e.toFun.comp e.invFun).comp f)
            ((EquivariantMap.id G Y').comp f) :=
        e.right_inv.comp_right f
      rwa [EquivariantMap.id_comp] at hcomp

/-- Forward action of `equivOfHomotopyEquivRight` by postcomposition with `e.toFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivRight_apply (e : EquivariantHomotopyEquiv G Y Y')
    (c : EquivariantHomotopyClasses G X Y) :
    equivOfHomotopyEquivRight (X := X) e c = postcomp e.toFun c := rfl

/-- Inverse action of `equivOfHomotopyEquivRight` by postcomposition with `e.invFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivRight_symm_apply (e : EquivariantHomotopyEquiv G Y Y')
    (c : EquivariantHomotopyClasses G X Y') :
    (equivOfHomotopyEquivRight (X := X) e).symm c = postcomp e.invFun c := rfl
end EquivariantHomotopyClasses

/-! ### Subgroup Fixed-Point Stabilizers and Fixed-Point Functors -/

namespace MulAction
section SubgroupFixedPoints
variable {G X : Type*} [Group G] [MulAction G X]

/-- A point `x : X` belongs to `MulAction.fixedPoints H X` for a subgroup `H : Subgroup G` if and
only if `H ≤ MulAction.stabilizer G x`. -/
theorem mem_fixedPoints_subgroup_iff_le_stabilizer {H : Subgroup G} {x : X} :
    x ∈ MulAction.fixedPoints H X ↔ H ≤ MulAction.stabilizer G x := by
  rw [MulAction.mem_fixedPoints, le_iff_mem_imp_mem]
  exact ⟨fun hx g hg ↦ hx ⟨g, hg⟩, fun hx ⟨g, hg⟩ ↦ hx hg⟩

/-- The fixed-point set of the trivial subgroup `⊥ : Subgroup G` is `Set.univ`. -/
@[grind =]
theorem fixedPoints_bot : MulAction.fixedPoints (⊥ : Subgroup G) X = Set.univ := by
  ext x
  simp

/-- The fixed-point set of the improper subgroup `⊤ : Subgroup G` equals
`MulAction.fixedPoints G X`. -/
@[grind =]
theorem fixedPoints_top :
    MulAction.fixedPoints (⊤ : Subgroup G) X = MulAction.fixedPoints G X := by
  ext x
  simp only [MulAction.mem_fixedPoints]
  exact ⟨fun hx g ↦ hx ⟨g, Subgroup.mem_top g⟩, fun hx h ↦ hx (h : G)⟩

/-- In a Hausdorff space `X` with continuous constant scalar multiplications by `G`, the subgroup
fixed-point set `MulAction.fixedPoints H X` is closed for every `H : Subgroup G`. -/
theorem isClosed_fixedPoints_subgroup [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X]
    (H : Subgroup G) : IsClosed (MulAction.fixedPoints H X) := by
  have heq : MulAction.fixedPoints H X = ⋂ h : H, {x : X | (h : G) • x = x} := by
    ext x
    simp only [MulAction.mem_fixedPoints, Subgroup.smul_def, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_smul (h : G)) continuous_id

/-- Subconjugacy transport on fixed points: if `g H g⁻¹ ≤ K` and `x ∈ MulAction.fixedPoints K X`,
then `g⁻¹ • x ∈ MulAction.fixedPoints H X`. -/
theorem inv_smul_mem_fixedPoints_of_map_conj_le {H K : Subgroup G} {g : G}
    (hg : H.map (MulAut.conj g).toMonoidHom ≤ K) {x : X} (hx : x ∈ MulAction.fixedPoints K X) :
    g⁻¹ • x ∈ MulAction.fixedPoints H X := by
  intro ⟨h, hh⟩
  have hmem : g * h * g⁻¹ ∈ K := hg (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)
  have hkx : (g * h * g⁻¹) • x = x := hx ⟨g * h * g⁻¹, hmem⟩
  calc (h : G) • (g⁻¹ • x)
      = (h * g⁻¹) • x := (mul_smul h g⁻¹ x).symm
    _ = (g⁻¹ * (g * h * g⁻¹)) • x := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = g⁻¹ • ((g * h * g⁻¹) • x) := mul_smul g⁻¹ (g * h * g⁻¹) x
    _ = g⁻¹ • x := by rw [hkx]

/-- Acting by `g : G` carries `MulAction.fixedPoints H X` into the fixed points of `g H g⁻¹`. -/
theorem smul_mem_fixedPoints_map_conj (H : Subgroup G) (g : G) {x : X}
    (hx : x ∈ MulAction.fixedPoints H X) :
    g • x ∈ MulAction.fixedPoints (H.map (MulAut.conj g).toMonoidHom) X := by
  rintro ⟨_, ⟨h, hh, rfl⟩⟩
  simp only [Subgroup.smul_def, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hhx : h • x = x := hx ⟨h, hh⟩
  calc (g * h * g⁻¹) • (g • x)
      = ((g * h * g⁻¹) * g) • x := (mul_smul _ g x).symm
    _ = (g * h) • x := by rw [mul_assoc (g * h), inv_mul_cancel, mul_one]
    _ = g • (h • x) := mul_smul g h x
    _ = g • x := by rw [hhx]
end SubgroupFixedPoints
end MulAction

section SubgroupFixedPointFunctors
variable {G X Y Z : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Every `G`-equivariant continuous map `f : X → Y` maps `MulAction.fixedPoints H X` into
`MulAction.fixedPoints H Y`. -/
theorem EquivariantMap.mapsTo_fixedPoints (f : EquivariantMap G X Y) (H : Subgroup G) :
    Set.MapsTo f (MulAction.fixedPoints H X) (MulAction.fixedPoints H Y) := by
  intro x hx h
  rw [Subgroup.smul_def, ← f.map_smul (h : G) x]
  exact congrArg f (hx h)

/-- Continuous restriction `f^H : X^H → Y^H` of `f : EquivariantMap G X Y` to `H`-fixed points. -/
def EquivariantMap.fixedPointMap (f : EquivariantMap G X Y) (H : Subgroup G) :
    C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y) where
  toFun x := ⟨f x.val, f.mapsTo_fixedPoints H x.property⟩
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Underlying value of `f.fixedPointMap H x` equals `f x.1`. -/
@[simp, grind =]
theorem EquivariantMap.coe_fixedPointMap_apply (f : EquivariantMap G X Y) (H : Subgroup G)
    (x : MulAction.fixedPoints H X) :
    ((f.fixedPointMap H x : MulAction.fixedPoints H Y) : Y) = f x.val := rfl

/-- Fixed-point restriction of the identity equivariant map is the identity continuous map. -/
@[simp, grind =]
theorem EquivariantMap.fixedPointMap_id (H : Subgroup G) :
    (EquivariantMap.id G X).fixedPointMap H = ContinuousMap.id _ := by
  ext x; rfl

/-- Fixed-point restriction is functorial under composition of equivariant maps. -/
@[simp, grind =]
theorem EquivariantMap.fixedPointMap_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y)
    (H : Subgroup G) :
    (g.comp f).fixedPointMap H = (g.fixedPointMap H).comp (f.fixedPointMap H) := by
  ext x; rfl

/-- Homeomorphism `X^H ≃ₜ Y^H` induced on `H`-fixed points by `e : EquivariantHomeomorph G X Y`. -/
def EquivariantHomeomorph.fixedPointHomeomorph (e : EquivariantHomeomorph G X Y)
    (H : Subgroup G) : MulAction.fixedPoints H X ≃ₜ MulAction.fixedPoints H Y where
  toFun := e.toEquivariantMap.fixedPointMap H
  invFun := e.symm.toEquivariantMap.fixedPointMap H
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := (e.toEquivariantMap.fixedPointMap H).continuous
  continuous_invFun := (e.symm.toEquivariantMap.fixedPointMap H).continuous

/-- Underlying value of `e.fixedPointHomeomorph H x` equals `e x.1`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.coe_fixedPointHomeomorph_apply (e : EquivariantHomeomorph G X Y)
    (H : Subgroup G) (x : MulAction.fixedPoints H X) :
    ((e.fixedPointHomeomorph H x : MulAction.fixedPoints H Y) : Y) = e x.val := rfl

/-- Underlying value of `(e.fixedPointHomeomorph H).symm y` equals `e.symm y.1`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.coe_fixedPointHomeomorph_symm_apply (e : EquivariantHomeomorph G X Y)
    (H : Subgroup G) (y : MulAction.fixedPoints H Y) :
    (((e.fixedPointHomeomorph H).symm y : MulAction.fixedPoints H X) : X) = e.symm y.val := rfl

/-- Fixed-point restriction of the reflexive equivariant homeomorphism is `Homeomorph.refl`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.fixedPointHomeomorph_refl (H : Subgroup G) :
    (EquivariantHomeomorph.refl G X).fixedPointHomeomorph H = Homeomorph.refl _ := by
  ext x; rfl

/-- Fixed-point restriction commutes with inversion of equivariant homeomorphisms. -/
@[simp, grind =]
theorem EquivariantHomeomorph.fixedPointHomeomorph_symm (e : EquivariantHomeomorph G X Y)
    (H : Subgroup G) :
    e.symm.fixedPointHomeomorph H = (e.fixedPointHomeomorph H).symm := by
  ext y; rfl

/-- Fixed-point restriction commutes with composition of equivariant homeomorphisms. -/
@[simp, grind =]
theorem EquivariantHomeomorph.fixedPointHomeomorph_trans (e₁ : EquivariantHomeomorph G X Y)
    (e₂ : EquivariantHomeomorph G Y Z) (H : Subgroup G) :
    (e₁.trans e₂).fixedPointHomeomorph H =
      (e₁.fixedPointHomeomorph H).trans (e₂.fixedPointHomeomorph H) := by
  ext x; rfl

/-- Continuous homotopy `f₀^H ~ f₁^H` on `H`-fixed points induced by
`F : EquivariantHomotopy f₀ f₁`. -/
def EquivariantHomotopy.fixedPointHomotopy {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (H : Subgroup G) :
    (f₀.fixedPointMap H).Homotopy (f₁.fixedPointMap H) where
  toFun p := ⟨F (p.1, p.2.val), fun h ↦ by
    rw [Subgroup.smul_def, ← F.map_smul p.1 (h : G) p.2.val]
    exact congrArg (fun z ↦ F (p.1, z)) (p.2.property h)⟩
  continuous_toFun :=
    (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (F.apply_zero x.val)
  map_one_left x := Subtype.ext (F.apply_one x.val)

/-- Underlying value of `F.fixedPointHomotopy H (t, x)` equals `F (t, x.1)`. -/
@[simp, grind =]
theorem EquivariantHomotopy.coe_fixedPointHomotopy_apply {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (H : Subgroup G) (t : I) (x : MulAction.fixedPoints H X) :
    ((F.fixedPointHomotopy H (t, x) : MulAction.fixedPoints H Y) : Y) = F (t, x.val) := rfl

/-- `EquivariantHomotopic` maps induce homotopic maps on `H`-fixed-point subspaces. -/
theorem EquivariantHomotopic.fixedPointMap_homotopic {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) (H : Subgroup G) :
    (f₀.fixedPointMap H).Homotopic (f₁.fixedPointMap H) :=
  h.map (·.fixedPointHomotopy H)

/-- Homotopy equivalence `X^H ≃ₕ Y^H` on `H`-fixed-point subspaces induced by an
`EquivariantHomotopyEquiv`. -/
def EquivariantHomotopyEquiv.fixedPointHomotopyEquiv (e : EquivariantHomotopyEquiv G X Y)
    (H : Subgroup G) : MulAction.fixedPoints H X ≃ₕ MulAction.fixedPoints H Y where
  toFun := e.toFun.fixedPointMap H
  invFun := e.invFun.fixedPointMap H
  left_inv := by
    rw [← EquivariantMap.fixedPointMap_comp, ← EquivariantMap.fixedPointMap_id (X := X) H]
    exact e.left_inv.fixedPointMap_homotopic H
  right_inv := by
    rw [← EquivariantMap.fixedPointMap_comp, ← EquivariantMap.fixedPointMap_id (X := Y) H]
    exact e.right_inv.fixedPointMap_homotopic H

/-- Forward map of `e.fixedPointHomotopyEquiv H`. -/
@[simp, grind =]
theorem EquivariantHomotopyEquiv.fixedPointHomotopyEquiv_toFun (e : EquivariantHomotopyEquiv G X Y)
    (H : Subgroup G) :
    (e.fixedPointHomotopyEquiv H).toFun = e.toFun.fixedPointMap H := rfl

/-- Inverse map of `e.fixedPointHomotopyEquiv H`. -/
@[simp, grind =]
theorem EquivariantHomotopyEquiv.fixedPointHomotopyEquiv_invFun (e : EquivariantHomotopyEquiv G X Y)
    (H : Subgroup G) :
    (e.fixedPointHomotopyEquiv H).invFun = e.invFun.fixedPointMap H := rfl
end SubgroupFixedPointFunctors

/-! ### 2. Orbit Space Universal Descent and Homotopy Invariance -/

namespace MulAction
section OrbitSpace
variable {G X Y Z : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y]

variable (G X) in
/-- Canonical continuous quotient projection `π_X : X → X / G` onto
`MulAction.orbitRel.Quotient G X`. -/
def orbitProj : C(X, MulAction.orbitRel.Quotient G X) :=
  ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩

/-- Evaluation of `MulAction.orbitProj` at `x : X` is `Quotient.mk`. -/
@[simp, grind =]
theorem orbitProj_apply (x : X) :
    orbitProj G X x = Quotient.mk (MulAction.orbitRel G X) x := rfl

/-- `G`-invariance of `MulAction.orbitProj`. -/
@[grind =]
theorem orbitProj_smul (g : G) (x : X) : orbitProj G X (g • x) = orbitProj G X x :=
  Quotient.sound ⟨g, rfl⟩

/-- Surjectivity of `MulAction.orbitProj`. -/
theorem orbitProj_surjective : Function.Surjective (orbitProj G X) :=
  Quotient.mk_surjective

/-- `MulAction.orbitProj` is a topological quotient map. -/
theorem isQuotientMap_orbitProj : Topology.IsQuotientMap (orbitProj G X) :=
  isQuotientMap_quot_mk

/-- Two points of `X` have equal `MulAction.orbitProj` image if and only if they lie in the same
`G`-orbit. -/
theorem orbitProj_eq_iff {x₁ x₂ : X} :
    orbitProj G X x₁ = orbitProj G X x₂ ↔ ∃ g : G, g • x₂ = x₁ :=
  Quotient.eq''

variable (G) in
/-- Universal descent of a `G`-invariant continuous map `f : C(X, Z)` to `X / G → Z`. -/
def orbitLift (f : C(X, Z)) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    C(MulAction.orbitRel.Quotient G X, Z) where
  toFun := TauCeti.MulAction.orbitRelQuotientLift f hf
  continuous_toFun := by exact TauCeti.continuous_orbitRelQuotientLift_iff.mpr f.continuous

/-- Evaluation of `MulAction.orbitLift` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =]
theorem orbitLift_mk (f : C(X, Z)) (hf : ∀ (g : G) (x : X), f (g • x) = f x) (x : X) :
    orbitLift G f hf (Quotient.mk (MulAction.orbitRel G X) x) = f x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

/-- Evaluation of `MulAction.orbitLift` on `orbitProj G X x`. -/
@[grind =]
theorem orbitLift_orbitProj (f : C(X, Z)) (hf : ∀ (g : G) (x : X), f (g • x) = f x) (x : X) :
    orbitLift G f hf (orbitProj G X x) = f x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

/-- `MulAction.orbitLift G f hf` factors `f` through `MulAction.orbitProj G X`. -/
@[simp, grind =]
theorem orbitLift_comp_orbitProj (f : C(X, Z)) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    (orbitLift G f hf).comp (orbitProj G X) = f := by
  ext x
  exact orbitLift_orbitProj f hf x

/-- Universal property of `MulAction.orbitProj` and `MulAction.orbitLift`: a continuous map
`k : C(MulAction.orbitRel.Quotient G X, Z)` satisfies `k.comp (orbitProj G X) = f` if and only if
`k = orbitLift G f hf`. -/
theorem comp_orbitProj_eq_iff (f : C(X, Z)) (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (k : C(MulAction.orbitRel.Quotient G X, Z)) :
    k.comp (orbitProj G X) = f ↔ k = orbitLift G f hf :=
  (DFunLike.ext'_iff.trans TauCeti.MulAction.eq_orbitRelQuotientLift_iff.symm).trans
    DFunLike.ext'_iff.symm
end OrbitSpace
end MulAction

section OrbitFunctors
variable {G X Y Z : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Continuous map `X / G → Y / G` induced on orbit quotients by `f : EquivariantMap G X Y`. -/
def EquivariantMap.orbitMap (f : EquivariantMap G X Y) :
    C(MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient G Y) :=
  MulAction.orbitLift G ((MulAction.orbitProj G Y).comp f.toContinuousMap) fun g x ↦ by
    change MulAction.orbitProj G Y (f (g • x)) = MulAction.orbitProj G Y (f x)
    rw [f.map_smul, MulAction.orbitProj_smul]

/-- Evaluation of `f.orbitMap` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =]
theorem EquivariantMap.orbitMap_mk (f : EquivariantMap G X Y) (x : X) :
    f.orbitMap (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel G Y) (f x) :=
  MulAction.orbitLift_mk _ _ x

/-- Evaluation of `f.orbitMap` on `MulAction.orbitProj G X x`. -/
@[grind =]
theorem EquivariantMap.orbitMap_orbitProj (f : EquivariantMap G X Y) (x : X) :
    f.orbitMap (MulAction.orbitProj G X x) = MulAction.orbitProj G Y (f x) :=
  MulAction.orbitLift_orbitProj _ _ x

/-- Uniqueness characterization of `EquivariantMap.orbitMap`. -/
theorem EquivariantMap.comp_orbitProj_eq_orbitMap_iff (f : EquivariantMap G X Y)
    (k : C(MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient G Y)) :
    k.comp (MulAction.orbitProj G X) = (MulAction.orbitProj G Y).comp f.toContinuousMap ↔
      k = f.orbitMap :=
  MulAction.comp_orbitProj_eq_iff _ _ k

/-- Induced orbit map of the identity equivariant map is the identity continuous map. -/
@[simp, grind =]
theorem EquivariantMap.orbitMap_id :
    (EquivariantMap.id G X).orbitMap = ContinuousMap.id _ := by
  ext q
  induction q using Quotient.inductionOn with
  | h _ => simp

/-- Induced orbit map is functorial under composition of equivariant maps. -/
@[simp, grind =]
theorem EquivariantMap.orbitMap_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    (g.comp f).orbitMap = g.orbitMap.comp f.orbitMap := by
  ext q
  induction q using Quotient.inductionOn with
  | h _ => simp

/-- Homeomorphism `X / G ≃ₜ Y / G` induced on orbit quotients by
`e : EquivariantHomeomorph G X Y`. -/
def EquivariantHomeomorph.orbitHomeomorph (e : EquivariantHomeomorph G X Y) :
    MulAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient G Y where
  toFun := e.toEquivariantMap.orbitMap
  invFun := e.symm.toEquivariantMap.orbitMap
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => simp [EquivariantHomeomorph.toEquivariantMap_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h y => simp [EquivariantHomeomorph.toEquivariantMap_apply]
  continuous_toFun := e.toEquivariantMap.orbitMap.continuous
  continuous_invFun := e.symm.toEquivariantMap.orbitMap.continuous

/-- Evaluation of `e.orbitHomeomorph` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.orbitHomeomorph_mk (e : EquivariantHomeomorph G X Y) (x : X) :
    e.orbitHomeomorph (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel G Y) (e x) :=
  e.toEquivariantMap.orbitMap_mk x

/-- Evaluation of `e.orbitHomeomorph.symm` on a quotient class `Quotient.mk _ y`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.orbitHomeomorph_symm_mk (e : EquivariantHomeomorph G X Y) (y : Y) :
    e.orbitHomeomorph.symm (Quotient.mk (MulAction.orbitRel G Y) y) =
      Quotient.mk (MulAction.orbitRel G X) (e.symm y) :=
  e.symm.toEquivariantMap.orbitMap_mk y

/-- Continuous homotopy `f₀.orbitMap ~ f₁.orbitMap` on orbit spaces descended from
`F : EquivariantHomotopy f₀ f₁` via `Topology.IsQuotientMap.liftHomotopy`. -/
noncomputable def EquivariantHomotopy.orbitHomotopy {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) : f₀.orbitMap.Homotopy f₁.orbitMap :=
  (MulAction.isQuotientMap_orbitProj (G := G) (X := X)).liftHomotopy
    ((ContinuousMap.Homotopy.refl (MulAction.orbitProj G Y)).comp F.toHomotopy)
    (fun t x y hxy ↦ by
      obtain ⟨g, rfl⟩ := (MulAction.orbitProj_eq_iff (G := G)).mp hxy
      change MulAction.orbitProj G Y (F (t, g • y)) = MulAction.orbitProj G Y (F (t, y))
      rw [F.map_smul, MulAction.orbitProj_smul])
    (fun x ↦ f₀.orbitMap_orbitProj x)
    (fun x ↦ f₁.orbitMap_orbitProj x)

/-- Evaluation of `EquivariantHomotopy.orbitHomotopy` on `MulAction.orbitProj`. -/
@[grind =]
theorem EquivariantHomotopy.orbitHomotopy_apply_orbitProj {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (t : I) (x : X) :
    F.orbitHomotopy (t, MulAction.orbitProj G X x) = MulAction.orbitProj G Y (F (t, x)) :=
  Topology.IsQuotientMap.liftHomotopy_apply
    (MulAction.isQuotientMap_orbitProj (G := G) (X := X))
    ((ContinuousMap.Homotopy.refl (MulAction.orbitProj G Y)).comp F.toHomotopy)
    _ _ _ t x

/-- Evaluation of `EquivariantHomotopy.orbitHomotopy` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =]
theorem EquivariantHomotopy.orbitHomotopy_apply_mk {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (t : I) (x : X) :
    F.orbitHomotopy (t, Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel G Y) (F (t, x)) :=
  F.orbitHomotopy_apply_orbitProj t x

/-- `EquivariantHomotopic` maps induce homotopic maps on orbit quotients. -/
theorem EquivariantHomotopic.orbitMap_homotopic {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) : f₀.orbitMap.Homotopic f₁.orbitMap :=
  h.map EquivariantHomotopy.orbitHomotopy

/-- Homotopy equivalence `X / G ≃ₕ Y / G` on orbit quotients induced by an
`EquivariantHomotopyEquiv`. -/
def EquivariantHomotopyEquiv.orbitHomotopyEquiv (e : EquivariantHomotopyEquiv G X Y) :
    MulAction.orbitRel.Quotient G X ≃ₕ MulAction.orbitRel.Quotient G Y where
  toFun := e.toFun.orbitMap
  invFun := e.invFun.orbitMap
  left_inv := by
    rw [← EquivariantMap.orbitMap_comp, ← EquivariantMap.orbitMap_id (G := G) (X := X)]
    exact e.left_inv.orbitMap_homotopic
  right_inv := by
    rw [← EquivariantMap.orbitMap_comp, ← EquivariantMap.orbitMap_id (G := G) (X := Y)]
    exact e.right_inv.orbitMap_homotopic

/-- Forward map of `e.orbitHomotopyEquiv`. -/
@[simp, grind =]
theorem EquivariantHomotopyEquiv.orbitHomotopyEquiv_toFun (e : EquivariantHomotopyEquiv G X Y) :
    e.orbitHomotopyEquiv.toFun = e.toFun.orbitMap := rfl

/-- Inverse map of `e.orbitHomotopyEquiv`. -/
@[simp, grind =]
theorem EquivariantHomotopyEquiv.orbitHomotopyEquiv_invFun (e : EquivariantHomotopyEquiv G X Y) :
    e.orbitHomotopyEquiv.invFun = e.invFun.orbitMap := rfl
end OrbitFunctors

/-! ### 3. Homogeneous Orbit--Fixed-Point Adjunction -/

namespace MulAction
/-- Homogeneous product `(G ⧸ H) × A` of the discrete left coset space `G ⧸ H` with a space `A`
carrying the trivial `G`-action, so `g • ⟨q, a⟩ = ⟨g • q, a⟩`. -/
structure OrbitProd (G : Type*) [Group G] (H : Subgroup G) (A : Type*) where
  /-- Left coset coordinate in `G ⧸ H`. -/
  coset : G ⧸ H
  /-- Fiber coordinate in `A`. -/
  snd : A

namespace OrbitProd
section Algebraic
variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*}

/-- Componentwise extensionality for `MulAction.OrbitProd`. -/
@[ext]
theorem ext {p₁ p₂ : OrbitProd G H A} (h₁ : p₁.coset = p₂.coset) (h₂ : p₁.snd = p₂.snd) :
    p₁ = p₂ := by
  cases p₁; cases p₂; cases h₁; cases h₂; rfl

/-- Left `G`-action on `MulAction.OrbitProd G H A`, acting by left translation on `G ⧸ H` and
trivially on `A`. -/
instance instMulAction : MulAction G (OrbitProd G H A) where
  smul g p := ⟨g • p.coset, p.snd⟩
  one_smul p := ext (one_smul G p.coset) rfl
  mul_smul g₁ g₂ p := ext (mul_smul g₁ g₂ p.coset) rfl

/-- Coset coordinate of `g • p` in `MulAction.OrbitProd G H A`. -/
@[simp, grind =]
theorem smul_coset (g : G) (p : OrbitProd G H A) : (g • p).coset = g • p.coset := rfl

/-- Fiber coordinate of `g • p` in `MulAction.OrbitProd G H A`. -/
@[simp, grind =] theorem smul_snd (g : G) (p : OrbitProd G H A) : (g • p).snd = p.snd := rfl

/-- Scalar action formula on `⟨q, a⟩ : MulAction.OrbitProd G H A`. -/
@[simp, grind =]
theorem smul_mk (g : G) (q : G ⧸ H) (a : A) :
    g • (⟨q, a⟩ : OrbitProd G H A) = ⟨g • q, a⟩ := rfl
end Algebraic

section Topological
variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [TopologicalSpace A]

/-- Product topology on `MulAction.OrbitProd G H A` with the discrete topology `⊥` on `G ⧸ H`. -/
instance instTopologicalSpace : TopologicalSpace (OrbitProd G H A) :=
  TopologicalSpace.induced coset (⊥ : TopologicalSpace (G ⧸ H)) ⊓
    TopologicalSpace.induced snd ‹TopologicalSpace A›

/-- Projection `OrbitProd.snd : OrbitProd G H A → A` is continuous. -/
theorem continuous_snd : Continuous (snd : OrbitProd G H A → A) :=
  continuous_iff_le_induced.mpr (inf_le_right (a := TopologicalSpace.induced coset ⊥))

/-- Every coset slice `{p : OrbitProd G H A | p.coset = q}` is open. -/
theorem isOpen_coset_eq (q : G ⧸ H) : IsOpen {p : OrbitProd G H A | p.coset = q} := by
  have hbot : IsOpen[TopologicalSpace.induced coset (⊥ : TopologicalSpace (G ⧸ H))]
      {p : OrbitProd G H A | p.coset = q} :=
    ⟨{q}, trivial, rfl⟩
  exact TopologicalSpace.le_def.mp
    (inf_le_left (b := TopologicalSpace.induced snd ‹TopologicalSpace A›)) _ hbot

/-- Inclusion `a ↦ ⟨q, a⟩` of `A` as the slice at coset `q : G ⧸ H` is continuous. -/
theorem continuous_mk_right (q : G ⧸ H) :
    Continuous (fun a : A ↦ (⟨q, a⟩ : OrbitProd G H A)) := by
  rw [continuous_iff_le_induced]
  change ‹TopologicalSpace A› ≤
    TopologicalSpace.induced (fun a : A ↦ (⟨q, a⟩ : OrbitProd G H A))
      (TopologicalSpace.induced coset (⊥ : TopologicalSpace (G ⧸ H)) ⊓
        TopologicalSpace.induced snd ‹TopologicalSpace A›)
  rw [induced_inf, induced_compose, induced_compose, le_inf_iff]
  refine ⟨?_, ?_⟩
  · rintro s ⟨u, -, rfl⟩
    by_cases hq : q ∈ u
    · convert isOpen_univ; ext a; simp [hq]
    · convert isOpen_empty; ext a; simp [hq]
  · change ‹TopologicalSpace A› ≤ TopologicalSpace.induced id ‹TopologicalSpace A›
    rw [induced_id]

/-- A map out of `MulAction.OrbitProd G H A` is continuous if and only if its restriction to every
coset slice `a ↦ k ⟨q, a⟩` is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {k : OrbitProd G H A → X} :
    Continuous k ↔ ∀ q : G ⧸ H, Continuous (fun a : A ↦ k ⟨q, a⟩) := by
  refine ⟨fun hk q ↦ hk.comp (continuous_mk_right q), fun hk ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro p₀
  have hmem : {p : OrbitProd G H A | p.coset = p₀.coset} ∈ 𝓝 p₀ :=
    (isOpen_coset_eq p₀.coset).mem_nhds rfl
  have hcont : Continuous (fun p : OrbitProd G H A ↦ k ⟨p₀.coset, p.snd⟩) :=
    (hk p₀.coset).comp continuous_snd
  exact hcont.continuousAt.congr
    (Filter.eventuallyEq_of_mem hmem fun p hp ↦ congrArg (fun q ↦ k ⟨q, p.snd⟩) hp.symm)

/-- Left `G`-translation on `MulAction.OrbitProd G H A` acts by continuous maps. -/
instance instContinuousConstSMul : ContinuousConstSMul G (OrbitProd G H A) where
  continuous_const_smul g := continuous_iff.mpr fun q ↦ continuous_mk_right (g • q)
end Topological
end OrbitProd
end MulAction

namespace EquivariantMap
section OrbitProdAdjunction
variable {G : Type*} [Group G] {H : Subgroup G} {A X : Type*}
  [TopologicalSpace A] [TopologicalSpace X] [MulAction G X]

/-- Evaluating a `G`-equivariant map `φ : EquivariantMap G (MulAction.OrbitProd G H A) X` along the
identity coset `1H ∈ G ⧸ H` lands in `MulAction.fixedPoints H X`. -/
theorem apply_one_mem_fixedPoints (φ : EquivariantMap G (MulAction.OrbitProd G H A) X) (a : A) :
    φ ⟨((1 : G) : G ⧸ H), a⟩ ∈ MulAction.fixedPoints H X := by
  intro ⟨h, hh⟩
  have hcoset : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer_quotient H).symm ▸ hh)
  calc (h : G) • φ ⟨((1 : G) : G ⧸ H), a⟩
      = φ (h • ⟨((1 : G) : G ⧸ H), a⟩) := (φ.map_smul h _).symm
    _ = φ ⟨((1 : G) : G ⧸ H), a⟩ := by simp [hcoset]

section ContinuousSMul
variable [ContinuousConstSMul G X]

/-- Homogeneous orbit--fixed-point adjunction: evaluation at the identity coset `1H ∈ G ⧸ H`
identifies `EquivariantMap G (MulAction.OrbitProd G H A) X` bijectively with continuous maps
`C(A, MulAction.fixedPoints H X)`. -/
def orbitProdAdjEquiv :
    EquivariantMap G (MulAction.OrbitProd G H A) X ≃ C(A, MulAction.fixedPoints H X) where
  toFun φ :=
    { toFun := fun a ↦ ⟨φ ⟨((1 : G) : G ⧸ H), a⟩, φ.apply_one_mem_fixedPoints a⟩
      continuous_toFun :=
        (φ.continuous.comp (MulAction.OrbitProd.continuous_mk_right _)).subtype_mk _ }
  invFun ψ :=
    { toContinuousMap :=
        { toFun := fun p ↦
            Quotient.liftOn' p.coset (fun g : G ↦ g • (ψ p.snd).val) fun g₁ g₂ hrel ↦ by
              have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
              have hfix : (g₁⁻¹ * g₂) • (ψ p.snd).val = (ψ p.snd).val :=
                (ψ p.snd).property ⟨g₁⁻¹ * g₂, hmem⟩
              calc g₁ • (ψ p.snd).val
                  = g₁ • ((g₁⁻¹ * g₂) • (ψ p.snd).val) := by rw [hfix]
                _ = (g₁ * (g₁⁻¹ * g₂)) • (ψ p.snd).val := (mul_smul g₁ _ _).symm
                _ = g₂ • (ψ p.snd).val := by rw [mul_inv_cancel_left]
          continuous_toFun := MulAction.OrbitProd.continuous_iff.mpr fun q ↦
            QuotientGroup.induction_on q fun g ↦
              (continuous_const_smul g).comp (continuous_subtypeVal.comp ψ.continuous) }
      map_smul' := fun g p ↦ by
        rcases p with ⟨q, a⟩
        induction q using QuotientGroup.induction_on with
        | H k => exact mul_smul g k (ψ a).val }
  left_inv φ := by
    ext ⟨q, a⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      change g • φ ⟨((1 : G) : G ⧸ H), a⟩ = φ ⟨(g : G ⧸ H), a⟩
      rw [← φ.map_smul, MulAction.OrbitProd.smul_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
        mul_one]
  right_inv ψ := by
    ext a
    exact one_smul G (ψ a).val

/-- Underlying value of `orbitProdAdjEquiv φ a` equals `φ ⟨1 H, a⟩`. -/
@[simp, grind =]
theorem coe_orbitProdAdjEquiv_apply (φ : EquivariantMap G (MulAction.OrbitProd G H A) X) (a : A) :
    ((orbitProdAdjEquiv φ a : MulAction.fixedPoints H X) : X) =
      φ ⟨((1 : G) : G ⧸ H), a⟩ := rfl

/-- Evaluation of `orbitProdAdjEquiv.symm ψ` on `⟨g H, a⟩` equals `g • (ψ a).1`. -/
@[simp, grind =]
theorem orbitProdAdjEquiv_symm_apply_mk (ψ : C(A, MulAction.fixedPoints H X)) (g : G) (a : A) :
    orbitProdAdjEquiv.symm ψ ⟨(g : G ⧸ H), a⟩ = g • (ψ a).val := rfl
end ContinuousSMul
end OrbitProdAdjunction
end EquivariantMap
