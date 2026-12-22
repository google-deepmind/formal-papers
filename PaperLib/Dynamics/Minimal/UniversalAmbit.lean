module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.Dynamics.Minimal.Gottschalk
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Universal Ambits and Universal Minimal Flows

This module develops the theory of $G$-ambits, pointed equivariant morphisms and isomorphisms,
universal ambits, and universal minimal flows for topological additive groups $G$ (Brook, 1970;
Ellis, 1969; Auslander, 1988). It establishes:
1. Pointed topological $G$-spaces with a dense basepoint orbit (`AddAction.IsAmbit`), pointed
   continuous equivariant maps (`AddAction.AmbitHom`) with uniqueness on dense orbits and
   automatic surjectivity onto compact Hausdorff ambits, and pointed equivariant homeomorphisms
   (`AddAction.AmbitEquiv`).
2. Universal $G$-ambits (`AddAction.IsUniversalAmbit`), their essential uniqueness up to
   `AddAction.AmbitEquiv`, and their invariance under `AddAction.AmbitEquiv`.
3. The canonical universal ambit `AddAction.UniversalAmbit` constructed as the closure of the
   canonical image of $G$ in $[0, 1]^{\mathrm{RUC}(G, [0, 1])}$, equipped with its compact
   Hausdorff topology and jointly continuous left $G$-action (`AddAction.RightUniformCont`,
   `AddAction.universalAmbitUnit`, `AddAction.universalAmbitBase`,
   `AddAction.isUniversalAmbit_universalAmbit`).
4. Universal minimal $G$-flows (`AddAction.IsUniversalMinimalFlow`), the theorem that every
   minimal closed $G$-invariant subset of a universal ambit is a universal minimal flow
   (`AddAction.IsUniversalAmbit.isUniversalMinimalFlow_subtype`), existence of universal minimal
   flows (`AddAction.exists_universalMinimalFlow`), and uniqueness up to equivariant homeomorphism
   (`AddAction.IsUniversalMinimalFlow.exists_equiv`).

## Main declarations

- `AddAction.IsAmbit`, `AddAction.isAmbit_def`, `AddAction.isAmbit_iff`,
  `AddAction.IsAmbit.dense_orbit`, `AddAction.IsAmbit.closure_orbit_eq`,
  `AddAction.IsAmbit.of_isMinimal`: pointed topological spaces with a dense orbit.
- `AddAction.AmbitHom`, `AddAction.AmbitHom.id`, `AddAction.AmbitHom.comp`,
  `AddAction.AmbitHom.ext_of_isAmbit`, `AddAction.AmbitHom.surjective_of_isAmbit`: pointed
  continuous equivariant morphisms.
- `AddAction.AmbitEquiv`, `AddAction.AmbitEquiv.refl`, `AddAction.AmbitEquiv.symm`,
  `AddAction.AmbitEquiv.trans`, `AddAction.AmbitEquiv.toAmbitHom`,
  `AddAction.AmbitEquiv.ambitEquivOfInjective`, `AddAction.AmbitEquiv.ambitEquivOfBijective`,
  `AddAction.AmbitEquiv.ambitEquivOfHomOfHom`: pointed equivariant homeomorphisms.
- `AddAction.IsUniversalAmbit`, `AddAction.IsUniversalAmbit.ambitEquiv_of_isUniversalAmbit`,
  `AddAction.IsUniversalAmbit.of_ambitEquiv`: universal $G$-ambits and their uniqueness.
- `AddAction.RightUniformCont`, `AddAction.UniversalAmbit`, `AddAction.universalAmbitUnit`,
  `AddAction.universalAmbitBase`, `AddAction.isUniversalAmbit_universalAmbit`: canonical
  construction of the universal $G$-ambit for any topological additive group $G$.
- `AddAction.IsUniversalMinimalFlow`, `AddAction.subtypeAddAction`,
  `AddAction.subtypeContinuousVAdd`, `AddAction.IsMinimalSet.isMinimal_subtype`,
  `AddAction.IsUniversalAmbit.isUniversalMinimalFlow_subtype`,
  `AddAction.exists_universalMinimalFlow`, `AddAction.IsUniversalMinimalFlow.exists_equiv`:
  universal minimal $G$-flows, existence, and uniqueness up to equivariant homeomorphism.

## References

* Ankit Vishnubhotla, *Minimal Dynamical System for $\mathbb{R}^n$*, arXiv:2211.16413 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Pointwise Topology

universe u

namespace AddAction

/-! ### Section 1: Ambits, Ambit Morphisms, and Ambit Isomorphisms -/

section AmbitDefs

/-- A pointed topological space $(X, x_0)$ equipped with an additive $G$-action is a *$G$-ambit*
if the orbit $\mathcal{O}_G(x_0)$ is dense in $X$. -/
@[expose]
def IsAmbit (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ : X) : Prop :=
  Dense (AddAction.orbit G x₀)

/-- Definitional unfolding of `AddAction.IsAmbit`. -/
lemma isAmbit_def (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ : X) :
    IsAmbit G x₀ = Dense (AddAction.orbit G x₀) := rfl

/-- Characterization of `AddAction.IsAmbit` by density of the basepoint orbit. -/
@[simp, grind =]
theorem isAmbit_iff {G X : Type*} [TopologicalSpace X] [VAdd G X] {x₀ : X} :
    IsAmbit G x₀ ↔ Dense (AddAction.orbit G x₀) := Iff.rfl

/-- Density of the basepoint orbit in a $G$-ambit. -/
theorem IsAmbit.dense_orbit {G X : Type*} [TopologicalSpace X] [VAdd G X] {x₀ : X}
    (h : IsAmbit G x₀) : Dense (AddAction.orbit G x₀) := h

/-- The closure of the basepoint orbit in a $G$-ambit equals `Set.univ`. -/
theorem IsAmbit.closure_orbit_eq {G X : Type*} [TopologicalSpace X] [VAdd G X] {x₀ : X}
    (h : IsAmbit G x₀) : closure (AddAction.orbit G x₀) = Set.univ := h.closure_eq

/-- Every point $x_0$ of a minimal additive $G$-space makes $(X, x_0)$ a $G$-ambit. -/
theorem IsAmbit.of_isMinimal {G X : Type*} [AddMonoid G] [TopologicalSpace X] [AddAction G X]
    [AddAction.IsMinimal G X] (x₀ : X) : IsAmbit G x₀ :=
  AddAction.IsMinimal.dense_orbit x₀

/-- A morphism of $G$-ambits from $(X, x_0)$ to $(Y, y_0)$ is a continuous $G$-equivariant map
$\varphi : X \to Y$ satisfying $\varphi(x_0) = y_0$. -/
structure AmbitHom (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] (x₀ : X) (y₀ : Y) where
  /-- The underlying map between topological spaces. -/
  toFun : X → Y
  /-- Continuity of the underlying map. -/
  continuous_toFun : Continuous toFun := by fun_prop
  /-- Equivariance with respect to the $G$-action. -/
  map_vadd' : ∀ (g : G) (x : X), toFun (g +ᵥ x) = g +ᵥ toFun x
  /-- Preservation of the basepoint. -/
  map_base' : toFun x₀ = y₀

instance instFunLikeAmbitHom {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} :
    FunLike (AmbitHom G x₀ y₀) X Y where
  coe := AmbitHom.toFun
  coe_injective f g h := by cases f; cases g; congr

instance instContinuousMapClassAmbitHom {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} :
    ContinuousMapClass (AmbitHom G x₀ y₀) X Y where
  map_continuous := AmbitHom.continuous_toFun

namespace AmbitHom

section Basic

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [VAdd G X] [VAdd G Y]
  {x₀ : X} {y₀ : Y}

/-- Two ambit morphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {φ ψ : AmbitHom G x₀ y₀} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
theorem coe_mk (f : X → Y) (hf : Continuous f)
    (hv : ∀ (g : G) (x : X), f (g +ᵥ x) = g +ᵥ f x) (hb : f x₀ = y₀) :
    (AmbitHom.mk f hf hv hb : X → Y) = f := rfl

@[simp]
theorem toFun_eq_coe (φ : AmbitHom G x₀ y₀) : φ.toFun = φ := rfl

/-- Underlying continuity of an ambit morphism. -/
protected theorem continuous (φ : AmbitHom G x₀ y₀) : Continuous φ := φ.continuous_toFun

/-- Equivariance of an ambit morphism. -/
@[simp]
theorem map_vadd (φ : AmbitHom G x₀ y₀) (g : G) (x : X) : φ (g +ᵥ x) = g +ᵥ φ x :=
  φ.map_vadd' g x

/-- Basepoint preservation of an ambit morphism. -/
@[simp]
theorem map_base (φ : AmbitHom G x₀ y₀) : φ x₀ = y₀ := φ.map_base'

end Basic

/-- The identity morphism on a pointed $G$-space $(X, x_0)$. -/
@[expose]
def id (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ : X) :
    AmbitHom G x₀ x₀ where
  toFun x := x
  continuous_toFun := continuous_id
  map_vadd' _ _ := rfl
  map_base' := rfl

@[simp]
theorem id_apply {G X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ x : X) :
    AmbitHom.id G x₀ x = x := rfl

/-- Composition of ambit morphisms. -/
@[expose]
def comp {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [VAdd G X] [VAdd G Y] [VAdd G Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (ψ : AmbitHom G y₀ z₀) (φ : AmbitHom G x₀ y₀) : AmbitHom G x₀ z₀ where
  toFun x := ψ (φ x)
  continuous_toFun := ψ.continuous.comp φ.continuous
  map_vadd' g x := by rw [φ.map_vadd, ψ.map_vadd]
  map_base' := by rw [φ.map_base, ψ.map_base]

@[simp]
theorem comp_apply {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [VAdd G X] [VAdd G Y] [VAdd G Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (ψ : AmbitHom G y₀ z₀) (φ : AmbitHom G x₀ y₀) (x : X) :
    (ψ.comp φ) x = ψ (φ x) := rfl

theorem comp_assoc {G W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [VAdd G W] [VAdd G X] [VAdd G Y] [VAdd G Z]
    {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}
    (χ : AmbitHom G y₀ z₀) (ψ : AmbitHom G x₀ y₀) (φ : AmbitHom G w₀ x₀) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

@[simp]
theorem id_comp {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (φ : AmbitHom G x₀ y₀) :
    (AmbitHom.id G y₀).comp φ = φ := rfl

@[simp]
theorem comp_id {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (φ : AmbitHom G x₀ y₀) :
    φ.comp (AmbitHom.id G x₀) = φ := rfl

/-- **Ambit morphism rigidity**: if $(X, x_0)$ is a $G$-ambit and $Y$ is Hausdorff, there is at
most one ambit morphism from $(X, x_0)$ to $(Y, y_0)$. -/
theorem ext_of_isAmbit {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (hX : IsAmbit G x₀)
    (φ ψ : AmbitHom G x₀ y₀) : φ = ψ := by
  ext x
  refine congr_fun (Continuous.ext_on hX φ.continuous ψ.continuous ?_) x
  rintro _ ⟨g, rfl⟩
  rw [φ.map_vadd, φ.map_base, ψ.map_vadd, ψ.map_base]

/-- Subsingleton instance on `AmbitHom G x₀ y₀` when $(X, x_0)$ is a $G$-ambit and $Y$ is
Hausdorff. -/
theorem subsingleton_of_isAmbit {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (hX : IsAmbit G x₀) :
    Subsingleton (AmbitHom G x₀ y₀) :=
  ⟨fun φ ψ ↦ ext_of_isAmbit hX φ ψ⟩

/-- **Automatic surjectivity**: every ambit morphism from a compact space $X$ into a Hausdorff
$G$-ambit $(Y, y_0)$ is surjective. -/
theorem surjective_of_isAmbit {G X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y}
    (hY : IsAmbit G y₀) (φ : AmbitHom G x₀ y₀) : Function.Surjective φ := by
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range φ) := (isCompact_range φ.continuous).isClosed
  have horb : AddAction.orbit G y₀ ⊆ Set.range φ := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g +ᵥ x₀, by rw [φ.map_vadd, φ.map_base]⟩
  exact Set.Subset.antisymm (Set.subset_univ _)
    (hY.closure_orbit_eq ▸ closure_minimal horb hcl)

end AmbitHom

/-- An isomorphism of $G$-ambits between $(X, x_0)$ and $(Y, y_0)$ is a $G$-equivariant
homeomorphism $\varphi : X \simeq_t Y$ sending $x_0$ to $y_0$. -/
structure AmbitEquiv (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] (x₀ : X) (y₀ : Y) extends X ≃ₜ Y where
  /-- Equivariance with respect to the $G$-action. -/
  map_vadd' : ∀ (g : G) (x : X), toEquiv (g +ᵥ x) = g +ᵥ toEquiv x
  /-- Preservation of the basepoint. -/
  map_base' : toEquiv x₀ = y₀

instance instEquivLikeAmbitEquiv {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} :
    EquivLike (AmbitEquiv G x₀ y₀) X Y where
  coe φ := φ.toHomeomorph
  inv φ := φ.toHomeomorph.symm
  left_inv φ := φ.toHomeomorph.left_inv
  right_inv φ := φ.toHomeomorph.right_inv
  coe_injective' f g h _ := by
    cases f with | mk f₁ _ _ =>
    cases g with | mk g₁ _ _ =>
    congr
    exact DFunLike.coe_injective h

instance instHomeomorphClassAmbitEquiv {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} :
    HomeomorphClass (AmbitEquiv G x₀ y₀) X Y where
  map_continuous φ := φ.continuous_toFun
  inv_continuous φ := φ.continuous_invFun

namespace AmbitEquiv

section Basic

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [VAdd G X] [VAdd G Y]
  {x₀ : X} {y₀ : Y}

/-- Two ambit isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {φ ψ : AmbitEquiv G x₀ y₀} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
theorem toHomeomorph_apply (φ : AmbitEquiv G x₀ y₀) (x : X) : φ.toHomeomorph x = φ x := rfl

/-- Forward continuity of an ambit isomorphism. -/
protected theorem continuous (φ : AmbitEquiv G x₀ y₀) : Continuous φ := φ.continuous_toFun

/-- Inverse continuity of an ambit isomorphism. -/
protected theorem continuous_symm (φ : AmbitEquiv G x₀ y₀) : Continuous φ.toHomeomorph.symm :=
  φ.continuous_invFun

/-- Equivariance of an ambit isomorphism. -/
@[simp]
theorem map_vadd (φ : AmbitEquiv G x₀ y₀) (g : G) (x : X) : φ (g +ᵥ x) = g +ᵥ φ x :=
  φ.map_vadd' g x

/-- Basepoint preservation of an ambit isomorphism. -/
@[simp]
theorem map_base (φ : AmbitEquiv G x₀ y₀) : φ x₀ = y₀ := φ.map_base'

/-- Forget the inverse map to view an ambit isomorphism as an `AddAction.AmbitHom`. -/
@[expose]
def toAmbitHom (φ : AmbitEquiv G x₀ y₀) : AmbitHom G x₀ y₀ where
  toFun := φ
  continuous_toFun := φ.continuous
  map_vadd' := φ.map_vadd
  map_base' := φ.map_base

@[simp]
theorem toAmbitHom_apply (φ : AmbitEquiv G x₀ y₀) (x : X) : φ.toAmbitHom x = φ x := rfl

end Basic

/-- The identity isomorphism of a pointed $G$-space $(X, x_0)$. -/
@[expose]
def refl (G : Type*) {X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ : X) :
    AmbitEquiv G x₀ x₀ where
  toHomeomorph := Homeomorph.refl X
  map_vadd' _ _ := rfl
  map_base' := rfl

@[simp]
theorem refl_apply {G X : Type*} [TopologicalSpace X] [VAdd G X] (x₀ x : X) :
    AmbitEquiv.refl G x₀ x = x := rfl

/-- The inverse of an ambit isomorphism. -/
@[expose]
def symm {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [VAdd G X] [VAdd G Y]
    {x₀ : X} {y₀ : Y} (φ : AmbitEquiv G x₀ y₀) : AmbitEquiv G y₀ x₀ where
  toHomeomorph := φ.toHomeomorph.symm
  map_vadd' g y := by
    apply φ.toHomeomorph.injective
    have h1 : φ.toHomeomorph (φ.toHomeomorph.symm (g +ᵥ y)) = g +ᵥ y :=
      φ.toHomeomorph.apply_symm_apply (g +ᵥ y)
    have h2 : φ (g +ᵥ φ.toHomeomorph.symm y) = g +ᵥ y := by
      rw [φ.map_vadd]
      congr 1
      exact φ.toHomeomorph.apply_symm_apply y
    exact h1.trans h2.symm
  map_base' := by
    apply φ.toHomeomorph.injective
    have h1 : φ.toHomeomorph (φ.toHomeomorph.symm y₀) = y₀ :=
      φ.toHomeomorph.apply_symm_apply y₀
    exact h1.trans φ.map_base.symm

@[simp]
theorem symm_apply_apply {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (φ : AmbitEquiv G x₀ y₀) (x : X) :
    φ.symm (φ x) = x :=
  φ.toHomeomorph.symm_apply_apply x

@[simp]
theorem apply_symm_apply {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y} (φ : AmbitEquiv G x₀ y₀) (y : Y) :
    φ (φ.symm y) = y :=
  φ.toHomeomorph.apply_symm_apply y

/-- Composition of ambit isomorphisms. -/
@[expose]
def trans {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [VAdd G X] [VAdd G Y] [VAdd G Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (φ : AmbitEquiv G x₀ y₀) (ψ : AmbitEquiv G y₀ z₀) : AmbitEquiv G x₀ z₀ where
  toHomeomorph := φ.toHomeomorph.trans ψ.toHomeomorph
  map_vadd' g x := by
    change ψ (φ (g +ᵥ x)) = g +ᵥ ψ (φ x)
    rw [φ.map_vadd, ψ.map_vadd]
  map_base' := by
    change ψ (φ x₀) = z₀
    rw [φ.map_base, ψ.map_base]

@[simp]
theorem trans_apply {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [VAdd G X] [VAdd G Y] [VAdd G Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (φ : AmbitEquiv G x₀ y₀) (ψ : AmbitEquiv G y₀ z₀) (x : X) :
    (φ.trans ψ) x = ψ (φ x) := rfl

/-- Any bijective ambit morphism from a compact space $X$ to a Hausdorff space $Y$ promotes to an
`AddAction.AmbitEquiv`. -/
noncomputable def ambitEquivOfBijective {G X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y}
    (φ : AmbitHom G x₀ y₀) (hbij : Function.Bijective φ) : AmbitEquiv G x₀ y₀ where
  toHomeomorph :=
    φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)
  map_vadd' g x := φ.map_vadd g x
  map_base' := φ.map_base

/-- Any injective ambit morphism from a compact space $X$ into a Hausdorff $G$-ambit $(Y, y_0)$
is automatically bijective and promotes to an `AddAction.AmbitEquiv`. -/
noncomputable def ambitEquivOfInjective {G X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y}
    (hY : IsAmbit G y₀) (φ : AmbitHom G x₀ y₀) (hinj : Function.Injective φ) :
    AmbitEquiv G x₀ y₀ :=
  ambitEquivOfBijective φ ⟨hinj, φ.surjective_of_isAmbit hY⟩

/-- **Mutual-morphism isomorphism criterion**: if $(X, x_0)$ and $(Y, y_0)$ are Hausdorff
$G$-ambits admitting ambit morphisms $\varphi : X \to Y$ and $\psi : Y \to X$, then $\varphi$ and
$\psi$ are mutually inverse homeomorphisms forming an `AddAction.AmbitEquiv`. -/
def ambitEquivOfHomOfHom {G X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [VAdd G X] [VAdd G Y] {x₀ : X} {y₀ : Y}
    (hX : IsAmbit G x₀) (hY : IsAmbit G y₀)
    (φ : AmbitHom G x₀ y₀) (ψ : AmbitHom G y₀ x₀) : AmbitEquiv G x₀ y₀ where
  toHomeomorph :=
    { toFun := φ
      invFun := ψ
      left_inv x := by
        have h : ψ.comp φ = AmbitHom.id G x₀ := AmbitHom.ext_of_isAmbit hX _ _
        exact DFunLike.congr_fun h x
      right_inv y := by
        have h : φ.comp ψ = AmbitHom.id G y₀ := AmbitHom.ext_of_isAmbit hY _ _
        exact DFunLike.congr_fun h y
      continuous_toFun := φ.continuous
      continuous_invFun := ψ.continuous }
  map_vadd' g x := φ.map_vadd g x
  map_base' := φ.map_base

end AmbitEquiv

end AmbitDefs

/-! ### Section 2: Universal Ambits and Essential Uniqueness -/

section UniversalAmbitDef

/-- A compact Hausdorff $G$-ambit $(X, x_0)$ (in universe $u$, under a jointly continuous
$G$-action) is *universal* if every compact Hausdorff $G$-ambit $(Y, y_0)$ in universe $u$ is a
continuous $G$-equivariant pointed image of $(X, x_0)$. -/
@[expose]
def IsUniversalAmbit (G : Type u) [AddMonoid G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [AddAction G X] (x₀ : X) : Prop :=
  IsAmbit G (X := X) x₀ ∧ CompactSpace X ∧ T2Space X ∧ ContinuousVAdd G X ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y),
      IsAmbit G (X := Y) y₀ → ∃ φ : AmbitHom G x₀ y₀, Function.Surjective φ

/-- Definitional unfolding of `AddAction.IsUniversalAmbit`. -/
lemma isUniversalAmbit_def (G : Type u) [AddMonoid G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [AddAction G X] (x₀ : X) :
    IsUniversalAmbit G x₀ =
      (IsAmbit G (X := X) x₀ ∧ CompactSpace X ∧ T2Space X ∧ ContinuousVAdd G X ∧
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
          [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y),
          IsAmbit G (X := Y) y₀ → ∃ φ : AmbitHom G x₀ y₀, Function.Surjective φ) := rfl

/-- Characterization of `AddAction.IsUniversalAmbit`. -/
@[simp]
theorem isUniversalAmbit_iff {G : Type u} [AddMonoid G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [AddAction G X] {x₀ : X} :
    IsUniversalAmbit G x₀ ↔
      IsAmbit G (X := X) x₀ ∧ CompactSpace X ∧ T2Space X ∧ ContinuousVAdd G X ∧
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
          [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y),
          IsAmbit G (X := Y) y₀ → ∃ φ : AmbitHom G x₀ y₀, Function.Surjective φ := Iff.rfl

/-- A universal $G$-ambit $(X, x_0)$ is in particular a $G$-ambit. -/
theorem IsUniversalAmbit.isAmbit {G : Type u} [AddMonoid G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [AddAction G X] {x₀ : X} (h : IsUniversalAmbit G x₀) :
    IsAmbit G (X := X) x₀ := h.1

/-- Universal mapping property of a universal $G$-ambit onto any compact Hausdorff $G$-ambit. -/
theorem IsUniversalAmbit.exists_surjective_ambitHom {G : Type u} [AddMonoid G]
    [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [AddAction G X]
    {x₀ : X} (h : IsUniversalAmbit G x₀)
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y) (hY : IsAmbit G (X := Y) y₀) :
    ∃ φ : AmbitHom G x₀ y₀, Function.Surjective φ :=
  h.2.2.2.2 Y y₀ hY

/-- Existence of a (necessarily unique and surjective) ambit morphism from a universal $G$-ambit
to any compact Hausdorff $G$-ambit. -/
theorem IsUniversalAmbit.exists_ambitHom {G : Type u} [AddMonoid G] [TopologicalSpace G]
    {X : Type u} [TopologicalSpace X] [AddAction G X]
    {x₀ : X} (h : IsUniversalAmbit G x₀) (Y : Type u)
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [AddAction G Y] [ContinuousVAdd G Y]
    (y₀ : Y) (hY : IsAmbit G (X := Y) y₀) :
    Nonempty (AmbitHom G x₀ y₀) :=
  let ⟨φ, _⟩ := h.exists_surjective_ambitHom Y y₀ hY
  ⟨φ⟩

/-- **Uniqueness of universal ambits**: any two universal $G$-ambits $(X, x_0)$ and $(Y, y_0)$
in universe $u$ are canonically isomorphic via `AddAction.AmbitEquiv`. -/
theorem IsUniversalAmbit.ambitEquiv_of_isUniversalAmbit {G : Type u} [AddMonoid G]
    [TopologicalSpace G] {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [AddAction G X] [ContinuousVAdd G X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [AddAction G Y] [ContinuousVAdd G Y] {x₀ : X} {y₀ : Y}
    (hX : IsUniversalAmbit G x₀) (hY : IsUniversalAmbit G y₀) :
    Nonempty (AmbitEquiv G x₀ y₀) := by
  obtain ⟨φ, _⟩ := hX.exists_surjective_ambitHom Y y₀ hY.isAmbit
  obtain ⟨ψ, _⟩ := hY.exists_surjective_ambitHom X x₀ hX.isAmbit
  exact ⟨AmbitEquiv.ambitEquivOfHomOfHom hX.isAmbit hY.isAmbit φ ψ⟩

/-- Being a universal $G$-ambit is invariant under `AddAction.AmbitEquiv`. -/
theorem IsUniversalAmbit.of_ambitEquiv {G : Type u} [AddMonoid G] [TopologicalSpace G]
    {X Y : Type u} [TopologicalSpace X] [AddAction G X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [AddAction G Y]
    [ContinuousVAdd G Y] {x₀ : X} {y₀ : Y}
    (hX : IsUniversalAmbit G x₀) (e : AmbitEquiv G x₀ y₀) :
    IsUniversalAmbit G y₀ := by
  refine ⟨?_, inferInstance, inferInstance, inferInstance, fun Z _ _ _ _ _ z₀ hZ ↦ ?_⟩
  · rw [isAmbit_iff, dense_iff_inter_open]
    rintro U hUo ⟨y, hyU⟩
    have hmem : e.symm y ∈ closure (AddAction.orbit G x₀) := hX.isAmbit (e.symm y)
    have hpre_open : IsOpen (e ⁻¹' U) := hUo.preimage e.continuous
    have hpre_mem : e.symm y ∈ e ⁻¹' U := by
      change e (e.symm y) ∈ U
      rw [e.apply_symm_apply]
      exact hyU
    rcases mem_closure_iff.mp hmem (e ⁻¹' U) hpre_open hpre_mem with ⟨_, hU, ⟨g, rfl⟩⟩
    refine ⟨g +ᵥ y₀, ?_, AddAction.mem_orbit y₀ g⟩
    change e (g +ᵥ x₀) ∈ U at hU
    rw [e.map_vadd, e.map_base] at hU
    exact hU
  · obtain ⟨φ, hφs⟩ := hX.exists_surjective_ambitHom Z z₀ hZ
    refine ⟨φ.comp e.symm.toAmbitHom, hφs.comp fun x ↦ ⟨e x, ?_⟩⟩
    change e.symm (e x) = x
    exact e.symm_apply_apply x

end UniversalAmbitDef

/-! ### Section 3: Canonical Construction of the Universal Ambit -/

section CanonicalUniversalAmbit

/-- A function $f : G \to [0, 1]$ on a topological additive group $G$ is *right uniformly
continuous* if for every $\varepsilon > 0$ there exists $V \in \mathcal{N}(0)$ such that
$\mathrm{dist}(f(v + g), f(g)) < \varepsilon$ for all $g \in G$ and $v \in V$. -/
@[expose]
def RightUniformCont (G : Type*) [AddGroup G] [TopologicalSpace G]
    (f : G → unitInterval) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (0 : G), ∀ (g v : G), v ∈ V → dist (f (v + g)) (f g) < ε

/-- Definitional unfolding of `AddAction.RightUniformCont`. -/
lemma rightUniformCont_def (G : Type*) [AddGroup G] [TopologicalSpace G]
    (f : G → unitInterval) :
    RightUniformCont G f =
      (∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (0 : G), ∀ (g v : G), v ∈ V → dist (f (v + g)) (f g) < ε) :=
  rfl

/-- Characterization of `AddAction.RightUniformCont`. -/
@[simp]
theorem rightUniformCont_iff {G : Type*} [AddGroup G] [TopologicalSpace G]
    {f : G → unitInterval} :
    RightUniformCont G f ↔
      ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (0 : G), ∀ (g v : G), v ∈ V → dist (f (v + g)) (f g) < ε :=
  Iff.rfl

/-- Every right uniformly continuous function $f : G \to [0, 1]$ on a topological additive group
is continuous. -/
theorem RightUniformCont.continuous {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : G → unitInterval} (hf : RightUniformCont G f) :
    Continuous f := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨V, hV, hVf⟩ := hf ε hε
  have hsub : Continuous (fun g : G ↦ g - g₀) := continuous_id.sub continuous_const
  have hmem : {g : G | g - g₀ ∈ V} ∈ 𝓝 g₀ :=
    hsub.continuousAt (x := g₀) (by simpa [sub_self] using hV)
  filter_upwards [hmem] with g hg
  have hstep := hVf g₀ (g - g₀) hg
  rw [sub_add_cancel] at hstep
  exact hstep

/-- Left translation $g \mapsto f(h + g)$ preserves right uniform continuity on a topological
additive group. -/
theorem RightUniformCont.vadd_left {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : G → unitInterval} (hf : RightUniformCont G f) (h : G) :
    RightUniformCont G (fun g ↦ f (h + g)) := by
  intro ε hε
  obtain ⟨V, hV, hVf⟩ := hf ε hε
  have hconj : Continuous (fun w : G ↦ h + w - h) :=
    (continuous_const.add continuous_id).sub continuous_const
  have hW : {w : G | h + w - h ∈ V} ∈ 𝓝 (0 : G) :=
    hconj.continuousAt (x := 0) (by simpa using hV)
  refine ⟨{w : G | h + w - h ∈ V}, hW, fun g w hw ↦ ?_⟩
  have heq : (h + w - h) + (h + g) = h + (w + g) := by
    rw [sub_eq_add_neg, add_assoc, add_assoc, neg_add_cancel_left]
  change dist (f (h + (w + g))) (f (h + g)) < ε
  rw [← heq]
  exact hVf (h + g) (h + w - h) hw

private abbrev RUCFun (G : Type u) [AddGroup G] [TopologicalSpace G] : Type u :=
  {f : G → unitInterval // RightUniformCont G f}

/-- The canonical universal $G$-ambit $\mathcal{S}(G)$ of a topological additive group $G$,
defined as the closure of the canonical image of $G$ inside $[0, 1]^{\mathrm{RUC}(G, [0, 1])}$. -/
@[ext]
structure UniversalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] where
  /-- Coordinate evaluation functional on right uniformly continuous maps $G \to [0, 1]$. -/
  val : {f : G → unitInterval // RightUniformCont G f} → unitInterval
  /-- Membership in the closure of the image of $G$. -/
  property : val ∈ closure (Set.range fun g : G ↦
    fun f : {f : G → unitInterval // RightUniformCont G f} ↦ f.val g)

namespace UniversalAmbit

section Instances

variable (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

instance instTopologicalSpace : TopologicalSpace (UniversalAmbit G) :=
  TopologicalSpace.induced UniversalAmbit.val inferInstance

private lemma isInducing_val :
    Topology.IsInducing (UniversalAmbit.val (G := G)) :=
  ⟨rfl⟩

instance instT2Space : T2Space (UniversalAmbit G) :=
  (Topology.IsEmbedding.mk (isInducing_val G) fun _ _ h ↦ UniversalAmbit.ext h).t2Space

instance instCompactSpace : CompactSpace (UniversalAmbit G) := by
  have heq : Set.range (UniversalAmbit.val (G := G)) =
      closure (Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hy ↦ ⟨UniversalAmbit.mk y hy, rfl⟩⟩
  rw [← isCompact_univ_iff, (isInducing_val G).isCompact_iff, Set.image_univ, heq]
  exact isClosed_closure.isCompact

private lemma shiftAmbient_mem_closure (h : G) {x : RUCFun G → unitInterval}
    (hx : x ∈ closure (Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g)) :
    (fun f : RUCFun G ↦ x ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩) ∈
      closure (Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g) := by
  have hcont : Continuous
      (fun y : RUCFun G → unitInterval ↦ fun f : RUCFun G ↦
        y ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩) :=
    continuous_pi fun f ↦
      continuous_apply (⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩ : RUCFun G)
  have hpre : (Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g) ⊆
      (fun y : RUCFun G → unitInterval ↦ fun f : RUCFun G ↦
        y ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩) ⁻¹'
        closure (Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g) := by
    rintro _ ⟨g, rfl⟩
    refine subset_closure ⟨h + g, ?_⟩
    ext f
    rfl
  exact closure_minimal hpre (isClosed_closure.preimage hcont) hx

instance instAddAction : AddAction G (UniversalAmbit G) where
  vadd h x :=
    UniversalAmbit.mk (fun f ↦ x.val ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩)
      (by exact shiftAmbient_mem_closure G h x.property)
  zero_vadd x := by
    ext f
    change (x.val ⟨fun g ↦ f.val (0 + g), _⟩ : ℝ) = (x.val f : ℝ)
    congr 2
    ext g
    dsimp only
    rw [zero_add]
  add_vadd h₁ h₂ x := by
    ext f
    change (x.val ⟨fun g ↦ f.val ((h₁ + h₂) + g), _⟩ : ℝ) =
      (x.val ⟨fun g ↦ f.val (h₁ + (h₂ + g)), _⟩ : ℝ)
    congr 2
    ext g
    dsimp only
    rw [add_assoc]

private lemma dist_eval_shift_lt {x : UniversalAmbit G} {f : RUCFun G} {h h₀ : G} {ε : ℝ}
    (hclose : ∀ g : G, dist (f.val (h + g)) (f.val (h₀ + g)) < ε) :
    dist (x.val ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩)
      (x.val ⟨fun g ↦ f.val (h₀ + g), f.property.vadd_left h₀⟩) ≤ ε := by
  let f₁ : RUCFun G := ⟨fun g ↦ f.val (h + g), f.property.vadd_left h⟩
  let f₂ : RUCFun G := ⟨fun g ↦ f.val (h₀ + g), f.property.vadd_left h₀⟩
  change dist (x.val f₁ : ℝ) (x.val f₂ : ℝ) ≤ ε
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let U₁ : Set (RUCFun G → unitInterval) := {y | dist (y f₁ : ℝ) (x.val f₁ : ℝ) < δ / 2}
  let U₂ : Set (RUCFun G → unitInterval) := {y | dist (y f₂ : ℝ) (x.val f₂ : ℝ) < δ / 2}
  have hU₁ : IsOpen U₁ :=
    isOpen_lt (Continuous.dist (continuous_subtypeVal.comp (continuous_apply f₁)) continuous_const)
      continuous_const
  have hU₂ : IsOpen U₂ :=
    isOpen_lt (Continuous.dist (continuous_subtypeVal.comp (continuous_apply f₂)) continuous_const)
      continuous_const
  have hxU : x.val ∈ U₁ ∩ U₂ := by
    simp [U₁, U₂, dist_self, half_pos hδ]
  rcases mem_closure_iff.mp x.property (U₁ ∩ U₂) (hU₁.inter hU₂) hxU with
    ⟨_, ⟨hy₁, hy₂⟩, ⟨g, rfl⟩⟩
  have h1 : dist (x.val f₁ : ℝ) (f₁.val g : ℝ) < δ / 2 := by
    rw [dist_comm]
    exact hy₁
  have h2 : dist (f₂.val g : ℝ) (x.val f₂ : ℝ) < δ / 2 := hy₂
  have h3 : dist (f₁.val g : ℝ) (f₂.val g : ℝ) ≤ ε := le_of_lt (hclose g)
  have ht1 : dist (x.val f₁ : ℝ) (x.val f₂ : ℝ) ≤
      dist (x.val f₁ : ℝ) (f₁.val g : ℝ) + dist (f₁.val g : ℝ) (x.val f₂ : ℝ) :=
    dist_triangle _ _ _
  have ht2 : dist (f₁.val g : ℝ) (x.val f₂ : ℝ) ≤
      dist (f₁.val g : ℝ) (f₂.val g : ℝ) + dist (f₂.val g : ℝ) (x.val f₂ : ℝ) :=
    dist_triangle _ _ _
  linarith

instance instContinuousVAdd : ContinuousVAdd G (UniversalAmbit G) where
  continuous_vadd := by
    rw [(isInducing_val G).continuous_iff, continuous_pi_iff]
    intro f
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    rintro ⟨h₀, x₀⟩
    rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨V, hV, hVf⟩ := f.property (ε / 3) (by linarith)
    have hsub : Continuous (fun h : G ↦ h - h₀) := continuous_id.sub continuous_const
    have hUh_nhds : {h : G | h - h₀ ∈ V} ∈ 𝓝 h₀ :=
      hsub.continuousAt (x := h₀) (by simpa [sub_self] using hV)
    let f₀ : RUCFun G := ⟨fun g ↦ f.val (h₀ + g), f.property.vadd_left h₀⟩
    let Ux : Set (UniversalAmbit G) := {x | dist (x.val f₀ : ℝ) (x₀.val f₀ : ℝ) < ε / 2}
    have hUx_open : IsOpen Ux :=
      isOpen_lt
        (Continuous.dist
          (continuous_subtypeVal.comp
            ((continuous_apply f₀).comp (isInducing_val G).continuous))
          continuous_const)
        continuous_const
    have hx₀Ux : x₀ ∈ Ux := by simp [Ux, dist_self, half_pos hε]
    have hUx_nhds : Ux ∈ 𝓝 x₀ := hUx_open.mem_nhds hx₀Ux
    filter_upwards [prod_mem_nhds hUh_nhds hUx_nhds] with p hp
    rcases hp with ⟨hhUh, hxUx⟩
    have hclose : ∀ g : G, dist (f.val (p.1 + g)) (f.val (h₀ + g)) < ε / 3 := by
      intro g
      have heq : (p.1 - h₀) + (h₀ + g) = p.1 + g := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel_left]
      rw [← heq]
      exact hVf (h₀ + g) (p.1 - h₀) hhUh
    have hterm1 : dist ((p.1 +ᵥ p.2).val f : ℝ) ((h₀ +ᵥ p.2).val f : ℝ) ≤ ε / 3 :=
      dist_eval_shift_lt G hclose
    have hterm2 : dist ((h₀ +ᵥ p.2).val f : ℝ) ((h₀ +ᵥ x₀).val f : ℝ) < ε / 2 := hxUx
    have htri : dist ((p.1 +ᵥ p.2).val f : ℝ) ((h₀ +ᵥ x₀).val f : ℝ) ≤
        dist ((p.1 +ᵥ p.2).val f : ℝ) ((h₀ +ᵥ p.2).val f : ℝ) +
          dist ((h₀ +ᵥ p.2).val f : ℝ) ((h₀ +ᵥ x₀).val f : ℝ) :=
      dist_triangle _ _ _
    simp only [Metric.mem_ball, Function.comp_apply]
    linarith

end Instances

end UniversalAmbit

/-- The canonical map $\iota_G : G \to \mathcal{S}(G)$ from a topological additive group $G$
into its canonical universal ambit. -/
@[expose]
def universalAmbitUnit (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (g : G) : UniversalAmbit G :=
  ⟨fun f ↦ f.val g, subset_closure ⟨g, rfl⟩⟩

/-- Continuity of the canonical map $\iota_G : G \to \mathcal{S}(G)$. -/
theorem continuous_universalAmbitUnit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Continuous (universalAmbitUnit G) := by
  rw [(UniversalAmbit.isInducing_val G).continuous_iff]
  exact continuous_pi fun f ↦ f.property.continuous

/-- The image of $G$ under $\iota_G : G \to \mathcal{S}(G)$ is dense in $\mathcal{S}(G)$. -/
theorem denseRange_universalAmbitUnit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : DenseRange (universalAmbitUnit G) := by
  intro x
  rw [(UniversalAmbit.isInducing_val G).closure_eq_preimage_closure_image]
  have hrange : UniversalAmbit.val '' Set.range (universalAmbitUnit G) =
      Set.range fun g : G ↦ fun f : RUCFun G ↦ f.val g := by
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  rw [Set.mem_preimage, hrange]
  exact x.property

/-- Equivariance of the canonical unit map: $h +_v \iota_G(g) = \iota_G(h + g)$. -/
@[simp]
theorem vadd_universalAmbitUnit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (h g : G) :
    h +ᵥ universalAmbitUnit G g = universalAmbitUnit G (h + g) := by
  ext f
  rfl

/-- The distinguished basepoint $e_G \coloneqq \iota_G(0)$ of the canonical universal ambit
$\mathcal{S}(G)$. -/
@[expose]
def universalAmbitBase (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    UniversalAmbit G :=
  universalAmbitUnit G 0

instance UniversalAmbit.instNonempty (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Nonempty (UniversalAmbit G) :=
  ⟨universalAmbitBase G⟩

/-- The canonical universal ambit $(\mathcal{S}(G), e_G)$ is a $G$-ambit. -/
theorem isAmbit_universalAmbitBase (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : IsAmbit G (universalAmbitBase G) := by
  rw [isAmbit_iff]
  have horb : AddAction.orbit G (universalAmbitBase G) =
      Set.range (universalAmbitUnit G) := by
    ext x
    simp only [AddAction.mem_orbit_iff, Set.mem_range, universalAmbitBase,
      vadd_universalAmbitUnit, add_zero]
  rw [horb]
  exact denseRange_universalAmbitUnit G

section UniversalProperty

private def evalUnitInterval (Y : Type u) [TopologicalSpace Y] (y : Y) :
    C(Y, unitInterval) → unitInterval :=
  fun ψ ↦ ψ y

private lemma isClosedEmbedding_evalUnitInterval (Y : Type u) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] :
    Topology.IsClosedEmbedding (evalUnitInterval Y) := by
  have hcont : Continuous (evalUnitInterval Y) :=
    continuous_pi fun ψ ↦ ψ.continuous
  have hinj : Function.Injective (evalUnitInterval Y) := by
    intro y₁ y₂ heq
    by_contra hne
    obtain ⟨f, hfc, hne'⟩ := separatesPoints_continuous_of_t35Space_Icc hne
    exact hne' (congr_fun heq ⟨f, hfc⟩)
  exact hcont.isClosedEmbedding hinj

private lemma rightUniformCont_orbit_eval {G : Type u} [AddGroup G] [TopologicalSpace G]
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [AddAction G Y] [ContinuousVAdd G Y]
    (y₀ : Y) (ψ : C(Y, unitInterval)) :
    RightUniformCont G (fun g : G ↦ ψ (g +ᵥ y₀)) := by
  intro ε hε
  have hcont : Continuous (fun p : G × Y ↦ ψ (p.1 +ᵥ p.2)) :=
    ψ.continuous.comp continuous_vadd
  obtain ⟨V, hVnhds, hV⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun v y ↦ ψ (v +ᵥ y)) (s := Set.univ) (k := Set.univ) (q := (0 : G))
    hcont.continuousOn (Set.mem_univ 0) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hVnhds
  refine ⟨V, hVnhds, fun g v hv ↦ ?_⟩
  have hdist := hV v hv (g +ᵥ y₀) (Set.mem_univ _)
  change dist (ψ (v +ᵥ (g +ᵥ y₀))) (ψ ((0 : G) +ᵥ (g +ᵥ y₀))) < ε at hdist
  simpa [add_vadd, zero_vadd] using hdist

private def projToEvalSpace (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y)
    (x : UniversalAmbit G) : C(Y, unitInterval) → unitInterval :=
  fun ψ ↦ x.val ⟨fun g ↦ ψ (g +ᵥ y₀), rightUniformCont_orbit_eval y₀ ψ⟩

private lemma continuous_projToEvalSpace (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y) :
    Continuous (projToEvalSpace G y₀) :=
  continuous_pi fun ψ ↦
    (continuous_apply (⟨fun g ↦ ψ (g +ᵥ y₀), rightUniformCont_orbit_eval y₀ ψ⟩ : RUCFun G)).comp
      (UniversalAmbit.isInducing_val G).continuous

private lemma projToEvalSpace_mem_range (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [AddAction G Y] [ContinuousVAdd G Y] (y₀ : Y) (x : UniversalAmbit G) :
    projToEvalSpace G y₀ x ∈ Set.range (evalUnitInterval Y) := by
  have hcl : IsClosed (Set.range (evalUnitInterval Y)) :=
    (isClosedEmbedding_evalUnitInterval Y).isClosed_range
  have hpre : Set.range (universalAmbitUnit G) ⊆
      projToEvalSpace G y₀ ⁻¹' Set.range (evalUnitInterval Y) := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g +ᵥ y₀, ?_⟩
    ext ψ
    rfl
  exact closure_minimal hpre (hcl.preimage (continuous_projToEvalSpace G y₀))
    (denseRange_universalAmbitUnit G x)

/-- **Universal property of $\mathcal{S}(G)$** (Brook, 1970; Ellis, 1969): for every topological
additive group $G$ in universe $u$, the canonical ambit $(\mathcal{S}(G), e_G)$ is a universal
$G$-ambit in universe $u$. -/
theorem isUniversalAmbit_universalAmbit (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] :
    IsUniversalAmbit G (universalAmbitBase G) := by
  refine ⟨isAmbit_universalAmbitBase G, inferInstance, inferInstance, inferInstance,
    fun Y _ _ _ _ _ y₀ hY ↦ ?_⟩
  let emb := isClosedEmbedding_evalUnitInterval Y
  let liftFun : UniversalAmbit G → Y :=
    fun x ↦ Classical.choose (projToEvalSpace_mem_range G y₀ x)
  have hlift_spec : ∀ x : UniversalAmbit G,
      evalUnitInterval Y (liftFun x) = projToEvalSpace G y₀ x :=
    fun x ↦ Classical.choose_spec (projToEvalSpace_mem_range G y₀ x)
  have hlift_cont : Continuous liftFun := by
    rw [emb.isInducing.continuous_iff]
    have hcomp : evalUnitInterval Y ∘ liftFun = projToEvalSpace G y₀ :=
      funext hlift_spec
    rw [hcomp]
    exact continuous_projToEvalSpace G y₀
  have hlift_base : liftFun (universalAmbitBase G) = y₀ := by
    apply emb.injective
    rw [hlift_spec]
    ext ψ
    dsimp [projToEvalSpace, evalUnitInterval, universalAmbitBase, universalAmbitUnit]
    rw [zero_vadd]
  have hlift_vadd : ∀ (h : G) (x : UniversalAmbit G),
      liftFun (h +ᵥ x) = h +ᵥ liftFun x := by
    intro h x
    apply emb.injective
    rw [hlift_spec]
    ext ψ
    dsimp [projToEvalSpace, evalUnitInterval]
    have hleft_cont : Continuous (fun z : UniversalAmbit G ↦
        (z.val ⟨fun g ↦ ψ ((h + g) +ᵥ y₀),
          (rightUniformCont_orbit_eval y₀ ψ).vadd_left h⟩ : ℝ)) :=
      continuous_subtypeVal.comp
        ((continuous_apply _).comp (UniversalAmbit.isInducing_val G).continuous)
    have hright_cont : Continuous (fun z : UniversalAmbit G ↦ (ψ (h +ᵥ liftFun z) : ℝ)) :=
      continuous_subtypeVal.comp (ψ.continuous.comp ((continuous_const_vadd h).comp hlift_cont))
    refine congr_fun (Continuous.ext_on (denseRange_universalAmbitUnit G) hleft_cont
      hright_cont ?_) x
    rintro _ ⟨g, rfl⟩
    have hunit : liftFun (universalAmbitUnit G g) = g +ᵥ y₀ := by
      apply emb.injective
      rw [hlift_spec]
      rfl
    dsimp only
    rw [hunit, ← add_vadd]
    rfl
  let φ : AmbitHom G (universalAmbitBase G) y₀ :=
    { toFun := liftFun
      continuous_toFun := hlift_cont
      map_vadd' := hlift_vadd
      map_base' := hlift_base }
  exact ⟨φ, φ.surjective_of_isAmbit hY⟩

end UniversalProperty

end CanonicalUniversalAmbit

/-! ### Section 4: Universal Minimal Flows -/

section UniversalMinimalFlow

/-- A nonempty compact Hausdorff minimal $G$-flow $M$ (in universe $u$, under a jointly
continuous $G$-action) is *universal* if every nonempty compact Hausdorff minimal $G$-flow $Y$
in universe $u$ is a continuous $G$-equivariant image of $M$. -/
@[expose]
def IsUniversalMinimalFlow (G : Type u) [AddMonoid G] [TopologicalSpace G] {M : Type u}
    [TopologicalSpace M] [AddAction G M] : Prop :=
  @AddAction.IsMinimal G M _ _ ‹AddAction G M› ∧
    CompactSpace M ∧ T2Space M ∧ Nonempty M ∧ ContinuousVAdd G M ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [AddAction G Y] [ContinuousVAdd G Y],
      @AddAction.IsMinimal G Y _ _ ‹AddAction G Y› →
        ∃ φ : M → Y, Continuous φ ∧ (∀ (g : G) (m : M), φ (g +ᵥ m) = g +ᵥ φ m) ∧
          Function.Surjective φ

/-- Definitional unfolding of `AddAction.IsUniversalMinimalFlow`. -/
lemma isUniversalMinimalFlow_def (G : Type u) [AddMonoid G] [TopologicalSpace G] {M : Type u}
    [TopologicalSpace M] [AddAction G M] :
    IsUniversalMinimalFlow G (M := M) =
      (@AddAction.IsMinimal G M _ _ ‹AddAction G M› ∧
        CompactSpace M ∧ T2Space M ∧ Nonempty M ∧ ContinuousVAdd G M ∧
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
          [AddAction G Y] [ContinuousVAdd G Y],
          @AddAction.IsMinimal G Y _ _ ‹AddAction G Y› →
            ∃ φ : M → Y, Continuous φ ∧ (∀ (g : G) (m : M), φ (g +ᵥ m) = g +ᵥ φ m) ∧
              Function.Surjective φ) := rfl

/-- Characterization of `AddAction.IsUniversalMinimalFlow`. -/
@[simp]
theorem isUniversalMinimalFlow_iff {G : Type u} [AddMonoid G] [TopologicalSpace G] {M : Type u}
    [TopologicalSpace M] [AddAction G M] :
    IsUniversalMinimalFlow G (M := M) ↔
      @AddAction.IsMinimal G M _ _ ‹AddAction G M› ∧
        CompactSpace M ∧ T2Space M ∧ Nonempty M ∧ ContinuousVAdd G M ∧
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
          [AddAction G Y] [ContinuousVAdd G Y],
          @AddAction.IsMinimal G Y _ _ ‹AddAction G Y› →
            ∃ φ : M → Y, Continuous φ ∧ (∀ (g : G) (m : M), φ (g +ᵥ m) = g +ᵥ φ m) ∧
              Function.Surjective φ := Iff.rfl

/-- Minimality of a universal minimal $G$-flow. -/
theorem IsUniversalMinimalFlow.isMinimal {G : Type u} [AddMonoid G] [TopologicalSpace G]
    {M : Type u} [TopologicalSpace M] [AddAction G M]
    (h : IsUniversalMinimalFlow G (M := M)) :
    @AddAction.IsMinimal G M _ _ ‹AddAction G M› := h.1

/-- Universal factor property of a universal minimal $G$-flow. -/
theorem IsUniversalMinimalFlow.exists_surjective_equivariant {G : Type u} [AddMonoid G]
    [TopologicalSpace G] {M : Type u} [TopologicalSpace M] [AddAction G M]
    (h : IsUniversalMinimalFlow G (M := M))
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    [AddAction G Y] [ContinuousVAdd G Y] (hY : @AddAction.IsMinimal G Y _ _ ‹AddAction G Y›) :
    ∃ φ : M → Y, Continuous φ ∧ (∀ (g : G) (m : M), φ (g +ᵥ m) = g +ᵥ φ m) ∧
      Function.Surjective φ :=
  h.2.2.2.2.2 Y hY

/-- Induced additive action of $G$ on a $G$-invariant subset $M \subseteq X$. -/
@[expose, instance_reducible]
def subtypeAddAction {G X : Type*} [AddMonoid G] [AddAction G X] {M : Set X}
    (hM : ∀ (g : G) {x : X}, x ∈ M → g +ᵥ x ∈ M) : AddAction G {x : X // x ∈ M} where
  vadd g x := ⟨g +ᵥ x.val, hM g x.property⟩
  zero_vadd x := Subtype.ext (zero_vadd G x.val)
  add_vadd g₁ g₂ x := Subtype.ext (add_vadd g₁ g₂ x.val)

@[simp]
theorem subtypeAddAction_vadd {G X : Type*} [AddMonoid G] [AddAction G X] {M : Set X}
    (hM : ∀ (g : G) {x : X}, x ∈ M → g +ᵥ x ∈ M) (g : G) (x : {x : X // x ∈ M}) :
    (@VAdd.vadd G {x : X // x ∈ M} (subtypeAddAction hM).toVAdd g x).val = g +ᵥ x.val := rfl

/-- Joint continuity of the induced additive action on a $G$-invariant subset $M \subseteq X$. -/
theorem subtypeContinuousVAdd {G X : Type*} [AddMonoid G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X] {M : Set X}
    (hM : ∀ (g : G) {x : X}, x ∈ M → g +ᵥ x ∈ M) :
    @ContinuousVAdd G {x : X // x ∈ M} (subtypeAddAction hM).toVAdd _ _ := by
  let _ : AddAction G {x : X // x ∈ M} := subtypeAddAction hM
  exact ⟨(continuous_vadd.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩

/-- Every minimal closed $G$-invariant subset $M \subseteq X$ carries a minimal $G$-action on
the subtype `{x : X // x ∈ M}` when the ambient action is pointwise continuous. -/
theorem IsMinimalSet.isMinimal_subtype {G X : Type*} [AddMonoid G] [TopologicalSpace X]
    [AddAction G X] [ContinuousConstVAdd G X] {M : Set X} (hM : IsMinimalSet G M) :
    @AddAction.IsMinimal G {x : X // x ∈ M} _ _
      (subtypeAddAction fun g _ hx ↦ hM.vadd_mem g hx) := by
  let _ : AddAction G {x : X // x ∈ M} := subtypeAddAction fun g _ hx ↦ hM.vadd_mem g hx
  refine ⟨fun x ↦ ?_⟩
  rw [dense_iff_inter_open]
  rintro U ⟨V, hVo, rfl⟩ ⟨y, hyV⟩
  have hcl : y.val ∈ closure (AddAction.orbit G x.val) := by
    rw [hM.closure_orbit_eq x.property]
    exact y.property
  rcases mem_closure_iff.mp hcl V hVo hyV with ⟨_, hzV, ⟨g, rfl⟩⟩
  exact ⟨g +ᵥ x, hzV, AddAction.mem_orbit x g⟩

/-- **Minimal subsets of universal ambits are universal minimal flows**: if $(X, x_0)$ is a
universal $G$-ambit in universe $u$ and $M \subseteq X$ is a minimal closed $G$-invariant subset,
then the subtype $\{x : X \mid x \in M\}$ is a universal minimal $G$-flow in universe $u$. -/
theorem IsUniversalAmbit.isUniversalMinimalFlow_subtype {G : Type u} [AddMonoid G]
    [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [AddAction G X] [ContinuousVAdd G X] {x₀ : X} (hX : IsUniversalAmbit G x₀)
    {M : Set X} (hM : IsMinimalSet G M) :
    let _ : AddAction G {x : X // x ∈ M} := subtypeAddAction fun g _ hx ↦ hM.vadd_mem g hx
    IsUniversalMinimalFlow G (M := {x : X // x ∈ M}) := by
  let _ : CompactSpace {x : X // x ∈ M} := isCompact_iff_compactSpace.mp hM.isClosed.isCompact
  let _ : Nonempty {x : X // x ∈ M} := hM.nonempty.to_subtype
  let _ : AddAction G {x : X // x ∈ M} := subtypeAddAction fun g _ hx ↦ hM.vadd_mem g hx
  have _ : ContinuousVAdd G {x : X // x ∈ M} :=
    subtypeContinuousVAdd fun g _ hx ↦ hM.vadd_mem g hx
  refine ⟨hM.isMinimal_subtype, inferInstance, inferInstance, inferInstance, inferInstance,
    fun Y _ _ _ _ _ _ hY ↦ ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨Φ, _⟩ := hX.exists_surjective_ambitHom Y y₀ (IsAmbit.of_isMinimal y₀)
  let φ : {x : X // x ∈ M} → Y := fun x ↦ Φ x.val
  have hφc : Continuous φ := Φ.continuous.comp continuous_subtypeVal
  have hφeq : ∀ (g : G) (x : {x : X // x ∈ M}), φ (g +ᵥ x) = g +ᵥ φ x :=
    fun g x ↦ Φ.map_vadd g x.val
  have hφs : Function.Surjective φ :=
    AddAction.surjective_of_isMinimal hφc hφeq
  exact ⟨φ, hφc, hφeq, hφs⟩

private theorem minimalSetCompactSpace {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [VAdd G X] {M : Set X} (hM : IsMinimalSet G M) : CompactSpace {x : X // x ∈ M} :=
  isCompact_iff_compactSpace.mp hM.isClosed.isCompact

@[instance_reducible]
private def minimalSetAddAction {G X : Type*} [AddMonoid G] [TopologicalSpace X] [AddAction G X]
    {M : Set X} (hM : IsMinimalSet G M) : AddAction G {x : X // x ∈ M} :=
  subtypeAddAction fun g _ hx ↦ hM.vadd_mem g hx

private theorem minimalSetContinuousVAdd {G X : Type*} [AddMonoid G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X] {M : Set X} (hM : IsMinimalSet G M) :
    @ContinuousVAdd G {x : X // x ∈ M} (minimalSetAddAction hM).toVAdd _ _ :=
  subtypeContinuousVAdd fun g _ hx ↦ hM.vadd_mem g hx

/-- **Existence of universal minimal flows** (Ellis, 1969; Auslander, 1988): every topological
additive group $G$ in universe $u$ admits a universal minimal $G$-flow in universe $u$. -/
theorem exists_universalMinimalFlow (G : Type u) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : Nonempty M) (_ : AddAction G M) (_ : ContinuousVAdd G M),
      IsUniversalMinimalFlow G (M := M) := by
  obtain ⟨M, hM⟩ := AddAction.exists_isMinimalSet_univ G (UniversalAmbit G)
  let _ : CompactSpace {x : UniversalAmbit G // x ∈ M} := minimalSetCompactSpace hM
  let _ : Nonempty {x : UniversalAmbit G // x ∈ M} := hM.nonempty.to_subtype
  let _ : AddAction G {x : UniversalAmbit G // x ∈ M} := minimalSetAddAction hM
  have _ : ContinuousVAdd G {x : UniversalAmbit G // x ∈ M} := minimalSetContinuousVAdd hM
  exact ⟨{x : UniversalAmbit G // x ∈ M}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (isUniversalAmbit_universalAmbit G).isUniversalMinimalFlow_subtype hM⟩

section CoalescenceAndUniqueness

private lemma right_inverse_of_minimal_subtype_universalAmbit {G : Type u} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {M : Set (UniversalAmbit G)}
    (hM : IsMinimalSet G M)
    (α : {x : UniversalAmbit G // x ∈ M} → {x : UniversalAmbit G // x ∈ M})
    (hαc : Continuous α)
    (hαeq : ∀ (g : G) (m : {x : UniversalAmbit G // x ∈ M}),
      α (@VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
        (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g m) =
        @VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
          (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g (α m)) :
    ∃ β : {x : UniversalAmbit G // x ∈ M} → {x : UniversalAmbit G // x ∈ M},
      Continuous β ∧
      (∀ (g : G) (m : {x : UniversalAmbit G // x ∈ M}),
        β (@VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
          (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g m) =
          @VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
            (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g (β m)) ∧
      ∀ m, α (β m) = m := by
  let _ : CompactSpace {x : UniversalAmbit G // x ∈ M} := minimalSetCompactSpace hM
  let _ : Nonempty {x : UniversalAmbit G // x ∈ M} := hM.nonempty.to_subtype
  let _ : AddAction G {x : UniversalAmbit G // x ∈ M} := minimalSetAddAction hM
  have _ : ContinuousVAdd G {x : UniversalAmbit G // x ∈ M} := minimalSetContinuousVAdd hM
  have hmin : AddAction.IsMinimal G {x : UniversalAmbit G // x ∈ M} := hM.isMinimal_subtype
  let X := UniversalAmbit G
  let x₀ := universalAmbitBase G
  let MSub := {x : X // x ∈ M}
  obtain ⟨u⟩ := ‹Nonempty MSub›
  let E := MulAction.EllisSemigroup (Multiplicative G) X
  let L₀ : Set E := {p : E | p x₀ ∈ M}
  have hL₀_ne : L₀.Nonempty := by
    have hu_cl : u.val ∈ closure (MulAction.orbit (Multiplicative G) x₀) := by
      have hbase := isAmbit_universalAmbitBase G
      rw [isAmbit_iff] at hbase
      exact hbase.closure_eq ▸ Set.mem_univ u.val
    rw [MulAction.closure_orbit_eq_range_ellisSemigroup x₀] at hu_cl
    rcases hu_cl with ⟨p, hp⟩
    dsimp only at hp
    refine ⟨p, ?_⟩
    change p x₀ ∈ M
    rw [hp]
    exact u.property
  have hL₀_cl : IsClosed L₀ :=
    hM.isClosed.preimage (MulAction.EllisSemigroup.continuous_eval x₀)
  have hL₀_ideal : Semigroup.IsLeftIdeal E L₀ := by
    refine ⟨hL₀_ne, fun s p hp ↦ ?_⟩
    change s (p x₀) ∈ M
    have hsmem : ∀ m ∈ M, s m ∈ M := by
      intro m hm
      have hsub : closure (MulAction.orbit (Multiplicative G) m) ⊆ M := by
        refine closure_minimal ?_ hM.isClosed
        rintro _ ⟨g, rfl⟩
        exact hM.vadd_mem g.toAdd hm
      have hmem_cl : s m ∈ closure (MulAction.orbit (Multiplicative G) m) := by
        rw [MulAction.closure_orbit_eq_range_ellisSemigroup m]
        exact ⟨s, rfl⟩
      exact hsub hmem_cl
    exact hsmem (p x₀) hp
  obtain ⟨L, hLI, hLmin⟩ :=
    MulAction.EllisSemigroup.exists_isMinimalLeftIdeal_subset_of_isClosed hL₀_ideal hL₀_cl
  obtain ⟨e, heL, heidem, _⟩ :=
    MulAction.EllisSemigroup.exists_isIdempotentElem_and_right_id hLmin
  let u₀ : MSub := ⟨e x₀, hLI heL⟩
  have heu₀ : e u₀.val = u₀.val := by
    change e (e x₀) = e x₀
    exact DFunLike.congr_fun heidem.eq x₀
  have hαs : Function.Surjective α := AddAction.surjective_of_isMinimal hαc hαeq
  obtain ⟨m₀, hm₀⟩ := hαs u₀
  obtain ⟨ρm₀, _⟩ := (isUniversalAmbit_universalAmbit G).exists_surjective_ambitHom
    MSub m₀ (IsAmbit.of_isMinimal m₀)
  obtain ⟨ρu₀, _⟩ := (isUniversalAmbit_universalAmbit G).exists_surjective_ambitHom
    MSub u₀ (IsAmbit.of_isMinimal u₀)
  have hcomp_eq : AmbitHom.comp ⟨α, hαc, hαeq, hm₀⟩ ρm₀ = ρu₀ :=
    AmbitHom.ext_of_isAmbit (isAmbit_universalAmbitBase G) _ _
  have he_comm : ∀ (ψ : X → MSub), Continuous ψ → (∀ g : G, ∀ x : X, ψ (g +ᵥ x) = g +ᵥ ψ x) →
      ∀ x : X, (ψ (e x)).val = e (ψ x).val := by
    intro ψ hψc hψeq x
    let S : Set (X → X) := {f : X → X | (ψ (f x)).val = f (ψ x).val}
    have hS_cl : IsClosed S :=
      isClosed_eq
        (continuous_subtypeVal.comp (hψc.comp (continuous_apply x)))
        (continuous_apply (ψ x).val)
    have hS_sub : Set.range (fun g : Multiplicative G ↦ (g • · : X → X)) ⊆ S := by
      rintro _ ⟨g, rfl⟩
      change (ψ (g.toAdd +ᵥ x)).val = g.toAdd +ᵥ (ψ x).val
      rw [hψeq g.toAdd x]
      rfl
    exact closure_minimal hS_sub hS_cl e.mem_ellisSemigroupSet'
  let w : MSub := ρm₀ u₀.val
  have hαw : α w = u₀ := by
    have h1 : α (ρm₀ u₀.val) = ρu₀ u₀.val := DFunLike.congr_fun hcomp_eq u₀.val
    rw [h1]
    apply Subtype.ext
    have h2 : (ρu₀ (e x₀)).val = e (ρu₀ x₀).val :=
      he_comm ρu₀ ρu₀.continuous ρu₀.map_vadd x₀
    change (ρu₀ u₀.val).val = u₀.val
    have hu₀_eq : u₀.val = e x₀ := rfl
    rw [hu₀_eq, h2, ρu₀.map_base, heu₀]
  obtain ⟨ρw, _⟩ := (isUniversalAmbit_universalAmbit G).exists_surjective_ambitHom
    MSub w (IsAmbit.of_isMinimal w)
  let β : MSub → MSub := fun m ↦ ρw m.val
  have hβc : Continuous β := ρw.continuous.comp continuous_subtypeVal
  have hβeq : ∀ (g : G) (m : MSub), β (g +ᵥ m) = g +ᵥ β m := fun g m ↦ ρw.map_vadd g m.val
  have hαβ_u₀ : α (β u₀) = u₀ := by
    apply Subtype.ext
    let αExt : X → MSub := fun x ↦ α (ρw x)
    have hαExt_c : Continuous αExt := hαc.comp ρw.continuous
    have hαExt_eq : ∀ (g : G) (x : X), αExt (g +ᵥ x) = g +ᵥ αExt x := fun g x ↦ by
      change α (ρw (g +ᵥ x)) = g +ᵥ α (ρw x)
      rw [ρw.map_vadd]
      exact hαeq g (ρw x)
    have h2 : (αExt (e x₀)).val = e (αExt x₀).val :=
      he_comm αExt hαExt_c hαExt_eq x₀
    have hbase : αExt x₀ = u₀ := by
      change α (ρw x₀) = u₀
      rw [ρw.map_base, hαw]
    change (αExt (e x₀)).val = u₀.val
    rw [h2, hbase, heu₀]
  refine ⟨β, hβc, hβeq, fun m ↦ ?_⟩
  refine congr_fun (Continuous.ext_on (hmin.dense_orbit u₀) (hαc.comp hβc) continuous_id ?_) m
  rintro _ ⟨g, rfl⟩
  change α (β (g +ᵥ u₀)) = g +ᵥ u₀
  rw [hβeq]
  exact (hαeq g (β u₀)).trans (congr_arg (g +ᵥ ·) hαβ_u₀)

private lemma bijective_of_minimal_subtype_universalAmbit {G : Type u} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {M : Set (UniversalAmbit G)}
    (hM : IsMinimalSet G M)
    (α : {x : UniversalAmbit G // x ∈ M} → {x : UniversalAmbit G // x ∈ M})
    (hαc : Continuous α)
    (hαeq : ∀ (g : G) (m : {x : UniversalAmbit G // x ∈ M}),
      α (@VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
        (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g m) =
        @VAdd.vadd G {x : UniversalAmbit G // x ∈ M}
          (subtypeAddAction fun g' _ hx ↦ hM.vadd_mem g' hx).toVAdd g (α m)) :
    Function.Bijective α := by
  obtain ⟨β, hβc, hβeq, hαβ⟩ :=
    right_inverse_of_minimal_subtype_universalAmbit hM α hαc hαeq
  obtain ⟨γ, _, _, hβγ⟩ :=
    right_inverse_of_minimal_subtype_universalAmbit hM β hβc hβeq
  refine ⟨fun m₁ m₂ h ↦ ?_, fun m ↦ ⟨β m, hαβ m⟩⟩
  have hαγ : ∀ m, α m = γ m := fun m ↦ by
    calc
      α m = α (β (γ m)) := by rw [hβγ]
      _ = γ m := hαβ (γ m)
  calc
    m₁ = β (γ m₁) := (hβγ m₁).symm
    _ = β (α m₁) := by rw [hαγ]
    _ = β (α m₂) := by rw [h]
    _ = β (γ m₂) := by rw [hαγ]
    _ = m₂ := hβγ m₂

/-- **Uniqueness of the universal minimal flow** (Ellis, 1969; Auslander, 1988): any two
universal minimal $G$-flows $M_1$ and $M_2$ in universe $u$ of a topological additive group $G$
are $G$-equivariantly homeomorphic. -/
theorem IsUniversalMinimalFlow.exists_equiv {G : Type u} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {M₁ M₂ : Type u} [TopologicalSpace M₁] [CompactSpace M₁]
    [T2Space M₁] [Nonempty M₁] [AddAction G M₁] [ContinuousVAdd G M₁]
    [TopologicalSpace M₂] [CompactSpace M₂] [T2Space M₂] [Nonempty M₂] [AddAction G M₂]
    [ContinuousVAdd G M₂]
    (hM₁ : IsUniversalMinimalFlow G (M := M₁)) (hM₂ : IsUniversalMinimalFlow G (M := M₂)) :
    ∃ e : M₁ ≃ₜ M₂, ∀ (g : G) (m : M₁), e (g +ᵥ m) = g +ᵥ e m := by
  obtain ⟨M, hM⟩ := AddAction.exists_isMinimalSet_univ G (UniversalAmbit G)
  let _ : CompactSpace {x : UniversalAmbit G // x ∈ M} := minimalSetCompactSpace hM
  let _ : Nonempty {x : UniversalAmbit G // x ∈ M} := hM.nonempty.to_subtype
  let _ : AddAction G {x : UniversalAmbit G // x ∈ M} := minimalSetAddAction hM
  have _ : ContinuousVAdd G {x : UniversalAmbit G // x ∈ M} := minimalSetContinuousVAdd hM
  have hM_univ : IsUniversalMinimalFlow G (M := {x : UniversalAmbit G // x ∈ M}) :=
    (isUniversalAmbit_universalAmbit G).isUniversalMinimalFlow_subtype hM
  have iso_of : ∀ (N : Type u) [TopologicalSpace N] [CompactSpace N] [T2Space N] [Nonempty N]
      [AddAction G N] [ContinuousVAdd G N],
      IsUniversalMinimalFlow G (M := N) →
      ∃ e : {x : UniversalAmbit G // x ∈ M} ≃ₜ N,
        ∀ (g : G) (m : {x : UniversalAmbit G // x ∈ M}), e (g +ᵥ m) = g +ᵥ e m := by
    intro N _ _ _ _ _ _ hN
    obtain ⟨φ, hφc, hφeq, _⟩ := hN.exists_surjective_equivariant
      {x : UniversalAmbit G // x ∈ M} hM.isMinimal_subtype
    obtain ⟨ψ, hψc, hψeq, hψs⟩ := hM_univ.exists_surjective_equivariant N hN.isMinimal
    have hcomp_bij : Function.Bijective (φ ∘ ψ) :=
      bijective_of_minimal_subtype_universalAmbit hM (φ ∘ ψ) (hφc.comp hψc)
        fun g m ↦ by
          change φ (ψ (g +ᵥ m)) = g +ᵥ φ (ψ m)
          rw [hψeq, hφeq]
    have hψ_inj : Function.Injective ψ := hcomp_bij.1.of_comp
    let e : {x : UniversalAmbit G // x ∈ M} ≃ₜ N :=
      hψc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψs⟩)
    exact ⟨e, fun g m ↦ hψeq g m⟩
  obtain ⟨e₁, he₁⟩ := iso_of M₁ hM₁
  obtain ⟨e₂, he₂⟩ := iso_of M₂ hM₂
  refine ⟨e₁.symm.trans e₂, fun g m ↦ ?_⟩
  have hinv : ∀ y : M₁, e₁.symm (g +ᵥ y) = g +ᵥ e₁.symm y := by
    intro y
    apply e₁.injective
    rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]
  change e₂ (e₁.symm (g +ᵥ m)) = g +ᵥ e₂ (e₁.symm m)
  rw [hinv, he₂]

end CoalescenceAndUniqueness

end UniversalMinimalFlow

end AddAction
