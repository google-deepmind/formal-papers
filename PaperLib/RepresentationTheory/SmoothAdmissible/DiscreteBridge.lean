module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

import Mathlib.RepresentationTheory.Maschke
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Discrete Action Continuity, Character Twists, and Compact Smooth Semisimplicity

This module develops the discrete topological dictionary for smooth representations of topological
groups, permanence of smoothness and admissibility under binary products, external direct sums,
and open-kernel character twists, and smooth semisimplicity on compact topological groups together
with the irreducible-multiplicity criterion for admissibility.

## Main declarations

* `Representation.toDiscreteContRepresentation`, `Representation.contIntertwiningMapLinearEquiv`,
  `Representation.isSmoothDiscrete_ofDiscreteModule_iff`: discrete action continuity and
  `TauCeti.IsSmoothDiscrete` dictionary.
* `Rep.Smooth`, `Rep.smoothEquivDiscreteRep`, `Rep.smoothEquivSmoothDiscreteTopRep`: categorical
  equivalences with `TauCeti.DiscreteRep` and `TauCeti.SmoothDiscreteTopRep`.
* `Representation.toSubmodule_smoothVectors_prod`, `Representation.isSmooth_prod_iff`,
  `Representation.prodInvariantsEquiv`, `Representation.isAdmissible_prod_iff`,
  `Representation.mem_smoothVectors_directSum_iff`, `Representation.isSmooth_directSum_iff`:
  products and external direct sums.
* `Representation.toSubmodule_smoothVectors_charTwist_of_isOpen_ker`,
  `Representation.isSmooth_charTwist_iff_of_isOpen_ker`, `Representation.charTwist_dual`,
  `Representation.toSubmodule_smoothVectors_dual_charTwist`,
  `Representation.smoothDualCharTwistEquiv`,
  `Representation.isAdmissible_charTwist_iff_of_isOpen_ker`: open-kernel character twists.
* `Representation.IsSmooth.exists_open_normal_fixing_span_orbit`,
  `Representation.IsSmooth.fg_span_orbit`,
  `Representation.IsSmooth.finiteDimensional_of_isIrreducible`,
  `Representation.IsSmooth.exists_open_normal_le_ker_of_isIrreducible`: compact cyclic and
  irreducible smooth representations.
* `Representation.IsSmooth.isSemisimpleRepresentation`,
  `Representation.IsSmooth.exists_isCompl_subrepresentation`: compact smooth semisimplicity.
* `Representation.trivialIntertwiningMapEquivInvariants`,
  `Representation.IsAdmissible.finiteDimensional_intertwiningMap_of_isIrreducible`,
  `Representation.isAdmissible_iff_forall_finiteDimensional_intertwiningMap`: multiplicity
  criterion for admissibility.
* `Representation.exists_nontrivial_infinite_compact_semisimple`: domain-authentic `[Nontrivial]`
  infinite-dimensional smooth semisimple witness on the compact Cantor group over `ℚ`.
-/
public section
open CategoryTheory DirectSum
open scoped ContRepresentation MonoidAlgebra Topology
universe u v w
/-! ### Discrete continuity dictionary and equivalence with smooth discrete representations -/
namespace Representation
section DiscreteContRepresentation
variable {k G V W : Type*} [Ring k] [Monoid G]
  [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V]
  [AddCommGroup W] [Module k W] [TopologicalSpace W] [DiscreteTopology W]
/-- A representation `ρ` on a discrete `k`-module `V` viewed as a `ContRepresentation`. -/
@[expose] def toDiscreteContRepresentation (ρ : Representation k G V) : ContRepresentation k G V :=
  .ofMonoidHom
    { toFun g := ⟨ρ g, continuous_of_discreteTopology⟩
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }

/-- Unfolding `ρ.toDiscreteContRepresentation g` as the continuous linear map with underlying map
`ρ g`. -/
theorem toDiscreteContRepresentation_def (ρ : Representation k G V) (g : G) :
    ρ.toDiscreteContRepresentation g = ⟨ρ g, continuous_of_discreteTopology⟩ := rfl

/-- Pointwise evaluation of `ρ.toDiscreteContRepresentation g` on `v : V`. -/
@[simp, grind =] theorem toDiscreteContRepresentation_apply_apply (ρ : Representation k G V) (g : G)
    (v : V) : ρ.toDiscreteContRepresentation g v = ρ g v := rfl

/-- Forgetting continuity from `ρ.toDiscreteContRepresentation` recovers `ρ`. -/
@[simp] theorem toRepresentation_toDiscreteContRepresentation (ρ : Representation k G V) :
    ρ.toDiscreteContRepresentation.toRepresentation = ρ := rfl

/-- Additive isomorphism identifying continuous `G`-intertwining maps between discrete modules
with algebraic `G`-intertwining maps. -/
@[expose] def contIntertwiningMapAddEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) ≃+
      IntertwiningMap ρ σ where
  toFun f := f.toIntertwiningMap
  invFun g :=
    { toContinuousLinearMap := ⟨g.toLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' x := by ext v; exact IntertwiningMap.isIntertwining ρ σ g x v }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Underlying intertwining map of `contIntertwiningMapAddEquiv ρ σ f`. -/
theorem contIntertwiningMapAddEquiv_def (ρ : Representation k G V) (σ : Representation k G W)
    (f : ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) :
    contIntertwiningMapAddEquiv ρ σ f = f.toIntertwiningMap := rfl

/-- Pointwise evaluation of `contIntertwiningMapAddEquiv ρ σ f` on `v : V`. -/
@[simp, grind =] theorem contIntertwiningMapAddEquiv_apply (ρ : Representation k G V)
    (σ : Representation k G W)
    (f : ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) (v : V) :
    contIntertwiningMapAddEquiv ρ σ f v = f v := rfl

/-- Pointwise evaluation of the inverse `(contIntertwiningMapAddEquiv ρ σ).symm g` on `v : V`. -/
@[simp, grind =] theorem contIntertwiningMapAddEquiv_symm_apply_apply (ρ : Representation k G V)
    (σ : Representation k G W) (g : IntertwiningMap ρ σ) (v : V) :
    (contIntertwiningMapAddEquiv ρ σ).symm g v = g v := rfl
end DiscreteContRepresentation
section DiscreteContRepresentationLinear
variable {k G V W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V]
  [AddCommGroup W] [Module k W] [TopologicalSpace W] [DiscreteTopology W] [ContinuousConstSMul k W]
/-- Over a commutative ring `k`, continuous `G`-intertwining maps between discrete `k`-modules are
canonically `k`-linearly isomorphic to `IntertwiningMap ρ σ` (where `ContinuousConstSMul k W` holds
on any discrete `W` via `⟨fun _ ↦ continuous_of_discreteTopology⟩`). -/
@[expose] def contIntertwiningMapLinearEquiv (ρ : Representation k G V)
    (σ : Representation k G W) :
    (ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) ≃ₗ[k]
      IntertwiningMap ρ σ where
  __ := contIntertwiningMapAddEquiv ρ σ
  map_smul' _ _ := rfl

/-- Underlying intertwining map of `contIntertwiningMapLinearEquiv ρ σ f`. -/
theorem contIntertwiningMapLinearEquiv_def (ρ : Representation k G V) (σ : Representation k G W)
    (f : ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) :
    contIntertwiningMapLinearEquiv ρ σ f = f.toIntertwiningMap := rfl

/-- Pointwise evaluation of `contIntertwiningMapLinearEquiv ρ σ f` on `v : V`. -/
@[simp, grind =] theorem contIntertwiningMapLinearEquiv_apply (ρ : Representation k G V)
    (σ : Representation k G W)
    (f : ρ.toDiscreteContRepresentation →ⁱL σ.toDiscreteContRepresentation) (v : V) :
    contIntertwiningMapLinearEquiv ρ σ f v = f v := rfl

/-- Pointwise evaluation of the inverse `(contIntertwiningMapLinearEquiv ρ σ).symm g` on
`v : V`. -/
@[simp, grind =] theorem contIntertwiningMapLinearEquiv_symm_apply_apply (ρ : Representation k G V)
    (σ : Representation k G W) (g : IntertwiningMap ρ σ) (v : V) :
    (contIntertwiningMapLinearEquiv ρ σ).symm g v = g v := rfl
end DiscreteContRepresentationLinear
section AsModuleSmoothDiscrete
section Semiring
variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
/-- Topological space structure on `ρ.asModule` inherited from `V`. -/
instance instTopologicalSpaceAsModule [TopologicalSpace V] (ρ : Representation k G V) :
    TopologicalSpace ρ.asModule := inferInstanceAs (TopologicalSpace V)

/-- Discrete topology on `ρ.asModule` inherited from a discrete carrier `V`. -/
instance instDiscreteTopologyAsModule [TopologicalSpace V] [DiscreteTopology V]
    (ρ : Representation k G V) : DiscreteTopology ρ.asModule := inferInstanceAs (DiscreteTopology V)

/-- Continuous scalar multiplication on `ρ.asModule` when both `k` and `V` are discrete. -/
instance instContinuousSMulAsModule [TopologicalSpace k] [DiscreteTopology k]
    [TopologicalSpace V] [DiscreteTopology V] (ρ : Representation k G V) :
    ContinuousSMul k ρ.asModule := ⟨continuous_of_discreteTopology⟩

/-- The `G`-action on `ρ.asModule` induced by `ρ`, declared as a scoped instance in
`Representation` so it never collides globally with `Units.distribMulAction` when `G = kˣ`. -/
@[expose, instance_reducible]
def asModuleDistribMulAction (ρ : Representation k G V) : DistribMulAction G ρ.asModule :=
  DistribMulAction.compHom V ρ
scoped[Representation] attribute [instance] asModuleDistribMulAction
/-- Unfolding `ρ.asModuleDistribMulAction` as `DistribMulAction.compHom V ρ`. -/
theorem asModuleDistribMulAction_def (ρ : Representation k G V) :
    ρ.asModuleDistribMulAction = DistribMulAction.compHom V ρ := rfl

/-- Scalar multiplication by `g : G` on `ρ.asModule` corresponds to `ρ g` on `V`. -/
@[simp, grind =] theorem asModuleDistribMulAction_smul (ρ : Representation k G V) (g : G)
    (x : ρ.asModule) : ρ.asModuleEquiv (g • x) = ρ g (ρ.asModuleEquiv x) := rfl

/-- Scalar compatibility `SMulCommClass G k ρ.asModule` for `asModuleDistribMulAction`. -/
theorem asModule_smulCommClass (ρ : Representation k G V) : SMulCommClass G k ρ.asModule :=
  ⟨fun g r x ↦ map_smul (ρ g) r x⟩
scoped[Representation] attribute [instance] asModule_smulCommClass
end Semiring
section Ring
variable {k G V : Type*} [Ring k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V]
/-- For a discrete module `V` over a discrete ring `k` and a group `G` with a topology,
`TopRep.of ρ.toDiscreteContRepresentation` is smooth discrete iff `ρ` is smooth. -/
theorem isSmoothDiscrete_toDiscreteContRepresentation_iff (ρ : Representation k G V) :
    have : ContinuousSMul k V := ⟨continuous_of_discreteTopology⟩
    TauCeti.IsSmoothDiscrete k (TopRep.of ρ.toDiscreteContRepresentation) ↔ ρ.IsSmooth := by
  intro _
  rw [Representation.isSmooth_iff ρ]
  exact ⟨fun h v ↦ h.stabilizer_isOpen v, fun h ↦ ⟨inferInstance, h⟩⟩

omit [TopologicalSpace G] in
private theorem stabilizer_ofDiscreteModule_asModule (ρ : Representation k G V)
    (x : ρ.asModule) :
    {g : G | (TauCeti.ofDiscreteModule k G ρ.asModule).ρ g x = x} =
      (ρ.stabilizer (ρ.asModuleEquiv x) : Set G) := by
  ext g
  change (TauCeti.ofDiscreteModule k G ρ.asModule).ρ g x = x ↔
    g ∈ ρ.stabilizer (ρ.asModuleEquiv x)
  rw [TauCeti.ofDiscreteModule_ρ_apply_apply, mem_stabilizer,
    ← asModuleDistribMulAction_smul]
  exact ρ.asModuleEquiv.injective.eq_iff.symm

/-- Bridge between `TauCeti.IsSmoothDiscrete` on `TauCeti.ofDiscreteModule k G ρ.asModule` and
`Representation.IsSmooth`: over a discrete ring `k` and a group `G` with a topology and discrete
topology on `V`, `TauCeti.ofDiscreteModule k G ρ.asModule` is smooth discrete iff `ρ` is smooth. -/
theorem isSmoothDiscrete_ofDiscreteModule_iff (ρ : Representation k G V) :
    TauCeti.IsSmoothDiscrete k (TauCeti.ofDiscreteModule k G ρ.asModule) ↔ ρ.IsSmooth := by
  rw [Representation.isSmooth_iff ρ]
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨inferInstance, fun (x : ρ.asModule) ↦ ?_⟩⟩
  · have hopen := h.stabilizer_isOpen (ρ.asModuleEquiv.symm v : ρ.asModule)
    rwa [stabilizer_ofDiscreteModule_asModule, LinearEquiv.apply_symm_apply] at hopen
  · rw [stabilizer_ofDiscreteModule_asModule]; exact h (ρ.asModuleEquiv x)
end Ring
section ToDiscreteRep
variable {k : Type u} {G : Type v} {V : Type w} [Ring k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
/-- Equipping `V` with the discrete topology turns any smooth `k`-linear representation `ρ` of a
topological group `G` into a `TauCeti.DiscreteRep k G`. -/
@[expose] def IsSmooth.toDiscreteRep {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    TauCeti.DiscreteRep.{u, v, w} k G :=
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let _ : DistribMulAction G V := DistribMulAction.compHom V ρ
  have _ : SMulCommClass G k V := ⟨fun g r v ↦ map_smul (ρ g) r v⟩
  have _ : ContinuousSMul k V := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousSMul G V := ⟨(ρ.continuous_iff_isSmooth).mpr hρ⟩
  { V := V }

/-- The underlying carrier of `hρ.toDiscreteRep` is `V`. -/
@[simp] theorem IsSmooth.toDiscreteRep_V {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    hρ.toDiscreteRep.V = V := rfl

/-- The representation action of `hρ.toDiscreteRep` agrees pointwise with `ρ`. -/
theorem IsSmooth.toDiscreteRep_ρ_apply {ρ : Representation k G V} (hρ : ρ.IsSmooth) (g : G)
    (v : V) : hρ.toDiscreteRep.ρ g v = ρ g v := rfl
end ToDiscreteRep
end AsModuleSmoothDiscrete
end Representation
namespace TauCeti.DiscreteRep
/-- Every bundled discrete `G`-module `X : TauCeti.DiscreteRep k G` over a topological group `G`
carries a smooth representation `X.ρ`. -/
theorem isSmooth_ρ {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : DiscreteRep.{u, v, w} k G) :
    X.ρ.IsSmooth := (X.ρ.continuous_iff_isSmooth).mp continuous_smul
end TauCeti.DiscreteRep
namespace Rep
section SmoothCategoryEquivalence
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]
/-- The full subcategory of `Rep k G` consisting of smooth `k`-linear representations of `G`. -/
abbrev Smooth : Type _ := ObjectProperty.FullSubcategory (fun A : Rep.{w} k G ↦ A.ρ.IsSmooth)
section OfDiscreteRep
variable [TopologicalSpace k] [IsTopologicalGroup G]
/-- The functor sending a discrete `G`-module with continuous `G`-action in
`TauCeti.DiscreteRep k G` to the corresponding smooth representation in `Rep.Smooth k G`. -/
@[expose] def ofDiscreteRepFunctor : TauCeti.DiscreteRep.{u, v, w} k G ⥤ Smooth.{u, v, w} k G where
  obj X := ⟨Rep.of X.ρ, X.isSmooth_ρ⟩
  map f := ObjectProperty.homMk (Rep.ofHom f)
  map_id _ := ObjectProperty.hom_ext _ (Rep.hom_ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Rep.hom_ext rfl)

/-- The underlying carrier of `(ofDiscreteRepFunctor k G).obj X` is `X.V`. -/
theorem ofDiscreteRepFunctor_obj_V (X : TauCeti.DiscreteRep.{u, v, w} k G) :
    (((ofDiscreteRepFunctor k G).obj X).obj.V : Type w) = X.V := rfl

/-- Pointwise action of `(ofDiscreteRepFunctor k G).map f` on `x : X.V`. -/
@[simp, grind =] theorem ofDiscreteRepFunctor_map_apply {X Y : TauCeti.DiscreteRep.{u, v, w} k G}
    (f : X ⟶ Y) (x : X.V) :
    (((ofDiscreteRepFunctor k G).map f).hom.hom x : Y.V) = f.toLinearMap x := rfl
end OfDiscreteRep
section Equiv
variable [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G]
/-- The functor sending a smooth `k`-linear representation in `Rep.Smooth k G` to its underlying
module equipped with the discrete topology as an object of `TauCeti.DiscreteRep k G`. -/
@[expose] def toDiscreteRepFunctor : Smooth.{u, v, w} k G ⥤ TauCeti.DiscreteRep.{u, v, w} k G where
  obj A := A.property.toDiscreteRep
  map f := f.hom.hom
  map_id _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)

/-- The underlying carrier of `(toDiscreteRepFunctor k G).obj A` is `A.obj.V`. -/
theorem toDiscreteRepFunctor_obj_V (A : Smooth.{u, v, w} k G) :
    ((toDiscreteRepFunctor k G).obj A).V = A.obj.V := rfl

/-- Pointwise action of `(toDiscreteRepFunctor k G).map f` on `x : A.obj.V`. -/
@[simp, grind =] theorem toDiscreteRepFunctor_map_apply {A B : Smooth.{u, v, w} k G} (f : A ⟶ B)
    (x : A.obj.V) :
    ((toDiscreteRepFunctor k G).map f).toLinearMap x = f.hom.hom x := rfl

/-- Equivalence of categories between smooth `k`-linear representations `Rep.Smooth k G` and
discrete `G`-modules with continuous `G`-action `TauCeti.DiscreteRep k G`. -/
@[expose] def smoothEquivDiscreteRep :
    Smooth.{u, v, w} k G ≌ TauCeti.DiscreteRep.{u, v, w} k G where
  functor := toDiscreteRepFunctor k G
  inverse := ofDiscreteRepFunctor k G
  unitIso := NatIso.ofComponents
    (fun A ↦
      { hom := ObjectProperty.homMk (ConcreteCategory.ofHom (.id A.obj.ρ))
        inv := ObjectProperty.homMk (ConcreteCategory.ofHom (.id A.obj.ρ))
        hom_inv_id := ObjectProperty.hom_ext _ (Rep.hom_ext
          (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)))
        inv_hom_id := ObjectProperty.hom_ext _ (Rep.hom_ext
          (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))) })
    fun _ ↦ ObjectProperty.hom_ext _ (Rep.hom_ext
      (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)))
  counitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨LinearMap.id, fun _ ↦ rfl⟩
        inv := ⟨LinearMap.id, fun _ ↦ rfl⟩
        hom_inv_id := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
        inv_hom_id := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl) })
    fun _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)

/-- The forward functor of `smoothEquivDiscreteRep k G` is `toDiscreteRepFunctor k G`. -/
theorem smoothEquivDiscreteRep_def :
    (smoothEquivDiscreteRep.{u, v, w} k G).functor = toDiscreteRepFunctor k G := rfl

/-- Equivalence of categories between smooth `k`-linear representations `Rep.Smooth k G` and smooth
discrete topological representations `TauCeti.SmoothDiscreteTopRep k G`. -/
@[expose] def smoothEquivSmoothDiscreteTopRep :
    Smooth.{u, v, w} k G ≌ TauCeti.SmoothDiscreteTopRep.{u, v, w} k G :=
  (smoothEquivDiscreteRep k G).trans (TauCeti.discreteRepEquivSmoothTopRep k G)

/-- Unfolding `smoothEquivSmoothDiscreteTopRep k G` as the composite of `smoothEquivDiscreteRep`
and `TauCeti.discreteRepEquivSmoothTopRep`. -/
theorem smoothEquivSmoothDiscreteTopRep_def :
    smoothEquivSmoothDiscreteTopRep.{u, v, w} k G =
      (smoothEquivDiscreteRep k G).trans (TauCeti.discreteRepEquivSmoothTopRep k G) := rfl
end Equiv
end SmoothCategoryEquivalence
end Rep
/-! ### Products and external direct sums of smooth and admissible representations -/
namespace Representation
section ProdAndDirectSum
section Semiring
variable {k G V₁ V₂ : Type*} [Semiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
/-- The smooth submodule of a binary product of representations equals the product of their smooth
submodules. -/
@[simp, grind =] theorem toSubmodule_smoothVectors_prod [SeparatelyContinuousMul G]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    (ρ₁.prod ρ₂).smoothVectors.toSubmodule =
      ρ₁.smoothVectors.toSubmodule.prod ρ₂.smoothVectors.toSubmodule := by
  ext p
  simp only [Subrepresentation.mem_toSubmodule, Submodule.mem_prod,
    mem_smoothVectors_iff_exists_openSubgroup, stabilizer_prod, le_inf_iff]
  exact ⟨fun ⟨U, h₁, h₂⟩ ↦ ⟨⟨U, h₁⟩, ⟨U, h₂⟩⟩,
    fun ⟨⟨U₁, h₁⟩, ⟨U₂, h₂⟩⟩ ↦ ⟨U₁ ⊓ U₂, inf_le_left.trans h₁, inf_le_right.trans h₂⟩⟩

/-- A binary product of representations is smooth if and only if both factors are smooth. -/
@[grind =] theorem isSmooth_prod_iff {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} :
    (ρ₁.prod ρ₂).IsSmooth ↔ ρ₁.IsSmooth ∧ ρ₂.IsSmooth := by
  refine ⟨fun h ↦ ⟨(isSmooth_iff ρ₁).mpr fun v₁ ↦ ?_, (isSmooth_iff ρ₂).mpr fun v₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ inferInstance⟩
  · have h0 := h.isOpen_stabilizer (v₁, (0 : V₂))
    have heq : (ρ₁.prod ρ₂).stabilizer (v₁, (0 : V₂)) = ρ₁.stabilizer v₁ := by
      ext g; simp [mem_stabilizer]
    rwa [heq] at h0
  · have h0 := h.isOpen_stabilizer ((0 : V₁), v₂)
    have heq : (ρ₁.prod ρ₂).stabilizer ((0 : V₁), v₂) = ρ₂.stabilizer v₂ := by
      ext g; simp [mem_stabilizer]
    rwa [heq] at h0

/-- An element of an external direct sum of representations is smooth iff every coordinate is. -/
theorem mem_smoothVectors_directSum_iff [SeparatelyContinuousMul G] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (x : ⨁ i, V i) :
    x ∈ (directSum ρ).smoothVectors ↔ ∀ i, x i ∈ (ρ i).smoothVectors := by
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.mp hx
    rw [stabilizer_directSum, le_iInf_iff] at hU
    exact mem_smoothVectors_iff_exists_openSubgroup.mpr ⟨U, hU i⟩
  · classical
    rw [mem_smoothVectors_iff, stabilizer_directSum_eq_iInf_support]
    simp only [Subgroup.coe_iInf]
    exact x.support.finite_toSet.isOpen_biInter fun i _ ↦ mem_smoothVectors_iff.mp (hx i)

/-- An external direct sum of representations is smooth if and only if every summand is smooth. -/
@[grind =] theorem isSmooth_directSum_iff {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {ρ : ∀ i, Representation k G (V i)} :
    (directSum ρ).IsSmooth ↔ ∀ i, (ρ i).IsSmooth := by
  refine ⟨fun h i ↦ (isSmooth_iff (ρ i)).mpr fun v ↦ ?_, fun h ↦ instIsSmoothDirectSum ρ⟩
  classical
  have h0 := h.isOpen_stabilizer (DirectSum.of V i v)
  have heq : (directSum ρ).stabilizer (DirectSum.of V i v) = (ρ i).stabilizer v := by
    ext g
    simp only [mem_stabilizer, directSum_apply]
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · simpa only [DirectSum.lmap_apply, DirectSum.of_eq_same] using
        congrArg (fun z : ⨁ j, V j ↦ z i) hg
    · ext j
      by_cases hj : j = i
      · subst hj; simp only [DirectSum.lmap_apply, DirectSum.of_eq_same, hg]
      · simp only [DirectSum.lmap_apply, DirectSum.of_eq_of_ne i j _ hj, map_zero]
  rwa [heq] at h0
end Semiring
section CommRing
variable {k G V₁ V₂ : Type*} [CommRing k] [Group G]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
/-- Canonical `k`-linear isomorphism between `(ρ₁.prod ρ₂).invariants` and
`ρ₁.invariants × ρ₂.invariants`. -/
@[expose] def prodInvariantsEquiv (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    (ρ₁.prod ρ₂).invariants ≃ₗ[k] ρ₁.invariants × ρ₂.invariants where
  toFun x := (⟨x.val.1, fun g ↦ congrArg Prod.fst (x.property g)⟩,
    ⟨x.val.2, fun g ↦ congrArg Prod.snd (x.property g)⟩)
  invFun y := ⟨(y.1.val, y.2.val), fun g ↦ Prod.ext (y.1.property g) (y.2.property g)⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit coordinate unfolding of `prodInvariantsEquiv ρ₁ ρ₂ x`. -/
theorem prodInvariantsEquiv_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (x : (ρ₁.prod ρ₂).invariants) :
    prodInvariantsEquiv ρ₁ ρ₂ x =
      (⟨x.val.1, fun g ↦ congrArg Prod.fst (x.property g)⟩,
        ⟨x.val.2, fun g ↦ congrArg Prod.snd (x.property g)⟩) := rfl

/-- First coordinate of `prodInvariantsEquiv ρ₁ ρ₂ x`. -/
@[simp, grind =] theorem coe_fst_prodInvariantsEquiv_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (x : (ρ₁.prod ρ₂).invariants) :
    ((prodInvariantsEquiv ρ₁ ρ₂ x).1 : V₁) = x.val.1 := rfl

/-- Second coordinate of `prodInvariantsEquiv ρ₁ ρ₂ x`. -/
@[simp, grind =] theorem coe_snd_prodInvariantsEquiv_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (x : (ρ₁.prod ρ₂).invariants) :
    ((prodInvariantsEquiv ρ₁ ρ₂ x).2 : V₂) = x.val.2 := rfl

/-- Underlying pair of `(prodInvariantsEquiv ρ₁ ρ₂).symm y`. -/
@[simp, grind =] theorem coe_prodInvariantsEquiv_symm_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (y : ρ₁.invariants × ρ₂.invariants) :
    ((prodInvariantsEquiv ρ₁ ρ₂).symm y : V₁ × V₂) = (y.1.val, y.2.val) := rfl

private theorem prod_comp_eq {H : Type*} [Group H] (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (φ : H →* G) :
    (ρ₁.prod ρ₂).comp φ = Representation.prod (ρ₁.comp φ) (ρ₂.comp φ) := by ext h p <;> rfl

/-- Over any commutative ring `k`, a binary product of representations of a topological group `G`
is admissible if and only if both factors are admissible. -/
@[grind =] theorem isAdmissible_prod_iff [TopologicalSpace G] {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} :
    (ρ₁.prod ρ₂).IsAdmissible ↔ ρ₁.IsAdmissible ∧ ρ₂.IsAdmissible := by
  rw [isAdmissible_iff, isAdmissible_iff, isAdmissible_iff, isSmooth_prod_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hfin⟩ ↦ ⟨⟨h₁, fun K hK ↦ ?_⟩, ⟨h₂, fun K hK ↦ ?_⟩⟩,
    fun ⟨⟨h₁, hfin₁⟩, ⟨h₂, hfin₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, fun K hK ↦ ?_⟩⟩
  · have : Module.Finite k
        (invariants (Representation.prod (ρ₁.comp K.toSubgroup.subtype)
          (ρ₂.comp K.toSubgroup.subtype))) := prod_comp_eq ρ₁ ρ₂ K.toSubgroup.subtype ▸ hfin K hK
    have : Module.Finite k
        (invariants (ρ₁.comp K.toSubgroup.subtype) ×
          invariants (ρ₂.comp K.toSubgroup.subtype)) := Module.Finite.equiv
        (prodInvariantsEquiv (ρ₁.comp K.toSubgroup.subtype) (ρ₂.comp K.toSubgroup.subtype))
    exact Module.Finite.of_surjective
      (LinearMap.fst k (invariants (ρ₁.comp K.toSubgroup.subtype))
        (invariants (ρ₂.comp K.toSubgroup.subtype))) Prod.fst_surjective
  · have : Module.Finite k
        (invariants (Representation.prod (ρ₁.comp K.toSubgroup.subtype)
          (ρ₂.comp K.toSubgroup.subtype))) := prod_comp_eq ρ₁ ρ₂ K.toSubgroup.subtype ▸ hfin K hK
    have : Module.Finite k
        (invariants (ρ₁.comp K.toSubgroup.subtype) ×
          invariants (ρ₂.comp K.toSubgroup.subtype)) := Module.Finite.equiv
        (prodInvariantsEquiv (ρ₁.comp K.toSubgroup.subtype) (ρ₂.comp K.toSubgroup.subtype))
    exact Module.Finite.of_surjective
      (LinearMap.snd k (invariants (ρ₁.comp K.toSubgroup.subtype))
        (invariants (ρ₂.comp K.toSubgroup.subtype))) Prod.snd_surjective
  · have : Module.Finite k (invariants (ρ₁.comp K.toSubgroup.subtype)) := hfin₁ K hK
    have : Module.Finite k (invariants (ρ₂.comp K.toSubgroup.subtype)) := hfin₂ K hK
    rw [prod_comp_eq]
    exact Module.Finite.equiv
      (prodInvariantsEquiv (ρ₁.comp K.toSubgroup.subtype) (ρ₂.comp K.toSubgroup.subtype)).symm
end CommRing
end ProdAndDirectSum
/-! ### Open-kernel character twists, contragredient duality, and Noetherian admissibility -/
section CharacterTwists
section CommSemiring
variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
/-- Contragredient dual of a character-twisted representation: `(ρ.charTwist χ).dual` equals
`ρ.dual.charTwist χ⁻¹`. -/
theorem charTwist_dual (ρ : Representation k G V) (χ : G →* kˣ) :
    (ρ.charTwist χ).dual = ρ.dual.charTwist χ⁻¹ := by
  ext g φ v
  simp only [dual_apply, charTwist_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_smul, MonoidHom.inv_apply, map_inv]
section Topological
variable [TopologicalSpace G] [SeparatelyContinuousMul G]
private theorem toSubmodule_smoothVectors_le_charTwist_of_isOpen_ker (ρ : Representation k G V)
    {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G)) :
    ρ.smoothVectors.toSubmodule ≤ (ρ.charTwist χ).smoothVectors.toSubmodule := by
  intro v hv
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.mp hv
  refine mem_smoothVectors_iff_exists_openSubgroup.mpr ⟨⟨χ.ker, hχ⟩ ⊓ U, ?_⟩
  exact (inf_le_inf_left χ.ker hU).trans (ker_inf_stabilizer_le_stabilizer_charTwist χ ρ v)

/-- Twisting `ρ` by `χ : G →* kˣ` with open kernel leaves the smooth submodule unchanged. -/
theorem toSubmodule_smoothVectors_charTwist_of_isOpen_ker (ρ : Representation k G V) {χ : G →* kˣ}
    (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).smoothVectors.toSubmodule = ρ.smoothVectors.toSubmodule := by
  refine le_antisymm ?_ (toSubmodule_smoothVectors_le_charTwist_of_isOpen_ker ρ hχ)
  have hinv : IsOpen ((χ⁻¹).ker : Set G) := by rwa [MonoidHom.ker_inv]
  have hle := toSubmodule_smoothVectors_le_charTwist_of_isOpen_ker (ρ.charTwist χ) hinv
  rwa [charTwist_charTwist, inv_mul_cancel χ, charTwist_one] at hle

/-- Twisting `ρ` by `χ : G →* kˣ` with open kernel preserves smoothness. -/
theorem isSmooth_charTwist_iff_of_isOpen_ker (ρ : Representation k G V) {χ : G →* kˣ}
    (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).IsSmooth ↔ ρ.IsSmooth := by
  simp only [isSmooth_iff_forall_mem_smoothVectors, ← Subrepresentation.mem_toSubmodule,
    toSubmodule_smoothVectors_charTwist_of_isOpen_ker ρ hχ]

/-- When `χ : G →* kˣ` has open kernel, `(ρ.charTwist χ).dual` and `ρ.dual` have the exact same
smooth submodule inside `Module.Dual k V`. -/
theorem toSubmodule_smoothVectors_dual_charTwist (ρ : Representation k G V) {χ : G →* kˣ}
    (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).dual.smoothVectors.toSubmodule = ρ.dual.smoothVectors.toSubmodule := by
  have hinv : IsOpen ((χ⁻¹).ker : Set G) := by rwa [MonoidHom.ker_inv]
  rw [charTwist_dual, toSubmodule_smoothVectors_charTwist_of_isOpen_ker ρ.dual hinv]

/-- Canonical `G`-equivariant isomorphism `(ρ.charTwist χ).smoothDual ≃ ρ.smoothDual.charTwist χ⁻¹`
for `χ : G →* kˣ` with open kernel, acting as the identity on underlying linear functionals. -/
@[expose] def smoothDualCharTwistEquiv (ρ : Representation k G V)
    {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).smoothDual.Equiv (ρ.smoothDual.charTwist χ⁻¹) := Equiv.mk
    { toFun φ := ⟨φ.val, toSubmodule_smoothVectors_dual_charTwist ρ hχ ▸ φ.property⟩
      invFun ψ := ⟨ψ.val, (toSubmodule_smoothVectors_dual_charTwist ρ hχ).symm ▸ ψ.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun g ↦ by
      ext φ v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, smoothDual_apply_apply,
        charTwist_apply_apply, SetLike.val_smul, LinearMap.smul_apply, map_smul,
        MonoidHom.inv_apply, map_inv]

/-- `smoothDualCharTwistEquiv ρ hχ` preserves the underlying linear functional `Module.Dual k V`. -/
@[simp, grind =] theorem coe_smoothDualCharTwistEquiv_apply
    (ρ : Representation k G V) {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G))
    (φ : (ρ.charTwist χ).dual.smoothVectors.toSubmodule) :
    (smoothDualCharTwistEquiv ρ hχ φ : Module.Dual k V) = φ := rfl

/-- The inverse `(smoothDualCharTwistEquiv ρ hχ).symm` preserves the underlying linear functional
`Module.Dual k V`. -/
@[simp, grind =] theorem coe_smoothDualCharTwistEquiv_symm_apply
    (ρ : Representation k G V) {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G))
    (ψ : ρ.dual.smoothVectors.toSubmodule) :
    ((smoothDualCharTwistEquiv ρ hχ).symm ψ : Module.Dual k V) = ψ := rfl
end Topological
end CommSemiring
section NoetherianAdmissible
variable {k G V : Type*} [CommRing k] [IsNoetherianRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
private theorem isAdmissible_charTwist_of_isOpen_ker {ρ : Representation k G V}
    (hadm : ρ.IsAdmissible) {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).IsAdmissible := by
  rw [isAdmissible_iff]
  refine ⟨(isSmooth_charTwist_iff_of_isOpen_ker ρ hχ).mpr hadm.isSmooth, fun K hK ↦ ?_⟩
  let K' : OpenSubgroup G := K ⊓ ⟨χ.ker, hχ⟩
  have hK'comp : IsCompact (K' : Set G) := hK.of_isClosed_subset K'.isClosed Set.inter_subset_left
  have : Module.Finite k (invariants (ρ.comp K'.toSubgroup.subtype)) :=
    hadm.finite_invariants K' hK'comp
  have : IsNoetherian k (invariants (ρ.comp K'.toSubgroup.subtype)) :=
    isNoetherian_of_isNoetherianRing_of_finite k (invariants (ρ.comp K'.toSubgroup.subtype))
  let ι : invariants ((ρ.charTwist χ).comp K.toSubgroup.subtype) →ₗ[k]
      invariants (ρ.comp K'.toSubgroup.subtype) :=
    { toFun x := ⟨x.val, fun g ↦ by
        have hgχ : χ g.val = 1 := MonoidHom.mem_ker.mp g.property.2
        simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, charTwist_apply_apply, hgχ,
          Units.val_one, one_smul] using x.property ⟨g.val, g.property.1⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hι : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun y : invariants (ρ.comp K'.toSubgroup.subtype) ↦ y.val) h)
  have : IsNoetherian k (invariants ((ρ.charTwist χ).comp K.toSubgroup.subtype)) :=
    isNoetherian_of_ker_bot ι (LinearMap.ker_eq_bot.mpr hι)
  exact ⟨IsNoetherian.noetherian ⊤⟩

/-- Over a Noetherian commutative ring `k`, twisting `ρ` by `χ : G →* kˣ` with open kernel
preserves admissibility. -/
theorem isAdmissible_charTwist_iff_of_isOpen_ker (ρ : Representation k G V) {χ : G →* kˣ}
    (hχ : IsOpen (χ.ker : Set G)) :
    (ρ.charTwist χ).IsAdmissible ↔ ρ.IsAdmissible := by
  refine ⟨fun h ↦ ?_, fun h ↦ isAdmissible_charTwist_of_isOpen_ker h hχ⟩
  have hinv : IsOpen ((χ⁻¹).ker : Set G) := by rwa [MonoidHom.ker_inv]
  have h' := isAdmissible_charTwist_of_isOpen_ker h hinv
  rwa [charTwist_charTwist, inv_mul_cancel χ, charTwist_one] at h'
end NoetherianAdmissible
end CharacterTwists
/-! ### Cyclic smooth subrepresentations, compact semisimplicity, and isotypic admissibility -/
section CompactCyclicFactorization
section Semiring
variable {k K W : Type*} [Semiring k] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommMonoid W] [Module k W]
/-- For a smooth representation `ρ` of a compact topological group `K` and any `w : W`, there
exists an open normal subgroup `N` of finite index in `K` fixing every element of the cyclic
subrepresentation `Submodule.span k (Set.range fun x : K ↦ ρ x w)`. -/
theorem IsSmooth.exists_open_normal_fixing_span_orbit {ρ : Representation k K W}
    (hρ : ρ.IsSmooth) (w : W) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N.FiniteIndex ∧
      ∀ n ∈ N, ∀ u ∈ Submodule.span k (Set.range fun x : K ↦ ρ x w), ρ n u = u := by
  let U : OpenSubgroup K := ⟨ρ.stabilizer w, (isSmooth_iff ρ).mp hρ w⟩
  have hU : ∀ g ∈ U, ρ g w = w := fun _ hg ↦ hg
  have : Finite (K ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := U.toSubgroup.finiteIndex_of_finite_quotient
  let N : Subgroup K := U.toSubgroup.normalCore
  have hNnorm : N.Normal := inferInstance
  have hNopen : IsOpen (N : Set K) :=
    N.isOpen_of_isClosed_of_finiteIndex (U.toSubgroup.normalCore_isClosed U.isClosed)
  refine ⟨N, hNnorm, hNopen, inferInstance, fun n hn u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    have hconj : x⁻¹ * n * x ∈ U.toSubgroup := U.toSubgroup.normalCore_le (hNnorm.conj_mem' n hn x)
    calc
      ρ n (ρ x w) = ρ (n * x) w := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (x * (x⁻¹ * n * x)) w := by group
      _ = ρ x (ρ (x⁻¹ * n * x) w) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ x w := by rw [hU _ hconj]
  | zero => exact map_zero (ρ n)
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul c _ _ hc => rw [map_smul, hc]

/-- For a smooth representation `ρ` of a compact topological group `K`, every cyclic
subrepresentation `Submodule.span k (Set.range fun x : K ↦ ρ x w)` is finitely generated
over `k`. -/
theorem IsSmooth.fg_span_orbit {ρ : Representation k K W} (hρ : ρ.IsSmooth) (w : W) :
    (Submodule.span k (Set.range fun x : K ↦ ρ x w)).FG := by
  classical
  let U : OpenSubgroup K := ⟨ρ.stabilizer w, (isSmooth_iff ρ).mp hρ w⟩
  have hU : ∀ g ∈ U, ρ g w = w := fun _ hg ↦ hg
  have : Finite (K ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := U.toSubgroup.finiteIndex_of_finite_quotient
  let N : Subgroup K := U.toSubgroup.normalCore
  have : N.FiniteIndex := inferInstance
  let _ : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  refine ⟨Finset.univ.image (fun q : K ⧸ N ↦ ρ (Quotient.out q) w), ?_⟩
  congr 1; ext v
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨Quotient.out q, hq⟩, fun ⟨x, hx⟩ ↦ ⟨(x : K ⧸ N), ?_⟩⟩
  have hrel : (Quotient.out (x : K ⧸ N))⁻¹ * x ∈ N :=
    QuotientGroup.eq.mp (Quotient.out_eq (x : K ⧸ N))
  have hfix : ρ ((Quotient.out (x : K ⧸ N))⁻¹ * x) w = w := hU _ (U.toSubgroup.normalCore_le hrel)
  calc
    ρ (Quotient.out (x : K ⧸ N)) w
      = ρ (Quotient.out (x : K ⧸ N)) (ρ ((Quotient.out (x : K ⧸ N))⁻¹ * x) w) := by rw [hfix]
    _ = (ρ (Quotient.out (x : K ⧸ N)) * ρ ((Quotient.out (x : K ⧸ N))⁻¹ * x)) w :=
      (mul_apply_eq_comp _ _ _).symm
    _ = ρ (Quotient.out (x : K ⧸ N) * ((Quotient.out (x : K ⧸ N))⁻¹ * x)) w := by rw [← map_mul]
    _ = ρ x w := by rw [mul_inv_cancel_left]
    _ = v := hx

/-- For a finitely generated smooth representation `ρ` of a compact topological group `K`, the
kernel `ρ.ker` contains an open normal subgroup of finite index in `K`. -/
theorem IsSmooth.exists_open_normal_le_ker_of_finite [Module.Finite k W]
    {ρ : Representation k K W} (hρ : ρ.IsSmooth) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N.FiniteIndex ∧ N ≤ ρ.ker := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := W)
  have hex : ∀ w : S, ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N.FiniteIndex ∧
      ∀ n ∈ N, ρ n w.val = w.val := fun w ↦
    let ⟨N, hNnorm, hNopen, hNfin, hNfix⟩ := hρ.exists_open_normal_fixing_span_orbit w.val
    ⟨N, hNnorm, hNopen, hNfin, fun n hn ↦ hNfix n hn w.val (Submodule.subset_span ⟨1, by simp⟩)⟩
  choose N hNnorm hNopen _ hNfix using hex
  let M : Subgroup K := ⨅ w : S, N w
  have hMnorm : M.Normal := Subgroup.normal_iInf_normal hNnorm
  have hMopen : IsOpen (M : Set K) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun w ↦ hNopen w
  have : Finite (K ⧸ M) := M.quotient_finite_of_isOpen hMopen
  refine ⟨M, hMnorm, hMopen, M.finiteIndex_of_finite_quotient,
    fun m hm ↦ MonoidHom.mem_ker.mpr (LinearMap.ext fun v ↦ ?_)⟩
  change ρ m v = v
  have hv : v ∈ Submodule.span k (S : Set W) := hS.symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact hNfix ⟨x, hx⟩ m (Subgroup.mem_iInf.mp hm ⟨x, hx⟩)
  | zero => exact map_zero (ρ m)
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul c _ _ hc => rw [map_smul, hc]
end Semiring
section CommSemiring
variable {k K W : Type*} [CommSemiring k] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommMonoid W] [Module k W]
/-- Group-algebra formulation of cyclic factorization: for a smooth representation `ρ` of a compact
topological group `K` and any `w : W`, there exists an open normal finite-index subgroup `N ≤ K`
acting trivially on `Submodule.span k[K] {ρ.asModuleEquiv.symm w}`. -/
theorem IsSmooth.exists_open_normal_fixing_span_singleton_asModule {ρ : Representation k K W}
    (hρ : ρ.IsSmooth) (w : W) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N.FiniteIndex ∧
      ∀ n ∈ N, ∀ u ∈ Submodule.span k[K] {ρ.asModuleEquiv.symm w},
        MonoidAlgebra.of k K n • u = u := by
  obtain ⟨N, hNnorm, hNopen, hNfin, hNfix⟩ := hρ.exists_open_normal_fixing_span_orbit w
  refine ⟨N, hNnorm, hNopen, hNfin, fun n hn u hu ↦ ρ.asModuleEquiv.injective ?_⟩
  have hu' : u ∈ (ρ.cyclicSubrepresentation w).asSubmodule := by
    rwa [asSubmodule_cyclicSubrepresentation]
  rw [asModuleEquiv_map_smul, asAlgebraHom_of]
  exact hNfix n hn (ρ.asModuleEquiv u) (mem_cyclicSubrepresentation_iff.mp hu')

/-- For a smooth representation `ρ` of a compact topological group `K` over a commutative semiring
`k`, `Submodule.span k[K] {ρ.asModuleEquiv.symm w}` is finitely generated when restricted to `k`. -/
theorem IsSmooth.fg_restrictScalars_span_singleton_asModule {ρ : Representation k K W}
    (hρ : ρ.IsSmooth) (w : W) :
    ((Submodule.span k[K] {ρ.asModuleEquiv.symm w}).restrictScalars k).FG := by
  change ((Submodule.span k[K] {w} : Submodule k[K] ρ.asModule).restrictScalars k).FG
  rw [← asSubmodule_cyclicSubrepresentation]
  have hmap : ((ρ.cyclicSubrepresentation w).asSubmodule.restrictScalars k).map
      ρ.asModuleEquiv.toLinearMap =
      Submodule.span k (Set.range fun x : K ↦ ρ x w) := by
    ext v
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ mem_cyclicSubrepresentation_iff.mp hx,
      fun hv ↦ ⟨ρ.asModuleEquiv.symm v, mem_cyclicSubrepresentation_iff.mpr hv, rfl⟩⟩
  have hfg : (((ρ.cyclicSubrepresentation w).asSubmodule.restrictScalars k).map
      ρ.asModuleEquiv.toLinearMap).FG := hmap ▸ hρ.fg_span_orbit w
  have hcomap : (((ρ.cyclicSubrepresentation w).asSubmodule.restrictScalars k).map
      ρ.asModuleEquiv.toLinearMap).map ρ.asModuleEquiv.symm.toLinearMap =
      (ρ.cyclicSubrepresentation w).asSubmodule.restrictScalars k := by
    ext x; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨_, ⟨_, hy, hyv⟩, hvx⟩ ↦ hvx ▸ hyv ▸ hy,
      fun hx ↦ ⟨ρ.asModuleEquiv x, ⟨x, hx, rfl⟩, rfl⟩⟩
  exact hcomap ▸ hfg.map _
end CommSemiring
section IrreducibleCompact
variable {k K W : Type*} [Field k] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommGroup W] [Module k W]
/-- Over any field `k`, every irreducible smooth representation of a compact topological group `K`
is finite-dimensional over `k`. -/
theorem IsSmooth.finiteDimensional_of_isIrreducible {ρ : Representation k K W}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible] : FiniteDimensional k W := by
  have : Nontrivial W := (inferInstance : ρ.IsIrreducible).nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hne : ρ.cyclicSubrepresentation w ≠ ⊥ :=
    fun hbot ↦ hw (hbot ▸ ρ.mem_cyclicSubrepresentation_self w : w ∈ (⊥ : Subrepresentation ρ))
  have htop : ρ.cyclicSubrepresentation w = ⊤ :=
    (eq_bot_or_eq_top (ρ.cyclicSubrepresentation w)).resolve_left hne
  have htop_sub : (⊤ : Submodule k W) = Submodule.span k (Set.range fun x : K ↦ ρ x w) := by
    rw [← Subrepresentation.toSubmodule_top (ρ := ρ), ← htop, toSubmodule_cyclicSubrepresentation]
  have : Module.Finite k (⊤ : Submodule k W) :=
    Module.Finite.iff_fg.mpr (htop_sub ▸ hρ.fg_span_orbit w)
  exact Module.Finite.equiv Submodule.topEquiv

/-- Over any field `k`, the kernel of an irreducible smooth representation `ρ` of a compact
topological group `K` contains an open normal subgroup of finite index in `K`. -/
theorem IsSmooth.exists_open_normal_le_ker_of_isIrreducible {ρ : Representation k K W}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible] :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N.FiniteIndex ∧ N ≤ ρ.ker :=
  have := hρ.finiteDimensional_of_isIrreducible; hρ.exists_open_normal_le_ker_of_finite
end IrreducibleCompact
section CompactSemisimple
variable {k K W : Type*} [Field k] [CharZero k] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [AddCommGroup W] [Module k W]
/-- Over any field `k` of characteristic zero, every smooth representation `ρ` of a compact
topological group `K` (without any finite-dimensionality assumption on `W`) is semisimple. -/
theorem IsSmooth.isSemisimpleRepresentation {ρ : Representation k K W} (hρ : ρ.IsSmooth) :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun w : W ↦ (ρ.cyclicSubrepresentation w).asSubmodule) (fun w ↦ ?_) ?_
  · obtain ⟨N, _, _, _, hNfix⟩ := hρ.exists_open_normal_fixing_span_orbit w
    have : IsTrivial ((ρ.cyclicSubrepresentation w).toRepresentation.comp N.subtype) :=
      ⟨fun n ↦ LinearMap.ext fun u ↦
        Subtype.ext (hNfix n.val n.property u.val (mem_cyclicSubrepresentation_iff.mp u.property))⟩
    let τ : Representation k (K ⧸ N) (ρ.cyclicSubrepresentation w).toSubmodule :=
      (ρ.cyclicSubrepresentation w).toRepresentation.ofQuotient N
    have : Finite (K ⧸ N) := inferInstance
    have : NeZero (Nat.card (K ⧸ N) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    have hτ : τ.IsSemisimpleRepresentation := inferInstance
    have hsub : (ρ.cyclicSubrepresentation w).toRepresentation.IsSemisimpleRepresentation := by
      have hcomp : τ.comp (QuotientGroup.mk' N) = (ρ.cyclicSubrepresentation w).toRepresentation :=
        by ext x u; rfl
      exact hcomp ▸ (MonoidHom.resSubrepresentationOrderIso (QuotientGroup.mk' N) τ
        ((QuotientGroup.mk'_surjective N).range_comp τ).ge).complementedLattice_iff.mpr hτ
    have : IsSemisimpleModule k[K] (ρ.cyclicSubrepresentation w).toRepresentation.asModule :=
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hsub
    exact IsSemisimpleModule.congr (R := k[K])
      (ρ.cyclicSubrepresentation w).asModuleEquivAsSubmodule.symm
  · rw [eq_top_iff]
    exact fun x _ ↦ Submodule.mem_iSup_of_mem (ρ.asModuleEquiv x)
      (ρ.mem_cyclicSubrepresentation_self (ρ.asModuleEquiv x))

/-- Over any field `k` of characteristic zero, every `K`-subrepresentation of a smooth
representation `ρ` of a compact topological group `K` admits a `K`-invariant complement. -/
theorem IsSmooth.exists_isCompl_subrepresentation {ρ : Representation k K W} (hρ : ρ.IsSmooth)
    (U : Subrepresentation ρ) : ∃ U' : Subrepresentation ρ, IsCompl U U' :=
  have := hρ.isSemisimpleRepresentation; exists_isCompl U
end CompactSemisimple
end CompactCyclicFactorization
/-! ### Multiplicity criterion for admissibility -/
section MultiplicityAdmissibility
section TrivialIntertwining
variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
/-- Evaluation at `1 : k` gives a canonical `k`-linear isomorphism between `G`-intertwining maps
out of `trivial k G k` and the `G`-invariant submodule `ρ.invariants`. -/
@[expose] def trivialIntertwiningMapEquivInvariants (ρ : Representation k G V) :
    IntertwiningMap (trivial k G k) ρ ≃ₗ[k] ρ.invariants where
  toFun f := ⟨f 1, fun g ↦ by
    simpa only [trivial_apply] using (IntertwiningMap.isIntertwining _ _ f g (1 : k)).symm⟩
  invFun v :=
    { toLinearMap := LinearMap.toSpanSingleton k V v.val
      isIntertwining' g := LinearMap.ext fun r ↦ by
        simp only [LinearMap.comp_apply, trivial_apply, LinearMap.toSpanSingleton_apply, map_smul,
          v.property g] }
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun r ↦ by
    have hr := map_smul f r (1 : k); rw [smul_eq_mul, mul_one] at hr; exact hr.symm)
  right_inv v := Subtype.ext (one_smul k v.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying vector of `trivialIntertwiningMapEquivInvariants ρ f` as evaluation at `1 : k`. -/
@[simp, grind =] theorem coe_trivialIntertwiningMapEquivInvariants_apply
    (ρ : Representation k G V) (f : IntertwiningMap (trivial k G k) ρ) :
    (trivialIntertwiningMapEquivInvariants ρ f : V) = f 1 := rfl

/-- Pointwise evaluation of `(trivialIntertwiningMapEquivInvariants ρ).symm v` on `r : k`. -/
@[simp, grind =] theorem trivialIntertwiningMapEquivInvariants_symm_apply_apply
    (ρ : Representation k G V) (v : ρ.invariants) (r : k) :
    (trivialIntertwiningMapEquivInvariants ρ).symm v r = r • v.val := rfl
end TrivialIntertwining
section Criterion
/-- In an admissible representation `ρ` of a topological group `G` over any field `k`, for every
compact open subgroup `K` of `G` and every irreducible smooth representation `τ` of `K.toSubgroup`,
the intertwining space `IntertwiningMap τ (ρ.comp K.toSubgroup.subtype)` is finite-dimensional. -/
theorem IsAdmissible.finiteDimensional_intertwiningMap_of_isIrreducible
    {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} (hadm : ρ.IsAdmissible)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (τ : Representation k K.toSubgroup W) (hτ : τ.IsSmooth) [τ.IsIrreducible] :
    FiniteDimensional k (IntertwiningMap τ (ρ.comp K.toSubgroup.subtype)) := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have : FiniteDimensional k W := hτ.finiteDimensional_of_isIrreducible
  obtain ⟨N, _, hNopen, _, hNker⟩ := hτ.exists_open_normal_le_ker_of_isIrreducible
  have hNclosed : IsClosed (N : Set K.toSubgroup) := N.isClosed_of_isOpen hNopen
  let N_G : OpenSubgroup G :=
    ⟨N.map K.toSubgroup.subtype, K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hNopen⟩
  have hNG_comp : IsCompact (N_G : Set G) := by
    change IsCompact (Subtype.val '' (N : Set K.toSubgroup))
    exact hNclosed.isCompact.image continuous_subtypeVal
  have : FiniteDimensional k (invariants (ρ.comp N_G.toSubgroup.subtype)) :=
    hadm.finite_invariants N_G hNG_comp
  let Φ : IntertwiningMap τ (ρ.comp K.toSubgroup.subtype) →ₗ[k]
      (W →ₗ[k] invariants (ρ.comp N_G.toSubgroup.subtype)) :=
    { toFun f := f.toLinearMap.codRestrict (invariants (ρ.comp N_G.toSubgroup.subtype)) fun w g ↦ by
        obtain ⟨n, hn, hng⟩ := g.property
        have hτn : τ n w = w := LinearMap.congr_fun (MonoidHom.mem_ker.mp (hNker hn)) w
        calc
          ρ g.val (f w) = (ρ.comp K.toSubgroup.subtype) n (f w) := by rw [← hng]; rfl
          _ = f (τ n w) := (IntertwiningMap.isIntertwining _ _ f n w).symm
          _ = f w := by rw [hτn]
      map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
      map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl }
  have hΦ : Function.Injective Φ := fun _ _ hf ↦
    IntertwiningMap.ext (LinearMap.ext fun w ↦ congrArg Subtype.val (LinearMap.congr_fun hf w))
  exact Module.Finite.of_injective Φ hΦ

/-- Universe-lifted multiplicity criterion for admissibility, quantifying test representations over
`Type (max u w)` for any auxiliary universe `w`. -/
theorem isAdmissible_iff_forall_finiteDimensional_intertwiningMap_ulift
    {k : Type u} {G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsAdmissible ↔
      ∀ (K : OpenSubgroup G), IsCompact (K : Set G) →
        ∀ (W : Type (max u w)) [AddCommGroup W] [Module k W]
          (τ : Representation k K.toSubgroup W),
          τ.IsSmooth → τ.IsIrreducible →
          FiniteDimensional k (IntertwiningMap τ (ρ.comp K.toSubgroup.subtype)) := by
  refine ⟨fun hadm K hK W _ _ τ hτ hτirr ↦
    hadm.finiteDimensional_intertwiningMap_of_isIrreducible K hK τ hτ, fun h ↦ ?_⟩
  rw [isAdmissible_iff]
  refine ⟨hρ, fun K hK ↦ ?_⟩
  have hirr : (trivial k K.toSubgroup (ULift.{w} k)).IsIrreducible :=
    isIrreducible_of_linearEquiv (e := ULift.moduleEquiv.symm)
      (fun _ _ ↦ rfl) isIrreducible_trivial_self
  have : FiniteDimensional k
      (IntertwiningMap (trivial k K.toSubgroup (ULift.{w} k)) (ρ.comp K.toSubgroup.subtype)) :=
    h K hK (ULift.{w} k) (trivial k K.toSubgroup (ULift.{w} k)) inferInstance hirr
  let e : IntertwiningMap (trivial k K.toSubgroup (ULift.{w} k)) (ρ.comp K.toSubgroup.subtype)
      ≃ₗ[k] IntertwiningMap (trivial k K.toSubgroup k) (ρ.comp K.toSubgroup.subtype) :=
    { toFun f :=
        { toLinearMap := f.toLinearMap.comp ULift.moduleEquiv.symm.toLinearMap
          isIntertwining' g := LinearMap.ext fun r ↦
            IntertwiningMap.isIntertwining _ _ f g (ULift.up r) }
      invFun f :=
        { toLinearMap := f.toLinearMap.comp ULift.moduleEquiv.toLinearMap
          isIntertwining' g := LinearMap.ext fun r ↦
            IntertwiningMap.isIntertwining _ _ f g r.down }
      left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
      right_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have : FiniteDimensional k
      (IntertwiningMap (trivial k K.toSubgroup k) (ρ.comp K.toSubgroup.subtype)) :=
    Module.Finite.equiv e
  exact Module.Finite.equiv (trivialIntertwiningMapEquivInvariants (ρ.comp K.toSubgroup.subtype))

/-- Multiplicity criterion for admissibility: over any field `k : Type u`, a smooth representation
`ρ` of a topological group `G` is admissible if and only if for every compact open subgroup `K` of
`G` and every irreducible smooth representation `τ` of `K.toSubgroup` on a `k`-vector space `W`,
the intertwining space `IntertwiningMap τ (ρ.comp K.toSubgroup.subtype)` is finite-dimensional. -/
theorem isAdmissible_iff_forall_finiteDimensional_intertwiningMap
    {k : Type u} {G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsAdmissible ↔
      ∀ (K : OpenSubgroup G), IsCompact (K : Set G) →
        ∀ (W : Type u) [AddCommGroup W] [Module k W] (τ : Representation k K.toSubgroup W),
          τ.IsSmooth → τ.IsIrreducible →
          FiniteDimensional k (IntertwiningMap τ (ρ.comp K.toSubgroup.subtype)) :=
  isAdmissible_iff_forall_finiteDimensional_intertwiningMap_ulift.{u, 0} hρ
end Criterion
end MultiplicityAdmissibility
/-! ### Domain-authentic non-vacuity witnesses -/
section NonVacuityWitnesses
/-- Coordinate `n` projection inflated to the left regular representation of `ZMod 2` on the
compact Cantor group `ℕ → Multiplicative (ZMod 2)` over `ℚ`. -/
private noncomputable def cantorCoordRep (n : ℕ) :
    Representation ℚ (ℕ → Multiplicative (ZMod 2))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := (leftRegular ℚ (Multiplicative (ZMod 2))).comp
    (Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 2)) n)

private theorem isSmooth_cantorCoordRep (n : ℕ) : (cantorCoordRep n).IsSmooth :=
  IsSmooth.comp (continuous_apply n)

/-- Non-vacuity witness for compact smooth semisimplicity beyond finite dimension: the countable
external direct sum `⨁ n : ℕ, cantorCoordRep n` over the compact Cantor group
`ℕ → Multiplicative (ZMod 2)` and `ℚ` is `[Nontrivial]`, smooth, semisimple, non-trivial, and not
finite-dimensional over `ℚ`. -/
theorem exists_nontrivial_infinite_compact_semisimple :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : Nontrivial W)
      (ρ : Representation ℚ (ℕ → Multiplicative (ZMod 2)) W),
      ρ.IsSmooth ∧ ρ.IsSemisimpleRepresentation ∧ ¬ ρ.IsTrivial ∧ ¬ FiniteDimensional ℚ W := by
  let V : ℕ → Type := fun _ ↦ MonoidAlgebra ℚ (Multiplicative (ZMod 2))
  let ρ : Representation ℚ (ℕ → Multiplicative (ZMod 2)) (⨁ n : ℕ, V n) := directSum cantorCoordRep
  have hsm : ρ.IsSmooth := isSmooth_directSum_iff.mpr isSmooth_cantorCoordRep
  refine ⟨⨁ n : ℕ, V n, inferInstance, inferInstance, ?_, ρ, hsm,
    hsm.isSemisimpleRepresentation, ?_, ?_⟩
  · refine ⟨0, DirectSum.of V 0 (MonoidAlgebra.single 1 1), fun h0 ↦ ?_⟩
    have hc := congrArg (fun x : ⨁ n : ℕ, V n ↦ (x 0).coeff 1) h0
    simp only [DirectSum.zero_apply, DirectSum.of_eq_same, MonoidAlgebra.coeff_zero,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact zero_ne_one hc
  · intro htriv
    let g : ℕ → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    have hact := ρ.isTrivial_apply g (DirectSum.of V 0 (MonoidAlgebra.single 1 1))
    have h0 : ofMulAction ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2)) (MonoidAlgebra.single 1 1) =
        MonoidAlgebra.single 1 1 := by
      simpa only [ρ, directSum_apply, DirectSum.lmap_apply, DirectSum.of_eq_same, cantorCoordRep,
        MonoidHom.comp_apply, Pi.evalMonoidHom_apply, g] using
        congrArg (fun x : ⨁ n : ℕ, V n ↦ x 0) hact
    rw [ofMulAction_single, smul_eq_mul, mul_one] at h0
    have hc := congrArg (fun z ↦ z.coeff 1) h0
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
    rw [Finsupp.single_eq_of_ne hne.symm] at hc
    exact zero_ne_one hc
  · intro hfd
    let coeffOne : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
      { toFun z := z.coeff 1, map_add' _ _ := by simp, map_smul' _ _ := by simp }
    let proj : (⨁ n : ℕ, V n) →ₗ[ℚ] (ℕ →₀ ℚ) :=
      DirectSum.toModule ℚ ℕ (ℕ →₀ ℚ) fun n ↦ (Finsupp.lsingle n).comp coeffOne
    have hsurj : Function.Surjective proj := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => exact ⟨0, map_zero proj⟩
      | add x y hx hy =>
        obtain ⟨ux, rfl⟩ := hx; obtain ⟨uy, rfl⟩ := hy; exact ⟨ux + uy, map_add proj ux uy⟩
      | single n c =>
        refine ⟨DirectSum.lof ℚ ℕ V n (MonoidAlgebra.single 1 c), ?_⟩
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, Finsupp.lsingle_apply]
        congr 1; change (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) c).coeff 1 = c; simp
    have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.of_surjective proj hsurj
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℚ))
    exact not_finite ℕ
end NonVacuityWitnesses
end Representation
