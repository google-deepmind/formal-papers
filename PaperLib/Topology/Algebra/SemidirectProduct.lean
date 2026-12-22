module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Topological Semidirect Products and Split Extensions of Topological Groups

For groups `N` and `G` equipped with topologies and a twisting homomorphism `φ : G →* MulAut N`,
this module equips `N ⋊[φ] G` (`SemidirectProduct N G φ`) with the Cartesian product topology
induced along `(x.left, x.right)`, proves point-set permanence across `N ⋊[φ] G ≃ₜ N × G`,
establishes the three-way equivalence characterizing topological group structure via joint
continuity of `(g, n) ↦ φ g n`, develops bundled continuous structural maps, the continuous
universal property, functoriality, and the topological splitting isomorphism for extensions with a
continuous homomorphic section, and constructs nontrivial positive and negative witnesses.

## Main declarations

* `SemidirectProduct.instTopologicalSpace`, `SemidirectProduct.toProd`, `SemidirectProduct.ofProd`,
  `SemidirectProduct.homeomorphProd`, `SemidirectProduct.isOpenMap_left`,
  `SemidirectProduct.isOpenMap_right`, `SemidirectProduct.surjective_left`,
  `SemidirectProduct.surjective_right`, `SemidirectProduct.continuous_iff`,
  `SemidirectProduct.nhds_eq`, `SemidirectProduct.tendsto_iff`: Cartesian product topology,
  homeomorphism `N ⋊[φ] G ≃ₜ N × G`, coordinate projections, and point-set permanence instances.
* `SemidirectProduct.ContinuousAction`, `SemidirectProduct.homeomorphOfContinuousAction`,
  `Continuous.semidirectAction`, `SemidirectProduct.instContinuousMul`,
  `SemidirectProduct.instContinuousInv`, `SemidirectProduct.instIsTopologicalGroup`,
  `SemidirectProduct.continuousAction_of_continuousMul`,
  `SemidirectProduct.continuousMul_iff_continuousAction`,
  `SemidirectProduct.isTopologicalGroup_iff_continuousAction`,
  `SemidirectProduct.continuousAction_tfae`: jointly continuous twisting actions and the three-way
  group-topology characterization.
* `SemidirectProduct.inlContinuousMonoidHom`, `SemidirectProduct.isEmbedding_inl`,
  `SemidirectProduct.isClosedEmbedding_inl`, `SemidirectProduct.inrContinuousMonoidHom`,
  `SemidirectProduct.isEmbedding_inr`, `SemidirectProduct.isClosedEmbedding_inr`,
  `SemidirectProduct.rightContinuousMonoidHom`, `SemidirectProduct.isOpenMap_rightHom`,
  `SemidirectProduct.isOpenQuotientMap_rightHom`, `SemidirectProduct.ker_rightHom_eq_range_inl`,
  `SemidirectProduct.prodContinuousMulEquiv`: structural embeddings, open quotient projection,
  exactness, and trivial-twist product isomorphism.
* `SemidirectProduct.liftContinuousMonoidHom`, `SemidirectProduct.continuousMonoidHom_ext`,
  `SemidirectProduct.liftContinuousMonoidHomEquiv`, `SemidirectProduct.mapContinuousMonoidHom`,
  `SemidirectProduct.congrContinuousMulEquiv`: continuous universal property, functoriality, and
  congruence.
* `SemidirectProduct.splitExtensionAction`,
  `SemidirectProduct.continuousAction_splitExtensionAction`,
  `SemidirectProduct.splitExtensionContinuousMulEquiv`: topological splitting theorem.
* `SemidirectProduct.dihedralFlipAction`, `SemidirectProduct.exists_mul_ne_comm_dihedralFlipAction`,
  `SemidirectProduct.IndiscreteZMod2`, `SemidirectProduct.indiscreteFlipAction`,
  `SemidirectProduct.not_continuousAction_indiscreteFlipAction`,
  `SemidirectProduct.not_continuousMul_indiscreteFlipAction`: nontrivial witnesses.
-/

public section

open Filter Topology

namespace SemidirectProduct

/-! ### 1. Product Topology, Underlying Cartesian Homeomorphism, and Point-Set Permanence -/

section AlgebraicMaps

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- Underlying coordinate map `N ⋊[φ] G → N × G` sending `x` to `(x.left, x.right)`. -/
def toProd (x : N ⋊[φ] G) : N × G := (x.left, x.right)

theorem toProd_def (x : N ⋊[φ] G) : toProd x = (x.left, x.right) := by rfl

@[simp, grind =] theorem toProd_fst (x : N ⋊[φ] G) : (toProd x).1 = x.left := by rfl

@[simp, grind =] theorem toProd_snd (x : N ⋊[φ] G) : (toProd x).2 = x.right := by rfl

@[grind =] theorem toProd_mk (n : N) (g : G) : toProd (⟨n, g⟩ : N ⋊[φ] G) = (n, g) := by rfl

/-- Inverse coordinate map `N × G → N ⋊[φ] G` sending `p` to `⟨p.1, p.2⟩`. -/
def ofProd (p : N × G) : N ⋊[φ] G := ⟨p.1, p.2⟩

theorem ofProd_def (p : N × G) : (ofProd p : N ⋊[φ] G) = ⟨p.1, p.2⟩ := by rfl

@[simp, grind =] theorem left_ofProd (p : N × G) : (ofProd p : N ⋊[φ] G).left = p.1 := by rfl

@[simp, grind =] theorem right_ofProd (p : N × G) : (ofProd p : N ⋊[φ] G).right = p.2 := by rfl

@[simp, grind =] theorem ofProd_toProd (x : N ⋊[φ] G) : ofProd (toProd x) = x := by rfl

@[simp, grind =] theorem toProd_ofProd (p : N × G) : toProd (ofProd p : N ⋊[φ] G) = p := by rfl

/-- The underlying function of `SemidirectProduct.equivProd` is `toProd`. -/
theorem coe_equivProd : ⇑(equivProd : N ⋊[φ] G ≃ N × G) = toProd := by rfl

/-- The underlying function of `SemidirectProduct.equivProd.symm` is `ofProd`. -/
theorem coe_equivProd_symm : ⇑(equivProd : N ⋊[φ] G ≃ N × G).symm = ofProd := by rfl

/-- The normal-factor coordinate projection `SemidirectProduct.left` is surjective. -/
theorem surjective_left : Function.Surjective (SemidirectProduct.left : N ⋊[φ] G → N) :=
  fun n ↦ ⟨⟨n, 1⟩, rfl⟩

/-- The quotient-factor coordinate projection `SemidirectProduct.right` is surjective. -/
theorem surjective_right : Function.Surjective (SemidirectProduct.right : N ⋊[φ] G → G) :=
  rightHom_surjective

/-- Exactness at the middle term: `ker rightHom = range inl`. -/
theorem ker_rightHom_eq_range_inl : (rightHom : N ⋊[φ] G →* G).ker = (inl : N →* N ⋊[φ] G).range :=
  range_inl_eq_ker_rightHom.symm

end AlgebraicMaps

section ProductTopology

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

/-- The canonical topology on `N ⋊[φ] G` induced from the Cartesian product topology on `N × G`
along `(x.left, x.right)`. -/
instance instTopologicalSpace : TopologicalSpace (N ⋊[φ] G) :=
  TopologicalSpace.induced (fun x : N ⋊[φ] G ↦ (x.left, x.right)) instTopologicalSpaceProd

/-- The coordinate map `toProd : N ⋊[φ] G → N × G` induces the semidirect product topology. -/
theorem isInducing_toProd : Topology.IsInducing (toProd : N ⋊[φ] G → N × G) := ⟨rfl⟩

/-- The coordinate map `toProd : N ⋊[φ] G → N × G` is a topological embedding. -/
theorem isEmbedding_toProd : Topology.IsEmbedding (toProd : N ⋊[φ] G → N × G) :=
  ⟨isInducing_toProd, equivProd.injective⟩

/-- Canonical homeomorphism `N ⋊[φ] G ≃ₜ N × G` with the Cartesian product space. -/
def homeomorphProd : N ⋊[φ] G ≃ₜ N × G := equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

theorem homeomorphProd_def :
    (homeomorphProd : N ⋊[φ] G ≃ₜ N × G) = equivProd.toHomeomorphOfIsInducing ⟨rfl⟩ := by rfl

@[simp, grind =]
theorem homeomorphProd_apply (x : N ⋊[φ] G) : homeomorphProd x = (x.left, x.right) := by rfl

@[simp, grind =] theorem homeomorphProd_symm_apply (p : N × G) :
    (homeomorphProd (φ := φ)).symm p = ⟨p.1, p.2⟩ := by rfl

/-- The left coordinate of `homeomorphProd.symm p` is `p.1`. -/
@[grind =] theorem left_homeomorphProd_symm (p : N × G) :
    ((homeomorphProd (φ := φ)).symm p).left = p.1 := by rfl

/-- The right coordinate of `homeomorphProd.symm p` is `p.2`. -/
@[grind =] theorem right_homeomorphProd_symm (p : N × G) :
    ((homeomorphProd (φ := φ)).symm p).right = p.2 := by rfl

@[simp] theorem homeomorphProd_toEquiv :
    (homeomorphProd : N ⋊[φ] G ≃ₜ N × G).toEquiv = equivProd := by rfl

/-- Continuity of `toProd : N ⋊[φ] G → N × G`. -/
@[continuity, fun_prop] theorem continuous_toProd : Continuous (toProd : N ⋊[φ] G → N × G) :=
  isInducing_toProd.continuous

/-- Continuity of `ofProd : N × G → N ⋊[φ] G`. -/
@[continuity, fun_prop] theorem continuous_ofProd : Continuous (ofProd : N × G → N ⋊[φ] G) := by
  rw [← coe_equivProd_symm, ← homeomorphProd_toEquiv]
  exact homeomorphProd.symm.continuous

/-- Continuity of the normal-factor projection `SemidirectProduct.left`. -/
@[continuity, fun_prop]
theorem continuous_left : Continuous (SemidirectProduct.left : N ⋊[φ] G → N) :=
  continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the quotient-factor projection `SemidirectProduct.right`. -/
@[continuity, fun_prop]
theorem continuous_right : Continuous (SemidirectProduct.right : N ⋊[φ] G → G) :=
  continuous_snd.comp homeomorphProd.continuous

/-- A map into `N ⋊[φ] G` is continuous if and only if both coordinate projections are
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → N ⋊[φ] G} :
    Continuous f ↔ Continuous (fun x ↦ (f x).left) ∧ Continuous (fun x ↦ (f x).right) :=
  isInducing_toProd.continuous_iff.trans continuous_prodMk

/-- Assembling `⟨fn x, fg x⟩ : N ⋊[φ] G` from continuous components is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {fn : X → N} {fg : X → G}
    (hfn : Continuous fn) (hfg : Continuous fg) :
    Continuous (fun x ↦ (⟨fn x, fg x⟩ : N ⋊[φ] G)) :=
  continuous_iff.mpr ⟨hfn, hfg⟩

/-- Neighborhood filter decomposition in the semidirect product topology. -/
theorem nhds_eq (x : N ⋊[φ] G) :
    𝓝 x = comap SemidirectProduct.left (𝓝 x.left) ⊓ comap SemidirectProduct.right (𝓝 x.right) := by
  rw [isInducing_toProd.nhds_eq_comap, nhds_prod_eq, comap_prod]; rfl

/-- Filter convergence into `N ⋊[φ] G` is equivalent to convergence of both coordinates. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → N ⋊[φ] G} {x : N ⋊[φ] G} :
    Tendsto f l (𝓝 x) ↔
      Tendsto (fun a ↦ (f a).left) l (𝓝 x.left) ∧
        Tendsto (fun a ↦ (f a).right) l (𝓝 x.right) := by
  rw [nhds_eq, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff]; rfl

/-- The left coordinate projection `SemidirectProduct.left : N ⋊[φ] G → N` is an open map. -/
theorem isOpenMap_left : IsOpenMap (SemidirectProduct.left : N ⋊[φ] G → N) :=
  isOpenMap_fst.comp homeomorphProd.isOpenMap

/-- The right coordinate projection `SemidirectProduct.right : N ⋊[φ] G → G` is an open map. -/
theorem isOpenMap_right : IsOpenMap (SemidirectProduct.right : N ⋊[φ] G → G) :=
  isOpenMap_snd.comp homeomorphProd.isOpenMap

/-- `N ⋊[φ] G` inherits `T₀` separation from `N` and `G`. -/
instance instT0Space [T0Space N] [T0Space G] : T0Space (N ⋊[φ] G) := homeomorphProd.symm.t0Space

/-- `N ⋊[φ] G` inherits `T₁` separation from `N` and `G`. -/
instance instT1Space [T1Space N] [T1Space G] : T1Space (N ⋊[φ] G) := homeomorphProd.symm.t1Space

/-- `N ⋊[φ] G` inherits Hausdorffness (`T₂`) from `N` and `G`. -/
instance instT2Space [T2Space N] [T2Space G] : T2Space (N ⋊[φ] G) := homeomorphProd.symm.t2Space

/-- `N ⋊[φ] G` inherits regularity from `N` and `G`. -/
instance instRegularSpace [RegularSpace N] [RegularSpace G] : RegularSpace (N ⋊[φ] G) :=
  isInducing_toProd.regularSpace

/-- `N ⋊[φ] G` inherits `T₃` separation from `N` and `G`. -/
instance instT3Space [T3Space N] [T3Space G] : T3Space (N ⋊[φ] G) := homeomorphProd.symm.t3Space

/-- `N ⋊[φ] G` is compact whenever both `N` and `G` are compact. -/
instance instCompactSpace [CompactSpace N] [CompactSpace G] : CompactSpace (N ⋊[φ] G) :=
  homeomorphProd.symm.compactSpace

/-- `N ⋊[φ] G` is locally compact whenever both `N` and `G` are locally compact. -/
instance instLocallyCompactSpace [LocallyCompactSpace N] [LocallyCompactSpace G] :
    LocallyCompactSpace (N ⋊[φ] G) :=
  homeomorphProd.locallyCompactSpace_iff.mpr inferInstance

/-- `N ⋊[φ] G` is preconnected whenever both `N` and `G` are preconnected. -/
instance instPreconnectedSpace [PreconnectedSpace N] [PreconnectedSpace G] :
    PreconnectedSpace (N ⋊[φ] G) :=
  ⟨by
    rw [← homeomorphProd.symm.surjective.range_eq, ← Set.image_univ]
    exact isPreconnected_univ.image _ homeomorphProd.symm.continuous.continuousOn⟩

/-- `N ⋊[φ] G` is connected whenever both `N` and `G` are connected. -/
instance instConnectedSpace [ConnectedSpace N] [ConnectedSpace G] : ConnectedSpace (N ⋊[φ] G) :=
  homeomorphProd.connectedSpace_iff.mpr inferInstance

/-- `N ⋊[φ] G` carries the discrete topology whenever both `N` and `G` are discrete. -/
instance instDiscreteTopology [DiscreteTopology N] [DiscreteTopology G] :
    DiscreteTopology (N ⋊[φ] G) :=
  homeomorphProd.symm.discreteTopology

/-- `N ⋊[φ] G` is second-countable whenever both `N` and `G` are second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology N] [SecondCountableTopology G] :
    SecondCountableTopology (N ⋊[φ] G) :=
  isEmbedding_toProd.secondCountableTopology

end ProductTopology

/-! ### 2. Jointly Continuous Twisting Action and Topological Group Criterion -/

/-- A twisting homomorphism `φ : G →* MulAut N` between groups equipped with topologies is a
**jointly continuous twisting action** if `(g, n) ↦ φ g n` is continuous on `G × N`. -/
@[mk_iff]
class ContinuousAction {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
    (φ : G →* MulAut N) : Prop where
  /-- Joint continuity of `(g, n) ↦ φ g n` on `G × N`. -/
  continuous_apply : Continuous fun p : G × N ↦ φ p.1 p.2

attribute [grind =] continuousAction_iff

section ContinuousActionAPI

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

/-- Under `ContinuousAction φ`, each automorphism `φ g : N → N` is continuous. -/
@[continuity, fun_prop]
theorem ContinuousAction.continuous_mulAut [ContinuousAction φ] (g : G) : Continuous (φ g) :=
  ContinuousAction.continuous_apply.comp (continuous_const.prodMk continuous_id)

/-- Under `ContinuousAction φ`, each `φ g` upgrades to a self-homeomorphism `N ≃ₜ N`. -/
def homeomorphOfContinuousAction (φ : G →* MulAut N) [ContinuousAction φ] (g : G) : N ≃ₜ N where
  toEquiv := (φ g).toEquiv
  continuous_toFun := ContinuousAction.continuous_mulAut g
  continuous_invFun := by
    have hinv : (φ g).toEquiv.symm = ⇑(φ g⁻¹) := by ext n; simp
    rw [Equiv.invFun_as_coe, hinv]
    exact ContinuousAction.continuous_mulAut g⁻¹

theorem homeomorphOfContinuousAction_def (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (homeomorphOfContinuousAction φ g).toEquiv = (φ g).toEquiv := by rfl

@[simp, grind =] theorem homeomorphOfContinuousAction_apply (φ : G →* MulAut N)
    [ContinuousAction φ] (g : G) (n : N) : homeomorphOfContinuousAction φ g n = φ g n := by rfl

@[simp, grind =] theorem homeomorphOfContinuousAction_symm_apply (φ : G →* MulAut N)
    [ContinuousAction φ] (g : G) (n : N) : (homeomorphOfContinuousAction φ g).symm n = φ g⁻¹ n := by
  change (φ g)⁻¹ n = φ g⁻¹ n; rw [map_inv]

/-- Composing a jointly continuous twisting action with two continuous maps is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.semidirectAction [ContinuousAction φ] {X : Type*} [TopologicalSpace X]
    {fg : X → G} {fn : X → N} (hg : Continuous fg) (hn : Continuous fn) :
    Continuous fun x ↦ φ (fg x) (fn x) :=
  ContinuousAction.continuous_apply.comp (hg.prodMk hn)

/-- The trivial homomorphism `1 : G →* MulAut N` is always a jointly continuous twisting action. -/
instance instContinuousActionOne : ContinuousAction (1 : G →* MulAut N) where
  continuous_apply := continuous_snd

/-- Any twisting homomorphism between discrete groups is jointly continuous. -/
instance instContinuousActionOfDiscrete [DiscreteTopology G] [DiscreteTopology N] :
    ContinuousAction φ where
  continuous_apply := continuous_of_discreteTopology

/-- Multiplication on `N ⋊[φ] G` is jointly continuous when `N` and `G` have continuous
multiplication and `φ` is a jointly continuous twisting action. -/
instance instContinuousMul [ContinuousMul N] [ContinuousMul G] [ContinuousAction φ] :
    ContinuousMul (N ⋊[φ] G) :=
  ⟨continuous_iff.mpr
    ⟨(continuous_left.comp continuous_fst).mul
      ((continuous_right.comp continuous_fst).semidirectAction
        (continuous_left.comp continuous_snd)),
      (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)⟩⟩

/-- Inversion on `N ⋊[φ] G` is continuous when `N` and `G` have continuous inversion and `φ` is a
jointly continuous twisting action. -/
instance instContinuousInv [ContinuousInv N] [ContinuousInv G] [ContinuousAction φ] :
    ContinuousInv (N ⋊[φ] G) :=
  ⟨continuous_iff.mpr
    ⟨continuous_right.inv.semidirectAction continuous_left.inv, continuous_right.inv⟩⟩

/-- If `N` and `G` are topological groups and `φ` is a jointly continuous twisting action, then
`N ⋊[φ] G` is a topological group. -/
instance instIsTopologicalGroup [IsTopologicalGroup N] [IsTopologicalGroup G]
    [ContinuousAction φ] : IsTopologicalGroup (N ⋊[φ] G) where

end ContinuousActionAPI

/-! ### 3. Structural Embeddings, Open Quotient Projection, and Trivial-Twist Product -/

section StructuralMaps

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

/-- Bundled continuous group homomorphism `inl : N →ₜ* N ⋊[φ] G` sending `n ↦ ⟨n, 1⟩`. -/
def inlContinuousMonoidHom : N →ₜ* N ⋊[φ] G where
  toMonoidHom := inl
  continuous_toFun := continuous_mk continuous_id continuous_const

theorem inlContinuousMonoidHom_def : (inlContinuousMonoidHom : N →ₜ* N ⋊[φ] G) =
      ⟨inl, continuous_mk continuous_id continuous_const⟩ := by rfl

@[simp, grind =] theorem inlContinuousMonoidHom_apply (n : N) :
    (inlContinuousMonoidHom n : N ⋊[φ] G) = inl n := by rfl

@[simp, grind =] theorem inlContinuousMonoidHom_toMonoidHom :
    ((inlContinuousMonoidHom : N →ₜ* N ⋊[φ] G) : N →* N ⋊[φ] G) = inl := by rfl

/-- Continuity of the normal-factor inclusion `inl : N → N ⋊[φ] G`. -/
@[continuity, fun_prop]
theorem continuous_inl : Continuous (inl : N → N ⋊[φ] G) := inlContinuousMonoidHom.continuous

/-- The normal-factor inclusion `inl : N → N ⋊[φ] G` is a topological embedding. -/
theorem isEmbedding_inl : Topology.IsEmbedding (inl : N → N ⋊[φ] G) :=
  Function.LeftInverse.isEmbedding left_inl continuous_left continuous_inl

/-- When `G` is a `T₁` space, `inl : N → N ⋊[φ] G` is a closed topological embedding. -/
theorem isClosedEmbedding_inl [T1Space G] : Topology.IsClosedEmbedding (inl : N → N ⋊[φ] G) := by
  refine ⟨isEmbedding_inl, ?_⟩
  have hrange : Set.range (inl : N → N ⋊[φ] G) = SemidirectProduct.right ⁻¹' ({1} : Set G) := by
    ext x; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨n, rfl⟩; rfl, fun hx ↦ ⟨x.left, by ext <;> simp [hx]⟩⟩
  rw [hrange]; exact isClosed_singleton.preimage continuous_right

/-- Bundled continuous group homomorphism `inr : G →ₜ* N ⋊[φ] G` sending `g ↦ ⟨1, g⟩`. -/
def inrContinuousMonoidHom : G →ₜ* N ⋊[φ] G where
  toMonoidHom := inr
  continuous_toFun := continuous_mk continuous_const continuous_id

theorem inrContinuousMonoidHom_def : (inrContinuousMonoidHom : G →ₜ* N ⋊[φ] G) =
      ⟨inr, continuous_mk continuous_const continuous_id⟩ := by rfl

@[simp, grind =] theorem inrContinuousMonoidHom_apply (g : G) :
    (inrContinuousMonoidHom g : N ⋊[φ] G) = inr g := by rfl

@[simp, grind =] theorem inrContinuousMonoidHom_toMonoidHom :
    ((inrContinuousMonoidHom : G →ₜ* N ⋊[φ] G) : G →* N ⋊[φ] G) = inr := by rfl

/-- Continuity of the quotient-factor section `inr : G → N ⋊[φ] G`. -/
@[continuity, fun_prop]
theorem continuous_inr : Continuous (inr : G → N ⋊[φ] G) := inrContinuousMonoidHom.continuous

/-- The quotient-factor section `inr : G → N ⋊[φ] G` is a topological embedding. -/
theorem isEmbedding_inr : Topology.IsEmbedding (inr : G → N ⋊[φ] G) :=
  Function.LeftInverse.isEmbedding right_inr continuous_right continuous_inr

/-- When `N` is a `T₁` space, `inr : G → N ⋊[φ] G` is a closed topological embedding. -/
theorem isClosedEmbedding_inr [T1Space N] : Topology.IsClosedEmbedding (inr : G → N ⋊[φ] G) := by
  refine ⟨isEmbedding_inr, ?_⟩
  have hrange : Set.range (inr : G → N ⋊[φ] G) = SemidirectProduct.left ⁻¹' ({1} : Set N) := by
    ext x; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨g, rfl⟩; rfl, fun hx ↦ ⟨x.right, by ext <;> simp [hx]⟩⟩
  rw [hrange]; exact isClosed_singleton.preimage continuous_left

/-- Bundled continuous quotient homomorphism `rightHom : (N ⋊[φ] G) →ₜ* G` sending `x ↦ x.right`. -/
def rightContinuousMonoidHom : (N ⋊[φ] G) →ₜ* G where
  toMonoidHom := rightHom
  continuous_toFun := continuous_right

theorem rightContinuousMonoidHom_def :
    (rightContinuousMonoidHom : (N ⋊[φ] G) →ₜ* G) = ⟨rightHom, continuous_right⟩ := by rfl

@[simp, grind =] theorem rightContinuousMonoidHom_apply (x : N ⋊[φ] G) :
    rightContinuousMonoidHom x = x.right := by rfl

@[simp, grind =] theorem rightContinuousMonoidHom_toMonoidHom :
    ((rightContinuousMonoidHom : (N ⋊[φ] G) →ₜ* G) : (N ⋊[φ] G) →* G) = rightHom := by rfl

/-- The right-factor group homomorphism `rightHom : N ⋊[φ] G →* G` is an open map. -/
theorem isOpenMap_rightHom : IsOpenMap (rightHom : N ⋊[φ] G → G) := isOpenMap_right

/-- The right-factor group homomorphism `rightHom : N ⋊[φ] G →* G` is an open quotient map. -/
theorem isOpenQuotientMap_rightHom : IsOpenQuotientMap (rightHom : N ⋊[φ] G → G) :=
  ⟨rightHom_surjective, continuous_right, isOpenMap_rightHom⟩

/-- `inrContinuousMonoidHom` is a continuous homomorphic right inverse to
`rightContinuousMonoidHom`. -/
@[simp] theorem rightContinuousMonoidHom_comp_inrContinuousMonoidHom :
    (rightContinuousMonoidHom : (N ⋊[φ] G) →ₜ* G).comp inrContinuousMonoidHom =
      ContinuousMonoidHom.id G := by ext g; simp

/-- Composing `rightContinuousMonoidHom` with `inlContinuousMonoidHom` yields the trivial
homomorphism. -/
@[simp] theorem rightContinuousMonoidHom_comp_inlContinuousMonoidHom :
    (rightContinuousMonoidHom : (N ⋊[φ] G) →ₜ* G).comp inlContinuousMonoidHom = 1 := by
  ext n; simp

/-- Topological group isomorphism `(N ⋊[1] G) ≃ₜ* N × G` for the trivial twisting homomorphism. -/
def prodContinuousMulEquiv : (N ⋊[(1 : G →* MulAut N)] G) ≃ₜ* N × G where
  toMulEquiv := mulEquivProd
  continuous_toFun := homeomorphProd.continuous
  continuous_invFun := homeomorphProd.symm.continuous

theorem prodContinuousMulEquiv_def :
    (prodContinuousMulEquiv : (N ⋊[(1 : G →* MulAut N)] G) ≃ₜ* N × G).toMulEquiv =
      mulEquivProd := by rfl

@[simp, grind =] theorem prodContinuousMulEquiv_apply (x : N ⋊[(1 : G →* MulAut N)] G) :
    prodContinuousMulEquiv x = (x.left, x.right) := by rfl

@[simp, grind =] theorem prodContinuousMulEquiv_symm_apply (p : N × G) :
    (prodContinuousMulEquiv : (N ⋊[(1 : G →* MulAut N)] G) ≃ₜ* N × G).symm p = ⟨p.1, p.2⟩ := by rfl

end StructuralMaps

section GroupCriterion

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

/-- Conversely, if `G` has continuous inversion and multiplication on `N ⋊[φ] G` is jointly
continuous, then `φ` is a jointly continuous twisting action because
`(inr g * inl n * inr g⁻¹).left = φ g n`. -/
theorem continuousAction_of_continuousMul [ContinuousInv G] [ContinuousMul (N ⋊[φ] G)] :
    ContinuousAction φ where
  continuous_apply := by
    have hconj : (fun p : G × N ↦ φ p.1 p.2) =
        fun p : G × N ↦ ((inr p.1 : N ⋊[φ] G) * inl p.2 * inr p.1⁻¹).left := by ext p; simp
    rw [hconj]
    exact continuous_left.comp
      (((continuous_inr.comp continuous_fst).mul (continuous_inl.comp continuous_snd)).mul
        (continuous_inr.comp continuous_fst.inv))

/-- For groups with continuous multiplication on `N` and topological group structure on `G`,
multiplication on `N ⋊[φ] G` is jointly continuous if and only if `φ` is a jointly continuous
twisting action. -/
theorem continuousMul_iff_continuousAction [ContinuousMul N] [IsTopologicalGroup G] :
    ContinuousMul (N ⋊[φ] G) ↔ ContinuousAction φ :=
  ⟨fun h ↦ @continuousAction_of_continuousMul N G _ _ _ _ φ _ h,
    fun h ↦ @instContinuousMul N G _ _ _ _ φ _ _ h⟩

/-- For topological groups `N` and `G`, `N ⋊[φ] G` is a topological group under the product
topology if and only if `φ` is a jointly continuous twisting action. -/
theorem isTopologicalGroup_iff_continuousAction [IsTopologicalGroup N] [IsTopologicalGroup G] :
    IsTopologicalGroup (N ⋊[φ] G) ↔ ContinuousAction φ :=
  ⟨fun h ↦
      have : ContinuousMul (N ⋊[φ] G) := h.toContinuousMul
      continuousAction_of_continuousMul,
    fun h ↦ @instIsTopologicalGroup N G _ _ _ _ φ _ _ h⟩

/-- Three-way characterization of topological semidirect products: joint continuity of `φ`, joint
continuity of multiplication on `N ⋊[φ] G`, and the topological group axioms on `N ⋊[φ] G` are
equivalent. -/
theorem continuousAction_tfae [IsTopologicalGroup N] [IsTopologicalGroup G] (φ : G →* MulAut N) :
    List.TFAE [ContinuousAction φ, ContinuousMul (N ⋊[φ] G), IsTopologicalGroup (N ⋊[φ] G)] := by
  refine List.tfae_cons_cons.mpr ⟨continuousMul_iff_continuousAction.symm, ?_⟩
  refine List.tfae_cons_cons.mpr ⟨?_, List.tfae_singleton _⟩
  exact continuousMul_iff_continuousAction.trans isTopologicalGroup_iff_continuousAction.symm

end GroupCriterion

/-! ### 4. Continuous Universal Property and Equivariant Functoriality -/

section HomExt

variable {N G H : Type*} [Group N] [Group G] [Group H]
  [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace H] {φ : G →* MulAut N}

/-- Two continuous group homomorphisms out of `N ⋊[φ] G` coincide whenever they agree on `inl` and
`inr`. -/
theorem continuousMonoidHom_ext {F₁ F₂ : (N ⋊[φ] G) →ₜ* H}
    (hl : F₁.comp inlContinuousMonoidHom = F₂.comp inlContinuousMonoidHom)
    (hr : F₁.comp inrContinuousMonoidHom = F₂.comp inrContinuousMonoidHom) : F₁ = F₂ := by
  apply ContinuousMonoidHom.toMonoidHom_injective
  exact hom_ext (DFunLike.ext _ _ fun n ↦ DFunLike.congr_fun hl n)
    (DFunLike.ext _ _ fun g ↦ DFunLike.congr_fun hr g)

end HomExt

section Lift

variable {N G H : Type*} [Group N] [Group G] [Group H]
  [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace H] [ContinuousMul H]
  {φ : G →* MulAut N} (fn : N →ₜ* H) (fg : G →ₜ* H)
  (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹)

/-- Continuous universal lift `(N ⋊[φ] G) →ₜ* H` from covariant continuous homomorphisms
`fn : N →ₜ* H` and `fg : G →ₜ* H` satisfying `fn (φ g n) = fg g * fn n * (fg g)⁻¹`, sending
`x ↦ fn x.left * fg x.right`. -/
def liftContinuousMonoidHom : (N ⋊[φ] G) →ₜ* H where
  toMonoidHom := lift fn.toMonoidHom fg.toMonoidHom fun g ↦ by ext n; exact h g n
  continuous_toFun := (fn.continuous.comp continuous_left).mul (fg.continuous.comp continuous_right)

theorem liftContinuousMonoidHom_def :
    (liftContinuousMonoidHom fn fg h).toMonoidHom =
      lift fn.toMonoidHom fg.toMonoidHom (fun g ↦ by ext n; exact h g n) := by rfl

@[simp, grind =] theorem liftContinuousMonoidHom_apply (x : N ⋊[φ] G) :
    liftContinuousMonoidHom fn fg h x = fn x.left * fg x.right := by rfl

/-- On the normal factor `inl n`, `liftContinuousMonoidHom fn fg h` agrees with `fn n`. -/
@[grind =] theorem liftContinuousMonoidHom_inl (n : N) :
    liftContinuousMonoidHom fn fg h (inl n) = fn n := by simp [liftContinuousMonoidHom_apply]

/-- On the quotient factor `inr g`, `liftContinuousMonoidHom fn fg h` agrees with `fg g`. -/
@[grind =] theorem liftContinuousMonoidHom_inr (g : G) :
    liftContinuousMonoidHom fn fg h (inr g) = fg g := by simp [liftContinuousMonoidHom_apply]

@[simp] theorem liftContinuousMonoidHom_comp_inl :
    (liftContinuousMonoidHom fn fg h).comp inlContinuousMonoidHom = fn := by ext n; simp

@[simp] theorem liftContinuousMonoidHom_comp_inr :
    (liftContinuousMonoidHom fn fg h).comp inrContinuousMonoidHom = fg := by ext g; simp

end Lift

section LiftEquiv

variable {N G H : Type*} [Group N] [Group G] [Group H]
  [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace H] [ContinuousMul H]
  {φ : G →* MulAut N}

/-- Universal property equivalence identifying covariant pairs `(fn, fg)` of continuous group
homomorphisms into `H` with continuous group homomorphisms `(N ⋊[φ] G) →ₜ* H`. -/
def liftContinuousMonoidHomEquiv :
    { p : (N →ₜ* H) × (G →ₜ* H) // ∀ g n, p.1 (φ g n) = p.2 g * p.1 n * (p.2 g)⁻¹ } ≃
      ((N ⋊[φ] G) →ₜ* H) where
  toFun p := liftContinuousMonoidHom p.val.1 p.val.2 p.property
  invFun F :=
    ⟨(F.comp inlContinuousMonoidHom, F.comp inrContinuousMonoidHom), fun g n ↦ by simp [inl_aut]⟩
  left_inv p := by ext x <;> simp
  right_inv F := continuousMonoidHom_ext (by simp) (by simp)

@[simp] theorem liftContinuousMonoidHomEquiv_apply
    (p : { p : (N →ₜ* H) × (G →ₜ* H) // ∀ g n, p.1 (φ g n) = p.2 g * p.1 n * (p.2 g)⁻¹ })
    (x : N ⋊[φ] G) : liftContinuousMonoidHomEquiv p x = p.val.1 x.left * p.val.2 x.right := by rfl

@[simp] theorem liftContinuousMonoidHomEquiv_symm_fst (F : (N ⋊[φ] G) →ₜ* H) :
    (liftContinuousMonoidHomEquiv.symm F).val.1 = F.comp inlContinuousMonoidHom := by rfl

@[simp] theorem liftContinuousMonoidHomEquiv_symm_snd (F : (N ⋊[φ] G) →ₜ* H) :
    (liftContinuousMonoidHomEquiv.symm F).val.2 = F.comp inrContinuousMonoidHom := by rfl

end LiftEquiv

section MapAndCongr

variable {N₁ G₁ N₂ G₂ N₃ G₃ : Type*}
  [Group N₁] [Group G₁] [Group N₂] [Group G₂] [Group N₃] [Group G₃]
  [TopologicalSpace N₁] [TopologicalSpace G₁]
  [TopologicalSpace N₂] [TopologicalSpace G₂]
  [TopologicalSpace N₃] [TopologicalSpace G₃]
  {φ₁ : G₁ →* MulAut N₁} {φ₂ : G₂ →* MulAut N₂} {φ₃ : G₃ →* MulAut N₃}

/-- Equivariant functoriality of topological semidirect products: continuous group homomorphisms
`fn : N₁ →ₜ* N₂` and `fg : G₁ →ₜ* G₂` intertwining `φ₁` and `φ₂` induce a continuous group
homomorphism `(N₁ ⋊[φ₁] G₁) →ₜ* (N₂ ⋊[φ₂] G₂)`. -/
def mapContinuousMonoidHom (fn : N₁ →ₜ* N₂) (fg : G₁ →ₜ* G₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) : (N₁ ⋊[φ₁] G₁) →ₜ* (N₂ ⋊[φ₂] G₂) where
  toMonoidHom := map fn.toMonoidHom fg.toMonoidHom fun g ↦ by ext n; exact h g n
  continuous_toFun :=
    continuous_mk (fn.continuous.comp continuous_left) (fg.continuous.comp continuous_right)

theorem mapContinuousMonoidHom_def (fn : N₁ →ₜ* N₂) (fg : G₁ →ₜ* G₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) :
    (mapContinuousMonoidHom fn fg h).toMonoidHom =
      map fn.toMonoidHom fg.toMonoidHom (fun g ↦ by ext n; exact h g n) := by rfl

@[simp, grind =] theorem mapContinuousMonoidHom_apply (fn : N₁ →ₜ* N₂) (fg : G₁ →ₜ* G₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) (x : N₁ ⋊[φ₁] G₁) :
    mapContinuousMonoidHom fn fg h x = ⟨fn x.left, fg x.right⟩ := by rfl

@[simp] theorem mapContinuousMonoidHom_id :
    mapContinuousMonoidHom (ContinuousMonoidHom.id N₁) (ContinuousMonoidHom.id G₁)
      (φ₁ := φ₁) (φ₂ := φ₁) (fun _ _ ↦ rfl) = ContinuousMonoidHom.id (N₁ ⋊[φ₁] G₁) := by
  ext x <;> rfl

@[simp] theorem mapContinuousMonoidHom_comp
    (fn₂ : N₂ →ₜ* N₃) (fg₂ : G₂ →ₜ* G₃) (h₂ : ∀ g n, fn₂ (φ₂ g n) = φ₃ (fg₂ g) (fn₂ n))
    (fn₁ : N₁ →ₜ* N₂) (fg₁ : G₁ →ₜ* G₂) (h₁ : ∀ g n, fn₁ (φ₁ g n) = φ₂ (fg₁ g) (fn₁ n)) :
    (mapContinuousMonoidHom fn₂ fg₂ h₂).comp (mapContinuousMonoidHom fn₁ fg₁ h₁) =
      mapContinuousMonoidHom (fn₂.comp fn₁) (fg₂.comp fg₁)
        (fun g n ↦ by simp [h₁ g n, h₂ (fg₁ g) (fn₁ n)]) := by ext x <;> simp

/-- Topological group isomorphism `(N₁ ⋊[φ₁] G₁) ≃ₜ* (N₂ ⋊[φ₂] G₂)` induced by equivariant
topological group isomorphisms `en : N₁ ≃ₜ* N₂` and `eg : G₁ ≃ₜ* G₂`. -/
def congrContinuousMulEquiv (en : N₁ ≃ₜ* N₂) (eg : G₁ ≃ₜ* G₂)
    (h : ∀ g n, en (φ₁ g n) = φ₂ (eg g) (en n)) : (N₁ ⋊[φ₁] G₁) ≃ₜ* (N₂ ⋊[φ₂] G₂) where
  toMulEquiv := congr en.toMulEquiv eg.toMulEquiv fun g ↦ by ext n; exact h g n
  continuous_toFun :=
    continuous_mk (en.continuous.comp continuous_left) (eg.continuous.comp continuous_right)
  continuous_invFun :=
    continuous_mk (en.symm.continuous.comp continuous_left)
      (eg.symm.continuous.comp continuous_right)

theorem congrContinuousMulEquiv_def (en : N₁ ≃ₜ* N₂) (eg : G₁ ≃ₜ* G₂)
    (h : ∀ g n, en (φ₁ g n) = φ₂ (eg g) (en n)) :
    (congrContinuousMulEquiv en eg h).toMulEquiv =
      congr en.toMulEquiv eg.toMulEquiv (fun g ↦ by ext n; exact h g n) := by rfl

@[simp, grind =] theorem congrContinuousMulEquiv_apply (en : N₁ ≃ₜ* N₂) (eg : G₁ ≃ₜ* G₂)
    (h : ∀ g n, en (φ₁ g n) = φ₂ (eg g) (en n)) (x : N₁ ⋊[φ₁] G₁) :
    congrContinuousMulEquiv en eg h x = ⟨en x.left, eg x.right⟩ := by rfl

@[simp, grind =] theorem congrContinuousMulEquiv_symm_apply (en : N₁ ≃ₜ* N₂) (eg : G₁ ≃ₜ* G₂)
    (h : ∀ g n, en (φ₁ g n) = φ₂ (eg g) (en n)) (y : N₂ ⋊[φ₂] G₂) :
    (congrContinuousMulEquiv en eg h).symm y = ⟨en.symm y.left, eg.symm y.right⟩ := by rfl

end MapAndCongr


/-! ### 5. Topological Splitting Theorem for Group Extensions -/

section SplittingRange

variable {N E G : Type*} [Group N] [Group E] [Group G]
  [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace G]
  (i : N →ₜ* E) (p : E →ₜ* G) (s : G →ₜ* E)

/-- In an exact sequence `1 → N →[i] E →[p] G → 1` split by `s` with `p (s g) = g`, conjugating
`i n` by `s g` remains in the image of `i`. -/
theorem conj_mem_range_of_splitExtension (hps : ∀ g, p (s g) = g)
    (hker : i.toMonoidHom.range = p.toMonoidHom.ker) (g : G) (n : N) :
    ∃ m : N, i m = s g * i n * (s g)⁻¹ := by
  have hpi : p (i n) = 1 := MonoidHom.mem_ker.mp (hker ▸ ⟨n, rfl⟩)
  have hmem : s g * i n * (s g)⁻¹ ∈ i.toMonoidHom.range := by
    rw [hker, MonoidHom.mem_ker]; change p (s g * i n * (s g)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hps g, hpi, mul_one, mul_inv_cancel]
  exact hmem

/-- For every `e : E`, multiplying on the right by `(s (p e))⁻¹` lands in `range i = ker p`. -/
theorem mul_inv_section_mem_range (hps : ∀ g, p (s g) = g)
    (hker : i.toMonoidHom.range = p.toMonoidHom.ker) (e : E) :
    ∃ m : N, i m = e * (s (p e))⁻¹ := by
  have hmem : e * (s (p e))⁻¹ ∈ i.toMonoidHom.range := by
    rw [hker, MonoidHom.mem_ker]; change p (e * (s (p e))⁻¹) = 1
    rw [map_mul, map_inv, hps (p e), mul_inv_cancel]
  exact hmem

private theorem invFun_conj_spec (hps : ∀ g, p (s g) = g)
    (hker : i.toMonoidHom.range = p.toMonoidHom.ker) (g : G) (n : N) :
    i (Function.invFun (⇑i) (s g * i n * (s g)⁻¹)) = s g * i n * (s g)⁻¹ :=
  Function.invFun_eq (conj_mem_range_of_splitExtension i p s hps hker g n)

private theorem invFun_section_spec (hps : ∀ g, p (s g) = g)
    (hker : i.toMonoidHom.range = p.toMonoidHom.ker) (e : E) :
    i (Function.invFun (⇑i) (e * (s (p e))⁻¹)) = e * (s (p e))⁻¹ :=
  Function.invFun_eq (mul_inv_section_mem_range i p s hps hker e)

end SplittingRange

section SplittingAction

variable {N E G : Type*} [Group N] [Group E] [Group G]
  [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace G]
  (i : N →ₜ* E) (hi : Topology.IsEmbedding i) (p : E →ₜ* G) (s : G →ₜ* E)
  (hps : ∀ g, p (s g) = g) (hker : i.toMonoidHom.range = p.toMonoidHom.ker)

/-- Twisting action `G →* MulAut N` induced by a continuous homomorphic section `s : G →ₜ* E` of a
topological group extension `1 → N →[i] E →[p] G → 1` with embedded normal kernel `i`. -/
noncomputable def splitExtensionAction : G →* MulAut N where
  toFun g :=
    { toFun := fun n ↦ Function.invFun (⇑i) (s g * i n * (s g)⁻¹)
      invFun := fun n ↦ Function.invFun (⇑i) (s g⁻¹ * i n * (s g⁻¹)⁻¹)
      left_inv := fun n ↦ hi.injective <| by
        rw [invFun_conj_spec i p s hps hker g⁻¹, invFun_conj_spec i p s hps hker g n, map_inv]
        group
      right_inv := fun n ↦ hi.injective <| by
        rw [invFun_conj_spec i p s hps hker g, invFun_conj_spec i p s hps hker g⁻¹ n, map_inv]
        group
      map_mul' := fun n₁ n₂ ↦ hi.injective <| by
        rw [invFun_conj_spec i p s hps hker g (n₁ * n₂), map_mul i, map_mul i,
          invFun_conj_spec i p s hps hker g n₁, invFun_conj_spec i p s hps hker g n₂]
        group }
  map_one' := by
    ext n; apply hi.injective
    change i (Function.invFun (⇑i) (s 1 * i n * (s 1)⁻¹)) = i n
    rw [invFun_conj_spec i p s hps hker 1 n]; simp
  map_mul' g₁ g₂ := by
    ext n; apply hi.injective
    change i (Function.invFun (⇑i) (s (g₁ * g₂) * i n * (s (g₁ * g₂))⁻¹)) =
      i (Function.invFun (⇑i) (s g₁ * i (Function.invFun (⇑i) (s g₂ * i n * (s g₂)⁻¹)) * (s g₁)⁻¹))
    rw [invFun_conj_spec i p s hps hker (g₁ * g₂) n, invFun_conj_spec i p s hps hker g₁,
      invFun_conj_spec i p s hps hker g₂ n, map_mul]
    group

theorem splitExtensionAction_apply_def (g : G) (n : N) :
    splitExtensionAction i hi p s hps hker g n = Function.invFun (⇑i) (s g * i n * (s g)⁻¹) := by
  rfl

/-- Defining covariance formula `i (splitExtensionAction g n) = s g * i n * (s g)⁻¹`. -/
@[simp, grind =] theorem apply_splitExtensionAction (g : G) (n : N) :
    i (splitExtensionAction i hi p s hps hker g n) = s g * i n * (s g)⁻¹ :=
  invFun_conj_spec i p s hps hker g n

/-- Uniqueness of the conjugation element in `N` satisfying `i m = s g * i n * (s g)⁻¹`. -/
theorem splitExtensionAction_unique {g : G} {n m : N} (hm : i m = s g * i n * (s g)⁻¹) :
    m = splitExtensionAction i hi p s hps hker g n :=
  hi.injective (hm.trans (apply_splitExtensionAction i hi p s hps hker g n).symm)

end SplittingAction

section SplittingTheorem

variable {N E G : Type*} [Group N] [Group E] [Group G]
  [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalGroup E]
  (i : N →ₜ* E) (hi : Topology.IsEmbedding i) (p : E →ₜ* G) (s : G →ₜ* E)
  (hps : ∀ g, p (s g) = g) (hker : i.toMonoidHom.range = p.toMonoidHom.ker)

/-- When `i : N →ₜ* E` is a topological embedding into a topological group `E` and `s : G →ₜ* E` is
continuous, the induced conjugation action `splitExtensionAction` is jointly continuous on
`G × N`. -/
theorem continuousAction_splitExtensionAction :
    ContinuousAction (splitExtensionAction i hi p s hps hker) where
  continuous_apply := by
    rw [hi.isInducing.continuous_iff]
    have hcomp : (⇑i ∘ fun q : G × N ↦ splitExtensionAction i hi p s hps hker q.1 q.2) =
        fun q : G × N ↦ s q.1 * i q.2 * (s q.1)⁻¹ := by
      ext q; exact apply_splitExtensionAction i hi p s hps hker q.1 q.2
    rw [hcomp]
    exact ((s.continuous.comp continuous_fst).mul
      (i.continuous.comp continuous_snd)).mul (s.continuous.comp continuous_fst).inv

/-- **Topological Splitting Theorem**: for an exact sequence `1 → N →[i] E →[p] G → 1` of
groups equipped with topologies where `E` is a topological group, `i` is a topological embedding
with `range i = ker p`, and `s : G →ₜ* E` is a continuous homomorphic section (`p (s g) = g`), the
multiplication map `x ↦ i x.left * s x.right` is an isomorphism of topological groups
`(N ⋊[splitExtensionAction ...] G) ≃ₜ* E` with inverse `e ↦ ⟨i⁻¹ (e * (s (p e))⁻¹), p e⟩`. -/
noncomputable def splitExtensionContinuousMulEquiv :
    (N ⋊[splitExtensionAction i hi p s hps hker] G) ≃ₜ* E where
  toFun x := i x.left * s x.right
  invFun e := ⟨Function.invFun (⇑i) (e * (s (p e))⁻¹), p e⟩
  left_inv x := by
    have hpi : p (i x.left) = 1 := MonoidHom.mem_ker.mp (hker ▸ ⟨x.left, rfl⟩)
    have hpr : p (i x.left * s x.right) = x.right := by rw [map_mul, hpi, one_mul, hps x.right]
    ext
    · apply hi.injective
      change i (Function.invFun (⇑i) (i x.left * s x.right * (s (p (i x.left * s x.right)))⁻¹)) =
        i x.left
      rw [invFun_section_spec i p s hps hker, hpr, mul_inv_cancel_right]
    · exact hpr
  right_inv e := by
    change i (Function.invFun (⇑i) (e * (s (p e))⁻¹)) * s (p e) = e
    rw [invFun_section_spec i p s hps hker e, inv_mul_cancel_right]
  map_mul' x y :=
    (liftContinuousMonoidHom i s (apply_splitExtensionAction i hi p s hps hker)).map_mul x y
  continuous_toFun :=
    (i.continuous.comp continuous_left).mul (s.continuous.comp continuous_right)
  continuous_invFun := by
    refine continuous_mk ?_ p.continuous
    rw [hi.isInducing.continuous_iff]
    have hcomp : (⇑i ∘ fun e : E ↦ Function.invFun (⇑i) (e * (s (p e))⁻¹)) =
        fun e : E ↦ e * (s (p e))⁻¹ := by ext e; exact invFun_section_spec i p s hps hker e
    rw [hcomp]
    exact continuous_id.mul (s.continuous.comp p.continuous).inv

@[simp, grind =] theorem splitExtensionContinuousMulEquiv_apply
    (x : N ⋊[splitExtensionAction i hi p s hps hker] G) :
    splitExtensionContinuousMulEquiv i hi p s hps hker x = i x.left * s x.right := by rfl

/-- On the normal factor `inl n`, `splitExtensionContinuousMulEquiv` agrees with `i n`. -/
@[grind =] theorem splitExtensionContinuousMulEquiv_inl (n : N) :
    splitExtensionContinuousMulEquiv i hi p s hps hker (inl n) = i n := by
  simp [splitExtensionContinuousMulEquiv_apply]

/-- On the quotient factor `inr g`, `splitExtensionContinuousMulEquiv` agrees with `s g`. -/
@[grind =] theorem splitExtensionContinuousMulEquiv_inr (g : G) :
    splitExtensionContinuousMulEquiv i hi p s hps hker (inr g) = s g := by
  simp [splitExtensionContinuousMulEquiv_apply]

@[simp, grind =] theorem i_splitExtensionContinuousMulEquiv_symm_left (e : E) :
    i ((splitExtensionContinuousMulEquiv i hi p s hps hker).symm e).left = e * (s (p e))⁻¹ :=
  invFun_section_spec i p s hps hker e

@[simp, grind =] theorem splitExtensionContinuousMulEquiv_symm_right (e : E) :
    ((splitExtensionContinuousMulEquiv i hi p s hps hker).symm e).right = p e := by rfl

end SplittingTheorem

/-! ### 6. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- Inversion twisting homomorphism `Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ)`
realizing the infinite dihedral semidirect product. -/
def dihedralFlipAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)
  map_one' := rfl
  map_mul' a b := by
    ext x
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd a) with ha | ha <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

theorem dihedralFlipAction_def (g : Multiplicative (ZMod 2)) : dihedralFlipAction g =
      if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℤ) := by rfl

/-- The identity element `Multiplicative.ofAdd (0 : ZMod 2)` acts trivially under
`dihedralFlipAction`. -/
@[grind =] theorem dihedralFlipAction_ofAdd_zero (n : Multiplicative ℤ) :
    dihedralFlipAction (Multiplicative.ofAdd (0 : ZMod 2)) n = n := by rfl

@[simp, grind =] theorem dihedralFlipAction_ofAdd_one (n : Multiplicative ℤ) :
    dihedralFlipAction (Multiplicative.ofAdd (1 : ZMod 2)) n = n⁻¹ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [dihedralFlipAction_def, toAdd_ofAdd, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)]
  rfl

/-- Positive witness: `dihedralFlipAction` on discrete `Multiplicative ℤ` and
`Multiplicative (ZMod 2)` is a jointly continuous twisting action. -/
theorem continuousAction_dihedralFlipAction : ContinuousAction dihedralFlipAction := inferInstance

/-- Positive witness: the infinite dihedral semidirect product
`Multiplicative ℤ ⋊[dihedralFlipAction] Multiplicative (ZMod 2)` is a topological group. -/
theorem isTopologicalGroup_dihedralSemidirect :
    IsTopologicalGroup (Multiplicative ℤ ⋊[dihedralFlipAction] Multiplicative (ZMod 2)) :=
  inferInstance

/-- Positive non-abelian witness: `Multiplicative ℤ ⋊[dihedralFlipAction] Multiplicative (ZMod 2)`
is a nontrivial non-commutative topological group. -/
theorem exists_mul_ne_comm_dihedralFlipAction :
    ∃ x y : Multiplicative ℤ ⋊[dihedralFlipAction] Multiplicative (ZMod 2), x * y ≠ y * x := by
  refine ⟨inl (Multiplicative.ofAdd (1 : ℤ)), inr (Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
  intro hcomm
  have hleft := congrArg SemidirectProduct.left hcomm
  simp only [mul_left, left_inl, right_inl, map_one, left_inr, mul_one, right_inr,
    dihedralFlipAction_ofAdd_one, one_mul] at hleft
  have hint : (1 : ℤ) = -1 := by simpa using congrArg Multiplicative.toAdd hleft
  omega

/-- Two-element multiplicative cyclic group `Multiplicative (ZMod 2)` equipped with the indiscrete
(`⊤`) topology, forming a nontrivial indiscrete topological group. -/
@[ext]
structure IndiscreteZMod2 where
  /-- Underlying element of `Multiplicative (ZMod 2)`. -/
  val : Multiplicative (ZMod 2)
  deriving DecidableEq

/-- Multiplicative group structure on `IndiscreteZMod2` from `Multiplicative (ZMod 2)`. -/
instance instGroupIndiscreteZMod2 : Group IndiscreteZMod2 where
  one := ⟨1⟩
  mul a b := ⟨a.val * b.val⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := IndiscreteZMod2.ext (mul_assoc a.val b.val c.val)
  one_mul a := IndiscreteZMod2.ext (one_mul a.val)
  mul_one a := IndiscreteZMod2.ext (mul_one a.val)
  inv_mul_cancel a := IndiscreteZMod2.ext (inv_mul_cancel a.val)

@[simp, grind =] theorem IndiscreteZMod2.val_one : (1 : IndiscreteZMod2).val = 1 := by rfl

@[simp, grind =] theorem IndiscreteZMod2.val_mul (a b : IndiscreteZMod2) :
    (a * b).val = a.val * b.val := by rfl

@[simp, grind =] theorem IndiscreteZMod2.val_inv (a : IndiscreteZMod2) : a⁻¹.val = a.val⁻¹ := by rfl

/-- `IndiscreteZMod2` is nontrivial (`|IndiscreteZMod2| = 2`). -/
instance instNontrivialIndiscreteZMod2 : Nontrivial IndiscreteZMod2 where
  exists_pair_ne :=
    ⟨⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 1⟩, fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrArg IndiscreteZMod2.val h)) (by decide)⟩

/-- Indiscrete topology (`⊤`) on `IndiscreteZMod2`. -/
instance instTopologicalSpaceIndiscreteZMod2 : TopologicalSpace IndiscreteZMod2 := ⊤

/-- `IndiscreteZMod2` carries the indiscrete topology. -/
instance instIndiscreteTopologyIndiscreteZMod2 : IndiscreteTopology IndiscreteZMod2 := ⟨rfl⟩

/-- `IndiscreteZMod2` is a topological group under the indiscrete topology. -/
instance instIsTopologicalGroupIndiscreteZMod2 : IsTopologicalGroup IndiscreteZMod2 where
  continuous_mul := continuous_top
  continuous_inv := continuous_top

/-- Underlying group isomorphism `IndiscreteZMod2 ≃* Multiplicative (ZMod 2)`. -/
def indiscreteZMod2MulEquiv : IndiscreteZMod2 ≃* Multiplicative (ZMod 2) where
  toFun a := a.val
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem indiscreteZMod2MulEquiv_apply (g : IndiscreteZMod2) :
    indiscreteZMod2MulEquiv g = g.val := by rfl

@[simp, grind =] theorem indiscreteZMod2MulEquiv_symm_apply (g : Multiplicative (ZMod 2)) :
    indiscreteZMod2MulEquiv.symm g = ⟨g⟩ := by rfl

/-- Inversion twisting action of the indiscrete group `IndiscreteZMod2` on the discrete group
`Multiplicative ℤ`. -/
def indiscreteFlipAction : IndiscreteZMod2 →* MulAut (Multiplicative ℤ) :=
  dihedralFlipAction.comp indiscreteZMod2MulEquiv.toMonoidHom

theorem indiscreteFlipAction_def :
    indiscreteFlipAction = dihedralFlipAction.comp indiscreteZMod2MulEquiv.toMonoidHom := by rfl

@[simp, grind =] theorem indiscreteFlipAction_mk_one (n : Multiplicative ℤ) :
    indiscreteFlipAction ⟨1⟩ n = n := by rfl

@[simp, grind =] theorem indiscreteFlipAction_one (n : Multiplicative ℤ) :
    indiscreteFlipAction ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ n = n⁻¹ := by
  rw [indiscreteFlipAction_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    indiscreteZMod2MulEquiv_apply, dihedralFlipAction_ofAdd_one]

/-- Every individual fiber map `n ↦ indiscreteFlipAction g n` is continuous on discrete
`Multiplicative ℤ`. -/
theorem continuous_indiscreteFlipAction_apply (g : IndiscreteZMod2) :
    Continuous (indiscreteFlipAction g) :=
  continuous_of_discreteTopology

/-- Every individual fiber `indiscreteFlipAction g` is a homeomorphism of `Multiplicative ℤ`. -/
def indiscreteFlipActionHomeomorph (g : IndiscreteZMod2) :
    Multiplicative ℤ ≃ₜ Multiplicative ℤ where
  toEquiv := (indiscreteFlipAction g).toEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp] theorem indiscreteFlipActionHomeomorph_apply (g : IndiscreteZMod2) (n : Multiplicative ℤ) :
    indiscreteFlipActionHomeomorph g n = indiscreteFlipAction g n := by rfl

/-- Negative witness: although both `Multiplicative ℤ` and `IndiscreteZMod2` are nontrivial
topological groups and each fiber `indiscreteFlipAction g` is a homeomorphism of
`Multiplicative ℤ`, the action `indiscreteFlipAction` is **not** jointly continuous. -/
theorem not_continuousAction_indiscreteFlipAction : ¬ ContinuousAction indiscreteFlipAction := by
  intro hact
  let n₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let g₁ : IndiscreteZMod2 := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
  have hopen : IsOpen ((fun p : IndiscreteZMod2 × Multiplicative ℤ ↦
      indiscreteFlipAction p.1 p.2) ⁻¹' ({n₀} : Set (Multiplicative ℤ))) :=
    (isOpen_discrete ({n₀} : Set (Multiplicative ℤ))).preimage hact.continuous_apply
  have hmem : ((1 : IndiscreteZMod2), n₀) ∈ (fun p : IndiscreteZMod2 × Multiplicative ℤ ↦
      indiscreteFlipAction p.1 p.2) ⁻¹' ({n₀} : Set (Multiplicative ℤ)) := by
    simp [Set.mem_preimage, Set.mem_singleton_iff]
  obtain ⟨u, v, hu, _, h1u, hn₀v, huv⟩ := isOpen_prod_iff.mp hopen 1 n₀ hmem
  have hu_univ : u = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | hu_top
    · exact False.elim h1u
    · exact hu_top
  have hg₁u : g₁ ∈ u := hu_univ ▸ Set.mem_univ g₁
  have himg : indiscreteFlipAction g₁ n₀ = n₀ :=
    Set.mem_singleton_iff.mp (huv (Set.mk_mem_prod hg₁u hn₀v))
  rw [indiscreteFlipAction_one] at himg
  have hint : (-1 : ℤ) = 1 := by simpa [n₀] using congrArg Multiplicative.toAdd himg
  omega

/-- Negative witness: multiplication on `Multiplicative ℤ ⋊[indiscreteFlipAction] IndiscreteZMod2`
fails to be jointly continuous under the product topology. -/
theorem not_continuousMul_indiscreteFlipAction :
    ¬ ContinuousMul (Multiplicative ℤ ⋊[indiscreteFlipAction] IndiscreteZMod2) := by
  rw [continuousMul_iff_continuousAction]
  exact not_continuousAction_indiscreteFlipAction

/-- Negative witness: `Multiplicative ℤ ⋊[indiscreteFlipAction] IndiscreteZMod2` is not a
topological group under the semidirect product topology. -/
theorem not_isTopologicalGroup_indiscreteFlipAction :
    ¬ IsTopologicalGroup (Multiplicative ℤ ⋊[indiscreteFlipAction] IndiscreteZMod2) := by
  rw [isTopologicalGroup_iff_continuousAction]
  exact not_continuousAction_indiscreteFlipAction

end Witnesses

end SemidirectProduct
