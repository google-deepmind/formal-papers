module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.Grassmannian.Basic

import PaperLib.Topology.Grassmannian.Homogeneous
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# Grassmannian Subspace Bundles, Support Closure, and Countable-Ordinal Stabilization

For a topological vector bundle `E : B → Type*` over a topological space `B` with scalars
`𝕜` (`[RCLike 𝕜]`) and finite-dimensional model fibre `F`, the `q`-Grassmannian bundle
`Grassmannian.SubspaceBundle 𝕜 q F E` has points `(x, V)` where `x : B` and `V ≤ E x` is a
`q`-dimensional `𝕜`-linear subspace. Local linear trivializations `e : Trivialization F (π F E)`
identify the preimage of `e.baseSet` with `e.baseSet × TauCeti.finiteGrassmannian 𝕜 q N`
(`N = Module.finrank 𝕜 F`), equipping `SubspaceBundle 𝕜 q F E` with a canonical locally trivial
fiber-bundle topology.

Because `TauCeti.finiteGrassmannian 𝕜 q N` is compact (`TauCeti.Topology.Grassmannian.Orthonormal`),
the bundle projection `SubspaceBundle.proj` is both open and closed
(`Grassmannian.SubspaceBundle.isClosedMap_proj`), so the support `SubspaceBundle.support ℱ` of any
closed subset `ℱ` is closed in `B`. When `B` is second-countable, `SubspaceBundle 𝕜 q F E` is
second-countable (`Grassmannian.SubspaceBundle.instSecondCountableTopology`). For any fibrewise
family `𝒟 : ∀ x : B, Submodule 𝕜 (E x)` whose total space is closed in `TotalSpace F E`, the
induced locus `Grassmannian.inducedGrassmannian 𝕜 q F 𝒟` is closed in `SubspaceBundle 𝕜 q F E`,
its fibre over `x` is nonempty iff `q ≤ Module.finrank 𝕜 (𝒟 x)`, and the complement of its
support is the open locus where `Module.finrank 𝕜 (𝒟 x) < q`. Finally, on any second-countable
space `Y`, every closed antitone transfinite approximation `OrdinalApprox.gfpApprox F s`
stabilizes at a countable ordinal `γ < Ordinal.omega 1`
(`Grassmannian.exists_countable_ordinal_stabilize`).

## Main declarations

- `Grassmannian.SubspaceBundle`, `Grassmannian.SubspaceBundle.proj`,
  `Grassmannian.SubspaceBundle.subspace`, `Grassmannian.SubspaceBundle.support`: the
  `q`-Grassmannian bundle of a topological vector bundle, its projections, and base support.
- `Grassmannian.SubspaceBundle.instTopologicalSpace`, `Grassmannian.SubspaceBundle.chart`,
  `Grassmannian.SubspaceBundle.continuous_proj`, `Grassmannian.SubspaceBundle.isOpenMap_proj`,
  `Grassmannian.SubspaceBundle.isClosedMap_proj`, `Grassmannian.SubspaceBundle.isClosed_support`,
  `Grassmannian.SubspaceBundle.instSecondCountableTopology`: canonical fiber-bundle topology,
  local charts, closedness of the projection, support closure, and second-countability.
- `Grassmannian.inducedGrassmannian`,
  `Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff`,
  `Grassmannian.isClosed_inducedGrassmannian`,
  `Grassmannian.notMem_support_inducedGrassmannian_iff`,
  `Grassmannian.isOpen_setOf_finrank_lt`: induced `q`-Grassmannian of a fibrewise subspace
  family, fibre nonemptiness, closedness preservation, and open support complement.
- `Grassmannian.exists_countable_ordinal_stabilize_lt`,
  `Grassmannian.exists_countable_ordinal_stabilize`,
  `Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle`: countable-ordinal
  stabilization of closed antitone chains and `OrdinalApprox.gfpApprox` iterations on
  second-countable spaces.
- `Grassmannian.instNontrivialTrivialRankTwoReal`: nontriviality witness on the trivial rank-`2`
  real vector bundle for `q = 1`.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Set Topology

namespace Grassmannian

/-! ### 1. Carrier, projections, and base support -/

/-- The `q`-Grassmannian bundle of a family of `𝕜`-modules `E : B → Type*` (parametrized by model
fibre `F` for its bundle topology), consisting of pairs `(x, V)` where `x : B` and `V ≤ E x` is a
`q`-dimensional subspace. -/
def SubspaceBundle (𝕜 : Type*) [Ring 𝕜] (q : ℕ) (_F : Type*) {B : Type*} (E : B → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] : Type _ :=
  {p : Σ x : B, Submodule 𝕜 (E x) // Module.finrank 𝕜 p.2 = q}

namespace SubspaceBundle

section Basic

variable {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*} {B : Type*} {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]

/-- Base projection `proj (x, V) = x` of the `q`-Grassmannian bundle. -/
def proj (p : SubspaceBundle 𝕜 q F E) : B :=
  p.val.1

/-- Fibre subspace `subspace (x, V) = V` over `p.proj`. -/
def subspace (p : SubspaceBundle 𝕜 q F E) : Submodule 𝕜 (E p.proj) :=
  p.val.2

/-- Every point of `SubspaceBundle 𝕜 q F E` has a subspace of dimension `q`. -/
theorem finrank_subspace (p : SubspaceBundle 𝕜 q F E) :
    Module.finrank 𝕜 p.subspace = q :=
  p.property

/-- Construct a point of `SubspaceBundle 𝕜 q F E` from a base point `x : B` and a `q`-dimensional
subspace `V ≤ E x`. -/
def mk (x : B) (V : Submodule 𝕜 (E x)) (hV : Module.finrank 𝕜 V = q) :
    SubspaceBundle 𝕜 q F E :=
  ⟨⟨x, V⟩, hV⟩

@[simp, grind =]
theorem proj_mk (x : B) (V : Submodule 𝕜 (E x)) (hV : Module.finrank 𝕜 V = q) :
    (mk (F := F) x V hV).proj = x :=
  (rfl)

@[simp, grind =]
theorem subspace_mk (x : B) (V : Submodule 𝕜 (E x)) (hV : Module.finrank 𝕜 V = q) :
    (mk (F := F) x V hV).subspace = V :=
  (rfl)

/-- Two points of `SubspaceBundle 𝕜 q F E` in the same fibre are equal when their subspaces are
equal. -/
theorem ext_same_fiber {x : B} {V₁ V₂ : Submodule 𝕜 (E x)}
    (hV₁ : Module.finrank 𝕜 V₁ = q) (hV₂ : Module.finrank 𝕜 V₂ = q) (h : V₁ = V₂) :
    mk (F := F) x V₁ hV₁ = mk (F := F) x V₂ hV₂ := by
  subst h
  rfl

/-- Extensionality for points of `SubspaceBundle 𝕜 q F E` with equal base projections and
heterogeneously equal subspaces. -/
@[ext]
theorem ext {p₁ p₂ : SubspaceBundle 𝕜 q F E} (hx : p₁.proj = p₂.proj)
    (hV : HEq p₁.subspace p₂.subspace) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨x₁, V₁⟩, h₁⟩
  rcases p₂ with ⟨⟨x₂, V₂⟩, h₂⟩
  cases hx
  cases eq_of_heq hV
  rfl

/-- The base support `support ℱ = proj '' ℱ` of a subset `ℱ` of `SubspaceBundle 𝕜 q F E`. -/
def support (ℱ : Set (SubspaceBundle 𝕜 q F E)) : Set B :=
  proj '' ℱ

/-- A base point `x : B` lies in `support ℱ` if and only if some point of `ℱ` projects to `x`. -/
@[simp, grind =]
theorem mem_support_iff (ℱ : Set (SubspaceBundle 𝕜 q F E)) (x : B) :
    x ∈ support ℱ ↔ ∃ p ∈ ℱ, p.proj = x :=
  Iff.rfl

end Basic

/-! ### 2. Canonical bundle topology, local charts, closed projection, and second-countability -/

section BundleTopology

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]

private def setProdUnivHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) : ((U ×ˢ (univ : Set Y) : Set (X × Y))) ≃ₜ (U × Y) where
  toFun z := ⟨⟨z.val.1, z.property.1⟩, z.val.2⟩
  invFun z := ⟨(z.1.val, z.2), ⟨z.1.property, mem_univ _⟩⟩
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _

end BundleTopology

section CoordEquiv

/-- Fixed continuous linear coordinate identification `F ≃L[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜)`. -/
noncomputable def coordEquiv (𝕜 F : Type*) [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    F ≃L[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜) :=
  (Module.finBasis 𝕜 F).equivFun.toContinuousLinearEquiv

end CoordEquiv

section BundleTopology

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- Fibre Grassmannian `{V : Submodule 𝕜 (E x) // Module.finrank 𝕜 V = q}` over `x : B`, indexed by
model fibre `F` so its canonical chart-induced topology is synthesized automatically. -/
def FiberGrassmannian (𝕜 : Type*) [Ring 𝕜] (q : ℕ) (_F : Type*) {B : Type*} (E : B → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] (x : B) : Type _ :=
  {V : Submodule 𝕜 (E x) // Module.finrank 𝕜 V = q}

/-- Fibre coordinate linear equivalence `(E x) ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜)` induced by a
linear trivialization `e` at `x ∈ e.baseSet`. -/
noncomputable def trivCoordLinearEquiv (e : Trivialization F (π F E)) [Trivialization.IsLinear 𝕜 e]
    {x : B} (hx : x ∈ e.baseSet) :
    E x ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜) :=
  (e.linearEquivAt 𝕜 x hx).trans (coordEquiv 𝕜 F).toLinearEquiv

/-- Transport a `q`-dimensional subspace of `E x` to `TauCeti.finiteGrassmannian 𝕜 q N` via `e`. -/
noncomputable def toModelGrassmannian (e : Trivialization F (π F E)) [Trivialization.IsLinear 𝕜 e]
    {x : B} (hx : x ∈ e.baseSet) (V : FiberGrassmannian 𝕜 q F E x) :
    TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F) :=
  ⟨V.val.map (trivCoordLinearEquiv e hx).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, V.property]⟩

/-- Transport an element of `TauCeti.finiteGrassmannian 𝕜 q N` to a `q`-dimensional subspace of
`E x` via `e`. -/
noncomputable def ofModelGrassmannian (e : Trivialization F (π F E)) [Trivialization.IsLinear 𝕜 e]
    {x : B} (hx : x ∈ e.baseSet) (W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :
    FiberGrassmannian 𝕜 q F E x :=
  ⟨W.val.map (trivCoordLinearEquiv e hx).symm.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, W.property]⟩

private theorem ofModelGrassmannian_toModelGrassmannian (e : Trivialization F (π F E))
    [Trivialization.IsLinear 𝕜 e] {x : B} (hx : x ∈ e.baseSet)
    (V : FiberGrassmannian 𝕜 q F E x) :
    ofModelGrassmannian e hx (toModelGrassmannian e hx V) = V :=
  Subtype.ext (Submodule.ext fun v ↦ by simp [ofModelGrassmannian, toModelGrassmannian])

private theorem toModelGrassmannian_ofModelGrassmannian (e : Trivialization F (π F E))
    [Trivialization.IsLinear 𝕜 e] {x : B} (hx : x ∈ e.baseSet)
    (W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :
    toModelGrassmannian e hx (ofModelGrassmannian e hx W) = W := by
  ext v; simp [ofModelGrassmannian, toModelGrassmannian]

private noncomputable def coordTransitionCLE (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear 𝕜 e₁] [Trivialization.IsLinear 𝕜 e₂] (x : B) :
    (Fin (Module.finrank 𝕜 F) → 𝕜) ≃L[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜) :=
  (coordEquiv 𝕜 F).symm.trans ((e₁.coordChangeL 𝕜 e₂ x).trans (coordEquiv 𝕜 F))

private theorem toModelGrassmannian_ofModelGrassmannian_eq_mapHomeomorph
    (e₁ e₂ : Trivialization F (π F E)) [Trivialization.IsLinear 𝕜 e₁]
    [Trivialization.IsLinear 𝕜 e₂] {x : B} (hx₁ : x ∈ e₁.baseSet) (hx₂ : x ∈ e₂.baseSet)
    (W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :
    toModelGrassmannian e₂ hx₂ (ofModelGrassmannian e₁ hx₁ W) =
      TauCeti.finiteGrassmannian.mapHomeomorph (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ x) W := by
  have hpt : ∀ u : Fin (Module.finrank 𝕜 F) → 𝕜,
      (coordEquiv 𝕜 F : F →ₗ[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜))
        (e₂.linearEquivAt 𝕜 x hx₂
          ((e₁.linearEquivAt 𝕜 x hx₁).symm ((coordEquiv 𝕜 F).symm u))) =
      (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ x :
        (Fin (Module.finrank 𝕜 F) → 𝕜) →ₗ[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜)) u := fun u ↦ by
    simp [coordTransitionCLE, e₁.linearEquivAt_symm_apply x hx₁, ← e₁.mk_symm hx₁,
      e₂.linearEquivAt_apply x hx₂, e₁.coordChangeL_apply' e₂ ⟨hx₁, hx₂⟩]
  ext v
  simp only [toModelGrassmannian, ofModelGrassmannian, trivCoordLinearEquiv,
    TauCeti.finiteGrassmannian.mapHomeomorph_apply, TauCeti.finiteGrassmannian.coe_map,
    Submodule.mem_map, LinearEquiv.coe_trans, LinearMap.comp_apply]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hpt u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(e₁.linearEquivAt 𝕜 x hx₁).symm ((coordEquiv 𝕜 F).symm u), ⟨u, hu, rfl⟩, hpt u⟩

end BundleTopology

section BundleTopology

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

private theorem continuousOn_coordTransitionCLE (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    [Trivialization.IsLinear 𝕜 e₁] [Trivialization.IsLinear 𝕜 e₂] :
    ContinuousOn (fun x ↦ (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ x).toContinuousLinearMap)
      (e₁.baseSet ∩ e₂.baseSet) := by
  set N := Module.finrank 𝕜 F
  have hcc : ContinuousOn (fun x ↦ (e₁.coordChangeL 𝕜 e₂ x).toContinuousLinearMap)
      (e₁.baseSet ∩ e₂.baseSet) :=
    continuousOn_coordChange (R := 𝕜) e₁ e₂
  have hleft : Continuous (fun T : F →L[𝕜] (Fin N → 𝕜) ↦
      T.comp (coordEquiv 𝕜 F).symm.toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL 𝕜 (Fin N → 𝕜) F (Fin N → 𝕜)).flip
      (coordEquiv 𝕜 F).symm.toContinuousLinearMap).continuous
  have hright : Continuous (fun T : F →L[𝕜] F ↦
      (coordEquiv 𝕜 F).toContinuousLinearMap.comp T) :=
    (ContinuousLinearMap.compL 𝕜 F F (Fin N → 𝕜) (coordEquiv 𝕜 F).toContinuousLinearMap).continuous
  exact ((hleft.comp hright).comp_continuousOn hcc).congr fun x _ ↦ by ext v; rfl

private theorem continuousOn_grassmannianTransition (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    [Trivialization.IsLinear 𝕜 e₁] [Trivialization.IsLinear 𝕜 e₂] :
    ContinuousOn
      (fun p : B × TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F) ↦
        TauCeti.finiteGrassmannian.mapHomeomorph (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ p.1) p.2)
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) := by
  set N := Module.finrank 𝕜 F
  set U := e₁.baseSet ∩ e₂.baseSet
  let hprod := setProdUnivHomeomorph (Y := TauCeti.finiteGrassmannian 𝕜 q N) U
  have hquot : IsOpenQuotientMap
      (Prod.map (id : U → U) (TauCeti.finiteGrassmannian.frameSpan :
        TauCeti.finiteFullRankFrame 𝕜 q N → TauCeti.finiteGrassmannian 𝕜 q N)) :=
    IsOpenQuotientMap.id.prodMap TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp_eq : ((U ×ˢ (univ : Set (TauCeti.finiteGrassmannian 𝕜 q N))).domRestrict
      fun p : B × TauCeti.finiteGrassmannian 𝕜 q N ↦
        TauCeti.finiteGrassmannian.mapHomeomorph (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ p.1) p.2) =
      (fun z : U × TauCeti.finiteGrassmannian 𝕜 q N ↦
        TauCeti.finiteGrassmannian.mapHomeomorph
          (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ z.1.val) z.2) ∘ hprod := by
    ext z; rfl
  rw [hcomp_eq]
  refine Continuous.comp ?_ hprod.continuous
  refine hquot.isQuotientMap.continuous_iff.mpr ?_
  have hframe : Continuous (fun z : U × TauCeti.finiteFullRankFrame 𝕜 q N ↦
      TauCeti.finiteFullRankFrame.map
        (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ z.1.val).toLinearMap
        (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ z.1.val).injective z.2) := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    simp only [TauCeti.finiteFullRankFrame.coe_map, Function.comp_apply]
    have hT : Continuous (fun z : U × TauCeti.finiteFullRankFrame 𝕜 q N ↦
        (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ z.1.val).toContinuousLinearMap) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_coordTransitionCLE (𝕜 := 𝕜) e₁ e₂)).comp continuous_fst
    exact hT.clm_apply ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
  refine ((TauCeti.finiteGrassmannian.continuous_frameSpan (𝕜 := 𝕜) (r := q) (N := N)).comp
    hframe).congr fun z ↦ ?_
  simp only [Function.comp_apply, TauCeti.finiteGrassmannian.mapHomeomorph_apply]
  exact TauCeti.finiteGrassmannian.frameSpan_map _ _ z.2

/-- Fibrewise topology on `FiberGrassmannian 𝕜 q F E x` induced from the preferred chart at `x`. -/
noncomputable instance instTopologicalSpaceFiberGrassmannian (x : B) :
    TopologicalSpace (FiberGrassmannian 𝕜 q F E x) :=
  TopologicalSpace.induced
    (toModelGrassmannian (trivializationAt F E x) (FiberBundle.mem_baseSet_trivializationAt' x))
    inferInstance

/-- Pretrivialization on the Grassmannian fibre family induced by a linear trivialization `e`. -/
noncomputable def pretrivializationOfLinear (e : Trivialization F (π F E))
    [Trivialization.IsLinear 𝕜 e] :
    Pretrivialization (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
      (π (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
        (FiberGrassmannian 𝕜 q F E)) where
  toFun p := (p.proj, by
    classical
    exact if hp : p.proj ∈ e.baseSet then toModelGrassmannian e hp p.snd else
      toModelGrassmannian (trivializationAt F E p.proj)
        (FiberBundle.mem_baseSet_trivializationAt' p.proj) p.snd)
  invFun z := ⟨z.1, by
    classical
    exact if hz : z.1 ∈ e.baseSet then ofModelGrassmannian e hz z.2 else
      ofModelGrassmannian (trivializationAt F E z.1)
        (FiberBundle.mem_baseSet_trivializationAt' z.1) z.2⟩
  source := π _ (FiberGrassmannian 𝕜 q F E) ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hz := hz.1
  left_inv' p hp := by
    dsimp only; split_ifs with h
    · exact TotalSpace.ext rfl (heq_of_eq (ofModelGrassmannian_toModelGrassmannian e h p.snd))
    · exact absurd hp h
  right_inv' z hz := by
    dsimp only; split_ifs with h
    · exact Prod.ext rfl (toModelGrassmannian_ofModelGrassmannian e h z.2)
    · exact absurd hz.1 h
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

section Prebundle

variable (𝕜 q F E)

/-- The `FiberPrebundle` assembling the local Grassmannian trivializations from all linear
atlas trivializations of `E`. -/
noncomputable def grPrebundle :
    FiberPrebundle (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
      (FiberGrassmannian 𝕜 q F E) where
  pretrivializationAtlas :=
    {t | ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e)
      (_ : Trivialization.IsLinear 𝕜 e),
      pretrivializationOfLinear (𝕜 := 𝕜) (q := q) e = t}
  pretrivializationAt x :=
    pretrivializationOfLinear (trivializationAt F E x)
  mem_base_pretrivializationAt x :=
    FiberBundle.mem_baseSet_trivializationAt' x
  pretrivialization_mem_atlas x :=
    ⟨trivializationAt F E x, inferInstance, inferInstance, rfl⟩
  continuous_trivChange := by
    rintro _ ⟨e₂, _, _, rfl⟩ _ ⟨e₁, _, _, rfl⟩
    have hsub : (pretrivializationOfLinear (𝕜 := 𝕜) (q := q) e₁).toPartialEquiv.target ∩
        (pretrivializationOfLinear (𝕜 := 𝕜) (q := q) e₁).toPartialEquiv.symm ⁻¹'
          (pretrivializationOfLinear (𝕜 := 𝕜) (q := q) e₂).source ⊆
        (e₁.baseSet ∩ e₂.baseSet) ×ˢ univ := by
      rintro ⟨x, W⟩ ⟨hx₁, hx₂⟩
      have hx₂' : x ∈ e₂.baseSet := hx₂
      exact ⟨⟨hx₁.1, hx₂'⟩, mem_univ _⟩
    refine (continuousOn_fst.prodMk
      (continuousOn_grassmannianTransition e₁ e₂)).mono hsub |>.congr fun z hz ↦ ?_
    have hz' := hsub hz
    classical
    change (z.1, if h₂ : z.1 ∈ e₂.baseSet then
      toModelGrassmannian e₂ h₂ (if h₁ : z.1 ∈ e₁.baseSet then ofModelGrassmannian e₁ h₁ z.2 else
        ofModelGrassmannian (trivializationAt F E z.1)
          (FiberBundle.mem_baseSet_trivializationAt' z.1) z.2) else
      toModelGrassmannian (trivializationAt F E z.1)
        (FiberBundle.mem_baseSet_trivializationAt' z.1) _) =
      (z.1, TauCeti.finiteGrassmannian.mapHomeomorph (coordTransitionCLE (𝕜 := 𝕜) e₁ e₂ z.1) z.2)
    split_ifs with h₂ h₁
    · exact Prod.ext rfl
        (toModelGrassmannian_ofModelGrassmannian_eq_mapHomeomorph e₁ e₂ h₁ h₂ z.2)
    · exact absurd hz'.1.1 h₁
    · exact absurd hz'.1.2 h₂
  totalSpaceMk_isInducing b := by
    have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
    have hcomp : ((pretrivializationOfLinear (𝕜 := 𝕜) (q := q) (trivializationAt F E b)) ∘
        TotalSpace.mk (F := TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) b) =
        (fun W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F) ↦ (b, W)) ∘
          toModelGrassmannian (trivializationAt F E b) hb := by
      funext W
      classical
      change (b, if h : b ∈ (trivializationAt F E b).baseSet then
        toModelGrassmannian (trivializationAt F E b) h W else
        toModelGrassmannian (trivializationAt F E b)
          (FiberBundle.mem_baseSet_trivializationAt' b) W) =
        (b, toModelGrassmannian (trivializationAt F E b) hb W)
      split_ifs with h
      · rfl
      · exact absurd hb h
    rw [hcomp]
    exact (isEmbedding_prodMkRight b).isInducing.comp (IsInducing.induced _)

end Prebundle

/-- Canonical total-space topology on `TotalSpace G (FiberGrassmannian 𝕜 q F E)`. -/
noncomputable instance instTopologicalSpaceTotalSpaceFiberGrassmannian :
    TopologicalSpace
      (TotalSpace (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
        (FiberGrassmannian 𝕜 q F E)) :=
  (grPrebundle 𝕜 q F E).totalSpaceTopology

/-- Canonical `FiberBundle` structure on `FiberGrassmannian 𝕜 q F E`. -/
noncomputable instance instFiberBundleFiberGrassmannian :
    FiberBundle (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
      (FiberGrassmannian 𝕜 q F E) :=
  (grPrebundle 𝕜 q F E).toFiberBundle

/-- Canonical bijection between `SubspaceBundle 𝕜 q F E` and the total space of the Grassmannian
fibre family. -/
def toTotalSpaceEquiv :
    SubspaceBundle 𝕜 q F E ≃
      TotalSpace (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
        (FiberGrassmannian 𝕜 q F E) where
  toFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  invFun z := ⟨⟨z.proj, z.snd.val⟩, z.snd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical locally trivial Grassmannian bundle topology on `SubspaceBundle 𝕜 q F E`, induced
from `grPrebundle`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SubspaceBundle 𝕜 q F E) :=
  TopologicalSpace.induced toTotalSpaceEquiv inferInstance

/-- `toTotalSpaceEquiv` promoted to a homeomorphism onto the `FiberPrebundle` total space. -/
noncomputable def toTotalSpaceHomeomorph :
    SubspaceBundle 𝕜 q F E ≃ₜ
      TotalSpace (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
        (FiberGrassmannian 𝕜 q F E) where
  toEquiv := toTotalSpaceEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

end BundleTopology

section Chart

/-- Open partial homeomorphism chart on `SubspaceBundle 𝕜 q F E` induced by any linear
atlas trivialization `e : Trivialization F (π F E)`. -/
noncomputable def chart (𝕜 : Type*) [RCLike 𝕜] (q : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] [Trivialization.IsLinear 𝕜 e] :
    OpenPartialHomeomorph (SubspaceBundle 𝕜 q F E)
      (B × TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :=
  (toTotalSpaceHomeomorph (q := q)).transOpenPartialHomeomorph
    ((grPrebundle 𝕜 q F E).trivializationOfMemPretrivializationAtlas
      (⟨e, inferInstance, inferInstance, rfl⟩ :
        pretrivializationOfLinear (𝕜 := 𝕜) (q := q) e ∈
          (grPrebundle 𝕜 q F E).pretrivializationAtlas)).toOpenPartialHomeomorph

end Chart

section BundleProps

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

@[simp]
theorem chart_source (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [Trivialization.IsLinear 𝕜 e] :
    (chart 𝕜 q e).source = proj ⁻¹' e.baseSet := by
  rfl

@[simp]
theorem chart_target (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [Trivialization.IsLinear 𝕜 e] :
    (chart 𝕜 q e).target = e.baseSet ×ˢ univ := by
  rfl

@[simp]
theorem fst_chart_apply (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [Trivialization.IsLinear 𝕜 e] (p : SubspaceBundle 𝕜 q F E) :
    (chart 𝕜 q e p).1 = p.proj := by
  rfl

@[simp]
theorem proj_chart_symm (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [Trivialization.IsLinear 𝕜 e]
    (z : B × TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :
    ((chart 𝕜 q e).symm z).proj = z.1 := by
  rfl

/-- Membership characterization for the fibre subspace reconstructed by `(chart 𝕜 q e).symm (x, W)`.
-/
theorem mem_chart_symm_subspace_iff {e : Trivialization F (π F E)} [MemTrivializationAtlas e]
    [Trivialization.IsLinear 𝕜 e] {x : B} (hx : x ∈ e.baseSet)
    (W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) (v : E x) :
    v ∈ ((chart 𝕜 q e).symm (x, W)).subspace ↔
      (coordEquiv 𝕜 F) (e.linearEquivAt 𝕜 x hx v) ∈ W.val := by
  classical
  have hright : (chart 𝕜 q e) ((chart 𝕜 q e).symm (x, W)) = (x, W) :=
    (chart 𝕜 q e).right_inv (by simp [hx])
  let V : FiberGrassmannian 𝕜 q F E x :=
    ⟨((chart 𝕜 q e).symm (x, W)).subspace, ((chart 𝕜 q e).symm (x, W)).finrank_subspace⟩
  have h2 : toModelGrassmannian (q := q) e hx V = W := by
    have hsnd := congrArg Prod.snd hright
    change (if h : x ∈ e.baseSet then toModelGrassmannian (q := q) e h V else _) = W at hsnd
    split_ifs at hsnd
    exact hsnd
  suffices h : v ∈ ((chart 𝕜 q e).symm (x, W)).subspace ↔
      (coordEquiv 𝕜 F) (e.linearEquivAt 𝕜 x hx v) ∈ (toModelGrassmannian (q := q) e hx V).val by
    rwa [h2] at h
  change v ∈ V.val ↔
    (coordEquiv 𝕜 F) (e.linearEquivAt 𝕜 x hx v) ∈
      V.val.map (trivCoordLinearEquiv (𝕜 := 𝕜) (F := F) e hx).toLinearMap
  exact ⟨fun hv ↦ Submodule.mem_map.mpr ⟨v, hv, rfl⟩, fun h ↦ by
    obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp h
    exact (trivCoordLinearEquiv (𝕜 := 𝕜) (F := F) e hx).injective hEq ▸ hw⟩

private noncomputable def chartDomainHomeomorph (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] [Trivialization.IsLinear 𝕜 e] :
    (proj ⁻¹' e.baseSet : Set (SubspaceBundle 𝕜 q F E)) ≃ₜ
      (e.baseSet × TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :=
  ((Homeomorph.setCongr (chart_source e)).symm.trans
    (chart 𝕜 q e).toHomeomorphSourceTarget).trans (setProdUnivHomeomorph e.baseSet)

@[simp]
private theorem fst_chartDomainHomeomorph_apply (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] [Trivialization.IsLinear 𝕜 e]
    (p : (proj ⁻¹' e.baseSet : Set (SubspaceBundle 𝕜 q F E))) :
    ((chartDomainHomeomorph e p).1 : B) = p.val.proj :=
  fst_chart_apply e p.val

@[simp]
private theorem proj_chartDomainHomeomorph_symm (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] [Trivialization.IsLinear 𝕜 e]
    (z : e.baseSet × TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) :
    ((chartDomainHomeomorph e).symm z).val.proj = z.1.val :=
  proj_chart_symm e (z.1.val, z.2)

private theorem mem_chartDomainHomeomorph_symm_subspace_iff
    {e : Trivialization F (π F E)} [MemTrivializationAtlas e] [Trivialization.IsLinear 𝕜 e]
    (u : e.baseSet) (W : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F)) (v : E u.val) :
    v ∈ ((chartDomainHomeomorph e).symm (u, W)).val.subspace ↔
      (coordEquiv 𝕜 F) (e.linearEquivAt 𝕜 u.val u.property v) ∈ W.val :=
  mem_chart_symm_subspace_iff u.property W v

/-- The base projection `proj : SubspaceBundle 𝕜 q F E → B` is continuous. -/
@[fun_prop]
theorem continuous_proj :
    Continuous (proj : SubspaceBundle 𝕜 q F E → B) :=
  (FiberBundle.continuous_proj
    (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
    (FiberGrassmannian 𝕜 q F E)).comp
    (toTotalSpaceHomeomorph (q := q)).continuous

/-- The base projection `proj : SubspaceBundle 𝕜 q F E → B` is an open map. -/
theorem isOpenMap_proj :
    IsOpenMap (proj : SubspaceBundle 𝕜 q F E → B) :=
  (FiberBundle.isOpenMap_proj
    (TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F))
    (FiberGrassmannian 𝕜 q F E)).comp
    (toTotalSpaceHomeomorph (q := q)).isOpenMap

/-- **Closedness of the Grassmannian bundle projection**: because `TauCeti.finiteGrassmannian 𝕜 q N`
is compact, `proj : SubspaceBundle 𝕜 q F E → B` is a closed map over any topological space `B`. -/
theorem isClosedMap_proj :
    IsClosedMap (proj : SubspaceBundle 𝕜 q F E → B) := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x₀ hx₀
  set e := trivializationAt F E x₀
  have hx₀U : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let h := chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e
  let s : Set (SubspaceBundle 𝕜 q F E) := proj ⁻¹' e.baseSet
  have hK_closed : IsClosed (Prod.fst '' (h '' ((Subtype.val : s → _) ⁻¹' C))) :=
    isClosedMap_fst_of_compactSpace _ (h.isClosed_image.mpr (hC.preimage continuous_subtypeVal))
  refine mem_nhds_iff.mpr ⟨(Subtype.val : e.baseSet → B) ''
    (Prod.fst '' (h '' ((Subtype.val : s → _) ⁻¹' C)))ᶜ, ?_,
    e.open_baseSet.isOpenMap_subtypeVal _ hK_closed.isOpen_compl, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨p, hpC, hpu⟩
    apply hu
    have hps : p ∈ s := by
      change p.proj ∈ e.baseSet
      rw [hpu]; exact u.property
    refine ⟨(u, (h ⟨p, hps⟩).2), ⟨⟨p, hps⟩, hpC, ?_⟩, rfl⟩
    ext
    · exact hpu
    · rfl
  · refine ⟨⟨x₀, hx₀U⟩, ?_, rfl⟩
    rintro ⟨_, ⟨p, hpC, rfl⟩, hp_proj⟩
    exact hx₀ ⟨p.val, hpC, congrArg Subtype.val hp_proj⟩

/-- The base support `support ℱ = proj '' ℱ` of any closed subset `ℱ` of `SubspaceBundle 𝕜 q F E`
is closed in `B`. -/
theorem isClosed_support {ℱ : Set (SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) :
    IsClosed (support ℱ) :=
  isClosedMap_proj ℱ hℱ

/-- If the base space `B` is second-countable, then `SubspaceBundle 𝕜 q F E` is
second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology B] :
    SecondCountableTopology (SubspaceBundle 𝕜 q F E) := by
  have hcov : (⋃ x : B, (trivializationAt F E x).baseSet) = univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : B ↦ (trivializationAt F E x).baseSet)
    (fun x ↦ (trivializationAt F E x).open_baseSet)
  have : Countable S := hSc.to_subtype
  have hU_cov : (⋃ x : S, (proj ⁻¹' (trivializationAt F E x.val).baseSet :
      Set (SubspaceBundle 𝕜 q F E))) = univ := by
    ext p
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hp : p.proj ∈ ⋃ x ∈ S, (trivializationAt F E x).baseSet := by
      rw [hScov, hcov]; exact mem_univ _
    rcases mem_iUnion₂.mp hp with ⟨x, hxS, hpx⟩
    exact ⟨⟨x, hxS⟩, hpx⟩
  have : ∀ x : S, SecondCountableTopology
      (proj ⁻¹' (trivializationAt F E x.val).baseSet : Set (SubspaceBundle 𝕜 q F E)) :=
    fun x ↦ (chartDomainHomeomorph (𝕜 := 𝕜) (q := q)
      (trivializationAt F E x.val)).isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun x : S ↦ (trivializationAt F E x.val).open_baseSet.preimage continuous_proj) hU_cov

end BundleProps

end SubspaceBundle

/-! ### 3. Induced `q`-Grassmannian of a fibrewise subspace family -/

section Induced

variable (𝕜 : Type*) [RCLike 𝕜] (q : ℕ) (F : Type*) {B : Type*} {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]

/-- The induced `q`-Grassmannian locus of a fibrewise family of subspaces
`𝒟 : ∀ x : B, Submodule 𝕜 (E x)`, consisting of all `q`-dimensional subspaces `V ≤ E x` contained
in `𝒟 x`. -/
def inducedGrassmannian (𝒟 : ∀ x : B, Submodule 𝕜 (E x)) :
    Set (SubspaceBundle 𝕜 q F E) :=
  {p : SubspaceBundle 𝕜 q F E | p.subspace ≤ 𝒟 p.proj}

variable {𝕜 q F}

@[simp, grind =]
theorem mem_inducedGrassmannian_iff (𝒟 : ∀ x : B, Submodule 𝕜 (E x))
    (p : SubspaceBundle 𝕜 q F E) :
    p ∈ inducedGrassmannian 𝕜 q F 𝒟 ↔ p.subspace ≤ 𝒟 p.proj :=
  Iff.rfl

section BundleHypotheses

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **Fibre nonemptiness criterion**: the fibre of `inducedGrassmannian 𝕜 q F 𝒟` over `x : B` is
nonempty if and only if `q ≤ Module.finrank 𝕜 (𝒟 x)`. -/
theorem exists_mem_inducedGrassmannian_proj_eq_iff
    (𝒟 : ∀ x : B, Submodule 𝕜 (E x)) (x : B) :
    (∃ p ∈ inducedGrassmannian 𝕜 q F 𝒟, p.proj = x) ↔ q ≤ Module.finrank 𝕜 (𝒟 x) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hx := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) p.proj
    have : FiniteDimensional 𝕜 (E p.proj) :=
      ((trivializationAt F E p.proj).linearEquivAt 𝕜 p.proj hx).symm.finiteDimensional
    calc q = Module.finrank 𝕜 p.subspace := p.finrank_subspace.symm
      _ ≤ Module.finrank 𝕜 (𝒟 p.proj) := Submodule.finrank_mono hp
  · intro hq
    have hx := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) x
    have : FiniteDimensional 𝕜 (E x) :=
      ((trivializationAt F E x).linearEquivAt 𝕜 x hx).symm.finiteDimensional
    let b := Module.finBasis 𝕜 (𝒟 x)
    let V : Submodule 𝕜 (E x) :=
      (Submodule.span 𝕜 (Set.range (b ∘ Fin.castLE hq))).map (𝒟 x).subtype
    have hV_finrank : Module.finrank 𝕜 V = q := by
      rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card, Fintype.card_fin]
      exact b.linearIndependent.comp _ (Fin.castLE_injective hq)
    exact ⟨SubspaceBundle.mk x V hV_finrank, Submodule.map_subtype_le (𝒟 x) _, rfl⟩

/-- A base point `x : B` lies in the support of `inducedGrassmannian 𝕜 q F 𝒟` if and only if
`q ≤ Module.finrank 𝕜 (𝒟 x)`. -/
theorem mem_support_inducedGrassmannian_iff
    (𝒟 : ∀ x : B, Submodule 𝕜 (E x)) (x : B) :
    x ∈ SubspaceBundle.support (inducedGrassmannian 𝕜 q F 𝒟) ↔ q ≤ Module.finrank 𝕜 (𝒟 x) :=
  exists_mem_inducedGrassmannian_proj_eq_iff 𝒟 x

/-- **Closedness preservation**: if the total space `{z : TotalSpace F E | z.2 ∈ 𝒟 z.proj}` of `𝒟`
is closed in `TotalSpace F E`, then `inducedGrassmannian 𝕜 q F 𝒟` is closed in
`SubspaceBundle 𝕜 q F E`. -/
theorem isClosed_inducedGrassmannian {𝒟 : ∀ x : B, Submodule 𝕜 (E x)}
    (h𝒟 : IsClosed {z : TotalSpace F E | z.snd ∈ 𝒟 z.proj}) :
    IsClosed (inducedGrassmannian 𝕜 q F 𝒟) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p₀ hp₀
  set e := trivializationAt F E p₀.proj
  have hp₀U : p₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀.proj
  let s : Set (SubspaceBundle 𝕜 q F E) := SubspaceBundle.proj ⁻¹' e.baseSet
  set N := Module.finrank 𝕜 F
  let qmap : e.baseSet × TauCeti.finiteFullRankFrame 𝕜 q N →
      e.baseSet × TauCeti.finiteGrassmannian 𝕜 q N :=
    Prod.map id TauCeti.finiteGrassmannian.frameSpan
  have hquot : IsQuotientMap qmap :=
    (IsOpenQuotientMap.id.prodMap
      TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan).isQuotientMap
  have hpre_closed : IsClosed
      (qmap ⁻¹' (SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e ''
        ((Subtype.val : s → _) ⁻¹' inducedGrassmannian 𝕜 q F 𝒟))) := by
    have heq : qmap ⁻¹' (SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e ''
        ((Subtype.val : s → _) ⁻¹' inducedGrassmannian 𝕜 q F 𝒟)) =
        ⋂ i : Fin q, (fun z : e.baseSet × TauCeti.finiteFullRankFrame 𝕜 q N ↦
          TotalSpace.mk' F z.1.val
            (e.symm z.1.val ((SubspaceBundle.coordEquiv 𝕜 F).symm (z.2.val i)))) ⁻¹'
          {z : TotalSpace F E | z.snd ∈ 𝒟 z.proj} := by
      ext ⟨u, f⟩
      simp only [mem_preimage, qmap, Prod.map_apply, id_eq,
        (SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e).image_eq_preimage_symm,
        mem_inducedGrassmannian_iff, mem_iInter]
      refine ⟨fun hf i ↦ ?_, fun hf v hv ↦ ?_⟩
      · have hmem : e.symm u.val ((SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)) ∈
            ((SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e).symm
              (u, TauCeti.finiteGrassmannian.frameSpan f)).val.subspace := by
          rw [SubspaceBundle.mem_chartDomainHomeomorph_symm_subspace_iff (q := q) u,
            TauCeti.finiteGrassmannian.coe_frameSpan, e.linearEquivAt_apply u.val u.property]
          have happ : e (TotalSpace.mk u.val (e.symm u.val
              ((SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)))) =
              (u.val, (SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)) := by
            rw [e.mk_symm u.property]
            exact e.apply_symm_apply (e.mem_target.mpr u.property)
          rw [happ, ContinuousLinearEquiv.apply_symm_apply]
          exact Submodule.subset_span ⟨i, rfl⟩
        exact hf hmem
      · have hv' : v ∈ ((SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e).symm
            (u, TauCeti.finiteGrassmannian.frameSpan f)).val.subspace := hv
        have hv_mem :=
          (SubspaceBundle.mem_chartDomainHomeomorph_symm_subspace_iff (q := q) u
            (TauCeti.finiteGrassmannian.frameSpan f) v).mp hv'
        rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.mem_span_range_iff_exists_fun]
          at hv_mem
        rcases hv_mem with ⟨c, hc⟩
        have hv_eq : v =
            ∑ i, c i • e.symm u.val ((SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)) := by
          apply (e.linearEquivAt 𝕜 u.val u.property).injective
          apply (SubspaceBundle.coordEquiv 𝕜 F).injective
          simp only [map_sum, map_smul]
          rw [← hc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [e.linearEquivAt_apply u.val u.property]
          have happ : e (TotalSpace.mk u.val (e.symm u.val
              ((SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)))) =
              (u.val, (SubspaceBundle.coordEquiv 𝕜 F).symm (f.val i)) := by
            rw [e.mk_symm u.property]
            exact e.apply_symm_apply (e.mem_target.mpr u.property)
          rw [happ, ContinuousLinearEquiv.apply_symm_apply]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_ofPred_eq.mp (hf i))
    rw [heq]
    refine isClosed_iInter fun i ↦ h𝒟.preimage ?_
    have hvec : Continuous (fun z : e.baseSet × TauCeti.finiteFullRankFrame 𝕜 q N ↦
        (z.1.val, (SubspaceBundle.coordEquiv 𝕜 F).symm (z.2.val i))) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk
        ((SubspaceBundle.coordEquiv 𝕜 F).symm.continuous.comp
          ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)))
    refine e.continuousOn_symm.comp_continuous hvec fun z ↦ ⟨z.1.property, mem_univ _⟩
  have hsub_closed : IsClosed ((Subtype.val : s → _) ⁻¹' inducedGrassmannian 𝕜 q F 𝒟) :=
    (SubspaceBundle.chartDomainHomeomorph (𝕜 := 𝕜) (q := q) e).isClosed_image.mp
      (hquot.isClosed_preimage.mp hpre_closed)
  refine mem_nhds_iff.mpr
    ⟨(Subtype.val : s → _) '' ((Subtype.val : s → _) ⁻¹' inducedGrassmannian 𝕜 q F 𝒟)ᶜ, ?_,
      (e.open_baseSet.preimage SubspaceBundle.continuous_proj).isOpenMap_subtypeVal _
        hsub_closed.isOpen_compl, ⟨⟨p₀, hp₀U⟩, hp₀, rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩ hp_mem
  exact hp hp_mem

/-- **Open complement of support**: when `{z : TotalSpace F E | z.2 ∈ 𝒟 z.proj}` is closed in
`TotalSpace F E`, a base point `x : B` lies outside `support (inducedGrassmannian 𝕜 q F 𝒟)` if and
only if `Module.finrank 𝕜 (𝒟 y) < q` on a neighborhood of `x`. -/
theorem notMem_support_inducedGrassmannian_iff {𝒟 : ∀ x : B, Submodule 𝕜 (E x)}
    (h𝒟 : IsClosed {z : TotalSpace F E | z.snd ∈ 𝒟 z.proj}) (x : B) :
    x ∉ SubspaceBundle.support (inducedGrassmannian 𝕜 q F 𝒟) ↔
      ∃ U ∈ nhds x, ∀ y ∈ U, Module.finrank 𝕜 (𝒟 y) < q := by
  have hsupp_closed : IsClosed (SubspaceBundle.support (inducedGrassmannian 𝕜 q F 𝒟)) :=
    SubspaceBundle.isClosed_support (isClosed_inducedGrassmannian h𝒟)
  rw [← mem_compl_iff]
  refine ⟨fun hx ↦ ⟨(SubspaceBundle.support (inducedGrassmannian 𝕜 q F 𝒟))ᶜ,
      hsupp_closed.isOpen_compl.mem_nhds hx, fun y hy ↦ ?_⟩,
    fun ⟨U, hU_nhds, hU_lt⟩ ↦ ?_⟩
  · rw [mem_compl_iff, mem_support_inducedGrassmannian_iff, not_le] at hy
    exact hy
  · obtain ⟨V, hV_sub, _, hxV⟩ := mem_nhds_iff.mp hU_nhds
    have hlt := hU_lt x (hV_sub hxV)
    rw [mem_compl_iff, mem_support_inducedGrassmannian_iff, not_le]
    exact hlt

/-- When `{z : TotalSpace F E | z.2 ∈ 𝒟 z.proj}` is closed in `TotalSpace F E`, the low-rank locus
`{x : B | Module.finrank 𝕜 (𝒟 x) < q}` is open in `B` (upper semicontinuity of fibre rank). -/
theorem isOpen_setOf_finrank_lt {𝒟 : ∀ x : B, Submodule 𝕜 (E x)}
    (h𝒟 : IsClosed {z : TotalSpace F E | z.snd ∈ 𝒟 z.proj}) :
    IsOpen {x : B | Module.finrank 𝕜 (𝒟 x) < q} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hlt⟩ := (notMem_support_inducedGrassmannian_iff h𝒟 x).mp
    (by rwa [mem_support_inducedGrassmannian_iff, not_le])
  exact Filter.mem_of_superset hU hlt

end BundleHypotheses

end Induced

/-! ### 4. Countable-ordinal stabilization on second-countable spaces -/

section Stabilization

/-- On a second-countable topological space `Y`, every antitone chain `f : Ordinal → Set Y` of
closed subsets stabilizes before the first uncountable ordinal `Ordinal.omega 1` among countable
ordinals. -/
theorem exists_countable_ordinal_stabilize_lt {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] {f : Ordinal → Set Y}
    (hf_anti : Antitone f) (hf_closed : ∀ α, IsClosed (f α)) :
    ∃ γ < Ordinal.omega 1, ∀ γ' < Ordinal.omega 1, γ ≤ γ' → f γ' = f γ := by
  let ℬ := TopologicalSpace.countableBasis Y
  have hℬ_count : Countable ℬ := (TopologicalSpace.countable_countableBasis Y).to_subtype
  have hω₁_lim : Order.IsSuccLimit (Ordinal.omega 1) := Cardinal.isSuccLimit_omega 1
  have h0_lt : (0 : Ordinal) < Ordinal.omega 1 := hω₁_lim.bot_lt
  classical
  let αOf : ℬ → Ordinal := fun V ↦
    if h : ∃ α < Ordinal.omega 1, V.val ⊆ (f α)ᶜ then Classical.choose h else 0
  have hαOf_lt : ∀ V : ℬ, αOf V < Ordinal.omega 1 := fun V ↦ by
    dsimp only [αOf]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact h0_lt
  have hαOf_sub : ∀ V : ℬ, (∃ α < Ordinal.omega 1, V.val ⊆ (f α)ᶜ) → V.val ⊆ (f (αOf V))ᶜ :=
    fun V h ↦ by
      dsimp only [αOf]
      split_ifs
      exact (Classical.choose_spec h).2
  let γ : Ordinal := ⨆ V : ℬ, αOf V
  have hγ_lt : γ < Ordinal.omega 1 := by
    have hsub : Iio γ ⊆ ⋃ V : ℬ, Iio (αOf V) := by
      intro o ho
      rw [mem_Iio, Ordinal.lt_iSup_iff] at ho
      rcases ho with ⟨V, hV⟩
      exact mem_iUnion.mpr ⟨V, hV⟩
    have hcount : (Iio γ).Countable :=
      (Set.countable_iUnion fun V ↦ Cardinal.countable_Iio_of_lt_omega_one (hαOf_lt V)).mono hsub
    have hcard : γ.card ≤ Cardinal.aleph 0 := by
      rw [Cardinal.aleph_zero, ← Cardinal.lift_le_aleph0]
      have : Countable (Iio γ) := hcount.to_subtype
      rw [← Ordinal.cardinalMk_Iio γ]
      exact Cardinal.mk_le_aleph0
    simpa using Ordinal.card_le_aleph_iff.mp hcard
  refine ⟨γ, hγ_lt, fun γ' hγ'_lt hγγ' ↦ ?_⟩
  refine Subset.antisymm (hf_anti hγγ') ?_
  rw [← compl_subset_compl]
  intro x hx
  obtain ⟨V, hVℬ, hxV, hV_sub⟩ :=
    (TopologicalSpace.isBasis_countableBasis Y).exists_subset_of_mem_open
      hx (hf_closed γ').isOpen_compl
  have hV_sub_γ : V ⊆ (f (αOf ⟨V, hVℬ⟩))ᶜ :=
    hαOf_sub ⟨V, hVℬ⟩ ⟨γ', hγ'_lt, hV_sub⟩
  have hle : αOf ⟨V, hVℬ⟩ ≤ γ := Ordinal.le_iSup αOf ⟨V, hVℬ⟩
  exact compl_subset_compl.mpr (hf_anti hle) (hV_sub_γ hxV)

/-- **Countable-ordinal stabilization of greatest-fixed-point approximants**: on a
second-countable topological space `Y`, if `F : Set Y →o Set Y` satisfies `F s ⊆ s` and all
transfinite approximants `OrdinalApprox.gfpApprox F s α` are closed, then the chain stabilizes at
some countable ordinal `γ < Ordinal.omega 1` for all ordinals `γ' ≥ γ`. -/
theorem exists_countable_ordinal_stabilize {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] (F : Set Y →o Set Y) (s : Set Y) (hFs : F s ⊆ s)
    (hclosed : ∀ α, IsClosed (OrdinalApprox.gfpApprox F s α)) :
    ∃ γ < Ordinal.omega 1, ∀ γ' ≥ γ,
      OrdinalApprox.gfpApprox F s γ' = OrdinalApprox.gfpApprox F s γ := by
  obtain ⟨γ, hγ_lt, hstab⟩ := exists_countable_ordinal_stabilize_lt
    (OrdinalApprox.gfpApprox_anti_right F (x := s)) hclosed
  have hω₁_lim : Order.IsSuccLimit (Ordinal.omega 1) := Cardinal.isSuccLimit_omega 1
  have hsucc : OrdinalApprox.gfpApprox F s (γ + 1) = OrdinalApprox.gfpApprox F s γ :=
    hstab (γ + 1) (hω₁_lim.succ_lt hγ_lt) (Order.le_succ γ)
  have hfix : OrdinalApprox.gfpApprox F s γ ∈ Function.fixedPoints F := by
    rw [Function.mem_fixedPoints_iff, ← OrdinalApprox.gfpApprox_add_one F hFs γ]
    exact hsucc
  exact ⟨γ, hγ_lt, fun γ' hγγ' ↦ OrdinalApprox.gfpApprox_eq_of_mem_fixedPoints F hγγ' hfix⟩

/-- Specialization of `exists_countable_ordinal_stabilize` to closed transfinite iterations on
`SubspaceBundle 𝕜 q F E` over a second-countable base `B`. -/
theorem exists_countable_ordinal_stabilize_subspaceBundle {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {B : Type*} [TopologicalSpace B] [SecondCountableTopology B] {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (Φ : Set (SubspaceBundle 𝕜 q F E) →o Set (SubspaceBundle 𝕜 q F E))
    (ℱ₀ : Set (SubspaceBundle 𝕜 q F E)) (hΦ : Φ ℱ₀ ⊆ ℱ₀)
    (hclosed : ∀ α, IsClosed (OrdinalApprox.gfpApprox Φ ℱ₀ α)) :
    ∃ γ < Ordinal.omega 1, ∀ γ' ≥ γ,
      OrdinalApprox.gfpApprox Φ ℱ₀ γ' = OrdinalApprox.gfpApprox Φ ℱ₀ γ :=
  exists_countable_ordinal_stabilize Φ ℱ₀ hΦ hclosed

end Stabilization

/-! ### 5. Concrete nontriviality witness on the trivial rank-2 real bundle -/

section Witness

/-- The `x`-axis line over `0 : ℝ` in
`SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))`. -/
noncomputable def trivialRankTwoLineZero :
    SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ)) :=
  SubspaceBundle.mk (0 : ℝ) (Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)}) (by
    rw [finrank_span_singleton]
    exact ne_of_apply_ne (fun v : Fin 2 → ℝ ↦ v 0) (by simp))

/-- The `y`-axis line over `0 : ℝ` in
`SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))`. -/
noncomputable def trivialRankTwoLineOne :
    SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ)) :=
  SubspaceBundle.mk (0 : ℝ) (Submodule.span ℝ {Pi.single (1 : Fin 2) (1 : ℝ)}) (by
    rw [finrank_span_singleton]
    exact ne_of_apply_ne (fun v : Fin 2 → ℝ ↦ v 1) (by simp))

/-- The two coordinate lines over `0 : ℝ` are distinct points in the `1`-Grassmannian bundle of
the trivial rank-`2` real bundle. -/
theorem trivialRankTwoLineZero_ne_one :
    trivialRankTwoLineZero ≠ trivialRankTwoLineOne := by
  intro h
  have hsub : trivialRankTwoLineZero.subspace = trivialRankTwoLineOne.subspace :=
    heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Subtype.ext_iff.mp h)).2
  have hmem : Pi.single (0 : Fin 2) (1 : ℝ) ∈ trivialRankTwoLineOne.subspace := by
    rw [← hsub]
    exact Submodule.subset_span (mem_singleton _)
  rw [trivialRankTwoLineOne, SubspaceBundle.subspace_mk, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congrFun hc 0
  simp at h0

/-- Concrete `[Nontrivial]` instance on
`SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))`. -/
instance instNontrivialTrivialRankTwoReal :
    Nontrivial (SubspaceBundle ℝ 1 (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))) :=
  ⟨⟨trivialRankTwoLineZero, trivialRankTwoLineOne, trivialRankTwoLineZero_ne_one⟩⟩

end Witness

end Grassmannian
