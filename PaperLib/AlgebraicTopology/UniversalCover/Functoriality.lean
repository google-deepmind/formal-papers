module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.AlgebraicTopology.UniversalCover.BasepointChange

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyEquiv.PathComponent

/-!
# Covariant Functoriality, Homotopy Lifting, and Simply Connected Trivialization

This module develops covariant functoriality, equivariance, homotopy lifting, homotopy equivalence
functoriality, and simply connected trivialization for the compact-open based-path space
`BasedPath x₀` and the based-path universal cover `TauCeti.UniversalCover x₀`:

1. **Unconditional covariant functoriality (
 )**: any continuous map `f: C(X, Y)` with
   `hf: f x₀ = y₀` induces continuous maps `BasedPath.mapOfEq f hf` and
   `UniversalCover.mapOfEq f hf` (plus reflexive specializations `BasedPath.map f` and
   `UniversalCover.map f`) without local connectivity assumptions. They commute with `ofBasedPath`
   and `proj`, preserve `basepointLift`, intertwine `fiberEquivFundamentalGroup` with
   `FundamentalGroup.mapOfEq` and `FundamentalGroup.map`, respect identities, composition, and
   homeomorphisms (`UniversalCover.homeomorphOfEq`, `UniversalCover.homeomorph`), are equivariant
   for left `FundamentalGroup` actions (`UniversalCover.mapOfEq_smul`, `UniversalCover.map_smul`),
   commute with `basepointChangeHomeomorph`, and are uniquely determined over locally
   path-connected, semilocally simply connected targets.
2. **Homotopy lifting, homotopy equivalences, and simply connected trivialization
**: over locally path-connected, semilocally
   simply connected targets, homotopies `H: f₀.Homotopy f₁` lift uniquely to
   `UniversalCover.liftHomotopy H x₀` ending at `basepointChangeHomeomorph (H.evalAt x₀) ∘ map f₁`,
   pointed homotopies `f₀.HomotopicRel f₁ {x₀}` lift relative to `{basepointLift x₀}`
   (`UniversalCover.homotopicRel_mapOfEq`), and homotopy equivalences `e: X ≃ₕ Y` lift to
   `UniversalCover.homotopyEquiv e x₀` (and `UniversalCover.homotopyEquivOfPathConnected e x y` over
   path-connected spaces). Over simply connected spaces, `proj: UniversalCover x₀ → X` is bijective
   with inverse `UniversalCover.simplyConnectedSection x₀`, upgrading under
   `[LocallyPathConnectedSpace X]` to `UniversalCover.projHomeomorph x₀` and yielding
   `UniversalCover.simplyConnectedSpace_tfae`, witnessed on `ℝ` and `AddCircle (1: ℝ)`.

## Main declarations

- `BasedPath.mapOfEq`, `BasedPath.map`
- `TauCeti.UniversalCover.mapOfEq`, `TauCeti.UniversalCover.map`,
  `TauCeti.UniversalCover.mapOfEqFiber`, `TauCeti.UniversalCover.mapFiber`,
  `TauCeti.UniversalCover.homeomorphOfEq`, `TauCeti.UniversalCover.homeomorph`,
  `TauCeti.UniversalCover.eq_mapOfEq`, `TauCeti.UniversalCover.eq_map`,
  `TauCeti.UniversalCover.existsUnique_continuousMap_basepointLift_comp_proj`
- `TauCeti.UniversalCover.liftHomotopy`,
  `TauCeti.UniversalCover.existsUnique_continuousMap_zero_map_comp_proj`,
  `TauCeti.UniversalCover.homotopicRel_mapOfEq`, `TauCeti.UniversalCover.homotopicRel_map`
- `TauCeti.UniversalCover.homotopyEquiv`,
  `TauCeti.UniversalCover.homotopyEquivOfPathConnected`,
  `TauCeti.UniversalCover.nonempty_homotopyEquiv`
- `TauCeti.UniversalCover.simplyConnectedSection`, `TauCeti.UniversalCover.proj_bijective`,
  `TauCeti.UniversalCover.projHomeomorph`, `TauCeti.UniversalCover.simplyConnectedSpace_tfae`,
  `TauCeti.UniversalCover.proj_bijective_real_zero`,
  `TauCeti.UniversalCover.not_injective_proj_addCircle_zero`
-/

public section

noncomputable section

open scoped ContinuousMap unitInterval
open Function Set Topology TauCeti

/-! ### Part 1: Induced Maps on Based-Path Spaces -/

namespace BasedPath

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The continuous map `P(f) : P(X, x₀) → P(Y, y₀)` on compact-open based-path spaces induced by a
continuous map `f : C(X, Y)` satisfying `hf : f x₀ = y₀`, sending `α` to `t ↦ f (α t)` without any
local connectivity assumptions. -/
def mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) : C(BasedPath x₀, BasedPath y₀) where
  toFun α := ofPath ((α.toPath.map f.continuous).cast hf.symm rfl)
  continuous_toFun := BasedPath.continuous_iff.mpr (f.continuous.comp continuous_eval)

/-- Explicit constructor characterization of `BasedPath.mapOfEq`. -/
theorem mapOfEq_def {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mapOfEq f hf = ⟨fun α ↦ ofPath ((α.toPath.map f.continuous).cast hf.symm rfl),
      BasedPath.continuous_iff.mpr (f.continuous.comp continuous_eval)⟩ := (rfl)

/-- The continuous map `P(f) : P(X, x₀) → P(Y, f x₀)` on based-path spaces induced by `f`. -/
def map {x₀ : X} (f : C(X, Y)) : C(BasedPath x₀, BasedPath (f x₀)) := mapOfEq f rfl

/-- Explicit characterization of `BasedPath.map` as `BasedPath.mapOfEq f rfl`. -/
theorem map_def {x₀ : X} (f : C(X, Y)) : map (x₀ := x₀) f = mapOfEq f rfl := (rfl)

/-- `BasedPath.mapOfEq` along `rfl` agrees with `BasedPath.map`. -/
@[simp, grind =]
theorem mapOfEq_rfl {x₀ : X} (f : C(X, Y)) : mapOfEq f (rfl : f x₀ = f x₀) = map f := (rfl)

/-- `BasedPath.mapOfEq` depends only on the underlying continuous map. -/
theorem mapOfEq_congr {x₀ : X} {y₀ : Y} {f₁ f₂ : C(X, Y)} (h : f₁ = f₂)
    (hf₁ : f₁ x₀ = y₀) (hf₂ : f₂ x₀ = y₀) : mapOfEq f₁ hf₁ = mapOfEq f₂ hf₂ := by
  subst h; rfl

/-- Pointwise evaluation of `BasedPath.mapOfEq f hf α` at `t : I`. -/
@[simp, grind =] theorem mapOfEq_apply {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : BasedPath x₀) (t : I) : mapOfEq f hf α t = f (α t) := (rfl)

/-- Pointwise evaluation of `BasedPath.map f α` at `t : I`. -/
@[simp, grind =]
theorem map_apply {x₀ : X} (f : C(X, Y)) (α : BasedPath x₀) (t : I) : map f α t = f (α t) := (rfl)

/-- `BasedPath.mapOfEq` intertwines `endpoint` with `f`. -/
@[simp, grind =]
theorem endpoint_mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (α : BasedPath x₀) :
    endpoint (mapOfEq f hf α) = f (endpoint α) := (rfl)

/-- `BasedPath.map` intertwines `endpoint` with `f`. -/
@[simp, grind =] theorem endpoint_map {x₀ : X} (f : C(X, Y)) (α : BasedPath x₀) :
    endpoint (map f α) = f (endpoint α) := (rfl)

/-- The underlying `Path` of `BasedPath.mapOfEq f hf α` is the cast pushforward of `α.toPath`. -/
@[simp, grind =]
theorem toPath_mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (α : BasedPath x₀) :
    (mapOfEq f hf α).toPath =
      (α.toPath.map f.continuous).cast hf.symm (endpoint_mapOfEq f hf α) := by
  ext t; rfl

/-- The underlying `Path` of `BasedPath.map f α` is the pushforward of `α.toPath`. -/
@[simp, grind =] theorem toPath_map {x₀ : X} (f : C(X, Y)) (α : BasedPath x₀) :
    (map f α).toPath = (α.toPath.map f.continuous).cast rfl (endpoint_map f α) := by
  ext t; rfl

/-- Action of `BasedPath.mapOfEq f hf` on `BasedPath.ofPath γ`. -/
@[simp, grind =]
theorem mapOfEq_ofPath {x₀ x : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Path x₀ x) :
    mapOfEq f hf (ofPath γ) = ofPath ((γ.map f.continuous).cast hf.symm rfl) := by
  ext t; rfl

/-- Action of `BasedPath.map f` on `BasedPath.ofPath γ`. -/
@[simp, grind =] theorem map_ofPath {x₀ x : X} (f : C(X, Y)) (γ : Path x₀ x) :
    map f (ofPath γ) = ofPath (γ.map f.continuous) := by
  ext t; rfl

/-- `BasedPath.mapOfEq f hf` sends the constant based path at `x₀` to the constant based path at
`y₀`. -/
@[simp, grind =] theorem mapOfEq_refl {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mapOfEq f hf (refl x₀) = refl y₀ := by
  ext t; simp [← ofPath_refl, hf]

/-- `BasedPath.map f` sends the constant based path at `x₀` to the constant based path at
`f x₀`. -/
@[simp, grind =]
theorem map_refl {x₀ : X} (f : C(X, Y)) : map f (refl x₀) = refl (f x₀) := mapOfEq_refl f rfl

/-- The identity continuous map induces the identity continuous map on `BasedPath x₀`. -/
@[simp] theorem mapOfEq_id {x₀ : X} (h : ContinuousMap.id X x₀ = x₀) :
    mapOfEq (.id X) h = .id (BasedPath x₀) := by
  ext α t; rfl

/-- The identity continuous map induces the identity on `BasedPath x₀` under `BasedPath.map`. -/
@[simp] theorem map_id (x₀ : X) : map (x₀ := x₀) (.id X) = .id (BasedPath x₀) := mapOfEq_id rfl

/-- Composition functoriality for `BasedPath.mapOfEq` along pointed continuous maps. -/
theorem mapOfEq_comp {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) :
    (mapOfEq g hg).comp (mapOfEq f hf) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) := by
  ext α t; rfl

/-- Composition functoriality for `BasedPath.map` along continuous maps. -/
theorem map_comp {x₀ : X} (g : C(Y, Z)) (f : C(X, Y)) :
    (map g).comp (map (x₀ := x₀) f) = map (g.comp f) := by
  ext α t; rfl

end Functoriality

end BasedPath

/-! ### Part 2: Covariant Functoriality, Equivariance, and Uniqueness on Universal Covers -/

namespace TauCeti.UniversalCover

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem ofBasedPath_mapOfEq_eq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : BasedPath x₀) :
    mk (f (ofBasedPath x₀ α).proj) (((ofBasedPath x₀ α).path.map f).cast hf.symm rfl) =
      ofBasedPath y₀ (BasedPath.mapOfEq f hf α) := by
  subst hf
  rw [ofBasedPath_def, ofBasedPath_def]
  refine UniversalCover.ext rfl ?_
  simp only [BasedPath.toPath_mapOfEq, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact (Path.Homotopic.Quotient.cast_heq rfl _).symm

/-- The continuous universal-cover map `UniversalCover x₀ → UniversalCover y₀` induced by a
continuous map `f : C(X, Y)` with `hf : f x₀ = y₀`, sending `(x, [γ])` to
`(f x, [(f ∘ γ)_{f x₀ = y₀}])` without any local connectivity hypotheses on `X` or `Y`. -/
def mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(UniversalCover x₀, UniversalCover y₀) where
  toFun e := mk (f e.proj) ((e.path.map f).cast hf.symm rfl)
  continuous_toFun := by
    rw [(isQuotientMap_ofBasedPath x₀).continuous_iff]
    exact ((continuous_ofBasedPath y₀).comp (BasedPath.mapOfEq f hf).continuous).congr
      fun α ↦ (ofBasedPath_mapOfEq_eq f hf α).symm

/-- Pointwise definitional formula for `UniversalCover.mapOfEq`. -/
theorem mapOfEq_def {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (e : UniversalCover x₀) :
    mapOfEq f hf e = mk (f e.proj) ((e.path.map f).cast hf.symm rfl) := (rfl)

/-- The continuous universal-cover map `UniversalCover x₀ → UniversalCover (f x₀)` induced by an
arbitrary continuous map `f : C(X, Y)` without any local connectivity hypotheses. -/
def map {x₀ : X} (f : C(X, Y)) : C(UniversalCover x₀, UniversalCover (f x₀)) := mapOfEq f rfl

/-- Explicit characterization of `UniversalCover.map` as `UniversalCover.mapOfEq f rfl`. -/
theorem map_def {x₀ : X} (f : C(X, Y)) : map (x₀ := x₀) f = mapOfEq f rfl := (rfl)

/-- `UniversalCover.mapOfEq` along `rfl` agrees with `UniversalCover.map`. -/
@[simp, grind =]
theorem mapOfEq_rfl {x₀ : X} (f : C(X, Y)) : mapOfEq f (rfl : f x₀ = f x₀) = map f := (rfl)

/-- `UniversalCover.mapOfEq` depends only on the underlying continuous map, not on the proof of the
basepoint equality. -/
theorem mapOfEq_congr {x₀ : X} {y₀ : Y} {f₁ f₂ : C(X, Y)} (h : f₁ = f₂)
    (hf₁ : f₁ x₀ = y₀) (hf₂ : f₂ x₀ = y₀) : mapOfEq f₁ hf₁ = mapOfEq f₂ hf₂ := by
  subst h; rfl

/-- Action of `UniversalCover.mapOfEq f hf` on a constructor pair `mk x q`. -/
@[simp, grind =] theorem mapOfEq_mk {x₀ x : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (q : Path.Homotopic.Quotient x₀ x) :
    mapOfEq f hf (mk x q) = mk (f x) ((q.map f).cast hf.symm rfl) := (rfl)

/-- Action of `UniversalCover.map f` on a constructor pair `mk x q`. -/
@[simp, grind =] theorem map_mk {x₀ x : X} (f : C(X, Y)) (q : Path.Homotopic.Quotient x₀ x) :
    map f (mk x q) = mk (f x) (q.map f) := by
  rw [← mapOfEq_rfl, mapOfEq_mk, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Quotient compatibility `f̃ ∘ q_{x₀} = q_{y₀} ∘ P(f)` for `UniversalCover.mapOfEq`. -/
@[simp, grind =] theorem mapOfEq_ofBasedPath {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : BasedPath x₀) :
    mapOfEq f hf (ofBasedPath x₀ α) = ofBasedPath y₀ (BasedPath.mapOfEq f hf α) :=
  ofBasedPath_mapOfEq_eq f hf α

/-- Quotient compatibility `f̃ ∘ q_{x₀} = q_{f x₀} ∘ P(f)` for `UniversalCover.map`. -/
@[simp, grind =] theorem map_ofBasedPath {x₀ : X} (f : C(X, Y)) (α : BasedPath x₀) :
    map f (ofBasedPath x₀ α) = ofBasedPath (f x₀) (BasedPath.map f α) :=
  ofBasedPath_mapOfEq_eq f rfl α

/-- Endpoint projection naturality `p_{y₀} ∘ f̃ = f ∘ p_{x₀}` for `UniversalCover.mapOfEq`. -/
@[simp, grind =]
theorem proj_mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (e : UniversalCover x₀) :
    proj (mapOfEq f hf e) = f (proj e) := (rfl)

/-- Endpoint projection naturality `p_{f x₀} ∘ f̃ = f ∘ p_{x₀}` for `UniversalCover.map`. -/
@[simp, grind =]
theorem proj_map {x₀ : X} (f : C(X, Y)) (e : UniversalCover x₀) : proj (map f e) = f (proj e) :=
  (rfl)

/-- Basepoint preservation `f̃(x̃₀) = ỹ₀` for `UniversalCover.mapOfEq`. -/
theorem mapOfEq_basepointLift {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mapOfEq f hf (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift y₀ : UniversalCover y₀) := by
  subst hf
  rw [basepointLift_coe, basepointLift_coe, mapOfEq_rfl, map_mk,
    ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map, Path.map_refl,
    Path.Homotopic.Quotient.mk_refl]

/-- Basepoint preservation `f̃(x̃₀) = (f x₀)~` for `UniversalCover.map`. -/
theorem map_basepointLift {x₀ : X} (f : C(X, Y)) :
    map f (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift (f x₀) : UniversalCover (f x₀)) :=
  mapOfEq_basepointLift f rfl

/-- Restriction of `UniversalCover.mapOfEq f hf` from the basepoint fibre `proj ⁻¹' {x₀}` into
`proj ⁻¹' {y₀}`. -/
def mapOfEqFiber {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) : (proj : UniversalCover y₀ → Y) ⁻¹' {y₀} :=
  ⟨mapOfEq f hf e.val, by
    rw [mem_preimage, mem_singleton_iff, proj_mapOfEq, mem_singleton_iff.mp e.property, hf]⟩

/-- Explicit subtype characterization of `UniversalCover.mapOfEqFiber`. -/
@[simp, grind =] theorem coe_mapOfEqFiber {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    (mapOfEqFiber f hf e : UniversalCover y₀) = mapOfEq f hf e.val := (rfl)

/-- Restriction of `UniversalCover.map f` from `proj ⁻¹' {x₀}` into `proj ⁻¹' {f x₀}`. -/
def mapFiber {x₀ : X} (f : C(X, Y)) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    (proj : UniversalCover (f x₀) → Y) ⁻¹' {f x₀} :=
  mapOfEqFiber f rfl e

/-- Explicit characterization of `UniversalCover.mapFiber` as `mapOfEqFiber f rfl`. -/
theorem mapFiber_def {x₀ : X} (f : C(X, Y)) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    mapFiber f e = mapOfEqFiber f rfl e := (rfl)

/-- Explicit subtype characterization of `UniversalCover.mapFiber`. -/
@[simp, grind =]
theorem coe_mapFiber {x₀ : X} (f : C(X, Y)) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    (mapFiber f e : UniversalCover (f x₀)) = map f e.val := (rfl)

/-- Forward basepoint-fibre intertwining: `mapOfEqFiber f hf` intertwines
`fiberEquivFundamentalGroup` with `FundamentalGroup.mapOfEq f hf`. -/
@[simp, grind =] theorem fiberEquivFundamentalGroup_mapOfEqFiber {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    fiberEquivFundamentalGroup y₀ (mapOfEqFiber f hf e) =
      FundamentalGroup.mapOfEq f hf (fiberEquivFundamentalGroup x₀ e) := by
  rcases e with ⟨⟨x, q⟩, hx⟩
  have hx' : x = x₀ := hx
  subst hx'; subst hf
  have hsub : mapOfEqFiber f rfl ⟨mk x q, hx⟩ = ⟨mk (f x) (q.map f), rfl⟩ :=
    Subtype.ext (by rw [coe_mapOfEqFiber, mapOfEq_rfl, map_mk])
  rw [hsub, fiberEquivFundamentalGroup_apply_mk, fiberEquivFundamentalGroup_apply_mk,
    FundamentalGroup.mapOfEq_rfl]
  rfl

/-- Forward basepoint-fibre intertwining for `UniversalCover.mapFiber` and
`FundamentalGroup.map`. -/
@[simp, grind =] theorem fiberEquivFundamentalGroup_mapFiber {x₀ : X} (f : C(X, Y))
    (e : (proj : UniversalCover x₀ → X) ⁻¹' {x₀}) :
    fiberEquivFundamentalGroup (f x₀) (mapFiber f e) =
      FundamentalGroup.map f x₀ (fiberEquivFundamentalGroup x₀ e) := by
  rw [mapFiber_def, fiberEquivFundamentalGroup_mapOfEqFiber, FundamentalGroup.mapOfEq_rfl]

/-- Inverse basepoint-fibre intertwining: `mapOfEq f hf` intertwines
`(fiberEquivFundamentalGroup ·).symm` with `FundamentalGroup.mapOfEq f hf`. -/
theorem mapOfEq_fiberEquivFundamentalGroup_symm {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (g : FundamentalGroup X x₀) :
    mapOfEq f hf ((fiberEquivFundamentalGroup x₀).symm g : UniversalCover x₀) =
      ((fiberEquivFundamentalGroup y₀).symm
        (FundamentalGroup.mapOfEq f hf g) : UniversalCover y₀) := by
  subst hf
  rw [coe_fiberEquivFundamentalGroup_symm, coe_fiberEquivFundamentalGroup_symm,
    mapOfEq_rfl, map_mk, FundamentalGroup.mapOfEq_rfl]
  rfl

/-- Inverse basepoint-fibre intertwining for `UniversalCover.map` and `FundamentalGroup.map`. -/
theorem map_fiberEquivFundamentalGroup_symm {x₀ : X} (f : C(X, Y)) (g : FundamentalGroup X x₀) :
    map f ((fiberEquivFundamentalGroup x₀).symm g : UniversalCover x₀) =
      ((fiberEquivFundamentalGroup (f x₀)).symm
        (FundamentalGroup.map f x₀ g) : UniversalCover (f x₀)) := by
  rw [← mapOfEq_rfl, mapOfEq_fiberEquivFundamentalGroup_symm, FundamentalGroup.mapOfEq_rfl]

/-- Identity functoriality `id_X~ = id` for `UniversalCover.mapOfEq`. -/
@[simp] theorem mapOfEq_id {x₀ : X} (h : ContinuousMap.id X x₀ = x₀) :
    mapOfEq (.id X) h = .id (UniversalCover x₀) := by
  apply ContinuousMap.ext
  rintro ⟨x, q⟩
  simp only [mapOfEq_mk, ContinuousMap.id_apply]
  induction q using Quotient.inductionOn with
  | h γ => rfl

/-- Identity functoriality `id_X~ = id` for `UniversalCover.map`. -/
@[simp] theorem map_id (x₀ : X) : map (x₀ := x₀) (.id X) = .id (UniversalCover x₀) := mapOfEq_id rfl

/-- Composition functoriality `(g ∘ f)~ = g̃ ∘ f̃` for `UniversalCover.mapOfEq`. -/
theorem mapOfEq_comp {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) :
    (mapOfEq g hg).comp (mapOfEq f hf) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) := by
  subst hf hg
  apply ContinuousMap.ext
  rintro ⟨x, q⟩
  rw [ContinuousMap.comp_apply, mapOfEq_rfl, mapOfEq_rfl, mapOfEq_rfl, map_mk, map_mk, map_mk,
    Path.Homotopic.Quotient.map_comp]
  rfl

/-- Pointwise composition functoriality for `UniversalCover.mapOfEq`. -/
@[simp, grind =] theorem mapOfEq_comp_apply {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) (e : UniversalCover x₀) :
    mapOfEq g hg (mapOfEq f hf e) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) e :=
  DFunLike.congr_fun (mapOfEq_comp g f hf hg) e

/-- Composition functoriality `(g ∘ f)~ = g̃ ∘ f̃` for `UniversalCover.map`. -/
theorem map_comp {x₀ : X} (g : C(Y, Z)) (f : C(X, Y)) :
    (map g).comp (map (x₀ := x₀) f) = map (g.comp f) :=
  mapOfEq_comp g f rfl rfl

/-- Pointwise composition functoriality for `UniversalCover.map`. -/
@[simp, grind =]
theorem map_comp_apply {x₀ : X} (g : C(Y, Z)) (f : C(X, Y)) (e : UniversalCover x₀) :
    map g (map f e) = map (g.comp f) e :=
  DFunLike.congr_fun (map_comp g f) e

private theorem mapOfEq_mapOfEq_of_comp_eq_id {x₀ : X} {y₀ : Y}
    (g : C(Y, X)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = x₀)
    (hgf : g.comp f = .id X) (e : UniversalCover x₀) :
    mapOfEq g hg (mapOfEq f hf e) = e := by
  rw [mapOfEq_comp_apply g f hf hg]
  exact DFunLike.congr_fun ((mapOfEq_congr hgf _ rfl).trans (mapOfEq_id rfl)) e

/-- Pointed homeomorphism `UniversalCover x₀ ≃ₜ UniversalCover y₀` induced by a homeomorphism
`h : X ≃ₜ Y` satisfying `hh : h x₀ = y₀`, with explicit inverse `mapOfEq (h.symm : C(Y, X))`. -/
def homeomorphOfEq {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀) :
    UniversalCover x₀ ≃ₜ UniversalCover y₀ where
  toFun := mapOfEq h.toContinuousMap hh
  invFun := mapOfEq h.symm.toContinuousMap (h.symm_apply_eq.mpr hh.symm)
  left_inv := mapOfEq_mapOfEq_of_comp_eq_id h.symm.toContinuousMap h.toContinuousMap hh
    (h.symm_apply_eq.mpr hh.symm) h.symm_comp_toContinuousMap
  right_inv := mapOfEq_mapOfEq_of_comp_eq_id h.toContinuousMap h.symm.toContinuousMap
    (h.symm_apply_eq.mpr hh.symm) hh h.toContinuousMap_comp_symm
  continuous_toFun := (mapOfEq h.toContinuousMap hh).continuous
  continuous_invFun := (mapOfEq h.symm.toContinuousMap (h.symm_apply_eq.mpr hh.symm)).continuous

/-- Explicit continuous-map characterization of `UniversalCover.homeomorphOfEq`. -/
@[simp] theorem homeomorphOfEq_toContinuousMap {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀) :
    (homeomorphOfEq h hh).toContinuousMap = mapOfEq h.toContinuousMap hh :=
  (rfl)

/-- Pointwise evaluation of `UniversalCover.homeomorphOfEq`. -/
@[simp, grind =] theorem homeomorphOfEq_apply {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀)
    (e : UniversalCover x₀) : homeomorphOfEq h hh e = mapOfEq h.toContinuousMap hh e := (rfl)

/-- The inverse of `homeomorphOfEq h hh` is `homeomorphOfEq h.symm _`. -/
@[simp] theorem homeomorphOfEq_symm {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀) :
    (homeomorphOfEq h hh).symm = homeomorphOfEq h.symm (h.symm_apply_eq.mpr hh.symm) :=
  Homeomorph.ext fun _ ↦ rfl

/-- Endpoint projection naturality for `UniversalCover.homeomorphOfEq`. -/
theorem proj_homeomorphOfEq {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀)
    (e : UniversalCover x₀) : proj (homeomorphOfEq h hh e) = h (proj e) := (rfl)

/-- `UniversalCover.homeomorphOfEq` sends `basepointLift x₀` to `basepointLift y₀`. -/
theorem homeomorphOfEq_basepointLift {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀) :
    homeomorphOfEq h hh (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift y₀ : UniversalCover y₀) :=
  mapOfEq_basepointLift h.toContinuousMap hh

/-- Pointed homeomorphism `UniversalCover x₀ ≃ₜ UniversalCover (h x₀)` induced by a homeomorphism
`h : X ≃ₜ Y` and a basepoint `x₀ : X`. -/
def homeomorph (h : X ≃ₜ Y) (x₀ : X) : UniversalCover x₀ ≃ₜ UniversalCover (h x₀) :=
  homeomorphOfEq h rfl

/-- Explicit characterization of `UniversalCover.homeomorph` as `homeomorphOfEq h rfl`. -/
theorem homeomorph_def (h : X ≃ₜ Y) (x₀ : X) : homeomorph h x₀ = homeomorphOfEq h rfl := (rfl)

/-- Explicit continuous-map characterization of `UniversalCover.homeomorph`. -/
@[simp] theorem homeomorph_toContinuousMap (h : X ≃ₜ Y) (x₀ : X) :
    (homeomorph h x₀).toContinuousMap = map h.toContinuousMap := (rfl)

/-- Pointwise evaluation of `UniversalCover.homeomorph`. -/
@[simp, grind =] theorem homeomorph_apply (h : X ≃ₜ Y) (x₀ : X) (e : UniversalCover x₀) :
    homeomorph h x₀ e = map h.toContinuousMap e := (rfl)

/-- Pointwise evaluation of the inverse `(UniversalCover.homeomorph h x₀).symm`. -/
@[simp, grind =] theorem homeomorph_symm_apply (h : X ≃ₜ Y) (x₀ : X) (e : UniversalCover (h x₀)) :
    (homeomorph h x₀).symm e = mapOfEq h.symm.toContinuousMap (h.symm_apply_apply x₀) e := (rfl)

/-- Endpoint projection naturality for `UniversalCover.homeomorph`. -/
theorem proj_homeomorph (h : X ≃ₜ Y) (x₀ : X) (e : UniversalCover x₀) :
    proj (homeomorph h x₀ e) = h (proj e) := (rfl)

/-- `UniversalCover.homeomorph h x₀` sends `basepointLift x₀` to `basepointLift (h x₀)`. -/
theorem homeomorph_basepointLift (h : X ≃ₜ Y) (x₀ : X) :
    homeomorph h x₀ (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift (h x₀) : UniversalCover (h x₀)) :=
  map_basepointLift h.toContinuousMap

/-- `Homeomorph.refl X` induces `Homeomorph.refl (UniversalCover x₀)`. -/
@[simp] theorem homeomorph_refl (x₀ : X) :
    homeomorph (Homeomorph.refl X) x₀ = Homeomorph.refl (UniversalCover x₀) :=
  Homeomorph.ext fun e ↦ DFunLike.congr_fun (map_id x₀) e

/-- Transitivity of `UniversalCover.homeomorph` under composition of homeomorphisms. -/
theorem homeomorph_trans (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) (x₀ : X) :
    homeomorph (h₁.trans h₂) x₀ = (homeomorph h₁ x₀).trans (homeomorph h₂ (h₁ x₀)) :=
  Homeomorph.ext fun e ↦ (map_comp_apply h₂.toContinuousMap h₁.toContinuousMap e).symm

/-- Equivariance of `UniversalCover.mapOfEq f hf` with respect to `FundamentalGroup.mapOfEq f hf`
on left `FundamentalGroup` actions: `f̃ (σ • e) = f_* σ • f̃ e`. -/
@[simp, grind =] theorem mapOfEq_smul {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (g : FundamentalGroup X x₀) (e : UniversalCover x₀) :
    mapOfEq f hf (g • e) = FundamentalGroup.mapOfEq f hf g • mapOfEq f hf e := by
  rcases e with ⟨x, q⟩
  rw [smul_mk, mapOfEq_mk, mapOfEq_mk, smul_mk, ← map_inv, FundamentalGroup.mapOfEq_apply]
  exact congrArg (mk (f x))
    (Path.Homotopic.Quotient.map_trans_cast g⁻¹.toPath q hf.symm hf.symm rfl)

/-- Equivariance of `UniversalCover.map f` with respect to `FundamentalGroup.map f x₀`:
`f̃ (σ • e) = f_* σ • f̃ e`. -/
@[simp, grind =]
theorem map_smul {x₀ : X} (f : C(X, Y)) (g : FundamentalGroup X x₀) (e : UniversalCover x₀) :
    map f (g • e) = FundamentalGroup.map f x₀ g • map f e := by
  rw [← mapOfEq_rfl, mapOfEq_smul, FundamentalGroup.mapOfEq_rfl]

/-- Compatibility of `UniversalCover.mapOfEq` with `basepointChangeHomeomorph`:
`f̃_{x₀, y₀} ∘ τ_γ = τ_{f_γ} ∘ f̃_{x₁, y₁}`. -/
theorem mapOfEq_basepointChangeHomeomorph {x₀ x₁ : X} {y₀ y₁ : Y}
    (f : C(X, Y)) (hf₀ : f x₀ = y₀) (hf₁ : f x₁ = y₁) (γ : Path x₀ x₁)
    (e : UniversalCover x₁) :
    mapOfEq f hf₀ (basepointChangeHomeomorph γ e) =
      basepointChangeHomeomorph ((γ.map f.continuous).cast hf₀.symm hf₁.symm)
        (mapOfEq f hf₁ e) := by
  rcases e with ⟨x, q⟩
  simp only [basepointChangeHomeomorph_apply_mk, mapOfEq_mk, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_map]
  exact congrArg (mk (f x)) (Path.Homotopic.Quotient.map_trans_cast _ q hf₀.symm hf₁.symm rfl)

/-- Compatibility of `UniversalCover.map` with `basepointChangeHomeomorph`:
`f̃_{x₀} ∘ τ_γ = τ_{f ∘ γ} ∘ f̃_{x₁}`. -/
theorem map_basepointChangeHomeomorph {x₀ x₁ : X} (f : C(X, Y)) (γ : Path x₀ x₁)
    (e : UniversalCover x₁) :
    map f (basepointChangeHomeomorph γ e) =
      basepointChangeHomeomorph (γ.map f.continuous) (map f e) :=
  mapOfEq_basepointChangeHomeomorph f rfl rfl γ e

/-- When `Y` is locally path-connected and semilocally simply connected, `mapOfEq f hf` is uniquely
determined among continuous maps `F : C(UniversalCover x₀, UniversalCover y₀)` by
`F (basepointLift x₀) = basepointLift y₀` and `proj (F e) = f (proj e)`. -/
theorem eq_mapOfEq [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    {F : C(UniversalCover x₀, UniversalCover y₀)}
    (hF₀ : F (basepointLift x₀ : UniversalCover x₀) = (basepointLift y₀ : UniversalCover y₀))
    (hF : ∀ e, proj (F e) = f (proj e)) : F = mapOfEq f hf :=
  ContinuousMap.ext <| congrFun <|
    (isCoveringMap y₀).eq_of_comp_eq F.continuous (mapOfEq f hf).continuous (funext hF)
      (basepointLift x₀) (hF₀.trans (mapOfEq_basepointLift f hf).symm)

/-- Reflexive specialization of `eq_mapOfEq`: `map f` is the unique continuous map
`F : C(UniversalCover x₀, UniversalCover (f x₀))` preserving `basepointLift` and covering `f`. -/
theorem eq_map [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {x₀ : X} (f : C(X, Y)) {F : C(UniversalCover x₀, UniversalCover (f x₀))}
    (hF₀ : F (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift (f x₀) : UniversalCover (f x₀)))
    (hF : ∀ e, proj (F e) = f (proj e)) : F = map f :=
  eq_mapOfEq f rfl hF₀ hF

/-- Existence and uniqueness characterization of `UniversalCover.mapOfEq f hf` when `Y` is locally
path-connected and semilocally simply connected. -/
theorem existsUnique_continuousMap_basepointLift_comp_proj
    [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∃! F : C(UniversalCover x₀, UniversalCover y₀),
      F (basepointLift x₀ : UniversalCover x₀) = (basepointLift y₀ : UniversalCover y₀) ∧
        (proj : UniversalCover y₀ → Y) ∘ F = f ∘ (proj : UniversalCover x₀ → X) :=
  ⟨mapOfEq f hf, ⟨mapOfEq_basepointLift f hf, rfl⟩,
    fun _ ⟨hF₀, hF⟩ ↦ eq_mapOfEq f hf hF₀ (congrFun hF)⟩

end Functoriality

/-! ### Part 3: Homotopy Lifting and Pointed Relative Homotopies -/

section HomotopyLifting

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def baseHomotopy {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) :
    C(I × UniversalCover x₀, Y) :=
  H.toContinuousMap.comp (ContinuousMap.prodMap (.id I) ⟨proj, continuous_proj x₀⟩)

private theorem baseHomotopy_zero {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X)
    (u : UniversalCover x₀) : baseHomotopy H x₀ (0, u) = proj (map f₀ u) := by
  simp [baseHomotopy]

private def liftHomotopyMap [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) :
    C(I × UniversalCover x₀, UniversalCover (f₀ x₀)) :=
  (isCoveringMap (f₀ x₀)).liftHomotopy (baseHomotopy H x₀) (map f₀) (baseHomotopy_zero H x₀)

private theorem liftHomotopyMap_lifts [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X)
    (s : I) (u : UniversalCover x₀) : proj (liftHomotopyMap H x₀ (s, u)) = H (s, proj u) :=
  congrFun ((isCoveringMap (f₀ x₀)).liftHomotopy_lifts (baseHomotopy H x₀) (map f₀)
    (baseHomotopy_zero H x₀)) (s, u)

private theorem liftHomotopyMap_zero [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X)
    (u : UniversalCover x₀) : liftHomotopyMap H x₀ (0, u) = map f₀ u :=
  (isCoveringMap (f₀ x₀)).liftHomotopy_zero (baseHomotopy H x₀) (map f₀)
    (baseHomotopy_zero H x₀) u

private theorem liftHomotopyMap_one [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X)
    (u : UniversalCover x₀) :
    liftHomotopyMap H x₀ (1, u) = basepointChangeHomeomorph (H.evalAt x₀) (map f₁ u) := by
  refine congrFun ((isCoveringMap (f₀ x₀)).eq_of_comp_eq
    ((liftHomotopyMap H x₀).continuous.comp (by fun_prop))
    ((basepointChangeHomeomorph (H.evalAt x₀)).continuous.comp (map f₁).continuous)
    (funext fun v ↦ by simp [liftHomotopyMap_lifts])
    (basepointLift x₀) ?_) u
  have hg_one := apply_one_eq_ofBasedPath
    (g := fun s : I ↦ liftHomotopyMap H x₀ (s, (basepointLift x₀ : UniversalCover x₀)))
    ((liftHomotopyMap H x₀).continuous.comp (by fun_prop))
    (BasedPath.ofPath (H.evalAt x₀))
    (fun s ↦ by
      simpa [proj_basepointLift] using liftHomotopyMap_lifts H x₀ s (basepointLift x₀))
    (by
      rw [liftHomotopyMap_zero, map_basepointLift]
      simp [← BasedPath.ofPath_refl])
  simp only [Function.comp_apply, map_basepointLift, basepointChangeHomeomorph_apply_basepointLift]
  simpa only [ofBasedPath_ofPath] using hg_one

/-- Given a homotopy `H : f₀.Homotopy f₁` into a locally path-connected, semilocally simply
connected target `Y` and a basepoint `x₀ : X` with trace `η = H.evalAt x₀`, `liftHomotopy H x₀` is
the lifted homotopy from `UniversalCover.map f₀` to
`basepointChangeHomeomorph (H.evalAt x₀) ∘ UniversalCover.map f₁` covering `H`. -/
def liftHomotopy [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) :
    (map (x₀ := x₀) f₀).Homotopy
      ((basepointChangeHomeomorph (H.evalAt x₀)).toContinuousMap.comp (map (x₀ := x₀) f₁)) where
  toContinuousMap := liftHomotopyMap H x₀
  map_zero_left := liftHomotopyMap_zero H x₀
  map_one_left := liftHomotopyMap_one H x₀

/-- Explicit characterization of `UniversalCover.liftHomotopy` via `IsCoveringMap.liftHomotopy`. -/
theorem liftHomotopy_def [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) (p : I × UniversalCover x₀) :
    liftHomotopy H x₀ p =
      (isCoveringMap (f₀ x₀)).liftHomotopy
        (H.toContinuousMap.comp (ContinuousMap.prodMap (.id I) ⟨proj, continuous_proj x₀⟩))
        (map f₀) (fun u ↦ by simp) p := (rfl)

/-- `UniversalCover.liftHomotopy H x₀` covers `H` over `proj`:
`proj (liftHomotopy H x₀ (s, u)) = H (s, proj u)`. -/
@[simp, grind =]
theorem proj_liftHomotopy [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) (s : I) (u : UniversalCover x₀) :
    proj (liftHomotopy H x₀ (s, u)) = H (s, proj u) :=
  liftHomotopyMap_lifts H x₀ s u

/-- At `s = 0`, `UniversalCover.liftHomotopy H x₀` evaluates to `UniversalCover.map f₀`. -/
theorem liftHomotopy_zero [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) (u : UniversalCover x₀) :
    liftHomotopy H x₀ (0, u) = map f₀ u :=
  liftHomotopyMap_zero H x₀ u

/-- At `s = 1`, `UniversalCover.liftHomotopy H x₀` evaluates to
`basepointChangeHomeomorph (H.evalAt x₀) ∘ UniversalCover.map f₁`. -/
theorem liftHomotopy_one [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) (u : UniversalCover x₀) :
    liftHomotopy H x₀ (1, u) = basepointChangeHomeomorph (H.evalAt x₀) (map f₁ u) :=
  liftHomotopyMap_one H x₀ u

/-- Uniqueness of the lifted continuous homotopy `I × UniversalCover x₀ → UniversalCover (f₀ x₀)`
starting at `map f₀` and covering `H ∘ (id × proj)`. -/
theorem eq_liftHomotopy_of_proj_eq [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X)
    {K : C(I × UniversalCover x₀, UniversalCover (f₀ x₀))}
    (hK₀ : ∀ u, K (0, u) = map f₀ u) (hK : ∀ s u, proj (K (s, u)) = H (s, proj u)) :
    K = (liftHomotopy H x₀).toContinuousMap :=
  ((isCoveringMap (f₀ x₀)).eq_liftHomotopy_iff' (H := baseHomotopy H x₀) (f := map f₀)
    (baseHomotopy_zero H x₀) K).mpr ⟨funext fun ⟨s, u⟩ ↦ hK s u, hK₀⟩

/-- Existence and uniqueness of the lifted continuous homotopy
`K : C(I × UniversalCover x₀, UniversalCover (f₀ x₀))` starting at `map f₀` and covering
`H ∘ (id × proj)`, together with the identification of its terminal slice `K (1, ·)` as
`basepointChangeHomeomorph (H.evalAt x₀) ∘ map f₁`. -/
theorem existsUnique_continuousMap_zero_map_comp_proj [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x₀ : X) :
    (∃! K : C(I × UniversalCover x₀, UniversalCover (f₀ x₀)),
      (∀ u, K (0, u) = map f₀ u) ∧ ∀ s u, proj (K (s, u)) = H (s, proj u)) ∧
      ∀ u, liftHomotopy H x₀ (1, u) = basepointChangeHomeomorph (H.evalAt x₀) (map f₁ u) :=
  ⟨⟨(liftHomotopy H x₀).toContinuousMap,
    ⟨liftHomotopy_zero H x₀, proj_liftHomotopy H x₀⟩,
    fun _ ⟨hK₀, hK⟩ ↦ eq_liftHomotopy_of_proj_eq H x₀ hK₀ hK⟩,
   liftHomotopy_one H x₀⟩

/-- Pointed relative-homotopy invariance on universal covers: if `Y` is locally path-connected and
semilocally simply connected, `hf₀ : f₀ x₀ = y₀`, `hf₁ : f₁ x₀ = y₀`, and
`f₀.HomotopicRel f₁ {x₀}`, then `mapOfEq f₀ hf₀` and `mapOfEq f₁ hf₁` are homotopic relative to
`{(basepointLift x₀ : UniversalCover x₀)}`. -/
theorem homotopicRel_mapOfEq [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {x₀ : X} {y₀ : Y} {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    (mapOfEq f₀ hf₀).HomotopicRel (mapOfEq f₁ hf₁) {(basepointLift x₀ : UniversalCover x₀)} := by
  obtain ⟨F⟩ := h
  let F' : (f₀.comp ⟨proj, continuous_proj x₀⟩).HomotopyRel
      (f₁.comp ⟨proj, continuous_proj x₀⟩) {(basepointLift x₀ : UniversalCover x₀)} :=
    (F.precomp ⟨proj, continuous_proj x₀⟩).mono (by rintro _ rfl; exact proj_basepointLift x₀)
  exact ⟨(isCoveringMap y₀).liftHomotopyRel F'
    ⟨(basepointLift x₀ : UniversalCover x₀), mem_singleton _,
      (mapOfEq_basepointLift f₀ hf₀).trans (mapOfEq_basepointLift f₁ hf₁).symm⟩
    (funext (proj_mapOfEq f₀ hf₀)) (funext (proj_mapOfEq f₁ hf₁))⟩

/-- Reflexive specialization of `homotopicRel_mapOfEq`: if `f₀.HomotopicRel f₁ {x₀}`, then
`map f₀` and `mapOfEq f₁ (h.fst_eq_snd (mem_singleton x₀)).symm` are homotopic relative to
`{basepointLift x₀}`. -/
theorem homotopicRel_map [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    {x₀ : X} {f₀ f₁ : C(X, Y)} (h : f₀.HomotopicRel f₁ {x₀}) :
    (map (x₀ := x₀) f₀).HomotopicRel
      (mapOfEq f₁ (h.fst_eq_snd (mem_singleton x₀)).symm)
      {(basepointLift x₀ : UniversalCover x₀)} :=
  homotopicRel_mapOfEq rfl (h.fst_eq_snd (mem_singleton x₀)).symm h

end HomotopyLifting

/-! ### Part 4: Homotopy Equivalence Functoriality -/

section HomotopyEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def leftInvTrace (e : X ≃ₕ Y) (x₀ : X) : Path (e.invFun (e.toFun x₀)) x₀ :=
  e.left_inv.some.evalAt x₀

private def homotopyEquivLeftInv (e : X ≃ₕ Y) (x₀ : X) :
    C(UniversalCover (e.toFun x₀), UniversalCover x₀) :=
  (basepointChangeHomeomorph (leftInvTrace e x₀).symm).toContinuousMap.comp (map e.invFun)

private theorem homotopyEquivLeftInv_comp_homotopic_id [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (e : X ≃ₕ Y) (x₀ : X) :
    ((homotopyEquivLeftInv e x₀).comp (map e.toFun)).Homotopic (.id (UniversalCover x₀)) := by
  let τ := leftInvTrace e x₀
  have hL : ((map e.invFun).comp (map (x₀ := x₀) e.toFun)).Homotopic
      (basepointChangeHomeomorph τ).toContinuousMap := by
    have h : (map (x₀ := x₀) (e.invFun.comp e.toFun)).Homotopic
        ((basepointChangeHomeomorph τ).toContinuousMap.comp
          (map (x₀ := x₀) (.id X))) := ⟨liftHomotopy e.left_inv.some x₀⟩
    rwa [← map_comp, map_id, ContinuousMap.comp_id] at h
  have h₂ := (ContinuousMap.Homotopic.refl
    (basepointChangeHomeomorph τ).symm.toContinuousMap).comp hL
  rw [Homeomorph.symm_comp_toContinuousMap, basepointChangeHomeomorph_symm] at h₂
  rwa [homotopyEquivLeftInv, ContinuousMap.comp_assoc]

/-- When `X` and `Y` are locally path-connected and semilocally simply connected, any homotopy
equivalence `e : X ≃ₕ Y` lifts to a homotopy equivalence
`UniversalCover x₀ ≃ₕ UniversalCover (e x₀)` whose forward map is `UniversalCover.map e.toFun`. -/
def homotopyEquiv [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    (e : X ≃ₕ Y) (x₀ : X) : UniversalCover x₀ ≃ₕ UniversalCover (e x₀) where
  toFun := map e.toFun
  invFun := homotopyEquivLeftInv e x₀
  left_inv := homotopyEquivLeftInv_comp_homotopic_id e x₀
  right_inv := by
    let τ := leftInvTrace e x₀
    let k : C(UniversalCover x₀, UniversalCover (e x₀)) :=
      (homotopyEquivLeftInv e.symm (e.toFun x₀)).comp
        (basepointChangeHomeomorph τ).toContinuousMap
    have hk : (k.comp (homotopyEquivLeftInv e x₀)).Homotopic (.id (UniversalCover (e x₀))) := by
      have heq : k.comp (homotopyEquivLeftInv e x₀) =
          (homotopyEquivLeftInv e.symm (e.toFun x₀)).comp (map e.symm.toFun) := by
        refine ContinuousMap.ext fun u ↦ ?_
        change homotopyEquivLeftInv e.symm (e.toFun x₀)
          (basepointChangeHomeomorph τ (basepointChangeHomeomorph τ.symm (map e.invFun u))) = _
        rw [← basepointChangeHomeomorph_symm, Homeomorph.apply_symm_apply]
        rfl
      rw [heq]
      exact homotopyEquivLeftInv_comp_homotopic_id e.symm (e.toFun x₀)
    exact ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id
      (homotopyEquivLeftInv_comp_homotopic_id e x₀) hk

/-- Forward continuous map of `UniversalCover.homotopyEquiv e x₀`. -/
@[simp, grind =]
theorem homotopyEquiv_toFun [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    (e : X ≃ₕ Y) (x₀ : X) : (homotopyEquiv e x₀).toFun = map e.toFun := (rfl)

/-- Pointwise evaluation of the forward map of `UniversalCover.homotopyEquiv e x₀`. -/
theorem homotopyEquiv_apply [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    (e : X ≃ₕ Y) (x₀ : X) (u : UniversalCover x₀) : homotopyEquiv e x₀ u = map e.toFun u := (rfl)

/-- When `X` and `Y` are locally path-connected and semilocally simply connected, with `Y`
path-connected, any homotopy equivalence `e : X ≃ₕ Y` induces a homotopy equivalence
`UniversalCover x ≃ₕ UniversalCover y` between the universal covers at arbitrary basepoints
`x : X` and `y : Y`. -/
def homotopyEquivOfPathConnected [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] (e : X ≃ₕ Y) (x : X) (y : Y) :
    UniversalCover x ≃ₕ UniversalCover y :=
  (homotopyEquiv e x).trans
    (basepointChangeHomeomorph (PathConnectedSpace.somePath (e x) y)).symm.toHomotopyEquiv

/-- Explicit composition characterization of `UniversalCover.homotopyEquivOfPathConnected`. -/
theorem homotopyEquivOfPathConnected_def [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] (e : X ≃ₕ Y) (x : X) (y : Y) :
    homotopyEquivOfPathConnected e x y =
      (homotopyEquiv e x).trans
        (basepointChangeHomeomorph (PathConnectedSpace.somePath (e x) y)).symm.toHomotopyEquiv :=
  (rfl)

/-- Over locally path-connected, semilocally simply connected spaces `X` and `Y` with `Y`
path-connected, any homotopy equivalence `X ≃ₕ Y` implies that `UniversalCover x` and
`UniversalCover y` are homotopy equivalent for every `x : X` and `y : Y`. -/
theorem nonempty_homotopyEquiv [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] (e : X ≃ₕ Y) (x : X) (y : Y) :
    Nonempty (UniversalCover x ≃ₕ UniversalCover y) :=
  ⟨homotopyEquivOfPathConnected e x y⟩

end HomotopyEquiv

/-! ### Part 5: Simply Connected Trivialization and Non-Vacuity Witnesses -/

section SimplyConnected

variable {X : Type*} [TopologicalSpace X]

/-- When `X` is simply connected, `simplyConnectedSection x₀ : X → UniversalCover x₀` is the
canonical inverse to `proj : UniversalCover x₀ → X`, sending `x` to `(x, [γ_x])` for the unique
path-homotopy class from `x₀` to `x`. -/
def simplyConnectedSection [SimplyConnectedSpace X] (x₀ x : X) : UniversalCover x₀ :=
  mk x (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x))

/-- Explicit constructor characterization of `UniversalCover.simplyConnectedSection`. -/
theorem simplyConnectedSection_def [SimplyConnectedSpace X] (x₀ x : X) :
    simplyConnectedSection x₀ x =
      mk x (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)) := (rfl)

/-- Path-independence of `simplyConnectedSection`: for any path `γ : Path x₀ x` in a simply
connected space `X`, `simplyConnectedSection x₀ x = mk x [γ]`. -/
theorem simplyConnectedSection_eq_mk [SimplyConnectedSpace X] (x₀ : X) {x : X} (γ : Path x₀ x) :
    simplyConnectedSection x₀ x = mk x (Path.Homotopic.Quotient.mk γ) :=
  congrArg (mk x) (Subsingleton.elim _ _)

/-- `proj` is a left inverse to `simplyConnectedSection x₀`. -/
@[simp, grind =] theorem proj_simplyConnectedSection [SimplyConnectedSpace X] (x₀ x : X) :
    proj (simplyConnectedSection x₀ x) = x := (rfl)

/-- `simplyConnectedSection x₀` is a left inverse to `proj` when `X` is simply connected. -/
@[simp, grind =]
theorem simplyConnectedSection_proj [SimplyConnectedSpace X] {x₀ : X} (e : UniversalCover x₀) :
    simplyConnectedSection x₀ (proj e) = e := by
  rcases e with ⟨x, q⟩
  exact congrArg (mk x) (Subsingleton.elim _ _)

/-- `simplyConnectedSection x₀` sends `x₀` to `basepointLift x₀`. -/
@[simp, grind =] theorem simplyConnectedSection_self [SimplyConnectedSpace X] (x₀ : X) :
    simplyConnectedSection x₀ x₀ = (basepointLift x₀ : UniversalCover x₀) := by
  rw [simplyConnectedSection_eq_mk x₀ (Path.refl x₀), basepointLift_coe,
    Path.Homotopic.Quotient.mk_refl]

/-- When `X` is simply connected, the endpoint projection `proj : UniversalCover x₀ → X` is
bijective without any local connectivity hypotheses on `X`. -/
theorem proj_bijective [SimplyConnectedSpace X] (x₀ : X) :
    Function.Bijective (proj : UniversalCover x₀ → X) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨simplyConnectedSection x₀, simplyConnectedSection_proj, proj_simplyConnectedSection x₀⟩

/-- When `X` is simply connected and locally path-connected, `simplyConnectedSection x₀` is
continuous. -/
@[fun_prop]
theorem continuous_simplyConnectedSection [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x₀ : X) : Continuous (simplyConnectedSection x₀) := by
  let e : UniversalCover x₀ ≃ X :=
    ⟨proj, simplyConnectedSection x₀, simplyConnectedSection_proj, proj_simplyConnectedSection x₀⟩
  exact e.continuous_symm_iff.mpr (isOpenMap_proj x₀)

/-- When `X` is simply connected and locally path-connected, `proj : UniversalCover x₀ → X` is a
pointed homeomorphism with explicit inverse `simplyConnectedSection x₀`. -/
def projHomeomorph [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x₀ : X) :
    UniversalCover x₀ ≃ₜ X where
  toFun := proj
  invFun := simplyConnectedSection x₀
  left_inv := simplyConnectedSection_proj
  right_inv := proj_simplyConnectedSection x₀
  continuous_toFun := continuous_proj x₀
  continuous_invFun := continuous_simplyConnectedSection x₀

/-- Explicit characterization of `UniversalCover.projHomeomorph` on underlying functions. -/
theorem projHomeomorph_def [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x₀ : X) :
    ⇑(projHomeomorph x₀) = (proj : UniversalCover x₀ → X) := (rfl)

/-- Forward evaluation of `UniversalCover.projHomeomorph x₀`. -/
@[simp, grind =] theorem projHomeomorph_apply [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x₀ : X) (e : UniversalCover x₀) : projHomeomorph x₀ e = proj e := (rfl)

/-- Inverse evaluation of `UniversalCover.projHomeomorph x₀`. -/
@[simp, grind =]
theorem projHomeomorph_symm_apply [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x₀ x : X) : (projHomeomorph x₀).symm x = simplyConnectedSection x₀ x := (rfl)

/-- `UniversalCover.projHomeomorph x₀` sends `basepointLift x₀` to `x₀`. -/
theorem projHomeomorph_basepointLift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x₀ : X) : projHomeomorph x₀ (basepointLift x₀ : UniversalCover x₀) = x₀ :=
  proj_basepointLift x₀

/-- For a locally path-connected and semilocally simply connected space `X`, the following are
equivalent:
1. `X` is simply connected;
2. `X` is nonempty and `proj : UniversalCover x₀ → X` is bijective for every `x₀ : X`;
3. `proj : UniversalCover x₀ → X` is a homeomorphism for some `x₀ : X`. -/
theorem simplyConnectedSpace_tfae [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] :
    List.TFAE
      [SimplyConnectedSpace X,
       Nonempty X ∧ ∀ x₀ : X, Function.Bijective (proj : UniversalCover x₀ → X),
       ∃ x₀ : X, IsHomeomorph (proj : UniversalCover x₀ → X)] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨PathConnectedSpace.nonempty, proj_bijective⟩
  tfae_have 2 → 3 := fun ⟨⟨x₀⟩, hbij⟩ ↦ ⟨x₀, continuous_proj x₀, isOpenMap_proj x₀, hbij x₀⟩
  tfae_have 3 → 1 := fun ⟨_, hhomeo⟩ ↦ hhomeo.homeomorph.toHomotopyEquiv.symm.simplyConnectedSpace
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (2)` from `simplyConnectedSpace_tfae`: a locally path-connected,
semilocally simply connected space `X` is simply connected iff `X` is nonempty and `proj` is
bijective at every basepoint. -/
theorem simplyConnectedSpace_iff_nonempty_and_forall_bijective_proj
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    SimplyConnectedSpace X ↔
      Nonempty X ∧ ∀ x₀ : X, Function.Bijective (proj : UniversalCover x₀ → X) :=
  (simplyConnectedSpace_tfae (X := X)).out 1 2

/-- Pairwise equivalence `(1) ↔ (3)` from `simplyConnectedSpace_tfae`: a locally path-connected,
semilocally simply connected space `X` is simply connected iff `proj : UniversalCover x₀ → X` is a
homeomorphism for some `x₀ : X`. -/
theorem simplyConnectedSpace_iff_exists_isHomeomorph_proj
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    SimplyConnectedSpace X ↔ ∃ x₀ : X, IsHomeomorph (proj : UniversalCover x₀ → X) :=
  (simplyConnectedSpace_tfae (X := X)).out 1 3

/-- Pairwise equivalence `(2) ↔ (3)` from `simplyConnectedSpace_tfae`. -/
theorem nonempty_and_forall_bijective_proj_iff_exists_isHomeomorph_proj
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    (Nonempty X ∧ ∀ x₀ : X, Function.Bijective (proj : UniversalCover x₀ → X)) ↔
      ∃ x₀ : X, IsHomeomorph (proj : UniversalCover x₀ → X) :=
  (simplyConnectedSpace_tfae (X := X)).out 2 3

/-- Positive `[Nontrivial]` witness: on the simply connected real line `ℝ`, the universal covering
projection `proj : UniversalCover (0 : ℝ) → ℝ` is bijective. -/
theorem proj_bijective_real_zero : Function.Bijective (proj : UniversalCover (0 : ℝ) → ℝ) :=
  proj_bijective 0

/-- Negative `[Nontrivial]` witness: on the unit circle `AddCircle (1 : ℝ)`, the universal covering
projection `proj : UniversalCover (0 : AddCircle (1 : ℝ)) → AddCircle (1 : ℝ)` is not injective. -/
theorem not_injective_proj_addCircle_zero :
    ¬ Function.Injective (proj : UniversalCover (0 : AddCircle (1 : ℝ)) → AddCircle (1 : ℝ)) := by
  intro hinj
  obtain ⟨g₁, g₂, hne⟩ := AddCircle.nontrivial_fundamentalGroup_zero 1 one_ne_zero
  apply hne
  apply (fiberEquivFundamentalGroup (0 : AddCircle (1 : ℝ))).symm.injective
  apply Subtype.ext
  apply hinj
  rw [((fiberEquivFundamentalGroup (0 : AddCircle (1 : ℝ))).symm g₁).property,
      ((fiberEquivFundamentalGroup (0 : AddCircle (1 : ℝ))).symm g₂).property]

end SimplyConnected

end TauCeti.UniversalCover
