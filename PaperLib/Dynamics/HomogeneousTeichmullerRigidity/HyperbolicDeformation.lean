module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.Geometry.Lie.Subgroup.Countable.Examples
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.ClosedSurface
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.Basic

/-!
# Hyperbolic Isometries, Mostow Rigidity Base Cases, and Teichmüller Sharpness

Foundations (under standard Lean axioms), base-case witnesses, and sharpness counterexamples for
Mostow–Prasad strong
rigidity of complete hyperbolic manifolds:

1. **Fundamental-group induction (`TauCeti.HyperbolicMetric`)**: `IsometryBetween` generalizes
   `TauCeti.HyperbolicMetric.Isometry` to distinct manifolds; `InducesFundamentalGroupIso`
   expresses realization of `φ : π₁(M₁, x₁) ≃* π₁(M₂, x₂)` up to a basepoint-change path.
2. **Base cases (`TauCeti`)**: identity realizations on every hyperbolic manifold (including `ℍ³`),
   2D conformal rigidity on closed connected boundaryless hyperbolic surfaces, and nontrivial
   self-isometry realizations on `ℍ³` via `TauCeti.UpperHalfSpace.similarity`.
3. **Dimension-$2$ Teichmüller & infinite-volume sharpness (`Dynamics`)**: Fricke–Teichmüller and
   modular once-punctured torus subgroups in `SL(2, ℝ)` with parabolic commutator trace `-2`, a
   four-set Ping-Pong freeness theorem yielding rank-$2$ freeness and unmarked non-conjugacy in
   `GL(2, ℝ)`, and cyclic scaling subgroups in `Isom(ℍⁿ)` (`n ≥ 2`) with distinct minimal
   hyperbolic translation lengths `log c₁ ≠ log c₂`.

## Main declarations

- `TauCeti.HyperbolicMetric.IsometryBetween`, `TauCeti.HyperbolicMetric.InducesFundamentalGroupIso`
- `TauCeti.exists_isometryBetween_refl_of_hyperbolicMetric`, `TauCeti.finrank_upperHalfSpace_three`,
  `TauCeti.exists_isometryBetween_upperHalfSpace_three`,
  `TauCeti.nonempty_isometry_of_conformal_hyperbolicMetric_surface`,
  `TauCeti.UpperHalfSpace.isomToHyperbolicIsometryBetween`,
  `TauCeti.inducesFundamentalGroupIso_upperHalfSpace_isom`,
  `TauCeti.exists_nontrivial_isometryBetween_upperHalfSpace_three`
- `Dynamics.teichPuncturedTorus{A,B,Subgroup}`, `Dynamics.modularPuncturedTorus{A,B,Subgroup}`,
  `Dynamics.freeGroup_lift_injective_of_pingPong`,
  `Dynamics.nonempty_mulEquiv_freeGroup_closure_of_pingPong`,
  `Dynamics.not_exists_gl2_conj_teichPuncturedTorus`,
  `Dynamics.exists_mulEquiv_not_gl2_conj_puncturedTorusSubgroups`
- `Dynamics.upperHalfSpaceScaling`, `Dynamics.ofReal_abs_log_div_height_le_riemannianEDist`,
  `Dynamics.ofReal_log_le_riemannianEDist_upperHalfSpaceScaling`,
  `Dynamics.riemannianEDist_upperHalfSpaceScaling_basePoint`,
  `Dynamics.nonempty_mulEquiv_zpowers_upperHalfSpaceScaling`,
  `Dynamics.exists_mulEquiv_not_isom_conj_upperHalfSpaceScaling`
-/

public section

open Bundle Manifold Matrix CategoryTheory
open scoped ContDiff ENNReal Manifold MatrixGroups

noncomputable section

/-! ### Section 1: Fundamental-group induction for hyperbolic isometries -/

namespace TauCeti.HyperbolicMetric

section FundamentalGroupHelpers

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem fgPathEquiv_refl {x : X} (α : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x) α = α := by
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
      ⟦Path.refl x⟧ = Iso.refl (FundamentalGroupoid.mk x) := by ext; rfl
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath, h, Iso.refl_conj]

private theorem fgPathEquiv_trans {x₀ x₁ x₂ : X} (p : Path x₀ x₁) (q : Path x₁ x₂)
    (α : FundamentalGroup X x₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans q) α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p α) := by
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x₂)).symm
      ⟦p.trans q⟧ =
      ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x₁)).symm ⟦p⟧) ≪≫
        ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x₁)
          (FundamentalGroupoid.mk x₂)).symm ⟦q⟧) := by ext; rfl
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath, h, Iso.trans_conj]

private theorem fgMap_conj (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁) (α : FundamentalGroup X x₀) :
    FundamentalGroup.map f x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath p α) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x₀ α) := by
  ext : 1
  have h := (FundamentalGroupoid.map f).map_conj
    ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x₁)).symm ⟦p⟧) α
  have hiso : (FundamentalGroupoid.map f).mapIso
      ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x₁)).symm ⟦p⟧) =
      (Groupoid.isoEquivHom (FundamentalGroupoid.mk (f x₀))
        (FundamentalGroupoid.mk (f x₁))).symm ⟦p.map f.continuous⟧ := by ext; rfl
  rwa [hiso] at h

private theorem fgMap_id {x : X} (α : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x α = α := by
  ext : 1; change α.asHom.map (ContinuousMap.id X) = α.asHom
  exact Quotient.inductionOn α.asHom fun p ↦ congrArg (Quotient.mk _) (by ext t; rfl)

private theorem fgMap_comp (f : C(X, Y)) (g : C(Y, Z)) {x : X} (α : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x α =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x α) := by
  ext : 1; change α.asHom.map (g.comp f) = (α.asHom.map f).map g
  exact Quotient.inductionOn α.asHom fun p ↦ congrArg (Quotient.mk _) (by ext t; rfl)

private theorem fgMap_eq_cast {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) {x : X} (α : FundamentalGroup X x) :
    FundamentalGroup.map f₂ x α =
      (congrFun (congrArg DFunLike.coe h) x) ▸ FundamentalGroup.map f₁ x α := by subst h; rfl

private theorem fgPathEquiv_cast {x₀ x₀' x₁ : X} (hx : x₀' = x₀) (p : Path x₀ x₁)
    (α : FundamentalGroup X x₀') :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast hx rfl) α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p (hx ▸ α) := by subst hx; rfl

private theorem fg_induces_congr {f g : C(X, Y)} (hfg : f = g) {x : X} {y : Y}
    {φ : FundamentalGroup X x ≃* FundamentalGroup Y y}
    (h : ∃ γ : Path y (f x), ∀ α, FundamentalGroup.map f x α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α)) :
    ∃ γ : Path y (g x), ∀ α, FundamentalGroup.map g x α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α) := hfg ▸ h

private theorem fg_induces_symm {f : C(X, Y)} {g : C(Y, X)} (hgf : g.comp f = ContinuousMap.id X)
    {x : X} {y : Y} {φ : FundamentalGroup X x ≃* FundamentalGroup Y y}
    (h : ∃ γ : Path y (f x), ∀ α, FundamentalGroup.map f x α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α)) :
    ∃ δ : Path x (g y), ∀ β, FundamentalGroup.map g y β =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ (φ.symm β) := by
  rcases h with ⟨γ, hγ⟩
  have hx : x = (g.comp f) x := (congrFun (congrArg DFunLike.coe hgf) x).symm
  refine ⟨(γ.symm.map g.continuous).cast hx rfl, fun β ↦ ?_⟩
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.map f x (φ.symm β)) = β := by
    rw [hγ (φ.symm β), MulEquiv.apply_symm_apply, ← fgPathEquiv_trans]; ext : 1
    have hγ' : (⟦γ.trans γ.symm⟧ : Path.Homotopic.Quotient y y) = ⟦Path.refl y⟧ :=
      Quotient.sound (Path.Homotopic.trans_symm γ)
    change (((Groupoid.isoEquivHom (FundamentalGroupoid.mk y)
      (FundamentalGroupoid.mk y)).symm ⟦γ.trans γ.symm⟧).conj β).asHom = β.asHom
    rw [hγ']; exact congrArg End.asHom (fgPathEquiv_refl β)
  conv_lhs => rw [← h2]
  rw [fgMap_conj, ← fgMap_comp, fgPathEquiv_cast hx, fgMap_eq_cast hgf.symm, fgMap_id]; rfl

private theorem fg_induces_trans {f : C(X, Y)} {g : C(Y, Z)} {x : X} {y : Y} {z : Z}
    {φ : FundamentalGroup X x ≃* FundamentalGroup Y y}
    {ψ : FundamentalGroup Y y ≃* FundamentalGroup Z z}
    (h₁ : ∃ γ₁ : Path y (f x), ∀ α, FundamentalGroup.map f x α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁ (φ α))
    (h₂ : ∃ γ₂ : Path z (g y), ∀ β, FundamentalGroup.map g y β =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂ (ψ β)) :
    ∃ γ : Path z ((g.comp f) x), ∀ α, FundamentalGroup.map (g.comp f) x α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ ((φ.trans ψ) α) := by
  rcases h₁ with ⟨γ₁, hγ₁⟩; rcases h₂ with ⟨γ₂, hγ₂⟩
  refine ⟨γ₂.trans (γ₁.map g.continuous), fun α ↦ ?_⟩
  rw [fgMap_comp, hγ₁, fgMap_conj, hγ₂, ← fgPathEquiv_trans, MulEquiv.trans_apply]

end FundamentalGroupHelpers

section IsometryBetween

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [PreconnectedSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [PreconnectedSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- A smooth Riemannian isometry between two hyperbolic manifolds `(M₁, g₁)` and `(M₂, g₂)`,
generalizing `TauCeti.HyperbolicMetric.Isometry` to distinct carriers. -/
abbrev IsometryBetween
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂)) :=
  @RiemannianIsometry E₁ _ _ H₁ _ E₂ _ _ H₂ _ I₁ I₂ M₁ M₂ _ _
    ⟨g₁.metric.toRiemannianMetric⟩ _ _ ⟨g₂.metric.toRiemannianMetric⟩

/-- A smooth Riemannian isometry `Φ : IsometryBetween g₁ g₂` **induces**
`φ : π₁(M₁, x₁) ≃* π₁(M₂, x₂)` if a basepoint-change path `γ` in `M₂` from `x₂` to `Φ x₁`
intertwines `Φ_*` with `φ`. -/
def InducesFundamentalGroupIso
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (Φ : IsometryBetween g₁ g₂) : Prop :=
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  ∃ γ : Path x₂ (Φ x₁), ∀ α : FundamentalGroup M₁ x₁,
    FundamentalGroup.map Φ.toDiffeomorph.toHomeomorph.toContinuousMap x₁ α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α)

/-- Definitional unfolding of `InducesFundamentalGroupIso`. -/
theorem inducesFundamentalGroupIso_def
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (Φ : IsometryBetween g₁ g₂) :
    InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ =
      (let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
       ∃ γ : Path x₂ (Φ x₁), ∀ α : FundamentalGroup M₁ x₁,
         FundamentalGroup.map Φ.toDiffeomorph.toHomeomorph.toContinuousMap x₁ α =
           FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α)) := (rfl)

/-- Characterization of `InducesFundamentalGroupIso`. -/
@[simp, grind =]
theorem inducesFundamentalGroupIso_iff
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (Φ : IsometryBetween g₁ g₂) :
    InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ ↔
      let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
      ∃ γ : Path x₂ (Φ x₁), ∀ α : FundamentalGroup M₁ x₁,
        FundamentalGroup.map Φ.toDiffeomorph.toHomeomorph.toContinuousMap x₁ α =
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ (φ α) := Iff.rfl

/-- The identity isometry induces the identity automorphism on `FundamentalGroup M₁ x₁`. -/
theorem inducesFundamentalGroupIso_refl
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (x₁ : M₁) :
    let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
    InducesFundamentalGroupIso g₁ g₁ x₁ x₁ (MulEquiv.refl _) (RiemannianIsometry.refl I₁ M₁) := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  rw [inducesFundamentalGroupIso_iff]
  refine fg_induces_congr (f := ContinuousMap.id M₁)
    (g := (RiemannianIsometry.refl I₁ M₁).toDiffeomorph.toHomeomorph.toContinuousMap)
    (by ext x; exact (RiemannianIsometry.refl_apply I₁ M₁ x).symm)
    ⟨Path.refl x₁, fun α ↦ by rw [fgMap_id, MulEquiv.refl_apply]; exact (fgPathEquiv_refl α).symm⟩

/-- Symmetry of `InducesFundamentalGroupIso`: if `Φ` induces `φ`, then `Φ.symm` induces `φ.symm`. -/
theorem inducesFundamentalGroupIso_symm
    {g₁ : HyperbolicMetric (I := I₁) (M := M₁)} {g₂ : HyperbolicMetric (I := I₂) (M := M₂)}
    {x₁ : M₁} {x₂ : M₂} {φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂}
    {Φ : IsometryBetween g₁ g₂} (h : InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ) :
    let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
    InducesFundamentalGroupIso g₂ g₁ x₂ x₁ φ.symm Φ.symm := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  rw [inducesFundamentalGroupIso_iff] at h ⊢
  exact fg_induces_symm (f := Φ.toDiffeomorph.toHomeomorph.toContinuousMap)
    (g := Φ.symm.toDiffeomorph.toHomeomorph.toContinuousMap)
    (by ext x; exact Φ.symm_apply_apply x) h

/-- Transitivity of `InducesFundamentalGroupIso`: composing isometries composes induced
fundamental-group isomorphisms. -/
theorem inducesFundamentalGroupIso_trans
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    {M₃ : Type*} [TopologicalSpace M₃] [T3Space M₃] [PreconnectedSpace M₃]
    [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]
    {g₁ : HyperbolicMetric (I := I₁) (M := M₁)} {g₂ : HyperbolicMetric (I := I₂) (M := M₂)}
    {g₃ : HyperbolicMetric (I := I₃) (M := M₃)} {x₁ : M₁} {x₂ : M₂} {x₃ : M₃}
    {φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂}
    {ψ : FundamentalGroup M₂ x₂ ≃* FundamentalGroup M₃ x₃}
    {Φ : IsometryBetween g₁ g₂} {Ψ : IsometryBetween g₂ g₃}
    (h₁ : InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ)
    (h₂ : InducesFundamentalGroupIso g₂ g₃ x₂ x₃ ψ Ψ) :
    let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun z : M₃ ↦ TangentSpace I₃ z) := ⟨g₃.metric.toRiemannianMetric⟩
    InducesFundamentalGroupIso g₁ g₃ x₁ x₃ (φ.trans ψ) (Φ.trans Ψ) := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun z : M₃ ↦ TangentSpace I₃ z) := ⟨g₃.metric.toRiemannianMetric⟩
  rw [inducesFundamentalGroupIso_iff] at h₁ h₂ ⊢
  exact fg_induces_congr
    (f := Ψ.toDiffeomorph.toHomeomorph.toContinuousMap.comp
      Φ.toDiffeomorph.toHomeomorph.toContinuousMap)
    (g := (Φ.trans Ψ).toDiffeomorph.toHomeomorph.toContinuousMap)
    (by ext x; exact (RiemannianIsometry.trans_apply Φ Ψ x).symm)
    (fg_induces_trans h₁ h₂)

end IsometryBetween

end TauCeti.HyperbolicMetric

/-! ### Section 2: Base cases (under standard Lean axioms) for Mostow rigidity -/

namespace TauCeti

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Base case 1 (identity realization):** on every hyperbolic manifold `(M, g)`, the identity
isometry is a `HyperbolicMetric.IsometryBetween g g` realizing `MulEquiv.refl` on `π₁(M, x)`. -/
theorem exists_isometryBetween_refl_of_hyperbolicMetric
    (g : HyperbolicMetric (I := I) (M := M)) (x : M) :
    ∃ Φ : HyperbolicMetric.IsometryBetween g g,
      HyperbolicMetric.InducesFundamentalGroupIso g g x x (MulEquiv.refl _) Φ := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.metric.toRiemannianMetric⟩
  exact ⟨RiemannianIsometry.refl I M, HyperbolicMetric.inducesFundamentalGroupIso_refl g x⟩

/-- **Base case 2 (2D conformal rigidity):** on a closed connected boundaryless surface
(`finrank ℝ E = 2`), two hyperbolic metrics conformal to a common smooth Riemannian metric are
equal and hence isometric via `HyperbolicMetric.Isometry`. -/
theorem nonempty_isometry_of_conformal_hyperbolicMetric_surface [I.Boundaryless] [CompactSpace M]
    (hE : Module.finrank ℝ E = 2)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (G₁ G₂ : HyperbolicMetric (I := I) (M := M)) {f₁ f₂ : M → ℝ}
    {hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁} {hf₁_pos : ∀ x, 0 < f₁ x}
    {hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂} {hf₂_pos : ∀ x, 0 < f₂ x}
    (h₁ : G₁.metric = g.rescale f₁ hf₁ hf₁_pos) (h₂ : G₂.metric = g.rescale f₂ hf₂ hf₂_pos) :
    Nonempty (HyperbolicMetric.Isometry G₁ G₂) := by
  obtain rfl := HyperbolicMetric.eq_of_metric_eq_rescale hE G₁ G₂ h₁ h₂
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨G₁.metric.toRiemannianMetric⟩
  exact ⟨RiemannianIsometry.refl I M⟩

/-- **Base case 2 (2D conformal rigidity with `π₁` realization):** two conformal hyperbolic metrics
on a closed connected boundaryless surface admit a `HyperbolicMetric.IsometryBetween` realizing
`MulEquiv.refl` on `π₁(M, x)`. -/
theorem exists_isometryBetween_of_conformal_hyperbolicMetric_surface
    [I.Boundaryless] [CompactSpace M] (hE : Module.finrank ℝ E = 2)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (G₁ G₂ : HyperbolicMetric (I := I) (M := M)) {f₁ f₂ : M → ℝ}
    {hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁} {hf₁_pos : ∀ x, 0 < f₁ x}
    {hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂} {hf₂_pos : ∀ x, 0 < f₂ x}
    (h₁ : G₁.metric = g.rescale f₁ hf₁ hf₁_pos) (h₂ : G₂.metric = g.rescale f₂ hf₂ hf₂_pos)
    (x : M) :
    ∃ Φ : HyperbolicMetric.IsometryBetween G₁ G₂,
      HyperbolicMetric.InducesFundamentalGroupIso G₁ G₂ x x (MulEquiv.refl _) Φ := by
  obtain rfl := HyperbolicMetric.eq_of_metric_eq_rescale hE G₁ G₂ h₁ h₂
  exact exists_isometryBetween_refl_of_hyperbolicMetric G₁ x

omit [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [IsManifold I ∞ M] in
private theorem riemannianIsometry_eq_of_bundle_eq
    {B₁ B₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x)} (h : B₁ = B₂) :
    @RiemannianIsometry E _ _ H _ E _ _ H _ I I M M _ _ B₁ _ _ B₁ =
      @RiemannianIsometry E _ _ H _ E _ _ H _ I I M M _ _ B₂ _ _ B₂ := by subst h; rfl

omit [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [IsManifold I ∞ M] in
private theorem cast_riemannianIsometry_toDiffeomorph
    {B₁ B₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x)} (h : B₁ = B₂)
    (Φ : @RiemannianIsometry E _ _ H _ E _ _ H _ I I M M _ _ B₁ _ _ B₁) :
    (@RiemannianIsometry.toDiffeomorph E _ _ H _ E _ _ H _ I I M M _ _ B₂ _ _ B₂
      (cast (riemannianIsometry_eq_of_bundle_eq h) Φ)) =
      @RiemannianIsometry.toDiffeomorph E _ _ H _ E _ _ H _ I I M M _ _ B₁ _ _ B₁ Φ := by
  subst h; rfl

end BaseCases

section UpperHalfSpaceBaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "J" => 𝓘(ℝ, WithLp 2 (E × ℝ))

private theorem upperHalfSpace_hyperbolicBundle_eq :
    (inferInstance : RiemannianBundle (fun x : UpperHalfSpace E ↦ TangentSpace J x)) =
      ⟨(UpperHalfSpace.hyperbolicMetric (E := E)).metric.toRiemannianMetric⟩ :=
  congrArg (fun g ↦ (⟨g⟩ : RiemannianBundle (fun x : UpperHalfSpace E ↦ TangentSpace J x)))
    UpperHalfSpace.hyperbolicMetric_toRiemannianMetric.symm

/-- View an element of `Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)` as a
`HyperbolicMetric.IsometryBetween` for `UpperHalfSpace.hyperbolicMetric`. -/
def UpperHalfSpace.isomToHyperbolicIsometryBetween (Φ : Isom J (UpperHalfSpace E)) :
    HyperbolicMetric.IsometryBetween
      (UpperHalfSpace.hyperbolicMetric (E := E)) (UpperHalfSpace.hyperbolicMetric (E := E)) :=
  cast (riemannianIsometry_eq_of_bundle_eq upperHalfSpace_hyperbolicBundle_eq) Φ

/-- Definitional characterization of `UpperHalfSpace.isomToHyperbolicIsometryBetween`. -/
theorem UpperHalfSpace.isomToHyperbolicIsometryBetween_def (Φ : Isom J (UpperHalfSpace E)) :
    let d := Φ.toDiffeomorph
    let _ : RiemannianBundle (fun x : UpperHalfSpace E ↦ TangentSpace J x) :=
      ⟨(UpperHalfSpace.hyperbolicMetric (E := E)).metric.toRiemannianMetric⟩
    (UpperHalfSpace.isomToHyperbolicIsometryBetween Φ).toDiffeomorph = d :=
  cast_riemannianIsometry_toDiffeomorph upperHalfSpace_hyperbolicBundle_eq Φ

/-- Every self-isometry of `UpperHalfSpace E` realizes any fundamental-group isomorphism on
`UpperHalfSpace E`, since `UpperHalfSpace E` is contractible and hence simply connected. -/
theorem inducesFundamentalGroupIso_upperHalfSpace_isom (Φ : Isom J (UpperHalfSpace E))
    (x₁ x₂ : UpperHalfSpace E)
    (φ : FundamentalGroup (UpperHalfSpace E) x₁ ≃* FundamentalGroup (UpperHalfSpace E) x₂) :
    HyperbolicMetric.InducesFundamentalGroupIso
      (UpperHalfSpace.hyperbolicMetric (E := E)) (UpperHalfSpace.hyperbolicMetric (E := E))
      x₁ x₂ φ (UpperHalfSpace.isomToHyperbolicIsometryBetween Φ) := by
  let _ : RiemannianBundle (fun y : UpperHalfSpace E ↦ TangentSpace J y) :=
    ⟨(UpperHalfSpace.hyperbolicMetric (E := E)).metric.toRiemannianMetric⟩
  exact ⟨PathConnectedSpace.somePath x₂ (UpperHalfSpace.isomToHyperbolicIsometryBetween Φ x₁),
    fun _ ↦ Subsingleton.elim _ _⟩

end UpperHalfSpaceBaseCases

/-- The real model space of the three-dimensional upper half-space model `ℍ³` has dimension `3`. -/
theorem finrank_upperHalfSpace_three :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 3 :=
  ModelGeometry.finrank_modelSpace .hyperbolic

/-- **Base case 1 (explicit `ℍ³` witness):** `UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` of real
dimension `3` is hyperbolic and admits an identity self-isometry realizing `MulEquiv.refl` on
`π₁(ℍ³, x)` at every basepoint `x`. -/
theorem exists_isometryBetween_upperHalfSpace_three :
    IsHyperbolic (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (M := UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)),
        ∃ Φ : HyperbolicMetric.IsometryBetween
            (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2)))
            (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))),
          HyperbolicMetric.InducesFundamentalGroupIso
            UpperHalfSpace.hyperbolicMetric UpperHalfSpace.hyperbolicMetric x x
            (MulEquiv.refl _) Φ :=
  ⟨UpperHalfSpace.isHyperbolic,
    fun x ↦ exists_isometryBetween_refl_of_hyperbolicMetric UpperHalfSpace.hyperbolicMetric x⟩

/-- **Base case 3 (nontrivial `ℍ³` self-isometry realization):** for every `0 < c` with `c ≠ 1`,
`UpperHalfSpace.similarity c hc .refl 0` yields a nontrivial (`Φ x ≠ x`)
`HyperbolicMetric.IsometryBetween` on `ℍ³` realizing `MulEquiv.refl` on `π₁(ℍ³, x)`. -/
theorem exists_nontrivial_isometryBetween_upperHalfSpace_three
    {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (x : UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ Φ : HyperbolicMetric.IsometryBetween
        (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2)))
        (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))),
      (let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
        ⟨(UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))).metric
          |>.toRiemannianMetric⟩
       Φ x ≠ x) ∧
        HyperbolicMetric.InducesFundamentalGroupIso
          UpperHalfSpace.hyperbolicMetric UpperHalfSpace.hyperbolicMetric x x
          (MulEquiv.refl _) Φ := by
  let S : Isom 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
    UpperHalfSpace.similarity c hc (.refl ℝ (EuclideanSpace ℝ (Fin 2))) 0
  have hSx : S x ≠ x := fun hEq ↦ hc1 <| mul_right_cancel₀ (UpperHalfSpace.height_pos x).ne' <| by
    have hht := congrArg UpperHalfSpace.height hEq
    simp only [S, UpperHalfSpace.height_similarity_apply] at hht; simpa [one_mul] using hht
  refine ⟨UpperHalfSpace.isomToHyperbolicIsometryBetween S, ?_,
    inducesFundamentalGroupIso_upperHalfSpace_isom S x x (MulEquiv.refl _)⟩
  have heq : (let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦
      TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
      ⟨(UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))).metric.toRiemannianMetric⟩
    UpperHalfSpace.isomToHyperbolicIsometryBetween S x) = S x :=
    congrArg (fun d ↦ d x) (UpperHalfSpace.isomToHyperbolicIsometryBetween_def S)
  simpa only [heq] using hSx

end TauCeti

/-! ### Section 3: Fricke–Teichmüller deformation family and Ping-Pong freeness -/

namespace Dynamics

section FrickeTeichmuller

private theorem teich_den_ne_zero {r : ℝ} (hr : 1 < r) :
    r ≠ 0 ∧ r ^ 2 - 1 ≠ 0 ∧ r - r⁻¹ ≠ 0 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hsq : r ^ 2 - 1 ≠ 0 := by nlinarith
  exact ⟨hr0, hsq, by rw [show r - r⁻¹ = (r ^ 2 - 1) / r by field_simp]; exact div_ne_zero hsq hr0⟩

/-- First generator `diag(r, r⁻¹) ∈ SL(2, ℝ)` of the Fricke–Teichmüller family (`1 < r`). -/
def teichPuncturedTorusA (r : ℝ) (hr : 1 < r) : SL(2, ℝ) :=
  ⟨Matrix.of ![![r, 0], ![0, r⁻¹]], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (teich_den_ne_zero hr).1]⟩

/-- Definitional unfolding of `teichPuncturedTorusA`. -/
theorem teichPuncturedTorusA_def (r : ℝ) (hr : 1 < r) :
    (teichPuncturedTorusA r hr).val = Matrix.of ![![r, 0], ![0, r⁻¹]] := (rfl)

/-- Matrix entry formula for `Dynamics.teichPuncturedTorusA`. -/
@[simp, grind =]
theorem teichPuncturedTorusA_apply (r : ℝ) (hr : 1 < r) (i j : Fin 2) :
    (teichPuncturedTorusA r hr).val i j = ![![r, 0], ![0, r⁻¹]] i j := (rfl)

/-- Second generator `(r - r⁻¹)⁻¹ • ![![r + r⁻¹, 2], ![2, r + r⁻¹]] ∈ SL(2, ℝ)` of the
Fricke–Teichmüller once-punctured hyperbolic torus family (`1 < r`). -/
def teichPuncturedTorusB (r : ℝ) (hr : 1 < r) : SL(2, ℝ) :=
  ⟨(1 / (r - r⁻¹)) • Matrix.of ![![r + r⁻¹, 2], ![2, r + r⁻¹]], by
    obtain ⟨hr0, hsq, _⟩ := teich_den_ne_zero hr
    have hdiff : r - r⁻¹ = (r ^ 2 - 1) / r := by field_simp
    simp only [Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_div, hdiff]
    field_simp [hr0, hsq]; ring⟩

/-- Definitional unfolding of `teichPuncturedTorusB`. -/
theorem teichPuncturedTorusB_def (r : ℝ) (hr : 1 < r) :
    (teichPuncturedTorusB r hr).val =
      (1 / (r - r⁻¹)) • Matrix.of ![![r + r⁻¹, 2], ![2, r + r⁻¹]] := (rfl)

/-- Matrix entry formula for `Dynamics.teichPuncturedTorusB`. -/
@[simp, grind =]
theorem teichPuncturedTorusB_apply (r : ℝ) (hr : 1 < r) (i j : Fin 2) :
    (teichPuncturedTorusB r hr).val i j =
      (![![r + r⁻¹, 2], ![2, r + r⁻¹]] i j) / (r - r⁻¹) := by
  simp [teichPuncturedTorusB_def, div_eq_inv_mul]

/-- Subgroup of `SL(2, ℝ)` generated by `teichPuncturedTorusA r hr` and
`teichPuncturedTorusB r hr`. -/
def teichPuncturedTorusSubgroup (r : ℝ) (hr : 1 < r) : Subgroup (SL(2, ℝ)) :=
  Subgroup.closure {teichPuncturedTorusA r hr, teichPuncturedTorusB r hr}

/-- Definitional unfolding of `teichPuncturedTorusSubgroup`. -/
theorem teichPuncturedTorusSubgroup_def (r : ℝ) (hr : 1 < r) :
    teichPuncturedTorusSubgroup r hr =
      Subgroup.closure {teichPuncturedTorusA r hr, teichPuncturedTorusB r hr} := (rfl)

/-- The first generator `teichPuncturedTorusA r hr` belongs to
`teichPuncturedTorusSubgroup r hr`. -/
theorem teichPuncturedTorusA_mem_subgroup (r : ℝ) (hr : 1 < r) :
    teichPuncturedTorusA r hr ∈ teichPuncturedTorusSubgroup r hr :=
  Subgroup.subset_closure (by simp)

/-- The second generator `teichPuncturedTorusB r hr` belongs to
`teichPuncturedTorusSubgroup r hr`. -/
theorem teichPuncturedTorusB_mem_subgroup (r : ℝ) (hr : 1 < r) :
    teichPuncturedTorusB r hr ∈ teichPuncturedTorusSubgroup r hr :=
  Subgroup.subset_closure (by simp)

/-- The trace of `teichPuncturedTorusA r hr` is `r + r⁻¹`. -/
@[simp, grind =]
theorem trace_teichPuncturedTorusA (r : ℝ) (hr : 1 < r) :
    Matrix.trace (teichPuncturedTorusA r hr).val = r + r⁻¹ := by
      simp [Matrix.trace, Fin.sum_univ_two]

/-- The trace of `teichPuncturedTorusB r hr` is `2 * (r + r⁻¹) / (r - r⁻¹)`. -/
@[simp, grind =]
theorem trace_teichPuncturedTorusB (r : ℝ) (hr : 1 < r) :
    Matrix.trace (teichPuncturedTorusB r hr).val = 2 * (r + r⁻¹) / (r - r⁻¹) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, teichPuncturedTorusB_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The commutator `[A(r), B(r)]` has trace `-2` (parabolic cusp element) for every `1 < r`. -/
theorem trace_commutator_teichPuncturedTorus (r : ℝ) (hr : 1 < r) :
    Matrix.trace (teichPuncturedTorusA r hr * teichPuncturedTorusB r hr *
      (teichPuncturedTorusA r hr)⁻¹ * (teichPuncturedTorusB r hr)⁻¹).val = -2 := by
  obtain ⟨hr0, hsq, _⟩ := teich_den_ne_zero hr
  have hdiff : r - r⁻¹ = (r ^ 2 - 1) / r := by field_simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, teichPuncturedTorusA_apply, teichPuncturedTorusB_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdiff]
  field_simp [hr0, hsq]; ring

private theorem trace_gl2_conj (g : GL (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (g.val * M * (g⁻¹).val) = Matrix.trace M := by
  rw [Matrix.trace_mul_cycle, show (g⁻¹).val * g.val = 1 from by simp, Matrix.one_mul]

/-- **Marked Teichmüller non-rigidity in dimension `2`:** for distinct parameters `1 < r₁` and
`1 < r₂`, `teichPuncturedTorusA r₁ hr₁` and `teichPuncturedTorusA r₂ hr₂` are not conjugate in
`GL(2, ℝ)`, even up to sign. -/
theorem not_exists_gl2_conj_teichPuncturedTorus {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hr₂ : 1 < r₂)
    (hne : r₁ ≠ r₂) :
    ¬ ∃ g : GL (Fin 2) ℝ,
      g.val * (teichPuncturedTorusA r₁ hr₁).val * (g⁻¹).val = (teichPuncturedTorusA r₂ hr₂).val ∨
      g.val * (teichPuncturedTorusA r₁ hr₁).val * (g⁻¹).val =
        -(teichPuncturedTorusA r₂ hr₂).val := by
  have hp1 : 0 < r₁ := zero_lt_one.trans hr₁
  have hp2 : 0 < r₂ := zero_lt_one.trans hr₂
  rintro ⟨g, h | h⟩
  · have htr := congrArg Matrix.trace h
    rw [trace_gl2_conj, trace_teichPuncturedTorusA, trace_teichPuncturedTorusA] at htr
    have hmul := congrArg (fun t ↦ r₁ * r₂ * t) htr
    have h1 : r₁ * r₂ * (r₁ + r₁⁻¹) = r₁ * r₁ * r₂ + r₂ := by field_simp [hp1.ne']
    have h2 : r₁ * r₂ * (r₂ + r₂⁻¹) = r₁ * r₂ * r₂ + r₁ := by field_simp [hp2.ne']
    rcases mul_eq_zero.mp (show (r₁ - r₂) * (r₁ * r₂ - 1) = 0 by linarith) with hsub | _
    · exact hne (sub_eq_zero.mp hsub)
    · nlinarith
  · have htr := congrArg Matrix.trace h
    rw [trace_gl2_conj, Matrix.trace_neg, trace_teichPuncturedTorusA,
      trace_teichPuncturedTorusA] at htr
    have : 0 < r₁⁻¹ := inv_pos.mpr hp1
    have : 0 < r₂⁻¹ := inv_pos.mpr hp2
    linarith

/-- First generator `![![1, 1], ![1, 2]] ∈ SL(2, ℝ)` of the modular punctured torus subgroup. -/
def modularPuncturedTorusA : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 1], ![1, 2]], by norm_num [Matrix.det_fin_two]⟩

/-- Definitional unfolding of `modularPuncturedTorusA`. -/
theorem modularPuncturedTorusA_def :
    modularPuncturedTorusA.val = Matrix.of ![![1, 1], ![1, 2]] := (rfl)

/-- Matrix entry formula for `Dynamics.modularPuncturedTorusA`. -/
@[simp, grind =]
theorem modularPuncturedTorusA_apply (i j : Fin 2) :
    modularPuncturedTorusA.val i j = ![![1, 1], ![1, 2]] i j := (rfl)

/-- Second generator `![![1, -1], ![-1, 2]] ∈ SL(2, ℝ)` of the modular punctured torus subgroup. -/
def modularPuncturedTorusB : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, -1], ![-1, 2]], by norm_num [Matrix.det_fin_two]⟩

/-- Definitional unfolding of `modularPuncturedTorusB`. -/
theorem modularPuncturedTorusB_def :
    modularPuncturedTorusB.val = Matrix.of ![![1, -1], ![-1, 2]] := (rfl)

/-- Matrix entry formula for `Dynamics.modularPuncturedTorusB`. -/
@[simp, grind =]
theorem modularPuncturedTorusB_apply (i j : Fin 2) :
    modularPuncturedTorusB.val i j = ![![1, -1], ![-1, 2]] i j := (rfl)

/-- The modular once-punctured torus subgroup `⟨modularPuncturedTorusA, modularPuncturedTorusB⟩`
of `SL(2, ℝ)`. -/
def modularPuncturedTorusSubgroup : Subgroup (SL(2, ℝ)) :=
  Subgroup.closure {modularPuncturedTorusA, modularPuncturedTorusB}

/-- Definitional unfolding of `modularPuncturedTorusSubgroup`. -/
theorem modularPuncturedTorusSubgroup_def :
    modularPuncturedTorusSubgroup =
      Subgroup.closure {modularPuncturedTorusA, modularPuncturedTorusB} := (rfl)

/-- The modular once-punctured torus subgroup lies inside `TauCeti.Lie.integralSL2Subgroup`. -/
theorem modularPuncturedTorusSubgroup_le_integralSL2Subgroup :
    modularPuncturedTorusSubgroup ≤ TauCeti.Lie.integralSL2Subgroup := by
  rw [modularPuncturedTorusSubgroup_def, Subgroup.closure_le]
  intro M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  change M ∈ TauCeti.Lie.integralSL2Subgroup; rw [TauCeti.Lie.mem_integralSL2Subgroup]
  rcases hM with rfl | rfl
  · exact ⟨⟨Matrix.of ![![1, 1], ![1, 2]], by decide⟩, by
      ext i j; fin_cases i <;> fin_cases j <;>
        (change (Int.castRingHom ℝ) _ = _; simp [modularPuncturedTorusA_apply])⟩
  · exact ⟨⟨Matrix.of ![![1, -1], ![-1, 2]], by decide⟩, by
      ext i j; fin_cases i <;> fin_cases j <;>
        (change (Int.castRingHom ℝ) _ = _; simp [modularPuncturedTorusB_apply])⟩

/-- Every matrix in `modularPuncturedTorusSubgroup` has integer trace. -/
theorem exists_int_trace_of_mem_modularPuncturedTorusSubgroup {M : SL(2, ℝ)}
    (hM : M ∈ modularPuncturedTorusSubgroup) : ∃ k : ℤ, Matrix.trace M.val = (k : ℝ) := by
  obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup M).mp
    (modularPuncturedTorusSubgroup_le_integralSL2Subgroup hM)
  exact ⟨Matrix.trace γ.val, by
    rw [← hγ]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe]⟩

/-- The commutator `[A, B]` of the modular once-punctured torus generators has trace `-2`. -/
theorem trace_commutator_modularPuncturedTorus :
    Matrix.trace (modularPuncturedTorusA * modularPuncturedTorusB *
      modularPuncturedTorusA⁻¹ * modularPuncturedTorusB⁻¹).val = -2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, modularPuncturedTorusA_apply, modularPuncturedTorusB_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end FrickeTeichmuller

section PingPong

private def pingPongEval {G : Type*} [Group G] (a b : G) (p : Bool × Bool) : G :=
  cond p.2 (if p.1 then a else b) (if p.1 then a else b)⁻¹

private def pingPongSet {X : Type*} (X₀pos X₀neg X₁pos X₁neg : Set X) : Bool × Bool → Set X
  | (true, true) => X₀pos | (true, false) => X₀neg
  | (false, true) => X₁pos | (false, false) => X₁neg

private theorem pingPong_word_mem {G X : Type*} [Group G] [MulAction G X]
    {a b : G} {S : Bool × Bool → Set X}
    (hmap : ∀ p q : Bool × Bool, q ≠ (p.1, !p.2) → ∀ x ∈ S q, pingPongEval a b p • x ∈ S p) :
    ∀ (L : List (Bool × Bool)) (p : Bool × Bool) (L' : List (Bool × Bool)),
      L = p :: L' → (∀ L₁ L₂ r, L ≠ L₁ ++ r :: (r.1, !r.2) :: L₂) →
        ∀ q : Bool × Bool, (∀ r, L.getLast? = some r → q ≠ (r.1, !r.2)) →
          ∀ x ∈ S q, (L.map (pingPongEval a b)).prod • x ∈ S p := by
  intro L; induction L with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro p L' hEq hno q hq x hx; cases hEq
    cases tl with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hmap hd q (hq hd rfl) x hx
    | cons hd2 tl2 =>
      rw [List.map_cons, List.prod_cons, mul_smul]
      exact hmap hd hd2 (fun hb ↦ hno [] tl2 hd (by simp [hb])) _
        (ih hd2 tl2 rfl (fun L₁ L₂ r hb ↦
          hno (hd :: L₁) L₂ r (by simpa [List.cons_append] using congrArg (List.cons hd) hb))
          q (fun r hr ↦ hq r (by simpa using hr)) x hx)

section GeneralPingPong

variable {G X : Type*} [Group G] [MulAction G X] {a b : G} {X₀pos X₀neg X₁pos X₁neg : Set X}
  (h0p : X₀pos.Nonempty) (h0n : X₀neg.Nonempty) (h1p : X₁pos.Nonempty) (h1n : X₁neg.Nonempty)
  (hd0p0n : Disjoint X₀pos X₀neg) (hd0p1p : Disjoint X₀pos X₁pos)
  (hd0p1n : Disjoint X₀pos X₁neg) (hd0n1p : Disjoint X₀neg X₁pos)
  (hd0n1n : Disjoint X₀neg X₁neg) (hd1p1n : Disjoint X₁pos X₁neg)
  (ha : ∀ x ∈ X₀pos ∪ X₁pos ∪ X₁neg, a • x ∈ X₀pos)
  (ha_inv : ∀ x ∈ X₀neg ∪ X₁pos ∪ X₁neg, a⁻¹ • x ∈ X₀neg)
  (hb : ∀ x ∈ X₀pos ∪ X₀neg ∪ X₁pos, b • x ∈ X₁pos)
  (hb_inv : ∀ x ∈ X₀pos ∪ X₀neg ∪ X₁neg, b⁻¹ • x ∈ X₁neg)

include h0p h0n h1p h1n hd0p0n hd0p1p hd0p1n hd0n1p hd0n1n hd1p1n ha ha_inv hb hb_inv

/-- **Four-set Ping-Pong theorem:** if `G` acts on `X` with four pairwise disjoint nonempty subsets
`X₀pos, X₀neg, X₁pos, X₁neg` satisfying the Ping-Pong inclusion conditions for `a, a⁻¹, b, b⁻¹`,
then `FreeGroup.lift (fun i : Bool ↦ if i then a else b)` is injective. -/
theorem freeGroup_lift_injective_of_pingPong :
    Function.Injective (FreeGroup.lift (fun i : Bool ↦ if i then a else b)) := by
  let S := pingPongSet X₀pos X₀neg X₁pos X₁neg
  have hS_ne : ∀ p : Bool × Bool, (S p).Nonempty := by rintro ⟨_ | _, _ | _⟩ <;> assumption
  have hS_disj : ∀ p q : Bool × Bool, p ≠ q → Disjoint (S p) (S q) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hne <;> dsimp only [S, pingPongSet]
    all_goals
      first
        | exact absurd rfl hne
        | exact hd0p0n | exact hd0p0n.symm | exact hd0p1p | exact hd0p1p.symm
        | exact hd0p1n | exact hd0p1n.symm | exact hd0n1p | exact hd0n1p.symm
        | exact hd0n1n | exact hd0n1n.symm | exact hd1p1n | exact hd1p1n.symm
  have hS_map : ∀ p q : Bool × Bool, q ≠ (p.1, !p.2) → ∀ x ∈ S q,
      pingPongEval a b p • x ∈ S p := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hne x hx
    all_goals dsimp only [S, pingPongSet, pingPongEval] at hx ⊢
    all_goals
      first
        | exact absurd rfl hne | exact ha x (by simp [hx]) | exact ha_inv x (by simp [hx])
        | exact hb x (by simp [hx]) | exact hb_inv x (by simp [hx])
  rw [injective_iff_map_eq_one]; intro w hw; rw [← FreeGroup.toWord_eq_nil_iff]
  cases hL : w.toWord with
  | nil => rfl
  | cons p tl =>
    exfalso
    have hno : ∀ L₁ L₂ r, p :: tl ≠ L₁ ++ r :: (r.1, !r.2) :: L₂ := fun L₁ L₂ r heq ↦
      FreeGroup.reduce.not ((hL ▸ FreeGroup.reduce_toWord w).trans heq)
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (by simp : (p :: tl).getLast? ≠ none)
    have ⟨q, hqp, hqr⟩ : ∃ q : Bool × Bool, q ≠ p ∧ q ≠ (r.1, !r.2) := by
      rcases p with ⟨p1, p2⟩; rcases r with ⟨r1, r2⟩
      by_cases h1 : p1 = r1
      · exact ⟨(!p1, true), by simp, by subst h1; simp⟩
      · exact ⟨(r1, r2), fun heq ↦ h1 (congrArg Prod.fst heq).symm, by simp⟩
    obtain ⟨x, hx⟩ := hS_ne q
    have hact := pingPong_word_mem hS_map (p :: tl) p tl rfl hno q
      (fun r' hr' ↦ by rw [← Option.some.inj (hr.symm.trans hr')]; exact hqr) x hx
    have heval : ((p :: tl).map (pingPongEval a b)).prod =
        FreeGroup.lift (fun i : Bool ↦ if i then a else b) w := by
      conv_rhs => rw [← FreeGroup.mk_toWord (x := w), hL, FreeGroup.lift_mk]
      rfl
    rw [heval, hw, one_smul] at hact
    exact Set.disjoint_left.mp (hS_disj q p hqp) hx hact

/-- **Ping-Pong free-subgroup equivalence:** under the four-set Ping-Pong hypotheses,
`Subgroup.closure {a, b}` is isomorphic to `FreeGroup Bool`. -/
theorem nonempty_mulEquiv_freeGroup_closure_of_pingPong :
    Nonempty (FreeGroup Bool ≃* Subgroup.closure ({a, b} : Set G)) := by
  let f : Bool → G := fun i ↦ if i then a else b
  have hinj := freeGroup_lift_injective_of_pingPong h0p h0n h1p h1n hd0p0n hd0p1p hd0p1n
    hd0n1p hd0n1n hd1p1n ha ha_inv hb hb_inv
  have hrange : (FreeGroup.lift f).range = Subgroup.closure ({a, b} : Set G) := by
    rw [FreeGroup.range_lift_eq_closure]; congr 1; ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    exact ⟨by rintro ⟨_ | _, rfl⟩ <;> simp, by
      rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩⟩
  exact ⟨(MulEquiv.ofBijective _ ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
    (FreeGroup.lift f).rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hrange)⟩

end GeneralPingPong

private theorem sl2_smul_apply (M : SL(2, ℝ)) (v : Fin 2 → ℝ) (i : Fin 2) :
    (M • v) i = M.val i 0 * v 0 + M.val i 1 * v 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The modular once-punctured torus subgroup is free of rank `2`. -/
theorem nonempty_mulEquiv_freeGroup_modularPuncturedTorusSubgroup :
    Nonempty (FreeGroup Bool ≃* modularPuncturedTorusSubgroup) := by
  let X₀pos : Set (Fin 2 → ℝ) := {v | 0 < v 0 * v 1 ∧ |v 0| < |v 1|}
  let X₀neg : Set (Fin 2 → ℝ) := {v | v 0 * v 1 < 0 ∧ |v 1| < |v 0|}
  let X₁pos : Set (Fin 2 → ℝ) := {v | v 0 * v 1 < 0 ∧ |v 0| < |v 1|}
  let X₁neg : Set (Fin 2 → ℝ) := {v | 0 < v 0 * v 1 ∧ |v 1| < |v 0|}
  have hstep : ∀ {x y : ℝ}, (0 < x * y ∨ |x| < |y|) →
      0 < (x + y) * (x + 2 * y) ∧ |x + y| < |x + 2 * y| := by
    intro x y h
    have hxy : 0 < x * y + y ^ 2 := by
      rcases h with h1 | h2
      · nlinarith [sq_pos_of_ne_zero (show y ≠ 0 from fun hy ↦ by simp [hy] at h1)]
      · nlinarith [sq_nonneg (x + y), show x ^ 2 < y ^ 2 by simpa [sq_abs] using sq_lt_sq.mpr h2]
    exact ⟨by nlinarith [sq_nonneg (x + y)], sq_lt_sq.mp (by
      nlinarith [sq_pos_of_ne_zero (show y ≠ 0 from fun hy ↦ by simp [hy] at hxy)])⟩
  refine nonempty_mulEquiv_freeGroup_closure_of_pingPong
    (X₀pos := X₀pos) (X₀neg := X₀neg) (X₁pos := X₁pos) (X₁neg := X₁neg)
    ⟨![1, 2], by norm_num [X₀pos]⟩ ⟨![2, -1], by norm_num [X₀neg]⟩
    ⟨![1, -2], by norm_num [X₁pos]⟩ ⟨![2, 1], by norm_num [X₁neg]⟩
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1]) ?_ ?_ ?_ ?_
  · intro v hv; dsimp only [X₀pos, Set.mem_ofPred_eq]
    have h0 : (modularPuncturedTorusA • v) 0 = v 0 + v 1 := by simp [sl2_smul_apply]
    have h1 : (modularPuncturedTorusA • v) 1 = v 0 + 2 * v 1 := by simp [sl2_smul_apply]
    rw [h0, h1]; exact hstep (by rcases hv with (⟨h, _⟩ | ⟨_, h⟩) | ⟨h, _⟩ <;> tauto)
  · intro v hv; dsimp only [X₀neg, Set.mem_ofPred_eq]
    have h0 : (modularPuncturedTorusA⁻¹ • v) 0 = -v 1 + 2 * v 0 := by
      simp [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; ring
    have h1 : (modularPuncturedTorusA⁻¹ • v) 1 = -(-v 1 + v 0) := by
      simp [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have hs := hstep (x := -v 1) (y := v 0) (by
      rcases hv with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h⟩
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by simpa [abs_neg] using h))
    rw [h0, h1, mul_neg, neg_lt_zero, abs_neg]; exact ⟨by linarith [hs.1], hs.2⟩
  · intro v hv; dsimp only [X₁pos, Set.mem_ofPred_eq]
    have h0 : (modularPuncturedTorusB • v) 0 = -(-v 0 + v 1) := by simp [sl2_smul_apply]; ring
    have h1 : (modularPuncturedTorusB • v) 1 = -v 0 + 2 * v 1 := by simp [sl2_smul_apply]
    have hs := hstep (x := -v 0) (y := v 1) (by
      rcases hv with (⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · exact Or.inr (by simpa [abs_neg] using h)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith))
    rw [h0, h1, neg_mul, neg_lt_zero, abs_neg]; exact hs
  · intro v hv; dsimp only [X₁neg, Set.mem_ofPred_eq]
    have h0 : (modularPuncturedTorusB⁻¹ • v) 0 = v 1 + 2 * v 0 := by
      simp [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; ring
    have h1 : (modularPuncturedTorusB⁻¹ • v) 1 = v 1 + v 0 := by
      simp [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; ring
    have hs := hstep (x := v 1) (y := v 0) (by
      rcases hv with (⟨h, _⟩ | ⟨_, h⟩) | ⟨h, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inr h
      · exact Or.inl (by linarith))
    rw [h0, h1]; exact ⟨by linarith [hs.1], hs.2⟩

private theorem teich_pingPong_cone {r p q : ℝ} (hr : 1 < r) (hpq : 0 < p * q) :
    let d := r - r⁻¹; let u := (p + r⁻¹ * q) / d; let v := (r⁻¹ * p + q) / d
    0 < u * v ∧ |v| < r * |u| ∧ |u| < r * |v| := by
  have hrp : 0 < r := zero_lt_one.trans hr; have hri : 0 < r⁻¹ := inv_pos.mpr hrp
  have hd : 0 < r - r⁻¹ := by
    rw [show r - r⁻¹ = (r ^ 2 - 1) / r by field_simp]; exact div_pos (by nlinarith) hrp
  have hbd : ∀ {a b : ℝ}, 0 < a * b → |r⁻¹ * a + b| < r * |a + r⁻¹ * b| := fun {a b} hab ↦ by
    have h1 : (r * (a + r⁻¹ * b)) ^ 2 - (r⁻¹ * a + b) ^ 2 =
        (r - r⁻¹) * ((r + r⁻¹) * a ^ 2 + 2 * (a * b)) := by field_simp [hrp.ne']; ring
    have h2 : 0 < (r - r⁻¹) * ((r + r⁻¹) * a ^ 2 + 2 * (a * b)) :=
      mul_pos hd (by have := mul_nonneg (add_pos hrp hri).le (sq_nonneg a); linarith)
    simpa [abs_mul, abs_of_pos hrp] using
      sq_lt_sq.mp (show (r⁻¹ * a + b) ^ 2 < (r * (a + r⁻¹ * b)) ^ 2 by linarith)
  intro d u v; refine ⟨?_, ?_, ?_⟩
  · have hnum : 0 < (p + r⁻¹ * q) * (r⁻¹ * p + q) := by
      have := mul_nonneg hri.le (sq_nonneg p); have := mul_nonneg hri.le (sq_nonneg q)
      have : 0 < (1 + r⁻¹ ^ 2) * (p * q) := mul_pos (by positivity) hpq; nlinarith
    simpa [u, v, div_mul_div_comm, sq] using div_pos hnum (sq_pos_of_pos hd)
  · simp only [u, v, d, abs_div, abs_of_pos hd, mul_div_assoc', div_lt_div_iff_of_pos_right hd]
    exact hbd hpq
  · simp only [u, v, d, abs_div, abs_of_pos hd, mul_div_assoc', div_lt_div_iff_of_pos_right hd]
    simpa [add_comm] using hbd (mul_comm p q ▸ hpq)

private theorem teich_prod_pos {r x y : ℝ} (hr : 1 < r)
    (h : r * |y| < |x| ∨ r * |x| < |y| ∨ 0 < x * y) : 0 < (r * x + y) * (x + r * y) := by
  have hrp : 0 < r := zero_lt_one.trans hr
  have hxy : -(|x| * |y|) ≤ x * y := by simpa [abs_mul] using neg_abs_le (x * y)
  have hexp : (r * x + y) * (x + r * y) = r * |x| ^ 2 + r * |y| ^ 2 + (r ^ 2 + 1) * (x * y) := by
    simp only [sq_abs]; ring
  rw [hexp]
  have hy := le_mul_of_one_le_left (abs_nonneg y) hr.le
  have hx := le_mul_of_one_le_left (abs_nonneg x) hr.le
  rcases h with h1 | h2 | h3
  · have := mul_pos (show 0 < |x| - r * |y| by linarith) (show 0 < r * |x| - |y| by linarith)
    nlinarith [sq_nonneg r]
  · have := mul_pos_of_neg_of_neg (show |x| - r * |y| < 0 by linarith)
      (show r * |x| - |y| < 0 by linarith)
    nlinarith [sq_nonneg r]
  · have := mul_nonneg hrp.le (sq_nonneg |x|); have := mul_nonneg hrp.le (sq_nonneg |y|)
    have : 0 < (r ^ 2 + 1) * (x * y) := mul_pos (by positivity) h3; linarith

/-- Every Fricke–Teichmüller subgroup `teichPuncturedTorusSubgroup r hr` (`1 < r`) is free of
rank `2`. -/
theorem nonempty_mulEquiv_freeGroup_teichPuncturedTorusSubgroup (r : ℝ) (hr : 1 < r) :
    Nonempty (FreeGroup Bool ≃* teichPuncturedTorusSubgroup r hr) := by
  have hrp : 0 < r := zero_lt_one.trans hr; have hri : 0 < r⁻¹ := inv_pos.mpr hrp
  have hd : r - r⁻¹ ≠ 0 := (teich_den_ne_zero hr).2.2
  let Y₀pos : Set (Fin 2 → ℝ) := {v | r * |v 1| < |v 0|}
  let Y₀neg : Set (Fin 2 → ℝ) := {v | r * |v 0| < |v 1|}
  let Y₁pos : Set (Fin 2 → ℝ) := {v | 0 < v 0 * v 1 ∧ |v 1| < r * |v 0| ∧ |v 0| < r * |v 1|}
  let Y₁neg : Set (Fin 2 → ℝ) := {v | v 0 * v 1 < 0 ∧ |v 1| < r * |v 0| ∧ |v 0| < r * |v 1|}
  refine nonempty_mulEquiv_freeGroup_closure_of_pingPong
    (X₀pos := Y₀pos) (X₀neg := Y₀neg) (X₁pos := Y₁pos) (X₁neg := Y₁neg)
    ⟨![r + 1, 1], by simp [Y₀pos, abs_of_pos (by linarith : 0 < r + 1)]⟩
    ⟨![1, r + 1], by simp [Y₀neg, abs_of_pos (by linarith : 0 < r + 1)]⟩
    ⟨![1, 1], by simp [Y₁pos, hr]⟩ ⟨![1, -1], by simp [Y₁neg, hr]⟩
    (Set.disjoint_left.mpr fun v h1 h2 ↦ by
      dsimp only [Y₀pos, Y₀neg, Set.mem_ofPred_eq] at h1 h2
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)])
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Y₀pos, Y₁pos, Set.mem_ofPred_eq] at h1 h2; linarith)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Y₀pos, Y₁neg, Set.mem_ofPred_eq] at h1 h2; linarith)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Y₀neg, Y₁pos, Set.mem_ofPred_eq] at h1 h2; linarith)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Y₀neg, Y₁neg, Set.mem_ofPred_eq] at h1 h2; linarith)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [Y₁pos, Y₁neg, Set.mem_ofPred_eq] at h1 h2; linarith) ?_ ?_ ?_ ?_
  · intro v hv; dsimp only [Y₀pos, Set.mem_ofPred_eq]
    have hlt : |v 1| < r * |v 0| := by
      rcases hv with (h1 | h2) | h3
      · dsimp only [Y₀pos, Set.mem_ofPred_eq] at h1
        have := le_mul_of_one_le_left (abs_nonneg (v 1)) hr.le
        have := le_mul_of_one_le_left (abs_nonneg (v 0)) hr.le; linarith
      · exact h2.2.1
      · exact h3.2.1
    simp only [sl2_smul_apply, teichPuncturedTorusA_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, abs_mul, abs_of_pos hrp, abs_of_pos hri]
    rwa [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
  · intro v hv; dsimp only [Y₀neg, Set.mem_ofPred_eq]
    have hlt : |v 0| < r * |v 1| := by
      rcases hv with (h1 | h2) | h3
      · dsimp only [Y₀neg, Set.mem_ofPred_eq] at h1
        have := le_mul_of_one_le_left (abs_nonneg (v 0)) hr.le
        have := le_mul_of_one_le_left (abs_nonneg (v 1)) hr.le; linarith
      · exact h2.2.2
      · exact h3.2.2
    simp only [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, teichPuncturedTorusA_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, zero_mul, add_zero, zero_add, abs_mul, abs_of_pos hrp, abs_of_pos hri]
    rwa [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
  · intro v hv; dsimp only [Y₁pos, Set.mem_ofPred_eq]
    have hpq : 0 < (r * v 0 + v 1) * (v 0 + r * v 1) := teich_prod_pos hr (by
      rcases hv with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3.1))
    have h0 : (teichPuncturedTorusB r hr • v) 0 =
        (r * v 0 + v 1 + r⁻¹ * (v 0 + r * v 1)) / (r - r⁻¹) := by
      simp only [sl2_smul_apply, teichPuncturedTorusB_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hrp.ne', hd]; ring
    have h1 : (teichPuncturedTorusB r hr • v) 1 =
        (r⁻¹ * (r * v 0 + v 1) + (v 0 + r * v 1)) / (r - r⁻¹) := by
      simp only [sl2_smul_apply, teichPuncturedTorusB_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hrp.ne', hd]; ring
    rw [h0, h1]; exact teich_pingPong_cone hr hpq
  · intro v hv; dsimp only [Y₁neg, Set.mem_ofPred_eq]
    have hpq : 0 < (r * v 0 - v 1) * (v 0 - r * v 1) := by
      simpa [sub_eq_add_neg, mul_neg] using teich_prod_pos hr (x := v 0) (y := -v 1) (by
        rcases hv with (h1 | h2) | h3
        · exact Or.inl (by dsimp only [Y₀pos, Set.mem_ofPred_eq] at h1; simpa [abs_neg] using h1)
        · exact Or.inr (Or.inl (by
            dsimp only [Y₀neg, Set.mem_ofPred_eq] at h2; simpa [abs_neg] using h2))
        · exact Or.inr (Or.inr (by linarith [h3.1])))
    have h0 : ((teichPuncturedTorusB r hr)⁻¹ • v) 0 =
        (r * v 0 - v 1 + r⁻¹ * (v 0 - r * v 1)) / (r - r⁻¹) := by
      simp only [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.of_apply, teichPuncturedTorusB_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hrp.ne', hd]; ring
    have h1 : ((teichPuncturedTorusB r hr)⁻¹ • v) 1 =
        -((r⁻¹ * (r * v 0 - v 1) + (v 0 - r * v 1)) / (r - r⁻¹)) := by
      simp only [sl2_smul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.of_apply, teichPuncturedTorusB_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hrp.ne', hd]; ring
    rw [h0, h1, mul_neg, neg_lt_zero, abs_neg]; exact teich_pingPong_cone hr hpq

/-- **Unmarked failure of Mostow rigidity in dimension `2`:** the modular once-punctured torus
subgroup and the deformed Fricke–Teichmüller subgroup at `r = 2` are isomorphic as abstract
groups (both free of rank `2`), yet no element of `GL(2, ℝ)` conjugates the modular subgroup onto
the `r = 2` subgroup, even up to sign. -/
theorem exists_mulEquiv_not_gl2_conj_puncturedTorusSubgroups :
    Nonempty (modularPuncturedTorusSubgroup ≃* teichPuncturedTorusSubgroup 2 (by norm_num)) ∧
    ¬ ∃ g : GL (Fin 2) ℝ, ∀ M ∈ teichPuncturedTorusSubgroup 2 (by norm_num),
      ∃ N ∈ modularPuncturedTorusSubgroup,
        g.val * N.val * (g⁻¹).val = M.val ∨ g.val * N.val * (g⁻¹).val = -M.val := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e₁⟩ := nonempty_mulEquiv_freeGroup_modularPuncturedTorusSubgroup
    obtain ⟨e₂⟩ := nonempty_mulEquiv_freeGroup_teichPuncturedTorusSubgroup 2 (by norm_num)
    exact ⟨e₁.symm.trans e₂⟩
  · rintro ⟨g, hg⟩
    obtain ⟨N, hN, hconj⟩ := hg _ (teichPuncturedTorusA_mem_subgroup 2 (by norm_num))
    obtain ⟨k, hk⟩ := exists_int_trace_of_mem_modularPuncturedTorusSubgroup hN
    have ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = 5 / 2 := by
      rcases hconj with h | h
      · have htr := congrArg Matrix.trace h
        rw [trace_gl2_conj, hk, trace_teichPuncturedTorusA] at htr; exact ⟨k, by linarith⟩
      · have htr := congrArg Matrix.trace h
        rw [trace_gl2_conj, hk, Matrix.trace_neg, trace_teichPuncturedTorusA] at htr
        exact ⟨-k, by push_cast; linarith⟩
    have : 2 * m = 5 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega

end PingPong

/-! ### Section 4: Infinite-volume sharpness in `UpperHalfSpace` in every dimension `n ≥ 2` -/

section InfiniteVolumeSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- The hyperbolic dilation `(x, t) ↦ (c • x, c * t)` in `Isom J (UpperHalfSpace E)`. -/
def upperHalfSpaceScaling (c : ℝ) (hc : 0 < c) : TauCeti.Isom J (TauCeti.UpperHalfSpace E) :=
  TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ E) 0

/-- Definitional unfolding of `upperHalfSpaceScaling`. -/
theorem upperHalfSpaceScaling_def (c : ℝ) (hc : 0 < c) :
    upperHalfSpaceScaling (E := E) c hc = TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ E) 0 :=
  (rfl)

/-- Ambient coordinate formula for `Dynamics.upperHalfSpaceScaling`. -/
@[simp, grind =]
theorem coe_upperHalfSpaceScaling_apply (c : ℝ) (hc : 0 < c) (x : TauCeti.UpperHalfSpace E) :
    (upperHalfSpaceScaling c hc x : P) =
      WithLp.toLp 2 (c • (x : P).fst, c * TauCeti.UpperHalfSpace.height x) := by
  simp [upperHalfSpaceScaling_def]

/-- `upperHalfSpaceScaling c hc` scales the height coordinate by `c`. -/
@[simp, grind =]
theorem height_upperHalfSpaceScaling_apply (c : ℝ) (hc : 0 < c) (x : TauCeti.UpperHalfSpace E) :
    TauCeti.UpperHalfSpace.height (upperHalfSpaceScaling c hc x) =
      c * TauCeti.UpperHalfSpace.height x := by simp [upperHalfSpaceScaling_def]

/-- Scaling by `1` is the identity isometry on `TauCeti.UpperHalfSpace E`. -/
@[simp, grind =]
theorem upperHalfSpaceScaling_one : upperHalfSpaceScaling (E := E) 1 one_pos = 1 := by
  simp [upperHalfSpaceScaling_def]

/-- Composition of hyperbolic scalings multiplies their scaling factors. -/
@[simp, grind =]
theorem upperHalfSpaceScaling_mul (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    upperHalfSpaceScaling (E := E) c₁ hc₁ * upperHalfSpaceScaling c₂ hc₂ =
      upperHalfSpaceScaling (c₁ * c₂) (mul_pos hc₁ hc₂) := by simp [upperHalfSpaceScaling_def]

/-- Inversion of a hyperbolic scaling inverts its scaling factor. -/
@[simp, grind =]
theorem upperHalfSpaceScaling_inv (c : ℝ) (hc : 0 < c) :
    (upperHalfSpaceScaling (E := E) c hc)⁻¹ = upperHalfSpaceScaling c⁻¹ (inv_pos.mpr hc) := by
  simp only [upperHalfSpaceScaling_def, TauCeti.UpperHalfSpace.similarity_inv, map_zero,
    smul_zero, neg_zero]; rfl

/-- Integer powers of a hyperbolic scaling raise its scaling factor to the `k`-th power. -/
@[simp, grind =]
theorem upperHalfSpaceScaling_zpow (c : ℝ) (hc : 0 < c) (k : ℤ) :
    (upperHalfSpaceScaling (E := E) c hc) ^ k = upperHalfSpaceScaling (c ^ k) (zpow_pos hc k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [_root_.zpow_add, ih, zpow_one, upperHalfSpaceScaling_mul]; congr 1
  | pred n ih =>
    rw [_root_.zpow_sub, ih, zpow_one, upperHalfSpaceScaling_inv, upperHalfSpaceScaling_mul]
    congr 1; rw [zpow_sub₀ hc.ne', zpow_one, div_eq_mul_inv]

private theorem upperHalfSpaceScaling_zpow_injective {c : ℝ} (hc : 1 < c) :
    Function.Injective (fun k : ℤ ↦
      (upperHalfSpaceScaling (E := E) c (zero_lt_one.trans hc)) ^ k) := by
  intro k₁ k₂ hEq; simp only [upperHalfSpaceScaling_zpow] at hEq
  let x₀ : TauCeti.UpperHalfSpace E :=
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by rw [WithLp.toLp_snd]; exact zero_lt_one)
  have hht := congrArg (fun Ψ ↦ TauCeti.UpperHalfSpace.height (Ψ x₀)) hEq
  have hx₀ : TauCeti.UpperHalfSpace.height x₀ = 1 := by
    dsimp only [x₀]; rw [TauCeti.UpperHalfSpace.height_mk, WithLp.toLp_snd]
  rw [height_upperHalfSpaceScaling_apply, height_upperHalfSpaceScaling_apply, hx₀,
    mul_one, mul_one] at hht
  exact (zpow_right_strictMono₀ hc).injective hht

private theorem tangentSpaceCastModel_mfderiv_curve {γ : ℝ → TauCeti.UpperHalfSpace E} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) J γ t) :
    tangentSpaceCastModel J (γ t) (mfderiv 𝓘(ℝ) J γ t 1) =
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t := by
  have hchart : writtenInExtChartAt 𝓘(ℝ) J t γ = TauCeti.UpperHalfSpace.coe ∘ γ :=
    funext fun s ↦ TauCeti.UpperHalfSpace.chartAt_apply (γ t) (γ s)
  simp only [mfderiv, hγ, ↓reduceIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hchart,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe]
  exact fderiv_apply_one_eq_deriv

/-- **Height lower bound on hyperbolic distance:** in `UpperHalfSpace E`, the Riemannian extended
distance between any two points `x` and `y` is at least `|log (height y / height x)|`. -/
theorem ofReal_abs_log_div_height_le_riemannianEDist (x y : TauCeti.UpperHalfSpace E) :
    ENNReal.ofReal |Real.log (TauCeti.UpperHalfSpace.height y /
        TauCeti.UpperHalfSpace.height x)| ≤ Manifold.riemannianEDist J x y := by
  apply TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength; intro γ hγ0 hγ1 hγ
  have hcoe : ContDiffOn ℝ 1 (TauCeti.UpperHalfSpace.coe ∘ γ) (Set.Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (((TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top).contMDiffOn
      (s := Set.univ)).comp hγ (Set.mapsTo_univ _ _))
  let h : ℝ → ℝ := fun t ↦ Real.log (TauCeti.UpperHalfSpace.height (γ t))
  have hsnd_eq : (fun t ↦ TauCeti.UpperHalfSpace.height (γ t)) =
      (WithLp.sndL 2 ℝ E ℝ) ∘ TauCeti.UpperHalfSpace.coe ∘ γ :=
    funext fun t ↦ (TauCeti.UpperHalfSpace.snd_coe (γ t)).symm
  have hh_diff : ContDiffOn ℝ 1 h (Set.Icc 0 1) := by
    refine (by rw [hsnd_eq]; exact (((WithLp.sndL 2 ℝ E ℝ).contDiff.of_le le_top).contDiffOn
      (s := Set.univ)).comp hcoe (Set.mapsTo_univ _ _) :
      ContDiffOn ℝ 1 (fun t ↦ TauCeti.UpperHalfSpace.height (γ t)) (Set.Icc 0 1)).log
      fun t _ ↦ (TauCeti.UpperHalfSpace.height_pos (γ t)).ne'
  have hint : IntervalIntegrable (deriv h) MeasureTheory.volume 0 1 := by
    refine ((hh_diff.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc 0 1),
      derivWithin h (Set.Icc 0 1) t = deriv h t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hIoo : MeasureTheory.volume (Set.uIoc (0 : ℝ) 1 \ Set.Ioo 0 1) = 0 :=
      MeasureTheory.measure_mono_null (t := {(1 : ℝ)}) (fun t ht ↦ by
        simp only [Set.uIoc_of_le zero_le_one, Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo,
          not_and, not_lt, Set.mem_singleton_iff] at ht ⊢; linarith [ht.1.2, ht.2 ht.1.1]) (by simp)
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hIoo] with t ht htu
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by by_contra hnot; exact ht ⟨htu, hnot⟩
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)
  have hftc : ∫ t in (0 : ℝ)..1, deriv h t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hh_diff.continuousOn
      (fun t ht ↦ ((hh_diff.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt
        one_ne_zero).hasDerivAt) hint
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv h t| ≤ ‖mfderiv 𝓘(ℝ) J γ t 1‖ := fun t ht ↦ by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hsnd_has : HasDerivAt (fun s ↦ TauCeti.UpperHalfSpace.height (γ s))
        (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t).snd t := by
      rw [hsnd_eq]
      exact (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hcoe.contDiffAt hmem).differentiableAt one_ne_zero).hasDerivAt
    rw [(hsnd_has.log (TauCeti.UpperHalfSpace.height_pos (γ t)).ne').deriv,
      ← tangentSpaceCastModel_mfderiv_curve ((hγ.contMDiffAt hmem).mdifferentiableAt one_ne_zero),
      abs_div, abs_of_pos (TauCeti.UpperHalfSpace.height_pos (γ t)),
      TauCeti.UpperHalfSpace.norm_def]
    exact div_le_div_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using
        WithLp.norm_snd_le E (tangentSpaceCastModel J (γ t) (mfderiv 𝓘(ℝ) J γ t 1)))
      (TauCeti.UpperHalfSpace.height_pos (γ t)).le
  have habs_le : |h 1 - h 0| ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |deriv h t| := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← hftc]; exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hofReal_le : ENNReal.ofReal |h 1 - h 0| ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv h t| := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hint.abs.1.mono_set Set.Ioo_subset_Ioc_self)
      (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal habs_le
  rw [show Real.log (TauCeti.UpperHalfSpace.height y / TauCeti.UpperHalfSpace.height x) =
    h 1 - h 0 by simp only [h, hγ0, hγ1, Real.log_div (TauCeti.UpperHalfSpace.height_pos y).ne'
      (TauCeti.UpperHalfSpace.height_pos x).ne'], Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine hofReal_le.trans (MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hspeed t ht)

/-- For every `1 < c`, the hyperbolic dilation `upperHalfSpaceScaling c _` displaces every point
of `UpperHalfSpace E` by at least `ENNReal.ofReal (Real.log c)`. -/
theorem ofReal_log_le_riemannianEDist_upperHalfSpaceScaling {c : ℝ} (hc : 1 < c)
    (x : TauCeti.UpperHalfSpace E) :
    ENNReal.ofReal (Real.log c) ≤
      Manifold.riemannianEDist J x (upperHalfSpaceScaling c (zero_lt_one.trans hc) x) := by
  simpa [height_upperHalfSpaceScaling_apply,
    mul_div_cancel_right₀ _ (TauCeti.UpperHalfSpace.height_pos x).ne',
    abs_of_pos (Real.log_pos hc)] using
    ofReal_abs_log_div_height_le_riemannianEDist x
      (upperHalfSpaceScaling c (zero_lt_one.trans hc) x)

/-- Along the vertical axis at `x₀ = (0, 1)`, the hyperbolic dilation `upperHalfSpaceScaling c _`
(`1 < c`) achieves exact displacement `ENNReal.ofReal (Real.log c)`. -/
theorem riemannianEDist_upperHalfSpaceScaling_basePoint {c : ℝ} (hc : 1 < c) :
    let x₀ : TauCeti.UpperHalfSpace E :=
      TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)
    Manifold.riemannianEDist J x₀ (upperHalfSpaceScaling c (zero_lt_one.trans hc) x₀) =
      ENNReal.ofReal (Real.log c) := by
  intro x₀; apply le_antisymm _ (ofReal_log_le_riemannianEDist_upperHalfSpaceScaling hc x₀)
  let γ : ℝ → TauCeti.UpperHalfSpace E := fun t ↦
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, Real.exp (t * Real.log c)))
      (by rw [WithLp.toLp_snd]; exact Real.exp_pos _)
  have hfun : TauCeti.UpperHalfSpace.coe ∘ γ =
      fun t : ℝ ↦ Real.exp (t * Real.log c) • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
    ext t : 1; dsimp only [Function.comp_apply, γ]; rw [TauCeti.UpperHalfSpace.coe_mk]
    exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  have hγ_smooth : ContMDiff 𝓘(ℝ) J ∞ γ := by
    rw [← TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff, contMDiff_iff_contDiff, hfun]
    exact (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).smul contDiff_const
  refine (Manifold.riemannianEDist_le_pathELength (hγ_smooth.of_le (by simp)).contMDiffOn
    (TauCeti.UpperHalfSpace.ext (by simp [γ, x₀]))
    (TauCeti.UpperHalfSpace.ext_fst_height (by simp [γ, x₀])
      (by simp [γ, x₀, Real.exp_log (zero_lt_one.trans hc)])) zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hnorm1 : ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; simp
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ) J γ t 1‖ₑ = ENNReal.ofReal (Real.log c) := fun t _ ↦ by
    rw [← ofReal_norm, TauCeti.UpperHalfSpace.norm_def,
      tangentSpaceCastModel_mfderiv_curve (hγ_smooth.mdifferentiableAt (by simp)), hfun]
    have hhas : HasDerivAt
        (fun s : ℝ ↦ Real.exp (s * Real.log c) • WithLp.toLp 2 ((0 : E), (1 : ℝ)))
        ((Real.log c * Real.exp (t * Real.log c)) • WithLp.toLp 2 ((0 : E), (1 : ℝ))) t :=
      (by simpa [mul_comm] using ((hasDerivAt_id t).mul_const (Real.log c)).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.log c))
          (Real.log c * Real.exp (t * Real.log c)) t).smul_const _
    have hht : TauCeti.UpperHalfSpace.height (γ t) = Real.exp (t * Real.log c) := by
      dsimp only [γ]; rw [TauCeti.UpperHalfSpace.height_mk, WithLp.toLp_snd]
    rw [hhas.deriv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.log_pos hc) (Real.exp_pos _)), hnorm1, mul_one, hht,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hspeed]; simp

/-- For every `1 < c`, the cyclic subgroup of `Isom J (UpperHalfSpace E)` generated by
`upperHalfSpaceScaling c _` is isomorphic to `Multiplicative ℤ`. -/
theorem nonempty_mulEquiv_zpowers_upperHalfSpaceScaling {c : ℝ} (hc : 1 < c) :
    Nonempty (Multiplicative ℤ ≃*
      Subgroup.zpowers (upperHalfSpaceScaling (E := E) c (zero_lt_one.trans hc))) := by
  let f := upperHalfSpaceScaling (E := E) c (zero_lt_one.trans hc)
  let φ := zpowersHom (TauCeti.Isom J (TauCeti.UpperHalfSpace E)) f
  have hrange : φ.range = Subgroup.zpowers f := by
    ext g; simp [φ, Subgroup.mem_zpowers_iff]
  exact ⟨(MulEquiv.ofBijective _ ⟨fun _ _ h ↦
    Multiplicative.toAdd.injective (upperHalfSpaceScaling_zpow_injective hc
      (congrArg Subtype.val h)),
    φ.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hrange)⟩

private theorem ofReal_log_le_riemannianEDist_of_conj_zpow {c₁ c₂ : ℝ} (hc₁ : 1 < c₁)
    (hc₂ : 1 < c₂) {Φ : TauCeti.Isom J (TauCeti.UpperHalfSpace E)} {k : ℤ}
    (hk : k = 1 ∨ k = -1)
    (hconj : (upperHalfSpaceScaling (E := E) c₂ (zero_lt_one.trans hc₂)) ^ k =
      Φ * upperHalfSpaceScaling (E := E) c₁ (zero_lt_one.trans hc₁) * Φ⁻¹) :
    ENNReal.ofReal (Real.log c₂) ≤ ENNReal.ofReal (Real.log c₁) := by
  let f₁ := upperHalfSpaceScaling (E := E) c₁ (zero_lt_one.trans hc₁)
  let x₀ : TauCeti.UpperHalfSpace E := TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)
  have hdist : Manifold.riemannianEDist J (Φ x₀) ((Φ * f₁ * Φ⁻¹) (Φ x₀)) =
      ENNReal.ofReal (Real.log c₁) := by
    rw [show (Φ * f₁ * Φ⁻¹) (Φ x₀) = Φ (f₁ x₀) by simp, Φ.riemannianEDist_eq]
    exact riemannianEDist_upperHalfSpaceScaling_basePoint hc₁
  rw [← hdist, ← hconj]
  rcases hk with rfl | rfl
  · rw [zpow_one]; exact ofReal_log_le_riemannianEDist_upperHalfSpaceScaling hc₂ (Φ x₀)
  · rw [_root_.zpow_neg_one, upperHalfSpaceScaling_inv]
    simpa [height_upperHalfSpaceScaling_apply,
      mul_div_cancel_right₀ _ (TauCeti.UpperHalfSpace.height_pos _).ne', Real.log_inv,
      abs_neg, abs_of_pos (Real.log_pos hc₂)] using
      ofReal_abs_log_div_height_le_riemannianEDist (Φ x₀)
        (upperHalfSpaceScaling c₂⁻¹ (inv_pos.mpr (zero_lt_one.trans hc₂)) (Φ x₀))

/-- **Infinite-volume sharpness of Mostow–Prasad rigidity in every dimension `n ≥ 2`:** for any
`1 < c₁`, `1 < c₂` with `c₁ ≠ c₂`, the cyclic scaling subgroups generated by
`upperHalfSpaceScaling c₁ _` and `upperHalfSpaceScaling c₂ _` in `Isom J (UpperHalfSpace E)` are
abstractly isomorphic (`≃* Multiplicative ℤ`), have distinct minimal hyperbolic translation
lengths `Real.log c₁ ≠ Real.log c₂`, and are not conjugate in `Isom J (UpperHalfSpace E)`. -/
theorem exists_mulEquiv_not_isom_conj_upperHalfSpaceScaling {c₁ c₂ : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hne : c₁ ≠ c₂) :
    let f₁ := upperHalfSpaceScaling (E := E) c₁ (zero_lt_one.trans hc₁)
    let f₂ := upperHalfSpaceScaling (E := E) c₂ (zero_lt_one.trans hc₂)
    Nonempty (Subgroup.zpowers f₁ ≃* Subgroup.zpowers f₂) ∧
      Real.log c₁ ≠ Real.log c₂ ∧
      ¬ ∃ Φ : TauCeti.Isom J (TauCeti.UpperHalfSpace E),
        (Φ * f₁ * Φ⁻¹ ∈ Subgroup.zpowers f₂ ∧ Φ⁻¹ * f₂ * Φ ∈ Subgroup.zpowers f₁) := by
  intro f₁ f₂
  refine ⟨?_, fun hlog ↦ hne (Real.log_injOn_pos (zero_lt_one.trans hc₁)
      (zero_lt_one.trans hc₂) hlog), ?_⟩
  · obtain ⟨e₁⟩ := nonempty_mulEquiv_zpowers_upperHalfSpaceScaling (E := E) hc₁
    obtain ⟨e₂⟩ := nonempty_mulEquiv_zpowers_upperHalfSpaceScaling (E := E) hc₂
    exact ⟨e₁.symm.trans e₂⟩
  · rintro ⟨Φ, h12, h21⟩
    rw [Subgroup.mem_zpowers_iff] at h12 h21; rcases h12 with ⟨k, hk⟩; rcases h21 with ⟨m, hm⟩
    have hkm : k * m = 1 := upperHalfSpaceScaling_zpow_injective hc₂ <| by
      dsimp only; rw [_root_.zpow_mul, hk, conj_zpow, hm, zpow_one]; group; rfl
    have hcases := Int.eq_one_or_neg_one_of_mul_eq_one' hkm
    have hle1 := ofReal_log_le_riemannianEDist_of_conj_zpow hc₁ hc₂
      (hcases.imp And.left And.left) hk
    have hle2 := ofReal_log_le_riemannianEDist_of_conj_zpow hc₂ hc₁
      (hcases.imp And.right And.right) (by rw [inv_inv]; exact hm)
    exact hne (Real.log_injOn_pos (zero_lt_one.trans hc₁) (zero_lt_one.trans hc₂)
      ((ENNReal.ofReal_eq_ofReal_iff (Real.log_pos hc₁).le (Real.log_pos hc₂).le).mp
        (le_antisymm hle2 hle1)))

end InfiniteVolumeSharpness

end Dynamics

end
