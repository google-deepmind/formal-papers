module

public import TauCeti.Analysis.InnerProductSpace.ShapeOperator

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Transversal Hypersurface Immersions, Gauss-Weingarten Splitting, and Fundamental Equations

Nomizu-Sasaki affine hypersurface geometry for maps `i : V → E` equipped with a transversal vector
field `ξ : V → E` (`E = im(Di(x)) ⊕ ℝ ∙ ξ(x)`): tangential projection `TauCeti.tangentialProj`,
conormal `1`-form `TauCeti.conormalForm`, induced connection `TauCeti.affineConnectionForm`,
directional covariant derivative `TauCeti.affineCovDeriv`, affine fundamental form
`TauCeti.affineFundamentalForm`, affine shape operator `TauCeti.affineShapeOperator`, transversal
`1`-form `TauCeti.transversalOneForm`, equiaffine immersions `TauCeti.IsEquiaffineAt`, full general
affine group (`E ≃ᵃ[ℝ] E`) invariance, normal rescaling, Euclidean bridges to
`TauCeti.secondFundamentalForm` and `TauCeti.shapeOperator`, and the affine Gauss, Codazzi, and
Ricci equations.

## Main declarations
- `TauCeti.IsTransversalAt`, `TauCeti.tangentialProj`, `TauCeti.conormalForm`,
  `TauCeti.IsTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp`.
- `TauCeti.affineConnectionForm`, `TauCeti.affineCovDeriv`, `TauCeti.affineFundamentalForm`,
  `TauCeti.affineShapeOperator`, `TauCeti.transversalOneForm`, `TauCeti.IsEquiaffineAt`.
- `TauCeti.isTransversalAt_iff_of_finrank_eq_add_one`,
  `TauCeti.IsTransversalAt.fderiv_fderiv_eq_gauss`,
  `TauCeti.IsTransversalAt.fderiv_normal_eq_weingarten`,
  `TauCeti.IsTransversalAt.fderiv_fderiv_vectorField_eq`.
- `TauCeti.isTransversalAt_affineEquiv_comp_iff`, `TauCeti.affineConnectionForm_affineEquiv_comp`,
  `TauCeti.affineFundamentalForm_affineEquiv_comp`, `TauCeti.affineShapeOperator_affineEquiv_comp`,
  `TauCeti.transversalOneForm_affineEquiv_comp`.
- `TauCeti.IsTransversalAt.smul_normal`, `TauCeti.affineShapeOperator_smul_normal`,
  `TauCeti.transversalOneForm_smul_normal`.
- `TauCeti.isTransversalAt_of_unit_orthogonal`,
  `TauCeti.affineFundamentalForm_eq_inner_secondFundamentalForm`,
  `TauCeti.affineShapeOperator_toLinearMap_eq_shapeOperator`.
- `TauCeti.affineCurvature`, `TauCeti.covDerivAffineFundamentalForm`,
  `TauCeti.covDerivAffineShapeOperator`, `TauCeti.exteriorDerivTransversalOneForm`,
  `TauCeti.affineCurvature_eq_gauss`, `TauCeti.codazzi_affineFundamentalForm`,
  `TauCeti.codazzi_affineShapeOperator`, `TauCeti.affine_ricci_equation`.
-/

public section

open Filter Function Module
open scoped RealInnerProductSpace Submodule Topology

noncomputable section

namespace TauCeti

/-! ### Transversal immersions and Gauss-Weingarten tensors -/

section TransversalPredicates

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(i, ξ)` is **transversal** at `x` if `Di(x)` is injective, `ξ(x) ≠ 0`, and `im(Di(x))` and
`ℝ ∙ ξ(x)` are complementary in `E`. -/
def IsTransversalAt (i ξ : V → E) (x : V) : Prop :=
  Injective (fderiv ℝ i x) ∧ ξ x ≠ 0 ∧
    IsCompl (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x)

/-- Definitional equality for `IsTransversalAt`. -/
theorem isTransversalAt_def (i ξ : V → E) (x : V) : IsTransversalAt i ξ x =
    (Injective (fderiv ℝ i x) ∧ ξ x ≠ 0 ∧
      IsCompl (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x)) := (rfl)

/-- Characterization of `IsTransversalAt` as injectivity of `Di(x)`, nonvanishing of `ξ(x)`, and
ambient direct-sum complementarity. -/
@[simp, grind =]
theorem isTransversalAt_iff {i ξ : V → E} {x : V} :
    IsTransversalAt i ξ x ↔ Injective (fderiv ℝ i x) ∧ ξ x ≠ 0 ∧
      IsCompl (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x) := Iff.rfl

/-- At a transversal point, `fderiv ℝ i x` is injective. -/
theorem IsTransversalAt.injective_fderiv {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    Injective (fderiv ℝ i x) := h.1

/-- At a transversal point, the transversal vector `ξ x` is nonzero. -/
theorem IsTransversalAt.ne_zero {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) : ξ x ≠ 0 := h.2.1

/-- At a transversal point, `im(Di(x))` and `ℝ ∙ ξ(x)` are complementary subspaces of `E`. -/
theorem IsTransversalAt.isCompl {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    IsCompl (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x) := h.2.2

/-- At a transversal point, `im(Di(x))` and `ℝ ∙ ξ(x)` are disjoint. -/
theorem IsTransversalAt.disjoint {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    Disjoint (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x) := h.isCompl.disjoint

/-- At a transversal point, `im(Di(x))` and `ℝ ∙ ξ(x)` are codisjoint. -/
theorem IsTransversalAt.codisjoint {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    Codisjoint (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (ℝ ∙ ξ x) := h.isCompl.codisjoint

/-- At a transversal point, `ξ(x)` does not lie in the tangent image `im(Di(x))`. -/
theorem IsTransversalAt.notMem_range {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    ξ x ∉ LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E) := fun hmem ↦
  h.ne_zero ((Submodule.mem_bot ℝ).mp
    (h.disjoint.eq_bot ▸ ⟨hmem, Submodule.mem_span_singleton_self _⟩))

/-- **Scalar normal rescaling preserves transversality** when `φ x ≠ 0`. -/
theorem IsTransversalAt.smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0) :
    IsTransversalAt i (fun y ↦ φ y • ξ y) x :=
  ⟨h.injective_fderiv, smul_ne_zero hφ h.ne_zero,
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 (φ x) hφ) (ξ x)).symm ▸ h.isCompl⟩

private def splittingCLM (i ξ : V → E) (x : V) : (V × ℝ) →L[ℝ] E :=
  (fderiv ℝ i x).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (ξ x))

private theorem contDiffAt_splittingCLM {i ξ : V → E} {x : V} {n : WithTop ℕ∞}
    (hi : ContDiffAt ℝ (n + 1) i x) (hξ : ContDiffAt ℝ n ξ x) :
    ContDiffAt ℝ n (splittingCLM i ξ) x := by
  have hsmul : ContDiffAt ℝ n (fun y ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (ξ y)) x :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp x hξ
  have heq : splittingCLM i ξ = fun y ↦ (ContinuousLinearMap.coprodEquivL ℝ :
      ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E))
        (fderiv ℝ i y, (ContinuousLinearMap.id ℝ ℝ).smulRight (ξ y)) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  exact heq ▸ (ContinuousLinearMap.coprodEquivL ℝ :
    ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E)).contDiff.contDiffAt.comp x
      ((hi.fderiv_right le_rfl).prodMk hsmul)

private theorem differentiableAt_fderiv_fderiv_apply {i : V → E} {x : V}
    (hi : ContDiffAt ℝ 3 i x) (v w : V) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ i) y v w) x :=
  ((((hi.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)

private theorem IsTransversalAt.bijective_splittingCLM {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) : Bijective (splittingCLM i ξ x) := by
  refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · have hsub : fderiv ℝ i x (p.1 - q.1) = (q.2 - p.2) • ξ x := by
      have h0 : (fderiv ℝ i x p.1 + p.2 • ξ x) - (fderiv ℝ i x q.1 + q.2 • ξ x) = 0 :=
        sub_eq_zero.mpr hpq
      rw [map_sub, sub_smul]; exact eq_of_sub_eq_zero (by abel_nf at h0 ⊢; exact h0)
    have hmem : (q.2 - p.2) • ξ x ∈ (⊥ : Submodule ℝ E) :=
      h.disjoint.eq_bot ▸ ⟨⟨p.1 - q.1, hsub⟩, Submodule.mem_span_singleton.mpr ⟨q.2 - p.2, rfl⟩⟩
    have hc : q.2 - p.2 = 0 :=
      (smul_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)).resolve_right h.ne_zero
    have hv : p.1 - q.1 = 0 := h.injective_fderiv (by rw [hsub, hc, zero_smul, map_zero])
    exact Prod.ext (sub_eq_zero.mp hv) (sub_eq_zero.mp hc).symm
  · have hz : z ∈ LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E) ⊔ (ℝ ∙ ξ x) := by
      rw [h.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨_, ⟨v, rfl⟩, _, hy₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy₂ with ⟨c, rfl⟩
    exact ⟨(v, c), rfl⟩

/-- **Tangential projection** `τ_{i,ξ,x} : E →L[ℝ] V` along `E = im(Di(x)) ⊕ ℝ ∙ ξ(x)` (`0` when
not transversal). -/
def tangentialProj (i ξ : V → E) (x : V) : E →L[ℝ] V := by
  classical exact if IsTransversalAt i ξ x then
    (ContinuousLinearMap.fst ℝ V ℝ).comp (splittingCLM i ξ x).inverse else 0

/-- **Conormal `1`-form** `ν_{i,ξ,x} : E →L[ℝ] ℝ` along `E = im(Di(x)) ⊕ ℝ ∙ ξ(x)` (`0` when not
transversal). -/
def conormalForm (i ξ : V → E) (x : V) : E →L[ℝ] ℝ := by
  classical exact if IsTransversalAt i ξ x then
    (ContinuousLinearMap.snd ℝ V ℝ).comp (splittingCLM i ξ x).inverse else 0

private theorem tangentialProj_eq_comp_inverse {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    tangentialProj i ξ x = (ContinuousLinearMap.fst ℝ V ℝ).comp (splittingCLM i ξ x).inverse := by
  classical exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem conormalForm_eq_comp_inverse {i ξ : V → E} {x : V} (h : IsTransversalAt i ξ x) :
    conormalForm i ξ x = (ContinuousLinearMap.snd ℝ V ℝ).comp (splittingCLM i ξ x).inverse := by
  classical exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Outside the transversal locus, `tangentialProj` defaults to `0`. -/
theorem tangentialProj_of_not_isTransversalAt {i ξ : V → E} {x : V} (h : ¬ IsTransversalAt i ξ x) :
    tangentialProj i ξ x = 0 := by classical exact ite_eq_right_iff.mpr fun ht ↦ absurd ht h

/-- Outside the transversal locus, `conormalForm` defaults to `0`. -/
theorem conormalForm_of_not_isTransversalAt {i ξ : V → E} {x : V} (h : ¬ IsTransversalAt i ξ x) :
    conormalForm i ξ x = 0 := by classical exact ite_eq_right_iff.mpr fun ht ↦ absurd ht h

/-- **Induced affine connection bilinear form** `Γ_{i,ξ}(x)(v, w) = τ_{i,ξ,x}(D(Di)(x)(v)(w))`. -/
def affineConnectionForm (i ξ : V → E) (x : V) : V →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.compL ℝ V E V (tangentialProj i ξ x) ∘L fderiv ℝ (fderiv ℝ i) x

/-- Definitional equality for `affineConnectionForm`. -/
theorem affineConnectionForm_def (i ξ : V → E) (x : V) : affineConnectionForm i ξ x =
    ContinuousLinearMap.compL ℝ V E V (tangentialProj i ξ x) ∘L fderiv ℝ (fderiv ℝ i) x := (rfl)

/-- Pointwise evaluation of `affineConnectionForm` on tangent directions `v, w`. -/
@[simp, grind =] theorem affineConnectionForm_apply (i ξ : V → E) (x v w : V) :
    affineConnectionForm i ξ x v w = tangentialProj i ξ x (fderiv ℝ (fderiv ℝ i) x v w) := (rfl)

/-- **Induced directional covariant derivative** `(∇^{i,ξ}_v Y)(x) = DY(x)v + Γ(x)(v, Y x)`. -/
def affineCovDeriv (i ξ : V → E) (v : V) (Y : V → V) (x : V) : V :=
  fderiv ℝ Y x v + affineConnectionForm i ξ x v (Y x)

/-- Definitional equality for `affineCovDeriv`. -/
theorem affineCovDeriv_def (i ξ : V → E) (v : V) (Y : V → V) (x : V) :
    affineCovDeriv i ξ v Y x = fderiv ℝ Y x v + affineConnectionForm i ξ x v (Y x) := (rfl)

/-- Evaluation of `affineCovDeriv` in terms of `tangentialProj`. -/
@[simp, grind =] theorem affineCovDeriv_apply (i ξ : V → E) (v : V) (Y : V → V) (x : V) :
    affineCovDeriv i ξ v Y x =
      fderiv ℝ Y x v + tangentialProj i ξ x (fderiv ℝ (fderiv ℝ i) x v (Y x)) := (rfl)

/-- **Affine fundamental form** `h_{i,ξ}(x)(v, w) = ν_{i,ξ,x}(D(Di)(x)(v)(w))`. -/
def affineFundamentalForm (i ξ : V → E) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ V E ℝ (conormalForm i ξ x) ∘L fderiv ℝ (fderiv ℝ i) x

/-- Definitional equality for `affineFundamentalForm`. -/
theorem affineFundamentalForm_def (i ξ : V → E) (x : V) : affineFundamentalForm i ξ x =
    ContinuousLinearMap.compL ℝ V E ℝ (conormalForm i ξ x) ∘L fderiv ℝ (fderiv ℝ i) x := (rfl)

/-- Pointwise evaluation of `affineFundamentalForm` on tangent directions `v, w`. -/
@[simp, grind =] theorem affineFundamentalForm_apply (i ξ : V → E) (x v w : V) :
    affineFundamentalForm i ξ x v w = conormalForm i ξ x (fderiv ℝ (fderiv ℝ i) x v w) := (rfl)

/-- **Affine shape operator** `S_{i,ξ}(x)(v) = -τ_{i,ξ,x}(Dξ(x)(v))`. -/
def affineShapeOperator (i ξ : V → E) (x : V) : V →L[ℝ] V :=
  -(tangentialProj i ξ x).comp (fderiv ℝ ξ x)

/-- Definitional equality for `affineShapeOperator`. -/
theorem affineShapeOperator_def (i ξ : V → E) (x : V) :
    affineShapeOperator i ξ x = -(tangentialProj i ξ x).comp (fderiv ℝ ξ x) := (rfl)

/-- Pointwise evaluation of `affineShapeOperator` on a tangent direction `v`. -/
@[simp, grind =] theorem affineShapeOperator_apply (i ξ : V → E) (x v : V) :
    affineShapeOperator i ξ x v = -tangentialProj i ξ x (fderiv ℝ ξ x v) := (rfl)

/-- **Transversal connection `1`-form** `θ_{i,ξ}(x)(v) = ν_{i,ξ,x}(Dξ(x)(v))`. -/
def transversalOneForm (i ξ : V → E) (x : V) : V →L[ℝ] ℝ :=
  (conormalForm i ξ x).comp (fderiv ℝ ξ x)

/-- Definitional equality for `transversalOneForm`. -/
theorem transversalOneForm_def (i ξ : V → E) (x : V) :
    transversalOneForm i ξ x = (conormalForm i ξ x).comp (fderiv ℝ ξ x) := (rfl)

/-- Pointwise evaluation of `transversalOneForm` on a tangent direction `v`. -/
@[simp, grind =] theorem transversalOneForm_apply (i ξ : V → E) (x v : V) :
    transversalOneForm i ξ x v = conormalForm i ξ x (fderiv ℝ ξ x v) := (rfl)

/-- `(i, ξ)` is **equiaffine** at `x` if it is transversal at `x` and `θ_{i,ξ}(x) = 0`. -/
def IsEquiaffineAt (i ξ : V → E) (x : V) : Prop :=
  IsTransversalAt i ξ x ∧ transversalOneForm i ξ x = 0

/-- Definitional equality for `IsEquiaffineAt`. -/
theorem isEquiaffineAt_def (i ξ : V → E) (x : V) :
    IsEquiaffineAt i ξ x = (IsTransversalAt i ξ x ∧ transversalOneForm i ξ x = 0) := (rfl)

/-- Characterization of `IsEquiaffineAt` as transversality together with `θ_{i,ξ}(x) = 0`. -/
@[simp, grind =] theorem isEquiaffineAt_iff {i ξ : V → E} {x : V} :
    IsEquiaffineAt i ξ x ↔ IsTransversalAt i ξ x ∧ transversalOneForm i ξ x = 0 := Iff.rfl

/-- An equiaffine pair `(i, ξ)` at `x` is transversal at `x`. -/
theorem IsEquiaffineAt.isTransversalAt {i ξ : V → E} {x : V} (h : IsEquiaffineAt i ξ x) :
    IsTransversalAt i ξ x := h.1

/-- An equiaffine pair `(i, ξ)` at `x` has vanishing transversal `1`-form at `x`. -/
theorem IsEquiaffineAt.transversalOneForm_eq_zero {i ξ : V → E} {x : V}
    (h : IsEquiaffineAt i ξ x) : transversalOneForm i ξ x = 0 := h.2

/-- Symmetry of the induced affine connection bilinear form at a `C²` point of `i`. -/
theorem affineConnectionForm_comm {i ξ : V → E} {x : V} (hi : ContDiffAt ℝ 2 i x) (v w : V) :
    affineConnectionForm i ξ x v w = affineConnectionForm i ξ x w v := by
  rw [affineConnectionForm_apply, affineConnectionForm_apply,
    (hi.isSymmSndFDerivAt (by simp)).eq v w]

/-- Symmetry of the affine fundamental form at a `C²` point of `i`. -/
theorem affineFundamentalForm_comm {i ξ : V → E} {x : V} (hi : ContDiffAt ℝ 2 i x) (v w : V) :
    affineFundamentalForm i ξ x v w = affineFundamentalForm i ξ x w v := by
  rw [affineFundamentalForm_apply, affineFundamentalForm_apply,
    (hi.isSymmSndFDerivAt (by simp)).eq v w]

/-- **Induced curvature tensor** `R^{i,ξ}_x(u, v)w` of `Γ_{i,ξ}` at `x`. -/
def affineCurvature (i ξ : V → E) (x u v w : V) : V :=
  fderiv ℝ (fun y ↦ affineConnectionForm i ξ y v w) x u -
    fderiv ℝ (fun y ↦ affineConnectionForm i ξ y u w) x v +
    affineConnectionForm i ξ x u (affineConnectionForm i ξ x v w) -
    affineConnectionForm i ξ x v (affineConnectionForm i ξ x u w)

/-- Definitional equality for `affineCurvature`. -/
theorem affineCurvature_def (i ξ : V → E) (x u v w : V) :
    affineCurvature i ξ x u v w = fderiv ℝ (fun y ↦ affineConnectionForm i ξ y v w) x u -
      fderiv ℝ (fun y ↦ affineConnectionForm i ξ y u w) x v +
      affineConnectionForm i ξ x u (affineConnectionForm i ξ x v w) -
      affineConnectionForm i ξ x v (affineConnectionForm i ξ x u w) := (rfl)

/-- **Covariant derivative of the affine fundamental form** `(∇^{i,ξ}_u h)_x(v, w)` at `x`. -/
def covDerivAffineFundamentalForm (i ξ : V → E) (x u v w : V) : ℝ :=
  fderiv ℝ (fun y ↦ affineFundamentalForm i ξ y v w) x u -
    affineFundamentalForm i ξ x (affineConnectionForm i ξ x u v) w -
    affineFundamentalForm i ξ x v (affineConnectionForm i ξ x u w)

/-- Definitional equality for `covDerivAffineFundamentalForm`. -/
theorem covDerivAffineFundamentalForm_def (i ξ : V → E) (x u v w : V) :
    covDerivAffineFundamentalForm i ξ x u v w =
      fderiv ℝ (fun y ↦ affineFundamentalForm i ξ y v w) x u -
        affineFundamentalForm i ξ x (affineConnectionForm i ξ x u v) w -
        affineFundamentalForm i ξ x v (affineConnectionForm i ξ x u w) := (rfl)

/-- Symmetry of `(∇_u h)_x(v, w)` in `(v, w)` when `i` is `C³` at `x`. -/
theorem covDerivAffineFundamentalForm_swap_second_third {i ξ : V → E} {x : V}
    (hi : ContDiffAt ℝ 3 i x) (u v w : V) :
    covDerivAffineFundamentalForm i ξ x u v w = covDerivAffineFundamentalForm i ξ x u w v := by
  have hi2 : ContDiffAt ℝ 2 i x := hi.of_le (by norm_num)
  have hev : (fun y ↦ affineFundamentalForm i ξ y v w) =ᶠ[𝓝 x]
      fun y ↦ affineFundamentalForm i ξ y w v :=
    (hi2.eventually (by simp)).mono fun _ hy ↦ affineFundamentalForm_comm hy v w
  rw [covDerivAffineFundamentalForm_def, covDerivAffineFundamentalForm_def, hev.fderiv_eq,
    affineFundamentalForm_comm hi2 (affineConnectionForm i ξ x u v) w,
    affineFundamentalForm_comm hi2 (affineConnectionForm i ξ x u w) v]; ring

/-- **Covariant derivative of the affine shape operator** `(∇^{i,ξ}_u S)_x(v)` at `x`. -/
def covDerivAffineShapeOperator (i ξ : V → E) (x u v : V) : V :=
  fderiv ℝ (fun y ↦ affineShapeOperator i ξ y v) x u +
    affineConnectionForm i ξ x u (affineShapeOperator i ξ x v) -
    affineShapeOperator i ξ x (affineConnectionForm i ξ x u v)

/-- Definitional equality for `covDerivAffineShapeOperator`. -/
theorem covDerivAffineShapeOperator_def (i ξ : V → E) (x u v : V) :
    covDerivAffineShapeOperator i ξ x u v = fderiv ℝ (fun y ↦ affineShapeOperator i ξ y v) x u +
      affineConnectionForm i ξ x u (affineShapeOperator i ξ x v) -
      affineShapeOperator i ξ x (affineConnectionForm i ξ x u v) := (rfl)

/-- **Exterior derivative of the transversal `1`-form** `(dθ)_x(u, v)` at `x`. -/
def exteriorDerivTransversalOneForm (i ξ : V → E) (x u v : V) : ℝ :=
  fderiv ℝ (fun y ↦ transversalOneForm i ξ y v) x u -
    fderiv ℝ (fun y ↦ transversalOneForm i ξ y u) x v

/-- Definitional equality for `exteriorDerivTransversalOneForm`. -/
theorem exteriorDerivTransversalOneForm_def (i ξ : V → E) (x u v : V) :
    exteriorDerivTransversalOneForm i ξ x u v =
      fderiv ℝ (fun y ↦ transversalOneForm i ξ y v) x u -
        fderiv ℝ (fun y ↦ transversalOneForm i ξ y u) x v := (rfl)

end TransversalPredicates

section CodimensionOneCriterion

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Codimension-one transversality criterion** under `finrank ℝ E = finrank ℝ V + 1`. -/
theorem isTransversalAt_iff_of_finrank_eq_add_one {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1) :
    IsTransversalAt i ξ x ↔
      Injective (fderiv ℝ i x) ∧ ξ x ∉ LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E) := by
  refine ⟨fun h ↦ ⟨h.injective_fderiv, h.notMem_range⟩, fun ⟨hinj, hnotmem⟩ ↦ ?_⟩
  have _ : FiniteDimensional ℝ V := FiniteDimensional.of_injective (fderiv ℝ i x : V →ₗ[ℝ] E) hinj
  have hsup : LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E) ⊔ (ℝ ∙ ξ x) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hnotmem, LinearMap.finrank_range_of_inj hinj, hdim]
  exact ⟨hinj, fun h0 ↦ hnotmem (h0 ▸ Submodule.zero_mem _),
    Submodule.disjoint_span_singleton_of_notMem hnotmem, codisjoint_iff.mpr hsup⟩

end CodimensionOneCriterion

section FiniteDimensionalSplitting

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem IsTransversalAt.isInvertible_splittingCLM {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) : (splittingCLM i ξ x).IsInvertible := by
  have _ : FiniteDimensional ℝ E :=
    Module.Finite.of_surjective (splittingCLM i ξ x).toLinearMap h.bijective_splittingCLM.2
  exact ⟨(LinearEquiv.ofBijective (splittingCLM i ξ x).toLinearMap
    h.bijective_splittingCLM).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- **Ambient direct-sum decomposition** `z = Di(x)(τ z) + ν z • ξ(x)`. -/
theorem IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (z : E) :
    fderiv ℝ i x (tangentialProj i ξ x z) + conormalForm i ξ x z • ξ x = z := by
  rw [tangentialProj_eq_comp_inverse h, conormalForm_eq_comp_inverse h]
  exact h.isInvertible_splittingCLM.self_apply_inverse z

/-- **Elementwise tangential projection uniqueness**: `z = Di(x) v + c • ξ(x)` implies `τ z = v`. -/
theorem IsTransversalAt.tangentialProj_eq_of_decomp {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) {z : E} {v : V} {c : ℝ}
    (hz : fderiv ℝ i x v + c • ξ x = z) : tangentialProj i ξ x z = v := by
  have hinv : (splittingCLM i ξ x).inverse z = (v, c) :=
    h.isInvertible_splittingCLM.inverse_apply_eq.mpr hz.symm
  rw [tangentialProj_eq_comp_inverse h, ContinuousLinearMap.comp_apply, hinv]; rfl

/-- **Elementwise conormal `1`-form uniqueness**: `z = Di(x) v + c • ξ(x)` implies `ν z = c`. -/
theorem IsTransversalAt.conormalForm_eq_of_decomp {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) {z : E} {v : V} {c : ℝ}
    (hz : fderiv ℝ i x v + c • ξ x = z) : conormalForm i ξ x z = c := by
  have hinv : (splittingCLM i ξ x).inverse z = (v, c) :=
    h.isInvertible_splittingCLM.inverse_apply_eq.mpr hz.symm
  rw [conormalForm_eq_comp_inverse h, ContinuousLinearMap.comp_apply, hinv]; rfl

/-- **Uniqueness of tangential projection and conormal `1`-form** from the ambient splitting. -/
theorem IsTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) {τ' : E →L[ℝ] V} {ν' : E →L[ℝ] ℝ}
    (hdecomp : ∀ z : E, fderiv ℝ i x (τ' z) + ν' z • ξ x = z) :
    τ' = tangentialProj i ξ x ∧ ν' = conormalForm i ξ x :=
  ⟨ContinuousLinearMap.ext fun z ↦ (h.tangentialProj_eq_of_decomp (hdecomp z)).symm,
    ContinuousLinearMap.ext fun z ↦ (h.conormalForm_eq_of_decomp (hdecomp z)).symm⟩

/-- Tangential projection restricts to the identity inverse on `Di(x) v`: `τ(Di(x) v) = v`. -/
@[grind =] theorem IsTransversalAt.tangentialProj_fderiv {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (v : V) : tangentialProj i ξ x (fderiv ℝ i x v) = v :=
  h.tangentialProj_eq_of_decomp (c := 0) (by simp)

/-- Tangential projection annihilates the transversal vector: `τ(ξ(x)) = 0`. -/
@[grind =] theorem IsTransversalAt.tangentialProj_normal {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) : tangentialProj i ξ x (ξ x) = 0 :=
  h.tangentialProj_eq_of_decomp (v := 0) (c := 1) (by simp)

/-- Conormal `1`-form annihilates tangent vectors: `ν(Di(x) v) = 0`. -/
@[grind =] theorem IsTransversalAt.conormalForm_fderiv {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (v : V) : conormalForm i ξ x (fderiv ℝ i x v) = 0 :=
  h.conormalForm_eq_of_decomp (v := v) (c := 0) (by simp)

/-- Conormal `1`-form normalizes the transversal vector to `1`: `ν(ξ(x)) = 1`. -/
@[grind =] theorem IsTransversalAt.conormalForm_normal {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) : conormalForm i ξ x (ξ x) = 1 :=
  h.conormalForm_eq_of_decomp (v := 0) (c := 1) (by simp)

/-- **Affine Gauss formula**: `D(Di)(x)(v)(w) = Di(x)(Γ(x)(v, w)) + h(x)(v, w) • ξ(x)`. -/
theorem IsTransversalAt.fderiv_fderiv_eq_gauss {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (v w : V) :
    fderiv ℝ (fderiv ℝ i) x v w =
      fderiv ℝ i x (affineConnectionForm i ξ x v w) + affineFundamentalForm i ξ x v w • ξ x :=
  (h.fderiv_tangentialProj_add_conormalForm_smul (fderiv ℝ (fderiv ℝ i) x v w)).symm

/-- **Affine Weingarten formula**: `Dξ(x)(v) = -Di(x)(S(x) v) + θ(x) v • ξ(x)`. -/
theorem IsTransversalAt.fderiv_normal_eq_weingarten {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (v : V) :
    fderiv ℝ ξ x v =
      -fderiv ℝ i x (affineShapeOperator i ξ x v) + transversalOneForm i ξ x v • ξ x := by
  rw [affineShapeOperator_apply, map_neg, neg_neg, transversalOneForm_apply]
  exact (h.fderiv_tangentialProj_add_conormalForm_smul (fderiv ℝ ξ x v)).symm

/-- **Vector-field affine Gauss formula** for `C²` `i` and differentiable `Y` at `x`. -/
theorem IsTransversalAt.fderiv_fderiv_vectorField_eq {i ξ : V → E} {x : V}
    (h : IsTransversalAt i ξ x) (hi : ContDiffAt ℝ 2 i x) {Y : V → V}
    (hY : DifferentiableAt ℝ Y x) (v : V) :
    fderiv ℝ (fun y ↦ fderiv ℝ i y (Y y)) x v =
      fderiv ℝ i x (affineCovDeriv i ξ v Y x) + affineFundamentalForm i ξ x v (Y x) • ξ x := by
  rw [fderiv_clm_apply (hi.hasFDerivAt_fderiv le_rfl).differentiableAt hY, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    h.fderiv_fderiv_eq_gauss v (Y x), affineCovDeriv_def, map_add]; abel

private theorem smul_normal_decomp {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0) :
    tangentialProj i (fun y ↦ φ y • ξ y) x = tangentialProj i ξ x ∧
      conormalForm i (fun y ↦ φ y • ξ y) x = (φ x)⁻¹ • conormalForm i ξ x := by
  have hpair := (h.smul_normal hφ).eq_tangentialProj_and_conormalForm_of_decomp
    (τ' := tangentialProj i ξ x) (ν' := (φ x)⁻¹ • conormalForm i ξ x) fun z ↦ by
      simp only [smul_apply, smul_eq_mul]; rw [mul_comm, ← smul_smul, inv_smul_smul₀ hφ]
      exact h.fderiv_tangentialProj_add_conormalForm_smul z
  exact ⟨hpair.1.symm, hpair.2.symm⟩

/-- Rescaling `ξ` by `φ` with `φ x ≠ 0` leaves `tangentialProj` unchanged at `x`. -/
theorem tangentialProj_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V} (h : IsTransversalAt i ξ x)
    (hφ : φ x ≠ 0) : tangentialProj i (fun y ↦ φ y • ξ y) x = tangentialProj i ξ x :=
  (smul_normal_decomp h hφ).1

/-- Rescaling `ξ` by `φ` with `φ x ≠ 0` scales `conormalForm` by `(φ x)⁻¹` at `x`. -/
theorem conormalForm_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V} (h : IsTransversalAt i ξ x)
    (hφ : φ x ≠ 0) : conormalForm i (fun y ↦ φ y • ξ y) x = (φ x)⁻¹ • conormalForm i ξ x :=
  (smul_normal_decomp h hφ).2

/-- Rescaling `ξ` by `φ` with `φ x ≠ 0` leaves `affineConnectionForm` unchanged at `x`. -/
theorem affineConnectionForm_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0) :
    affineConnectionForm i (fun y ↦ φ y • ξ y) x = affineConnectionForm i ξ x := by
  ext v w; simp [tangentialProj_smul_normal h hφ]

/-- Rescaling `ξ` by `φ` with `φ x ≠ 0` scales `affineFundamentalForm` by `(φ x)⁻¹` at `x`. -/
theorem affineFundamentalForm_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0) :
    affineFundamentalForm i (fun y ↦ φ y • ξ y) x = (φ x)⁻¹ • affineFundamentalForm i ξ x := by
  ext v w; simp [conormalForm_smul_normal h hφ]

/-- **Normal rescaling of the affine shape operator**: `S_{i, φ • ξ}(x) = φ x • S_{i,ξ}(x)`. -/
theorem affineShapeOperator_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0)
    (hξd : DifferentiableAt ℝ ξ x) (hφd : DifferentiableAt ℝ φ x) :
    affineShapeOperator i (fun y ↦ φ y • ξ y) x = φ x • affineShapeOperator i ξ x := by
  have hfd : fderiv ℝ (fun y ↦ φ y • ξ y) x =
      φ x • fderiv ℝ ξ x + (fderiv ℝ φ x).smulRight (ξ x) :=
    (hφd.hasFDerivAt.smul hξd.hasFDerivAt).fderiv
  ext v; rw [affineShapeOperator_apply, tangentialProj_smul_normal h hφ, hfd]
  simp [map_add, map_smul, h.tangentialProj_normal]

/-- **Normal rescaling of the transversal `1`-form**: `θ_{i, φ • ξ}(x) = θ + (φ x)⁻¹ Dφ(x)`. -/
theorem transversalOneForm_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0)
    (hξd : DifferentiableAt ℝ ξ x) (hφd : DifferentiableAt ℝ φ x) (v : V) :
    transversalOneForm i (fun y ↦ φ y • ξ y) x v =
      transversalOneForm i ξ x v + (φ x)⁻¹ * fderiv ℝ φ x v := by
  have hfd : fderiv ℝ (fun y ↦ φ y • ξ y) x =
      φ x • fderiv ℝ ξ x + (fderiv ℝ φ x).smulRight (ξ x) :=
    (hφd.hasFDerivAt.smul hξd.hasFDerivAt).fderiv
  rw [transversalOneForm_apply, conormalForm_smul_normal h hφ, hfd]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    h.conormalForm_normal, smul_eq_mul, mul_one, ← transversalOneForm_apply]
  rw [mul_inv_cancel_left₀ hφ, mul_comm]

/-! ### Fundamental affine Gauss, Codazzi, and Ricci equations -/

private theorem differentiableAt_splitting_inverse {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) :
    DifferentiableAt ℝ (fun y ↦ (splittingCLM i ξ y).inverse) x :=
  ((contDiffAt_splittingCLM (n := 2) (by norm_num; exact hi) hξ).clm_inverse
    htrans.self_of_nhds.isInvertible_splittingCLM).differentiableAt (by norm_num)

private theorem differentiableAt_tangentialProj {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) :
    DifferentiableAt ℝ (tangentialProj i ξ) x :=
  ((ContinuousLinearMap.compL ℝ E (V × ℝ) V (ContinuousLinearMap.fst ℝ V ℝ)).differentiableAt.comp x
    (differentiableAt_splitting_inverse htrans hi hξ)).congr_of_eventuallyEq
      (htrans.mono fun _ hy ↦ tangentialProj_eq_comp_inverse hy)

private theorem differentiableAt_conormalForm {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) :
    DifferentiableAt ℝ (conormalForm i ξ) x :=
  ((ContinuousLinearMap.compL ℝ E (V × ℝ) ℝ (ContinuousLinearMap.snd ℝ V ℝ)).differentiableAt.comp x
    (differentiableAt_splitting_inverse htrans hi hξ)).congr_of_eventuallyEq
      (htrans.mono fun _ hy ↦ conormalForm_eq_comp_inverse hy)

private theorem fderiv_fderiv_fderiv_apply_eq_gauss_codazzi {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v w : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ i y w)) x u v =
      fderiv ℝ i x
        (fderiv ℝ (fun y ↦ affineConnectionForm i ξ y v w) x u +
          affineConnectionForm i ξ x u (affineConnectionForm i ξ x v w) -
          affineFundamentalForm i ξ x v w • affineShapeOperator i ξ x u) +
      (fderiv ℝ (fun y ↦ affineFundamentalForm i ξ y v w) x u +
        affineFundamentalForm i ξ x u (affineConnectionForm i ξ x v w) +
        transversalOneForm i ξ x u * affineFundamentalForm i ξ x v w) • ξ x := by
  have hx := htrans.self_of_nhds
  have hDi : ContDiffAt ℝ 2 (fderiv ℝ i) x := hi.fderiv_right (m := 2) (by norm_num)
  have hFw : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ i y w) x := hDi.clm_apply contDiffAt_const
  have hDFw : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ i z w) y v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ i y (affineConnectionForm i ξ y v w) +
        affineFundamentalForm i ξ y v w • ξ y := by
    filter_upwards [htrans, hDi.eventually (by simp)] with y hy hyDi
    rw [fderiv_clm_apply_const_apply (hyDi.differentiableAt (by norm_num)) w v]
    exact hy.fderiv_fderiv_eq_gauss v w
  rw [← fderiv_clm_apply_const_apply
    ((hFw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) v u, hDFw.fderiv_eq]
  have hdΓ : DifferentiableAt ℝ (fun y ↦ affineConnectionForm i ξ y v w) x :=
    (differentiableAt_tangentialProj htrans hi hξ).clm_apply
      (differentiableAt_fderiv_fderiv_apply hi v w)
  have hdh : DifferentiableAt ℝ (fun y ↦ affineFundamentalForm i ξ y v w) x :=
    (differentiableAt_conormalForm htrans hi hξ).clm_apply
      (differentiableAt_fderiv_fderiv_apply hi v w)
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ i y (affineConnectionForm i ξ y v w))
      (fderiv ℝ (fun y ↦ fderiv ℝ i y (affineConnectionForm i ξ y v w)) x) x :=
    ((hDi.differentiableAt (by norm_num)).clm_apply hdΓ).hasFDerivAt
  have hd2 : HasFDerivAt (fun y ↦ affineFundamentalForm i ξ y v w • ξ y)
      (affineFundamentalForm i ξ x v w • fderiv ℝ ξ x +
        (fderiv ℝ (fun y ↦ affineFundamentalForm i ξ y v w) x).smulRight (ξ x)) x :=
    hdh.hasFDerivAt.smul (hξ.differentiableAt (by norm_num)).hasFDerivAt
  rw [(hd1.fun_add hd2).fderiv, add_apply,
    hx.fderiv_fderiv_vectorField_eq (hi.of_le (by norm_num)) hdΓ u, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hx.fderiv_normal_eq_weingarten u, affineCovDeriv_def]
  simp only [map_add, map_sub, map_smul, smul_add, smul_neg, add_smul, smul_smul,
    mul_comm (affineFundamentalForm i ξ x v w)]; abel

/-- **Affine Gauss curvature equation**: `R_x(u, v)w = h(v, w) • S u - h(u, w) • S v`. -/
theorem affineCurvature_eq_gauss {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v w : V) :
    affineCurvature i ξ x u v w =
      affineFundamentalForm i ξ x v w • affineShapeOperator i ξ x u -
        affineFundamentalForm i ξ x u w • affineShapeOperator i ξ x v := by
  have hx := htrans.self_of_nhds
  have hFw : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ i y w) x :=
    (hi.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have heq := congrArg (tangentialProj i ξ x)
    ((fderiv_fderiv_fderiv_apply_eq_gauss_codazzi htrans hi hξ u v w).symm.trans
      (((hFw.isSymmSndFDerivAt (by simp)).eq u v).trans
        (fderiv_fderiv_fderiv_apply_eq_gauss_codazzi htrans hi hξ v u w)))
  simp only [map_add, map_smul, hx.tangentialProj_fderiv, hx.tangentialProj_normal,
    smul_zero, add_zero] at heq
  rw [affineCurvature_def]
  have hlin := congrArg (fun z ↦ z +
    (affineFundamentalForm i ξ x v w • affineShapeOperator i ξ x u -
      affineFundamentalForm i ξ x u w • affineShapeOperator i ξ x v)) (sub_eq_zero.mpr heq)
  rw [zero_add] at hlin; exact (by abel : _ = _).trans hlin

/-- **Affine Codazzi equation for `h`**: `(∇_u h)(v, w) + θ(u) h(v, w)` is symmetric in `(u, v)`. -/
theorem codazzi_affineFundamentalForm {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v w : V) :
    covDerivAffineFundamentalForm i ξ x u v w +
        transversalOneForm i ξ x u * affineFundamentalForm i ξ x v w =
      covDerivAffineFundamentalForm i ξ x v u w +
        transversalOneForm i ξ x v * affineFundamentalForm i ξ x u w := by
  have hx := htrans.self_of_nhds
  have hFw : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ i y w) x :=
    (hi.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have heq := congrArg (conormalForm i ξ x)
    ((fderiv_fderiv_fderiv_apply_eq_gauss_codazzi htrans hi hξ u v w).symm.trans
      (((hFw.isSymmSndFDerivAt (by simp)).eq u v).trans
        (fderiv_fderiv_fderiv_apply_eq_gauss_codazzi htrans hi hξ v u w)))
  simp only [map_add, map_smul, hx.conormalForm_fderiv, hx.conormalForm_normal,
    smul_eq_mul, mul_one, zero_add] at heq
  rw [covDerivAffineFundamentalForm_def, covDerivAffineFundamentalForm_def,
    affineConnectionForm_comm (hi.of_le (by norm_num)) v u]; linarith

/-- **Cubic form symmetry in the equiaffine case**: `(∇_u h)_x(v, w) = (∇_v h)_x(u, w)`. -/
theorem covDerivAffineFundamentalForm_swap_first_second_of_isEquiaffineAt {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y) (hequi : IsEquiaffineAt i ξ x)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v w : V) :
    covDerivAffineFundamentalForm i ξ x u v w = covDerivAffineFundamentalForm i ξ x v u w := by
  simpa [hequi.transversalOneForm_eq_zero] using codazzi_affineFundamentalForm htrans hi hξ u v w

private theorem fderiv_fderiv_normal_eq_codazzi_ricci {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v : V) :
    fderiv ℝ (fderiv ℝ ξ) x u v =
      fderiv ℝ i x
        (-fderiv ℝ (fun y ↦ affineShapeOperator i ξ y v) x u -
          affineConnectionForm i ξ x u (affineShapeOperator i ξ x v) -
          transversalOneForm i ξ x v • affineShapeOperator i ξ x u) +
      (-affineFundamentalForm i ξ x u (affineShapeOperator i ξ x v) +
        fderiv ℝ (fun y ↦ transversalOneForm i ξ y v) x u +
        transversalOneForm i ξ x u * transversalOneForm i ξ x v) • ξ x := by
  have hx := htrans.self_of_nhds
  have hi2 : ContDiffAt ℝ 2 i x := hi.of_le (by norm_num)
  have hDξ := (hξ.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hev : (fun y ↦ fderiv ℝ ξ y v) =ᶠ[𝓝 x]
      fun y ↦ -fderiv ℝ i y (affineShapeOperator i ξ y v) + transversalOneForm i ξ y v • ξ y :=
    htrans.mono fun _ hy ↦ hy.fderiv_normal_eq_weingarten v
  rw [← fderiv_clm_apply_const_apply hDξ v u, hev.fderiv_eq]
  have hDξv := hDξ.clm_apply (differentiableAt_const v)
  have hdS : DifferentiableAt ℝ (fun y ↦ affineShapeOperator i ξ y v) x :=
    ((differentiableAt_tangentialProj htrans hi hξ).clm_apply hDξv).neg
  have hdθ : DifferentiableAt ℝ (fun y ↦ transversalOneForm i ξ y v) x :=
    (differentiableAt_conormalForm htrans hi hξ).clm_apply hDξv
  have hd1 : HasFDerivAt (fun y ↦ -fderiv ℝ i y (affineShapeOperator i ξ y v))
      (-fderiv ℝ (fun y ↦ fderiv ℝ i y (affineShapeOperator i ξ y v)) x) x :=
    ((hi2.hasFDerivAt_fderiv le_rfl).differentiableAt.clm_apply hdS).hasFDerivAt.neg
  have hd2 : HasFDerivAt (fun y ↦ transversalOneForm i ξ y v • ξ y)
      (transversalOneForm i ξ x v • fderiv ℝ ξ x +
        (fderiv ℝ (fun y ↦ transversalOneForm i ξ y v) x).smulRight (ξ x)) x :=
    hdθ.hasFDerivAt.smul (hξ.differentiableAt (by norm_num)).hasFDerivAt
  rw [(hd1.fun_add hd2).fderiv, add_apply, neg_apply,
    hx.fderiv_fderiv_vectorField_eq hi2 hdS u, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hx.fderiv_normal_eq_weingarten u, affineCovDeriv_def]
  simp only [map_add, map_sub, map_neg, map_smul, neg_add, smul_add, smul_neg, neg_smul, add_smul,
    smul_smul, mul_comm (transversalOneForm i ξ x v)]; abel

/-- **Affine Codazzi equation for `S`**: `(∇_u S)(v) - θ(u) • S v` is symmetric in `(u, v)`. -/
theorem codazzi_affineShapeOperator {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v : V) :
    covDerivAffineShapeOperator i ξ x u v -
        transversalOneForm i ξ x u • affineShapeOperator i ξ x v =
      covDerivAffineShapeOperator i ξ x v u -
        transversalOneForm i ξ x v • affineShapeOperator i ξ x u := by
  have hx := htrans.self_of_nhds
  have heq := congrArg (fun z ↦ -tangentialProj i ξ x z)
    ((fderiv_fderiv_normal_eq_codazzi_ricci htrans hi hξ u v).symm.trans
      (((hξ.isSymmSndFDerivAt (by simp)).eq u v).trans
        (fderiv_fderiv_normal_eq_codazzi_ricci htrans hi hξ v u)))
  simp only [map_add, map_smul, hx.tangentialProj_fderiv, hx.tangentialProj_normal,
    smul_zero, add_zero] at heq
  rw [covDerivAffineShapeOperator_def, covDerivAffineShapeOperator_def,
    affineConnectionForm_comm (hi.of_le (by norm_num)) v u]
  have hlin := congrArg (fun z ↦ z - affineShapeOperator i ξ x (affineConnectionForm i ξ x u v) -
    transversalOneForm i ξ x v • affineShapeOperator i ξ x u -
    transversalOneForm i ξ x u • affineShapeOperator i ξ x v) heq
  exact (by abel : _ = _).trans (hlin.trans (by abel))

/-- **Affine Ricci equation**: `h(x)(u, S(x) v) - h(x)(v, S(x) u) = (dθ)_x(u, v)`. -/
theorem affine_ricci_equation {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x) (u v : V) :
    affineFundamentalForm i ξ x u (affineShapeOperator i ξ x v) -
        affineFundamentalForm i ξ x v (affineShapeOperator i ξ x u) =
      exteriorDerivTransversalOneForm i ξ x u v := by
  have hx := htrans.self_of_nhds
  have heq := congrArg (conormalForm i ξ x)
    ((fderiv_fderiv_normal_eq_codazzi_ricci htrans hi hξ u v).symm.trans
      (((hξ.isSymmSndFDerivAt (by simp)).eq u v).trans
        (fderiv_fderiv_normal_eq_codazzi_ricci htrans hi hξ v u)))
  simp only [map_add, map_smul, hx.conormalForm_fderiv, hx.conormalForm_normal,
    smul_eq_mul, mul_one, zero_add] at heq
  rw [exteriorDerivTransversalOneForm_def]; linarith

/-- **Self-adjointness of `S` with respect to `h`** when `(dθ)_x = 0`. -/
theorem affineFundamentalForm_affineShapeOperator_comm {i ξ : V → E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y)
    (hi : ContDiffAt ℝ 3 i x) (hξ : ContDiffAt ℝ 2 ξ x)
    (hdθ : ∀ u v : V, exteriorDerivTransversalOneForm i ξ x u v = 0) (u v : V) :
    affineFundamentalForm i ξ x (affineShapeOperator i ξ x u) v =
      affineFundamentalForm i ξ x u (affineShapeOperator i ξ x v) := by
  have hricci := affine_ricci_equation htrans hi hξ u v
  rw [hdθ u v, sub_eq_zero] at hricci
  rw [affineFundamentalForm_comm (hi.of_le (by norm_num)) (affineShapeOperator i ξ x u) v, hricci]

end FiniteDimensionalSplitting

/-! ### Full general affine group invariance -/

section AffineInvariance

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem fderiv_affineEquiv_comp_eq (i : V → E) (A : E ≃ᵃ[ℝ] E) :
    fderiv ℝ (A ∘ i) =
      fun y ↦ (A.linear.toContinuousLinearEquiv : E →L[ℝ] E).comp (fderiv ℝ i y) := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  funext y
  have hcomp : A ∘ i = fun z ↦ (L ∘ i) z + A (0 : E) := funext fun z ↦ by
    have hv := A.map_vadd (0 : E) (i z)
    rwa [vadd_eq_add, add_zero, vadd_eq_add] at hv
  rw [hcomp, fderiv_add_const, L.comp_fderiv]

/-- **Full general affine group invariance of transversality** under `A : E ≃ᵃ[ℝ] E`. -/
theorem isTransversalAt_affineEquiv_comp_iff {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E) :
    IsTransversalAt (A ∘ i) (A.linear ∘ ξ) x ↔ IsTransversalAt i ξ x := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  have hfderiv := congrFun (fderiv_affineEquiv_comp_eq i A) x
  have hrange : LinearMap.range (fderiv ℝ (A ∘ i) x : V →ₗ[ℝ] E) =
      Submodule.map A.linear.toLinearMap (LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) := by
    rw [hfderiv]; ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨fderiv ℝ i x v, ⟨v, rfl⟩, hv⟩, fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩
  have hspan : (ℝ ∙ (A.linear ∘ ξ) x) = Submodule.map A.linear.toLinearMap (ℝ ∙ ξ x) := by
    simp [Function.comp_apply, Submodule.map_span]
  rw [isTransversalAt_iff, isTransversalAt_iff, hrange, hspan, hfderiv]
  exact and_congr (L.injective.of_comp_iff _)
    (and_congr (by simp [Function.comp_apply])
      (Submodule.orderIsoMapComap A.linear).isCompl_iff.symm)

private theorem fderiv_fderiv_affineEquiv_comp {i : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hi : ContDiffAt ℝ 2 i x) :
    fderiv ℝ (fderiv ℝ (A ∘ i)) x =
      (ContinuousLinearMap.compL ℝ V E E (A.linear.toContinuousLinearEquiv : E →L[ℝ] E)).comp
        (fderiv ℝ (fderiv ℝ i) x) := by
  rw [fderiv_affineEquiv_comp_eq i A]
  exact ((ContinuousLinearMap.compL ℝ V E E
    (A.linear.toContinuousLinearEquiv : E →L[ℝ] E)).hasFDerivAt.comp x
      (hi.hasFDerivAt_fderiv le_rfl)).fderiv

variable [FiniteDimensional ℝ V]

private theorem proj_conormal_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E) :
    tangentialProj (A ∘ i) (A.linear ∘ ξ) x =
        (tangentialProj i ξ x).comp (A.linear.toContinuousLinearEquiv.symm : E →L[ℝ] E) ∧
      conormalForm (A ∘ i) (A.linear ∘ ξ) x =
        (conormalForm i ξ x).comp (A.linear.toContinuousLinearEquiv.symm : E →L[ℝ] E) := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  by_cases h : IsTransversalAt i ξ x
  · have hA := (isTransversalAt_affineEquiv_comp_iff A).mpr h
    have hpair := hA.eq_tangentialProj_and_conormalForm_of_decomp
      (τ' := (tangentialProj i ξ x).comp (L.symm : E →L[ℝ] E))
      (ν' := (conormalForm i ξ x).comp (L.symm : E →L[ℝ] E)) fun z ↦ by
        rw [congrFun (fderiv_affineEquiv_comp_eq i A) x]
        simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
        have hz := congrArg L (h.fderiv_tangentialProj_add_conormalForm_smul (L.symm z))
        rw [map_add, map_smul, L.apply_symm_apply] at hz; exact hz
    exact ⟨hpair.1.symm, hpair.2.symm⟩
  · have hA := mt (isTransversalAt_affineEquiv_comp_iff A).mp h
    simp [tangentialProj_of_not_isTransversalAt hA, tangentialProj_of_not_isTransversalAt h,
      conormalForm_of_not_isTransversalAt hA, conormalForm_of_not_isTransversalAt h]

/-- **Affine invariance of the induced connection** `Γ_{A ∘ i, A.linear ∘ ξ}(x) = Γ_{i,ξ}(x)`. -/
theorem affineConnectionForm_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hi : ContDiffAt ℝ 2 i x) :
    affineConnectionForm (A ∘ i) (A.linear ∘ ξ) x = affineConnectionForm i ξ x := by
  ext v w; rw [affineConnectionForm_apply, fderiv_fderiv_affineEquiv_comp A hi,
    (proj_conormal_affineEquiv_comp A).1]; simp

/-- **Affine invariance of the fundamental form** `h_{A ∘ i, A.linear ∘ ξ}(x) = h_{i,ξ}(x)`. -/
theorem affineFundamentalForm_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hi : ContDiffAt ℝ 2 i x) :
    affineFundamentalForm (A ∘ i) (A.linear ∘ ξ) x = affineFundamentalForm i ξ x := by
  ext v w; rw [affineFundamentalForm_apply, fderiv_fderiv_affineEquiv_comp A hi,
    (proj_conormal_affineEquiv_comp A).2]; simp

/-- **Affine invariance of the affine shape operator** `S_{A ∘ i, A.linear ∘ ξ}(x) = S_{i,ξ}(x)`. -/
theorem affineShapeOperator_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hξ : DifferentiableAt ℝ ξ x) :
    affineShapeOperator (A ∘ i) (A.linear ∘ ξ) x = affineShapeOperator i ξ x := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  have hfξ : fderiv ℝ (A.linear ∘ ξ) x = (L : E →L[ℝ] E).comp (fderiv ℝ ξ x) :=
    (L.hasFDerivAt.comp x hξ.hasFDerivAt).fderiv
  ext v; rw [affineShapeOperator_apply, hfξ, (proj_conormal_affineEquiv_comp A).1]; simp [L]

/-- **Affine invariance of the transversal `1`-form** `θ_{A ∘ i, A.linear ∘ ξ}(x) = θ_{i,ξ}(x)`. -/
theorem transversalOneForm_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hξ : DifferentiableAt ℝ ξ x) :
    transversalOneForm (A ∘ i) (A.linear ∘ ξ) x = transversalOneForm i ξ x := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  have hfξ : fderiv ℝ (A.linear ∘ ξ) x = (L : E →L[ℝ] E).comp (fderiv ℝ ξ x) :=
    (L.hasFDerivAt.comp x hξ.hasFDerivAt).fderiv
  ext v; rw [transversalOneForm_apply, hfξ, (proj_conormal_affineEquiv_comp A).2]; simp [L]

end AffineInvariance

/-! ### Bridge to Euclidean second fundamental form and shape operator -/

section EuclideanBridge

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unit orthogonal normal transversality** in a codimension-one real inner product space. -/
theorem isTransversalAt_of_unit_orthogonal {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    (hinj : Injective (fderiv ℝ i x)) (horth : ξ x ∈ (fderiv ℝ i x).rangeᗮ) (hnorm : ‖ξ x‖ = 1) :
    IsTransversalAt i ξ x := by
  rw [isTransversalAt_iff_of_finrank_eq_add_one hdim]
  refine ⟨hinj, fun hmem ↦ ?_⟩
  have h0 : ⟪ξ x, ξ x⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hmem horth
  rw [real_inner_self_eq_norm_mul_norm, hnorm, mul_one] at h0; exact one_ne_zero h0

variable [FiniteDimensional ℝ V]

/-- For a unit orthogonal normal in codimension one, `conormalForm i ξ x z = ⟪ξ x, z⟫`. -/
theorem conormalForm_eq_inner_of_unit_orthogonal {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    (hinj : Injective (fderiv ℝ i x)) (horth : ξ x ∈ (fderiv ℝ i x).rangeᗮ)
    (hnorm : ‖ξ x‖ = 1) (z : E) : conormalForm i ξ x z = ⟪ξ x, z⟫ := by
  have ht := isTransversalAt_of_unit_orthogonal hdim hinj horth hnorm
  have hz := congrArg (fun w ↦ ⟪ξ x, w⟫) (ht.fderiv_tangentialProj_add_conormalForm_smul z)
  have htan : ⟪ξ x, fderiv ℝ i x (tangentialProj i ξ x z)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) horth
  rwa [inner_add_right, htan, zero_add, real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm, hnorm, mul_one, mul_one] at hz

/-- **Euclidean bridge for the affine fundamental form** against `TauCeti.secondFundamentalForm`. -/
theorem affineFundamentalForm_eq_inner_secondFundamentalForm {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    (hinj : Injective (fderiv ℝ i x)) (horth : ξ x ∈ (fderiv ℝ i x).rangeᗮ)
    (hnorm : ‖ξ x‖ = 1) (v w : V) :
    affineFundamentalForm i ξ x v w = ⟪ξ x, secondFundamentalForm ℝ i x v w⟫ := by
  rw [affineFundamentalForm_apply, conormalForm_eq_inner_of_unit_orthogonal hdim hinj horth hnorm,
    inner_secondFundamentalForm_apply_of_mem_orthogonal horth]

/-- **Unit-norm normals are equiaffine**: `‖ξ‖ = 1` near `x` implies `θ(x) = 0` and equiaffinity. -/
theorem transversalOneForm_eq_zero_of_eventually_norm_eq_one {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    (hinj : Injective (fderiv ℝ i x)) (horth : ξ x ∈ (fderiv ℝ i x).rangeᗮ)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖ξ y‖ = 1) (hξ : DifferentiableAt ℝ ξ x) :
    transversalOneForm i ξ x = 0 ∧ IsEquiaffineAt i ξ x := by
  have hx : ‖ξ x‖ = 1 := hnorm.self_of_nhds
  have hθ : transversalOneForm i ξ x = 0 := by
    ext v
    rw [transversalOneForm_apply, conormalForm_eq_inner_of_unit_orthogonal hdim hinj horth hx,
      zero_apply]
    have hev : (fun y ↦ ⟪ξ y, ξ y⟫) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hnorm] with y hy; rw [real_inner_self_eq_norm_mul_norm, hy, mul_one]
    have hval := fderiv_inner_apply ℝ hξ hξ v
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, real_inner_comm (ξ x)] at hval; linarith
  exact ⟨hθ, isTransversalAt_of_unit_orthogonal hdim hinj horth hx, hθ⟩

/-- **Euclidean bridge for the affine shape operator** against `TauCeti.shapeOperator`. -/
theorem affineShapeOperator_toLinearMap_eq_shapeOperator {i ξ : V → E} {x : V}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1) (hinj : Injective (fderiv ℝ i x))
    (hnorm : ∀ᶠ y in 𝓝 x, ‖ξ y‖ = 1) (horth : ∀ᶠ y in 𝓝 x, ξ y ∈ (fderiv ℝ i y).rangeᗮ)
    (hξ : DifferentiableAt ℝ ξ x) (hi : ContDiffAt ℝ 2 i x) :
    (affineShapeOperator i ξ x : V →ₗ[ℝ] V) = shapeOperator i x (ξ x) := by
  have hx_orth : ξ x ∈ (fderiv ℝ i x).rangeᗮ := horth.self_of_nhds
  obtain ⟨hθ, ht, _⟩ :=
    transversalOneForm_eq_zero_of_eventually_norm_eq_one hdim hinj hx_orth hnorm hξ
  refine (eq_shapeOperator_iff hinj).mpr fun v w ↦ ?_
  have hw_orth : (fun y ↦ ⟪ξ y, fderiv ℝ i y w⟫) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    horth.mono fun _ hy ↦ Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) hy
  have hDiw := hi.hasFDerivAt_fderiv_apply le_rfl w
  have hval := fderiv_inner_apply ℝ hξ hDiw.differentiableAt v
  rw [hw_orth.fderiv_eq, fderiv_const_apply, zero_apply, hDiw.fderiv,
    ContinuousLinearMap.flip_apply] at hval
  have hweing := ht.fderiv_normal_eq_weingarten v
  rw [hθ, zero_apply, zero_smul, add_zero] at hweing
  rw [hweing, inner_neg_left, ← inner_secondFundamentalForm_apply_of_mem_orthogonal hx_orth] at hval
  change ⟪fderiv ℝ i x (affineShapeOperator i ξ x v), fderiv ℝ i x w⟫ = _; linarith

end EuclideanBridge

/-! ### Non-vacuity and separating witnesses in `ℝ² → ℝ³` -/

section EuclideanWitnesses

private def planeImmersion : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (PiLp.single 2 (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (PiLp.single 2 (1 : Fin 3) 1)

private def unitVerticalNormal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ PiLp.single 2 (2 : Fin 3) 1

private theorem isEquiaffineAt_planeImmersion_unitVerticalNormal :
    IsEquiaffineAt planeImmersion unitVerticalNormal 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp [finrank_euclideanSpace]
  have hinj : Injective planeImmersion := fun u v huv ↦ by
    ext k; fin_cases k
    · simpa [planeImmersion] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) huv
    · simpa [planeImmersion] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) huv
  have hnotmem : PiLp.single 2 (2 : Fin 3) (1 : ℝ) ∉ LinearMap.range
      (planeImmersion : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rintro ⟨u, hu⟩
    simpa [planeImmersion] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hu
  have ht : IsTransversalAt planeImmersion unitVerticalNormal 0 := by
    rw [isTransversalAt_iff_of_finrank_eq_add_one hdim, planeImmersion.fderiv]
    exact ⟨hinj, hnotmem⟩
  refine ⟨ht, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hc : fderiv ℝ unitVerticalNormal 0 = 0 := fderiv_const_apply (PiLp.single 2 (2 : Fin 3) 1)
  rw [transversalOneForm_apply, zero_apply, hc, zero_apply, map_zero]

/-- **Positive equiaffine witness** on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isEquiaffineAt_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), IsEquiaffineAt i ξ 0 :=
  ⟨planeImmersion, unitVerticalNormal, isEquiaffineAt_planeImmersion_unitVerticalNormal⟩

/-- **Positive transversal witness** on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isTransversalAt_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), IsTransversalAt i ξ 0 :=
  ⟨planeImmersion, unitVerticalNormal,
    isEquiaffineAt_planeImmersion_unitVerticalNormal.isTransversalAt⟩

/-- **Negative transversal witness** on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_not_isTransversalAt_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), ¬ IsTransversalAt i ξ 0 := by
  refine ⟨planeImmersion, fun _ ↦ PiLp.single 2 (0 : Fin 3) 1, fun h ↦ h.notMem_range ?_⟩
  rw [planeImmersion.fderiv]
  exact ⟨PiLp.single 2 (0 : Fin 2) 1, by ext k; fin_cases k <;> simp [planeImmersion]⟩

/-- **Transversal non-equiaffine witness** separating `IsTransversalAt` from `IsEquiaffineAt`. -/
theorem exists_isTransversalAt_and_not_isEquiaffineAt_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsTransversalAt i ξ 0 ∧ ¬ IsEquiaffineAt i ξ 0 := by
  refine ⟨planeImmersion, fun u ↦ (1 + u 0) • unitVerticalNormal u, ?_⟩
  have ht0 := isEquiaffineAt_planeImmersion_unitVerticalNormal.isTransversalAt
  have hφ0 : (fun u : EuclideanSpace ℝ (Fin 2) ↦ 1 + u 0) 0 ≠ 0 := by simp
  refine ⟨ht0.smul_normal hφ0, fun heq ↦ ?_⟩
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hφd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ 1 + u 0) P0 0 := by
    have hsum := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).fun_add P0.hasFDerivAt
    rwa [zero_add] at hsum
  have hθ := transversalOneForm_smul_normal (i := planeImmersion) (ξ := unitVerticalNormal)
    (φ := fun u ↦ 1 + u 0) (x := 0) ht0 hφ0
    (differentiableAt_const _) hφd.differentiableAt (PiLp.single 2 (0 : Fin 2) 1)
  rw [heq.transversalOneForm_eq_zero,
    isEquiaffineAt_planeImmersion_unitVerticalNormal.transversalOneForm_eq_zero,
    zero_apply, hφd.fderiv] at hθ
  simp [P0] at hθ

end EuclideanWitnesses

end TauCeti
