module

public import PaperLib.Geometry.AffineDifferentialGeometry.AffineSphere
public import PaperLib.Geometry.AffineDifferentialGeometry.RadialHomeomorphism
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Centroaffine Hypersurfaces, Conjugate Connections, Integrability, and Uniqueness

Centroaffine differential geometry of hypersurface immersions `x : V → E` equipped with the
position-vector normalization `posNormal x p = -x p` (`TauCeti.centroaffineNormal 0 x`), bridging
`TauCeti.IsTransversalAt` and `TauCeti.AffineSphere` to conjugate coordinate connections, cubic
and Tchebychev forms, Gauss–Codazzi integrability and orthonormal curvature contractions, local
fundamental uniqueness up to `GL(E)`, convex gauge sphere homeomorphisms, and weighted
Beltrami–Laplace elliptic uniqueness on closed Riemannian manifolds.

## Main declarations

- `TauCeti.Centroaffine.posNormal`, `IsCentroaffineAt`, `IsCentroaffineOn`, `conormal`, `metric`,
  `connectionForm`, with Gauss–Weingarten identities (`fderiv_fderiv_eq_gauss`,
  `fderiv_conormal_apply_fderiv`, `fderiv_conormal_apply_self`, `affineCurvature_eq`,
  `covDerivAffineFundamentalForm_comm`) and `GL(E)` equivariance.
- `AreConjugate`, `leviCivitaSymbol`, `differenceTensor`, `covDerivMetric`, `cubicForm`,
  `IsTotallySymmetric3`, `tchebychevForm`, `cubicForm_eq_neg_half_covDerivMetric`,
  `sum_diag_eq_half_trace_of_areConjugate`, `mul_tchebychevForm_eq_sub_half_trace`,
  `deriv_half_log_det_eq_half_trace`.
- `SatisfiesCentroaffineGauss`, `SatisfiesCentroaffineCodazzi`, `orthonormalRicci`,
  `orthonormalScalarCurvature`, `cubicNormSq`, `tchebychevNormSq`,
  `orthonormalRicci_eq_of_centroaffineGauss`, `orthonormalScalarCurvature_eq_of_centroaffineGauss`,
  `centroaffineGauss_ricci_eq`, `centroaffineGauss_norm_eq`.
- `exists_linearEquiv_of_metric_and_connectionForm_eq`,
  `connectionForm_eq_of_metric_and_covDeriv_eq`, `exists_linearEquiv_iff_metric_and_covDeriv_eq`.
- `existsUnique_pos_smul_mem_frontier`, `hyperovaloid_frontier_homeomorph_unitSphere`,
  `mgradient_eq_zero_of_driftLaplaceBeltrami_eq_zero`, `apply_eq_of_driftLaplaceBeltrami_eq_zero`,
  `eq_add_const_of_driftLaplaceBeltrami_eq`, `exists_linearEquiv_of_const_scale`.
- `hemisphereImm`, `isCentroaffineOn_hemisphereImm`, `conormal_hemisphereImm`,
  `metric_hemisphereImm`, and negative witnesses.
-/

@[expose] public section

open Filter Function Module Set
open scoped ContDiff Manifold Matrix RealInnerProductSpace Submodule Topology

noncomputable section

namespace TauCeti.Centroaffine

private def clmEquivOfInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : F →L[ℝ] F) (hfg : g.comp f = ContinuousLinearMap.id ℝ F)
    (hgf : f.comp g = ContinuousLinearMap.id ℝ F) : F ≃L[ℝ] F :=
  { f with
    invFun := g
    left_inv := fun z ↦ congrArg (fun L : F →L[ℝ] F ↦ L z) hfg
    right_inv := fun z ↦ congrArg (fun L : F →L[ℝ] F ↦ L z) hgf
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

/-! ### Section 1: Centroaffine normalization and Gauss–Weingarten equations -/

section PosNormal

/-- **Centroaffine position normal** `y(p) = -x(p)`, realized as `TauCeti.centroaffineNormal 0 x`.
-/
def posNormal {V E : Type*} [AddGroup E] (x : V → E) : V → E :=
  TauCeti.centroaffineNormal 0 x

theorem posNormal_def {V E : Type*} [AddGroup E] (x : V → E) :
    posNormal x = TauCeti.centroaffineNormal 0 x := rfl

@[simp, grind =]
theorem posNormal_apply {V E : Type*} [AddGroup E] (x : V → E) (p : V) :
    posNormal x p = -x p := by
  rw [posNormal_def, TauCeti.centroaffineNormal_apply, zero_sub]

end PosNormal

section Normalization

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An immersion `x : V → E` is **centroaffine** at `p` if `(x, posNormal x)` is transversal at
`p`, i.e. `Dx(p)` is injective, `x p ≠ 0`, and `E = im(Dx(p)) ⊕ ℝ ∙ x p`. -/
def IsCentroaffineAt (x : V → E) (p : V) : Prop :=
  TauCeti.IsTransversalAt x (posNormal x) p

theorem isCentroaffineAt_def (x : V → E) (p : V) :
    IsCentroaffineAt x p = TauCeti.IsTransversalAt x (posNormal x) p := rfl

@[simp, grind =]
theorem isCentroaffineAt_iff {x : V → E} {p : V} :
    IsCentroaffineAt x p ↔ TauCeti.IsTransversalAt x (posNormal x) p := Iff.rfl

/-- At a centroaffine point `p`, `fderiv ℝ x p` is injective. -/
theorem IsCentroaffineAt.injective_fderiv {x : V → E} {p : V} (h : IsCentroaffineAt x p) :
    Injective (fderiv ℝ x p) := TauCeti.IsTransversalAt.injective_fderiv h

/-- At a centroaffine point `p`, the position vector `x p` is nonzero. -/
theorem IsCentroaffineAt.ne_zero {x : V → E} {p : V} (h : IsCentroaffineAt x p) : x p ≠ 0 :=
  fun h0 ↦ TauCeti.IsTransversalAt.ne_zero h (by rw [posNormal_apply, h0, neg_zero])

/-- At a centroaffine point `p`, `x p` does not lie in the tangent image `im(Dx(p))`. -/
theorem IsCentroaffineAt.notMem_range {x : V → E} {p : V} (h : IsCentroaffineAt x p) :
    x p ∉ LinearMap.range (fderiv ℝ x p : V →ₗ[ℝ] E) := fun hmem ↦
  TauCeti.IsTransversalAt.notMem_range h (by rw [posNormal_apply]; exact Submodule.neg_mem _ hmem)

/-- `x : V → E` is **centroaffine on `U`** if it is centroaffine at every `p ∈ U`. -/
def IsCentroaffineOn (x : V → E) (U : Set V) : Prop :=
  ∀ p ∈ U, IsCentroaffineAt x p

theorem isCentroaffineOn_def (x : V → E) (U : Set V) :
    IsCentroaffineOn x U = ∀ p ∈ U, IsCentroaffineAt x p := rfl

@[simp, grind =]
theorem isCentroaffineOn_iff {x : V → E} {U : Set V} :
    IsCentroaffineOn x U ↔ ∀ p ∈ U, IsCentroaffineAt x p := Iff.rfl

/-- Restriction of `IsCentroaffineOn` to a subset. -/
theorem IsCentroaffineOn.mono {x : V → E} {U U' : Set V}
    (h : IsCentroaffineOn x U) (hsub : U' ⊆ U) : IsCentroaffineOn x U' :=
  fun p hp ↦ h p (hsub hp)

/-- **Centroaffine conormal `1`-form** `Y(p) = -ν_{x, posNormal x}(p) : E →L[ℝ] ℝ`, normalized by
`Y(p)(x(p)) = 1` and `Y(p)(Dx(p) v) = 0`. -/
def conormal (x : V → E) (p : V) : E →L[ℝ] ℝ :=
  -TauCeti.conormalForm x (posNormal x) p

theorem conormal_def (x : V → E) (p : V) :
    conormal x p = -TauCeti.conormalForm x (posNormal x) p := rfl

@[simp, grind =]
theorem conormal_apply (x : V → E) (p : V) (z : E) :
    conormal x p z = -TauCeti.conormalForm x (posNormal x) p z := rfl

/-- **Centroaffine metric** `h(p) = h_{x, posNormal x}(p) : V →L[ℝ] V →L[ℝ] ℝ`. -/
def metric (x : V → E) (p : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  TauCeti.affineFundamentalForm x (posNormal x) p

theorem metric_def (x : V → E) (p : V) :
    metric x p = TauCeti.affineFundamentalForm x (posNormal x) p := rfl

@[simp, grind =]
theorem metric_apply (x : V → E) (p v w : V) :
    metric x p v w = TauCeti.affineFundamentalForm x (posNormal x) p v w := rfl

/-- **Centroaffine induced connection** `Γ(p) = Γ_{x, posNormal x}(p) : V →L[ℝ] V →L[ℝ] V`. -/
def connectionForm (x : V → E) (p : V) : V →L[ℝ] V →L[ℝ] V :=
  TauCeti.affineConnectionForm x (posNormal x) p

theorem connectionForm_def (x : V → E) (p : V) :
    connectionForm x p = TauCeti.affineConnectionForm x (posNormal x) p := rfl

@[simp, grind =]
theorem connectionForm_apply (x : V → E) (p v w : V) :
    connectionForm x p v w = TauCeti.affineConnectionForm x (posNormal x) p v w := rfl

/-- Symmetry of the centroaffine metric at a `C²` point of `x`. -/
theorem metric_symm {x : V → E} {p : V} (hx : ContDiffAt ℝ 2 x p) (v w : V) :
    metric x p v w = metric x p w v :=
  TauCeti.affineFundamentalForm_comm hx v w

/-- Symmetry (torsion-freeness) of the centroaffine connection form at a `C²` point of `x`. -/
theorem connectionForm_symm {x : V → E} {p : V} (hx : ContDiffAt ℝ 2 x p) (v w : V) :
    connectionForm x p v w = connectionForm x p w v :=
  TauCeti.affineConnectionForm_comm hx v w

private def centroSplittingCLM (x : V → E) (p : V) : (V × ℝ) →L[ℝ] E :=
  (fderiv ℝ x p).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x p))

private theorem differentiableAt_centroSplittingCLM {x : V → E} {p : V}
    (hx : ContDiffAt ℝ 2 x p) : DifferentiableAt ℝ (centroSplittingCLM x) p := by
  have hDx : DifferentiableAt ℝ (fderiv ℝ x) p :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpos : DifferentiableAt ℝ (posNormal x) p := by
    have heq : posNormal x = fun q ↦ -x q := funext (posNormal_apply x)
    exact heq ▸ (hx.differentiableAt (by norm_num)).neg
  have hsmul : DifferentiableAt ℝ
      (fun q ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x q)) p :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E
      (ContinuousLinearMap.id ℝ ℝ)).differentiableAt.comp p hpos
  have heq : centroSplittingCLM x = fun q ↦ (ContinuousLinearMap.coprodEquivL ℝ :
      ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E))
        (fderiv ℝ x q, (ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x q)) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  exact heq ▸ (ContinuousLinearMap.coprodEquivL ℝ :
    ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E)).differentiableAt.comp p (hDx.prodMk hsmul)

section FiniteDimDomain

variable [FiniteDimensional ℝ V]

/-- **Conormal normalization**: `conormal x p (x p) = 1` at a centroaffine point `p`. -/
@[grind =]
theorem IsCentroaffineAt.conormal_apply_self {x : V → E} {p : V} (h : IsCentroaffineAt x p) :
    conormal x p (x p) = 1 := by
  have hn := TauCeti.IsTransversalAt.conormalForm_normal h
  rw [posNormal_apply, map_neg] at hn
  rw [conormal_apply, hn]

/-- **Conormal orthogonality to tangents**: `conormal x p (Dx(p) v) = 0`. -/
@[grind =]
theorem IsCentroaffineAt.conormal_apply_fderiv {x : V → E} {p : V} (h : IsCentroaffineAt x p)
    (v : V) : conormal x p (fderiv ℝ x p v) = 0 := by
  rw [conormal_apply, TauCeti.IsTransversalAt.conormalForm_fderiv h, neg_zero]

/-- Tangential projection annihilates the position vector `x p`. -/
theorem IsCentroaffineAt.tangentialProj_self {x : V → E} {p : V} (h : IsCentroaffineAt x p) :
    TauCeti.tangentialProj x (posNormal x) p (x p) = 0 := by
  have hn := TauCeti.IsTransversalAt.tangentialProj_normal h
  rw [posNormal_apply, map_neg, neg_eq_zero] at hn
  exact hn

/-- Every centroaffine immersion is equiaffine at each differentiable point. -/
theorem IsCentroaffineAt.isEquiaffineAt {x : V → E} {p : V} (h : IsCentroaffineAt x p)
    (hx : DifferentiableAt ℝ x p) : TauCeti.IsEquiaffineAt x (posNormal x) p :=
  TauCeti.isEquiaffineAt_centroaffineNormal h hx

/-- The affine shape operator of a centroaffine immersion is the identity `id_V`. -/
theorem IsCentroaffineAt.affineShapeOperator_eq_id {x : V → E} {p : V} (h : IsCentroaffineAt x p)
    (hx : DifferentiableAt ℝ x p) :
    TauCeti.affineShapeOperator x (posNormal x) p = ContinuousLinearMap.id ℝ V :=
  TauCeti.affineShapeOperator_centroaffineNormal h hx

/-- **Centroaffine Gauss equation**: `D(Dx)(p) v w = Dx(p)(Γ(p)(v, w)) - h(p)(v, w) • x(p)`. -/
theorem IsCentroaffineAt.fderiv_fderiv_eq_gauss {x : V → E} {p : V} (h : IsCentroaffineAt x p)
    (v w : V) :
    fderiv ℝ (fderiv ℝ x) p v w =
      fderiv ℝ x p (connectionForm x p v w) - metric x p v w • x p := by
  rw [TauCeti.IsTransversalAt.fderiv_fderiv_eq_gauss h v w, posNormal_apply, smul_neg,
    sub_eq_add_neg]; rfl

/-- Ambient direct-sum decomposition: `z = Dx(p)(τ z) + conormal x p z • x p`. -/
theorem IsCentroaffineAt.fderiv_tangentialProj_add_conormal_smul {x : V → E} {p : V}
    (h : IsCentroaffineAt x p) (z : E) :
    fderiv ℝ x p (TauCeti.tangentialProj x (posNormal x) p z) + conormal x p z • x p = z := by
  have hd := TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul h z
  rw [posNormal_apply, smul_neg, ← neg_smul] at hd; exact hd

private theorem IsCentroaffineAt.isInvertible_centroSplittingCLM {x : V → E} {p : V}
    (h : IsCentroaffineAt x p) : (centroSplittingCLM x p).IsInvertible := by
  let invCLM : E →L[ℝ] V × ℝ :=
    (TauCeti.tangentialProj x (posNormal x) p).prod (TauCeti.conormalForm x (posNormal x) p)
  refine ⟨{ centroSplittingCLM x p with
    invFun := invCLM
    left_inv := fun ⟨v, c⟩ ↦ by
      have hcn : TauCeti.conormalForm x (posNormal x) p (x p) = -1 := by
        have hn := TauCeti.IsTransversalAt.conormalForm_normal h
        rw [posNormal_apply, map_neg] at hn; linarith
      ext
      · simp [centroSplittingCLM, invCLM, TauCeti.IsTransversalAt.tangentialProj_fderiv h,
          h.tangentialProj_self]
      · simp [centroSplittingCLM, invCLM, TauCeti.IsTransversalAt.conormalForm_fderiv h, hcn]
    right_inv := fun z ↦ by
      simpa [centroSplittingCLM, invCLM] using
        TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul h z
    continuous_toFun := (centroSplittingCLM x p).continuous
    continuous_invFun := invCLM.continuous }, rfl⟩

private theorem differentiableAt_tangentialProj_posNormal {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 2 x p) :
    DifferentiableAt ℝ (TauCeti.tangentialProj x (posNormal x)) p := by
  have hinv := (differentiableAt_centroSplittingCLM hx).clm_inverse_of_completeSpace
    ht.self_of_nhds.isInvertible_centroSplittingCLM
  exact ((ContinuousLinearMap.compL ℝ E (V × ℝ) V
    (ContinuousLinearMap.fst ℝ V ℝ)).differentiableAt.comp p hinv).congr_of_eventuallyEq
      (ht.mono fun _ hq ↦ ContinuousLinearMap.ext fun z ↦
        TauCeti.IsTransversalAt.tangentialProj_eq_of_decomp hq
          (hq.isInvertible_centroSplittingCLM.self_apply_inverse z))

private theorem differentiableAt_conormal {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 2 x p) :
    DifferentiableAt ℝ (conormal x) p := by
  have hinv := (differentiableAt_centroSplittingCLM hx).clm_inverse_of_completeSpace
    ht.self_of_nhds.isInvertible_centroSplittingCLM
  exact (((ContinuousLinearMap.compL ℝ E (V × ℝ) ℝ
    (ContinuousLinearMap.snd ℝ V ℝ)).differentiableAt.comp p hinv).neg).congr_of_eventuallyEq
      (ht.mono fun _ hq ↦ ContinuousLinearMap.ext fun z ↦ by
        rw [conormal_apply, TauCeti.IsTransversalAt.conormalForm_eq_of_decomp hq
          (hq.isInvertible_centroSplittingCLM.self_apply_inverse z)]; rfl)

/-- **Centroaffine Weingarten / conormal derivative pairing with tangents**:
`(DY(p) v)(Dx(p) w) = h(p)(v, w)`. -/
theorem fderiv_conormal_apply_fderiv {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 2 x p) (v w : V) :
    fderiv ℝ (conormal x) p v (fderiv ℝ x p w) = metric x p v w := by
  have hzero : (fun q ↦ conormal x q (fderiv ℝ x q w)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    ht.mono fun _ hq ↦ hq.conormal_apply_fderiv w
  have hDxw : DifferentiableAt ℝ (fun q ↦ fderiv ℝ x q w) p :=
    (hx.hasFDerivAt_fderiv_apply le_rfl w).differentiableAt
  have hval := congrArg (fun L : V →L[ℝ] ℝ ↦ L v)
    (hzero.fderiv_eq.symm.trans (fderiv_clm_apply (differentiableAt_conormal ht hx) hDxw))
  rw [fderiv_const_apply, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, (hx.hasFDerivAt_fderiv_apply le_rfl w).fderiv,
    ContinuousLinearMap.flip_apply, conormal_apply, ← TauCeti.affineFundamentalForm_apply,
    ← metric_apply] at hval
  linarith

/-- **Conormal derivative annihilates position**: `(DY(p) v)(x p) = 0`. -/
theorem fderiv_conormal_apply_self {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 2 x p) (v : V) :
    fderiv ℝ (conormal x) p v (x p) = 0 := by
  have hone : (fun q ↦ conormal x q (x q)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    ht.mono fun _ hq ↦ hq.conormal_apply_self
  have hval := congrArg (fun L : V →L[ℝ] ℝ ↦ L v)
    (hone.fderiv_eq.symm.trans
      (fderiv_clm_apply (differentiableAt_conormal ht hx) (hx.differentiableAt (by norm_num))))
  rw [fderiv_const_apply, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ht.self_of_nhds.conormal_apply_fderiv, zero_add] at hval
  exact hval.symm

/-- **Centroaffine Gauss curvature equation**:
`R_p(u, v) w = h(p)(v, w) • u - h(p)(u, w) • v`. -/
theorem affineCurvature_eq {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 3 x p) (u v w : V) :
    TauCeti.affineCurvature x (posNormal x) p u v w =
      metric x p v w • u - metric x p u w • v :=
  TauCeti.affineCurvature_centroaffineNormal ht hx u v w

/-- **Centroaffine Codazzi symmetry of the covariant derivative of `h`**:
`(∇_u h)_p(v, w) = (∇_v h)_p(u, w)`. -/
theorem covDerivAffineFundamentalForm_comm {x : V → E} {p : V}
    (ht : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x q) (hx : ContDiffAt ℝ 3 x p) (u v w : V) :
    TauCeti.covDerivAffineFundamentalForm x (posNormal x) p u v w =
      TauCeti.covDerivAffineFundamentalForm x (posNormal x) p v u w :=
  TauCeti.covDerivAffineFundamentalForm_centroaffineNormal_comm ht hx u v w

end FiniteDimDomain

section LinearEquivariance

variable [FiniteDimensional ℝ E]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] in
private theorem posNormal_linearEquiv_comp (x : V → E) (L : E ≃L[ℝ] E) :
    posNormal (L ∘ x) = L.toLinearEquiv.toAffineEquiv.linear ∘ posNormal x := by
  funext p
  rw [posNormal_apply, Function.comp_apply, Function.comp_apply, posNormal_apply]
  exact (map_neg L (x p)).symm

/-- **`GL(E)` invariance of centroaffine transversality** under `L : E ≃L[ℝ] E`. -/
theorem isCentroaffineAt_linearEquiv_comp_iff {x : V → E} {p : V} (L : E ≃L[ℝ] E) :
    IsCentroaffineAt (L ∘ x) p ↔ IsCentroaffineAt x p := by
  rw [isCentroaffineAt_iff, isCentroaffineAt_iff, posNormal_linearEquiv_comp]
  exact TauCeti.isTransversalAt_affineEquiv_comp_iff L.toLinearEquiv.toAffineEquiv

variable [FiniteDimensional ℝ V]

/-- **`GL(E)` equivariance of the centroaffine conormal**:
`conormal (L ∘ x) p = (conormal x p).comp L.symm`. -/
theorem conormal_linearEquiv_comp {x : V → E} {p : V} (L : E ≃L[ℝ] E) :
    conormal (L ∘ x) p = (conormal x p).comp (L.symm : E →L[ℝ] E) := by
  by_cases h : IsCentroaffineAt x p
  · have hL : IsCentroaffineAt (L ∘ x) p := (isCentroaffineAt_linearEquiv_comp_iff L).mpr h
    have hpair := TauCeti.IsTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp hL
      (τ' := (TauCeti.tangentialProj x (posNormal x) p).comp (L.symm : E →L[ℝ] E))
      (ν' := (TauCeti.conormalForm x (posNormal x) p).comp (L.symm : E →L[ℝ] E)) fun z ↦ by
        rw [L.comp_fderiv]
        have hz := congrArg L
          (TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul h (L.symm z))
        rw [map_add, map_smul, L.apply_symm_apply] at hz
        simpa [posNormal_apply] using hz
    ext z; rw [conormal_apply, ← hpair.2]; rfl
  · have hL : ¬ IsCentroaffineAt (L ∘ x) p := mt (isCentroaffineAt_linearEquiv_comp_iff L).mp h
    ext z
    rw [conormal_apply, TauCeti.conormalForm_of_not_isTransversalAt hL,
      ContinuousLinearMap.comp_apply, conormal_apply,
      TauCeti.conormalForm_of_not_isTransversalAt h]; simp

/-- **`GL(E)` invariance of the centroaffine metric** at a `C²` point of `x`. -/
theorem metric_linearEquiv_comp {x : V → E} {p : V} (L : E ≃L[ℝ] E) (hx : ContDiffAt ℝ 2 x p) :
    metric (L ∘ x) p = metric x p := by
  rw [metric_def, metric_def, posNormal_linearEquiv_comp]
  exact TauCeti.affineFundamentalForm_affineEquiv_comp L.toLinearEquiv.toAffineEquiv hx

/-- **`GL(E)` invariance of the centroaffine connection form** at a `C²` point of `x`. -/
theorem connectionForm_linearEquiv_comp {x : V → E} {p : V} (L : E ≃L[ℝ] E)
    (hx : ContDiffAt ℝ 2 x p) : connectionForm (L ∘ x) p = connectionForm x p := by
  rw [connectionForm_def, connectionForm_def, posNormal_linearEquiv_comp]
  exact TauCeti.affineConnectionForm_affineEquiv_comp L.toLinearEquiv.toAffineEquiv hx

/-- **`GL(E)` invariance of the covariant derivative of `h`** at a `C²` point of `x`. -/
theorem covDerivAffineFundamentalForm_linearEquiv_comp {x : V → E} {p : V} (L : E ≃L[ℝ] E)
    (hx : ContDiffAt ℝ 2 x p) (u v w : V) :
    TauCeti.covDerivAffineFundamentalForm (L ∘ x) (posNormal (L ∘ x)) p u v w =
      TauCeti.covDerivAffineFundamentalForm x (posNormal x) p u v w := by
  have hev : (fun q ↦ TauCeti.affineFundamentalForm (L ∘ x) (posNormal (L ∘ x)) q v w) =ᶠ[𝓝 p]
      fun q ↦ TauCeti.affineFundamentalForm x (posNormal x) q v w :=
    (hx.eventually (by simp)).mono fun q hq ↦ by
      simpa only [metric_apply] using
        congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ ↦ B v w) (metric_linearEquiv_comp L hq)
  rw [TauCeti.covDerivAffineFundamentalForm_def, TauCeti.covDerivAffineFundamentalForm_def,
    hev.fderiv_eq]
  have hm := metric_linearEquiv_comp L hx
  have hc := connectionForm_linearEquiv_comp L hx
  simp only [← metric_def, ← connectionForm_def, hm, hc]

end LinearEquivariance

end Normalization

/-! ### Section 2: Conjugate connections, cubic form, Tchebychev form, and Jacobi trace identity -/

section ConjugateCoordinates

variable {m : ℕ}

/-- Two coordinate connection symbol tables `Γ, Γstar` are **conjugate** with respect to a metric
matrix `h` and its coordinate derivatives `dh` when
`dh k i j = ∑ l, Γ k i l * h l j + ∑ l, h i l * Γstar k j l`. -/
def AreConjugate (h : Matrix (Fin m) (Fin m) ℝ) (dh : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (Γ Γstar : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ k i j, dh k i j = ∑ l, Γ k i l * h l j + ∑ l, h i l * Γstar k j l

theorem areConjugate_def (h : Matrix (Fin m) (Fin m) ℝ) (dh : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (Γ Γstar : Fin m → Fin m → Fin m → ℝ) :
    AreConjugate h dh Γ Γstar =
      ∀ k i j, dh k i j = ∑ l, Γ k i l * h l j + ∑ l, h i l * Γstar k j l := rfl

@[simp, grind =]
theorem areConjugate_iff {h : Matrix (Fin m) (Fin m) ℝ} {dh : Fin m → Matrix (Fin m) (Fin m) ℝ}
    {Γ Γstar : Fin m → Fin m → Fin m → ℝ} :
    AreConjugate h dh Γ Γstar ↔
      ∀ k i j, dh k i j = ∑ l, Γ k i l * h l j + ∑ l, h i l * Γstar k j l := Iff.rfl

/-- Symmetry of coordinate conjugacy when `h` and `dh k` are symmetric. -/
theorem areConjugate_comm {h : Matrix (Fin m) (Fin m) ℝ} {dh : Fin m → Matrix (Fin m) (Fin m) ℝ}
    {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hh : h.IsSymm) (hdh : ∀ k, (dh k).IsSymm) :
    AreConjugate h dh Γ Γstar ↔ AreConjugate h dh Γstar Γ := by
  suffices ∀ {A B}, AreConjugate h dh A B → AreConjugate h dh B A from ⟨this, this⟩
  intro A B hAB k i j
  have hdh_ij : dh k i j = dh k j i := (hdh k).apply j i
  rw [hdh_ij, hAB k j i, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_
  · rw [hh.apply j l, mul_comm]
  · rw [hh.apply l i, mul_comm]

/-- **Levi-Civita midpoint connection symbols** `Γh k i j = (1 / 2) * (Γ k i j + Γstar k i j)`. -/
def leviCivitaSymbol (Γ Γstar : Fin m → Fin m → Fin m → ℝ) : Fin m → Fin m → Fin m → ℝ :=
  fun k i j ↦ (1 / 2 : ℝ) * (Γ k i j + Γstar k i j)

theorem leviCivitaSymbol_def (Γ Γstar : Fin m → Fin m → Fin m → ℝ) :
    leviCivitaSymbol Γ Γstar = fun k i j ↦ (1 / 2 : ℝ) * (Γ k i j + Γstar k i j) := rfl

@[simp, grind =]
theorem leviCivitaSymbol_apply (Γ Γstar : Fin m → Fin m → Fin m → ℝ) (k i j : Fin m) :
    leviCivitaSymbol Γ Γstar k i j = (1 / 2 : ℝ) * (Γ k i j + Γstar k i j) := rfl

/-- The midpoint `leviCivitaSymbol Γ Γstar` of a conjugate pair is metric-compatible. -/
theorem areConjugate_leviCivitaSymbol {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hconj : AreConjugate h dh Γ Γstar) (hh : h.IsSymm) (hdh : ∀ k, (dh k).IsSymm) :
    AreConjugate h dh (leviCivitaSymbol Γ Γstar) (leviCivitaSymbol Γ Γstar) := by
  have hrev := (areConjugate_comm hh hdh).mp hconj
  intro k i j
  have h1 := hconj k i j; have h2 := hrev k i j
  simp only [leviCivitaSymbol_apply]
  have hs1 : ∑ l, (1 / 2 : ℝ) * (Γ k i l + Γstar k i l) * h l j =
      (1 / 2 : ℝ) * (∑ l, Γ k i l * h l j + ∑ l, Γstar k i l * h l j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ l, h i l * ((1 / 2 : ℝ) * (Γ k j l + Γstar k j l)) =
      (1 / 2 : ℝ) * (∑ l, h i l * Γ k j l + ∑ l, h i l * Γstar k j l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, hs2]; linarith

/-- The midpoint of two torsion-free coordinate connections is torsion-free. -/
theorem leviCivitaSymbol_symm {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hΓ : ∀ k i j, Γ k i j = Γ i k j) (hΓstar : ∀ k i j, Γstar k i j = Γstar i k j)
    (k i j : Fin m) :
    leviCivitaSymbol Γ Γstar k i j = leviCivitaSymbol Γ Γstar i k j := by
  simp only [leviCivitaSymbol_apply, hΓ k i j, hΓstar k i j]

/-- **Difference tensor** `C k i j = Γ k i j - Γh k i j`. -/
def differenceTensor (Γ Γh : Fin m → Fin m → Fin m → ℝ) : Fin m → Fin m → Fin m → ℝ :=
  fun k i j ↦ Γ k i j - Γh k i j

theorem differenceTensor_def (Γ Γh : Fin m → Fin m → Fin m → ℝ) :
    differenceTensor Γ Γh = fun k i j ↦ Γ k i j - Γh k i j := rfl

@[simp, grind =]
theorem differenceTensor_apply (Γ Γh : Fin m → Fin m → Fin m → ℝ) (k i j : Fin m) :
    differenceTensor Γ Γh k i j = Γ k i j - Γh k i j := rfl

/-- For the Levi-Civita midpoint `Γh`, `Γ - Γh = (1 / 2) * (Γ - Γstar) = Γh - Γstar`. -/
theorem differenceTensor_leviCivitaSymbol (Γ Γstar : Fin m → Fin m → Fin m → ℝ) (k i j : Fin m) :
    differenceTensor Γ (leviCivitaSymbol Γ Γstar) k i j =
        (1 / 2 : ℝ) * (Γ k i j - Γstar k i j) ∧
      differenceTensor Γ (leviCivitaSymbol Γ Γstar) k i j =
        differenceTensor (leviCivitaSymbol Γ Γstar) Γstar k i j := by
  simp only [differenceTensor_apply, leviCivitaSymbol_apply]; constructor <;> ring

/-- **Coordinate covariant derivative of a metric**
`(∇_i h)_{jk} = ∂_i h_{jk} - ∑ l, Γ i j l * h l k - ∑ l, h j l * Γ i k l`. -/
def covDerivMetric (h : Matrix (Fin m) (Fin m) ℝ) (dh : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin m → Fin m → Fin m → ℝ) : Fin m → Fin m → Fin m → ℝ :=
  fun i j k ↦ dh i j k - ∑ l, Γ i j l * h l k - ∑ l, h j l * Γ i k l

theorem covDerivMetric_def (h : Matrix (Fin m) (Fin m) ℝ) (dh : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin m → Fin m → Fin m → ℝ) :
    covDerivMetric h dh Γ =
      fun i j k ↦ dh i j k - ∑ l, Γ i j l * h l k - ∑ l, h j l * Γ i k l := rfl

@[simp, grind =]
theorem covDerivMetric_apply (h : Matrix (Fin m) (Fin m) ℝ) (dh : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin m → Fin m → Fin m → ℝ) (i j k : Fin m) :
    covDerivMetric h dh Γ i j k =
      dh i j k - ∑ l, Γ i j l * h l k - ∑ l, h j l * Γ i k l := rfl

/-- **Cubic form** `Ĉ i j k = ∑ l, h k l * C i j l` obtained by lowering the upper index of `C`. -/
def cubicForm (h : Matrix (Fin m) (Fin m) ℝ) (C : Fin m → Fin m → Fin m → ℝ) :
    Fin m → Fin m → Fin m → ℝ :=
  fun i j k ↦ ∑ l, h k l * C i j l

theorem cubicForm_def (h : Matrix (Fin m) (Fin m) ℝ) (C : Fin m → Fin m → Fin m → ℝ) :
    cubicForm h C = fun i j k ↦ ∑ l, h k l * C i j l := rfl

@[simp, grind =]
theorem cubicForm_apply (h : Matrix (Fin m) (Fin m) ℝ) (C : Fin m → Fin m → Fin m → ℝ)
    (i j k : Fin m) : cubicForm h C i j k = ∑ l, h k l * C i j l := rfl

/-- Symmetry of the cubic form in `(j, k)` for any conjugate pair `(Γ, Γstar)` with symmetric `h`
and `dh`. -/
theorem cubicForm_swap_snd_thd {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hconj : AreConjugate h dh Γ Γstar) (hh : h.IsSymm) (hdh : ∀ k, (dh k).IsSymm)
    (i j k : Fin m) :
    cubicForm h (differenceTensor Γ (leviCivitaSymbol Γ Γstar)) i j k =
      cubicForm h (differenceTensor Γ (leviCivitaSymbol Γ Γstar)) i k j := by
  have h1 := hconj i j k; have h2 := hconj i k j
  have hdh_eq : dh i j k = dh i k j := (hdh i).apply k j
  have hL : ∑ l, Γ i j l * h l k = ∑ l, h k l * Γ i j l :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hh.apply k l, mul_comm]
  have hR : ∑ l, Γ i k l * h l j = ∑ l, h j l * Γ i k l :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hh.apply j l, mul_comm]
  have hdiff : ∑ l, h k l * (Γ i j l - Γstar i j l) = ∑ l, h j l * (Γ i k l - Γstar i k l) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hfac : ∀ a b, ∑ l, h a l * ((1 / 2 : ℝ) * (Γ i b l - Γstar i b l)) =
      (1 / 2 : ℝ) * ∑ l, h a l * (Γ i b l - Γstar i b l) := fun a b ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [cubicForm_apply, (differenceTensor_leviCivitaSymbol Γ Γstar _ _ _).1]
  rw [hfac, hfac, hdiff]

/-- **Fundamental cubic-form identity**: `Ĉ i j k = -(1 / 2) * (∇_i h)_{jk}`. -/
theorem cubicForm_eq_neg_half_covDerivMetric {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hconj : AreConjugate h dh Γ Γstar) (hh : h.IsSymm) (hdh : ∀ k, (dh k).IsSymm)
    (i j k : Fin m) :
    cubicForm h (differenceTensor Γ (leviCivitaSymbol Γ Γstar)) i j k =
      -(1 / 2 : ℝ) * covDerivMetric h dh Γ i j k := by
  rw [cubicForm_swap_snd_thd hconj hh hdh i j k, cubicForm_apply, covDerivMetric_apply, hconj i j k]
  have hr : ∑ l, h j l * differenceTensor Γ (leviCivitaSymbol Γ Γstar) i k l =
      (1 / 2 : ℝ) * (∑ l, h j l * Γ i k l - ∑ l, h j l * Γstar i k l) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by
      rw [(differenceTensor_leviCivitaSymbol Γ Γstar i k l).1]; ring
  rw [hr]; ring

/-- Total symmetry of a `(0, 3)` coordinate tensor `T : Fin m → Fin m → Fin m → ℝ`. -/
def IsTotallySymmetric3 (T : Fin m → Fin m → Fin m → ℝ) : Prop :=
  (∀ i j k, T i j k = T j i k) ∧ (∀ i j k, T i j k = T i k j)

theorem isTotallySymmetric3_def (T : Fin m → Fin m → Fin m → ℝ) :
    IsTotallySymmetric3 T = ((∀ i j k, T i j k = T j i k) ∧ (∀ i j k, T i j k = T i k j)) := rfl

@[simp, grind =]
theorem isTotallySymmetric3_iff {T : Fin m → Fin m → Fin m → ℝ} :
    IsTotallySymmetric3 T ↔ (∀ i j k, T i j k = T j i k) ∧ (∀ i j k, T i j k = T i k j) := Iff.rfl

/-- A totally symmetric `(0, 3)` tensor is also symmetric in its first and third indices. -/
theorem IsTotallySymmetric3.swap_fst_thd {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsTotallySymmetric3 T) (i j k : Fin m) : T i j k = T k j i :=
  (hT.1 i j k).trans ((hT.2 j i k).trans (hT.1 j k i))

/-- When `covDerivMetric h dh Γ` is Codazzi-symmetric in `(i, j)`, the cubic form of `(Γ, Γstar)`
is totally symmetric in all three indices. -/
theorem cubicForm_totally_symmetric {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γ Γstar : Fin m → Fin m → Fin m → ℝ}
    (hconj : AreConjugate h dh Γ Γstar) (hh : h.IsSymm) (hdh : ∀ k, (dh k).IsSymm)
    (hcod : ∀ i j k, covDerivMetric h dh Γ i j k = covDerivMetric h dh Γ j i k) :
    IsTotallySymmetric3 (cubicForm h (differenceTensor Γ (leviCivitaSymbol Γ Γstar))) := by
  refine ⟨fun i j k ↦ ?_, fun i j k ↦ cubicForm_swap_snd_thd hconj hh hdh i j k⟩
  rw [cubicForm_eq_neg_half_covDerivMetric hconj hh hdh i j k,
    cubicForm_eq_neg_half_covDerivMetric hconj hh hdh j i k, hcod i j k]

/-- **Tchebychev `1`-form** `T̂ i = m⁻¹ * ∑ j, C i j j` (normalized trace of `C`). -/
def tchebychevForm (C : Fin m → Fin m → Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (m : ℝ)⁻¹ * ∑ j, C i j j

theorem tchebychevForm_def (C : Fin m → Fin m → Fin m → ℝ) :
    tchebychevForm C = fun i ↦ (m : ℝ)⁻¹ * ∑ j, C i j j := rfl

@[simp, grind =]
theorem tchebychevForm_apply (C : Fin m → Fin m → Fin m → ℝ) (i : Fin m) :
    tchebychevForm C i = (m : ℝ)⁻¹ * ∑ j, C i j j := rfl

/-- Trace of the difference tensor equals `m * tchebychevForm`. -/
theorem sum_differenceTensor_eq_mul_tchebychevForm (Γ Γh : Fin m → Fin m → Fin m → ℝ)
    (i : Fin m) :
    ∑ j, (Γ i j j - Γh i j j) = (m : ℝ) * tchebychevForm (differenceTensor Γ Γh) i := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [tchebychevForm_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]; rfl

/-- **Voss–Weyl trace identity**: for a metric-compatible coordinate connection `Γh` and invertible
metric `h`, `∑ j, Γh i j j = (1 / 2) * tr(h⁻¹ * dh i)`. -/
theorem sum_diag_eq_half_trace_of_areConjugate {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γh : Fin m → Fin m → Fin m → ℝ}
    (hcomp : AreConjugate h dh Γh Γh) (hunit : IsUnit h.det) (i : Fin m) :
    ∑ j, Γh i j j = (1 / 2 : ℝ) * Matrix.trace (h⁻¹ * dh i) := by
  let hi : Matrix (Fin m) (Fin m) ℝ := h⁻¹
  have hmulR : h * hi = 1 := Matrix.mul_nonsing_inv h hunit
  have hmulL : hi * h = 1 := Matrix.nonsing_inv_mul h hunit
  have htr : Matrix.trace (hi * dh i) =
      ∑ j, ∑ k, hi j k * (∑ l, Γh i k l * h l j) +
      ∑ j, ∑ k, hi j k * (∑ l, h k l * Γh i j l) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hcomp i, mul_add,
      Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ k, hi j k * (∑ l, Γh i k l * h l j) = ∑ k, Γh i k k := by
    calc ∑ j, ∑ k, hi j k * (∑ l, Γh i k l * h l j)
        = ∑ k, ∑ l, Γh i k l * (∑ j, h l j * hi j k) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k, ∑ l, Γh i k l * (1 : Matrix (Fin m) (Fin m) ℝ) l k := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simpa [Matrix.mul_apply] using congrArg (Γh i k l * ·) (congrFun (congrFun hmulR l) k)
      _ = ∑ k, Γh i k k := by
          refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]
  have h2 : ∑ j, ∑ k, hi j k * (∑ l, h k l * Γh i j l) = ∑ j, Γh i j j := by
    calc ∑ j, ∑ k, hi j k * (∑ l, h k l * Γh i j l)
        = ∑ j, ∑ l, (∑ k, hi j k * h k l) * Γh i j l := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j, ∑ l, (1 : Matrix (Fin m) (Fin m) ℝ) j l * Γh i j l := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simpa [Matrix.mul_apply] using congrArg (· * Γh i j l) (congrFun (congrFun hmulL j) l)
      _ = ∑ j, Γh i j j := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]
  change ∑ j, Γh i j j = (1 / 2 : ℝ) * Matrix.trace (hi * dh i)
  rw [htr, h1, h2]; ring

/-- **Tchebychev volume-ratio identity**:
`m * T̂ i = ∑ j, Γ i j j - (1 / 2) * tr(h⁻¹ * dh i)`. -/
theorem mul_tchebychevForm_eq_sub_half_trace {h : Matrix (Fin m) (Fin m) ℝ}
    {dh : Fin m → Matrix (Fin m) (Fin m) ℝ} {Γ Γh : Fin m → Fin m → Fin m → ℝ}
    (hcomp : AreConjugate h dh Γh Γh) (hunit : IsUnit h.det) (i : Fin m) :
    (m : ℝ) * tchebychevForm (differenceTensor Γ Γh) i =
      ∑ j, Γ i j j - (1 / 2 : ℝ) * Matrix.trace (h⁻¹ * dh i) := by
  rw [← sum_differenceTensor_eq_mul_tchebychevForm, Finset.sum_sub_distrib,
    sum_diag_eq_half_trace_of_areConjugate hcomp hunit i]

section JacobiLogDet

open scoped Matrix.Norms.Operator

/-- **Jacobi log-determinant trace identity**: for a differentiable curve `h` of positive-definite
matrices (in the matrix operator norm),
`d/dt ((1 / 2) * log (det (h t))) = (1 / 2) * tr((h t)⁻¹ * h'(t))`. -/
theorem deriv_half_log_det_eq_half_trace {h : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (hh_pos : (h t).PosDef) (hh_diff : DifferentiableAt ℝ h t) :
    deriv (fun s ↦ (1 / 2 : ℝ) * Real.log (h s).det) t =
      (1 / 2 : ℝ) * Matrix.trace ((h t)⁻¹ * deriv h t) := by
  have hdet_ne : (h t).det ≠ 0 := hh_pos.det_pos.ne'
  have hcomp := (Matrix.differentiable_det (h t)).hasFDerivAt.comp_hasDerivAt t hh_diff.hasDerivAt
  have hjac := hcomp.congr_deriv (Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr hdet_ne)
    (deriv h t))
  have hlog : HasDerivAt (fun s ↦ Real.log (h s).det)
      (Matrix.trace ((h t)⁻¹ * deriv h t)) t := by
    simpa only [Function.comp_apply, mul_div_cancel_left₀ _ hdet_ne] using hjac.log hdet_ne
  exact (hlog.const_mul (1 / 2 : ℝ)).deriv

end JacobiLogDet

end ConjugateCoordinates

/-! ### Section 3: Centroaffine Gauss–Codazzi integrability and local fundamental uniqueness -/

section IntegrabilityAndContractions

variable {m : ℕ}

/-- **Centroaffine Gauss integrability equation**:
`R^h(e_i, e_j) e_k = -(h_{ik} e_j - h_{jk} e_i) + C(C(e_i) e_k) e_j - C(C(e_j) e_k) e_i`. -/
def SatisfiesCentroaffineGauss (h : Matrix (Fin m) (Fin m) ℝ)
    (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) (C : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k l,
    Rh i j k l =
      (h j k * (1 : Matrix (Fin m) (Fin m) ℝ) i l - h i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l) +
        ∑ r, (C i k r * C r j l - C j k r * C r i l)

theorem satisfiesCentroaffineGauss_def (h : Matrix (Fin m) (Fin m) ℝ)
    (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) (C : Fin m → Fin m → Fin m → ℝ) :
    SatisfiesCentroaffineGauss h Rh C =
      ∀ i j k l, Rh i j k l =
        (h j k * (1 : Matrix (Fin m) (Fin m) ℝ) i l -
          h i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l) +
          ∑ r, (C i k r * C r j l - C j k r * C r i l) := rfl

@[simp, grind =]
theorem satisfiesCentroaffineGauss_iff {h : Matrix (Fin m) (Fin m) ℝ}
    {Rh : Fin m → Fin m → Fin m → Fin m → ℝ} {C : Fin m → Fin m → Fin m → ℝ} :
    SatisfiesCentroaffineGauss h Rh C ↔
      ∀ i j k l, Rh i j k l =
        (h j k * (1 : Matrix (Fin m) (Fin m) ℝ) i l -
          h i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l) +
          ∑ r, (C i k r * C r j l - C j k r * C r i l) := Iff.rfl

/-- **Centroaffine Codazzi integrability equation**:
`(∇^h_i C)(e_j) e_k = (∇^h_j C)(e_i) e_k`. -/
def SatisfiesCentroaffineCodazzi (covC : Fin m → Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k l, covC i j k l = covC j i k l

theorem satisfiesCentroaffineCodazzi_def (covC : Fin m → Fin m → Fin m → Fin m → ℝ) :
    SatisfiesCentroaffineCodazzi covC = ∀ i j k l, covC i j k l = covC j i k l := rfl

@[simp, grind =]
theorem satisfiesCentroaffineCodazzi_iff {covC : Fin m → Fin m → Fin m → Fin m → ℝ} :
    SatisfiesCentroaffineCodazzi covC ↔ ∀ i j k l, covC i j k l = covC j i k l := Iff.rfl

/-- **Orthonormal-frame Ricci curvature** `Ric_{jk} = ∑ i, R^h_{i j k i}`. -/
def orthonormalRicci (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) (j k : Fin m) : ℝ :=
  ∑ i, Rh i j k i

theorem orthonormalRicci_def (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) (j k : Fin m) :
    orthonormalRicci Rh j k = ∑ i, Rh i j k i := rfl

/-- **Orthonormal-frame scalar curvature** `S = ∑ j, Ric_{jj}`. -/
def orthonormalScalarCurvature (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ j, orthonormalRicci Rh j j

theorem orthonormalScalarCurvature_def (Rh : Fin m → Fin m → Fin m → Fin m → ℝ) :
    orthonormalScalarCurvature Rh = ∑ j, orthonormalRicci Rh j j := rfl

/-- **Squared Frobenius norm of the cubic tensor** `‖C‖² = ∑ i, ∑ j, ∑ k, (C i j k)²`. -/
def cubicNormSq (C : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, C i j k ^ 2

theorem cubicNormSq_def (C : Fin m → Fin m → Fin m → ℝ) :
    cubicNormSq C = ∑ i, ∑ j, ∑ k, C i j k ^ 2 := rfl

/-- **Squared norm of the Tchebychev form** `‖T̂‖² = ∑ i, (T̂ i)²`. -/
def tchebychevNormSq (C : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, tchebychevForm C i ^ 2

theorem tchebychevNormSq_def (C : Fin m → Fin m → Fin m → ℝ) :
    tchebychevNormSq C = ∑ i, tchebychevForm C i ^ 2 := rfl

/-- **Orthonormal-frame Ricci curvature formula** from centroaffine Gauss integrability:
`Ric_{jk} = (m - 1) δ_{jk} + ∑ r, ∑ i, C r i k * C r j i - m * ∑ r, T̂ r * C r j k`. -/
theorem orthonormalRicci_eq_of_centroaffineGauss
    {Rh : Fin m → Fin m → Fin m → Fin m → ℝ} {C : Fin m → Fin m → Fin m → ℝ}
    (hG : SatisfiesCentroaffineGauss 1 Rh C) (hC : IsTotallySymmetric3 C) (j k : Fin m) :
    orthonormalRicci Rh j k =
      ((m : ℝ) - 1) * (1 : Matrix (Fin m) (Fin m) ℝ) j k +
        ∑ r, ∑ i, C r i k * C r j i - (m : ℝ) * ∑ r, tchebychevForm C r * C r j k := by
  have hsum_id : ∑ i : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) j k *
      (1 : Matrix (Fin m) (Fin m) ℝ) i i -
      (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 : Matrix (Fin m) (Fin m) ℝ) j i) =
      ((m : ℝ) - 1) * (1 : Matrix (Fin m) (Fin m) ℝ) j k := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) j k *
        (1 : Matrix (Fin m) (Fin m) ℝ) i i = (m : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) j k := by
      simp [Matrix.one_apply, mul_comm]
    have h2 : ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i k *
        (1 : Matrix (Fin m) (Fin m) ℝ) j i = (1 : Matrix (Fin m) (Fin m) ℝ) j k := by
      simp [Matrix.one_apply]
    rw [h1, h2]; ring
  have htrC : ∀ r : Fin m, ∑ i : Fin m, C r i i = (m : ℝ) * tchebychevForm C r := fun r ↦ by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [tchebychevForm_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
  have hsumC : ∑ i, ∑ r, (C i k r * C r j i - C j k r * C r i i) =
      ∑ r, ∑ i, C r i k * C r j i - (m : ℝ) * ∑ r, tchebychevForm C r * C r j k := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hC.swap_fst_thd i k r, hC.2 r k i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum, htrC r, hC.swap_fst_thd j k r, hC.2 r k j]; ring
  rw [orthonormalRicci_def]
  simp_rw [hG _ j k _]
  rw [Finset.sum_add_distrib, hsum_id, hsumC]; ring

/-- **Orthonormal-frame scalar curvature formula**:
`S = m * (m - 1) + ‖C‖² - m² * ‖T̂‖²`. -/
theorem orthonormalScalarCurvature_eq_of_centroaffineGauss
    {Rh : Fin m → Fin m → Fin m → Fin m → ℝ} {C : Fin m → Fin m → Fin m → ℝ}
    (hG : SatisfiesCentroaffineGauss 1 Rh C) (hC : IsTotallySymmetric3 C) :
    orthonormalScalarCurvature Rh =
      (m : ℝ) * ((m : ℝ) - 1) + cubicNormSq C - (m : ℝ) ^ 2 * tchebychevNormSq C := by
  have htrC : ∀ r : Fin m, ∑ j : Fin m, C r j j = (m : ℝ) * tchebychevForm C r := fun r ↦ by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [tchebychevForm_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
  rw [orthonormalScalarCurvature_def]
  simp_rw [orthonormalRicci_eq_of_centroaffineGauss hG hC]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m, ((m : ℝ) - 1) * (1 : Matrix (Fin m) (Fin m) ℝ) j j =
      (m : ℝ) * ((m : ℝ) - 1) := by simp; ring
  have h2 : ∑ j : Fin m, ∑ r : Fin m, ∑ i : Fin m, C r i j * C r j i = cubicNormSq C := by
    rw [cubicNormSq_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC.2 r j i, sq]
  have h3 : ∑ j : Fin m, (m : ℝ) * ∑ r : Fin m, tchebychevForm C r * C r j j =
      (m : ℝ) ^ 2 * tchebychevNormSq C := by
    rw [← Finset.mul_sum, Finset.sum_comm, tchebychevNormSq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, htrC r]; ring
  rw [h1, h2, h3]

/-- **Ricci contraction equality** for two cubic tensors sharing an orthonormal curvature tensor. -/
theorem centroaffineGauss_ricci_eq {Rh : Fin m → Fin m → Fin m → Fin m → ℝ}
    {C C' : Fin m → Fin m → Fin m → ℝ}
    (hG : SatisfiesCentroaffineGauss 1 Rh C) (hG' : SatisfiesCentroaffineGauss 1 Rh C')
    (hC : IsTotallySymmetric3 C) (hC' : IsTotallySymmetric3 C') (j k : Fin m) :
    (m : ℝ) * ∑ r, tchebychevForm C r * C r j k - ∑ r, ∑ i, C r i k * C r j i =
      (m : ℝ) * ∑ r, tchebychevForm C' r * C' r j k - ∑ r, ∑ i, C' r i k * C' r j i := by
  linarith [orthonormalRicci_eq_of_centroaffineGauss hG hC j k,
    orthonormalRicci_eq_of_centroaffineGauss hG' hC' j k]

/-- **Scalar norm identity** for two cubic tensors sharing an orthonormal curvature tensor:
`m² * ‖T̂‖² - ‖C‖² = m² * ‖T̂'‖² - ‖C'‖²`. -/
theorem centroaffineGauss_norm_eq {Rh : Fin m → Fin m → Fin m → Fin m → ℝ}
    {C C' : Fin m → Fin m → Fin m → ℝ}
    (hG : SatisfiesCentroaffineGauss 1 Rh C) (hG' : SatisfiesCentroaffineGauss 1 Rh C')
    (hC : IsTotallySymmetric3 C) (hC' : IsTotallySymmetric3 C') :
    (m : ℝ) ^ 2 * tchebychevNormSq C - cubicNormSq C =
      (m : ℝ) ^ 2 * tchebychevNormSq C' - cubicNormSq C' := by
  linarith [orthonormalScalarCurvature_eq_of_centroaffineGauss hG hC,
    orthonormalScalarCurvature_eq_of_centroaffineGauss hG' hC']

end IntegrabilityAndContractions

section LocalUniqueness

private theorem is_const_of_isOpen_isPreconnected_fderiv_eq_zero {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {U : Set V} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hf : ∀ p ∈ U, DifferentiableAt ℝ f p) (h0 : ∀ p ∈ U, fderiv ℝ f p = 0)
    {p₀ p : V} (hp₀ : p₀ ∈ U) (hp : p ∈ U) : f p = f p₀ := by
  let S : Set V := {q ∈ U | f q = f p₀}
  have hball_const : ∀ {q : V}, q ∈ U → ∃ r > 0, Metric.ball q r ⊆ U ∧
      ∀ y ∈ Metric.ball q r, f y = f q := fun {q} hqU ↦ by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU_open q hqU
    exact ⟨r, hr, hb, fun y hy ↦ (convex_ball q r).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hf z (hb hz)).differentiableWithinAt)
      (fun z hz ↦ by rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, h0 z (hb hz)])
      hy (Metric.mem_ball_self hr)⟩
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun q ⟨hqU, hqf⟩ ↦ by
    obtain ⟨r, hr, hb, hc⟩ := hball_const hqU
    exact ⟨r, hr, fun y hy ↦ ⟨hb hy, (hc y hy).trans hqf⟩⟩
  have hSc_open : IsOpen (U \ S) := Metric.isOpen_iff.mpr fun q ⟨hqU, hqf⟩ ↦ by
    obtain ⟨r, hr, hb, hc⟩ := hball_const hqU
    exact ⟨r, hr, fun y hy ↦ ⟨hb hy, fun hyS ↦ hqf ⟨hqU, (hc y hy).symm.trans hyS.2⟩⟩⟩
  by_contra hne_val
  obtain ⟨q, -, hq1, hq2⟩ := hU_conn S (U \ S) hS_open hSc_open
    (fun q hq ↦ by by_cases hqS : q ∈ S <;> [exact Or.inl hqS; exact Or.inr ⟨hq, hqS⟩])
    ⟨p₀, hp₀, hp₀, rfl⟩ ⟨p, hp, hp, fun hpS ↦ hne_val hpS.2⟩
  exact hq2.2 hq1

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def frameMatchCLM (x₁ x₂ : V → E) (p : V) : E →L[ℝ] E :=
  (fderiv ℝ x₂ p).comp (TauCeti.tangentialProj x₁ (posNormal x₁) p) +
    (conormal x₁ p).smulRight (x₂ p)

private theorem frameMatchCLM_apply_fderiv {x₁ x₂ : V → E} {p : V}
    (h : IsCentroaffineAt x₁ p) (v : V) :
    frameMatchCLM x₁ x₂ p (fderiv ℝ x₁ p v) = fderiv ℝ x₂ p v := by
  simp [frameMatchCLM, TauCeti.IsTransversalAt.tangentialProj_fderiv h, h.conormal_apply_fderiv]

private theorem frameMatchCLM_apply_self {x₁ x₂ : V → E} {p : V}
    (h : IsCentroaffineAt x₁ p) : frameMatchCLM x₁ x₂ p (x₁ p) = x₂ p := by
  simp [frameMatchCLM, h.tangentialProj_self, h.conormal_apply_self]

private theorem differentiableAt_frameMatchCLM {x₁ x₂ : V → E} {p : V}
    (ht₁ : ∀ᶠ q in 𝓝 p, IsCentroaffineAt x₁ q)
    (hx₁ : ContDiffAt ℝ 2 x₁ p) (hx₂ : ContDiffAt ℝ 2 x₂ p) :
    DifferentiableAt ℝ (frameMatchCLM x₁ x₂) p := by
  have hDx₂ : DifferentiableAt ℝ (fderiv ℝ x₂) p :=
    (hx₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ
      (fun q ↦ (fderiv ℝ x₂ q).comp (TauCeti.tangentialProj x₁ (posNormal x₁) q)) p :=
    ((ContinuousLinearMap.compL ℝ E V E).differentiableAt.comp p hDx₂).clm_apply
      (differentiableAt_tangentialProj_posNormal ht₁ hx₁)
  have h2 : DifferentiableAt ℝ (fun q ↦ (conormal x₁ q).smulRight (x₂ q)) p :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).differentiableAt.comp p
      (differentiableAt_conormal ht₁ hx₁)).clm_apply (hx₂.differentiableAt (by norm_num))
  exact h1.add h2

/-- **Local fundamental uniqueness of centroaffine immersions** (from equal metric and connection):
if two `C²` centroaffine immersions `x₁, x₂ : V → E` on an open connected domain `U` share the
same `metric` and `connectionForm` on `U`, then `x₂ = A ∘ x₁` on `U` for some `A : E ≃L[ℝ] E`. -/
theorem exists_linearEquiv_of_metric_and_connectionForm_eq {x₁ x₂ : V → E} {U : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hx₁ : ContDiffOn ℝ 2 x₁ U) (hx₂ : ContDiffOn ℝ 2 x₂ U)
    (hc₁ : IsCentroaffineOn x₁ U) (hc₂ : IsCentroaffineOn x₂ U)
    (hmet : ∀ p ∈ U, metric x₁ p = metric x₂ p)
    (hconn : ∀ p ∈ U, connectionForm x₁ p = connectionForm x₂ p) :
    ∃ A : E ≃L[ℝ] E, ∀ p ∈ U, x₂ p = A (x₁ p) := by
  let M : V → (E →L[ℝ] E) := frameMatchCLM x₁ x₂
  have hM_diff : ∀ p ∈ U, DifferentiableAt ℝ M p := fun p hp ↦
    differentiableAt_frameMatchCLM (Filter.eventually_of_mem (hU_open.mem_nhds hp) hc₁)
      (hx₁.contDiffAt (hU_open.mem_nhds hp)) (hx₂.contDiffAt (hU_open.mem_nhds hp))
  have hM_fderiv : ∀ p ∈ U, fderiv ℝ M p = 0 := fun p hp ↦ by
    have hnhds : U ∈ 𝓝 p := hU_open.mem_nhds hp
    have hx₁p : ContDiffAt ℝ 2 x₁ p := hx₁.contDiffAt hnhds
    have hx₂p : ContDiffAt ℝ 2 x₂ p := hx₂.contDiffAt hnhds
    have hcp : IsCentroaffineAt x₁ p := hc₁ p hp
    ext u z
    rw [zero_apply, zero_apply]
    have hself : fderiv ℝ M p u (x₁ p) = 0 := by
      have hev : (fun q ↦ M q (x₁ q)) =ᶠ[𝓝 p] x₂ :=
        Filter.eventually_of_mem hnhds fun q hq ↦ frameMatchCLM_apply_self (hc₁ q hq)
      have hd := congrArg (fun L : V →L[ℝ] E ↦ L u)
        (hev.fderiv_eq.symm.trans
          (fderiv_clm_apply (hM_diff p hp) (hx₁p.differentiableAt (by norm_num))))
      rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        frameMatchCLM_apply_fderiv hcp u] at hd
      exact add_left_cancel (a := fderiv ℝ x₂ p u) (by rw [add_zero]; exact hd.symm)
    have htan : ∀ w : V, fderiv ℝ M p u (fderiv ℝ x₁ p w) = 0 := fun w ↦ by
      have hev : (fun q ↦ M q (fderiv ℝ x₁ q w)) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ x₂ q w :=
        Filter.eventually_of_mem hnhds fun q hq ↦ frameMatchCLM_apply_fderiv (hc₁ q hq) w
      have hDx₁w := hx₁p.hasFDerivAt_fderiv_apply le_rfl w
      have hDx₂w := hx₂p.hasFDerivAt_fderiv_apply le_rfl w
      have hd := congrArg (fun L : V →L[ℝ] E ↦ L u)
        (hev.fderiv_eq.symm.trans (fderiv_clm_apply (hM_diff p hp) hDx₁w.differentiableAt))
      rw [hDx₂w.fderiv, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        hDx₁w.fderiv, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
        hcp.fderiv_fderiv_eq_gauss u w, (hc₂ p hp).fderiv_fderiv_eq_gauss u w, map_sub, map_smul,
        frameMatchCLM_apply_fderiv hcp, frameMatchCLM_apply_self hcp, hconn p hp, hmet p hp] at hd
      exact add_left_cancel
        (a := fderiv ℝ x₂ p (connectionForm x₂ p u w) - metric x₂ p u w • x₂ p)
        (by rw [add_zero]; exact hd.symm)
    rw [← hcp.fderiv_tangentialProj_add_conormal_smul z, map_add, map_smul, htan, hself,
      smul_zero, add_zero]
  obtain ⟨p₀, hp₀⟩ := hU_conn.nonempty
  have hM_const : ∀ p ∈ U, M p = M p₀ := fun p hp ↦
    is_const_of_isOpen_isPreconnected_fderiv_eq_zero hU_open hU_conn.isPreconnected
      hM_diff hM_fderiv hp₀ hp
  let N₀ : E →L[ℝ] E := frameMatchCLM x₂ x₁ p₀
  have hNM : N₀.comp (M p₀) = ContinuousLinearMap.id ℝ E := by
    ext z
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ← (hc₁ p₀ hp₀).fderiv_tangentialProj_add_conormal_smul z, map_add, map_smul,
      frameMatchCLM_apply_fderiv (hc₁ p₀ hp₀), frameMatchCLM_apply_self (hc₁ p₀ hp₀),
      map_add, map_smul, frameMatchCLM_apply_fderiv (hc₂ p₀ hp₀),
      frameMatchCLM_apply_self (hc₂ p₀ hp₀)]
  have hMN : (M p₀).comp N₀ = ContinuousLinearMap.id ℝ E := by
    ext z
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ← (hc₂ p₀ hp₀).fderiv_tangentialProj_add_conormal_smul z, map_add, map_smul,
      frameMatchCLM_apply_fderiv (hc₂ p₀ hp₀), frameMatchCLM_apply_self (hc₂ p₀ hp₀),
      map_add, map_smul, frameMatchCLM_apply_fderiv (hc₁ p₀ hp₀),
      frameMatchCLM_apply_self (hc₁ p₀ hp₀)]
  refine ⟨clmEquivOfInv (M p₀) N₀ hNM hMN, fun p hp ↦ ?_⟩
  change x₂ p = M p₀ (x₁ p)
  rw [← hM_const p hp]
  exact (frameMatchCLM_apply_self (hc₁ p hp)).symm

omit [FiniteDimensional ℝ V] in
/-- **Coordinate-free Koszul uniqueness for centroaffine connections**: if two `C²` immersions on
an open set `U` share a nondegenerate `metric` and the same covariant derivative of `h` on `U`,
then they share the same `connectionForm` on `U`. -/
theorem connectionForm_eq_of_metric_and_covDeriv_eq {x₁ x₂ : V → E} {U : Set V}
    (hU_open : IsOpen U) (hx₁ : ContDiffOn ℝ 2 x₁ U) (hx₂ : ContDiffOn ℝ 2 x₂ U)
    (hmet : ∀ p ∈ U, metric x₁ p = metric x₂ p)
    (hnd : ∀ p ∈ U, ∀ v : V, (∀ w : V, metric x₁ p v w = 0) → v = 0)
    (hcov : ∀ p ∈ U, ∀ u v w : V,
      TauCeti.covDerivAffineFundamentalForm x₁ (posNormal x₁) p u v w =
        TauCeti.covDerivAffineFundamentalForm x₂ (posNormal x₂) p u v w)
    {p : V} (hp : p ∈ U) : connectionForm x₁ p = connectionForm x₂ p := by
  have hnhds : U ∈ 𝓝 p := hU_open.mem_nhds hp
  have hx₁p : ContDiffAt ℝ 2 x₁ p := hx₁.contDiffAt hnhds
  have hx₂p : ContDiffAt ℝ 2 x₂ p := hx₂.contDiffAt hnhds
  let D : V → V → V := fun u v ↦ connectionForm x₁ p u v - connectionForm x₂ p u v
  have hDsymm : ∀ u v, D u v = D v u := fun u v ↦ by
    simp only [D, connectionForm_symm hx₁p u v, connectionForm_symm hx₂p u v]
  have hpair : ∀ u v w, metric x₁ p (D u v) w + metric x₁ p (D u w) v = 0 := fun u v w ↦ by
    have hev : (fun q ↦ TauCeti.affineFundamentalForm x₁ (posNormal x₁) q v w) =ᶠ[𝓝 p]
        fun q ↦ TauCeti.affineFundamentalForm x₂ (posNormal x₂) q v w :=
      Filter.eventually_of_mem hnhds fun q hq ↦ by
        simpa only [metric_apply] using congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ ↦ B v w) (hmet q hq)
    have hc := hcov p hp u v w
    rw [TauCeti.covDerivAffineFundamentalForm_def, TauCeti.covDerivAffineFundamentalForm_def,
      hev.fderiv_eq] at hc
    simp only [← metric_apply, ← connectionForm_apply, ← hmet p hp] at hc
    have hlin1 : metric x₁ p (D u v) w =
        metric x₁ p (connectionForm x₁ p u v) w - metric x₁ p (connectionForm x₂ p u v) w := by
      simp [D]
    have hlin2 : metric x₁ p (D u w) v =
        metric x₁ p v (connectionForm x₁ p u w) - metric x₁ p v (connectionForm x₂ p u w) := by
      rw [metric_symm hx₁p (D u w) v]; simp [D]
    linarith
  ext u v
  refine sub_eq_zero.mp (hnd p hp (D u v) fun w ↦ ?_)
  have h1 := hpair u v w
  have h2 := hpair v w u
  have h3 := hpair w u v
  rw [hDsymm v u] at h2
  rw [hDsymm w u, hDsymm w v] at h3
  linarith

private theorem proj_conormal_eq_of_eventuallyEq {x y : V → E} {p : V}
    (heq : x =ᶠ[𝓝 p] y) (hx : IsCentroaffineAt x p) (hy : IsCentroaffineAt y p) :
    TauCeti.tangentialProj x (posNormal x) p = TauCeti.tangentialProj y (posNormal y) p ∧
      TauCeti.conormalForm x (posNormal x) p = TauCeti.conormalForm y (posNormal y) p := by
  have hpair := TauCeti.IsTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp hx
    (τ' := TauCeti.tangentialProj y (posNormal y) p)
    (ν' := TauCeti.conormalForm y (posNormal y) p) fun z ↦ by
      rw [heq.fderiv_eq, posNormal_apply, heq.self_of_nhds, ← posNormal_apply]
      exact TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul hy z
  exact ⟨hpair.1.symm, hpair.2.symm⟩

/-- **Fundamental uniqueness characterization** (iff form): on a finite-dimensional ambient space
and an open connected domain `U`, two `C²` nondegenerate centroaffine immersions satisfy
`x₂ = A ∘ x₁` on `U` for some `A : E ≃L[ℝ] E` if and only if they have the same `metric` and the
same covariant derivative of `h` (equivalently, cubic form) on `U`. -/
theorem exists_linearEquiv_iff_metric_and_covDeriv_eq [FiniteDimensional ℝ E]
    {x₁ x₂ : V → E} {U : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hx₁ : ContDiffOn ℝ 2 x₁ U) (hx₂ : ContDiffOn ℝ 2 x₂ U)
    (hc₁ : IsCentroaffineOn x₁ U) (hc₂ : IsCentroaffineOn x₂ U)
    (hnd : ∀ p ∈ U, ∀ v : V, (∀ w : V, metric x₁ p v w = 0) → v = 0) :
    (∃ A : E ≃L[ℝ] E, ∀ p ∈ U, x₂ p = A (x₁ p)) ↔
      (∀ p ∈ U, metric x₁ p = metric x₂ p) ∧
        (∀ p ∈ U, ∀ u v w : V,
          TauCeti.covDerivAffineFundamentalForm x₁ (posNormal x₁) p u v w =
            TauCeti.covDerivAffineFundamentalForm x₂ (posNormal x₂) p u v w) := by
  constructor
  · rintro ⟨A, hA⟩
    have hEq_at : ∀ p ∈ U, x₂ =ᶠ[𝓝 p] (A ∘ x₁) := fun p hp ↦
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp) fun q hq ↦ hA q hq
    have hD_ev : ∀ p ∈ U, fderiv ℝ x₂ =ᶠ[𝓝 p] fderiv ℝ (A ∘ x₁) := fun p hp ↦
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp) fun q hq ↦ (hEq_at q hq).fderiv_eq
    have hmet_loc : ∀ p ∈ U, metric x₂ p = metric (A ∘ x₁) p := fun p hp ↦ by
      have hpc := proj_conormal_eq_of_eventuallyEq (hEq_at p hp) (hc₂ p hp)
        ((isCentroaffineAt_linearEquiv_comp_iff A).mpr (hc₁ p hp))
      ext v w
      rw [metric_apply, metric_apply, TauCeti.affineFundamentalForm_apply,
        TauCeti.affineFundamentalForm_apply, hpc.2, (hD_ev p hp).fderiv_eq]
    refine ⟨fun p hp ↦ (metric_linearEquiv_comp A (hx₁.contDiffAt (hU_open.mem_nhds hp))).symm.trans
        (hmet_loc p hp).symm, fun p hp u v w ↦ ?_⟩
    have hpc := proj_conormal_eq_of_eventuallyEq (hEq_at p hp) (hc₂ p hp)
      ((isCentroaffineAt_linearEquiv_comp_iff A).mpr (hc₁ p hp))
    have hEq_met : (fun q ↦ TauCeti.affineFundamentalForm x₂ (posNormal x₂) q v w) =ᶠ[𝓝 p]
        fun q ↦ TauCeti.affineFundamentalForm (A ∘ x₁) (posNormal (A ∘ x₁)) q v w :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp) fun q hq ↦
        congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ ↦ B v w) (hmet_loc q hq)
    rw [← covDerivAffineFundamentalForm_linearEquiv_comp A (hx₁.contDiffAt (hU_open.mem_nhds hp)),
      TauCeti.covDerivAffineFundamentalForm_def, TauCeti.covDerivAffineFundamentalForm_def,
      hEq_met.fderiv_eq]
    simp only [TauCeti.affineFundamentalForm_apply, TauCeti.affineConnectionForm_apply,
      hpc.1, hpc.2, (hD_ev p hp).fderiv_eq]
  · rintro ⟨hmet, hcov⟩
    exact exists_linearEquiv_of_metric_and_connectionForm_eq hU_open hU_conn hx₁ hx₂ hc₁ hc₂ hmet
      fun p hp ↦ connectionForm_eq_of_metric_and_covDeriv_eq hU_open hx₁ hx₂ hmet hnd hcov hp

end LocalUniqueness

/-! ### Section 4: Hyperovaloid convex gauge body and weighted Beltrami–Laplace uniqueness -/

section HyperovaloidsAndEllipticUniqueness

/-- **Unique positive ray intersection with the boundary of a bounded convex body containing `0`**:
every nonzero vector `v` has a unique scalar `t > 0` with `t • v ∈ frontier K`, namely
`t = (gauge K v)⁻¹`. -/
theorem existsUnique_pos_smul_mem_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hc : Convex ℝ K) (hb : Bornology.IsVonNBounded ℝ K) (h₀ : K ∈ 𝓝 (0 : E))
    {v : E} (hv : v ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t • v ∈ frontier K := by
  have hg_pos : 0 < gauge K v := (gauge_pos (absorbent_nhds_zero h₀) hb).mpr hv
  refine ⟨(gauge K v)⁻¹, ⟨inv_pos.mpr hg_pos, ?_⟩, fun t ⟨ht_pos, ht_mem⟩ ↦ ?_⟩
  · rw [← gauge_eq_one_iff_mem_frontier hc h₀,
      gauge_smul_of_nonneg (inv_pos.mpr hg_pos).le, smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']
  · rw [← gauge_eq_one_iff_mem_frontier hc h₀, gauge_smul_of_nonneg ht_pos.le,
      smul_eq_mul] at ht_mem
    exact eq_inv_of_mul_eq_one_left ht_mem

/-- **Hyperovaloid boundary sphere homeomorphism**: the frontier of any bounded convex neighborhood
`K` of `0` in `E` is radially homeomorphic to the unit sphere `Metric.sphere 0 1`, and does not
contain `0`. -/
theorem hyperovaloid_frontier_homeomorph_unitSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hc : Convex ℝ K) (hb : Bornology.IsVonNBounded ℝ K)
    (h₀ : K ∈ 𝓝 (0 : E)) :
    Nonempty (frontier K ≃ₜ Metric.sphere (0 : E) 1) ∧ (0 : E) ∉ frontier K := by
  refine ⟨⟨TauCeti.frontierHomeomorphUnitSphere hc hb h₀⟩, fun h0 ↦ ?_⟩
  have hg := (gauge_eq_one_iff_mem_frontier hc h₀).mpr h0
  rw [gauge_zero] at hg; exact zero_ne_one hg

section WeightedBeltramiLaplace

open Bundle MeasureTheory TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Weighted Beltrami–Laplace gradient vanishing**: if a `C²` function `u` on a compact
boundaryless smooth Riemannian manifold satisfies the drift-Laplacian equation
`Δ u + ⟪∇ φ, ∇ u⟫ = 0` for a `C¹` potential `φ` (modeling the exact Tchebychev potential
`φ = log |ω / ω(h)|`), then `∇ u = 0` everywhere. -/
theorem mgradient_eq_zero_of_driftLaplaceBeltrami_eq_zero {φ u : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (heq : ∀ x, laplaceBeltrami I u x + inner ℝ (mgradient I φ x) (mgradient I u x) = 0)
    (x : M) : mgradient I u x = 0 := by
  have _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let w : M → ℝ := Real.exp ∘ φ
  have hw : ContMDiff I 𝓘(ℝ) 1 w := (Real.contDiff_exp (n := 1)).contMDiff.comp hφ
  have hgu : ContMDiff I I.tangent 1 (T% (mgradient I u)) :=
    contMDiff_mgradient (n := 1) (by simpa [one_add_one_eq_two] using hu)
  let X : (y : M) → TangentSpace I y := w • mgradient I u
  have hX : ContMDiff I I.tangent 1 (T% X) := hw.smul_section hgu
  have hdiv : ∀ y, divergence I X y = 0 := fun y ↦ by
    have hsm := divergence_smul_function I w (mgradient I u) y
      ((hw y).mdifferentiableAt one_ne_zero) ((hgu y).mdifferentiableAt one_ne_zero)
    have hdw : mvfderiv I w y (mgradient I u y) =
        w y * inner ℝ (mgradient I φ y) (mgradient I u y) := by
      rw [← inner_mgradient, mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (φ y))
        ((hφ y).mdifferentiableAt one_ne_zero), real_inner_smul_left]; rfl
    rw [hsm, ← laplaceBeltrami_def, hdw, ← mul_add, heq y, mul_zero]
  have hint := integral_mul_divergence (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace u) hX
  have hcont : Continuous fun y ↦ w y * ‖mgradient I u y‖ ^ 2 :=
    hw.continuous.mul (continuous_norm_sq_mgradient (hu.of_le one_le_two))
  have hrhs : ∀ y, mvfderiv I u y (X y) = w y * ‖mgradient I u y‖ ^ 2 := fun y ↦ by
    change mvfderiv I u y (w y • mgradient I u y) = _
    rw [map_smul, smul_eq_mul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
  simp only [hdiv, mul_zero, integral_zero, hrhs, zero_eq_neg] at hint
  have hnn : ∀ y, 0 ≤ w y * ‖mgradient I u y‖ ^ 2 := fun y ↦
    mul_nonneg (Real.exp_pos (φ y)).le (sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hzero := congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x
  have hsq0 : ‖mgradient I u x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos (φ x)).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- **Weighted Beltrami–Laplace constancy**: a `C²` solution to `Δ u + ⟪∇ φ, ∇ u⟫ = 0` on a
preconnected compact boundaryless smooth Riemannian manifold is constant. -/
theorem apply_eq_of_driftLaplaceBeltrami_eq_zero [PreconnectedSpace M] {φ u : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (heq : ∀ x, laplaceBeltrami I u x + inner ℝ (mgradient I φ x) (mgradient I u x) = 0)
    (x y : M) : u x = u y := by
  apply (hu.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero _ x y
  intro z
  exact mvfderiv_eq_zero_iff.mp
    (mgradient_eq_zero_iff.mp (mgradient_eq_zero_of_driftLaplaceBeltrami_eq_zero hφ hu heq z))

/-- **Inhomogeneous drift-Laplacian uniqueness up to an additive constant**: two `C²` functions
with the same weighted Beltrami–Laplace operator `Δ u + ⟪∇ φ, ∇ u⟫` on a preconnected compact
boundaryless smooth Riemannian manifold differ by a constant. -/
theorem eq_add_const_of_driftLaplaceBeltrami_eq [PreconnectedSpace M] {φ u v : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (heq : ∀ x, laplaceBeltrami I u x + inner ℝ (mgradient I φ x) (mgradient I u x) =
      laplaceBeltrami I v x + inner ℝ (mgradient I φ x) (mgradient I v x)) (x₀ : M) :
    ∀ x : M, u x = v x + (u x₀ - v x₀) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hdiff : ∀ x,
      laplaceBeltrami I (u - v) x + inner ℝ (mgradient I φ x) (mgradient I (u - v) x) = 0 := by
    intro x
    rw [laplaceBeltrami_sub I hu hv]
    have hgm : mgradient I (u - v) x = mgradient I u x - mgradient I v x := by
      have hsub : u - v = u + (-v) := sub_eq_add_neg u v
      have hneg : MDifferentiable I 𝓘(ℝ) (-v) := hv.neg.mdifferentiable (by norm_num)
      rw [hsub, mgradient_add (hu.mdifferentiable (by norm_num)) hneg, Pi.add_apply, mgradient_neg,
        sub_eq_add_neg]
    rw [hgm, inner_sub_right]
    linarith [heq x]
  intro x
  have hc := apply_eq_of_driftLaplaceBeltrami_eq_zero hφ (hu.sub hv) hdiff x x₀
  linarith

end WeightedBeltramiLaplace

/-- **Linear equivalence from constant positive scaling**: if `x₂ p = f p • A (x₁ p)` on `U` where
`A : E ≃L[ℝ] E` and `f` is a nonzero constant on `U`, then `x₂ = B ∘ x₁` on `U` for a linear
equivalence `B : E ≃L[ℝ] E`. -/
theorem exists_linearEquiv_of_const_scale {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : V → E} {U : Set V} {A : E ≃L[ℝ] E} {f : V → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hf : ∀ p ∈ U, f p = c) (hscale : ∀ p ∈ U, x₂ p = f p • A (x₁ p)) :
    ∃ B : E ≃L[ℝ] E, ∀ p ∈ U, x₂ p = B (x₁ p) := by
  let S : E ≃L[ℝ] E := clmEquivOfInv (c • ContinuousLinearMap.id ℝ E)
    (c⁻¹ • ContinuousLinearMap.id ℝ E)
    (by ext z; simp [smul_smul, mul_inv_cancel₀ hc])
    (by ext z; simp [smul_smul, inv_mul_cancel₀ hc])
  refine ⟨A.trans S, fun p hp ↦ ?_⟩
  change x₂ p = c • A (x₁ p)
  rw [hscale p hp, hf p hp]

end HyperovaloidsAndEllipticUniqueness

/-! ### Section 5: Non-vacuity and negative witnesses -/

section Witnesses

/-- **Euclidean unit upper hemisphere** `(u₀, u₁) ↦ (u₀, u₁, √(1 - u₀² - u₁²))` in `ℝ³`. -/
def hemisphereImm (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 0, u 1, Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2)]

theorem hemisphereImm_def : hemisphereImm =
    fun u : EuclideanSpace ℝ (Fin 2) ↦ !₂[u 0, u 1, Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2)] := rfl

@[simp] theorem hemisphereImm_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    hemisphereImm u 0 = u 0 := rfl

@[simp] theorem hemisphereImm_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    hemisphereImm u 1 = u 1 := rfl

@[simp] theorem hemisphereImm_apply_two (u : EuclideanSpace ℝ (Fin 2)) :
    hemisphereImm u 2 = Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2) := rfl

private def p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0

private def p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1

private theorem hemisphereImm_eq_sum : hemisphereImm = fun y : EuclideanSpace ℝ (Fin 2) ↦
    p0 y • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
      p1 y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
      Real.sqrt (1 - p0 y ^ 2 - p1 y ^ 2) • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  funext y; ext k; fin_cases k <;> simp [hemisphereImm, p0, p1]

private theorem norm_sq_lt_one_of_mem_ball {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 < 1 - u 0 ^ 2 - u 1 ^ 2 := by
  have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hsq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  have hsum : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  linarith

private theorem hasFDerivAt_hemisphereImm {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasFDerivAt hemisphereImm
      (p0.smulRight (PiLp.single 2 (0 : Fin 3) 1) +
        p1.smulRight (PiLp.single 2 (1 : Fin 3) 1) +
        ((1 / (2 * Real.sqrt (1 - p0 u ^ 2 - p1 u ^ 2))) •
          ((-(2 * p0 u)) • p0 + (-(2 * p1 u)) • p1)).smulRight
            (PiLp.single 2 (2 : Fin 3) 1)) u := by
  have hpos : 0 < 1 - p0 u ^ 2 - p1 u ^ 2 := norm_sq_lt_one_of_mem_ball hu
  have hp0sq : HasFDerivAt (fun y ↦ p0 y ^ 2) ((2 * p0 u) • p0) u := by
    simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using (p0.hasFDerivAt (x := u)).pow 2
  have hp1sq : HasFDerivAt (fun y ↦ p1 y ^ 2) ((2 * p1 u) • p1) u := by
    simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using (p1.hasFDerivAt (x := u)).pow 2
  have hq : HasFDerivAt (fun y ↦ 1 - p0 y ^ 2 - p1 y ^ 2)
      ((-(2 * p0 u)) • p0 + (-(2 * p1 u)) • p1) u := by
    convert ((hasFDerivAt_const (1 : ℝ) u).fun_sub hp0sq).fun_sub hp1sq using 1
    ext v; simp [sub_eq_add_neg]
  rw [hemisphereImm_eq_sum]
  exact ((p0.hasFDerivAt.smul_const _).fun_add (p1.hasFDerivAt.smul_const _)).fun_add
    ((hq.sqrt hpos.ne').smul_const _)

private theorem contDiffAt_hemisphereImm {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiffAt ℝ 2 hemisphereImm u := by
  have hpos : 0 < 1 - p0 u ^ 2 - p1 u ^ 2 := norm_sq_lt_one_of_mem_ball hu
  have hinner : ContDiffAt ℝ 2 (fun y ↦ 1 - p0 y ^ 2 - p1 y ^ 2) u :=
    (contDiffAt_const.sub (p0.contDiff.contDiffAt.pow 2)).sub (p1.contDiff.contDiffAt.pow 2)
  rw [hemisphereImm_eq_sum]
  exact ((p0.contDiff.contDiffAt.smul contDiffAt_const).add
    (p1.contDiff.contDiffAt.smul contDiffAt_const)).add
    ((hinner.sqrt hpos.ne').smul contDiffAt_const)

private theorem inner_hemisphereImm_self {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪hemisphereImm u, hemisphereImm u⟫ = 1 := by
  have hpos : 0 < 1 - u 0 ^ 2 - u 1 ^ 2 := norm_sq_lt_one_of_mem_ball hu
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [hemisphereImm_apply_zero, hemisphereImm_apply_one, hemisphereImm_apply_two,
    RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt hpos.le]; ring

private theorem inner_hemisphereImm_fderiv {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪hemisphereImm u, fderiv ℝ hemisphereImm u v⟫ = 0 := by
  have hev : (fun y ↦ ⟪hemisphereImm y, hemisphereImm y⟫) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun _ hy ↦
      inner_hemisphereImm_self hy
  have hd := (hasFDerivAt_hemisphereImm hu).differentiableAt
  have hval := fderiv_inner_apply ℝ hd hd v
  rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, real_inner_comm (hemisphereImm u)] at hval
  linarith

/-- **Positive centroaffine witness**: the Euclidean unit upper hemisphere is centroaffine on the
open unit ball `Metric.ball 0 1 ⊆ ℝ²`. -/
theorem isCentroaffineOn_hemisphereImm :
    IsCentroaffineOn hemisphereImm (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro u hu
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp [finrank_euclideanSpace]
  rw [isCentroaffineAt_iff, TauCeti.isTransversalAt_iff_of_finrank_eq_add_one hdim,
    (hasFDerivAt_hemisphereImm hu).fderiv]
  refine ⟨fun v w hvw ↦ ?_, ?_⟩
  · ext k; fin_cases k
    · simpa [p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hvw
    · simpa [p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hvw
  · rintro ⟨v, hv⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ ⟪hemisphereImm u, z⟫) hv
    rw [posNormal_apply, inner_neg_right, inner_hemisphereImm_self hu,
      ← (hasFDerivAt_hemisphereImm hu).fderiv] at h0
    change ⟪hemisphereImm u, fderiv ℝ hemisphereImm u v⟫ = -1 at h0
    rw [inner_hemisphereImm_fderiv hu v] at h0
    norm_num at h0

/-- **Explicit conormal of the Euclidean unit upper hemisphere**:
`conormal hemisphereImm u z = ⟪hemisphereImm u, z⟫`. -/
theorem conormal_hemisphereImm {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (z : EuclideanSpace ℝ (Fin 3)) :
    conormal hemisphereImm u z = ⟪hemisphereImm u, z⟫ := by
  have hc := isCentroaffineOn_hemisphereImm u hu
  have hz := congrArg (fun w ↦ ⟪hemisphereImm u, w⟫)
    (hc.fderiv_tangentialProj_add_conormal_smul z)
  rw [inner_add_right, inner_hemisphereImm_fderiv hu, zero_add, real_inner_smul_right,
    inner_hemisphereImm_self hu, mul_one] at hz
  exact hz

/-- **Explicit centroaffine metric of the Euclidean unit upper hemisphere**:
`metric hemisphereImm u v w = ⟪D(hemisphereImm) u v, D(hemisphereImm) u w⟫`. -/
theorem metric_hemisphereImm {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    metric hemisphereImm u v w = ⟪fderiv ℝ hemisphereImm u v, fderiv ℝ hemisphereImm u w⟫ := by
  have hev : (fun y ↦ ⟪hemisphereImm y, fderiv ℝ hemisphereImm y w⟫) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun _ hy ↦
      inner_hemisphereImm_fderiv hy w
  have hx2 := contDiffAt_hemisphereImm hu
  have hDxw := hx2.hasFDerivAt_fderiv_apply le_rfl w
  have hval := fderiv_inner_apply ℝ (hx2.differentiableAt (by norm_num)) hDxw.differentiableAt v
  rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, hDxw.fderiv, ContinuousLinearMap.flip_apply,
    ← conormal_hemisphereImm hu, conormal_apply, ← TauCeti.affineFundamentalForm_apply,
    ← metric_apply] at hval
  linarith

/-- **Negative centroaffine witness**: a linear immersion through the origin fails
`IsCentroaffineAt` at every point (in particular at `0`). -/
theorem exists_not_isCentroaffineAt :
    ∃ x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ∀ u : EuclideanSpace ℝ (Fin 2), ¬ IsCentroaffineAt x u := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    p0.smulRight (PiLp.single 2 (0 : Fin 3) 1) + p1.smulRight (PiLp.single 2 (1 : Fin 3) 1)
  refine ⟨L, fun u h ↦ h.notMem_range ⟨u, ?_⟩⟩
  rw [L.fderiv]; rfl

/-- **Positive Gauss–Codazzi witness on `Fin 2`**: the constant curvature `+1` sphere tensor with
`C = 0` and `covC = 0` satisfies both `SatisfiesCentroaffineGauss` and
`SatisfiesCentroaffineCodazzi`, with scalar curvature `2`. -/
theorem exists_centroaffineGauss_codazzi :
    ∃ Rh : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      SatisfiesCentroaffineGauss 1 Rh 0 ∧
        SatisfiesCentroaffineCodazzi (0 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) ∧
        IsTotallySymmetric3 (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) ∧
        orthonormalScalarCurvature Rh = 2 := by
  let Rh : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k l ↦
    (1 : Matrix (Fin 2) (Fin 2) ℝ) j k * (1 : Matrix (Fin 2) (Fin 2) ℝ) i l -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l
  have hG : SatisfiesCentroaffineGauss 1 Rh 0 := fun i j k l ↦ by simp [Rh]
  have hsym : IsTotallySymmetric3 (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  refine ⟨Rh, hG, fun _ _ _ _ ↦ rfl, hsym, ?_⟩
  rw [orthonormalScalarCurvature_eq_of_centroaffineGauss hG hsym]
  simp [cubicNormSq_def, tchebychevNormSq_def, tchebychevForm_apply]; norm_num

/-- **Negative witness for `IsTotallySymmetric3`** on `Fin 2`. -/
theorem exists_not_isTotallySymmetric3 :
    ∃ C : Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ IsTotallySymmetric3 C := by
  refine ⟨fun i j _ ↦ if i = 0 ∧ j = 1 then 1 else 0, fun h ↦ ?_⟩
  have := h.1 0 1 0; norm_num at this

/-- **Negative witness for `SatisfiesCentroaffineCodazzi`** on `Fin 2`. -/
theorem exists_not_satisfiesCentroaffineCodazzi :
    ∃ covC : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ SatisfiesCentroaffineCodazzi covC := by
  refine ⟨fun i j _ _ ↦ if i = 0 ∧ j = 1 then 1 else 0, fun h ↦ ?_⟩
  have := h 0 1 0 0; norm_num at this

/-- **Negative witness for `SatisfiesCentroaffineGauss`** on `Fin 2` (`Rh = 0, C = 0` fails). -/
theorem exists_not_satisfiesCentroaffineGauss :
    ∃ Rh : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ SatisfiesCentroaffineGauss 1 Rh 0 := by
  refine ⟨0, fun h ↦ ?_⟩
  have := h 0 1 1 0; simp at this

end Witnesses

end TauCeti.Centroaffine
