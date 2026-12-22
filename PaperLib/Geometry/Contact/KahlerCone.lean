module

public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Horizontal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vanishing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vertical
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Riemannian Cones and Kähler Cone Characterization of Sasakian Manifolds

We construct the Riemannian cone `C(M) = (0, ∞) ×_r M` with warped-product metric `dr² + r² g_M`,
derive its Levi-Civita connection and curvature tensor, characterize cone isometric immersions,
prove `S.coneComplexStructure.IsKahlerStructure ↔ S.IsSasakian`, and supply `[Nontrivial]`
positive (`S²ⁿ⁺¹`) and negative (cosymplectic `ℝ³`) Kähler-cone witnesses.

## Main declarations (in `TauCeti.Manifold`)
- `PosReal`, `coneWarp`, `coneMetric`, `RiemannianCone`, `coneTangentEquiv`, `coneRadialField`,
  `coneHorizLift`, `coneMap`, `isIsometricImmersion_coneMap_iff`: cone carrier and cone maps.
- `cone_leviCivitaConnection_radial_radial`, `cone_leviCivitaConnection_radial_horiz`,
  `cone_leviCivitaConnection_horiz_radial`, `cone_leviCivitaConnection_horiz_horiz`,
  `cone_curvatureTensor_eq`, `cone_curvatureTensor_horiz`: cone connection and curvature.
- `AlmostContactMetricStructure.coneComplexStructure`,
  `AlmostContactMetricStructure.isSasakian_of_covDeriv_coneComplexStructure_eq_zero_at`,
  `AlmostContactMetricStructure.isKahlerStructure_coneComplexStructure_iff`,
  `isKahlerStructure_coneComplexStructure_stdSphere`,
  `not_isKahlerStructure_coneComplexStructure_standardCosymplecticR3`: Kähler cone & witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Section 1: Positive Reals `(0, ∞)` and Riemannian Cone `C(M)` -/

section PosRealSection

/-- The open submanifold `(0, ∞) ⊆ ℝ` of strictly positive real numbers. -/
@[expose] def posRealOpens : Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

theorem posRealOpens_def : posRealOpens = ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ := rfl

/-- The carrier type of strictly positive real numbers `(0, ∞)`, as an open submanifold of `ℝ`. -/
abbrev PosReal : Type := posRealOpens

/-- The smooth radial warping function `r ↦ (r : ℝ)` on `PosReal`. -/
@[expose] def coneWarp (r : PosReal) : ℝ := r.val

theorem coneWarp_def (r : PosReal) : coneWarp r = r.val := rfl

/-- Strict positivity `0 < coneWarp r` of the radial coordinate on `(0, ∞)`. -/
theorem coneWarp_pos (r : PosReal) : 0 < coneWarp r := r.property

/-- Nonvanishing `coneWarp r ≠ 0` of the radial coordinate on `(0, ∞)`. -/
theorem coneWarp_ne_zero (r : PosReal) : coneWarp r ≠ 0 := (coneWarp_pos r).ne'

/-- Smoothness of `coneWarp : PosReal → ℝ`. -/
theorem contMDiff_coneWarp : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ coneWarp :=
  contMDiff_subtypeVal (I := 𝓘(ℝ)) (U := posRealOpens)

/-- Canonical identification `T_r (0, ∞) ≃L[ℝ] ℝ` via the open-submanifold inclusion. -/
def posRealTangentEquiv (r : PosReal) : TangentSpace 𝓘(ℝ) r ≃L[ℝ] ℝ :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r).trans (NormedSpace.fromTangentSpace (r : ℝ))

theorem posRealTangentEquiv_def (r : PosReal) : posRealTangentEquiv r =
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r).trans (NormedSpace.fromTangentSpace (r : ℝ)) := by
  rw [posRealTangentEquiv]

/-- The unit positive tangent vector `∂/∂r` on `PosReal`. -/
def posRealUnitVec (r : PosReal) : TangentSpace 𝓘(ℝ) r := (posRealTangentEquiv r).symm 1

/-- Evaluation of `posRealTangentEquiv` on `posRealUnitVec`. -/
@[simp, grind =] theorem posRealTangentEquiv_posRealUnitVec (r : PosReal) :
    posRealTangentEquiv r (posRealUnitVec r) = 1 := (posRealTangentEquiv r).apply_symm_apply 1

/-- The canonical flat smooth Riemannian metric `dr²` on `PosReal = (0, ∞)`. -/
def posRealMetric : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun r : PosReal ↦ TangentSpace 𝓘(ℝ) r) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)).restrictOpenTangentSpace
    posRealOpens

/-- Inner-product evaluation formula for `posRealMetric`. -/
@[simp] theorem posRealMetric_inner (r : PosReal) (u v : TangentSpace 𝓘(ℝ) r) :
    posRealMetric.inner r u v = posRealTangentEquiv r u * posRealTangentEquiv r v := by
  rw [posRealMetric, ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, posRealTangentEquiv_def]
  change inner ℝ (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r u) (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r v) = _
  rw [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

/-- Canonical `RiemannianBundle` instance on `PosReal`, inherited from `ℝ`. -/
instance instRiemannianBundlePosReal : RiemannianBundle (fun r : PosReal ↦ TangentSpace 𝓘(ℝ) r) :=
  ⟨posRealMetric.toRiemannianMetric⟩

/-- Canonical `IsContMDiffRiemannianBundle` instance on `PosReal`. -/
instance instIsContMDiffRiemannianBundlePosReal :
    IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun r : PosReal ↦ TangentSpace 𝓘(ℝ) r) :=
  Bundle.instIsContMDiffRiemannianBundle posRealMetric

/-- Canonical `IsContinuousRiemannianBundle` instance on `PosReal`. -/
instance instIsContinuousRiemannianBundlePosReal :
    IsContinuousRiemannianBundle ℝ (fun r : PosReal ↦ TangentSpace 𝓘(ℝ) r) :=
  Bundle.instIsContinuousRiemannianBundle posRealMetric.toContinuousRiemannianMetric

/-- `PosReal` is nonempty, witnessed by `1`. -/
instance instNonemptyPosReal : Nonempty PosReal := ⟨⟨1, zero_lt_one⟩⟩

/-- Inner product on `TangentSpace 𝓘(ℝ) r` for `r : PosReal`. -/
@[simp] theorem inner_posReal (r : PosReal) (u v : TangentSpace 𝓘(ℝ) r) :
    inner ℝ u v = posRealTangentEquiv r u * posRealTangentEquiv r v := posRealMetric_inner r u v

private theorem isLocalRiemannianIsometry_coneWarp :
    IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ) (coneWarp : PosReal → ℝ) :=
  { contMDiff := contMDiff_coneWarp
    isInvertible_mfderiv := fun r ↦
      ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r, (mfderiv_subtype_val r).symm⟩
    inner_mfderiv := fun r u v ↦ by
      change inner ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : PosReal → ℝ) r u)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : PosReal → ℝ) r v) = inner ℝ u v
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, inner_tangentSpace_vectorSpace,
        RCLike.inner_apply, conj_trivial, mul_comm, inner_posReal, posRealTangentEquiv_def]; rfl }

/-- The differential `d(coneWarp)_r` equals `posRealTangentEquiv r`. -/
@[grind =] theorem mvfderiv_coneWarp_apply (r : PosReal) (u : TangentSpace 𝓘(ℝ) r) :
    mvfderiv 𝓘(ℝ) coneWarp r u = posRealTangentEquiv r u := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, posRealTangentEquiv_def]
  change NormedSpace.fromTangentSpace r.val (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : PosReal → ℝ) r u) = _
  rw [mfderiv_subtype_val]; rfl

/-- The Riemannian gradient of `coneWarp` is `posRealUnitVec`. -/
@[simp, grind =] theorem mgradient_coneWarp (r : PosReal) :
    mgradient 𝓘(ℝ) coneWarp r = posRealUnitVec r := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_mgradient, mvfderiv_coneWarp_apply, inner_posReal, posRealTangentEquiv_posRealUnitVec,
    one_mul]

/-- The squared norm of `grad coneWarp` is identically `1`. -/
@[grind =] theorem norm_sq_mgradient_coneWarp (r : PosReal) :
    ‖mgradient 𝓘(ℝ) coneWarp r‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, mgradient_coneWarp, inner_posReal,
    posRealTangentEquiv_posRealUnitVec, mul_one]

private theorem mpullback_oneR_eq_posRealUnitVec :
    VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ) coneWarp
        (fun x : ℝ ↦ (NormedSpace.fromTangentSpace x).symm (1 : ℝ)) = posRealUnitVec := by
  funext r
  apply isLocalRiemannianIsometry_coneWarp.mfderiv_injective r
  rw [isLocalRiemannianIsometry_coneWarp.mfderiv_apply_mpullback]
  apply (NormedSpace.fromTangentSpace (coneWarp r)).injective
  rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_coneWarp_apply,
    posRealTangentEquiv_posRealUnitVec]
  exact (NormedSpace.fromTangentSpace (coneWarp r)).apply_symm_apply 1

/-- Smoothness of the unit radial field `posRealUnitVec` on `PosReal`. -/
theorem contMDiff_posRealUnitVec : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% posRealUnitVec) := by
  rw [← mpullback_oneR_eq_posRealUnitVec]
  exact isLocalRiemannianIsometry_coneWarp.contMDiff_mpullback
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)).2 contDiff_const)

/-- The Levi-Civita covariant derivative of `posRealUnitVec` on `PosReal` vanishes. -/
theorem leviCivitaConnection_posRealUnitVec (r : PosReal) (u : TangentSpace 𝓘(ℝ) r) :
    leviCivitaConnection 𝓘(ℝ) PosReal posRealUnitVec r u = 0 := by
  let oneR : Π x : ℝ, TangentSpace 𝓘(ℝ) x := fun x ↦ (NormedSpace.fromTangentSpace x).symm 1
  have h1 : MDiffAt (T% oneR) r.val :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := oneR)).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hlc :=
    isLocalRiemannianIsometry_coneWarp.mfderiv_leviCivitaConnection_mpullback (x := r) h1 u
  rw [mpullback_oneR_eq_posRealUnitVec] at hlc
  let w : TangentSpace 𝓘(ℝ) r.val := mfderiv 𝓘(ℝ) 𝓘(ℝ) coneWarp r u
  have hflat := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (x := (r : ℝ)) (V := oneR)
    (differentiableAt_const (1 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ) r.val w)
  have h0 : leviCivitaConnection 𝓘(ℝ) ℝ oneR r.val w = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ) r.val).injective
    rw [ContinuousLinearEquiv.symm_apply_apply] at hflat
    rw [hflat, show (oneR : ℝ → ℝ) = Function.const ℝ (1 : ℝ) from rfl, fderiv_const,
      Pi.zero_apply, map_zero]; rfl
  exact isLocalRiemannianIsometry_coneWarp.mfderiv_injective r
    ((hlc.trans h0).trans (map_zero _).symm)

/-- The Riemannian Hessian of `coneWarp` vanishes identically on `PosReal`. -/
@[simp, grind =] theorem hessian_coneWarp (r : PosReal) (u v : TangentSpace 𝓘(ℝ) r) :
    hessian 𝓘(ℝ) coneWarp r u v = 0 := by
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
    show mgradient 𝓘(ℝ) coneWarp = posRealUnitVec from funext mgradient_coneWarp,
    leviCivitaConnection_posRealUnitVec, inner_zero_left]

end PosRealSection

section ConeCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The canonical warped-product Riemannian metric `dr² + r² g_M` on `PosReal × M`. -/
def coneMetric : ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun p : PosReal × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
  posRealMetric.warpedProdTangentSpace coneWarp contMDiff_coneWarp coneWarp_ne_zero
    (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x))

/-- Inner-product evaluation formula for `coneMetric`. -/
@[simp] theorem coneMetric_inner (p : PosReal × M) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (coneMetric I M).inner p v w =
      posRealTangentEquiv p.1 (tangentSpaceProdEquiv p v).1 *
          posRealTangentEquiv p.1 (tangentSpaceProdEquiv p w).1 +
        (p.1 : ℝ) ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [coneMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner, posRealMetric_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, coneWarp_def]; rfl

/-- The **Riemannian cone** `C(M) = (0, ∞) ×_r M` over a smooth Riemannian manifold `M`, carried
by `WithMetric (coneMetric I M)` so that its `RiemannianBundle`, `IsContMDiffRiemannianBundle`,
and `IsManifold` instances resolve canonically without conflicting with the product metric. -/
abbrev RiemannianCone : Type _ := WithMetric (coneMetric I M)

variable {I M}

/-- The canonical projection `C(M) → PosReal × M`, forgetting the cone metric wrapper. -/
abbrev coneToProd (p : RiemannianCone I M) : PosReal × M := p.ofWithMetric

/-- Construct a point of the Riemannian cone `C(M)` from `(r, x) : PosReal × M`. -/
abbrev coneMk (r : PosReal) (x : M) : RiemannianCone I M :=
  WithMetric.toWithMetric (coneMetric I M) (r, x)

/-- The radial coordinate `r : (0, ∞)` of a point on the Riemannian cone `C(M)`. -/
abbrev coneRadius (p : RiemannianCone I M) : PosReal := p.ofWithMetric.1

/-- The base point `x : M` of a point on the Riemannian cone `C(M)`. -/
abbrev coneBase (p : RiemannianCone I M) : M := p.ofWithMetric.2

theorem coneToProd_def (p : RiemannianCone I M) : coneToProd p = p.ofWithMetric := rfl

theorem coneMk_def (r : PosReal) (x : M) :
    coneMk (I := I) r x = WithMetric.toWithMetric (coneMetric I M) (r, x) := rfl

theorem coneRadius_def (p : RiemannianCone I M) : coneRadius p = p.ofWithMetric.1 := rfl

theorem coneBase_def (p : RiemannianCone I M) : coneBase p = p.ofWithMetric.2 := rfl

@[simp] theorem coneRadius_coneMk (r : PosReal) (x : M) :
    coneRadius (coneMk (I := I) r x) = r := rfl

@[simp] theorem coneBase_coneMk (r : PosReal) (x : M) : coneBase (coneMk (I := I) r x) = x := rfl

@[simp] theorem coneToProd_coneMk (r : PosReal) (x : M) :
    coneToProd (coneMk (I := I) r x) = (r, x) := rfl

@[simp] theorem coneMk_coneRadius_coneBase (p : RiemannianCone I M) :
    coneMk (I := I) (coneRadius p) (coneBase p) = p := rfl

/-- `RiemannianCone I M` is Hausdorff whenever `M` is Hausdorff. -/
instance instT2SpaceRiemannianCone [T2Space M] : T2Space (RiemannianCone I M) :=
  (WithMetric.homeomorph (coneMetric I M)).symm.t2Space

/-- `RiemannianCone I M` is nonempty whenever `M` is nonempty. -/
instance instNonemptyRiemannianCone [Nonempty M] : Nonempty (RiemannianCone I M) :=
  ⟨coneMk ⟨1, zero_lt_one⟩ (Classical.arbitrary M)⟩

/-- Canonical continuous linear equivalence splitting `T_p C(M)` into `ℝ × T_{coneBase p} M`. -/
def coneTangentEquiv (p : RiemannianCone I M) :
    TangentSpace (𝓘(ℝ).prod I) p ≃L[ℝ] ℝ × TangentSpace I (coneBase p) :=
  (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric).trans
    ((posRealTangentEquiv (coneRadius p)).prodCongr (ContinuousLinearEquiv.refl ℝ _))

theorem coneTangentEquiv_def (p : RiemannianCone I M) :
    coneTangentEquiv p =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric).trans
        ((posRealTangentEquiv (coneRadius p)).prodCongr (ContinuousLinearEquiv.refl ℝ _)) := by rfl

/-- The first component of `coneTangentEquiv p v` is the radial component. -/
theorem coneTangentEquiv_fst (p : RiemannianCone I M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (coneTangentEquiv p v).1 = posRealTangentEquiv (coneRadius p)
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).1 := by
  rw [WithMetric.mfderiv_ofWithMetric_apply, coneTangentEquiv_def]; rfl

/-- The second component of `coneTangentEquiv p v` is the horizontal `M`-component. -/
theorem coneTangentEquiv_snd (p : RiemannianCone I M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (coneTangentEquiv p v).2 = (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).2 := by
  rw [WithMetric.mfderiv_ofWithMetric_apply, coneTangentEquiv_def]; rfl

@[simp] theorem coneTangentEquiv_symm_ofWithMetric (p : RiemannianCone I M)
    (t : ℝ) (u : TangentSpace I (coneBase p)) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p
        ((coneTangentEquiv p).symm (t, u)) =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric).symm
        ((posRealTangentEquiv (coneRadius p)).symm t, u) := by
  rw [WithMetric.mfderiv_ofWithMetric_apply, coneTangentEquiv_def]; rfl

/-- The Riemannian inner product on `C(M)`: `⟪(t₁, u₁), (t₂, u₂)⟫ = t₁ t₂ + r² ⟪u₁, u₂⟫`. -/
theorem inner_cone_eq [FiniteDimensional ℝ E] (p : RiemannianCone I M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    inner ℝ v w = (coneTangentEquiv p v).1 * (coneTangentEquiv p w).1 +
      (coneRadius p : ℝ) ^ 2 * inner ℝ (coneTangentEquiv p v).2 (coneTangentEquiv p w).2 := by
  rw [WithMetric.inner_def, coneMetric_inner, coneTangentEquiv_fst, coneTangentEquiv_fst,
    coneTangentEquiv_snd, coneTangentEquiv_snd]

/-- The unit radial vector field `∂/∂r` on the Riemannian cone `C(M)`. -/
def coneRadialField : Π p : RiemannianCone I M, TangentSpace (𝓘(ℝ).prod I) p :=
  fun p ↦ (coneTangentEquiv p).symm (1, 0)

/-- The horizontal lift of a vector field `X` on `M` to the Riemannian cone `C(M)`. -/
def coneHorizLift (X : Π x : M, TangentSpace I x) :
    Π p : RiemannianCone I M, TangentSpace (𝓘(ℝ).prod I) p :=
  fun p ↦ (coneTangentEquiv p).symm (0, X (coneBase p))

theorem coneRadialField_def (p : RiemannianCone I M) :
    coneRadialField p = (coneTangentEquiv p).symm (1, 0) := by rw [coneRadialField]

theorem coneHorizLift_def (X : Π x : M, TangentSpace I x) (p : RiemannianCone I M) :
    coneHorizLift X p = (coneTangentEquiv p).symm (0, X (coneBase p)) := by rw [coneHorizLift]

@[simp, grind =] theorem coneTangentEquiv_coneRadialField (p : RiemannianCone I M) :
    coneTangentEquiv p (coneRadialField p) = (1, 0) := by
  rw [coneRadialField_def, ContinuousLinearEquiv.apply_symm_apply]

@[simp, grind =] theorem coneTangentEquiv_coneHorizLift (X : Π x : M, TangentSpace I x)
    (p : RiemannianCone I M) :
    coneTangentEquiv p (coneHorizLift X p) = (0, X (coneBase p)) := by
  rw [coneHorizLift_def, ContinuousLinearEquiv.apply_symm_apply]

section ConeProdMetricHelpers

private abbrev instRiemannianBundleConeProd :
    RiemannianBundle (fun q : PosReal × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
  ⟨(coneMetric I M).toRiemannianMetric⟩

attribute [local instance 2000] instRiemannianBundleConeProd

private theorem instIsContMDiffRiemannianBundleConeProd :
    IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ (ℝ × E)
      (fun q : PosReal × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
  Bundle.instIsContMDiffRiemannianBundle (coneMetric I M)

attribute [local instance 2000] instIsContMDiffRiemannianBundleConeProd

private theorem instIsContMDiffRiemannianBundleConeProd_two :
    IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) 2 (ℝ × E)
      (fun q : PosReal × M ↦ TangentSpace (𝓘(ℝ).prod I) q) := .of_le (n := ∞) (by simp)

private theorem instIsContMDiffRiemannianBundleConeProd_one :
    IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) 1 (ℝ × E)
      (fun q : PosReal × M ↦ TangentSpace (𝓘(ℝ).prod I) q) := .of_le (n := ∞) (by simp)

private theorem instIsContMDiffRiemannianBundlePosReal_one :
    IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun r : PosReal ↦ TangentSpace 𝓘(ℝ) r) :=
  .of_le (n := ∞) (by simp)

private theorem instIsContMDiffRiemannianBundleBase_one :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) := .of_le (n := ∞) (by simp)

attribute [local instance 2000] instIsContMDiffRiemannianBundleConeProd_two
  instIsContMDiffRiemannianBundleConeProd_one instIsContMDiffRiemannianBundlePosReal_one
  instIsContMDiffRiemannianBundleBase_one

private theorem isWarpedProduct_coneMetric : IsWarpedProduct 𝓘(ℝ) I M coneWarp :=
  ⟨fun q a b ↦ by
    change (coneMetric I M).inner q a b = _; rw [coneMetric_inner, inner_posReal, coneWarp_def]⟩

variable [FiniteDimensional ℝ E]

private theorem isLocalRiemannianIsometry_coneToProd :
    IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M) :=
  ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (WithMetric.inner_def q a b).symm⟩

private theorem mpullback_prodVectorField_coneToProd
    (X : Π r : PosReal, TangentSpace 𝓘(ℝ) r) (Y : Π x : M, TangentSpace I x) :
    VectorField.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
        (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M)
        (prodVectorField (I := 𝓘(ℝ)) (J := I) X Y) =
      fun p ↦ (coneTangentEquiv p).symm
        (posRealTangentEquiv (coneRadius p) (X (coneRadius p)), Y (coneBase p)) := by
  funext p
  apply (isLocalRiemannianIsometry_coneToProd (I := I) (M := M)).mfderiv_injective p
  rw [(isLocalRiemannianIsometry_coneToProd (I := I) (M := M)).mfderiv_apply_mpullback,
    coneTangentEquiv_symm_ofWithMetric]
  apply (tangentSpaceProdEquiv p.ofWithMetric).injective
  rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Smoothness of the radial vector field `∂/∂r` on `C(M)`. -/
theorem contMDiff_coneRadialField :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% (coneRadialField (I := I) (M := M))) := by
  have hprod : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (T% (prodVectorField (I := 𝓘(ℝ)) (J := I) posRealUnitVec (0 : Π x : M, TangentSpace I x))) :=
    contMDiff_prodVectorField (I := 𝓘(ℝ)) (J := I)
      contMDiff_posRealUnitVec (contMDiff_zeroSection ℝ (TangentSpace I))
  have hpull : VectorField.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M)
      (prodVectorField (I := 𝓘(ℝ)) (J := I) posRealUnitVec (0 : Π x : M, TangentSpace I x)) =
      coneRadialField := by
    rw [mpullback_prodVectorField_coneToProd]; funext p; simp [coneRadialField_def]
  rw [← hpull]
  exact (isLocalRiemannianIsometry_coneToProd (I := I) (M := M)).contMDiff_mpullback hprod

/-- Smoothness of the horizontal lift `coneHorizLift X` for any smooth vector field `X` on `M`. -/
theorem contMDiff_coneHorizLift {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% (coneHorizLift (I := I) X)) := by
  have hprod : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (T% (prodVectorField (I := 𝓘(ℝ)) (J := I) (0 : Π r : PosReal, TangentSpace 𝓘(ℝ) r) X)) :=
    contMDiff_prodVectorField (I := 𝓘(ℝ)) (J := I)
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))) hX
  have hpull : VectorField.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M)
      (prodVectorField (I := 𝓘(ℝ)) (J := I) (0 : Π r : PosReal, TangentSpace 𝓘(ℝ) r) X) =
      coneHorizLift X := by
    rw [mpullback_prodVectorField_coneToProd]; funext p; simp [coneHorizLift_def]
  rw [← hpull]
  exact (isLocalRiemannianIsometry_coneToProd (I := I) (M := M)).contMDiff_mpullback hprod

/-! ### Section 2: Levi-Civita Connection and Curvature Tensor of `C(M)` -/

/-- General Levi-Civita connection formula on `C(M)` for horizontal lifts in any direction `v`. -/
theorem coneTangentEquiv_leviCivitaConnection_coneHorizLift
    (p : RiemannianCone I M) {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) (coneBase p))
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p
        (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) (coneHorizLift Y) p v) =
      (-((coneRadius p : ℝ) * inner ℝ (coneTangentEquiv p v).2 (Y (coneBase p))),
        leviCivitaConnection I M Y (coneBase p) (coneTangentEquiv p v).2 +
          ((coneTangentEquiv p v).1 / (coneRadius p : ℝ)) • Y (coneBase p)) := by
  let Zprod := prodVectorField (I := 𝓘(ℝ)) (J := I) (fun r : PosReal ↦ (0 : TangentSpace 𝓘(ℝ) r)) Y
  have hZpull : VectorField.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M) Zprod = coneHorizLift Y := by
    rw [mpullback_prodVectorField_coneToProd]; funext q; simp [coneHorizLift_def]
  have hlc := (isLocalRiemannianIsometry_coneToProd (I := I)
    (M := M)).mfderiv_leviCivitaConnection_mpullback (x := p)
    (mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := I)
      (mdifferentiableAt_zeroSection ℝ (TangentSpace 𝓘(ℝ))) hY) v
  rw [hZpull] at hlc
  have hw := (isWarpedProduct_coneMetric (I := I)
    (M := M)).tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (contMDiff_coneWarp.mdifferentiableAt (by simp))
    (mdifferentiableAt_zeroSection ℝ (TangentSpace 𝓘(ℝ))) hY
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)
  rw [← hlc] at hw
  have h0lc : leviCivitaConnection 𝓘(ℝ) PosReal (fun _ : PosReal ↦ (0 : TangentSpace 𝓘(ℝ) _))
      p.ofWithMetric.1 (tangentSpaceProdEquiv p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).1 = 0 :=
    congrArg (fun f : TangentSpace 𝓘(ℝ) p.ofWithMetric.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.ofWithMetric.1 ↦
      f (tangentSpaceProdEquiv p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).1)
      ((leviCivitaConnection 𝓘(ℝ) PosReal).isCovariantDerivativeOnUniv.zero
        (x := p.ofWithMetric.1) (Set.mem_univ _))
  ext
  · rw [coneTangentEquiv_fst, hw, h0lc, zero_sub, map_neg, map_smul, mgradient_coneWarp,
      posRealTangentEquiv_posRealUnitVec, smul_eq_mul, mul_one, coneWarp_def, coneTangentEquiv_snd]
  · rw [coneTangentEquiv_snd, hw, mvfderiv_coneWarp_apply, mvfderiv_coneWarp_apply, map_zero,
      zero_div, zero_smul, add_zero, coneWarp_def, coneTangentEquiv_fst, coneTangentEquiv_snd]

/-- General Levi-Civita connection of `coneRadialField` in an arbitrary direction `v`. -/
theorem coneTangentEquiv_leviCivitaConnection_coneRadialField (p : RiemannianCone I M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p
        (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) coneRadialField p v) =
      (0, (coneRadius p : ℝ)⁻¹ • (coneTangentEquiv p v).2) := by
  let Rprod := prodVectorField (I := 𝓘(ℝ)) (J := I) posRealUnitVec (0 : Π x : M, TangentSpace I x)
  have hRpull : VectorField.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (WithMetric.ofWithMetric : RiemannianCone I M → PosReal × M) Rprod = coneRadialField := by
    rw [mpullback_prodVectorField_coneToProd]; funext q; simp [coneRadialField_def]
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) (coneBase p) :=
    (contMDiff_zeroSection ℝ (TangentSpace I) (n := ∞)).mdifferentiableAt (by simp)
  have hlc := (isLocalRiemannianIsometry_coneToProd (I := I)
    (M := M)).mfderiv_leviCivitaConnection_mpullback (x := p)
    (mdifferentiableAt_prodVectorField (I := 𝓘(ℝ)) (J := I)
      (contMDiff_posRealUnitVec.mdifferentiableAt (by simp)) h0M) v
  rw [hRpull] at hlc
  have hw := (isWarpedProduct_coneMetric (I := I)
    (M := M)).tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
    (contMDiff_coneWarp.mdifferentiableAt (by simp))
    (contMDiff_posRealUnitVec.mdifferentiableAt (by simp))
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)
  rw [← hlc] at hw
  ext
  · rw [coneTangentEquiv_fst, hw, leviCivitaConnection_posRealUnitVec, map_zero]
  · rw [coneTangentEquiv_snd, hw, mvfderiv_coneWarp_apply, posRealTangentEquiv_posRealUnitVec,
      coneWarp_def, one_div, coneTangentEquiv_snd]

/-- **Cone Levi-Civita connection (radial–radial)**: `∇^{C(M)}_{∂/∂r} (∂/∂r) = 0`. -/
theorem cone_leviCivitaConnection_radial_radial (p : RiemannianCone I M) :
    leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) coneRadialField p
        (coneRadialField p) = 0 := by
  apply (coneTangentEquiv p).injective
  rw [coneTangentEquiv_leviCivitaConnection_coneRadialField]; simp

/-- **Cone Levi-Civita connection (horiz–radial)**:
`∇^{C(M)}_{coneHorizLift X} (∂/∂r) = (r : ℝ)⁻¹ • coneHorizLift X`. -/
theorem cone_leviCivitaConnection_horiz_radial (X : Π x : M, TangentSpace I x)
    (p : RiemannianCone I M) :
    leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) coneRadialField p
        (coneHorizLift X p) = (coneRadius p : ℝ)⁻¹ • coneHorizLift X p := by
  apply (coneTangentEquiv p).injective
  rw [coneTangentEquiv_leviCivitaConnection_coneRadialField]; simp

/-- **Cone Levi-Civita connection (radial–horiz)**:
`∇^{C(M)}_{∂/∂r} (coneHorizLift X) = (r : ℝ)⁻¹ • coneHorizLift X`. -/
theorem cone_leviCivitaConnection_radial_horiz (p : RiemannianCone I M)
    {X : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) (coneBase p)) :
    leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) (coneHorizLift X) p
        (coneRadialField p) = (coneRadius p : ℝ)⁻¹ • coneHorizLift X p := by
  apply (coneTangentEquiv p).injective
  rw [coneTangentEquiv_leviCivitaConnection_coneHorizLift p hX (coneRadialField p)]; simp [one_div]

/-- **Cone Levi-Civita connection (horiz–horiz)**:
`∇^{C(M)}_{coneHorizLift X} (coneHorizLift Y) = coneHorizLift (∇^M_X Y) - (r * ⟪X, Y⟫) • ∂/∂r`. -/
theorem cone_leviCivitaConnection_horiz_horiz (p : RiemannianCone I M)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) (coneBase p)) :
    leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M) (coneHorizLift Y) p
        (coneHorizLift X p) =
      coneHorizLift (fun x ↦ leviCivitaConnection I M Y x (X x)) p -
        ((coneRadius p : ℝ) * inner ℝ (X (coneBase p)) (Y (coneBase p))) • coneRadialField p := by
  apply (coneTangentEquiv p).injective
  rw [coneTangentEquiv_leviCivitaConnection_coneHorizLift p hY (coneHorizLift X p)]; simp

section Curvature

variable [T2Space M]

/-- **Full curvature tensor formula for `C(M)`**: radial components drop out completely, and the
horizontal component is `R^M(u, v) w - (⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
theorem cone_curvatureTensor_eq (p : RiemannianCone I M)
    (v₁ v₂ v₃ : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p
        ((leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p v₁ v₂ v₃) =
      (0, (leviCivitaConnection I M).curvatureTensor (coneBase p)
            (coneTangentEquiv p v₁).2 (coneTangentEquiv p v₂).2 (coneTangentEquiv p v₃).2 -
        (inner ℝ (coneTangentEquiv p v₂).2 (coneTangentEquiv p v₃).2 • (coneTangentEquiv p v₁).2 -
          inner ℝ (coneTangentEquiv p v₁).2 (coneTangentEquiv p v₃).2 •
            (coneTangentEquiv p v₂).2)) := by
  have hwarp := isWarpedProduct_coneMetric (I := I) (M := M)
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p.ofWithMetric
  let u := (coneTangentEquiv p v₁).2; let v := (coneTangentEquiv p v₂).2
  let w := (coneTangentEquiv p v₃).2
  let a' := (posRealTangentEquiv p.ofWithMetric.1).symm (coneTangentEquiv p v₁).1
  let b' := (posRealTangentEquiv p.ofWithMetric.1).symm (coneTangentEquiv p v₂).1
  let c' := (posRealTangentEquiv p.ofWithMetric.1).symm (coneTangentEquiv p v₃).1
  let Rprod := (leviCivitaConnection (𝓘(ℝ).prod I) (PosReal × M)).curvatureTensor p.ofWithMetric
  have hnat := (isLocalRiemannianIsometry_coneToProd (I := I) (M := M)).mfderiv_curvatureTensor p
    ((coneTangentEquiv p).symm ((coneTangentEquiv p v₁).1, (coneTangentEquiv p v₁).2))
    ((coneTangentEquiv p).symm ((coneTangentEquiv p v₂).1, (coneTangentEquiv p v₂).2))
    ((coneTangentEquiv p).symm ((coneTangentEquiv p v₃).1, (coneTangentEquiv p v₃).2))
  rw [coneTangentEquiv_symm_ofWithMetric, coneTangentEquiv_symm_ofWithMetric,
    coneTangentEquiv_symm_ofWithMetric] at hnat
  simp only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at hnat
  have hsplit (t : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) (x : TangentSpace I p.ofWithMetric.2) :
      e.symm (t, x) = e.symm (t, 0) + e.symm (0, x) := by rw [← map_add]; simp
  have hR_hhh : Rprod (e.symm (a', 0)) (e.symm (b', 0)) (e.symm (c', 0)) = 0 := by
    apply e.injective
    rw [hwarp.tangentSpaceProdEquiv_curvatureTensor_horizontal
        (contMDiff_coneWarp.mdifferentiable (by simp)) p.ofWithMetric a' b' c',
      (leviCivitaConnection 𝓘(ℝ) PosReal).curvatureTensor_eq_zero_of_finrank_le_one p.ofWithMetric.1
        (by rw [TauCeti.finrank_tangentSpace, Module.finrank_self])]; simp
  have hR_hhv : Rprod (e.symm (a', 0)) (e.symm (b', 0)) (e.symm (0, w)) = 0 := by
    simp only [Rprod, e, tangentSpaceProdEquiv_symm_apply]
    convert hwarp.curvatureTensor_horizontal_horizontal_vertical
      (contMDiff_coneWarp.of_le (by simp)) p.ofWithMetric (coneWarp_ne_zero p.ofWithMetric.1)
      a' b' w using 1; rfl
  have hR_vvh (x y : TangentSpace I p.ofWithMetric.2) (t : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) :
      Rprod (e.symm (0, x)) (e.symm (0, y)) (e.symm (t, 0)) = 0 := by
    simp only [Rprod, e, tangentSpaceProdEquiv_symm_apply]
    convert hwarp.curvatureTensor_vertical_vertical_horizontal
      (contMDiff_coneWarp.of_le (by simp)) p.ofWithMetric (coneWarp_ne_zero p.ofWithMetric.1)
      x y t using 1; rfl
  have hR_hvh (t₁ t₂ : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) (x : TangentSpace I p.ofWithMetric.2) :
      Rprod (e.symm (t₁, 0)) (e.symm (0, x)) (e.symm (t₂, 0)) = 0 := by
    apply e.injective
    rw [hwarp.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal
        contMDiff_coneWarp p.ofWithMetric t₁ t₂ x, hessian_coneWarp]; simp
  have hR_vhh (t₁ t₂ : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) (x : TangentSpace I p.ofWithMetric.2) :
      Rprod (e.symm (0, x)) (e.symm (t₁, 0)) (e.symm (t₂, 0)) = 0 := by
    rw [(leviCivitaConnection (𝓘(ℝ).prod I) (PosReal × M)).curvatureTensor_antisymm,
      LinearMap.neg_apply, hR_hvh, neg_zero]
  have hR_hvv (t : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) (x y : TangentSpace I p.ofWithMetric.2) :
      Rprod (e.symm (t, 0)) (e.symm (0, x)) (e.symm (0, y)) = 0 := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [show z = e.symm ((e z).1, 0) + e.symm (0, (e z).2) by rw [← map_add]; simp,
      inner_add_right, inner_zero_left]
    have h1 := hwarp.inner_curvatureTensor_horizontal_vertical_vertical_horizontal
      contMDiff_coneWarp p.ofWithMetric t (e z).1 x y
    rw [hessian_coneWarp] at h1
    have h2 : inner ℝ (Rprod (e.symm (t, 0)) (e.symm (0, x)) (e.symm (0, y)))
        (e.symm (0, (e z).2)) = 0 := by
      rw [(isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod I)).inner_curvatureTensor_swap_pairs
          (torsion_leviCivitaConnection_eq_zero (𝓘(ℝ).prod I)) p.ofWithMetric, real_inner_comm,
        hR_vvh y (e z).2 t, inner_zero_right]
    rw [h1, h2]; ring
  have hR_vhv (t : TangentSpace 𝓘(ℝ) p.ofWithMetric.1) (x y : TangentSpace I p.ofWithMetric.2) :
      Rprod (e.symm (0, x)) (e.symm (t, 0)) (e.symm (0, y)) = 0 := by
    rw [(leviCivitaConnection (𝓘(ℝ).prod I) (PosReal × M)).curvatureTensor_antisymm,
      LinearMap.neg_apply, hR_hvv, neg_zero]
  have hR_vvv : e (Rprod (e.symm (0, u)) (e.symm (0, v)) (e.symm (0, w))) =
      (0, (leviCivitaConnection I M).curvatureTensor p.ofWithMetric.2 u v w -
        (inner ℝ v w • u - inner ℝ u w • v)) := by
    have hv := hwarp.tangentSpaceProdEquiv_curvatureTensor_vertical contMDiff_coneWarp
      p.ofWithMetric u v w
    rwa [norm_sq_mgradient_coneWarp, one_smul] at hv
  have htotal : e (Rprod (e.symm (a', u)) (e.symm (b', v)) (e.symm (c', w))) =
      (0, (leviCivitaConnection I M).curvatureTensor p.ofWithMetric.2 u v w -
        (inner ℝ v w • u - inner ℝ u w • v)) := by
    rw [hsplit a' u, hsplit b' v, hsplit c' w]
    simpa only [map_add, LinearMap.add_apply, hR_hhh, hR_hhv, hR_hvh, hR_hvv, hR_vhh, hR_vhv,
      hR_vvh, add_zero, zero_add] using hR_vvv
  ext
  · rw [coneTangentEquiv_fst, hnat]
    change posRealTangentEquiv p.ofWithMetric.1
      (e (Rprod (e.symm (a', u)) (e.symm (b', v)) (e.symm (c', w)))).1 = 0
    rw [htotal]; simp
  · rw [coneTangentEquiv_snd, hnat]
    change (e (Rprod (e.symm (a', u)) (e.symm (b', v)) (e.symm (c', w)))).2 = _; rw [htotal]

/-- Radial curvature vanishes in the first slot: `R^{C(M)}(∂/∂r, v) w = 0`. -/
@[simp] theorem cone_curvatureTensor_radial_left (p : RiemannianCone I M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        (coneRadialField p) v w = 0 := by
  apply (coneTangentEquiv p).injective; rw [cone_curvatureTensor_eq]; simp

/-- Radial curvature vanishes in the second slot: `R^{C(M)}(v, ∂/∂r) w = 0`. -/
@[simp] theorem cone_curvatureTensor_radial_right (p : RiemannianCone I M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        v (coneRadialField p) w = 0 := by
  apply (coneTangentEquiv p).injective; rw [cone_curvatureTensor_eq]; simp

/-- Radial curvature vanishes in the third slot: `R^{C(M)}(v, w) (∂/∂r) = 0`. -/
@[simp] theorem cone_curvatureTensor_radial_third (p : RiemannianCone I M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        v w (coneRadialField p) = 0 := by
  apply (coneTangentEquiv p).injective; rw [cone_curvatureTensor_eq]; simp

/-- Horizontal curvature formula on `C(M)`:
`R^{C(M)}(X, Y) Z = coneHorizLift (R^M(X, Y) Z - ⟪Y, Z⟫ X + ⟪X, Z⟫ Y)`. -/
theorem cone_curvatureTensor_horiz (X Y Z : Π x : M, TangentSpace I x) (p : RiemannianCone I M) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        (coneHorizLift X p) (coneHorizLift Y p) (coneHorizLift Z p) =
      coneHorizLift (fun x ↦ (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x) -
        inner ℝ (Y x) (Z x) • X x + inner ℝ (X x) (Z x) • Y x) p := by
  apply (coneTangentEquiv p).injective; rw [cone_curvatureTensor_eq]
  simp only [coneTangentEquiv_coneHorizLift, Prod.mk.injEq, true_and]; abel

end Curvature
end ConeProdMetricHelpers
end ConeCarrier

/-! ### Section 3: Cone Maps and Isometric Immersions -/

section ConeMapSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The induced cone map `C(φ) : C(M) → C(N)`, sending `(r, x)` to `(r, φ x)`. -/
abbrev coneMap (φ : M → N) (p : RiemannianCone I M) : RiemannianCone J N :=
  coneMk (coneRadius p) (φ (coneBase p))

theorem coneMap_def (φ : M → N) (p : RiemannianCone I M) :
    coneMap (I := I) (J := J) φ p = coneMk (coneRadius p) (φ (coneBase p)) := rfl

@[simp] theorem coneRadius_coneMap (φ : M → N) (p : RiemannianCone I M) :
    coneRadius (coneMap (I := I) (J := J) φ p) = coneRadius p := rfl

@[simp] theorem coneBase_coneMap (φ : M → N) (p : RiemannianCone I M) :
    coneBase (coneMap (I := I) (J := J) φ p) = φ (coneBase p) := rfl

/-- Smoothness of `coneMap φ` from smoothness of `φ`. -/
theorem contMDiff_coneMap {r : ℕ∞ω} {φ : M → N} (hφ : ContMDiff I J r φ) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) r (coneMap (I := I) (J := J) φ) :=
  WithMetric.contMDiff_toWithMetric.comp
    ((contMDiff_id.prodMap hφ).comp WithMetric.contMDiff_ofWithMetric)

/-- Smoothness of `φ` from smoothness of `coneMap φ`. -/
theorem contMDiff_of_contMDiff_coneMap {r : ℕ∞ω} {φ : M → N}
    (hφ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) r (coneMap (I := I) (J := J) φ)) :
    ContMDiff I J r φ := by
  let r₀ : PosReal := ⟨1, zero_lt_one⟩
  change ContMDiff I J r (Prod.snd ∘ WithMetric.ofWithMetric ∘ coneMap (I := I) (J := J) φ ∘
    WithMetric.toWithMetric (coneMetric I M) ∘ fun x : M ↦ (r₀, x))
  exact contMDiff_snd.comp (WithMetric.contMDiff_ofWithMetric.comp
    (hφ.comp (WithMetric.contMDiff_toWithMetric.comp (contMDiff_const.prodMk contMDiff_id))))

/-- Differential of `coneMap φ` in cone tangent coordinates: `d(C(φ)) (t, u) = (t, dφ u)`. -/
theorem coneTangentEquiv_mfderiv_coneMap {φ : M → N} {p : RiemannianCone I M}
    (hφ : MDifferentiableAt I J φ (coneBase p)) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv (coneMap (I := I) (J := J) φ p)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p v) =
      ((coneTangentEquiv p v).1, mfderiv I J φ (coneBase p) (coneTangentEquiv p v).2) := by
  have hpm : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (Prod.map (id : PosReal → PosReal) φ)
      p.ofWithMetric := mdifferentiableAt_id.prodMap hφ
  have hof := (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
  have hof' :=
    (WithMetric.hasMFDerivAt_ofWithMetric (coneMap (I := I) (J := J) φ p)).mdifferentiableAt
  have hcm : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p :=
    (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt.comp p (hpm.comp p hof)
  have hmf : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) WithMetric.ofWithMetric
        (coneMap (I := I) (J := J) φ p)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p v) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (Prod.map (id : PosReal → PosReal) φ) p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v) := by
    rw [← mfderiv_comp_apply p hof' hcm,
      show WithMetric.ofWithMetric ∘ coneMap (I := I) (J := J) φ =
        Prod.map (id : PosReal → PosReal) φ ∘ WithMetric.ofWithMetric from rfl,
      mfderiv_comp_apply p hpm hof]
  have hpm_apply := mfderiv_prodMap_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (J := I) (J' := J)
    (p := p.ofWithMetric) mdifferentiableAt_id hφ
    (tangentSpaceProdEquiv p.ofWithMetric
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v))
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id, ContinuousLinearMap.id_apply] at hpm_apply
  have hts : tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) (coneMap (I := I) (J := J) φ p).ofWithMetric
      (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) WithMetric.ofWithMetric (coneMap (I := I) (J := J) φ p)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p v)) =
      ((tangentSpaceProdEquiv p.ofWithMetric
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).1,
        mfderiv I J φ p.ofWithMetric.2
          (tangentSpaceProdEquiv p.ofWithMetric
            (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) WithMetric.ofWithMetric p v)).2) := by
    rw [hmf, hpm_apply]
    exact (tangentSpaceProdEquiv (id p.ofWithMetric.1, φ p.ofWithMetric.2)).apply_symm_apply _
  ext
  · rw [coneTangentEquiv_fst, hts, coneTangentEquiv_fst]
  · rw [coneTangentEquiv_snd, hts, coneTangentEquiv_snd]

/-- `coneMap φ` is a smooth immersion iff `φ` is a smooth immersion (for boundaryless
finite-dimensional targets and regularity `1 ≤ r ≤ ∞`). -/
theorem isImmersion_coneMap_iff [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
    {r : ℕ∞ω} (hr : 1 ≤ r) (hr' : r ≤ ∞) {φ : M → N} :
    IsImmersion (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) r (coneMap (I := I) (J := J) φ) ↔
      IsImmersion I J r φ := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have : IsManifold I r M := .of_le hr'; have : IsManifold J r N := .of_le hr'
  have : IsManifold (𝓘(ℝ).prod I) r (RiemannianCone I M) := .of_le hr'
  have : IsManifold (𝓘(ℝ).prod J) r (RiemannianCone J N) := .of_le hr'
  constructor
  · intro himm
    have hcmd : ContMDiff I J r φ := contMDiff_of_contMDiff_coneMap himm.contMDiff
    refine hcmd.isImmersion_of_injective_mfderiv hr fun x u v huv ↦ ?_
    let p : RiemannianCone I M := coneMk ⟨1, zero_lt_one⟩ x
    have heq : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p
        ((coneTangentEquiv p).symm (0, u)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (coneMap (I := I) (J := J) φ) p
        ((coneTangentEquiv p).symm (0, v)) := by
      apply (coneTangentEquiv (coneMap (I := I) (J := J) φ p)).injective
      rw [coneTangentEquiv_mfderiv_coneMap (hcmd.mdifferentiableAt hr0),
        coneTangentEquiv_mfderiv_coneMap (hcmd.mdifferentiableAt hr0),
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext rfl huv
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (fun z ↦ (coneTangentEquiv p z).2) (himm.mfderiv_injective hr0 p heq)
  · intro himm
    refine (contMDiff_coneMap (I := I) (J := J)
      himm.contMDiff).isImmersion_of_injective_mfderiv hr fun p u v huv ↦ ?_
    have hdiff := himm.contMDiff.mdifferentiableAt hr0 (x := coneBase p)
    have h1 := congrArg (coneTangentEquiv (coneMap (I := I) (J := J) φ p)) huv
    rw [coneTangentEquiv_mfderiv_coneMap hdiff, coneTangentEquiv_mfderiv_coneMap hdiff] at h1
    exact (coneTangentEquiv p).injective (Prod.ext (Prod.mk.inj h1).1
      (himm.mfderiv_injective hr0 (coneBase p) (Prod.mk.inj h1).2))

/-- **Cone isometric immersion equivalence**: `coneMap φ : C(M) → C(N)` is a `C^r` (`1 ≤ r ≤ ∞`)
isometric immersion if and only if `φ : M → N` is a `C^r` isometric immersion. -/
theorem isIsometricImmersion_coneMap_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [I.Boundaryless] [J.Boundaryless] {r : ℕ∞ω} (hr : 1 ≤ r) (hr' : r ≤ ∞) {φ : M → N} :
    IsIsometricImmersion (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) r (coneMap (I := I) (J := J) φ) ↔
      IsIsometricImmersion I J r φ := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [isIsometricImmersion_iff, isIsometricImmersion_iff, isImmersion_coneMap_iff hr hr']
  refine ⟨fun ⟨himm, hinner⟩ ↦ ⟨himm, fun x u v ↦ ?_⟩, fun ⟨himm, hinner⟩ ↦ ⟨himm, fun p u v ↦ ?_⟩⟩
  · let p : RiemannianCone I M := coneMk ⟨1, zero_lt_one⟩ x
    have h := hinner p ((coneTangentEquiv p).symm (0, u)) ((coneTangentEquiv p).symm (0, v))
    rw [inner_cone_eq, inner_cone_eq,
      coneTangentEquiv_mfderiv_coneMap (himm.contMDiff.mdifferentiableAt hr0),
      coneTangentEquiv_mfderiv_coneMap (himm.contMDiff.mdifferentiableAt hr0),
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    have h' : (0 : ℝ) * 0 + (1 : ℝ) ^ 2 * inner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) =
        0 * 0 + 1 ^ 2 * inner ℝ u v := h
    linarith
  · have hdiff := himm.contMDiff.mdifferentiableAt hr0 (x := coneBase p)
    rw [inner_cone_eq, inner_cone_eq, coneTangentEquiv_mfderiv_coneMap hdiff,
      coneTangentEquiv_mfderiv_coneMap hdiff]
    dsimp only; rw [hinner (coneBase p)]

end ConeMapSection

/-! ### Section 4: Kähler Cone Structure on `C(N)` -/

section KahlerConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]

namespace AlmostContactMetricStructure

private theorem contMDiff_coneRadius_val :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : RiemannianCone I N ↦ (coneRadius p : ℝ)) :=
  contMDiff_coneWarp.comp (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)

private theorem contMDiff_coneRadius_inv :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : RiemannianCone I N ↦ (coneRadius p : ℝ)⁻¹) :=
  fun p ↦ (contDiffAt_inv ℝ (coneWarp_ne_zero (coneRadius p))).contMDiffAt.comp p
    (contMDiff_coneRadius_val p)

private theorem mvfderiv_coneRadius_val (p : RiemannianCone I N)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q : RiemannianCone I N ↦ (coneRadius q : ℝ)) p v =
      (coneTangentEquiv p v).1 := by
  change mvfderiv (𝓘(ℝ).prod I) ((coneWarp ∘ Prod.fst) ∘ WithMetric.ofWithMetric) p v = _
  rw [mvfderiv_comp_apply p ((contMDiff_coneWarp.comp contMDiff_fst).mdifferentiableAt (by simp))
      (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt,
    TauCeti.mvfderiv_comp_fst_apply, coneTangentEquiv_fst, tangentSpaceProdEquiv_apply]
  exact mvfderiv_coneWarp_apply _ _

private theorem mvfderiv_coneRadius_inv (p : RiemannianCone I N)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q : RiemannianCone I N ↦ (coneRadius q : ℝ)⁻¹) p v =
      -((coneTangentEquiv p v).1 / (coneRadius p : ℝ) ^ 2) := by
  have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun q : RiemannianCone I N ↦
      (coneRadius q : ℝ)) (φ := Inv.inv) (differentiableAt_inv hr)
    (contMDiff_coneRadius_val.mdifferentiableAt (by simp)) v
  change mvfderiv (𝓘(ℝ).prod I) (Inv.inv ∘ fun q : RiemannianCone I N ↦ (coneRadius q : ℝ)) p v = _
  rw [h, mvfderiv_coneRadius_val, (hasDerivAt_inv hr).hasFDerivAt.fderiv]
  simp [div_eq_mul_inv, mul_comm]

private theorem mvfderiv_comp_coneBase (g : N → ℝ) (p : RiemannianCone I N)
    (hg : MDifferentiableAt I 𝓘(ℝ) g (coneBase p)) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q : RiemannianCone I N ↦ g (coneBase q)) p v =
      mvfderiv I g (coneBase p) (coneTangentEquiv p v).2 := by
  change mvfderiv (𝓘(ℝ).prod I) ((g ∘ Prod.snd) ∘ WithMetric.ofWithMetric) p v = _
  rw [mvfderiv_comp_apply p (hg.comp p.ofWithMetric mdifferentiableAt_snd)
      (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt,
    TauCeti.mvfderiv_comp_snd_apply, coneTangentEquiv_snd, tangentSpaceProdEquiv_apply]

variable [FiniteDimensional ℝ E]

/-- Pointwise linear endomorphism `I_{(r, y)}(t, u) = (r * η_y(u), φ_y(u) - (t / r) • ξ_y)` on
`T_{(r, y)} C(N)`. With `∇_u ξ = -φ u`, this sign satisfies `I(∂/∂r) = -r⁻¹ ξ`,
`I(X) = φ X + r η(X) ∂/∂r`, and `I.IsKahlerStructure ↔ S.IsSasakian`. -/
private def coneComplexLinearMap (S : AlmostContactMetricStructure I N) (p : RiemannianCone I N) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p :=
  (coneTangentEquiv p).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.prod
      (((coneRadius p : ℝ) • (S.η (coneBase p)).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ ℝ (TangentSpace I (coneBase p))))
      (((S.φ (coneBase p)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ ℝ (TangentSpace I (coneBase p)))) -
        ((ContinuousLinearMap.fst ℝ ℝ (TangentSpace I (coneBase p))).smulRight
          ((coneRadius p : ℝ)⁻¹ • S.ξ (coneBase p))))) |>.comp
    (coneTangentEquiv p).toContinuousLinearMap

private theorem coneTangentEquiv_coneComplexLinearMap (S : AlmostContactMetricStructure I N)
    (p : RiemannianCone I N) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p (S.coneComplexLinearMap p v) =
      ((coneRadius p : ℝ) * S.η (coneBase p) (coneTangentEquiv p v).2,
        S.φ (coneBase p) (coneTangentEquiv p v).2 -
          ((coneTangentEquiv p v).1 / (coneRadius p : ℝ)) • S.ξ (coneBase p)) := by
  rw [coneComplexLinearMap]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    smul_eq_mul, smul_smul, div_eq_mul_inv]

variable [T2Space N]

private theorem contMDiff_coneComplexLinearMap (S : AlmostContactMetricStructure I N) :
    ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E))) ∞
      (fun p : RiemannianCone I N ↦
        TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E)) p (S.coneComplexLinearMap p)) := by
  have hφCLM := (TauCeti.Manifold.contMDiff_hom_iff (I := I)
    (fun y : N ↦ (S.φ y).toContinuousLinearMap)).mpr fun X hX ↦ S.contMDiff_φ_apply hX
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ).prod I) S.coneComplexLinearMap).mpr
    fun V hV ↦ ?_
  have hbase : ContMDiff (𝓘(ℝ).prod I) I ∞ (coneBase (I := I) (M := N)) :=
    contMDiff_snd.comp WithMetric.contMDiff_ofWithMetric
  have hrad : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : RiemannianCone I N ↦ (coneTangentEquiv p (V p)).1) := by
    rw [show (fun p : RiemannianCone I N ↦ (coneTangentEquiv p (V p)).1) =
        fun p ↦ inner ℝ (V p) (coneRadialField p) from funext fun p ↦ by
      rw [inner_cone_eq, coneTangentEquiv_coneRadialField]; simp]
    exact ContMDiff.inner_bundle hV contMDiff_coneRadialField
  have hηV : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : RiemannianCone I N ↦
      (coneRadius p : ℝ) * S.η (coneBase p) (coneTangentEquiv p (V p)).2) := by
    rw [show (fun p : RiemannianCone I N ↦
        (coneRadius p : ℝ) * S.η (coneBase p) (coneTangentEquiv p (V p)).2) =
        fun p ↦ (coneRadius p : ℝ)⁻¹ * inner ℝ (V p) (coneHorizLift S.ξ p) from funext fun p ↦ by
      have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
      rw [inner_cone_eq, coneTangentEquiv_coneHorizLift]
      simp only [mul_zero, zero_add, S.inner_ξ_right]; field_simp]
    exact contMDiff_coneRadius_inv.mul
      (ContMDiff.inner_bundle hV (contMDiff_coneHorizLift S.contMDiff_ξ))
  have hV2 : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞ (fun p : RiemannianCone I N ↦
      TotalSpace.mk' E (coneBase p) (coneTangentEquiv p (V p)).2) := by
    refine ((hbase.contMDiff_tangentMap (by simp)).comp hV).congr fun p ↦ TotalSpace.ext rfl
      (heq_of_eq ?_)
    change (coneTangentEquiv p (V p)).2 =
      mfderiv (𝓘(ℝ).prod I) I (Prod.snd ∘ WithMetric.ofWithMetric) p (V p)
    rw [mfderiv_comp_apply p mdifferentiableAt_snd
        (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt,
      mfderiv_snd, coneTangentEquiv_snd, tangentSpaceProdEquiv_apply]; rfl
  have hφV2 := (hφCLM.comp hbase).clm_bundle_apply hV2
  have hzeroR : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ).tangent ∞ (fun p : RiemannianCone I N ↦
      TotalSpace.mk' ℝ (coneRadius p) (0 : TangentSpace 𝓘(ℝ) (coneRadius p))) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).comp
      (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)
  have hlift : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (fun p : RiemannianCone I N ↦
      TotalSpace.mk' (ℝ × E) p
        ((coneTangentEquiv p).symm (0, S.φ (coneBase p) (coneTangentEquiv p (V p)).2))) := by
    have hcomp := ((WithMetric.contMDiff_toWithMetric (g := coneMetric I N)
      (k := ∞)).contMDiff_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := PosReal)
        (I' := I) (M' := N)).comp (hzeroR.prodMk hφV2))
    refine hcomp.congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    rw [← WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric p ((coneTangentEquiv p).symm _),
      coneTangentEquiv_symm_ofWithMetric, map_zero, tangentSpaceProdEquiv_symm_apply]
    rfl
  refine ((hηV.smul_section contMDiff_coneRadialField).add_section
    (hlift.sub_section ((hrad.mul contMDiff_coneRadius_inv).smul_section
      (contMDiff_coneHorizLift S.contMDiff_ξ)))).congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  apply (coneTangentEquiv p).injective
  rw [S.coneTangentEquiv_coneComplexLinearMap]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Pi.mul_apply, map_add, map_sub, map_smul,
    coneTangentEquiv_coneRadialField, coneTangentEquiv_coneHorizLift,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add, sub_zero, mul_zero, div_eq_mul_inv]; rfl

/-- The **cone almost complex structure** `I` on the Riemannian cone `C(N)` of an almost contact
metric manifold `(N, S)`, given in `T_{(r, y)} C(N) ≃ ℝ × T_y N` by
`I_{(r, y)}(t, u) = (r * η_y(u), φ_y(u) - (t / r) • ξ_y)`. -/
def coneComplexStructure (S : AlmostContactMetricStructure I N) :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (RiemannianCone I N) where
  toEndomorphism := ⟨S.coneComplexLinearMap, S.contMDiff_coneComplexLinearMap⟩
  square_neg p := by
    ext v; have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
    apply (coneTangentEquiv p).injective
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
    change coneTangentEquiv p (S.coneComplexLinearMap p (S.coneComplexLinearMap p v)) = _
    rw [S.coneTangentEquiv_coneComplexLinearMap, S.coneTangentEquiv_coneComplexLinearMap]
    ext
    · simp only [map_sub, map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, zero_sub, Prod.fst_neg]
      field_simp
    · simp only [map_sub, map_smul, S.φ_apply_φ, S.φ_ξ, smul_zero, sub_zero, Prod.snd_neg]
      rw [mul_div_cancel_left₀ _ hr]; abel

/-- Cone-coordinate formula for `S.coneComplexStructure`. -/
@[simp] theorem coneTangentEquiv_coneComplexStructure_apply (S : AlmostContactMetricStructure I N)
    (p : RiemannianCone I N) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p (S.coneComplexStructure p v) =
      ((coneRadius p : ℝ) * S.η (coneBase p) (coneTangentEquiv p v).2,
        S.φ (coneBase p) (coneTangentEquiv p v).2 -
          ((coneTangentEquiv p v).1 / (coneRadius p : ℝ)) • S.ξ (coneBase p)) :=
  S.coneTangentEquiv_coneComplexLinearMap p v

/-- Action of `S.coneComplexStructure` on the radial field: `I(∂/∂r) = -r⁻¹ • coneHorizLift ξ`. -/
@[simp] theorem coneComplexStructure_coneRadialField (S : AlmostContactMetricStructure I N)
    (p : RiemannianCone I N) :
    S.coneComplexStructure p (coneRadialField p) =
      -((coneRadius p : ℝ)⁻¹ • coneHorizLift S.ξ p) := by
  apply (coneTangentEquiv p).injective; simp [one_div]

/-- Action of `S.coneComplexStructure` on a horizontal lift:
`I(coneHorizLift X) = (r * η(X)) • ∂/∂r + coneHorizLift (φ X)`. -/
theorem coneComplexStructure_coneHorizLift (S : AlmostContactMetricStructure I N)
    (X : Π y : N, TangentSpace I y) (p : RiemannianCone I N) :
    S.coneComplexStructure p (coneHorizLift X p) =
      ((coneRadius p : ℝ) * S.η (coneBase p) (X (coneBase p))) • coneRadialField p +
        coneHorizLift (fun y ↦ S.φ y (X y)) p := by
  apply (coneTangentEquiv p).injective; simp

/-- The cone almost complex structure `S.coneComplexStructure` is Riemannian-Hermitian for the
cone metric `dr² + r² g_N`. -/
theorem isRiemannianHermitian_coneComplexStructure (S : AlmostContactMetricStructure I N) :
    S.coneComplexStructure.IsRiemannianHermitian := fun p v w ↦ by
  have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
  rw [inner_cone_eq, inner_cone_eq, S.coneTangentEquiv_coneComplexStructure_apply,
    S.coneTangentEquiv_coneComplexStructure_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    S.inner_φ_φ', S.inner_ξ_right, S.inner_ξ_left, S.η_φ, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  field_simp; ring

/-- Explicit evaluation of the fundamental two-form `ω_I` of the cone almost complex structure:
`ω_I((t₁, u₁), (t₂, u₂)) = r * (η(u₁) t₂ - η(u₂) t₁) + r² * ⟪φ u₁, u₂⟫`. -/
theorem fundamentalTwoForm_coneComplexStructure_eval₂ (S : AlmostContactMetricStructure I N)
    (p : RiemannianCone I N) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    S.coneComplexStructure.fundamentalTwoForm.eval₂ p v w =
      (coneRadius p : ℝ) *
          (S.η (coneBase p) (coneTangentEquiv p v).2 * (coneTangentEquiv p w).1 -
            S.η (coneBase p) (coneTangentEquiv p w).2 * (coneTangentEquiv p v).1) +
        (coneRadius p : ℝ) ^ 2 *
          inner ℝ (S.φ (coneBase p) (coneTangentEquiv p v).2) (coneTangentEquiv p w).2 := by
  have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
  rw [S.isRiemannianHermitian_coneComplexStructure.fundamentalTwoForm_eval₂_eq,
    inner_cone_eq, S.coneTangentEquiv_coneComplexStructure_apply]
  simp only [inner_sub_left, real_inner_smul_left, S.inner_ξ_left]; field_simp; ring

private theorem coneTangentEquiv_covDeriv_coneComplexStructure_radial
    (S : AlmostContactMetricStructure I N) (p : RiemannianCone I N)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p
        ((leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom
          (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N))
          S.coneComplexStructure.toEndomorphism p v (coneRadialField p)) =
      (0, -((coneRadius p : ℝ)⁻¹ •
        (leviCivitaConnection I N S.ξ (coneBase p) (coneTangentEquiv p v).2 +
          S.φ (coneBase p) (coneTangentEquiv p v).2))) := by
  have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
  have hJm := S.coneComplexStructure.toEndomorphism.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hR := (contMDiff_coneRadialField (I := I) (M := N)).mdifferentiableAt (x := p) (by simp)
  have hhom := (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom_apply
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)) hJm hR v
  have hfun : (fun q ↦ S.coneComplexStructure.toEndomorphism q (coneRadialField q)) =
      (fun q : RiemannianCone I N ↦ -(coneRadius q : ℝ)⁻¹) • coneHorizLift S.ξ := by
    funext q; change S.coneComplexStructure q (coneRadialField q) = _
    rw [S.coneComplexStructure_coneRadialField]; simp [neg_smul]
  have hneg_inv : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun q : RiemannianCone I N ↦ -(coneRadius q : ℝ)⁻¹) p :=
    contMDiff_coneRadius_inv.neg.mdifferentiableAt (by simp)
  have hξlift : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent
      (T% (coneHorizLift (I := I) S.ξ)) p :=
    (contMDiff_coneHorizLift S.contMDiff_ξ).mdifferentiableAt (by simp)
  have hleib_v := congrArg (fun f ↦ f v) ((leviCivitaConnection (𝓘(ℝ).prod I)
    (RiemannianCone I N)).isCovariantDerivativeOnUniv.leibniz hξlift hneg_inv (Set.mem_univ p))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleib_v
  have hder : mvfderiv (𝓘(ℝ).prod I) (fun q : RiemannianCone I N ↦ -(coneRadius q : ℝ)⁻¹) p v =
      (coneTangentEquiv p v).1 / (coneRadius p : ℝ) ^ 2 := by
    change mvfderiv (𝓘(ℝ).prod I) (-(fun q : RiemannianCone I N ↦ (coneRadius q : ℝ)⁻¹)) p v = _
    rw [mvfderiv_neg, neg_apply, mvfderiv_coneRadius_inv, neg_neg]
  rw [hhom, hfun, hleib_v, hder]
  simp only [map_sub, map_add, map_smul, coneTangentEquiv_coneHorizLift,
    coneTangentEquiv_leviCivitaConnection_coneHorizLift p (S.mdifferentiableAt_ξ (coneBase p)) v,
    S.coneTangentEquiv_coneComplexStructure_apply,
    coneTangentEquiv_leviCivitaConnection_coneRadialField p v]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, S.inner_ξ_right,
      zero_div]; field_simp; ring
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_neg, zero_div, zero_smul,
      sub_zero, smul_add, neg_smul]
    have hcoeff : -((coneRadius p : ℝ)⁻¹ •
          (((coneTangentEquiv p v).1 / (coneRadius p : ℝ)) • S.ξ (coneBase p))) +
        ((coneTangentEquiv p v).1 / (coneRadius p : ℝ) ^ 2) • S.ξ (coneBase p) = 0 := by
      rw [smul_smul, ← neg_smul, ← add_smul,
        show -((coneRadius p : ℝ)⁻¹ * ((coneTangentEquiv p v).1 / (coneRadius p : ℝ))) +
            (coneTangentEquiv p v).1 / (coneRadius p : ℝ) ^ 2 = 0 by field_simp; ring, zero_smul]
    linear_combination (norm := abel) hcoeff

private theorem coneTangentEquiv_covDeriv_coneComplexStructure_horiz
    (S : AlmostContactMetricStructure I N) (p : RiemannianCone I N)
    {Y : Π y : N, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    coneTangentEquiv p
        ((leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom
          (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N))
          S.coneComplexStructure.toEndomorphism p v (coneHorizLift Y p)) =
      ((coneRadius p : ℝ) *
          (mvfderiv I (fun y ↦ S.η y (Y y)) (coneBase p) (coneTangentEquiv p v).2 -
            S.η (coneBase p) (leviCivitaConnection I N Y (coneBase p) (coneTangentEquiv p v).2) -
            inner ℝ (coneTangentEquiv p v).2 (S.φ (coneBase p) (Y (coneBase p)))),
        leviCivitaConnection I N (fun y ↦ S.φ y (Y y)) (coneBase p) (coneTangentEquiv p v).2 -
          S.φ (coneBase p) (leviCivitaConnection I N Y (coneBase p) (coneTangentEquiv p v).2) +
          S.η (coneBase p) (Y (coneBase p)) • (coneTangentEquiv p v).2 -
          inner ℝ (coneTangentEquiv p v).2 (Y (coneBase p)) • S.ξ (coneBase p)) := by
  have hr : (coneRadius p : ℝ) ≠ 0 := coneWarp_ne_zero (coneRadius p)
  have hJm := S.coneComplexStructure.toEndomorphism.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hYl := (contMDiff_coneHorizLift hY).mdifferentiableAt (x := p) (by simp)
  have hφYl : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent
      (T% (coneHorizLift (I := I) fun y ↦ S.φ y (Y y))) p :=
    (contMDiff_coneHorizLift (S.contMDiff_φ_apply hY)).mdifferentiableAt (by simp)
  have hR := (contMDiff_coneRadialField (I := I) (M := N)).mdifferentiableAt (x := p) (by simp)
  have hhom := (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom_apply
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)) hJm hYl v
  let g : RiemannianCone I N → ℝ := fun q ↦ (coneRadius q : ℝ) * S.η (coneBase q) (Y (coneBase q))
  have hbase_d : MDifferentiableAt (𝓘(ℝ).prod I) I (coneBase (I := I) (M := N)) p :=
    (contMDiff_snd.comp (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiableAt (by simp)
  have hηcomp : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun q : RiemannianCone I N ↦ S.η (coneBase q) (Y (coneBase q))) p :=
    (S.mdifferentiableAt_η_apply hY (coneBase p)).comp p hbase_d
  have hg : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) g p :=
    (contMDiff_coneRadius_val.mdifferentiableAt (by simp)).mul hηcomp
  have hfun : (fun q ↦ S.coneComplexStructure.toEndomorphism q (coneHorizLift Y q)) =
      g • coneRadialField + coneHorizLift (fun y ↦ S.φ y (Y y)) := by
    funext q; change S.coneComplexStructure q (coneHorizLift Y q) = _
    rw [S.coneComplexStructure_coneHorizLift]; rfl
  have hcov := (leviCivitaConnection (𝓘(ℝ).prod I)
    (RiemannianCone I N)).isCovariantDerivativeOnUniv
  have hadd := congrArg (fun f ↦ f v) (hcov.add (hg.smul_section hR) hφYl (Set.mem_univ p))
  have hleib := congrArg (fun f ↦ f v) (hcov.leibniz hR hg (Set.mem_univ p))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hadd hleib
  have hdg : mvfderiv (𝓘(ℝ).prod I) g p v =
      (coneTangentEquiv p v).1 * S.η (coneBase p) (Y (coneBase p)) +
        (coneRadius p : ℝ) *
          mvfderiv I (fun y ↦ S.η y (Y y)) (coneBase p) (coneTangentEquiv p v).2 := by
    have hmul := congrArg (fun f ↦ f v)
      (mvfderiv_mul (contMDiff_coneRadius_val.mdifferentiableAt (x := p) (by simp)) hηcomp)
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_coneRadius_val,
      mvfderiv_comp_coneBase _ p (S.mdifferentiableAt_η_apply hY _)] at hmul
    exact hmul.trans (by ring)
  rw [hhom, hfun, hadd, hleib, hdg]
  simp only [map_sub, map_add, map_smul, coneTangentEquiv_coneRadialField,
    coneTangentEquiv_leviCivitaConnection_coneRadialField p v,
    coneTangentEquiv_leviCivitaConnection_coneHorizLift p (S.mdifferentiableAt_φ_apply hY _) v,
    S.coneTangentEquiv_coneComplexStructure_apply,
    coneTangentEquiv_leviCivitaConnection_coneHorizLift p (hY.mdifferentiableAt (by simp)) v]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero]
    field_simp; ring
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, smul_smul, g]
    rw [show (coneRadius p : ℝ) * S.η (coneBase p) (Y (coneBase p)) * (coneRadius p : ℝ)⁻¹ =
          S.η (coneBase p) (Y (coneBase p)) by field_simp,
      show -((coneRadius p : ℝ) * inner ℝ (coneTangentEquiv p v).2 (Y (coneBase p))) /
          (coneRadius p : ℝ) = -inner ℝ (coneTangentEquiv p v).2 (Y (coneBase p)) by field_simp,
      neg_smul, sub_neg_eq_add]; abel

/-- **Pointwise-radius Sasakian criterion**: if the cone almost complex structure
`S.coneComplexStructure` has vanishing covariant derivative at radius `r : PosReal`
(`∀ x u w, (∇_u I)(coneMk r x)(w) = 0`), then `S` is Sasakian. -/
theorem isSasakian_of_covDeriv_coneComplexStructure_eq_zero_at
    (S : AlmostContactMetricStructure I N) (r : PosReal)
    (hpar : ∀ (x : N) (u w : TangentSpace (𝓘(ℝ).prod I) (coneMk r x)),
      (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom
        (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N))
        S.coneComplexStructure.toEndomorphism (coneMk r x) u w = 0) :
    S.IsSasakian := by
  rw [S.isSasakian_iff_covDerivPhi]
  intro X Y hX hY x
  let p : RiemannianCone I N := coneMk r x
  have h0 := congrArg (fun z ↦ (coneTangentEquiv p z).2)
    (hpar x (coneHorizLift X p) (coneHorizLift Y p))
  rw [S.coneTangentEquiv_covDeriv_coneComplexStructure_horiz p hY (coneHorizLift X p)] at h0
  simp only [coneTangentEquiv_coneHorizLift, map_zero, Prod.snd_zero] at h0
  rw [covDerivPhi_def]; linear_combination (norm := abel) h0

/-- **Kähler cone characterization**: for an almost contact metric structure `S` on a smooth
Hausdorff finite-dimensional manifold `N`, the cone almost complex structure
`S.coneComplexStructure` on `C(N)` is Kähler (`∇ I = 0`) if and only if `S` is Sasakian. -/
theorem isKahlerStructure_coneComplexStructure_iff (S : AlmostContactMetricStructure I N) :
    S.coneComplexStructure.IsKahlerStructure ↔ S.IsSasakian := by
  refine ⟨fun hK ↦ S.isSasakian_of_covDeriv_coneComplexStructure_eq_zero_at ⟨1, zero_lt_one⟩
    fun x ↦ (SmoothAlmostComplexStructure.isKahlerStructure_iff.mp hK).2 _,
    fun hSas ↦ SmoothAlmostComplexStructure.isKahlerStructure_iff.mpr
      ⟨S.isRiemannianHermitian_coneComplexStructure, fun p v w ↦ ?_⟩⟩
  obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (coneTangentEquiv p v).2
  obtain ⟨Y, hY, hYw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (coneTangentEquiv p w).2
  rw [show w = (coneTangentEquiv p w).1 • coneRadialField p + coneHorizLift Y p by
    apply (coneTangentEquiv p).injective; simp [hYw], map_add, map_smul]
  have h1 : (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom
      (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N))
      S.coneComplexStructure.toEndomorphism p v (coneRadialField p) = 0 := by
    apply (coneTangentEquiv p).injective
    rw [S.coneTangentEquiv_covDeriv_coneComplexStructure_radial p v, hSas.covDeriv_ξ]; simp
  have h2 : (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N)).hom
      (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I N))
      S.coneComplexStructure.toEndomorphism p v (coneHorizLift Y p) = 0 := by
    apply (coneTangentEquiv p).injective
    rw [S.coneTangentEquiv_covDeriv_coneComplexStructure_horiz p hY v]
    have hphi := hSas.covDerivPhi_eq hX hY (coneBase p)
    have heta := hSas.covDerivEta_eq X hY (coneBase p)
    rw [covDerivPhi_def, hXv] at hphi; rw [covDerivEta_def, hXv] at heta
    simp only [map_zero, Prod.mk_eq_zero]
    exact ⟨by rw [heta, sub_self, mul_zero], by rw [hphi]; abel⟩
  rw [h1, h2, smul_zero, add_zero]

end AlmostContactMetricStructure
end KahlerConeStructure

/-! ### Section 5: `[Nontrivial]` Positive and Negative Kähler Cone Witnesses -/

section KahlerConeWitnesses

/-- Positive witness: for every `n : ℕ` (in particular `S³` for `n = 1`), the cone almost complex
structure on `C(S²ⁿ⁺¹)` is Kähler. -/
theorem isKahlerStructure_coneComplexStructure_stdSphere (n : ℕ) :
    (stdSphereSasakianStructure n).coneComplexStructure.IsKahlerStructure :=
  ((stdSphereSasakianStructure n).isKahlerStructure_coneComplexStructure_iff).mpr
    (isSasakian_stdSphereSasakianStructure n)

/-- Negative witness: the cone almost complex structure over the flat cosymplectic `ℝ³` is not
Kähler. -/
theorem not_isKahlerStructure_coneComplexStructure_standardCosymplecticR3 :
    ¬ standardCosymplecticR3.coneComplexStructure.IsKahlerStructure :=
  fun h ↦ not_isSasakian_standardCosymplecticR3
    ((standardCosymplecticR3.isKahlerStructure_coneComplexStructure_iff).mp h)

end KahlerConeWitnesses
end TauCeti.Manifold
