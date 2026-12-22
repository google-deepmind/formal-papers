module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorField.Constant
public import TauCeti.Geometry.Manifold.VectorField.ModelChart

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Generalized Robertson–Walker Warped-Product Spacetimes and Sectional Curvature

Building on `PaperLib.Geometry.RobertsonWalker.WarpedProduct`, this module constructs
generalized Robertson–Walker (GRW) warped-product metrics
$\bar{g} = -\pi_U^*(dt^2) + f(t)^2 \pi_F^*(g_F)$ on `U × F`, establishes Levi-Civita curvature
skew-adjointness and sectional numerator symmetry for arbitrary smooth nondegenerate metrics, and
computes the Levi-Civita connection of the canonical field $v = f(t)\,\partial_t$ and the mixed
timelike–spacelike sectional curvature $K(\partial_t, (0, W)) = f''(t)/f(t)$.

## Main declarations

- `TauCeti.Manifold.contMDiff_metric_apply`,
  `TauCeti.Manifold.apply_curvatureOperator_self_eq_zero`,
  `TauCeti.Manifold.apply_curvatureOperator_self_swap`.
- `TauCeti.Manifold.realNegTimeMetric`, `TauCeti.Manifold.negTimeMetric`,
  `TauCeti.Manifold.grwWarpedMetric`,
  `TauCeti.Manifold.signature_grwWarpedMetric`,
  `TauCeti.Manifold.isLorentzianMetric_grwWarpedMetric`.
- `TauCeti.Manifold.grwUnitTimeField`, `TauCeti.Manifold.grwCanonicalField`,
  `TauCeti.Manifold.isTimelikeVectorField_grwCanonicalField`,
  `TauCeti.Manifold.leviCivitaConnection_grwUnitTimeField`,
  `TauCeti.Manifold.leviCivitaConnection_grwCanonicalField`.
- `TauCeti.Manifold.pseudoSectionalCurvature`,
  `TauCeti.Manifold.pseudoSectionalCurvature_grwWarpedMetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Smooth Metric Pairing and Curvature Symmetries of Nondegenerate Metrics -/

section CurvatureSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pairing two `C^∞` vector fields with a smooth nondegenerate metric produces a `C^∞` scalar
function. -/
theorem contMDiff_metric_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hZ : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (Y x) (Z x)) := fun x ↦ by
  have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
    (g.contMDiff x) (hY x) (hZ x)
  exact (contMDiffAt_totalSpace_iff.mp h).2

/-- Diagonal vanishing $g_x(R(X, Y) Z(x), Z(x)) = 0$. -/
theorem apply_curvatureOperator_self_eq_zero [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hZ : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle I M))) (x : M) :
    g x (g.leviCivitaConnection.curvatureOperator X Y Z x) (Z x) = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    hLC.contMDiffCovariantDerivative le_rfl
  have h := hLC.isMetricCompatible.apply_curvatureOperator_eq_neg hX hY hZ hZ x
  rw [g.apply_comm x (Z x)] at h
  linarith

/-- Sectional-numerator swap symmetry $g_x(R(X, Y) Y(x), X(x)) = g_x(R(Y, X) X(x), Y(x))$. -/
theorem apply_curvatureOperator_self_swap [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) (x : M) :
    g x (g.leviCivitaConnection.curvatureOperator X Y Y x) (X x) =
      g x (g.leviCivitaConnection.curvatureOperator Y X X x) (Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    hLC.contMDiffCovariantDerivative le_rfl
  rw [hLC.isMetricCompatible.apply_curvatureOperator_eq_neg hX hY hY hX x,
    g.leviCivitaConnection.curvatureOperator_antisymm X Y X, Pi.neg_apply, map_neg, neg_neg,
    g.apply_comm]

end CurvatureSymmetries

/-! ### 2. Negative Time Metric `-dt²` and GRW Warped Metric `grwWarpedMetric` -/

section GRWMetric

private lemma isSymm_negMulReal :
    (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.IsSymm :=
  ⟨fun u w ↦ by simp [mul_comm]⟩

private lemma nondegenerate_negMulReal :
    (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩

/-- The negative time metric `-dt²` on the real line `ℝ`. -/
def realNegTimeMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
  constNondegenerateMetric (-ContinuousLinearMap.mul ℝ ℝ) isSymm_negMulReal
    nondegenerate_negMulReal

/-- Pointwise evaluation of `realNegTimeMetric` on `ℝ`. -/
@[simp, grind =]
lemma realNegTimeMetric_apply (t : ℝ) (u w : TangentSpace 𝓘(ℝ, ℝ) t) :
    realNegTimeMetric t u w =
      -(NormedSpace.fromTangentSpace t u * NormedSpace.fromTangentSpace t w) := by
  rfl

/-- Signature `(0, 1)` of `realNegTimeMetric` on `ℝ`. -/
@[simp, grind =]
lemma signature_realNegTimeMetric (t : ℝ) :
    realNegTimeMetric.signature t = (0, 1) := by
  rw [realNegTimeMetric, signature_constNondegenerateMetric]
  have hq : (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap =
      (-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap := by
    ext v; simp [LinearMap.BilinMap.toQuadraticMap_apply]
  have hpos_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.PosDef := by
    intro v hv
    change 0 < v * v
    exact mul_self_pos.mpr hv
  have hneg0 : _root_.sigNeg (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos_mul |>.1
  have hnd_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.Nondegenerate :=
    (show (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.Nondegenerate from
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u w ↦ mul_comm u w⟩)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd_mul
  have hpos1 : _root_.sigPos (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 1 := by
    rw [Module.finrank_self] at hsum
    omega
  rw [hq, QuadraticForm.sigPos_smul_of_neg _ neg_one_lt_zero,
    QuadraticForm.sigNeg_smul_of_neg _ neg_one_lt_zero, hneg0, hpos1]

/-- The negative line-element metric `-dt²` restricted to an open subset `U : Opens ℝ`. -/
def negTimeMetric (U : Opens ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := U) :=
  realNegTimeMetric.restrictOpenTangentSpace U

/-- Pointwise evaluation of `negTimeMetric U` on `U : Opens ℝ`. -/
@[simp, grind =]
lemma negTimeMetric_apply (U : Opens ℝ) (t : U) (u w : TangentSpace 𝓘(ℝ, ℝ) t) :
    negTimeMetric U t u w =
      -(NormedSpace.fromTangentSpace t.val
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u) *
        NormedSpace.fromTangentSpace t.val
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t w)) := by
  unfold negTimeMetric
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    realNegTimeMetric_apply]

/-- Signature `(0, 1)` of `negTimeMetric U` at every `t : U`. -/
@[simp, grind =]
lemma signature_negTimeMetric (U : Opens ℝ) (t : U) :
    (negTimeMetric U).signature t = (0, 1) := by
  have hL : IsLorentzianMetric 0 realNegTimeMetric :=
    (isLorentzianMetric_iff 0 _).mpr signature_realNegTimeMetric
  exact (isLorentzianMetric_iff 0 _).mp (hL.restrictOpen U) t

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- **Generalized Robertson--Walker (GRW) warped-product metric**
$\bar{g} = -\pi_I^*(dt^2) + f(t)^2 \pi_F^*(g_F)$ on `U × F`, for an open subset `U : Opens ℝ`, a
smooth positive warping function `f : U → ℝ`, and a smooth Riemannian metric `gF` on `F`. -/
def grwWarpedMetric (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod JF) (M := U × F) :=
  warpedNondegenerateMetric (negTimeMetric U) f hf (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric

/-- Propositional unfolding of `grwWarpedMetric`. -/
lemma grwWarpedMetric_def (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    grwWarpedMetric U f hf hf_pos gF =
      warpedNondegenerateMetric (negTimeMetric U) f hf (fun t ↦ (hf_pos t).ne')
        gF.toNondegenerateMetric := by rfl

/-- Pointwise evaluation of `grwWarpedMetric`:
$\bar{g}_{(t, y)}(v, w) = -v_1 w_1 + f(t)^2 g_F(y)(v_2, w_2)$. -/
@[simp, grind =]
lemma grwWarpedMetric_apply (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U f hf hf_pos gF p v w =
      -(NormedSpace.fromTangentSpace p.1.val
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.val
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p w).1)) +
        f p.1 ^ 2 * gF.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [grwWarpedMetric_def, warpedNondegenerateMetric_apply, negTimeMetric_apply,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]

/-- Signature `(finrank ℝ EF, 1)` of `grwWarpedMetric` at every point `p : U × F`. -/
@[simp, grind =]
theorem signature_grwWarpedMetric [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).signature p = (finrank ℝ EF, 1) := by
  rw [grwWarpedMetric_def, signature_warpedNondegenerateMetric, signature_negTimeMetric]
  have hposdef : (gF.toNondegenerateMetric p.2).toBilinForm.toQuadraticMap.PosDef :=
    fun v hv ↦ by
      simpa [LinearMap.BilinMap.toQuadraticMap_apply] using gF.pos p.2 v hv
  have hneg0 : _root_.sigNeg ((gF.toNondegenerateMetric p.2).toBilinForm.toQuadraticMap) = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposdef |>.1
  have hnd : (gF.toNondegenerateMetric p.2).toBilinForm.toQuadraticMap.Nondegenerate :=
    (gF.toNondegenerateMetric.nondegenerate p.2).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (gF.toNondegenerateMetric.symm p.2))
  have hfin : finrank ℝ (TangentSpace JF p.2) = finrank ℝ EF := rfl
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd
  rw [hfin] at hsum
  have hposF : _root_.sigPos ((gF.toNondegenerateMetric p.2).toBilinForm.toQuadraticMap) =
      finrank ℝ EF := by omega
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, hposF, hneg0, zero_add, add_zero]

/-- Every `grwWarpedMetric` on `U × F` is a smooth Lorentzian metric (`IsLorentzianMetric`). -/
theorem isLorentzianMetric_grwWarpedMetric [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    IsLorentzianMetric (finrank ℝ EF) (grwWarpedMetric U f hf hf_pos gF) :=
  (isLorentzianMetric_iff _ _).mpr (signature_grwWarpedMetric U f hf hf_pos gF)

end GRWMetric

/-! ### 3. Levi-Civita Connection and Mixed Sectional Curvature on GRW Spacetimes -/

section GRWConnection

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- The unit coordinate vector field `1` on an open subset `U : Opens ℝ`. -/
def openRealUnitField (U : Opens ℝ) : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t :=
  fun t ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).symm
    ((NormedSpace.fromTangentSpace t.val).symm (1 : ℝ))

/-- Scalar coordinate of `openRealUnitField U` at `t : U` equals `1`. -/
@[grind =]
lemma fromTangentSpace_openRealUnitField (U : Opens ℝ) (t : U) :
    NormedSpace.fromTangentSpace t.val
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t (openRealUnitField U t)) =
      (1 : ℝ) := by
  rw [openRealUnitField,
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).apply_symm_apply,
    (NormedSpace.fromTangentSpace t.val).apply_symm_apply]

/-- `openRealUnitField U` is the pullback of `TauCeti.constVectorField 1` along `Subtype.val`. -/
lemma openRealUnitField_eq_mpullback (U : Opens ℝ) :
    openRealUnitField U =
      VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ)
        (TauCeti.constVectorField (1 : ℝ)) := by
  funext t
  have hiso := realNegTimeMetric.isLocalIsometry_subtype_val U
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).injective
  have hm := hiso.mfderiv_apply_mpullback (TauCeti.constVectorField (1 : ℝ)) t
  rw [TauCeti.Manifold.mfderiv_subtype_val] at hm
  rw [openRealUnitField,
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).apply_symm_apply,
    ← TauCeti.constVectorField_apply]
  exact hm.symm

/-- Smoothness of `openRealUnitField U` on `U : Opens ℝ`. -/
theorem contMDiff_openRealUnitField (U : Opens ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : U ↦ (⟨t, openRealUnitField U t⟩ : TangentBundle 𝓘(ℝ, ℝ) U)) := by
  rw [openRealUnitField_eq_mpullback]
  have hiso := realNegTimeMetric.isLocalIsometry_subtype_val U
  exact (TauCeti.contMDiff_constVectorField (1 : ℝ)).mpullback_vectorField hiso.contMDiff
    hiso.isInvertible_mfderiv le_rfl

/-- On `(U, negTimeMetric U)`, the unit coordinate vector field `openRealUnitField U` is parallel
(`∇_u (openRealUnitField U) = 0`). -/
@[simp, grind =]
theorem leviCivitaConnection_negTimeMetric_openRealUnitField (U : Opens ℝ) (t : U)
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    (negTimeMetric U).leviCivitaConnection (openRealUnitField U) t u = 0 := by
  let c1 : Π s : ℝ, TangentSpace 𝓘(ℝ, ℝ) s := TauCeti.constVectorField (1 : ℝ)
  have hc1_diff : ∀ s : ℝ, MDiffAt (T% c1) s := fun s ↦
    ((TauCeti.contMDiff_constVectorField (1 : ℝ) (n := ∞)) s).mdifferentiableAt (by simp)
  have hpar_R : ∀ (s : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) s),
      realNegTimeMetric.leviCivitaConnection c1 s v = 0 := by
    intro s v
    apply realNegTimeMetric.injective_apply_mdifferentiableAt_vectorField s
    ext Z hZ
    let X : Π r : ℝ, TangentSpace 𝓘(ℝ, ℝ) r := extend ℝ v
    have hX : MDiffAt (T% X) s := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) v
    have hkos := realNegTimeMetric.two_apply_leviCivitaConnection_eq_koszul hX (hc1_diff s) hZ
    have hXp : X s = v := extend_apply_self (F := ℝ) v
    rw [hXp, TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply] at hkos
    let zf : ℝ → ℝ := fun r ↦ NormedSpace.fromTangentSpace r (Z r)
    let xf : ℝ → ℝ := fun r ↦ NormedSpace.fromTangentSpace r (X r)
    have hzf : MDiffAt zf s :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ).mdifferentiableAt
    have hxf : MDiffAt xf s :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hX).mdifferentiableAt
    have hc1_eval : ∀ r : ℝ, NormedSpace.fromTangentSpace r (c1 r) = 1 := fun r ↦ by
      simp [c1, TauCeti.constVectorField_apply]
    have hp1 : (fun r : ℝ ↦ realNegTimeMetric r (c1 r) (Z r)) = -zf := by
      ext r; simp [zf, hc1_eval]
    have hp2 : (fun r : ℝ ↦ realNegTimeMetric r (Z r) (X r)) = -(zf * xf) := by
      ext r; simp [zf, xf]
    have hp3 : (fun r : ℝ ↦ realNegTimeMetric r (X r) (c1 r)) = -xf := by
      ext r; simp [xf, hc1_eval]
    have hid_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (minSmoothness ℝ 2) (_root_.id : ℝ → ℝ) s :=
      contMDiffAt_id
    have hmv_id : ∀ (r : ℝ) (w : TangentSpace 𝓘(ℝ, ℝ) r),
        mvfderiv 𝓘(ℝ, ℝ) (_root_.id : ℝ → ℝ) r w = NormedSpace.fromTangentSpace r w := by
      intro r w
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_id,
        ContinuousLinearMap.id_apply]
      rfl
    have hbr_eval : ∀ {A B : Π r : ℝ, TangentSpace 𝓘(ℝ, ℝ) r},
        MDiffAt (T% A) s → MDiffAt (T% B) s →
        NormedSpace.fromTangentSpace s (mlieBracket 𝓘(ℝ, ℝ) A B s) =
          mvfderiv 𝓘(ℝ, ℝ) (fun r ↦ NormedSpace.fromTangentSpace r (B r)) s (A s) -
            mvfderiv 𝓘(ℝ, ℝ) (fun r ↦ NormedSpace.fromTangentSpace r (A r)) s (B s) := by
      intro A B hA hB
      have hbr := mvfderiv_mlieBracket hid_smooth le_rfl hA hB
      simp only [hmv_id] at hbr
      exact hbr
    have hbr1 := hbr_eval hX (hc1_diff s)
    have hbr2 := hbr_eval hX hZ
    have hbr3 := hbr_eval (hc1_diff s) hZ
    have hc1_fun : (fun r : ℝ ↦ NormedSpace.fromTangentSpace r (c1 r)) = fun _ ↦ (1 : ℝ) :=
      funext hc1_eval
    have hXs : X s = xf s • c1 s := by
      apply (NormedSpace.fromTangentSpace s).injective
      simp [xf, hc1_eval]
    have hZs : Z s = zf s • c1 s := by
      apply (NormedSpace.fromTangentSpace s).injective
      simp [zf, hc1_eval]
    rw [hc1_fun, mvfderiv_const, zero_apply, zero_sub] at hbr1
    rw [hc1_fun, mvfderiv_const, zero_apply, sub_zero] at hbr3
    change 2 * realNegTimeMetric s (realNegTimeMetric.leviCivitaConnection c1 s v) (Z s) = _
      at hkos
    rw [hp1, hp2, hp3, mvfderiv_neg, mvfderiv_neg, mvfderiv_neg,
      mvfderiv_mul hzf hxf] at hkos
    simp only [realNegTimeMetric_apply, hbr1, hbr2, hbr3, hc1_eval,
      neg_apply, add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, map_zero] at hkos ⊢
    rw [hXs, hZs] at hkos
    rw [hZs]
    dsimp only [zf, xf] at hkos ⊢
    simp only [zero_apply, map_smul, smul_eq_mul, hc1_eval] at hkos ⊢
    linarith
  have hiso := realNegTimeMetric.isLocalIsometry_subtype_val U
  have hnat := hiso.mfderiv_apply_mpullback_of_isLeviCivitaConnection
    (negTimeMetric U).isLeviCivitaConnection_leviCivitaConnection
    realNegTimeMetric.isLeviCivitaConnection_leviCivitaConnection (hc1_diff t.val) u
  rw [← openRealUnitField_eq_mpullback, hpar_R, TauCeti.Manifold.mfderiv_subtype_val] at hnat
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).injective
    (hnat.trans (map_zero _).symm)

/-- Intrinsic time derivative `timeDeriv U f t` of `f : U → ℝ` along `openRealUnitField U t`. -/
def timeDeriv (U : Opens ℝ) (f : U → ℝ) (t : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ) f t (openRealUnitField U t)

/-- Propositional unfolding of `timeDeriv`. -/
lemma timeDeriv_def (U : Opens ℝ) (f : U → ℝ) (t : U) :
    timeDeriv U f t = mvfderiv 𝓘(ℝ, ℝ) f t (openRealUnitField U t) := by rfl

/-- When `f = h ∘ Subtype.val` for `h : ℝ → ℝ` differentiable at `t.1`, `timeDeriv U f t` equals
`deriv h t.1`. -/
@[simp, grind =]
lemma timeDeriv_comp_subtypeVal (U : Opens ℝ) {h : ℝ → ℝ} {t : U}
    (hh : DifferentiableAt ℝ h t.val) :
    timeDeriv U (h ∘ Subtype.val) t = deriv h t.val := by
  have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) t :=
    (contMDiff_subtypeVal (n := ∞) t).mdifferentiableAt (by simp)
  rw [timeDeriv_def, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mfderiv_comp t hh.mdifferentiableAt hsub, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.mfderiv_subtype_val]
  have hu : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t (openRealUnitField U t) =
      (NormedSpace.fromTangentSpace t.val).symm (1 : ℝ) :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).apply_symm_apply _
  simp only [ContinuousLinearEquiv.coe_coe, hu]
  change NormedSpace.fromTangentSpace (h t.val)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) h t.val ((NormedSpace.fromTangentSpace t.val).symm 1)) =
    deriv h t.val
  rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_eq_fderiv,
    hh.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- Smoothness of `timeDeriv U f` whenever `f : U → ℝ` is `C^∞`. -/
theorem contMDiff_timeDeriv {U : Opens ℝ} {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (timeDeriv U f) :=
  hf.mvfderiv (contMDiff_openRealUnitField U) le_rfl

/-- On `U : Opens ℝ`, every tangent vector `u` decomposes as its scalar coordinate times
`openRealUnitField U t`. -/
lemma eq_smul_openRealUnitField (U : Opens ℝ) (t : U) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    u = NormedSpace.fromTangentSpace t.val
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u) • openRealUnitField U t := by
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).injective
  apply (NormedSpace.fromTangentSpace t.val).injective
  rw [map_smul, map_smul, fromTangentSpace_openRealUnitField, smul_eq_mul, mul_one]

/-- Directional derivative of `h : U → ℝ` along any `u : TangentSpace 𝓘(ℝ, ℝ) t` equals its scalar
coordinate times `timeDeriv U h t`. -/
lemma mvfderiv_openReal_eq_mul_timeDeriv {U : Opens ℝ} {h : U → ℝ} {t : U}
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    mvfderiv 𝓘(ℝ, ℝ) h t u =
      NormedSpace.fromTangentSpace t.val
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u) * timeDeriv U h t := by
  conv_lhs => rw [eq_smul_openRealUnitField U t u]
  rw [map_smul, smul_eq_mul, timeDeriv_def]

/-- The horizontal unit timelike vector field $\partial_t = (1, 0)$ on `U × F`. -/
def grwUnitTimeField (U : Opens ℝ) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace HF M₂] :
    Π p : U × M₂, TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  TauCeti.Manifold.prodVectorField (openRealUnitField U) (fun _ : M₂ ↦ 0)

/-- Propositional unfolding of `grwUnitTimeField`. -/
lemma grwUnitTimeField_def (U : Opens ℝ) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace HF M₂] :
    grwUnitTimeField (JF := JF) U M₂ =
      TauCeti.Manifold.prodVectorField (openRealUnitField U) (fun _ : M₂ ↦ 0) := by rfl

omit [IsManifold JF ∞ F] in
/-- Components of `grwUnitTimeField`. -/
@[grind =]
lemma tangentSpaceProdEquiv_grwUnitTimeField (U : Opens ℝ) (p : U × F) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (grwUnitTimeField (JF := JF) U F p) =
      (openRealUnitField U p.1, 0) :=
  TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField _ _ p

/-- Smoothness of `grwUnitTimeField`. -/
theorem contMDiff_grwUnitTimeField (U : Opens ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p : U × F ↦ (⟨p, grwUnitTimeField (JF := JF) U F p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod JF) (U × F))) :=
  TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_openRealUnitField U)
    (contMDiff_zeroSection ℝ (TangentSpace JF))

/-- Norm-squared $\bar{g}(\partial_t, \partial_t) = -1$ of `grwUnitTimeField`. -/
@[grind =]
theorem grwWarpedMetric_grwUnitTimeField_self (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) :
    grwWarpedMetric U f hf hf_pos gF p
      (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) = -1 := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

/-- **Levi-Civita derivative of `grwUnitTimeField` ($\partial_t$)**:
$\nabla_{(u_1, u_2)} \partial_t = (0, (f'(t)/f(t))\,u_2)$. -/
theorem leviCivitaConnection_grwUnitTimeField [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (grwUnitTimeField (JF := JF) U F) p u) =
      (0, (timeDeriv U f p.1 / f p.1) • (TauCeti.Manifold.tangentSpaceProdEquiv p u).2) := by
  have hunit : MDiffAt (T% (openRealUnitField U)) p.1 :=
    (contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp)
  have hhoriz := leviCivitaConnection_warpedNondegenerateMetric_horizontal (negTimeMetric U) hf
    (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric hunit u
  rw [grwWarpedMetric_def, grwUnitTimeField_def]
  change TauCeti.Manifold.tangentSpaceProdEquiv p
      ((warpedNondegenerateMetric (negTimeMetric U) f hf (fun t ↦ (hf_pos t).ne')
        gF.toNondegenerateMetric).leviCivitaConnection
          (TauCeti.Manifold.prodVectorField (openRealUnitField U) 0) p u) = _
  rw [hhoriz, leviCivitaConnection_negTimeMetric_openRealUnitField, timeDeriv_def]

/-- **Canonical GRW timelike concircular vector field** $v = (f \circ \pi_1)\,\partial_t$ on
`U × F`. -/
def grwCanonicalField (U : Opens ℝ) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace HF M₂]
    (f : U → ℝ) : Π p : U × M₂, TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  TauCeti.Manifold.prodVectorField (fun t : U ↦ f t • openRealUnitField U t) (fun _ : M₂ ↦ 0)

/-- Propositional unfolding of `grwCanonicalField`. -/
lemma grwCanonicalField_def (U : Opens ℝ) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace HF M₂]
    (f : U → ℝ) :
    grwCanonicalField (JF := JF) U M₂ f =
      TauCeti.Manifold.prodVectorField (fun t : U ↦ f t • openRealUnitField U t)
        (fun _ : M₂ ↦ 0) := by rfl

omit [IsManifold JF ∞ F] in
/-- Decomposition $v = (f \circ \pi_1) \cdot \partial_t$ of `grwCanonicalField`. -/
@[simp, grind =]
lemma grwCanonicalField_eq_smul_grwUnitTimeField (U : Opens ℝ) (f : U → ℝ) (p : U × F) :
    grwCanonicalField (JF := JF) U F f p = f p.1 • grwUnitTimeField (JF := JF) U F p := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [grwCanonicalField_def, grwUnitTimeField_def, map_smul,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  simp

/-- Smoothness of `grwCanonicalField` when `f` is smooth. -/
theorem contMDiff_grwCanonicalField (U : Opens ℝ) {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p : U × F ↦ (⟨p, grwCanonicalField (JF := JF) U F f p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod JF) (U × F))) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : U ↦ (⟨t, f t • openRealUnitField U t⟩ : TangentBundle 𝓘(ℝ, ℝ) U)) :=
    hf.smul_section (contMDiff_openRealUnitField U)
  exact TauCeti.Manifold.contMDiff_prodVectorField h1
    (contMDiff_zeroSection ℝ (TangentSpace JF))

/-- Norm-squared $\bar{g}(v, v) = -f(t)^2 < 0$ of `grwCanonicalField`. -/
@[grind =]
theorem grwWarpedMetric_grwCanonicalField_self (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) :
    grwWarpedMetric U f hf hf_pos gF p
      (grwCanonicalField (JF := JF) U F f p) (grwCanonicalField (JF := JF) U F f p) =
      -(f p.1 ^ 2) := by
  rw [grwCanonicalField_eq_smul_grwUnitTimeField, map_smul, map_smul, smul_apply, smul_eq_mul,
    smul_eq_mul, grwWarpedMetric_grwUnitTimeField_self]
  ring

/-- `grwCanonicalField` is a smooth everywhere-timelike vector field on `U × F`. -/
theorem isTimelikeVectorField_grwCanonicalField (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    IsTimelikeVectorField (grwWarpedMetric U f hf hf_pos gF)
      (grwCanonicalField (JF := JF) U F f) := by
  rw [isTimelikeVectorField_iff]
  refine ⟨contMDiff_grwCanonicalField U hf, fun p ↦ ?_⟩
  rw [grwWarpedMetric_grwCanonicalField_self]
  exact neg_lt_zero.mpr (sq_pos_of_pos (hf_pos p.1))

/-- **Concircularity of `grwCanonicalField` on $U \times_f F$**: for every `p : U × F` and every
tangent vector `u`, $\nabla_u (f(t)\,\partial_t) = f'(t)\,u$. -/
@[simp, grind =]
theorem leviCivitaConnection_grwCanonicalField [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwCanonicalField (JF := JF) U F f) p u =
      timeDeriv U f p.1 • u := by
  let W : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t := f • openRealUnitField U
  have hunit : MDiffAt (T% (openRealUnitField U)) p.1 :=
    (contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp)
  have hf_diff : MDiffAt f p.1 := (hf p.1).mdifferentiableAt (by simp)
  have hW : MDiffAt (T% W) p.1 := hf_diff.smul_section hunit
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  have hhoriz := leviCivitaConnection_warpedNondegenerateMetric_horizontal (negTimeMetric U) hf
    (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric hW u
  rw [grwWarpedMetric_def, grwCanonicalField_def]
  let gw := warpedNondegenerateMetric (negTimeMetric U) f hf
    (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric
  change TauCeti.Manifold.tangentSpaceProdEquiv p
      (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u) = _
  rw [hhoriz, map_smul]
  ext
  · change (negTimeMetric U).leviCivitaConnection (f • openRealUnitField U) p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).1 =
      timeDeriv U f p.1 • (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
    rw [(negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hunit hf_diff
        trivial]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      leviCivitaConnection_negTimeMetric_openRealUnitField, smul_zero, zero_add,
      mvfderiv_openReal_eq_mul_timeDeriv]
    rw [mul_comm, mul_smul, ← eq_smul_openRealUnitField U p.1]
  · change (mvfderiv 𝓘(ℝ, ℝ) f p.1 (W p.1) / f p.1) •
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).2 =
      timeDeriv U f p.1 • (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
    have hmv : mvfderiv 𝓘(ℝ, ℝ) f p.1 (W p.1) / f p.1 = timeDeriv U f p.1 := by
      have hWp : W p.1 = f p.1 • openRealUnitField U p.1 := rfl
      rw [hWp, map_smul, smul_eq_mul, ← timeDeriv_def]
      exact mul_div_cancel_left₀ _ (hf_pos p.1).ne'
    rw [hmv]

/-! ### 4. Pseudo-Riemannian Sectional Curvature and Mixed GRW Curvature `f'' / f` -/

/-- **Pseudo-Riemannian sectional curvature** $K_g(X, Y)(x)$ evaluated on smooth vector fields
`X, Y` at `x : M`:
$$K_g(X, Y)(x) = \frac{g_x(R(X, Y)Y(x), X(x))}{g_x(X_x, X_x)\,g_x(Y_x, Y_x) - g_x(X_x, Y_x)^2},$$
guarded on nondegenerate 2-planes where the denominator is nonzero. -/
def pseudoSectionalCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  g x (g.leviCivitaConnection.curvatureOperator X Y Y x) (X x) /
    (g x (X x) (X x) * g x (Y x) (Y x) - g x (X x) (Y x) ^ 2)

/-- Propositional unfolding of `pseudoSectionalCurvature`. -/
lemma pseudoSectionalCurvature_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    pseudoSectionalCurvature g X Y x =
      g x (g.leviCivitaConnection.curvatureOperator X Y Y x) (X x) /
        (g x (X x) (X x) * g x (Y x) (Y x) - g x (X x) (Y x) ^ 2) := by rfl

/-- **Mixed timelike--spacelike sectional curvature of a GRW spacetime**: for
$e_1 = \partial_t$ (`grwUnitTimeField`) and any smooth vertical vector field `(0, W)` nonzero at
`p.2`,
$$K(\partial_t, (0, W))(t, y) = \frac{f''(t)}{f(t)}.$$ -/
theorem pseudoSectionalCurvature_grwWarpedMetric [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {W : Π y : F, TangentSpace JF y}
    (hW : ContMDiff JF JF.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle JF F)))
    (p : U × F) (hW_ne : W p.2 ≠ 0) :
    pseudoSectionalCurvature (grwWarpedMetric U f hf hf_pos gF)
        (grwUnitTimeField (JF := JF) U F)
        (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) p =
      timeDeriv U (timeDeriv U f) p.1 / f p.1 := by
  set g := grwWarpedMetric U f hf hf_pos gF
  set E₁ := grwUnitTimeField (JF := JF) U F
  set Y := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  set μ : U × F → ℝ := fun q ↦ timeDeriv U f q.1
  have hμ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ μ :=
    (contMDiff_timeDeriv hf).comp contMDiff_fst
  have hY_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod JF) (U × F))) :=
    TauCeti.Manifold.contMDiff_prodVectorField
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hW
  have hE₁_smooth := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hnabla_E₁_Y : (fun q ↦ g.leviCivitaConnection E₁ q (Y q)) =
      fun q ↦ (μ q / f q.1) • Y q := by
    funext q
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [leviCivitaConnection_grwUnitTimeField, map_smul,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (smul_zero _).symm rfl
  have hnabla_E₁_E₁ : (fun q ↦ g.leviCivitaConnection E₁ q (E₁ q)) = 0 := by
    funext q
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [leviCivitaConnection_grwUnitTimeField,
      show ((TauCeti.Manifold.tangentSpaceProdEquiv q) (E₁ q)).2 = 0 from
        congr_arg Prod.snd (tangentSpaceProdEquiv_grwUnitTimeField U q),
      smul_zero, Pi.zero_apply, map_zero]
    rfl
  have hbr_E₁Y : mlieBracket (𝓘(ℝ, ℝ).prod JF) E₁ Y p = 0 := by
    have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold JF (minSmoothness ℝ 2) F := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have hWp : MDiffAt (T% W) p.2 := (hW p.2).mdifferentiableAt (by simp)
    have hUp : MDiffAt (T% (openRealUnitField U)) p.1 :=
      (contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp)
    have he₁_eq : E₁ = TauCeti.Manifold.prodVectorField (openRealUnitField U) 0 := rfl
    rw [he₁_eq]
    exact TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical hUp hWp
  have hbr_YE₁ : mlieBracket (𝓘(ℝ, ℝ).prod JF) Y E₁ p = 0 := by
    rw [mlieBracket_swap, Pi.neg_apply, hbr_E₁Y, neg_zero]
  have hnabla_Y_E₁ : g.leviCivitaConnection Y p (E₁ p) = (μ p / f p.1) • Y p := by
    have : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
    have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      ((hE₁_smooth p).mdifferentiableAt (by simp))
      ((hY_smooth p).mdifferentiableAt (by simp))
    rw [hbr_E₁Y, sub_eq_zero] at htf
    exact htf.trans (congr_fun hnabla_E₁_Y p)
  have hcurv_YE₁ : g.leviCivitaConnection.curvatureOperator Y E₁ E₁ p =
      -(timeDeriv U (timeDeriv U f) p.1 / f p.1) • Y p := by
    rw [CovariantDerivative.curvatureOperator_apply, hbr_YE₁, map_zero, sub_zero]
    have hterm1 : g.leviCivitaConnection (fun q ↦ g.leviCivitaConnection E₁ q (E₁ q)) p (Y p) =
        0 := by
      rw [hnabla_E₁_E₁, g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero]
      simp
    rw [hterm1, zero_sub]
    let κ : U × F → ℝ := fun q ↦ μ q / f q.1
    have hκ_diff : MDiffAt κ p := by
      have hf_fst : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (fun q : U × F ↦ f q.1) :=
        hf.comp contMDiff_fst
      exact ((hμ_smooth.div₀ hf_fst fun q ↦ (hf_pos q.1).ne') p).mdifferentiableAt (by simp)
    have hYp : MDiffAt (T% Y) p := (hY_smooth p).mdifferentiableAt (by simp)
    rw [show (fun q ↦ g.leviCivitaConnection E₁ q (Y q)) = κ • Y from hnabla_E₁_Y,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hYp hκ_diff trivial]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hnabla_Y_E₁]
    have hκ_eq : κ = (fun t : U ↦ timeDeriv U f t / f t) ∘ Prod.fst := rfl
    have hmv_κ : mvfderiv (𝓘(ℝ, ℝ).prod JF) κ p (E₁ p) =
        timeDeriv U (timeDeriv U f) p.1 / f p.1 - (μ p / f p.1) ^ 2 := by
      let κ₁ : U → ℝ := fun t ↦ timeDeriv U f t / f t
      have hκ₁_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ κ₁ :=
        (contMDiff_timeDeriv hf).div₀ hf fun t ↦ (hf_pos t).ne'
      have hκ₁_diff : MDiffAt κ₁ p.1 := (hκ₁_smooth p.1).mdifferentiableAt (by simp)
      have he₁_def : E₁ p =
          TauCeti.Manifold.prodVectorField (openRealUnitField U) (fun _ : F ↦ 0) p := rfl
      rw [hκ_eq, he₁_def, TauCeti.mvfderiv_comp_fst_apply,
        TauCeti.Manifold.prodVectorField_fst]
      have hd2 : MDiffAt f p.1 := (hf p.1).mdifferentiableAt (by simp)
      have hmul : timeDeriv U f = κ₁ * f :=
        funext fun t ↦ (div_mul_cancel₀ _ (hf_pos t).ne').symm
      have hprod := congr_arg (fun φ ↦ φ (openRealUnitField U p.1))
        (mvfderiv_mul (I := 𝓘(ℝ, ℝ)) hκ₁_diff hd2)
      rw [← hmul] at hprod
      simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul,
        ← timeDeriv_def] at hprod
      have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
      rw [← timeDeriv_def]
      have hlin : timeDeriv U κ₁ p.1 * f p.1 =
          timeDeriv U (timeDeriv U f) p.1 - κ₁ p.1 * timeDeriv U f p.1 := by linarith
      calc
        timeDeriv U κ₁ p.1
            = (timeDeriv U κ₁ p.1 * f p.1) / f p.1 := by
              field_simp [hf0]
        _ = (timeDeriv U (timeDeriv U f) p.1 - κ₁ p.1 * timeDeriv U f p.1) / f p.1 := by
              rw [hlin]
        _ = timeDeriv U (timeDeriv U f) p.1 / f p.1 - (μ p / f p.1) ^ 2 := by
              simp only [κ₁, μ]
              field_simp [hf0]
    rw [hmv_κ]
    dsimp only [κ]
    rw [← mul_smul, ← add_smul, ← neg_smul]
    congr 1
    ring
  have hskew := apply_curvatureOperator_self_swap g hE₁_smooth hY_smooth p
  rw [pseudoSectionalCurvature_def, hskew, hcurv_YE₁]
  have hgE₁ : g p (E₁ p) (E₁ p) = -1 := grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF p
  have hy_prod : TauCeti.Manifold.tangentSpaceProdEquiv p (Y p) = (0, W p.2) :=
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField _ _ p
  have hgE₁Y : g p (E₁ p) (Y p) = 0 := by
    change grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField U F p) (Y p) = 0
    rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField, hy_prod]
    simp [map_zero]
  have hgY_eq : g p (Y p) (Y p) = f p.1 ^ 2 * gF.inner p.2 (W p.2) (W p.2) := by
    change grwWarpedMetric U f hf hf_pos gF p (Y p) (Y p) = _
    rw [grwWarpedMetric_apply, hy_prod]
    simp [map_zero]
  have hgY : 0 < g p (Y p) (Y p) := by
    rw [hgY_eq]
    exact mul_pos (sq_pos_of_pos (hf_pos p.1)) (gF.pos p.2 (W p.2) hW_ne)
  rw [neg_smul, map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul, hgE₁, hgE₁Y]
  have hgY_ne : g p (Y p) (Y p) ≠ 0 := hgY.ne'
  field_simp [hgY_ne]
  ring

end GRWConnection

end TauCeti.Manifold
