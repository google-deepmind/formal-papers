module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.Riemannian.SecondVariation
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.PrescribedValue
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Curve Bienergy, Clamped Variations, and Potential-Augmented Riemannian Cubics

Variational infrastructure for the Riemannian curve bienergy functional, potential-augmented curve
bienergy, clamped two-parameter variations, the general first variation formula with endpoint
boundary terms, and the Euler--Lagrange equivalence for Riemannian cubics and potential-augmented
Riemannian cubics.

## Main declarations
* `TauCeti.Manifold.curveBienergy`, `TauCeti.Manifold.curvePotentialBienergy`
* `TauCeti.Manifold.curveBitension_eq_iterated_alongCurve_add_curvature`
* `TauCeti.Manifold.IsClampedCurveVariation`,
  `TauCeti.Manifold.isClampedCurveVariation_exponentialVariation`
* `TauCeti.Manifold.hasDerivAt_curveBienergy`,
  `TauCeti.Manifold.hasDerivAt_curvePotentialBienergy`,
  `TauCeti.Manifold.IsClampedCurveVariation.hasDerivAt_curvePotentialBienergy`
* `TauCeti.Manifold.IsPotentialCubicCritical`, `TauCeti.Manifold.IsRiemannianCubicCritical`,
  `TauCeti.Manifold.eq_zero_on_Icc_of_integral_clamped_eq_zero`,
  `TauCeti.Manifold.isPotentialCubicCritical_iff`, `TauCeti.Manifold.isRiemannianCubicCritical_iff`,
  `TauCeti.Manifold.isRiemannianCubicCritical_iff_isBiharmonicCurveWithin`
* `TauCeti.Manifold.curveBienergy_model_space`,
  `TauCeti.Manifold.exists_riemannianCubic_not_geodesic_euclidean2`,
  `TauCeti.Manifold.exists_smooth_not_riemannianCubic_euclidean2`,
  `TauCeti.Manifold.exists_potentialCubic_not_riemannianCubic_euclidean2`
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Curve bienergy, potential-augmented bienergy, and bitension bridge -/

section Bienergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section NormCast
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private theorem norm_tangentSpaceCast_eq_of_eq {x y : M} (hxy : x = y) (v : TangentSpace I y) :
    ‖tangentSpaceCast I y x v‖ = ‖v‖ := by subst hxy; rfl
end NormCast

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **curve bienergy** `E₂(γ) = ½ ∫_a^b ‖D_t γ'(t)‖² dt` of `γ : ℝ → M` between `a` and `b`. -/
def curveBienergy (γ : ℝ → M) (a b : ℝ) : ℝ :=
  (∫ t in a..b, ‖acceleration (leviCivitaConnection I M) γ t‖ ^ 2) / 2

theorem curveBienergy_def (γ : ℝ → M) (a b : ℝ) :
    curveBienergy I γ a b =
      (∫ t in a..b, ‖acceleration (leviCivitaConnection I M) γ t‖ ^ 2) / 2 := (rfl)

@[simp] theorem curveBienergy_const (x : M) (a b : ℝ) :
    curveBienergy I (fun _ : ℝ ↦ x) a b = 0 := by simp [curveBienergy_def, acceleration_const]

@[simp, grind =] theorem curveBienergy_same (γ : ℝ → M) (a : ℝ) :
    curveBienergy I γ a a = 0 := by simp [curveBienergy_def]

/-- Reversing `[a, b]` negates `curveBienergy`. -/
theorem curveBienergy_symm (γ : ℝ → M) (a b : ℝ) :
    curveBienergy I γ b a = -curveBienergy I γ a b := by
  rw [curveBienergy_def, curveBienergy_def, intervalIntegral.integral_symm, neg_div]

/-- The curve bienergy over `a ≤ b` is nonnegative. -/
theorem curveBienergy_nonneg (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b) : 0 ≤ curveBienergy I γ a b :=
  div_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) two_pos.le

/-- On any `s ⊇ uIcc a b`, `curveBienergy` may be computed from `accelerationWithin`. -/
theorem curveBienergy_eq_integral_accelerationWithin (γ : ℝ → M) {s : Set ℝ} {a b : ℝ}
    (hs : uIcc a b ⊆ s) :
    curveBienergy I γ a b =
      (∫ t in a..b, ‖accelerationWithin (leviCivitaConnection I M) γ s t‖ ^ 2) / 2 := by
  rw [curveBienergy_def, intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_]
  have hmem : s ∈ 𝓝 t :=
    mem_interior_iff_mem_nhds.mp (interior_mono hs (by rwa [uIcc, interior_Icc]))
  simp only [accelerationWithin_of_mem_nhds _ γ hmem]

/-- Any geodesic on `uIoo a b` has zero curve bienergy between `a` and `b`. -/
theorem curveBienergy_eq_zero_of_isGeodesicCurveOn {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (uIoo a b)) : curveBienergy I γ a b = 0 := by
  rw [curveBienergy_def]
  have hacc := ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hγ).2
  rw [(intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
    simp [hacc t ht]).trans intervalIntegral.integral_zero, zero_div]

/-- Any geodesic on `uIcc a b` has zero curve bienergy between `a` and `b`. -/
theorem IsGeodesicCurveOn.curveBienergy_eq_zero {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (uIcc a b)) : curveBienergy I γ a b = 0 :=
  curveBienergy_eq_zero_of_isGeodesicCurveOn
    (hγ.mono isOpen_Ioo.uniqueDiffOn uIoo_subset_uIcc_self)

/-- Curves agreeing on `uIoo a b` have the same curve bienergy between `a` and `b`. -/
theorem curveBienergy_congr {γ₁ γ₂ : ℝ → M} {a b : ℝ} (h : EqOn γ₁ γ₂ (uIoo a b)) :
    curveBienergy I γ₁ a b = curveBienergy I γ₂ a b := by
  rw [curveBienergy_def, curveBienergy_def]; congr 1
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have hev : γ₁ =ᶠ[𝓝[univ] t] γ₂ := by
    rw [nhdsWithin_univ]; exact eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) h
  have hcast := curveTensionWithin_congr (I := I) (leviCivitaConnection I M) hev (h ht)
  rw [curveTensionWithin_univ, curveTension_def, curveTensionWithin_univ, curveTension_def] at hcast
  rw [hcast, norm_tangentSpaceCast_eq_of_eq (h ht)]

variable (I) in
/-- The **potential-augmented curve bienergy** `J_U(γ) = E₂(γ) + ∫_a^b U(γ(t)) dt`. -/
def curvePotentialBienergy (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  curveBienergy I γ a b + ∫ t in a..b, U (γ t)

theorem curvePotentialBienergy_def (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    curvePotentialBienergy I U γ a b = curveBienergy I γ a b + ∫ t in a..b, U (γ t) := (rfl)

@[simp] theorem curvePotentialBienergy_zero (γ : ℝ → M) (a b : ℝ) :
    curvePotentialBienergy I (fun _ : M ↦ (0 : ℝ)) γ a b = curveBienergy I γ a b := by
  simp [curvePotentialBienergy_def]

@[simp, grind =] theorem curvePotentialBienergy_same (U : M → ℝ) (γ : ℝ → M) (a : ℝ) :
    curvePotentialBienergy I U γ a a = 0 := by simp [curvePotentialBienergy_def]

/-- Reversing `[a, b]` negates `curvePotentialBienergy`. -/
theorem curvePotentialBienergy_symm (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    curvePotentialBienergy I U γ b a = -curvePotentialBienergy I U γ a b := by
  rw [curvePotentialBienergy_def, curvePotentialBienergy_def, curveBienergy_symm,
    intervalIntegral.integral_symm]; ring

/-- Curves agreeing on `uIoo a b` have the same potential-augmented bienergy. -/
theorem curvePotentialBienergy_congr {U : M → ℝ} {γ₁ γ₂ : ℝ → M} {a b : ℝ}
    (h : EqOn γ₁ γ₂ (uIoo a b)) :
    curvePotentialBienergy I U γ₁ a b = curvePotentialBienergy I U γ₂ a b := by
  rw [curvePotentialBienergy_def, curvePotentialBienergy_def, curveBienergy_congr h]
  exact congrArg _ (intervalIntegral.integral_congr_uIoo fun _ ht ↦ congrArg U (h ht))

end Bienergy

section BitensionBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Bridge between `curveBitensionWithin` and the Riemannian-cubic operator** within `s`. -/
theorem curveBitensionWithin_eq_iterated_alongCurveWithin_add_curvature
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curveBitensionWithin I cov γ s t =
      alongCurveWithin cov γ (alongCurveWithin cov γ (accelerationWithin cov γ s) s) s t +
        cov.curvatureTensor (γ t) (accelerationWithin cov γ s t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  have hτ : curveTensionWithin I cov γ s = accelerationWithin cov γ s :=
    funext fun r ↦ curveTensionWithin_def I cov γ s r
  rw [curveBitensionWithin_def, hτ, cov.curvatureTensor_antisymm (γ t)
    (curveVelocityWithin I γ s t) (accelerationWithin cov γ s t), LinearMap.neg_apply,
    sub_neg_eq_add]

/-- **Unrestricted bridge between `curveBitension` and the Riemannian-cubic operator:**
`curveBitension I cov γ t = D_t² (D_t γ') t + R(D_t γ'(t), γ'(t)) γ'(t)`. -/
theorem curveBitension_eq_iterated_alongCurve_add_curvature
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (γ : ℝ → M) (t : ℝ) :
    curveBitension I cov γ t =
      alongCurve cov γ (alongCurve cov γ (acceleration cov γ)) t +
        cov.curvatureTensor (γ t) (acceleration cov γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  have h := curveBitensionWithin_eq_iterated_alongCurveWithin_add_curvature cov γ univ t
  have hacc : accelerationWithin cov γ univ = acceleration cov γ :=
    funext fun r ↦ accelerationWithin_univ cov γ r
  have hd : alongCurveWithin cov γ (acceleration cov γ) univ =
      alongCurve cov γ (acceleration cov γ) := funext fun r ↦ alongCurveWithin_univ cov γ _ r
  rwa [curveBitensionWithin_univ, hacc, hd, alongCurveWithin_univ, curveVelocityWithin_univ] at h
end BitensionBridge

/-! ### 2. Clamped two-parameter curve variations -/

section ClampedVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A two-parameter family `F : ℝ → ℝ → M` is a **`C^n` clamped curve variation** of `F 0` on
`[a, b]` when `(s, t) ↦ F s t` is `C^n` on `{0} × uIcc a b` and, near `s = 0`, `F s` shares the
endpoint positions and velocities of `F 0` at `a` and `b`. -/
def IsClampedCurveVariation (n : WithTop ℕ∞) (F : ℝ → ℝ → M) (a b : ℝ) : Prop :=
  (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
    (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s a) (curveVelocity I (F s) a) =
      TotalSpace.mk' E (F 0 a) (curveVelocity I (F 0) a)) ∧
    (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s b) (curveVelocity I (F s) b) =
      TotalSpace.mk' E (F 0 b) (curveVelocity I (F 0) b))

theorem isClampedCurveVariation_def (n : WithTop ℕ∞) (F : ℝ → ℝ → M) (a b : ℝ) :
    IsClampedCurveVariation I n F a b ↔
      (∀ t ∈ uIcc a b,
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
        (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s a) (curveVelocity I (F s) a) =
          TotalSpace.mk' E (F 0 a) (curveVelocity I (F 0) a)) ∧
        (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s b) (curveVelocity I (F s) b) =
          TotalSpace.mk' E (F 0 b) (curveVelocity I (F 0) b)) := Iff.rfl

@[grind =] theorem isClampedCurveVariation_iff (n : WithTop ℕ∞) (F : ℝ → ℝ → M) (a b : ℝ) :
    IsClampedCurveVariation I n F a b ↔
      (∀ t ∈ uIcc a b,
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
        (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s a) (curveVelocity I (F s) a) =
          TotalSpace.mk' E (F 0 a) (curveVelocity I (F 0) a)) ∧
        (∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s b) (curveVelocity I (F s) b) =
          TotalSpace.mk' E (F 0 b) (curveVelocity I (F 0) b)) := Iff.rfl

namespace IsClampedCurveVariation
variable {m n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}

theorem contMDiffAt (h : IsClampedCurveVariation I n F a b) {t : ℝ} (ht : t ∈ uIcc a b) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := h.1 t ht

theorem eventually_mk_curveVelocity_left (h : IsClampedCurveVariation I n F a b) :
    ∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s a) (curveVelocity I (F s) a) =
      TotalSpace.mk' E (F 0 a) (curveVelocity I (F 0) a) := h.2.1

theorem eventually_mk_curveVelocity_right (h : IsClampedCurveVariation I n F a b) :
    ∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s b) (curveVelocity I (F s) b) =
      TotalSpace.mk' E (F 0 b) (curveVelocity I (F 0) b) := h.2.2

theorem eventually_apply_left (h : IsClampedCurveVariation I n F a b) :
    ∀ᶠ s in 𝓝 0, F s a = F 0 a :=
  h.eventually_mk_curveVelocity_left.mono fun _ hs ↦ congrArg TotalSpace.proj hs

theorem eventually_apply_right (h : IsClampedCurveVariation I n F a b) :
    ∀ᶠ s in 𝓝 0, F s b = F 0 b :=
  h.eventually_mk_curveVelocity_right.mono fun _ hs ↦ congrArg TotalSpace.proj hs

theorem of_le (h : IsClampedCurveVariation I n F a b) (hmn : m ≤ n) :
    IsClampedCurveVariation I m F a b := ⟨fun _ ht ↦ (h.contMDiffAt ht).of_le hmn, h.2.1, h.2.2⟩

/-- Every `C^n` clamped curve variation is a `C^n` fixed-endpoint variation. -/
theorem isFixedEndpointVariation (h : IsClampedCurveVariation I n F a b) :
    IsFixedEndpointVariation I n F a b :=
  ⟨h.1, h.eventually_apply_left, h.eventually_apply_right⟩

theorem contMDiffAt_apply_zero (h : IsClampedCurveVariation I n F a b)
    {t : ℝ} (ht : t ∈ uIcc a b) : ContMDiffAt 𝓘(ℝ, ℝ) I n (F 0) t :=
  h.isFixedEndpointVariation.contMDiffAt_apply_zero ht

theorem variationField_left_eq_zero (h : IsClampedCurveVariation I n F a b) :
    variationField I F a = 0 := h.isFixedEndpointVariation.variationField_left_eq_zero

theorem variationField_right_eq_zero (h : IsClampedCurveVariation I n F a b) :
    variationField I F b = 0 := h.isFixedEndpointVariation.variationField_right_eq_zero
end IsClampedCurveVariation

@[simp] theorem isClampedCurveVariation_const_iff {n : WithTop ℕ∞} {γ : ℝ → M} {a b : ℝ} :
    IsClampedCurveVariation I n (fun _ ↦ γ) a b ↔
      ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t :=
  ⟨fun h _ ht ↦ h.contMDiffAt_apply_zero ht, fun h ↦
    ⟨fun t ht ↦ (h t ht).comp (0, t) contDiff_snd.contMDiff.contMDiffAt,
      .of_forall fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩⟩

section ClampedCovariantDeriv
variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

private theorem alongCurve_variationField_eq_zero_of_clamped_at
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (hcov : cov.IsTorsionFree)
    {F : ℝ → ℝ → M} {c : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, c))
    (hc : ∀ᶠ s in 𝓝 0, TotalSpace.mk' E (F s c) (curveVelocity I (F s) c) =
      TotalSpace.mk' E (F 0 c) (curveVelocity I (F 0) c)) :
    alongCurve cov (F 0) (variationField I F) c = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [variationField_def, alongCurve_curveVelocity_comm cov hcov (f := F) (u := 0) (v := c)
    (by rwa [minSmoothness_of_isRCLikeNormedField])]
  obtain ⟨U, hU_sub, hUo, h0U⟩ := _root_.mem_nhds_iff.mp hc
  have htot := totalSpace_alongCurveWithin_eq_of_eqOn cov (γ₁ := fun s ↦ F s c)
    (γ₂ := fun _ : ℝ ↦ F 0 c) (V₁ := fun s ↦ curveVelocity I (F s) c)
    (V₂ := fun _ : ℝ ↦ curveVelocity I (F 0) c) (s := U) (fun _ hs ↦ hU_sub hs) h0U
  have hconst0 : HasDerivAt (fun _ : ℝ ↦ curveVelocity I (F 0) c)
      (0 : TangentSpace I (F 0 c)) 0 := by
    let _ : NormedAddCommGroup (TangentSpace I (F 0 c)) := inferInstanceAs (NormedAddCommGroup E)
    let _ : NormedSpace ℝ (TangentSpace I (F 0 c)) := inferInstanceAs (NormedSpace ℝ E)
    exact hasDerivAt_const 0 (curveVelocity I (F 0) c)
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds h0U),
    alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds h0U),
    alongCurve_const_of_hasDerivAt cov (F 0 c) hconst0] at htot
  exact TotalSpace.mk_inj.mp htot

/-- For any torsion-free `cov` and `C^n` clamped variation `F` (`2 ≤ n`), `D_t V(a) = 0`. -/
theorem IsClampedCurveVariation.alongCurve_variationField_left_eq_zero
    {n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (hcov : cov.IsTorsionFree)
    (h : IsClampedCurveVariation I n F a b) (hn : 2 ≤ n) :
    alongCurve cov (F 0) (variationField I F) a = 0 :=
  alongCurve_variationField_eq_zero_of_clamped_at cov hcov
    ((h.contMDiffAt left_mem_uIcc).of_le hn) h.eventually_mk_curveVelocity_left

/-- For any torsion-free `cov` and `C^n` clamped variation `F` (`2 ≤ n`), `D_t V(b) = 0`. -/
theorem IsClampedCurveVariation.alongCurve_variationField_right_eq_zero
    {n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (hcov : cov.IsTorsionFree)
    (h : IsClampedCurveVariation I n F a b) (hn : 2 ≤ n) :
    alongCurve cov (F 0) (variationField I F) b = 0 :=
  alongCurve_variationField_eq_zero_of_clamped_at cov hcov
    ((h.contMDiffAt right_mem_uIcc).of_le hn) h.eventually_mk_curveVelocity_right
end ClampedCovariantDeriv
end ClampedVariation

/-! ### 3. First variation of curve bienergy and potential-augmented bienergy -/

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section VarFieldReg
variable [IsManifold I ∞ M]
private theorem contMDiffAt_variationField_of_contMDiffAt {F : ℝ → ℝ → M} {m : ℕ∞ω} {r : ℝ}
    (h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (m + 1) (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun q ↦ TotalSpace.mk' E (F 0 q) (variationField I F q)) r := by
  have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (m + 1) (fun z : ℝ × ℝ ↦ F z.2 z.1) (r, 0) :=
    ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2) (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (r, 0)
      h (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
  exact (ContMDiffAt.comp
    (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1) (curveVelocity I (fun q ↦ F q z.1) z.2))
    (f := fun q : ℝ ↦ (q, (0 : ℝ))) r
    (hswapF.contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a) (m := m) le_rfl)
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := m) (0 : ℝ))).contMDiffAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [variationField_apply])
end VarFieldReg

section PotentialVariation
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **First variation of the potential integral `s ↦ ∫_a^b U(F s t) dt`.** -/
theorem hasDerivAt_integral_potential {U : M → ℝ} {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hU : ∀ t ∈ uIcc a b, ContMDiffAt I 𝓘(ℝ) 1 U (F 0 t)) :
    HasDerivAt (fun s ↦ ∫ t in a..b, U (F s t))
      (∫ t in a..b, inner ℝ (variationField I F t) (mgradient I U (F 0 t))) 0 := by
  obtain ⟨Uo, Wo, hUo, hWo, h0U, hW_sub, hUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (1 : ℕ∞ω)) (by simp)
      (fun t ht ↦ (hU t ht).comp (0, t) (hF t ht))
  have hUVo : IsOpen (Uo ×ˢ Wo) := hUo.prod hWo
  have hG : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ U (F z.1 z.2)) (Uo ×ˢ Wo) :=
    contMDiffOn_iff_contDiffOn.mp hUW
  obtain ⟨_, hGd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hG
    (prod_mono (singleton_subset_iff.mpr h0U) hW_sub)
  refine hGd.congr_deriv (intervalIntegral.integral_congr fun t ht ↦ ?_)
  have hs1 : HasDerivAt (fun s : ℝ ↦ U (F s t))
      (fderiv ℝ (fun z : ℝ × ℝ ↦ U (F z.1 z.2)) (0, t) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) (0 : ℝ)
      (((hG.differentiableOn one_ne_zero (0, t) ⟨h0U, hW_sub ht⟩).differentiableAt
        (hUVo.mem_nhds ⟨h0U, hW_sub ht⟩)).hasFDerivAt)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
  have hFt : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    ((hF t ht).comp 0 (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_left (n := 1) t)).contMDiffAt).mdifferentiableAt one_ne_zero
  have hs2 : HasDerivAt (fun s : ℝ ↦ U (F s t))
      (mvfderiv I U (F 0 t) (curveVelocity I (fun s ↦ F s t) 0)) 0 :=
    hasDerivAt_comp_curve ((hU t ht).mdifferentiableAt one_ne_zero) (hasMFDerivAt_curveVelocity hFt)
  rw [hs1.unique hs2, ← variationField_apply F t, inner_mgradient_right]
end PotentialVariation

section AlongCurveReg
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiffOn_alongCurveWithin_lc (n : ℕ∞)
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1) (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurveWithin (leviCivitaConnection I M) γ V s r)) s := by
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (n + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := n) (leviCivitaConnection I M) γ V
    (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)) hs hV
end AlongCurveReg

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiffAt_acceleration_snd {F : ℝ → ℝ → M} {s₀ t₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s₀, t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2)
        (acceleration (leviCivitaConnection I M) (F z.1) z.2)) (s₀, t₀) := by
  let cov := leviCivitaConnection I M
  let e := trivializationAt E (TangentSpace I) (F s₀ t₀)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap (finBasis ℝ E) hcov
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hbase : F s₀ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F s₀ t₀) (F z.1 z.2)
  have hφ4 : ContDiffAt ℝ 4 φ (s₀, t₀) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F s₀ t₀))).comp (s₀, t₀) hf)
  have hφ_t : ContDiffAt ℝ 3 (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) (s₀, t₀) :=
    (hφ4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hφ_tt : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1)) (s₀, t₀) :=
    (hφ_t.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hΓ_z : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ Γ (F z.1 z.2)) (s₀, t₀) :=
    contMDiffAt_iff_contDiffAt.mp
      ((((contMDiffOn_christoffelMap (n := ∞) (finBasis ℝ E) hcov).contMDiffAt
        (e.open_baseSet.mem_nhds hbase)).of_le (by simp)).comp (s₀, t₀) (hf.of_le (by norm_num)))
  have hcoord : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1) +
        Γ (F z.1 z.2) (fderiv ℝ φ z (0, 1)) (fderiv ℝ φ z (0, 1))) (s₀, t₀) :=
    hφ_tt.add ((hΓ_z.clm_apply (hφ_t.of_le (by norm_num))).clm_apply (hφ_t.of_le (by norm_num)))
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hf.of_le (by norm_num), contMDiffAt_iff_contDiffAt.mpr (hcoord.congr_of_eventuallyEq ?_)⟩
  let S4 := {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) z}
  obtain ⟨w₁, hw₁, hφw⟩ := hφ4.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨w₂, hw₂, hφtw⟩ := hφ_t.contDiffOn (m := 1) (by norm_num) (by simp)
  have hdiff_ev : ∀ᶠ z in 𝓝 (s₀, t₀), DifferentiableAt ℝ φ z ∧
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z :=
    ((hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw₁).and
      ((hφtw.differentiableOn one_ne_zero).eventually_differentiableAt hw₂)
  obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := mem_nhds_prod_iff.mp <| Filter.inter_mem
    (Filter.inter_mem ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hf) hdiff_ev)
    (hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase))
  obtain ⟨Uo, hUo_sub, hUo_open, hsUo⟩ := _root_.mem_nhds_iff.mp hU_nhds
  obtain ⟨Vo, hVo_sub, hVo_open, htVo⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hUVo : Uo ×ˢ Vo ⊆ (S4 ∩ {z : ℝ × ℝ | DifferentiableAt ℝ φ z ∧
      DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z}) ∩
      {z : ℝ × ℝ | F z.1 z.2 ∈ e.baseSet} := (prod_mono hUo_sub hVo_sub).trans hUV
  filter_upwards [(hUo_open.prod hVo_open).mem_nhds ⟨hsUo, htVo⟩] with z hz
  have hz' := hUVo hz
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (F z.1) Vo := fun r hr ↦ by
    have hzr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun w : ℝ × ℝ ↦ F w.1 w.2) (z.1, r) :=
      (hUVo (show (z.1, r) ∈ Uo ×ˢ Vo from ⟨hz.1, hr⟩)).1.1
    exact ((hzr.of_le (by norm_num)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) z.1)).contMDiffAt)
      |>.contMDiffWithinAt
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz'.2,
    ← accelerationWithin_of_mem_nhds cov (F z.1) (hVo_open.mem_nhds hz.2),
    accelerationWithin_eq_symmL cov (F z.1) hVo_open.uniqueDiffOn hcurve hz.2 hz'.2,
    e.continuousLinearMapAt_symmL (R := ℝ) hz'.2]
  have hd1 : derivWithin (extChartAt I (F s₀ t₀) ∘ F z.1) Vo =ᶠ[𝓝 z.2]
      fun r ↦ fderiv ℝ φ (z.1, r) (0, 1) := by
    filter_upwards [hVo_open.mem_nhds hz.2] with r hr
    rw [derivWithin_of_mem_nhds (hVo_open.mem_nhds hr), Function.comp_def]
    exact ((hUVo (show (z.1, r) ∈ Uo ×ˢ Vo from ⟨hz.1, hr⟩)).1.2.1.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_prodMk_right z.1 r)).deriv
  have hpathz : HasDerivAt (fun q : ℝ ↦ (z.1, q)) (0, 1) z.2 :=
    hasDerivAt_prodMk_right z.1 z.2
  have hd0 : derivWithin (extChartAt I (F s₀ t₀) ∘ F z.1) Vo z.2 = fderiv ℝ φ z (0, 1) := by
    rw [derivWithin_of_mem_nhds (hVo_open.mem_nhds hz.2), Function.comp_def]
    exact (hz'.1.2.1.hasFDerivAt.comp_hasDerivAt z.2 hpathz).deriv
  have hd2 : deriv (fun r ↦ fderiv ℝ φ (z.1, r) (0, 1)) z.2 =
      fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (z.1, q)) z.2 hz'.1.2.2.hasFDerivAt hpathz).deriv
  rw [derivWithin_of_mem_nhds (hVo_open.mem_nhds hz.2), hd1.deriv_eq, hd2, hd0]

/-- **Pointwise transverse derivative of half the squared acceleration.** -/
theorem hasDerivAt_half_norm_sq_acceleration {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ ‖acceleration (leviCivitaConnection I M) (F s) t‖ ^ 2 / 2)
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0)
          (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F)) t)
          (acceleration (leviCivitaConnection I M) (F 0) t) +
        inner ℝ (variationField I F t)
          ((leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) 0 := by
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, V, _, hVo, h0U, htV, hUV⟩ :=
    isOpen_prod_iff.mp (TauCeti.isOpen_setOfPred_contMDiffAt (by simp)) 0 t hf
  let T : ∀ s r : ℝ, TangentSpace I (F s r) := fun s r ↦ curveVelocity I (F s) r
  have hA_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ F s t) (fun s ↦ acceleration cov (F s) t) (F 0 t)) 0 :=
    differentiableAt_sectionCoord (fun s ↦ F s t) _
      (((contMDiffAt_acceleration_snd hf).comp 0 (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_left (n := 2) t)).contMDiffAt).mdifferentiableAt two_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hcurve0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    ((hf.of_le (by norm_num)).comp 0 (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_left (n := 2) t)).contMDiffAt).mdifferentiableAt two_ne_zero
  have hprod := (hm.hasDerivAt_inner_alongCurve hcurve0 hA_coord hA_coord).div_const 2
  rw [show (fun s ↦ inner ℝ (acceleration cov (F s) t) (acceleration cov (F s) t) / 2) =
      fun s ↦ ‖acceleration cov (F s) t‖ ^ 2 / 2 from
    funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]] at hprod
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := T) (u := 0)
    (v := t) ((hf.contMDiffAt_curveVelocity_snd (m := 3) (by norm_num)).of_le (by norm_num))
  rw [show (fun q ↦ alongCurve cov (F q) (T q) t) = fun q ↦ acceleration cov (F q) t from
    funext fun q ↦ (acceleration_def cov (F q) t).symm] at hcomm
  have hDtDs :
      alongCurve cov (F 0) (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ T q r) 0) t =
        alongCurve cov (F 0) (alongCurve cov (F 0) (variationField I F)) t :=
    alongCurve_congr cov (F 0) _ <| by
      filter_upwards [hVo.mem_nhds htV] with r hr
      rw [variationField_def]
      exact (alongCurve_curveVelocity_comm cov htor (f := F) (u := 0) (v := r)
        ((hUV ⟨h0U, hr⟩).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))).symm
  have hcurv : inner ℝ (cov.curvatureTensor (F 0 t) (curveVelocity I (fun q ↦ F q t) 0)
        (curveVelocity I (F 0) t) (T 0 t)) (acceleration cov (F 0) t) =
      inner ℝ (variationField I F t) (cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
        (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) := by
    dsimp only [T]
    rw [← variationField_apply F t,
      hm.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I),
      hm.inner_curvatureTensor_eq_neg, cov.curvatureTensor_antisymm, LinearMap.neg_apply,
      inner_neg_right, neg_neg, real_inner_comm]
  refine hprod.congr_deriv ?_
  calc (inner ℝ (cov.alongCurve (fun s ↦ F s t) (fun s ↦ acceleration cov (F s) t) 0)
          (acceleration cov (F 0) t) + inner ℝ (acceleration cov (F 0) t)
          (cov.alongCurve (fun s ↦ F s t) (fun s ↦ acceleration cov (F s) t) 0)) / 2
      = inner ℝ (cov.alongCurve (fun s ↦ F s t) (fun s ↦ acceleration cov (F s) t) 0)
          (acceleration cov (F 0) t) := by rw [real_inner_comm (acceleration cov (F 0) t)]; ring
    _ = inner ℝ (cov.curvatureTensor (F 0 t) (curveVelocity I (fun q ↦ F q t) 0)
            (curveVelocity I (F 0) t) (T 0 t) +
          cov.alongCurve (F 0) (cov.alongCurve (F 0) (variationField I F)) t)
          (acceleration cov (F 0) t) := by rw [sub_eq_iff_eq_add.mp hcomm, hDtDs]
    _ = _ := by rw [inner_add_left, hcurv, add_comm]

private theorem contMDiffOn_within_bienergy_el_lift {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (accelerationWithin (leviCivitaConnection I M) γ s r)) s ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin (leviCivitaConnection I M) γ
        (accelerationWithin (leviCivitaConnection I M) γ s) s r)) s ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ
          (accelerationWithin (leviCivitaConnection I M) γ s) s) s r)) s ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r)
        (curveBitensionWithin I (leviCivitaConnection I M) γ s r)) s := by
  let cov := leviCivitaConnection I M
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 3) (by norm_num) hs.uniqueMDiffOn).congr
      fun r _ ↦ (curveVelocityLiftWithin_apply γ s r).symm
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (accelerationWithin cov γ s r)) s :=
    (contMDiffOn_alongCurveWithin_lc 2 hs hvel).congr fun _ _ ↦ by rw [← accelerationWithin_def]
  have hDA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurveWithin cov γ (accelerationWithin cov γ s) s r)) s :=
    contMDiffOn_alongCurveWithin_lc 1 hs hA
  have hD2A : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurveWithin cov γ (alongCurveWithin cov γ (accelerationWithin cov γ s) s) s r)) s :=
    contMDiffOn_alongCurveWithin_lc 0 hs hDA
  have hR := contMDiffOn_curvatureTensor_sectionAlong cov (hA.of_le zero_le_two)
    (hvel.of_le (by norm_num)) (hvel.of_le (by norm_num))
  exact ⟨hA, hDA, hD2A, (hD2A.add_sectionAlong hR).congr fun _ _ ↦ by
    rw [curveBitensionWithin_eq_iterated_alongCurveWithin_add_curvature cov]⟩

private theorem contMDiffOn_open_bienergy_el_lift {γ : ℝ → M} {W : Set ℝ} (hWo : IsOpen W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ W) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (acceleration (leviCivitaConnection I M) γ r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurve (leviCivitaConnection I M) γ (acceleration (leviCivitaConnection I M) γ) r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve (leviCivitaConnection I M) γ
        (alongCurve (leviCivitaConnection I M) γ
          (acceleration (leviCivitaConnection I M) γ)) r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (curveBitension I (leviCivitaConnection I M) γ r)) W := by
  let cov := leviCivitaConnection I M
  obtain ⟨hA, hDA, hD2A, hBT⟩ := contMDiffOn_within_bienergy_el_lift hWo.uniqueDiffOn hγ
  have hA_eq : ∀ q ∈ W, accelerationWithin cov γ W q = acceleration cov γ q :=
    fun _ hq ↦ accelerationWithin_of_mem_nhds cov γ (hWo.mem_nhds hq)
  have hDA_eq : ∀ q ∈ W, alongCurveWithin cov γ (accelerationWithin cov γ W) W q =
      alongCurve cov γ (acceleration cov γ) q := fun q hq ↦
    (alongCurveWithin_of_mem_nhds cov γ _ (hWo.mem_nhds hq)).trans
      (alongCurve_congr cov γ _ (eventually_of_mem (hWo.mem_nhds hq) hA_eq))
  have hD2A_eq : ∀ q ∈ W,
      alongCurveWithin cov γ (alongCurveWithin cov γ (accelerationWithin cov γ W) W) W q =
        alongCurve cov γ (alongCurve cov γ (acceleration cov γ)) q := fun q hq ↦
    (alongCurveWithin_of_mem_nhds cov γ _ (hWo.mem_nhds hq)).trans
      (alongCurve_congr cov γ _ (eventually_of_mem (hWo.mem_nhds hq) hDA_eq))
  exact ⟨hA.congr fun r hr ↦ by rw [hA_eq r hr], hDA.congr fun r hr ↦ by rw [hDA_eq r hr],
    hD2A.congr fun r hr ↦ by rw [hD2A_eq r hr],
    hBT.congr fun r hr ↦ by rw [curveBitensionWithin_of_mem_nhds I cov (hWo.mem_nhds hr)]⟩

/-- **General first variation formula for `curveBienergy` with endpoint boundary terms.** -/
theorem hasDerivAt_curveBienergy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ curveBienergy I (F s) a b)
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) b)
          (acceleration (leviCivitaConnection I M) (F 0) b) -
        inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) a)
          (acceleration (leviCivitaConnection I M) (F 0) a) -
        (inner ℝ (variationField I F b)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) b) -
          inner ℝ (variationField I F a)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) a)) +
        ∫ t in a..b, inner ℝ (variationField I F t)
          (alongCurve (leviCivitaConnection I M) (F 0)
              (alongCurve (leviCivitaConnection I M) (F 0)
                (acceleration (leviCivitaConnection I M) (F 0))) t +
            (leviCivitaConnection I M).curvatureTensor (F 0 t)
              (acceleration (leviCivitaConnection I M) (F 0) t)
              (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) 0 := by
  let cov := leviCivitaConnection I M
  let V := variationField I F
  let A := acceleration cov (F 0)
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp) hF
  have hUVo : IsOpen (U ×ˢ W) := hUo.prod hWo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUW.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (acceleration cov (F z.1) z.2) (acceleration cov (F z.1) z.2)
  have hG : ContDiffOn ℝ 2 G (U ×ˢ W) := by
    have : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hA_surf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 2
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (acceleration cov (F z.1) z.2)) (U ×ˢ W) :=
      fun z hz ↦ (contMDiffAt_acceleration_snd (hsurf hz.1 hz.2)).contMDiffWithinAt
    exact contMDiffOn_iff_contDiffOn.mp
      (ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
        hA_surf hA_surf)
  have hbienergy_ev : (fun s ↦ curveBienergy I (F s) a b) =ᶠ[𝓝 0]
      fun s ↦ (∫ t in a..b, G (s, t)) / 2 := by
    filter_upwards with s
    rw [curveBienergy_def]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm
  obtain ⟨_, hGd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo
    (hG.of_le (by norm_num)) (prod_mono (singleton_subset_iff.mpr h0U) hW_sub)
  have hmain : HasDerivAt (fun s ↦ curveBienergy I (F s) a b)
      ((∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) / 2) 0 :=
    (hGd.div_const 2).congr_of_eventuallyEq hbienergy_ev
  have hG_pt : ∀ t ∈ W, fderiv ℝ G (0, t) (1, 0) / 2 =
      inner ℝ (alongCurve cov (F 0) (alongCurve cov (F 0) V) t) (A t) +
        inner ℝ (V t) (cov.curvatureTensor (F 0 t) (A t)
          (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) := fun t ht ↦ by
    have hGs : HasDerivAt (fun s ↦ G (s, t) / 2) (fderiv ℝ G (0, t) (1, 0) / 2) 0 :=
      (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
        (((hG.differentiableOn (by norm_num) (0, t) ⟨h0U, ht⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, ht⟩)).hasFDerivAt)
        (hasDerivAt_prodMk_left (0 : ℝ) t)).div_const 2
    rw [show (fun s ↦ G (s, t) / 2) = fun s ↦ ‖acceleration cov (F s) t‖ ^ 2 / 2 from
      funext fun _ ↦ by dsimp only [G]; rw [real_inner_self_eq_norm_sq]] at hGs
    exact hGs.unique (hasDerivAt_half_norm_sq_acceleration (hsurf h0U ht))
  have hV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3 (fun r ↦ TotalSpace.mk' E (F 0 r) (V r)) W :=
    fun r hr ↦ (contMDiffAt_variationField_of_contMDiffAt (m := 3) (hsurf h0U hr)).contMDiffWithinAt
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 4 (F 0) W := fun r hr ↦
    ((hsurf h0U hr).comp r (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt).contMDiffWithinAt
  have hDV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) V r)) W :=
    (contMDiffOn_alongCurveWithin_lc 2 hWo.uniqueDiffOn hV_on).congr
      fun _ hr ↦ by rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hD2V_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) (alongCurve cov (F 0) V) r)) W :=
    (contMDiffOn_alongCurveWithin_lc 1 hWo.uniqueDiffOn hDV_on).congr
      fun _ hr ↦ by rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  obtain ⟨hA_on, hDA_on, hD2A_on, hBT_on⟩ := contMDiffOn_open_bienergy_el_lift hWo hF0_on
  set B : ℝ → ℝ := fun r ↦
    inner ℝ (alongCurve cov (F 0) V r) (A r) - inner ℝ (V r) (alongCurve cov (F 0) A r)
  have hB_deriv : ∀ r ∈ W, HasDerivAt B
      (inner ℝ (alongCurve cov (F 0) (alongCurve cov (F 0) V) r) (A r) -
        inner ℝ (V r) (alongCurve cov (F 0) (alongCurve cov (F 0) A) r)) r := fun r hr ↦ by
    have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 r)
    have hF0_md := ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt (by norm_num)
    exact ((hm.hasDerivAt_inner_alongCurve hF0_md
      (differentiableAt_sectionCoord (F 0) _
        (((hDV_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt (by norm_num)) hbase)
      (differentiableAt_sectionCoord (F 0) _
        (((hA_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt (by norm_num)) hbase)).sub
      (hm.hasDerivAt_inner_alongCurve hF0_md
        (differentiableAt_sectionCoord (F 0) _
          (((hV_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt (by norm_num)) hbase)
        (differentiableAt_sectionCoord (F 0) _
          (((hDA_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt one_ne_zero) hbase)))
      |>.congr_deriv (by ring)
  have hint_B' : IntervalIntegrable
      (fun t ↦ inner ℝ (alongCurve cov (F 0) (alongCurve cov (F 0) V) t) (A t) -
        inner ℝ (V t) (alongCurve cov (F 0) (alongCurve cov (F 0) A) t)) volume a b :=
    (((continuousOn_inner_sectionAlong hD2V_on.continuousOn hA_on.continuousOn).sub
      (continuousOn_inner_sectionAlong hV_on.continuousOn hD2A_on.continuousOn)).mono
      hW_sub).intervalIntegrable
  have hint_EL : IntervalIntegrable
      (fun t ↦ inner ℝ (V t) (alongCurve cov (F 0) (alongCurve cov (F 0) A) t +
        cov.curvatureTensor (F 0 t) (A t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t))) volume a b :=
    ((continuousOn_inner_sectionAlong hV_on.continuousOn (hBT_on.congr fun r _ ↦
      congrArg (TotalSpace.mk' E (F 0 r))
        (curveBitension_eq_iterated_alongCurve_add_curvature cov (F 0) r).symm).continuousOn).mono
      hW_sub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hB_deriv t (hW_sub ht)) hint_B'
  refine hmain.congr_deriv ?_
  calc (∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) / 2
      = ∫ t in a..b, fderiv ℝ G (0, t) (1, 0) / 2 := (intervalIntegral.integral_div 2 _).symm
    _ = ∫ t in a..b, ((inner ℝ (alongCurve cov (F 0) (alongCurve cov (F 0) V) t) (A t) -
            inner ℝ (V t) (alongCurve cov (F 0) (alongCurve cov (F 0) A) t)) +
          inner ℝ (V t) (alongCurve cov (F 0) (alongCurve cov (F 0) A) t +
            cov.curvatureTensor (F 0 t) (A t) (curveVelocity I (F 0) t)
              (curveVelocity I (F 0) t))) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [hG_pt t (hW_sub ht), inner_add_right]; ring
    _ = _ := by rw [intervalIntegral.integral_add hint_B' hint_EL, hFTC]; dsimp only [B]; ring

/-- **General first variation of `curveBienergy` written via `curveBitension`.** -/
theorem hasDerivAt_curveBienergy_curveBitension {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ curveBienergy I (F s) a b)
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) b)
          (acceleration (leviCivitaConnection I M) (F 0) b) -
        inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) a)
          (acceleration (leviCivitaConnection I M) (F 0) a) -
        (inner ℝ (variationField I F b)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) b) -
          inner ℝ (variationField I F a)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) a)) +
        ∫ t in a..b, inner ℝ (variationField I F t)
          (curveBitension I (leviCivitaConnection I M) (F 0) t)) 0 :=
  (hasDerivAt_curveBienergy hF).congr_deriv <| congrArg _ <|
    intervalIntegral.integral_congr fun _ _ ↦ by
      rw [curveBitension_eq_iterated_alongCurve_add_curvature (leviCivitaConnection I M)]

/-- **General first variation formula for `curvePotentialBienergy` with boundary terms.** -/
theorem hasDerivAt_curvePotentialBienergy {U : M → ℝ} {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hU : ∀ t ∈ uIcc a b, ContMDiffAt I 𝓘(ℝ) 1 U (F 0 t)) :
    HasDerivAt (fun s ↦ curvePotentialBienergy I U (F s) a b)
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) b)
          (acceleration (leviCivitaConnection I M) (F 0) b) -
        inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) a)
          (acceleration (leviCivitaConnection I M) (F 0) a) -
        (inner ℝ (variationField I F b)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) b) -
          inner ℝ (variationField I F a)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0)) a)) +
        ∫ t in a..b, inner ℝ (variationField I F t)
          (alongCurve (leviCivitaConnection I M) (F 0)
              (alongCurve (leviCivitaConnection I M) (F 0)
                (acceleration (leviCivitaConnection I M) (F 0))) t +
            (leviCivitaConnection I M).curvatureTensor (F 0 t)
              (acceleration (leviCivitaConnection I M) (F 0) t)
              (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
            mgradient I U (F 0 t))) 0 := by
  refine ((hasDerivAt_curveBienergy hF).add
    (hasDerivAt_integral_potential (fun t ht ↦ (hF t ht).of_le (by norm_num)) hU)).congr_deriv ?_
  obtain ⟨U₀, W₀, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp) hF
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 4 (F 0) W₀ := fun r hr ↦
    (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
      |>.contMDiffWithinAt
  have hV_cont : ContinuousOn (fun r ↦ TotalSpace.mk' E (F 0 r) (variationField I F r))
      (uIcc a b) := fun r hr ↦
    (contMDiffAt_variationField_of_contMDiffAt (m := 1)
      ((hF r hr).of_le (by norm_num))).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I M) (F 0)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0))) t +
          (leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) volume a b :=
    (continuousOn_inner_sectionAlong hV_cont
      (((contMDiffOn_open_bienergy_el_lift hWo hF0_on).2.2.2.congr fun r _ ↦
        congrArg (TotalSpace.mk' E (F 0 r)) (curveBitension_eq_iterated_alongCurve_add_curvature
          (leviCivitaConnection I M) (F 0) r).symm).continuousOn.mono hW_sub)).intervalIntegrable
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hg : ContinuousOn (fun t ↦ TotalSpace.mk' E (F 0 t) (mgradient I U (F 0 t))) (uIcc a b) :=
    fun t ht ↦ (((contMDiffAt_mgradient (n := 0) (by simpa using hU t ht)).comp t
      (((hF t ht).of_le (by simp)).comp t (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_right (n := 0) (0 : ℝ))).contMDiffAt)).continuousAt.continuousWithinAt)
  have hint2 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t) (mgradient I U (F 0 t))) volume a b :=
    (continuousOn_inner_sectionAlong hV_cont hg).intervalIntegrable
  rw [add_assoc, ← intervalIntegral.integral_add hint1 hint2]
  exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ (inner_add_right _ _ _).symm)

/-- **First variation of `curveBienergy` for a `C⁴` clamped variation.** -/
theorem IsClampedCurveVariation.hasDerivAt_curveBienergy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : IsClampedCurveVariation I 4 F a b) :
    HasDerivAt (fun s ↦ curveBienergy I (F s) a b)
      (∫ t in a..b, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I M) (F 0)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0))) t +
          (leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) 0 := by
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  refine (TauCeti.Manifold.hasDerivAt_curveBienergy fun _ ht ↦ hF.contMDiffAt ht).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero,
    hF.alongCurve_variationField_left_eq_zero (leviCivitaConnection I M) htor (by norm_num),
    hF.alongCurve_variationField_right_eq_zero (leviCivitaConnection I M) htor (by norm_num)]
  simp

/-- **First variation of `curveBienergy` for a `C⁴` clamped variation via `curveBitension`.** -/
theorem IsClampedCurveVariation.hasDerivAt_curveBienergy_curveBitension
    {F : ℝ → ℝ → M} {a b : ℝ} (hF : IsClampedCurveVariation I 4 F a b) :
    HasDerivAt (fun s ↦ curveBienergy I (F s) a b)
      (∫ t in a..b, inner ℝ (variationField I F t)
        (curveBitension I (leviCivitaConnection I M) (F 0) t)) 0 :=
  hF.hasDerivAt_curveBienergy.congr_deriv <| intervalIntegral.integral_congr fun _ _ ↦ by
    rw [curveBitension_eq_iterated_alongCurve_add_curvature (leviCivitaConnection I M)]

/-- **First variation of `curvePotentialBienergy` for a `C⁴` clamped variation.** -/
theorem IsClampedCurveVariation.hasDerivAt_curvePotentialBienergy
    {U : M → ℝ} {F : ℝ → ℝ → M} {a b : ℝ} (hF : IsClampedCurveVariation I 4 F a b)
    (hU : ∀ t ∈ uIcc a b, ContMDiffAt I 𝓘(ℝ) 1 U (F 0 t)) :
    HasDerivAt (fun s ↦ curvePotentialBienergy I U (F s) a b)
      (∫ t in a..b, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I M) (F 0)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0))) t +
          (leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
          mgradient I U (F 0 t))) 0 := by
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  refine (TauCeti.Manifold.hasDerivAt_curvePotentialBienergy
    (fun _ ht ↦ hF.contMDiffAt ht) hU).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero,
    hF.alongCurve_variationField_left_eq_zero (leviCivitaConnection I M) htor (by norm_num),
    hF.alongCurve_variationField_right_eq_zero (leviCivitaConnection I M) htor (by norm_num)]
  simp

end FirstVariation

/-! ### 4. Clamped variation construction and Euler--Lagrange equivalence -/

section EulerLagrange

section CriticalDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A curve `γ : ℝ → M` is **`C^n` clamped-critical for `curvePotentialBienergy I U · a b`** when
`γ` is `C^n` on `uIcc a b` and `s ↦ curvePotentialBienergy I U (F s) a b` has derivative `0` at
`s = 0` for every `C^n` clamped variation `F` with `F 0 = γ`. -/
def IsPotentialCubicCritical (n : WithTop ℕ∞) (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
    ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
      HasDerivAt (fun s ↦ curvePotentialBienergy I U (F s) a b) 0 0

theorem isPotentialCubicCritical_def
    (n : WithTop ℕ∞) (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsPotentialCubicCritical I n U γ a b ↔
      (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
        ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
          HasDerivAt (fun s ↦ curvePotentialBienergy I U (F s) a b) 0 0 := Iff.rfl

@[grind =] theorem isPotentialCubicCritical_iff_def
    (n : WithTop ℕ∞) (U : M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsPotentialCubicCritical I n U γ a b ↔
      (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
        ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
          HasDerivAt (fun s ↦ curvePotentialBienergy I U (F s) a b) 0 0 := Iff.rfl

variable (I) in
/-- A curve `γ : ℝ → M` is **`C^n` clamped-critical for `curveBienergy I · a b`** when `γ` is
`C^n` on `uIcc a b` and `s ↦ curveBienergy I (F s) a b` has derivative `0` at `s = 0` for every
`C^n` clamped variation `F` with `F 0 = γ`. -/
def IsRiemannianCubicCritical (n : WithTop ℕ∞) (γ : ℝ → M) (a b : ℝ) : Prop :=
  (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
    ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
      HasDerivAt (fun s ↦ curveBienergy I (F s) a b) 0 0

theorem isRiemannianCubicCritical_def (n : WithTop ℕ∞) (γ : ℝ → M) (a b : ℝ) :
    IsRiemannianCubicCritical I n γ a b ↔
      (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
        ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
          HasDerivAt (fun s ↦ curveBienergy I (F s) a b) 0 0 := Iff.rfl

@[grind =] theorem isRiemannianCubicCritical_iff_def
    (n : WithTop ℕ∞) (γ : ℝ → M) (a b : ℝ) :
    IsRiemannianCubicCritical I n γ a b ↔
      (∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) ∧
        ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
          HasDerivAt (fun s ↦ curveBienergy I (F s) a b) 0 0 := Iff.rfl

@[simp] theorem isPotentialCubicCritical_zero_iff (n : WithTop ℕ∞) (γ : ℝ → M) (a b : ℝ) :
    IsPotentialCubicCritical I n (fun _ : M ↦ (0 : ℝ)) γ a b ↔
      IsRiemannianCubicCritical I n γ a b := by
  simp [isPotentialCubicCritical_def, isRiemannianCubicCritical_def]
end CriticalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every geodesic on `uIoo a b` that is `C^n` (`4 ≤ n`) on `uIcc a b` is clamped-critical for
`curveBienergy`. -/
theorem IsGeodesicCurveOn.isRiemannianCubicCritical {n : WithTop ℕ∞} (hn : 4 ≤ n)
    {γ : ℝ → M} {a b : ℝ} (hgeo : IsGeodesicCurveOn I γ (uIoo a b))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsRiemannianCubicCritical I n γ a b := by
  refine ⟨hγ, fun F hF0 hF ↦ ?_⟩; subst hF0
  refine (hF.of_le hn).hasDerivAt_curveBienergy.congr_deriv ?_
  have hacc := ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hgeo).2
  refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
    intervalIntegral.integral_zero
  have hd1 : ∀ᶠ r in 𝓝 t, alongCurve (leviCivitaConnection I M) (F 0)
      (acceleration (leviCivitaConnection I M) (F 0)) r = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (alongCurve_congr _ (F 0) _
      (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun q hq ↦ hacc q hq)).trans
      (alongCurve_zero _ (F 0) r)
  rw [alongCurve_congr _ (F 0) _ hd1, alongCurve_zero, hacc t ht, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, inner_zero_right]

section Boundaryless
variable [hBoundaryless : I.Boundaryless]

private theorem mk_curveVelocity_exponentialVariation_eq_of_eq_zero
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {c : ℝ}
    (hWc : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) c)
    (hW0 : W c = 0) (hDW0 : alongCurve (leviCivitaConnection I M) γ W c = 0) (s : ℝ) :
    TotalSpace.mk' E (exponentialVariation I γ W s c)
        (curveVelocity I (exponentialVariation I γ W s) c) =
      TotalSpace.mk' E (exponentialVariation I γ W 0 c)
        (curveVelocity I (exponentialVariation I γ W 0) c) := by
  let Φ : TangentBundle I M → M := fun z ↦ riemannianExp I M z.proj z.snd
  let σ : ℝ → ℝ → TangentBundle I M := fun q t ↦ TotalSpace.mk' E (γ t) (q • W t)
  let z₀ : TangentBundle I M := TotalSpace.mk' E (γ c) (0 : TangentSpace I (γ c))
  have hΦ : MDifferentiableAt I.tangent I Φ z₀ :=
    ((contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds (zero_mem_expDomain (γ c)))).mdifferentiableAt
      (by simp)
  have hσc : ∀ q : ℝ, σ q c = z₀ := fun q ↦ by simp [σ, z₀, hW0]
  have hσ_md : ∀ q : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (σ q) c := fun q ↦
    ((contMDiffAt_const (c := q)).smul_totalSpace hWc).mdifferentiableAt one_ne_zero
  have hchain : ∀ q : ℝ, curveVelocityLift I (exponentialVariation I γ W q) c =
      tangentMap I.tangent I Φ (curveVelocityLift I.tangent (σ q) c) := fun q ↦ by
    rw [show exponentialVariation I γ W q = Φ ∘ σ q from
        funext fun t ↦ exponentialVariation_apply γ W q t,
      ← tangentMap_curveVelocityLift ((hσc q).symm ▸ hΦ) (hσ_md q)]
  rw [← curveVelocityLift_apply, ← curveVelocityLift_apply, hchain s, hchain 0]; congr 1
  let e := trivializationAt E (TangentSpace I) (γ c)
  have hbase : γ c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ c)
  have hγ_md := (Bundle.contMDiffAt_totalSpace_iff.mp hWc).1.mdifferentiableAt one_ne_zero
  have hW_d0 : deriv (sectionCoord ℝ (F := E) γ W (γ c)) c = 0 := by
    have h1 := continuousLinearMapAt_alongCurveWithin (leviCivitaConnection I M)
      (s := univ) (t := c) rfl W
    rw [alongCurveWithin_univ, derivWithin_univ, hDW0, hW0, map_zero, map_zero, zero_apply,
      add_zero] at h1
    exact h1.symm
  have hveq : ∀ q : ℝ, curveVelocityLift I.tangent (σ q) c = TotalSpace.mk' (E × E) z₀
      ((curveVelocity I γ c, (0 : E)) : TangentSpace I.tangent z₀) := fun q ↦ by
    have hfib_hd : HasDerivAt
        (fun r ↦ (trivializationAt E (TangentSpace I) (σ q c).proj (σ q r)).2) (0 : E) c :=
      (((differentiableAt_sectionCoord γ W (hWc.mdifferentiableAt one_ne_zero)
          hbase).hasDerivAt.const_smul q).congr_deriv
        (by rw [hW_d0, smul_zero])).congr_of_eventuallyEq <| by
          filter_upwards [hγ_md.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)]
            with r hr
          change (e (TotalSpace.mk' E (γ r) (q • W r))).2 =
            q • (sectionCoord ℝ (F := E) γ W (γ c) r)
          rw [← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_smul,
            ← sectionCoord_apply (F := E) γ W (γ c) r]
    have hmfd : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (σ q) c ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((curveVelocity I γ c, (0 : E)) : TangentSpace I.tangent (σ q c))) :=
      hasMFDerivAt_totalSpace_curve_iff.mpr
        ⟨(hσ_md q).continuousAt,
          hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hγ_md), hfib_hd⟩
    have hv : curveVelocity I.tangent (σ q) c = (curveVelocity I γ c, (0 : E)) := by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hmfd.hasMFDerivWithinAt
        uniqueDiffWithinAt_univ
    have hmem : ∀ {y : TangentBundle I M}, y = z₀ →
        HEq ((curveVelocity I γ c, (0 : E)) : TangentSpace I.tangent y)
            ((curveVelocity I γ c, (0 : E)) : TangentSpace I.tangent z₀) := by rintro _ rfl; rfl
    rw [curveVelocityLift_apply]
    exact TotalSpace.ext (hσc q) ((heq_of_eq hv).trans (hmem (hσc q)))
  rw [hveq s, hveq 0]

/-- **Construction of clamped exponential variations with prescribed variation field.** -/
theorem isClampedCurveVariation_exponentialVariation {n : ℕ∞} (hn : 1 ≤ n)
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hW : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t)
    (hWa : W a = 0) (hWb : W b = 0)
    (hDWa : alongCurve (leviCivitaConnection I M) γ W a = 0)
    (hDWb : alongCurve (leviCivitaConnection I M) γ W b = 0) :
    IsClampedCurveVariation I n (exponentialVariation I γ W) a b :=
  ⟨fun _ ht ↦ contMDiffAt_exponentialVariation_zero γ W (hW _ ht),
    .of_forall (mk_curveVelocity_exponentialVariation_eq_of_eq_zero
      ((hW a left_mem_uIcc).of_le (WithTop.coe_le_coe.mpr hn)) hWa hDWa),
    .of_forall (mk_curveVelocity_exponentialVariation_eq_of_eq_zero
      ((hW b right_mem_uIcc).of_le (WithTop.coe_le_coe.mpr hn)) hWb hDWb)⟩

/-- **Fundamental lemma of the calculus of variations for clamped curve variations.** -/
theorem eq_zero_on_Icc_of_integral_clamped_eq_zero {n : ℕ∞} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    {Z : ∀ t, TangentSpace I (γ t)}
    (hZ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (Z t)) (Icc a b))
    (hint : ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = γ → IsClampedCurveVariation I n F a b →
      (∫ t in a..b, inner ℝ (variationField I F t) (Z t)) = 0) :
    ∀ t ∈ Icc a b, Z t = 0 := by
  have hIoo : ∀ t₀ ∈ Ioo a b, Z t₀ = 0 := fun t₀ ht₀ ↦ by
    by_contra hZt₀
    let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle (⊤ : ℕ∞) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    obtain ⟨X, hX, hX_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) (Z t₀)
    let g : ℝ → ℝ := fun t ↦ inner ℝ (X (γ t)) (Z t)
    have hg_cont : ContinuousOn g (Icc a b) := continuousOn_inner_sectionAlong
      (hX.continuous.comp_continuousOn fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt) hZ
    have hg_pos : 0 < g t₀ := by
      dsimp only [g]; rw [hX_eq, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hZt₀)
    obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp
      ((hg_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).eventually (lt_mem_nhds hg_pos))
    let m := min ε (min (t₀ - a) (b - t₀))
    have hm : 0 < m := lt_min hε (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let r := m / 2
    have hr : 0 < r := half_pos hm
    let φ : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let W : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • X (γ t)
    have hW_reg : ∀ t ∈ uIcc a b,
        ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun q ↦ TotalSpace.mk' E (γ q) (W q)) t := by
      rw [uIcc_of_le hab.le]; intro t ht
      exact (φ.contDiff (n := n)).contMDiff.contMDiffAt.smul_totalSpace
        ((hX.contMDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp t (hγ t ht))
    have hsupp : closedBall t₀ r ⊆ Ioo a b := fun q hq ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_le] at hq
      have hr1 : r < t₀ - a :=
        (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hr2 : r < b - t₀ :=
        (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hW_ev : ∀ c ∉ Ioo a b, ∀ᶠ q in 𝓝 c, W q = 0 := fun c hc ↦ by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (fun h ↦ hc (hsupp h))] with q hq
      have hφq : φ q = 0 := Function.notMem_support.mp fun hs ↦
        hq (ball_subset_closedBall (φ.support_eq ▸ hs))
      simp only [W, hφq, zero_smul]
    have hWa_ev := hW_ev a (fun h ↦ lt_irrefl a h.1)
    have hWb_ev := hW_ev b (fun h ↦ lt_irrefl b h.2)
    have hF := isClampedCurveVariation_exponentialVariation hn hW_reg
      hWa_ev.self_of_nhds hWb_ev.self_of_nhds
      ((alongCurve_congr _ γ W hWa_ev).trans (alongCurve_zero _ γ a))
      ((alongCurve_congr _ γ W hWb_ev).trans (alongCurve_zero _ γ b))
    have hzero_int : (∫ t in a..b, φ t * g t) = 0 := by
      have hpair : ∀ {F : ℝ → ℝ → M} (h0 : F 0 = γ)
          (hVF : ∀ t, TotalSpace.mk' E (F 0 t) (variationField I F t) =
            TotalSpace.mk' E (γ t) (W t)),
          IsClampedCurveVariation I n F a b → (∫ t in a..b, inner ℝ (W t) (Z t)) = 0 := by
        intro F h0 hVF hFc; subst h0
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (hint rfl hFc)
        rw [TotalSpace.mk_inj.mp (hVF t)]
      refine (intervalIntegral.integral_congr fun t _ ↦
        (real_inner_smul_left (X (γ t)) (Z t) (φ t)).symm).trans
        (hpair (exponentialVariation_zero γ W) (fun t ↦
          TotalSpace.ext (congrFun (exponentialVariation_zero γ W) t)
            (heq_of_eq (variationField_exponentialVariation γ W t))) hF)
    have hnn : ∀ t ∈ Icc a b, 0 ≤ φ t * g t := fun t _ ↦ by
      by_cases ht : t ∈ ball t₀ r
      · exact mul_nonneg φ.nonneg (hεg (lt_of_lt_of_le (Metric.mem_ball.mp ht)
          ((half_le_self hm.le).trans (min_le_left _ _)))).le
      · have hφ0 : φ t = 0 := Function.notMem_support.mp (by rwa [φ.support_eq])
        rw [hφ0, zero_mul]
    have hcont_prod : ContinuousOn (fun t ↦ φ t * g t) (Icc a b) :=
      (φ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn.mul hg_cont
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn t (Ioc_subset_Icc_self ht))
      (hcont_prod.intervalIntegrable_of_Icc hab.le)).mp hzero_int
    have heq0 : φ t₀ * g t₀ = 0 :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
        isOpen_Ioo (hcont_prod.mono Ioo_subset_Icc_self) continuousOn_const ht₀
    rw [φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), one_mul] at heq0
    exact hg_pos.ne' heq0
  have hnorm_cont : ContinuousOn (fun t ↦ ‖Z t‖) (Icc a b) := by
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    exact (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn hZ
  intro t ht; rw [← norm_eq_zero]
  exact Set.EqOn.of_subset_closure (f := fun r ↦ ‖Z r‖) (g := fun _ ↦ (0 : ℝ))
    (fun r hr ↦ by dsimp only; rw [hIoo r hr, norm_zero])
    hnorm_cont continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset ht

include hBoundaryless in
/-- **Euler--Lagrange equivalence for potential-augmented Riemannian cubics.** -/
theorem isPotentialCubicCritical_iff {n : ℕ∞} (hn : 4 ≤ n) {a b : ℝ} (hab : a < b)
    {U : M → ℝ} {γ : ℝ → M} (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hU : ∀ t ∈ Icc a b, ContMDiffAt I 𝓘(ℝ) 1 U (γ t)) :
    IsPotentialCubicCritical I n U γ a b ↔
      ∀ t ∈ Icc a b,
        alongCurve (leviCivitaConnection I M) γ
            (alongCurve (leviCivitaConnection I M) γ
              (acceleration (leviCivitaConnection I M) γ)) t +
          (leviCivitaConnection I M).curvatureTensor (γ t)
            (acceleration (leviCivitaConnection I M) γ t)
            (curveVelocity I γ t) (curveVelocity I γ t) =
          -mgradient I U (γ t) := by
  have hn4 : (4 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.mpr hn
  have hγ_u : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t := by rwa [uIcc_of_le hab.le]
  have hU_u : ∀ t ∈ uIcc a b, ContMDiffAt I 𝓘(ℝ) 1 U (γ t) := by rwa [uIcc_of_le hab.le]
  constructor
  · intro hcrit
    let Wo := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 4 γ t}
    have hWo : IsOpen Wo := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
    have hEL_0 := ((contMDiffOn_open_bienergy_el_lift hWo
      (fun _ hr ↦ hr.contMDiffWithinAt)).2.2.2.congr fun r _ ↦
        congrArg (TotalSpace.mk' E (γ r))
          (curveBitension_eq_iterated_alongCurve_add_curvature
            (leviCivitaConnection I M) γ r).symm).mono
        fun t ht ↦ (hγ t ht).of_le hn4
    let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgrad_0 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun r ↦ TotalSpace.mk' E (γ r) (mgradient I U (γ r))) (Icc a b) :=
      fun t ht ↦ (((contMDiffAt_mgradient (n := 0) (by simpa using hU t ht)).comp t
        ((hγ t ht).of_le (by simp))).contMDiffWithinAt)
    have hzero := eq_zero_on_Icc_of_integral_clamped_eq_zero (le_trans (by norm_num) hn) hab hγ
      (hEL_0.add_sectionAlong hgrad_0).continuousOn fun F hF0 hF ↦ by
        subst hF0
        exact ((hF.of_le hn4).hasDerivAt_curvePotentialBienergy hU_u).unique (hcrit.2 rfl hF)
    exact fun t ht ↦ add_eq_zero_iff_eq_neg.mp (hzero t ht)
  · intro hODE
    refine ⟨hγ_u, fun F hF0 hF ↦ ?_⟩; subst hF0
    refine ((hF.of_le hn4).hasDerivAt_curvePotentialBienergy hU_u).congr_deriv ?_
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hab.le] at ht; rw [hODE t ht, neg_add_cancel, inner_zero_right]

include hBoundaryless in
/-- **Euler--Lagrange equivalence for Riemannian cubics (`U = 0`).** -/
theorem isRiemannianCubicCritical_iff {n : ℕ∞} (hn : 4 ≤ n) {a b : ℝ} (hab : a < b)
    {γ : ℝ → M} (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsRiemannianCubicCritical I n γ a b ↔
      ∀ t ∈ Icc a b,
        alongCurve (leviCivitaConnection I M) γ
            (alongCurve (leviCivitaConnection I M) γ
              (acceleration (leviCivitaConnection I M) γ)) t +
          (leviCivitaConnection I M).curvatureTensor (γ t)
            (acceleration (leviCivitaConnection I M) γ t)
            (curveVelocity I γ t) (curveVelocity I γ t) = 0 := by
  rw [← isPotentialCubicCritical_zero_iff,
    isPotentialCubicCritical_iff hn hab hγ (fun _ _ ↦ contMDiffAt_const)]
  simp [mgradient_const]

include hBoundaryless in
/-- **Variational characterization of Riemannian cubics via `curveBitension`.** -/
theorem isRiemannianCubicCritical_iff_curveBitension_eq_zero {n : ℕ∞} (hn : 4 ≤ n)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M} (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsRiemannianCubicCritical I n γ a b ↔
      ∀ t ∈ Icc a b, curveBitension I (leviCivitaConnection I M) γ t = 0 := by
  rw [isRiemannianCubicCritical_iff hn hab hγ]
  exact forall₂_congr fun _ _ ↦ by
    rw [curveBitension_eq_iterated_alongCurve_add_curvature (leviCivitaConnection I M)]

include hBoundaryless in
/-- **Variational characterization of Riemannian cubics via `IsBiharmonicCurveWithin`.** -/
theorem isRiemannianCubicCritical_iff_isBiharmonicCurveWithin {n : ℕ∞} (hn : 4 ≤ n)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M} (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsRiemannianCubicCritical I n γ a b ↔
      IsBiharmonicCurveWithin I (leviCivitaConnection I M) γ (Icc a b) := by
  let cov := leviCivitaConnection I M
  have hn4 : (4 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.mpr hn
  have hbt_s_cont := (contMDiffOn_within_bienergy_el_lift (uniqueDiffOn_Icc hab)
    (fun t ht ↦ ((hγ t ht).of_le hn4).contMDiffWithinAt)).2.2.2.continuousOn
  have hbt_cont := ((contMDiffOn_open_bienergy_el_lift
    (TauCeti.isOpen_setOfPred_contMDiffAt (by simp))
    (fun _ hr ↦ hr.contMDiffWithinAt)).2.2.2.continuousOn.mono fun t ht ↦ (hγ t ht).of_le hn4)
  have heq_Icc : ∀ t ∈ Icc a b,
      curveBitensionWithin I cov γ (Icc a b) t = curveBitension I cov γ t := fun t ht ↦
    TotalSpace.mk_inj.mp (Set.EqOn.of_subset_closure
      (fun q (hq : q ∈ Ioo a b) ↦ congrArg (TotalSpace.mk' E (γ q))
        (curveBitensionWithin_of_mem_nhds I cov (Icc_mem_nhds hq.1 hq.2)))
      hbt_s_cont hbt_cont Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset ht)
  rw [isRiemannianCubicCritical_iff_curveBitension_eq_zero hn hab hγ, isBiharmonicCurveWithin_iff]
  exact forall₂_congr fun t ht ↦ by rw [heq_Icc t ht]

end Boundaryless
end EulerLagrange

/-! ### 5. Flat model-space formula and Euclidean witnesses -/

section Witnesses

/-- In a finite-dimensional real inner-product space `F`,
`curveBienergy 𝓘(ℝ, F) γ a b = (∫ t in a..b, ‖deriv (deriv γ) t‖ ^ 2) / 2`. -/
theorem curveBienergy_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (γ : ℝ → F) (a b : ℝ) :
    curveBienergy 𝓘(ℝ, F) γ a b = (∫ t in a..b, ‖deriv (deriv γ) t‖ ^ 2) / 2 := by
  rw [curveBienergy_def]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hacc := curveTension_leviCivita_model_space γ t
  rw [curveTension_def] at hacc
  rw [norm_tangentSpace_vectorSpace, hacc]

private theorem deriv4_const_mul_pow4_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (v : F) :
    deriv (deriv (deriv (deriv (fun t : ℝ ↦ (c * t ^ 4) • v)))) =
      fun _ : ℝ ↦ (24 * c) • v := by
  have hd1 : deriv (fun t : ℝ ↦ (c * t ^ 4) • v) = fun t : ℝ ↦ (4 * c * t ^ 3) • v :=
    funext fun t ↦ (((hasDerivAt_pow 4 t).const_mul c).smul_const v).deriv.trans (by congr 1; ring)
  have hd2 : deriv (deriv (fun t : ℝ ↦ (c * t ^ 4) • v)) = fun t : ℝ ↦ (12 * c * t ^ 2) • v := by
    rw [hd1]; exact funext fun t ↦
      (((hasDerivAt_pow 3 t).const_mul (4 * c)).smul_const v).deriv.trans (by congr 1; ring)
  have hd3 : deriv (deriv (deriv (fun t : ℝ ↦ (c * t ^ 4) • v))) =
      fun t : ℝ ↦ (24 * c * t) • v := by
    rw [hd2]; exact funext fun t ↦
      (((hasDerivAt_pow 2 t).const_mul (12 * c)).smul_const v).deriv.trans (by congr 1; ring)
  rw [hd3]; exact funext fun t ↦ by
    simpa using (((hasDerivAt_id' t).const_mul (24 * c)).smul_const v).deriv

/-- **Non-geodesic Riemannian cubic witness in `ℝ²`.** -/
theorem exists_riemannianCubic_not_geodesic_euclidean2 :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ ∧
      IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) γ ∧
      IsRiemannianCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ 0 1 ∧
      0 < curveBienergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ 0 1 ∧
      ¬ IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Ioo 0 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t ^ 3) • b 0
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hd1 : deriv γ = fun t : ℝ ↦ (3 * t ^ 2) • b 0 :=
    funext fun t ↦ by simpa using ((hasDerivAt_pow 3 t).smul_const (b 0)).deriv
  have hd2 : deriv (deriv γ) = fun t : ℝ ↦ (6 * t) • b 0 := by
    rw [hd1]; exact funext fun t ↦
      (((hasDerivAt_pow 2 t).const_mul 3).smul_const (b 0)).deriv.trans (by congr 1; ring)
  have hd3 : deriv (deriv (deriv γ)) = fun _ : ℝ ↦ (6 : ℝ) • b 0 := by
    rw [hd2]; exact funext fun t ↦ by
      simpa using (((hasDerivAt_id' t).const_mul 6).smul_const (b 0)).deriv
  have hd4 : deriv (deriv (deriv (deriv γ))) = 0 := by rw [hd3]; exact deriv_const' (6 • b 0)
  have hbih : IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) γ := by
    rw [isBiharmonicCurve_iff]; intro t
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [map_zero, curveBitension_leviCivita_model_space, hd4, Pi.zero_apply]
  have hcrit : IsRiemannianCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ 0 1 := by
    rw [isRiemannianCubicCritical_iff_curveBitension_eq_zero (by simp) zero_lt_one
      (fun _ _ ↦ hsmooth.contMDiffAt)]
    exact fun t _ ↦ (isBiharmonicCurve_iff _ _ _).mp hbih t
  have hpos : 0 < curveBienergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ 0 1 := by
    rw [curveBienergy_model_space, hd2]
    have hnorm : ∀ t : ℝ, ‖(6 * t) • b 0‖ ^ 2 = 36 * t ^ 2 := fun t ↦ by
      rw [norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hnorm]
    have hprim : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ 12 * r ^ 3) (36 * t ^ 2) t := fun t ↦ by
      simpa [show (12 : ℝ) * (3 * t ^ 2) = 36 * t ^ 2 by ring] using
        (hasDerivAt_pow 3 t).const_mul 12
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      ((by fun_prop : Continuous fun t : ℝ ↦ 36 * t ^ 2).intervalIntegrable 0 1)]
    norm_num
  exact ⟨γ, hsmooth, hbih, hcrit, hpos, fun hgeo ↦ hpos.ne'
    (curveBienergy_eq_zero_of_isGeodesicCurveOn (by rwa [uIoo_of_le zero_le_one]))⟩

/-- **Smooth non-critical curve witness in `ℝ²`.** -/
theorem exists_smooth_not_riemannianCubic_euclidean2 :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ ∧
      ¬ IsRiemannianCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ 0 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 : ℝ) * t ^ 4) • b 0
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  refine ⟨γ, hsmooth, fun hcrit ↦ ?_⟩
  have h0' := congrArg (NormedSpace.fromTangentSpace (γ 0))
    (((isRiemannianCubicCritical_iff_curveBitension_eq_zero (by simp) zero_lt_one
      (fun _ _ ↦ hsmooth.contMDiffAt)).mp hcrit) 0 (left_mem_Icc.mpr zero_le_one))
  rw [map_zero, curveBitension_leviCivita_model_space, deriv4_const_mul_pow4_smul 1 (b 0)] at h0'
  exact smul_ne_zero (by norm_num) (b.orthonormal.ne_zero 0) h0'

/-- **Potential-augmented cubic witness in `ℝ²`.** -/
theorem exists_potentialCubic_not_riemannianCubic_euclidean2 :
    ∃ (U : EuclideanSpace ℝ (Fin 2) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ U ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ ∧
      IsPotentialCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ U γ 0 1 ∧
      ¬ IsRiemannianCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ 0 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ (b 0) x
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((-1 / 24 : ℝ) * t ^ 4) • b 0
  have hU : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ U :=
    contMDiff_iff_contDiff.mpr (innerSL ℝ (b 0)).contDiff
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hd4 : ∀ t : ℝ, deriv (deriv (deriv (deriv γ))) t = -(b 0) := fun t ↦ by
    rw [deriv4_const_mul_pow4_smul (-1 / 24) (b 0)]
    simp [show (24 : ℝ) * (-1 / 24) = -1 by ring]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U x) = b 0 := by
    intro x; apply ext_inner_right ℝ; intro v
    have hin := inner_mgradient_model_space (F := EuclideanSpace ℝ (Fin 2)) U x v
    rw [inner_tangentSpace_vectorSpace] at hin
    have hfd : fderiv ℝ U x = innerSL ℝ (b 0) := (innerSL ℝ (b 0)).fderiv
    simpa [NormedSpace.fromTangentSpace, hfd] using hin
  have hpot : IsPotentialCubicCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ U γ 0 1 := by
    rw [isPotentialCubicCritical_iff (by simp) zero_lt_one
      (fun _ _ ↦ hγ.contMDiffAt) (fun _ _ ↦ hU.contMDiffAt.of_le (by simp))]
    intro t _
    rw [← curveBitension_eq_iterated_alongCurve_add_curvature
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) γ t]
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [curveBitension_leviCivita_model_space, map_neg, hgrad (γ t), hd4 t]
  refine ⟨U, γ, hU, hγ, hpot, fun hcrit ↦ ?_⟩
  have h0' := congrArg (NormedSpace.fromTangentSpace (γ 0))
    (((isRiemannianCubicCritical_iff_curveBitension_eq_zero (by simp) zero_lt_one
      (fun _ _ ↦ hγ.contMDiffAt)).mp hcrit) 0 (left_mem_Icc.mpr zero_le_one))
  rw [map_zero, curveBitension_leviCivita_model_space, hd4 0, neg_eq_zero] at h0'
  exact (b.orthonormal.ne_zero 0) h0'

/-- Non-constant clamped curve variation witness in `ℝ²`: `F s t = s t² (1 - t)² e₀` fixes both
endpoint positions and velocities at `t = 0, 1` while varying nontrivially at `t = 1 / 2`. -/
theorem exists_isClampedCurveVariation_not_const_euclidean2 :
    ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      IsClampedCurveVariation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ F 0 1 ∧
        F 1 (1 / 2) ≠ F 0 (1 / 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t ↦ (s * (t ^ 2 * (1 - t) ^ 2)) • b 0
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : ℝ × ℝ ↦ F z.1 z.2) := contMDiff_iff_contDiff.mpr (by fun_prop)
  have hderiv (s t : ℝ) :
      HasDerivAt (F s)
        ((s * (2 * t * (1 - t) ^ 2 + t ^ 2 * (2 * (1 - t) * (-1)))) • b 0) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t).neg)
    have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (2 * (1 - t) * (-1)) t := by
      simpa [pow_one] using h1.fun_pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * (1 - r) ^ 2)
        (2 * t * (1 - t) ^ 2 + t ^ 2 * (2 * (1 - t) * (-1))) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).fun_mul h2
    exact (h3.const_mul s).smul_const (b 0)
  have hvel0 (s : ℝ) : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F s) 0 = 0 := by
    rw [curveVelocity_eq_deriv, (hderiv s 0).deriv]; simp; rfl
  have hvel1 (s : ℝ) : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F s) 1 = 0 := by
    rw [curveVelocity_eq_deriv, (hderiv s 1).deriv]; simp; rfl
  have hzero_heq {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x = y) :
      (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ≍
        (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) := by subst hxy; rfl
  have hclamp : IsClampedCurveVariation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ F 0 1 := by
    refine ⟨fun _ _ ↦ hsmooth.contMDiffAt, Filter.Eventually.of_forall fun s ↦ ?_,
      Filter.Eventually.of_forall fun s ↦ ?_⟩
    · exact TotalSpace.ext (by simp [F]) (by rw [hvel0 s, hvel0 0]; exact hzero_heq (by simp [F]))
    · exact TotalSpace.ext (by simp [F]) (by rw [hvel1 s, hvel1 0]; exact hzero_heq (by simp [F]))
  refine ⟨F, hclamp, fun hEq ↦ smul_ne_zero (by norm_num : (1 / 16 : ℝ) ≠ 0)
    (b.orthonormal.ne_zero 0) ?_⟩
  have h1 : F 1 (1 / 2) = (1 / 16 : ℝ) • b 0 := by simp only [F]; norm_num
  have h0 : F 0 (1 / 2) = 0 := by simp [F]
  rwa [h1, h0] at hEq

/-- Endpoint-fixing non-clamped variation witness in `ℝ²`: `F s t = s t (1 - t) e₀` fixes both
endpoints `0` and `1` for all `s` but fails velocity clamping at `t = 0`. -/
theorem exists_not_isClampedCurveVariation_euclidean2 :
    ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) ∧
        F 0 = 0 ∧ (∀ s, F s 0 = 0 ∧ F s 1 = 0) ∧
        ¬ IsClampedCurveVariation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ F 0 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t ↦ (s * (t * (1 - t))) • b 0
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : ℝ × ℝ ↦ F z.1 z.2) := contMDiff_iff_contDiff.mpr (by fun_prop)
  refine ⟨F, hsmooth, funext fun t ↦ by simp [F], fun s ↦ by simp [F], fun hclamp ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hclamp.2.1
  have hs_mem : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have heq := congrArg
    (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
        (fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ↦
      NormedSpace.fromTangentSpace p.proj p.snd) (hball hs_mem)
  have hderiv (s : ℝ) : HasDerivAt (F s) (s • b 0) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) 0 := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (hasDerivAt_id (0 : ℝ)).neg)
    have h2 : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_mul h1
    simpa using (h2.const_mul s).smul_const (b 0)
  have hvel (s : ℝ) : NormedSpace.fromTangentSpace (F s 0)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F s) 0) = s • b 0 := by
    rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv, (hderiv s).deriv]
  simp only [hvel, zero_smul] at heq
  exact smul_ne_zero (half_pos hε).ne' (b.orthonormal.ne_zero 0) heq

end Witnesses

end TauCeti.Manifold

end
