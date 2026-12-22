module
public import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
/-!
# Hemispherical Spherical Integral Transform, Groemer Injectivity, and Two-Plane Coarea

This module develops the unweighted and cosine-weighted hemispherical spherical integral
transforms on great subspheres of real inner product spaces, proves equator nullity and the
antipodal Funk decomposition, proves Groemer's hemispherical injectivity theorem and its
cosine-weighted counterpart on $S^{n-1}$ ($n \ge 2$), establishes the spherical two-plane polar
coarea formula for all `toSphere`-integrable functions, and provides explicit $S^2$ base-case
evaluations and fixed-pole kernel witnesses under standard Lean axioms.

## Main declarations
* `Convex.hemisphericalSet`, `Convex.hemisphericalTransform`,
  `Convex.weightedHemisphericalTransform`
* `Convex.toSphere_equator_eq_zero`, `Convex.hemisphericalTransform_add_neg_eq_funkTransform`
* `Convex.eq_zero_of_hemisphericalTransform_eq_zero`, `Convex.eq_of_hemisphericalTransform_eq`,
  `Convex.eq_zero_of_weightedHemisphericalTransform_eq_zero`,
  `Convex.eq_of_weightedHemisphericalTransform_eq`
* `Convex.planeCircleVec`, `Convex.planePerpVec`, `Convex.planeProj`,
  `Convex.integral_toSphere_planeSlice_eq`, `Convex.integral_toSphere_planeProj_mul_eq`
* `Convex.hemisphericalTransform_const_one_fin_three`,
  `Convex.weightedHemisphericalTransform_const_one_fin_three`,
  `Convex.exists_ne_zero_hemisphericalTransform_fixed_pole_eq_zero_fin_three`

## References

* Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, et al., *Linear
  Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data*,
  arXiv:2411.06055 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped InnerProductSpace Topology ENNReal Pointwise
namespace Convex
local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SFin " n:arg => sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "OFin " n:arg => Matrix.orthogonalGroup (Fin n) ℝ
local notation "σFin " n:arg => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "toLIE" => Matrix.UnitaryGroup.toLinearIsometryEquiv
/-! ### Section 1: Hemispherical sets and unweighted / weighted hemispherical transforms -/
section Basic
private lemma ne_zero_of_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
private def radialDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  ⟨({(0 : E)} : Set E).indicator (fun _ ↦ e₀.val) x +
    ({(0 : E)}ᶜ : Set E).indicator (fun x ↦ ‖x‖⁻¹ • x) x, by
    by_cases hx : x = 0
    · rw [indicator_of_mem (mem_singleton_iff.mpr hx),
        indicator_of_notMem (not_not.mpr (mem_singleton_iff.mpr hx)), add_zero]; exact e₀.property
    · rw [indicator_of_notMem hx, indicator_of_mem hx, zero_add, mem_sphere_zero_iff_norm,
        norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_pos_iff.2 hx).ne']⟩
private lemma measurable_radialDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e₀ : sphere (0 : E) 1) :
    Measurable (radialDir e₀) :=
  ((measurable_const.indicator (measurableSet_singleton 0)).add ((measurable_norm.inv.smul
    measurable_id).indicator (measurableSet_singleton 0).compl)).subtype_mk
private lemma radialDir_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ u : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) : radialDir e₀ (r • u.val) = u :=
  Subtype.ext <| by
    have hne : r • u.val ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_sphere_one u)
    dsimp [radialDir]; rw [indicator_of_notMem hne, indicator_of_mem hne, zero_add, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Closed hemisphere $\{u \in S((\mathbb{R}\xi)^\perp) \mid \langle u, v \rangle \ge 0\}$. -/
def hemisphericalSet (ξ v : sphere (0 : E) 1) : Set (sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) :=
  {u | 0 ≤ ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ}
/-- Definitional unfolding of `Convex.hemisphericalSet`. -/
theorem hemisphericalSet_def (ξ v : sphere (0 : E) 1) :
    hemisphericalSet ξ v = {u | 0 ≤ ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ} := by rfl
@[simp, grind =]
theorem mem_hemisphericalSet_iff {ξ v : sphere (0 : E) 1} {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1} :
    u ∈ hemisphericalSet ξ v ↔ 0 ≤ ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ := by rfl
private lemma measurableSet_hemisphericalSet [MeasurableSpace E] [BorelSpace E]
    (ξ v : sphere (0 : E) 1) : MeasurableSet (hemisphericalSet ξ v) :=
  (isClosed_le continuous_const <|
    (continuous_subtypeVal.comp (continuous_orthoSphereIncl ξ)).inner
      continuous_const).measurableSet
private lemma measurableSet_openHemisphericalSet [MeasurableSpace E] [BorelSpace E]
    (ξ v : sphere (0 : E) 1) :
    MeasurableSet {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 | 0 < ⟪(orthoSphereIncl ξ u : E), v.val⟫_ℝ} :=
  (isOpen_lt continuous_const <|
    (continuous_subtypeVal.comp (continuous_orthoSphereIncl ξ)).inner
      continuous_const).measurableSet
private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private def restrictOrtho (T : E ≃ₗᵢ[ℝ] E) (ξ : sphere (0 : E) 1) :
    (ℝ ∙ (ξ : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (T.unitSphereEquiv ξ : E))ᗮ where
  toFun x := ⟨T x.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, T.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property⟩
  invFun y := ⟨T.symm y.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [← T.inner_map_map, T.apply_symm_apply]
    simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property⟩
  map_add' x y := Subtype.ext (map_add T x.val y.val)
  map_smul' c x := Subtype.ext (map_smul T c x.val)
  left_inv x := Subtype.ext (T.symm_apply_apply x.val)
  right_inv y := Subtype.ext (T.apply_symm_apply y.val)
  norm_map' x := T.norm_map x.val
private lemma integral_toSphere_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : sphere (0 : E₂) 1 → ℝ) :
    ∫ u : sphere (0 : E₁) 1, g (e.unitSphereEquiv u) ∂(volume : Measure E₁).toSphere =
      ∫ v : sphere (0 : E₂) 1, g v ∂(volume : Measure E₂).toSphere := by
  rw [← show (volume : Measure E₁).toSphere.map e.unitSphereEquiv =
      (volume : Measure E₂).toSphere by
    rw [show (e.unitSphereEquiv : _ → _) = Subtype.map e (fun x hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext (by simp), e.map_toSphere _, e.measurePreserving.map_eq]]
  exact ((show MeasurableEmbedding e.unitSphereEquiv by
    rw [show e.unitSphereEquiv = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _) from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding).integral_map g).symm
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma setIntegral_hemisphericalSet_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (ω : ℝ → ℝ)
    (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    ∫ u in hemisphericalSet ξ v,
        ω ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (T.unitSphereEquiv (orthoSphereIncl ξ u))
        ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere =
      ∫ u in hemisphericalSet (T.unitSphereEquiv ξ) (T.unitSphereEquiv v),
        ω ⟪(orthoSphereIncl (T.unitSphereEquiv ξ) u : E), (T.unitSphereEquiv v : E)⟫_ℝ *
          f (orthoSphereIncl (T.unitSphereEquiv ξ) u)
        ∂(volume : Measure (ℝ ∙ (T.unitSphereEquiv ξ : E))ᗮ).toSphere := by
  let ξ' := T.unitSphereEquiv ξ; let v' := T.unitSphereEquiv v; let R := restrictOrtho T ξ
  rw [← integral_indicator (measurableSet_hemisphericalSet ξ v),
    ← integral_indicator (measurableSet_hemisphericalSet ξ' v'),
    ← integral_toSphere_linearIsometryEquiv R]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  have himg : T.unitSphereEquiv (orthoSphereIncl ξ u) =
      orthoSphereIncl ξ' (R.unitSphereEquiv u) :=
    Subtype.ext <| (T.coe_unitSphereEquiv_apply _).trans <|
      (congrArg T (coe_orthoSphereIncl ξ u)).trans <|
        ((coe_orthoSphereIncl _ _).trans
          (congrArg Subtype.val (R.coe_unitSphereEquiv_apply u))).symm
  have hin : ⟪(orthoSphereIncl ξ' (R.unitSphereEquiv u) : E), (v' : E)⟫_ℝ =
      ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ := by
    rw [← himg, T.coe_unitSphereEquiv_apply, T.coe_unitSphereEquiv_apply, T.inner_map_map]
  have hmem : R.unitSphereEquiv u ∈ hemisphericalSet ξ' v' ↔ u ∈ hemisphericalSet ξ v := by
    simp only [mem_hemisphericalSet_iff, hin]
  by_cases hu : u ∈ hemisphericalSet ξ v
  · rw [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu), himg, hin]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h ↦ hu (hmem.mp h))]
/-- The **hemispherical transform** $(H f)(\xi, v)$ over `Convex.hemisphericalSet`. -/
def hemisphericalTransform (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) : ℝ :=
  ∫ u in hemisphericalSet ξ v, f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere
/-- Definitional unfolding of `Convex.hemisphericalTransform`. -/
theorem hemisphericalTransform_def (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform f ξ v = ∫ u in hemisphericalSet ξ v,
      f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by rfl
@[simp, grind =]
theorem hemisphericalTransform_zero (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) ξ v = 0 := by
  simp [hemisphericalTransform_def]
/-- Scalar homogeneity of `Convex.hemisphericalTransform`. -/
theorem hemisphericalTransform_const_mul (c : ℝ) (f : sphere (0 : E) 1 → ℝ)
    (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun u ↦ c * f u) ξ v = c * hemisphericalTransform f ξ v :=
  integral_const_mul c _
/-- Negation linearity of `Convex.hemisphericalTransform`. -/
theorem hemisphericalTransform_neg (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun u ↦ -f u) ξ v = -hemisphericalTransform f ξ v :=
  integral_neg _
/-- Additivity of `Convex.hemisphericalTransform` on continuous sphere functions. -/
theorem hemisphericalTransform_add {f g : sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun u ↦ f u + g u) ξ v =
      hemisphericalTransform f ξ v + hemisphericalTransform g ξ v :=
  integral_add
    (integrable_of_continuous_compact (hf.comp (continuous_orthoSphereIncl ξ))).integrableOn
    (integrable_of_continuous_compact (hg.comp (continuous_orthoSphereIncl ξ))).integrableOn
/-- Subtractivity of `Convex.hemisphericalTransform` on continuous sphere functions. -/
theorem hemisphericalTransform_sub {f g : sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun u ↦ f u - g u) ξ v =
      hemisphericalTransform f ξ v - hemisphericalTransform g ξ v :=
  integral_sub
    (integrable_of_continuous_compact (hf.comp (continuous_orthoSphereIncl ξ))).integrableOn
    (integrable_of_continuous_compact (hg.comp (continuous_orthoSphereIncl ξ))).integrableOn
/-- Nonnegativity of `Convex.hemisphericalTransform` for nonnegative sphere functions. -/
theorem hemisphericalTransform_nonneg {f : sphere (0 : E) 1 → ℝ}
    (hf : ∀ u, 0 ≤ f u) (ξ v : sphere (0 : E) 1) : 0 ≤ hemisphericalTransform f ξ v :=
  integral_nonneg fun u ↦ hf (orthoSphereIncl ξ u)
/-- Orthogonal equivariance $(H(f \circ T))(\xi, v) = (H f)(T\xi, Tv)$ of
`Convex.hemisphericalTransform`. -/
theorem hemisphericalTransform_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E)
    (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform (fun u ↦ f (T.unitSphereEquiv u)) ξ v =
      hemisphericalTransform f (T.unitSphereEquiv ξ) (T.unitSphereEquiv v) := by
  rw [hemisphericalTransform_def, hemisphericalTransform_def,
    (setIntegral_congr_fun (measurableSet_hemisphericalSet ξ v) fun _ _ ↦ (one_mul _).symm).trans
      (setIntegral_hemisphericalSet_comp_linearIsometryEquiv T (fun _ ↦ 1) f ξ v)]
  exact setIntegral_congr_fun (measurableSet_hemisphericalSet _ _) fun _ _ ↦ one_mul _
/-- The **cosine-weighted hemispherical transform** $(H_w f)(\xi, v)$ with weight
$\langle u, v \rangle$ over `Convex.hemisphericalSet`. -/
def weightedHemisphericalTransform (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) : ℝ :=
  ∫ u in hemisphericalSet ξ v, ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (orthoSphereIncl ξ u)
    ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere
/-- Definitional unfolding of `Convex.weightedHemisphericalTransform`. -/
theorem weightedHemisphericalTransform_def (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform f ξ v = ∫ u in hemisphericalSet ξ v,
      ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (orthoSphereIncl ξ u)
      ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by rfl
@[simp, grind =]
theorem weightedHemisphericalTransform_zero (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun _ : sphere (0 : E) 1 ↦ (0 : ℝ)) ξ v = 0 := by
  simp [weightedHemisphericalTransform_def]
/-- Scalar homogeneity of `Convex.weightedHemisphericalTransform`. -/
theorem weightedHemisphericalTransform_const_mul (c : ℝ) (f : sphere (0 : E) 1 → ℝ)
    (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun u ↦ c * f u) ξ v =
      c * weightedHemisphericalTransform f ξ v := by
  rw [weightedHemisphericalTransform_def, weightedHemisphericalTransform_def,
    ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_hemisphericalSet ξ v) fun _ _ ↦ by ring
/-- Negation linearity of `Convex.weightedHemisphericalTransform`. -/
theorem weightedHemisphericalTransform_neg (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun u ↦ -f u) ξ v =
      -weightedHemisphericalTransform f ξ v := by
  simpa using weightedHemisphericalTransform_const_mul (-1) f ξ v
/-- Additivity of `Convex.weightedHemisphericalTransform` on continuous sphere functions. -/
theorem weightedHemisphericalTransform_add {f g : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun u ↦ f u + g u) ξ v =
      weightedHemisphericalTransform f ξ v + weightedHemisphericalTransform g ξ v := by
  have hw : Continuous (fun u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 ↦
      ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ) :=
    (continuous_subtypeVal.comp (continuous_orthoSphereIncl ξ)).inner continuous_const
  have hfi := integrable_of_continuous_compact (μ := (volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere)
    (hw.mul (hf.comp (continuous_orthoSphereIncl ξ)))
  have hgi := integrable_of_continuous_compact (μ := (volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere)
    (hw.mul (hg.comp (continuous_orthoSphereIncl ξ)))
  rw [weightedHemisphericalTransform_def, weightedHemisphericalTransform_def,
    weightedHemisphericalTransform_def, setIntegral_congr_fun (measurableSet_hemisphericalSet ξ v)
      (g := fun u ↦ ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (orthoSphereIncl ξ u) +
        ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * g (orthoSphereIncl ξ u))
      (fun _ _ ↦ mul_add _ _ _)]
  exact integral_add hfi.integrableOn hgi.integrableOn
/-- Subtractivity of `Convex.weightedHemisphericalTransform` on continuous sphere functions. -/
theorem weightedHemisphericalTransform_sub {f g : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun u ↦ f u - g u) ξ v =
      weightedHemisphericalTransform f ξ v - weightedHemisphericalTransform g ξ v := by
  rw [show (fun u ↦ f u - g u) = fun u ↦ f u + (-g) u from funext fun _ ↦ sub_eq_add_neg _ _,
    weightedHemisphericalTransform_add hf hg.neg]
  exact (congrArg (weightedHemisphericalTransform f ξ v + ·)
    (weightedHemisphericalTransform_neg g ξ v)).trans (sub_eq_add_neg _ _).symm
/-- Nonnegativity of `Convex.weightedHemisphericalTransform` for nonnegative sphere functions. -/
theorem weightedHemisphericalTransform_nonneg {f : sphere (0 : E) 1 → ℝ}
    (hf : ∀ u, 0 ≤ f u) (ξ v : sphere (0 : E) 1) : 0 ≤ weightedHemisphericalTransform f ξ v :=
  setIntegral_nonneg (measurableSet_hemisphericalSet ξ v) fun u hu ↦
    mul_nonneg hu (hf (orthoSphereIncl ξ u))
/-- Orthogonal equivariance $(H_w(f \circ T))(\xi, v) = (H_w f)(T\xi, Tv)$ of
`Convex.weightedHemisphericalTransform`. -/
theorem weightedHemisphericalTransform_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E)
    (f : sphere (0 : E) 1 → ℝ) (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform (fun u ↦ f (T.unitSphereEquiv u)) ξ v =
      weightedHemisphericalTransform f (T.unitSphereEquiv ξ) (T.unitSphereEquiv v) := by
  rw [weightedHemisphericalTransform_def, weightedHemisphericalTransform_def]
  exact setIntegral_hemisphericalSet_comp_linearIsometryEquiv T id f ξ v
/-- `Convex.weightedHemisphericalTransform` agrees with the open-hemisphere integral over
$\langle u, v \rangle > 0$ since the cosine weight vanishes on $\langle u, v \rangle = 0$. -/
theorem weightedHemisphericalTransform_eq_setIntegral_pos (f : sphere (0 : E) 1 → ℝ)
    (ξ v : sphere (0 : E) 1) :
    weightedHemisphericalTransform f ξ v =
      ∫ u in {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 | 0 < ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ},
        ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (orthoSphereIncl ξ u)
        ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by
  set Sopen : Set (sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) := {u | 0 < ⟪(orthoSphereIncl ξ u : E), v.val⟫_ℝ}
  rw [weightedHemisphericalTransform_def,
    ← integral_indicator (measurableSet_hemisphericalSet ξ v),
    ← integral_indicator (measurableSet_openHemisphericalSet ξ v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hpos : u ∈ Sopen
  · rw [indicator_of_mem (mem_hemisphericalSet_iff.mpr (le_of_lt hpos)), indicator_of_mem hpos]
  · rw [indicator_of_notMem hpos]; by_cases hge : u ∈ hemisphericalSet ξ v
    · rw [indicator_of_mem hge,
        le_antisymm (not_lt.mp hpos) (mem_hemisphericalSet_iff.mp hge), zero_mul]
    · rw [indicator_of_notMem hge]
end Basic
/-! ### Section 2: Equator nullity and Funk antipodal decomposition -/
section EquatorNullity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma finrank_ortho_add_one (ξ : sphere (0 : E) 1) :
    Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ + 1 = Module.finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
  rw [finrank_span_singleton (ne_zero_of_sphere_one ξ)] at h; omega
variable [MeasurableSpace E] [BorelSpace E]
/-- When $\dim_{\mathbb{R}} E \ge 2$ and $\langle \xi, v \rangle = 0$ for $\xi, v \in S_E$, the
equator $\{u \in S((\mathbb{R} \cdot \xi)^\perp) \mid \langle u, v \rangle = 0\}$ has spherical
measure zero. -/
theorem toSphere_equator_eq_zero (hdim : 2 ≤ Module.finrank ℝ E)
    {ξ v : sphere (0 : E) 1} (horth : ⟪(ξ : E), (v : E)⟫_ℝ = 0) :
    (volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere
      {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 | ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = 0} = 0 := by
  set W := (ℝ ∙ (ξ : E))ᗮ
  have hW_add : Module.finrank ℝ W + 1 = Module.finrank ℝ E := finrank_ortho_add_one ξ
  have hW_pos : 1 ≤ Module.finrank ℝ W := by omega
  let vW : W := ⟨v.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth⟩
  have hvW_norm : ‖vW‖ = 1 := norm_eq_of_mem_sphere v
  rcases eq_or_lt_of_le hW_pos with hW1 | hW2
  · have hspan : (ℝ ∙ vW) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [← hW1, finrank_span_singleton (by intro h0; simp [h0] at hvW_norm)]
    have hempty : {u : sphere (0 : W) 1 | ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = 0} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : (u : W) ∈ _)
      have hcnorm : |c| = 1 := by
        have hun := norm_eq_of_mem_sphere u
        rwa [← hc, norm_smul, hvW_norm, mul_one, Real.norm_eq_abs] at hun
      intro h0; have hin : ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = c := by
        change ⟪(u : W), vW⟫_ℝ = c
        rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hvW_norm, one_pow, mul_one]
      rw [hin] at h0; simp [h0] at hcnorm
    rw [hempty, measure_empty]
  · have hW2' : 2 ≤ Module.finrank ℝ W := hW2
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    have heq_set : {u : sphere (0 : W) 1 | ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = 0} =
        (fun u : sphere (0 : W) 1 ↦ ⟪vW, (u : W)⟫_ℝ) ⁻¹' {(0 : ℝ)} := by
      ext u; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact @real_inner_comm W _ _ (u : W) vW ▸ Iff.rfl
    have hunif : uniformSphereMeasure W
        {u : sphere (0 : W) 1 | ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = 0} = 0 := by
      rw [heq_set, ← Measure.map_apply (continuous_const.inner continuous_subtypeVal).measurable
        (measurableSet_singleton 0), map_inner_uniformSphereMeasure hW2' vW, hvW_norm]
      simp only [one_mul]; rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x)
        (measurableSet_singleton 0), show (fun x : ℝ ↦ -1 + 2 * x) ⁻¹' {0} = {1 / 2} by
          ext x; simp only [mem_preimage, mem_singleton_iff]
          constructor <;> intro h <;> linarith,
        betaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton (1 / 2 : ℝ))]; simp
    rw [uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hunif
    exact (mul_eq_zero.mp hunif).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
/-- When $\dim_{\mathbb{R}} E \ge 2$ and $\langle \xi, v \rangle = 0$, $(H f)(\xi, v)$ equals the
open-hemisphere integral over $\langle u, v \rangle > 0$. -/
theorem hemisphericalTransform_eq_setIntegral_pos (hdim : 2 ≤ Module.finrank ℝ E)
    (f : sphere (0 : E) 1 → ℝ) {ξ v : sphere (0 : E) 1} (horth : ⟪(ξ : E), (v : E)⟫_ℝ = 0) :
    hemisphericalTransform f ξ v =
      ∫ u in {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 | 0 < ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ},
        f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by
  rw [hemisphericalTransform_def, show hemisphericalSet ξ v =
      {u | 0 < ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ} ∪
        {u | ⟪(orthoSphereIncl ξ u : E), (v : E)⟫_ℝ = 0} by
    ext u; simp only [mem_hemisphericalSet_iff, mem_union, mem_ofPred_eq]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)]
  exact setIntegral_congr_set <| ae_eq_set.mpr
    ⟨measure_mono_null (fun u hu ↦ hu.1.resolve_left hu.2) (toSphere_equator_eq_zero hdim horth),
      by rw [sdiff_eq_empty.mpr subset_union_left, measure_empty]⟩
/-- Antipodal hemisphere decomposition $(H f)(\xi, v) + (H f)(\xi, -v) = (F f)(\xi)$ for
continuous $f$ when $\dim_{\mathbb{R}} E \ge 2$ and $\langle \xi, v \rangle = 0$. -/
theorem hemisphericalTransform_add_neg_eq_funkTransform (hdim : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {ξ v : sphere (0 : E) 1}
    (horth : ⟪(ξ : E), (v : E)⟫_ℝ = 0) :
    hemisphericalTransform f ξ v + hemisphericalTransform f ξ (-v) = funkTransform f ξ := by
  have horth_neg : ⟪(ξ : E), ((-v : sphere (0 : E) 1) : E)⟫_ℝ = 0 := by
    change ⟪(ξ : E), -(v : E)⟫_ℝ = 0; rw [inner_neg_right, horth, neg_zero]
  rw [hemisphericalTransform_eq_setIntegral_pos hdim f horth_neg, hemisphericalTransform_def,
    show {u : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1 |
        0 < ⟪(orthoSphereIncl ξ u : E), ((-v : sphere (0 : E) 1) : E)⟫_ℝ} =
        (hemisphericalSet ξ v)ᶜ by
      ext u; simp only [mem_ofPred_eq, mem_compl_iff, mem_hemisphericalSet_iff]
      change 0 < ⟪(orthoSphereIncl ξ u : E), -(v : E)⟫_ℝ ↔ _
      rw [inner_neg_right, Left.neg_pos_iff, not_le], funkTransform_def]
  exact integral_add_compl (measurableSet_hemisphericalSet ξ v)
    (integrable_of_continuous_compact (hf.comp (continuous_orthoSphereIncl ξ)))
/-- For an even sphere function $f(-u) = f(u)$, $(H f)(\xi, -v) = (H f)(\xi, v)$. -/
theorem hemisphericalTransform_neg_right_of_even {f : sphere (0 : E) 1 → ℝ}
    (heven : ∀ u, f (-u) = f u) (ξ v : sphere (0 : E) 1) :
    hemisphericalTransform f ξ (-v) = hemisphericalTransform f ξ v := by
  let e : (ℝ ∙ (ξ : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (ξ : E))ᗮ := LinearIsometryEquiv.neg ℝ
  rw [hemisphericalTransform_def, hemisphericalTransform_def,
    ← integral_indicator (measurableSet_hemisphericalSet ξ (-v)),
    ← integral_indicator (measurableSet_hemisphericalSet ξ v),
    ← integral_toSphere_linearIsometryEquiv e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  have himg : orthoSphereIncl ξ (e.unitSphereEquiv u) = -orthoSphereIncl ξ u :=
    Subtype.ext (by simp [e, LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_orthoSphereIncl])
  have hmem : e.unitSphereEquiv u ∈ hemisphericalSet ξ (-v) ↔ u ∈ hemisphericalSet ξ v := by
    rw [mem_hemisphericalSet_iff, mem_hemisphericalSet_iff, himg]
    change 0 ≤ ⟪-(orthoSphereIncl ξ u : E), -(v : E)⟫_ℝ ↔ _
    rw [inner_neg_left, inner_neg_right, neg_neg]
  by_cases hu : u ∈ hemisphericalSet ξ v
  · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, himg, heven]
  · rw [indicator_of_notMem (fun h ↦ hu (hmem.mp h)), indicator_of_notMem hu]
/-- For continuous even $f : S_E \to \mathbb{R}$, $\dim_{\mathbb{R}} E \ge 2$, and
$\langle \xi, v \rangle = 0$, $(H f)(\xi, v) = \frac{1}{2} (F f)(\xi)$. -/
theorem hemisphericalTransform_eq_half_funkTransform_of_even (hdim : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (heven : ∀ u, f (-u) = f u)
    {ξ v : sphere (0 : E) 1} (horth : ⟪(ξ : E), (v : E)⟫_ℝ = 0) :
    hemisphericalTransform f ξ v = (1 / 2) * funkTransform f ξ := by
  have hsum := hemisphericalTransform_add_neg_eq_funkTransform hdim hf horth
  rw [hemisphericalTransform_neg_right_of_even heven] at hsum; linarith
end EquatorNullity
/-! ### Section 3: Groemer's hemispherical injectivity and weighted hemispherical injectivity -/
section GroemerInjectivity
private lemma nontrivial_euclideanSpace_fin {n : ℕ} [NeZero n] : Nontrivial (EFin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩; infer_instance
private lemma finrank_ortho_sphere {n : ℕ} (ξ : SFin (n + 1)) :
    Module.finrank ℝ (ℝ ∙ (ξ : EFin (n + 1)))ᗮ = n := by
  have h := finrank_ortho_add_one ξ; rw [finrank_euclideanSpace_fin] at h; omega
private lemma setIntegral_hemisphericalSet_fin_two_eq (ω : ℝ → ℝ) (f : SFin 2 → ℝ)
    {ξ v : SFin 2} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    ∫ u in hemisphericalSet ξ v,
        ω ⟪(orthoSphereIncl ξ u : EFin 2), v.val⟫_ℝ * f (orthoSphereIncl ξ u)
        ∂(volume : Measure (ℝ ∙ ξ.val)ᗮ).toSphere = ω 1 * f v := by
  let g : SFin 2 → ℝ := {w | 0 ≤ ⟪w.val, v.val⟫_ℝ}.indicator (fun w ↦ ω ⟪w.val, v.val⟫_ℝ * f w)
  have hcongr (u : sphere (0 : (ℝ ∙ ξ.val)ᗮ) 1) :
      (hemisphericalSet ξ v).indicator
        (fun u ↦ ω ⟪(orthoSphereIncl ξ u : EFin 2), v.val⟫_ℝ * f (orthoSphereIncl ξ u)) u =
      g (orthoSphereIncl ξ u) := by
    dsimp only [g]; by_cases hu : u ∈ hemisphericalSet ξ v
    · rw [indicator_of_mem hu, indicator_of_mem (mem_hemisphericalSet_iff.mp hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem fun h ↦ hu (mem_hemisphericalSet_iff.mpr h)]
  have hv_mem : v ∈ {w : SFin 2 | 0 ≤ ⟪w.val, v.val⟫_ℝ} := by
    rw [mem_ofPred_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have hnv_nmem : -v ∉ {w : SFin 2 | 0 ≤ ⟪w.val, v.val⟫_ℝ} := by
    rw [mem_ofPred_eq]; change ¬ 0 ≤ ⟪-(v : EFin 2), (v : EFin 2)⟫_ℝ
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  rw [← integral_indicator (measurableSet_hemisphericalSet ξ v),
    integral_congr_ae (Filter.Eventually.of_forall hcongr), ← funkTransform_def,
    funkTransform_fin_two_eq_add_neg g (by rw [real_inner_comm]; exact horth)]
  dsimp only [g]; rw [indicator_of_mem hv_mem, indicator_of_notMem hnv_nmem,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, add_zero]
/-- On $S^1 \subset \mathbb{R}^2$ with $\langle \xi, v \rangle = 0$, $(H f)(\xi, v) = f(v)$. -/
theorem hemisphericalTransform_fin_two_eq (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    {ξ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    hemisphericalTransform f ξ v = f v := by
  rw [hemisphericalTransform_def,
    (setIntegral_congr_fun (measurableSet_hemisphericalSet ξ v) fun _ _ ↦ (one_mul _).symm).trans
      (setIntegral_hemisphericalSet_fin_two_eq (fun _ ↦ 1) f horth), one_mul]
/-- On $S^1 \subset \mathbb{R}^2$ with $\langle \xi, v \rangle = 0$, $(H_w f)(\xi, v) = f(v)$. -/
theorem weightedHemisphericalTransform_fin_two_eq
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    {ξ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    weightedHemisphericalTransform f ξ v = f v := by
  rw [weightedHemisphericalTransform_def]
  exact (setIntegral_hemisphericalSet_fin_two_eq id f horth).trans (one_mul _)
private def rot90FinTwo (u : SFin 2) : SFin 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(u.val 1), u.val 0], by
    have hun := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hun
    simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.equiv] at hun ⊢
    change (-u.val 1) ^ 2 + (u.val 0) ^ 2 = 1; linarith⟩
private lemma inner_rot90FinTwo (u : SFin 2) : ⟪(rot90FinTwo u).val, u.val⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [rot90FinTwo, EuclideanSpace.equiv]; ring
private lemma norm_smul_add_smul_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (hab : a ^ 2 + b ^ 2 = 1) : ‖a • x + b • y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, @norm_add_sq_real, inner_smul_left,
    inner_smul_right, hxy, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
    hx, hy, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hab]
private lemma continuous_integral_param {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology X]
    {μ : Measure Y} [IsFiniteMeasure μ] {F : X → Y → ℝ}
    (hFx : ∀ y, Continuous (fun x ↦ F x y)) (hFy : ∀ x, Continuous (F x))
    {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) : Continuous (fun x ↦ ∫ y, F x y ∂μ) :=
  continuous_of_dominated (bound := fun _ ↦ C) (fun x ↦ (hFy x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ hC x y) (integrable_const C) (ae_of_all _ hFx)
private lemma orthogonalGroupMeasure_real_univ_ne_zero (n : ℕ) :
    (orthogonalGroupMeasure n).real univ ≠ 0 :=
  orthogonalGroupVolume_def n ▸ (orthogonalGroupVolume_pos n).ne'
private lemma isMulRightInvariant_orthogonalGroupMeasure (n : ℕ) :
    (orthogonalGroupMeasure n).IsMulRightInvariant := ⟨fun h ↦ by
  set μ := orthogonalGroupMeasure n; set ν := μ.map (· * h)
  have : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    dsimp only [ν]; rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) by ext x; simp [mul_assoc],
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hEq : μ univ = (Measure.haarScalarFactor ν μ : ℝ≥0∞) * μ univ := by
    have h1 := congrArg (fun m : Measure _ ↦ m univ) hsmul
    rwa [Measure.map_apply (by fun_prop : Measurable (· * h)) .univ, preimage_univ, smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1
  have hfac : Measure.haarScalarFactor ν μ = 1 := ENNReal.coe_eq_one.mp <|
    (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_ne_top μ univ)).mp (by rw [one_mul]; exact hEq.symm)
  rw [hsmul, hfac, one_smul]⟩
private def lastPole (m : ℕ) : SFin (m + 1) := ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩
private def embedCastSuccSphere (m : ℕ) (v : SFin m) : SFin (m + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun i ↦ v.val.ofLp i) 0), by
    have hv := congrArg (· ^ 2) (norm_eq_of_mem_sphere v)
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    rw [EuclideanSpace.norm_sq_eq] at hv; simpa using hv⟩
private lemma coe_embedCastSuccSphere_castSucc (m : ℕ) (v : SFin m) (i : Fin m) :
    (embedCastSuccSphere m v : EFin (m + 1)) i.castSucc = (v : EFin m) i := by
  rw [show (embedCastSuccSphere m v : EFin (m + 1)) =
    WithLp.toLp 2 (Fin.snoc (fun j ↦ v.val.ofLp j) 0) by rfl]; simp
private lemma coe_embedCastSuccSphere_last (m : ℕ) (v : SFin m) :
    (embedCastSuccSphere m v : EFin (m + 1)) (Fin.last m) = 0 := by
  rw [show (embedCastSuccSphere m v : EFin (m + 1)) =
    WithLp.toLp 2 (Fin.snoc (fun j ↦ v.val.ofLp j) 0) by rfl]; simp
private lemma inner_embedCastSuccSphere_lastPole (m : ℕ) (v : SFin m) :
    ⟪(embedCastSuccSphere m v : EFin (m + 1)), (lastPole m : EFin (m + 1))⟫_ℝ = 0 := by
  change ⟪_, EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫_ℝ = 0
  rw [EuclideanSpace.inner_single_right, coe_embedCastSuccSphere_last]; simp
private lemma continuous_embedCastSuccSphere (m : ℕ) : Continuous (embedCastSuccSphere m) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi <| Fin.lastCases
    (by simp only [Fin.snoc_last]; exact continuous_const) fun j ↦ by
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _
private lemma continuous_orthoAction (m : ℕ) :
    Continuous (fun p : OFin m × SFin m ↦ (toLIE p.1).unitSphereEquiv p.2) := by
  refine Continuous.subtype_mk (((PiLp.continuous_toLp 2 _).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtypeVal.comp continuous_snd)))).congr fun p ↦ ?_) _
  change WithLp.toLp 2 ((p.1 : Matrix (Fin m) (Fin m) ℝ).mulVec (WithLp.ofLp p.2.val)) = _
  simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
private lemma continuous_orthoAction_right (m : ℕ) (u : SFin m) :
    Continuous (fun g : OFin m ↦ (toLIE g).unitSphereEquiv u) :=
  (continuous_orthoAction m).comp (continuous_id.prodMk continuous_const)
private lemma map_orthogonalGroupMeasure_apply_sphere (m : ℕ) (u : SFin (m + 1)) :
    (orthogonalGroupMeasure (m + 1)).map (fun g ↦ (toLIE g).unitSphereEquiv u) =
      orthogonalGroupMeasure m univ • σFin (m + 1) := by
  obtain ⟨h, hh⟩ := orthogonalGroupLastColumn_surjective m u
  have hcomp : (fun g : OFin (m + 1) ↦ (toLIE g).unitSphereEquiv u) =
      orthogonalGroupLastColumn m ∘ (· * h) := funext fun g ↦ Subtype.ext <| by
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    congr 1; exact (congrArg Subtype.val hh).symm.trans (coe_orthogonalGroupLastColumn m h)
  have := isMulRightInvariant_orthogonalGroupMeasure (m + 1)
  rw [hcomp, ← Measure.map_map (continuous_orthogonalGroupLastColumn m).measurable
    (by fun_prop : Measurable (· * h)), map_mul_right_eq_self (orthogonalGroupMeasure (m + 1)) h,
    map_orthogonalGroupLastColumn_orthogonalGroupMeasure m]
private def clampUnit (z : ℝ) : ℝ := max (-1) (min 1 z)
private lemma clampUnit_mem_Icc (z : ℝ) : clampUnit z ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma clampUnit_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : clampUnit z = z := by
  dsimp [clampUnit]; rw [min_eq_right hz.2, max_eq_right hz.1]
private def ringPoint (m : ℕ) (z : ℝ) (v : SFin m) : SFin (m + 1) :=
  ⟨Real.sqrt (1 - (clampUnit z) ^ 2) • (embedCastSuccSphere m v : EFin (m + 1)) +
    clampUnit z • (lastPole m : EFin (m + 1)), mem_sphere_zero_iff_norm.mpr <| by
    have hz := clampUnit_mem_Icc z
    exact norm_smul_add_smul_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
      (inner_embedCastSuccSphere_lastPole m v)
      (by rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; ring)⟩
private lemma ringPoint_one (m : ℕ) (v : SFin m) : ringPoint m 1 v = lastPole m :=
  Subtype.ext (by simp [ringPoint, clampUnit_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩])
private lemma continuous_ringPoint_left (m : ℕ) (v : SFin m) :
    Continuous (fun z : ℝ ↦ ringPoint m z v) := by
  have hc : Continuous clampUnit := continuous_const.max (continuous_const.min continuous_id)
  exact Continuous.subtype_mk (((Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2))).smul
    continuous_const).add (hc.smul continuous_const)) _
private lemma continuous_ringPoint_right (m : ℕ) (z : ℝ) :
    Continuous (fun v : SFin m ↦ ringPoint m z v) :=
  Continuous.subtype_mk (((continuous_const (y := Real.sqrt (1 - (clampUnit z) ^ 2))).smul
    (continuous_subtypeVal.comp (continuous_embedCastSuccSphere m))).add continuous_const) _
private lemma blockSucc_apply_castSucc (m : ℕ) (k : OFin m) (u : EFin (m + 1)) (i : Fin m) :
    (toLIE (orthogonalBlockSucc ℝ m k) u) i.castSucc =
      (toLIE k ((EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ u j.castSucc))) i := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, coe_orthogonalBlockSucc,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.blockSucc_castSucc_castSucc, Matrix.blockSucc_castSucc_last, zero_mul, add_zero,
    EuclideanSpace.equiv]; rfl
private lemma blockSucc_apply_last (m : ℕ) (k : OFin m) (u : EFin (m + 1)) :
    (toLIE (orthogonalBlockSucc ℝ m k) u) (Fin.last m) = u (Fin.last m) := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, coe_orthogonalBlockSucc,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.blockSucc_last_castSucc, Matrix.blockSucc_last_last, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add]
private lemma integral_orthogonalBlockSucc_eq_zonal {m : ℕ} (hm : 1 ≤ m) {f : SFin (m + 1) → ℝ}
    (hf : Continuous f) (u : SFin (m + 1)) :
    ∫ k : OFin m, f ((toLIE (orthogonalBlockSucc ℝ m k)).unitSphereEquiv u)
        ∂orthogonalGroupMeasure m = (orthogonalGroupMeasure m).real univ *
      ∫ v : SFin m, f (ringPoint m ((u : EFin (m + 1)) (Fin.last m)) v)
        ∂uniformSphereMeasure (EFin m) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have : NeZero (d + 1) := ⟨d.succ_ne_zero⟩; have := nontrivial_euclideanSpace_fin (n := d + 1)
  set z : ℝ := u.val (Fin.last (d + 1))
  set w : EFin (d + 1) := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun j ↦ u.val j.castSucc)
  have hnorm_sq : ‖w‖ ^ 2 + z ^ 2 = 1 := by
    have hun := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, one_pow] at hun
    rw [EuclideanSpace.norm_sq_eq]; simpa [w, z, EuclideanSpace.equiv, sq_abs] using hun
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [← sq_le_sq₀ (abs_nonneg z) zero_le_one, sq_abs, one_pow]; linarith [sq_nonneg ‖w‖]
  have hr : ‖w‖ = Real.sqrt (1 - (clampUnit z) ^ 2) := by
    rw [clampUnit_eq_of_mem_Icc hz_mem, eq_comm,
      Real.sqrt_eq_iff_eq_sq (by linarith [sq_nonneg ‖w‖]) (norm_nonneg _)]; linarith
  let v₀ : SFin (d + 1) := radialDir (lastPole d) w
  have hkw : w = ‖w‖ • v₀.val := by
    dsimp only [v₀, radialDir]; by_cases hw : w = 0; · simp [hw]
    rw [indicator_of_notMem hw, indicator_of_mem hw, zero_add, smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr hw).ne', one_smul]
  have hact (k : OFin (d + 1)) : (toLIE (orthogonalBlockSucc ℝ (d + 1) k)).unitSphereEquiv u =
      ringPoint (d + 1) z ((toLIE k).unitSphereEquiv v₀) := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; ext i
    refine Fin.lastCases (by rw [blockSucc_apply_last]; simp [ringPoint,
      coe_embedCastSuccSphere_last, lastPole, clampUnit_eq_of_mem_Icc hz_mem, z]) (fun j ↦ ?_) i
    rw [blockSucc_apply_castSucc]; change (toLIE k w) j = _
    conv_lhs => rw [hkw, map_smul, PiLp.smul_apply, smul_eq_mul]
    simp only [ringPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      coe_embedCastSuccSphere_castSucc, lastPole, PiLp.single_apply, Fin.castSucc_ne_last,
      ↓reduceIte, mul_zero, add_zero, ← hr, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  have hcr : Continuous (fun v : SFin (d + 1) ↦ f (ringPoint (d + 1) z v)) :=
    hf.comp (continuous_ringPoint_right (d + 1) z)
  set σ := σFin (d + 1); simp_rw [hact]
  rw [← integral_map (continuous_orthoAction_right (d + 1) v₀).measurable.aemeasurable
      hcr.aestronglyMeasurable, map_orthogonalGroupMeasure_apply_sphere d v₀,
    integral_smul_measure, smul_eq_mul, uniformSphereMeasure_def, integral_smul_measure,
    smul_eq_mul, Measure.real, orthogonalGroupMeasure_univ_succ d, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have hσ : (σ univ).toReal * (σ univ).toReal⁻¹ = 1 :=
    mul_inv_cancel₀ (toSphere_volume_real_univ_pos (k := d + 1) (by omega)).ne'
  linear_combination -((orthogonalGroupMeasure d univ).toReal *
    ∫ v : SFin (d + 1), f (ringPoint (d + 1) z v) ∂σ) * hσ
private lemma continuous_orthogonalBlockSucc (m : ℕ) :
    Continuous (fun k : OFin m ↦ orthogonalBlockSucc ℝ m k) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  change Continuous (fun k : OFin m ↦ (orthogonalBlockSucc ℝ m k : Matrix _ _ ℝ) i j)
  rw [show (fun k : OFin m ↦ (orthogonalBlockSucc ℝ m k : Matrix _ _ ℝ) i j) =
      fun k : OFin m ↦ Matrix.blockSucc (k.val : Matrix (Fin m) (Fin m) ℝ) i j from
    funext fun k ↦ congrFun₂ (coe_orthogonalBlockSucc ℝ m k) i j]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp only [Matrix.blockSucc_last_last, Matrix.blockSucc_last_castSucc,
      Matrix.blockSucc_castSucc_last, Matrix.blockSucc_castSucc_castSucc] <;>
    first | exact continuous_const | exact
      (continuous_apply_apply _ _).comp continuous_subtypeVal
private lemma integral_Ici_beta_change_of_vars {n : ℕ} (hn : 3 ≤ n) {q : ℝ} (hq : 0 < q)
    {Φ : ℝ → ℝ} (h0 : ∫ x : ℝ, (Ici (0 : ℝ)).indicator Φ (q * (-1 + 2 * x))
        ∂betaMeasure (((n : ℝ) - 2) / 2) (((n : ℝ) - 2) / 2) = 0) :
    ∫ τ in (0 : ℝ)..q, Φ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) = 0 := by
  set a : ℝ := ((n : ℝ) - 2) / 2; set g : ℝ → ℝ := fun τ ↦ Φ τ * (q ^ 2 - τ ^ 2) ^ (a - 1)
  have ha : 0 < a := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; dsimp [a]; linarith
  rw [integral_betaMeasure_eq_one_div_beta_smul ha ha, smul_eq_mul] at h0
  have hIoo : ∫ x in Ioo (0 : ℝ) 1,
      (x ^ (a - 1) * (1 - x) ^ (a - 1)) * (Ici (0 : ℝ)).indicator Φ (q * (-1 + 2 * x)) = 0 :=
    have := beta_pos ha ha
    by simpa only [smul_eq_mul] using (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hsub (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (x ^ (a - 1) * (1 - x) ^ (a - 1)) * (Ici (0 : ℝ)).indicator Φ (q * (-1 + 2 * x)) =
      (4 * q ^ 2) ^ (1 - a) * (Ici (0 : ℝ)).indicator g (2 * q * x + -q) := by
    have h4q : 0 < 4 * q ^ 2 := by positivity
    have hpow : (4 * q ^ 2) ^ (1 - a) * (4 * q ^ 2) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add h4q]; norm_num
    rw [show q * (-1 + 2 * x) = 2 * q * x + -q by ring]
    by_cases hm : 2 * q * x + -q ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hm, indicator_of_mem hm]; dsimp only [g]
      rw [show q ^ 2 - (2 * q * x + -q) ^ 2 = (4 * q ^ 2) * (x * (1 - x)) by ring,
        Real.mul_rpow h4q.le (mul_pos hx.1 (sub_pos.mpr hx.2)).le,
        Real.mul_rpow hx.1.le (sub_pos.mpr hx.2).le]
      linear_combination -((x ^ (a - 1) * (1 - x) ^ (a - 1)) * Φ (2 * q * x + -q)) * hpow
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hsub, integral_const_mul] at hIoo
  have hcomp := intervalIntegral.integral_comp_mul_add (f := (Ici (0 : ℝ)).indicator g)
    (a := (0 : ℝ)) (b := 1) (c := 2 * q) (d := -q) (by positivity)
  rw [show 2 * q * 0 + -q = -q by ring, show 2 * q * 1 + -q = q by ring, smul_eq_mul,
    show ∫ x in (0 : ℝ)..1, (Ici (0 : ℝ)).indicator g (2 * q * x + -q) = 0 by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact (mul_eq_zero.mp hIoo).resolve_left (Real.rpow_pos_of_pos (by positivity) _).ne']
    at hcomp
  have hfull : ∫ τ in (-q)..q, (Ici (0 : ℝ)).indicator g τ = 0 :=
    (mul_eq_zero.mp hcomp.symm).resolve_left (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ici, show Ioo (-q) q ∩ Ici (0 : ℝ) = Ico (0 : ℝ) q by
      ext τ; simp only [mem_inter_iff, mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hq.le] at hfull
  rwa [show ((n : ℝ) - 4) / 2 = a - 1 by dsimp [a]; ring]
private lemma eval_one_eq_zero_of_abel_eq_zero {n : ℕ} (hn : 3 ≤ n) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (habel : ∀ q ∈ Ioc (0 : ℝ) 1,
      ∫ τ in (0 : ℝ)..q, ψ τ * (q ^ 2 - τ ^ 2) ^ (((n : ℝ) - 4) / 2) = 0) : ψ 1 = 0 := by
  have hpoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∫ τ in (0 : ℝ)..t, ψ τ * (t ^ 2 - τ ^ 2) ^ (n - 3) = 0 := by
    have hswap := MeasureTheory.integral_abel_funk_kernel_swap hn ht.1 hψ
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun q hq ↦ by
      rw [uIcc_of_le ht.1] at hq; rcases hq.1.eq_or_lt with rfl | hqp; · simp
      rw [habel q ⟨hqp, hq.2.trans ht.2⟩, zero_mul, zero_mul],
      intervalIntegral.integral_zero] at hswap
    have hn1 : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    exact (mul_eq_zero.mp hswap.symm).resolve_left (div_pos (mul_pos (Real.Gamma_pos_of_pos hn1)
      (Real.Gamma_pos_of_pos hn1)) (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))).ne'
  let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..Real.sqrt s, ψ τ * (s - τ ^ 2) ^ (n - 3)
  have hiter0 (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      iteratedDerivWithin (n - 3) G (Iic 1) (u ^ 2) = 0 := by
    have hu_sq : u ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hu.1 2, by nlinarith [hu.1, hu.2]⟩
    have hev : G =ᶠ[nhdsWithin (u ^ 2) (Iic 1)] (0 : ℝ → ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu_sq.1), self_mem_nhdsWithin]
        with s hp hl
      simpa [G, Real.sq_sqrt hp.le] using hpoly _ ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hl⟩
    rw [(hev.iteratedDerivWithin (n - 3)).self_of_nhdsWithin hu_sq.2,
      iteratedDerivWithin_const_zero]
  have hd0 : derivWithin (fun u : ℝ ↦ iteratedDerivWithin (n - 3) G (Iic 1) (u ^ 2))
      (Icc 0 1) 1 = 0 := ((hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ))
    |>.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with u hp hm; exact hiter0 u ⟨hp, hm.2⟩) (hiter0 1 ⟨zero_lt_one, le_rfl⟩)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hinv :=
    MeasureTheory.derivWithin_Icc_iteratedDerivWithin_integral_mul_sub_sq_pow (n - 3) hψ
  rw [hd0] at hinv
  exact (mul_eq_zero.mp hinv.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
private lemma eq_zero_of_setIntegral_hemisphericalSet_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : SFin n → ℝ} (hf : Continuous f) {ω : ℝ → ℝ} (hω : Continuous ω) (hω1 : ω 1 ≠ 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : φ 1 ≠ 0) {c : ℝ → ℝ} (hc : ∀ q > 0, c q ≠ 0)
    (hscale : ∀ q > 0, ∀ τ, ω (q⁻¹ * τ) = c q * φ τ)
    (hvanish : ∀ ξ v : SFin n, ⟪ξ.val, v.val⟫_ℝ = 0 →
      ∫ u in hemisphericalSet ξ v, ω ⟪(orthoSphereIncl ξ u : EFin n), v.val⟫_ℝ *
        f (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ ξ.val)ᗮ).toSphere = 0) :
    ∀ u, f u = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact fun u ↦ (mul_eq_zero.mp ((setIntegral_hemisphericalSet_fin_two_eq ω f
      (inner_rot90FinTwo u)).symm.trans (hvanish (rot90FinTwo u) u (inner_rot90FinTwo u)))
        ).resolve_left hω1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hlast_zero {g : SFin (m + 1) → ℝ} (hg : Continuous g)
        (hg_vanish : ∀ ξ v : SFin (m + 1), ⟪ξ.val, v.val⟫_ℝ = 0 →
          ∫ u in hemisphericalSet ξ v, ω ⟪(orthoSphereIncl ξ u : EFin (m + 1)), v.val⟫_ℝ *
            g (orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ ξ.val)ᗮ).toSphere = 0) :
        g (lastPole m) = 0 := by
      have : NeZero m := ⟨by omega⟩; have := nontrivial_euclideanSpace_fin (n := m)
      let ψ : ℝ → ℝ := fun z ↦ ∫ v : SFin m, g (ringPoint m z v) ∂uniformSphereMeasure (EFin m)
      let Φ : ℝ → ℝ := fun τ ↦ φ τ * ψ τ
      have hψ_cont : Continuous ψ := by
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
        exact continuous_integral_param (fun v ↦ hg.comp (continuous_ringPoint_left m v))
          (fun z ↦ hg.comp (continuous_ringPoint_right m z))
          (fun _ _ ↦ (hC _ (mem_univ _)).trans (le_max_left C 0))
      have hΦ_cont : Continuous Φ := hφ.mul hψ_cont
      have hψ_one : Φ 1 = φ 1 * g (lastPole m) := by
        simp_rw [Φ, ψ, ringPoint_one, integral_const, smul_eq_mul, Measure.real,
          measure_univ (μ := uniformSphereMeasure (EFin m)), ENNReal.toReal_one, one_mul]
      have hΦ1_zero : Φ 1 = 0 := by
        refine eval_one_eq_zero_of_abel_eq_zero (n := m + 1) (by omega) hΦ_cont
          fun q ⟨hq, hq1⟩ ↦ ?_
        set s : ℝ := Real.sqrt (1 - q ^ 2)
        have hs_sq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
        let e0 : EFin (m + 1) := EuclideanSpace.single ⟨0, by omega⟩ 1; let el := (lastPole m).val
        have hel : ‖el‖ = 1 := norm_eq_of_mem_sphere (lastPole m)
        have he0l : ⟪e0, el⟫_ℝ = 0 := by
          simp [e0, el, lastPole, EuclideanSpace.inner_single_left]; omega
        let ξvec : EFin (m + 1) := q • e0 + s • el
        have hξnorm : ‖ξvec‖ = 1 :=
          norm_smul_add_smul_eq_one (by simp [e0]) hel he0l (by linarith)
        let ξ₀ : SFin (m + 1) := ⟨ξvec, mem_sphere_zero_iff_norm.mpr hξnorm⟩; set W := (ℝ ∙ ξ₀.val)ᗮ
        have hξl : ⟪el, ξvec⟫_ℝ = s := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_comm e0 el, he0l, real_inner_self_eq_norm_sq, hel]; ring
        let vq : W := ⟨el - s • ξvec, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
          change ⟪el - s • ξvec, ξvec⟫_ℝ = 0
          rw [inner_sub_left, real_inner_smul_left, hξl, real_inner_self_eq_norm_sq, hξnorm]
          ring⟩
        have hvq_norm : ‖vq‖ = q := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hq.le, ← Submodule.norm_coe]
          change ‖el - s • ξvec‖ ^ 2 = _
          rw [@norm_sub_sq_real, real_inner_smul_right, hξl, hel, norm_smul, Real.norm_eq_abs,
            hξnorm, mul_one, sq_abs]; linarith [hs_sq]
        let v₀ : SFin (m + 1) := ⟨q⁻¹ • (vq : EFin (m + 1)), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Submodule.norm_coe, hvq_norm,
            Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']⟩
        have horth₀ : ⟪ξ₀.val, v₀.val⟫_ℝ = 0 := by
          change ⟪ξvec, q⁻¹ • (vq : EFin (m + 1))⟫_ℝ = 0
          rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
              vq.property,
            mul_zero]
        let T (k : OFin m) := toLIE (orthogonalBlockSucc ℝ m k)
        have hint_zero : ∫ k : OFin m, (∫ u in hemisphericalSet ξ₀ v₀,
            ω ⟪(orthoSphereIncl ξ₀ u : EFin (m + 1)), v₀.val⟫_ℝ *
              g ((T k).unitSphereEquiv (orthoSphereIncl ξ₀ u))
            ∂(volume : Measure W).toSphere) ∂orthogonalGroupMeasure m = 0 :=
          integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k ↦ by
            dsimp only; rw [setIntegral_hemisphericalSet_comp_linearIsometryEquiv (T k) ω g ξ₀ v₀]
            exact hg_vanish _ _ (by
              rw [(T k).coe_unitSphereEquiv_apply, (T k).coe_unitSphereEquiv_apply,
                (T k).inner_map_map]; exact horth₀))
        have hw_cont : Continuous (Function.uncurry fun (k : OFin m) (u : sphere (0 : W) 1) ↦
            ω ⟪(orthoSphereIncl ξ₀ u : EFin (m + 1)), v₀.val⟫_ℝ *
              g ((T k).unitSphereEquiv (orthoSphereIncl ξ₀ u))) :=
          (hω.comp (((continuous_subtypeVal.comp
            ((continuous_orthoSphereIncl ξ₀).comp continuous_snd)).inner continuous_const))).mul
            (hg.comp ((continuous_orthoAction (m + 1)).comp
              (((continuous_orthogonalBlockSucc m).comp continuous_fst).prodMk
                ((continuous_orthoSphereIncl ξ₀).comp continuous_snd))))
        rw [integral_integral_swap (integrable_of_continuous_compact
          (μ := (orthogonalGroupMeasure m).prod
            ((volume : Measure W).toSphere.restrict (hemisphericalSet ξ₀ v₀))) hw_cont)]
          at hint_zero
        simp_rw [integral_const_mul, show ∀ u : sphere (0 : W) 1,
            ∫ k : OFin m, g ((T k).unitSphereEquiv (orthoSphereIncl ξ₀ u))
              ∂orthogonalGroupMeasure m = (orthogonalGroupMeasure m).real univ *
              ψ ((orthoSphereIncl ξ₀ u : EFin (m + 1)) (Fin.last m)) from
          fun u ↦ integral_orthogonalBlockSucc_eq_zonal (by omega) hg _] at hint_zero
        have hlast (u : sphere (0 : W) 1) :
            (orthoSphereIncl ξ₀ u : EFin (m + 1)) (Fin.last m) = ⟪vq, (u : W)⟫_ℝ := by
          have hu_orth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.val.property
          change (u.val : EFin (m + 1)) (Fin.last m) = ⟪el - s • ξvec, (u.val : EFin (m + 1))⟫_ℝ
          rw [inner_sub_left, real_inner_smul_left, hu_orth, mul_zero, sub_zero]
          simp [el, lastPole, EuclideanSpace.inner_single_left]
        have hin_v0 (u : sphere (0 : W) 1) :
            ⟪(orthoSphereIncl ξ₀ u : EFin (m + 1)), v₀.val⟫_ℝ = q⁻¹ * ⟪vq, (u : W)⟫_ℝ := by
          change ⟪(u.val : EFin (m + 1)), q⁻¹ • (vq : EFin (m + 1))⟫_ℝ = q⁻¹ * ⟪vq, (u : W)⟫_ℝ
          rw [real_inner_smul_right]; exact congrArg (q⁻¹ * ·) (real_inner_comm vq (u : W))
        have hset : hemisphericalSet ξ₀ v₀ = {u : sphere (0 : W) 1 | 0 ≤ ⟪vq, (u : W)⟫_ℝ} := by
          ext u; rw [mem_hemisphericalSet_iff, mem_ofPred_eq, hin_v0,
            mul_nonneg_iff_of_pos_left (inv_pos.mpr hq)]
        simp_rw [hin_v0, hlast, hscale q hq, show ∀ u : sphere (0 : W) 1,
            c q * φ ⟪vq, (u : W)⟫_ℝ * ((orthogonalGroupMeasure m).real univ * ψ ⟪vq, (u : W)⟫_ℝ) =
            (c q * (orthogonalGroupMeasure m).real univ) * Φ ⟪vq, (u : W)⟫_ℝ from fun _ ↦ by
          dsimp only [Φ]; ring, integral_const_mul] at hint_zero
        have hW_int : ∫ u in hemisphericalSet ξ₀ v₀, Φ ⟪vq, (u : W)⟫_ℝ
            ∂(volume : Measure W).toSphere = 0 :=
          (mul_eq_zero.mp hint_zero).resolve_left
            (mul_ne_zero (hc q hq) (orthogonalGroupMeasure_real_univ_ne_zero m))
        rw [hset, ← integral_indicator (isClosed_le continuous_const
          (continuous_const.inner continuous_subtypeVal)).measurableSet] at hW_int
        have hW_unif : ∫ u : sphere (0 : W) 1,
            (Ici (0 : ℝ)).indicator Φ ⟪vq, (u : W)⟫_ℝ ∂uniformSphereMeasure W = 0 := by
          rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
            show (fun u : sphere (0 : W) 1 ↦ (Ici (0 : ℝ)).indicator Φ ⟪vq, (u : W)⟫_ℝ) =
              {u : sphere (0 : W) 1 | 0 ≤ ⟪vq, (u : W)⟫_ℝ}.indicator (fun u ↦ Φ ⟪vq, (u : W)⟫_ℝ)
              from funext fun u ↦ by
                by_cases hu : 0 ≤ ⟪vq, (u : W)⟫_ℝ
                · rw [indicator_of_mem hu, indicator_of_mem hu]
                · rw [indicator_of_notMem hu, indicator_of_notMem hu],
            hW_int, mul_zero]
        have hmap := map_inner_uniformSphereMeasure (E := W)
          (by rw [finrank_ortho_sphere ξ₀]; omega) vq
        rw [finrank_ortho_sphere ξ₀, hvq_norm] at hmap
        have hmi : Measurable ((Ici (0 : ℝ)).indicator Φ) :=
          hΦ_cont.measurable.indicator measurableSet_Ici
        rw [← integral_map (continuous_const.inner continuous_subtypeVal).measurable.aemeasurable
            hmi.aestronglyMeasurable, hmap,
          integral_map (by fun_prop : Measurable fun x : ℝ ↦ q * (-1 + 2 * x)).aemeasurable
            hmi.aestronglyMeasurable,
          show ((m : ℝ) - 1) / 2 = (((m + 1 : ℕ) : ℝ) - 2) / 2 by push_cast; ring] at hW_unif
        exact integral_Ici_beta_change_of_vars (n := m + 1) (by omega) hq hW_unif
      rw [hψ_one] at hΦ1_zero; exact (mul_eq_zero.mp hΦ1_zero).resolve_left hφ1
    intro u; obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_apply_eq
      ((norm_eq_of_mem_sphere (lastPole m)).trans (norm_eq_of_mem_sphere u).symm)
    have h0 := hlast_zero (g := fun w ↦ f (T.unitSphereEquiv w))
      (hf.comp T.isometry_unitSphereEquiv.continuous) fun ξ v horth ↦ by
        rw [setIntegral_hemisphericalSet_comp_linearIsometryEquiv T ω f ξ v]
        exact hvanish (T.unitSphereEquiv ξ) (T.unitSphereEquiv v) (by
          rw [T.coe_unitSphereEquiv_apply, T.coe_unitSphereEquiv_apply, T.inner_map_map]
          exact horth)
    rwa [show T.unitSphereEquiv (lastPole m) = u from Subtype.ext (by simpa using hT)] at h0
/-- **Groemer's hemispherical kernel theorem** ($n \ge 2$): any continuous $f : S^{n-1} \to
\mathbb{R}$ vanishing on all hemispheres ($\langle \xi, v \rangle = 0$) is identically zero. -/
theorem eq_zero_of_hemisphericalTransform_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hhemi : ∀ ξ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪ξ.val, v.val⟫_ℝ = 0 → hemisphericalTransform f ξ v = 0) : ∀ u, f u = 0 :=
  eq_zero_of_setIntegral_hemisphericalSet_eq_zero hn hf continuous_const one_ne_zero
    continuous_const one_ne_zero (fun _ _ ↦ one_ne_zero) (fun _ _ _ ↦ (one_mul 1).symm)
    fun ξ v horth ↦ by
      rw [setIntegral_congr_fun (measurableSet_hemisphericalSet ξ v) fun _ _ ↦ one_mul _]
      exact hhemi ξ v horth
/-- **Groemer's hemispherical injectivity theorem** ($n \ge 2$): continuous functions on $S^{n-1}$
are uniquely determined by their hemispherical integrals over orthogonal pairs $(\xi, v)$. -/
theorem eq_of_hemisphericalTransform_eq {n : ℕ} (hn : 2 ≤ n)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hhemi : ∀ ξ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪ξ.val, v.val⟫_ℝ = 0 → hemisphericalTransform f ξ v = hemisphericalTransform g ξ v) :
    ∀ u, f u = g u := fun u ↦ by
  have h0 := eq_zero_of_hemisphericalTransform_eq_zero hn (hf.sub hg) (fun ξ v horth ↦ by
    change hemisphericalTransform (fun w ↦ f w - g w) ξ v = 0
    rw [hemisphericalTransform_sub hf hg, hhemi ξ v horth, sub_self]) u
  dsimp only [Pi.sub_apply] at h0; linarith
/-- **Cosine-weighted hemispherical kernel theorem** ($n \ge 2$): any continuous $f : S^{n-1} \to
\mathbb{R}$ with vanishing weighted hemispherical integrals is identically zero. -/
theorem eq_zero_of_weightedHemisphericalTransform_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hwhemi : ∀ ξ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪ξ.val, v.val⟫_ℝ = 0 → weightedHemisphericalTransform f ξ v = 0) : ∀ u, f u = 0 :=
  eq_zero_of_setIntegral_hemisphericalSet_eq_zero hn hf continuous_id one_ne_zero
    continuous_id one_ne_zero (fun _ hq ↦ inv_ne_zero hq.ne') (fun _ _ _ ↦ rfl) hwhemi
/-- **Cosine-weighted hemispherical injectivity theorem** ($n \ge 2$): continuous functions on
$S^{n-1}$ are uniquely determined by their weighted hemispherical integrals. -/
theorem eq_of_weightedHemisphericalTransform_eq {n : ℕ} (hn : 2 ≤ n)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hwhemi : ∀ ξ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪ξ.val, v.val⟫_ℝ = 0 →
      weightedHemisphericalTransform f ξ v = weightedHemisphericalTransform g ξ v) :
    ∀ u, f u = g u := fun u ↦ by
  have h0 := eq_zero_of_weightedHemisphericalTransform_eq_zero hn (hf.sub hg) (fun ξ v horth ↦ by
    change weightedHemisphericalTransform (fun w ↦ f w - g w) ξ v = 0
    rw [weightedHemisphericalTransform_sub hf hg, hwhemi ξ v horth, sub_self]) u
  dsimp only [Pi.sub_apply] at h0; linarith
end GroemerInjectivity
/-! ### Section 4: Spherical two-plane polar coarea decomposition -/
section PlaneSliceCoarea
/-- Unit vector $z_0 u_0 + z_1 u_1 \in S^{n-1}$ for $z \in S^1$ and orthonormal $u_0, u_1$. -/
def planeCircleVec {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨z.val 0 • u₀ + z.val 1 • u₁, mem_sphere_zero_iff_norm.mpr <|
    norm_smul_add_smul_eq_one hu₀ hu₁ horth <| by
      have hz := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hz
      simpa only [Real.norm_eq_abs, sq_abs] using hz⟩
@[simp, grind =]
theorem coe_planeCircleVec {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (planeCircleVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n)) =
      z.val 0 • u₀ + z.val 1 • u₁ := by rfl
/-- Orthogonal unit vector $-z_1 u_0 + z_0 u_1 \in S^{n-1}$ rotating `Convex.planeCircleVec`. -/
def planePerpVec {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨-(z.val 1) • u₀ + z.val 0 • u₁, mem_sphere_zero_iff_norm.mpr <|
    norm_smul_add_smul_eq_one hu₀ hu₁ horth <| by
      have hz := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hz
      simp only [Real.norm_eq_abs, sq_abs] at hz; linarith⟩
@[simp, grind =]
theorem coe_planePerpVec {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (planePerpVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n)) =
      -(z.val 1) • u₀ + z.val 0 • u₁ := by rfl
/-- `Convex.planePerpVec` and `Convex.planeCircleVec` are pointwise orthogonal on $S^1$. -/
theorem inner_planePerpVec_planeCircleVec {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪(planePerpVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n)),
      (planeCircleVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
  have horth' : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [coe_planePerpVec, coe_planeCircleVec, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu₀, hu₁, horth, horth']; ring
/-- Normalized $(u_0, u_1)$-plane direction in $S^1$ (defaulting to $(1, 0)$ on $U^\perp$). -/
def planeProj {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  radialDir ⟨EuclideanSpace.single 0 1, by simp⟩
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![⟪x, u₀⟫_ℝ, ⟪x, u₁⟫_ℝ])
/-- `Convex.planeProj` is Borel measurable on $\mathbb{R}^n$. -/
theorem measurable_planeProj {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n)) :
    Measurable (planeProj u₀ u₁) :=
  (measurable_radialDir _).comp (((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
    continuous_pi fun i ↦ Fin.cases (continuous_id.inner continuous_const)
      (fun j ↦ Fin.cases (continuous_id.inner continuous_const) (fun k ↦ Fin.elim0 k) j) i
        ).measurable)
/-- On the open hemisphere $\langle u, v(z) \rangle > 0$, `Convex.planeProj` equals $z$. -/
theorem planeProj_orthoSphereIncl_eq {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n))
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {u : sphere (0 : (ℝ ∙ (planePerpVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n)))ᗮ) 1}
    (hpos : 0 < ⟪(orthoSphereIncl (planePerpVec u₀ u₁ hu₀ hu₁ horth z) u :
      EuclideanSpace ℝ (Fin n)),
      (planeCircleVec u₀ u₁ hu₀ hu₁ horth z : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    planeProj u₀ u₁ (orthoSphereIncl (planePerpVec u₀ u₁ hu₀ hu₁ horth z) u :
      EuclideanSpace ℝ (Fin n)) = z := by
  set x : EFin n := (orthoSphereIncl (planePerpVec u₀ u₁ hu₀ hu₁ horth z) u : EFin n)
  set c : ℝ := ⟪x, (planeCircleVec u₀ u₁ hu₀ hu₁ horth z : EFin n)⟫_ℝ
  have hperp : ⟪x, (planePerpVec u₀ u₁ hu₀ hu₁ horth z : EFin n)⟫_ℝ = 0 :=
    inner_orthoSphereIncl_eq_zero _ u
  rw [coe_planePerpVec, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hperp
  have hcirc : z.val 0 * ⟪x, u₀⟫_ℝ + z.val 1 * ⟪x, u₁⟫_ℝ = c := by
    dsimp only [c]; rw [coe_planeCircleVec, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have hz_sq : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
    have hz := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hz
    simpa only [Real.norm_eq_abs, sq_abs] using hz
  have hx0 : ⟪x, u₀⟫_ℝ = c * z.val 0 := by
    linear_combination z.val 0 * hcirc - z.val 1 * hperp - (⟪x, u₀⟫_ℝ) * hz_sq
  have hx1 : ⟪x, u₁⟫_ℝ = c * z.val 1 := by
    linear_combination z.val 1 * hcirc + z.val 0 * hperp - (⟪x, u₁⟫_ℝ) * hz_sq
  change radialDir _ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![⟪x, u₀⟫_ℝ, ⟪x, u₁⟫_ℝ]) = z
  rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![⟪x, u₀⟫_ℝ, ⟪x, u₁⟫_ℝ] = c • z.val by
    ext i; fin_cases i <;> simp [hx0, hx1]]
  exact radialDir_smul_pos _ z hpos
private lemma lintegral_Ioi_pow_indicator_Ioo (k : ℕ) (c : ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ c) r =
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) * c := by
  have hcongr (r : ℝ) : ENNReal.ofReal (r ^ k) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ c) r =
      (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ k) * c) r := by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  simp_rw [hcongr]; rw [lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    lintegral_mul_const c (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        ((continuous_pow k).intervalIntegrable 0 1))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ pow_nonneg hr.1.le k),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div]; push_cast; rfl
private def planeSpanIsometry {n : ℕ} (u₀ u₁ : EFin n)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0) : EFin 2 →ₗᵢ[ℝ] EFin n where
  toFun y := y 0 • u₀ + y 1 • u₁
  map_add' x y := by
    change (x 0 + y 0) • u₀ + (x 1 + y 1) • u₁ = (x 0 • u₀ + x 1 • u₁) + (y 0 • u₀ + y 1 • u₁)
    rw [add_smul, add_smul]; abel
  map_smul' c y := by
    change (c * y 0) • u₀ + (c * y 1) • u₁ = c • (y 0 • u₀ + y 1 • u₁)
    rw [mul_smul, mul_smul, smul_add]
  norm_map' y := by
    change ‖y 0 • u₀ + y 1 • u₁‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_add_sq_real, inner_smul_left,
      inner_smul_right, horth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      hu₀, hu₁, mul_one, mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
private lemma exists_orthogonalSum_prod {U V W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f : U →ₗᵢ[ℝ] W) (g : V →ₗᵢ[ℝ] W) (horth : ∀ u v, ⟪f u, g v⟫_ℝ = 0)
    (hdim : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ W) :
    MeasurePreserving (fun q : U × V ↦ f q.1 + g q.2) (volume.prod volume) volume ∧
      MeasurableEmbedding (fun q : U × V ↦ f q.1 + g q.2) := by
  let cle := (WithLp.prodContinuousLinearEquiv 2 ℝ U V).toLinearEquiv
  let S : WithLp 2 (U × V) ≃ₗᵢ[ℝ] W := LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (f.toLinearMap.comp (LinearMap.fst ℝ U V) +
        g.toLinearMap.comp (LinearMap.snd ℝ U V)).comp cle.toLinearMap
      norm_map' := fun p ↦ by
        change ‖f p.fst + g p.snd‖ = ‖p‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_add_sq_real, horth, mul_zero,
          add_zero, f.norm_map, g.norm_map, WithLp.prod_norm_sq_eq_of_L2] }
    (by rw [cle.finrank_eq, Module.finrank_prod, hdim])
  have heq : (fun q : U × V ↦ f q.1 + g q.2) = fun q ↦ S (WithLp.toLp 2 q) := rfl
  rw [heq]; exact ⟨S.measurePreserving.comp (WithLp.volume_preserving_toLp U V),
    S.toHomeomorph.measurableEmbedding.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ U V).symm.toHomeomorph.measurableEmbedding⟩
private def lintegralWeightedHemi {n : ℕ} (F : SFin n → ℝ≥0∞) (ξ v : SFin n) : ℝ≥0∞ :=
  ∫⁻ u in {u : sphere (0 : (ℝ ∙ ξ.val)ᗮ) 1 | 0 < ⟪(orthoSphereIncl ξ u : EFin n), v.val⟫_ℝ},
    ENNReal.ofReal ⟪(orthoSphereIncl ξ u : EFin n), v.val⟫_ℝ * F (orthoSphereIncl ξ u)
    ∂(volume : Measure (ℝ ∙ ξ.val)ᗮ).toSphere
private lemma lintegral_toSphere_planeSlice_eq {n : ℕ} (hn3 : 2 < n)
    (u₀ u₁ : EFin n) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℝ = 0)
    (F : SFin n → ℝ≥0∞) (hFm : Measurable F) :
    Measurable (fun z : SFin 2 ↦ lintegralWeightedHemi F
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)) ∧
      ∫⁻ s : SFin n, F s ∂σFin n = ∫⁻ z : SFin 2, lintegralWeightedHemi F
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z) ∂σFin 2 := by
  set d := n - 2; have : NeZero n := ⟨by omega⟩; have : NeZero d := ⟨by omega⟩
  have := nontrivial_euclideanSpace_fin (n := n); have := nontrivial_euclideanSpace_fin (n := 2)
  let eU := planeSpanIsometry u₀ u₁ hu₀ hu₁ horth
  let e₀ : SFin n := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩
  let G : EFin n → ℝ≥0∞ := (ball (0 : EFin n) 1 \ {0}).indicator (fun x ↦ F (radialDir e₀ x))
  have hGm : Measurable G := (hFm.comp (measurable_radialDir e₀)).indicator
    (measurableSet_ball.diff (measurableSet_singleton 0))
  have hG_ray (s : SFin n) {r : ℝ} (hr : 0 < r) :
      G (r • s.val) = (Ioo (0 : ℝ) 1).indicator (fun _ ↦ F s) r := by
    have hne : r • s.val ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_sphere_one s)
    have hnorm : ‖r • s.val‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr.le]
    dsimp only [G]; by_cases hr1 : r < 1
    · rw [indicator_of_mem (mem_sdiff_singleton.mpr ⟨by rwa [mem_ball_zero_iff, hnorm], hne⟩),
        indicator_of_mem (s := Ioo (0 : ℝ) 1) ⟨hr, hr1⟩, radialDir_smul_pos e₀ s hr]
    · rw [indicator_of_notMem (fun h ↦
          hr1 (by simpa [mem_ball_zero_iff, hnorm] using (mem_sdiff_singleton.mp h).1)),
        indicator_of_notMem (s := Ioo (0 : ℝ) 1) fun h ↦ hr1 h.2]
  have hG_val : ∫⁻ x : EFin n, G x = ENNReal.ofReal ((n : ℝ)⁻¹) * ∫⁻ s : SFin n, F s ∂σFin n := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hGm, finrank_euclideanSpace_fin]
    have hinner (s : SFin n) : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * G (r • s.val)) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * F s := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ by rw [hG_ray s hr]),
        lintegral_Ioi_pow_indicator_Ioo (n - 1) (F s), show n - 1 + 1 = n by omega]
    simp_rw [hinner]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  let U : Submodule ℝ (EFin n) := LinearMap.range eU.toLinearMap
  have hUperp_dim : Module.finrank ℝ Uᗮ = d := by
    have h := Submodule.finrank_add_finrank_orthogonal U
    rw [LinearMap.finrank_range_of_inj eU.injective, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h; omega
  let T₂ : EFin d ≃ₗᵢ[ℝ] Uᗮ :=
    ((stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hUperp_dim)).repr.symm
  let gUperp : EFin d →ₗᵢ[ℝ] EFin n :=
    { toLinearMap := Uᗮ.subtype.comp T₂.toLinearIsometry.toLinearMap, norm_map' := T₂.norm_map }
  let φ : EFin 2 × EFin d → EFin n := fun q ↦ eU q.1 + gUperp q.2
  obtain ⟨hmpφ, hembφ⟩ := exists_orthogonalSum_prod eU gUperp
    (fun u v ↦ (Submodule.mem_orthogonal U _).mp (T₂ v).property _ (LinearMap.mem_range_self _ u))
    (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
        omega)
  let Φ : EFin 2 → ℝ≥0∞ := fun x₁ ↦ ∫⁻ y : EFin d, G (φ (x₁, y))
  have hΦm : Measurable Φ := (hGm.comp hembφ.measurable).lintegral_prod_right'
  have hGH_eq : ∫⁻ x : EFin n, G x =
      ∫⁻ z : SFin 2, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 1) * Φ (t • z.val)) ∂σFin 2 := by
    rw [← hmpφ.lintegral_comp_emb hembφ G]
    change (∫⁻ p : EFin 2 × EFin d, (G ∘ φ) p ∂volume.prod volume) = _
    rw [lintegral_prod (G ∘ φ) (hGm.comp hembφ.measurable).aemeasurable]
    change (∫⁻ x : EFin 2, Φ x) = _
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hΦm, finrank_euclideanSpace_fin]
  have hslice_meas : Measurable (fun z : SFin 2 ↦
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 1) * Φ (t • z.val)) :=
    ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 1)).mul
      (hΦm.comp (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst)))
        ).lintegral_prod_right'
  have hz_eq (z : SFin 2) : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 1) * Φ (t • z.val)) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * lintegralWeightedHemi F
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z) := by
    set vz := planeCircleVec u₀ u₁ hu₀ hu₁ horth z; set ξz := planePerpVec u₀ u₁ hu₀ hu₁ horth z
    set Wz := (ℝ ∙ ξz.val)ᗮ
    have hvz_orth : ⟪vz.val, ξz.val⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_planePerpVec_planeCircleVec u₀ u₁ hu₀ hu₁ horth z
    have hξz_memU : ξz.val ∈ U := ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(z.val 1), z.val 0],
      by simp [eU, planeSpanIsometry, ξz]⟩
    have hvz_memU : vz.val ∈ U := ⟨z.val, by simp [eU, planeSpanIsometry, vz]⟩
    let vzW : Wz := ⟨vz.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hvz_orth⟩
    let f_vz : ℝ →ₗᵢ[ℝ] Wz :=
      { toFun := fun t ↦ t • vzW, map_add' := fun a b ↦ add_smul a b vzW
        map_smul' := fun c a ↦ mul_smul c a vzW
        norm_map' := fun t ↦ by
          change ‖t • vzW‖ = ‖t‖
          rw [norm_smul, show ‖vzW‖ = 1 from norm_eq_of_mem_sphere vz, mul_one] }
    let g_Wz : EFin d →ₗᵢ[ℝ] Wz :=
      { toFun := fun y ↦ ⟨(T₂ y : EFin n), Submodule.mem_orthogonal_singleton_iff_inner_left.2 <|
          by rw [real_inner_comm]; exact (Submodule.mem_orthogonal U _).mp
              (T₂ y).property _ hξz_memU⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c y ↦ Subtype.ext (by simp [map_smul]), norm_map' := T₂.norm_map }
    have hWz_dim : Module.finrank ℝ Wz = d + 1 := by
      have h := finrank_ortho_add_one ξz
      rw [show (ℝ ∙ (ξz : EFin n))ᗮ = Wz from rfl, finrank_euclideanSpace_fin] at h; omega
    let ψz : ℝ × EFin d → Wz := fun p ↦ f_vz p.1 + g_Wz p.2
    obtain ⟨hmpψ, hembψ⟩ := exists_orthogonalSum_prod f_vz g_Wz (fun t y ↦ by
        change ⟪t • vz.val, (T₂ y : EFin n)⟫_ℝ = 0
        rw [real_inner_smul_left, (Submodule.mem_orthogonal U _).1
            (T₂ y).property _ hvz_memU, mul_zero])
      (by rw [Module.finrank_self, finrank_euclideanSpace_fin, hWz_dim]; omega)
    have hψz_coe (t : ℝ) (y : EFin d) : (ψz (t, y) : EFin n) = φ (t • z.val, y) := by
      change t • vz.val + (T₂ y : EFin n) = eU (t • z.val) + (T₂ y : EFin n); rw [map_smul]; rfl
    have hψz_inner (t : ℝ) (y : EFin d) : ⟪(ψz (t, y) : EFin n), vz.val⟫_ℝ = t := by
      change ⟪t • vz.val + (T₂ y : EFin n), vz.val⟫_ℝ = t
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere vz, one_pow, mul_one, real_inner_comm vz.val _,
        (Submodule.mem_orthogonal U _).mp (T₂ y).property _ hvz_memU, add_zero]
    let Gz : Wz → ℝ≥0∞ := {w : Wz | 0 < ⟪(w : EFin n), vz.val⟫_ℝ}.indicator
      (fun w ↦ ENNReal.ofReal ⟪(w : EFin n), vz.val⟫_ℝ * G (w : EFin n))
    have hGzm : Measurable Gz :=
      ((ENNReal.measurable_ofReal.comp (continuous_subtypeVal.inner continuous_const).measurable
        ).mul (hGm.comp measurable_subtypeVal)).indicator
        (isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
    have hlhs : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 1) * Φ (t • z.val)) =
        ∫⁻ w : Wz, Gz w := by
      symm; rw [← hmpψ.lintegral_comp_emb hembψ Gz]
      change (∫⁻ p : ℝ × EFin d, (Gz ∘ ψz) p ∂volume.prod volume) = _
      rw [lintegral_prod (Gz ∘ ψz) (hGzm.comp hembψ.measurable).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_; by_cases ht : 0 < t
      · have hval (y : EFin d) : (Gz ∘ ψz) (t, y) = ENNReal.ofReal t * G (φ (t • z.val, y)) := by
          dsimp only [Function.comp_apply, Gz]
          rw [indicator_of_mem (by rw [mem_ofPred_eq, hψz_inner]; exact ht), hψz_inner, hψz_coe]
        simp_rw [hval, indicator_of_mem (mem_Ioi.mpr ht), pow_one]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      · have hm (y : EFin d) : ψz (t, y) ∉ {w : Wz | 0 < ⟪(w : EFin n), vz.val⟫_ℝ} := by
          rw [mem_ofPred_eq, hψz_inner]; exact ht
        simp [show t ∉ Ioi (0 : ℝ) from ht, Gz, hm]
    have : Nontrivial Wz := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wz)
    rw [hlhs, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hGzm, hWz_dim]
    have hray_Wz (u : sphere (0 : Wz) 1) :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1 - 1)) * Gz (r • u.val)) =
          {u | 0 < ⟪(orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ}.indicator
            (fun u ↦ ENNReal.ofReal ((n : ℝ)⁻¹) *
              (ENNReal.ofReal ⟪(orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ *
                F (orthoSphereIncl ξz u))) u := by
      set c := ⟪(orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ
      by_cases hu : 0 < c
      · rw [indicator_of_mem hu]
        have hcongr (r : ℝ) (hr : 0 < r) :
            ENNReal.ofReal (r ^ (d + 1 - 1)) * Gz (r • u.val) =
              ENNReal.ofReal (r ^ (n - 1)) * (Ioo (0 : ℝ) 1).indicator
                (fun _ ↦ ENNReal.ofReal c * F (orthoSphereIncl ξz u)) r := by
          have hin_r : ⟪((r • u.val : Wz) : EFin n), vz.val⟫_ℝ = r * c := by
            change ⟪r • (orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ = r * c
            rw [real_inner_smul_left]
          dsimp only [Gz]
          rw [indicator_of_mem (by rw [mem_ofPred_eq, hin_r]; exact mul_pos hr hu), hin_r]
          change ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (r * c) *
            G (r • (orthoSphereIncl ξz u : EFin n))) = _
          rw [hG_ray (orthoSphereIncl ξz u) hr, ENNReal.ofReal_mul hr.le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le d),
            ← pow_succ, show d + 1 = n - 1 by omega]
          by_cases hr1 : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr1, mul_assoc]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_Ioi_pow_indicator_Ioo (n - 1) _, show n - 1 + 1 = n by omega]
      · rw [indicator_of_notMem hu, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
          (fun r (hr : 0 < r) ↦ by
            have hin_r : ⟪((r • u.val : Wz) : EFin n), vz.val⟫_ℝ = r * c := by
              change ⟪r • (orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ = r * c
              rw [real_inner_smul_left]
            dsimp only [Gz]; rw [indicator_of_notMem (by
              rw [mem_ofPred_eq, hin_r]; exact fun hp ↦ hu (pos_of_mul_pos_right hp hr.le)),
              mul_zero]), lintegral_zero]
    simp_rw [hray_Wz]; rw [lintegral_indicator (measurableSet_openHemisphericalSet ξz vz),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_pos : ENNReal.ofReal ((n : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn_pos)).ne'
  have hmul_one : ENNReal.ofReal (n : ℝ) * ENNReal.ofReal ((n : ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hn_pos.le, mul_inv_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  refine ⟨?_, (ENNReal.mul_right_inj hinv_pos ENNReal.ofReal_ne_top).mp ?_⟩
  · rw [show (fun z : SFin 2 ↦ lintegralWeightedHemi F
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)) =
        fun z ↦ ENNReal.ofReal (n : ℝ) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 1) * Φ (t • z.val) from funext fun z ↦ by
      rw [hz_eq z, ← mul_assoc, hmul_one, one_mul]]
    exact hslice_meas.const_mul _
  · rw [← hG_val, hGH_eq]; simp_rw [hz_eq]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
/-- **Spherical two-plane polar coarea theorem** ($n \ge 2$): for any orthonormal pair
$u_0, u_1 \in \mathbb{R}^n$ and any `toSphere`-integrable $F : S^{n-1} \to \mathbb{R}$,
$\int_{S^{n-1}} F = \int_{S^1} (H_w F)(v_\perp(z), v(z))$. -/
theorem integral_toSphere_planeSlice_eq {n : ℕ} (hn : 2 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n)) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℝ = 0) {F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hF : Integrable F (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F s
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        weightedHemisphericalTransform F
          (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let L : EFin 2 ≃ₗᵢ[ℝ] EFin 2 :=
      (planeSpanIsometry u₀ u₁ hu₀ hu₁ horth).toLinearIsometryEquiv rfl
    rw [← integral_toSphere_linearIsometryEquiv L F]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [weightedHemisphericalTransform_fin_two_eq F
      (inner_planePerpVec_planeCircleVec u₀ u₁ hu₀ hu₁ horth z)]
    exact congrArg F (Subtype.ext (by
      simp [L, planeSpanIsometry, LinearIsometry.toLinearIsometryEquiv]))
  · let F' : SFin n → ℝ := hF.aestronglyMeasurable.mk F
    have hF'_ae : F =ᵐ[σFin n] F' := hF.aestronglyMeasurable.ae_eq_mk
    have hF'_meas : Measurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hF'_int : Integrable F' (σFin n) := hF.congr hF'_ae
    let Lz (H : SFin n → ℝ≥0∞) (z : SFin 2) := lintegralWeightedHemi H
      (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)
    obtain ⟨hI₀_m, hI₀_eq⟩ := lintegral_toSphere_planeSlice_eq hn3 u₀ u₁ hu₀ hu₁ horth
      (fun s ↦ ‖F' s‖ₑ) hF'_meas.eNorm
    obtain ⟨hIp_m, hIp_eq⟩ := lintegral_toSphere_planeSlice_eq hn3 u₀ u₁ hu₀ hu₁ horth
      (fun s ↦ ENNReal.ofReal (F' s)) (ENNReal.measurable_ofReal.comp hF'_meas)
    obtain ⟨hIm_m, hIm_eq⟩ := lintegral_toSphere_planeSlice_eq hn3 u₀ u₁ hu₀ hu₁ horth
      (fun s ↦ ENNReal.ofReal (-F' s)) (ENNReal.measurable_ofReal.comp hF'_meas.neg)
    have hI₀_lt : ∫⁻ z, Lz (fun s ↦ ‖F' s‖ₑ) z ∂σFin 2 < ⊤ :=
      hI₀_eq ▸ hasFiniteIntegral_iff_eNorm.mp hF'_int.hasFiniteIntegral
    have hIp_lt : ∫⁻ z, Lz (fun s ↦ ENNReal.ofReal (F' s)) z ∂σFin 2 < ⊤ :=
      hIp_eq ▸ hF'_int.lintegral_lt_top
    have hIm_lt : ∫⁻ z, Lz (fun s ↦ ENNReal.ofReal (-F' s)) z ∂σFin 2 < ⊤ :=
      hIm_eq ▸ hF'_int.neg.lintegral_lt_top
    have hz_decomp : ∀ᵐ z : SFin 2 ∂σFin 2, weightedHemisphericalTransform F'
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z) =
        (Lz (fun s ↦ ENNReal.ofReal (F' s)) z).toReal -
          (Lz (fun s ↦ ENNReal.ofReal (-F' s)) z).toReal := by
      filter_upwards [ae_lt_top hI₀_m hI₀_lt.ne] with z hz₀
      set ξz := planePerpVec u₀ u₁ hu₀ hu₁ horth z; set vz := planeCircleVec u₀ u₁ hu₀ hu₁ horth z
      set Spos : Set (sphere (0 : (ℝ ∙ ξz.val)ᗮ) 1) :=
        {u | 0 < ⟪(orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ}
      let wz : sphere (0 : (ℝ ∙ ξz.val)ᗮ) 1 → ℝ := fun u ↦
        ⟪(orthoSphereIncl ξz u : EFin n), vz.val⟫_ℝ * F' (orthoSphereIncl ξz u)
      have hm_open : MeasurableSet Spos := measurableSet_openHemisphericalSet ξz vz
      have hen_eq : ∫⁻ u in Spos, ‖wz u‖ₑ ∂(volume : Measure (ℝ ∙ ξz.val)ᗮ).toSphere =
          lintegralWeightedHemi (fun s ↦ ‖F' s‖ₑ) ξz vz :=
        setLIntegral_congr_fun hm_open fun u (hu : 0 < _) ↦ by
          dsimp only [wz]; rw [eNorm_mul, Real.eNorm_eq_ofReal hu.le]
      have hwz_int : IntegrableOn wz Spos (volume : Measure (ℝ ∙ ξz.val)ᗮ).toSphere :=
        ⟨((((continuous_subtypeVal.comp (continuous_orthoSphereIncl ξz)).inner
          continuous_const).measurable).mul
          (hF'_meas.comp (continuous_orthoSphereIncl ξz).measurable)).aestronglyMeasurable,
          hasFiniteIntegral_iff_eNorm.mpr (hen_eq.trans_lt hz₀)⟩
      have hp_eq : ∫⁻ u in Spos, .ofReal (wz u) ∂(volume : Measure (ℝ ∙ ξz.val)ᗮ).toSphere =
          lintegralWeightedHemi (fun s ↦ ENNReal.ofReal (F' s)) ξz vz :=
        setLIntegral_congr_fun hm_open fun u (hu : 0 < _) ↦ ENNReal.ofReal_mul hu.le
      have hm_eq : ∫⁻ u in Spos, .ofReal (-wz u) ∂(volume : Measure (ℝ ∙ ξz.val)ᗮ).toSphere =
          lintegralWeightedHemi (fun s ↦ ENNReal.ofReal (-F' s)) ξz vz :=
        setLIntegral_congr_fun hm_open fun u (hu : 0 < _) ↦ by
          dsimp only [wz]; rw [← mul_neg, ENNReal.ofReal_mul hu.le]
      rw [weightedHemisphericalTransform_eq_setIntegral_pos,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hwz_int, hp_eq, hm_eq]
    have hF'_main : ∫ s : SFin n, F' s ∂σFin n = ∫ z : SFin 2, weightedHemisphericalTransform F'
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z) ∂σFin 2 := by
      rw [integral_congr_ae hz_decomp,
        integral_sub (integrable_toReal_of_lintegral_ne_top hIp_m.aemeasurable hIp_lt.ne)
          (integrable_toReal_of_lintegral_ne_top hIm_m.aemeasurable hIm_lt.ne),
        integral_toReal hIp_m.aemeasurable (ae_lt_top hIp_m hIp_lt.ne),
        integral_toReal hIm_m.aemeasurable (ae_lt_top hIm_m hIm_lt.ne),
        ← hIp_eq, ← hIm_eq, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF'_int]
    set M : Set (SFin n) := toMeasurable (σFin n) {s | F s ≠ F' s}
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable (σFin n) _
    have hM_zero : (σFin n) M = 0 := by rw [measure_toMeasurable]; exact hF'_ae
    let χ : SFin n → ℝ≥0∞ := M.indicator (fun _ ↦ 1)
    obtain ⟨hχ_meas, hχ_eq⟩ := lintegral_toSphere_planeSlice_eq hn3 u₀ u₁ hu₀ hu₁ horth χ
      (measurable_const.indicator hM_meas)
    rw [show ∫⁻ s : SFin n, χ s ∂σFin n = 0 by
      dsimp only [χ]; rw [lintegral_indicator_const hM_meas, hM_zero, mul_zero]] at hχ_eq
    have hwhemi_ae : (fun z : SFin 2 ↦ weightedHemisphericalTransform F
        (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)) =ᵐ[σFin 2]
        fun z : SFin 2 ↦ weightedHemisphericalTransform F'
          (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z) := by
      filter_upwards [(lintegral_eq_zero_iff hχ_meas).mp hχ_eq.symm] with z hz
      set ξz := planePerpVec u₀ u₁ hu₀ hu₁ horth z; set vz := planeCircleVec u₀ u₁ hu₀ hu₁ horth z
      have hm_open := measurableSet_openHemisphericalSet ξz vz
      have hu_ae := (setLIntegral_eq_zero_iff hm_open ((ENNReal.measurable_ofReal.comp
        (((continuous_subtypeVal.comp (continuous_orthoSphereIncl ξz)).inner
          continuous_const).measurable)).mul ((measurable_const.indicator hM_meas).comp
          (continuous_orthoSphereIncl ξz).measurable))).mp hz
      rw [weightedHemisphericalTransform_eq_setIntegral_pos F,
        weightedHemisphericalTransform_eq_setIntegral_pos F']
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_iff' hm_open |>.2 hu_ae, ae_restrict_mem hm_open] with u hu0 hp
      have hχ0 : χ (orthoSphereIncl ξz u) = 0 :=
        (mul_eq_zero.mp hu0).resolve_left (ENNReal.ofReal_pos.mpr hp).ne'
      have hnotM : orthoSphereIncl ξz u ∉ M := fun hm ↦ by simp [χ, hm] at hχ0
      rw [not_ne_iff.mp fun hne ↦ hnotM (subset_toMeasurable (σFin n) _ hne)]
    rw [integral_congr_ae hF'_ae, hF'_main, integral_congr_ae hwhemi_ae]
/-- Factored two-plane polar coarea formula ($n \ge 2$) for bounded Borel-measurable $g : S^1 \to
\mathbb{R}$ and `toSphere`-integrable $f : S^{n-1} \to \mathbb{R}$. -/
theorem integral_toSphere_planeProj_mul_eq {n : ℕ} (hn : 2 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n)) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℝ = 0) {g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ z, ‖g z‖ ≤ B)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫ s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (planeProj u₀ u₁ s.val) * f s
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g z * weightedHemisphericalTransform f
          (planePerpVec u₀ u₁ hu₀ hu₁ horth z) (planeCircleVec u₀ u₁ hu₀ hu₁ horth z)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have hgf_int : Integrable (fun s : SFin n ↦ g (planeProj u₀ u₁ s.val) * f s) (σFin n) :=
    hf.bdd_mul ((hg_meas.comp ((measurable_planeProj u₀ u₁).comp
      measurable_subtypeVal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ hg_bdd _)
  rw [integral_toSphere_planeSlice_eq hn u₀ u₁ hu₀ hu₁ horth hgf_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
  set ξz := planePerpVec u₀ u₁ hu₀ hu₁ horth z; set vz := planeCircleVec u₀ u₁ hu₀ hu₁ horth z
  rw [weightedHemisphericalTransform_eq_setIntegral_pos (fun s ↦ g (planeProj u₀ u₁ s.val) * f s),
    weightedHemisphericalTransform_eq_setIntegral_pos f, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_openHemisphericalSet ξz vz) fun u hu ↦ ?_
  rw [planeProj_orthoSphereIncl_eq u₀ u₁ hu₀ hu₁ horth z hu]; ring
end PlaneSliceCoarea
/-! ### Section 5: Base-case evaluations and fixed-pole sharpness witnesses -/
section Witnesses
private lemma toSphere_fin_two_real_univ : (σFin 2).real univ = 2 * Real.pi := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) =
      2 * Real.pi by norm_num [Real.Gamma_one]] using
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)
private lemma toSphere_fin_three_real_univ : (σFin 3).real univ = 4 * Real.pi := by
  have hval : (2 : ℝ) * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, show (1 : ℝ) / 2 + 1 = 1 + 1 / 2 by ring,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]; field_simp; ring
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  simpa only [Nat.cast_ofNat, hval] using ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi)
private lemma weightedHemisphericalTransform_const_one_fin_three_eq_model {ξ v : SFin 3}
    (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    weightedHemisphericalTransform (fun _ : SFin 3 ↦ (1 : ℝ)) ξ v =
      ∫ u in {u : SFin 2 | 0 ≤ u.val 0}, u.val 0 ∂σFin 2 := by
  set W := (ℝ ∙ ξ.val)ᗮ; let p₀ : EFin 2 := EuclideanSpace.single 0 1
  let e₀ : EFin 2 ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr (finrank_ortho_sphere (n := 2) ξ))).repr.symm
  let vW : W := ⟨v.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth⟩
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_apply_eq (u := p₀) (v := e₀.symm vW)
    (by rw [e₀.symm.norm_map]; change ‖p₀‖ = ‖v.val‖; simp [p₀, norm_eq_of_mem_sphere])
  let e : EFin 2 ≃ₗᵢ[ℝ] W := A.trans e₀; have hep₀ : e p₀ = vW := by simp [e, hA]
  have hm : MeasurableSet {u : SFin 2 | 0 ≤ u.val 0} :=
    (isClosed_le continuous_const
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal)).measurableSet
  rw [weightedHemisphericalTransform_def,
    ← integral_indicator (measurableSet_hemisphericalSet ξ v),
    ← integral_toSphere_linearIsometryEquiv e, ← integral_indicator hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  have hin : ⟪(orthoSphereIncl ξ (e.unitSphereEquiv u) : EFin 3), v.val⟫_ℝ = u.val 0 := by
    rw [coe_orthoSphereIncl, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    change ⟪(e u.val : W), vW⟫_ℝ = u.val 0
    rw [← hep₀, e.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp [p₀]
  have hmem : e.unitSphereEquiv u ∈ hemisphericalSet ξ v ↔ u ∈ {u : SFin 2 | 0 ≤ u.val 0} := by
    rw [mem_hemisphericalSet_iff, mem_ofPred_eq, hin]
  by_cases hu : u ∈ {u : SFin 2 | 0 ≤ u.val 0}
  · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, hin, mul_one]
  · rw [indicator_of_notMem (fun h ↦ hu (hmem.mp h)), indicator_of_notMem hu]
/-- On $S^2$ with $\langle \xi, v \rangle = 0$, $(H \mathbf{1})(\xi, v) = \pi$. -/
theorem hemisphericalTransform_const_one_fin_three
    {ξ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    hemisphericalTransform (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ξ v =
      Real.pi := by
  rw [hemisphericalTransform_eq_half_funkTransform_of_even
    (by rw [finrank_euclideanSpace_fin]; omega) continuous_const (fun _ ↦ rfl) horth,
    funkTransform_const_one_fin_three]; ring
/-- On $S^2$ with $\langle \xi, v \rangle = 0$, $(H_w \mathbf{1})(\xi, v) = 2$. -/
theorem weightedHemisphericalTransform_const_one_fin_three
    {ξ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    weightedHemisphericalTransform
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ξ v = 2 := by
  set c : ℝ := ∫ u in {u : SFin 2 | 0 ≤ u.val 0}, u.val 0 ∂σFin 2
  rw [weightedHemisphericalTransform_const_one_fin_three_eq_model horth]
  let u₀ : EFin 3 := EuclideanSpace.single 0 1; let u₁ : EFin 3 := EuclideanSpace.single 1 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hu₁ : ‖u₁‖ = 1 := by simp [u₁]
  have hu01 : ⟪u₀, u₁⟫_ℝ = 0 := by simp [u₀, u₁, EuclideanSpace.inner_single_left]
  have hcoarea := integral_toSphere_planeSlice_eq (n := 3) (by omega) u₀ u₁ hu₀ hu₁ hu01
    (integrable_const (1 : ℝ))
  have hconst (z : SFin 2) : weightedHemisphericalTransform (fun _ : SFin 3 ↦ (1 : ℝ))
      (planePerpVec u₀ u₁ hu₀ hu₁ hu01 z) (planeCircleVec u₀ u₁ hu₀ hu₁ hu01 z) = c :=
    weightedHemisphericalTransform_const_one_fin_three_eq_model
      (inner_planePerpVec_planeCircleVec u₀ u₁ hu₀ hu₁ hu01 z)
  simp_rw [hconst, integral_const, smul_eq_mul, toSphere_fin_three_real_univ,
    toSphere_fin_two_real_univ, mul_one] at hcoarea
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
/-- On $S^2 \subset \mathbb{R}^3$, $(H \mathbf{1})(\xi, v) \ne (H_w \mathbf{1})(\xi, v)$
($\pi \ne 2$). -/
theorem hemisphericalTransform_const_one_ne_weighted_fin_three
    {ξ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (horth : ⟪ξ.val, v.val⟫_ℝ = 0) :
    hemisphericalTransform (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ξ v ≠
      weightedHemisphericalTransform
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ξ v := by
  rw [hemisphericalTransform_const_one_fin_three horth,
    weightedHemisphericalTransform_const_one_fin_three horth]; linarith [Real.pi_gt_three]
/-- Fixed-pole sharpness witness on $S^2$: for every fixed pole $\xi \in S^2$, there exists a
nonzero continuous function $f : S^2 \to \mathbb{R}$ with $(H f)(\xi, v) = 0$ whenever
$\langle \xi, v \rangle = 0$. -/
theorem exists_ne_zero_hemisphericalTransform_fixed_pole_eq_zero_fin_three
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      Continuous f ∧ (∃ u, f u ≠ 0) ∧
        ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪ξ.val, v.val⟫_ℝ = 0 → hemisphericalTransform f ξ v = 0 := by
  let ξ₀ : SFin 3 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let e1 : SFin 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let f₀ : SFin 3 → ℝ := fun u ↦ u.val 0 ^ 2 - u.val 1 ^ 2
  have hf₀_cont : Continuous f₀ :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtypeVal).pow 2).sub
      (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtypeVal).pow 2)
  have hf₀_even (u : SFin 3) : f₀ (-u) = f₀ u := by dsimp [f₀]; ring
  let Q : EFin 3 ≃ₗᵢ[ℝ] EFin 3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)
  have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
  have hsw1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
  have hQξ₀ : Q.unitSphereEquiv ξ₀ = ξ₀ := Subtype.ext <| by
    ext i; fin_cases i <;>
      simp [Q, ξ₀, LinearIsometryEquiv.piLpCongrLeft, hsw0, hsw1, hsw2]
  have hQf₀ : (fun u ↦ f₀ (Q.unitSphereEquiv u)) = fun u ↦ -f₀ u := funext fun u ↦ by
    dsimp only [f₀]; rw [Q.coe_unitSphereEquiv_apply]
    change (u.val (Equiv.swap 0 1 0)) ^ 2 - (u.val (Equiv.swap 0 1 1)) ^ 2 =
      -(u.val 0 ^ 2 - u.val 1 ^ 2)
    rw [hsw0, hsw1]; ring
  have hfunk₀ : funkTransform f₀ ξ₀ = 0 := by
    have h := funkTransform_comp_linearIsometryEquiv Q f₀ ξ₀
    rw [hQξ₀, hQf₀, funkTransform_neg] at h; linarith
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_apply_eq
    ((norm_eq_of_mem_sphere ξ).trans (norm_eq_of_mem_sphere ξ₀).symm)
  have hTξ : T.unitSphereEquiv ξ = ξ₀ := Subtype.ext (by simpa using hT)
  refine ⟨fun u ↦ f₀ (T.unitSphereEquiv u), hf₀_cont.comp T.isometry_unitSphereEquiv.continuous,
    ⟨T.symm.unitSphereEquiv e1, by
      have hTs : T.unitSphereEquiv (T.symm.unitSphereEquiv e1) = e1 :=
        Subtype.ext (by simp [T.coe_unitSphereEquiv_apply])
      dsimp only; rw [hTs]; simp [f₀, e1]⟩, fun v horth ↦ ?_⟩
  rw [hemisphericalTransform_comp_linearIsometryEquiv T f₀ ξ v, hTξ,
    hemisphericalTransform_eq_half_funkTransform_of_even
      (by rw [finrank_euclideanSpace_fin]; omega) hf₀_cont hf₀_even
      (by rw [← hTξ, T.coe_unitSphereEquiv_apply, T.coe_unitSphereEquiv_apply, T.inner_map_map]
          exact horth), hfunk₀, mul_zero]
end Witnesses
end Convex
