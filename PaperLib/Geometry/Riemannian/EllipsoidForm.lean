module

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-! # Ellipsoid Volume Density, Form Pullbacks, Perturbation Bounds, and Harmonic Formula

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/
@[expose] public section
noncomputable section
open Bundle FiberBundle Function LinearMap Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.Riemannian
open TauCeti.Probability (uniformSphereMeasure uniformSphereMeasure_def)
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  TauCeti.WithMetric
namespace TauCeti.Manifold
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact
local notation "ιS" => ((↑) : UnitSphereTwo → EllipsoidAmbient)
local notation "volS" => riemannianVolume (𝓡 2) UnitSphereTwo
local notation "unifS" => uniformSphereMeasure EllipsoidAmbient
local notation "eW" => ellipsoidWeight
local notation "eS" => ellipsoidScale
local notation "toWM" => WithMetric.toWithMetric
local notation "ofWM" => WithMetric.ofWithMetric
local notation "cGram" => Riemannian.Tensor.chartGramMatrix (I := 𝓡 2)
local notation "M0" => closedMassBilinForm (𝓡 2) UnitSphereTwo
local notation "D0" => closedDirichletBilinForm (𝓡 2) UnitSphereTwo
private theorem unitSphereTwo_coord_sq_sum (u : UnitSphereTwo) :
    ιS u 0 ^ 2 + ιS u 1 ^ 2 + ιS u 2 ^ 2 = 1 := by
  have hnorm : ‖ιS u‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
  simpa only [Real.norm_eq_abs, sq_abs, add_assoc] using hnorm

private theorem continuous_sphere_coord (i : Fin 3) : Continuous fun u : UnitSphereTwo ↦ ιS u i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal

/-- Surface area Jacobian density `√((B C u₀)² + (A C u₁)² + (A B u₂)²)` of `E_{A,B,C}` on `S²`. -/
def ellipsoidDensity (A B C : ℝ) (u : UnitSphereTwo) : ℝ :=
  Real.sqrt ((B * C * (u : EllipsoidAmbient) 0) ^ 2 + (A * C * (u : EllipsoidAmbient) 1) ^ 2 +
    (A * B * (u : EllipsoidAmbient) 2) ^ 2)

private theorem ellipsoidDensity_nonneg (A B C : ℝ) (u : UnitSphereTwo) :
    0 ≤ ellipsoidDensity A B C u := Real.sqrt_nonneg _

/-- Strict positivity of `ellipsoidDensity A B C u` for positive semi-axes `A, B, C > 0`. -/
theorem ellipsoidDensity_pos {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u : UnitSphereTwo) : 0 < ellipsoidDensity A B C u := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm fun hz ↦ ?_))
  have hsq (a b c : ℝ) (hs : a ^ 2 + b ^ 2 + c ^ 2 = 0) : a = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
  have hu0 := (mul_eq_zero.mp (hsq _ _ _ hz)).resolve_left (mul_pos hB hC).ne'
  have hu1 := (mul_eq_zero.mp (hsq (A * C * ιS u 1) (B * C * ιS u 0) (A * B * ιS u 2)
    (by linarith [hz]))).resolve_left (mul_pos hA hC).ne'
  have hu2 := (mul_eq_zero.mp (hsq (A * B * ιS u 2) (B * C * ιS u 0) (A * C * ιS u 1)
    (by linarith [hz]))).resolve_left (mul_pos hA hB).ne'
  have hsum := unitSphereTwo_coord_sq_sum u
  rw [hu0, hu1, hu2] at hsum
  norm_num at hsum

/-- On the unit sphere `(A, B, C) = (1, 1, 1)`, `ellipsoidDensity 1 1 1 u = 1`. -/
@[scoped simp] theorem ellipsoidDensity_one (u : UnitSphereTwo) : ellipsoidDensity 1 1 1 u = 1 := by
  unfold ellipsoidDensity
  rw [show (1 * 1 * ιS u 0) ^ 2 + (1 * 1 * ιS u 1) ^ 2 + (1 * 1 * ιS u 2) ^ 2 = 1 by
    linarith [unitSphereTwo_coord_sq_sum u], Real.sqrt_one]

/-- Continuity of `ellipsoidDensity A B C` on `UnitSphereTwo`. -/
theorem continuous_ellipsoidDensity (A B C : ℝ) : Continuous (ellipsoidDensity A B C) :=
  Real.continuous_sqrt.comp (((((continuous_sphere_coord 0).const_mul (B * C)).pow 2).add
    (((continuous_sphere_coord 1).const_mul (A * C)).pow 2)).add
    (((continuous_sphere_coord 2).const_mul (A * B)).pow 2))

/-- Linear isomorphism `C^∞(S²) ≃ₗ[ℝ] C^∞(E_{A,B,C})` via `WithMetric.ofWithMetric`. -/
def smoothEllipsoidPull {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ ≃ₗ[ℝ] C^∞⟮𝓡 2, Ellipsoid hA hB hC; ℝ⟯ where
  toFun f := ⟨(f : UnitSphereTwo → ℝ) ∘ WithMetric.ofWithMetric,
    f.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
  invFun g := ⟨(g : Ellipsoid hA hB hC → ℝ) ∘ WithMetric.toWithMetric (ellipsoidMetric hA hB hC),
    g.contMDiff.comp WithMetric.contMDiff_toWithMetric⟩
  left_inv _ := ContMDiffMap.ext fun _ ↦ rfl
  right_inv _ := ContMDiffMap.ext fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `smoothEllipsoidPull`. -/
@[scoped simp] theorem smoothEllipsoidPull_apply {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (p : Ellipsoid hA hB hC) :
    smoothEllipsoidPull hA hB hC f p = f p.ofWithMetric := (rfl)

private theorem ellipsoidMetric_inner_ambient {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u : UnitSphereTwo) (v w : TangentSpace (𝓡 2) u) :
    (ellipsoidMetric hA hB hC).inner u v w =
      inner ℝ (eS A B C (mvfderiv (𝓡 2) ιS u v)) (eS A B C (mvfderiv (𝓡 2) ιS u w)) := by
  let g := ellipsoidMetric hA hB hC
  let p : Ellipsoid hA hB hC := toWM g u
  have hv := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) u v
  have hw := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) u w
  have h1 : inner ℝ (mfderiv (𝓡 2) (𝓡 2) (toWM g) u v) (mfderiv (𝓡 2) (𝓡 2) (toWM g) u w) =
      g.inner u v w := by rw [WithMetric.inner_def, hv, hw]
  have hiso := ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mp
    (isIsometricImmersion_ellipsoidCoe hA hB hC)).2 p (mfderiv (𝓡 2) (𝓡 2) (toWM g) u v)
    (mfderiv (𝓡 2) (𝓡 2) (toWM g) u w)
  rw [inner_mfderiv_eq_inner_mvfderiv, ellipsoidCoe_def,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply, hv,
    hw, show p.ofWithMetric = u from rfl, mvfderiv_ellipsoidImmersion,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hiso
  exact h1.symm.trans hiso.symm

private theorem cross_eq_mul_normal_aux {u₀ u₁ u₂ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hu : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) (hx : u₀ * x₀ + u₁ * x₁ + u₂ * x₂ = 0)
    (hy : u₀ * y₀ + u₁ * y₁ + u₂ * y₂ = 0) :
    (x₁ * y₂ - x₂ * y₁ = (u₀ * (x₁ * y₂ - x₂ * y₁) + u₁ * (x₂ * y₀ - x₀ * y₂) +
      u₂ * (x₀ * y₁ - x₁ * y₀)) * u₀) ∧
    (x₂ * y₀ - x₀ * y₂ = (u₀ * (x₁ * y₂ - x₂ * y₁) + u₁ * (x₂ * y₀ - x₀ * y₂) +
      u₂ * (x₀ * y₁ - x₁ * y₀)) * u₁) ∧
    (x₀ * y₁ - x₁ * y₀ = (u₀ * (x₁ * y₂ - x₂ * y₁) + u₁ * (x₂ * y₀ - x₀ * y₂) +
      u₂ * (x₀ * y₁ - x₁ * y₀)) * u₂) :=
  ⟨by linear_combination -(x₁ * y₂ - x₂ * y₁) * hu + (u₁ * y₂ - u₂ * y₁) * hx -
        (u₁ * x₂ - u₂ * x₁) * hy,
    by linear_combination -(x₂ * y₀ - x₀ * y₂) * hu + (u₂ * y₀ - u₀ * y₂) * hx -
        (u₂ * x₀ - u₀ * x₂) * hy,
    by linear_combination -(x₀ * y₁ - x₁ * y₀) * hu + (u₀ * y₁ - u₁ * y₀) * hx -
        (u₀ * x₁ - u₁ * x₀) * hy⟩

private theorem gram_det_scale_perp_aux {A B C u₀ u₁ u₂ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hu : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) (hx : u₀ * x₀ + u₁ * x₁ + u₂ * x₂ = 0)
    (hy : u₀ * y₀ + u₁ * y₁ + u₂ * y₂ = 0) :
    ((A * x₀) ^ 2 + (B * x₁) ^ 2 + (C * x₂) ^ 2) * ((A * y₀) ^ 2 + (B * y₁) ^ 2 + (C * y₂) ^ 2) -
      (A * x₀ * (A * y₀) + B * x₁ * (B * y₁) + C * x₂ * (C * y₂)) ^ 2 =
      ((B * C * u₀) ^ 2 + (A * C * u₁) ^ 2 + (A * B * u₂) ^ 2) *
        ((x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) -
          (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) ^ 2) := by
  obtain ⟨hc₀, hc₁, hc₂⟩ := cross_eq_mul_normal_aux hu hx hy
  set δ : ℝ := u₀ * (x₁ * y₂ - x₂ * y₁) + u₁ * (x₂ * y₀ - x₀ * y₂) + u₂ * (x₀ * y₁ - x₁ * y₀)
  rw [show ((A * x₀) ^ 2 + (B * x₁) ^ 2 + (C * x₂) ^ 2) *
      ((A * y₀) ^ 2 + (B * y₁) ^ 2 + (C * y₂) ^ 2) -
      (A * x₀ * (A * y₀) + B * x₁ * (B * y₁) + C * x₂ * (C * y₂)) ^ 2 =
      (B * C * (x₁ * y₂ - x₂ * y₁)) ^ 2 + (A * C * (x₂ * y₀ - x₀ * y₂)) ^ 2 +
        (A * B * (x₀ * y₁ - x₁ * y₀)) ^ 2 by ring,
    show (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) -
      (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) ^ 2 =
      (x₁ * y₂ - x₂ * y₁) ^ 2 + (x₂ * y₀ - x₀ * y₂) ^ 2 + (x₀ * y₁ - x₁ * y₀) ^ 2 by ring,
    hc₀, hc₁, hc₂, show (δ * u₀) ^ 2 + (δ * u₁) ^ 2 + (δ * u₂) ^ 2 = δ ^ 2 by
      linear_combination δ ^ 2 * hu]
  ring

private theorem inner_ambient_eq_sum_three (x y : EllipsoidAmbient) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

private theorem ellipsoidDensity_sq (A B C : ℝ) (u : UnitSphereTwo) :
    ellipsoidDensity A B C u ^ 2 =
      (B * C * ιS u 0) ^ 2 + (A * C * ιS u 1) ^ 2 + (A * B * ιS u 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem gram_det_ellipsoidMetric_tangent {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u : UnitSphereTwo) (v₀ v₁ : TangentSpace (𝓡 2) u) :
    (ellipsoidMetric hA hB hC).inner u v₀ v₀ * (ellipsoidMetric hA hB hC).inner u v₁ v₁ -
        (ellipsoidMetric hA hB hC).inner u v₀ v₁ * (ellipsoidMetric hA hB hC).inner u v₁ v₀ =
      ellipsoidDensity A B C u ^ 2 *
        (inner ℝ v₀ v₀ * inner ℝ v₁ v₁ - inner ℝ v₀ v₁ * inner ℝ v₁ v₀) := by
  rw [ellipsoidMetric_inner_ambient hA hB hC u v₀ v₀,
    ellipsoidMetric_inner_ambient hA hB hC u v₁ v₁, ellipsoidMetric_inner_ambient hA hB hC u v₀ v₁,
    ellipsoidMetric_inner_ambient hA hB hC u v₁ v₀, inner_tangentSpace_sphere u v₀ v₀,
    inner_tangentSpace_sphere u v₁ v₁, inner_tangentSpace_sphere u v₀ v₁,
    inner_tangentSpace_sphere u v₁ v₀, ellipsoidDensity_sq]
  have hx := (inner_ambient_eq_sum_three _ _).symm.trans
    (inner_coe_mvfderiv_subtypeVal_sphere (n := 2) u v₀)
  have hy := (inner_ambient_eq_sum_three _ _).symm.trans
    (inner_coe_mvfderiv_subtypeVal_sphere (n := 2) u v₁)
  simp only [inner_ambient_eq_sum_three, ellipsoidScale_apply, ellipsoidWeight_zero,
    ellipsoidWeight_one, ellipsoidWeight_two]
  linear_combination gram_det_scale_perp_aux (A := A) (B := B) (C := C)
    (unitSphereTwo_coord_sq_sum u) hx hy

private theorem chartVolumeDensity_ellipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (β u : UnitSphereTwo) :
    chartVolumeDensity (I := 𝓡 2) (toWM (ellipsoidMetric hA hB hC) β)
        (toWM (ellipsoidMetric hA hB hC) u) =
      ellipsoidDensity A B C u * chartVolumeDensity (I := 𝓡 2) β u := by
  let g_E := ellipsoidMetric hA hB hC
  let pβ : Ellipsoid hA hB hC := toWM g_E β
  let pu : Ellipsoid hA hB hC := toWM g_E u
  let σ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hentry (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
      cGram pβ pu i j = g_E.inner u (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) β i u)
        (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) β j u) := by
    rw [Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
  have hdet2 {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
      [IsManifold (𝓡 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)] (q r : M) :
      (cGram q r).det = cGram q r (σ.symm 0) (σ.symm 0) * cGram q r (σ.symm 1) (σ.symm 1) -
        cGram q r (σ.symm 0) (σ.symm 1) * cGram q r (σ.symm 1) (σ.symm 0) := by
    rw [← Matrix.det_reindex_self σ, Matrix.det_fin_two]
    rfl
  have hdet_eq : (cGram pβ pu).det = ellipsoidDensity A B C u ^ 2 * (cGram β u).det := by
    rw [hdet2 pβ pu, hdet2 β u, hentry, hentry, hentry, hentry,
      Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply]
    exact gram_det_ellipsoidMetric_tangent hA hB hC u _ _
  rw [chartVolumeDensity_def, chartVolumeDensity_def]
  change Real.sqrt (cGram pβ pu).det = ellipsoidDensity A B C u * Real.sqrt (cGram β u).det
  rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ellipsoidDensity_nonneg A B C u)]

/-- Exact Riemannian volume measure of `Ellipsoid hA hB hC` pushed forward from `UnitSphereTwo`. -/
theorem riemannianVolume_ellipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    riemannianVolume (𝓡 2) (Ellipsoid hA hB hC) =
      ((riemannianVolume (𝓡 2) UnitSphereTwo).withDensity
        (fun u ↦ ENNReal.ofReal (ellipsoidDensity A B C u))).map
          (WithMetric.toWithMetric (ellipsoidMetric hA hB hC)) := by
  let g_E := ellipsoidMetric hA hB hC
  let ι : UnitSphereTwo → Ellipsoid hA hB hC := toWM g_E
  have hι : Measurable ι := by
    simpa only [ι, WithMetric.coe_homeomorph_symm] using
      (WithMetric.homeomorph g_E).symm.measurableEmbedding.measurable
  symm
  refine eq_riemannianVolume_iff.2 fun α ↦ ?_
  obtain ⟨β⟩ := α
  ext s hs
  have hS : MeasurableSet (s ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) (ι β)).source) :=
    hs.inter (chartAt _ _).open_source.measurableSet
  have hsub : ι ⁻¹' (s ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) (ι β)).source) ⊆
      (chartAt (EuclideanSpace ℝ (Fin 2)) β).source := fun u hu ↦
    (WithMetric.mem_chartAt_source_iff (ι β) (ι u)).1 hu.2
  rw [Measure.restrict_apply hs, Measure.map_apply hι hS, withDensity_apply _ (hι hS),
    setLIntegral_riemannianVolume_of_subset hsub (hι hS), chartRiemannianVolume_apply _ hs]
  have himage : extChartAt (𝓡 2) β ''
      (ι ⁻¹' (s ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) (ι β)).source)) =
      extChartAt (𝓡 2) (ι β) '' (s ∩ (extChartAt (𝓡 2) (ι β)).source) := by
    rw [extChartAt_source]
    ext y
    exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨ι u, hu, by rwa [WithMetric.extChartAt_apply]⟩,
      fun ⟨p, hp, hy⟩ ↦ ⟨p.ofWithMetric, hp, by rwa [← WithMetric.extChartAt_apply (ι β) p]⟩⟩
  rw [himage]
  congr 1
  funext y
  rw [WithMetric.extChartAt_symm_apply]
  change ENNReal.ofReal (chartVolumeDensity (I := 𝓡 2) β ((extChartAt (𝓡 2) β).symm y)) *
      ENNReal.ofReal (ellipsoidDensity A B C ((extChartAt (𝓡 2) β).symm y)) =
    ENNReal.ofReal (chartVolumeDensity (I := 𝓡 2) (toWM g_E β)
      (toWM g_E ((extChartAt (𝓡 2) β).symm y)))
  rw [chartVolumeDensity_ellipsoid hA hB hC,
    ENNReal.ofReal_mul (ellipsoidDensity_nonneg A B C _), mul_comm]

/-- Integration pullback from `Ellipsoid hA hB hC` to `UnitSphereTwo`. -/
theorem integral_ellipsoid_eq_sphere {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (φ : UnitSphereTwo → ℝ) : ∫ p, φ p.ofWithMetric ∂riemannianVolume (𝓡 2) (Ellipsoid hA hB hC) =
      ∫ u : UnitSphereTwo, ellipsoidDensity A B C u * φ u
        ∂riemannianVolume (𝓡 2) UnitSphereTwo := by
  have hι_emb : MeasurableEmbedding (toWM (ellipsoidMetric hA hB hC)) := by
    simpa only [WithMetric.coe_homeomorph_symm] using
      (WithMetric.homeomorph (ellipsoidMetric hA hB hC)).symm.measurableEmbedding
  rw [riemannianVolume_ellipsoid hA hB hC, hι_emb.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_ellipsoidDensity A B C).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ellipsoidDensity_nonneg A B C u), smul_eq_mul]

/-- Exact `L²` mass bilinear form pullback from `Ellipsoid hA hB hC` onto `UnitSphereTwo`. -/
theorem closedMassBilinForm_ellipsoid_pull {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) : closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)
        (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC h) =
      ∫ u : UnitSphereTwo, ellipsoidDensity A B C u * f u * h u
        ∂riemannianVolume (𝓡 2) UnitSphereTwo := by
  rw [closedMassBilinForm_apply]
  exact (integral_ellipsoid_eq_sphere hA hB hC (fun u : UnitSphereTwo ↦ f u * h u)).trans
    (integral_congr_ae (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm))

private theorem orthonormal_triple_coord_sq_aux (u₀ u₁ u₂ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) (hx : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1)
    (hy : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 = 1) (hxy : x₀ * y₀ + x₁ * y₁ + x₂ * y₂ = 0)
    (hxu : u₀ * x₀ + u₁ * x₁ + u₂ * x₂ = 0) (hyu : u₀ * y₀ + u₁ * y₁ + u₂ * y₂ = 0) :
    x₀ ^ 2 + y₀ ^ 2 + u₀ ^ 2 = 1 := by
  obtain ⟨hc₀, hc₁, hc₂⟩ := cross_eq_mul_normal_aux hu hxu hyu
  set δ : ℝ := u₀ * (x₁ * y₂ - x₂ * y₁) + u₁ * (x₂ * y₀ - x₀ * y₂) + u₂ * (x₀ * y₁ - x₁ * y₀)
  have hcsq : (x₁ * y₂ - x₂ * y₁) ^ 2 + (x₂ * y₀ - x₀ * y₂) ^ 2 + (x₀ * y₁ - x₁ * y₀) ^ 2 = 1 := by
    linear_combination (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) * hx + hy - (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) * hxy
  have hδsq : δ ^ 2 = 1 := by
    rw [hc₀, hc₁, hc₂] at hcsq
    linear_combination hcsq - δ ^ 2 * hu
  have hc₀_sq : (x₁ * y₂ - x₂ * y₁) ^ 2 = u₀ ^ 2 := by rw [hc₀, mul_pow, hδsq, one_mul]
  linear_combination -hc₀_sq + (1 - y₀ ^ 2) * hx + (x₁ ^ 2 + x₂ ^ 2) * hy -
    (x₁ * y₁ + x₂ * y₂ - x₀ * y₀) * hxy

private theorem trace_gram_ellipsoidMetric_orthonormal (A B C : ℝ) (u : UnitSphereTwo)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) u)) :
    inner ℝ (eS A B C (mvfderiv (𝓡 2) ιS u (b 0))) (eS A B C (mvfderiv (𝓡 2) ιS u (b 0))) +
      inner ℝ (eS A B C (mvfderiv (𝓡 2) ιS u (b 1))) (eS A B C (mvfderiv (𝓡 2) ιS u (b 1))) =
      (A ^ 2 + B ^ 2 + C ^ 2) - ∑ k : Fin 3, eW A B C k ^ 2 * ιS u k ^ 2 := by
  set x : EllipsoidAmbient := mvfderiv (𝓡 2) ιS u (b 0)
  set y : EllipsoidAmbient := mvfderiv (𝓡 2) ιS u (b 1)
  have hnorm_sq (i : Fin 2) :
      inner ℝ (mvfderiv (𝓡 2) ιS u (b i)) (mvfderiv (𝓡 2) ιS u (b i)) = 1 := by
    rw [← inner_tangentSpace_sphere u, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    linear_combination hnorm_sq 0 - inner_ambient_eq_sum_three x x
  have hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    linear_combination hnorm_sq 1 - inner_ambient_eq_sum_three y y
  have hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 :=
    (inner_ambient_eq_sum_three _ _).symm.trans
      ((inner_tangentSpace_sphere u (b 0) (b 1)).symm.trans (b.orthonormal.2 Fin.zero_ne_one))
  have hxu := (inner_ambient_eq_sum_three _ _).symm.trans
    (inner_coe_mvfderiv_subtypeVal_sphere (n := 2) u (b 0))
  have hyu := (inner_ambient_eq_sum_three _ _).symm.trans
    (inner_coe_mvfderiv_subtypeVal_sphere (n := 2) u (b 1))
  have hu := unitSphereTwo_coord_sq_sum u
  have hp0 := orthonormal_triple_coord_sq_aux (ιS u 0) (ιS u 1) (ιS u 2) (x 0) (x 1) (x 2)
    (y 0) (y 1) (y 2) hu hx hy hxy hxu hyu
  have hp1 := orthonormal_triple_coord_sq_aux (ιS u 1) (ιS u 2) (ιS u 0) (x 1) (x 2) (x 0)
    (y 1) (y 2) (y 0) (by linarith [hu]) (by linarith [hx]) (by linarith [hy]) (by linarith [hxy])
    (by linarith [hxu]) (by linarith [hyu])
  have hp2 := orthonormal_triple_coord_sq_aux (ιS u 2) (ιS u 0) (ιS u 1) (x 2) (x 0) (x 1)
    (y 2) (y 0) (y 1) (by linarith [hu]) (by linarith [hx]) (by linarith [hy]) (by linarith [hxy])
    (by linarith [hxu]) (by linarith [hyu])
  rw [Fin.sum_univ_three]
  simp only [inner_ambient_eq_sum_three, ellipsoidScale_apply, ellipsoidWeight_zero,
    ellipsoidWeight_one, ellipsoidWeight_two]
  linear_combination A ^ 2 * hp0 + B ^ 2 * hp1 + C ^ 2 * hp2

private theorem inner_smul_add_smul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₀ a₁ b₀ b₁ : ℝ) (e₀ e₁ : E) :
    inner ℝ (a₀ • e₀ + a₁ • e₁) (b₀ • e₀ + b₁ • e₁) = a₀ * b₀ * inner ℝ e₀ e₀ +
      a₀ * b₁ * inner ℝ e₀ e₁ + a₁ * b₀ * inner ℝ e₁ e₀ + a₁ * b₁ * inner ℝ e₁ e₁ := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem inner_basis_mgradient_eq_gram {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (u : UnitSphereTwo) (v : TangentSpace (𝓡 2) u) :
    inner ℝ v (mgradient (𝓡 2) g u) =
      inner ℝ (eS A B C (mvfderiv (𝓡 2) ιS u (mfderiv (𝓡 2) (𝓡 2) ofWM
          (toWM (ellipsoidMetric hA hB hC) u)
          (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC g) (toWM (ellipsoidMetric hA hB hC) u)))))
        (eS A B C (mvfderiv (𝓡 2) ιS u v)) := by
  let g_E := ellipsoidMetric hA hB hC
  let p : Ellipsoid hA hB hC := toWM g_E u
  have hdev : mfderiv (𝓡 2) (𝓡 2) ofWM p (mfderiv (𝓡 2) (𝓡 2) (toWM g_E) u v) = v :=
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric u v
  have hcoe : ⇑(smoothEllipsoidPull hA hB hC g) = ⇑g ∘ ofWM := rfl
  rw [← ellipsoidMetric_inner_ambient hA hB hC, ← hdev, ← WithMetric.inner_def, inner_mgradient,
    hcoe, WithMetric.mvfderiv_comp_ofWithMetric_apply, hdev, ← inner_mgradient, real_inner_comm]

/-- Pointwise Riemannian gradient pairing identity on `Ellipsoid hA hB hC`. -/
theorem inner_mgradient_ellipsoid_pull {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (p : Ellipsoid hA hB hC) :
    inner ℝ (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC f) p)
        (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC h) p) =
      (ellipsoidDensity A B C p.ofWithMetric ^ 2)⁻¹ * (((A ^ 2 + B ^ 2 + C ^ 2) -
          ∑ k : Fin 3, ellipsoidWeight A B C k ^ 2 * (p.ofWithMetric : EllipsoidAmbient) k ^ 2) *
        inner ℝ (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) p.ofWithMetric
            (mgradient (𝓡 2) f p.ofWithMetric))
          (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) p.ofWithMetric
            (mgradient (𝓡 2) h p.ofWithMetric)) -
        inner ℝ (ellipsoidScale A B C (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient)
            p.ofWithMetric (mgradient (𝓡 2) f p.ofWithMetric)))
          (ellipsoidScale A B C (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient)
            p.ofWithMetric (mgradient (𝓡 2) h p.ofWithMetric)))) := by
  obtain ⟨u⟩ := p
  dsimp only
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) u)) :=
    ⟨(stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) u)).reindex
      (finCongr (by rw [finrank_tangentSpace, finrank_euclideanSpace_fin]))⟩
  let p : Ellipsoid hA hB hC := toWM (ellipsoidMetric hA hB hC) u
  let S_amb := eS A B C
  let emb := mvfderiv (𝓡 2) ιS u
  set G₀₀ : ℝ := inner ℝ (S_amb (emb (b 0))) (S_amb (emb (b 0)))
  set G₀₁ : ℝ := inner ℝ (S_amb (emb (b 0))) (S_amb (emb (b 1)))
  set G₁₁ : ℝ := inner ℝ (S_amb (emb (b 1))) (S_amb (emb (b 1)))
  have hG₁₀ : inner ℝ (S_amb (emb (b 1))) (S_amb (emb (b 0))) = G₀₁ := real_inner_comm _ _
  have hb_ii (i : Fin 2) : inner ℝ (b i) (b i) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hb01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 Fin.zero_ne_one
  have hb10 : inner ℝ (b 1) (b 0) = 0 := by rw [real_inner_comm, hb01]
  have hdetG : G₀₀ * G₁₁ - G₀₁ ^ 2 = ellipsoidDensity A B C u ^ 2 := by
    have h1 := gram_det_ellipsoidMetric_tangent hA hB hC u (b 0) (b 1)
    rw [hb_ii 0, hb_ii 1, hb01, zero_mul, sub_zero, mul_one, mul_one,
      ellipsoidMetric_inner_ambient hA hB hC u (b 0) (b 0),
      ellipsoidMetric_inner_ambient hA hB hC u (b 1) (b 1),
      ellipsoidMetric_inner_ambient hA hB hC u (b 0) (b 1),
      ellipsoidMetric_inner_ambient hA hB hC u (b 1) (b 0)] at h1
    change G₀₀ * G₁₁ - G₀₁ * inner ℝ (S_amb (emb (b 1))) (S_amb (emb (b 0))) = _ at h1
    rwa [hG₁₀, ← sq] at h1
  have htrG : G₀₀ + G₁₁ = _ := trace_gram_ellipsoidMetric_orthonormal A B C u b
  have hemb (w : TangentSpace (𝓡 2) u) :
      emb w = inner ℝ (b 0) w • emb (b 0) + inner ℝ (b 1) w • emb (b 1) := by
    simpa only [Fin.sum_univ_two, map_add, map_smul] using congrArg emb (b.sum_repr' w).symm
  have hbilin (x y : TangentSpace (𝓡 2) u) :
      inner ℝ (S_amb (emb x)) (S_amb (emb y)) = inner ℝ (b 0) x * inner ℝ (b 0) y * G₀₀ +
        inner ℝ (b 0) x * inner ℝ (b 1) y * G₀₁ + inner ℝ (b 1) x * inner ℝ (b 0) y * G₀₁ +
        inner ℝ (b 1) x * inner ℝ (b 1) y * G₁₁ := by
    rw [hemb x, hemb y, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      inner_smul_add_smul, hG₁₀]
  let w (g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) : TangentSpace (𝓡 2) u :=
    mfderiv (𝓡 2) (𝓡 2) ofWM p (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC g) p)
  have hα₀ (g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) : inner ℝ (b 0) (mgradient (𝓡 2) g u) =
      inner ℝ (b 0) (w g) * G₀₀ + inner ℝ (b 1) (w g) * G₀₁ := by
    rw [inner_basis_mgradient_eq_gram hA hB hC g u (b 0), hbilin (w g) (b 0), hb_ii 0, hb10]
    ring
  have hα₁ (g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) : inner ℝ (b 1) (mgradient (𝓡 2) g u) =
      inner ℝ (b 0) (w g) * G₀₁ + inner ℝ (b 1) (w g) * G₁₁ := by
    rw [inner_basis_mgradient_eq_gram hA hB hC g u (b 1), hbilin (w g) (b 1), hb01, hb_ii 1]
    ring
  let gf := mgradient (𝓡 2) f u
  let gh := mgradient (𝓡 2) h u
  have hξη_dot : inner ℝ (emb gf) (emb gh) =
      inner ℝ (b 0) gf * inner ℝ (b 0) gh + inner ℝ (b 1) gf * inner ℝ (b 1) gh := by
    rw [hemb gf, hemb gh, inner_smul_add_smul, ← inner_tangentSpace_sphere u (b 0) (b 0),
      ← inner_tangentSpace_sphere u (b 0) (b 1), ← inner_tangentSpace_sphere u (b 1) (b 0),
      ← inner_tangentSpace_sphere u (b 1) (b 1), hb_ii 0, hb01, hb10, hb_ii 1]
    ring
  have hmain : ellipsoidDensity A B C u ^ 2 *
      inner ℝ (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC f) p)
        (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC h) p) =
      ((A ^ 2 + B ^ 2 + C ^ 2) - ∑ k : Fin 3, eW A B C k ^ 2 * ιS u k ^ 2) *
        inner ℝ (emb gf) (emb gh) - inner ℝ (S_amb (emb gf)) (S_amb (emb gh)) := by
    have hvf_vh : inner ℝ (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC f) p)
        (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC h) p) =
        inner ℝ (S_amb (emb (w f))) (S_amb (emb (w h))) := by
      rw [WithMetric.inner_def, ellipsoidMetric_inner_ambient hA hB hC]
    rw [← hdetG, ← htrG, hvf_vh, hbilin (w f) (w h), hξη_dot, hbilin gf gh, hα₀ f, hα₁ f, hα₀ h,
      hα₁ h]
    ring
  rw [← hmain, inv_mul_cancel_left₀ (pow_ne_zero 2 (ellipsoidDensity_pos hA hB hC u).ne')]

/-- Exact Dirichlet energy bilinear form pullback from `Ellipsoid hA hB hC` onto `S²`. -/
theorem closedDirichletBilinForm_ellipsoid_pull {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)
        (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC h) =
      ∫ u : UnitSphereTwo, (ellipsoidDensity A B C u)⁻¹ * (((A ^ 2 + B ^ 2 + C ^ 2) -
          ∑ k : Fin 3, ellipsoidWeight A B C k ^ 2 * (u : EllipsoidAmbient) k ^ 2) *
        inner ℝ (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u))
          (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u)) -
        inner ℝ (ellipsoidScale A B C
            (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u)))
          (ellipsoidScale A B C
            (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u))))
        ∂riemannianVolume (𝓡 2) UnitSphereTwo := by
  rw [closedDirichletBilinForm_apply]
  let φ (u : UnitSphereTwo) : ℝ := (ellipsoidDensity A B C u ^ 2)⁻¹ * (((A ^ 2 + B ^ 2 + C ^ 2) -
      ∑ k : Fin 3, eW A B C k ^ 2 * ιS u k ^ 2) *
    inner ℝ (mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) f u))
      (mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) h u)) -
    inner ℝ (eS A B C (mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) f u)))
      (eS A B C (mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) h u))))
  rw [show (fun p : Ellipsoid hA hB hC ↦
      inner ℝ (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC f) p)
        (mgradient (𝓡 2) (smoothEllipsoidPull hA hB hC h) p)) = fun p ↦ φ p.ofWithMetric from
    funext (inner_mgradient_ellipsoid_pull hA hB hC f h), integral_ellipsoid_eq_sphere hA hB hC φ]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [φ]
  have hd_ne : ellipsoidDensity A B C u ≠ 0 := (ellipsoidDensity_pos hA hB hC u).ne'
  rw [← mul_assoc]
  congr 1
  field_simp [hd_ne]

private def ambGrad (f : UnitSphereTwo → ℝ) (u : UnitSphereTwo) : EllipsoidAmbient :=
  mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) f u)

private theorem mvfderiv_coe_mgradient_apply_coord (f : UnitSphereTwo → ℝ) (u : UnitSphereTwo)
    (k : Fin 3) : ambGrad f u k = inner ℝ
      (mgradient (𝓡 2) (fun q : UnitSphereTwo ↦ ιS q k) u) (mgradient (𝓡 2) f u) := by
  have hek : (fun q : UnitSphereTwo ↦ ιS q k) =
      fun q : UnitSphereTwo ↦ inner ℝ (EuclideanSpace.single k (1 : ℝ)) (ιS q) :=
    funext fun _ ↦ by rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  rw [ambGrad, hek, inner_mgradient, mvfderiv_inner_coe_sphere, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul]

private theorem continuous_ambGrad_coord (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (k : Fin 3) :
    Continuous fun u : UnitSphereTwo ↦ ambGrad f u k := by
  have hcoord : ContMDiff (𝓡 2) 𝓘(ℝ) 1 (fun q : UnitSphereTwo ↦ ιS q k) :=
    ((EuclideanSpace.proj k).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  exact (continuous_inner_mgradient hcoord (f.contMDiff.of_le (by simp))).congr fun u ↦
    (mvfderiv_coe_mgradient_apply_coord f u k).symm

private theorem continuous_sum_three {g : Fin 3 → UnitSphereTwo → ℝ} (hg : ∀ k, Continuous (g k)) :
    Continuous fun u : UnitSphereTwo ↦ ∑ k : Fin 3, g k u :=
  (((hg 0).add (hg 1)).add (hg 2)).congr fun _ ↦ by simp only [Fin.sum_univ_three, Pi.add_apply]

private def massPertWeight (α β γ : ℝ) (u : UnitSphereTwo) : ℝ :=
  (α + β + γ) - ∑ k : Fin 3, eW α β γ k * ιS u k ^ 2

private theorem continuous_massPertWeight (α β γ : ℝ) : Continuous (massPertWeight α β γ) :=
  continuous_const.sub (continuous_sum_three fun k ↦
    ((continuous_sphere_coord k).pow 2).const_mul _)

private theorem integrable_massPert_integrand (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    Integrable (fun u : UnitSphereTwo ↦ massPertWeight α β γ u * f u * h u) volS :=
  (((continuous_massPertWeight α β γ).mul (map_continuous f)).mul
    (map_continuous h)).integrable_of_compactSpace

private def dirPertIntegrand (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) (u : UnitSphereTwo) :
    ℝ :=
  massPertWeight α β γ u * inner ℝ (ambGrad f u) (ambGrad h u) -
    2 * ∑ k : Fin 3, eW α β γ k * (ambGrad f u k * ambGrad h u k)

private theorem dirPertIntegrand_comm (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯)
    (u : UnitSphereTwo) : dirPertIntegrand α β γ f h u = dirPertIntegrand α β γ h f u := by
  dsimp only [dirPertIntegrand]
  rw [real_inner_comm, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private theorem continuous_dirPertIntegrand (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    Continuous (dirPertIntegrand α β γ f h) := by
  have hinner : Continuous fun u : UnitSphereTwo ↦ inner ℝ (ambGrad f u) (ambGrad h u) :=
    (continuous_inner_mgradient (f.contMDiff.of_le (by simp))
      (h.contMDiff.of_le (by simp))).congr fun u ↦ inner_tangentSpace_sphere u _ _
  exact ((continuous_massPertWeight α β γ).mul hinner).sub ((continuous_sum_three fun k ↦
    ((continuous_ambGrad_coord f k).mul (continuous_ambGrad_coord h k)).const_mul
      (eW α β γ k)).const_mul 2)

private theorem massPert_add_left (α β γ : ℝ) (f₁ f₂ h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, massPertWeight α β γ u * (f₁ + f₂) u * h u ∂volS =
      ∫ u, massPertWeight α β γ u * f₁ u * h u ∂volS +
        ∫ u, massPertWeight α β γ u * f₂ u * h u ∂volS := by
  rw [← integral_add (integrable_massPert_integrand α β γ f₁ h)
    (integrable_massPert_integrand α β γ f₂ h)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [ContMDiffMap.coe_add, Pi.add_apply]
    ring)

private theorem massPert_smul_left (α β γ c : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, massPertWeight α β γ u * (c • f) u * h u ∂volS =
      c • ∫ u, massPertWeight α β γ u * f u * h u ∂volS := by
  rw [smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring)

private theorem massPert_symm (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, massPertWeight α β γ u * f u * h u ∂volS = ∫ u, massPertWeight α β γ u * h u * f u ∂volS :=
  integral_congr_ae (ae_of_all _ fun _ ↦ mul_right_comm _ _ _)

private theorem massPert_add_right (α β γ : ℝ) (f h₁ h₂ : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, massPertWeight α β γ u * f u * (h₁ + h₂) u ∂volS =
      ∫ u, massPertWeight α β γ u * f u * h₁ u ∂volS +
        ∫ u, massPertWeight α β γ u * f u * h₂ u ∂volS := by
  rw [massPert_symm, massPert_add_left, massPert_symm α β γ h₁, massPert_symm α β γ h₂]

private theorem massPert_smul_right (α β γ c : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, massPertWeight α β γ u * f u * (c • h) u ∂volS =
      c • ∫ u, massPertWeight α β γ u * f u * h u ∂volS := by
  rw [massPert_symm, massPert_smul_left, massPert_symm α β γ h]

/-- First-order mass perturbation bilinear form `M₁` on `C^∞(S²)`. -/
def ellipsoidMassPert (α β γ : ℝ) : LinearMap.BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  LinearMap.mk₂ ℝ
    (fun f h ↦ ∫ u : UnitSphereTwo,
      ((α + β + γ) - ∑ k : Fin 3, ellipsoidWeight α β γ k * (u : EllipsoidAmbient) k ^ 2) *
        f u * h u ∂riemannianVolume (𝓡 2) UnitSphereTwo)
    (fun f₁ f₂ h ↦ by exact massPert_add_left α β γ f₁ f₂ h)
    (fun c f h ↦ by exact massPert_smul_left α β γ c f h)
    (fun f h₁ h₂ ↦ by exact massPert_add_right α β γ f h₁ h₂)
    (fun c f h ↦ by exact massPert_smul_right α β γ c f h)

/-- Pointwise integral formula for `ellipsoidMassPert`. -/
@[scoped simp] theorem ellipsoidMassPert_apply (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ellipsoidMassPert α β γ f h = ∫ u : UnitSphereTwo,
      ((α + β + γ) - ∑ k : Fin 3, ellipsoidWeight α β γ k * (u : EllipsoidAmbient) k ^ 2) *
        f u * h u ∂riemannianVolume (𝓡 2) UnitSphereTwo := (rfl)

private theorem dirPert_add_left (α β γ : ℝ) (f₁ f₂ h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, dirPertIntegrand α β γ (f₁ + f₂) h u ∂volS =
      ∫ u, dirPertIntegrand α β γ f₁ h u ∂volS + ∫ u, dirPertIntegrand α β γ f₂ h u ∂volS := by
  rw [← integral_add (continuous_dirPertIntegrand α β γ f₁ h).integrable_of_compactSpace
    (continuous_dirPertIntegrand α β γ f₂ h).integrable_of_compactSpace]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hm₁ := (f₁.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
  have hm₂ := (f₂.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
  dsimp only [dirPertIntegrand, ambGrad]
  rw [ContMDiffMap.coe_add, mgradient_add hm₁ hm₂, Pi.add_apply, map_add, inner_add_left]
  simp only [PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem dirPert_smul_left (α β γ c : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, dirPertIntegrand α β γ (c • f) h u ∂volS =
      c • ∫ u, dirPertIntegrand α β γ f h u ∂volS := by
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [dirPertIntegrand, ambGrad]
  rw [ContMDiffMap.coe_smul, mgradient_smul, Pi.smul_apply, map_smul, real_inner_smul_left,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem dirPert_symm (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, dirPertIntegrand α β γ f h u ∂volS = ∫ u, dirPertIntegrand α β γ h f u ∂volS :=
  integral_congr_ae (ae_of_all _ (dirPertIntegrand_comm α β γ f h))

private theorem dirPert_add_right (α β γ : ℝ) (f h₁ h₂ : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, dirPertIntegrand α β γ f (h₁ + h₂) u ∂volS =
      ∫ u, dirPertIntegrand α β γ f h₁ u ∂volS + ∫ u, dirPertIntegrand α β γ f h₂ u ∂volS := by
  rw [dirPert_symm, dirPert_add_left, dirPert_symm α β γ h₁, dirPert_symm α β γ h₂]

private theorem dirPert_smul_right (α β γ c : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ∫ u, dirPertIntegrand α β γ f (c • h) u ∂volS =
      c • ∫ u, dirPertIntegrand α β γ f h u ∂volS := by
  rw [dirPert_symm, dirPert_smul_left, dirPert_symm α β γ h]

/-- First-order Dirichlet perturbation bilinear form `D₁` on `C^∞(S²)`. -/
def ellipsoidDirPert (α β γ : ℝ) : LinearMap.BilinForm ℝ C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  LinearMap.mk₂ ℝ
    (fun f h ↦ ∫ u : UnitSphereTwo,
      (((α + β + γ) - ∑ k : Fin 3, ellipsoidWeight α β γ k * (u : EllipsoidAmbient) k ^ 2) *
        inner ℝ (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u))
          (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u)) -
      2 * ∑ k : Fin 3, ellipsoidWeight α β γ k *
        (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u) k *
          mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u) k))
      ∂riemannianVolume (𝓡 2) UnitSphereTwo)
    (fun f₁ f₂ h ↦ by exact dirPert_add_left α β γ f₁ f₂ h)
    (fun c f h ↦ by exact dirPert_smul_left α β γ c f h)
    (fun f h₁ h₂ ↦ by exact dirPert_add_right α β γ f h₁ h₂)
    (fun c f h ↦ by exact dirPert_smul_right α β γ c f h)

/-- Pointwise integral formula for `ellipsoidDirPert`. -/
@[scoped simp] theorem ellipsoidDirPert_apply (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ellipsoidDirPert α β γ f h = ∫ u : UnitSphereTwo,
      (((α + β + γ) - ∑ k : Fin 3, ellipsoidWeight α β γ k * (u : EllipsoidAmbient) k ^ 2) *
        inner ℝ (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u))
          (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u)) -
      2 * ∑ k : Fin 3, ellipsoidWeight α β γ k *
        (mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) f u) k *
          mvfderiv (𝓡 2) ((↑) : UnitSphereTwo → EllipsoidAmbient) u (mgradient (𝓡 2) h u) k))
      ∂riemannianVolume (𝓡 2) UnitSphereTwo := (rfl)

/-- Symmetry of `ellipsoidMassPert`. -/
theorem ellipsoidMassPert_comm (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ellipsoidMassPert α β γ f h = ellipsoidMassPert α β γ h f := massPert_symm α β γ f h

/-- Symmetry of `ellipsoidDirPert`. -/
theorem ellipsoidDirPert_comm (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    ellipsoidDirPert α β γ f h = ellipsoidDirPert α β γ h f := dirPert_symm α β γ f h

private theorem abs_integral_le_integral_abs (g : UnitSphereTwo → ℝ) :
    |∫ u, g u ∂volS| ≤ ∫ u, |g u| ∂volS := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volS) g

private theorem integral_mul_le_sqrt_mul_sqrt {φ ψ : UnitSphereTwo → ℝ}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ) :
    ∫ u, φ u * ψ u ∂volS ≤ Real.sqrt (∫ u, φ u * φ u ∂volS) * Real.sqrt (∫ u, ψ u * ψ u ∂volS) := by
  have hnorm (F : C(UnitSphereTwo, ℝ)) :
      ‖ContinuousMap.toLp 2 volS ℝ F‖ = Real.sqrt (∫ u, F u * F u ∂volS) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ContinuousMap.inner_toLp volS F F]
    simp only [RCLike.conj_to_real]
  have hip := ContinuousMap.inner_toLp volS ⟨ψ, hψ_cont⟩ ⟨φ, hφ_cont⟩
  have hnΦ := hnorm ⟨φ, hφ_cont⟩
  have hnΨ := hnorm ⟨ψ, hψ_cont⟩
  simp only [RCLike.conj_to_real, ContinuousMap.coe_mk] at hip hnΦ hnΨ
  have hcs := real_inner_le_norm (ContinuousMap.toLp 2 volS ℝ ⟨ψ, hψ_cont⟩)
    (ContinuousMap.toLp 2 volS ℝ ⟨φ, hφ_cont⟩)
  rwa [hip, hnΨ, hnΦ, mul_comm (Real.sqrt _)] at hcs

private theorem abs_integral_le_mul_sqrt {G φ ψ : UnitSphereTwo → ℝ} {K : ℝ}
    (hG : Continuous G) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hpt : ∀ u, |G u| ≤ K * (φ u * ψ u)) (hK : 0 ≤ K) :
    |∫ u, G u ∂volS| ≤ K * Real.sqrt (∫ u, φ u * φ u ∂volS) * Real.sqrt (∫ u, ψ u * ψ u ∂volS) := by
  rw [mul_assoc]
  refine (abs_integral_le_integral_abs G).trans ((integral_mono
    hG.integrable_of_compactSpace.abs ((hφ.mul hψ).const_mul K).integrable_of_compactSpace
    hpt).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_mul_sqrt hφ hψ) hK

private theorem abs_pertWeight_le (α β γ : ℝ) (u : UnitSphereTwo) :
    |massPertWeight α β γ u| ≤ |α| + |β| + |γ| := by
  have hu := unitSphereTwo_coord_sq_sum u
  have hbd (a b c : ℝ) (hs : a ^ 2 + b ^ 2 + c ^ 2 = 1) : 0 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg b, sq_nonneg c], by nlinarith [sq_nonneg a]⟩
  obtain ⟨h0_nn, h0_le⟩ := hbd (ιS u 0) (ιS u 1) (ιS u 2) hu
  obtain ⟨h1_nn, h1_le⟩ := hbd (ιS u 1) (ιS u 2) (ιS u 0) (by linarith [hu])
  obtain ⟨h2_nn, h2_le⟩ := hbd (ιS u 2) (ιS u 0) (ιS u 1) (by linarith [hu])
  rw [show massPertWeight α β γ u =
      α * (1 - ιS u 0 ^ 2) + β * (1 - ιS u 1 ^ 2) + γ * (1 - ιS u 2 ^ 2) by
    dsimp only [massPertWeight]
    rw [Fin.sum_univ_three, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
    ring]
  have htri := (abs_add_le (α * (1 - ιS u 0 ^ 2) + β * (1 - ιS u 1 ^ 2))
    (γ * (1 - ιS u 2 ^ 2))).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0_nn, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
    at htri
  have hdom : |α| * (1 - ιS u 0 ^ 2) + |β| * (1 - ιS u 1 ^ 2) + |γ| * (1 - ιS u 2 ^ 2) ≤
      |α| * 1 + |β| * 1 + |γ| * 1 := by gcongr
  linarith [htri, hdom]

/-- Cauchy–Schwarz bound for `ellipsoidMassPert` against the round sphere `L²` mass form. -/
theorem abs_ellipsoidMassPert_le (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    |ellipsoidMassPert α β γ f h| ≤ (|α| + |β| + |γ|) *
      Real.sqrt (closedMassBilinForm (𝓡 2) UnitSphereTwo f f) *
        Real.sqrt (closedMassBilinForm (𝓡 2) UnitSphereTwo h h) := by
  rw [ellipsoidMassPert_apply, closedMassBilinForm_apply, closedMassBilinForm_apply]
  change |∫ u, massPertWeight α β γ u * f u * h u ∂volS| ≤ _
  have hcont : Continuous fun u : UnitSphereTwo ↦ massPertWeight α β γ u * f u * h u :=
    ((continuous_massPertWeight α β γ).mul (map_continuous f)).mul (map_continuous h)
  have hle := abs_integral_le_mul_sqrt hcont (map_continuous f).abs (map_continuous h).abs
    (fun u ↦ by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_pertWeight_le α β γ u) (by positivity))
    (by positivity)
  simpa only [abs_mul_abs_self] using hle

/-- Cauchy–Schwarz bound for `ellipsoidDirPert` against the round sphere Dirichlet form. -/
theorem abs_ellipsoidDirPert_le (α β γ : ℝ) (f h : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    |ellipsoidDirPert α β γ f h| ≤ 3 * (|α| + |β| + |γ|) *
      Real.sqrt (closedDirichletBilinForm (𝓡 2) UnitSphereTwo f f) *
        Real.sqrt (closedDirichletBilinForm (𝓡 2) UnitSphereTwo h h) := by
  rw [ellipsoidDirPert_apply, closedDirichletBilinForm_apply, closedDirichletBilinForm_apply]
  change |∫ u, dirPertIntegrand α β γ f h u ∂volS| ≤ _
  let nf (u : UnitSphereTwo) : ℝ := ‖mgradient (𝓡 2) (f : UnitSphereTwo → ℝ) u‖
  let nh (u : UnitSphereTwo) : ℝ := ‖mgradient (𝓡 2) (h : UnitSphereTwo → ℝ) u‖
  have hpt (u : UnitSphereTwo) :
      |dirPertIntegrand α β γ f h u| ≤ 3 * (|α| + |β| + |γ|) * (nf u * nh u) := by
    dsimp only [dirPertIntegrand]
    have hξ : ‖ambGrad f u‖ = nf u := (norm_tangentSpace_sphere u _).symm
    have hη : ‖ambGrad h u‖ = nh u := (norm_tangentSpace_sphere u _).symm
    have h1 : |massPertWeight α β γ u * inner ℝ (ambGrad f u) (ambGrad h u)| ≤
        (|α| + |β| + |γ|) * (nf u * nh u) := by
      rw [abs_mul, ← hξ, ← hη]
      exact mul_le_mul (abs_pertWeight_le α β γ u) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) (by positivity)
    have h2 : |∑ k : Fin 3, eW α β γ k * (ambGrad f u k * ambGrad h u k)| ≤
        (|α| + |β| + |γ|) * (nf u * nh u) :=
      calc |∑ k : Fin 3, eW α β γ k * (ambGrad f u k * ambGrad h u k)|
          ≤ ∑ k : Fin 3, |eW α β γ k * (ambGrad f u k * ambGrad h u k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 3, |eW α β γ k| * (nf u * nh u) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, ← Real.norm_eq_abs (ambGrad f u k),
              ← Real.norm_eq_abs (ambGrad h u k), ← hξ, ← hη]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le _ k)
              (PiLp.norm_apply_le _ k) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = (|α| + |β| + |γ|) * (nf u * nh u) := by
            rw [← Finset.sum_mul, Fin.sum_univ_three, ellipsoidWeight_zero, ellipsoidWeight_one,
              ellipsoidWeight_two, add_assoc]
    have h2m : |2 * ∑ k : Fin 3, eW α β γ k * (ambGrad f u k * ambGrad h u k)| ≤
        2 * ((|α| + |β| + |γ|) * (nf u * nh u)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact (abs_sub _ _).trans (by linarith [h1, h2m])
  have hle := abs_integral_le_mul_sqrt (continuous_dirPertIntegrand α β γ f h)
    (continuous_norm_mgradient (f.contMDiff.of_le (by simp)))
    (continuous_norm_mgradient (h.contMDiff.of_le (by simp))) hpt (by positivity)
  have hsq (g : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
      (fun u : UnitSphereTwo ↦ ‖mgradient (𝓡 2) (g : UnitSphereTwo → ℝ) u‖ *
          ‖mgradient (𝓡 2) (g : UnitSphereTwo → ℝ) u‖) =
        fun u ↦ ⟪mgradient (𝓡 2) (g : UnitSphereTwo → ℝ) u,
          mgradient (𝓡 2) (g : UnitSphereTwo → ℝ) u⟫_ℝ :=
    funext fun _ ↦ by rw [← sq, ← real_inner_self_eq_norm_sq]
  rwa [hsq f, hsq h] at hle

private theorem rate_mul_le_quarter {α β γ ε : ℝ} (hlt : ε < (4 * (|α| + |β| + |γ| + 1))⁻¹) :
    (|α| + |β| + |γ| + 1) * ε ≤ 1 / 4 := by
  have hden : 0 < 4 * (|α| + |β| + |γ| + 1) := by positivity
  have h1 := mul_lt_mul_of_pos_left hlt hden
  rw [mul_inv_cancel₀ hden.ne'] at h1
  linarith

private theorem weight_le_rateSum (α β γ : ℝ) (k : Fin 3) :
    |eW α β γ k| ≤ |α| + |β| + |γ| + 1 ∧ eW α β γ k ^ 2 ≤ (|α| + |β| + |γ| + 1) ^ 2 := by
  have habs : |eW α β γ k| ≤ |α| + |β| + |γ| + 1 := by
    fin_cases k
    · change |α| ≤ _
      linarith [abs_nonneg β, abs_nonneg γ]
    · change |β| ≤ _
      linarith [abs_nonneg α, abs_nonneg γ]
    · change |γ| ≤ _
      linarith [abs_nonneg α, abs_nonneg β]
  exact ⟨habs, by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2⟩

private theorem pert_add_ge {α β γ ε x : ℝ} (hε : 0 < ε)
    (hlt : ε < (4 * (|α| + |β| + |γ| + 1))⁻¹) (hx : |x| ≤ |α| + |β| + |γ| + 1) :
    3 / 4 ≤ 1 + x * ε := by
  have hq := rate_mul_le_quarter hlt
  have h1 : |x * ε| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith
  linarith [neg_abs_le (x * ε)]

private def rPair (x y ε : ℝ) : ℝ := 2 * x * y + (x + y + x * y * ε) ^ 2

private theorem rPair_abs_le {S ε x y : ℝ} (hS : 0 < S) (hε : 0 < ε) (hq : S * ε ≤ 1 / 4)
    (hx : |x| ≤ S) (hy : |y| ≤ S) : |rPair x y ε| ≤ 11 * S ^ 2 := by
  have hye : |y * ε| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith
  have hxye : |x * (y * ε)| ≤ S := by
    simpa only [abs_mul, mul_one] using mul_le_mul hx hye (abs_nonneg _) hS.le
  have hδ : |x + y + x * y * ε| ≤ 3 * S := by
    rw [mul_assoc]
    linarith [(abs_add_le (x + y) (x * (y * ε))).trans (add_le_add (abs_add_le x y) hxye)]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have h2xy : |2 * x * y| ≤ 2 * S ^ 2 := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_mul]
    linarith [mul_le_mul hx hy (abs_nonneg y) hS.le]
  have htri := abs_add_le (2 * x * y) ((x + y + x * y * ε) ^ 2)
  rw [sq_abs] at hp
  rw [abs_of_nonneg (sq_nonneg (x + y + x * y * ε))] at htri
  dsimp only [rPair]
  nlinarith

private theorem ellipsoidDensity_pert_lower_and_approx (α β γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hlt : ε < (4 * (|α| + |β| + |γ| + 1))⁻¹) (u : UnitSphereTwo) :
    1 / 2 ≤ ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u ∧
      |ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u - (1 + ε * massPertWeight α β γ u)| ≤
        12 * (|α| + |β| + |γ| + 1) ^ 2 * ε ^ 2 := by
  let S : ℝ := |α| + |β| + |γ| + 1
  have hS_pos : 0 < S := by positivity
  have hq : S * ε ≤ 1 / 4 := rate_mul_le_quarter hlt
  have ha_abs : |α| ≤ S := (weight_le_rateSum α β γ 0).1
  have hb_abs : |β| ≤ S := (weight_le_rateSum α β γ 1).1
  have hc_abs : |γ| ≤ S := (weight_le_rateSum α β γ 2).1
  have hu := unitSphereTwo_coord_sq_sum u
  set d := ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u
  have hd_sq := ellipsoidDensity_sq (1 + α * ε) (1 + β * ε) (1 + γ * ε) u
  change d ^ 2 = _ at hd_sq
  have hd_lo : 1 / 2 ≤ d := by
    have hsq_lo (p q t : ℝ) (hp : 3 / 4 ≤ p) (hq' : 3 / 4 ≤ q) :
        (1 / 2 * t) ^ 2 ≤ (p * q * t) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
        (sq_nonneg t)
    have hQ_lo : (1 / 2 : ℝ) ^ 2 ≤ d ^ 2 := by
      linarith [hd_sq, hu, hsq_lo _ _ (ιS u 0) (pert_add_ge hε hlt hb_abs)
        (pert_add_ge hε hlt hc_abs), hsq_lo _ _ (ιS u 1) (pert_add_ge hε hlt ha_abs)
        (pert_add_ge hε hlt hc_abs), hsq_lo _ _ (ιS u 2) (pert_add_ge hε hlt ha_abs)
        (pert_add_ge hε hlt hb_abs)]
    nlinarith [ellipsoidDensity_nonneg (1 + α * ε) (1 + β * ε) (1 + γ * ε) u, sq_nonneg (d - 1 / 2)]
  refine ⟨hd_lo, ?_⟩
  set w₁ := massPertWeight α β γ u
  have hw₁_abs : |w₁| ≤ S := by linarith [abs_pertWeight_le α β γ u, show S = _ from rfl]
  have h1pw : 3 / 4 ≤ 1 + ε * w₁ := by simpa only [mul_comm] using pert_add_ge hε hlt hw₁_abs
  set R_Q : ℝ := rPair β γ ε * ιS u 0 ^ 2 + rPair α γ ε * ιS u 1 ^ 2 + rPair α β ε * ιS u 2 ^ 2
  have hQ_exp : d ^ 2 - (1 + ε * w₁) ^ 2 = (R_Q - w₁ ^ 2) * ε ^ 2 := by
    rw [hd_sq]
    dsimp only [w₁, massPertWeight, R_Q, rPair]
    rw [Fin.sum_univ_three, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
    linear_combination (1 + 2 * (α + β + γ) * ε) * hu
  have hr₀ : |rPair β γ ε| ≤ 11 * S ^ 2 := rPair_abs_le hS_pos hε hq hb_abs hc_abs
  have hr₁ : |rPair α γ ε| ≤ 11 * S ^ 2 := rPair_abs_le hS_pos hε hq ha_abs hc_abs
  have hr₂ : |rPair α β ε| ≤ 11 * S ^ 2 := rPair_abs_le hS_pos hε hq ha_abs hb_abs
  have hRQ_abs : |R_Q| ≤ 11 * S ^ 2 :=
    calc |R_Q| ≤ |rPair β γ ε * ιS u 0 ^ 2| + |rPair α γ ε * ιS u 1 ^ 2| +
          |rPair α β ε * ιS u 2 ^ 2| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |rPair β γ ε| * ιS u 0 ^ 2 + |rPair α γ ε| * ιS u 1 ^ 2 + |rPair α β ε| * ιS u 2 ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ιS u 0)),
            abs_of_nonneg (sq_nonneg (ιS u 1)), abs_of_nonneg (sq_nonneg (ιS u 2))]
      _ ≤ 11 * S ^ 2 * ιS u 0 ^ 2 + 11 * S ^ 2 * ιS u 1 ^ 2 + 11 * S ^ 2 * ιS u 2 ^ 2 := by gcongr
      _ = 11 * S ^ 2 := by linear_combination 11 * S ^ 2 * hu
  have hw₁_sq : w₁ ^ 2 ≤ S ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg w₁) hw₁_abs 2
  have hprod : |d - (1 + ε * w₁)| * (d + (1 + ε * w₁)) ≤ 12 * S ^ 2 * ε ^ 2 := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ d + (1 + ε * w₁)), ← abs_mul,
      show (d - (1 + ε * w₁)) * (d + (1 + ε * w₁)) = d ^ 2 - (1 + ε * w₁) ^ 2 by ring,
      hQ_exp, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    have hsub := abs_sub R_Q (w₁ ^ 2)
    rw [abs_of_nonneg (sq_nonneg w₁)] at hsub
    linarith
  exact (mul_one _).symm.trans_le
    ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hprod)

private theorem abs_integral_sub_le_mul_integral {K D P : UnitSphereTwo → ℝ} {C_bd : ℝ}
    (hK : Continuous K) (hD : Continuous D) (hP : Continuous P) (ε : ℝ)
    (hpt : ∀ u, |K u - (D u + ε * P u)| ≤ C_bd * D u) :
    |∫ u, K u ∂volS - (∫ u, D u ∂volS + ε * ∫ u, P u ∂volS)| ≤ C_bd * ∫ u, D u ∂volS := by
  have hiK : Integrable K volS := hK.integrable_of_compactSpace
  have hiD : Integrable D volS := hD.integrable_of_compactSpace
  have hiDP : Integrable (fun u ↦ D u + ε * P u) volS :=
    hiD.add (hP.integrable_of_compactSpace.const_mul ε)
  rw [← integral_const_mul ε, ← integral_add hiD (hP.integrable_of_compactSpace.const_mul ε),
    ← integral_sub hiK hiDP, ← integral_const_mul C_bd]
  exact (abs_integral_le_integral_abs _).trans
    (integral_mono (hiK.sub hiDP).abs (hiD.const_mul C_bd) hpt)

private theorem ellipsoid_mass_quad_bound (α β γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hlt : ε < (4 * (|α| + |β| + |γ| + 1))⁻¹) (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε)
    (hC : 0 < 1 + γ * ε) (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    |closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)
        (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC f) -
      (M0 f f + ε * ellipsoidMassPert α β γ f f)| ≤
      58 * (|α| + |β| + |γ| + 1) ^ 2 * ε ^ 2 * M0 f f := by
  let S : ℝ := |α| + |β| + |γ| + 1
  rw [closedMassBilinForm_ellipsoid_pull hA hB hC, closedMassBilinForm_apply,
    ellipsoidMassPert_apply]
  refine abs_integral_sub_le_mul_integral
    (((continuous_ellipsoidDensity _ _ _).mul (map_continuous f)).mul (map_continuous f))
    ((map_continuous f).mul (map_continuous f))
    (((continuous_massPertWeight α β γ).mul (map_continuous f)).mul (map_continuous f)) ε fun u ↦ ?_
  change |ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u * f u * f u -
    (f u * f u + ε * (massPertWeight α β γ u * f u * f u))| ≤ _
  rw [show ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u * f u * f u -
      (f u * f u + ε * (massPertWeight α β γ u * f u * f u)) =
      (ellipsoidDensity (1 + α * ε) (1 + β * ε) (1 + γ * ε) u -
        (1 + ε * massPertWeight α β γ u)) * (f u * f u) by ring,
    abs_mul, abs_of_nonneg (mul_self_nonneg (f u))]
  have h12 : 12 * S ^ 2 * ε ^ 2 ≤ 58 * S ^ 2 * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg S]) (sq_nonneg ε)
  exact mul_le_mul_of_nonneg_right
    ((ellipsoidDensity_pert_lower_and_approx α β γ hε hlt u).2.trans h12) (mul_self_nonneg (f u))

private theorem dirichlet_rem_bound_aux {S ε d D₀ w₁ R_T q₁ q₂ : ℝ}
    (hS : 0 < S) (hε : 0 < ε) (hq : S * ε ≤ 1 / 4) (hD : 0 ≤ D₀) (hd : 1 / 2 ≤ d)
    (hd_err : |d - (1 + ε * w₁)| ≤ 12 * S ^ 2 * ε ^ 2) (hw₁ : |w₁| ≤ S)
    (hRT : |R_T| ≤ S ^ 2) (hq₁ : |q₁| ≤ S * D₀) (hq₂ : |q₂| ≤ S ^ 2 * D₀) :
    |d⁻¹ * ((2 + 2 * w₁ * ε + R_T * ε ^ 2) * D₀ - (D₀ + 2 * q₁ * ε + q₂ * ε ^ 2)) -
        (D₀ + ε * (w₁ * D₀ - 2 * q₁))| ≤ 58 * S ^ 2 * ε ^ 2 * D₀ := by
  have hd_pos : 0 < d := by linarith
  have hd_inv : d⁻¹ ≤ 2 := (inv_le_comm₀ hd_pos (by positivity : (0 : ℝ) < 2)).mpr (by linarith)
  set L_eps : ℝ := D₀ + ε * (w₁ * D₀ - 2 * q₁)
  rw [show d⁻¹ * ((2 + 2 * w₁ * ε + R_T * ε ^ 2) * D₀ - (D₀ + 2 * q₁ * ε + q₂ * ε ^ 2)) -
      (D₀ + ε * (w₁ * D₀ - 2 * q₁)) = d⁻¹ * (((R_T * D₀ - q₂) - w₁ * (w₁ * D₀ - 2 * q₁)) * ε ^ 2 -
        (d - (1 + ε * w₁)) * L_eps) by
    dsimp only [L_eps]
    field_simp [hd_pos.ne']
    ring, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  have hwD : |w₁ * D₀ - 2 * q₁| ≤ 3 * S * D₀ := by
    have ht := abs_sub (w₁ * D₀) (2 * q₁)
    rw [abs_mul, abs_of_nonneg hD, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at ht
    linarith [mul_le_mul_of_nonneg_right hw₁ hD, hq₁, ht]
  have hL : |L_eps| ≤ 2 * D₀ := by
    have ht := abs_add_le D₀ (ε * (w₁ * D₀ - 2 * q₁))
    rw [abs_of_nonneg hD, abs_mul, abs_of_pos hε] at ht
    nlinarith [ht, mul_le_mul_of_nonneg_left hwD hε.le, mul_le_mul_of_nonneg_right hq hD]
  have hw_part : |w₁ * (w₁ * D₀ - 2 * q₁)| ≤ 3 * S ^ 2 * D₀ := by
    rw [abs_mul, show 3 * S ^ 2 * D₀ = S * (3 * S * D₀) by ring]
    exact mul_le_mul hw₁ hwD (abs_nonneg _) hS.le
  have hbase : |(R_T * D₀ - q₂) - w₁ * (w₁ * D₀ - 2 * q₁)| ≤ 5 * S ^ 2 * D₀ := by
    have ht := (abs_sub (R_T * D₀ - q₂) (w₁ * (w₁ * D₀ - 2 * q₁))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul, abs_of_nonneg hD] at ht
    linarith [mul_le_mul_of_nonneg_right hRT hD, hq₂, hw_part, ht]
  have ht1 : |((R_T * D₀ - q₂) - w₁ * (w₁ * D₀ - 2 * q₁)) * ε ^ 2| ≤ 5 * S ^ 2 * ε ^ 2 * D₀ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε),
      show 5 * S ^ 2 * ε ^ 2 * D₀ = (5 * S ^ 2 * D₀) * ε ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hbase (sq_nonneg ε)
  have ht2 : |(d - (1 + ε * w₁)) * L_eps| ≤ 24 * S ^ 2 * ε ^ 2 * D₀ := by
    rw [abs_mul, show 24 * S ^ 2 * ε ^ 2 * D₀ = (12 * S ^ 2 * ε ^ 2) * (2 * D₀) by ring]
    exact mul_le_mul hd_err hL (abs_nonneg _) (by positivity)
  have hnum : |((R_T * D₀ - q₂) - w₁ * (w₁ * D₀ - 2 * q₁)) * ε ^ 2 - (d - (1 + ε * w₁)) * L_eps| ≤
      29 * S ^ 2 * ε ^ 2 * D₀ := (abs_sub _ _).trans (by linarith [ht1, ht2])
  rw [show 58 * S ^ 2 * ε ^ 2 * D₀ = 2 * (29 * S ^ 2 * ε ^ 2 * D₀) by ring]
  exact mul_le_mul hd_inv hnum (abs_nonneg _) (by positivity)

private theorem sum_weight_sq_mul_sq_le (α β γ : ℝ) (v : EllipsoidAmbient) :
    ∑ k : Fin 3, eW α β γ k ^ 2 * v k ^ 2 ≤
      (|α| + |β| + |γ| + 1) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
  calc ∑ k : Fin 3, eW α β γ k ^ 2 * v k ^ 2
      ≤ ∑ k : Fin 3, (|α| + |β| + |γ| + 1) ^ 2 * v k ^ 2 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (weight_le_rateSum α β γ k).2 (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Fin.sum_univ_three, add_assoc]

private theorem ellipsoid_dirichlet_quad_bound (α β γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hlt : ε < (4 * (|α| + |β| + |γ| + 1))⁻¹) (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε)
    (hC : 0 < 1 + γ * ε) (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯) :
    |closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)
        (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC f) -
      (D0 f f + ε * ellipsoidDirPert α β γ f f)| ≤
      58 * (|α| + |β| + |γ| + 1) ^ 2 * ε ^ 2 * D0 f f := by
  let S : ℝ := |α| + |β| + |γ| + 1
  have hS_pos : 0 < S := by positivity
  have hq : S * ε ≤ 1 / 4 := rate_mul_le_quarter hlt
  rw [closedDirichletBilinForm_ellipsoid_pull hA hB hC, closedDirichletBilinForm_apply,
    ellipsoidDirPert_apply]
  let Aε := 1 + α * ε
  let Bε := 1 + β * ε
  let Cε := 1 + γ * ε
  let K_eps (u : UnitSphereTwo) : ℝ := (ellipsoidDensity Aε Bε Cε u)⁻¹ *
    (((Aε ^ 2 + Bε ^ 2 + Cε ^ 2) - ∑ k : Fin 3, eW Aε Bε Cε k ^ 2 * ιS u k ^ 2) *
      inner ℝ (ambGrad f u) (ambGrad f u) -
      inner ℝ (eS Aε Bε Cε (ambGrad f u)) (eS Aε Bε Cε (ambGrad f u)))
  let D_zero (u : UnitSphereTwo) : ℝ :=
    ⟪mgradient (𝓡 2) (f : UnitSphereTwo → ℝ) u, mgradient (𝓡 2) (f : UnitSphereTwo → ℝ) u⟫_ℝ
  have hD_cont : Continuous D_zero :=
    continuous_inner_mgradient (f.contMDiff.of_le (by simp)) (f.contMDiff.of_le (by simp))
  have hK_cont : Continuous K_eps := by
    have h1 : Continuous fun u : UnitSphereTwo ↦
        (Aε ^ 2 + Bε ^ 2 + Cε ^ 2) - ∑ k : Fin 3, eW Aε Bε Cε k ^ 2 * ιS u k ^ 2 :=
      continuous_const.sub (continuous_sum_three fun k ↦
        ((continuous_sphere_coord k).pow 2).const_mul _)
    have h2 : Continuous fun u : UnitSphereTwo ↦
        ∑ k : Fin 3, eW Aε Bε Cε k ^ 2 * ambGrad f u k ^ 2 :=
      continuous_sum_three fun k ↦ ((continuous_ambGrad_coord f k).pow 2).const_mul _
    refine (((continuous_ellipsoidDensity Aε Bε Cε).inv₀ fun u ↦
      (ellipsoidDensity_pos hA hB hC u).ne').mul ((h1.mul hD_cont).sub h2)).congr fun u ↦ ?_
    dsimp only [K_eps, D_zero, ambGrad, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply]
    rw [← inner_tangentSpace_sphere u, inner_ambient_eq_sum_three]
    simp only [ellipsoidScale_apply, Fin.sum_univ_three]
    ring
  refine abs_integral_sub_le_mul_integral hK_cont hD_cont
    (continuous_dirPertIntegrand α β γ f f) ε fun u ↦ ?_
  obtain ⟨hd_lo, hd_err⟩ := ellipsoidDensity_pert_lower_and_approx α β γ hε hlt u
  set ξ := ambGrad f u
  have hξ_sq : inner ℝ ξ ξ = D_zero u := (inner_tangentSpace_sphere u _ _).symm
  have hξ_sum : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = D_zero u := by
    rw [← hξ_sq, inner_ambient_eq_sum_three]
    ring
  set w₁ := massPertWeight α β γ u
  set R_T : ℝ := (α ^ 2 + β ^ 2 + γ ^ 2) - ∑ k : Fin 3, eW α β γ k ^ 2 * ιS u k ^ 2
  set q₁ : ℝ := ∑ k : Fin 3, eW α β γ k * (ξ k * ξ k)
  set q₂ : ℝ := ∑ k : Fin 3, eW α β γ k ^ 2 * ξ k ^ 2
  have hu := unitSphereTwo_coord_sq_sum u
  have hT_eq : ((Aε ^ 2 + Bε ^ 2 + Cε ^ 2) - ∑ k : Fin 3, eW Aε Bε Cε k ^ 2 * ιS u k ^ 2) =
      2 + 2 * w₁ * ε + R_T * ε ^ 2 := by
    dsimp only [Aε, Bε, Cε, w₁, massPertWeight, R_T]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
    linear_combination -hu
  have hSξ_eq : inner ℝ (eS Aε Bε Cε ξ) (eS Aε Bε Cε ξ) = D_zero u + 2 * q₁ * ε + q₂ * ε ^ 2 := by
    dsimp only [Aε, Bε, Cε, q₁, q₂]
    rw [inner_ambient_eq_sum_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ellipsoidScale_apply, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
    linear_combination hξ_sum
  have hw₁_abs : |w₁| ≤ S := by linarith [abs_pertWeight_le α β γ u, show S = _ from rfl]
  have hRT_abs : |R_T| ≤ S ^ 2 := by
    have hX_nn : 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 := by positivity
    have hX_le : α ^ 2 + β ^ 2 + γ ^ 2 ≤ S ^ 2 := by
      dsimp only [S]
      nlinarith [abs_nonneg α, abs_nonneg β, abs_nonneg γ, sq_abs α, sq_abs β, sq_abs γ]
    have hY_nn : 0 ≤ ∑ k : Fin 3, eW α β γ k ^ 2 * ιS u k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    have hY_le := sum_weight_sq_mul_sq_le α β γ (ιS u)
    rw [hu, mul_one] at hY_le
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hq₁_abs : |q₁| ≤ S * D_zero u :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun k ↦ S * ξ k ^ 2) fun k _ ↦ by
        rw [← sq, abs_mul, abs_of_nonneg (sq_nonneg (ξ k))]
        exact mul_le_mul_of_nonneg_right (weight_le_rateSum α β γ k).1 (sq_nonneg _)).trans_eq
        (by rw [← Finset.mul_sum, Fin.sum_univ_three, hξ_sum]))
  have hq₂_abs : |q₂| ≤ S ^ 2 * D_zero u := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
    have h1 := sum_weight_sq_mul_sq_le α β γ ξ
    rwa [hξ_sum] at h1
  dsimp only [K_eps, dirPertIntegrand]
  change |(ellipsoidDensity Aε Bε Cε u)⁻¹ * (_ * inner ℝ ξ ξ - _) -
    (D_zero u + ε * (w₁ * inner ℝ ξ ξ - 2 * q₁))| ≤ _
  rw [hT_eq, hξ_sq, hSξ_eq]
  exact dirichlet_rem_bound_aux hS_pos hε hq real_inner_self_nonneg hd_lo hd_err hw₁_abs
    hRT_abs hq₁_abs hq₂_abs

/-- Uniform `O(ε²)` quadratic remainder bounds for both pulled-back ellipsoid forms on `S²`. -/
theorem exists_ellipsoid_form_quad_bounds (α β γ : ℝ) :
    ∃ ε₁ > 0, ∃ C₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (∀ k : Fin 3, 0 < 1 + ellipsoidWeight α β γ k * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε)
        (f : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯),
        |closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)
            (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC f) -
          (closedMassBilinForm (𝓡 2) UnitSphereTwo f f + ε * ellipsoidMassPert α β γ f f)| ≤
          C₀ * ε ^ 2 * closedMassBilinForm (𝓡 2) UnitSphereTwo f f ∧
        |closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)
            (smoothEllipsoidPull hA hB hC f) (smoothEllipsoidPull hA hB hC f) -
          (closedDirichletBilinForm (𝓡 2) UnitSphereTwo f f + ε * ellipsoidDirPert α β γ f f)| ≤
          C₀ * ε ^ 2 * closedDirichletBilinForm (𝓡 2) UnitSphereTwo f f :=
  ⟨(4 * (|α| + |β| + |γ| + 1))⁻¹, by positivity, 58 * (|α| + |β| + |γ| + 1) ^ 2, by positivity,
    fun _ hε hlt ↦ ⟨fun k ↦ by linarith [pert_add_ge hε hlt (weight_le_rateSum α β γ k).1],
      fun hA hB hC f ↦ ⟨ellipsoid_mass_quad_bound α β γ hε hlt hA hB hC f,
        ellipsoid_dirichlet_quad_bound α β γ hε hlt hA hB hC f⟩⟩⟩
open MvPolynomial
/-- Smooth function on `UnitSphereTwo` obtained by restricting `P : MvPolynomial (Fin 3) ℝ`. -/
def smoothSpherePoly (P : MvPolynomial (Fin 3) ℝ) : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ :=
  ⟨sphereEval P, contMDiff_sphereEval P⟩

/-- Pointwise evaluation of `smoothSpherePoly`. -/
@[scoped simp] theorem smoothSpherePoly_apply (P : MvPolynomial (Fin 3) ℝ) (u : UnitSphereTwo) :
    smoothSpherePoly P u = sphereEval P u := (rfl)

private theorem integrable_eval_exp_neg_norm_sq (R : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : EllipsoidAmbient ↦ eval x R * Real.exp (-‖x‖ ^ 2)) volume :=
  (integrable_eval_mul_eval_mul_exp_neg_norm_sq R 1).congr (ae_of_all _ fun _ ↦ by simp)

private theorem integral_eval_pderiv_mul_exp_neg_norm_sq (R : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : EllipsoidAmbient, eval x (pderiv i R) * Real.exp (-‖x‖ ^ 2) =
      2 * ∫ x : EllipsoidAmbient, eval x (X i * R) * Real.exp (-‖x‖ ^ 2) := by
  let f : EllipsoidAmbient → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  let g : EllipsoidAmbient → ℝ := fun x ↦ eval x R
  let v : EllipsoidAmbient := EuclideanSpace.single i (1 : ℝ)
  have hf' (x : EllipsoidAmbient) : fderiv ℝ f x v = -2 * x i * Real.exp (-‖x‖ ^ 2) := by
    have hnsq : HasFDerivAt (fun y : EllipsoidAmbient ↦ -‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg
    rw [hnsq.exp.fderiv]
    simp only [v, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    ring
  have hg_diff : ContDiff ℝ 1 g := (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap R).contDiff
  have hf_diff : ContDiff ℝ 1 f := ((contDiff_norm_sq ℝ (n := 1)).neg).exp
  have h1 : (fun x : EllipsoidAmbient ↦ MvPolynomial.eval x (pderiv i R) * Real.exp (-‖x‖ ^ 2)) =
      fun x : EllipsoidAmbient ↦ f x * fderiv ℝ g x v := funext fun x ↦ by
    dsimp only [f, g]
    rw [fderiv_eval_euclidean_single R x i, mul_comm]
  have h2 : (fun x : EllipsoidAmbient ↦ fderiv ℝ f x v * g x) = fun x : EllipsoidAmbient ↦
      (-2 : ℝ) * (MvPolynomial.eval x (X i * R) * Real.exp (-‖x‖ ^ 2)) := funext fun x ↦ by
      dsimp only [g]
      rw [hf' x, map_mul, eval_X]
      ring
  rw [h1, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((integrable_eval_exp_neg_norm_sq (X i * R)).const_mul (-2)).congr
      (ae_of_all _ (congrFun h2.symm)))
    ((integrable_eval_exp_neg_norm_sq (pderiv i R)).congr (ae_of_all _ (congrFun h1)))
    ((integrable_eval_exp_neg_norm_sq R).congr (ae_of_all _ fun _ ↦ mul_comm _ _))
    (fun x _ ↦ hf_diff.differentiable one_ne_zero x)
    (fun x _ ↦ hg_diff.differentiable one_ne_zero x), h2, integral_const_mul]
  ring

private theorem integral_sphereEval_eq_of_gauss_eq {d : ℕ} {R₁ R₂ : MvPolynomial (Fin 3) ℝ}
    (hR₁ : R₁.IsHomogeneous d) (hR₂ : R₂.IsHomogeneous (d + 2)) {c : ℝ}
    (hgauss : ∫ x : EllipsoidAmbient, eval x R₁ * Real.exp (-‖x‖ ^ 2) =
      c * ∫ x : EllipsoidAmbient, eval x R₂ * Real.exp (-‖x‖ ^ 2)) :
    ∫ u : UnitSphereTwo, sphereEval R₁ u ∂unifS =
      c * ((3 + (d : ℝ)) / 2) * ∫ u : UnitSphereTwo, sphereEval R₂ u ∂unifS := by
  have hp1 := integral_eval_mul_eval_mul_exp_neg_norm_sq hR₁ (isHomogeneous_one (Fin 3) ℝ)
  have hp2 := integral_eval_mul_eval_mul_exp_neg_norm_sq hR₂ (isHomogeneous_one (Fin 3) ℝ)
  simp only [map_one, mul_one, one_apply, Fintype.card_fin, Nat.cast_ofNat,
    Nat.cast_zero, add_zero] at hp1 hp2
  let S_meas := (volume : Measure EllipsoidAmbient).toSphere
  have hS_pos : 0 < (S_meas Set.univ).toReal := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)
  have htoUnif (R : MvPolynomial (Fin 3) ℝ) : ∫ u : UnitSphereTwo, sphereEval R u ∂S_meas =
      (S_meas Set.univ).toReal * ∫ u : UnitSphereTwo, sphereEval R u ∂unifS := by
    rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
  have hpos_arg : 0 < (3 + (d : ℝ)) / 2 := by positivity
  have hGamma_pos : 0 < Real.Gamma ((3 + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos hpos_arg
  rw [htoUnif R₁] at hp1
  rw [htoUnif R₂, Nat.cast_add, Nat.cast_ofNat,
    show ((3 : ℝ) + ((d : ℝ) + 2)) / 2 = (3 + (d : ℝ)) / 2 + 1 by ring,
    Real.Gamma_add_one hpos_arg.ne'] at hp2
  rw [hp1, hp2] at hgauss
  have hK : 0 < 1 / 2 * Real.Gamma ((3 + (d : ℝ)) / 2) * (S_meas Set.univ).toReal := by positivity
  exact mul_left_cancel₀ hK.ne' (by linarith [hgauss])

private theorem integral_sphereEval_laplacian_eq {d : ℕ} {F : MvPolynomial (Fin 3) ℝ}
    (hF : F.IsHomogeneous (d + 2)) :
    ∫ u : UnitSphereTwo, sphereEval (laplacian F) u ∂unifS =
      ((d : ℝ) + 2) * ((d : ℝ) + 3) * ∫ u : UnitSphereTwo, sphereEval F u ∂unifS := by
  have hΔF : (laplacian F).IsHomogeneous d := by simpa only [Nat.add_sub_cancel] using hF.laplacian
  have hgauss : ∫ x : EllipsoidAmbient, eval x (laplacian F) * Real.exp (-‖x‖ ^ 2) =
      (2 * ((d + 2 : ℕ) : ℝ)) * ∫ x : EllipsoidAmbient, eval x F * Real.exp (-‖x‖ ^ 2) := by
    rw [show (fun x : EllipsoidAmbient ↦ eval x (laplacian F) * Real.exp (-‖x‖ ^ 2)) =
        fun x : EllipsoidAmbient ↦ ∑ i : Fin 3, eval x (pderiv i (pderiv i F)) *
          Real.exp (-‖x‖ ^ 2) from funext fun x ↦ by rw [laplacian_apply, map_sum, Finset.sum_mul],
      integral_finsetSum _ fun i _ ↦ integrable_eval_exp_neg_norm_sq _]
    simp_rw [integral_eval_pderiv_mul_exp_neg_norm_sq, ← Finset.mul_sum,
      ← integral_finsetSum _ fun i _ ↦ integrable_eval_exp_neg_norm_sq _]
    rw [show (fun x : EllipsoidAmbient ↦ ∑ i : Fin 3,
          eval x (X i * pderiv i F) * Real.exp (-‖x‖ ^ 2)) =
        fun x : EllipsoidAmbient ↦ ((d + 2 : ℕ) : ℝ) * (eval x F * Real.exp (-‖x‖ ^ 2)) from
      funext fun x ↦ by
        rw [← Finset.sum_mul, ← map_sum, hF.sum_X_mul_pderiv, nsmul_eq_mul, map_mul, map_natCast,
          mul_assoc],
      integral_const_mul, mul_assoc]
  have hsph := integral_sphereEval_eq_of_gauss_eq hΔF hF hgauss
  push_cast at hsph
  linear_combination hsph

private def spherePolyIntegral : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  (ContinuousMap.integralPositiveLinearMap unifS).toLinearMap.comp
    (sphereEval (σ := Fin 3)).toLinearMap

private theorem spherePolyIntegral_apply (R : MvPolynomial (Fin 3) ℝ) :
    spherePolyIntegral R = ∫ u : UnitSphereTwo, sphereEval R u ∂unifS :=
  ContinuousMap.integralPositiveLinearMap_apply _ (sphereEval R)

private theorem spherePolyIntegral_grad_dot {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) :
    spherePolyIntegral (∑ i : Fin 3, pderiv i P * pderiv i Q) =
      (l : ℝ) * (2 * (l : ℝ) + 1) * spherePolyIntegral (P * Q) := by
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  obtain ⟨hQhom, hQΔ⟩ := mem_harmonicSubmodule_iff.mp hQ
  rcases l with _ | m
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hPhom
    rw [hPhom]
    simp
  · have hPQ : (P * Q).IsHomogeneous (2 * m + 2) := by
      simpa only [show (m + 1) + (m + 1) = 2 * m + 2 by omega] using hPhom.mul hQhom
    have hsph := integral_sphereEval_laplacian_eq hPQ
    have hΔ : laplacian (P * Q) = (2 : ℝ) • ∑ i : Fin 3, pderiv i P * pderiv i Q := by
      rw [laplacian_mul, hPΔ, hQΔ, Algebra.smul_def, algebraMap_eq]
      simp only [map_ofNat]
      ring
    rw [← spherePolyIntegral_apply, ← spherePolyIntegral_apply, hΔ, map_smul, smul_eq_mul] at hsph
    push_cast at hsph ⊢
    linear_combination (1 / 2 : ℝ) * hsph

private theorem spherePolyIntegral_pderiv_X_mul {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hPhom : P.IsHomogeneous l) (hQhom : Q.IsHomogeneous l) (k : Fin 3) :
    spherePolyIntegral (pderiv k (X k * (P * Q))) =
      (2 * (l : ℝ) + 3) * spherePolyIntegral (X k ^ 2 * (P * Q)) := by
  have hR₁ : (pderiv k (X k * (P * Q))).IsHomogeneous (2 * l) := by
    have h1 : (X k * (P * Q)).IsHomogeneous (2 * l + 1) := by
      simpa only [show 1 + (l + l) = 2 * l + 1 by omega] using
        (isHomogeneous_X ℝ k).mul (hPhom.mul hQhom)
    simpa only [Nat.add_sub_cancel] using h1.pderiv
  have hR₂ : (X k ^ 2 * (P * Q)).IsHomogeneous (2 * l + 2) := by
    simpa only [one_mul, show 2 + (l + l) = 2 * l + 2 by omega] using
      ((isHomogeneous_X ℝ k).pow 2).mul (hPhom.mul hQhom)
  have hgauss : ∫ x : EllipsoidAmbient, eval x (pderiv k (X k * (P * Q))) * Real.exp (-‖x‖ ^ 2) =
      2 * ∫ x : EllipsoidAmbient, eval x (X k ^ 2 * (P * Q)) * Real.exp (-‖x‖ ^ 2) := by
    rw [integral_eval_pderiv_mul_exp_neg_norm_sq]
    exact congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp only [map_mul, map_pow]
      ring))
  have hsph := integral_sphereEval_eq_of_gauss_eq hR₁ hR₂ hgauss
  rw [← spherePolyIntegral_apply, ← spherePolyIntegral_apply] at hsph
  push_cast at hsph
  linear_combination hsph

private theorem spherePolyIntegral_coord_sq_grad {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) (k : Fin 3) :
    spherePolyIntegral (X k ^ 2 * (∑ i : Fin 3, pderiv i P * pderiv i Q) +
        (2 : ℝ) • (X k * (pderiv k P * Q + P * pderiv k Q)) + P * Q) =
      ((l : ℝ) + 1) * (2 * (l : ℝ) + 3) * spherePolyIntegral (X k ^ 2 * (P * Q)) := by
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  obtain ⟨hQhom, hQΔ⟩ := mem_harmonicSubmodule_iff.mp hQ
  have hF : (X k ^ 2 * (P * Q)).IsHomogeneous (2 * l + 2) := by
    simpa only [one_mul, show 2 + (l + l) = 2 * l + 2 by omega] using
      ((isHomogeneous_X ℝ k).pow 2).mul (hPhom.mul hQhom)
  have hpderiv_Xk_sq (i : Fin 3) :
      pderiv i (X k ^ 2 : MvPolynomial (Fin 3) ℝ) = if i = k then X k + X k else 0 := by
    rw [sq, pderiv_mul, pderiv_X]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik]
  have hΔ_Xk_sq : laplacian (X k ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 := by
    rw [laplacian_apply]
    simp_rw [hpderiv_Xk_sq]
    simp only [Finset.mem_univ, apply_ite (pderiv _), map_zero, map_add, Finset.sum_ite_eq',
      ↓reduceIte, pderiv_X_self]
    ring
  have hΔF : laplacian (X k ^ 2 * (P * Q)) =
      (2 : ℝ) • (X k ^ 2 * (∑ i : Fin 3, pderiv i P * pderiv i Q) +
        (2 : ℝ) • (X k * (pderiv k P * Q + P * pderiv k Q)) + P * Q) := by
    rw [laplacian_mul, hΔ_Xk_sq, laplacian_mul P Q, hPΔ, hQΔ, Algebra.smul_def, Algebra.smul_def,
      algebraMap_eq]
    simp_rw [hpderiv_Xk_sq]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pderiv_mul,
      map_ofNat]
    ring
  have hsph := integral_sphereEval_laplacian_eq hF
  rw [← spherePolyIntegral_apply, ← spherePolyIntegral_apply, hΔF, map_smul, smul_eq_mul] at hsph
  push_cast at hsph
  linear_combination (1 / 2 : ℝ) * hsph

private theorem euler_sphereEval_sum {l : ℕ} {R : MvPolynomial (Fin 3) ℝ} (hR : R.IsHomogeneous l)
    (u : UnitSphereTwo) :
    ∑ i : Fin 3, ιS u i * sphereEval (pderiv i R) u = (l : ℝ) * sphereEval R u := by
  have heu := congrArg (fun F ↦ sphereEval F u) hR.sum_X_mul_pderiv
  rw [sphereEval_apply, sphereEval_apply] at heu
  simp only [map_sum, map_mul, nsmul_eq_mul, map_natCast, eval_X, ← sphereEval_apply] at heu
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using heu

private theorem ambGrad_smoothSpherePoly_coord {l : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hPhom : P.IsHomogeneous l) (u : UnitSphereTwo) (k : Fin 3) :
    ambGrad (smoothSpherePoly P) u k =
      sphereEval (pderiv k P) u - (l : ℝ) * ιS u k * sphereEval P u := by
  change (EuclideanSpace.proj k)
    (mvfderiv (𝓡 2) ιS u (mgradient (𝓡 2) (smoothSpherePoly P : UnitSphereTwo → ℝ) u)) = _
  rw [show (smoothSpherePoly P : UnitSphereTwo → ℝ) = fun q ↦ sphereEval P q from rfl,
    mgradient_sphereEval (d := 2) P u, map_sum, map_sum]
  have hterm (i : Fin 3) :
      (EuclideanSpace.proj k) (mvfderiv (𝓡 2) ιS u (sphereEval (pderiv i P) u •
          mgradient (𝓡 2) (fun q : UnitSphereTwo ↦ ιS q i) u)) =
        sphereEval (pderiv i P) u * ((if i = k then (1 : ℝ) else 0) - ιS u i * ιS u k) := by
    rw [map_smul, map_smul, smul_eq_mul]
    congr 1
    change ambGrad (fun q : UnitSphereTwo ↦ ιS q i) u k = _
    rw [mvfderiv_coe_mgradient_apply_coord]
    refine (inner_mgradient_coord_sphere (d := 2) k i u).trans ?_
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik, mul_comm]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin 3, sphereEval (pderiv i P) u * (if i = k then (1 : ℝ) else 0) =
      sphereEval (pderiv k P) u := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ i : Fin 3, sphereEval (pderiv i P) u * (ιS u i * ιS u k) =
      ιS u k * ∑ i : Fin 3, ιS u i * sphereEval (pderiv i P) u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, euler_sphereEval_sum hPhom u]
  ring

/-- Harmonic polynomial Rayleigh perturbation formula on `S²`. -/
theorem ellipsoidRayleighPert_sphereEval (α β γ : ℝ) {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) :
    ellipsoidDirPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q) -
        (l : ℝ) * ((l : ℝ) + 1) *
          ellipsoidMassPert α β γ (smoothSpherePoly P) (smoothSpherePoly Q) =
      riemannianTotalVolume (𝓡 2) UnitSphereTwo *
        ∑ k : Fin 3, ellipsoidWeight α β γ k * ∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * (u : EllipsoidAmbient) k ^ 2 *
              sphereEval P u * sphereEval Q u -
            (2 * (l : ℝ) + 1) * sphereEval P u * sphereEval Q u -
            2 * sphereEval (pderiv k P) u * sphereEval (pderiv k Q) u)
          ∂uniformSphereMeasure EllipsoidAmbient := by
  obtain ⟨hPhom, _⟩ := mem_harmonicSubmodule_iff.mp hP
  obtain ⟨hQhom, _⟩ := mem_harmonicSubmodule_iff.mp hQ
  have hX_app (j : Fin 3) (u : UnitSphereTwo) : sphereEval (X j) u = ιS u j := by
    simp [sphereEval_apply]
  let A_P : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, pderiv i P * pderiv i Q
  let B_P (k : Fin 3) : MvPolynomial (Fin 3) ℝ := pderiv k (X k * (P * Q))
  let U2_P (k : Fin 3) : MvPolynomial (Fin 3) ℝ := X k ^ 2 * (P * Q)
  let D_P (k : Fin 3) := X k ^ 2 * A_P + (2 : ℝ) • (X k * (pderiv k P * Q + P * pderiv k Q)) + P * Q
  let G_P (k : Fin 3) : MvPolynomial (Fin 3) ℝ :=
    A_P - D_P k + (2 * (l : ℝ) + 2) • B_P k + (l : ℝ) • U2_P k -
      (2 * (l : ℝ) ^ 2 + 3 * (l : ℝ) + 1) • (P * Q) - (2 : ℝ) • (pderiv k P * pderiv k Q)
  let H_P (k : Fin 3) := (2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) • U2_P k -
    (2 * (l : ℝ) + 1) • (P * Q) - (2 : ℝ) • (pderiv k P * pderiv k Q)
  have hBP (k : Fin 3) : B_P k = X k * (pderiv k P * Q + P * pderiv k Q) + P * Q := by
    simp only [B_P, pderiv_mul, pderiv_X_self]
    ring
  have hint_D : Integrable (dirPertIntegrand α β γ (smoothSpherePoly P) (smoothSpherePoly Q))
      unifS := (continuous_dirPertIntegrand α β γ _ _).integrable_of_compactSpace
  have hint_M : Integrable (fun u : UnitSphereTwo ↦
      massPertWeight α β γ u * smoothSpherePoly P u * smoothSpherePoly Q u) unifS :=
    (((continuous_massPertWeight α β γ).mul (map_continuous _)).mul
      (map_continuous _)).integrable_of_compactSpace
  rw [ellipsoidDirPert_apply, ellipsoidMassPert_apply,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (d := 2),
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (d := 2)]
  simp only [smul_eq_mul]
  change riemannianTotalVolume (𝓡 2) UnitSphereTwo *
      (∫ u, dirPertIntegrand α β γ (smoothSpherePoly P) (smoothSpherePoly Q) u ∂unifS) -
    (l : ℝ) * ((l : ℝ) + 1) * (riemannianTotalVolume (𝓡 2) UnitSphereTwo *
      ∫ u, massPertWeight α β γ u * smoothSpherePoly P u * smoothSpherePoly Q u ∂unifS) = _
  refine Eq.trans (b := riemannianTotalVolume (𝓡 2) UnitSphereTwo *
      spherePolyIntegral (∑ k : Fin 3, eW α β γ k • G_P k)) ?_ ?_
  · rw [show (l : ℝ) * ((l : ℝ) + 1) * (riemannianTotalVolume (𝓡 2) UnitSphereTwo *
          ∫ u, massPertWeight α β γ u * smoothSpherePoly P u * smoothSpherePoly Q u ∂unifS) =
        riemannianTotalVolume (𝓡 2) UnitSphereTwo * ∫ u, (l : ℝ) * ((l : ℝ) + 1) *
          (massPertWeight α β γ u * smoothSpherePoly P u * smoothSpherePoly Q u) ∂unifS by
      rw [integral_const_mul]
      ring, ← mul_sub, ← integral_sub hint_D (hint_M.const_mul _), spherePolyIntegral_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hinner : inner ℝ (ambGrad (smoothSpherePoly P) u) (ambGrad (smoothSpherePoly Q) u) =
        sphereEval A_P u - (l : ℝ) ^ 2 * sphereEval P u * sphereEval Q u := by
      have h1 := (inner_tangentSpace_sphere u _ _).symm.trans
        (inner_mgradient_sphereEval (d := 2) P Q u)
      rw [euler_sphereEval_sum hPhom u, euler_sphereEval_sum hQhom u] at h1
      exact h1.trans (by
        simp only [A_P, map_sum, map_mul, sum_apply, mul_apply]
        ring)
    dsimp only [dirPertIntegrand, massPertWeight]
    rw [hinner, smoothSpherePoly_apply, smoothSpherePoly_apply]
    simp only [ambGrad_smoothSpherePoly_coord hPhom u, ambGrad_smoothSpherePoly_coord hQhom u,
      G_P, D_P, hBP, U2_P, map_sum, map_sub, map_add, map_smul, map_mul, map_pow,
      sum_apply, sub_apply, add_apply,
      smul_apply, mul_apply, pow_apply, smul_eq_mul,
      hX_app]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
    ring
  · rw [map_sum]
    refine congrArg (riemannianTotalVolume (𝓡 2) UnitSphereTwo * ·)
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, smul_eq_mul]
    congr 1
    rw [show ∫ u : UnitSphereTwo,
        ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * ιS u k ^ 2 * sphereEval P u * sphereEval Q u -
          (2 * (l : ℝ) + 1) * sphereEval P u * sphereEval Q u -
          2 * sphereEval (pderiv k P) u * sphereEval (pderiv k Q) u) ∂unifS =
        spherePolyIntegral (H_P k) by
      rw [spherePolyIntegral_apply]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp only [H_P, U2_P, map_sub, map_smul, map_mul, map_pow, sub_apply,
          smul_apply, mul_apply, pow_apply, smul_eq_mul,
          hX_app]
        ring)]
    simp only [G_P, H_P, map_sub, map_add, map_smul, smul_eq_mul]
    rw [spherePolyIntegral_grad_dot hP hQ, spherePolyIntegral_pderiv_X_mul hPhom hQhom k,
      spherePolyIntegral_coord_sq_grad hP hQ k]
    ring

/-- Closed ground producer evaluating `ellipsoidDensity 1 1 1` at the first basis pole of `S²`. -/
def ellipsoidDensityOne : ℝ := ellipsoidDensity 1 1 1 ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Closed ground producer evaluating `smoothSpherePoly` on the constant polynomial `1`. -/
def smoothSphereOne : C^∞⟮𝓡 2, UnitSphereTwo; ℝ⟯ := smoothSpherePoly 1

/-- Closed ground producer pulling `smoothSphereOne` to `Ellipsoid one_pos one_pos one_pos`. -/
def ellipsoidPullOne : C^∞⟮𝓡 2, Ellipsoid one_pos one_pos one_pos; ℝ⟯ :=
  smoothEllipsoidPull one_pos one_pos one_pos smoothSphereOne

/-- Closed ground producer evaluating `ellipsoidMassPert 1 1 1` on `smoothSphereOne`. -/
def massPertOne : ℝ := ellipsoidMassPert 1 1 1 smoothSphereOne smoothSphereOne

/-- Closed ground producer evaluating `ellipsoidDirPert 1 1 1` on `smoothSphereOne`. -/
def dirPertOne : ℝ := ellipsoidDirPert 1 1 1 smoothSphereOne smoothSphereOne

/-- Concrete evaluation of the ground producers at `(A, B, C) = (1, 1, 1)` and `P = 1`. -/
theorem ground_producers_self (p : Ellipsoid one_pos one_pos one_pos) :
    ellipsoidDensityOne = 1 ∧ ellipsoidPullOne p = 1 ∧
      massPertOne + dirPertOne = 2 * riemannianTotalVolume (𝓡 2) UnitSphereTwo := by
  have hconst : (smoothSpherePoly 1 : UnitSphereTwo → ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ by rw [smoothSpherePoly_apply, map_one, one_apply]
  have hm : massPertOne = 2 * riemannianTotalVolume (𝓡 2) UnitSphereTwo := by
    rw [massPertOne, smoothSphereOne, ellipsoidMassPert_apply, integral_congr_ae (ae_of_all _
      fun u ↦ show ((1 + 1 + 1) - ∑ k : Fin 3, eW 1 1 1 k * ιS u k ^ 2) *
        smoothSpherePoly 1 u * smoothSpherePoly 1 u = 2 by
      rw [smoothSpherePoly_apply, map_one, one_apply, Fin.sum_univ_three,
        ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
      linarith [unitSphereTwo_coord_sq_sum u]), integral_const, smul_eq_mul,
      ← riemannianTotalVolume_def, mul_comm]
  have hd : dirPertOne = 0 :=
    (integral_congr_ae (ae_of_all volS fun u ↦ show
      dirPertIntegrand 1 1 1 (smoothSpherePoly 1) (smoothSpherePoly 1) u = (0 : ℝ) by
      dsimp only [dirPertIntegrand, ambGrad]
      rw [hconst, mgradient_const, Pi.zero_apply, map_zero, inner_zero_right]
      simp)).trans (integral_zero UnitSphereTwo ℝ)
  exact ⟨ellipsoidDensity_one _, congrFun hconst p.ofWithMetric, by rw [hm, hd, add_zero]⟩
end TauCeti.Manifold
