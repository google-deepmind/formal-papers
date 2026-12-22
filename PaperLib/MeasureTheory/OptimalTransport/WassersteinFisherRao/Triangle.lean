module

public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Gluing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Geodesic Sphere, Radon–Nikodym Pushforward Bound, and WFR Triangle Inequality

Establishes the intrinsic geodesic sphere structure, the Radon–Nikodym geometric-mean pushforward
inequality, and the triangle inequality for `MeasureTheory.wfrDist`:

1. **Intrinsic geodesic unit sphere `Metric.GeodesicSphere E`**: `MetricSpace`, `CompactSpace`,
   `SecondCountableTopology`, and `BorelSpace` structure on `Metric.sphere (0 : E) 1` equipped
   with `Metric.sphericalDist` (`Real.arccos ⟪u, v⟫`), plus the spherical WFR identity at
   `δ = 1 / 2`.
2. **Radon–Nikodym pushforward Cauchy–Schwarz inequality (`lintegral_sqrt_rnDeriv_mul_le_map`)**:
   pushing forward two dominated finite measures along a measurable map does not decrease the
   geometric-mean Radon–Nikodym pairing against any nonnegative measurable weight.
3. **Triangle inequality (`wfrDist_triangle`)**: proved on standard Borel second-countable
   pseudometric spaces via gluing (`TauCeti.Measure.exists_glue_of_standardBorel_right`),
   `lintegral_sqrt_rnDeriv_mul_le_map` on `{wfrKernel > 0}`, diagonal routing of singular and
   nonpositive-kernel mass, `wfrConeDist_triangle`, and $L^2$ Minkowski's inequality.

## Main declarations

- `Metric.GeodesicSphere`, `Metric.GeodesicSphere.instMetricSpace`,
  `Metric.GeodesicSphere.toSphereHomeomorph`, `MeasureTheory.wfrFunctional_half_geodesicSphere`.
- `MeasureTheory.lintegral_sqrt_rnDeriv_mul_le_map`: Radon–Nikodym pushforward Cauchy–Schwarz
  inequality for geometric means of Radon–Nikodym derivatives.
- `MeasureTheory.wfrDist_triangle`: triangle inequality for `wfrDist` on standard Borel spaces.

## References

* Emmanuel Hartman, Martin Bauer, Eric Klassen, *Square Root Normal Fields for Lipschitz
  surfaces and the Wasserstein Fisher Rao metric*, arXiv:2301.00284 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Intrinsic Geodesic Unit Sphere `Metric.GeodesicSphere` -/

namespace Metric

/-- The unit sphere `Metric.sphere (0 : E) 1` in a real inner product space `E`, equipped with
its intrinsic geodesic distance `Metric.sphericalDist u v = Real.arccos ⟪(u : E), (v : E)⟫`. -/
@[ext]
structure GeodesicSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The underlying point on `Metric.sphere (0 : E) 1`. -/
  val : Metric.sphere (0 : E) 1

namespace GeodesicSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intrinsic geodesic `MetricSpace` structure on `Metric.GeodesicSphere E`. -/
instance instMetricSpace : MetricSpace (GeodesicSphere E) where
  dist x y := Metric.sphericalDist x.val y.val
  dist_self x := Metric.sphericalDist_self x.val
  dist_comm x y := Metric.sphericalDist_comm x.val y.val
  dist_triangle x y z := Metric.sphericalDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := GeodesicSphere.ext ((Metric.sphericalDist_eq_zero_iff _ _).1 h)

/-- Definitional formula for geodesic distance on `Metric.GeodesicSphere E`. -/
theorem dist_eq (x y : GeodesicSphere E) : dist x y = Metric.sphericalDist x.val y.val := rfl

/-- Cosine of the geodesic distance equals the inner product of the underlying unit vectors. -/
@[simp, grind =]
theorem cos_dist (x y : GeodesicSphere E) : Real.cos (dist x y) = ⟪(x.val : E), (y.val : E)⟫ :=
  Metric.cos_sphericalDist x.val y.val

/-- Geodesic distance on `Metric.GeodesicSphere E` is bounded above by `π`. -/
theorem dist_le_pi (x y : GeodesicSphere E) : dist x y ≤ Real.pi :=
  Metric.sphericalDist_le_pi x.val y.val

/-- Chordal-to-geodesic half-angle formula
`‖(x.val : E) - (y.val : E)‖ = 2 * Real.sin (dist x y / 2)`. -/
theorem norm_sub_eq_two_mul_sin_half_dist (x y : GeodesicSphere E) :
    ‖(x.val : E) - (y.val : E)‖ = 2 * Real.sin (dist x y / 2) := by
  have hsin0 : 0 ≤ Real.sin (dist x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg dist_nonneg zero_le_two)
      ((div_le_div_of_nonneg_right (dist_le_pi x y) zero_le_two).trans (by linarith [Real.pi_pos]))
  have hsq : ‖(x.val : E) - (y.val : E)‖ ^ 2 = (2 * Real.sin (dist x y / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x.val, norm_eq_of_mem_sphere y.val, ← cos_dist]
    have hcos := Real.cos_two_mul' (dist x y / 2)
    rw [show 2 * (dist x y / 2) = dist x y by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (dist x y / 2)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

/-- Ambient chordal distance is bounded above by intrinsic geodesic distance. -/
theorem norm_sub_le_dist (x y : GeodesicSphere E) : ‖(x.val : E) - (y.val : E)‖ ≤ dist x y := by
  rw [norm_sub_eq_two_mul_sin_half_dist]
  linarith [Real.sin_le (div_nonneg (dist_nonneg (x := x) (y := y)) zero_le_two)]

/-- Intrinsic geodesic distance is bounded above by `(π / 2)` times ambient chordal distance. -/
theorem dist_le_pi_div_two_mul_norm_sub (x y : GeodesicSphere E) :
    dist x y ≤ (Real.pi / 2) * ‖(x.val : E) - (y.val : E)‖ := by
  have hsin := Real.mul_le_sin (div_nonneg dist_nonneg zero_le_two)
    (div_le_div_of_nonneg_right (dist_le_pi x y) zero_le_two)
  rw [norm_sub_eq_two_mul_sin_half_dist]
  calc dist x y = (Real.pi / 2) * (2 * (2 / Real.pi * (dist x y / 2))) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * (2 * Real.sin (dist x y / 2)) := by gcongr

variable (E) in
/-- Bi-Lipschitz homeomorphism between `Metric.GeodesicSphere E` and `Metric.sphere (0 : E) 1`. -/
def toSphereHomeomorph : GeodesicSphere E ≃ₜ Metric.sphere (0 : E) 1 where
  toFun := GeodesicSphere.val
  invFun := GeodesicSphere.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
        norm_sub_le_dist x y).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.pi / 2)) fun x y ↦ by
      rw [Real.coe_toNNReal _ (by positivity [Real.pi_pos]), Subtype.dist_eq, dist_eq_norm]
      exact dist_le_pi_div_two_mul_norm_sub ⟨x⟩ ⟨y⟩).continuous

/-- Evaluation of `Metric.GeodesicSphere.toSphereHomeomorph`. -/
@[simp, grind =]
theorem toSphereHomeomorph_apply (x : GeodesicSphere E) : toSphereHomeomorph E x = x.val := rfl

/-- Evaluation of `(Metric.GeodesicSphere.toSphereHomeomorph E).symm`. -/
@[simp, grind =]
theorem toSphereHomeomorph_symm_apply (u : Metric.sphere (0 : E) 1) :
    (toSphereHomeomorph E).symm u = ⟨u⟩ := rfl

/-- The ambient embedding `u ↦ (u.val : E)` is continuous on `Metric.GeodesicSphere E`. -/
theorem continuous_coe_val : Continuous fun u : GeodesicSphere E ↦ (u.val : E) := by
  simpa only [Function.comp_def, toSphereHomeomorph_apply] using
    continuous_subtypeVal.comp (toSphereHomeomorph E).continuous

/-- `Metric.GeodesicSphere E` is compact whenever `E` is finite-dimensional. -/
instance instCompactSpace [FiniteDimensional ℝ E] : CompactSpace (GeodesicSphere E) :=
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  (toSphereHomeomorph E).symm.compactSpace

/-- `Metric.GeodesicSphere E` is second-countable whenever `E` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (GeodesicSphere E) :=
  (toSphereHomeomorph E).isInducing.secondCountableTopology

/-- Borel measurable space on `Metric.GeodesicSphere E`. -/
instance instMeasurableSpace : MeasurableSpace (GeodesicSphere E) := borel (GeodesicSphere E)

/-- `Metric.GeodesicSphere E` is a Borel space. -/
instance instBorelSpace : BorelSpace (GeodesicSphere E) := ⟨rfl⟩

end GeodesicSphere

end Metric

namespace MeasureTheory

/-- **Spherical WFR identity on `Metric.GeodesicSphere E`**: at `δ = 1 / 2`, the WFR functional
equals the ambient squared-norm integral for any finite dominating measure `γ`. -/
theorem wfrFunctional_half_geodesicSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E]
    {γ₀ γ₁ γ : Measure (Metric.GeodesicSphere E × Metric.GeodesicSphere E)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h₀ : γ₀ ≪ γ) (h₁ : γ₁ ≪ γ) :
    wfrFunctional (1 / 2) γ₀ γ₁ =
      ∫ z, ‖Real.sqrt (γ₀.rnDeriv γ z).toReal • (z.1.val : E) -
        Real.sqrt (γ₁.rnDeriv γ z).toReal • (z.2.val : E)‖ ^ 2 ∂γ :=
  wfrFunctional_half_eq_integral_norm_sq (fun u : Metric.GeodesicSphere E ↦ (u.val : E))
    (fun u ↦ norm_eq_of_mem_sphere u.val)
    (fun u v ↦ by rw [min_eq_left (Metric.GeodesicSphere.dist_le_pi u v),
      Metric.GeodesicSphere.cos_dist]) h₀ h₁

/-! ### 2. Pushforward Inequality and Triangle Inequality (`wfrDist_triangle`) -/

section Triangle

private lemma l2_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, g x ^ 2 ∂μ; set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [show ∀ x, (t * f x - g x) ^ 2 = (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2
      from fun _ ↦ by ring] at h0
    have hs1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul _).sub (hfg.const_mul _)
    rwa [integral_add hs1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h0
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hne
      have h := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by
        field_simp [hne]] at h
      linarith
    rw [hC0, ← hA0, Real.sqrt_zero, zero_mul]
  · have h := mul_nonneg (hquad (C / A)) hApos.le
    rw [show ((C / A) ^ 2 * A - 2 * (C / A) * C + B) * A = A * B - C ^ 2 by
      field_simp [hApos.ne']; ring] at h
    calc C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma sqrt_add_sq_add_le {A B s₀ s₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s₀) (hs₂ : 0 ≤ s₂) :
    Real.sqrt (s₀ + s₂ + (A + B) ^ 2) ≤ Real.sqrt (s₀ + A ^ 2) + Real.sqrt (s₂ + B ^ 2) := by
  have h1 : A ≤ Real.sqrt (s₀ + A ^ 2) :=
    (Real.sqrt_sq hA).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have h2 : B ≤ Real.sqrt (s₂ + B ^ 2) :=
    (Real.sqrt_sq hB).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have hsq : s₀ + s₂ + (A + B) ^ 2 ≤ (Real.sqrt (s₀ + A ^ 2) + Real.sqrt (s₂ + B ^ 2)) ^ 2 := by
    have hsq1 := Real.sq_sqrt (by positivity : 0 ≤ s₀ + A ^ 2)
    have hsq2 := Real.sq_sqrt (by positivity : 0 ≤ s₂ + B ^ 2)
    have hprod := mul_le_mul h1 h2 hB (Real.sqrt_nonneg _)
    nlinarith [show (Real.sqrt (s₀ + A ^ 2) + Real.sqrt (s₂ + B ^ 2)) ^ 2 =
      Real.sqrt (s₀ + A ^ 2) ^ 2 + Real.sqrt (s₂ + B ^ 2) ^ 2 +
        2 * (Real.sqrt (s₀ + A ^ 2) * Real.sqrt (s₂ + B ^ 2)) by ring]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma integrable_sqrt_mul_sqrt_mul_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b k : α → ℝ} (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hma : Measurable a) (hmb : Measurable b) (hmk : Measurable k) (hk : ∀ x, |k x| ≤ 1) :
    Integrable (fun x ↦ Real.sqrt (a x) * Real.sqrt (b x) * k x) μ := by
  refine ((ha.add hb).div_const 2).mono' ((hma.sqrt.mul hmb.sqrt).mul hmk).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg (a x)) (Real.sqrt_nonneg (b x)))]
  have h1 := mul_le_of_le_one_right
    (mul_nonneg (Real.sqrt_nonneg (a x)) (Real.sqrt_nonneg (b x))) (hk x)
  have hsqa := Real.sq_sqrt (ha_nn x); have hsqb := Real.sq_sqrt (hb_nn x)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (Real.sqrt (a x) - Real.sqrt (b x))]

private lemma ae_rnDeriv_eq_zero_of_map_eq_zero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ τ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (hμτ : μ ≪ τ) {g : X → Y} (hg : Measurable g) :
    ∀ᵐ x ∂τ, (μ.map g).rnDeriv (τ.map g) (g x) = 0 → μ.rnDeriv τ x = 0 := by
  set Z : Set Y := {y | (μ.map g).rnDeriv (τ.map g) y = 0}
  have hZ : MeasurableSet Z := Measure.measurable_rnDeriv _ _ (measurableSet_singleton 0)
  have hμZ : μ (g ⁻¹' Z) = 0 := by
    rw [← Measure.map_apply hg hZ, ← Measure.withDensity_rnDeriv_eq _ _ (hμτ.map hg),
      withDensity_apply _ hZ]
    exact setLIntegral_eq_zero hZ fun _ hy ↦ hy
  have hwd : ∫⁻ x in g ⁻¹' Z, μ.rnDeriv τ x ∂τ = 0 := by
    rw [← withDensity_apply _ (hZ.preimage hg), Measure.withDensity_rnDeriv_eq μ τ hμτ, hμZ]
  rw [setLIntegral_eq_zero_iff' (hZ.preimage hg) (Measure.measurable_rnDeriv μ τ).aemeasurable]
    at hwd
  filter_upwards [hwd] with x hx h0 using hx h0

private lemma lintegral_amgm_half {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν τ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (hμτ : μ ≪ τ) {g : X → Y} (hg : Measurable g) {K : Y → ℝ≥0∞} (hK : Measurable K) :
    let f := (μ.map g).rnDeriv (τ.map g); let h := (ν.map g).rnDeriv (τ.map g)
    let S := {y | 0 < f y ∧ f y < ∞ ∧ 0 < h y ∧ h y < ∞}
    ∫⁻ x, μ.rnDeriv τ x *
        S.indicator (fun y ↦ ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) * K y)
          (g x) ∂τ ≤
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (f y).toReal * Real.sqrt (h y).toReal) * K y ∂(τ.map g) := by
  intro f h S
  have hf_meas : Measurable f := Measure.measurable_rnDeriv _ _
  have hh_meas : Measurable h := Measure.measurable_rnDeriv _ _
  have hS : MeasurableSet S := (hf_meas measurableSet_Ioi).inter <|
    (hf_meas measurableSet_Iio).inter <|
      (hh_meas measurableSet_Ioi).inter (hh_meas measurableSet_Iio)
  set Φ : Y → ℝ≥0∞ :=
    S.indicator fun y ↦ ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) * K y
  have hΦ : Measurable Φ :=
    ((hh_meas.ennreal_toReal.div hf_meas.ennreal_toReal).sqrt.ennreal_ofReal.mul hK).indicator hS
  have : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map μ g
  have : IsFiniteMeasure (τ.map g) := Measure.isFiniteMeasure_map τ g
  rw [MeasureTheory.lintegral_rnDeriv_mul (f := fun x ↦ Φ (g x)) hμτ (hΦ.comp hg).aemeasurable,
    ← lintegral_map hΦ hg, ← MeasureTheory.lintegral_rnDeriv_mul (hμτ.map hg) hΦ.aemeasurable]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ S
  · simp only [Φ, indicator_of_mem hy]
    have hu : 0 < (f y).toReal := ENNReal.toReal_pos hy.1.ne' hy.2.1.ne
    have hv : 0 < (h y).toReal := ENNReal.toReal_pos hy.2.2.1.ne' hy.2.2.2.ne
    have heq : (f y).toReal * Real.sqrt ((h y).toReal / (f y).toReal) =
        Real.sqrt (f y).toReal * Real.sqrt (h y).toReal := by
      rw [Real.sqrt_div hv.le]
      have hsu : Real.sqrt (f y).toReal ≠ 0 := (Real.sqrt_pos.2 hu).ne'
      have hsu2 := Real.mul_self_sqrt hu.le
      field_simp [hsu]; nlinarith
    have hmul_eq : f y * ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) =
        ENNReal.ofReal (Real.sqrt (f y).toReal * Real.sqrt (h y).toReal) := by
      calc f y * ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal))
          = ENNReal.ofReal (f y).toReal *
              ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) := by
            rw [ENNReal.ofReal_toReal hy.2.1.ne]
        _ = ENNReal.ofReal (Real.sqrt (f y).toReal * Real.sqrt (h y).toReal) := by
            rw [← ENNReal.ofReal_mul hu.le, heq]
    change f y * (ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) * K y) ≤ _
    rw [← mul_assoc, hmul_eq]
  · simp [Φ, indicator_of_notMem hy]

/-- **Radon–Nikodym pushforward Cauchy–Schwarz inequality**: for finite measures `μ, ν, τ` on `X`
with `μ ≪ τ` and `ν ≪ τ`, any measurable map `g : X → Y`, and any measurable nonnegative weight
`K : Y → ℝ≥0∞`, pushing forward along `g` does not decrease the geometric-mean Radon–Nikodym
pairing against `K`. -/
theorem lintegral_sqrt_rnDeriv_mul_le_map {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ ν τ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure τ] (hμτ : μ ≪ τ) (hντ : ν ≪ τ) {g : X → Y} (hg : Measurable g)
    {K : Y → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (μ.rnDeriv τ x).toReal *
        Real.sqrt (ν.rnDeriv τ x).toReal) * K (g x) ∂τ ≤
      ∫⁻ y, ENNReal.ofReal (Real.sqrt ((μ.map g).rnDeriv (τ.map g) y).toReal *
        Real.sqrt ((ν.map g).rnDeriv (τ.map g) y).toReal) * K y ∂(τ.map g) := by
  have : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map μ g
  have : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  have : IsFiniteMeasure (τ.map g) := Measure.isFiniteMeasure_map τ g
  set f := (μ.map g).rnDeriv (τ.map g); set h := (ν.map g).rnDeriv (τ.map g)
  set S : Set Y := {y | 0 < f y ∧ f y < ∞ ∧ 0 < h y ∧ h y < ∞}
  have hS : MeasurableSet S := (Measure.measurable_rnDeriv _ _ measurableSet_Ioi).inter <|
    (Measure.measurable_rnDeriv _ _ measurableSet_Iio).inter <|
    (Measure.measurable_rnDeriv _ _ measurableSet_Ioi).inter
      (Measure.measurable_rnDeriv _ _ measurableSet_Iio)
  set Φ : Y → ℝ≥0∞ :=
    S.indicator fun y ↦ ENNReal.ofReal (Real.sqrt ((h y).toReal / (f y).toReal)) * K y
  set Ψ : Y → ℝ≥0∞ :=
    S.indicator fun y ↦ ENNReal.ofReal (Real.sqrt ((f y).toReal / (h y).toReal)) * K y
  have hΦ : Measurable Φ :=
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.div
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).sqrt.ennreal_ofReal.mul hK).indicator hS
  have hpt : ∀ᵐ x ∂τ,
      2 * (ENNReal.ofReal (Real.sqrt (μ.rnDeriv τ x).toReal *
        Real.sqrt (ν.rnDeriv τ x).toReal) * K (g x)) ≤
      μ.rnDeriv τ x * Φ (g x) + ν.rnDeriv τ x * Ψ (g x) := by
    filter_upwards [Measure.rnDeriv_lt_top μ τ, Measure.rnDeriv_lt_top ν τ,
      ae_of_ae_map hg.aemeasurable (Measure.rnDeriv_lt_top (μ.map g) (τ.map g)),
      ae_of_ae_map hg.aemeasurable (Measure.rnDeriv_lt_top (ν.map g) (τ.map g)),
      ae_rnDeriv_eq_zero_of_map_eq_zero hμτ hg,
      ae_rnDeriv_eq_zero_of_map_eq_zero hντ hg] with x ha_lt hb_lt hflt hhlt hz₀ hz₁
    by_cases hmem : g x ∈ S
    · have hu : 0 < (f (g x)).toReal := ENNReal.toReal_pos hmem.1.ne' hmem.2.1.ne
      have hv : 0 < (h (g x)).toReal := ENNReal.toReal_pos hmem.2.2.1.ne' hmem.2.2.2.ne
      set a := (μ.rnDeriv τ x).toReal; set b := (ν.rnDeriv τ x).toReal
      set u := (f (g x)).toReal; set v := (h (g x)).toReal
      have ha0 : 0 ≤ a := ENNReal.toReal_nonneg; have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
      have hreal : 2 * (Real.sqrt a * Real.sqrt b) ≤
          a * Real.sqrt (v / u) + b * Real.sqrt (u / v) := by
        have h1 : Real.sqrt (a * v) * Real.sqrt (b * u) =
            Real.sqrt a * Real.sqrt b * Real.sqrt (u * v) := by
          rw [Real.sqrt_mul ha0, Real.sqrt_mul hb0, Real.sqrt_mul hu.le]; ring
        have hexp : (Real.sqrt (a * v) - Real.sqrt (b * u)) ^ 2 =
            a * v + b * u - 2 * Real.sqrt (a * v) * Real.sqrt (b * u) := by
          rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
        have hdiv : 2 * (Real.sqrt a * Real.sqrt b) ≤ (a * v + b * u) / Real.sqrt (u * v) :=
          (le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hu hv))).2
            (by nlinarith [sq_nonneg (Real.sqrt (a * v) - Real.sqrt (b * u))])
        have hrhs : (a * v + b * u) / Real.sqrt (u * v) =
            a * Real.sqrt (v / u) + b * Real.sqrt (u / v) := by
          rw [Real.sqrt_mul hu.le, Real.sqrt_div hv.le, Real.sqrt_div hu.le]
          have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
          have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
          have hsu2 := Real.mul_self_sqrt hu.le; have hsv2 := Real.mul_self_sqrt hv.le
          field_simp [hsu, hsv]; nlinarith
        rwa [hrhs] at hdiv
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hb0,
        ENNReal.ofReal_toReal ha_lt.ne, ENNReal.ofReal_toReal hb_lt.ne] at hof
      simp only [Φ, Ψ, indicator_of_mem hmem]
      calc 2 * (ENNReal.ofReal (Real.sqrt a * Real.sqrt b) * K (g x))
          = (2 * ENNReal.ofReal (Real.sqrt a * Real.sqrt b)) * K (g x) := by rw [mul_assoc]
        _ ≤ (μ.rnDeriv τ x * ENNReal.ofReal (Real.sqrt (v / u)) +
              ν.rnDeriv τ x * ENNReal.ofReal (Real.sqrt (u / v))) * K (g x) :=
            mul_le_mul_left hof _
        _ = μ.rnDeriv τ x * (ENNReal.ofReal (Real.sqrt (v / u)) * K (g x)) +
              ν.rnDeriv τ x * (ENNReal.ofReal (Real.sqrt (u / v)) * K (g x)) := by
            rw [add_mul, mul_assoc, mul_assoc]
    · have hzero : μ.rnDeriv τ x = 0 ∨ ν.rnDeriv τ x = 0 := by
        by_contra hboth; push Not at hboth
        exact hmem ⟨pos_iff_ne_zero.2 fun h0 ↦ hboth.1 (hz₀ h0), hflt,
          pos_iff_ne_zero.2 fun h0 ↦ hboth.2 (hz₁ h0), hhlt⟩
      rcases hzero with h0 | h0 <;> simp [h0]
  have h1 := lintegral_amgm_half (ν := ν) hμτ hg hK
  have h2 : ∫⁻ x, ν.rnDeriv τ x * Ψ (g x) ∂τ ≤
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (f y).toReal * Real.sqrt (h y).toReal) * K y ∂(τ.map g) := by
    have hsw := lintegral_amgm_half (ν := μ) hντ hg hK
    have hSeq : {y | 0 < h y ∧ h y < ∞ ∧ 0 < f y ∧ f y < ∞} = S := by
      ext y; simp only [S, mem_ofPred_eq]; tauto
    change ∫⁻ x, ν.rnDeriv τ x *
        ({y | 0 < h y ∧ h y < ∞ ∧ 0 < f y ∧ f y < ∞}).indicator
          (fun y ↦ ENNReal.ofReal (Real.sqrt ((f y).toReal / (h y).toReal)) * K y) (g x) ∂τ ≤
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (h y).toReal * Real.sqrt (f y).toReal) * K y ∂(τ.map g) at hsw
    rw [hSeq] at hsw
    simpa only [mul_comm (Real.sqrt (h _).toReal)] using hsw
  have htot : ∫⁻ x, 2 * (ENNReal.ofReal (Real.sqrt (μ.rnDeriv τ x).toReal *
      Real.sqrt (ν.rnDeriv τ x).toReal) * K (g x)) ∂τ ≤
      2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt (f y).toReal * Real.sqrt (h y).toReal) *
        K y ∂(τ.map g) := by
    calc _ ≤ ∫⁻ x, (μ.rnDeriv τ x * Φ (g x) + ν.rnDeriv τ x * Ψ (g x)) ∂τ := lintegral_mono_ae hpt
      _ = (∫⁻ x, μ.rnDeriv τ x * Φ (g x) ∂τ) + ∫⁻ x, ν.rnDeriv τ x * Ψ (g x) ∂τ :=
          lintegral_add_left ((Measure.measurable_rnDeriv μ τ).mul (hΦ.comp hg)) _
      _ ≤ _ := by rw [two_mul]; exact add_le_add h1 h2
  have hmeas_lhs : Measurable fun x ↦ ENNReal.ofReal (Real.sqrt (μ.rnDeriv τ x).toReal *
      Real.sqrt (ν.rnDeriv τ x).toReal) * K (g x) :=
    (((Measure.measurable_rnDeriv μ τ).ennreal_toReal.sqrt.mul
      (Measure.measurable_rnDeriv ν τ).ennreal_toReal.sqrt).ennreal_ofReal).mul (hK.comp hg)
  rw [lintegral_const_mul _ hmeas_lhs] at htot
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 htot

private lemma restrict_rnDeriv_pos_ac {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.restrict {z | 0 < ν.rnDeriv (μ + ν) z} ≪ ν := by
  set γ := μ + ν; set A : Set α := {z | 0 < ν.rnDeriv γ z}
  have hA : MeasurableSet A := Measure.measurable_rnDeriv ν γ measurableSet_Ioi
  have hνγ : ν ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [Measure.restrict_apply hs]
  have hνsA : ν (s ∩ A) = 0 := measure_mono_null inter_subset_left hνs
  rw [← Measure.withDensity_rnDeriv_eq ν γ hνγ, withDensity_apply _ (hs.inter hA),
    setLIntegral_eq_zero_iff' (hs.inter hA) (Measure.measurable_rnDeriv ν γ).aemeasurable] at hνsA
  have hγsA : γ (s ∩ A) = 0 := measure_mono_null
    (fun z hz ↦ (show ¬(z ∈ s ∩ A → ν.rnDeriv γ z = 0) from fun h ↦ hz.2.ne' (h hz)))
    (ae_iff.1 hνsA)
  exact nonpos_iff_eq_zero.1 (((Measure.le_add_right le_rfl : μ ≤ γ) (s ∩ A)).trans_eq hγsA)

private lemma wfrFunctional_eq_sing_add_integral_ac {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ)
    (γ₀ γ₁ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    let A : Set (N × N) := {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}
    let γ₀_ac := γ₀.restrict A; let γ₀_sing := γ₀.restrict Aᶜ
    wfrFunctional δ γ₀ γ₁ =
      4 * δ ^ 2 * (γ₀_sing.real univ +
        ∫ z, ((γ₀_ac.rnDeriv γ₁ z).toReal + 1 -
          2 * Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) ∂γ₁) := by
  intro A γ₀_ac γ₀_sing
  set γ := γ₀ + γ₁
  have hA : MeasurableSet A := Measure.measurable_rnDeriv γ₁ γ measurableSet_Ioi
  have hγ₀_ac : γ₀_ac ≪ γ₁ := restrict_rnDeriv_pos_ac γ₀ γ₁
  have hγ₁γ : γ₁ ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hsplit_meas : γ₀_ac + γ₀_sing = γ₀ := Measure.restrict_add_restrict_compl hA
  have hreal_split : γ₀.real univ = γ₀_ac.real univ + γ₀_sing.real univ := by
    rw [← hsplit_meas, Measure.real, add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
  have hcross : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
      wfrKernel δ z.1 z.2 ∂γ =
      ∫ z, Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2 ∂γ₁ := by
    have hsing_zero : ∀ᵐ z ∂γ, z ∈ A → γ₀_sing.rnDeriv γ z = 0 := by
      have h0 : γ₀_sing A = 0 := by rw [Measure.restrict_apply hA, inter_compl_self, measure_empty]
      have hsing_ac : γ₀_sing ≪ γ :=
        (Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)).absolutelyContinuous
      have hwd : ∫⁻ z in A, γ₀_sing.rnDeriv γ z ∂γ = 0 := by
        rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq γ₀_sing γ hsing_ac, h0]
      exact (setLIntegral_eq_zero_iff' hA (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
    have hadd_rn : γ₀.rnDeriv γ =ᵐ[γ] γ₀_ac.rnDeriv γ + γ₀_sing.rnDeriv γ := by
      rw [← hsplit_meas]; exact Measure.rnDeriv_add γ₀_ac γ₀_sing γ
    have hchain : γ₀_ac.rnDeriv γ =ᵐ[γ] fun z ↦ γ₀_ac.rnDeriv γ₁ z * γ₁.rnDeriv γ z :=
      (Measure.rnDeriv_mul_rnDeriv (κ := γ) hγ₀_ac).symm
    have hae : (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2) =ᵐ[γ]
        fun z ↦ (γ₁.rnDeriv γ z).toReal *
          (Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) := by
      filter_upwards [hadd_rn, hchain, hsing_zero, Measure.rnDeriv_lt_top γ₁ γ] with
        z hadd hch hsing _
      by_cases h1 : γ₁.rnDeriv γ z = 0
      · simp [h1]
      · have h0eq : γ₀.rnDeriv γ z = γ₀_ac.rnDeriv γ₁ z * γ₁.rnDeriv γ z := by
          rw [hadd, Pi.add_apply, hsing (pos_iff_ne_zero.2 h1), add_zero, hch]
        rw [h0eq, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]
        have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := γ₁.rnDeriv γ z))
        calc Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
              Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2
            = (Real.sqrt (γ₁.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal) *
                (Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) := by ring
          _ = _ := by rw [hsq]
    rw [integral_congr_ae hae, MeasureTheory.integral_toReal_rnDeriv_mul hγ₁γ]
  have hint_a : Integrable (fun z ↦ (γ₀_ac.rnDeriv γ₁ z).toReal) γ₁ :=
    Measure.integrable_toReal_rnDeriv
  have hint_c : Integrable (fun z ↦ Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal *
      wfrKernel δ z.1 z.2) γ₁ := by
    simpa only [Real.sqrt_one, mul_one] using integrable_sqrt_mul_sqrt_mul_bounded
      (a := fun z ↦ (γ₀_ac.rnDeriv γ₁ z).toReal) (b := fun _ ↦ (1 : ℝ))
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hint_a (integrable_const 1)
      (Measure.measurable_rnDeriv _ _).ennreal_toReal measurable_const
      (measurable_wfrKernel δ) (fun z ↦ abs_wfrKernel_le_one δ z.1 z.2)
  have hsplit_int : ∫ z, ((γ₀_ac.rnDeriv γ₁ z).toReal + 1 -
      2 * Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) ∂γ₁ =
      γ₀_ac.real univ + γ₁.real univ -
        2 * ∫ z, Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2 ∂γ₁ := by
    simp_rw [show ∀ z, (γ₀_ac.rnDeriv γ₁ z).toReal + 1 -
        2 * Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2 =
        ((γ₀_ac.rnDeriv γ₁ z).toReal + 1) -
          2 * (Real.sqrt (γ₀_ac.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) from fun _ ↦ by ring]
    have hsum : Integrable (fun z ↦ (γ₀_ac.rnDeriv γ₁ z).toReal + 1) γ₁ :=
      hint_a.add (integrable_const 1)
    rw [integral_sub hsum (hint_c.const_mul 2),
      integral_add hint_a (integrable_const 1), integral_const_mul,
      show ∫ z, (γ₀_ac.rnDeriv γ₁ z).toReal ∂γ₁ = γ₀_ac.real univ by
        simpa [Measure.real] using Measure.integral_toReal_rnDeriv hγ₀_ac,
      integral_const, smul_eq_mul, mul_one]
  rw [wfrFunctional_def, wfrFunctionalWith_def, hreal_split, hcross, hsplit_int]; ring

private lemma wfrCross_pushforward_le {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (δ : ℝ) {τ : Measure (N × N × N)} [IsFiniteMeasure τ]
    {h₀ h₁ : N × N → ℝ≥0∞} (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hfin₀ : IsFiniteMeasure (τ.withDensity fun t ↦ h₀ (t.1, t.2.1)))
    (hfin₂ : IsFiniteMeasure (τ.withDensity fun t ↦ h₁ (t.2.1, t.2.2)))
    (hint_ac : Integrable (fun t : N × N × N ↦
      Real.sqrt (h₀ (t.1, t.2.1)).toReal * Real.sqrt (h₁ (t.2.1, t.2.2)).toReal *
        wfrKernel δ t.1 t.2.2) τ) :
    let π₁₃ : N × N × N → N × N := fun t ↦ (t.1, t.2.2)
    let E : Set (N × N × N) := π₁₃ ⁻¹' {z | 0 < wfrKernel δ z.1 z.2}
    let ω := (τ.restrict E).map π₁₃
    let η₀_pos := ((τ.withDensity fun t ↦ h₀ (t.1, t.2.1)).restrict E).map π₁₃
    let η₁_pos := ((τ.withDensity fun t ↦ h₁ (t.2.1, t.2.2)).restrict E).map π₁₃
    ∫ t in E, Real.sqrt (h₀ (t.1, t.2.1)).toReal * Real.sqrt (h₁ (t.2.1, t.2.2)).toReal *
        wfrKernel δ t.1 t.2.2 ∂τ ≤
      ∫ z, Real.sqrt (η₀_pos.rnDeriv ω z).toReal * Real.sqrt (η₁_pos.rnDeriv ω z).toReal *
        wfrKernel δ z.1 z.2 ∂ω := by
  intro π₁₃ E ω η₀_pos η₁_pos
  have hπ₁₂ : Measurable (fun t : N × N × N ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₂₃ : Measurable (fun t : N × N × N ↦ (t.2.1, t.2.2)) := measurable_snd
  have hπ₁₃ : Measurable π₁₃ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set P : Set (N × N) := {z | 0 < wfrKernel δ z.1 z.2}
  have hP : MeasurableSet P := (measurable_wfrKernel δ) measurableSet_Ioi
  have hE : MeasurableSet E := hP.preimage hπ₁₃
  set τ₀ := τ.withDensity fun t ↦ h₀ (t.1, t.2.1)
  set τ₂ := τ.withDensity fun t ↦ h₁ (t.2.1, t.2.2)
  have : IsFiniteMeasure τ₀ := hfin₀; have : IsFiniteMeasure τ₂ := hfin₂
  have : IsFiniteMeasure ω := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure η₀_pos := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure η₁_pos := Measure.isFiniteMeasure_map _ _
  have hτ₀E : τ₀.restrict E ≪ τ.restrict E := by
    rw [restrict_withDensity hE]; exact withDensity_absolutelyContinuous _ _
  have hτ₂E : τ₂.restrict E ≪ τ.restrict E := by
    rw [restrict_withDensity hE]; exact withDensity_absolutelyContinuous _ _
  have hω_pos : ∀ᵐ z ∂ω, 0 < wfrKernel δ z.1 z.2 := by
    rw [ae_iff]; change ω Pᶜ = 0
    rw [Measure.map_apply hπ₁₃ hP.compl, Measure.restrict_apply (hP.compl.preimage hπ₁₃),
      preimage_compl, compl_inter_self, measure_empty]
  set K : N × N → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (wfrKernel δ z.1 z.2) 0)
  have hK : Measurable K := ((measurable_wfrKernel δ).max measurable_const).ennreal_ofReal
  have hpush := lintegral_sqrt_rnDeriv_mul_le_map hτ₀E hτ₂E hπ₁₃ hK
  have hrn₀ : (τ₀.restrict E).rnDeriv (τ.restrict E) =ᵐ[τ.restrict E]
      fun t ↦ h₀ (t.1, t.2.1) := by
    rw [restrict_withDensity hE]; exact Measure.rnDeriv_withDensity _ (hh₀.comp hπ₁₂)
  have hrn₂ : (τ₂.restrict E).rnDeriv (τ.restrict E) =ᵐ[τ.restrict E]
      fun t ↦ h₁ (t.2.1, t.2.2) := by
    rw [restrict_withDensity hE]; exact Measure.rnDeriv_withDensity _ (hh₁.comp hπ₂₃)
  have hlhs : ENNReal.ofReal (∫ t in E, Real.sqrt (h₀ (t.1, t.2.1)).toReal *
      Real.sqrt (h₁ (t.2.1, t.2.2)).toReal * wfrKernel δ t.1 t.2.2 ∂τ) =
      ∫⁻ t, ENNReal.ofReal (Real.sqrt ((τ₀.restrict E).rnDeriv (τ.restrict E) t).toReal *
        Real.sqrt ((τ₂.restrict E).rnDeriv (τ.restrict E) t).toReal) * K (π₁₃ t)
        ∂(τ.restrict E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ac.restrict
      (by filter_upwards [ae_restrict_mem hE] with t ht
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (le_of_lt ht))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hE, hrn₀, hrn₂] with t ht h0t h2t
    have hkt : 0 < wfrKernel δ t.1 t.2.2 := ht
    rw [h0t, h2t]; simp only [K, π₁₃, max_eq_left hkt.le]
    exact ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrhs : ENNReal.ofReal (∫ z, Real.sqrt (η₀_pos.rnDeriv ω z).toReal *
      Real.sqrt (η₁_pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt (η₀_pos.rnDeriv ω z).toReal *
        Real.sqrt (η₁_pos.rnDeriv ω z).toReal) * K z ∂ω := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_wfrCross δ η₀_pos η₁_pos ω)
      (by filter_upwards [hω_pos] with z hz
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz.le)]
    refine lintegral_congr_ae ?_
    filter_upwards [hω_pos] with z hz
    simp only [K, max_eq_left hz.le]
    exact ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hnn : 0 ≤ ∫ z, Real.sqrt (η₀_pos.rnDeriv ω z).toReal *
      Real.sqrt (η₁_pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hω_pos] with z hz
    rw [Pi.zero_apply]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz.le
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (by rw [hlhs, hrhs]; exact hpush)

private lemma exists_glued_semiCoupling_le {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) {μ ρ : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {γ₀_ac γ₀_sing σ₁_ac σ₁_sing : Measure (N × N)}
    [IsFiniteMeasure γ₀_ac] [IsFiniteMeasure γ₀_sing]
    [IsFiniteMeasure σ₁_ac] [IsFiniteMeasure σ₁_sing]
    (hμ_eq : (γ₀_ac + γ₀_sing).map Prod.fst = μ) (hρ_eq : (σ₁_ac + σ₁_sing).map Prod.snd = ρ)
    {τ : Measure (N × N × N)} [IsFiniteMeasure τ]
    {h₀ h₁ : N × N → ℝ≥0∞} (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hτ₀_map : (τ.withDensity fun t ↦ h₀ (t.1, t.2.1)).map (fun t ↦ (t.1, t.2.1)) = γ₀_ac)
    (hτ₂_map : (τ.withDensity fun t ↦ h₁ (t.2.1, t.2.2)).map Prod.snd = σ₁_ac)
    (ha_int : Integrable (fun t : N × N × N ↦ (h₀ (t.1, t.2.1)).toReal) τ)
    (hc_int : Integrable (fun t : N × N × N ↦ (h₁ (t.2.1, t.2.2)).toReal) τ)
    (ha_mass : ∫ t : N × N × N, (h₀ (t.1, t.2.1)).toReal ∂τ = γ₀_ac.real univ)
    (hc_mass : ∫ t : N × N × N, (h₁ (t.2.1, t.2.2)).toReal ∂τ = σ₁_ac.real univ) :
    ∃ η₀ η₁ : Measure (N × N), IsSemiCoupling η₀ η₁ μ ρ ∧
      wfrFunctional δ η₀ η₁ ≤
        4 * δ ^ 2 * (γ₀_sing.real univ + σ₁_sing.real univ +
          ∫ t : N × N × N, ((h₀ (t.1, t.2.1)).toReal + (h₁ (t.2.1, t.2.2)).toReal -
            2 * Real.sqrt (h₀ (t.1, t.2.1)).toReal * Real.sqrt (h₁ (t.2.1, t.2.2)).toReal *
              wfrKernel δ t.1 t.2.2) ∂τ) := by
  set π₁₂ : N × N × N → N × N := fun t ↦ (t.1, t.2.1)
  set π₂₃ : N × N × N → N × N := Prod.snd
  set π₁₃ : N × N × N → N × N := fun t ↦ (t.1, t.2.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₂₃ : Measurable π₂₃ := measurable_snd
  have hπ₁₃ : Measurable π₁₃ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set τ₀ := τ.withDensity fun t ↦ h₀ (t.1, t.2.1)
  set τ₂ := τ.withDensity fun t ↦ h₁ (t.2.1, t.2.2)
  have hfin₀ : IsFiniteMeasure τ₀ := ⟨by
    rw [show τ₀ univ = γ₀_ac univ by rw [← hτ₀_map, Measure.map_apply hπ₁₂ .univ, preimage_univ]]
    exact measure_lt_top γ₀_ac univ⟩
  have hfin₂ : IsFiniteMeasure τ₂ := ⟨by
    rw [show τ₂ univ = σ₁_ac univ by rw [← hτ₂_map, Measure.map_apply hπ₂₃ .univ, preimage_univ]]
    exact measure_lt_top σ₁_ac univ⟩
  set P : Set (N × N) := {z | 0 < wfrKernel δ z.1 z.2}
  have hP : MeasurableSet P := (measurable_wfrKernel δ) measurableSet_Ioi
  set E : Set (N × N × N) := π₁₃ ⁻¹' P
  have hE : MeasurableSet E := hP.preimage hπ₁₃
  set η₀_pos := (τ₀.restrict E).map π₁₃; set η₁_pos := (τ₂.restrict E).map π₁₃
  set μ_rem := γ₀_sing.map Prod.fst + ((τ₀.restrict Eᶜ).map π₁₃).map Prod.fst
  set ρ_rem := σ₁_sing.map Prod.snd + ((τ₂.restrict Eᶜ).map π₁₃).map Prod.snd
  set diag : N → N × N := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  set η₀ := η₀_pos + μ_rem.map diag; set η₁ := η₁_pos + ρ_rem.map diag
  have hsc : IsSemiCoupling η₀ η₁ μ ρ := ⟨by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
      show Prod.fst ∘ diag = id from rfl, Measure.map_id,
      ← add_assoc, add_comm (η₀_pos.map Prod.fst), add_assoc,
      ← Measure.map_add _ _ measurable_fst, ← Measure.map_add _ _ hπ₁₃,
      Measure.restrict_add_restrict_compl hE, Measure.map_map measurable_fst hπ₁₃,
      show Prod.fst ∘ π₁₃ = Prod.fst ∘ π₁₂ from rfl, ← Measure.map_map measurable_fst hπ₁₂,
      hτ₀_map, add_comm, ← Measure.map_add _ _ measurable_fst, hμ_eq], by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
      show Prod.snd ∘ diag = id from rfl, Measure.map_id,
      ← add_assoc, add_comm (η₁_pos.map Prod.snd), add_assoc,
      ← Measure.map_add _ _ measurable_snd, ← Measure.map_add _ _ hπ₁₃,
      Measure.restrict_add_restrict_compl hE, Measure.map_map measurable_snd hπ₁₃,
      show Prod.snd ∘ π₁₃ = Prod.snd ∘ π₂₃ from rfl, ← Measure.map_map measurable_snd hπ₂₃,
      hτ₂_map, add_comm, ← Measure.map_add _ _ measurable_snd, hρ_eq]⟩
  have : IsFiniteMeasure η₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure η₁ := hsc.isFiniteMeasure_snd
  have : IsFiniteMeasure η₀_pos := isFiniteMeasure_of_le η₀ (Measure.le_add_right le_rfl)
  have : IsFiniteMeasure η₁_pos := isFiniteMeasure_of_le η₁ (Measure.le_add_right le_rfl)
  set lam := η₀ + η₁; set ω := (τ.restrict E).map π₁₃
  have : IsFiniteMeasure ω := Measure.isFiniteMeasure_map _ _
  set a : N × N × N → ℝ := fun t ↦ (h₀ (t.1, t.2.1)).toReal
  set c : N × N × N → ℝ := fun t ↦ (h₁ (t.2.1, t.2.2)).toReal
  have hint_ac : Integrable (fun t ↦ Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2) τ :=
    integrable_sqrt_mul_sqrt_mul_bounded (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) ha_int hc_int
      (hh₀.comp hπ₁₂).ennreal_toReal (hh₁.comp hπ₂₃).ennreal_toReal
      ((measurable_wfrKernel δ).comp hπ₁₃) (fun t ↦ abs_wfrKernel_le_one δ t.1 t.2.2)
  have hcross_push := wfrCross_pushforward_le δ hh₀ hh₁ hfin₀ hfin₂ hint_ac
  have hτ₀E : τ₀.restrict E ≪ τ.restrict E := by
    rw [restrict_withDensity hE]; exact withDensity_absolutelyContinuous _ _
  have hτ₂E : τ₂.restrict E ≪ τ.restrict E := by
    rw [restrict_withDensity hE]; exact withDensity_absolutelyContinuous _ _
  have hswitch : ∫ z, Real.sqrt (η₀_pos.rnDeriv ω z).toReal *
      Real.sqrt (η₁_pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω =
      ∫ z, Real.sqrt (η₀_pos.rnDeriv lam z).toReal *
        Real.sqrt (η₁_pos.rnDeriv lam z).toReal * wfrKernel δ z.1 z.2 ∂lam := by
    have hlam₀ : η₀_pos ≪ lam :=
      ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
    have hlam₁ : η₁_pos ≪ lam :=
      ((Measure.le_add_right le_rfl).trans (Measure.le_add_left le_rfl)).absolutelyContinuous
    have h := (wfrFunctionalWith_eq_wfrFunctional δ (γ := ω) (hτ₀E.map hπ₁₃) (hτ₂E.map hπ₁₃)).trans
      (wfrFunctionalWith_eq_wfrFunctional δ (γ := lam) hlam₀ hlam₁).symm
    rw [wfrFunctionalWith_def, wfrFunctionalWith_def] at h
    linarith [mul_left_cancel₀ (by positivity : (4 : ℝ) * δ ^ 2 ≠ 0) h]
  have hlam_pos : ∀ᵐ z ∂lam, 0 < wfrKernel δ z.1 z.2 := by
    rw [ae_iff]; change lam Pᶜ = 0
    have hpc (m : Measure (N × N × N)) : ((m.restrict E).map π₁₃) Pᶜ = 0 := by
      rw [Measure.map_apply hπ₁₃ hP.compl, Measure.restrict_apply (hP.compl.preimage hπ₁₃),
        preimage_compl, compl_inter_self, measure_empty]
    have hdp (m : Measure N) : (m.map diag) Pᶜ = 0 := by
      rw [Measure.map_apply hdiag hP.compl,
        show diag ⁻¹' Pᶜ = ∅ by ext x; simp [diag, P, wfrKernel_self], measure_empty]
    simp only [lam, η₀, η₁, η₀_pos, η₁_pos, add_apply, hpc, hdp, add_zero]
  have hmono : ∫ z, Real.sqrt (η₀_pos.rnDeriv lam z).toReal *
      Real.sqrt (η₁_pos.rnDeriv lam z).toReal * wfrKernel δ z.1 z.2 ∂lam ≤
      ∫ z, Real.sqrt (η₀.rnDeriv lam z).toReal *
        Real.sqrt (η₁.rnDeriv lam z).toReal * wfrKernel δ z.1 z.2 ∂lam := by
    refine integral_mono_ae (integrable_wfrCross δ η₀_pos η₁_pos lam)
      (integrable_wfrCross δ η₀ η₁ lam) ?_
    filter_upwards [hlam_pos, Measure.rnDeriv_add η₀_pos (μ_rem.map diag) lam,
      Measure.rnDeriv_add η₁_pos (ρ_rem.map diag) lam,
      Measure.rnDeriv_lt_top η₀ lam, Measure.rnDeriv_lt_top η₁ lam] with z hz h0z h1z hlt0 hlt1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt0.ne (le_self_add.trans_eq h0z.symm)))
        (Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt1.ne (le_self_add.trans_eq h1z.symm)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz.le
  have hdrop : ∫ t, Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2 ∂τ ≤
      ∫ t in E, Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2 ∂τ := by
    rw [← integral_add_compl hE hint_ac]
    have hEc : ∫ t in Eᶜ, Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2 ∂τ ≤ 0 :=
      integral_nonpos_of_ae <| by
        filter_upwards [ae_restrict_mem hE.compl] with t ht
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (not_lt.1 ht)
    linarith
  have hmass₀ : η₀.real univ = γ₀_sing.real univ + ∫ t, a t ∂τ := by
    have h1 : η₀.real univ = μ.real univ := by
      rw [← hsc.1, Measure.real, Measure.real, Measure.map_apply measurable_fst .univ,
        preimage_univ]
    have h2 : (γ₀_ac + γ₀_sing).real univ = μ.real univ := by
      rw [← hμ_eq, Measure.real, Measure.real, Measure.map_apply measurable_fst .univ,
        preimage_univ]
    rw [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change γ₀_ac.real univ + γ₀_sing.real univ = μ.real univ at h2; linarith
  have hmass₁ : η₁.real univ = σ₁_sing.real univ + ∫ t, c t ∂τ := by
    have h1 : η₁.real univ = ρ.real univ := by
      rw [← hsc.2, Measure.real, Measure.real, Measure.map_apply measurable_snd .univ,
        preimage_univ]
    have h2 : (σ₁_ac + σ₁_sing).real univ = ρ.real univ := by
      rw [← hρ_eq, Measure.real, Measure.real, Measure.map_apply measurable_snd .univ,
        preimage_univ]
    rw [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change σ₁_ac.real univ + σ₁_sing.real univ = ρ.real univ at h2; linarith
  have hd₁₃ : ∫ t, (a t + c t - 2 * Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2) ∂τ =
      (∫ t, a t ∂τ) + (∫ t, c t ∂τ) -
        2 * ∫ t, Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2 ∂τ := by
    simp_rw [show ∀ t, a t + c t - 2 * Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2 =
      (a t + c t) - 2 * (Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2) from
      fun _ ↦ by ring]
    have hsum : Integrable (fun t ↦ a t + c t) τ := ha_int.add hc_int
    rw [integral_sub hsum (hint_ac.const_mul 2), integral_add ha_int hc_int,
      integral_const_mul]
  refine ⟨η₀, η₁, hsc, ?_⟩
  rw [wfrFunctional_def, wfrFunctionalWith_def, hmass₀, hmass₁, hd₁₃]
  have hchain := hdrop.trans (hcross_push.trans (hswitch.trans_le hmono))
  have h4 : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
  nlinarith

private lemma quad_wfrKernel_nonneg {N : Type*} [PseudoMetricSpace N] (δ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : N) :
    0 ≤ a + b - 2 * Real.sqrt a * Real.sqrt b * wfrKernel δ u v := by
  have hle := wfrKernel_le_one δ u v
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
  have hm : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma integrable_quad_wfrKernel {α N : Type*} [MeasurableSpace α] [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (τ : Measure α) (δ : ℝ)
    (a b : α → ℝ) (p : α → N × N)
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t)
    (ha : Integrable a τ) (hb : Integrable b τ)
    (hma : Measurable a) (hmb : Measurable b) (hp : Measurable p) :
    Integrable (fun t ↦ Real.sqrt (a t + b t -
      2 * Real.sqrt (a t) * Real.sqrt (b t) * wfrKernel δ (p t).1 (p t).2) ^ 2) τ := by
  have hm : Measurable fun t ↦ Real.sqrt (a t + b t -
      2 * Real.sqrt (a t) * Real.sqrt (b t) * wfrKernel δ (p t).1 (p t).2) :=
    ((hma.add hmb).sub (((measurable_const.mul hma.sqrt).mul hmb.sqrt).mul
      ((measurable_wfrKernel δ).comp hp))).sqrt
  refine ((ha.add hb).const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.sq_sqrt (quad_wfrKernel_nonneg δ (ha0 t) (hb0 t) _ _)]
  dsimp only [Pi.add_apply]
  have hge := neg_one_le_wfrKernel δ (p t).1 (p t).2
  have h1 := Real.sq_sqrt (ha0 t); have h2 := Real.sq_sqrt (hb0 t)
  have hm0 : 0 ≤ 2 * Real.sqrt (a t) * Real.sqrt (b t) := by positivity
  nlinarith [sq_nonneg (Real.sqrt (a t) - Real.sqrt (b t))]

private lemma l2_triangle_sq {α : Type*} [MeasurableSpace α] (τ : Measure α)
    (f g h : α → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t)
    (hle : ∀ t, h t ≤ f t + g t) (hmf : Measurable f) (hmg : Measurable g)
    (hf2 : Integrable (fun t ↦ f t ^ 2) τ) (hg2 : Integrable (fun t ↦ g t ^ 2) τ)
    (hh2 : Integrable (fun t ↦ h t ^ 2) τ) :
    ∫ t, h t ^ 2 ∂τ ≤ (Real.sqrt (∫ t, f t ^ 2 ∂τ) + Real.sqrt (∫ t, g t ^ 2 ∂τ)) ^ 2 := by
  have hfg : Integrable (fun t ↦ f t * g t) τ := by
    refine ((hf2.add hg2).div_const 2).mono' (hmf.mul hmg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 t) (hg0 t))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f t - g t)]
  have hint_12 : Integrable (fun t ↦ f t ^ 2 + 2 * (f t * g t)) τ := hf2.add (hfg.const_mul 2)
  have hint_sum : Integrable (fun t ↦ (f t + g t) ^ 2) τ := by
    rw [show (fun t ↦ (f t + g t) ^ 2) = fun t ↦ (f t ^ 2 + 2 * (f t * g t)) + g t ^ 2 by
      ext t; ring]
    exact hint_12.add hg2
  have h1 : ∫ t, h t ^ 2 ∂τ ≤ ∫ t, (f t + g t) ^ 2 ∂τ :=
    integral_mono hh2 hint_sum fun t ↦ by nlinarith [hle t, hh0 t]
  have hexp : ∫ t, (f t + g t) ^ 2 ∂τ =
      (∫ t, f t ^ 2 ∂τ) + 2 * (∫ t, f t * g t ∂τ) + ∫ t, g t ^ 2 ∂τ := by
    simp_rw [show ∀ t, (f t + g t) ^ 2 = (f t ^ 2 + 2 * (f t * g t)) + g t ^ 2 from
      fun _ ↦ by ring]
    rw [integral_add hint_12 hg2, integral_add hf2 (hfg.const_mul 2), integral_const_mul]
  have hcs := l2_cauchy_schwarz hf2 hg2 hfg
  have hsq1 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (f t))
  have hsq2 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (g t))
  nlinarith [show (Real.sqrt (∫ t, f t ^ 2 ∂τ) + Real.sqrt (∫ t, g t ^ 2 ∂τ)) ^ 2 =
    Real.sqrt (∫ t, f t ^ 2 ∂τ) ^ 2 + Real.sqrt (∫ t, g t ^ 2 ∂τ) ^ 2 +
      2 * (Real.sqrt (∫ t, f t ^ 2 ∂τ) * Real.sqrt (∫ t, g t ^ 2 ∂τ)) by ring]

private lemma sqrt_four_mul_sq_add_le {δ s₁ s₂ i₁ i₂ i₃ f₁ f₂ : ℝ} (hδ : 0 < δ)
    (hf₁ : f₁ = 4 * δ ^ 2 * (s₁ + i₁)) (hf₂ : f₂ = 4 * δ ^ 2 * (s₂ + i₂))
    (h₃ : i₃ ≤ (Real.sqrt i₁ + Real.sqrt i₂) ^ 2)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) :
    Real.sqrt (4 * δ ^ 2 * (s₁ + s₂ + i₃)) ≤ Real.sqrt f₁ + Real.sqrt f₂ := by
  have h2δ : (0 : ℝ) ≤ 2 * δ := by positivity
  calc Real.sqrt (4 * δ ^ 2 * (s₁ + s₂ + i₃))
      = 2 * δ * Real.sqrt (s₁ + s₂ + i₃) := by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ]
    _ ≤ 2 * δ * Real.sqrt (s₁ + s₂ + (Real.sqrt i₁ + Real.sqrt i₂) ^ 2) := by gcongr
    _ ≤ 2 * δ * (Real.sqrt (s₁ + (Real.sqrt i₁) ^ 2) + Real.sqrt (s₂ + (Real.sqrt i₂) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_add_sq_add_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          hs₁ hs₂) h2δ
    _ = Real.sqrt f₁ + Real.sqrt f₂ := by
        rw [Real.sq_sqrt hi₁, Real.sq_sqrt hi₂, hf₁, hf₂, show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ, mul_add]

private lemma wfrConeDist_triangle_sqrt {N : Type*} [PseudoMetricSpace N] {δ : ℝ} (hδ : 0 < δ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (u v w : N) :
    Real.sqrt (a + c - 2 * Real.sqrt a * Real.sqrt c * wfrKernel δ u w) ≤
      Real.sqrt (a + b - 2 * Real.sqrt a * Real.sqrt b * wfrKernel δ u v) +
        Real.sqrt (b + c - 2 * Real.sqrt b * Real.sqrt c * wfrKernel δ v w) := by
  have h := wfrConeDist_triangle hδ (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    (Real.sqrt_nonneg c) u v w
  rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc] at h

private lemma exists_glued_triple_measure {N : Type*} [MeasurableSpace N] [StandardBorelSpace N]
    (γ₁ σ₀ : Measure (N × N)) [IsFiniteMeasure σ₀]
    (hmargin : γ₁.map Prod.snd = σ₀.map Prod.fst) :
    ∃ τ : Measure (N × N × N),
      IsFiniteMeasure τ ∧
        τ.map (fun t ↦ (t.1, t.2.1)) = γ₁ ∧ τ.map Prod.snd = σ₀ := by
  obtain ⟨τ, hτ₁₂, hτ₂₃⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right γ₁ σ₀ hmargin
  have hπ₁₂_eq : (Prod.map id Prod.fst : N × N × N → N × N) = fun t ↦ (t.1, t.2.1) :=
    funext fun ⟨_, _, _⟩ ↦ rfl
  rw [hπ₁₂_eq] at hτ₁₂
  change τ.map Prod.snd = σ₀ at hτ₂₃
  refine ⟨τ, ⟨?_⟩, hτ₁₂, hτ₂₃⟩
  rw [show τ univ = σ₀ univ by rw [← hτ₂₃, Measure.map_apply measurable_snd .univ, preimage_univ]]
  exact measure_lt_top σ₀ univ

private lemma exists_lebesgue_glued_decomp {α N : Type*} [MeasurableSpace α]
    [PseudoMetricSpace N] [MeasurableSpace N] [OpensMeasurableSpace (N × N)]
    (δ : ℝ) (γ₀ γ₁ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {τ : Measure α} {π : α → N × N} (hπ : Measurable π) (hτ : τ.map π = γ₁) :
    ∃ (γ₀_ac γ₀_sing : Measure (N × N)) (h₀ : N × N → ℝ≥0∞),
      IsFiniteMeasure γ₀_ac ∧ IsFiniteMeasure γ₀_sing ∧
      γ₀_ac + γ₀_sing = γ₀ ∧ Measurable h₀ ∧
      (τ.withDensity fun t ↦ h₀ (π t)).map π = γ₀_ac ∧
      Integrable (fun t ↦ (h₀ (π t)).toReal) τ ∧
      ∫ t, (h₀ (π t)).toReal ∂τ = γ₀_ac.real univ ∧
      wfrFunctional δ γ₀ γ₁ = 4 * δ ^ 2 * (γ₀_sing.real univ +
        ∫ t, Real.sqrt ((h₀ (π t)).toReal + 1 -
          2 * Real.sqrt (h₀ (π t)).toReal * Real.sqrt 1 * wfrKernel δ (π t).1 (π t).2) ^ 2 ∂τ) := by
  set A := {z : N × N | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}
  have hA : MeasurableSet A := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  set γ₀_ac := γ₀.restrict A; set γ₀_sing := γ₀.restrict Aᶜ
  have hγ₀_ac : γ₀_ac ≪ γ₁ := restrict_rnDeriv_pos_ac γ₀ γ₁
  set h₀ := γ₀_ac.rnDeriv γ₁
  have hh₀ : Measurable h₀ := Measure.measurable_rnDeriv _ _
  refine ⟨γ₀_ac, γ₀_sing, h₀, inferInstance, inferInstance,
    Measure.restrict_add_restrict_compl hA, hh₀, ?_, ?_, ?_, ?_⟩
  · ext s hs
    rw [Measure.map_apply hπ hs, withDensity_apply _ (hs.preimage hπ)]
    change ∫⁻ t in π ⁻¹' s, h₀ (π t) ∂τ = γ₀_ac s
    rw [← setLIntegral_map hs hh₀ hπ, hτ, ← withDensity_apply _ hs,
      Measure.withDensity_rnDeriv_eq γ₀_ac γ₁ hγ₀_ac]
  · exact (show Integrable (fun z ↦ (h₀ z).toReal) (τ.map π) by
      rw [hτ]; exact Measure.integrable_toReal_rnDeriv).comp_measurable hπ
  · have h := integral_map (μ := τ) hπ.aemeasurable hh₀.ennreal_toReal.aestronglyMeasurable
    rw [hτ] at h; rw [← h]; simpa [Measure.real] using Measure.integral_toReal_rnDeriv hγ₀_ac
  · rw [wfrFunctional_eq_sing_add_integral_ac δ γ₀ γ₁]; congr 2
    have hm : Measurable fun z : N × N ↦ (h₀ z).toReal + 1 -
        2 * Real.sqrt (h₀ z).toReal * wfrKernel δ z.1 z.2 :=
      (hh₀.ennreal_toReal.add measurable_const).sub
        ((measurable_const.mul hh₀.ennreal_toReal.sqrt).mul (measurable_wfrKernel δ))
    have hmap := integral_map (μ := τ) hπ.aemeasurable hm.aestronglyMeasurable
    rw [hτ] at hmap; rw [hmap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.sq_sqrt (quad_wfrKernel_nonneg δ ENNReal.toReal_nonneg zero_le_one (π t).1 (π t).2),
      Real.sqrt_one, mul_one]

private lemma wfrDist_le_sqrt_add_sqrt_of_glued {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) {μ ν ρ : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {γ₀ γ₁ σ₀ σ₁ : Measure (N × N)}
    (hγ : IsSemiCoupling γ₀ γ₁ μ ν) (hσ : IsSemiCoupling σ₀ σ₁ ν ρ)
    (τ : Measure (N × N × N)) [IsFiniteMeasure τ]
    (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (hτ₂₃ : τ.map Prod.snd = σ₀) :
    wfrDist δ μ ρ ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁) + Real.sqrt (wfrFunctional δ σ₀ σ₁) := by
  have : IsFiniteMeasure γ₀ := hγ.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure σ₀ := hσ.isFiniteMeasure_fst
  have : IsFiniteMeasure σ₁ := hσ.isFiniteMeasure_snd
  have hπ₁₂ : Measurable (fun t : N × N × N ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₂₃ : Measurable (Prod.snd : N × N × N → N × N) := measurable_snd
  have hπ₁₃ : Measurable (fun t : N × N × N ↦ (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  obtain ⟨γ₀_ac, γ₀_sing, h₀, hfin_γac, hfin_γsing, hγ_split, hh₀, hτ₀_map, hint_a, ha_mass, hF₁⟩ :=
    exists_lebesgue_glued_decomp δ γ₀ γ₁ hπ₁₂ hτ₁₂
  obtain ⟨σ₁_ac, σ₁_sing, h₁, hfin_σac, hfin_σsing, hσ_split, hh₁, hτ₂_map, hint_c, hc_mass,
      hF₂'⟩ :=
    exists_lebesgue_glued_decomp δ σ₁ σ₀ hπ₂₃ hτ₂₃
  obtain ⟨η₀, η₁, hsc_η, hη_le⟩ := exists_glued_semiCoupling_le hδ
    (by rw [hγ_split, hγ.1]) (by rw [hσ_split, hσ.2])
    hh₀ hh₁ hτ₀_map hτ₂_map hint_a hint_c ha_mass hc_mass
  let a : N × N × N → ℝ := fun t ↦ (h₀ (t.1, t.2.1)).toReal
  let c : N × N × N → ℝ := fun t ↦ (h₁ (t.2.1, t.2.2)).toReal
  let d₁₂ : N × N × N → ℝ := fun t ↦
    Real.sqrt (a t + 1 - 2 * Real.sqrt (a t) * Real.sqrt 1 * wfrKernel δ t.1 t.2.1)
  let d₂₃ : N × N × N → ℝ := fun t ↦
    Real.sqrt (1 + c t - 2 * Real.sqrt 1 * Real.sqrt (c t) * wfrKernel δ t.2.1 t.2.2)
  let d₁₃ : N × N × N → ℝ := fun t ↦
    Real.sqrt (a t + c t - 2 * Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2)
  have hF₂ : wfrFunctional δ σ₀ σ₁ = 4 * δ ^ 2 * (σ₁_sing.real univ + ∫ t, d₂₃ t ^ 2 ∂τ) := by
    rw [wfrFunctional_comm δ σ₀ σ₁, hF₂']; congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [d₂₃, c]; congr 2; ring
  have hma : Measurable a := (hh₀.comp hπ₁₂).ennreal_toReal
  have hmc : Measurable c := (hh₁.comp hπ₂₃).ennreal_toReal
  have hmd₁₂ : Measurable d₁₂ := ((hma.add measurable_const).sub
    (((measurable_const.mul hma.sqrt).mul measurable_const).mul
      ((measurable_wfrKernel δ).comp hπ₁₂))).sqrt
  have hmd₂₃ : Measurable d₂₃ := ((measurable_const.add hmc).sub
    (((measurable_const.mul measurable_const).mul hmc.sqrt).mul
      ((measurable_wfrKernel δ).comp hπ₂₃))).sqrt
  have hint_d₁₂_sq : Integrable (fun t ↦ d₁₂ t ^ 2) τ :=
    integrable_quad_wfrKernel τ δ a (fun _ ↦ 1) (fun t ↦ (t.1, t.2.1))
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one)
      hint_a (integrable_const 1) hma measurable_const hπ₁₂
  have hint_d₂₃_sq : Integrable (fun t ↦ d₂₃ t ^ 2) τ :=
    integrable_quad_wfrKernel τ δ (fun _ ↦ 1) c Prod.snd
      (fun _ ↦ zero_le_one) (fun _ ↦ ENNReal.toReal_nonneg)
      (integrable_const 1) hint_c measurable_const hmc hπ₂₃
  have hint_d₁₃_sq : Integrable (fun t ↦ d₁₃ t ^ 2) τ :=
    integrable_quad_wfrKernel τ δ a c (fun t ↦ (t.1, t.2.2))
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      hint_a hint_c hma hmc hπ₁₃
  have hmink := l2_triangle_sq τ d₁₂ d₂₃ d₁₃
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun t ↦ wfrConeDist_triangle_sqrt hδ ENNReal.toReal_nonneg zero_le_one
      ENNReal.toReal_nonneg t.1 t.2.1 t.2.2)
    hmd₁₂ hmd₂₃ hint_d₁₂_sq hint_d₂₃_sq hint_d₁₃_sq
  have hd₁₃_eq : ∫ t, d₁₃ t ^ 2 ∂τ = ∫ t, (a t + c t -
      2 * Real.sqrt (a t) * Real.sqrt (c t) * wfrKernel δ t.1 t.2.2) ∂τ :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      Real.sq_sqrt (quad_wfrKernel_nonneg δ ENNReal.toReal_nonneg ENNReal.toReal_nonneg t.1 t.2.2))
  have hη_le' : wfrFunctional δ η₀ η₁ ≤
      4 * δ ^ 2 * (γ₀_sing.real univ + σ₁_sing.real univ + ∫ t, d₁₃ t ^ 2 ∂τ) :=
    hη_le.trans_eq (congrArg (fun x ↦ 4 * δ ^ 2 * (γ₀_sing.real univ + σ₁_sing.real univ + x))
      hd₁₃_eq.symm)
  exact (wfrDist_le_sqrt_wfrFunctional δ hsc_η).trans
    ((Real.sqrt_le_sqrt hη_le').trans
      (sqrt_four_mul_sq_add_le hδ hF₁ hF₂ hmink measureReal_nonneg measureReal_nonneg
        (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (d₁₂ t))
        (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (d₂₃ t))))

private lemma wfrDist_le_sqrt_add_sqrt_of_semiCouplings {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [StandardBorelSpace N]
    {δ : ℝ} (hδ : 0 < δ) {μ ν ρ : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {γ₀ γ₁ σ₀ σ₁ : Measure (N × N)}
    (hγ : IsSemiCoupling γ₀ γ₁ μ ν) (hσ : IsSemiCoupling σ₀ σ₁ ν ρ) :
    wfrDist δ μ ρ ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁) + Real.sqrt (wfrFunctional δ σ₀ σ₁) := by
  have : IsFiniteMeasure σ₀ := hσ.isFiniteMeasure_fst
  obtain ⟨τ, hfin, hτ₁₂, hτ₂₃⟩ :=
    exists_glued_triple_measure γ₁ σ₀ (hγ.2.trans hσ.1.symm)
  exact wfrDist_le_sqrt_add_sqrt_of_glued hδ hγ hσ τ hτ₁₂ hτ₂₃

/-- **Triangle inequality for `MeasureTheory.wfrDist`**: on any second-countable standard Borel
pseudometric space, `wfrDist δ μ ρ ≤ wfrDist δ μ ν + wfrDist δ ν ρ` for all finite measures
`μ, ν, ρ` and `0 < δ`. -/
theorem wfrDist_triangle {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [StandardBorelSpace N] {δ : ℝ} (hδ : 0 < δ)
    (μ ν ρ : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    wfrDist δ μ ρ ≤ wfrDist δ μ ν + wfrDist δ ν ρ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : sInf {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r} <
      (wfrDist δ μ ν + ε / 2) ^ 2 := by
    rw [← wfrDist_sq_eq_sInf]; nlinarith [wfrDist_nonneg δ μ ν]
  have hlt₂ : sInf {r : ℝ | ∃ σ₀ σ₁, IsSemiCoupling σ₀ σ₁ ν ρ ∧ wfrFunctional δ σ₀ σ₁ = r} <
      (wfrDist δ ν ρ + ε / 2) ^ 2 := by
    rw [← wfrDist_sq_eq_sInf]; nlinarith [wfrDist_nonneg δ ν ρ]
  obtain ⟨_, ⟨γ₀, γ₁, hγ, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (wfrFunctional_set_nonempty δ μ ν) hlt₁
  obtain ⟨_, ⟨σ₀, σ₁, hσ, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (wfrFunctional_set_nonempty δ ν ρ) hlt₂
  have h1 : Real.sqrt (wfrFunctional δ γ₀ γ₁) ≤ wfrDist δ μ ν + ε / 2 :=
    (Real.sqrt_le_sqrt hr₁.le).trans_eq (Real.sqrt_sq (by linarith [wfrDist_nonneg δ μ ν]))
  have h2 : Real.sqrt (wfrFunctional δ σ₀ σ₁) ≤ wfrDist δ ν ρ + ε / 2 :=
    (Real.sqrt_le_sqrt hr₂.le).trans_eq (Real.sqrt_sq (by linarith [wfrDist_nonneg δ ν ρ]))
  linarith [wfrDist_le_sqrt_add_sqrt_of_semiCouplings hδ hγ hσ]

end Triangle

end MeasureTheory
