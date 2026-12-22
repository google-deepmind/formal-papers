module

public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Beta.Symmetric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Exact Spherical Integrals, Spherical Caps, and Poisson–Szegő Cap Formulas

Exact Gamma/Beta spherical integrals on `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` under
`TauCeti.Probability.uniformSphereMeasure`, polar-angle parametrization of open spherical caps via
`TauCeti.inverseRegularizedIncompleteBeta`, and explicit planar (`n = 1`) and higher-dimensional
(`n ≥ 2`) spherical-coordinate integral formulas for the Poisson–Szegő kernel over a spherical cap.

## Main declarations

* `PaperLib.Complex.integral_abs_re_inner_uniformSphereMeasure`,
  `PaperLib.Complex.two_mul_nat_mul_gamma_div_eq`, `PaperLib.Complex.schwarzPickConstant_one`:
  first absolute moment of `η ↦ |(⟪η, v⟫_ℂ).re|` on `S^{2n-1}` and Gamma constant identities.
* `PaperLib.Complex.sphericalCap`, `PaperLib.Complex.sphericalCap_def`,
  `PaperLib.Complex.mem_sphericalCap_iff`, `PaperLib.Complex.isOpen_sphericalCap`,
  `PaperLib.Complex.measurableSet_sphericalCap`,
  `PaperLib.Complex.measure_sphericalCap_boundary_eq_zero`,
  `PaperLib.Complex.measure_sphericalCap_eq`: open spherical cap API, null boundary measure, and
  regularized incomplete Beta measure formula.
* `PaperLib.Complex.sphericalCapAngle`, `PaperLib.Complex.sphericalCapAngle_def`,
  `PaperLib.Complex.sphericalCapAngle_mem_Icc`, `PaperLib.Complex.sphericalCapAngle_mem_Ioo`,
  `PaperLib.Complex.cos_sphericalCapAngle`,
  `PaperLib.Complex.measure_sphericalCap_sphericalCapAngle`,
  `PaperLib.Complex.measureReal_sphericalCap_sphericalCapAngle`,
  `PaperLib.Complex.sphericalCapAngle_half`, `PaperLib.Complex.sphericalCapAngle_one`:
  polar-angle quantile parametrization of prescribed-measure caps.
* `PaperLib.Complex.two_mul_integral_indicator_sphericalCap_poissonSzegoKernel_one`,
  `PaperLib.Complex.planar_cap_poisson_half`: closed-form planar (`n = 1`) Poisson–Szegő cap
  integral.
* `PaperLib.Complex.map_re_im_inner_uniformSphereMeasure`,
  `PaperLib.Complex.two_mul_integral_indicator_sphericalCap_poissonSzegoKernel_higher`: joint Beta
  law of `(Re ⟪u, w⟫_ℂ, Im ⟪u, w⟫_ℂ)` and higher-dimensional (`n ≥ 2`) two-angle
  spherical-coordinate formula for the Poisson–Szegő cap integral.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Private Euclidean and Beta helpers -/

section Helpers

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

private lemma two_le_finrank_real_euclideanSpace_complex (n : ℕ) [NeZero n] :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [finrank_real_euclideanSpace_complex]; omega

private lemma shape_pos (n : ℕ) [NeZero n] : (0 : ℝ) < ((2 * n : ℝ) - 1) / 2 := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  linarith

private lemma real_inner_eq_re_complex_inner {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.inner, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

private lemma measurable_re_inner_sphere {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (inner ℂ v (w : EuclideanSpace ℂ (Fin n))).re) :=
  (Complex.continuous_re.comp ((innerSL ℂ v).continuous.comp continuous_subtypeVal)).measurable

private lemma map_re_inner_uniformSphereMeasure {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℂ (Fin n)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          (inner ℂ v (w : EuclideanSpace ℂ (Fin n))).re) =
      (betaMeasure (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2)).map
        (fun x ↦ ‖v‖ * (-1 + 2 * x)) := by
  have h := TauCeti.Probability.map_inner_uniformSphereMeasure
    (two_le_finrank_real_euclideanSpace_complex n) v
  simp only [finrank_real_euclideanSpace_complex, Nat.cast_mul, Nat.cast_ofNat] at h
  simpa only [real_inner_eq_re_complex_inner] using h

private lemma integral_map_centered_betaMeasure_eq_integral_cos {a : ℝ} (ha : 0 < a)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂((betaMeasure a a).map (fun t ↦ -1 + 2 * t)) =
      (beta (1 / 2) a)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ (2 * a - 1) := by
  have hb_pos : 0 < beta (1 / 2) a := beta_pos (by norm_num) ha
  let w : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a)
  have hw_meas : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hw_lt : ∀ᵐ z ∂(volume : Measure ℝ), w z < ⊤ := ae_of_all _ fun z ↦ by
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [w, hz]
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  have h1 : ∫ z, (w z).toReal • f z =
      (beta (1 / 2) a)⁻¹ * ∫ z in Ioo (-1 : ℝ) 1, (1 - z ^ 2) ^ (a - 1) * f z := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · have hnn : 0 ≤ (1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a :=
        div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) hb_pos.le
      simp only [w, indicator_of_mem hz, ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring
    · simp [w, indicator_of_notMem hz]
  rw [h1]; congr 1
  have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [Real.cos_pi] using
          Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      · simpa [Real.cos_zero] using
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    · intro hx
      exact ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩,
        Real.cos_arccos hx.1.le hx.2.le⟩
  have hinj : InjOn Real.cos (Ioo 0 Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 Real.pi) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [smul_eq_mul, abs_neg, abs_of_pos hsin, hsq,
    ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le]
  have hpow : Real.sin θ * Real.sin θ ^ ((2 : ℕ) * (a - 1)) = Real.sin θ ^ (2 * a - 1) := by
    calc Real.sin θ * Real.sin θ ^ ((2 : ℕ) * (a - 1))
        = Real.sin θ ^ (1 : ℝ) * Real.sin θ ^ ((2 : ℕ) * (a - 1)) := by rw [Real.rpow_one]
      _ = Real.sin θ ^ (2 * a - 1) := by rw [← Real.rpow_add hsin]; congr 1; push_cast; ring
  linear_combination f (Real.cos θ) * hpow

end Helpers

/-! ### Part 1: Exact first absolute moment on `S^{2n-1}` -/

section FirstAbsoluteMoment

/-- **Exact first absolute moment of a linear functional on `S^{2n-1}`**: for any `n ≥ 1` and
`v ∈ EuclideanSpace ℂ (Fin n)`, the spherical average of `|(⟪η, v⟫_ℂ).re|` under the uniform
probability measure on `Metric.sphere 0 1` equals `‖v‖ * Γ(n) / (√π * Γ(n + 1/2))`. -/
theorem integral_abs_re_inner_uniformSphereMeasure {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℂ (Fin n)) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        |(inner ℂ (η : EuclideanSpace ℂ (Fin n)) v).re|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ‖v‖ * (Real.Gamma n / (Real.sqrt Real.pi * Real.Gamma (n + 1 / 2))) := by
  let a : ℝ := ((2 * n : ℝ) - 1) / 2
  have ha : 0 < a := shape_pos n
  have hsymm : ∀ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      |(inner ℂ (η : EuclideanSpace ℂ (Fin n)) v).re| =
        |(inner ℂ v (η : EuclideanSpace ℂ (Fin n))).re| := fun η ↦ by
    rw [← inner_conj_symm, Complex.conj_re]
  simp_rw [hsymm]
  rw [← integral_map (measurable_re_inner_sphere v).aemeasurable
      continuous_abs.aestronglyMeasurable,
    map_re_inner_uniformSphereMeasure]
  have hmap_comp : (betaMeasure a a).map (fun x ↦ ‖v‖ * (-1 + 2 * x)) =
      ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)).map (fun z ↦ ‖v‖ * z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap_comp, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable,
    show (fun z : ℝ ↦ |‖v‖ * z|) = fun z ↦ ‖v‖ * |z| by ext z; rw [abs_mul, abs_norm],
    integral_const_mul]
  have hmoment := TauCeti.Probability.integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure
    (a := a) (q := 1) (r := 0) ha (by norm_num) (by linarith)
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, add_zero] at hmoment
  rw [hmoment, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]; congr 1
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h1a : 1 + a = (n : ℝ) + 1 / 2 := by dsimp only [a]; ring
  have hha : (1 / 2 : ℝ) + a = (n : ℝ) := by dsimp only [a]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hGnh : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one, Real.Gamma_one_half_eq,
    h1a, hha]
  field_simp [hGa, hGn, hGnh, hpi]

/-- Gamma recurrence form of the spherical first-moment constant:
`2 n * Γ(n) / (√π * Γ(n + 1/2)) = 2 Γ(n + 1) / (√π * Γ(n + 1/2))`. -/
theorem two_mul_nat_mul_gamma_div_eq (n : ℕ) [NeZero n] :
    2 * (n : ℝ) * (Real.Gamma n / (Real.sqrt Real.pi * Real.Gamma (n + 1 / 2))) =
      2 * Real.Gamma (n + 1) / (Real.sqrt Real.pi * Real.Gamma (n + 1 / 2)) := by
  rw [Real.Gamma_add_one (Nat.cast_ne_zero.mpr (NeZero.ne n))]; ring

/-- Planar (`n = 1`) specialization of the Schwarz–Pick spherical-moment constant:
`2 Γ(2) / (√π * Γ(3/2)) = 4 / π`. -/
theorem schwarzPickConstant_one :
    2 * Real.Gamma (1 + 1 : ℝ) / (Real.sqrt Real.pi * Real.Gamma (1 + 1 / 2 : ℝ)) =
      4 / Real.pi := by
  rw [Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0), Real.Gamma_one,
    show (1 + 1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero]; linarith [hsq]

end FirstAbsoluteMoment

/-! ### Part 2: Spherical caps and polar-angle parametrization -/

section SphericalCaps

/-- The open spherical cap centered at `u ∈ EuclideanSpace ℂ (Fin n)` of angular radius `α`:
`{w ∈ S^{2n-1} | cos α < Re ⟪u, w⟫_ℂ}`. -/
def sphericalCap {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (α : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  {w | Real.cos α < (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re}

/-- Unfolding equation for `PaperLib.Complex.sphericalCap`. -/
theorem sphericalCap_def {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (α : ℝ) :
    sphericalCap u α =
      {w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
        Real.cos α < (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re} := by rfl

@[simp, grind =]
theorem mem_sphericalCap_iff {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} {α : ℝ}
    {w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1} :
    w ∈ sphericalCap u α ↔ Real.cos α < (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re :=
  Iff.rfl

/-- Every spherical cap `sphericalCap u α` is open in the unit sphere. -/
theorem isOpen_sphericalCap {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (α : ℝ) :
    IsOpen (sphericalCap u α) :=
  isOpen_lt continuous_const
    (Complex.continuous_re.comp ((innerSL ℂ u).continuous.comp continuous_subtypeVal))

/-- Every spherical cap `sphericalCap u α` is Borel-measurable in the unit sphere. -/
theorem measurableSet_sphericalCap {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (α : ℝ) :
    MeasurableSet (sphericalCap u α) :=
  (isOpen_sphericalCap u α).measurableSet

/-- Any hyperplane slice `{w ∈ S^{2n-1} | Re ⟪u, w⟫_ℂ = t}` with `‖u‖ = 1` has uniform sphere
measure zero. -/
theorem measure_sphericalCap_boundary_eq_zero {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
        {w | (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re = t} = 0 := by
  have hset : {w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re = t} =
      (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re) ⁻¹' {t} := rfl
  rw [hset, ← Measure.map_apply (measurable_re_inner_sphere u) (measurableSet_singleton t),
    map_re_inner_uniformSphereMeasure, hu,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hpre : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) ⁻¹' {t} = {(t + 1) / 2} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, one_mul]
    constructor <;> intro h <;> linarith
  rw [hpre, betaMeasure, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

/-- Exact uniform sphere measure of an open spherical cap of angular radius `α` around a unit
vector `u`, expressed via `TauCeti.regularizedIncompleteBeta`. -/
theorem measure_sphericalCap_eq {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) (α : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) (sphericalCap u α) =
      ENNReal.ofReal (1 - TauCeti.regularizedIncompleteBeta (((2 * n : ℝ) - 1) / 2)
        (((2 * n : ℝ) - 1) / 2) ((Real.cos α + 1) / 2)) := by
  let a : ℝ := ((2 * n : ℝ) - 1) / 2
  have ha : 0 < a := shape_pos n
  have := isProbabilityMeasureBeta ha ha
  have hset : sphericalCap u α =
      (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re) ⁻¹' Ioi (Real.cos α) := rfl
  rw [hset, ← Measure.map_apply (measurable_re_inner_sphere u) measurableSet_Ioi,
    map_re_inner_uniformSphereMeasure, hu, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) ⁻¹' Ioi (Real.cos α) = Ioi ((Real.cos α + 1) / 2) := by
    ext x; simp only [mem_preimage, mem_Ioi, one_mul]; constructor <;> intro h <;> linarith
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((betaMeasure a a).real (Ioi ((Real.cos α + 1) / 2))) = _
  rw [TauCeti.Probability.measureReal_Ioi_betaMeasure ha ha]

/-- The polar angle `α ∈ [0, π]` whose open spherical cap in `S^{2n-1}` has normalized uniform
sphere measure `c ∈ (0, 1)`. -/
noncomputable def sphericalCapAngle (n : ℕ) (c : ℝ) : ℝ :=
  Real.arccos (-1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
    (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2) (1 - c))

/-- Unfolding equation for `PaperLib.Complex.sphericalCapAngle`. -/
theorem sphericalCapAngle_def (n : ℕ) (c : ℝ) :
    sphericalCapAngle n c =
      Real.arccos (-1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
        (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2) (1 - c)) := by rfl

/-- `sphericalCapAngle n c` always lies in `[0, π]`. -/
theorem sphericalCapAngle_mem_Icc (n : ℕ) (c : ℝ) :
    sphericalCapAngle n c ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- For `n ≥ 1` and `c ∈ (0, 1)`, `sphericalCapAngle n c` lies strictly in `(0, π)`. -/
theorem sphericalCapAngle_mem_Ioo {n : ℕ} [NeZero n] {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    sphericalCapAngle n c ∈ Set.Ioo 0 Real.pi := by
  have hi := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (shape_pos n) (shape_pos n)
    (by linarith [hc.2] : 0 < 1 - c) (by linarith [hc.1] : 1 - c < 1)
  rw [sphericalCapAngle_def]
  exact ⟨Real.arccos_pos.mpr (by linarith [hi.2]), Real.arccos_lt_pi.mpr (by linarith [hi.1])⟩

/-- Cosine of `sphericalCapAngle n c` for `n ≥ 1` and `c ∈ (0, 1)`. -/
theorem cos_sphericalCapAngle {n : ℕ} [NeZero n] {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    Real.cos (sphericalCapAngle n c) =
      -1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
        (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2) (1 - c) := by
  have hi := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (shape_pos n) (shape_pos n)
    (by linarith [hc.2] : 0 < 1 - c) (by linarith [hc.1] : 1 - c < 1)
  rw [sphericalCapAngle_def, Real.cos_arccos (by linarith [hi.1]) (by linarith [hi.2])]

/-- The spherical cap of polar angle `sphericalCapAngle n c` has uniform sphere measure
`ENNReal.ofReal c` for `n ≥ 1`, `‖u‖ = 1`, and `c ∈ (0, 1)`. -/
theorem measure_sphericalCap_sphericalCapAngle {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
        (sphericalCap u (sphericalCapAngle n c)) = ENNReal.ofReal c := by
  rw [measure_sphericalCap_eq hu, cos_sphericalCapAngle hc,
    show (-1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
      (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2) (1 - c) + 1) / 2 =
      TauCeti.inverseRegularizedIncompleteBeta
        (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2) (1 - c) by ring,
    TauCeti.regularizedIncompleteBeta_inverse (shape_pos n) (shape_pos n) (by linarith [hc.2])
      (by linarith [hc.1]), sub_sub_cancel]

/-- Real-valued version of `measure_sphericalCap_sphericalCapAngle`. -/
theorem measureReal_sphericalCap_sphericalCapAngle {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).real
        (sphericalCap u (sphericalCapAngle n c)) = c := by
  rw [Measure.real, measure_sphericalCap_sphericalCapAngle hu hc, ENNReal.toReal_ofReal hc.1.le]

/-- A hemisphere (`c = 1/2`) has polar angle `π / 2` in every dimension `n ≥ 1`. -/
theorem sphericalCapAngle_half (n : ℕ) [NeZero n] :
    sphericalCapAngle n (1 / 2) = Real.pi / 2 := by
  have ha := shape_pos n
  have hsym := TauCeti.regularizedIncompleteBeta_symm ha ha (1 / 2)
  have hhalf : TauCeti.regularizedIncompleteBeta (((2 * n : ℝ) - 1) / 2)
      (((2 * n : ℝ) - 1) / 2) (1 / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsym; linarith
  have hinv : TauCeti.inverseRegularizedIncompleteBeta (((2 * n : ℝ) - 1) / 2)
      (((2 * n : ℝ) - 1) / 2) (1 / 2) = 1 / 2 := by
    conv_lhs => rw [← hhalf]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha ha
      (by norm_num) (by norm_num)
  rw [sphericalCapAngle_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hinv]; norm_num

/-- In complex dimension `n = 1`, the arcsine law gives `sphericalCapAngle 1 c = π * c` for all
`c ∈ (0, 1)`. -/
theorem sphericalCapAngle_one {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    sphericalCapAngle 1 c = Real.pi * c := by
  have hhalf : ((2 * (1 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have hG : ∀ x ∈ Icc (0 : ℝ) 1,
      TauCeti.regularizedIncompleteBeta (1 / 2) (1 / 2) x =
        1 - Real.arccos (-1 + 2 * x) / Real.pi := by
    let g : ℝ → ℝ := fun x ↦
      TauCeti.regularizedIncompleteBeta (1 / 2) (1 / 2) x -
        (1 - Real.arccos (-1 + 2 * x) / Real.pi)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      ((TauCeti.continuous_regularizedIncompleteBeta (by norm_num) (1 / 2)).sub
        (continuous_const.sub ((Real.continuous_arccos.comp
          (continuous_const.add (continuous_const.mul continuous_id))).div_const _))).continuousOn
    have hbeta : beta (1 / 2) (1 / 2) = Real.pi := by
      rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        Real.mul_self_sqrt Real.pi_pos.le]
    have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := fun x hx ↦ by
      have h1 := TauCeti.hasDerivAt_regularizedIncompleteBeta (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) hx.1 hx.2
      have hlin : HasDerivAt (fun t : ℝ ↦ -1 + 2 * t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add (-1)
      have h2 := (((Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).comp x
        hlin).div_const Real.pi).const_sub 1
      refine (h1.sub h2).congr_deriv ?_
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hsqrt : Real.sqrt (1 - (-1 + 2 * x) ^ 2) = 2 * (Real.sqrt x * Real.sqrt (1 - x)) := by
        rw [show 1 - (-1 + 2 * x) ^ 2 = 4 * (x * (1 - x)) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_mul hx0.le,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hpowx : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]
      have hpow1x : (1 - x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - x))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg h1x.le, Real.sqrt_eq_rpow]
      rw [hbeta, hsqrt, hpowx, hpow1x]
      have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      have hs1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
      field_simp [hsx, hs1x, Real.pi_ne_zero]; ring
    intro x hx
    have hconst : g x = g 0 := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · rfl
      · obtain ⟨y, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hxpos
          (hg_cont.mono (Icc_subset_Icc_right hx.2))
          (fun y hy ↦ hg_deriv y ⟨hy.1, hy.2.trans_le hx.2⟩)
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hxpos.ne')
        linarith
    have h0 : g 0 = 0 := by
      simp [g, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos, Real.arccos_neg_one]
    linarith [hconst, h0]
  have hi := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by linarith [hc.2] : 0 < 1 - c) (by linarith [hc.1] : 1 - c < 1)
  have heq := hG _ ⟨hi.1.le, hi.2.le⟩
  rw [TauCeti.regularizedIncompleteBeta_inverse (by norm_num) (by norm_num)
    (by linarith [hc.2]) (by linarith [hc.1])] at heq
  rw [sphericalCapAngle_def, hhalf]
  have hdiv : Real.arccos (-1 + 2 *
      TauCeti.inverseRegularizedIncompleteBeta (1 / 2) (1 / 2) (1 - c)) / Real.pi = c := by
    linarith
  rw [div_eq_iff Real.pi_ne_zero] at hdiv; linarith

end SphericalCaps

/-! ### Part 3: Explicit planar (`n = 1`) Poisson–Szegő cap integral -/

section PlanarCapIntegral

private lemma integral_uniformSphereMeasure_fin1 {u : EuclideanSpace ℂ (Fin 1)} (hu : ‖u‖ = 1)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 → ℝ) :
    ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 1)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        f ⟨(Complex.exp ((θ : ℂ) * Complex.I)) • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, hu, mul_one,
            Complex.norm_exp_ofReal_mul_I]⟩ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hu0_ne : u 0 ≠ 0 := norm_ne_zero_iff.mp <| by
    have h1 := EuclideanSpace.norm_eq u
    rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg (u 0))] at h1; linarith
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
    { toFun := fun z ↦ z • u
      invFun := fun w ↦ w 0 / u 0
      map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ u
      map_smul' := fun r z ↦ by simp only [RingHom.id_apply, Complex.real_smul, mul_smul]; rfl
      left_inv := fun z ↦ by change z * u 0 / u 0 = z; exact mul_div_cancel_right₀ z hu0_ne
      right_inv := fun w ↦ by
        ext i; fin_cases i; change w 0 / u 0 * u 0 = w 0; exact div_mul_cancel₀ _ hu0_ne
      norm_map' := fun z ↦ by change ‖z • u‖ = ‖z‖; rw [norm_smul, hu, mul_one] }
  let es : Metric.sphere (0 : ℂ) 1 ≃ᵐ Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 :=
    { toFun := Subtype.map e fun z hz ↦ by simpa using hz
      invFun := Subtype.map e.symm fun w hw ↦ by simpa using hw
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w)
      measurable_toFun := (e.continuous.measurable.comp measurable_subtypeVal).subtype_mk
      measurable_invFun := (e.symm.continuous.measurable.comp measurable_subtypeVal).subtype_mk }
  have hmap1 : (TauCeti.Probability.uniformSphereMeasure ℂ).map es =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 1)) :=
    e.map_uniformSphereMeasure
  let h : AddCircle (2 * Real.pi) ≃ₜ Metric.sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : AddCircle.haarAddCircle.map h.toMeasurableEquiv =
      TauCeti.Probability.uniformSphereMeasure ℂ :=
    TauCeti.Probability.map_homeomorphCircle'_haarAddCircle
  rw [← hmap1, es.measurableEmbedding.integral_map, ← hh,
    h.toMeasurableEquiv.measurableEmbedding.integral_map, AddCircle.integral_haarAddCircle,
    smul_eq_mul]
  congr 1
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  refine intervalIntegral.integral_congr fun θ _ ↦ congrArg f (Subtype.ext ?_)
  have hexp : ((h (θ : AddCircle (2 * Real.pi)) : Metric.sphere (0 : ℂ) 1) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    change ((Real.Angle.toCircle (θ : Real.Angle) : Circle) : ℂ) = _
    rw [Real.Angle.coe_toCircle, Complex.exp_mul_I, Real.Angle.cos_coe, Real.Angle.sin_coe,
      Complex.ofReal_cos, Complex.ofReal_sin]
  change e (h (θ : AddCircle (2 * Real.pi))) = _; simp [e, hexp]

/-- **Planar (`n = 1`) Poisson–Szegő integral over a spherical cap**: for `r ∈ [0, 1)`,
`α ∈ [0, π)`, and `‖u‖ = 1` in `EuclideanSpace ℂ (Fin 1)`,
`2 ∫_{cap(u, α)} P(r u, w) dσ(w) - 1 = (4 / π) arctan(((1 + r) / (1 - r)) tan(α / 2)) - 1`. -/
theorem two_mul_integral_indicator_sphericalCap_poissonSzegoKernel_one
    {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hα0 : 0 ≤ α) (hα1 : α < Real.pi)
    {u : EuclideanSpace ℂ (Fin 1)} (hu : ‖u‖ = 1) :
    2 * ∫ w, (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w) w
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 1)) - 1 =
      4 / Real.pi * Real.arctan ((1 + r) / (1 - r) * Real.tan (α / 2)) - 1 := by
  have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [integral_uniformSphereMeasure_fin1 hu]
  have hinner : ∀ θ : ℝ, inner ℂ u ((Complex.exp ((θ : ℂ) * Complex.I)) • u) =
      Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
  have hre : ∀ θ : ℝ, (inner ℂ u ((Complex.exp ((θ : ℂ) * Complex.I)) • u)).re = Real.cos θ :=
    fun θ ↦ by rw [hinner, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hker : ∀ θ : ℝ, poissonSzegoKernel (r • u) ((Complex.exp ((θ : ℂ) * Complex.I)) • u) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := fun θ ↦ by
    rw [poissonSzegoKernel_symm_inner, pow_one, norm_smul, Real.norm_of_nonneg hr0, hu, mul_one]
    congr 1
    have hru : inner ℂ (r • u) ((Complex.exp ((θ : ℂ) * Complex.I)) • u) =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [show (r : ℝ) • u = ((r : ℂ) • u) from rfl, inner_smul_left, hinner, conj_ofReal]
    rw [hru, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_mul_I,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_sub]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  let p : ℝ → ℝ := fun θ ↦ (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
  have hden_pos : ∀ θ : ℝ, 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := fun θ ↦ by
    have := Real.cos_le_one θ; nlinarith [sq_nonneg (1 - r)]
  have hp_cont : Continuous p := continuous_const.div
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
    fun θ ↦ (hden_pos θ).ne'
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
        (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w)
          ⟨(Complex.exp ((θ : ℂ) * Complex.I)) • u, by
            rw [mem_sphere_zero_iff_norm, norm_smul, hu, mul_one,
              Complex.norm_exp_ofReal_mul_I]⟩ = ∫ θ in (-α)..α, p θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith)]
    have hiff : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
        (Real.cos α < Real.cos θ) ↔ θ ∈ Ioo (-α) α := fun θ hθ ↦ by
      constructor
      · intro hlt
        have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        rw [← Real.cos_abs θ] at hlt
        refine abs_lt.mp (by_contra fun hge ↦ hlt.not_ge ?_)
        exact Real.strictAntiOn_cos.antitoneOn ⟨hα0, hα1.le⟩ ⟨abs_nonneg θ, habs_le⟩
          (not_lt.mp hge)
      · intro hθ'
        have habs_lt : |θ| < α := abs_lt.mpr hθ'
        rw [← Real.cos_abs θ]
        exact Real.strictAntiOn_cos ⟨abs_nonneg θ, habs_lt.le.trans hα1.le⟩ ⟨hα0, hα1.le⟩ habs_lt
    let wθ : ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 := fun θ ↦
      ⟨(Complex.exp ((θ : ℂ) * Complex.I)) • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, hu, mul_one, Complex.norm_exp_ofReal_mul_I]⟩
    have hsub : Ioo (-α) α ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ ↦
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    calc ∫ θ in Ioc (-Real.pi) Real.pi,
          (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w) (wθ θ)
      _ = ∫ θ in Ioc (-Real.pi) Real.pi, (Ioo (-α) α).indicator p θ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
          by_cases hm : θ ∈ Ioo (-α) α
          · have hcap : wθ θ ∈ sphericalCap u α := by
              rw [mem_sphericalCap_iff, hre]; exact (hiff θ hθ).mpr hm
            rw [indicator_of_mem hcap, indicator_of_mem hm, hker]
          · have hncap : wθ θ ∉ sphericalCap u α := by
              rw [mem_sphericalCap_iff, hre]; exact fun h ↦ hm ((hiff θ hθ).mp h)
            rw [indicator_of_notMem hncap, indicator_of_notMem hm]
      _ = ∫ θ in Ioo (-α) α, p θ := by
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
      _ = ∫ θ in Ioc (-α) α, p θ := integral_Ioc_eq_integral_Ioo.symm
  let F : ℝ → ℝ := fun θ ↦ 2 * Real.arctan ((1 + r) / (1 - r) * Real.tan (θ / 2))
  have hF_deriv : ∀ θ ∈ uIcc (-α) α, HasDerivAt F (p θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le (by linarith)] at hθ
    have hcos2_ne : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ := by
      have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      simpa only [Function.comp_def] using (Real.hasDerivAt_tan hcos2_ne).comp θ hd
    have h3 : HasDerivAt F
        (2 * (1 / (1 + ((1 + r) / (1 - r) * Real.tan (θ / 2)) ^ 2) *
          ((1 + r) / (1 - r) * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))) θ := by
      simpa only [F, Function.comp_def] using
        ((Real.hasDerivAt_arctan _).comp θ (h1.const_mul ((1 + r) / (1 - r)))).const_mul 2
    refine h3.congr_deriv ?_
    have hcos_double : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
    have htan_id : 1 + ((1 + r) / (1 - r) * Real.tan (θ / 2)) ^ 2 =
        (1 - 2 * r * Real.cos θ + r ^ 2) / ((1 - r) ^ 2 * Real.cos (θ / 2) ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, hcos_double]
      field_simp [h1r_ne, hcos2_ne]
      linear_combination (1 + r ^ 2) * Real.sin_sq_add_cos_sq (θ / 2)
    rw [htan_id, one_div, inv_div]; dsimp only [p]
    field_simp [h1r_ne, hcos2_ne, (hden_pos θ).ne']; ring
  have hFTC : ∫ θ in (-α)..α, p θ = F α - F (-α) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hp_cont.intervalIntegrable (-α) α)
  have hF_odd : F (-α) = -F α := by simp only [F, neg_div, Real.tan_neg, mul_neg, Real.arctan_neg]
  rw [hint_eq, hFTC, hF_odd, sub_neg_eq_add]; dsimp only [F]
  field_simp [Real.pi_ne_zero]; ring

/-- Hemispherical (`α = π / 2`) specialization of the planar Poisson–Szegő cap formula:
`(4 / π) arctan(((1 + r) / (1 - r)) tan(π / 4)) - 1 = (4 / π) arctan r` for `0 ≤ r < 1`. -/
theorem planar_cap_poisson_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    4 / Real.pi * Real.arctan ((1 + r) / (1 - r) * Real.tan (Real.pi / 2 / 2)) - 1 =
      4 / Real.pi * Real.arctan r := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one]
  have hlo : -(Real.pi / 2) < Real.arctan r + Real.pi / 4 := by
    linarith [Real.arctan_nonneg.mpr hr0, Real.pi_pos]
  have hhi : Real.arctan r + Real.pi / 4 < Real.pi / 2 := by
    have : Real.arctan r < Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hr1
    linarith
  have hadd : Real.tan (Real.arctan r + Real.pi / 4) = (1 + r) / (1 - r) := by
    have hcos_a : Real.cos (Real.arctan r) ≠ 0 := (Real.cos_arctan_pos r).ne'
    have hcos_4 : Real.cos (Real.pi / 4) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hsin_a : Real.sin (Real.arctan r) = r * Real.cos (Real.arctan r) := by
      have ht := Real.tan_arctan r; rwa [Real.tan_eq_sin_div_cos, div_eq_iff hcos_a] at ht
    have hsin_4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      have ht := Real.tan_pi_div_four
      rwa [Real.tan_eq_sin_div_cos, div_eq_iff hcos_4, one_mul] at ht
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsin_a, hsin_4]
    field_simp [hcos_a, hcos_4, (sub_pos.mpr hr1).ne']; ring
  rw [← hadd, Real.arctan_tan hlo hhi]; field_simp [Real.pi_ne_zero]; ring

end PlanarCapIntegral

/-! ### Part 4: Higher-dimensional (`n ≥ 2`) Poisson–Szegő cap integral -/

section HigherDimCapIntegral

private lemma map_prod_reassoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    (μ.prod (ν.prod ρ)).map
        ((MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm.trans
          ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
            (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm))) =
      (μ.prod ρ).prod ν := by
  let reassoc : α × (β × γ) ≃ᵐ (α × γ) × β :=
    (MeasurableEquiv.prodAssoc).symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
        (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm))
  have hswap : μ.prod (ν.prod ρ) = (μ.prod (ρ.prod ν)).map (Prod.map id Prod.swap) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  have hcomp : (⇑reassoc ∘ Prod.map id Prod.swap) =
      ⇑(MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β)).symm := by
    ext ⟨x, y, z⟩ <;> rfl
  rw [hswap, Measure.map_map reassoc.measurable (measurable_id.prodMap measurable_swap),
    hcomp, ← Measure.prodAssoc_prod,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
  simp

private lemma sphereDirection_pair_eq_combine {m : ℕ} (hm : 2 ≤ m)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    {v : Fin (m + 1) → ℝ}
    (hv : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 v).2 ≠ 0) :
    let p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 v
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 p.2
    let a := p.1 / Real.sqrt (p.1 ^ 2 + ‖y‖ ^ 2)
    ((TauCeti.sphereDirection e (WithLp.toLp 2 v)).val ⟨0, by omega⟩,
      (TauCeti.sphereDirection e (WithLp.toLp 2 v)).val ⟨1, by omega⟩) =
      (a, Real.sqrt (1 - a ^ 2) * (TauCeti.sphereDirection e0 y).val ⟨0, by omega⟩) := by
  intro p y a
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let j0 : Fin m := ⟨0, by omega⟩
  have hy_ne : y ≠ (0 : EuclideanSpace ℝ (Fin m)) := fun h0 ↦
    hv (by simpa [p, y] using congrArg WithLp.ofLp h0)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hnorm_sq : ‖WithLp.toLp 2 v‖ ^ 2 = p.1 ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]; rfl
  have hnorm : ‖WithLp.toLp 2 v‖ = Real.sqrt (p.1 ^ 2 + ‖y‖ ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ := by rw [hnorm]; exact Real.sqrt_pos.mpr (by positivity)
  have hv_ne : WithLp.toLp 2 v ≠ (0 : EuclideanSpace ℝ (Fin (m + 1))) := norm_pos_iff.mp hnorm_pos
  have hden_pos : 0 < p.1 ^ 2 + ‖y‖ ^ 2 := by positivity
  have ha_eq : a = p.1 / ‖WithLp.toLp 2 v‖ := by rw [hnorm]
  have hsqrt_1a : Real.sqrt (1 - a ^ 2) = ‖y‖ / ‖WithLp.toLp 2 v‖ := by
    rw [ha_eq, div_pow]
    have hfrac : 1 - p.1 ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2 = (‖y‖ / ‖WithLp.toLp 2 v‖) ^ 2 := by
      rw [div_pow, hnorm_sq]; field_simp [hden_pos.ne']; ring
    rw [hfrac, Real.sqrt_sq (by positivity)]
  have hv0 : p.1 = v i0 := rfl
  ext
  · simp only [TauCeti.coe_sphereDirection_of_ne_zero e hv_ne, NormedSpace.normalize,
      PiLp.smul_apply, smul_eq_mul, ha_eq, div_eq_inv_mul, hv0]
    rfl
  · simp only [TauCeti.coe_sphereDirection_of_ne_zero e hv_ne,
      TauCeti.coe_sphereDirection_of_ne_zero e0 hy_ne, NormedSpace.normalize,
      PiLp.smul_apply, smul_eq_mul, hsqrt_1a]
    change ‖WithLp.toLp 2 v‖⁻¹ * v i1 = ‖y‖ / ‖WithLp.toLp 2 v‖ * (‖y‖⁻¹ * v i1)
    field_simp [hnorm_pos.ne', hy_pos.ne']

private lemma map_pair_eval_uniformSphereMeasure {m : ℕ} (hm : 2 ≤ m) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).map
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          (x.val ⟨0, by omega⟩, x.val ⟨1, by omega⟩)) =
      (((betaMeasure ((m : ℝ) / 2) ((m : ℝ) / 2)).map (fun t ↦ -1 + 2 * t)).prod
        ((betaMeasure (((m : ℝ) - 1) / 2) (((m : ℝ) - 1) / 2)).map (fun t ↦ -1 + 2 * t))).map
          (fun p : ℝ × ℝ ↦ (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2)) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (m : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg m) one_pos
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let j0 : Fin m := ⟨0, by omega⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single i0 1, by simp⟩
  let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single j0 1, by simp⟩
  let σm := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let χm := TauCeti.Probability.chiMeasure (m : ℝ) 1
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hsplit : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map split =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).map_eq
  have htoE : ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map
      (Prod.map id (WithLp.toLp 2)) =
      (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      map_pi_eq_stdGaussian]
  have hpolar : ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map
      (Prod.map id fun y ↦ (TauCeti.sphereDirection e0 y, ‖y‖)) =
      (gaussianReal 0 1).prod (σm.prod χm) := by
    rw [← Measure.map_prod_map _ _ measurable_id
      ((TauCeti.measurable_sphereDirection e0).prodMk measurable_norm), Measure.map_id,
      TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e0, finrank_euclideanSpace_fin]
  let reassoc : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) ≃ᵐ
      (ℝ × ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    (MeasurableEquiv.prodAssoc).symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
        (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm))
  have hreassoc := map_prod_reassoc (gaussianReal 0 1) σm χm
  let αMap : ℝ × ℝ → ℝ := fun p ↦ p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  let cMap : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ := fun η ↦ η.val j0
  let μa : Measure ℝ := ((gaussianReal 0 1).prod χm).map αMap
  let μc : Measure ℝ := σm.map cMap
  have hμc : μc = (betaMeasure (((m : ℝ) - 1) / 2) (((m : ℝ) - 1) / 2)).map
      (fun t ↦ -1 + 2 * t) := by
    simpa only [μc, σm, cMap, Fintype.card_fin] using
      TauCeti.Probability.map_eval_uniformSphereMeasure j0
  have hμc_prob : IsProbabilityMeasure μc := by
    have hm1 : 0 < ((m : ℝ) - 1) / 2 := by have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith
    have := isProbabilityMeasureBeta hm1 hm1
    rw [hμc]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let combine : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2)
  have hjoint : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).map
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ (x.val i0, x.val i1)) =
      (μa.prod μc).map combine := by
    have hcomp_lhs :
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).map
            (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ (x.val i0, x.val i1)) =
          (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map (fun v ↦
            let d := TauCeti.sphereDirection e (WithLp.toLp 2 v); (d.val i0, d.val i1)) := by
      have hpair : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          (x.val i0, x.val i1)) := by fun_prop
      rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e, ← map_pi_eq_stdGaussian,
        Measure.map_map hpair (TauCeti.measurable_sphereDirection e),
        Measure.map_map (hpair.comp (TauCeti.measurable_sphereDirection e)) (by fun_prop)]; rfl
    have hcomp_rhs : (μa.prod μc).map combine =
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map (fun v ↦
          let p := split v
          let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 p.2
          let a := p.1 / Real.sqrt (p.1 ^ 2 + ‖y‖ ^ 2)
          (a, Real.sqrt (1 - a ^ 2) * (TauCeti.sphereDirection e0 y).val j0)) := by
      rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← hreassoc, ← hpolar, ← htoE,
        ← hsplit, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) reassoc.measurable,
        Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) split.measurable]; rfl
    rw [hcomp_lhs, hcomp_rhs]
    refine Measure.map_congr ?_
    have hne : ∀ᵐ p ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)),
        p.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).ae_ne 0)
    rw [← hsplit] at hne
    filter_upwards [ae_of_ae_map split.measurable.aemeasurable hne] with v hv
    exact sphereDirection_pair_eq_combine hm e e0 hv
  have hμa : μa = (betaMeasure ((m : ℝ) / 2) ((m : ℝ) / 2)).map (fun t ↦ -1 + 2 * t) := by
    have hfst := congrArg (Measure.map Prod.fst) hjoint
    rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst (by fun_prop),
      show (Prod.fst ∘ combine) = Prod.fst from rfl, Measure.map_fst_prod, measure_univ,
      one_smul] at hfst
    rw [← hfst]
    have h2 := TauCeti.Probability.map_eval_uniformSphereMeasure i0
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h2
    exact h2
  rw [hjoint, hμa, hμc]

/-- Joint distribution of `(Re ⟪u, w⟫_ℂ, Im ⟪u, w⟫_ℂ)` for a uniform unit vector
`w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` (`n ≥ 2`) and any unit vector `u`: it is
the pushforward of the product of independent symmetric Beta laws on `(-1, 1)` under
`(p₁, p₂) ↦ (p₁, √(1 - p₁²) p₂)`. -/
theorem map_re_im_inner_uniformSphereMeasure {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ((inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re,
            (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).im)) =
      (((betaMeasure (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2)).map
          (fun t ↦ -1 + 2 * t)).prod
        ((betaMeasure ((n : ℝ) - 1) ((n : ℝ) - 1)).map (fun t ↦ -1 + 2 * t))).map
          (fun p : ℝ × ℝ ↦ (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2)) := by
  let m : ℕ := 2 * n - 1
  have hm : 2 ≤ m := by omega
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let v : Fin (m + 1) → EuclideanSpace ℂ (Fin n) :=
    fun i ↦ if i = i0 then u else if i = i1 then Complex.I • u else 0
  let s : Set (Fin (m + 1)) := {i0, i1}
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have huI : inner ℝ u (Complex.I • u) = 0 := by
      rw [real_inner_eq_re_complex_inner, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
    have hIu : inner ℝ (Complex.I • u) u = 0 := by rw [real_inner_comm, huI]
    have hnormI : ‖Complex.I • u‖ = 1 := by rw [norm_smul, Complex.norm_I, hu, mul_one]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [v, hu]
    · simp [v, hne, hne.symm, huI, Subtype.ext_iff]
    · simp [v, hne.symm, hIu, Subtype.ext_iff]
    · simp [v, hne.symm, hnormI]
  have hcard : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin (m + 1)) := by
    rw [finrank_real_euclideanSpace_complex, Fintype.card_fin]; omega
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b i0 = u := by simpa [v] using hb i0 (Or.inl rfl)
  have hb1 : b i1 = Complex.I • u := by simpa [v, hne.symm] using hb i1 (Or.inr rfl)
  let f : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := b.repr
  let fs : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hcoords : (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ((inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re,
        (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).im)) =
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (x.val i0, x.val i1)) ∘ fs := by
    ext w
    · change (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re = b.repr w i0
      rw [OrthonormalBasis.repr_apply_apply, hb0, real_inner_eq_re_complex_inner]
    · change (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).im = b.repr w i1
      rw [OrthonormalBasis.repr_apply_apply, hb1, real_inner_eq_re_complex_inner,
        inner_smul_left, Complex.conj_I]; simp
  rw [hcoords, ← Measure.map_map (by fun_prop) (f.continuous.measurable.subtype_map _),
    f.map_uniformSphereMeasure, map_pair_eval_uniformSphereMeasure hm,
    show (m : ℝ) / 2 = ((2 * n : ℝ) - 1) / 2 by
      dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring,
    show ((m : ℝ) - 1) / 2 = (n : ℝ) - 1 by
      dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring]

private lemma higher_cap_inner_cos_integral {n : ℕ} (hn : 2 ≤ n) {r α θ₁ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) Real.pi) :
    let G : ℝ × ℝ → ℝ := fun q ↦
      if Real.cos α < q.1 then ((1 - r ^ 2) / ((1 - r * q.1) ^ 2 + (r * q.2) ^ 2)) ^ n else 0
    (∫ c : ℝ, G (Real.cos θ₁, Real.sqrt (1 - Real.cos θ₁ ^ 2) * c)
        ∂((betaMeasure ((n : ℝ) - 1) ((n : ℝ) - 1)).map (fun t ↦ -1 + 2 * t))) *
        Real.sin θ₁ ^ (2 * (((2 * n : ℝ) - 1) / 2) - 1) =
      if θ₁ < α then
        (beta (1 / 2) ((n : ℝ) - 1))⁻¹ * (1 - r ^ 2) ^ n *
          ∫ θ₂ in (0 : ℝ)..Real.pi,
            Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
              ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n
      else 0 := by
  intro G
  have hb : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hsin1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2
  have hsqrt1 : Real.sqrt (1 - Real.cos θ₁ ^ 2) = Real.sin θ₁ := by
    rw [show 1 - Real.cos θ₁ ^ 2 = Real.sin θ₁ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ₁],
      Real.sqrt_sq hsin1.le]
  have hexp1 : Real.sin θ₁ ^ (2 * (((2 * n : ℝ) - 1) / 2) - 1) = Real.sin θ₁ ^ (2 * n - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ 2 * n)]; congr 1; push_cast; ring
  have hcos_iff : Real.cos α < Real.cos θ₁ ↔ θ₁ < α := by
    refine ⟨fun hlt ↦ by_contra fun hge ↦ hlt.not_ge
      (Real.strictAntiOn_cos.antitoneOn ⟨hα0, hα1⟩ ⟨hθ₁.1.le, hθ₁.2.le⟩ (not_lt.mp hge)),
      fun hlt ↦ Real.strictAntiOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hα0, hα1⟩ hlt⟩
  rw [integral_map_centered_betaMeasure_eq_integral_cos hb, hsqrt1, hexp1]
  split_ifs with hlt
  · have hcongr : ∫ θ₂ in (0 : ℝ)..Real.pi,
          G (Real.cos θ₁, Real.sin θ₁ * Real.cos θ₂) * Real.sin θ₂ ^ (2 * ((n : ℝ) - 1) - 1) =
        (1 - r ^ 2) ^ n * ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ₂ _ ↦ ?_
      dsimp only [G]
      rw [ite_eq_left (hcos_iff.mpr hlt), div_pow, ← Real.rpow_natCast (Real.sin θ₂) (2 * n - 3),
        Nat.cast_sub (by omega : 3 ≤ 2 * n),
        show 2 * ((n : ℝ) - 1) - 1 = ((2 * n : ℕ) : ℝ) - (3 : ℕ) by push_cast; ring,
        mul_assoc r (Real.sin θ₁) (Real.cos θ₂)]
      ring
    have hpull : (∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n) =
        Real.sin θ₁ ^ (2 * n - 2) * ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ₂ _ ↦ by ring
    rw [hcongr, hpull]; ring
  · have hzero : ∀ θ₂ : ℝ, G (Real.cos θ₁, Real.sin θ₁ * Real.cos θ₂) = 0 := fun θ₂ ↦ by
      dsimp only [G]; rw [ite_eq_right (mt hcos_iff.mp hlt)]
    simp [hzero]

/-- **Higher-dimensional (`n ≥ 2`) spherical-coordinate integral of the Poisson–Szegő kernel over
a spherical cap**: for `n ≥ 2`, `r ∈ [0, 1)`, `α ∈ [0, π]`, and `‖u‖ = 1` in
`EuclideanSpace ℂ (Fin n)`, expresses `2 ∫_{cap(u, α)} P(r u, w) dσ(w) - 1` as an explicit
iterated trigonometric integral over `[0, α] × [0, π]`. -/
theorem two_mul_integral_indicator_sphericalCap_poissonSzegoKernel_higher {n : ℕ} (hn : 2 ≤ n)
    {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi)
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    2 * ∫ w, (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w) w
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) - 1 =
      2 * Real.Gamma n * (1 - r ^ 2) ^ n / (Real.pi * Real.Gamma ((n : ℝ) - 1)) *
        (∫ θ₁ in (0 : ℝ)..α, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have ha : (0 : ℝ) < ((2 * n : ℝ) - 1) / 2 := shape_pos n
  have hb : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  let μa : Measure ℝ :=
    (betaMeasure (((2 * n : ℝ) - 1) / 2) (((2 * n : ℝ) - 1) / 2)).map (fun t ↦ -1 + 2 * t)
  let μc : Measure ℝ := (betaMeasure ((n : ℝ) - 1) ((n : ℝ) - 1)).map (fun t ↦ -1 + 2 * t)
  have := isProbabilityMeasureBeta ha ha
  have := isProbabilityMeasureBeta hb hb
  have : IsProbabilityMeasure μa :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure μc :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let G : ℝ × ℝ → ℝ := fun q ↦
    if Real.cos α < q.1 then ((1 - r ^ 2) / ((1 - r * q.1) ^ 2 + (r * q.2) ^ 2)) ^ n else 0
  have hG_meas : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop) measurable_const
  have hobs_meas : Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ((inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re,
        (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).im)) :=
    (measurable_re_inner_sphere u).prodMk
      (Complex.continuous_im.comp ((innerSL ℂ u).continuous.comp continuous_subtypeVal)).measurable
  have hEq_fun : ∀ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w) w =
        G ((inner ℂ u (w : EuclideanSpace ℂ (Fin n))).re,
          (inner ℂ u (w : EuclideanSpace ℂ (Fin n))).im) := fun w ↦ by
    by_cases hw : w ∈ sphericalCap u α
    · rw [indicator_of_mem hw]; dsimp only [G]
      rw [ite_eq_left (mem_sphericalCap_iff.mp hw), poissonSzegoKernel_symm_inner,
        norm_smul, Real.norm_of_nonneg hr0, hu, mul_one]
      congr 2
      have hru : inner ℂ (r • u) (w : EuclideanSpace ℂ (Fin n)) =
          (r : ℂ) * inner ℂ u (w : EuclideanSpace ℂ (Fin n)) := by
        rw [show (r : ℝ) • u = ((r : ℂ) • u) from rfl, inner_smul_left, conj_ofReal]
      rw [hru, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
        zero_mul, sub_zero, add_zero, zero_sub]; ring
    · rw [indicator_of_notMem hw]; dsimp only [G]
      rw [ite_eq_right (mt mem_sphericalCap_iff.mpr hw)]
  have hLHS : ∫ w, (sphericalCap u α).indicator (fun w ↦ poissonSzegoKernel (r • u) w) w
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ p : ℝ × ℝ, G (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2) ∂(μa.prod μc) := by
    simp_rw [hEq_fun]
    rw [← integral_map hobs_meas.aemeasurable hG_meas.aestronglyMeasurable,
      map_re_im_inner_uniformSphereMeasure hn hu,
      integral_map (by fun_prop) hG_meas.aestronglyMeasurable]
  have hInt : Integrable (fun p : ℝ × ℝ ↦ G (p.1, Real.sqrt (1 - p.1 ^ 2) * p.2))
      (μa.prod μc) := by
    have hae_a : ∀ᵐ x ∂μa, x ∈ Ioo (-1 : ℝ) 1 := by
      refine (ae_map_iff (by fun_prop) measurableSet_Ioo).mpr ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _] with t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine Integrable.of_bound
      ((hG_meas.comp (measurable_fst.prodMk
        (((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul
          measurable_snd))).aestronglyMeasurable)
      (((1 - r ^ 2) / (1 - r) ^ 2) ^ n) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_a] with p hp
    dsimp only [G]
    have hnum_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hden_ge : (1 - r) ^ 2 ≤
        (1 - r * p.1) ^ 2 + (r * (Real.sqrt (1 - p.1 ^ 2) * p.2)) ^ 2 := by
      have : 1 - r ≤ 1 - r * p.1 := by nlinarith [hp.2]
      nlinarith [sq_nonneg (r * (Real.sqrt (1 - p.1 ^ 2) * p.2))]
    split_ifs with hlt
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
    · rw [norm_zero]; positivity
  rw [hLHS, integral_prod _ hInt, integral_map_centered_betaMeasure_eq_integral_cos ha]
  have houter : ∫ θ₁ in (0 : ℝ)..Real.pi,
        (∫ c : ℝ, G (Real.cos θ₁, Real.sqrt (1 - Real.cos θ₁ ^ 2) * c) ∂μc) *
          Real.sin θ₁ ^ (2 * (((2 * n : ℝ) - 1) / 2) - 1) =
      (beta (1 / 2) ((n : ℝ) - 1))⁻¹ * (1 - r ^ 2) ^ n *
        ∫ θ₁ in (0 : ℝ)..α, ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n := by
    let ψ : ℝ → ℝ := fun θ₁ ↦
      (beta (1 / 2) ((n : ℝ) - 1))⁻¹ * (1 - r ^ 2) ^ n *
        ∫ θ₂ in (0 : ℝ)..Real.pi,
          Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
            ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo
        (fun θ₁ hθ₁ ↦ higher_cap_inner_cos_integral hn hα0 hα1 hθ₁),
      show (fun θ₁ ↦ if θ₁ < α then ψ θ₁ else 0) = (Iio α).indicator ψ from rfl,
      setIntegral_indicator measurableSet_Iio,
      show Ioo (0 : ℝ) Real.pi ∩ Iio α = Ioo (0 : ℝ) α by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le hα1⟩, h2⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα0,
      intervalIntegral.integral_const_mul]
  rw [houter]
  have hconst : 2 * ((beta (1 / 2) (((2 * n : ℝ) - 1) / 2))⁻¹ *
        ((beta (1 / 2) ((n : ℝ) - 1))⁻¹ * (1 - r ^ 2) ^ n)) =
      2 * Real.Gamma n * (1 - r ^ 2) ^ n / (Real.pi * Real.Gamma ((n : ℝ) - 1)) := by
    have hGa : Real.Gamma (((2 * n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGb : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hGn : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n))).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + ((2 * n : ℝ) - 1) / 2 = (n : ℝ) by ring,
      show (1 / 2 : ℝ) + ((n : ℝ) - 1) = ((2 * n : ℝ) - 1) / 2 by ring]
    field_simp [hGa, hGb, hGn, hpi, Real.pi_ne_zero]
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  linear_combination hconst *
    (∫ θ₁ in (0 : ℝ)..α, ∫ θ₂ in (0 : ℝ)..Real.pi,
      Real.sin θ₁ ^ (2 * n - 2) * Real.sin θ₂ ^ (2 * n - 3) /
        ((1 - r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁ * Real.cos θ₂) ^ 2) ^ n)

end HigherDimCapIntegral

/-! ### Part 5: Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial complex Hilbert space `EuclideanSpace ℂ (Fin 2)`:
for the standard unit vector `u = e₀`, the first absolute moment is strictly positive, the
hemisphere `sphericalCap u (π / 2)` contains `u` and omits `-u`, and its normalized uniform sphere
measure lies strictly between `0` and `1` (namely `1 / 2`). -/
private theorem sphericalCap_nontrivial_witness :
    let u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    (0 < ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        |(inner ℂ (η : EuclideanSpace ℂ (Fin 2)) u).re|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))) ∧
      (⟨u, by simp [u]⟩ ∈ sphericalCap u (Real.pi / 2)) ∧
      (⟨-u, by simp [u]⟩ ∉ sphericalCap u (Real.pi / 2)) ∧
      (0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))
          (sphericalCap u (Real.pi / 2))) ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))
          (sphericalCap u (Real.pi / 2)) < 1) := by
  intro u
  have hu : ‖u‖ = 1 := by simp [u]
  have hmeas : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))
      (sphericalCap u (Real.pi / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [← sphericalCapAngle_half 2]
    exact measure_sphericalCap_sphericalCapAngle hu ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_abs_re_inner_uniformSphereMeasure, hu, one_mul]
    exact div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by norm_num)))
  · rw [mem_sphericalCap_iff, Real.cos_pi_div_two, inner_self_eq_norm_sq_to_K, hu]; norm_num
  · rw [mem_sphericalCap_iff, Real.cos_pi_div_two, inner_neg_right, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  · rw [hmeas]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [hmeas, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

end Witnesses

end PaperLib.Complex
