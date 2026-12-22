module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# General-Dimensional Zonal Integration and Gegenbauer Zonal Harmonics on $\mathbb{S}^n$

On the unit sphere $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ (`EuclideanSpace ℝ (Fin (n + 1))`)
equipped with `volume.toSphere` and `uniformSphereMeasure`, we establish:
1. Exact surface area `TauCeti.roundSphereVolume n`, the scaling bridge to `uniformSphereMeasure`,
   the weighted pushforward `(volume.toSphere).map (⟪ξ, ·⟫)` for `1 ≤ n`, and the general zonal
   integrability and Bochner integration formulas against `(1 - t ^ 2) ^ ((n - 2) / 2)`.
2. The exact harmonic dimension formula `(n - 1) * finrank (harmonicSubmodule (Fin (n + 1)) ℝ l) =
   (2 * l + n - 1) * (l + n - 2).choose l` and its Gegenbauer evaluation form
   `((2l + n - 1) / (n - 1)) * C_l^{(n - 1) / 2}(1)` for `2 ≤ n`.
3. The general-dimensional **zonal harmonic identification**:
   `zonalHarmonic l ξ η = ((2l + n - 1) / (n - 1)) * C_l^{(n - 1) / 2}(⟪ξ, η⟫)` for all
   `2 ≤ n`, together with the `S^3 ⊂ ℝ^4` witness `zonalHarmonic_fin_four_apply_chebyshevU`.

## Main declarations

* `MvPolynomial.toSphere_volume_fin_succ_univ`, `MvPolynomial.toSphere_volume_fin_succ_real_univ`,
  `MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure`,
  `MvPolynomial.map_inner_toSphere_fin_succ`, `MvPolynomial.integrable_toSphere_comp_inner_iff`,
  `MvPolynomial.integrable_toSphere_comp_inner`, `MvPolynomial.integral_toSphere_comp_inner`.
* `MvPolynomial.finrank_harmonicSubmodule_fin_succ`,
  `MvPolynomial.finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly`,
  `MvPolynomial.exists_gegenbauerPoly_expansion`,
  `MvPolynomial.zonalHarmonic_fin_succ_apply`,
  `MvPolynomial.zonalHarmonic_fin_four_apply_chebyshevU`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace MvPolynomial

/-! ### Section 1: Surface area, pushforward, and zonal integration on $\mathbb{S}^n$ -/

section SurfaceAreaAndZonalIntegration

/-- Total polar surface measure of the unit sphere $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ equals
`TauCeti.roundSphereVolume n`. -/
theorem toSphere_volume_fin_succ_univ (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume n) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  push_cast; rfl

/-- Real-valued surface area of the unit sphere $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ equals
`TauCeti.roundSphereVolume n`. -/
theorem toSphere_volume_fin_succ_real_univ (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ =
      TauCeti.roundSphereVolume n := by
  rw [Measure.real, toSphere_volume_fin_succ_univ,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le]

/-- Polar surface measure on $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ equals
`TauCeti.roundSphereVolume n` times the uniform probability measure `uniformSphereMeasure`. -/
theorem toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ENNReal.ofReal (TauCeti.roundSphereVolume n) •
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [uniformSphereMeasure_def, toSphere_volume_fin_succ_univ, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos n)).ne'
      ENNReal.ofReal_ne_top, one_smul]

private lemma roundSphereVolume_mul_inv_beta {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.roundSphereVolume n * ((2 : ℝ) ^ (1 - (n : ℝ)) /
        ProbabilityTheory.beta ((n : ℝ) / 2) ((n : ℝ) / 2)) =
      TauCeti.roundSphereVolume (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hsub : (((n - 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) / 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hhalf : ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 := by ring
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [hhalf, Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) / 2)
  rw [show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring, ← hhalf] at hdup
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hsub, ProbabilityTheory.beta,
    show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring, hpi]
  have hG1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  field_simp [hG1, hG2, hGn]
  linear_combination -hdup

/-- **General zonal pushforward on $\mathbb{S}^n$ ($n \ge 1$)**: pushing `volume.toSphere`
forward along $\eta \mapsto \langle \xi, \eta \rangle$ yields the weighted Lebesgue measure
$\omega_{n-1} (1 - t^2)^{(n-2)/2}\,dt$ on $(-1, 1)$. -/
theorem map_inner_toSphere_fin_succ {n : ℕ} (hn : 1 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.map
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        (fun t : ℝ ↦ ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
          (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let a : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := half_pos hn_pos
  have hmeas : Measurable (fun η : sphere (0 : E) 1 ↦ ⟪(ξ : E), (η : E)⟫) := by fun_prop
  have hmap := map_inner_uniformSphereMeasure (E := E)
    (by rw [finrank_euclideanSpace_fin]; omega) (ξ : E)
  simp only [E, finrank_euclideanSpace_fin, norm_eq_of_mem_sphere ξ, one_mul,
    show (((n + 1 : ℕ) : ℝ) - 1) / 2 = a by push_cast; dsimp only [a]; ring] at hmap
  rw [toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure,
    Measure.map_smul _ hmeas.aemeasurable, hmap]
  ext s hs
  have hlin_meas : Measurable (fun x : ℝ ↦ -1 + 2 * x) := by fun_prop
  have hpre : MeasurableSet ((fun x : ℝ ↦ -1 + 2 * x) ⁻¹' s) := hlin_meas hs
  have hpdf_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (betaPDFReal a a y)) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a a)
  rw [_root_.smul_apply, Measure.map_apply hlin_meas hs,
    withDensity_apply _ hs, betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ hpre, smul_eq_mul, ← lintegral_indicator hpre,
    ← lintegral_const_mul _ (hpdf_meas.indicator hpre),
    Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter measurableSet_Ioo)]
  have haff : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x : ℝ, g (-1 + 2 * x) ∂volume = ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t : ℝ, g t ∂volume := by
    intro g hg
    have hmap2 : Measure.map (fun x : ℝ ↦ (2 : ℝ) * x) volume =
        ENNReal.ofReal (2 : ℝ)⁻¹ • volume := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using
        Real.map_volume_mul_left (a := (2 : ℝ)) (by norm_num)
    have h1 := lintegral_map (μ := volume) (hg.comp (measurable_const_add (-1)))
      (measurable_const_mul (2 : ℝ))
    simp only [Function.comp_apply] at h1
    rw [hmap2, lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self] at h1
    exact h1.symm
  let g_s : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (TauCeti.roundSphereVolume n) *
    s.indicator (fun u : ℝ ↦ ENNReal.ofReal (betaPDFReal a a ((u + 1) / 2))) t
  have hrew : (fun x : ℝ ↦ ENNReal.ofReal (TauCeti.roundSphereVolume n) *
        ((fun y : ℝ ↦ -1 + 2 * y) ⁻¹' s).indicator
          (fun y : ℝ ↦ ENNReal.ofReal (betaPDFReal a a y)) x) =
      fun x : ℝ ↦ g_s (-1 + 2 * x) := by
    funext x
    by_cases hx : -1 + 2 * x ∈ s
    · simp only [g_s, mem_preimage, hx, indicator_of_mem]
      rw [show (-1 + 2 * x + 1) / 2 = x by ring]
    · simp [g_s, mem_preimage, hx]
  have hshift_meas : Measurable g_s :=
    measurable_const.mul ((hpdf_meas.comp (by fun_prop)).indicator hs)
  rw [hrew, haff g_s hshift_meas, ← lintegral_const_mul _ hshift_meas]
  refine lintegral_congr fun t ↦ ?_
  dsimp only [g_s]
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · have htu : 0 < (t + 1) / 2 ∧ (t + 1) / 2 < 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hts : t ∈ s
    · simp only [hts, ht, mem_inter_iff, and_self, indicator_of_mem, betaPDFReal, htu, ↓reduceIte]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (TauCeti.roundSphereVolume_pos n).le)]
      congr 1
      have h1 : ((t + 1) / 2) ^ (a - 1) * (1 - (t + 1) / 2) ^ (a - 1) =
          (2 : ℝ) ^ (2 - 2 * a) * (1 - t ^ 2) ^ (a - 1) := by
        rw [← Real.mul_rpow (by linarith [ht.1]) (by linarith [ht.2]),
          show (t + 1) / 2 * (1 - (t + 1) / 2) = (4 : ℝ)⁻¹ * (1 - t ^ 2) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by nlinarith [ht.1, ht.2]),
          show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
          ← Real.rpow_mul two_pos.le, show (-2 : ℝ) * (a - 1) = 2 - 2 * a by ring]
      have h2 : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - 2 * a) = (2 : ℝ) ^ (1 - (n : ℝ)) := by
        rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg],
          ← Real.rpow_add two_pos]
        congr 1; dsimp only [a]; ring
      have ha1 : a - 1 = ((n : ℝ) - 2) / 2 := by dsimp only [a]; ring
      calc (2 : ℝ)⁻¹ * TauCeti.roundSphereVolume n *
            (1 / ProbabilityTheory.beta a a * ((t + 1) / 2) ^ (a - 1) *
              (1 - (t + 1) / 2) ^ (a - 1))
          = (TauCeti.roundSphereVolume n * (((2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - 2 * a)) /
              ProbabilityTheory.beta a a)) * (1 - t ^ 2) ^ (a - 1) := by
              rw [mul_assoc (1 / ProbabilityTheory.beta a a), h1]; ring
        _ = TauCeti.roundSphereVolume (n - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) := by
              rw [h2, ha1, roundSphereVolume_mul_inv_beta hn]
    · simp [hts]
  · have htu : ¬ (0 < (t + 1) / 2 ∧ (t + 1) / 2 < 1) := fun h ↦
      ht ⟨by linarith [h.1], by linarith [h.2]⟩
    by_cases hts : t ∈ s
    · simp only [hts, ht, mem_inter_iff, and_false, not_false_eq_true, indicator_of_notMem,
        indicator_of_mem, betaPDFReal, htu, ↓reduceIte, ENNReal.ofReal_zero, mul_zero]
    · simp [hts]

private lemma aemeasurable_inner_toSphere_fin_succ (n : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    AEMeasurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  (Continuous.measurable (by fun_prop)).aemeasurable

private lemma aestronglyMeasurable_of_intervalIntegrable_weight {n : ℕ} {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1) :
    AEStronglyMeasurable K (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hIoo : IntegrableOn (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      (Ioo (-1 : ℝ) 1) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hK
  have hmul := hIoo.aestronglyMeasurable.mul
    ((by fun_prop : Measurable fun t : ℝ ↦ (1 - t ^ 2) ^ (-(((n : ℝ) - 2) / 2)))
      |>.aestronglyMeasurable)
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  dsimp only [Pi.mul_apply]
  rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Zonal integrability equivalence on $\mathbb{S}^n$ ($n \ge 1$)**: a measurable zonal profile
$\eta \mapsto K(\langle \xi, \eta \rangle)$ is integrable on $\mathbb{S}^n$ if and only if
$t \mapsto K(t)(1 - t^2)^{(n-2)/2}$ is interval-integrable on $[-1, 1]$. -/
theorem integrable_toSphere_comp_inner_iff {n : ℕ} (hn : 1 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : AEStronglyMeasurable K (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ↔
      IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
        volume (-1) 1 := by
  let ρ : ℝ → ℝ := fun t ↦ TauCeti.roundSphereVolume (n - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)
  have hρ_meas : AEMeasurable ρ (volume.restrict (Ioo (-1 : ℝ) 1)) := by fun_prop
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (TauCeti.roundSphereVolume_pos (n - 1)).le
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have hK_map : AEStronglyMeasurable K
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.map
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫)) := by
    rw [map_inner_toSphere_fin_succ hn ξ]
    exact hK.mono_ac (withDensity_absolutelyContinuous _ _)
  change Integrable (K ∘ fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫) _ ↔ _
  rw [← integrable_map_measure hK_map (aemeasurable_inner_toSphere_fin_succ n ξ),
    map_inner_toSphere_fin_succ hn ξ,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ_meas hρ_nn]
  have hrew : (fun t : ℝ ↦ ρ t • K t) =
      fun t : ℝ ↦ TauCeti.roundSphereVolume (n - 1) *
        (K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) := by
    funext t; dsimp only [ρ]; simp only [smul_eq_mul]; ring
  rw [hrew,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (TauCeti.roundSphereVolume_pos (n - 1)).ne'),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Every weighted interval-integrable profile pulls back to an integrable zonal function on
$\mathbb{S}^n$ ($n \ge 1$). -/
theorem integrable_toSphere_comp_inner {n : ℕ} (hn : 1 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  (integrable_toSphere_comp_inner_iff hn ξ
    (aestronglyMeasurable_of_intervalIntegrable_weight hK)).mpr hK

/-- **General zonal Bochner integral on $\mathbb{S}^n$ ($n \ge 1$)**:
$$\int_{\mathbb{S}^n} K(\langle \xi, \eta \rangle)\,d\sigma(\eta)
  = \omega_{n - 1} \int_{-1}^1 K(t)\,(1 - t^2)^{(n - 2) / 2}\,dt.$$ -/
theorem integral_toSphere_comp_inner {n : ℕ} (hn : 1 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      TauCeti.roundSphereVolume (n - 1) *
        ∫ t in (-1 : ℝ)..1, K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) := by
  let ρ : ℝ → ℝ := fun t ↦ TauCeti.roundSphereVolume (n - 1) * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)
  have hρ_meas : AEMeasurable ρ (volume.restrict (Ioo (-1 : ℝ) 1)) := by fun_prop
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (TauCeti.roundSphereVolume_pos (n - 1)).le
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have hK_map : AEStronglyMeasurable K
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.map
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫)) := by
    rw [map_inner_toSphere_fin_succ hn ξ]
    exact (aestronglyMeasurable_of_intervalIntegrable_weight hK).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← integral_map (aemeasurable_inner_toSphere_fin_succ n ξ) hK_map,
    map_inner_toSphere_fin_succ hn ξ,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_meas hρ_nn K]
  have hrew : (fun t : ℝ ↦ ρ t • K t) =
      fun t : ℝ ↦ TauCeti.roundSphereVolume (n - 1) *
        (K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) := by
    funext t; dsimp only [ρ]; simp only [smul_eq_mul]; ring
  rw [hrew, integral_const_mul, integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

end SurfaceAreaAndZonalIntegration

/-! ### Section 2: Harmonic dimension and general-dimensional zonal Gegenbauer identification -/

section ZonalGegenbauer

/-- Exact natural-number dimension identity for degree-`l` harmonic homogeneous polynomials in
`n + 1` variables (`2 ≤ n`):
`(n - 1) * dim H_l(ℝ^{n+1}) = (2l + n - 1) * C(l + n - 2, l)`. -/
theorem finrank_harmonicSubmodule_fin_succ {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (n - 1) * Module.finrank ℝ (harmonicSubmodule (Fin (n + 1)) ℝ l) =
      (2 * l + n - 1) * (l + n - 2).choose l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 (k : ℕ) : k + (m + 2) - 2 = k + m := by omega
  have hsub3 (k : ℕ) : 2 * k + (m + 2) - 1 = 2 * k + m + 1 := by omega
  rw [hsub1, hsub2, hsub3]
  rcases l with _ | _ | e
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]; simp
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, Nat.multichoose_one_right,
      show 1 + m = m + 1 by omega, Nat.choose_one_right]; ring
  · rw [finrank_harmonicSubmodule_add_two e, Fintype.card_fin, Nat.multichoose_eq,
      Nat.multichoose_eq, show m + 2 + 1 + (e + 2) - 1 = e + m + 4 by omega,
      show m + 2 + 1 + e - 1 = e + m + 2 by omega]
    have ha : (e + m + 4).choose (e + 2) * (m + 2) * (m + 1) =
        (e + m + 2).choose (e + 2) * (e + m + 4) * (e + m + 3) := by
      have h1 := Nat.choose_succ_right_eq (e + m + 4) (m + 1)
      have h2 := Nat.choose_succ_right_eq (e + m + 3) m
      have hs1 : (e + m + 4).choose (e + 2) = (e + m + 4).choose (m + 2) := by
        rw [← Nat.choose_symm (show e + 2 ≤ e + m + 4 by omega),
          show e + m + 4 - (e + 2) = m + 2 by omega]
      have hs2 : (e + m + 3).choose (m + 1) = (e + m + 3).choose (e + 2) := by
        rw [← Nat.choose_symm (show m + 1 ≤ e + m + 3 by omega),
          show e + m + 3 - (m + 1) = e + 2 by omega]
      have hs3 : (e + m + 2).choose m = (e + m + 2).choose (e + 2) := by
        rw [← Nat.choose_symm (show m ≤ e + m + 2 by omega),
          show e + m + 2 - m = e + 2 by omega]
      have h3 := Nat.add_one_mul_choose_eq (e + m + 3) (m + 1)
      have h4 := Nat.add_one_mul_choose_eq (e + m + 2) m
      rw [show e + m + 3 + 1 = e + m + 4 by omega,
        show m + 1 + 1 = m + 2 by omega, ← hs1, hs2] at h3
      rw [show e + m + 2 + 1 = e + m + 3 by omega, hs2, hs3] at h4
      nlinarith
    have hb : (e + m + 2).choose e * (m + 2) * (m + 1) =
        (e + m + 2).choose (e + 2) * (e + 2) * (e + 1) := by
      have h1 := Nat.choose_succ_right_eq (e + m + 2) e
      have h2 := Nat.choose_succ_right_eq (e + m + 2) (e + 1)
      rw [show e + m + 2 - e = m + 2 by omega] at h1
      rw [show e + m + 2 - (e + 1) = m + 1 by omega] at h2
      nlinarith
    have hle : (e + m + 2).choose e ≤ (e + m + 4).choose (e + 2) :=
      ((Nat.choose_succ_succ (e + m + 2) e).symm ▸ Nat.le_add_right _ _).trans
        ((Nat.choose_succ_succ (e + m + 3) (e + 1)).symm ▸ Nat.le_add_right _ _)
    rw [show e + 1 + 1 + m = e + m + 2 by omega, show e + 1 + 1 = e + 2 by omega]
    have hm2 : (m + 2 : ℤ) ≠ 0 := by positivity
    zify [hle] at ha hb ⊢
    apply mul_right_cancel₀ hm2
    linear_combination ha - hb

/-- Real dimension formula relating `dim H_l(ℝ^{n+1})` to `C_l^{(n-1)/2}(1)` for `2 ≤ n`:
`dim H_l(ℝ^{n+1}) = ((2l + n - 1) / (n - 1)) * C_l^{(n - 1) / 2}(1)`. -/
theorem finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly
    {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (Module.finrank ℝ (harmonicSubmodule (Fin (n + 1)) ℝ l) : ℝ) =
      ((2 * (l : ℝ) + (n : ℝ) - 1) / ((n : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval 1 := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnat : ((n - 1 : ℕ) : ℝ) * (Module.finrank ℝ (harmonicSubmodule (Fin (n + 1)) ℝ l) : ℝ) =
      ((2 * l + n - 1 : ℕ) : ℝ) * (((l + n - 2).choose l : ℕ) : ℝ) := by
    exact_mod_cast finrank_harmonicSubmodule_fin_succ hn l
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * l + n)] at hnat
  push_cast at hnat
  rw [Polynomial.eval_one_gegenbauerPoly,
    show (l : ℝ) + 2 * (((n : ℝ) - 1) / 2) - 1 = ((l + n - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 2 ≤ l + n)]; push_cast; ring,
    Ring.choose_natCast]
  field_simp [hn1]; linarith

/-- Every real polynomial of degree at most `l` expands as a finite linear combination of the
Gegenbauer polynomials `{C_k^λ : k ≤ l}` for any `0 < lam`. -/
theorem exists_gegenbauerPoly_expansion {lam : ℝ} (hlam : 0 < lam) :
    ∀ (l : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ l →
      ∃ c : ℕ → ℝ,
        Q = ∑ k ∈ Finset.range (l + 1), Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      rw [Finset.range_one, Finset.sum_singleton, Polynomial.gegenbauerPoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | l + 1, Q, hQ => by
    have hlc : (Polynomial.gegenbauerPoly ℝ lam (l + 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
        have := Polynomial.natDegree_gegenbauerPoly hlam (l + 1)
        rw [h, Polynomial.natDegree_zero] at this; omega
    let a : ℝ := Q.coeff (l + 1) / (Polynomial.gegenbauerPoly ℝ lam (l + 1)).leadingCoeff
    let R : Polynomial ℝ := Q - Polynomial.C a * Polynomial.gegenbauerPoly ℝ lam (l + 1)
    have hRdeg : R.natDegree ≤ l := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hlt
      · rw [show (Polynomial.gegenbauerPoly ℝ lam (l + 1)).coeff (l + 1) =
            (Polynomial.gegenbauerPoly ℝ lam (l + 1)).leadingCoeff by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_gegenbauerPoly hlam],
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_gegenbauerPoly hlam]; omega),
          mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_gegenbauerPoly_expansion hlam l R hRdeg
    refine ⟨fun k ↦ if k = l + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (l + 1),
        Polynomial.C (if k = l + 1 then a else c k) * Polynomial.gegenbauerPoly ℝ lam k = R from by
      rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]]
    dsimp only [R]; ring

private def northPole (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

private lemma inner_northPole_eq_last (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪(northPole n : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = v (Fin.last n) := by
  simp [northPole, EuclideanSpace.inner_single_left]

private def rotToNorthPole (n : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ℝ ∙ ((ξ : EuclideanSpace ℝ (Fin (n + 1))) -
    (northPole n : EuclideanSpace ℝ (Fin (n + 1)))))ᗮ.reflection

private lemma rotToNorthPole_apply (n : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (rotToNorthPole n ξ).unitSphereEquiv ξ = northPole n :=
  Subtype.ext <| by
    simpa [rotToNorthPole] using Submodule.reflection_sub
      ((norm_eq_of_mem_sphere ξ).trans (norm_eq_of_mem_sphere (northPole n)).symm)

private lemma exists_stabilizer_eq_two_coord {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let z : ℝ := (u : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
    let r : ℝ := Real.sqrt (1 - z ^ 2)
    let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
    let elast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
    (∃ U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        U.unitSphereEquiv (northPole n) = northPole n ∧ U u.val = r • e0 + z • elast) ∧
    (∃ V : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        V.unitSphereEquiv (northPole n) = northPole n ∧ V u.val = (-r) • e0 + z • elast) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let z : ℝ := (u : E) (Fin.last n)
  let r : ℝ := Real.sqrt (1 - z ^ 2)
  let e0 : E := EuclideanSpace.single 0 1
  let elast : E := EuclideanSpace.single (Fin.last n) 1
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have he0_last : ⟪e0, elast⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [elast, h0last]
  have helast_norm : ‖elast‖ = 1 := by simp [elast, E]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, E]
  let u' : E := (u : E) - z • elast
  have hu'_last : ⟪u', elast⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_comm elast (u : E),
      EuclideanSpace.inner_single_left, real_inner_self_eq_norm_sq, helast_norm]
    simp [z]
  have hu'_norm_sq : ‖u'‖ ^ 2 = 1 - z ^ 2 := by
    have hdecomp : (u : E) = u' + z • elast := by dsimp only [u']; abel
    have horth : ⟪u', z • elast⟫ = 0 := by rw [inner_smul_right, hu'_last, mul_zero]
    have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
    rw [hdecomp, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, helast_norm, mul_one,
      sq_abs, one_pow] at hsq
    linarith
  have hr_nonneg : 0 ≤ 1 - z ^ 2 := by linarith [sq_nonneg ‖u'‖]
  have hnorm_eq : ‖u'‖ = ‖r • e0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he0_norm, mul_one,
      ← Real.sqrt_sq (norm_nonneg u'), hu'_norm_sq]
  let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u' - r • e0))ᗮ.reflection
  have hU_north : U elast = elast := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_sub_left,
      inner_smul_left, hu'_last, he0_last]; ring
  have hU_u' : U u' = r • e0 := Submodule.reflection_sub hnorm_eq
  have hU_u : U (u : E) = r • e0 + z • elast := by
    have hdecomp : (u : E) = u' + z • elast := by dsimp only [u']; abel
    rw [hdecomp, map_add, map_smul, hU_u', hU_north]
  let S0 : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e0)ᗮ.reflection
  have hS0_north : S0 elast = elast := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, he0_last]
  have hS0_e0 : S0 e0 = -e0 :=
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
      (Submodule.mem_span_singleton_self e0)
  let V : E ≃ₗᵢ[ℝ] E := U.trans S0
  have hV_north : V elast = elast := by simp [V, hU_north, hS0_north]
  have hV_u : V (u : E) = (-r) • e0 + z • elast := by
    simp [V, hU_u, map_add, map_smul, hS0_e0, hS0_north, smul_neg, neg_smul]
  refine ⟨⟨U, Subtype.ext ?_, hU_u⟩, ⟨V, Subtype.ext ?_, hV_u⟩⟩
  · simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply, northPole] using hU_north
  · simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply, northPole] using hV_north

private lemma integral_gegenbauer_mul_toSphere_eq_zero_of_lt {n l k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin (n + 1)) ℝ l) (hk : k < l) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (Polynomial.gegenbauerPoly ℝ lam k).eval
            ((u : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) * sphereEval p u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let W : Submodule ℝ C(S, ℝ) :=
    { carrier := {f | ∫ u : S, f u * sphereEval p u ∂(volume : Measure E).toSphere = 0}
      zero_mem' := by change ∫ u : S, (0 : ℝ) * sphereEval p u ∂_ = 0; simp
      add_mem' := fun {f g} hf hg ↦ by
        change ∫ u : S, (f u + g u) * sphereEval p u ∂_ = 0
        have hi (h : C(S, ℝ)) :
            Integrable (fun u : S ↦ h u * sphereEval p u) (volume : Measure E).toSphere :=
          (h.continuous.mul (sphereEval p).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp_rw [add_mul]; rw [integral_add (hi f) (hi g), hf, hg, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        change ∫ u : S, (c * f u) * sphereEval p u ∂_ = 0
        simp_rw [mul_assoc]; rw [integral_const_mul, hf, mul_zero] }
  have hle : ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin (n + 1)) d ≤ W :=
    iSup_le fun d ↦ iSup_le fun hdk f hf ↦ by
      rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨r, hr, rfl⟩
      exact integral_sphereEval_mul_toSphere_eq_zero_of_ne hr hp (by omega)
  let q : MvPolynomial (Fin (n + 1)) ℝ :=
    ∑ j ∈ Finset.range (k + 1),
      C ((Polynomial.gegenbauerPoly ℝ lam k).coeff j) * X (Fin.last n) ^ j
  have hq_eval (u : S) :
      sphereEval q u = (Polynomial.gegenbauerPoly ℝ lam k).eval ((u : E) (Fin.last n)) := by
    rw [map_sum, Polynomial.eval_eq_sum_range' (n := k + 1)
      (by rw [Polynomial.natDegree_gegenbauerPoly hlam]; omega)]
    simp [sphereEval_apply]
  have hq_mem :
      sphereEval q ∈ ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin (n + 1)) d := by
    rw [map_sum]; refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have hdeg : (C ((Polynomial.gegenbauerPoly ℝ lam k).coeff j) *
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℝ) ^ j).totalDegree ≤ k :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega))
    exact sphereEval_mem_biSup_sphericalHarmonicSubmodule hdeg
  have hres : ∫ u : S, sphereEval q u * sphereEval p u ∂(volume : Measure E).toSphere = 0 :=
    hle hq_mem
  simpa only [hq_eval] using hres

private lemma sphereEval_eq_mul_gegenbauer_of_stabilizer_inv {n l : ℕ} (hn : 2 ≤ n)
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p ∈ harmonicSubmodule (Fin (n + 1)) ℝ l)
    (hinv : ∀ U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      U.unitSphereEquiv (northPole n) = northPole n →
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphereEval p (U.unitSphereEquiv u) = sphereEval p u) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphereEval p u =
        (sphereEval p (northPole n) /
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval 1) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval
          ((u : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let lam : ℝ := ((n : ℝ) - 1) / 2
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hhom : p.IsHomogeneous l := (mem_harmonicSubmodule_iff.mp hp).1
  let Q : Polynomial ℝ := ∑ d ∈ p.support,
    if (∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → d i = 0) ∧ d 0 % 2 = 0 then
      Polynomial.C (p.coeff d) * (1 - Polynomial.X ^ 2) ^ (d 0 / 2) *
        Polynomial.X ^ (d (Fin.last n))
    else 0
  have hQ_deg : Q.natDegree ≤ l := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    dsimp only [Function.comp_apply]; split_ifs with h
    · have hsum : d 0 + d (Fin.last n) = l := by
        have htot := hhom (mem_support_iff.mp hd)
        rw [Finsupp.weight_eq_sum] at htot
        have hsplit : ∑ i : Fin (n + 1), d i = d 0 + d (Fin.last n) := by
          rw [← Finset.sum_subset (s₁ := {0, Fin.last n}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h0last]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact h.1 i hi.1 hi.2
        simpa [hsplit] using htot
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d) *
        (1 - Polynomial.X ^ 2) ^ (d 0 / 2)) (q := (Polynomial.X ^ (d (Fin.last n)) : Polynomial ℝ))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d))
        (q := ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d 0 / 2)))
      have h3 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d 0 / 2)).natDegree ≤ (d 0 / 2) * 2 :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      rw [Polynomial.natDegree_X_pow] at h1; rw [Polynomial.natDegree_C, zero_add] at h2; omega
    · simp
  have hQ_eval (u : S) : sphereEval p u = Q.eval ((u : E) (Fin.last n)) := by
    obtain ⟨⟨U, hU_north, hU_u⟩, ⟨V, hV_north, hV_u⟩⟩ :=
      exists_stabilizer_eq_two_coord (by omega : 1 ≤ n) u
    set z : ℝ := (u : E) (Fin.last n)
    set r : ℝ := Real.sqrt (1 - z ^ 2)
    have hz2 : z ^ 2 ≤ 1 := by
      have hle : |z| ≤ ‖(u : E)‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u : E) _
      rw [norm_eq_of_mem_sphere u] at hle; nlinarith [sq_abs z, abs_nonneg z]
    have hr2 : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
    let vpos : E := r • EuclideanSpace.single 0 1 + z • EuclideanSpace.single (Fin.last n) 1
    let vneg : E := (-r) • EuclideanSpace.single 0 1 + z • EuclideanSpace.single (Fin.last n) 1
    have hrot_pos : sphereEval p u = eval vpos p := by
      rw [← hinv U hU_north u, sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        hU_u]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; rfl
    have hrot_neg : sphereEval p u = eval vneg p := by
      rw [← hinv V hV_north u, sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        hV_u]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; rfl
    rw [show sphereEval p u = (eval vpos p + eval vneg p) / 2 by linarith,
      eval_eq', eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hvpos_i (i : Fin (n + 1)) :
        vpos i = (if i = 0 then r else 0) + (if i = Fin.last n then z else 0) := by
      simp [vpos, E]
    have hvneg_i (i : Fin (n + 1)) :
        vneg i = (if i = 0 then -r else 0) + (if i = Fin.last n then z else 0) := by
      simp [vneg, E]; split_ifs <;> ring
    by_cases hother : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → d i = 0
    · have hprod_pos : ∏ i : Fin (n + 1), vpos i ^ d i = r ^ d 0 * z ^ d (Fin.last n) := by
        rw [← Finset.prod_subset (s₁ := {0, Fin.last n}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair h0last, hvpos_i 0, hvpos_i (Fin.last n)]
          simp [h0last, h0last.symm]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hother i hi.1 hi.2, pow_zero]
      have hprod_neg : ∏ i : Fin (n + 1), vneg i ^ d i = (-r) ^ d 0 * z ^ d (Fin.last n) := by
        rw [← Finset.prod_subset (s₁ := {0, Fin.last n}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair h0last, hvneg_i 0, hvneg_i (Fin.last n)]
          simp [h0last, h0last.symm]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hother i hi.1 hi.2, pow_zero]
      rw [hprod_pos, hprod_neg]
      rcases Nat.even_or_odd (d 0) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : d 0 % 2 = 0 := by omega
        have hdiv : d 0 / 2 = m := by omega
        rw [ite_eq_left ⟨hother, hmod⟩, hdiv, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← hr2,
          show (-r) ^ d 0 = r ^ d 0 by rw [hm, ← two_mul, pow_mul, neg_sq, ← pow_mul],
          show r ^ d 0 = (r ^ 2) ^ m by rw [hm, ← two_mul, pow_mul]]; ring
      · rw [ite_eq_right (fun h ↦ (by omega : d 0 % 2 ≠ 0) h.2), Polynomial.eval_zero,
          show (-r) ^ d 0 = -(r ^ d 0) by rw [hm, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]
        ring
    · push Not at hother
      obtain ⟨i₀, hi0, hilast, hdi0⟩ := hother
      have hp1 : ∏ i : Fin (n + 1), vpos i ^ d i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hvpos_i i₀]; simp [hi0, hilast, hdi0])
      have hp2 : ∏ i : Fin (n + 1), vneg i ^ d i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hvneg_i i₀]; simp [hi0, hilast, hdi0])
      rw [hp1, hp2, ite_eq_right (fun h ↦ hdi0 (h.1 i₀ hi0 hilast)), Polynomial.eval_zero]; ring
  obtain ⟨c, hQ_exp⟩ := exists_gegenbauerPoly_expansion hlam l Q hQ_deg
  have hw_cont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) (uIcc (-1 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)
  have hc_zero : ∀ k < l, c k = 0 := fun k hk ↦ by
    have horth := integral_gegenbauer_mul_toSphere_eq_zero_of_lt hlam hp hk
    have hcont_kQ : IntervalIntegrable
        (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t * Q.eval t *
          (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) volume (-1) 1 :=
      (((Polynomial.gegenbauerPoly ℝ lam k).continuous.continuousOn.mul
        Q.continuous.continuousOn).mul hw_cont).intervalIntegrable
    rw [show (fun u : S ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval ((u : E) (Fin.last n)) *
            sphereEval p u) =
          fun u : S ↦ (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t * Q.eval t)
            ⟪(northPole n : E), (u : E)⟫ from
        funext fun u ↦ by dsimp only; rw [hQ_eval, inner_northPole_eq_last],
      integral_toSphere_comp_inner (by omega : 1 ≤ n) (northPole n) hcont_kQ] at horth
    have hI0 : ∫ t in (-1 : ℝ)..1, (Polynomial.gegenbauerPoly ℝ lam k).eval t * Q.eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) = 0 :=
      (mul_eq_zero.mp horth).resolve_left (TauCeti.roundSphereVolume_pos (n - 1)).ne'
    have hlam_sub : lam - 1 / 2 = ((n : ℝ) - 2) / 2 := by dsimp only [lam]; ring
    rw [show (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t * Q.eval t *
            (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) =
          fun t ↦ ∑ j ∈ Finset.range (l + 1), c j * ((1 - t ^ 2) ^ (lam - 1 / 2) *
            (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (Polynomial.gegenbauerPoly ℝ lam j).eval t) from
        funext fun t ↦ by
          rw [hQ_exp, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, hlam_sub]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring,
      intervalIntegral.integral_finsetSum (fun j _ ↦ by
        have hcj : ContinuousOn (fun t : ℝ ↦ c j * ((1 - t ^ 2) ^ (lam - 1 / 2) *
            (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (Polynomial.gegenbauerPoly ℝ lam j).eval t)) (uIcc (-1 : ℝ) 1) := by
          rw [hlam_sub]
          exact continuousOn_const.mul ((hw_cont.mul
            (Polynomial.gegenbauerPoly ℝ lam k).continuous.continuousOn).mul
            (Polynomial.gegenbauerPoly ℝ lam j).continuous.continuousOn)
        exact hcj.intervalIntegrable)] at hI0
    have hterm (j : ℕ) :
        ∫ t in (-1 : ℝ)..1, c j * ((1 - t ^ 2) ^ (lam - 1 / 2) *
            (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (Polynomial.gegenbauerPoly ℝ lam j).eval t) =
          if j = k then c k * (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) *
              Real.Gamma ((k : ℝ) + 2 * lam) /
            ((Nat.factorial k : ℝ) * ((k : ℝ) + lam) * (Real.Gamma lam) ^ 2)) else 0 := by
      rw [intervalIntegral.integral_const_mul]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, mul_assoc, ← sq]
        rw [Polynomial.integral_gegenbauerPoly_sq hlam j]; ring
      · rw [ite_eq_right hjk, Polynomial.integral_gegenbauerPoly_mul_eq_zero hlam (Ne.symm hjk),
          mul_zero]
    simp_rw [hterm] at hI0
    rw [Finset.sum_ite_eq'] at hI0
    simp only [Finset.mem_range, show k < l + 1 by omega, ↓reduceIte] at hI0
    have hnorm_pos : 0 < Real.pi * (2 : ℝ) ^ (1 - 2 * lam) *
        Real.Gamma ((k : ℝ) + 2 * lam) /
      ((Nat.factorial k : ℝ) * ((k : ℝ) + lam) * (Real.Gamma lam) ^ 2) :=
      div_pos (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          (sq_pos_of_pos (Real.Gamma_pos_of_pos hlam)))
    exact (mul_eq_zero.mp hI0).resolve_right hnorm_pos.ne'
  have hQ_eq : Q = Polynomial.C (c l) * Polynomial.gegenbauerPoly ℝ lam l := by
    rw [hQ_exp, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hcl : c l = sphereEval p (northPole n) / (Polynomial.gegenbauerPoly ℝ lam l).eval 1 := by
    have hev := hQ_eval (northPole n)
    rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C,
      show (northPole n : E) (Fin.last n) = 1 by simp [northPole]] at hev
    exact eq_div_of_mul_eq (Polynomial.eval_one_gegenbauerPoly_pos hlam l).ne' hev.symm
  intro u; rw [hQ_eval u, hQ_eq, hcl, Polynomial.eval_mul, Polynomial.eval_C]

/-- **General-dimensional zonal harmonic identification on $\mathbb{S}^n$ ($n \ge 2$)**: the
degree-`l` Riesz zonal reproducing kernel at pole `ξ ∈ Sⁿ` is explicitly
$$Z_l(\xi, \eta) = \frac{2l + n - 1}{n - 1}\,C_l^{(n - 1) / 2}(\langle \xi, \eta \rangle).$$ -/
theorem zonalHarmonic_fin_succ_apply {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) η =
      ((2 * (l : ℝ) + (n : ℝ) - 1) / ((n : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
  suffices hnorth : ∀ u : S, (zonalHarmonic l (northPole n) : C(S, ℝ)) u =
      ((2 * (l : ℝ) + (n : ℝ) - 1) / ((n : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval ((u : E) (Fin.last n)) by
    let U := rotToNorthPole n ξ
    rw [← zonalHarmonic_map_linearIsometryEquiv l U ξ η, rotToNorthPole_apply n ξ,
      hnorth (U.unitSphereEquiv η)]
    congr 2; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hU : U (ξ : E) = (northPole n : E) := by
      simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
        congrArg Subtype.val (rotToNorthPole_apply n ξ)
    rw [← U.inner_map_map, hU, inner_northPole_eq_last]
  rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l (northPole n)).property with
    ⟨p, hp, hpeq⟩
  have hinv : ∀ U : E ≃ₗᵢ[ℝ] E, U.unitSphereEquiv (northPole n) = northPole n →
      ∀ u : S, sphereEval p (U.unitSphereEquiv u) = sphereEval p u := fun U hU u ↦ by
    rw [hpeq]; have h := zonalHarmonic_map_linearIsometryEquiv l U (northPole n) u
    rwa [hU] at h
  have hdiag : sphereEval p (northPole n) /
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval 1 =
      (2 * (l : ℝ) + (n : ℝ) - 1) / ((n : ℝ) - 1) := by
    rw [hpeq, zonalHarmonic_apply_self,
      finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly hn l,
      mul_div_cancel_right₀ _ (Polynomial.eval_one_gegenbauerPoly_pos hlam l).ne']
  intro u; rw [← hpeq, sphereEval_eq_mul_gegenbauer_of_stabilizer_inv hn hp hinv u, hdiag]

/-- Concrete witness on $\mathbb{S}^3 \subset \mathbb{R}^4$: the degree-`l` zonal harmonic equals
`(l + 1) * U_l(⟪ξ, η⟫)` in terms of the Chebyshev polynomial of the second kind. -/
theorem zonalHarmonic_fin_four_apply_chebyshevU (l : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ)) η =
      ((l : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval
        ⟪(ξ : EuclideanSpace ℝ (Fin 4)), (η : EuclideanSpace ℝ (Fin 4))⟫ := by
  have h := zonalHarmonic_fin_succ_apply (n := 3) (by omega) l ξ η
  rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    show (2 * (l : ℝ) + ((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 1) = (l : ℝ) + 1 by
      push_cast; ring,
    Polynomial.gegenbauerPoly_one_eq_chebyshevU] at h
  exact h

end ZonalGegenbauer

end MvPolynomial
