/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.WeightedDirichlet.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Oricyclic Approach Regions and Local Douglas Factorization

Oricyclic approach regions on the unit disk (and their containment of Stolz nontangential cones),
weighted Bergman $L^2$ Parseval identity for integer exponents, rotation covariance of Dirac- and
Lebesgue-weighted Dirichlet integrals, the canonical local Douglas radial limit and difference
quotient, Taylor coefficient recurrences, and oricyclic boundary convergence and uniqueness from
$H^2$ factorizations.

## Main declarations

- `Complex.oricyclicRegion`, `Complex.stolzRegion_subset_oricyclicRegion`,
  `Complex.nhdsWithin_oricyclicRegion_neBot`, `Complex.tendsto_radial_of_tendsto_oricyclicRegion`:
  oricyclic approach regions, Stolz containment, and boundary clustering.
- `Complex.lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum`: weighted Bergman $L^2$ Parseval.
- `Complex.eWeightedDirichletIntegral_dirac_kernel_eq`,
  `Complex.eWeightedDirichletIntegral_dirac_comp_mul`,
  `Complex.eWeightedDirichletIntegral_unitCircleMeasure_comp_mul`: Dirac kernel and rotation
  covariance.
- `Complex.localDouglasLimit`, `Complex.localDouglasQuotient`,
  `Complex.differentiableOn_localDouglasQuotient`, `Complex.eq_add_mul_localDouglasQuotient`:
  canonical boundary limit and difference quotient.
- `Complex.diskTaylorCoeff_zero_of_factorization`,
  `Complex.diskTaylorCoeff_succ_of_factorization`,
  `Complex.diskTaylorCoeff_sub_of_factorization`,
  `Complex.diskTaylorCoeff_quotient_lt_of_vanish`: Taylor coefficient recurrences.
- `Complex.tendsto_oricyclicRegion_of_factorization`,
  `Complex.localDouglasLimit_eq_of_factorization`,
  `Complex.eqOn_of_factorization_eq`: oricyclic boundary limit and factorization uniqueness.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal

namespace Complex

/-! ### Oricyclic and Stolz Approach Regions -/

section OricyclicRegions

/-- Oricyclic approach region
$\Omega_\zeta(\kappa) = \{ z \in \mathbb{D} : \|z - \zeta\| < \kappa \sqrt{1 - \|z\|^2} \}$. -/
def oricyclicRegion (ζ : ℂ) (κ : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ ‖z - ζ‖ < κ * √(1 - ‖z‖ ^ 2)}

/-- Definitional expansion of `Complex.oricyclicRegion`. -/
theorem oricyclicRegion_def (ζ : ℂ) (κ : ℝ) :
    oricyclicRegion ζ κ = {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ ‖z - ζ‖ < κ * √(1 - ‖z‖ ^ 2)} := rfl

@[simp, grind =]
theorem mem_oricyclicRegion_iff {ζ z : ℂ} {κ : ℝ} :
    z ∈ oricyclicRegion ζ κ ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖z - ζ‖ < κ * √(1 - ‖z‖ ^ 2) := Iff.rfl

/-- Rotational invariance of oricyclic approach regions for `ζ ∈ sphere 0 1`. -/
theorem mem_oricyclicRegion_smul_iff {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (κ : ℝ) (z : ℂ) :
    ζ * z ∈ oricyclicRegion ζ κ ↔ z ∈ oricyclicRegion 1 κ := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  simp only [mem_oricyclicRegion_iff, mem_ball_zero_iff, norm_mul, hζ1, one_mul,
    show ζ * z - ζ = ζ * (z - 1) by ring]

/-- Every Stolz region $\Gamma_\zeta(\alpha)$ is contained in $\Omega_\zeta(\alpha)$. -/
theorem stolzRegion_subset_oricyclicRegion (ζ : ℂ) (α : ℝ) :
    stolzRegion ζ α ⊆ oricyclicRegion ζ α := by
  intro z hmem
  obtain ⟨hz, hst⟩ := mem_stolzRegion_iff.mp hmem
  rw [norm_sub_rev] at hst
  refine ⟨hz, hst.trans_le ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hα : 0 < α := by
    by_contra hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (sub_nonneg.mpr hz1.le)
    linarith [norm_nonneg (z - ζ)]
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsqrt : 1 - ‖z‖ ^ 2 ≤ √(1 - ‖z‖ ^ 2) :=
    Real.le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_of_le_one_right h1z (sub_le_self 1 (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_left
    ((by nlinarith [norm_nonneg z] : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2).trans hsqrt) hα.le

/-- Radial points `(r : ℂ) * ζ` with `1 - r < κ ^ 2 * (1 + r)` lie in `oricyclicRegion ζ κ`. -/
theorem real_mul_mem_oricyclicRegion {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hrκ : 1 - r < κ ^ 2 * (1 + r)) :
    (r : ℂ) * ζ ∈ oricyclicRegion ζ κ := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hnorm : ‖(r : ℂ) * ζ‖ = r := by rw [norm_mul, Complex.norm_of_nonneg hr.1, hζ1, mul_one]
  refine ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; exact hr.2), ?_⟩
  rw [hnorm, show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, hζ1, mul_one, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
  have hsq : (1 - r) ^ 2 < κ ^ 2 * (1 - r ^ 2) := by
    calc (1 - r) ^ 2 = (1 - r) * (1 - r) := sq _
      _ < (1 - r) * (κ ^ 2 * (1 + r)) := mul_lt_mul_of_pos_left hrκ (sub_pos.mpr hr.2)
      _ = κ ^ 2 * (1 - r ^ 2) := by ring
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le] at hsqrt

/-- Radial approach `(r : ℂ) * ζ` eventually enters every `oricyclicRegion ζ κ` (`κ > 0`). -/
theorem tendsto_radial_mem_oricyclicRegion {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {κ : ℝ}
    (hκ : 0 < κ) : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * ζ ∈ oricyclicRegion ζ κ := by
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 (sq_pos_of_pos hκ)))]
    with r hr
  exact real_mul_mem_oricyclicRegion hζ hκ ⟨(le_max_left 0 _).trans hr.1.le, hr.2⟩
    ((by linarith [(le_max_right (0 : ℝ) (1 - κ ^ 2)).trans_lt hr.1] : 1 - r < κ ^ 2).trans_le
      (le_mul_of_one_le_right (sq_nonneg κ)
        (by linarith [(le_max_left 0 _).trans hr.1.le])))

private lemma tendsto_radial_nhdsWithin_oricyclic {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝[oricyclicRegion ζ κ] ζ) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((continuous_ofReal.tendsto (1 : ℝ)).mono_left
    nhdsWithin_le_nhds).mul_const ζ, tendsto_radial_mem_oricyclicRegion hζ hκ⟩

/-- Every `ζ ∈ sphere 0 1` is a limit point of `oricyclicRegion ζ κ` for `κ > 0`. -/
theorem nhdsWithin_oricyclicRegion_neBot {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {κ : ℝ}
    (hκ : 0 < κ) : (𝓝[oricyclicRegion ζ κ] ζ).NeBot :=
  (tendsto_radial_nhdsWithin_oricyclic hζ hκ).neBot

/-- Oricyclic convergence at `ζ ∈ sphere 0 1` implies radial convergence as `r → 1⁻`. -/
theorem tendsto_radial_of_tendsto_oricyclicRegion {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto f (𝓝[oricyclicRegion ζ κ] ζ) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  hf.comp (tendsto_radial_nhdsWithin_oricyclic hζ hκ)

end OricyclicRegions

/-! ### Weighted Bergman $L^2$ Parseval Identity and Rotation Covariance -/

section BergmanParsevalAndRotation

private lemma measurable_indicator_ball_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  have hs : MeasurableSet (ball (0 : ℂ) 1) := isOpen_ball.measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have heq : (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator φ) =
        (ball (0 : ℂ) 1).domRestrict φ := by ext z; exact indicator_of_mem z.property _
    rw [heq]; exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · have h0 : (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator φ) = fun _ ↦ 0 := by
      ext z; exact indicator_of_notMem z.property _
    rw [h0]; exact measurable_const

private lemma lintegral_weightedDiskAreaMeasure_of_continuousOn {α : ℝ}
    {g : ℂ → ℝ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) (hgnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure α = ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage g 0 r) := by
  let Φ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * g z))
  let Ψ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (g z))
  have hΨ_meas : Measurable Ψ :=
    measurable_indicator_ball_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn hg)
  have hΦ_meas : Measurable Φ := by
    refine measurable_indicator_ball_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ ?_).mul hg))
    left; have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hl1 : ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure α =
      ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [Ψ, hz])
  have hl2 : ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure α = ∫⁻ z, Φ z ∂diskAreaMeasure := by
    rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) hΨ_meas]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ α :=
      Real.rpow_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) α
    simp only [Pi.mul_apply, Ψ, Φ, indicator_of_mem hz, ← ENNReal.ofReal_mul hnn]
  rw [hl1, hl2, lintegral_diskAreaMeasure_eq_polar Φ hΦ_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
  have h1r : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hθ_int : ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 r θ) =
      ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * π * Real.circleAverage g 0 r) := by
    have hcongr : ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 r θ) = ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (g (circleMap 0 r θ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        simp only [Φ, indicator_of_mem (hmem θ), norm_circleMap_zero, sq_abs,
          ← ENNReal.ofReal_mul h1r]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
    have hint : IntegrableOn (fun θ : ℝ ↦ g (circleMap 0 r θ)) (Ioo (-π) π) volume :=
      (hg.comp_continuous (continuous_circleMap 0 r) hmem).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ ↦ hgnn _ (hmem θ))]
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * π) := fun θ ↦
      congrArg g (periodic_circleMap 0 r θ)
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      hshift, Real.circleAverage_def, smul_eq_mul]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hθ_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma circleAverage_monomial_two_sq {α : ℝ} (h2 : Fact ((1 : ℝ) ≤ 2)) [Fact (-1 < α)]
    (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖(DiskWeightedBergmanSpace.monomial 2 α k) z‖ ^ (2 : ℝ)) 0 r =
      r ^ (2 * k) := by
  have := h2
  have hcongr : Real.circleAverage
      (fun z ↦ ‖(DiskWeightedBergmanSpace.monomial 2 α k) z‖ ^ (2 : ℝ)) 0 r =
      Real.circleAverage (fun _ : ℂ ↦ r ^ (2 * k)) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
    have hzm : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr1
    rw [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hzm, Real.rpow_two, norm_pow, hzn,
      ← pow_mul, mul_comm k 2]
  rw [hcongr, Real.circleAverage_const]

private lemma lintegral_radial_pow_eq_norm_monomial_sq (α : ℝ) (h2 : Fact ((1 : ℝ) ≤ 2))
    [Fact (-1 < α)] (k : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k)) =
      ENNReal.ofReal (‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ (2 : ℝ)) := by
  have hint_r := integrableOn_radial_circleAverage_weighted
    (DiskWeightedBergmanSpace.monomial 2 α k).integrable_norm_rpow
  have hval : ‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ (2 : ℝ) =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k) := by
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
        (DiskWeightedBergmanSpace.monomial 2 α k).integrable_norm_rpow]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [circleAverage_monomial_two_sq h2 k hr.1 hr.2]
  have hint2 : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k))
      (Ioo (0 : ℝ) 1) volume :=
    hint_r.congr_fun (fun r hr ↦ by dsimp only; rw [circleAverage_monomial_two_sq h2 k hr.1 hr.2])
      measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1.le)
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)) (pow_nonneg hr.1.le _)
  rw [hval, ofReal_integral_eq_lintegral_ofReal hint2 hnn]

/-- **Weighted Bergman $L^2$ Parseval identity** for integer exponents $\alpha \in \mathbb{N}$:
$\int_{\mathbb{D}} \|h(z)\|^2 (1 - \|z\|^2)^\alpha\,\mathrm{d}A(z) =
\sum_{n=0}^\infty \frac{n!\,\alpha!}{(n+\alpha+1)!}\|d_n\|^2$ in $[0, \infty]$. -/
theorem lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum (α : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂weightedDiskAreaMeasure (α : ℝ) = ∑' n : ℕ, ENNReal.ofReal
      (((n.factorial * α.factorial : ℝ) / ((n + α + 1).factorial : ℝ)) *
        ‖diskTaylorCoeff h n‖ ^ 2) := by
  have h2 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have hα : Fact ((-1 : ℝ) < (α : ℝ)) := ⟨by linarith [show (0 : ℝ) ≤ α from Nat.cast_nonneg α]⟩
  have hcont : ContinuousOn (fun z ↦ ‖h z‖ ^ 2) (ball (0 : ℂ) 1) := hh.continuousOn.norm.pow 2
  have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (α : ℝ) *
        Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 r) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ∑' n : ℕ, ENNReal.ofReal (‖diskTaylorCoeff h n‖ ^ 2) *
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (α : ℝ) * r ^ (2 * n)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h1r : 0 ≤ (1 - r ^ 2) ^ (α : ℝ) := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
    have havg := circleAverage_norm_sq_eq_tsum_diskTaylorCoeff hh hr.1.le hr.2
    rw [← havg.tsum_eq, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hr.1.le) h1r),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
        havg.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hr.1.le) h1r),
      ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  rw [lintegral_weightedDiskAreaMeasure_of_continuousOn hcont (fun _ _ ↦ sq_nonneg _),
    hcongr, lintegral_tsum (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_radial_pow_eq_norm_monomial_sq (α : ℝ) h2 n,
    DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := (α : ℝ)) n,
    show (n : ℝ) * 2 / 2 + 1 = ((n : ℕ) : ℝ) + 1 by ring,
    show (n : ℝ) * 2 / 2 + (α : ℝ) + 2 = ((n + α + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

private def rotLIE (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ζ * z
  invFun z := ζ⁻¹ * z
  left_inv _ := by simp [norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; norm_num)]
  right_inv _ := by simp [norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; norm_num)]
  map_add' := mul_add ζ
  map_smul' r x := by change ζ * ((r : ℂ) * x) = (r : ℂ) * (ζ * x); ring
  norm_map' z := by change ‖ζ * z‖ = ‖z‖; rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ, one_mul]

private lemma measurePreserving_mul_diskAreaMeasure {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    MeasurePreserving (fun z : ℂ ↦ ζ * z) diskAreaMeasure diskAreaMeasure := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let e := rotLIE ζ hζ
  have hvol : MeasurePreserving (fun z : ℂ ↦ ζ * z) volume volume := by
    convert e.measurePreserving; rfl
  have hpre : (fun z : ℂ ↦ ζ * z) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z; simp [hζ1]
  have hm : Measurable (fun z : ℂ ↦ ζ * z) := e.continuous.measurable
  have hres : MeasurePreserving (fun z : ℂ ↦ ζ * z)
      (volume.restrict (ball (0 : ℂ) 1)) (volume.restrict (ball (0 : ℂ) 1)) := by
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      ← hpre, ← preimage_inter]
    have hmp := hvol.measure_preimage
      (hs.inter (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet).nullMeasurableSet
    simpa only [preimage_inter, hpre] using hmp
  rw [diskAreaMeasure_def]
  exact hres.smul_measure _

private lemma measurePreserving_mul_weightedDiskAreaMeasure (α : ℝ) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    MeasurePreserving (fun z : ℂ ↦ ζ * z) (weightedDiskAreaMeasure α)
      (weightedDiskAreaMeasure α) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let e := rotLIE ζ hζ; have hm : Measurable (fun z : ℂ ↦ ζ * z) := e.continuous.measurable
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, weightedDiskAreaMeasure_def, withDensity_apply _ (hm hs),
    withDensity_apply _ hs,
    ← (measurePreserving_mul_diskAreaMeasure hζ).setLIntegral_comp_preimage_emb
      e.toHomeomorph.measurableEmbedding (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) s]
  refine setLIntegral_congr_fun (hm hs) fun z _ ↦ ?_
  rw [norm_mul, hζ1, one_mul]

private lemma iteratedDeriv_comp_const_mul_ball {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n (fun w ↦ f (ζ * w)) z = ζ ^ n * iteratedDeriv n f (ζ * z) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun w ↦ f (ζ * w)) =ᶠ[𝓝 z]
        fun w ↦ ζ ^ n * iteratedDeriv n f (ζ * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ih hw
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n f) (ζ * z) :=
      (differentiableOn_iteratedDeriv hf n).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz))
    have hderiv : HasDerivAt (fun w ↦ ζ ^ n * iteratedDeriv n f (ζ * w))
        (ζ ^ n * (deriv (iteratedDeriv n f) (ζ * z) * ζ)) z := by
      simpa using (hdiff.hasDerivAt.comp z ((hasDerivAt_id z).const_mul ζ)).const_mul (ζ ^ n)
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv.deriv, ← iteratedDeriv_succ]; ring

/-- Kernel-integral formula for `Complex.eWeightedDirichletIntegral (Measure.dirac ζ) m f`
when `1 ≤ m` and `ζ ∈ sphere 0 1`. -/
theorem eWeightedDirichletIntegral_dirac_kernel_eq {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f =
      ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) *
          (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
  let Ψ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2))
  have hΨ_meas : Measurable Ψ := measurable_indicator_ball_of_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((differentiableOn_iteratedDeriv hf m).continuousOn.norm.pow 2))
  have hl : ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2)
        ∂weightedDirichletAreaMeasure (Measure.dirac ζ) m =
      ∫⁻ z, Ψ z ∂weightedDirichletAreaMeasure (Measure.dirac ζ) m :=
    lintegral_congr_ae ((ae_mem_ball_weightedDirichletAreaMeasure (Measure.dirac ζ) m).mono
      fun z hz ↦ by simp [Ψ, hz])
  rw [eWeightedDirichletIntegral_of_one_le _ hm, hl, weightedDirichletAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ePoissonIntegral _) hΨ_meas]
  congr 1; exact lintegral_congr_ae (Eventually.of_forall fun z ↦ by
    simp only [Pi.mul_apply, ePoissonIntegral_dirac hζ z]; rfl)

/-- **Rotation covariance of Dirac-weighted Dirichlet integrals**: for `ζ ∈ sphere 0 1` and
`1 ≤ m`, `eWeightedDirichletIntegral (Measure.dirac ζ) m f =
eWeightedDirichletIntegral (Measure.dirac 1) m (fun z ↦ f (ζ * z))`. -/
theorem eWeightedDirichletIntegral_dirac_comp_mul {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f =
      eWeightedDirichletIntegral (Measure.dirac 1) m (fun z ↦ f (ζ * z)) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hfrot : DifferentiableOn ℂ (fun z ↦ f (ζ * z)) (ball (0 : ℂ) 1) :=
    hf.comp (differentiableOn_const ζ |>.mul differentiableOn_id) fun z hz ↦ by
      simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz
  rw [eWeightedDirichletIntegral_dirac_kernel_eq hm hf hζ,
    eWeightedDirichletIntegral_dirac_kernel_eq hm hfrot (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)]
  congr 1
  rw [← (measurePreserving_mul_weightedDiskAreaMeasure ((m : ℝ) - 1) hζ).lintegral_comp_emb
    (rotLIE ζ hζ).toHomeomorph.measurableEmbedding _]
  refine lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure _).mono fun z hz ↦ ?_)
  have hmz : ζ * z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz
  change ENNReal.ofReal (_root_.poissonKernel 0 (ζ * z) ζ) *
      (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) (ζ * z) =
    ENNReal.ofReal (_root_.poissonKernel 0 z 1) * (ball (0 : ℂ) 1).indicator
      (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m (fun u ↦ f (ζ * u)) w‖ ^ 2)) z
  rw [indicator_of_mem hmz, indicator_of_mem hz, iteratedDeriv_comp_const_mul_ball hζ hf m hz,
    norm_mul, norm_pow, hζ1, one_pow, one_mul]
  congr 2; rw [_root_.poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero, sub_zero,
    sub_zero, norm_mul, hζ1, one_mul, norm_one, show ζ - ζ * z = ζ * (1 - z) by ring, norm_mul,
    hζ1, one_mul]

/-- Rotational invariance of `D_{σ, n}` under `z ↦ c * g (ζ * z)` for `ζ, c ∈ sphere 0 1`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_comp_mul (n : ℕ) {ζ c : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hc : c ∈ sphere (0 : ℂ) 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure n (fun z ↦ c * g (ζ * z)) =
      eWeightedDirichletIntegral unitCircleMeasure n g := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  have hrot : DifferentiableOn ℂ (fun z ↦ c * g (ζ * z)) (ball (0 : ℂ) 1) :=
    (differentiableOn_const c).mul
      (hg.comp (differentiableOn_const ζ |>.mul differentiableOn_id) fun z hz ↦ by
        simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz)
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum n hrot,
    eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum n hg]
  refine tsum_congr fun k ↦ ?_
  change ENNReal.ofReal ((Nat.choose (k + n) n : ℝ) *
      ‖diskTaylorCoeff (c • (fun z ↦ g (ζ * z))) (k + n)‖ ^ 2) = _
  rw [diskTaylorCoeff_smul c _ (k + n), diskTaylorCoeff_def, diskTaylorCoeff_def,
    iteratedDeriv_comp_const_mul_ball hζ hg (k + n) (mem_ball_self zero_lt_one), mul_zero,
    show c * (ζ ^ (k + n) * iteratedDeriv (k + n) g 0 / ((k + n).factorial : ℂ)) =
      (c * ζ ^ (k + n)) * (iteratedDeriv (k + n) g 0 / ((k + n).factorial : ℂ)) by ring,
    norm_mul, norm_mul, norm_pow, hc1, hζ1, one_pow, one_mul, one_mul]

end BergmanParsevalAndRotation

/-! ### Canonical Boundary Limit and Difference Quotient -/

section LocalDouglasDefs

private lemma sub_ne_zero_of_mem_ball_of_mem_sphere {ζ z : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) : z - ζ ≠ 0 := fun h0 ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  rw [sub_eq_zero.mp h0] at hz1; linarith

/-- Canonical radial boundary limit $\lim_{r \to 1^-} f(r\zeta)$ at $\zeta \in \mathbb{T}$. -/
def localDouglasLimit (ζ : ℂ) (f : ℂ → ℂ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * ζ))

/-- Canonical local Douglas difference quotient $g(z) = (f(z) - \alpha)/(z - \zeta)$
extended by $0$ outside $\mathbb{D}$. -/
def localDouglasQuotient (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator (fun w ↦ (f w - localDouglasLimit ζ f) / (w - ζ)) z

/-- Definitional expansion of `Complex.localDouglasLimit`. -/
theorem localDouglasLimit_def (ζ : ℂ) (f : ℂ → ℂ) :
    localDouglasLimit ζ f = limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * ζ)) := rfl

/-- Definitional expansion of `Complex.localDouglasQuotient`. -/
theorem localDouglasQuotient_def (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    localDouglasQuotient ζ f z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ (f w - localDouglasLimit ζ f) / (w - ζ)) z := rfl

/-- If `r ↦ f ((r : ℂ) * ζ)` tends to `α` as `r → 1⁻`, then `localDouglasLimit ζ f = α`. -/
theorem localDouglasLimit_eq_of_tendsto {ζ α : ℂ} {f : ℂ → ℂ}
    (h : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 α)) :
    localDouglasLimit ζ f = α := h.limUnder_eq

@[simp, grind =]
theorem localDouglasQuotient_apply_of_mem (ζ : ℂ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    localDouglasQuotient ζ f z = (f z - localDouglasLimit ζ f) / (z - ζ) := by
  rw [localDouglasQuotient_def, indicator_of_mem hz]

@[simp, grind =]
theorem localDouglasQuotient_apply_of_notMem (ζ : ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : localDouglasQuotient ζ f z = 0 := by
  rw [localDouglasQuotient_def, indicator_of_notMem hz]

/-- `localDouglasQuotient ζ f` is holomorphic on `ball 0 1` whenever `f` is holomorphic on
`ball 0 1` and `ζ ∈ sphere 0 1`. -/
theorem differentiableOn_localDouglasQuotient {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (localDouglasQuotient ζ f) (ball (0 : ℂ) 1) :=
  ((hf.sub (differentiableOn_const _)).div (differentiableOn_id.sub (differentiableOn_const ζ))
    fun _ hz ↦ sub_ne_zero_of_mem_ball_of_mem_sphere hζ hz).congr
    fun _ hz ↦ localDouglasQuotient_apply_of_mem ζ f hz

/-- Exact pointwise factorization
`f z = localDouglasLimit ζ f + (z - ζ) * localDouglasQuotient ζ f z` on `ball 0 1`
whenever `ζ ∈ sphere 0 1`. -/
theorem eq_add_mul_localDouglasQuotient {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = localDouglasLimit ζ f + (z - ζ) * localDouglasQuotient ζ f z := by
  rw [localDouglasQuotient_apply_of_mem ζ f hz,
    mul_div_cancel₀ _ (sub_ne_zero_of_mem_ball_of_mem_sphere hζ hz)]; ring

end LocalDouglasDefs

/-! ### Taylor Coefficient Recurrence -/

section TaylorRecurrence

/-- Congruence of `Complex.diskTaylorCoeff` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem diskTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1))
    (n : ℕ) : diskTaylorCoeff f n = diskTaylorCoeff g n := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def,
    hfg.iteratedDeriv_of_isOpen isOpen_ball n (mem_ball_self zero_lt_one)]

private lemma diskTaylorCoeff_id_mul_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    diskTaylorCoeff (fun z ↦ z * g z) (n + 1) = diskTaylorCoeff g n := by
  have hg_at : ContDiffAt ℂ (n + 1) g 0 :=
    (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def,
    iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := g) contDiff_id.contDiffAt hg_at,
    show (∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℂ) *
        iteratedDeriv i (fun z : ℂ ↦ z) 0 * iteratedDeriv (n + 1 - i) g 0) =
        (n + 1 : ℂ) * iteratedDeriv n g 0 by
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_fun_id_zero]
      · intro i _ hi1; simp [iteratedDeriv_fun_id_zero, hi1]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Constant-term Taylor recurrence `a_0 = α - ζ * b_0` under `f(z) = α + (z - ζ) * g(z)`. -/
theorem diskTaylorCoeff_zero_of_factorization {ζ α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    diskTaylorCoeff f 0 = α - ζ * diskTaylorCoeff g 0 := by
  have hmul : DifferentiableOn ℂ (fun z ↦ z * g z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul hg
  have hsmul : DifferentiableOn ℂ (ζ • g) (ball (0 : ℂ) 1) := (differentiableOn_const ζ).mul hg
  have hcongr : Set.EqOn f ((fun _ : ℂ ↦ α) + ((fun z ↦ z * g z) - (ζ • g))) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by dsimp [smul_eq_mul]; rw [hrep z hz]; ring
  rw [diskTaylorCoeff_congr hcongr 0, diskTaylorCoeff_add (differentiableOn_const α)
      (hmul.sub hsmul) 0, show diskTaylorCoeff (fun _ : ℂ ↦ α) 0 = α by simp,
    diskTaylorCoeff_sub hmul hsmul 0,
    show diskTaylorCoeff (fun z ↦ z * g z) 0 = 0 by simp [diskTaylorCoeff_def],
    diskTaylorCoeff_smul ζ g 0]; ring

/-- Higher-term Taylor recurrence `b_k - ζ * b_{k+1} = a_{k+1}` under
`f(z) = α + (z - ζ) * g(z)`. -/
theorem diskTaylorCoeff_succ_of_factorization {ζ α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) (k : ℕ) :
    diskTaylorCoeff g k - ζ * diskTaylorCoeff g (k + 1) = diskTaylorCoeff f (k + 1) := by
  have hmul : DifferentiableOn ℂ (fun z ↦ z * g z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul hg
  have hsmul : DifferentiableOn ℂ (ζ • g) (ball (0 : ℂ) 1) := (differentiableOn_const ζ).mul hg
  have hcongr : Set.EqOn f ((fun _ : ℂ ↦ α) + ((fun z ↦ z * g z) - (ζ • g))) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by dsimp [smul_eq_mul]; rw [hrep z hz]; ring
  rw [diskTaylorCoeff_congr hcongr (k + 1), diskTaylorCoeff_add (differentiableOn_const α)
      (hmul.sub hsmul) (k + 1), show diskTaylorCoeff (fun _ : ℂ ↦ α) (k + 1) = 0 by simp,
    zero_add, diskTaylorCoeff_sub hmul hsmul (k + 1),
    diskTaylorCoeff_id_mul_succ hg k, diskTaylorCoeff_smul ζ g (k + 1)]

/-- `1 ≤ k` indexed variant of `Complex.diskTaylorCoeff_succ_of_factorization`. -/
theorem diskTaylorCoeff_sub_of_factorization {ζ α : ℂ} {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) {k : ℕ} (hk : 1 ≤ k) :
    diskTaylorCoeff g (k - 1) - ζ * diskTaylorCoeff g k = diskTaylorCoeff f k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact diskTaylorCoeff_succ_of_factorization hg hrep j

/-- If `f` vanishes to order `m` at `0` and `f(z) = α + (z - ζ) * g(z)`, then
`b_k = ζ⁻¹ ^ (k + 1) * α` for all `k < m`. -/
theorem diskTaylorCoeff_quotient_lt_of_vanish {ζ α : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) {m : ℕ}
    (hvan : ∀ k < m, diskTaylorCoeff f k = 0) {k : ℕ} (hk : k < m) :
    diskTaylorCoeff g k = ζ⁻¹ ^ (k + 1) * α := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; norm_num)
  induction k with
  | zero =>
    have h0 := diskTaylorCoeff_zero_of_factorization hg hrep; rw [hvan 0 hk] at h0
    have h1 : ζ * diskTaylorCoeff g 0 = α := by linear_combination h0
    rw [← h1, pow_one]; field_simp [hζ0]
  | succ k ih =>
    have hsucc := diskTaylorCoeff_succ_of_factorization hg hrep k; rw [hvan (k + 1) hk] at hsucc
    have h1 : ζ * diskTaylorCoeff g (k + 1) = diskTaylorCoeff g k := by linear_combination -hsucc
    calc diskTaylorCoeff g (k + 1) = ζ⁻¹ * (ζ * diskTaylorCoeff g (k + 1)) := by field_simp [hζ0]
      _ = ζ⁻¹ * (ζ⁻¹ ^ (k + 1) * α) := by rw [h1, ih (Nat.lt_of_succ_lt hk)]
      _ = ζ⁻¹ ^ (k + 1 + 1) * α := by rw [pow_add, pow_one]; ring

/-- Taylor coefficient recurrence `diskTaylorCoeff h n = - ∑ j ∈ range (n + 1), diskTaylorCoeff F j`
when `(z - 1) * h z = F z` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskTaylorCoeff_div_sub_one {F h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hrel : ∀ z ∈ ball (0 : ℂ) 1, (z - 1) * h z = F z) (n : ℕ) :
    diskTaylorCoeff h n = - ∑ j ∈ Finset.range (n + 1), diskTaylorCoeff F j := by
  have hF_rep : ∀ z ∈ ball (0 : ℂ) 1, F z = 0 + (z - 1) * h z := fun z hz ↦ by
    rw [zero_add, hrel z hz]
  induction n with
  | zero =>
    have h0 := diskTaylorCoeff_zero_of_factorization hh hF_rep
    simp only [zero_sub, one_mul] at h0; rw [Finset.sum_range_one]; linear_combination h0
  | succ n ih =>
    have hs := diskTaylorCoeff_succ_of_factorization hh hF_rep n; rw [one_mul] at hs
    rw [Finset.sum_range_succ, neg_add, ← ih]; linear_combination -hs

/-- Taylor coefficients of `z ↦ (1 - z)⁻¹` at `0` are all equal to `1`. -/
theorem diskTaylorCoeff_inv_one_sub (j : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ (1 - z)⁻¹) j = 1 := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦ by
    rw [← neg_sub z 1, neg_eq_zero] at h0
    exact sub_ne_zero_of_mem_ball_of_mem_sphere (by simp : (1 : ℂ) ∈ sphere 0 1) hz h0
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv hne
  have hrep : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) = 0 + (z - 1) * (-(1 - z)⁻¹) := fun z hz ↦ by
    field_simp [hne z hz]; ring
  induction j with
  | zero =>
    have h0 := diskTaylorCoeff_zero_of_factorization hd.neg hrep
    rw [show diskTaylorCoeff (fun _ : ℂ ↦ (1 : ℂ)) 0 = 1 by simp, zero_sub, one_mul,
      diskTaylorCoeff_neg] at h0; linear_combination -h0
  | succ j ih =>
    have hs := diskTaylorCoeff_succ_of_factorization hd.neg hrep j
    rw [one_mul, show diskTaylorCoeff (fun _ : ℂ ↦ (1 : ℂ)) (j + 1) = 0 by simp,
      diskTaylorCoeff_neg, diskTaylorCoeff_neg] at hs; linear_combination hs + ih

end TaylorRecurrence

/-! ### Oricyclic Convergence and Uniqueness from Factorization -/

section OricyclicLimitFromFactorization

/-- Finiteness of `D_{σ, m}(g)` implies Hardy finiteness `D_{σ, 0}(g) < ∞` for every `m : ℕ`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos {m : ℕ}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m g ≠ ⊤) :
    eWeightedDirichletIntegral unitCircleMeasure 0 g ≠ ⊤ := by
  cases m with
  | zero => exact hfin
  | succ m =>
    exact eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top (Nat.succ_pos m) hg hfin

private lemma norm_sq_tail_powerSeries_le {b : ℕ → ℂ} (hsumb : Summable (fun k ↦ ‖b k‖ ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (N : ℕ) :
    ‖∑' k : ℕ, b (k + N) * z ^ (k + N)‖ ^ 2 ≤
      (∑' k : ℕ, ‖b (k + N)‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ := by
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hgeom : Summable (fun k : ℕ ↦ (‖z‖ ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg _) hz2
  have hsum_R : Summable (fun k : ℕ ↦ ‖b (k + N) * z ^ (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      dsimp only [Function.comp_def]; rw [norm_mul, norm_pow]
      have hsqz : (‖z‖ ^ (k + N)) ^ 2 = (‖z‖ ^ 2) ^ (k + N) := by ring
      nlinarith [sq_nonneg (‖b (k + N)‖ - ‖z‖ ^ (k + N))])
      ((hsumb.comp_injective (add_left_injective N)).add
        (hgeom.comp_injective (add_left_injective N)))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hsum_R) 2).trans
    (le_of_tendsto (hsum_R.hasSum.tendsto_sum_nat.pow 2) (Eventually.of_forall fun K ↦ ?_))
  have hcs' : (∑ k ∈ Finset.range K, ‖b (k + N) * z ^ (k + N)‖) ^ 2 ≤
      (∑ k ∈ Finset.range K, ‖b (k + N)‖ ^ 2) * ∑ k ∈ Finset.range K, (‖z‖ ^ (k + N)) ^ 2 := by
    simpa only [norm_mul, norm_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k ↦ ‖b (k + N)‖) (fun k ↦ ‖z‖ ^ (k + N))
  refine hcs'.trans (mul_le_mul ((hsumb.comp_injective (add_left_injective N)).sum_le_tsum _
      fun _ _ ↦ sq_nonneg _) ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (tsum_nonneg fun _ ↦ sq_nonneg _))
  rw [← tsum_geometric_of_lt_one (sq_nonneg _) hz2]
  exact (Finset.sum_le_sum fun k _ ↦ by
    rw [show (‖z‖ ^ (k + N)) ^ 2 = (‖z‖ ^ 2) ^ (k + N) by ring, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _)
      (pow_le_one₀ (sq_nonneg _) hz2.le)).trans (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity)

/-- **Oricyclic boundary limit from $H^2$ factorization**: if $g \in H^2(\mathbb{D})$
and $f(z) = \alpha + (z - \zeta) g(z)$ on $\mathbb{D}$, then $f(z) \to \alpha$ as
$z \to \zeta$ inside every oricyclic region $\Omega_\zeta(\kappa)$ ($\kappa > 0$). -/
theorem tendsto_oricyclicRegion_of_factorization {ζ α : ℂ} (_hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : eWeightedDirichletIntegral unitCircleMeasure 0 g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto f (𝓝[oricyclicRegion ζ κ] ζ) (𝓝 α) := by
  have hsumb : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖ ^ 2) := by
    simpa using (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 hg).mp hg0
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let b : ℕ → ℂ := diskTaylorCoeff g
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsumb.hasSum.tendsto_sum_nat
    ((ε / (2 * κ)) ^ 2) (sq_pos_of_pos (div_pos hε (mul_pos two_pos hκ)))
  have htail_lt : ∑' k : ℕ, ‖b (k + N)‖ ^ 2 < (ε / (2 * κ)) ^ 2 := by
    have hdist := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (eq_sub_of_add_eq' (hsumb.sum_add_tsum_nat_add N)).symm ▸ (le_abs_self _).trans_lt hdist
  let M : ℝ := ∑ k ∈ Finset.range N, ‖b k‖
  refine ⟨ε / (2 * (M + 1)), div_pos hε (by positivity), fun z ⟨hzB, hzor⟩ hzd ↦ ?_⟩
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hzB, norm_nonneg z]
  have hg_eq : g z = (∑ k ∈ Finset.range N, b k * z ^ k) +
      (∑' k : ℕ, b (k + N) * z ^ (k + N)) := by
    have hs := hasSum_diskTaylorCoeff_mul_pow hg hzB
    rw [← hs.tsum_eq]; exact (hs.summable.sum_add_tsum_nat_add N).symm
  have hP_le : ‖∑ k ∈ Finset.range N, b k * z ^ k‖ ≤ M :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hzB).le))
  have hP_term : ‖(z - ζ) * ∑ k ∈ Finset.range N, b k * z ^ k‖ < ε / 2 := by
    rw [norm_mul]; calc ‖z - ζ‖ * ‖∑ k ∈ Finset.range N, b k * z ^ k‖ ≤ ‖z - ζ‖ * M :=
          mul_le_mul_of_nonneg_left hP_le (norm_nonneg _)
      _ < (ε / (2 * (M + 1))) * (M + 1) := by
          rcases eq_or_lt_of_le (show 0 ≤ M from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) with
            hM0 | hMpos
          · rw [← hM0, mul_zero]; exact mul_pos (div_pos hε (by positivity)) (by linarith)
          · exact (mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hzd) hMpos).trans_le
              (by gcongr; linarith)
      _ = ε / 2 := by
          have hM1 : M + 1 ≠ 0 := by positivity
          field_simp [hM1]
  have hR_term : ‖(z - ζ) * ∑' k : ℕ, b (k + N) * z ^ (k + N)‖ < ε / 2 := by
    have hzor_sq : ‖z - ζ‖ ^ 2 < κ ^ 2 * (1 - ‖z‖ ^ 2) := by
      have hpow := pow_lt_pow_left₀ hzor (norm_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [mul_pow, Real.sq_sqrt h1z_pos.le] at hpow
    have hsq_lt : ‖(z - ζ) * ∑' k : ℕ, b (k + N) * z ^ (k + N)‖ ^ 2 < (ε / 2) ^ 2 := by
      calc ‖(z - ζ) * ∑' k : ℕ, b (k + N) * z ^ (k + N)‖ ^ 2
          = ‖z - ζ‖ ^ 2 * ‖∑' k : ℕ, b (k + N) * z ^ (k + N)‖ ^ 2 := by rw [norm_mul, mul_pow]
        _ ≤ ‖z - ζ‖ ^ 2 * ((∑' k : ℕ, ‖b (k + N)‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (norm_sq_tail_powerSeries_le hsumb hzB N) (sq_nonneg _)
        _ < (κ ^ 2 * (1 - ‖z‖ ^ 2)) * ((ε / (2 * κ)) ^ 2 * (1 - ‖z‖ ^ 2)⁻¹) := by
            have hlt1 := mul_lt_mul_of_pos_right htail_lt (inv_pos.mpr h1z_pos)
            exact mul_lt_mul_of_nonneg hzor_sq hlt1 (sq_nonneg _) (by positivity)
        _ = (ε / 2) ^ 2 := by field_simp [h1z_pos.ne', hκ.ne']
    exact (abs_lt_of_sq_lt_sq' hsq_lt (by positivity)).2
  rw [dist_eq_norm, hrep z hzB, add_sub_cancel_left, hg_eq, mul_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Under `f z = α + (z - ζ) * g z` with `g ∈ H^2(𝔻)`, `localDouglasLimit ζ f = α`. -/
theorem localDouglasLimit_eq_of_factorization {ζ α : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : eWeightedDirichletIntegral unitCircleMeasure 0 g ≠ ⊤)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) :
    localDouglasLimit ζ f = α :=
  localDouglasLimit_eq_of_tendsto (tendsto_radial_of_tendsto_oricyclicRegion hζ zero_lt_one
    (tendsto_oricyclicRegion_of_factorization hζ hg hg0 hrep zero_lt_one))

/-- Uniqueness of `(α, g)` in the local Douglas factorization when `g ∈ H^2(𝔻)`. -/
theorem eqOn_of_factorization_eq {ζ α₁ α₂ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g₁ g₂ : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1))
    (hg₁_fin : eWeightedDirichletIntegral unitCircleMeasure 0 g₁ ≠ ⊤)
    (hg₂_fin : eWeightedDirichletIntegral unitCircleMeasure 0 g₂ ≠ ⊤)
    (hrep₁ : ∀ z ∈ ball (0 : ℂ) 1, f z = α₁ + (z - ζ) * g₁ z)
    (hrep₂ : ∀ z ∈ ball (0 : ℂ) 1, f z = α₂ + (z - ζ) * g₂ z) :
    α₁ = α₂ ∧ Set.EqOn g₁ g₂ (ball (0 : ℂ) 1) := by
  have hα : α₁ = α₂ := (localDouglasLimit_eq_of_factorization hζ hg₁ hg₁_fin hrep₁).symm.trans
    (localDouglasLimit_eq_of_factorization hζ hg₂ hg₂_fin hrep₂)
  refine ⟨hα, fun z hz ↦ ?_⟩
  have heq : α₁ + (z - ζ) * g₁ z = α₂ + (z - ζ) * g₂ z := (hrep₁ z hz).symm.trans (hrep₂ z hz)
  rw [hα] at heq
  exact mul_left_cancel₀ (sub_ne_zero_of_mem_ball_of_mem_sphere hζ hz) (add_left_cancel heq)

end OricyclicLimitFromFactorization

end Complex
