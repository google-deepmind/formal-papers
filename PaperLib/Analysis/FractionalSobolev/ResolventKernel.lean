module

public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import PaperLib.Analysis.Sobolev.BesselKernel

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Subordinated Fractional Heat and Resolvent Kernels on Fractional Sobolev Spaces

Let `E` be a finite-dimensional real inner product space of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, and let `0 < s < 1` and `η > 0`.

This module constructs the positive `s`-stable subordinator heat kernel `fracHeatKernel s t` and
the fractional Bessel-type resolvent kernel `fracResolventKernel s η` associated to
`(-Δ)^s + η` via Bochner subordination of the Euclidean heat kernel `TauCeti.heatKernel`, and
develops their pointwise on-diagonal and off-diagonal bounds, local Riesz singular upper bound,
uniform strict positivity on compact balls, vanishing at infinity, exact `L¹` masses, and `L^q`
membership for `1 ≤ q < N / (N - 2s)`.

## Main declarations

* `TauCeti.RealFracSobolev.fracSubordinatorMeasure`,
  `TauCeti.RealFracSobolev.fracSubordinatorMeasure_def`,
  `TauCeti.RealFracSobolev.isFiniteMeasure_fracSubordinatorMeasure`,
  `TauCeti.RealFracSobolev.isProbabilityMeasure_fracSubordinatorMeasure`,
  `TauCeti.RealFracSobolev.laplaceTransform_fracSubordinatorMeasure`,
  `TauCeti.RealFracSobolev.fracSubordinatorMeasure_tail_le`,
  `TauCeti.RealFracSobolev.lintegral_enorm_rpow_neg_fracSubordinatorMeasure`,
  `TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero`,
  `TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_eq`,
  `TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_le`:
  `s`-stable subordinator measure `μ_{s,t}`, Laplace transform, Pareto tail bound, exact
  negative-moment identities and bounds, and atomlessness at `0`.
* `TauCeti.RealFracSobolev.fracHeatKernel`, `TauCeti.RealFracSobolev.fracHeatKernel_def`,
  `TauCeti.RealFracSobolev.fracHeatKernel_of_pos`,
  `TauCeti.RealFracSobolev.fracHeatKernel_of_not_pos`,
  `TauCeti.RealFracSobolev.fracHeatKernel_neg`, `TauCeti.RealFracSobolev.fracHeatKernel_nonneg`,
  `TauCeti.RealFracSobolev.fracHeatKernel_pos`,
  `TauCeti.RealFracSobolev.exists_fracHeatKernel_onDiag_le`,
  `TauCeti.RealFracSobolev.exists_fracHeatKernel_tail_le`,
  `TauCeti.RealFracSobolev.integrable_fracHeatKernel`,
  `TauCeti.RealFracSobolev.integral_fracHeatKernel`:
  subordinated fractional heat kernel with `_def`, `_of_pos`, symmetry, strict positivity,
  on-diagonal and polynomial tail bounds, and unit `L¹` mass.
* `TauCeti.RealFracSobolev.fracResolventKernel`,
  `TauCeti.RealFracSobolev.fracResolventKernel_def`,
  `TauCeti.RealFracSobolev.fracResolventKernel_of_pos`,
  `TauCeti.RealFracSobolev.fracResolventKernel_of_not_pos`,
  `TauCeti.RealFracSobolev.fracResolventKernel_neg`,
  `TauCeti.RealFracSobolev.fracResolventKernel_nonneg`,
  `TauCeti.RealFracSobolev.fracResolventKernel_pos`,
  `TauCeti.RealFracSobolev.exists_fracResolventKernel_tail_le`,
  `TauCeti.RealFracSobolev.tendsto_fracResolventKernel_cobounded_zero`,
  `TauCeti.RealFracSobolev.exists_pos_le_fracResolventKernel_closedBall`,
  `TauCeti.RealFracSobolev.exists_pos_ae_le_fracResolventKernel_closedBall`,
  `TauCeti.RealFracSobolev.exists_fracResolventKernel_riesz_le`,
  `TauCeti.RealFracSobolev.integrable_fracResolventKernel`,
  `TauCeti.RealFracSobolev.integral_fracResolventKernel`,
  `TauCeti.RealFracSobolev.memLp_fracResolventKernel`:
  subordinated fractional resolvent kernel with `_def`, `_of_pos`, symmetry, strict positivity
  and uniform compact-ball lower bounds, tail and Riesz singular upper bounds, vanishing at
  infinity, exact `L¹` mass `η⁻¹`, and `L^q` integrability for `1 ≤ q < N / (N - 2s)`.
-/

public section

noncomputable section

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  Topology

/-! ### 1. Fractional Subordinator Measure, Tail Bounds, and Negative Moments -/

section Subordinator

/-- The `s`-stable subordinator measure `μ_{s,t}` on `ℝ≥0` associated with the Bernstein power
function `r ↦ r ^ s` at nonnegative time `t.toNNReal`, representing `r ↦ exp (-t * r ^ s)` for
`0 ≤ s ≤ 1` and `0 ≤ t`. -/
def fracSubordinatorMeasure (s t : ℝ) : Measure ℝ≥0 :=
  TauCeti.subordinatorMeasure (fun r : ℝ ↦ r ^ s) t.toNNReal

/-- Definitional formula for `fracSubordinatorMeasure`. -/
theorem fracSubordinatorMeasure_def (s t : ℝ) :
    fracSubordinatorMeasure s t =
      TauCeti.subordinatorMeasure (fun r : ℝ ↦ r ^ s) t.toNNReal := by rfl

/-- Every `fracSubordinatorMeasure s t` is a finite Borel measure on `ℝ≥0`. -/
instance isFiniteMeasure_fracSubordinatorMeasure (s t : ℝ) :
    IsFiniteMeasure (fracSubordinatorMeasure s t) := by
  rw [fracSubordinatorMeasure_def]; infer_instance

/-- For `0 < s ≤ 1` and `0 ≤ t`, `fracSubordinatorMeasure s t` is a probability measure. -/
theorem isProbabilityMeasure_fracSubordinatorMeasure {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 ≤ t) : IsProbabilityMeasure (fracSubordinatorMeasure s t) := by
  rw [fracSubordinatorMeasure_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.toNNReal_zero, TauCeti.subordinatorMeasure_zero]; infer_instance
  · rw [(TauCeti.isBernsteinFunction_rpow hs₀.le hs₁).isProbabilityMeasure_subordinatorMeasure_iff
      (Real.toNNReal_pos.mpr ht_pos)]
    exact Real.zero_rpow hs₀.ne'

/-- Laplace transform of `fracSubordinatorMeasure s t` for `0 ≤ s ≤ 1`, `0 ≤ t`, and `0 ≤ r`. -/
theorem laplaceTransform_fracSubordinatorMeasure {s t r : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    TauCeti.laplaceTransform (fracSubordinatorMeasure s t) r = Real.exp (-(t * r ^ s)) := by
  rw [fracSubordinatorMeasure_def,
    (TauCeti.isBernsteinFunction_rpow hs₀ hs₁).laplaceTransform_subordinatorMeasure _ hr,
    Real.coe_toNNReal t ht]

/-- Pareto tail bound for the `s`-stable subordinator measure: for `0 < s ≤ 1`, `0 < t`, and
`0 < R`, `(μ_{s,t} {u | R < u}).toReal ≤ (1 - exp (-1))⁻¹ * t * R ^ (-s)`. -/
theorem fracSubordinatorMeasure_tail_le {s t R : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t)
    (hR : 0 < R) :
    (fracSubordinatorMeasure s t {u : ℝ≥0 | R < (u : ℝ)}).toReal ≤
      (1 - Real.exp (-1))⁻¹ * t * R ^ (-s) := by
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁ ht.le
  have hsub : {u : ℝ≥0 | R < (u : ℝ)} ⊆ (Metric.closedBall (0 : ℝ≥0) R)ᶜ := fun u hu ↦ by
    simpa [NNReal.dist_eq, abs_of_nonneg u.coe_nonneg] using hu
  have hmarkov := (measure_mono hsub).trans
    (TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div
      (fracSubordinatorMeasure s t) (inv_pos.mpr hR) hR)
  rw [inv_mul_cancel₀ hR.ne'] at hmarkov
  have hgap : (fracSubordinatorMeasure s t).real univ -
      TauCeti.laplaceTransform (fracSubordinatorMeasure s t) R⁻¹ ≤ t * R ^ (-s) := by
    rw [probReal_univ,
      laplaceTransform_fracSubordinatorMeasure hs₀.le hs₁ ht.le (inv_nonneg.mpr hR.le),
      Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
    linarith [Real.one_sub_le_exp_neg (t * R ^ (-s))]
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hnn : 0 ≤ ((fracSubordinatorMeasure s t).real univ -
      TauCeti.laplaceTransform (fracSubordinatorMeasure s t) R⁻¹) / (1 - Real.exp (-1)) := by
    refine div_nonneg ?_ hc_pos.le
    rw [probReal_univ,
      laplaceTransform_fracSubordinatorMeasure hs₀.le hs₁ ht.le (inv_nonneg.mpr hR.le)]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  calc (fracSubordinatorMeasure s t {u : ℝ≥0 | R < (u : ℝ)}).toReal
      ≤ ((fracSubordinatorMeasure s t).real univ -
          TauCeti.laplaceTransform (fracSubordinatorMeasure s t) R⁻¹) / (1 - Real.exp (-1)) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov).trans_eq (ENNReal.toReal_ofReal hnn)
    _ ≤ (t * R ^ (-s)) / (1 - Real.exp (-1)) := div_le_div_of_nonneg_right hgap hc_pos.le
    _ = (1 - Real.exp (-1))⁻¹ * t * R ^ (-s) := by ring

/-- Integrability of `t ↦ t ^ (a - 1) * exp (-(η * t))` on `Ioi 0` for `0 < a` and `0 < η`. -/
private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(η * t))) (Ioi 0) volume := by
  let ψ : ℝ → ℝ := fun v ↦ v / η
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, ψ]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ div_pos hv hη,
      fun ht ↦ ⟨η * t, by positivity, mul_div_cancel_left₀ t hη.ne'⟩⟩
  have hψ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ η⁻¹ (Ioi 0) v := fun v _ ↦
    (((hasDerivAt_id v).div_const η).hasDerivWithinAt).congr_deriv (by simp [one_div])
  have hψ_mono : MonotoneOn ψ (Ioi 0) := fun _ _ _ _ hle ↦ div_le_div_of_nonneg_right hle hη.le
  rw [← hψ_img, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hψ_deriv hψ_mono]
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent ha).const_mul (η ^ (-a)))
    (fun v hv ↦ ?_) measurableSet_Ioi
  have hv_pos : 0 < v := hv
  dsimp only [ψ, smul_eq_mul]
  rw [Real.div_rpow hv_pos.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
    mul_div_cancel₀ _ hη.ne', ← Real.rpow_neg_one η,
    show -a = -1 + -(a - 1) by ring, Real.rpow_add hη]
  ring

/-- Stretched-exponential Gamma integral: for `0 < α`, `0 < s`, and `0 < t`,
`∫⁻ r in Ioi 0, ofReal (r ^ (α - 1) * exp (-(t * r ^ s)))` equals
`ofReal (s⁻¹ * Γ(α / s) * t ^ (-α / s))`. -/
private lemma lintegral_rpow_mul_exp_neg_rpow {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1) * Real.exp (-(t * r ^ s))) =
      ENNReal.ofReal (s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s)) := by
  let φ : ℝ → ℝ := fun v ↦ (v / t) ^ s⁻¹
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Ioi, φ]
    refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (div_pos hv ht) _, fun hr ↦
      ⟨t * r ^ s, by positivity, ?_⟩⟩
    rw [mul_div_cancel_left₀ _ ht.ne', ← Real.rpow_mul hr.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  have hφ_deriv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (s⁻¹ * t⁻¹ * (v / t) ^ (s⁻¹ - 1)) (Ioi 0) v := fun v hv ↦ by
    have hvt : 0 < v / t := div_pos hv ht
    have hd := (((hasDerivAt_id v).div_const t).rpow_const (p := s⁻¹)
      (Or.inl hvt.ne')).hasDerivWithinAt (s := Ioi 0)
    exact hd.congr_deriv (by simp only [id_eq, one_div]; ring)
  have hφ_mono : MonotoneOn φ (Ioi 0) := fun v₁ hv₁ _ _ hle ↦
    Real.rpow_le_rpow (div_nonneg (mem_Ioi.mp hv₁).le ht.le)
      (div_le_div_of_nonneg_right hle ht.le) (inv_nonneg.mpr hs.le)
  rw [← hφ_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    hφ_deriv hφ_mono]
  have hcongr : ∀ v ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (s⁻¹ * t⁻¹ * (v / t) ^ (s⁻¹ - 1)) *
          ENNReal.ofReal ((φ v) ^ (α - 1) * Real.exp (-(t * (φ v) ^ s))) =
        ENNReal.ofReal (s⁻¹ * t ^ (-α / s)) *
          ENNReal.ofReal (v ^ (α / s - 1) * Real.exp (-v)) := fun v hv ↦ by
    have hv_pos : 0 < v := hv
    have hvt : 0 < v / t := div_pos hv_pos ht
    have hφs : t * (φ v) ^ s = v := by
      simp only [φ, ← Real.rpow_mul hvt.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
      exact mul_div_cancel₀ v ht.ne'
    have hpow : s⁻¹ * t⁻¹ * (v / t) ^ (s⁻¹ - 1) * (φ v) ^ (α - 1) =
        s⁻¹ * t ^ (-α / s) * v ^ (α / s - 1) := by
      simp only [φ, ← Real.rpow_mul hvt.le]
      rw [mul_assoc (s⁻¹ * t⁻¹), ← Real.rpow_add hvt,
        show s⁻¹ - 1 + s⁻¹ * (α - 1) = α / s - 1 by field_simp; ring,
        Real.div_rpow hv_pos.le ht.le, div_eq_mul_inv,
        ← Real.rpow_neg ht.le, ← Real.rpow_neg_one t,
        show -α / s = -1 + -(α / s - 1) by ring, Real.rpow_add ht]
      ring
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hφs,
      ← mul_assoc, hpow, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hγ_int : IntegrableOn (fun v : ℝ ↦ v ^ (α / s - 1) * Real.exp (-v)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (div_pos hα hs)).congr_fun (fun _ _ ↦ mul_comm _ _)
      measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by have : 0 < v := hv; positivity),
    show ∫ v in Ioi (0 : ℝ), v ^ (α / s - 1) * Real.exp (-v) = Real.Gamma (α / s) by
      rw [Real.Gamma_eq_integral (div_pos hα hs)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact negative-moment identity for `fracSubordinatorMeasure s t`: for `0 < s ≤ 1`, `0 < α`,
and `0 < t`, `∫⁻ u : ℝ≥0, ‖(u : ℝ)‖ₑ ^ (-α) ∂μ_{s,t}` equals
`ENNReal.ofReal ((Real.Gamma α)⁻¹ * s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s))`. -/
theorem lintegral_enorm_rpow_neg_fracSubordinatorMeasure {s t α : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (hα : 0 < α) :
    ∫⁻ u : ℝ≥0, ‖(u : ℝ)‖ₑ ^ (-α) ∂(fracSubordinatorMeasure s t) =
      ENNReal.ofReal ((Real.Gamma α)⁻¹ * s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s)) := by
  set μ := fracSubordinatorMeasure s t
  have hγ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hmeas_prod : Measurable (Function.uncurry fun (r : ℝ) (u : ℝ≥0) ↦
      ENNReal.ofReal (r ^ (α - 1) * Real.exp (-((u : ℝ) * r)))) :=
    ENNReal.measurable_ofReal.comp <| (measurable_fst.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.coe_nnreal_real.mul
        measurable_fst).neg)
  have htonelli :
      ∫⁻ u : ℝ≥0, (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (α - 1) * Real.exp (-((u : ℝ) * r)))) ∂μ =
        ENNReal.ofReal (s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s)) := by
    rw [← lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (r ^ (α - 1) * Real.exp (-((u : ℝ) * r))) ∂μ =
          ENNReal.ofReal (r ^ (α - 1) * Real.exp (-(t * r ^ s))) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        show ∀ u : ℝ≥0, -((u : ℝ) * r) = -(r * (u : ℝ)) from fun _ ↦ by ring]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_exp_neg_mul μ hr_pos.le)
          (.of_forall fun _ ↦ Real.exp_nonneg _),
        ← TauCeti.laplaceTransform_apply,
        laplaceTransform_fracSubordinatorMeasure hs₀.le hs₁ ht.le hr_pos.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    exact lintegral_rpow_mul_exp_neg_rpow hα hs₀ ht
  have hpoint : ∀ u : ℝ≥0,
      ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1) * Real.exp (-((u : ℝ) * r))) =
        ‖(u : ℝ)‖ₑ ^ (-α) := fun u ↦ by
    rcases eq_or_lt_of_le u.coe_nonneg with hu0 | hu_pos
    · rw [← hu0, eNorm_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hα)]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
      have htop : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (α - 1)) = ⊤ := by
        by_contra hlt
        have hint : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1)) (Ioi 1) volume :=
          ⟨(measurable_id.pow_const _).aestronglyMeasurable.restrict,
            lt_of_le_of_lt ((lintegral_mono_set (Ioi_subset_Ioi zero_le_one)).trans_eq
              (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
                Real.eNorm_eq_ofReal (Real.rpow_nonneg (mem_Ioi.mp hr).le _)))
              (lt_top_iff_ne_top.mpr hlt)⟩
        linarith [(integrableOn_Ioi_rpow_iff (s := α - 1) zero_lt_one).mp hint]
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ_pos)).ne']
    · rw [Real.eNorm_eq_ofReal hu_pos.le, ENNReal.ofReal_rpow_of_pos hu_pos,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_Ioi hα hu_pos)
          ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by have : 0 < r := hr; positivity),
        Real.integral_rpow_mul_exp_neg_mul_Ioi hα hu_pos, one_div, Real.inv_rpow hu_pos.le,
        ← Real.rpow_neg hu_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hγ_pos.ne']
  simp_rw [← hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htonelli,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le)]
  congr 1; ring

/-- For `0 < s ≤ 1` and `0 < t`, the subordinator measure `μ_{s,t}` has no atom at `0`. -/
@[simp]
theorem fracSubordinatorMeasure_singleton_zero {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) : fracSubordinatorMeasure s t {0} = 0 := by
  by_contra hne
  have h1 := lintegral_enorm_rpow_neg_fracSubordinatorMeasure hs₀ hs₁ ht one_pos
  have htop : ⊤ ≤ ∫⁻ u : ℝ≥0, ‖(u : ℝ)‖ₑ ^ (-1 : ℝ) ∂(fracSubordinatorMeasure s t) := by
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in ({0} : Set ℝ≥0), ⊤ ∂(fracSubordinatorMeasure s t) :=
            (ENNReal.top_mul hne).symm.trans (setLIntegral_const ({0} : Set ℝ≥0) ⊤).symm
      _ ≤ ∫⁻ u in ({0} : Set ℝ≥0), ‖(u : ℝ)‖ₑ ^ (-1 : ℝ) ∂(fracSubordinatorMeasure s t) :=
          setLIntegral_mono' (measurableSet_singleton 0) fun u hu ↦ by
            rw [mem_singleton_iff.mp hu, NNReal.coe_zero, eNorm_zero,
              ENNReal.zero_rpow_of_neg (by norm_num)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact ENNReal.ofReal_ne_top (top_unique (h1 ▸ htop))

/-- Negative-moment identity for `fracSubordinatorMeasure s t` with `ofReal ((u : ℝ) ^ (-α))`:
for `0 < s ≤ 1`, `0 < α`, and `0 < t`,
`∫⁻ u : ℝ≥0, ofReal ((u : ℝ) ^ (-α)) ∂μ_{s,t} = ofReal ((Γ α)⁻¹ * s⁻¹ * Γ(α / s) * t ^ (-α / s))`.
-/
theorem lintegral_rpow_neg_fracSubordinatorMeasure_eq {s t α : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (hα : 0 < α) :
    ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-α)) ∂(fracSubordinatorMeasure s t) =
      ENNReal.ofReal ((Real.Gamma α)⁻¹ * s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s)) := by
  rw [← lintegral_enorm_rpow_neg_fracSubordinatorMeasure hs₀ hs₁ ht hα]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)]
    with u hu
  have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  rw [Real.eNorm_eq_ofReal hu_pos.le, ENNReal.ofReal_rpow_of_pos hu_pos]

/-- Explicit negative-moment inequality for `fracSubordinatorMeasure s t`: for `0 < s ≤ 1` and
`0 < α`, there exists `C > 0` such that for all `0 < t`,
`∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-α)) ∂μ_{s,t} ≤ ENNReal.ofReal (C * t ^ (-α / s))`. -/
theorem lintegral_rpow_neg_fracSubordinatorMeasure_le {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-α)) ∂(fracSubordinatorMeasure s t) ≤
        ENNReal.ofReal (C * t ^ (-α / s)) :=
  ⟨(Real.Gamma α)⁻¹ * s⁻¹ * Real.Gamma (α / s), by positivity, fun t ht ↦
    (lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁ ht hα).le⟩

/-- Bochner integrability of `(u : ℝ) ^ (-α)` against `fracSubordinatorMeasure s t` for `0 < α`. -/
private lemma integrable_rpow_neg_fracSubordinatorMeasure {s t α : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (hα : 0 < α) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ (-α)) (fracSubordinatorMeasure s t) := by
  refine ⟨(measurable_coe_nnreal_real.pow_const _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-α)‖ₑ ∂(fracSubordinatorMeasure s t)) =
      ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-α)) ∂(fracSubordinatorMeasure s t) from
      lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg u.coe_nonneg _),
    lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁ ht hα]
  exact ENNReal.ofReal_lt_top

/-- Bochner negative-moment evaluation for `fracSubordinatorMeasure s t`. -/
private lemma integral_rpow_neg_fracSubordinatorMeasure {s t α : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (hα : 0 < α) :
    ∫ u : ℝ≥0, (u : ℝ) ^ (-α) ∂(fracSubordinatorMeasure s t) =
      (Real.Gamma α)⁻¹ * s⁻¹ * Real.Gamma (α / s) * t ^ (-α / s) := by
  have hint := integrable_rpow_neg_fracSubordinatorMeasure hs₀ hs₁ ht hα
  have hnn : 0 ≤ᵐ[fracSubordinatorMeasure s t] fun u : ℝ≥0 ↦ (u : ℝ) ^ (-α) :=
    .of_forall fun u ↦ Real.rpow_nonneg u.coe_nonneg _
  rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ofReal_integral_eq_lintegral_ofReal hint hnn,
    lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁ ht hα,
    ENNReal.toReal_ofReal (by positivity)]

/-- Truncated first-moment bound on `(0, R]` for `fracSubordinatorMeasure s t`: for `0 < s < 1`,
`0 < t`, and `0 < R`,
`∫ u in {u | u ≤ R}, (u : ℝ) ∂μ_{s,t} ≤ (1 - s)⁻¹ * (1 - exp (-1))⁻¹ * t * R ^ (1 - s)`. -/
private lemma setIntegral_coe_Iic_fracSubordinatorMeasure_le {s t R : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (ht : 0 < t) (hR : 0 < R) :
    ∫ u : ℝ≥0 in {u : ℝ≥0 | (u : ℝ) ≤ R}, (u : ℝ) ∂(fracSubordinatorMeasure s t) ≤
      (1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s) := by
  set μ := fracSubordinatorMeasure s t
  set S : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ) ≤ R}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_coe_nnreal_real measurable_const
  let f : ℝ≥0 → ℝ := S.indicator (fun u ↦ (u : ℝ))
  have hf_meas : Measurable f := measurable_coe_nnreal_real.indicator hS_meas
  have hf_bdd : ∀ u : ℝ≥0, ‖f u‖ ≤ R := fun u ↦ by
    by_cases hu : u ∈ S
    · simp only [f, indicator_of_mem hu, Real.norm_of_nonneg u.coe_nonneg]; exact hu
    · simp only [f, indicator_of_notMem hu, norm_zero]; exact hR.le
  have hf_int : Integrable f μ := (integrable_const R).mono' hf_meas.aestronglyMeasurable
    (.of_forall hf_bdd)
  have hf_nn : 0 ≤ᵐ[μ] f := .of_forall fun u ↦ indicator_nonneg (fun v _ ↦ v.coe_nonneg) u
  have hlayer := (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).trans
    (lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas.aemeasurable)
  have hcut : ∫⁻ v in Ioi (0 : ℝ), μ {u : ℝ≥0 | v < f u} ≤
      ∫⁻ v in Ioo (0 : ℝ) R, ENNReal.ofReal ((1 - Real.exp (-1))⁻¹ * t * v ^ (-s)) := by
    have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) R ∪ Ici R := by
      ext v; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hv ↦ lt_or_ge v R |>.imp (fun h ↦ ⟨hv, h⟩) id,
        fun h ↦ h.elim And.left (lt_of_lt_of_le hR)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ici R) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have hzero : ∫⁻ v in Ici R, μ {u : ℝ≥0 | v < f u} = 0 :=
      setLIntegral_eq_zero measurableSet_Ici fun v (hv : R ≤ v) ↦ by
        have hemp : {u : ℝ≥0 | v < f u} = ∅ := eq_empty_iff_forall_notMem.mpr fun u (hu : v < f u) ↦
          not_lt_of_ge ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hf_bdd u).trans hv)) hu
        simp [hemp]
    rw [hzero, add_zero]
    refine setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ?_
    have hsub : {u : ℝ≥0 | v < f u} ⊆ {u : ℝ≥0 | v < (u : ℝ)} := fun u hu ↦ by
      by_cases huS : u ∈ S
      · simpa [f, huS] using hu
      · exfalso; simp [f, huS] at hu; linarith [hv.1]
    exact (measure_mono hsub).trans ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (fracSubordinatorMeasure_tail_le hs₀ hs₁.le ht hv.1)))
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hs1 : 0 < 1 - s := sub_pos.mpr hs₁
  have hrpow_int : IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-1))⁻¹ * t * v ^ (-s))
      (Ioo 0 R) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR |>.mpr (by linarith)).const_mul _
  have hrpow_eval : ∫ v in Ioo (0 : ℝ) R, (1 - Real.exp (-1))⁻¹ * t * v ^ (-s) =
      (1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith : -1 < -s)),
      Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
    ring_nf
  rw [← integral_indicator hS_meas]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlayer ▸ hcut.trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hrpow_int
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ by have : 0 < v := hv.1; positivity),
    hrpow_eval]

end Subordinator

/-! ### 2. Subordinated Fractional Heat and Resolvent Kernels -/

section KernelDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subordinated **fractional heat kernel** `p_s(t, x)` on a real inner product space `E` for
`0 < s < 1` and `0 < t`, defined by `∫ u : ℝ≥0, heatKernel u x ∂(fracSubordinatorMeasure s t)`
(and `0` outside `0 < s < 1` and `0 < t`). -/
def fracHeatKernel (s t : ℝ) (x : E) : ℝ :=
  if 0 < s ∧ s < 1 ∧ 0 < t then
    ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) x ∂(fracSubordinatorMeasure s t)
  else 0

/-- Definitional formula for `fracHeatKernel`. -/
theorem fracHeatKernel_def (s t : ℝ) (x : E) :
    fracHeatKernel s t x =
      if 0 < s ∧ s < 1 ∧ 0 < t then
        ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) x ∂(fracSubordinatorMeasure s t)
      else 0 := by rfl

/-- Evaluation of `fracHeatKernel s t x` in the active regime `0 < s < 1` and `0 < t`. -/
theorem fracHeatKernel_of_pos {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (x : E) :
    fracHeatKernel s t x =
      ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) x ∂(fracSubordinatorMeasure s t) := by
  simp [fracHeatKernel_def, hs₀, hs₁, ht]

/-- Outside `0 < s < 1` and `0 < t`, `fracHeatKernel` vanishes identically. -/
theorem fracHeatKernel_of_not_pos {s t : ℝ} (h : ¬(0 < s ∧ s < 1 ∧ 0 < t)) (x : E) :
    fracHeatKernel s t x = 0 := by
  simp [fracHeatKernel_def, h]

/-- Spatial evenness of `fracHeatKernel`. -/
@[simp, grind =]
theorem fracHeatKernel_neg (s t : ℝ) (x : E) :
    fracHeatKernel s t (-x) = fracHeatKernel s t x := by
  simp [fracHeatKernel_def]

/-- Pointwise nonnegativity of `fracHeatKernel` for all `s, t : ℝ` and `x : E`. -/
theorem fracHeatKernel_nonneg (s t : ℝ) (x : E) : 0 ≤ fracHeatKernel s t x := by
  by_cases h : 0 < s ∧ s < 1 ∧ 0 < t
  · obtain ⟨hs₀, hs₁, ht⟩ := h
    rw [fracHeatKernel_of_pos hs₀ hs₁ ht]
    refine integral_nonneg_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)] with u hu
    exact (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) x).le
  · simp [fracHeatKernel_of_not_pos h]

/-- The subordinated **fractional resolvent kernel** `G_{s,η}(x)` of `(-Δ)^s + η` on `E` for
`0 < s < 1` and `0 < η`, defined by `∫ t in Ioi 0, exp (-η * t) * fracHeatKernel s t x`
(and `0` outside `0 < s < 1` and `0 < η`). -/
def fracResolventKernel (s η : ℝ) (x : E) : ℝ :=
  if 0 < s ∧ s < 1 ∧ 0 < η then
    ∫ t in Ioi (0 : ℝ), Real.exp (-η * t) * fracHeatKernel s t x
  else 0

/-- Definitional formula for `fracResolventKernel`. -/
theorem fracResolventKernel_def (s η : ℝ) (x : E) :
    fracResolventKernel s η x =
      if 0 < s ∧ s < 1 ∧ 0 < η then
        ∫ t in Ioi (0 : ℝ), Real.exp (-η * t) * fracHeatKernel s t x
      else 0 := by rfl

/-- Evaluation of `fracResolventKernel s η x` in the active regime `0 < s < 1` and `0 < η`. -/
theorem fracResolventKernel_of_pos {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) (x : E) :
    fracResolventKernel s η x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-η * t) * fracHeatKernel s t x := by
  simp [fracResolventKernel_def, hs₀, hs₁, hη]

/-- Outside `0 < s < 1` and `0 < η`, `fracResolventKernel` vanishes identically. -/
theorem fracResolventKernel_of_not_pos {s η : ℝ} (h : ¬(0 < s ∧ s < 1 ∧ 0 < η)) (x : E) :
    fracResolventKernel s η x = 0 := by
  simp [fracResolventKernel_def, h]

/-- Spatial evenness of `fracResolventKernel`. -/
@[simp, grind =]
theorem fracResolventKernel_neg (s η : ℝ) (x : E) :
    fracResolventKernel s η (-x) = fracResolventKernel s η x := by
  simp [fracResolventKernel_def]

/-- Pointwise nonnegativity of `fracResolventKernel` for all `s, η : ℝ` and `x : E`. -/
theorem fracResolventKernel_nonneg (s η : ℝ) (x : E) : 0 ≤ fracResolventKernel s η x := by
  by_cases h : 0 < s ∧ s < 1 ∧ 0 < η
  · obtain ⟨hs₀, hs₁, hη⟩ := h
    rw [fracResolventKernel_of_pos hs₀ hs₁ hη]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x)
  · simp [fracResolventKernel_of_not_pos h]

end KernelDefs

/-! ### 3. Pointwise Bounds, Strict Positivity, `L^q` Membership, and Gradient Decay -/

section PointwiseAndLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Elementary Gaussian polynomial bound: for `m ≥ 0` and `y ≥ 0`,
`y ^ m * exp (-y) ≤ (m + 1) ^ m`. -/
private lemma rpow_mul_exp_neg_le {m y : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) :
    y ^ m * Real.exp (-y) ≤ (m + 1) ^ m := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp only [Real.rpow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [Real.zero_rpow hm_pos.ne', zero_mul]; positivity
    · have hpow : (y / m) ^ m ≤ Real.exp y := by
        calc (y / m) ^ m ≤ (Real.exp (y / m)) ^ m := Real.rpow_le_rpow (by positivity)
              ((Real.add_one_le_exp (y / m)).trans' (by linarith)) hm_pos.le
          _ = Real.exp y := by rw [← Real.exp_mul, div_mul_cancel₀ _ hm_pos.ne']
      refine (le_trans ?_ (Real.rpow_le_rpow hm_pos.le (by linarith) hm_pos.le))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
      calc y ^ m = m ^ m * (y / m) ^ m := by
            rw [Real.div_rpow hy_pos.le hm_pos.le]
            field_simp [(Real.rpow_pos_of_pos hm_pos m).ne']
        _ ≤ m ^ m * Real.exp y := mul_le_mul_of_nonneg_left hpow (by positivity)

omit [FiniteDimensional ℝ E] in
/-- Joint measurability of `(u, x) ↦ heatKernel u x`. -/
private lemma measurable_heatKernel_uncurry :
    Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) := by
  have heq : (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) =
      fun p : ℝ≥0 × E ↦ (4 * π * (p.1 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 : ℝ))) := funext fun _ ↦ TauCeti.heatKernel_apply _ _
  rw [heq]
  have hu : Measurable (fun p : ℝ≥0 × E ↦ (p.1 : ℝ)) := measurable_fst.coe_nnreal_real
  exact ((measurable_const.mul hu).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
        (measurable_const.mul hu)))

/-- Integrability of `u ↦ heatKernel u x` against `fracSubordinatorMeasure s t`. -/
private lemma integrable_heatKernel_fracSubordinatorMeasure {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (x : E) :
    Integrable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) (fracSubordinatorMeasure s t) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hmeas : AEStronglyMeasurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x)
      (fracSubordinatorMeasure s t) :=
    (measurable_heatKernel_uncurry.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hN0 : N = 0 := by simp [N, Module.finrank_zero_of_subsingleton]
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)] with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le]
    simpa [N, hN0] using TauCeti.heatKernel_le hu_pos x
  · have hN_pos : 0 < N / 2 := div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos
    refine ((integrable_rpow_neg_fracSubordinatorMeasure hs₀ hs₁ ht hN_pos).const_mul
      ((4 * π) ^ (-N / 2))).mono' hmeas ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)] with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le]
    exact (TauCeti.heatKernel_le hu_pos x).trans_eq <| by
      rw [show -(Module.finrank ℝ E : ℝ) / 2 = -(N / 2) by ring,
        Real.mul_rpow (by positivity) hu_pos.le]

/-- On-diagonal upper bound for `fracHeatKernel`: for `[Nontrivial E]` and `0 < s < 1`, there exists
`C₁ > 0` such that `fracHeatKernel s t x ≤ C₁ * t ^ (-N / (2 * s))` for all `t > 0` and `x : E`. -/
theorem exists_fracHeatKernel_onDiag_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 < t → ∀ x : E,
      fracHeatKernel s t x ≤ C₁ * t ^ (-(Module.finrank ℝ E : ℝ) / (2 * s)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN2 : 0 < N / 2 := div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos
  refine ⟨(4 * π) ^ (-N / 2) * ((Real.Gamma (N / 2))⁻¹ * s⁻¹ * Real.Gamma ((N / 2) / s)),
    by positivity, fun t ht x ↦ ?_⟩
  rw [fracHeatKernel_of_pos hs₀ hs₁ ht]
  refine (integral_mono_ae (integrable_heatKernel_fracSubordinatorMeasure hs₀ hs₁.le ht x)
    ((integrable_rpow_neg_fracSubordinatorMeasure hs₀ hs₁.le ht hN2).const_mul
      ((4 * π) ^ (-N / 2))) ?_).trans_eq ?_
  · filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)] with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    exact (TauCeti.heatKernel_le hu_pos x).trans_eq <| by
      rw [show -(Module.finrank ℝ E : ℝ) / 2 = -(N / 2) by ring,
        Real.mul_rpow (by positivity) hu_pos.le]
  · rw [integral_const_mul, integral_rpow_neg_fracSubordinatorMeasure hs₀ hs₁.le ht hN2,
      show -(N / 2) / s = -N / (2 * s) by ring]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Gaussian off-diagonal polynomial bound: for `α ≥ 0`, `u > 0`, and `x ≠ 0`,
`heatKernel u x ≤ (4π)^(-N/2) * 4^(N/2 + α) * (N/2 + α + 1)^(N/2 + α) * ‖x‖^(-N - 2α) * u^α`. -/
private lemma heatKernel_le_rpow_mul_norm_rpow {α u : ℝ} (hα : 0 ≤ α) (hu : 0 < u) {x : E}
    (hx : x ≠ 0) :
    TauCeti.heatKernel u x ≤
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * 4 ^ ((Module.finrank ℝ E : ℝ) / 2 + α) *
        ((Module.finrank ℝ E : ℝ) / 2 + α + 1) ^ ((Module.finrank ℝ E : ℝ) / 2 + α) *
          ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * α) * u ^ α := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : ℝ := ‖x‖ ^ 2 / (4 * u)
  have hbd := rpow_mul_exp_neg_le (m := N / 2 + α) (by positivity) (by positivity : 0 ≤ y)
  have hrew : TauCeti.heatKernel u x =
      (4 * π) ^ (-N / 2) * 4 ^ (N / 2 + α) * ‖x‖ ^ (-N - 2 * α) * u ^ α *
        (y ^ (N / 2 + α) * Real.exp (-y)) := by
    rw [TauCeti.heatKernel_apply, show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
      Real.mul_rpow (by positivity) hu.le, show -‖x‖ ^ 2 / (4 * u) = -y by simp [y]; ring]
    have hy_rpow : y ^ (N / 2 + α) =
        ‖x‖ ^ (N + 2 * α) * (4 : ℝ) ^ (-(N / 2 + α)) * u ^ (-(N / 2 + α)) := by
      simp only [y]
      rw [Real.div_rpow (sq_nonneg _) (by positivity), div_eq_mul_inv,
        Real.mul_rpow zero_le_four hu.le, mul_inv,
        ← Real.rpow_neg zero_le_four, ← Real.rpow_neg hu.le,
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
      push_cast; rw [show 2 * (N / 2 + α) = N + 2 * α by ring, mul_assoc]
    rw [hy_rpow]
    have hu_comb : u ^ (-N / 2) = u ^ α * u ^ (-(N / 2 + α)) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have h4_comb : (4 : ℝ) ^ (N / 2 + α) * (4 : ℝ) ^ (-(N / 2 + α)) = 1 := by
      rw [← Real.rpow_add four_pos, add_neg_cancel, Real.rpow_zero]
    have hx_comb : ‖x‖ ^ (-N - 2 * α) * ‖x‖ ^ (N + 2 * α) = 1 := by
      rw [← Real.rpow_add hx_pos, show -N - 2 * α + (N + 2 * α) = 0 by ring, Real.rpow_zero]
    calc (4 * π) ^ (-N / 2) * u ^ (-N / 2) * Real.exp (-y)
        = (4 * π) ^ (-N / 2) * (u ^ α * u ^ (-(N / 2 + α))) *
            ((4 ^ (N / 2 + α) * 4 ^ (-(N / 2 + α))) *
              (‖x‖ ^ (-N - 2 * α) * ‖x‖ ^ (N + 2 * α))) * Real.exp (-y) := by
          rw [← hu_comb, h4_comb, hx_comb, mul_one, mul_one]
      _ = _ := by ring
  rw [hrew]
  calc (4 * π) ^ (-N / 2) * 4 ^ (N / 2 + α) * ‖x‖ ^ (-N - 2 * α) * u ^ α *
        (y ^ (N / 2 + α) * Real.exp (-y))
      ≤ (4 * π) ^ (-N / 2) * 4 ^ (N / 2 + α) * ‖x‖ ^ (-N - 2 * α) * u ^ α *
          (N / 2 + α + 1) ^ (N / 2 + α) := by gcongr
    _ = _ := by ring

/-- Off-diagonal polynomial tail bound for `fracHeatKernel`: for `0 < s < 1`, there exists
`C₂ > 0` such that `fracHeatKernel s t x ≤ C₂ * t * ‖x‖ ^ (-N - 2 * s)` for all `t > 0` and
`x ≠ 0`. -/
theorem exists_fracHeatKernel_tail_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 0 < t → ∀ x : E, x ≠ 0 →
      fracHeatKernel s t x ≤ C₂ * t * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hs1 : 0 < 1 - s := sub_pos.mpr hs₁
  have hc_exp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set A₁ : ℝ := (4 * π) ^ (-N / 2) * 4 ^ (N / 2 + 1) * (N / 2 + 1 + 1) ^ (N / 2 + 1)
  set A₂ : ℝ := (4 * π) ^ (-N / 2)
  refine ⟨A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) + A₂ * (1 - Real.exp (-1))⁻¹,
    by positivity, fun t ht x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set R : ℝ := ‖x‖ ^ 2
  have hR_pos : 0 < R := sq_pos_of_pos hx_pos
  set μ := fracSubordinatorMeasure s t
  set S : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ) ≤ R}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_coe_nnreal_real measurable_const
  have hint := integrable_heatKernel_fracSubordinatorMeasure hs₀ hs₁.le ht x
  rw [fracHeatKernel_of_pos hs₀ hs₁ ht, ← integral_add_compl hS_meas hint]
  have h0 : ∀ᵐ u ∂μ, u ≠ 0 :=
    compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)
  have hint_uS : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ)) S μ :=
    (integrableOn_const (C := R) (hs := (measure_ne_top μ S))).mono'
      measurable_coe_nnreal_real.aestronglyMeasurable.restrict
      ((ae_restrict_mem hS_meas).mono fun u hu ↦ by rw [Real.norm_of_nonneg u.coe_nonneg]; exact hu)
  have hI1 : ∫ u in S, TauCeti.heatKernel (u : ℝ) x ∂μ ≤
      A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) * t * ‖x‖ ^ (-N - 2 * s) := by
    have hle : ∫ u in S, TauCeti.heatKernel (u : ℝ) x ∂μ ≤
        ∫ u in S, A₁ * ‖x‖ ^ (-N - 2) * (u : ℝ) ∂μ := by
      refine integral_mono_ae hint.integrableOn (hint_uS.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae h0] with u hu
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      simpa [A₁, N, Real.rpow_one] using heatKernel_le_rpow_mul_norm_rpow zero_le_one hu_pos hx
    rw [integral_const_mul] at hle
    have hmom := setIntegral_coe_Iic_fracSubordinatorMeasure_le hs₀ hs₁ ht hR_pos
    have hpow_R : ‖x‖ ^ (-N - 2) * R ^ (1 - s) = ‖x‖ ^ (-N - 2 * s) := by
      simp only [R, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    calc ∫ u in S, TauCeti.heatKernel (u : ℝ) x ∂μ
        ≤ A₁ * ‖x‖ ^ (-N - 2) * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹ * t * R ^ (1 - s)) :=
          hle.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
      _ = A₁ * ((1 - s)⁻¹ * (1 - Real.exp (-1))⁻¹) * t * ‖x‖ ^ (-N - 2 * s) := by
          rw [← hpow_R]; ring
  have hI2 : ∫ u in Sᶜ, TauCeti.heatKernel (u : ℝ) x ∂μ ≤
      A₂ * (1 - Real.exp (-1))⁻¹ * t * ‖x‖ ^ (-N - 2 * s) := by
    have hle : ∫ u in Sᶜ, TauCeti.heatKernel (u : ℝ) x ∂μ ≤ ∫ _ in Sᶜ, A₂ * ‖x‖ ^ (-N) ∂μ := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top μ _))
        hS_meas.compl fun u hu ↦ ?_
      have hRu : R < (u : ℝ) := not_le.mp hu
      have hu_pos : 0 < (u : ℝ) := hR_pos.trans hRu
      have h1 := TauCeti.heatKernel_le hu_pos x
      rw [show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
        Real.mul_rpow (by positivity) hu_pos.le] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc (u : ℝ) ^ (-N / 2) ≤ R ^ (-N / 2) :=
            Real.rpow_le_rpow_of_nonpos hR_pos hRu.le (by linarith)
        _ = ‖x‖ ^ (-N) := by
            simp only [R, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
            congr 1; push_cast; ring
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
    have hSc : Sᶜ = {u : ℝ≥0 | R < (u : ℝ)} := by ext u; simp [S, not_le]
    have htail : (μ Sᶜ).toReal ≤ (1 - Real.exp (-1))⁻¹ * t * R ^ (-s) :=
      hSc ▸ fracSubordinatorMeasure_tail_le hs₀ hs₁.le ht hR_pos
    have hpow_R2 : R ^ (-s) * ‖x‖ ^ (-N) = ‖x‖ ^ (-N - 2 * s) := by
      simp only [R, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    calc ∫ u in Sᶜ, TauCeti.heatKernel (u : ℝ) x ∂μ
        ≤ ((1 - Real.exp (-1))⁻¹ * t * R ^ (-s)) * (A₂ * ‖x‖ ^ (-N)) :=
          hle.trans (mul_le_mul_of_nonneg_right htail (by positivity))
      _ = A₂ * (1 - Real.exp (-1))⁻¹ * t * ‖x‖ ^ (-N - 2 * s) := by rw [← hpow_R2]; ring
  linarith

/-- Self-similar pushforward identity for `fracSubordinatorMeasure`: for `0 < s ≤ 1` and `0 < t`,
`fracSubordinatorMeasure s t = (fracSubordinatorMeasure s 1).map (Real.toNNReal (t ^ s⁻¹) * ·)`. -/
private lemma fracSubordinatorMeasure_eq_map {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    fracSubordinatorMeasure s t =
      (fracSubordinatorMeasure s 1).map (Real.toNNReal (t ^ s⁻¹) * ·) := by
  set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
  have hc_val : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun r : ℝ ↦ Real.exp (-r ^ s)) := by
    simpa using TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
      (x := 1) zero_le_one hs₀.le hs₁
  rw [fracSubordinatorMeasure_def, fracSubordinatorMeasure_def,
    TauCeti.subordinatorMeasure_def, TauCeti.subordinatorMeasure_def]
  simp only [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.coe_toNNReal t ht.le]
  rw [← TauCeti.bernsteinMeasure_comp_const_mul hcm c]
  refine TauCeti.eq_bernsteinMeasure _ ?_
  refine (TauCeti.representsLaplace_bernsteinMeasure
    ((TauCeti.isBernsteinFunction_rpow hs₀.le hs₁).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      ht.le |>.congr fun r _ ↦ by ring_nf)).congr fun r hr ↦ ?_
  rw [Real.mul_rpow c.coe_nonneg hr, hc_val, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hs₀.ne',
    Real.rpow_one]

omit [FiniteDimensional ℝ E] in
/-- Self-similar representation of `fracHeatKernel` against `fracSubordinatorMeasure s 1`. -/
private lemma fracHeatKernel_eq_integral_one {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t)
    (x : E) :
    fracHeatKernel s t x =
      ∫ v : ℝ≥0, TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x ∂(fracSubordinatorMeasure s 1) := by
  set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
  have hmeas_g : Measurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) :=
    measurable_heatKernel_uncurry.comp (measurable_id.prodMk measurable_const)
  have hm_mul : Measurable (fun v : ℝ≥0 ↦ c * v) := measurable_const.mul measurable_id
  rw [fracHeatKernel_of_pos hs₀ hs₁ ht, fracSubordinatorMeasure_eq_map hs₀ hs₁.le ht,
    integral_map hm_mul.aemeasurable hmeas_g.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun v ↦ by
    dsimp only; rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)])

omit [FiniteDimensional ℝ E] in
/-- Joint measurability of `(t, x) ↦ fracHeatKernel s t x` on `ℝ × E`. -/
private lemma measurable_fracHeatKernel_uncurry (s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) := by
  by_cases hs : 0 < s ∧ s < 1
  · obtain ⟨hs₀, hs₁⟩ := hs
    let F : (ℝ × E) → ℝ≥0 → ℝ := fun p v ↦
      if 0 < p.1 then TauCeti.heatKernel (p.1 ^ s⁻¹ * (v : ℝ)) p.2 else 0
    have hF_meas : Measurable (Function.uncurry F) := by
      have ht_m : Measurable (fun q : (ℝ × E) × ℝ≥0 ↦
          Real.toNNReal (q.1.1 ^ s⁻¹ * (q.2 : ℝ))) :=
        ((measurable_fst.comp measurable_fst).pow_const s⁻¹).mul
          measurable_snd.coe_nnreal_real |>.real_toNNReal
      have heq_F : Function.uncurry F = fun q : (ℝ × E) × ℝ≥0 ↦
          if 0 < q.1.1 then
            TauCeti.heatKernel ((Real.toNNReal (q.1.1 ^ s⁻¹ * (q.2 : ℝ)) : ℝ≥0) : ℝ) q.1.2
          else 0 := funext fun ⟨⟨t, x⟩, v⟩ ↦ by
        dsimp only [Function.uncurry_apply_pair, F]
        split_ifs with hq
        · rw [Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg hq.le _) v.coe_nonneg)]
        · rfl
      rw [heq_F]
      exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
        (measurable_heatKernel_uncurry.comp (ht_m.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
    have heq : (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) =
        fun p : ℝ × E ↦ ∫ v : ℝ≥0, F p v ∂(fracSubordinatorMeasure s 1) := funext fun ⟨t, x⟩ ↦ by
      by_cases ht : 0 < t
      · simp [fracHeatKernel_eq_integral_one hs₀ hs₁ ht x, F, ht]
      · simp [fracHeatKernel_of_not_pos (by tauto), F, ht]
    exact heq ▸ hF_meas.stronglyMeasurable.integral_prod_right.measurable
  · have heq : (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) = 0 :=
      funext fun ⟨t, x⟩ ↦ fracHeatKernel_of_not_pos (by tauto) x
    exact heq ▸ measurable_const

omit [FiniteDimensional ℝ E] in
/-- Measurability of `t ↦ fracHeatKernel s t x`. -/
private lemma measurable_fracHeatKernel_time (s : ℝ) (x : E) :
    Measurable (fun t : ℝ ↦ fracHeatKernel s t x) :=
  (measurable_fracHeatKernel_uncurry (E := E) s).comp (measurable_id.prodMk measurable_const)

omit [FiniteDimensional ℝ E] in
/-- Measurability of `x ↦ fracResolventKernel s η x`. -/
private lemma measurable_fracResolventKernel (s η : ℝ) :
    Measurable (fracResolventKernel s η : E → ℝ) := by
  by_cases h : 0 < s ∧ s < 1 ∧ 0 < η
  · obtain ⟨hs₀, hs₁, hη⟩ := h
    have heq : (fracResolventKernel s η : E → ℝ) = fun x ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-η * t) * fracHeatKernel s t x :=
      funext (fracResolventKernel_of_pos hs₀ hs₁ hη)
    exact heq ▸ ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_fracHeatKernel_uncurry s)).stronglyMeasurable.integral_prod_left.measurable
  · have heq : (fracResolventKernel s η : E → ℝ) = 0 := funext (fracResolventKernel_of_not_pos h)
    exact heq ▸ measurable_const

/-- Strict positivity of `fracHeatKernel` for `0 < s < 1` and `0 < t`. -/
theorem fracHeatKernel_pos {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (x : E) :
    0 < fracHeatKernel s t x := by
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
  rw [fracHeatKernel_of_pos hs₀ hs₁ ht, integral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := ({0} : Set ℝ≥0)ᶜ) fun u hu ↦
      (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) x).ne')
    rw [prob_compl_eq_one_iff (measurableSet_singleton 0) |>.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)]
    exact zero_lt_one
  · filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)] with u hu
    exact (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) x).le
  · exact integrable_heatKernel_fracSubordinatorMeasure hs₀ hs₁.le ht x

/-- Time-integrability of `t ↦ exp (-η * t) * fracHeatKernel s t x` on `Ioi 0` for `x ≠ 0`. -/
private lemma integrableOn_resolventIntegrand_of_ne_zero {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-η * t) * fracHeatKernel s t x) (Ioi 0) volume := by
  obtain ⟨C₂, _, htail⟩ := exists_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hη).const_mul
    (C₂ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s))).mono'
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_fracHeatKernel_time s x)).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x)),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show -η * t = -(η * t) by ring]
  calc Real.exp (-(η * t)) * fracHeatKernel s t x
      ≤ Real.exp (-(η * t)) * (C₂ * t * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) :=
        mul_le_mul_of_nonneg_left (htail t ht_pos x hx) (Real.exp_nonneg _)
    _ = C₂ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) * (t * Real.exp (-(η * t))) := by ring

/-- Resolvent polynomial tail bound: for `0 < s < 1` and `0 < η`, there exists `K₁ > 0` such that
`fracResolventKernel s η x ≤ K₁ * ‖x‖ ^ (-N - 2 * s)` for all `x ≠ 0`. -/
theorem exists_fracResolventKernel_tail_le {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ x : E, x ≠ 0 →
      fracResolventKernel s η x ≤ K₁ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  obtain ⟨C₂, hC₂_pos, htail⟩ := exists_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  refine ⟨C₂ * η ^ (-2 : ℝ), by positivity, fun x hx ↦ ?_⟩
  rw [fracResolventKernel_of_pos hs₀ hs₁ hη]
  refine (setIntegral_mono_on (integrableOn_resolventIntegrand_of_ne_zero hs₀ hs₁ hη hx)
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hη).const_mul
      (C₂ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s))) measurableSet_Ioi fun t ht ↦ ?_).trans_eq ?_
  · have ht_pos : 0 < t := ht
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show -(η * t) = -η * t by ring]
    calc Real.exp (-η * t) * fracHeatKernel s t x
        ≤ Real.exp (-η * t) * (C₂ * t * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) :=
          mul_le_mul_of_nonneg_left (htail t ht_pos x hx) (Real.exp_nonneg _)
      _ = C₂ * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) * (t * Real.exp (-η * t)) := by ring
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hη,
      show Real.Gamma 2 = 1 by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one],
      mul_one, one_div, Real.inv_rpow hη.le, ← Real.rpow_neg hη.le]
    ring

/-- Vanishing at infinity of `fracResolventKernel s η` for `[Nontrivial E]`, `0 < s < 1`, and
`0 < η`. -/
theorem tendsto_fracResolventKernel_cobounded_zero [Nontrivial E] {s η : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) :
    Tendsto (fracResolventKernel s η : E → ℝ) (Bornology.cobounded E) (𝓝 0) := by
  obtain ⟨K₁, _, htail⟩ := exists_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by
    have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
    linarith
  have hlim : Tendsto (fun x : E ↦ K₁ * ‖x‖ ^ (-α)) (Bornology.cobounded E) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_norm_cobounded_atTop).const_mul K₁
  refine squeeze_zero' (.of_forall fun x ↦ fracResolventKernel_nonneg s η x) ?_ hlim
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  have h_exp : -α = -(Module.finrank ℝ E : ℝ) - 2 * s := by simp only [α]; ring
  rw [h_exp]
  exact htail x (norm_pos_iff.mp hx)

/-- Uniform strict positivity of `fracResolventKernel s η` on every punctured compact ball
`{x ∈ closedBall 0 R | x ≠ 0}` for `0 < s < 1`, `0 < η`, and `0 < R`. -/
theorem exists_pos_le_fracResolventKernel_closedBall {s η : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Metric.closedBall (0 : E) R, x ≠ 0 →
      c ≤ fracResolventKernel s η x := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have : IsProbabilityMeasure (fracSubordinatorMeasure s 1) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le zero_le_one
  have h0_atom := fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le one_pos
  have hex_ab : ∃ a b : ℝ, 0 < a ∧ a < b ∧
      0 < (fracSubordinatorMeasure s 1 {v : ℝ≥0 | a ≤ (v : ℝ) ∧ (v : ℝ) ≤ b}).toReal := by
    let A : ℕ → Set ℝ≥0 := fun n ↦ {v : ℝ≥0 | ((n : ℝ) + 1)⁻¹ ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ) + 2}
    have hmono : Monotone A := fun m n hmn v hv ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact ⟨((inv_le_inv₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1) hm1).mpr (by linarith)).trans hv.1,
        hv.2.trans (by linarith)⟩
    have hunion : ⋃ n : ℕ, A n = {0}ᶜ := by
      ext v; simp only [mem_iUnion, A, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
      refine ⟨fun ⟨n, hn, _⟩ hv0 ↦ ?_, fun hv0 ↦ ?_⟩
      · rw [hv0, NNReal.coe_zero] at hn
        linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
        obtain ⟨n₁, hn₁⟩ := exists_nat_gt (v : ℝ)⁻¹
        obtain ⟨n₂, hn₂⟩ := exists_nat_ge (v : ℝ)
        refine ⟨max n₁ n₂, (inv_le_comm₀ (by positivity) hv_pos).mpr ?_,
          by linarith [hn₂, Nat.cast_le (α := ℝ).mpr (le_max_right n₁ n₂)]⟩
        linarith [hn₁, Nat.cast_le (α := ℝ).mpr (le_max_left n₁ n₂)]
    have hlim := tendsto_measure_iUnion_atTop (μ := fracSubordinatorMeasure s 1) hmono
    rw [hunion, prob_compl_eq_one_iff (measurableSet_singleton 0) |>.mpr h0_atom] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds zero_lt_one)).exists
    exact ⟨((n : ℝ) + 1)⁻¹, (n : ℝ) + 2, by positivity,
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt
        (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)⟩
  obtain ⟨a, b, ha, hab, hμ_ab⟩ := hex_ab
  have hb : 0 < b := ha.trans hab
  set Kset : Set ℝ≥0 := {v : ℝ≥0 | a ≤ (v : ℝ) ∧ (v : ℝ) ≤ b}
  have hK_meas : MeasurableSet Kset :=
    (measurableSet_le measurable_const measurable_coe_nnreal_real).inter
      (measurableSet_le measurable_coe_nnreal_real measurable_const)
  set u_max : ℝ := (2 : ℝ) ^ s⁻¹ * b
  have hu_max_pos : 0 < u_max := by positivity
  set k_min : ℝ := (4 * π * u_max) ^ (-N / 2) * Real.exp (-R ^ 2 / (4 * a))
  have hk_min_pos : 0 < k_min := by positivity
  set c_val : ℝ := Real.exp (-2 * η) * (k_min * (fracSubordinatorMeasure s 1 Kset).toReal)
  refine ⟨c_val, by positivity, fun x hxR hx0 ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hxR
  have hheat_lb : ∀ t ∈ Icc (1 : ℝ) 2,
      k_min * (fracSubordinatorMeasure s 1 Kset).toReal ≤ fracHeatKernel s t x := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    rw [fracHeatKernel_eq_integral_one hs₀ hs₁ ht_pos x]
    set c_t : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
    have hm_mul : Measurable (fun v : ℝ≥0 ↦ c_t * v) := measurable_const.mul measurable_id
    have hint_v : Integrable (fun v : ℝ≥0 ↦ TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x)
        (fracSubordinatorMeasure s 1) := by
      have hm := integrable_heatKernel_fracSubordinatorMeasure (E := E) hs₀ hs₁.le ht_pos x
      rw [fracSubordinatorMeasure_eq_map hs₀ hs₁.le ht_pos] at hm
      exact ((integrable_map_measure
        (measurable_heatKernel_uncurry.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        hm_mul.aemeasurable).mp hm).congr
        (.of_forall fun v ↦ by
          dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)])
    have hnn_v : ∀ᵐ (v : ℝ≥0) ∂(fracSubordinatorMeasure s 1),
        0 ≤ TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x := by
      filter_upwards [compl_mem_ae_iff.mpr h0_atom] with v hv
      have : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      exact (TauCeti.heatKernel_pos (by positivity) x).le
    calc k_min * (fracSubordinatorMeasure s 1 Kset).toReal
        = ∫ _ in Kset, k_min ∂(fracSubordinatorMeasure s 1) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ∫ v in Kset, TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x ∂(fracSubordinatorMeasure s 1) := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_v.integrableOn
            hK_meas fun v hv ↦ ?_
          have ht_lo : 1 ≤ t ^ s⁻¹ := Real.one_le_rpow ht.1 (inv_nonneg.mpr hs₀.le)
          have ht_hi : t ^ s⁻¹ ≤ (2 : ℝ) ^ s⁻¹ :=
            Real.rpow_le_rpow ht_pos.le ht.2 (inv_nonneg.mpr hs₀.le)
          set u : ℝ := t ^ s⁻¹ * (v : ℝ)
          have hu_lo : a ≤ u := by nlinarith [hv.1]
          have hu_hi : u ≤ u_max := mul_le_mul ht_hi hv.2 v.coe_nonneg (by positivity)
          have hu_pos : 0 < u := ha.trans_le hu_lo
          rw [TauCeti.heatKernel_apply]
          have hpre : (4 * π * u_max) ^ (-N / 2) ≤ (4 * π * u) ^ (-N / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left hu_hi (by positivity))
              (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
          have hexp : Real.exp (-R ^ 2 / (4 * a)) ≤ Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
            refine Real.exp_le_exp.mpr ?_
            have hdiv : ‖x‖ ^ 2 / (4 * u) ≤ R ^ 2 / (4 * a) :=
              div_le_div₀ (sq_nonneg R)
                (sq_le_sq' (by linarith [norm_nonneg x, hR]) hx_norm)
                (by positivity) (by linarith)
            rw [neg_div, neg_div]
            exact neg_le_neg hdiv
          exact mul_le_mul hpre hexp (Real.exp_nonneg _) (by positivity)
      _ ≤ ∫ v, TauCeti.heatKernel (t ^ s⁻¹ * (v : ℝ)) x ∂(fracSubordinatorMeasure s 1) :=
          setIntegral_le_integral hint_v hnn_v
  rw [fracResolventKernel_of_pos hs₀ hs₁ hη]
  have hint_t := integrableOn_resolventIntegrand_of_ne_zero hs₀ hs₁ hη hx0
  calc c_val = ∫ _ in Icc (1 : ℝ) 2, c_val := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
            show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
    _ ≤ ∫ t in Icc (1 : ℝ) 2, Real.exp (-η * t) * fracHeatKernel s t x :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint_t.mono_set (Icc_subset_Ioi_iff (by norm_num) |>.mpr zero_lt_one))
          measurableSet_Icc fun t ht ↦
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (hheat_lb t ht)
              (by positivity) (Real.exp_nonneg _)
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-η * t) * fracHeatKernel s t x :=
        setIntegral_mono_set hint_t ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
          mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x))
          (Icc_subset_Ioi_iff (by norm_num) |>.mpr zero_lt_one).eventuallySubset

/-- Almost-everywhere uniform strict positivity of `fracResolventKernel s η` on every compact ball
`closedBall 0 R` when `[Nontrivial E]`, `0 < s < 1`, `0 < η`, and `0 < R`. -/
theorem exists_pos_ae_le_fracResolventKernel_closedBall [Nontrivial E] {s η : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x : E ∂volume, x ∈ Metric.closedBall (0 : E) R →
      c ≤ fracResolventKernel s η x := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_le_fracResolventKernel_closedBall (E := E) hs₀ hs₁ hη hR
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx0 hxR
  exact hc x hxR hx0

/-- Strict positivity of `fracResolventKernel s η x` for every `x ≠ 0` when `0 < s < 1` and
`0 < η`. -/
theorem fracResolventKernel_pos {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) {x : E}
    (hx : x ≠ 0) : 0 < fracResolventKernel s η x := by
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_pos_le_fracResolventKernel_closedBall (E := E) hs₀ hs₁ hη (norm_pos_iff.mpr hx)
  exact hc_pos.trans_le (hc x (mem_closedBall_zero_iff.mpr le_rfl) hx)

/-- Local Riesz singular bound for `fracResolventKernel`: when `0 < s < 1`, `2 * s < dim E`, and
`0 < η`, there exists `K₂ > 0` such that `fracResolventKernel s η x ≤ K₂ * ‖x‖ ^ (2 * s - dim E)`
for all `x ≠ 0`. -/
theorem exists_fracResolventKernel_riesz_le {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ x : E, x ≠ 0 →
      fracResolventKernel s η x ≤ K₂ * ‖x‖ ^ (2 * s - (Module.finrank ℝ E : ℝ)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  obtain ⟨C₁, hC₁_pos, honDiag⟩ := exists_fracHeatKernel_onDiag_le (E := E) hs₀ hs₁
  obtain ⟨C₂, hC₂_pos, htail⟩ := exists_fracHeatKernel_tail_le (E := E) hs₀ hs₁
  have hexp_lt : -N / (2 * s) < -1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hden_pos : 0 < N / (2 * s) - 1 := by
    have : 1 < N / (2 * s) := (one_lt_div (by positivity)).mpr hN
    linarith
  refine ⟨C₂ / 2 + C₁ / (N / (2 * s) - 1), by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set T : ℝ := ‖x‖ ^ (2 * s)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hx_pos _
  rw [fracResolventKernel_of_pos hs₀ hs₁ hη]
  have hint := integrableOn_resolventIntegrand_of_ne_zero hs₀ hs₁ hη hx
  have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) T ∪ Ici T := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ lt_or_ge t T |>.imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le hT_pos)⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) T) (Ici T) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici
    (hint.mono_set Ioo_subset_Ioi_self) (hint.mono_set (Ici_subset_Ioi.mpr hT_pos))]
  have hI1 : ∫ t in Ioo (0 : ℝ) T, Real.exp (-η * t) * fracHeatKernel s t x ≤
      (C₂ / 2) * ‖x‖ ^ (2 * s - N) := by
    have ht_int : IntegrableOn (fun t : ℝ ↦ C₂ * ‖x‖ ^ (-N - 2 * s) * t) (Ioo 0 T) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 : ℝ)) (Ioo 0 T) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hT_pos).mpr (by norm_num)
      exact IntegrableOn.congr_fun (h1.const_mul (C₂ * ‖x‖ ^ (-N - 2 * s)))
        (fun t _ ↦ by simp [Real.rpow_one]) measurableSet_Ioo
    refine (setIntegral_mono_on (hint.mono_set Ioo_subset_Ioi_self) ht_int measurableSet_Ioo
      fun t ht ↦ ?_).trans_eq ?_
    · calc Real.exp (-η * t) * fracHeatKernel s t x
          ≤ 1 * (C₂ * t * ‖x‖ ^ (-N - 2 * s)) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) (htail t ht.1 x hx)
              (fracHeatKernel_nonneg s t x) zero_le_one
        _ = C₂ * ‖x‖ ^ (-N - 2 * s) * t := by ring
    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT_pos.le, integral_id, zero_pow two_ne_zero, sub_zero,
        show T ^ 2 = ‖x‖ ^ (4 * s) by
          simp only [T, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring]
      calc C₂ * ‖x‖ ^ (-N - 2 * s) * (‖x‖ ^ (4 * s) / 2)
          = (C₂ / 2) * (‖x‖ ^ (-N - 2 * s) * ‖x‖ ^ (4 * s)) := by ring
        _ = (C₂ / 2) * ‖x‖ ^ (2 * s - N) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hI2 : ∫ t in Ici T, Real.exp (-η * t) * fracHeatKernel s t x ≤
      (C₁ / (N / (2 * s) - 1)) * ‖x‖ ^ (2 * s - N) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine (setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hT_pos.le))
      ((integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul C₁) measurableSet_Ioi
      fun t ht ↦ ?_).trans_eq ?_
    · have ht_pos : 0 < t := hT_pos.trans ht
      calc Real.exp (-η * t) * fracHeatKernel s t x
          ≤ 1 * (C₁ * t ^ (-N / (2 * s))) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) (honDiag t ht_pos x)
              (fracHeatKernel_nonneg s t x) zero_le_one
        _ = C₁ * t ^ (-N / (2 * s)) := one_mul _
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt hT_pos,
        show T ^ (-N / (2 * s) + 1) = ‖x‖ ^ (2 * s - N) by
          simp only [T, ← Real.rpow_mul hx_pos.le]; congr 1; field_simp [hs₀.ne']; ring]
      have hden_eq : -(-N / (2 * s) + 1) = N / (2 * s) - 1 := by ring
      rw [neg_div, ← div_neg, hden_eq]
      ring
  linarith

/-- Product-measure integrability of `(u, x) ↦ heatKernel u x` under `μ_{s,t} × volume`. -/
private lemma integrable_heatKernel_prod_fracSubordinatorMeasure {s t : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (ht : 0 < t) :
    Integrable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x)
      ((fracSubordinatorMeasure s t).prod volume) := by
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁ ht.le
  have hmeas_p := measurable_heatKernel_uncurry (E := E)
  refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas_p.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ᵐ (u : ℝ≥0) ∂(fracSubordinatorMeasure s t),
      ∫⁻ x : E, ‖TauCeti.heatKernel (u : ℝ) x‖ₑ = 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)]
      with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [show (∫⁻ x : E, ‖TauCeti.heatKernel (u : ℝ) x‖ₑ) =
        ∫⁻ x : E, ENNReal.ofReal (TauCeti.heatKernel (u : ℝ) x) from
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos hu_pos x).le,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel hu_pos)
        (.of_forall fun x ↦ (TauCeti.heatKernel_pos hu_pos x).le),
      TauCeti.integral_heatKernel hu_pos, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
  exact ENNReal.one_lt_top

/-- Spatial integrability of `fracHeatKernel` for `0 < s < 1` and `0 < t`. -/
theorem integrable_fracHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) :
    Integrable (fracHeatKernel s t : E → ℝ) volume := by
  have heq : (fracHeatKernel s t : E → ℝ) = fun x ↦
      ∫ u : ℝ≥0, Function.uncurry (fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) (u, x)
        ∂(fracSubordinatorMeasure s t) := funext (fracHeatKernel_of_pos hs₀ hs₁ ht)
  exact heq ▸ (integrable_heatKernel_prod_fracSubordinatorMeasure (E := E) hs₀ hs₁.le
    ht).integral_prod_right

/-- Unit total mass `∫ x, fracHeatKernel s t x = 1` for `0 < s < 1` and `0 < t`. -/
@[simp]
theorem integral_fracHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) :
    ∫ x : E, fracHeatKernel s t x = 1 := by
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht.le
  simp_rw [fracHeatKernel_of_pos hs₀ hs₁ ht]
  rw [← integral_integral_swap (integrable_heatKernel_prod_fracSubordinatorMeasure hs₀ hs₁.le ht)]
  have hinner : ∀ᵐ (u : ℝ≥0) ∂(fracSubordinatorMeasure s t),
      (∫ x : E, TauCeti.heatKernel (u : ℝ) x) = 1 := by
    filter_upwards [compl_mem_ae_iff.mpr
      (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)] with u hu
    exact TauCeti.integral_heatKernel (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu))
  rw [integral_congr_ae hinner, integral_const, probReal_univ, one_smul]

/-- Product-measure integrability of `(t, x) ↦ exp (-η * t) * fracHeatKernel s t x` on
`(0, ∞) × E`. -/
private lemma integrable_resolventIntegrand_prod {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    Integrable (Function.uncurry fun (t : ℝ) (x : E) ↦
      Real.exp (-η * t) * fracHeatKernel s t x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      Real.exp (-η * t) * fracHeatKernel s t x) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_fracHeatKernel_uncurry s)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ‖Real.exp (-η * t) * fracHeatKernel s t x‖ₑ =
        ENNReal.ofReal (t ^ (1 - 1 : ℝ) * Real.exp (-(η * t))) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hcongr : (∫⁻ x : E, ‖Real.exp (-η * t) * fracHeatKernel s t x‖ₑ) =
        ∫⁻ x : E, ENNReal.ofReal (Real.exp (-η * t)) * ENNReal.ofReal (fracHeatKernel s t x) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x)),
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_fracHeatKernel hs₀ hs₁ ht_pos)
        (.of_forall fun x ↦ fracHeatKernel_nonneg s t x),
      integral_fracHeatKernel hs₀ hs₁ ht_pos, ENNReal.ofReal_one, mul_one,
      sub_self, Real.rpow_zero, one_mul, show -η * t = -(η * t) by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_Ioi one_pos hη)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have : 0 < t := ht; positivity)]
  exact ENNReal.ofReal_lt_top

/-- Global `L¹` integrability of `fracResolventKernel s η` for `0 < s < 1` and `0 < η`. -/
theorem integrable_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) :
    Integrable (fracResolventKernel s η : E → ℝ) volume := by
  have heq : (fracResolventKernel s η : E → ℝ) = fun x ↦
      ∫ t in Ioi (0 : ℝ), Function.uncurry
        (fun (t : ℝ) (x : E) ↦ Real.exp (-η * t) * fracHeatKernel s t x) (t, x) :=
    funext (fracResolventKernel_of_pos hs₀ hs₁ hη)
  exact heq ▸ (integrable_resolventIntegrand_prod (E := E) hs₀ hs₁ hη).integral_prod_right

/-- Exact total mass `∫ x : E, fracResolventKernel s η x = η⁻¹` for `0 < s < 1` and `0 < η`. -/
@[simp]
theorem integral_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) :
    ∫ x : E, fracResolventKernel s η x = η⁻¹ := by
  simp_rw [fracResolventKernel_of_pos hs₀ hs₁ hη]
  rw [← integral_integral_swap (integrable_resolventIntegrand_prod (E := E) hs₀ hs₁ hη)]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : E, Real.exp (-η * t) * fracHeatKernel s t x) =
        t ^ (1 - 1 : ℝ) * Real.exp (-(η * t)) := fun t ht ↦ by
    rw [integral_const_mul, integral_fracHeatKernel hs₀ hs₁ ht, mul_one,
      sub_self, Real.rpow_zero, one_mul, show -η * t = -(η * t) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hη, Real.Gamma_one, mul_one,
    Real.rpow_one, one_div]

/-- `L^q` membership of `fracResolventKernel s η` when `2 * s < dim E` and
`1 ≤ q < dim E / (dim E - 2 * s)`. -/
theorem memLp_fracResolventKernel {s η q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) (hq₁ : 1 ≤ q)
    (hq₂ : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    MemLp (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal q) volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq₁
  have hmeas : AEStronglyMeasurable (fracResolventKernel s η : E → ℝ) volume :=
    (measurable_fracResolventKernel (E := E) s η).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le, ← integrableOn_univ]
  have hcover : (univ : Set E) = ball (0 : E) 2 ∪ (closedBall (0 : E) 1)ᶜ := by
    ext x; simp only [mem_univ, mem_union, mem_ball_zero_iff, mem_compl_iff,
      mem_closedBall_zero_iff, not_le, true_iff]
    by_cases h : ‖x‖ < 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [hcover, integrableOn_union]
  obtain ⟨K₁, hK₁_pos, htail⟩ := exists_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  obtain ⟨K₂, hK₂_pos, hriesz⟩ := exists_fracResolventKernel_riesz_le (E := E) hs₀ hs₁ hN hη
  have hmeas_q : AEStronglyMeasurable (fun x : E ↦ ‖fracResolventKernel s η x‖ ^ q) volume :=
    (measurable_fracResolventKernel (E := E) s η).norm.pow_const q |>.aestronglyMeasurable
  constructor
  · have hexp_ball : -N < (2 * s - N) * q := by
      have hNs_pos : 0 < N - 2 * s := by linarith
      have hmul := (lt_div_iff₀ hNs_pos).mp hq₂
      linarith
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) (R := 2) hexp_ball).const_mul
      (K₂ ^ q)).mono' hmeas_q.restrict ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with x hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (fracResolventKernel_nonneg s η x)]
    calc (fracResolventKernel s η x) ^ q
        ≤ (K₂ * ‖x‖ ^ (2 * s - N)) ^ q :=
          Real.rpow_le_rpow (fracResolventKernel_nonneg s η x) (hriesz x hx0) hq_pos.le
      _ = K₂ ^ q * ‖x‖ ^ ((2 * s - N) * q) := by
          rw [Real.mul_rpow hK₂_pos.le (Real.rpow_nonneg (norm_nonneg x) _),
            ← Real.rpow_mul (norm_nonneg x)]
  · have hexp_tail : (-N - 2 * s) * q < -N := by nlinarith
    have hint_tail : IntegrableOn (fun x : E ↦ ‖x‖ ^ ((-N - 2 * s) * q))
        (closedBall (0 : E) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) one_pos).mpr hexp_tail
    refine (hint_tail.const_mul (K₁ ^ q)).mono' hmeas_q.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx1)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (fracResolventKernel_nonneg s η x)]
    calc (fracResolventKernel s η x) ^ q
        ≤ (K₁ * ‖x‖ ^ (-N - 2 * s)) ^ q :=
          Real.rpow_le_rpow (fracResolventKernel_nonneg s η x) (htail x hx0) hq_pos.le
      _ = K₁ ^ q * ‖x‖ ^ ((-N - 2 * s) * q) := by
          rw [Real.mul_rpow hK₁_pos.le (Real.rpow_nonneg (norm_nonneg x) _),
            ← Real.rpow_mul (norm_nonneg x)]

end PointwiseAndLp

end TauCeti.RealFracSobolev
