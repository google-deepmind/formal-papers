module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Mittag-Leffler $O(\xi^{-2})$ Kernel Bounds and $L^2(0, T; E)$ Riemann–Liouville Sobolev Theory

Develops negative-axis $O(\xi^{-2})$ Mittag-Leffler decay, uniform $L^1$ kernel bounds, causal
convolution with $L^1$/$L^2$ Young inequalities on $(0, T)$, and the $L^2(0, T; E)$
Riemann–Liouville fractional Sobolev space $H_\alpha(0, T; E)$ with inverse derivative
$\partial_t^\alpha = (J^\alpha)^{-1}$.

## Main declarations

- `Real.mittagLeffler_self_eq_sub_inv_Gamma`, `Real.exists_abs_mittagLeffler_self_neg_le_div_sq`,
  `Real.integrableOn_rpow_mul_mittagLeffler_Ioo`,
  `Real.integrableOn_rpow_mul_abs_mittagLeffler_Ioo`,
  `Real.exists_integral_rpow_mul_abs_mittagLeffler_le`,
  `Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler`,
  `Real.rpow_mul_mittagLeffler_self_decomp`, `Real.rpow_mul_mittagLeffler_self_two_decomp`.
- `MeasureTheory.causalConv`, `MeasureTheory.norm_causalConv_le_integral_abs_mul`,
  `MeasureTheory.continuousOn_causalConv_of_continuousOn`, `MeasureTheory.eLpNorm_causalConv_le`,
  `MeasureTheory.MemLp.causalConv`, `MeasureTheory.IntegrableOn.causalConv`,
  `MeasureTheory.integral_norm_causalConv_le`, `MeasureTheory.causalConv_assoc_ae`,
  `MeasureTheory.causalConv_clm_comp`, `MeasureTheory.causalConv_clm_comp_ae`.
- `MeasureTheory.IntegrableOn.riemannLiouvilleIntegral`,
  `MeasureTheory.integral_norm_riemannLiouvilleIntegral_le`,
  `MeasureTheory.MemLp.riemannLiouvilleIntegral`,
  `MeasureTheory.eLpNorm_riemannLiouvilleIntegral_le`,
  `MeasureTheory.riemannLiouvilleIntegral_comp_ae`,
  `MeasureTheory.riemannLiouvilleIntegral_eq_zero_ae_iff`,
  `MeasureTheory.riemannLiouvilleIntegral_inj_ae`.
- `MeasureTheory.MemRLSobolev`, `MeasureTheory.rlDeriv`, `MeasureTheory.rlDeriv_causalConv_ae`,
  `MeasureTheory.rlDeriv_causalConv_ae_of_memLp`, `MeasureTheory.rlDeriv_clm_comp_ae`,
  `MeasureTheory.norm_riemannLiouvilleIntegral_le_of_memLp_two`,
  `MeasureTheory.continuousOn_riemannLiouvilleIntegral_of_memLp_two`,
  `MeasureTheory.exists_continuousOn_eq_ae_of_memRLSobolev`,
  `MeasureTheory.memRLSobolev_one_add_iff`.
- `MeasureTheory.memRLSobolev_rpow_div_gamma_smul`, `MeasureTheory.rlDeriv_rpow_div_gamma_smul_ae`,
  `MeasureTheory.memRLSobolev_rpow_div_gamma`, `MeasureTheory.rlDeriv_rpow_div_gamma_ae`,
  `MeasureTheory.not_memRLSobolev_const_one`, `MeasureTheory.memRLSobolev_const_one_of_lt_half`.

## References

* Ravshan Ashurov, Masahiro Yamamoto, *Uniqueness for an inverse problem of determining order
  and temporal factor of the source for time-fractional evolution equations*, arXiv:2606.31113
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Convolution ENNReal Real Topology

/-! ### 1. Mittag-Leffler $O(\xi^{-2})$ Kernel Bounds and Fractional Power-Kernel Integration -/

namespace Real

/-- Quadratic parameter-shift identity
$x^2 E_{\alpha, \alpha}(x) = E_{\alpha, -\alpha}(x) - \Gamma(-\alpha)^{-1}$ for $\alpha > 0$. -/
theorem mittagLeffler_self_eq_sub_inv_Gamma {α : ℝ} (hα : 0 < α) (x : ℝ) :
    x ^ 2 * mittagLeffler α α x = mittagLeffler α (-α) x - (Real.Gamma (-α))⁻¹ := by
  have h1 := mul_mittagLeffler_add_left hα 0 x
  rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h1
  have h2 := mul_mittagLeffler_add_left hα (-α) x
  rw [add_neg_cancel] at h2
  calc x ^ 2 * mittagLeffler α α x = x * (x * mittagLeffler α α x) := by ring
    _ = x * mittagLeffler α 0 x := by rw [h1]
    _ = mittagLeffler α (-α) x - (Real.Gamma (-α))⁻¹ := h2

/-- Negative-axis $O(\xi^{-2})$ decay bound for $E_{\alpha, \alpha}(-\xi)$ ($0 < \alpha < 2$). -/
theorem exists_abs_mittagLeffler_self_neg_le_div_sq {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ ξ : ℝ, 1 ≤ ξ → |mittagLeffler α α (-ξ)| ≤ C / ξ ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 (-α)
  refine ⟨C₀ + |(Real.Gamma (-α))⁻¹|, by positivity, fun ξ hξ ↦ ?_⟩
  have hid : ξ ^ 2 * mittagLeffler α α (-ξ) =
      mittagLeffler α (-α) (-ξ) - (Real.Gamma (-α))⁻¹ := by
    simpa [neg_sq] using mittagLeffler_self_eq_sub_inv_Gamma hα (-ξ)
  have hmul : ξ ^ 2 * |mittagLeffler α α (-ξ)| ≤ C₀ + |(Real.Gamma (-α))⁻¹| := calc
    ξ ^ 2 * |mittagLeffler α α (-ξ)| = |ξ ^ 2 * mittagLeffler α α (-ξ)| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    _ = |mittagLeffler α (-α) (-ξ) - (Real.Gamma (-α))⁻¹| := by rw [hid]
    _ ≤ |mittagLeffler α (-α) (-ξ)| + |(Real.Gamma (-α))⁻¹| := abs_sub _ _
    _ ≤ C₀ / (1 + ξ) + |(Real.Gamma (-α))⁻¹| := by gcongr; exact hbd ξ (by linarith)
    _ ≤ C₀ + |(Real.Gamma (-α))⁻¹| := by gcongr; exact div_le_self hC₀.le (by linarith)
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < ξ))]; linarith

private lemma continuous_mittagLeffler_neg_mul_rpow {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    Continuous fun t : ℝ ↦ mittagLeffler α α (-lam * t ^ α) :=
  (contDiff_mittagLeffler hα α).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))

/-- Integrability of $t^{\alpha - 1} E_{\alpha, \alpha}(-\lambda t^\alpha)$ on $(0, T)$. -/
theorem integrableOn_rpow_mul_mittagLeffler_Ioo {α : ℝ} (hα : 0 < α) (lam T : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * mittagLeffler α α (-lam * t ^ α)) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · have hcont := continuous_mittagLeffler_neg_mul_rpow hα lam
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hrpow.const_mul B).mono'
      (((measurable_id.pow_const (α - 1)).mul hcont.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := hB t (Ioo_subset_Icc_self ht); rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm B]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1.le _)

/-- Integrability of $t^{\alpha - 1} |E_{\alpha, \alpha}(-\lambda t^\alpha)|$ on $(0, T)$. -/
theorem integrableOn_rpow_mul_abs_mittagLeffler_Ioo {α : ℝ} (hα : 0 < α) (lam T : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * |mittagLeffler α α (-lam * t ^ α)|) (Ioo 0 T) := by
  refine IntegrableOn.congr_fun (integrableOn_rpow_mul_mittagLeffler_Ioo hα lam T).norm
    (fun t ht ↦ ?_) measurableSet_Ioo
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]

/-- Uniform $L^1$ Mittag-Leffler kernel bound: for $0 < \alpha < 2$, there exists $M > 0$
independent of $\lambda > 0$ and $T \ge 0$ such that
$\int_{(0, T)} \lambda t^{\alpha - 1} |E_{\alpha, \alpha}(-\lambda t^\alpha)|\,dt \le M$. -/
theorem exists_integral_rpow_mul_abs_mittagLeffler_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ M > 0, ∀ lam : ℝ, 0 < lam → ∀ T : ℝ, 0 ≤ T →
      ∫ t in Ioo 0 T, lam * t ^ (α - 1) * |mittagLeffler α α (-lam * t ^ α)| ≤ M := by
  let K : ℝ → ℝ := fun u ↦ u ^ (α - 1) * |mittagLeffler α α (-u ^ α)|
  have hK_Ioo : IntegrableOn K (Ioo 0 1) := by
    simpa [K] using integrableOn_rpow_mul_abs_mittagLeffler_Ioo hα 1 1
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_mittagLeffler_self_neg_le_div_sq hα hα2
  have hK_Ioi1 : IntegrableOn K (Ioi 1) := by
    have hcont : Continuous fun u : ℝ ↦ |mittagLeffler α α (-u ^ α)| :=
      (continuous_mittagLeffler_neg_mul_rpow hα 1).abs.congr fun u ↦ by simp
    refine ((integrableOn_Ioi_rpow_of_lt (show -α - 1 < -1 by linarith) zero_lt_one).const_mul
        C₁).mono'
      ((measurable_id.pow_const (α - 1)).aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu_pos : 0 < u := by linarith
    have hpow : u ^ (α - 1) * (C₁ / (u ^ α) ^ 2) = C₁ * u ^ (-α - 1) := by
      rw [← Real.rpow_natCast (u ^ α) 2, ← Real.rpow_mul hu_pos.le, Nat.cast_ofNat,
        mul_div_assoc', mul_comm (u ^ (α - 1)) C₁, mul_div_assoc, ← Real.rpow_sub hu_pos]
      congr 2; ring
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hbd (u ^ α) (Real.one_le_rpow hu.le hα.le))
      (Real.rpow_nonneg hu_pos.le _)).trans_eq hpow
  have hK_Ioi : IntegrableOn K (Ioi 0) := by
    have hae : (Ioi (0 : ℝ)) =ᵐ[volume] Ioo 0 1 ∪ Ioi 1 := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun u hu ↦ ?_) (measure_singleton 1), ?_⟩
      · simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt,
          mem_singleton_iff] at hu ⊢
        linarith [hu.2.1 hu.1, hu.2.2]
      · rw [Set.sdiff_eq_empty.mpr (union_subset (fun _ (h : _ ∈ Ioo 0 1) ↦ h.1)
          (Ioi_subset_Ioi zero_le_one)), measure_empty]
    rw [IntegrableOn, Measure.restrict_congr_set hae]; exact hK_Ioo.union hK_Ioi1
  refine ⟨max 1 (∫ u in Ioi 0, K u), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam T hT ↦ ?_⟩
  let c : ℝ := lam ^ (1 / α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc_pow : c ^ α = lam := by
    dsimp only [c]; rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hcongr : ∫ t in Ioo 0 T, lam * t ^ (α - 1) * |mittagLeffler α α (-lam * t ^ α)| =
      ∫ t in Ioo 0 T, c * K (c * t) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have h1 : c * (c * t) ^ (α - 1) = lam * t ^ (α - 1) := by
        rw [Real.mul_rpow hc_pos.le ht.1.le, ← mul_assoc,
          show c * c ^ (α - 1) = c ^ (1 : ℝ) * c ^ (α - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hc_pos, add_sub_cancel, hc_pow]
      have h2 : -(c * t) ^ α = -lam * t ^ α := by
        rw [Real.mul_rpow hc_pos.le ht.1.le, hc_pow]; ring
      dsimp only [K]; rw [h2, ← mul_assoc, h1]
  have hcov : ∫ t in Ioo 0 T, c * K (c * t) = ∫ u in Ioo 0 (c * T), K u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT,
      ← intervalIntegral.integral_of_le (mul_nonneg hc_pos.le hT),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left K hc_pos.ne',
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [hcongr, hcov]
  exact (setIntegral_mono_set hK_Ioi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (abs_nonneg _))
    (Eventually.of_forall fun _ (h : _ ∈ Ioo 0 (c * T)) ↦ h.1)).trans (le_max_right _ _)

/-- Fractional integration of Mittag-Leffler power kernels ($\alpha, \mu, \nu > 0$, $x > 0$). -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler {α μ ν : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hν : 0 < ν) (w : ℝ) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral μ 0
        (fun t ↦ t ^ (ν - 1) * mittagLeffler α ν (w * t ^ α)) x =
      x ^ (μ + ν - 1) * mittagLeffler α (μ + ν) (w * x ^ α) := by
  have h := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
    (ρ := α) (μ := μ) (ν := ν) (ω := w) (γ := 0) (σ := 1) (a := 0) (x := x) hα hμ hν hx
  simpa only [sub_zero, zero_add, MeasureTheory.prabhakarIntegral_zero_gamma,
    prabhakarKernel_def, prabhakar_one_gamma] using h

/-- One-term power-series decomposition of $t^{\alpha-1} E_{\alpha,\alpha}(-\lambda t^\alpha)$. -/
theorem rpow_mul_mittagLeffler_self_decomp {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (lam : ℝ) :
    t ^ (α - 1) * mittagLeffler α α (-lam * t ^ α) =
      t ^ (α - 1) / Real.Gamma α -
        lam * t ^ (2 * α - 1) * mittagLeffler α (2 * α) (-lam * t ^ α) := by
  have hshift := mul_mittagLeffler_add_left hα α (-lam * t ^ α)
  rw [show α + α = 2 * α by ring] at hshift
  have hml : mittagLeffler α α (-lam * t ^ α) =
      (Real.Gamma α)⁻¹ - lam * t ^ α * mittagLeffler α (2 * α) (-lam * t ^ α) := by
    linear_combination -hshift
  have hpow : t ^ (α - 1) * t ^ α = t ^ (2 * α - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [hml, mul_sub, div_eq_mul_inv]
  linear_combination -(lam * mittagLeffler α (2 * α) (-lam * t ^ α)) * hpow

/-- Two-term power-series decomposition of $t^{\alpha-1} E_{\alpha,\alpha}(-\lambda t^\alpha)$. -/
theorem rpow_mul_mittagLeffler_self_two_decomp {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (lam : ℝ) :
    t ^ (α - 1) * mittagLeffler α α (-lam * t ^ α) =
      t ^ (α - 1) / Real.Gamma α - lam * t ^ (2 * α - 1) / Real.Gamma (2 * α) +
        lam ^ 2 * t ^ (3 * α - 1) * mittagLeffler α (3 * α) (-lam * t ^ α) := by
  have hshift := mul_mittagLeffler_add_left hα (2 * α) (-lam * t ^ α)
  rw [show α + 2 * α = 3 * α by ring] at hshift
  have hml : mittagLeffler α (2 * α) (-lam * t ^ α) =
      (Real.Gamma (2 * α))⁻¹ - lam * t ^ α * mittagLeffler α (3 * α) (-lam * t ^ α) := by
    linear_combination -hshift
  have hpow : t ^ (2 * α - 1) * t ^ α = t ^ (3 * α - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [rpow_mul_mittagLeffler_self_decomp hα ht lam, hml, div_eq_mul_inv (lam * t ^ (2 * α - 1))]
  linear_combination (lam ^ 2 * mittagLeffler α (3 * α) (-lam * t ^ α)) * hpow

end Real

/-! ### 2. Causal Convolution and Young Inequalities on $(0, T)$ -/

namespace MeasureTheory

section CausalConvBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Causal Volterra convolution $(g * h)(t) = \int_{(0, t)} g(t - s) \cdot h(s)\,\mathrm{d}s$. -/
noncomputable def causalConv (g : ℝ → ℝ) (h : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo 0 t, g (t - s) • h s

/-- Definitional unfolding of `MeasureTheory.causalConv`. -/
lemma causalConv_def (g : ℝ → ℝ) (h : ℝ → E) (t : ℝ) :
    causalConv g h t = ∫ s in Ioo 0 t, g (t - s) • h s := rfl

/-- Whenever $t \le 0$, `causalConv g h t = 0`. -/
@[grind =] theorem causalConv_of_le {t : ℝ} (ht : t ≤ 0) (g : ℝ → ℝ) (h : ℝ → E) :
    causalConv g h t = 0 := by rw [causalConv_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- At $t = 0$, `causalConv g h 0 = 0`. -/
@[simp, grind =] theorem causalConv_same (g : ℝ → ℝ) (h : ℝ → E) : causalConv g h 0 = 0 :=
  causalConv_of_le le_rfl g h

/-- `causalConv` vanishes when its scalar kernel is zero. -/
@[simp, grind =] theorem causalConv_zero_left (h : ℝ → E) (t : ℝ) :
    causalConv 0 h t = 0 := by simp [causalConv_def]

/-- `causalConv` vanishes when its vector factor is zero. -/
@[simp, grind =] theorem causalConv_zero_right (g : ℝ → ℝ) (t : ℝ) :
    causalConv g (0 : ℝ → E) t = 0 := by simp [causalConv_def]

/-- `causalConv` commutes with negation in its vector factor. -/
@[simp, grind =] theorem causalConv_neg_right (g : ℝ → ℝ) (h : ℝ → E) (t : ℝ) :
    causalConv g (-h) t = -causalConv g h t := by simp [causalConv_def, integral_neg]

/-- `causalConv` commutes with scalar multiplication in its kernel. -/
@[simp, grind =] theorem causalConv_smul_left (c : ℝ) (g : ℝ → ℝ) (h : ℝ → E) (t : ℝ) :
    causalConv (c • g) h t = c • causalConv g h t := by
  rw [causalConv_def, causalConv_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- `causalConv` commutes with constant multiplication in its kernel. -/
theorem causalConv_const_mul_left (c : ℝ) (g : ℝ → ℝ) (h : ℝ → E) (t : ℝ) :
    causalConv (fun s ↦ c * g s) h t = c • causalConv g h t :=
  causalConv_smul_left c g h t

/-- `causalConv` commutes with scalar multiplication in its vector factor. -/
@[simp, grind =] theorem causalConv_smul_right (g : ℝ → ℝ) (c : ℝ) (h : ℝ → E) (t : ℝ) :
    causalConv g (c • h) t = c • causalConv g h t := by
  rw [causalConv_def, causalConv_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_comm _ c]

/-- Additivity of `causalConv` in its scalar kernel. -/
theorem causalConv_add_left {g₁ g₂ : ℝ → ℝ} {h : ℝ → E} {t : ℝ}
    (h₁ : IntegrableOn (fun s ↦ g₁ (t - s) • h s) (Ioo 0 t))
    (h₂ : IntegrableOn (fun s ↦ g₂ (t - s) • h s) (Ioo 0 t)) :
    causalConv (g₁ + g₂) h t = causalConv g₁ h t + causalConv g₂ h t := by
  simp only [causalConv_def, Pi.add_apply, add_smul]; exact integral_add h₁ h₂

/-- Subtractivity of `causalConv` in its scalar kernel. -/
theorem causalConv_sub_left {g₁ g₂ : ℝ → ℝ} {h : ℝ → E} {t : ℝ}
    (h₁ : IntegrableOn (fun s ↦ g₁ (t - s) • h s) (Ioo 0 t))
    (h₂ : IntegrableOn (fun s ↦ g₂ (t - s) • h s) (Ioo 0 t)) :
    causalConv (g₁ - g₂) h t = causalConv g₁ h t - causalConv g₂ h t := by
  simp only [causalConv_def, Pi.sub_apply, sub_smul]; exact integral_sub h₁ h₂

/-- Additivity of `causalConv` in its vector factor. -/
theorem causalConv_add_right {g : ℝ → ℝ} {h₁ h₂ : ℝ → E} {t : ℝ}
    (h1 : IntegrableOn (fun s ↦ g (t - s) • h₁ s) (Ioo 0 t))
    (h2 : IntegrableOn (fun s ↦ g (t - s) • h₂ s) (Ioo 0 t)) :
    causalConv g (h₁ + h₂) t = causalConv g h₁ t + causalConv g h₂ t := by
  simp only [causalConv_def, Pi.add_apply, smul_add]; exact integral_add h1 h2

/-- Subtractivity of `causalConv` in its vector factor. -/
theorem causalConv_sub_right {g : ℝ → ℝ} {h₁ h₂ : ℝ → E} {t : ℝ}
    (h1 : IntegrableOn (fun s ↦ g (t - s) • h₁ s) (Ioo 0 t))
    (h2 : IntegrableOn (fun s ↦ g (t - s) • h₂ s) (Ioo 0 t)) :
    causalConv g (h₁ - h₂) t = causalConv g h₁ t - causalConv g h₂ t := by
  simp only [causalConv_def, Pi.sub_apply, smul_sub]; exact integral_sub h1 h2

/-- Pointwise congruence on `(0, t)` for `MeasureTheory.causalConv`. -/
theorem causalConv_congr {g₁ g₂ : ℝ → ℝ} {h₁ h₂ : ℝ → E} {t : ℝ}
    (hg : EqOn g₁ g₂ (Ioo 0 t)) (hh : EqOn h₁ h₂ (Ioo 0 t)) :
    causalConv g₁ h₁ t = causalConv g₂ h₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [hg ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩, hh hs]

/-- Identification of causal convolution with the fractional power kernel and
`MeasureTheory.riemannLiouvilleIntegral`. -/
theorem causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral (α : ℝ) (h : ℝ → E) :
    causalConv (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) h = riemannLiouvilleIntegral α 0 h := rfl

/-- Commutativity of scalar causal convolution: `(g₁ * g₂)(t) = (g₂ * g₁)(t)`. -/
theorem causalConv_comm_real (g₁ g₂ : ℝ → ℝ) (t : ℝ) :
    causalConv g₁ g₂ t = causalConv g₂ g₁ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_of_le ht, causalConv_of_le ht]
  · rw [causalConv_def, causalConv_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le ht.le]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ g₁ (t - u) • g₂ u) t
      (a := 0) (b := t)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [smul_eq_mul, mul_comm]

/-- Pointwise commutation of a continuous linear map with `causalConv`. -/
theorem causalConv_clm_comp [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {g : ℝ → ℝ} {h : ℝ → E} {t : ℝ}
    (hint : IntegrableOn (fun s ↦ g (t - s) • h s) (Ioo 0 t)) :
    causalConv g (fun s ↦ L (h s)) t = L (causalConv g h t) := by
  rw [causalConv_def, causalConv_def, ← L.integral_comp_comm hint]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (L.map_smul _ _).symm

end CausalConvBasic

private lemma indicator_Ioo_eq_zero_of_nonpos {F : Type*} [Zero F] (T : ℝ) (f : ℝ → F)
    {u : ℝ} (hu : u ≤ 0) : (Ioo 0 T).indicator f u = 0 :=
  indicator_of_notMem (fun h : u ∈ Ioo 0 T ↦ hu.not_gt h.1) f

private lemma indicator_Ioo_ae_eq {F : Type*} [Zero F] {T : ℝ} {f₁ f₂ : ℝ → F}
    (hf : f₁ =ᵐ[volume.restrict (Ioo 0 T)] f₂) :
    (Ioo 0 T).indicator f₁ =ᵐ[volume] (Ioo 0 T).indicator f₂ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hf
  filter_upwards [hf] with x hx
  by_cases h : x ∈ Ioo 0 T <;> simp [h, hx]

private lemma convolution_eq_zero_of_nonpos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → ℝ} {V : ℝ → F} (hU : ∀ u ≤ 0, U u = 0) (hV : ∀ s ≤ 0, V s = 0)
    {u : ℝ} (hu : u ≤ 0) :
    (U ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) u = 0 := by
  rw [MeasureTheory.convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v ↦ ?_)
  rcases le_or_gt v 0 with hv | hv
  · simp [hU v hv]
  · simp [hV (u - v) (by linarith)]

section CausalYoungAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma measurePreserving_sub_left_Ioo_zero (t : ℝ) :
    MeasurePreserving (fun s ↦ t - s)
      (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
  have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
      (s := Ioo 0 t) measurableSet_Ioo

private lemma convolution_eq_causalConv_of_nonpos {U : ℝ → ℝ} {V : ℝ → E}
    (hU : ∀ u ≤ 0, U u = 0) (hV : ∀ s ≤ 0, V s = 0) (t : ℝ) :
    (U ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) t = causalConv U V t := by
  rw [MeasureTheory.convolution_def, ← integral_sub_left_eq_self _ volume t]
  simp_rw [sub_sub_self, ContinuousLinearMap.lsmul_apply]
  rw [causalConv_def, ← integral_indicator measurableSet_Ioo]
  congr 1 with s
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs]; simp only [mem_Ioo, not_and_or, not_lt] at hs
    rcases hs with hs0 | hts
    · rw [hV s hs0, smul_zero]
    · rw [hU (t - s) (sub_nonpos.mpr hts), zero_smul]

private lemma causalConv_eq_convolution_indicator (g : ℝ → ℝ) (h : ℝ → E) {T t : ℝ} (ht : t ≤ T) :
    causalConv g h t =
      ((Ioo 0 T).indicator g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Ioo 0 T).indicator h) t := by
  rw [convolution_eq_causalConv_of_nonpos (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T g)
    (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T h)]
  exact causalConv_congr
    (fun s hs ↦ (indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans_le ht⟩ g).symm)
    (fun s hs ↦ (indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans_le ht⟩ h).symm)

private lemma eLpNorm_one_indicator_Ioo {T : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) :
    eLpNorm ((Ioo 0 T).indicator g) 1 volume = ENNReal.ofReal (∫ s in Ioo 0 T, |g s|) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hg]
  simp_rw [Real.norm_eq_abs]

private lemma ae_integrableOn_causalConv_of_integrableOn {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntegrableOn (fun s ↦ g (t - s) • h s) (Ioo 0 t) := by
  have hconv := ((integrable_indicator_iff measurableSet_Ioo).mpr hg).ae_convolution_exists
    (ContinuousLinearMap.lsmul ℝ ℝ) ((integrable_indicator_iff measurableSet_Ioo).mpr hh)
  filter_upwards [ae_restrict_of_ae hconv, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have ht_comp := ht.comp_sub_left t
  simp only [ContinuousLinearMap.lsmul_apply, sub_sub_cancel] at ht_comp
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine ht_comp.congr (Eventually.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs,
      indicator_of_mem (s := Ioo 0 T) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht_mem.2⟩,
      indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht_mem.2⟩]
  · rw [indicator_of_notMem hs]; simp only [mem_Ioo, not_and_or, not_lt] at hs
    rcases hs with hs0 | hts
    · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 T ↦ hs0.not_gt h.1), smul_zero]
    · rw [indicator_of_notMem (fun h : t - s ∈ Ioo 0 T ↦ (sub_nonpos.mpr hts).not_gt h.1),
        zero_smul]

/-- Almost-everywhere congruence for `MeasureTheory.causalConv` on `(0, T)`. -/
theorem causalConv_congr_ae {T t : ℝ} {g₁ g₂ : ℝ → ℝ} {h₁ h₂ : ℝ → E} (ht : t ≤ T)
    (hg : g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂) (hh : h₁ =ᵐ[volume.restrict (Ioo 0 T)] h₂) :
    causalConv g₁ h₁ t = causalConv g₂ h₂ t := by
  rw [causalConv_eq_convolution_indicator g₁ h₁ ht, causalConv_eq_convolution_indicator g₂ h₂ ht,
    MeasureTheory.convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
      (indicator_Ioo_ae_eq hg) (indicator_Ioo_ae_eq hh)]

/-- Almost-everywhere commutation of a continuous linear map with `causalConv` on `(0, T)`. -/
theorem causalConv_clm_comp_ae [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    causalConv g (fun s ↦ L (h s)) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ L (causalConv g h t) := by
  filter_upwards [ae_integrableOn_causalConv_of_integrableOn hg hh] with t ht
  exact causalConv_clm_comp L ht

/-- Pointwise $L^1 * L^\infty$ bound for `causalConv`. -/
theorem norm_causalConv_le_integral_abs_mul {g : ℝ → ℝ} {h : ℝ → E} {t M : ℝ}
    (ht : 0 ≤ t) (hg : IntegrableOn g (Ioo 0 t)) (hhM : ∀ s ∈ Ioo 0 t, ‖h s‖ ≤ M) :
    ‖causalConv g h t‖ ≤ (∫ s in Ioo 0 t, |g s|) * M := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hg_rev : IntegrableOn (fun s ↦ g (t - s)) (Ioo 0 t) :=
      (measurePreserving_sub_left_Ioo_zero t).integrable_comp_of_integrable hg
    have hle : ‖causalConv g h t‖ ≤ ∫ s in Ioo 0 t, |g (t - s)| * M := by
      rw [causalConv_def]
      refine norm_integral_le_of_norm_le (hg_rev.abs.mul_const M) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hhM s hs) (abs_nonneg _)
    have hcomp : (∫ s in Ioo 0 t, |g (t - s)|) = ∫ s in Ioo 0 t, |g s| := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
      simpa only [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ |g u|) t (a := 0) (b := t)
    rwa [integral_mul_const, hcomp] at hle

/-- Compact-interval continuity of `causalConv g h` on $[0, T]$ for $g \in L^1(0, T)$,
$h \in C([0, T]; E)$. -/
theorem continuousOn_causalConv_of_continuousOn {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hT : 0 ≤ T) (hg : IntegrableOn g (Ioo 0 T)) (hh : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (causalConv g h) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hlt
  · simp [continuousOn_singleton]
  · let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
    have hclamp_mem : ∀ s, clamp s ∈ Icc 0 T := fun s ↦
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    let hext : ℝ → E := fun s ↦ h (clamp s)
    have hhext_cont : Continuous hext :=
      hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    have hhext_eq : EqOn hext h (Icc 0 T) := fun s hs ↦ by
      simp [hext, clamp, min_eq_right hs.2, max_eq_right hs.1]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 ⟨le_rfl, hT⟩)
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let F : ℝ → ℝ → E := fun t u ↦ (Ioo 0 t).indicator (fun u ↦ g u • hext (t - u)) u
    have hcont : Continuous fun t ↦ ∫ u, F t u ∂μ := by
      rw [continuous_iff_continuousAt]; intro t₀
      refine continuousAt_of_dominated ?_ ?_ (hg.abs.mul_const M) ?_
      · exact Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator
          (hg.aestronglyMeasurable.smul
            (hhext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          measurableSet_Ioo
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
        by_cases hut : u ∈ Ioo 0 t
        · simp only [F, indicator_of_mem hut, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM _ (hclamp_mem _)) (abs_nonneg _)
        · simp only [F, indicator_of_notMem hut, norm_zero]; exact mul_nonneg (abs_nonneg _) hM_nn
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · have hpt : ContinuousAt (fun t ↦ g u • hext (t - u)) t₀ :=
            (continuousAt_const (y := g u)).smul
              (hhext_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const))
          refine hpt.congr ?_; filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          exact (indicator_of_mem (s := Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht⟩
            (fun v ↦ g v • hext (t - v))).symm
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          exact (indicator_of_notMem (s := Ioo 0 t)
            (fun h ↦ by linarith [h.2, mem_Iio.mp ht]) _).symm
    refine hcont.continuousOn.congr fun t ht ↦ ?_; dsimp only [F]
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have h1 : ∫ u in Ioo 0 t, g u • hext (t - u) = ∫ u in Ioo 0 t, g u • h (t - u) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [hhext_eq ⟨sub_nonneg.mpr hu.2.le, (sub_le_self t hu.1.le).trans ht.2⟩]
      rw [h1, causalConv_def, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le, ← intervalIntegral.integral_of_le ht_pos.le]
      simpa only [sub_zero, sub_self, sub_sub_cancel] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ g u • h (t - u)) t (a := 0) (b := t)

/-- Young $L^1 * L^p \to L^p$ `eLpNorm` inequality for `MeasureTheory.causalConv` on `(0, T)`. -/
theorem eLpNorm_causalConv_le {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : IntegrableOn g (Ioo 0 T)) (hh : MemLp h p (volume.restrict (Ioo 0 T))) :
    eLpNorm (causalConv g h) p (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (∫ s in Ioo 0 T, |g s|) * eLpNorm h p (volume.restrict (Ioo 0 T)) := by
  let g₀ := (Ioo 0 T).indicator g; let h₀ := (Ioo 0 T).indicator h
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hh₀_mem : MemLp h₀ p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hh
  calc eLpNorm (causalConv g h) p (volume.restrict (Ioo 0 T))
      = eLpNorm (g₀ ⋆[L, volume] h₀) p (volume.restrict (Ioo 0 T)) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
          ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
        congr 1; ext t; by_cases ht : t ∈ Ioo 0 T
        · simp only [indicator_of_mem ht]; exact causalConv_eq_convolution_indicator g h ht.2.le
        · simp [ht]
    _ ≤ eLpNorm (g₀ ⋆[L, volume] h₀) p volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ ‖L‖ₑ * eLpNorm g₀ 1 volume * eLpNorm h₀ p volume :=
        eLpNorm_convolution_le L hg₀_int.aestronglyMeasurable hh₀_mem.aestronglyMeasurable hp
    _ ≤ 1 * ENNReal.ofReal (∫ s in Ioo 0 T, |g s|) * eLpNorm h p (volume.restrict (Ioo 0 T)) := by
        rw [eLpNorm_one_indicator_Ioo hg,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
        gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact ContinuousLinearMap.opNorm_lsmul_le
    _ = ENNReal.ofReal (∫ s in Ioo 0 T, |g s|) * eLpNorm h p (volume.restrict (Ioo 0 T)) := by
        rw [one_mul]

/-- Preservation of `MemLp · p (volume.restrict (Ioo 0 T))` by `MeasureTheory.causalConv`. -/
theorem MemLp.causalConv {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : IntegrableOn g (Ioo 0 T)) (hh : MemLp h p (volume.restrict (Ioo 0 T))) :
    MemLp (MeasureTheory.causalConv g h) p (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    lt_of_le_of_lt (eLpNorm_causalConv_le hp hg hh)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top)

/-- Preservation of $L^1(0, T)$ integrability by `MeasureTheory.causalConv`. -/
theorem IntegrableOn.causalConv {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    IntegrableOn (causalConv g h) (Ioo 0 T) :=
  memLp_one_iff_integrable.mp (MemLp.causalConv le_rfl hg (memLp_one_iff_integrable.mpr hh))

/-- Young $L^1 * L^1 \to L^1$ real integral bound for `MeasureTheory.causalConv` on `(0, T)`. -/
theorem integral_norm_causalConv_le {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    ∫ t in Ioo 0 T, ‖causalConv g h t‖ ≤ (∫ s in Ioo 0 T, |g s|) * ∫ s in Ioo 0 T, ‖h s‖ := by
  have hconv_int := hg.causalConv hh
  have hbound := eLpNorm_causalConv_le le_rfl hg (memLp_one_iff_integrable.mpr hh)
  rw [eLpNorm_one_eq_lintegral_eNorm hconv_int.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hconv_int,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh,
    ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _))).mp hbound

/-- Almost-everywhere associativity of `MeasureTheory.causalConv` on `(0, T)`. -/
theorem causalConv_assoc_ae [CompleteSpace E] {T : ℝ} {g₁ g₂ : ℝ → ℝ} {h : ℝ → E}
    (hg₁ : IntegrableOn g₁ (Ioo 0 T)) (hg₂ : IntegrableOn g₂ (Ioo 0 T))
    (hh : IntegrableOn h (Ioo 0 T)) :
    causalConv g₁ (causalConv g₂ h) =ᵐ[volume.restrict (Ioo 0 T)]
      causalConv (causalConv g₁ g₂) h := by
  let A₁ := (Ioo 0 T).indicator g₁; let A₂ := (Ioo 0 T).indicator g₂; let B := (Ioo 0 T).indicator h
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E); let Lℝ := ContinuousLinearMap.mul ℝ ℝ
  have hA₁ : Integrable A₁ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg₁
  have hA₂ : Integrable A₂ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg₂
  have hB : Integrable B volume := (integrable_indicator_iff measurableSet_Ioo).mpr hh
  have h_ae : ∀ᵐ t : ℝ ∂volume,
      ((A₁ ⋆[Lℝ, volume] A₂) ⋆[L, volume] B) t = (A₁ ⋆[L, volume] (A₂ ⋆[L, volume] B)) t := by
    filter_upwards [hA₁.norm.ae_convolution_exists Lℝ
      (hA₂.norm.integrable_convolution Lℝ hB.norm)] with x₀ hx₀
    exact convolution_assoc Lℝ L L L (fun a b c ↦ mul_smul a b c)
      hA₁.aestronglyMeasurable hA₂.aestronglyMeasurable hB.aestronglyMeasurable
      (hA₁.ae_convolution_exists Lℝ hA₂) (hA₂.norm.ae_convolution_exists Lℝ hB.norm) hx₀
  filter_upwards [ae_restrict_of_ae h_ae, ae_restrict_mem measurableSet_Ioo] with t ht_eq ht
  have hlhs : (A₁ ⋆[L, volume] (A₂ ⋆[L, volume] B)) t = causalConv g₁ (causalConv g₂ h) t := by
    rw [convolution_eq_causalConv_of_nonpos (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T g₁)
      (fun _ ↦ convolution_eq_zero_of_nonpos (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T g₂)
        (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T h))]
    exact causalConv_congr (fun s hs ↦ indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht.2⟩ g₁)
      (fun s hs ↦ (causalConv_eq_convolution_indicator g₂ h (hs.2.trans ht.2).le).symm)
  have hrhs : ((A₁ ⋆[Lℝ, volume] A₂) ⋆[L, volume] B) t = causalConv (causalConv g₁ g₂) h t := by
    have hLℝ : Lℝ = ContinuousLinearMap.lsmul ℝ ℝ := rfl
    rw [hLℝ, convolution_eq_causalConv_of_nonpos
      (fun _ hu ↦ hLℝ ▸ convolution_eq_zero_of_nonpos
        (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T g₁)
        (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T g₂) hu)
      (fun _ ↦ indicator_Ioo_eq_zero_of_nonpos T h)]
    exact causalConv_congr (fun s hs ↦ hLℝ ▸
        (causalConv_eq_convolution_indicator g₁ g₂ (hs.2.trans ht.2).le).symm)
      (fun s hs ↦ indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht.2⟩ h)
  rw [← hlhs, ← hrhs, ht_eq]

end CausalYoungAndContinuity

/-! ### 3. $L^2$ Riemann–Liouville Semigroup, Injectivity, and $H_\alpha(0, T; E)$ -/

section RLSemigroupAndInjectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rlKernel {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma α)

private lemma integral_abs_rlKernel {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ∫ u in Ioo 0 T, |u ^ (α - 1) / Real.Gamma α| = T ^ α / Real.Gamma (α + 1) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [Real.zero_rpow hα.ne']
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hcongr : ∫ u in Ioo 0 T, |u ^ (α - 1) / Real.Gamma α| =
        (Real.Gamma α)⁻¹ * ∫ u in Ioo 0 T, u ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), abs_of_pos hG]; ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT_pos.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
      Real.Gamma_add_one hα.ne']
    field_simp [hα.ne', hG.ne']

/-- Preservation of $L^1(0, T)$ integrability by `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem IntegrableOn.riemannLiouvilleIntegral {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : IntegrableOn f (Ioo 0 T)) :
    IntegrableOn (riemannLiouvilleIntegral α 0 f) (Ioo 0 T) := by
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact IntegrableOn.causalConv (integrableOn_rlKernel hα T) hf

/-- Quantitative $L^1(0, T)$ bound for `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem integral_norm_riemannLiouvilleIntegral_le {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hf : IntegrableOn f (Ioo 0 T)) :
    ∫ t in Ioo 0 T, ‖riemannLiouvilleIntegral α 0 f t‖ ≤
      (T ^ α / Real.Gamma (α + 1)) * ∫ t in Ioo 0 T, ‖f t‖ := by
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  simpa only [integral_abs_rlKernel hα hT] using
    integral_norm_causalConv_le (integrableOn_rlKernel hα T) hf

/-- Preservation of $L^2(0, T)$ membership by `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem MemLp.riemannLiouvilleIntegral {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleIntegral α 0 f) 2 (volume.restrict (Ioo 0 T)) := by
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact MemLp.causalConv one_le_two (integrableOn_rlKernel hα T) hf

/-- Quantitative $L^2(0, T)$ norm bound for `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem eLpNorm_riemannLiouvilleIntegral_le {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    eLpNorm (riemannLiouvilleIntegral α 0 f) 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) * eLpNorm f 2 (volume.restrict (Ioo 0 T)) := by
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  simpa only [integral_abs_rlKernel hα hT] using
    eLpNorm_causalConv_le one_le_two (integrableOn_rlKernel hα T) hf

/-- Almost-everywhere congruence on `(0, T)` for `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_congr_ae {α T : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    riemannLiouvilleIntegral α 0 f =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral α 0 g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact causalConv_congr_ae ht.2.le EventuallyEq.rfl h

/-- Almost-everywhere additivity on `(0, T)` for `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_add_ae {α T : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (f + g) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral α 0 f + riemannLiouvilleIntegral α 0 g := by
  filter_upwards [ae_integrableOn_causalConv_of_integrableOn (integrableOn_rlKernel hα T) hf,
    ae_integrableOn_causalConv_of_integrableOn (integrableOn_rlKernel hα T) hg] with t ht₁ ht₂
  rw [Pi.add_apply, ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact causalConv_add_right ht₁ ht₂

/-- Almost-everywhere subtractivity on `(0, T)` for `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_sub_ae {α T : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (f - g) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral α 0 f - riemannLiouvilleIntegral α 0 g := by
  filter_upwards [ae_integrableOn_causalConv_of_integrableOn (integrableOn_rlKernel hα T) hf,
    ae_integrableOn_causalConv_of_integrableOn (integrableOn_rlKernel hα T) hg] with t ht₁ ht₂
  rw [Pi.sub_apply, ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact causalConv_sub_right ht₁ ht₂

/-- $L^1(0, T)$ Riemann–Liouville semigroup theorem:
$I_{0^+}^\alpha (I_{0^+}^\beta f) = I_{0^+}^{\alpha + \beta} f$ a.e. on $(0, T)$. -/
theorem riemannLiouvilleIntegral_comp_ae [CompleteSpace E] {α β T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : IntegrableOn f (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral (α + β) 0 f := by
  let kα : ℝ → ℝ := fun u ↦ u ^ (α - 1) / Real.Gamma α
  let kβ : ℝ → ℝ := fun u ↦ u ^ (β - 1) / Real.Gamma β
  let kαβ : ℝ → ℝ := fun u ↦ u ^ (α + β - 1) / Real.Gamma (α + β)
  have h_assoc := causalConv_assoc_ae (integrableOn_rlKernel hα T) (integrableOn_rlKernel hβ T) hf
  filter_upwards [h_assoc, ae_restrict_mem measurableSet_Ioo] with t ht_assoc ht
  change causalConv kα (causalConv kβ f) t = causalConv kαβ f t
  rw [ht_assoc]
  refine causalConv_congr (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hpull : causalConv kα kβ s =
      (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α 0 (fun u ↦ (u - 0) ^ (β - 1)) s := by
    rw [causalConv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [kα, kβ, sub_zero, smul_eq_mul]; ring
  rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.1, sub_zero,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring]
  dsimp only [kαβ]; field_simp [hGβ.ne']

private lemma ae_eq_zero_Ioo_of_rlOne_ae_eq_zero [CompleteSpace E] {T : ℝ} {g : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T))
    (hzero : riemannLiouvilleIntegral 1 0 g =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]; simp [EventuallyEq]
  · let A : ℝ → E := (Ioo 0 T).indicator g
    have hA_int : Integrable A volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
    let G : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, A s
    have hG_cont : ContinuousOn G (Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (f := A) hA_int.integrableOn
      rwa [uIcc_of_le hT.le] at h
    have hG_eq : EqOn G (riemannLiouvilleIntegral 1 0 g) (Ioo 0 T) := fun t ht ↦ by
      dsimp only [G]
      rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      congr 1 with s; by_cases hs : s ∈ Ioo 0 t
      · simp [A, hs, hs.1, hs.2.trans ht.2]
      · simp [hs]
    have hG_zero : EqOn G 0 (Ioo 0 T) := Measure.eqOn_open_of_ae_eq (by
        filter_upwards [hzero, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
        rw [hG_eq ht_mem]; exact ht)
      isOpen_Ioo (hG_cont.mono Ioo_subset_Icc_self) continuousOn_const
    filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral
      hA_int.locallyIntegrable), ae_restrict_mem measurableSet_Ioo] with x hderiv hx
    have hAx : A x = 0 := (hderiv 0).unique ((hasDerivAt_const x (0 : E)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hG_zero hy))
    simpa [A, indicator_of_mem hx] using hAx

private lemma ae_eq_zero_Ioo_of_rlNatSucc_ae_eq_zero [CompleteSpace E] (n : ℕ) {T : ℝ}
    {g : ℝ → E} (hg : IntegrableOn g (Ioo 0 T))
    (hzero : riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 g =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one] at hzero
    exact ae_eq_zero_Ioo_of_rlOne_ae_eq_zero hg hzero
  | succ n ih =>
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h_comp := riemannLiouvilleIntegral_comp_ae one_pos hn_pos hg
    rw [show (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at h_comp
    exact ih (ae_eq_zero_Ioo_of_rlOne_ae_eq_zero (hg.riemannLiouvilleIntegral hn_pos)
      (h_comp.trans hzero))

/-- Injectivity of `riemannLiouvilleIntegral` on $L^1(0, T; E)$ for all $\alpha > 0$. -/
theorem riemannLiouvilleIntegral_eq_zero_ae_iff [CompleteSpace E] {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : IntegrableOn f (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 f =ᵐ[volume.restrict (Ioo 0 T)] 0 ↔
      f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  refine ⟨fun hzero ↦ ?_, fun hf0 ↦ (riemannLiouvilleIntegral_congr_ae hf0).trans
      (by filter_upwards with t; simp)⟩
  let n : ℕ := Nat.floor α
  let β : ℝ := ((n + 1 : ℕ) : ℝ) - α
  have hβ : 0 < β := by
    dsimp only [β, n]; rw [Nat.cast_add, Nat.cast_one, sub_pos]; exact Nat.lt_floor_add_one α
  have h_comp := riemannLiouvilleIntegral_comp_ae hβ hα hf
  rw [show β + α = ((n + 1 : ℕ) : ℝ) by dsimp only [β]; ring] at h_comp
  have h_zero_b : riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral α 0 f) =ᵐ[
      volume.restrict (Ioo 0 T)] 0 :=
    (riemannLiouvilleIntegral_congr_ae hzero).trans (by filter_upwards with t; simp)
  exact ae_eq_zero_Ioo_of_rlNatSucc_ae_eq_zero n hf (h_comp.symm.trans h_zero_b)

/-- Injectivity for two $L^1(0, T; E)$ functions having a.e. equal fractional integrals. -/
theorem riemannLiouvilleIntegral_inj_ae [CompleteSpace E] {α T : ℝ} {f g : ℝ → E}
    (hα : 0 < α) (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (heq : riemannLiouvilleIntegral α 0 f =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral α 0 g) :
    f =ᵐ[volume.restrict (Ioo 0 T)] g := by
  have hsub : riemannLiouvilleIntegral α 0 (f - g) =ᵐ[volume.restrict (Ioo 0 T)] 0 :=
    (riemannLiouvilleIntegral_sub_ae hα hf hg).trans (by filter_upwards [heq] with t ht; simp [ht])
  filter_upwards [(riemannLiouvilleIntegral_eq_zero_ae_iff hα (hf.sub hg)).mp hsub] with t ht
  exact sub_eq_zero.mp ht

end RLSemigroupAndInjectivity

/-! ### 4. Fractional Sobolev Space $H_\alpha(0, T; E)$ and Inverse Derivative $\partial_t^\alpha$
-/

section RLSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in $H_\alpha(0, T; E)$: $v \in I_{0^+}^\alpha(L^2(0, T; E))$ a.e. on $(0, T)$. -/
def MemRLSobolev (α T : ℝ) (v : ℝ → E) : Prop :=
  ∃ w : ℝ → E, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
    v =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 w

/-- Definitional unfolding of `MeasureTheory.MemRLSobolev`. -/
lemma memRLSobolev_def (α T : ℝ) (v : ℝ → E) :
    MemRLSobolev α T v ↔ ∃ w : ℝ → E, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      v =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 w := Iff.rfl

/-- Unfolding equivalence for `MeasureTheory.MemRLSobolev`. -/
@[simp, grind =] theorem memRLSobolev_iff {α T : ℝ} {v : ℝ → E} :
    MemRLSobolev α T v ↔ ∃ w : ℝ → E, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      v =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 w := Iff.rfl

/-- Any function in $H_\alpha(0, T; E)$ ($\alpha > 0$) belongs to $L^2(0, T; E)$. -/
theorem MemRLSobolev.memLp {α T : ℝ} {v : ℝ → E} (hα : 0 < α) (hv : MemRLSobolev α T v) :
    MemLp v 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨w, hw, heq⟩ := hv; exact (hw.riemannLiouvilleIntegral hα).ae_eq heq.symm

/-- The zero function belongs to $H_\alpha(0, T; E)$. -/
theorem MemRLSobolev.zero (α T : ℝ) : MemRLSobolev α T (0 : ℝ → E) :=
  ⟨0, MemLp.zero, by filter_upwards with t; simp⟩

/-- $H_\alpha(0, T; E)$ is closed under a.e. congruence on $(0, T)$. -/
theorem MemRLSobolev.congr_ae {α T : ℝ} {u v : ℝ → E}
    (hu : MemRLSobolev α T u) (huv : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    MemRLSobolev α T v := by
  obtain ⟨w, hw, heq⟩ := hu; exact ⟨w, hw, huv.symm.trans heq⟩

/-- $H_\alpha(0, T; E)$ is closed under negation. -/
theorem MemRLSobolev.neg {α T : ℝ} {v : ℝ → E} (hv : MemRLSobolev α T v) :
    MemRLSobolev α T (-v) := by
  obtain ⟨w, hw, heq⟩ := hv
  exact ⟨-w, hw.neg, by filter_upwards [heq] with t ht; simp [ht]⟩

/-- $H_\alpha(0, T; E)$ is closed under real scalar multiplication. -/
theorem MemRLSobolev.smul {α T : ℝ} (c : ℝ) {v : ℝ → E} (hv : MemRLSobolev α T v) :
    MemRLSobolev α T (c • v) := by
  obtain ⟨w, hw, heq⟩ := hv
  exact ⟨c • w, hw.const_smul c, by filter_upwards [heq] with t ht; simp [ht]⟩

omit [NormedSpace ℝ E] in
private lemma memLp_two_integrableOn {T : ℝ} {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) : IntegrableOn w (Ioo 0 T) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  exact hw.integrable one_le_two

/-- $H_\alpha(0, T; E)$ ($\alpha > 0$) is closed under addition. -/
theorem MemRLSobolev.add {α T : ℝ} {u v : ℝ → E} (hα : 0 < α)
    (hu : MemRLSobolev α T u) (hv : MemRLSobolev α T v) : MemRLSobolev α T (u + v) := by
  obtain ⟨w₁, hw₁, heq₁⟩ := hu; obtain ⟨w₂, hw₂, heq₂⟩ := hv
  exact ⟨w₁ + w₂, hw₁.add hw₂, (heq₁.add heq₂).trans (riemannLiouvilleIntegral_add_ae hα
    (memLp_two_integrableOn hw₁) (memLp_two_integrableOn hw₂)).symm⟩

/-- $H_\alpha(0, T; E)$ ($\alpha > 0$) is closed under subtraction. -/
theorem MemRLSobolev.sub {α T : ℝ} {u v : ℝ → E} (hα : 0 < α)
    (hu : MemRLSobolev α T u) (hv : MemRLSobolev α T v) : MemRLSobolev α T (u - v) := by
  obtain ⟨w₁, hw₁, heq₁⟩ := hu; obtain ⟨w₂, hw₂, heq₂⟩ := hv
  exact ⟨w₁ - w₂, hw₁.sub hw₂, (heq₁.sub heq₂).trans (riemannLiouvilleIntegral_sub_ae hα
    (memLp_two_integrableOn hw₁) (memLp_two_integrableOn hw₂)).symm⟩

/-- For every $w \in L^2(0, T; E)$, $I_{0^+}^\alpha w \in H_\alpha(0, T; E)$. -/
theorem MemRLSobolev.riemannLiouvilleIntegral (α : ℝ) {T : ℝ} {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev α T (riemannLiouvilleIntegral α 0 w) :=
  ⟨w, hw, EventuallyEq.rfl⟩

/-- The $L^2$-inverse Riemann–Liouville fractional derivative $\partial_t^\alpha = (J^\alpha)^{-1}$
on $H_\alpha(0, T; E)$, defaulting to $0$ outside $H_\alpha(0, T; E)$. -/
noncomputable def rlDeriv (α T : ℝ) (v : ℝ → E) : ℝ → E := by
  classical exact if h : MemRLSobolev α T v then Classical.choose h else 0

/-- Definitional unfolding of `MeasureTheory.rlDeriv`. -/
lemma rlDeriv_def (α T : ℝ) (v : ℝ → E) :
    rlDeriv α T v = by classical exact if h : MemRLSobolev α T v then Classical.choose h else 0 :=
  rfl

/-- For every $v$, `rlDeriv α T v` belongs to $L^2(0, T; E)$. -/
theorem memLp_rlDeriv (α T : ℝ) (v : ℝ → E) :
    MemLp (rlDeriv α T v) 2 (volume.restrict (Ioo 0 T)) := by
  classical
  rw [rlDeriv_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact MemLp.zero

/-- Right-inversion of `rlDeriv` on $H_\alpha(0, T; E)$:
$I_{0^+}^\alpha(\partial_t^\alpha v) = v$ a.e. on $(0, T)$. -/
theorem riemannLiouvilleIntegral_rlDeriv_ae {α T : ℝ} {v : ℝ → E}
    (hv : MemRLSobolev α T v) :
    riemannLiouvilleIntegral α 0 (rlDeriv α T v) =ᵐ[volume.restrict (Ioo 0 T)] v := by
  classical
  rw [rlDeriv_def]; simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec hv).2.symm

private lemma rlDeriv_of_not_memRLSobolev {α T : ℝ} {v : ℝ → E}
    (hv : ¬ MemRLSobolev α T v) : rlDeriv α T v = 0 := by
  classical
  rw [rlDeriv_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hv

section CompleteSobolev

variable [CompleteSpace E]

/-- Left-inversion of `rlDeriv` on $I_{0^+}^\alpha(L^2(0, T; E))$ ($\alpha > 0$). -/
theorem rlDeriv_riemannLiouvilleIntegral_ae {α T : ℝ} (hα : 0 < α) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv α T (riemannLiouvilleIntegral α 0 w) =ᵐ[volume.restrict (Ioo 0 T)] w :=
  riemannLiouvilleIntegral_inj_ae hα (memLp_two_integrableOn (memLp_rlDeriv α T _))
    (memLp_two_integrableOn hw)
    (riemannLiouvilleIntegral_rlDeriv_ae (MemRLSobolev.riemannLiouvilleIntegral α hw))

/-- Equivalence characterization of $\partial_t^\alpha v = w$ a.e. on $(0, T)$ for $\alpha > 0$. -/
theorem rlDeriv_eq_iff_ae {α T : ℝ} (hα : 0 < α) {v w : ℝ → E}
    (hv : MemRLSobolev α T v) (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv α T v =ᵐ[volume.restrict (Ioo 0 T)] w ↔
      v =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 w :=
  ⟨fun h ↦
      (riemannLiouvilleIntegral_rlDeriv_ae hv).symm.trans (riemannLiouvilleIntegral_congr_ae h),
   fun h ↦ riemannLiouvilleIntegral_inj_ae hα (memLp_two_integrableOn (memLp_rlDeriv α T v))
     (memLp_two_integrableOn hw) ((riemannLiouvilleIntegral_rlDeriv_ae hv).trans h)⟩

/-- Almost-everywhere congruence on $(0, T)$ for `rlDeriv` when $\alpha > 0$. -/
theorem rlDeriv_congr_ae {α T : ℝ} {u v : ℝ → E} (hα : 0 < α)
    (huv : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] rlDeriv α T v := by
  by_cases hu : MemRLSobolev α T u
  · exact (rlDeriv_eq_iff_ae hα hu (memLp_rlDeriv α T v)).mpr
      (huv.trans (riemannLiouvilleIntegral_rlDeriv_ae (hu.congr_ae huv)).symm)
  · have hv : ¬ MemRLSobolev α T v := fun h ↦ hu (h.congr_ae huv.symm)
    rw [rlDeriv_of_not_memRLSobolev hu, rlDeriv_of_not_memRLSobolev hv]

/-- `rlDeriv α T 0 = 0` a.e. on $(0, T)$ for $\alpha > 0$. -/
theorem rlDeriv_zero_ae {α T : ℝ} (hα : 0 < α) :
    rlDeriv α T (0 : ℝ → E) =ᵐ[volume.restrict (Ioo 0 T)] 0 :=
  (rlDeriv_eq_iff_ae hα (MemRLSobolev.zero α T) MemLp.zero).mpr
    (by filter_upwards with t; simp)

/-- Almost-everywhere additivity of `rlDeriv` on $H_\alpha(0, T; E)$ for $\alpha > 0$. -/
theorem rlDeriv_add_ae {α T : ℝ} {u v : ℝ → E} (hα : 0 < α)
    (hu : MemRLSobolev α T u) (hv : MemRLSobolev α T v) :
    rlDeriv α T (u + v) =ᵐ[volume.restrict (Ioo 0 T)] rlDeriv α T u + rlDeriv α T v := by
  have hw₁ := memLp_rlDeriv α T u; have hw₂ := memLp_rlDeriv α T v
  refine (rlDeriv_eq_iff_ae hα (hu.add hα hv) (hw₁.add hw₂)).mpr ?_
  exact ((riemannLiouvilleIntegral_rlDeriv_ae hu).symm.add
    (riemannLiouvilleIntegral_rlDeriv_ae hv).symm).trans
    (riemannLiouvilleIntegral_add_ae hα (memLp_two_integrableOn hw₁)
      (memLp_two_integrableOn hw₂)).symm

/-- Almost-everywhere subtractivity of `rlDeriv` on $H_\alpha(0, T; E)$ for $\alpha > 0$. -/
theorem rlDeriv_sub_ae {α T : ℝ} {u v : ℝ → E} (hα : 0 < α)
    (hu : MemRLSobolev α T u) (hv : MemRLSobolev α T v) :
    rlDeriv α T (u - v) =ᵐ[volume.restrict (Ioo 0 T)] rlDeriv α T u - rlDeriv α T v := by
  have hw₁ := memLp_rlDeriv α T u; have hw₂ := memLp_rlDeriv α T v
  refine (rlDeriv_eq_iff_ae hα (hu.sub hα hv) (hw₁.sub hw₂)).mpr ?_
  exact ((riemannLiouvilleIntegral_rlDeriv_ae hu).symm.sub
    (riemannLiouvilleIntegral_rlDeriv_ae hv).symm).trans
    (riemannLiouvilleIntegral_sub_ae hα (memLp_two_integrableOn hw₁)
      (memLp_two_integrableOn hw₂)).symm

/-- Almost-everywhere homogeneity of `rlDeriv` for $\alpha > 0$. -/
theorem rlDeriv_smul_ae {α T : ℝ} (hα : 0 < α) (c : ℝ) (v : ℝ → E) :
    rlDeriv α T (c • v) =ᵐ[volume.restrict (Ioo 0 T)] c • rlDeriv α T v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [zero_smul] using rlDeriv_zero_ae (E := E) hα
  · by_cases hv : MemRLSobolev α T v
    · refine (rlDeriv_eq_iff_ae hα (hv.smul c) ((memLp_rlDeriv α T v).const_smul c)).mpr ?_
      filter_upwards [(riemannLiouvilleIntegral_rlDeriv_ae hv).symm] with t ht
      simp [ht, riemannLiouvilleIntegral_const_smul]
    · have hcv : ¬ MemRLSobolev α T (c • v) := fun h ↦ by
        have h' := h.smul c⁻¹; rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'; exact hv h'
      rw [rlDeriv_of_not_memRLSobolev hv, rlDeriv_of_not_memRLSobolev hcv, smul_zero]

/-- Almost-everywhere negation compatibility of `rlDeriv` for $\alpha > 0$. -/
theorem rlDeriv_neg_ae {α T : ℝ} (hα : 0 < α) (v : ℝ → E) :
    rlDeriv α T (-v) =ᵐ[volume.restrict (Ioo 0 T)] -rlDeriv α T v := by
  simpa only [neg_one_smul] using rlDeriv_smul_ae hα (-1 : ℝ) v

private lemma causalConv_eq_rlIntegral_causalConv_ae {γ T : ℝ} {g G : ℝ → ℝ} {h : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T))
    (hg : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G)
    (hh : IntegrableOn h (Ioo 0 T)) :
    causalConv g h =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 (causalConv G h) := by
  have hcongr : causalConv g h =ᵐ[volume.restrict (Ioo 0 T)]
      causalConv (riemannLiouvilleIntegral γ 0 G) h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact causalConv_congr_ae ht.2.le hg EventuallyEq.rfl
  refine hcongr.trans ?_
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact (causalConv_assoc_ae (integrableOn_rlKernel hγ T) hG hh).symm

/-- **Convolution differentiation membership**: if $\gamma > 0$, $G \in L^1(0, T)$,
$g = I_{0^+}^\gamma G$ a.e. on $(0, T)$, $h \in L^1(0, T; E)$, and $G * h \in L^2(0, T; E)$, then
$g * h \in H_\gamma(0, T; E)$. -/
theorem memRLSobolev_causalConv {γ T : ℝ} {g G : ℝ → ℝ} {h : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T))
    (hg : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G)
    (hh : IntegrableOn h (Ioo 0 T)) (hGh : MemLp (causalConv G h) 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev γ T (causalConv g h) :=
  ⟨causalConv G h, hGh, causalConv_eq_rlIntegral_causalConv_ae hγ hG hg hh⟩

/-- **Convolution differentiation identity**: $\partial_t^\gamma (g * h) = G * h$ a.e. on
$(0, T)$ under the hypotheses of `memRLSobolev_causalConv`. -/
theorem rlDeriv_causalConv_ae {γ T : ℝ} {g G : ℝ → ℝ} {h : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T))
    (hg : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G)
    (hh : IntegrableOn h (Ioo 0 T)) (hGh : MemLp (causalConv G h) 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv γ T (causalConv g h) =ᵐ[volume.restrict (Ioo 0 T)] causalConv G h :=
  (rlDeriv_eq_iff_ae hγ (memRLSobolev_causalConv hγ hG hg hh hGh) hGh).mpr
    (causalConv_eq_rlIntegral_causalConv_ae hγ hG hg hh)

/-- $L^2$ specialization of convolution differentiation for $h \in L^2(0, T; E)$. -/
theorem rlDeriv_causalConv_ae_of_memLp {γ T : ℝ} {g G : ℝ → ℝ} {h : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T))
    (hg : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G)
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev γ T (causalConv g h) ∧
      rlDeriv γ T (causalConv g h) =ᵐ[volume.restrict (Ioo 0 T)] causalConv G h :=
  have hh_int : IntegrableOn h (Ioo 0 T) := memLp_two_integrableOn hh
  have hGh : MemLp (causalConv G h) 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.causalConv one_le_two hG hh
  ⟨memRLSobolev_causalConv hγ hG hg hh_int hGh, rlDeriv_causalConv_ae hγ hG hg hh_int hGh⟩

/-- Continuous linear maps preserve $H_\alpha(0, T; E)$ for $\alpha > 0$. -/
theorem MemRLSobolev.clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {α T : ℝ} (hα : 0 < α) (L : E →L[ℝ] F) {v : ℝ → E}
    (hv : MemRLSobolev α T v) : MemRLSobolev α T (fun t ↦ L (v t)) := by
  obtain ⟨w, hw, heq⟩ := hv
  refine ⟨fun t ↦ L (w t), L.comp_memLp' hw, (heq.fun_comp L).trans ?_⟩
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact (causalConv_clm_comp_ae L (integrableOn_rlKernel hα T)
    (memLp_two_integrableOn hw)).symm

/-- Continuous linear maps commute a.e. on $(0, T)$ with `rlDeriv α T` on $H_\alpha(0, T; E)$
for $\alpha > 0$. -/
theorem rlDeriv_clm_comp_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {α T : ℝ} (hα : 0 < α) (L : E →L[ℝ] F) {v : ℝ → E}
    (hv : MemRLSobolev α T v) :
    rlDeriv α T (fun t ↦ L (v t)) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ L (rlDeriv α T v t) := by
  have hw := memLp_rlDeriv α T v
  refine (rlDeriv_eq_iff_ae hα (hv.clm_comp hα L) (L.comp_memLp' hw)).mpr ?_
  refine ((riemannLiouvilleIntegral_rlDeriv_ae hv).symm.fun_comp L).trans ?_
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact (causalConv_clm_comp_ae L (integrableOn_rlKernel hα T)
    (memLp_two_integrableOn hw)).symm

end CompleteSobolev

end RLSobolev

/-! ### 5. Sobolev Continuity for $\alpha > 1/2$ and Order $1 + \sigma$ Equivalence -/

section ContinuityAndHigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma memLp_two_rpow_div {p c T : ℝ} (hp : -1 < 2 * p) (hT : 0 ≤ T) :
    MemLp (fun u : ℝ ↦ u ^ p / Real.Gamma c) 2 (volume.restrict (Ioo 0 T)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ p / Real.Gamma c)
      (volume.restrict (Ioo 0 T)) :=
    ((measurable_id.pow_const p).div_const _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (2 * p)) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  refine IntegrableOn.congr_fun (hpow.div_const ((Real.Gamma c) ^ 2)) (fun u hu ↦ ?_)
    measurableSet_Ioo
  rw [Real.norm_eq_abs, sq_abs, div_pow]; congr 1; symm
  rw [← Real.rpow_natCast (u ^ p) 2, ← Real.rpow_mul hu.1.le, Nat.cast_ofNat]
  congr 1; ring

private lemma eLpNorm_two_rlKernel_sub {α t : ℝ} (hα : 1 / 2 < α) (ht : 0 ≤ t) :
    eLpNorm (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) 2 (volume.restrict (Ioo 0 t)) =
      ENNReal.ofReal (t ^ (α - 1 / 2) / (Real.Gamma α * Real.sqrt (2 * α - 1))) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hcomp : eLpNorm (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) 2
      (volume.restrict (Ioo 0 t)) =
      eLpNorm (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) 2 (volume.restrict (Ioo 0 t)) :=
    eLpNorm_comp_measurePreserving (((measurable_id.pow_const _).div_const _).aestronglyMeasurable)
      (measurePreserving_sub_left_Ioo_zero t)
  have hmem := memLp_two_rpow_div (p := α - 1) (c := α) (by linarith) ht
  have hint : IntegrableOn (fun u : ℝ ↦ ‖u ^ (α - 1) / Real.Gamma α‖ ^ (2 : ℕ)) (Ioo 0 t) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hlint : ∫⁻ u in Ioo 0 t, ‖u ^ (α - 1) / Real.Gamma α‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ u in Ioo 0 t, ‖u ^ (α - 1) / Real.Gamma α‖ ^ (2 : ℕ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hval : ∫ u in Ioo 0 t, ‖u ^ (α - 1) / Real.Gamma α‖ ^ (2 : ℕ) =
      t ^ (2 * α - 1) / ((Real.Gamma α) ^ 2 * (2 * α - 1)) := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [Real.zero_rpow h2α1.ne']
    · have hcongr : ∫ u in Ioo 0 t, ‖u ^ (α - 1) / Real.Gamma α‖ ^ (2 : ℕ) =
          ((Real.Gamma α) ^ 2)⁻¹ * ∫ u in Ioo 0 t, u ^ (2 * α - 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, div_pow, ← Real.rpow_natCast (u ^ (α - 1)) 2,
          ← Real.rpow_mul hu.1.le, Nat.cast_ofNat]; ring_nf
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le,
        integral_rpow (Or.inl (by linarith)), show 2 * α - 2 + 1 = 2 * α - 1 by ring,
        Real.zero_rpow h2α1.ne', sub_zero]
      field_simp [hG.ne', h2α1.ne']
  rw [hcomp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, hlint, hval, one_div,
      ENNReal.ofReal_rpow_of_nonneg (by positivity)]
  · congr 1
    rw [Real.div_rpow (Real.rpow_nonneg ht _) (by positivity), ← Real.rpow_mul ht,
      Real.mul_rpow (sq_nonneg _) h2α1.le, show ((2 : ℝ) * α - 1) * 2⁻¹ = α - 1 / 2 by ring,
      ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hG.le, ← Real.sqrt_eq_rpow]
  · positivity

/-- Quantitative Cauchy–Schwarz pointwise bound for $I_{0^+}^\alpha w(t)$ when $\alpha > 1/2$ and
$w \in L^2(0, t; E)$. -/
theorem norm_riemannLiouvilleIntegral_le_of_memLp_two {α t : ℝ} {w : ℝ → E}
    (hα : 1 / 2 < α) (ht : 0 ≤ t) (hw : MemLp w 2 (volume.restrict (Ioo 0 t))) :
    ‖riemannLiouvilleIntegral α 0 w t‖ ≤
      (t ^ (α - 1 / 2) / (Real.Gamma α * Real.sqrt (2 * α - 1))) *
        (eLpNorm w 2 (volume.restrict (Ioo 0 t))).toReal := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hmeas_k : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α)
      (volume.restrict (Ioo 0 t)) :=
    (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable
  have hint : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • w s) (Ioo 0 t) := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact ((memLp_two_rpow_div (by linarith) ht).comp_measurePreserving
      (measurePreserving_sub_left_Ioo_zero t)).smul hw
  have h_enorm : ‖riemannLiouvilleIntegral α 0 w t‖ₑ ≤
      ENNReal.ofReal (t ^ (α - 1 / 2) / (Real.Gamma α * Real.sqrt (2 * α - 1))) *
        eLpNorm w 2 (volume.restrict (Ioo 0 t)) := calc
    ‖riemannLiouvilleIntegral α 0 w t‖ₑ
        ≤ ∫⁻ s in Ioo 0 t, ‖((t - s) ^ (α - 1) / Real.Gamma α) • w s‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • w s) 1
          (volume.restrict (Ioo 0 t)) :=
        (eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable).symm
    _ ≤ eLpNorm (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) 2 (volume.restrict (Ioo 0 t)) *
          eLpNorm w 2 (volume.restrict (Ioo 0 t)) :=
          eLpNorm_smul_le_mul_eLpNorm hmeas_k hw.aestronglyMeasurable
    _ = _ := by rw [eLpNorm_two_rlKernel_sub hα ht]
  have h_toReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_lt_top.ne) h_enorm
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg ht _) (mul_nonneg hG.le (Real.sqrt_nonneg _)))] at h_toReal

private lemma continuous_convolution_of_memLp_two {g : ℝ → ℝ} {h : ℝ → E}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    Continuous (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ x, ‖(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x -
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x₀‖ ≤
      (eLpNorm (fun u ↦ g (u + (x - x₀)) - g u) 2 volume).toReal *
        (eLpNorm h 2 volume).toReal := fun x ↦ by
    have hint (y : ℝ) : Integrable (fun s ↦ g (y - s) • h s) volume :=
      memLp_one_iff_integrable.mp
        ((hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)).smul hh)
    rw [MeasureTheory.convolution_lsmul_swap, MeasureTheory.convolution_lsmul_swap,
      ← integral_sub (hint x) (hint x₀)]
    have hdiff_mem : MemLp (fun s ↦ g (x - s) - g (x₀ - s)) 2 volume :=
      (hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).sub
        (hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x₀))
    have h_tr : eLpNorm (fun s ↦ g (x - s) - g (x₀ - s)) 2 volume =
        eLpNorm (fun u ↦ g (u + (x - x₀)) - g u) 2 volume := by
      have hF : AEStronglyMeasurable (fun u ↦ g (u + (x - x₀)) - g u) volume :=
        ((hg.comp_measurePreserving (measurePreserving_add_right volume (x - x₀))).sub
          hg).aestronglyMeasurable
      refine Eq.trans ?_ (eLpNorm_comp_measurePreserving (p := 2) hF
        (Measure.measurePreserving_sub_left volume x₀))
      congr 1; ext s; simp [sub_eq_add_neg]; ring_nf
    have hint_diff : Integrable (fun s ↦ (g (x - s) - g (x₀ - s)) • h s) volume :=
      memLp_one_iff_integrable.mp (hdiff_mem.smul hh)
    have h_en : ‖∫ s, (g (x - s) - g (x₀ - s)) • h s‖ₑ ≤
        eLpNorm (fun u ↦ g (u + (x - x₀)) - g u) 2 volume * eLpNorm h 2 volume := calc
      ‖∫ s, (g (x - s) - g (x₀ - s)) • h s‖ₑ
          ≤ ∫⁻ s, ‖(g (x - s) - g (x₀ - s)) • h s‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun s ↦ (g (x - s) - g (x₀ - s)) • h s) 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun s ↦ g (x - s) - g (x₀ - s)) 2 volume * eLpNorm h 2 volume :=
          eLpNorm_smul_le_mul_eLpNorm hdiff_mem.aestronglyMeasurable hh.aestronglyMeasurable
      _ = _ := by rw [h_tr]
    have h_tr_fin : eLpNorm (fun u ↦ g (u + (x - x₀)) - g u) 2 volume ≠ ⊤ :=
      h_tr ▸ hdiff_mem.eLpNorm_lt_top.ne
    have h_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top h_tr_fin hh.eLpNorm_lt_top.ne) h_en
    rw [toReal_eNorm, ENNReal.toReal_mul] at h_toReal; simpa only [sub_smul] using h_toReal
  have hlim_eLp : Tendsto (fun x : ℝ ↦ eLpNorm (fun u ↦ g (u + (x - x₀)) - g u) 2 volume)
      (𝓝 x₀) (𝓝 0) :=
    (hg.tendsto_eLpNorm_comp_add_sub ENNReal.ofNat_ne_top).comp
      (by simpa only [sub_self, id_eq] using
        (tendsto_id : Tendsto id (𝓝 x₀) (𝓝 x₀)).sub_const x₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul] using
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_eLp).mul_const
      (eLpNorm h 2 volume).toReal

/-- **Sobolev continuity for $\alpha > 1/2$**: if $1/2 < \alpha$, $0 \le T$, and
$w \in L^2(0, T; E)$, then $I_{0^+}^\alpha w$ is continuous on $[0, T]$ with
$I_{0^+}^\alpha w(0) = 0$. -/
theorem continuousOn_riemannLiouvilleIntegral_of_memLp_two {α T : ℝ} {w : ℝ → E}
    (hα : 1 / 2 < α) (hT : 0 ≤ T) (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (riemannLiouvilleIntegral α 0 w) (Icc 0 T) := by
  have hK : MemLp ((Ioo 0 T).indicator (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      (memLp_two_rpow_div (by linarith) hT)
  have hW : MemLp ((Ioo 0 T).indicator w) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hw
  refine (continuous_convolution_of_memLp_two hK hW).continuousOn.congr fun t ht ↦ ?_
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact causalConv_eq_convolution_indicator _ w ht.2

/-- Every $v \in H_\alpha(0, T; E)$ with $\alpha > 1/2$ and $T \ge 0$ agrees a.e.\ on $(0, T)$ with
a continuous function $u \in C([0, T]; E)$ satisfying $u(0) = 0$. -/
theorem exists_continuousOn_eq_ae_of_memRLSobolev {α T : ℝ} {v : ℝ → E}
    (hα : 1 / 2 < α) (hT : 0 ≤ T) (hv : MemRLSobolev α T v) :
    ∃ u : ℝ → E, ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ v =ᵐ[volume.restrict (Ioo 0 T)] u :=
  ⟨riemannLiouvilleIntegral α 0 (rlDeriv α T v),
    continuousOn_riemannLiouvilleIntegral_of_memLp_two hα hT (memLp_rlDeriv α T v),
    riemannLiouvilleIntegral_same α 0 _, (riemannLiouvilleIntegral_rlDeriv_ae hv).symm⟩

/-- **Order $1 + \sigma$ fractional Sobolev equivalence**: for $\sigma > 0$,
$v \in H_{1 + \sigma}(0, T; E)$ iff there exists $v' \in H_\sigma(0, T; E)$ with
$v(t) = \int_{(0, t)} v'(s)\,\mathrm{d}s$ a.e. on $(0, T)$. -/
theorem memRLSobolev_one_add_iff [CompleteSpace E] {σ T : ℝ} (hσ : 0 < σ) {v : ℝ → E} :
    MemRLSobolev (1 + σ) T v ↔
      ∃ v' : ℝ → E, MemRLSobolev σ T v' ∧
        v =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in Ioo 0 t, v' s := by
  refine ⟨fun ⟨w, hw, hv⟩ ↦ ?_, fun ⟨v', ⟨w, hw, hv'⟩, hv⟩ ↦ ?_⟩
  · refine ⟨riemannLiouvilleIntegral σ 0 w, MemRLSobolev.riemannLiouvilleIntegral σ hw, ?_⟩
    have hcomp := riemannLiouvilleIntegral_comp_ae one_pos hσ (memLp_two_integrableOn hw)
    exact hv.trans (hcomp.symm.trans (by
      filter_upwards with t; exact riemannLiouvilleIntegral_one 0 _ t))
  · refine ⟨w, hw, hv.trans ?_⟩
    have hcomp := riemannLiouvilleIntegral_comp_ae one_pos hσ (memLp_two_integrableOn hw)
    refine EventuallyEq.trans ?_ hcomp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← riemannLiouvilleIntegral_one 0 v' t,
      ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
    exact causalConv_congr_ae ht.2.le EventuallyEq.rfl hv'

end ContinuityAndHigherOrder

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on a real Banach space $E$: for $\alpha > 0$ and $c \in E$,
$t \mapsto (t^\alpha / \Gamma(\alpha + 1)) \cdot c \in H_\alpha(0, T; E)$. -/
theorem memRLSobolev_rpow_div_gamma_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) (T : ℝ) (c : E) :
    MemRLSobolev α T (fun t : ℝ ↦ (t ^ α / Real.Gamma (α + 1)) • c) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine ⟨fun _ ↦ c, memLp_const c, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [riemannLiouvilleIntegral_const hα ht.1.le c, sub_zero]

/-- Positive evaluation witness for `rlDeriv`:
$\partial_t^\alpha (t \mapsto (t^\alpha / \Gamma(\alpha + 1)) \cdot c) = c$ a.e. on $(0, T)$. -/
theorem rlDeriv_rpow_div_gamma_smul_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) (T : ℝ) (c : E) :
    rlDeriv α T (fun t : ℝ ↦ (t ^ α / Real.Gamma (α + 1)) • c) =ᵐ[volume.restrict (Ioo 0 T)]
      fun _ ↦ c := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine (rlDeriv_eq_iff_ae hα (memRLSobolev_rpow_div_gamma_smul hα T c) (memLp_const c)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [riemannLiouvilleIntegral_const hα ht.1.le c, sub_zero]

/-- Scalar positive non-vacuity witness: $t \mapsto t^\alpha / \Gamma(\alpha + 1) \in
H_\alpha(0, T; \mathbb{R})$ for $\alpha > 0$. -/
theorem memRLSobolev_rpow_div_gamma {α : ℝ} (hα : 0 < α) (T : ℝ) :
    MemRLSobolev α T (fun t : ℝ ↦ t ^ α / Real.Gamma (α + 1)) := by
  simpa only [smul_eq_mul, mul_one] using memRLSobolev_rpow_div_gamma_smul hα T (1 : ℝ)

/-- Scalar positive evaluation witness:
$\partial_t^\alpha (t \mapsto t^\alpha / \Gamma(\alpha + 1)) = 1$ a.e. on $(0, T)$. -/
theorem rlDeriv_rpow_div_gamma_ae {α : ℝ} (hα : 0 < α) (T : ℝ) :
    rlDeriv α T (fun t : ℝ ↦ t ^ α / Real.Gamma (α + 1)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun _ ↦ 1 := by
  simpa only [smul_eq_mul, mul_one] using rlDeriv_rpow_div_gamma_smul_ae hα T (1 : ℝ)

/-- Sharpness witness above the continuity threshold: for $1/2 < \alpha$ and $0 < T$, the
constant function $1$ fails to belong to $H_\alpha(0, T; \mathbb{R})$. -/
theorem not_memRLSobolev_const_one {α T : ℝ} (hα : 1 / 2 < α) (hT : 0 < T) :
    ¬ MemRLSobolev α T (fun _ : ℝ ↦ (1 : ℝ)) := by
  rintro ⟨w, hw, heq⟩
  have hcont := continuousOn_riemannLiouvilleIntegral_of_memLp_two hα hT.le hw
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)]
      riemannLiouvilleIntegral α 0 w := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at heq
  have h0 := (Measure.eqOn_Icc_of_ae_eq volume hT.ne hae continuousOn_const hcont) ⟨le_rfl, hT.le⟩
  rw [riemannLiouvilleIntegral_same] at h0
  exact one_ne_zero h0

/-- Sharpness witness below the continuity threshold: for $0 < \alpha < 1/2$, the constant
function $1$ belongs to $H_\alpha(0, T; \mathbb{R})$ with $I_{0^+}^\alpha$-preimage
$t \mapsto t^{-\alpha} / \Gamma(1 - \alpha) \in L^2(0, T)$. -/
theorem memRLSobolev_const_one_of_lt_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (T : ℝ) :
    MemRLSobolev α T (fun _ : ℝ ↦ (1 : ℝ)) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (-α) / Real.Gamma (1 - α)
  refine ⟨w, ?_, ?_⟩
  · rcases le_or_gt T 0 with hT | hT
    · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]; simp [MemLp]
    · exact memLp_two_rpow_div (p := -α) (c := 1 - α) (by linarith) hT.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hpull : riemannLiouvilleIntegral α 0 w t =
        (Real.Gamma (1 - α))⁻¹ * riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ (-α)) t := by
      have hw_eq : w = (Real.Gamma (1 - α))⁻¹ • fun s : ℝ ↦ (s - 0) ^ (-α) := by
        ext s; simp only [w, Pi.smul_apply, smul_eq_mul, sub_zero, div_eq_mul_inv, mul_comm]
      rw [hw_eq, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) ht.1, sub_zero,
      show -α + 1 = 1 - α by ring, show α + -α + 1 = 1 by ring, show α + -α = 0 by ring,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG.ne']

end Witnesses

end MeasureTheory
