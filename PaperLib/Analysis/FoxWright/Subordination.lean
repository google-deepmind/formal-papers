module

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Strip
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Stable-Beta Subordination Kernels and Schneider Complete Monotonicity

Constructs the nonnegative one-sided stable-subordinator and power-stretched Beta Mellin
convolution kernels underlying negative-slope Wright and $H_{1,1}^{1,0}$ densities, computes their
complex Mellin transforms, real-power moments, and unilateral Laplace transforms on $[0, \infty)$,
and proves Schneider's complete monotonicity theorem for $s \mapsto E_{\alpha, \beta}(-s)$
($0 < \alpha \le 1$, $\beta \ge \alpha$).

## Main declarations

* `Real.stableInvKernel`, `Real.stableInvKernel_pos`, `Real.continuousOn_stableInvKernel`,
  `Real.hasMellin_stableInvKernel`, `Real.integral_exp_neg_mul_stableInvKernel`
* `Real.betaStretchKernel`, `Real.betaStretchKernel_nonneg`, `Real.hasMellin_betaStretchKernel`
* `Real.wrightSubordKernel`, `Real.wrightSubordKernel_pos`, `Real.continuousOn_wrightSubordKernel`,
  `Real.ofReal_wrightSubordKernel_eq_mellinMulConv`, `Real.hasMellin_wrightSubordKernel`,
  `Real.integral_rpow_mul_wrightSubordKernel`, `Real.integral_wrightSubordKernel_one_sub`,
  `Real.integrableOn_exp_neg_mul_wrightSubordKernel`,
  `Real.integral_exp_neg_mul_wrightSubordKernel`
* `Real.completelyMonotoneOn_mittagLeffler_neg`, `Real.isCompletelyMonotone_mittagLeffler_neg`,
  `Real.mittagLeffler_neg_nonneg_of_le`, `Real.not_completelyMonotoneOn_mittagLeffler_two_one_neg`

## References

* José Luís da Silva, Mohamed Erraoui, *Identification of the residual term in multiplicative
  self-decomposition using Fox $H$-functions*, arXiv:2507.23467 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Real Topology

namespace Real

/-! ### Holomorphic Mellin Continuation and Mellin-to-Laplace Engine -/

private lemma abs_log_mul_rpow_le {σ₁ σ₂ z_re t : ℝ} (hσ₁ : 0 < σ₁)
    (hlo : 2 * σ₁ ≤ z_re) (hhi : z_re ≤ σ₂ - 1) (ht : 0 < t) :
    |Real.log t| * t ^ (z_re - 1) ≤ max 1 σ₁⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) := by
  rcases le_or_gt 1 t with h1t | ht1
  · have hlog_le : Real.log t ≤ t ^ (1 : ℝ) := by
      rw [Real.rpow_one]; linarith [Real.log_le_sub_one_of_pos ht]
    calc
      |Real.log t| * t ^ (z_re - 1)
        = Real.log t * t ^ (z_re - 1) := by rw [abs_of_nonneg (Real.log_nonneg h1t)]
      _ ≤ t ^ (1 : ℝ) * t ^ (z_re - 1) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg ht.le _)
      _ = t ^ z_re := by rw [← Real.rpow_add ht, add_sub_cancel]
      _ ≤ t ^ (σ₂ - 1) := Real.rpow_le_rpow_of_exponent_le h1t hhi
      _ ≤ 1 * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) := by
          rw [one_mul]; exact le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)
      _ ≤ max 1 σ₁⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
  · have hu_pos : 0 < (t⁻¹) ^ σ₁ := Real.rpow_pos_of_pos (inv_pos.mpr ht) σ₁
    have hlog_u : Real.log ((t⁻¹) ^ σ₁) ≤ t ^ (-σ₁) := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : (t⁻¹) ^ σ₁ = t ^ (-σ₁) := by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
      linarith
    rw [Real.log_rpow (inv_pos.mpr ht), Real.log_inv] at hlog_u
    have habs_le : |Real.log t| ≤ σ₁⁻¹ * t ^ (-σ₁) := by
      rw [abs_of_neg (Real.log_neg ht ht1)]
      exact ((le_div_iff₀' hσ₁).mpr hlog_u).trans_eq (div_eq_inv_mul _ _)
    have hrpow_le : t ^ (z_re - 1) ≤ t ^ (2 * σ₁ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)
    calc
      |Real.log t| * t ^ (z_re - 1)
        ≤ (σ₁⁻¹ * t ^ (-σ₁)) * t ^ (2 * σ₁ - 1) :=
          mul_le_mul habs_le hrpow_le (Real.rpow_nonneg ht.le _)
            (mul_nonneg (inv_nonneg.mpr hσ₁.le) (Real.rpow_nonneg ht.le _))
      _ = σ₁⁻¹ * t ^ (σ₁ - 1) := by rw [mul_assoc, ← Real.rpow_add ht]; congr 2; ring
      _ ≤ σ₁⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
            (inv_nonneg.mpr hσ₁.le)
      _ ≤ max 1 σ₁⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))

private lemma differentiableOn_mellin_rightHalfPlane {f : ℝ → ℂ}
    (hconv : ∀ σ : ℝ, 0 < σ → MellinConvergent f (σ : ℂ)) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let σ₁ : ℝ := z₀.re / 3
  let σ₂ : ℝ := z₀.re + 2
  have hσ₁ : 0 < σ₁ := by dsimp [σ₁]; positivity
  have hσ₂ : 0 < σ₂ := by dsimp [σ₂]; positivity
  let U : Set ℂ := {z : ℂ | 2 * σ₁ < z.re ∧ z.re < σ₂ - 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hU_nhds : U ∈ 𝓝 z₀ := hU_open.mem_nhds ⟨by dsimp [σ₁]; linarith, by dsimp [σ₂]; linarith⟩
  have hn₁ : IntegrableOn (fun t : ℝ ↦ t ^ (σ₁ - 1) * ‖f t‖) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hconv σ₁ hσ₁).norm (fun t ht ↦ by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]) measurableSet_Ioi
  have hn₂ : IntegrableOn (fun t : ℝ ↦ t ^ (σ₂ - 1) * ‖f t‖) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hconv σ₂ hσ₂).norm (fun t ht ↦ by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]) measurableSet_Ioi
  let C : ℝ := max 1 σ₁⁻¹
  let bound : ℝ → ℝ := fun t ↦ C * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ‖f t‖
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    IntegrableOn.congr_fun ((hn₁.add hn₂).const_mul C)
      (fun _ _ ↦ by simp only [Pi.add_apply, bound]; ring) measurableSet_Ioi
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) • f t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ Complex.log (t : ℂ) * ((t : ℂ) ^ (z - 1) • f t)
  have hz₀_conv : MellinConvergent f z₀ := MellinConvergent.of_re (hconv z₀.re hz₀_pos)
  have hlog_c : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht)
  have hlog_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.log (t : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hlog_c.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ Complex.ofReal_log (le_of_lt ht))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (F' := F') (bound := bound) hU_nhds
    (by
      filter_upwards [hU_nhds] with z hz
      exact (MellinConvergent.of_re (hconv z.re (by linarith [hz.1]))).aestronglyMeasurable)
    hz₀_conv (hlog_meas.mul hz₀_conv.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := ht; dsimp only [F', bound]
      rw [norm_mul, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
        norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (abs_log_mul_rpow_le hσ₁ hz.1.le hz.2.le ht0) (norm_nonneg _))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      have hcpow := ((hasDerivAt_id z).sub_const (1 : ℂ)).const_cpow (Or.inl ht_ne)
      refine (hcpow.smul_const (f t)).congr_deriv ?_
      simp only [id_eq, F', smul_eq_mul]; ring)).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma eqOn_rightHalfPlane_of_ofReal_pos_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hreal : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd hU_open)
    (hg.analyticOnNhd hU_open) hU_pre (by simp [U] : (1 : ℂ) ∈ U) ?_
  have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h0
    · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))

private lemma rpow_moment_of_hasMellin_gamma_ratio {K : ℝ → ℝ} {α μ δ : ℝ}
    (hm : HasMellin (fun x : ℝ ↦ (K x : ℂ)) ((δ + 1 : ℝ) : ℂ)
      (Complex.Gamma ((δ + 1 : ℝ) : ℂ) / Complex.Gamma ((α : ℂ) * ((δ + 1 : ℝ) : ℂ) + (μ : ℂ)))) :
    IntegrableOn (fun x : ℝ ↦ x ^ δ * K x) (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), x ^ δ * K x) = Real.Gamma (δ + 1) / Real.Gamma (α * (δ + 1) + μ) := by
  have hcongr_int : IntegrableOn (fun x : ℝ ↦ ((x ^ δ * K x : ℝ) : ℂ)) (Ioi (0 : ℝ)) volume := by
    refine hm.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hx)]
    congr 2; push_cast; ring
  have hint_real : IntegrableOn (fun x : ℝ ↦ x ^ δ * K x) (Ioi (0 : ℝ)) volume := by
    simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hcongr_int)
  refine ⟨hint_real, ?_⟩
  apply Complex.ofReal_injective
  have hint : (((∫ x in Ioi (0 : ℝ), x ^ δ * K x) : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((x ^ δ * K x : ℝ) : ℂ) := integral_ofReal.symm
  have hval : (((∫ x in Ioi (0 : ℝ), x ^ δ * K x) : ℝ) : ℂ) =
      mellin (fun x : ℝ ↦ (K x : ℂ)) ((δ + 1 : ℝ) : ℂ) := by
    rw [hint, mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hx)]
    congr 2; push_cast; ring
  rw [hval, hm.2, Complex.ofReal_div, Complex.Gamma_ofReal,
    show (α : ℂ) * ((δ + 1 : ℝ) : ℂ) + (μ : ℂ) = ((α * (δ + 1) + μ : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal]

private lemma laplace_eq_mittagLeffler_of_hasMellin {K : ℝ → ℝ} {α μ s : ℝ}
    (hα : 0 < α) (hK_nn : ∀ x, 0 ≤ K x) (hs : 0 ≤ s)
    (hm : ∀ z : ℂ, 0 < z.re → HasMellin (fun x : ℝ ↦ (K x : ℂ)) z
      (Complex.Gamma z / Complex.Gamma ((α : ℂ) * z + (μ : ℂ)))) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * K x) (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * K x) = Real.mittagLeffler α (α + μ) (-s) := by
  have hK_int0 := (rpow_moment_of_hasMellin_gamma_ratio (K := K) (α := α) (μ := μ) (δ := 0)
    (by simpa using hm 1 (by simp))).1
  have hK_int : IntegrableOn K (Ioi (0 : ℝ)) volume :=
    hK_int0.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hexp_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-s * x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * K x) (Ioi (0 : ℝ)) volume := by
    refine hK_int.mono' (hexp_meas.mul hK_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hK_nn x))]
    exact mul_le_of_le_one_left (hK_nn x) (Real.exp_le_one_iff.mpr (by nlinarith))
  refine ⟨hexp_int, ?_⟩
  let F : ℕ → ℝ → ℝ := fun n x ↦ ((-s) ^ n / (n.factorial : ℝ)) * (x ^ n * K x)
  have hmom_n : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * K x) (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), x ^ n * K x) =
        (n.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + (α + μ)) := fun n ↦ by
    obtain ⟨hi, hv⟩ := rpow_moment_of_hasMellin_gamma_ratio
      (hm (((n : ℝ) + 1 : ℝ) : ℂ) (by rw [Complex.ofReal_re]; positivity))
    refine ⟨hi.congr_fun (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi, ?_⟩
    have hcongr : (∫ x in Ioi (0 : ℝ), x ^ n * K x) = ∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) * K x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.rpow_natCast]
    rw [hcongr, hv, Real.Gamma_nat_eq_factorial,
      show α * ((n : ℝ) + 1) + μ = α * (n : ℝ) + (α + μ) by ring]
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) :=
    fun n ↦ (hmom_n n).1.const_mul _
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine (Real.hasSum_mittagLeffler hα (α + μ) s).summable.congr fun n ↦ ?_
    have hcongr : (∫ x in Ioi (0 : ℝ), ‖F n x‖) =
        (s ^ n / (n.factorial : ℝ)) * ∫ x in Ioi (0 : ℝ), x ^ n * K x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs,
        Real.norm_natCast, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx) n) (hK_nn x))]
    rw [hcongr, (hmom_n n).2]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hfac]
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hterm_eq : (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), F n x) =
      fun n : ℕ ↦ (-s) ^ n / Real.Gamma (α * (n : ℝ) + (α + μ)) := by
    ext n; dsimp only [F]; rw [integral_const_mul, (hmom_n n).2]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hfac]
  rw [hterm_eq] at hswap
  have hpt : (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, F n x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * K x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have heq : (fun n : ℕ ↦ F n x) = fun n : ℕ ↦ ((-s * x) ^ n / (n.factorial : ℝ)) * K x := by
      ext n; dsimp only [F]; rw [mul_pow]; ring
    rw [heq, tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hpt] at hswap; exact hswap.unique (Real.hasSum_mittagLeffler hα (α + μ) (-s))

private lemma isCompletelyMonotoneOnIoi_of_laplace_nonneg {f g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (heq : ∀ s : ℝ, 0 < s → f s = ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * g x) :
    IsCompletelyMonotoneOnIoi f := by
  let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm g) hg_int.2
  let μ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hcm :=
    (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ).isCompletelyMonotoneOnIoi
  refine hcm.congr fun s hs ↦ ?_
  rw [heq s hs, TauCeti.laplaceTransform_apply,
    integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nn x), Real.coe_toNNReal x (le_of_lt hx), smul_eq_mul, mul_comm]
  congr 2; ring

/-! ### 1. Inverted One-Sided Stable Subordinator Kernel `Real.stableInvKernel` -/

/-- Inverted one-sided $\alpha$-stable subordinator kernel
$q_\alpha(x) = x^{-1/\alpha} g_\alpha(x^{-1/\alpha})$ for $0 < \alpha < 1$ and $x > 0$ (and $0$
otherwise), where $g_\alpha = \text{`ProbabilityTheory.stableSubDensity`}\,(2\alpha)\,1$ satisfies
$\int_0^\infty \mathrm{e}^{-u s} g_\alpha(s)\,\mathrm{d}s = \mathrm{e}^{-u^\alpha}$. -/
def stableInvKernel (α x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < x then
    x ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 (x ^ (-α⁻¹))
  else 0

theorem stableInvKernel_def (α x : ℝ) :
    stableInvKernel α x = if 0 < α ∧ α < 1 ∧ 0 < x then
      x ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 (x ^ (-α⁻¹)) else 0 := rfl

@[simp, grind =] theorem stableInvKernel_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    stableInvKernel α x =
      x ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 (x ^ (-α⁻¹)) := by
  simp [stableInvKernel, hα0, hα1, hx]

@[simp, grind =] theorem stableInvKernel_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    stableInvKernel α x = 0 := by simp [stableInvKernel, not_lt.mpr hx]

/-- Nonnegativity of `Real.stableInvKernel` for all parameters and arguments. -/
theorem stableInvKernel_nonneg (α x : ℝ) : 0 ≤ stableInvKernel α x := by
  rw [stableInvKernel_def]; split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.2.2.le _) (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
  · exact le_rfl

/-- Strict positivity of `Real.stableInvKernel α x` for `0 < α < 1` and `0 < x`. -/
theorem stableInvKernel_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    0 < stableInvKernel α x := by
  rw [stableInvKernel_of_pos hα0 hα1 hx]
  have hs_pos : 0 < x ^ (-α⁻¹) := Real.rpow_pos_of_pos hx _
  exact mul_pos hs_pos
    ((ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith) one_pos).mpr hs_pos)

/-- Continuity of `Real.stableInvKernel α` on `(0, ∞)`. -/
theorem continuousOn_stableInvKernel (α : ℝ) : ContinuousOn (stableInvKernel α) (Ioi 0) := by
  by_cases hα : 0 < α ∧ α < 1
  · refine ContinuousOn.congr ?_ (fun x hx ↦ stableInvKernel_of_pos hα.1 hα.2 hx)
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (-α⁻¹)) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)
    exact hrpow.mul ((ProbabilityTheory.continuous_stableSubDensity (2 * α) 1).comp_continuousOn
      hrpow)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by
      rw [stableInvKernel_def, ite_eq_right (by tauto)]

/-- Borel measurability of `Real.stableInvKernel α`. -/
@[fun_prop] theorem measurable_stableInvKernel (α : ℝ) : Measurable (stableInvKernel α) := by
  by_cases hα : 0 < α ∧ α < 1
  · have heq : stableInvKernel α = (Ioi (0 : ℝ)).indicator
        (fun x ↦ x ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 (x ^ (-α⁻¹))) := by
      ext x; by_cases hx : 0 < x
      · simp [stableInvKernel_of_pos hα.1 hα.2 hx, hx]
      · simp [stableInvKernel_of_nonpos α (le_of_not_gt hx), hx]
    rw [heq]
    have hm_sub := ProbabilityTheory.measurable_stableSubDensity (2 * α) 1
    exact ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-α⁻¹)).mul
      (hm_sub.comp (by fun_prop))).indicator measurableSet_Ioi
  · rw [show stableInvKernel α = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
      rw [stableInvKernel_def, ite_eq_right (by tauto)]]
    exact measurable_const

private lemma rpow_neg_eq_gamma_inv_mul_integral_aux {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s ^ (-r) = (Real.Gamma r)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hs
  simp only [zero_mul, smul_eq_mul] at hchg
  have hpull : (∫ u in Ioi (0 : ℝ), (u * s) ^ (r - 1) * Real.exp (-(u * s))) =
      s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [Real.mul_rpow hu.le hs.le]; ring
  have hΓ : (∫ w in Ioi (0 : ℝ), w ^ (r - 1) * Real.exp (-w)) = Real.Gamma r := by
    rw [Real.Gamma_eq_integral hr]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hpull, hΓ] at hchg
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hs_pow : s ^ (-r) = s⁻¹ * (s ^ (r - 1))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
  have hval : (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s))) =
      (s ^ (r - 1))⁻¹ * (s⁻¹ * Real.Gamma r) := by rw [← hchg, inv_mul_cancel_left₀ hsr]
  rw [hs_pow, hval]; field_simp [hΓpos.ne', hs.ne', hsr]

private lemma real_mellin_stableInvKernel {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * stableInvKernel α x) (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * stableInvKernel α x) =
        Real.Gamma σ / Real.Gamma (α * σ) := by
  let r : ℝ := α * σ
  have hr : 0 < r := mul_pos hα0 hσ
  have hsub_int := ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity
    (α := 2 * α) (t := 1) (r := r) (by linarith) (by linarith) one_pos hr
  have hjac_eq : EqOn (fun s : ℝ ↦ s ^ (-α - 1) *
        ((fun x : ℝ ↦ x ^ (σ - 1) * stableInvKernel α x) (s ^ (-α))))
      (fun s : ℝ ↦ s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s) (Ioi (0 : ℝ)) := by
    intro s hs; have hs0 : 0 < s := hs; dsimp only
    rw [stableInvKernel_of_pos hα0 hα1 (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_mul hs0.le,
      ← Real.rpow_mul hs0.le, show -α * -α⁻¹ = (1 : ℝ) by field_simp [hα0.ne'], Real.rpow_one]
    calc
      s ^ (-α - 1) * (s ^ (-α * (σ - 1)) * (s * ProbabilityTheory.stableSubDensity (2 * α) 1 s))
        = (s ^ (-α - 1) * s ^ (-α * (σ - 1)) * s ^ (1 : ℝ)) *
            ProbabilityTheory.stableSubDensity (2 * α) 1 s := by rw [Real.rpow_one]; ring
      _ = s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 2; dsimp [r]; ring
  have hint_x : IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * stableInvKernel α x)
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_rpow_iff' _ (neg_ne_zero.mpr hα0.ne')).mp
      (hsub_int.congr_fun hjac_eq.symm measurableSet_Ioi)
  refine ⟨hint_x, ?_⟩
  have hchg := integral_comp_rpow_Ioi (fun x : ℝ ↦ x ^ (σ - 1) * stableInvKernel α x)
    (p := -α) (neg_ne_zero.mpr hα0.ne')
  have hlhs : (∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * stableInvKernel α x) =
      α * ∫ s in Ioi (0 : ℝ), s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s := by
    rw [← hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hjs : s ^ (-α - 1) * ((s ^ (-α)) ^ (σ - 1) * stableInvKernel α (s ^ (-α))) =
        s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s := hjac_eq hs
    rw [smul_eq_mul, abs_neg, abs_of_pos hα0, mul_assoc, hjs]
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (p.2 ^ (r - 1) * Real.exp (-(p.2 * p.1)) *
        ProbabilityTheory.stableSubDensity (2 * α) 1 p.1)) := by
    have hm_sub := ProbabilityTheory.measurable_stableSubDensity (2 * α) 1
    exact Measurable.ennreal_ofReal (((measurable_snd.pow_const _).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      (hm_sub.comp measurable_fst))
  have hmeas_inner : Measurable (fun s : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
      (u ^ (r - 1) * Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hlint_eq :
      (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s)) =
        ENNReal.ofReal (Real.Gamma r)⁻¹ *
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u ^ α))) := by
    have hstep1 :
        (∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s)) =
          ENNReal.ofReal (Real.Gamma r)⁻¹ *
            ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
              (u ^ (r - 1) * Real.exp (-(u * s)) *
                ProbabilityTheory.stableSubDensity (2 * α) 1 s) := by
      rw [← lintegral_const_mul _ hmeas_inner]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      rw [rpow_neg_eq_gamma_inv_mul_integral_aux hr hs0]
      have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (Ioi 0) volume := by
        simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1)
          (by linarith) one_pos
      have h1 : IntegrableOn (fun u : ℝ ↦ (u * s) ^ (r - 1) * Real.exp (-(u * s)))
          (Ioi 0) volume :=
        (integrableOn_Ioi_comp_mul_right_iff (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hs0).mpr
          (by simpa only [zero_mul] using h0)
      have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u * s)))
          (Ioi 0) volume := by
        refine IntegrableOn.congr_fun (h1.const_mul (s ^ (r - 1))⁻¹) (fun u hu ↦ ?_)
          measurableSet_Ioi
        have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        rw [Real.mul_rpow hu.le hs0.le]; field_simp [hsr]
      have hmul_int := hint_u.mul_const (ProbabilityTheory.stableSubDensity (2 * α) 1 s)
      rw [mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le),
        ofReal_integral_eq_lintegral_ofReal hmul_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
              (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
    rw [hstep1, lintegral_lintegral_swap hmeas2.aemeasurable]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    have hm_s : Measurable (fun s : ℝ ↦
        Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (ProbabilityTheory.measurable_stableSubDensity (2 * α) 1)
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s)
        (Ioi 0) volume := by
      refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * α) 1).mono'
        hm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu0.le, (mem_Ioi.mp hs).le]))
    have hpull_u :
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u * s)) *
            ProbabilityTheory.stableSubDensity (2 * α) 1 s)) =
          ENNReal.ofReal (u ^ (r - 1)) * ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(u * s)) *
              ProbabilityTheory.stableSubDensity (2 * α) 1 s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
    rw [hpull_u, ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
      ProbabilityTheory.laplace_stableSubDensity (by linarith) (by linarith) one_pos hu0.le,
      one_mul, show 2 * α / 2 = α by ring, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
  have houter_int : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u ^ α)))
      (Ioi 0) volume := integrableOn_rpow_mul_exp_neg_rpow (by linarith : -1 < r - 1) hα0
  have houter_val : (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u ^ α))) =
      α⁻¹ * Real.Gamma σ := by
    rw [← integral_comp_rpow_Ioi (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u ^ α)))
      (p := α⁻¹) (inv_ne_zero hα0.ne'), Real.Gamma_eq_integral hσ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hα0), mul_assoc, ← Real.rpow_mul hτ0.le,
      ← Real.rpow_mul hτ0.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    congr 1
    calc
      τ ^ (α⁻¹ - 1) * (τ ^ (α⁻¹ * (r - 1)) * Real.exp (-τ))
        = Real.exp (-τ) * (τ ^ (α⁻¹ - 1) * τ ^ (α⁻¹ * (r - 1))) := by ring
      _ = Real.exp (-τ) * τ ^ (σ - 1) := by
          rw [← Real.rpow_add hτ0]; congr 2; dsimp [r]; field_simp [hα0.ne']; ring
  have hs_val : (∫ s in Ioi (0 : ℝ), s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s) =
      (Real.Gamma r)⁻¹ * (α⁻¹ * Real.Gamma σ) := by
    have hnn_lhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun s : ℝ ↦ s ^ (-r) * ProbabilityTheory.stableSubDensity (2 * α) 1 s :=
      (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _)
          (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
    have hnn_rhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u ^ α)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnn_lhs,
      ← ofReal_integral_eq_lintegral_ofReal houter_int hnn_rhs, houter_val,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le)] at hlint_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_lhs)
      (mul_nonneg (inv_nonneg.mpr hΓr.le)
        (mul_nonneg (inv_nonneg.mpr hα0.le) (Real.Gamma_pos_of_pos hσ).le))).mp hlint_eq
  rw [hlhs, hs_val]; dsimp [r]; field_simp [hα0.ne', hΓr.ne']

/-- **Complex Mellin transform of `Real.stableInvKernel`**: for `0 < α < 1` and `z : ℂ` with
`0 < z.re`, `(Real.stableInvKernel α · : ℂ)` has Mellin transform
`Complex.Gamma z / Complex.Gamma ((α : ℂ) * z)`. -/
theorem hasMellin_stableInvKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (stableInvKernel α x : ℂ)) z
      (Complex.Gamma z / Complex.Gamma ((α : ℂ) * z)) := by
  have hconv_real : ∀ σ : ℝ, 0 < σ →
      MellinConvergent (fun x : ℝ ↦ (stableInvKernel α x : ℂ)) (σ : ℂ) := fun σ hσ ↦ by
    have hm_meas : AEStronglyMeasurable (fun x : ℝ ↦ (stableInvKernel α x : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_stableInvKernel α)).aestronglyMeasurable
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hm_meas,
      Complex.ofReal_re]
    refine (real_mellin_stableInvKernel hα0 hα1 hσ).1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (stableInvKernel_nonneg α x)]
  refine ⟨MellinConvergent.of_re (hconv_real z.re hz), ?_⟩
  have hdiff_lhs : DifferentiableOn ℂ (mellin (fun x : ℝ ↦ (stableInvKernel α x : ℂ)))
      {w : ℂ | 0 < w.re} := differentiableOn_mellin_rightHalfPlane hconv_real
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w : ℂ ↦ Complex.Gamma w / Complex.Gamma ((α : ℂ) * w)) {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_pos : 0 < w.re := hw
    have hαw_pos : 0 < ((α : ℂ) * w).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hα0 hw_pos
    have hd1 : DifferentiableAt ℂ Complex.Gamma w :=
      Complex.differentiableAt_Gamma w fun m hm ↦ by
        have hre : w.re = -(m : ℝ) := by simp [hm]
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((α : ℂ) * u)) w :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre : ((α : ℂ) * w).re = -(m : ℝ) := by simp [hm]
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp w (differentiableAt_id.const_mul (α : ℂ))
    exact (hd1.div hd2 (Complex.Gamma_ne_zero_of_re_pos hαw_pos)).differentiableWithinAt
  have hreal_eq : ∀ x : ℝ, 0 < x →
      mellin (fun t : ℝ ↦ (stableInvKernel α t : ℂ)) (x : ℂ) =
        Complex.Gamma (x : ℂ) / Complex.Gamma ((α : ℂ) * (x : ℂ)) := fun x hx ↦ by
    have hint : (((∫ t in Ioi (0 : ℝ), t ^ (x - 1) * stableInvKernel α t) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ((t ^ (x - 1) * stableInvKernel α t : ℝ) : ℂ) := integral_ofReal.symm
    have hcongr : mellin (fun t : ℝ ↦ (stableInvKernel α t : ℂ)) (x : ℂ) =
        (((∫ t in Ioi (0 : ℝ), t ^ (x - 1) * stableInvKernel α t) : ℝ) : ℂ) := by
      rw [hint, mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
      congr 2; push_cast; rfl
    rw [hcongr, (real_mellin_stableInvKernel hα0 hα1 hx).2, Complex.ofReal_div,
      Complex.Gamma_ofReal, show (α : ℂ) * (x : ℂ) = ((α * x : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal]
  exact eqOn_rightHalfPlane_of_ofReal_pos_eq hdiff_lhs hdiff_rhs hreal_eq hz

/-- **Unilateral Laplace transform of `Real.stableInvKernel`**: for `0 < α < 1` and `0 ≤ s`,
`∫ x in Ioi 0, Real.exp (-s * x) * Real.stableInvKernel α x = Real.mittagLeffler α α (-s)`. -/
theorem integral_exp_neg_mul_stableInvKernel {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 ≤ s) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * stableInvKernel α x) =
      Real.mittagLeffler α α (-s) := by
  have h := (laplace_eq_mittagLeffler_of_hasMellin (μ := 0) hα0 (stableInvKernel_nonneg α) hs
    fun z hz ↦ by simpa using hasMellin_stableInvKernel hα0 hα1 hz).2
  simpa using h

/-! ### 2. Power-Stretched Beta Kernel `Real.betaStretchKernel` -/

/-- Power-stretched Beta kernel $(\alpha\,\Gamma(\mu))^{-1} (1 - t^{1/\alpha})^{\mu - 1}
\mathbf{1}_{(0, 1)}(t)$ for $\alpha > 0$ and $\mu > 0$, vanishing outside $t \in (0, 1)$. -/
def betaStretchKernel (α μ t : ℝ) : ℝ :=
  if 0 < α ∧ 0 < μ ∧ t ∈ Ioo 0 1 then (α * Real.Gamma μ)⁻¹ * (1 - t ^ α⁻¹) ^ (μ - 1) else 0

theorem betaStretchKernel_def (α μ t : ℝ) :
    betaStretchKernel α μ t = if 0 < α ∧ 0 < μ ∧ t ∈ Ioo 0 1 then
      (α * Real.Gamma μ)⁻¹ * (1 - t ^ α⁻¹) ^ (μ - 1) else 0 := rfl

@[simp, grind =]
theorem betaStretchKernel_of_mem_Ioo {α μ t : ℝ} (hα : 0 < α) (hμ : 0 < μ) (ht : t ∈ Ioo 0 1) :
    betaStretchKernel α μ t = (α * Real.Gamma μ)⁻¹ * (1 - t ^ α⁻¹) ^ (μ - 1) := by
  simp [betaStretchKernel, hα, hμ, ht]

@[simp, grind =]
theorem betaStretchKernel_of_notMem_Ioo (α μ : ℝ) {t : ℝ} (ht : t ∉ Ioo 0 1) :
    betaStretchKernel α μ t = 0 := by simp [betaStretchKernel, ht]

/-- Nonnegativity of `Real.betaStretchKernel` for all parameters and arguments. -/
theorem betaStretchKernel_nonneg (α μ t : ℝ) : 0 ≤ betaStretchKernel α μ t := by
  rw [betaStretchKernel_def]; split_ifs with h
  · obtain ⟨hα, hμ, ht⟩ := h
    have hlt1 : t ^ α⁻¹ < 1 := Real.rpow_lt_one ht.1.le ht.2 (inv_pos.mpr hα)
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hα.le (Real.Gamma_pos_of_pos hμ).le))
      (Real.rpow_nonneg (sub_pos.mpr hlt1).le _)
  · exact le_rfl

/-- Strict positivity of `Real.betaStretchKernel α μ t` on `t ∈ (0, 1)` for `0 < α` and `0 < μ`. -/
theorem betaStretchKernel_pos {α μ t : ℝ} (hα : 0 < α) (hμ : 0 < μ) (ht : t ∈ Ioo 0 1) :
    0 < betaStretchKernel α μ t := by
  rw [betaStretchKernel_of_mem_Ioo hα hμ ht]
  have hlt1 : t ^ α⁻¹ < 1 := Real.rpow_lt_one ht.1.le ht.2 (inv_pos.mpr hα)
  exact mul_pos (inv_pos.mpr (mul_pos hα (Real.Gamma_pos_of_pos hμ)))
    (Real.rpow_pos_of_pos (sub_pos.mpr hlt1) _)

/-- Borel measurability of `Real.betaStretchKernel α μ`. -/
@[fun_prop]
theorem measurable_betaStretchKernel (α μ : ℝ) : Measurable (betaStretchKernel α μ) := by
  by_cases h : 0 < α ∧ 0 < μ
  · have heq : betaStretchKernel α μ = (Ioo (0 : ℝ) 1).indicator
        (fun t ↦ (α * Real.Gamma μ)⁻¹ * (1 - t ^ α⁻¹) ^ (μ - 1)) := by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp [betaStretchKernel_of_mem_Ioo h.1 h.2 ht, ht]
      · simp [ht]
    rw [heq]
    exact (by fun_prop : Measurable fun t : ℝ ↦
      (α * Real.Gamma μ)⁻¹ * (1 - t ^ α⁻¹) ^ (μ - 1)).indicator measurableSet_Ioo
  · rw [show betaStretchKernel α μ = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
      rw [betaStretchKernel_def, ite_eq_right (by tauto)]]
    exact measurable_const

/-- **Complex Mellin transform of `Real.betaStretchKernel`**: for `0 < α`, `0 < μ`, and `z : ℂ`
with `0 < z.re`, `(Real.betaStretchKernel α μ · : ℂ)` has Mellin transform
`Complex.Gamma ((α : ℂ) * z) / Complex.Gamma ((α : ℂ) * z + (μ : ℂ))`. -/
theorem hasMellin_betaStretchKernel {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (betaStretchKernel α μ t : ℂ)) z
      (Complex.Gamma ((α : ℂ) * z) / Complex.Gamma ((α : ℂ) * z + (μ : ℂ))) := by
  let u : ℂ := (α : ℂ) * z
  let v : ℂ := (μ : ℂ)
  have hu : 0 < u.re := by
    simp only [u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hα hz
  have hv : 0 < v.re := by simp [v, hμ]
  let F : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator
    (fun w ↦ (Complex.Gamma v)⁻¹ * (1 - (w : ℂ)) ^ (v - 1))
  have hbeta_int : IntegrableOn (fun w : ℝ ↦ (w : ℂ) ^ (u - 1) * (1 - (w : ℂ)) ^ (v - 1))
      (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)
  have hF_conv : MellinConvergent F u := by
    have hind : IntegrableOn
        ((Ioo (0 : ℝ) 1).indicator fun w : ℝ ↦
          (Complex.Gamma v)⁻¹ * ((w : ℂ) ^ (u - 1) * (1 - (w : ℂ)) ^ (v - 1)))
        (Ioi (0 : ℝ)) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
      refine (hbeta_int.const_mul _).mono_measure ?_
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    refine hind.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    by_cases hw : w ∈ Ioo (0 : ℝ) 1 <;> simp [F, hw, smul_eq_mul, mul_left_comm]
  have hF_mellin : mellin F u = Complex.Gamma u / Complex.Gamma (u + v) := by
    have h1 : mellin F u = (Complex.Gamma v)⁻¹ * Complex.betaIntegral u v := by
      have hind_eq : EqOn (fun w : ℝ ↦ (w : ℂ) ^ (u - 1) • F w)
          ((Ioo (0 : ℝ) 1).indicator fun w : ℝ ↦
            (Complex.Gamma v)⁻¹ * ((w : ℂ) ^ (u - 1) * (1 - (w : ℂ)) ^ (v - 1))) (Ioi (0 : ℝ)) :=
        fun w _ ↦ by by_cases hw : w ∈ Ioo (0 : ℝ) 1 <;> simp [F, hw, smul_eq_mul, mul_left_comm]
      rw [mellin, setIntegral_congr_fun measurableSet_Ioi hind_eq,
        setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
        integral_const_mul, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
    have hΓv : Complex.Gamma v ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hv
    have hΓuv : Complex.Gamma (u + v) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.add_re]; exact add_pos hu hv)
    have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    rw [h1]; refine (eq_div_iff hΓuv).mpr ?_
    calc
      (Complex.Gamma v)⁻¹ * Complex.betaIntegral u v * Complex.Gamma (u + v)
        = (Complex.Gamma v)⁻¹ * (Complex.Gamma (u + v) * Complex.betaIntegral u v) := by ring
      _ = (Complex.Gamma v)⁻¹ * (Complex.Gamma u * Complex.Gamma v) := by rw [← hrel]
      _ = Complex.Gamma u := by field_simp [hΓv]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have harg : z / ((α⁻¹ : ℝ) : ℂ) = u := by dsimp [u]; push_cast; rw [div_inv_eq_mul, mul_comm]
  have hGv : ((Real.Gamma μ : ℝ) : ℂ) = Complex.Gamma v := (Complex.Gamma_ofReal μ).symm
  have hpt : ∀ {t : ℝ}, t ∈ Ioi (0 : ℝ) →
      (betaStretchKernel α μ t : ℂ) = ((α⁻¹ : ℝ) : ℂ) • F (t ^ α⁻¹) := fun {t} ht ↦ by
    have ht0 : 0 < t := ht
    have hmem_iff : t ^ α⁻¹ ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨fun h ↦ ⟨ht0, ?_⟩, fun h ↦ ⟨Real.rpow_pos_of_pos ht0 _,
        Real.rpow_lt_one ht0.le h.2 (inv_pos.mpr hα)⟩⟩
      have hpow := Real.rpow_lt_one h.1.le h.2 hα
      rwa [← Real.rpow_mul ht0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
    dsimp only [F]
    by_cases ht_ioo : t ∈ Ioo (0 : ℝ) 1
    · have htα_ioo : t ^ α⁻¹ ∈ Ioo (0 : ℝ) 1 := hmem_iff.mpr ht_ioo
      have hsub_pos : 0 < 1 - t ^ α⁻¹ := sub_pos.mpr htα_ioo.2
      rw [betaStretchKernel_of_mem_Ioo hα hμ ht_ioo, indicator_of_mem htα_ioo,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow hsub_pos.le]
      push_cast; rw [hGv]; simp only [v]; ring_nf
    · rw [betaStretchKernel_of_notMem_Ioo α μ ht_ioo, indicator_of_notMem (mt hmem_iff.mp ht_ioo),
        Complex.ofReal_zero, smul_zero]
  have hconv_t : MellinConvergent (fun t : ℝ ↦ (betaStretchKernel α μ t : ℂ)) z := by
    have hcomp : MellinConvergent (fun t : ℝ ↦ F (t ^ α⁻¹)) z :=
      (MellinConvergent.comp_rpow (f := F) (inv_ne_zero hα.ne')).mpr (harg ▸ hF_conv)
    exact (hcomp.const_smul ((α⁻¹ : ℝ) : ℂ)).congr_fun
      (fun t ht ↦ by
        change (t : ℂ) ^ (z - 1) • (((α⁻¹ : ℝ) : ℂ) • F (t ^ α⁻¹)) =
          (t : ℂ) ^ (z - 1) • (betaStretchKernel α μ t : ℂ)
        rw [hpt ht]) measurableSet_Ioi
  refine ⟨hconv_t, ?_⟩
  have hm_eq : mellin (fun t : ℝ ↦ (betaStretchKernel α μ t : ℂ)) z =
      mellin (fun t : ℝ ↦ ((α⁻¹ : ℝ) : ℂ) • F (t ^ α⁻¹)) z :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      change (t : ℂ) ^ (z - 1) • (betaStretchKernel α μ t : ℂ) = _
      rw [hpt ht]
  rw [hm_eq, mellin_const_smul, mellin_comp_rpow F z α⁻¹, harg, hF_mellin,
    abs_of_pos (inv_pos.mpr hα), inv_inv, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  have hcancel : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by push_cast; exact inv_mul_cancel₀ hαc
  rw [hcancel, one_mul]

/-! ### 3. Combined Stable-Beta Mellin Convolution Kernel `Real.wrightSubordKernel` -/

/-- Combined stable-Beta Mellin convolution kernel
$\int_0^\infty q_\alpha(x / y)\,b_{\alpha, \mu}(y)\,\mathrm{d}y / y$ for $0 < \alpha < 1$,
$\mu > 0$, and $x > 0$, vanishing otherwise. -/
def wrightSubordKernel (α μ x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < μ ∧ 0 < x then
    ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y
  else 0

theorem wrightSubordKernel_def (α μ x : ℝ) :
    wrightSubordKernel α μ x = if 0 < α ∧ α < 1 ∧ 0 < μ ∧ 0 < x then
      ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y else 0 := rfl

@[simp, grind =]
theorem wrightSubordKernel_of_pos {α μ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ)
    (hx : 0 < x) : wrightSubordKernel α μ x =
      ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y := by
  simp [wrightSubordKernel, hα0, hα1, hμ, hx]

@[simp, grind =]
theorem wrightSubordKernel_of_nonpos (α μ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    wrightSubordKernel α μ x = 0 := by simp [wrightSubordKernel, not_lt.mpr hx]

/-- Nonnegativity of `Real.wrightSubordKernel` for all parameters and arguments. -/
theorem wrightSubordKernel_nonneg (α μ x : ℝ) : 0 ≤ wrightSubordKernel α μ x := by
  rw [wrightSubordKernel_def]; split_ifs with h
  · exact setIntegral_nonneg measurableSet_Ioi fun _ hy ↦
      div_nonneg (mul_nonneg (stableInvKernel_nonneg _ _) (betaStretchKernel_nonneg _ _ _))
        (le_of_lt hy)
  · exact le_rfl

/-- Borel measurability of `Real.wrightSubordKernel α μ`. -/
@[fun_prop]
theorem measurable_wrightSubordKernel (α μ : ℝ) : Measurable (wrightSubordKernel α μ) := by
  by_cases h : 0 < α ∧ α < 1 ∧ 0 < μ
  · have hjoint : Measurable (fun p : ℝ × ℝ ↦
        stableInvKernel α (p.1 / p.2) * betaStretchKernel α μ p.2 / p.2) := by fun_prop
    have hint_meas : Measurable (fun x : ℝ ↦
        ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y) :=
      hjoint.stronglyMeasurable.integral_prod_right'.measurable
    have heq : wrightSubordKernel α μ = (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
        ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y) := by
      ext x; by_cases hx : 0 < x
      · simp [wrightSubordKernel_of_pos h.1 h.2.1 h.2.2 hx, hx]
      · simp [wrightSubordKernel_of_nonpos α μ (le_of_not_gt hx), hx]
    rw [heq]; exact hint_meas.indicator measurableSet_Ioi
  · rw [show wrightSubordKernel α μ = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
      rw [wrightSubordKernel_def, ite_eq_right (by tauto)]]
    exact measurable_const

private lemma integrableOn_betaStretchKernel {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    IntegrableOn (betaStretchKernel α μ) (Ioi (0 : ℝ)) volume := by
  have hm := (hasMellin_betaStretchKernel hα hμ (z := 1) (by simp)).1
  have hon_c : IntegrableOn (fun y : ℝ ↦ (betaStretchKernel α μ y : ℂ)) (Ioi (0 : ℝ)) volume :=
    hm.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hon_c)

private lemma wrightSubord_integrand_le {α μ x₀ x y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    stableInvKernel α (x / y) * betaStretchKernel α μ y / y ≤
      (x₀ ^ (-α⁻¹) * (Real.Gamma α⁻¹ /
        (Real.pi * α * ProbabilityTheory.stableSubScale (2 * α) 1))) *
        betaStretchKernel α μ y := by
  let M : ℝ := Real.Gamma α⁻¹ / (Real.pi * α * ProbabilityTheory.stableSubScale (2 * α) 1)
  change _ ≤ (x₀ ^ (-α⁻¹) * M) * betaStretchKernel α μ y
  by_cases hy_ioo : y ∈ Ioo (0 : ℝ) 1
  · have hy0 : 0 < y := hy_ioo.1; have hx_pos : 0 < x := hx₀.trans_le hx
    rw [stableInvKernel_of_pos hα0 hα1 (div_pos hx_pos hy0)]
    have hsub_le : ProbabilityTheory.stableSubDensity (2 * α) 1 ((x / y) ^ (-α⁻¹)) ≤ M := by
      have h0 := ProbabilityTheory.stableSubDensity_le (α := 2 * α) (t := 1)
        (by linarith) (by linarith) one_pos ((x / y) ^ (-α⁻¹))
      rwa [show 2 * α / 2 = α by ring] at h0
    have hpow_xy : (x / y) ^ (-α⁻¹) / y = x ^ (-α⁻¹) * y ^ (α⁻¹ - 1) := by
      rw [Real.div_rpow hx_pos.le hy0.le, Real.rpow_neg hy0.le, div_inv_eq_mul,
        mul_div_assoc, ← Real.rpow_sub_one hy0.ne']
    have hx_le : x ^ (-α⁻¹) ≤ x₀ ^ (-α⁻¹) :=
      Real.rpow_le_rpow_of_nonpos hx₀ hx (neg_nonpos.mpr (inv_nonneg.mpr hα0.le))
    have hy_le : y ^ (α⁻¹ - 1) ≤ 1 :=
      Real.rpow_le_one hy0.le hy_ioo.2.le (sub_nonneg.mpr ((one_le_inv₀ hα0).mpr hα1.le))
    calc
      ((x / y) ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 ((x / y) ^ (-α⁻¹))) *
          betaStretchKernel α μ y / y
        = (((x / y) ^ (-α⁻¹) / y) *
            ProbabilityTheory.stableSubDensity (2 * α) 1 ((x / y) ^ (-α⁻¹))) *
            betaStretchKernel α μ y := by ring
      _ ≤ ((x₀ ^ (-α⁻¹) * 1) * M) * betaStretchKernel α μ y := by
          rw [hpow_xy]
          refine mul_le_mul_of_nonneg_right ?_ (betaStretchKernel_nonneg α μ y)
          exact mul_le_mul (mul_le_mul hx_le hy_le (Real.rpow_nonneg hy0.le _)
            (Real.rpow_nonneg hx₀.le _)) hsub_le
            (ProbabilityTheory.stableSubDensity_nonneg _ _ _) (by positivity)
      _ = (x₀ ^ (-α⁻¹) * M) * betaStretchKernel α μ y := by ring
  · rw [betaStretchKernel_of_notMem_Ioo α μ hy_ioo]; simp

/-- Strict positivity of `Real.wrightSubordKernel α μ x` for `0 < α < 1`, `0 < μ`, and `0 < x`. -/
theorem wrightSubordKernel_pos {α μ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hx : 0 < x) :
    0 < wrightSubordKernel α μ x := by
  rw [wrightSubordKernel_of_pos hα0 hα1 hμ hx]
  let g : ℝ → ℝ := fun y ↦ stableInvKernel α (x / y) * betaStretchKernel α μ y / y
  let C : ℝ := x ^ (-α⁻¹) *
    (Real.Gamma α⁻¹ / (Real.pi * α * ProbabilityTheory.stableSubScale (2 * α) 1))
  have hg_meas : Measurable g := by fun_prop
  have hg_nn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ g y := fun _ hy ↦
    div_nonneg (mul_nonneg (stableInvKernel_nonneg _ _) (betaStretchKernel_nonneg _ _ _))
      (le_of_lt hy)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_betaStretchKernel hα0 hμ).const_mul C).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (hg_nn y hy)]; exact wrightSubord_integrand_le hα0 hα1 hx le_rfl
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono hg_nn) hg_int]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Ioi (0 : ℝ) := fun y hy ↦
    ⟨ne_of_gt (div_pos (mul_pos (stableInvKernel_pos hα0 hα1 (div_pos hx hy.1))
      (betaStretchKernel_pos hα0 hμ hy)) hy.1), hy.1⟩
  have hvol : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
  exact hvol.trans_le (measure_mono hsub)

/-- Continuity of `Real.wrightSubordKernel α μ` on `(0, ∞)`. -/
theorem continuousOn_wrightSubordKernel (α μ : ℝ) :
    ContinuousOn (wrightSubordKernel α μ) (Ioi 0) := by
  by_cases h : 0 < α ∧ α < 1 ∧ 0 < μ
  · obtain ⟨hα0, hα1, hμ⟩ := h
    refine continuousOn_of_forall_continuousAt fun x₀ hx₀ ↦ ?_
    have hx₀_pos : 0 < x₀ := hx₀
    have hball : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hcongr : wrightSubordKernel α μ =ᶠ[𝓝 x₀] fun x ↦
        ∫ y in Ioi (0 : ℝ), stableInvKernel α (x / y) * betaStretchKernel α μ y / y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with x hx
      exact wrightSubordKernel_of_pos hα0 hα1 hμ hx
    refine ContinuousAt.congr ?_ hcongr.symm
    refine continuousAt_of_dominated
      (bound := fun y : ℝ ↦ ((x₀ / 2) ^ (-α⁻¹) * (Real.Gamma α⁻¹ /
        (Real.pi * α * ProbabilityTheory.stableSubScale (2 * α) 1))) *
        betaStretchKernel α μ y) ?_ ?_
      ((integrableOn_betaStretchKernel hα0 hμ).const_mul _) ?_
    · filter_upwards [hball] with x _
      exact (by fun_prop : Measurable fun y : ℝ ↦
        stableInvKernel α (x / y) * betaStretchKernel α μ y / y).aestronglyMeasurable
    · filter_upwards [hball] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (stableInvKernel_nonneg _ _)
        (betaStretchKernel_nonneg _ _ _)) (le_of_lt hy))]
      exact wrightSubord_integrand_le hα0 hα1 (half_pos hx₀_pos) hx.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hcont_q : ContinuousAt (stableInvKernel α) (x₀ / y) :=
        (continuousOn_stableInvKernel α).continuousAt (isOpen_Ioi.mem_nhds (div_pos hx₀_pos hy0))
      have hcomp : ContinuousAt (fun x : ℝ ↦ stableInvKernel α (x / y)) x₀ :=
        ContinuousAt.comp (g := stableInvKernel α) (f := fun x : ℝ ↦ x / y) hcont_q
          (continuousAt_id.div_const y)
      exact (hcomp.mul continuousAt_const).div_const y
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by
      rw [wrightSubordKernel_def, ite_eq_right (by tauto)]

/-- Identification of `(Real.wrightSubordKernel α μ x : ℂ)` with `MeasureTheory.mellinMulConv` of
`Real.stableInvKernel α` and `Real.betaStretchKernel α μ` for `0 < α < 1` and `0 < μ`. -/
theorem ofReal_wrightSubordKernel_eq_mellinMulConv {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (x : ℝ) :
    (wrightSubordKernel α μ x : ℂ) =
      MeasureTheory.mellinMulConv (fun u ↦ (stableInvKernel α u : ℂ))
        (fun u ↦ (betaStretchKernel α μ u : ℂ)) x := by
  rw [MeasureTheory.mellinMulConv_eq_integral]
  rcases lt_or_ge 0 x with hx | hx
  · have hint : (((∫ y in Ioi (0 : ℝ),
        stableInvKernel α (x / y) * betaStretchKernel α μ y / y) : ℝ) : ℂ) =
        ∫ y in Ioi (0 : ℝ),
          ((stableInvKernel α (x / y) * betaStretchKernel α μ y / y : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [wrightSubordKernel_of_pos hα0 hα1 hμ hx, hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [Complex.real_smul]; push_cast; ring
  · rw [wrightSubordKernel_of_nonpos α μ hx, Complex.ofReal_zero]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun _ hy ↦ ?_).symm
    simp [stableInvKernel_of_nonpos α (div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hy))]

/-- **Complex Mellin transform of `Real.wrightSubordKernel`** (`0 < α < 1`, `0 < μ`, `0 < z.re`). -/
theorem hasMellin_wrightSubordKernel {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ)
    {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (wrightSubordKernel α μ x : ℂ)) z
      (Complex.Gamma z / Complex.Gamma ((α : ℂ) * z + (μ : ℂ))) := by
  have hq := hasMellin_stableInvKernel hα0 hα1 hz
  have hb := hasMellin_betaStretchKernel hα0 hμ hz
  have hmul := MeasureTheory.hasMellin_mellinMulConv hq.1 hb.1
  rw [hq.2, hb.2, ← funext (ofReal_wrightSubordKernel_eq_mellinMulConv hα0 hα1 hμ)] at hmul
  have hre : 0 < ((α : ℂ) * z).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hα0 hz
  have hΓ_ne : Complex.Gamma ((α : ℂ) * z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  convert hmul using 1; field_simp [hΓ_ne]

/-- Integrability of `x ↦ x ^ δ * Real.wrightSubordKernel α μ x` on `(0, ∞)` (`-1 < δ`). -/
theorem integrableOn_rpow_mul_wrightSubordKernel {α μ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hδ : -1 < δ) :
    IntegrableOn (fun x : ℝ ↦ x ^ δ * wrightSubordKernel α μ x) (Ioi (0 : ℝ)) volume :=
  (rpow_moment_of_hasMellin_gamma_ratio
    (hasMellin_wrightSubordKernel hα0 hα1 hμ (by rw [Complex.ofReal_re]; linarith))).1

/-- **Real-power moments of `Real.wrightSubordKernel`** for `0 < α < 1`, `0 < μ`, and `-1 < δ`. -/
theorem integral_rpow_mul_wrightSubordKernel {α μ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hδ : -1 < δ) :
    (∫ x in Ioi (0 : ℝ), x ^ δ * wrightSubordKernel α μ x) =
      Real.Gamma (δ + 1) / Real.Gamma (α * (δ + 1) + μ) :=
  (rpow_moment_of_hasMellin_gamma_ratio
    (hasMellin_wrightSubordKernel hα0 hα1 hμ (by rw [Complex.ofReal_re]; linarith))).2

/-- **Unit probability normalization at `μ = 1 - α`**: for `0 < α < 1`,
`∫ x in Ioi 0, Real.wrightSubordKernel α (1 - α) x = 1`. -/
theorem integral_wrightSubordKernel_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ x in Ioi (0 : ℝ), wrightSubordKernel α (1 - α) x) = 1 := by
  have h := integral_rpow_mul_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) (δ := 0) (by norm_num)
  have hcongr : (∫ x in Ioi (0 : ℝ), wrightSubordKernel α (1 - α) x) =
      ∫ x in Ioi (0 : ℝ), x ^ (0 : ℝ) * wrightSubordKernel α (1 - α) x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, h, zero_add, mul_one, add_sub_cancel, Real.Gamma_one, div_one]

/-- Integrability of `x ↦ Real.exp (-s * x) * Real.wrightSubordKernel α μ x` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_wrightSubordKernel {α μ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * wrightSubordKernel α μ x) (Ioi (0 : ℝ)) volume :=
  (laplace_eq_mittagLeffler_of_hasMellin hα0 (wrightSubordKernel_nonneg α μ) hs
    fun _ hz ↦ hasMellin_wrightSubordKernel hα0 hα1 hμ hz).1

/-- **Unilateral Laplace transform of `Real.wrightSubordKernel`** for `0 < α < 1`, `0 < μ`, and
`0 ≤ s`. -/
theorem integral_exp_neg_mul_wrightSubordKernel {α μ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hs : 0 ≤ s) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * wrightSubordKernel α μ x) =
      Real.mittagLeffler α (α + μ) (-s) :=
  (laplace_eq_mittagLeffler_of_hasMellin hα0 (wrightSubordKernel_nonneg α μ) hs
    fun _ hz ↦ hasMellin_wrightSubordKernel hα0 hα1 hμ hz).2

/-! ### 4. Schneider's Complete Monotonicity Theorem -/

private lemma isCompletelyMonotoneOnIoi_mittagLeffler_neg_aux {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    IsCompletelyMonotoneOnIoi (fun s : ℝ ↦ Real.mittagLeffler α β (-s)) := by
  rcases hα1.lt_or_eq with hα_lt | rfl
  · rcases hαβ.lt_or_eq with hβ_gt | rfl
    · have hμ : 0 < β - α := sub_pos.mpr hβ_gt
      refine isCompletelyMonotoneOnIoi_of_laplace_nonneg (measurable_wrightSubordKernel α (β - α))
        (wrightSubordKernel_nonneg α (β - α))
        ((integrableOn_rpow_mul_wrightSubordKernel hα0 hα_lt hμ (δ := 0) (by norm_num)).congr_fun
          (fun _ _ ↦ by simp) measurableSet_Ioi) fun s hs ↦ ?_
      rw [integral_exp_neg_mul_wrightSubordKernel hα0 hα_lt hμ hs.le, add_sub_cancel]
    · have hq_int0 := (rpow_moment_of_hasMellin_gamma_ratio (K := stableInvKernel α)
        (α := α) (μ := 0) (δ := 0)
        (by simpa using hasMellin_stableInvKernel hα0 hα_lt (z := 1) (by simp))).1
      refine isCompletelyMonotoneOnIoi_of_laplace_nonneg (measurable_stableInvKernel α)
        (stableInvKernel_nonneg α)
        (hq_int0.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi) fun s hs ↦ ?_
      exact (integral_exp_neg_mul_stableInvKernel hα0 hα_lt hs.le).symm
  · rcases hαβ.lt_or_eq with hβ_gt | rfl
    · have hμ : 0 < β - 1 := sub_pos.mpr hβ_gt
      have hlap := fun s (hs : 0 ≤ s) ↦ (laplace_eq_mittagLeffler_of_hasMellin
        (K := betaStretchKernel 1 (β - 1)) (α := 1) (μ := β - 1) one_pos
        (betaStretchKernel_nonneg 1 (β - 1)) hs
        fun z hz ↦ by simpa using hasMellin_betaStretchKernel one_pos hμ hz).2
      refine isCompletelyMonotoneOnIoi_of_laplace_nonneg (measurable_betaStretchKernel 1 (β - 1))
        (betaStretchKernel_nonneg 1 (β - 1)) (integrableOn_betaStretchKernel one_pos hμ)
        fun s hs ↦ ?_
      rw [hlap s hs.le, add_sub_cancel]
    · have hcm :=
        (TauCeti.isCompletelyMonotone_exp_neg_mul (x := 1) zero_le_one).isCompletelyMonotoneOnIoi
      exact hcm.congr fun s _ ↦ by simp [Real.mittagLeffler_one_one]

/-- **Schneider's complete monotonicity theorem on `(0, ∞)`** (`0 < α ≤ 1`, `α ≤ β`). -/
theorem completelyMonotoneOn_mittagLeffler_neg {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    CompletelyMonotoneOn (fun s : ℝ ↦ Real.mittagLeffler α β (-s)) (Ioi 0) :=
  TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mp
    (isCompletelyMonotoneOnIoi_mittagLeffler_neg_aux hα0 hα1 hαβ)

/-- **Schneider's complete monotonicity theorem on `[0, ∞)`** (`0 < α ≤ 1`, `α ≤ β`). -/
theorem isCompletelyMonotone_mittagLeffler_neg {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    IsCompletelyMonotone (fun s : ℝ ↦ Real.mittagLeffler α β (-s)) := by
  let f : ℝ → ℝ := fun s ↦ Real.mittagLeffler α β (-s)
  have hf_smooth : ContDiff ℝ ∞ f := (Real.contDiff_mittagLeffler hα0 β).comp contDiff_neg
  have hcm_ioi := isCompletelyMonotoneOnIoi_mittagLeffler_neg_aux hα0 hα1 hαβ
  rw [TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn]
  refine CompletelyMonotoneOn.of_contDiff hf_smooth fun n s hs ↦ ?_
  rcases (mem_Ici.mp hs).lt_or_eq with hs_pos | rfl
  · exact hcm_ioi.neg_one_pow_mul_iteratedDeriv_nonneg n hs_pos
  · have hcont_deriv : Continuous (fun u : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f u) :=
      continuous_const.mul (hf_smooth.continuous_iteratedDeriv n (by exact_mod_cast le_top))
    exact ge_of_tendsto ((hcont_deriv.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun _ ↦
        hcm_ioi.neg_one_pow_mul_iteratedDeriv_nonneg n (by positivity))

/-- Nonnegativity `0 ≤ Real.mittagLeffler α β (-s)` for `0 < α ≤ 1`, `α ≤ β`, and `0 ≤ s`. -/
theorem mittagLeffler_neg_nonneg_of_le {α β s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) (hs : 0 ≤ s) :
    0 ≤ Real.mittagLeffler α β (-s) :=
  (isCompletelyMonotone_mittagLeffler_neg hα0 hα1 hαβ).nonneg hs

/-- Concrete positive witness: `s ↦ Real.mittagLeffler (1 / 2) 1 (-s)` is completely monotone on
`(0, ∞)`. -/
theorem completelyMonotoneOn_mittagLeffler_half_one_neg :
    CompletelyMonotoneOn (fun s : ℝ ↦ Real.mittagLeffler (1 / 2) 1 (-s)) (Ioi 0) :=
  completelyMonotoneOn_mittagLeffler_neg (by norm_num) (by norm_num) (by norm_num)

/-- Concrete sharpness counterexample: `s ↦ Real.mittagLeffler 2 1 (-s)` is not completely
monotone on `(0, ∞)` since `E_{2, 1}(-π²) = cos π = -1 < 0`. -/
theorem not_completelyMonotoneOn_mittagLeffler_two_one_neg :
    ¬ CompletelyMonotoneOn (fun s : ℝ ↦ Real.mittagLeffler 2 1 (-s)) (Ioi 0) := by
  intro hcm
  have hnn := (TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mpr hcm).nonneg
    (sq_pos_of_pos Real.pi_pos)
  rw [Real.mittagLeffler_two_one_neg_sq Real.pi, Real.cos_pi] at hnn
  linarith

end Real
