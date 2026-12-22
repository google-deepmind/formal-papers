module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Rényi Moments Accountant, Adaptive Composition, and Euclidean Gaussian Rényi Divergence

This module develops Rényi differential privacy (RDP) and the moments accountant on general
measurable spaces together with isotropic Euclidean Gaussian measures and their closed-form Rényi
divergences:

1. **Privacy loss log-MGF (`privacyLogMGF`), adaptive composition, and RDP-to-DP conversion**:
   definition $\lambda D_{\lambda + 1}(\mu \Vert \nu)$, data processing, Markov-kernel composition,
   product additivity, Hellinger-integral reconstruction, general adaptive `compProd` composition
   (`hellingerIntegral_compProd_le_mul`, `renyiDiv_compProd_le_add_ennreal`,
   `privacyLogMGF_compProd_le`), $T$-step transcript composition
   (`privacyLogMGF_iterTranscriptMeasure_le`, `privacyLogMGF_iterCompProd_le`), and eventwise and
   symmetric conversion to $(\varepsilon, \delta)$-indistinguishability
   (`measureReal_le_exp_mul_add_of_hellingerIntegral_le_exp`,
   `measureReal_le_exp_mul_add_of_privacyLogMGF_le`, `measureReal_le_exp_add_div_of_renyiDiv_le`,
   `isApproxIndistinguishable_of_privacyLogMGF_le`).
2. **Isotropic Euclidean Gaussian measures and closed-form Rényi divergence**:
   coordinatewise product-measure bridge, second moment, translation and reflection equivariance,
   mutual absolute continuity, exact closed-form Hellinger integrals and Rényi divergences for
   equal-variance scalar and isotropic `ProbabilityTheory.multivariateGaussian` laws
   `multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` on `EuclideanSpace ℝ ι`, and an
   $\ell_2$-sensitivity Gaussian mechanism differential-privacy theorem
   (`isDifferentiallyPrivate_multivariateGaussianMechanism`).

## Main declarations

- `InformationTheory.privacyLogMGF`, `InformationTheory.privacyLogMGF_def`,
  `InformationTheory.privacyLogMGF_self`, `InformationTheory.privacyLogMGF_map_le`,
  `InformationTheory.privacyLogMGF_comp_right_le`, `InformationTheory.privacyLogMGF_prod`,
  `InformationTheory.exp_privacyLogMGF_eq_hellingerIntegral`,
  `InformationTheory.privacyLogMGF_eq_log_hellingerIntegral`,
  `InformationTheory.privacyLogMGF_le_ofReal_iff_hellingerIntegral_le`.
- `InformationTheory.hellingerIntegral_compProd_le_mul`,
  `InformationTheory.renyiDiv_compProd_le_add_ennreal`,
  `InformationTheory.privacyLogMGF_compProd_le`,
  `InformationTheory.privacyLogMGF_comp_le`, `InformationTheory.TranscriptSpace`,
  `InformationTheory.iterTranscriptMeasure`,
  `InformationTheory.privacyLogMGF_iterTranscriptMeasure_le`,
  `InformationTheory.privacyLogMGF_iterCompProd_le`,
  `InformationTheory.measureReal_le_exp_mul_add_of_hellingerIntegral_le_exp`,
  `InformationTheory.measureReal_le_exp_mul_add_of_privacyLogMGF_le`,
  `InformationTheory.measureReal_le_exp_add_div_of_renyiDiv_le`,
  `InformationTheory.isApproxIndistinguishable_of_privacyLogMGF_le`.
- `InformationTheory.multivariateGaussian_smul_one_eq_map_pi`,
  `InformationTheory.multivariateGaussian_smul_one_map_ofLp`,
  `InformationTheory.integral_norm_sq_sub_multivariateGaussian_smul_one`,
  `InformationTheory.integral_norm_sq_multivariateGaussian_zero_smul_one`,
  `InformationTheory.multivariateGaussian_smul_one_map_add_const`,
  `InformationTheory.multivariateGaussian_smul_one_map_const_sub`,
  `InformationTheory.multivariateGaussian_smul_one_absolutelyContinuous`.
- `InformationTheory.hellingerIntegral_gaussianReal_same_var`,
  `InformationTheory.renyiDiv_multivariateGaussian_var_smul_one`,
  `InformationTheory.hellingerIntegral_multivariateGaussian_smul_one`,
  `InformationTheory.privacyLogMGF_multivariateGaussian_smul_one`,
  `InformationTheory.isDifferentiallyPrivate_multivariateGaussianMechanism`.

## References

* Qiang Li, Michal Yemini, Hoi-To Wai, *Clipped SGD Algorithms for Performative Prediction:
  Tight Bounds for Clipping Bias and Remedies*, arXiv:2404.10995 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Privacy loss log-MGF, adaptive composition, and RDP-to-DP conversion -/

section PrivacyLogMGF

section BasicAPI

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **privacy loss log-moment generating function** $\lambda \, D_{\lambda + 1}(\mu \Vert \nu)$
of order $\lambda \in \mathbb{R}$ between measures $\mu$ and $\nu$ in $[0, \infty]$. -/
@[expose] noncomputable def privacyLogMGF (lam : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal lam * renyiDiv (ENNReal.ofReal (lam + 1)) μ ν

/-- Unfolding formula for `InformationTheory.privacyLogMGF`. -/
lemma privacyLogMGF_def (lam : ℝ) (μ ν : Measure X) :
    privacyLogMGF lam μ ν = ENNReal.ofReal lam * renyiDiv (ENNReal.ofReal (lam + 1)) μ ν := by
  rfl

/-- The privacy loss log-MGF from any probability measure $\mu$ to itself vanishes. -/
@[simp, grind =]
theorem privacyLogMGF_self (lam : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    privacyLogMGF lam μ μ = 0 := by
  rw [privacyLogMGF_def, renyiDiv_self, mul_zero]

/-- Data processing inequality for `InformationTheory.privacyLogMGF` under measurable maps. -/
theorem privacyLogMGF_map_le (lam : ℝ) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → Y} (hf : Measurable f) :
    privacyLogMGF lam (μ.map f) (ν.map f) ≤ privacyLogMGF lam μ ν := by
  rw [privacyLogMGF_def, privacyLogMGF_def]
  exact mul_le_mul_right (renyiDiv_map_le _ hf) _

/-- Data processing inequality for `InformationTheory.privacyLogMGF` under Markov kernels. -/
theorem privacyLogMGF_comp_right_le (lam : ℝ) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ : Kernel X Y) [IsMarkovKernel κ] :
    privacyLogMGF lam (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ privacyLogMGF lam μ ν := by
  rw [privacyLogMGF_def, privacyLogMGF_def]
  exact mul_le_mul_right (renyiDiv_comp_right_le _ κ) _

/-- Product additivity of `InformationTheory.privacyLogMGF` for independent product measures. -/
theorem privacyLogMGF_prod (lam : ℝ) {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    privacyLogMGF lam (μ₁.prod μ₂) (ν₁.prod ν₂) =
      privacyLogMGF lam μ₁ ν₁ + privacyLogMGF lam μ₂ ν₂ := by
  rw [privacyLogMGF_def, privacyLogMGF_def, privacyLogMGF_def, renyiDiv_prod, mul_add]

/-- Exponential reconstruction of the Hellinger integral of order $\lambda + 1$ from
`InformationTheory.privacyLogMGF` for $\lambda > 0$. -/
theorem exp_privacyLogMGF_eq_hellingerIntegral {lam : ℝ} (hlam : 0 < lam) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    EReal.exp (privacyLogMGF lam μ ν : EReal) = hellingerIntegral (lam + 1) μ ν := by
  have h1 : 1 < lam + 1 := lt_add_of_pos_left 1 hlam
  have hpos : 0 < lam + 1 := zero_lt_one.trans h1
  let α : ℝ≥0∞ := ENNReal.ofReal (lam + 1)
  have hα₀ : α ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hα₁ : α ≠ 1 := fun h ↦ h1.ne' (by simpa [α, hpos.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) hα₀ hα₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hpos.le, add_sub_cancel_right] at hexp
  rwa [privacyLogMGF_def, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hlam.le]

/-- Logarithmic expression of `InformationTheory.privacyLogMGF` for $\lambda > 0$ via the Hellinger
integral of order $\lambda + 1$. -/
theorem privacyLogMGF_eq_log_hellingerIntegral {lam : ℝ} (hlam : 0 < lam) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    privacyLogMGF lam μ ν = (ENNReal.log (hellingerIntegral (lam + 1) μ ν)).toENNReal := by
  rw [← exp_privacyLogMGF_eq_hellingerIntegral hlam, EReal.log_exp, EReal.toENNReal_coe]

/-- Equivalence between a real upper bound on `InformationTheory.privacyLogMGF` and an exponential
upper bound on the corresponding Hellinger integral of order $\lambda + 1$ ($\lambda > 0$,
$B \ge 0$). -/
theorem privacyLogMGF_le_ofReal_iff_hellingerIntegral_le {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    privacyLogMGF lam μ ν ≤ ENNReal.ofReal B ↔
      hellingerIntegral (lam + 1) μ ν ≤ ENNReal.ofReal (Real.exp B) := by
  rw [← exp_privacyLogMGF_eq_hellingerIntegral hlam]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left hB, EReal.exp_coe]
  · have hlog := ENNReal.log_monotone h
    rw [EReal.log_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos B), Real.log_exp] at hlog
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hlog

end BasicAPI

section AdaptiveComposition

/-- **Supercritical Hellinger integral adaptive composition**: for probability measures $\mu_1,
\nu_1$ on $X$, Markov kernels $\kappa_1, \kappa_2 : X \rightsquigarrow Y$, and $r > 1$, if
$H_r(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all $x \in X$, then
$H_r(\mu_1 \otimes \kappa_1 \Vert \nu_1 \otimes \kappa_2) \le C \, H_r(\mu_1 \Vert \nu_1)$. -/
theorem hellingerIntegral_compProd_le_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {r : ℝ} (hr₁ : 1 < r) {C : ℝ≥0∞}
    (hκ : ∀ x, hellingerIntegral r (κ₁ x) (κ₂ x) ≤ C) :
    hellingerIntegral r (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤ C * hellingerIntegral r μ₁ ν₁ := by
  have hHμ_pos : 0 < hellingerIntegral r μ₁ ν₁ :=
    zero_lt_one.trans_le (one_le_hellingerIntegral hr₁)
  by_cases hC : C = ∞
  · rw [hC, ENNReal.top_mul hHμ_pos.ne']; exact le_top
  by_cases hHμ_top : hellingerIntegral r μ₁ ν₁ = ∞
  · have hne : (Set.univ : Set X).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 : μ₁ Set.univ = 1 := measure_univ
      rw [h, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨x₀, _⟩ := hne
    have hC_pos : 0 < C :=
      (zero_lt_one.trans_le (one_le_hellingerIntegral (μ := κ₁ x₀) (ν := κ₂ x₀) hr₁)).trans_le
        (hκ x₀)
    rw [hHμ_top, ENNReal.mul_top hC_pos.ne']; exact le_top
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr₁
  have hμν : μ₁ ≪ ν₁ := by
    by_contra hnot
    exact hHμ_top (hellingerIntegral_of_one_lt_of_not_ac hr₁ hnot)
  have hκη : ∀ x, κ₁ x ≪ κ₂ x := fun x ↦ by
    by_contra hnot
    exact hC (top_unique ((hellingerIntegral_of_one_lt_of_not_ac hr₁ hnot) ▸ hκ x))
  set P := μ₁ ⊗ₘ κ₁; set Q := ν₁ ⊗ₘ κ₂
  have _ : IsProbabilityMeasure P := inferInstance
  have _ : IsProbabilityMeasure Q := inferInstance
  have _ : SFinite P := inferInstance; have _ : SigmaFinite Q := inferInstance
  have _ : P.HaveLebesgueDecomposition Q := Measure.haveLebesgueDecomposition_of_sigmaFinite P Q
  have _ : SFinite μ₁ := inferInstance; have _ : SigmaFinite ν₁ := inferInstance
  have _ : μ₁.HaveLebesgueDecomposition ν₁ := Measure.haveLebesgueDecomposition_of_sigmaFinite μ₁ ν₁
  have hPQ : P ≪ Q := hμν.compProd (ae_of_all μ₁ hκη)
  let f : X × Y → ℝ≥0∞ := P.rnDeriv Q
  let fn : ℕ → X × Y → ℝ≥0∞ := fun n p ↦ min (f p) (n : ℝ≥0∞)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) :=
    fun n ↦ (Measure.measurable_rnDeriv P Q).min measurable_const
  have hIn_bound : ∀ n : ℕ, ∫⁻ p, fn n p ^ r ∂Q ≤ C * hellingerIntegral r μ₁ ν₁ := fun n ↦ by
    set In : ℝ≥0∞ := ∫⁻ p, fn n p ^ r ∂Q
    have hIn_top : In ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hr₀.le (ENNReal.natCast_ne_top n)).ne
      ((lintegral_mono fun p ↦ ENNReal.rpow_le_rpow (min_le_right _ _) hr₀.le).trans_eq (by simp))
    let gn : X × Y → ℝ≥0∞ := fun p ↦ fn n p ^ (r - 1)
    have hgn_meas : Measurable gn := (hfn_meas n).pow_const (r - 1)
    have h1 : In ≤ ∫⁻ p, gn p ∂P := by
      rw [← lintegral_rnDeriv_mul hPQ hgn_meas.aemeasurable]
      refine lintegral_mono fun p ↦ ?_
      rcases eq_or_ne (fn n p) 0 with hp0 | hp0
      · simp [gn, hp0, ENNReal.zero_rpow_of_pos hr₀, ENNReal.zero_rpow_of_pos hr1_pos]
      · have hp_top : fn n p ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
        calc
          fn n p ^ r = fn n p ^ ((r - 1) + 1) := by ring_nf
          _ = gn p * fn n p := by rw [ENNReal.rpow_add _ _ hp0 hp_top, ENNReal.rpow_one]
          _ ≤ f p * gn p := by rw [mul_comm]; exact mul_le_mul_left (min_le_left _ _) _
    have h2 : ∫⁻ p, gn p ∂P = ∫⁻ x, ∫⁻ y, gn (x, y) ∂(κ₁ x) ∂μ₁ :=
      Measure.lintegral_compProd hgn_meas
    have hfiber : ∀ x : X, ∫⁻ y, gn (x, y) ∂(κ₁ x) ≤
        C ^ r⁻¹ * (∫⁻ y, fn n (x, y) ^ r ∂(κ₂ x)) ^ (1 - r⁻¹) := fun x ↦ by
      have _ : SFinite (κ₁ x) := inferInstance; have _ : SigmaFinite (κ₂ x) := inferInstance
      have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite (κ₁ x) (κ₂ x)
      have hmeas_gnx : Measurable fun y ↦ gn (x, y) := hgn_meas.comp measurable_prodMk_left
      rw [← lintegral_rnDeriv_mul (hκη x) hmeas_gnx.aemeasurable]
      have hrw : (fun y ↦ (κ₁ x).rnDeriv (κ₂ x) y * gn (x, y)) =
          fun y ↦ ((κ₁ x).rnDeriv (κ₂ x) y ^ r) ^ r⁻¹ * (fn n (x, y) ^ r) ^ (1 - r⁻¹) := by
        ext y; dsimp only [gn]
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr₀.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul]
        congr 2; field_simp [hr₀.ne']
      rw [hrw]
      have hH := ENNReal.lintegral_mul_norm_pow_le (μ := κ₂ x)
        (f := fun y ↦ (κ₁ x).rnDeriv (κ₂ x) y ^ r) (g := fun y ↦ fn n (x, y) ^ r)
        ((Measure.measurable_rnDeriv (κ₁ x) (κ₂ x)).pow_const r).aemeasurable
        (((hfn_meas n).comp (measurable_prodMk_left (x := x))).pow_const r).aemeasurable
        (inv_nonneg.2 hr₀.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hr₁.le)) (add_sub_cancel r⁻¹ 1)
      refine hH.trans ?_
      gcongr
      rw [← hellingerIntegral_of_one_lt_of_ac hr₁ (hκη x)]
      exact hκ x
    let ψ : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, fn n (x, y) ^ r ∂(κ₂ x)
    have hψ_meas : Measurable ψ := ((hfn_meas n).pow_const r).lintegral_kernel_prod_right
    have h3 : ∫⁻ x, C ^ r⁻¹ * ψ x ^ (1 - r⁻¹) ∂μ₁ ≤
        C ^ r⁻¹ * (hellingerIntegral r μ₁ ν₁ ^ r⁻¹ * In ^ (1 - r⁻¹)) := by
      rw [lintegral_const_mul _ (hψ_meas.pow_const (1 - r⁻¹)),
        ← lintegral_rnDeriv_mul hμν (hψ_meas.pow_const (1 - r⁻¹)).aemeasurable]
      gcongr
      have hrw : (fun x ↦ μ₁.rnDeriv ν₁ x * ψ x ^ (1 - r⁻¹)) =
          fun x ↦ (μ₁.rnDeriv ν₁ x ^ r) ^ r⁻¹ * ψ x ^ (1 - r⁻¹) := by
        ext x; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr₀.ne', ENNReal.rpow_one]
      rw [hrw]
      have hH := ENNReal.lintegral_mul_norm_pow_le (μ := ν₁)
        (f := fun x ↦ μ₁.rnDeriv ν₁ x ^ r) (g := ψ)
        (((Measure.measurable_rnDeriv μ₁ ν₁).pow_const r).aemeasurable) hψ_meas.aemeasurable
        (inv_nonneg.2 hr₀.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hr₁.le)) (add_sub_cancel r⁻¹ 1)
      refine hH.trans_eq ?_
      rw [← hellingerIntegral_of_one_lt_of_ac hr₁ hμν,
        show ∫⁻ x, ψ x ∂ν₁ = In from (Measure.lintegral_compProd ((hfn_meas n).pow_const r)).symm]
    have h4 : In ≤ (C * hellingerIntegral r μ₁ ν₁) ^ r⁻¹ * In ^ (1 - r⁻¹) := by
      calc
        In ≤ ∫⁻ x, C ^ r⁻¹ * ψ x ^ (1 - r⁻¹) ∂μ₁ :=
          h1.trans (h2.symm ▸ lintegral_mono hfiber)
        _ ≤ C ^ r⁻¹ * (hellingerIntegral r μ₁ ν₁ ^ r⁻¹ * In ^ (1 - r⁻¹)) := h3
        _ = (C * hellingerIntegral r μ₁ ν₁) ^ r⁻¹ * In ^ (1 - r⁻¹) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr₀.le)]; ring
    rcases eq_or_ne In 0 with hIn0 | hIn0
    · rw [hIn0]; exact zero_le
    · have h4' : In ^ r⁻¹ * In ^ (1 - r⁻¹) ≤
          (C * hellingerIntegral r μ₁ ν₁) ^ r⁻¹ * In ^ (1 - r⁻¹) := by
        rwa [← ENNReal.rpow_add _ _ hIn0 hIn_top, add_sub_cancel, ENNReal.rpow_one]
      have h5 := (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hIn0) hIn_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hr₁.le)) hIn_top)).1 h4'
      have h6 := ENNReal.rpow_le_rpow h5 hr₀.le
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr₀.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at h6
  have hmono : Monotone fun n p ↦ fn n p ^ r := fun m n hmn p ↦
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hmn)) hr₀.le
  have hsup : (fun p ↦ ⨆ n : ℕ, fn n p ^ r) = fun p ↦ f p ^ r := by
    ext p; refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hr₀.le) ?_
    rcases eq_or_ne (f p) ∞ with hp_top | hp_top
    · rw [hp_top, ENNReal.top_rpow_of_pos hr₀]
      refine le_of_eq_of_le ENNReal.iSup_natCast.symm (iSup_le fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
        exact ((ENNReal.rpow_le_rpow_of_exponent_le hn1 hr₁.le).trans' (by simp)).trans
          (le_iSup_of_le n (by simp [fn, hp_top]))
    · obtain ⟨n, hn⟩ := exists_nat_ge (f p).toReal
      have hfn_eq : fn n p = f p := min_eq_left <| by
        rw [← ENNReal.ofReal_toReal hp_top]
        exact (ENNReal.ofReal_le_ofReal hn).trans_eq (ENNReal.ofReal_natCast n)
      exact le_iSup_of_le n (by simp [fn, hfn_eq])
  rw [hellingerIntegral_of_one_lt_of_ac hr₁ hPQ, ← hsup,
    lintegral_iSup (fun n ↦ (hfn_meas n).pow_const r) hmono]
  exact iSup_le hIn_bound

/-- **General adaptive sequential composition of Rényi divergence**: for probability measures
$\mu_1, \nu_1$ on $X$, Markov kernels $\kappa_1, \kappa_2 : X \rightsquigarrow Y$, and finite
order $\alpha \in (1, \infty)$, if $D_\alpha(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all
$x \in X$, then $D_\alpha(\mu_1 \otimes \kappa_1 \Vert \nu_1 \otimes \kappa_2) \le
D_\alpha(\mu_1 \Vert \nu_1) + C$. -/
theorem renyiDiv_compProd_le_add_ennreal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α C : ℝ≥0∞} (hα₁ : 1 < α) (hαtop : α ≠ ∞)
    (hκ : ∀ x, renyiDiv α (κ₁ x) (κ₂ x) ≤ C) :
    renyiDiv α (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤ renyiDiv α μ₁ ν₁ + C := by
  by_cases hC : C = ∞; · rw [hC, add_top]; exact le_top
  by_cases hμ₁ : renyiDiv α μ₁ ν₁ = ∞; · rw [hμ₁, top_add]; exact le_top
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα₁).ne'
  have hr₁ : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hα₁
  set r : ℝ := α.toReal
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr₁
  set HC : ℝ≥0∞ := EReal.exp (((r - 1 : ℝ) : EReal) * (C : EReal))
  have hHκ : ∀ x, hellingerIntegral r (κ₁ x) (κ₂ x) ≤ HC := fun x ↦ by
    rw [← exp_mul_renyiDiv (μ := κ₁ x) (ν := κ₂ x) hα₀ hα₁.ne' hαtop]
    exact EReal.exp_monotone (mul_le_mul_of_nonneg_left
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hκ x)) (EReal.coe_nonneg.2 hr1_pos.le))
  have hHμ_eq : EReal.exp (((r - 1 : ℝ) : EReal) * (renyiDiv α μ₁ ν₁ : EReal)) =
      hellingerIntegral r μ₁ ν₁ := exp_mul_renyiDiv hα₀ hα₁.ne' hαtop
  have hH_PQ : hellingerIntegral r (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤ hellingerIntegral r μ₁ ν₁ * HC :=
    (hellingerIntegral_compProd_le_mul hr₁ hHκ).trans_eq (mul_comm _ _)
  have hH_exp : hellingerIntegral r (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤
      EReal.exp (((r - 1 : ℝ) : EReal) * ((renyiDiv α μ₁ ν₁ + C : ℝ≥0∞) : EReal)) := by
    refine hH_PQ.trans_eq ?_
    rw [← hHμ_eq, ← EReal.exp_add, EReal.coe_ennreal_add,
      EReal.left_distrib_of_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _)]
  have hlog_le : (((r - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (hellingerIntegral r (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂)) ≤
      ((renyiDiv α μ₁ ν₁ + C : ℝ≥0∞) : EReal) := by
    have hlog := ENNReal.log_monotone hH_exp
    rw [EReal.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (inv_pos.2 hr1_pos).le)).trans_eq ?_
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr1_pos.ne', EReal.coe_one, one_mul]
  rw [renyiDiv_of_ne hα₀ hα₁.ne' hαtop]
  simpa [← EReal.coe_ennreal_add] using EReal.toENNReal_le_toENNReal hlog_le

/-- **Adaptive sequential composition for `privacyLogMGF`**: for $\lambda > 0$, probability
measures $\mu_1, \nu_1$ on $X$, and Markov kernels $\kappa_1, \kappa_2 : X \rightsquigarrow Y$, if
`privacyLogMGF lam (κ₁ x) (κ₂ x) ≤ C` for all $x \in X$, then
`privacyLogMGF lam (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤ privacyLogMGF lam μ₁ ν₁ + C`. -/
theorem privacyLogMGF_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {lam : ℝ} (hlam : 0 < lam) {C : ℝ≥0∞}
    (hκ : ∀ x, privacyLogMGF lam (κ₁ x) (κ₂ x) ≤ C) :
    privacyLogMGF lam (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) ≤ privacyLogMGF lam μ₁ ν₁ + C := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  let α : ℝ≥0∞ := ENNReal.ofReal (lam + 1)
  have hα₁ : 1 < α := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hκ' : ∀ x, renyiDiv α (κ₁ x) (κ₂ x) ≤ (ENNReal.ofReal lam)⁻¹ * C := fun x ↦ by
    have hx := hκ x
    rw [privacyLogMGF_def] at hx
    calc
      renyiDiv α (κ₁ x) (κ₂ x)
          = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * renyiDiv α (κ₁ x) (κ₂ x)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hlam0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal lam)⁻¹ * C := mul_le_mul_right hx _
  have hren := renyiDiv_compProd_le_add_ennreal (μ₁ := μ₁) (ν₁ := ν₁) (κ₁ := κ₁) (κ₂ := κ₂)
    hα₁ ENNReal.ofReal_ne_top hκ'
  calc
    privacyLogMGF lam (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂)
        = ENNReal.ofReal lam * renyiDiv α (μ₁ ⊗ₘ κ₁) (ν₁ ⊗ₘ κ₂) := privacyLogMGF_def _ _ _
    _ ≤ ENNReal.ofReal lam * (renyiDiv α μ₁ ν₁ + (ENNReal.ofReal lam)⁻¹ * C) :=
        mul_le_mul_right hren _
    _ = privacyLogMGF lam μ₁ ν₁ + C := by
        rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hlam0 ENNReal.ofReal_ne_top, one_mul,
          ← privacyLogMGF_def]

/-- Adaptive sequential composition for Markov-kernel pushforwards (`κ ∘ₘ μ`). -/
theorem privacyLogMGF_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {lam : ℝ} (hlam : 0 < lam) {C : ℝ≥0∞}
    (hκ : ∀ x, privacyLogMGF lam (κ₁ x) (κ₂ x) ≤ C) :
    privacyLogMGF lam (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ ν₁) ≤ privacyLogMGF lam μ₁ ν₁ + C := by
  rw [← Measure.snd_compProd μ₁ κ₁, ← Measure.snd_compProd ν₁ κ₂, Measure.snd, Measure.snd]
  exact (privacyLogMGF_map_le lam measurable_snd).trans (privacyLogMGF_compProd_le hlam hκ)

section Transcript

universe u

/-- $t$-step interaction transcript space `X₀ × Y 0 × ... × Y (t - 1)`. -/
@[expose] def TranscriptSpace (X₀ : Type u) (Y : ℕ → Type u) : ℕ → Type u
  | 0 => X₀
  | t + 1 => TranscriptSpace X₀ Y t × Y t

/-- Product measurable-space structure on `TranscriptSpace X₀ Y t`. -/
instance instMeasurableSpaceTranscriptSpace {X₀ : Type u} [mX₀ : MeasurableSpace X₀]
    {Y : ℕ → Type u} [mY : ∀ t, MeasurableSpace (Y t)] :
    ∀ t : ℕ, MeasurableSpace (TranscriptSpace X₀ Y t)
  | 0 => mX₀
  | t + 1 =>
    @Prod.instMeasurableSpace _ _ (instMeasurableSpaceTranscriptSpace t) (mY t)

/-- Inductive $t$-step joint transcript law generated from initial measure $\mu_0$ and adaptive
history-dependent transition kernels $\kappa_t$ into $Y_t$. -/
noncomputable def iterTranscriptMeasure {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    (μ₀ : Measure X₀) (κ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)) :
    ∀ t : ℕ, Measure (TranscriptSpace X₀ Y t)
  | 0 => μ₀
  | t + 1 => iterTranscriptMeasure μ₀ κ t ⊗ₘ κ t

/-- Base evaluation of `iterTranscriptMeasure` at step $0$. -/
@[simp, grind =]
theorem iterTranscriptMeasure_zero {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    (μ₀ : Measure X₀) (κ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)) :
    iterTranscriptMeasure μ₀ κ 0 = μ₀ := by rfl

/-- Recursive step evaluation of `iterTranscriptMeasure` at step $t + 1$. -/
@[simp, grind =]
theorem iterTranscriptMeasure_succ {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    (μ₀ : Measure X₀) (κ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)) (t : ℕ) :
    iterTranscriptMeasure μ₀ κ (t + 1) = iterTranscriptMeasure μ₀ κ t ⊗ₘ κ t := by rfl

/-- Each $t$-step transcript law of a probability initial measure under Markov kernels is a
probability measure. -/
instance instIsProbabilityMeasureIterTranscriptMeasure {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
    (κ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)) [∀ t, IsMarkovKernel (κ t)]
    (t : ℕ) : IsProbabilityMeasure (iterTranscriptMeasure μ₀ κ t) := by
  induction t with
  | zero => exact ⟨by rw [iterTranscriptMeasure_zero]; exact measure_univ⟩
  | succ t ih =>
    have _ : IsProbabilityMeasure (iterTranscriptMeasure μ₀ κ t) := ih
    refine ⟨?_⟩
    rw [iterTranscriptMeasure_succ]
    change (iterTranscriptMeasure μ₀ κ t ⊗ₘ κ t) Set.univ = 1
    rw [Measure.compProd_apply_univ, ih.measure_univ]

/-- **Inhomogeneous $T$-step adaptive composition for `privacyLogMGF`**: if step $t < T$ satisfies
`privacyLogMGF lam (κ₁ t s) (κ₂ t s) ≤ C t` uniformly over histories $s$, then the $T$-step
transcript laws satisfy
`privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ T) (iterTranscriptMeasure ν₀ κ₂ T) ≤
privacyLogMGF lam μ₀ ν₀ + ∑ t ∈ Finset.range T, C t`. -/
theorem privacyLogMGF_iterTranscriptMeasure_le {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    {μ₀ ν₀ : Measure X₀} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    {κ₁ κ₂ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)}
    [∀ t, IsMarkovKernel (κ₁ t)] [∀ t, IsMarkovKernel (κ₂ t)]
    {lam : ℝ} (hlam : 0 < lam) {C : ℕ → ℝ≥0∞} (T : ℕ)
    (hκ : ∀ t < T, ∀ s, privacyLogMGF lam (κ₁ t s) (κ₂ t s) ≤ C t) :
    privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ T) (iterTranscriptMeasure ν₀ κ₂ T) ≤
      privacyLogMGF lam μ₀ ν₀ + ∑ t ∈ Finset.range T, C t := by
  induction T with
  | zero =>
    simp only [iterTranscriptMeasure_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    exact le_rfl
  | succ T ih =>
    have hstep := privacyLogMGF_compProd_le
      (μ₁ := iterTranscriptMeasure μ₀ κ₁ T) (ν₁ := iterTranscriptMeasure ν₀ κ₂ T)
      (κ₁ := κ₁ T) (κ₂ := κ₂ T) hlam (hκ T (Nat.lt_succ_self T))
    calc
      privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ (T + 1))
          (iterTranscriptMeasure ν₀ κ₂ (T + 1))
          ≤ privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ T)
              (iterTranscriptMeasure ν₀ κ₂ T) + C T := hstep
      _ ≤ (privacyLogMGF lam μ₀ ν₀ + ∑ t ∈ Finset.range T, C t) + C T :=
          add_le_add_left (ih fun t ht s ↦ hκ t (Nat.lt_succ_of_lt ht) s) _
      _ = privacyLogMGF lam μ₀ ν₀ + ∑ t ∈ Finset.range (T + 1), C t := by
          rw [Finset.sum_range_succ, add_assoc]

/-- **Uniform $T$-step adaptive composition (`privacyLogMGF_iterCompProd_le`)**: starting from a
common initial probability law $\mu_0$, if every step $t < T$ satisfies
`privacyLogMGF lam (κ₁ t s) (κ₂ t s) ≤ C` uniformly over histories $s$, then the $T$-step
transcript laws satisfy
`privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ T) (iterTranscriptMeasure μ₀ κ₂ T) ≤ T * C`. -/
theorem privacyLogMGF_iterCompProd_le {X₀ : Type u} [MeasurableSpace X₀]
    {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)]
    (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
    {κ₁ κ₂ : ∀ t, Kernel (TranscriptSpace X₀ Y t) (Y t)}
    [∀ t, IsMarkovKernel (κ₁ t)] [∀ t, IsMarkovKernel (κ₂ t)]
    {lam : ℝ} (hlam : 0 < lam) {C : ℝ≥0∞} (T : ℕ)
    (hκ : ∀ t < T, ∀ s, privacyLogMGF lam (κ₁ t s) (κ₂ t s) ≤ C) :
    privacyLogMGF lam (iterTranscriptMeasure μ₀ κ₁ T) (iterTranscriptMeasure μ₀ κ₂ T) ≤
      (T : ℝ≥0∞) * C := by
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    privacyLogMGF_iterTranscriptMeasure_le (μ₀ := μ₀) (ν₀ := μ₀) hlam T hκ

end Transcript

end AdaptiveComposition

section MomentsAccountantConversion

/-- **Eventwise privacy-loss tail bound from the Hellinger integral**: for probability measures
$\mu, \nu$, $\lambda > 0$, and $B, \varepsilon \in \mathbb{R}$, if
$H_{\lambda + 1}(\mu \Vert \nu) \le e^B$, then every set $E$ satisfies
$\mu(E) \le e^\varepsilon \nu(E) + e^{B - \lambda \varepsilon}$. -/
theorem measureReal_le_exp_mul_add_of_hellingerIntegral_le_exp {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {lam B ε : ℝ} (hlam : 0 < lam)
    (hH : hellingerIntegral (lam + 1) μ ν ≤ ENNReal.ofReal (Real.exp B)) (E : Set X) :
    μ.real E ≤ Real.exp ε * ν.real E + Real.exp (B - lam * ε) := by
  have _ : SFinite μ := inferInstance; have _ : SigmaFinite ν := inferInstance
  have _ : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_sigmaFinite μ ν
  have h1 : 1 < lam + 1 := lt_add_of_pos_left 1 hlam
  have hμ_ac : μ ≪ ν := by
    by_contra hnot
    have htop := hellingerIntegral_of_one_lt_of_not_ac h1 hnot
    rw [htop, top_le_iff] at hH
    exact ENNReal.ofReal_ne_top hH
  let T : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  let S : Set X := {x | μ.rnDeriv ν x ≤ T}
  have hES : ∫⁻ x in E ∩ S, μ.rnDeriv ν x ∂ν ≤ T * ν E := calc
    ∫⁻ x in E ∩ S, μ.rnDeriv ν x ∂ν ≤ ∫⁻ _ in E ∩ S, T ∂ν :=
      setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun _ hx ↦ hx.2)
    _ = T * ν (E ∩ S) := by rw [setLIntegral_const, mul_comm]
    _ ≤ T * ν E := mul_le_mul_right (measure_mono (inter_subset_left (s := E) (t := S))) T
  have hESc : ∫⁻ x in E ∩ Sᶜ, μ.rnDeriv ν x ∂ν ≤ ENNReal.ofReal (Real.exp (B - lam * ε)) := by
    have hTlam : ENNReal.ofReal (Real.exp (lam * ε)) * ∫⁻ x in E ∩ Sᶜ, μ.rnDeriv ν x ∂ν ≤
        hellingerIntegral (lam + 1) μ ν := by
      have hlam_exp : ENNReal.ofReal (Real.exp (lam * ε)) = T ^ lam := by
        rw [show lam * ε = ε * lam by ring, Real.exp_mul,
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε)]
      rw [← lintegral_const_mul _ (Measure.measurable_rnDeriv μ ν),
        hellingerIntegral_of_one_lt_of_ac h1 hμ_ac]
      refine (setLIntegral_mono_ae
        ((Measure.measurable_rnDeriv μ ν).pow_const (lam + 1)).aemeasurable
        (ae_of_all _ fun x hx ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
      have hpow : T ^ lam ≤ μ.rnDeriv ν x ^ lam :=
        ENNReal.rpow_le_rpow (lt_of_not_ge hx.2).le hlam.le
      rw [hlam_exp]
      rcases eq_or_ne (μ.rnDeriv ν x) 0 with hx0 | hx0
      · simp [hx0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans h1)]
      rcases eq_or_ne (μ.rnDeriv ν x) ∞ with hxtop | hxtop
      · simp [hxtop, ENNReal.top_rpow_of_pos (zero_lt_one.trans h1)]
      calc
        T ^ lam * μ.rnDeriv ν x ≤ μ.rnDeriv ν x ^ lam * μ.rnDeriv ν x := mul_le_mul_left hpow _
        _ = μ.rnDeriv ν x ^ (lam + 1) := by
          nth_rw 2 [← ENNReal.rpow_one (μ.rnDeriv ν x)]; rw [← ENNReal.rpow_add _ _ hx0 hxtop]
    have hmul := mul_le_mul_right (hTlam.trans hH) (ENNReal.ofReal (Real.exp (-(lam * ε))))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, show -(lam * ε) + B = B - lam * ε by ring] at hmul
  have hE_le : μ E ≤ T * ν E + ENNReal.ofReal (Real.exp (B - lam * ε)) := by
    rw [← Measure.setLIntegral_rnDeriv hμ_ac E]
    have hunion : E ⊆ (E ∩ S) ∪ (E ∩ Sᶜ) := by rw [inter_union_compl]
    exact ((lintegral_mono_set hunion).trans (lintegral_union_le _ _ _)).trans
      (add_le_add hES hESc)
  have hfin : T * ν E + ENNReal.ofReal (Real.exp (B - lam * ε)) ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν E), ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfin hE_le
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν E))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def, ← measureReal_def] at hreal

/-- **Eventwise moments-accountant tail bound**: for probability measures $\mu, \nu$,
$\lambda > 0$, $B \ge 0$, and $\varepsilon, \delta \in \mathbb{R}$, if
`privacyLogMGF lam μ ν ≤ ENNReal.ofReal B` and $\exp(B - \lambda \varepsilon) \le \delta$, then
every set $E$ satisfies $\mu(E) \le e^\varepsilon \nu(E) + \delta$. -/
theorem measureReal_le_exp_mul_add_of_privacyLogMGF_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {lam B ε δ : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hμν : privacyLogMGF lam μ ν ≤ ENNReal.ofReal B)
    (hδ : Real.exp (B - lam * ε) ≤ δ) (E : Set X) :
    μ.real E ≤ Real.exp ε * ν.real E + δ :=
  (measureReal_le_exp_mul_add_of_hellingerIntegral_le_exp hlam
    ((privacyLogMGF_le_ofReal_iff_hellingerIntegral_le hlam hB).1 hμν) E).trans
    (add_le_add le_rfl hδ)

/-- **Eventwise RDP-to-$(\varepsilon, \delta)$ conversion (Mironov 2017, Proposition 3)**: for
probability measures $\mu, \nu$, $\alpha > 1$, $\varepsilon \ge 0$, and $\delta > 0$, if
$D_\alpha(\mu \Vert \nu) \le \varepsilon$, then every set $E$ satisfies
$\mu(E) \le \exp\bigl(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}\bigr) \nu(E) + \delta$. -/
theorem measureReal_le_exp_add_div_of_renyiDiv_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hDiv : renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal ε) (E : Set X) :
    μ.real E ≤ Real.exp (ε + Real.log (1 / δ) / (α - 1)) * ν.real E + δ := by
  have hlam : 0 < α - 1 := sub_pos.2 hα
  have hB : 0 ≤ (α - 1) * ε := mul_nonneg hlam.le hε
  have hMGF : privacyLogMGF (α - 1) μ ν ≤ ENNReal.ofReal ((α - 1) * ε) := by
    rw [privacyLogMGF_def, sub_add_cancel, ENNReal.ofReal_mul hlam.le]
    exact mul_le_mul_right hDiv _
  have hδ_eq : Real.exp ((α - 1) * ε - (α - 1) * (ε + Real.log (1 / δ) / (α - 1))) = δ := by
    have harg : (α - 1) * ε - (α - 1) * (ε + Real.log (1 / δ) / (α - 1)) = Real.log δ := by
      field_simp [hlam.ne']
      rw [Real.log_div one_ne_zero hδ.ne', Real.log_one]; ring
    rw [harg, Real.exp_log hδ]
  exact measureReal_le_exp_mul_add_of_privacyLogMGF_le hlam hB hMGF hδ_eq.le E

/-- **Moments accountant / RDP-to-$(\varepsilon, \delta)$-DP conversion**: for probability measures
$\mu, \nu$, $\lambda > 0$, $B \ge 0$, and $\varepsilon, \delta \in \mathbb{R}$, if both directional
privacy loss log-MGFs satisfy `privacyLogMGF lam μ ν ≤ ENNReal.ofReal B` and
`privacyLogMGF lam ν μ ≤ ENNReal.ofReal B` and $\exp(B - \lambda \varepsilon) \le \delta$, then
$\mu$ and $\nu$ are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_of_privacyLogMGF_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {lam B ε δ : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hμν : privacyLogMGF lam μ ν ≤ ENNReal.ofReal B)
    (hνμ : privacyLogMGF lam ν μ ≤ ENNReal.ofReal B)
    (hδ : Real.exp (B - lam * ε) ≤ δ) :
    IsApproxIndistinguishable ε δ μ ν := by
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  rw [approxIndistinguishableReal_iff]
  exact ⟨measureReal_le_exp_mul_add_of_privacyLogMGF_le hlam hB hμν hδ E,
    measureReal_le_exp_mul_add_of_privacyLogMGF_le hlam hB hνμ hδ E⟩

end MomentsAccountantConversion

end PrivacyLogMGF

/-! ### Isotropic Euclidean Gaussian measures and closed-form Rényi divergence -/

section EuclideanGaussian

section DefinitionAndMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise product-measure decomposition of an isotropic Euclidean Gaussian:
`multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` equals the pushforward of
`Measure.pi fun i ↦ gaussianReal (m i) v` along `(WithLp.equiv 2 (ι → ℝ)).symm`. -/
theorem multivariateGaussian_smul_one_eq_map_pi (m : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i ↦ gaussianReal (m i) v).map (WithLp.equiv 2 (ι → ℝ)).symm := by
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc_sq : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hscale : multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
        (fun z ↦ m + c • z) := by
    simpa [hc_sq] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one m c).symm
  have hone : multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  have hcomm : (fun z : EuclideanSpace ℝ ι ↦ m + c • z) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ fun u : ι → ℝ ↦ fun i ↦ m i + c * u i := by
    ext u i; simp
  have hcoord_meas : Measurable (fun u : ι → ℝ ↦ fun i ↦ m i + c * u i) :=
    measurable_pi_iff.2 fun i ↦ (by fun_prop : Measurable fun x : ℝ ↦ m i + c * x).comp
      (measurable_pi_apply i)
  rw [hscale, hone, WithLp.equiv_symm_apply,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (ι → ℝ)), hcomm,
    ← Measure.map_map (WithLp.measurable_toLp 2 (ι → ℝ)) hcoord_meas]
  have hpi := Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    (f := fun i x ↦ m i + c * x) (fun _ ↦ by fun_prop)
  have h1 : ∀ i : ι, (gaussianReal 0 1).map (fun x ↦ m i + c * x) = gaussianReal (m i) v := by
    intro i
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    exact NNReal.eq (by simp [hc_sq])
  simpa [h1] using congrArg (Measure.map (WithLp.toLp 2)) hpi

/-- Pushing `multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` to `ι → ℝ` via `WithLp.ofLp`
recovers the coordinatewise product Gaussian measure. -/
theorem multivariateGaussian_smul_one_map_ofLp (m : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    (multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))).map WithLp.ofLp =
      Measure.pi fun i ↦ gaussianReal (m i) v := by
  rw [multivariateGaussian_smul_one_eq_map_pi, WithLp.equiv_symm_apply,
    Measure.map_map (WithLp.measurable_ofLp 2 (ι → ℝ)) (WithLp.measurable_toLp 2 (ι → ℝ))]
  have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := rfl
  rw [hcomp, Measure.map_id]

/-- The expected squared Euclidean deviation around $m$ under
`multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` equals $|\iota| \cdot v$. -/
theorem integral_norm_sq_sub_multivariateGaussian_smul_one (m : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    ∫ x, ‖x - m‖ ^ 2 ∂multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * (v : ℝ) := by
  rw [multivariateGaussian_smul_one_eq_map_pi, WithLp.equiv_symm_apply,
    integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable (by fun_prop)]
  simp only [EuclideanSpace.real_norm_sq_eq]
  change ∫ y : ι → ℝ, ∑ i : ι, (y i - m i) ^ 2 ∂(Measure.pi fun k ↦ gaussianReal (m k) v) =
    (Fintype.card ι : ℝ) * (v : ℝ)
  have hint : ∀ i : ι, Integrable (fun y : ι → ℝ ↦ (y i - m i) ^ 2)
      (Measure.pi fun k ↦ gaussianReal (m k) v) := fun i ↦ by
    have h2 : Integrable (fun u : ℝ ↦ (u - m i) ^ 2) (gaussianReal (m i) v) :=
      (memLp_id_gaussianReal 2 |>.sub (memLp_const _)).integrable_sq
    rw [← (measurePreserving_eval (fun k ↦ gaussianReal (m k) v) i).map_eq] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h2
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : ι,
      ∫ y : ι → ℝ, (y i - m i) ^ 2 ∂(Measure.pi fun k ↦ gaussianReal (m k) v) = (v : ℝ) :=
    fun i ↦ by
      have hmap := integral_map (μ := Measure.pi fun k ↦ gaussianReal (m k) v)
        (φ := fun f : ι → ℝ ↦ f i) (f := fun u : ℝ ↦ (u - m i) ^ 2)
        (measurable_pi_apply i).aemeasurable (by fun_prop)
      rw [(measurePreserving_eval (fun k ↦ gaussianReal (m k) v) i).map_eq] at hmap
      have hv_eq := variance_fun_id_gaussianReal (μ := m i) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv_eq
      exact hmap.symm.trans hv_eq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The expected squared Euclidean norm of a centered isotropic Gaussian
`multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))` equals $|\iota| \cdot v$. -/
theorem integral_norm_sq_multivariateGaussian_zero_smul_one (v : ℝ≥0) :
    ∫ x, ‖x‖ ^ 2
        ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * (v : ℝ) := by
  simpa using integral_norm_sq_sub_multivariateGaussian_smul_one (0 : EuclideanSpace ℝ ι) v

private lemma multivariateGaussian_smul_one_map_coordwise (m m' : EuclideanSpace ℝ ι) (v : ℝ≥0)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (f : ι → ℝ → ℝ)
    (hF : Measurable F) (hf : ∀ i, Measurable (f i))
    (hcomm : F ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ fun x i ↦ f i (x i))
    (hgauss : ∀ i, (gaussianReal (m i) v).map (f i) = gaussianReal (m' i) v) :
    (multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))).map F =
      multivariateGaussian m' ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
  rw [multivariateGaussian_smul_one_eq_map_pi, multivariateGaussian_smul_one_eq_map_pi]
  simp_rw [WithLp.equiv_symm_apply]
  have hcoord : Measurable fun x : ι → ℝ ↦ fun i ↦ f i (x i) :=
    measurable_pi_iff.2 fun i ↦ (hf i).comp (measurable_pi_apply i)
  rw [Measure.map_map hF (WithLp.measurable_toLp 2 (ι → ℝ)), hcomm,
    ← Measure.map_map (WithLp.measurable_toLp 2 (ι → ℝ)) hcoord]
  have hpi := Measure.pi_map_pi (μ := fun i ↦ gaussianReal (m i) v) (f := f)
    (fun i ↦ (hf i).aemeasurable)
  simpa [hgauss] using congrArg (Measure.map (WithLp.toLp 2)) hpi

/-- Translating `multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` by $y$ yields
`multivariateGaussian (m + y) ((v : ℝ) • (1 : Matrix ι ι ℝ))`. -/
theorem multivariateGaussian_smul_one_map_add_const (m y : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    (multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))).map (· + y) =
      multivariateGaussian (m + y) ((v : ℝ) • (1 : Matrix ι ι ℝ)) :=
  multivariateGaussian_smul_one_map_coordwise m (m + y) v (· + y) (fun i x ↦ x + WithLp.ofLp y i)
    (by fun_prop) (fun _ ↦ by fun_prop) (by ext x i; rfl)
    (fun i ↦ gaussianReal_map_add_const (WithLp.ofLp y i))

/-- Reflecting `multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))` through $(y - \cdot)$ yields
`multivariateGaussian (y - m) ((v : ℝ) • (1 : Matrix ι ι ℝ))`. -/
theorem multivariateGaussian_smul_one_map_const_sub (m y : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    (multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ))).map (fun x ↦ y - x) =
      multivariateGaussian (y - m) ((v : ℝ) • (1 : Matrix ι ι ℝ)) :=
  multivariateGaussian_smul_one_map_coordwise m (y - m) v (fun x ↦ y - x)
    (fun i x ↦ WithLp.ofLp y i - x) (by fun_prop) (fun _ ↦ by fun_prop) (by ext x i; rfl)
    (fun i ↦ gaussianReal_map_const_sub (WithLp.ofLp y i))

/-- Any two nondegenerate isotropic Euclidean Gaussians of positive variance $v > 0$ are mutually
absolutely continuous. -/
theorem multivariateGaussian_smul_one_absolutelyContinuous
    (m₁ m₂ : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : 0 < v) :
    multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)) ≪
      multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
  rw [multivariateGaussian_smul_one_eq_map_pi, multivariateGaussian_smul_one_eq_map_pi,
    WithLp.equiv_symm_apply]
  exact (Measure.AbsolutelyContinuous.pi fun i ↦
    gaussianReal_absolutelyContinuous_gaussianReal (m₁ i) (m₂ i) hv.ne' hv.ne').map
    (WithLp.measurable_toLp 2 (ι → ℝ))

end DefinitionAndMoments

section ClosedFormRenyi

/-- Exact closed-form Hellinger integral between two univariate Gaussians of common variance
$v > 0$: for $\alpha > 0$,
$H_\alpha(\mathcal{N}(m_1, v) \Vert \mathcal{N}(m_2, v)) =
\exp\bigl(\alpha (\alpha - 1) (m_1 - m_2)^2 / (2 v)\bigr)$. -/
theorem hellingerIntegral_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * (v : ℝ)))) := by
  have hv0 : v ≠ 0 := hv.ne'
  have hv' : (0 : ℝ) < v := hv
  have hs : (1 - α) * (v : ℝ) + α * (v : ℝ) = (v : ℝ) := by ring
  have hσ : 0 < (1 - α) * (v : ℝ) + α * (v : ℝ) := hs.symm ▸ hv'
  rw [hellingerIntegral_gaussianReal_of_pos m₁ m₂ hv0 hv0 hα hσ, hs]
  have hcoef : (v : ℝ) ^ ((1 - α) / 2) * (v : ℝ) ^ (α / 2) / Real.sqrt (v : ℝ) = 1 := by
    rw [← Real.rpow_add hv', show (1 - α) / 2 + α / 2 = 1 / 2 by ring,
      ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr hv').ne']
  rw [hcoef, one_mul]

/-- Exact closed-form Rényi divergence between two isotropic Euclidean Gaussians of common
variance $v > 0$: for $\alpha \ge 0$,
$D_\alpha(\mathcal{N}(m_1, v I) \Vert \mathcal{N}(m_2, v I)) = \alpha \Vert m_1 - m_2 \Vert^2 /
(2 v)$. -/
theorem renyiDiv_multivariateGaussian_var_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : 0 ≤ α) :
    renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (α * ‖m₁ - m₂‖ ^ 2 / (2 * (v : ℝ))) := by
  rcases hα.eq_or_lt with rfl | hα₀
  · simp [renyiDiv_zero_eq_zero_iff.2
      (multivariateGaussian_smul_one_absolutelyContinuous m₂ m₁ hv)]
  · have hσ : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    simpa [hsq] using renyiDiv_multivariateGaussian_smul_one m₁ m₂ hσ hα₀

/-- Exact closed-form Hellinger integral between two isotropic Euclidean Gaussians of common
variance $v > 0$: for $\alpha > 0$,
$H_\alpha(\mathcal{N}(m_1, v I) \Vert \mathcal{N}(m_2, v I)) =
\exp\bigl(\alpha (\alpha - 1) \Vert m_1 - m_2 \Vert^2 / (2 v)\bigr)$. -/
theorem hellingerIntegral_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α
        (multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * ‖m₁ - m₂‖ ^ 2 / (2 * (v : ℝ)))) := by
  set μ₁ := multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  set μ₂ := multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  have hac := multivariateGaussian_smul_one_absolutelyContinuous m₁ m₂ hv
  have _ : SFinite μ₁ := inferInstance
  have _ : SigmaFinite μ₂ := inferInstance
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite μ₁ μ₂
  rcases eq_or_ne α 1 with rfl | hα₁
  · simpa using hellingerIntegral_one_of_ac hac
  let a : ℝ≥0∞ := ENNReal.ofReal α
  have ha₀ : a ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have ha₁ : a ≠ 1 := fun h ↦ hα₁ (by simpa [a, hα.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ₁) (ν := μ₂) ha₀ ha₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα.le, renyiDiv_multivariateGaussian_var_smul_one m₁ m₂ hv hα.le]
    at hexp
  rw [← hexp, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul, EReal.exp_coe]
  congr 2; field_simp [(hv : (0 : ℝ) < v).ne']

/-- Exact closed-form privacy loss log-MGF between two isotropic Euclidean Gaussians of common
variance $v > 0$ ($\lambda \ge 0$). -/
theorem privacyLogMGF_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {v : ℝ≥0} (hv : 0 < v) {lam : ℝ} (hlam : 0 ≤ lam) :
    privacyLogMGF lam
        (multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (lam * (lam + 1) * ‖m₁ - m₂‖ ^ 2 / (2 * (v : ℝ))) := by
  rw [privacyLogMGF_def, renyiDiv_multivariateGaussian_var_smul_one m₁ m₂ hv (by linarith),
    ← ENNReal.ofReal_mul hlam]
  congr 1; ring

/-- **Euclidean Gaussian mechanism $(\varepsilon, \delta)$-differential privacy**: if a query
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has
$\ell_2$-sensitivity at most $\Delta$ ($\ge 0$) and $\lambda > 0, v > 0$ satisfy
$\exp\bigl(\lambda (\lambda + 1) \Delta^2 / (2 v) - \lambda \varepsilon\bigr) \le \delta$, then
$S \mapsto \mathcal{N}(q(S), v I)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_multivariateGaussianMechanism {Z ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ lam ε δ : ℝ} {v : ℝ≥0}
    (hv : 0 < v) (hlam : 0 < lam)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ)
    (hδ : Real.exp (lam * (lam + 1) * Δ ^ 2 / (2 * (v : ℝ)) - lam * ε) ≤ δ) :
    IsDifferentiallyPrivate
      (fun S ↦ multivariateGaussian (q S) ((v : ℝ) • (1 : Matrix ι ι ℝ))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  set B : ℝ := lam * (lam + 1) * Δ ^ 2 / (2 * (v : ℝ))
  have hbound : ∀ x y : Fin n → Z, AdjacentDatasets x y →
      privacyLogMGF lam
          (multivariateGaussian (q x) ((v : ℝ) • (1 : Matrix ι ι ℝ)))
          (multivariateGaussian (q y) ((v : ℝ) • (1 : Matrix ι ι ℝ))) ≤
        ENNReal.ofReal B := fun x y hxy ↦ by
    rw [privacyLogMGF_multivariateGaussian_smul_one (q x) (q y) hv hlam.le]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (q x - q y), hq x y hxy]) (hq x y hxy)) (by positivity)
  exact isApproxIndistinguishable_of_privacyLogMGF_le hlam (by positivity)
    (hbound S S' hAdj) (hbound S' S hAdj.symm) hδ

end ClosedFormRenyi

end EuclideanGaussian

end InformationTheory
