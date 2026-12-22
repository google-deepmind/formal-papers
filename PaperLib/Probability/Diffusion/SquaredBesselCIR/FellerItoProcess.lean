module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerIto

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeAverage

/-!
# Continuous $L^2$ Itô Processes

This module develops continuous $L^2$ Itô processes on `TauCeti` and
`PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerIto` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsL2ItoProcess`: continuous, strongly predictable $L^2$ Itô process
  $X_t = X_0 + \int_0^t \mu_u\,\mathrm{d}u + I_t$ driven by an almost surely continuous filtered
  pre-Brownian motion $(\mathcal{F}, W, P)$.
* `ProbabilityTheory.IsL2ItoProcess.lintegral_sq_runningSupNorm_lt_top` and
  `ProbabilityTheory.IsL2ItoProcess.memLp_eval`: maximal $L^2$ integrability and pointwise
  $L^2(P)$ regularity.
* `ProbabilityTheory.IsL2ItoProcess.sub`, `ProbabilityTheory.IsL2ItoProcess.add_linear_time`,
  `ProbabilityTheory.IsL2ItoProcess.add_linear_time_iff`,
  `ProbabilityTheory.isL2ItoProcess_zero_diff_affine`, and
  `ProbabilityTheory.not_isL2ItoProcess_zero_of_pos_drift`: closure under subtraction and affine
  time shifts, together with base and sharpness witnesses.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Continuous $L^2$ Itô processes: definition, regularity, closure, and witnesses -/

section ItoProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A continuous, strongly predictable $L^2$ Itô process
$X_t = X_0 + \int_0^t \mu_u\,\mathrm{d}u + I_t$ driven by an almost surely continuous filtered
pre-Brownian motion $(\mathcal{F}, W, P)$ with $X_0 \in L^2(P)$ and `TauCeti.BrownianIntegrable`
drift $\mu$ and diffusion $\sigma$. -/
structure IsL2ItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X μ σ : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Driving filtered pre-Brownian motion. -/
  isFilteredPreBrownian : IsFilteredPreBrownianReal ℱ W P
  /-- Almost sure path continuity of the driving Brownian motion. -/
  ae_continuous_W : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- Strong predictability of the state process. -/
  isStronglyPredictable_X : IsStronglyPredictable ℱ X
  /-- Almost sure path continuity of the state process. -/
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  /-- Square integrability of the initial condition. -/
  memLp_init : MemLp (X 0) 2 P
  /-- Local $L^2$ Brownian integrability of the drift coefficient. -/
  brownianIntegrable_drift : BrownianIntegrable ℱ P μ
  /-- Local $L^2$ Brownian integrability of the diffusion coefficient. -/
  brownianIntegrable_diff : BrownianIntegrable ℱ P σ
  /-- Integral representation via an Itô integral $I$ of $\sigma$ against $W$. -/
  exists_itoIntegral : ∃ I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W σ I ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), μ u.toNNReal ω) + I t ω

private lemma map_timeMeasure (t : ℝ≥0) :
    (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext r; simp
  rw [timeMeasure_def, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable
    measurableSet_Ioc, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    NNReal.range_coe, Measure.restrict_restrict_of_subset
      fun _ (hx : _ ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]

private lemma integral_timeMeasure_eq_interval' {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s, g s ∂timeMeasure t = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have him := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := timeMeasure t) (g := fun r : ℝ ↦ g r.toNNReal)
  rw [map_timeMeasure] at him
  rw [intervalIntegral.integral_of_le t.coe_nonneg, him]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp)

private lemma map_timeMeasure_restrict_Ioc_le {T a b : ℝ≥0} (hbT : b ≤ T) :
    ((timeMeasure T).restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 b := fun _ hx ↦ ⟨lt_of_le_of_lt bot_le hx.1, hx.2⟩
  have h1 : (timeMeasure T).restrict (Ioc a b) = (timeMeasure b).restrict (Ioc a b) := by
    rw [← timeMeasure_restrict_of_le hbT, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext r; simp
  rw [h1, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_timeMeasure, Measure.restrict_restrict_of_subset]
  exact fun _ hx ↦ ⟨lt_of_le_of_lt a.coe_nonneg hx.1, hx.2⟩

private lemma bi_memLp_tm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
  hH.memLp_timeMeasure T

private lemma ae_ii_of_tm {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hN : ∀ N : ℕ, ∀ᵐ ω ∂P, Integrable (fun r : ℝ≥0 ↦ H r ω) (timeMeasure N)) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume (s : ℝ) (t : ℝ) := by
  filter_upwards [ae_all_iff.mpr hN] with ω hω s t hst
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hst)).mpr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge t
  rw [IntegrableOn, ← map_timeMeasure_restrict_Ioc_le hN,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simpa [Function.comp_def] using (hω N).restrict

private lemma bi_ae_ii {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume (s : ℝ) (t : ℝ) :=
  ae_ii_of_tm (H := H) fun N ↦ ((bi_memLp_tm hH N).integrable one_le_two).prod_left_ae

private lemma bi_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂) :
    BrownianIntegrable ℱ P (fun t ω ↦ H₁ t ω - H₂ t ω) :=
  ⟨hH₁.isStronglyPredictable.sub hH₂.isStronglyPredictable, fun T ↦ by
    change MemLp (Function.uncurry H₁ - Function.uncurry H₂) 2 _
    exact (hH₁.memLp T).sub (hH₂.memLp T)⟩

private lemma lintegral_sq_eNorm_lt_top_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
  rw [← hpow]; exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

/-- The squared running supremum of an $L^2$ Itô process up to any finite horizon $T \ge 0$ is
integrable. -/
theorem IsL2ItoProcess.lintegral_sq_runningSupNorm_lt_top {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X μ σ) (T : ℝ≥0) :
    ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤ := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨I, hI, hrep⟩ := hX.exists_itoIntegral
  obtain ⟨_, _, _, hI_sup⟩ := properties_of_isItoIntegral_brownianIntegrable
    hX.isFilteredPreBrownian hX.ae_continuous_W hX.brownianIntegrable_diff hI
  have hI_lt : ∫⁻ ω, (runningSupNorm I T ω) ^ 2 ∂P < ⊤ := (hI_sup T).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (lintegral_sq_eNorm_lt_top_of_memLp
      (bi_memLp_tm hX.brownianIntegrable_diff T)))
  have hX0_lt : ∫⁻ ω, ‖X 0 ω‖ₑ ^ 2 ∂P < ⊤ := lintegral_sq_eNorm_lt_top_of_memLp hX.memLp_init
  have hμ_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ‖μ p.1 p.2‖ₑ) :=
    (hX.brownianIntegrable_drift.isStronglyPredictable.mono
      ℱ.predictable_le_prod).measurable.eNorm
  have hD_lt : ∫⁻ ω, (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2 ∂P < ⊤ := by
    have hcs : ∀ ω, (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2 ≤
        (T : ℝ≥0∞) * ∫⁻ r, ‖μ r ω‖ₑ ^ 2 ∂timeMeasure T := fun ω ↦ by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (timeMeasure T) Real.HolderConjugate.two_two
        (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun r ↦ ‖μ r ω‖ₑ) measurable_const.aemeasurable
        (hμ_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, timeMeasure_univ] at h1
      have hsq := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul] at hsq
      simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two] using hsq
    calc ∫⁻ ω, (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2 ∂P
        ≤ ∫⁻ ω, (T : ℝ≥0∞) * ∫⁻ r, ‖μ r ω‖ₑ ^ 2 ∂timeMeasure T ∂P := lintegral_mono hcs
      _ = (T : ℝ≥0∞) * ∫⁻ p, ‖μ p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P) := by
          rw [lintegral_const_mul _ ((hμ_meas.pow_const 2).lintegral_prod_left'),
            lintegral_prod_symm _ (hμ_meas.pow_const 2).aemeasurable]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_sq_eNorm_lt_top_of_memLp
          (bi_memLp_tm hX.brownianIntegrable_drift T))
  have hle_ae : ∀ᵐ ω ∂P, (runningSupNorm X T ω) ^ 2 ≤
      16 * ‖X 0 ω‖ₑ ^ 2 + 16 * (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2 +
        4 * (runningSupNorm I T ω) ^ 2 := by
    filter_upwards [hrep] with ω hω
    have hsup : runningSupNorm X T ω ≤
        ‖X 0 ω‖ₑ + (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) + runningSupNorm I T ω := by
      rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
      set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1); rw [hω q]
      have hD : ‖∫ u in (0 : ℝ)..(q : ℝ), μ u.toNNReal ω‖ₑ ≤
          ∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T := by
        rw [← integral_timeMeasure_eq_interval' (g := fun r ↦ μ r ω) q]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono' (timeMeasure_mono hp) le_rfl)
      exact ((eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add le_rfl hD)
          (by rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl))
    have hsq2 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := fun a b ↦ by
      have h1 : a + b ≤ 2 * max a b := by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      have h2 : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
        rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
        · exact le_add_self
        · exact le_self_add
      calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := pow_le_pow_left h1 2
        _ = 4 * (max a b) ^ 2 := by rw [mul_pow]; norm_num
        _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := (mul_le_mul_right h2 4).trans_eq (mul_add 4 _ _)
    calc (runningSupNorm X T ω) ^ 2
        ≤ ((‖X 0 ω‖ₑ + ∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) + runningSupNorm I T ω) ^ 2 :=
          pow_le_pow_left hsup 2
      _ ≤ 4 * (4 * ‖X 0 ω‖ₑ ^ 2 + 4 * (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2) +
            4 * (runningSupNorm I T ω) ^ 2 :=
          (hsq2 _ _).trans (add_le_add (mul_le_mul_right (hsq2 _ _) 4) le_rfl)
      _ = 16 * ‖X 0 ω‖ₑ ^ 2 + 16 * (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2 +
            4 * (runningSupNorm I T ω) ^ 2 := by ring
  refine lt_of_le_of_lt (lintegral_mono_ae hle_ae) ?_
  have hm0 : Measurable (fun ω ↦ 16 * ‖X 0 ω‖ₑ ^ 2) :=
    (((hX.isStronglyPredictable_X.stronglyAdapted 0).mono
      (ℱ.le 0)).measurable.eNorm.pow_const 2).const_mul 16
  have hmD : Measurable (fun ω ↦ 16 * (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2) :=
    ((hμ_meas.lintegral_prod_left').pow_const 2).const_mul 16
  have hm0D : Measurable
      (fun ω ↦ 16 * ‖X 0 ω‖ₑ ^ 2 + 16 * (∫⁻ r, ‖μ r ω‖ₑ ∂timeMeasure T) ^ 2) :=
    hm0.add hmD
  rw [lintegral_add_left hm0D, lintegral_add_left hm0, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hX0_lt,
    ENNReal.mul_lt_top (by norm_num) hD_lt⟩, ENNReal.mul_lt_top (by norm_num) hI_lt⟩

/-- Every evaluation $X_t$ of an $L^2$ Itô process lies in $L^2(P)$. -/
theorem IsL2ItoProcess.memLp_eval {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ) (t : ℝ≥0) :
    MemLp (X t) 2 P := by
  have hsm : AEStronglyMeasurable (X t) P :=
    ((hX.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hsm
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
  have hsq_lt : eLpNorm (X t) 2 P ^ 2 < ⊤ := by
    rw [hpow]
    exact lt_of_le_of_lt (lintegral_mono_ae (hX.ae_continuous_X.mono fun _ hω ↦
      pow_le_pow_left (le_runningSupNorm_of_continuous hω le_rfl) 2))
      (hX.lintegral_sq_runningSupNorm_lt_top t)
  by_contra htop
  have htop' : eLpNorm (X t) 2 P = ⊤ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), not_lt, top_le_iff] at htop; exact htop
  rw [htop'] at hsq_lt; simp at hsq_lt

/-- The difference of two $L^2$ Itô processes driven by the same Brownian motion is an $L^2$ Itô
process with subtracted drift and diffusion coefficients. -/
theorem IsL2ItoProcess.sub {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ X₂ μ₁ μ₂ σ₁ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsL2ItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsL2ItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsL2ItoProcess ℱ W P (fun t ω ↦ X₁ t ω - X₂ t ω) (fun t ω ↦ μ₁ t ω - μ₂ t ω)
      (fun t ω ↦ σ₁ t ω - σ₂ t ω) where
  isFilteredPreBrownian := h₁.isFilteredPreBrownian
  ae_continuous_W := h₁.ae_continuous_W
  isStronglyPredictable_X := h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X
  ae_continuous_X := (h₁.ae_continuous_X.and h₂.ae_continuous_X).mono fun _ h ↦ h.1.sub h.2
  memLp_init := h₁.memLp_init.sub h₂.memLp_init
  brownianIntegrable_drift := bi_sub h₁.brownianIntegrable_drift h₂.brownianIntegrable_drift
  brownianIntegrable_diff := bi_sub h₁.brownianIntegrable_diff h₂.brownianIntegrable_diff
  exists_itoIntegral := by
    have := (h₁.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
    obtain ⟨I₁, hI₁, hrep₁⟩ := h₁.exists_itoIntegral
    obtain ⟨I₂, hI₂, hrep₂⟩ := h₂.exists_itoIntegral
    refine ⟨fun t ω ↦ I₁ t ω - I₂ t ω, hI₁.sub hI₂, ?_⟩
    filter_upwards [hrep₁, hrep₂, bi_ae_ii h₁.brownianIntegrable_drift,
      bi_ae_ii h₂.brownianIntegrable_drift] with ω h1 h2 hi1 hi2 t
    rw [h1 t, h2 t, intervalIntegral.integral_sub
      (by simpa only [NNReal.coe_zero] using hi1 0 t bot_le)
      (by simpa only [NNReal.coe_zero] using hi2 0 t bot_le)]
    ring

/-- Adding a deterministic linear drift $c t$ to an $L^2$ Itô process shifts its drift coefficient
by $c$ while preserving the diffusion coefficient. -/
theorem IsL2ItoProcess.add_linear_time {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsL2ItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsL2ItoProcess ℱ W P (fun t ω ↦ X t ω + c * (t : ℝ)) (fun t ω ↦ μ t ω + c) σ where
  isFilteredPreBrownian := hX.isFilteredPreBrownian
  ae_continuous_W := hX.ae_continuous_W
  isStronglyPredictable_X := hX.isStronglyPredictable_X.add
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const.mul NNReal.continuous_coe)
  ae_continuous_X := hX.ae_continuous_X.mono fun _ hω ↦
    hω.add (continuous_const.mul NNReal.continuous_coe)
  memLp_init := by simpa using hX.memLp_init
  brownianIntegrable_drift := by
    have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
    exact hX.brownianIntegrable_drift.add
      (brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const c⟩)
  brownianIntegrable_diff := hX.brownianIntegrable_diff
  exists_itoIntegral := by
    have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
    obtain ⟨I, hI, hrep⟩ := hX.exists_itoIntegral
    refine ⟨I, hI, ?_⟩
    filter_upwards [hrep, bi_ae_ii hX.brownianIntegrable_drift] with ω hω hint t
    rw [hω t, intervalIntegral.integral_add
      (by simpa only [NNReal.coe_zero] using hint 0 t bot_le) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [NNReal.coe_zero, sub_zero, smul_eq_mul]; ring

/-- Adding a deterministic linear drift $c t$ is an equivalence on $L^2$ Itô processes. -/
theorem IsL2ItoProcess.add_linear_time_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ} (c : ℝ) :
    IsL2ItoProcess ℱ W P (fun t ω ↦ X t ω + c * (t : ℝ)) (fun t ω ↦ μ t ω + c) σ ↔
      IsL2ItoProcess ℱ W P X μ σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_linear_time c⟩
  convert h.add_linear_time (-c) using 1 <;> (ext t ω; ring)

/-- Base witness: any deterministic affine path $X_t = x + c t$ is an $L^2$ Itô process with
constant drift $c$ and zero diffusion. -/
theorem isL2ItoProcess_zero_diff_affine {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (x c : ℝ) :
    IsL2ItoProcess ℱ W P (fun t _ ↦ x + c * (t : ℝ)) (fun _ _ ↦ c) (fun _ _ ↦ 0) where
  isFilteredPreBrownian := hW
  ae_continuous_W := hcW
  isStronglyPredictable_X :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const.add (continuous_const.mul NNReal.continuous_coe)
  ae_continuous_X := .of_forall fun _ ↦
    continuous_const.add (continuous_const.mul NNReal.continuous_coe)
  memLp_init := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    simpa using (memLp_const (μ := P) (p := (2 : ℝ≥0∞)) x)
  brownianIntegrable_drift := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const c⟩
  brownianIntegrable_diff := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (0 : ℝ)⟩
  exists_itoIntegral := ⟨fun _ _ ↦ 0, IsItoIntegral.zero, .of_forall fun _ t ↦ by
    rw [intervalIntegral.integral_const]
    simp only [NNReal.coe_zero, sub_zero, smul_eq_mul, add_zero]; ring⟩

/-- Sharpness witness: for $c > 0$, the identically zero process does not satisfy
`IsL2ItoProcess` with constant drift $c$ and zero diffusion. -/
theorem not_isL2ItoProcess_zero_of_pos_drift {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {c : ℝ} (hc : 0 < c) :
    ¬ IsL2ItoProcess ℱ W P (fun _ _ ↦ 0) (fun _ _ ↦ c) (fun _ _ ↦ 0) := by
  intro h
  have := (h.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨I, hI, hrep⟩ := h.exists_itoIntegral
  have hind : I ≡ᵐ[P] fun _ _ ↦ 0 :=
    isItoIntegral_unique h.isFilteredPreBrownian hI IsItoIntegral.zero
  obtain ⟨ω, hω⟩ := ((hrep.and hind).mono fun ω ⟨h1, h2⟩ ↦ by
    have ht := h1 1; rw [h2 1, intervalIntegral.integral_const] at ht; simpa using ht :
      ∀ᵐ ω ∂P, (0 : ℝ) = c).exists
  linarith

end ItoProcess

end ProbabilityTheory

end
