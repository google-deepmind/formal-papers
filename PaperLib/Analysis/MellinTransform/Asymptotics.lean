module

public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Harmonic Sums, Singular Meromorphic Continuation, and Canonical Mellin Kernels

This module develops harmonic-sum factorizations, singular meromorphic continuation, and canonical
kernels for `mellin f s = ∫ t in Set.Ioi 0, (t : ℂ) ^ (s - 1) • f t`:
1. **Banach-space harmonic sums and Dirichlet `LSeries`**: unconditional superpositions
   `F t = ∑' i, lam i • g (mu i * t)` on `(0, ∞)` inherit `MellinConvergent`, obey an $L^1$ bound,
   and factor `mellin F s` into a generalized Dirichlet series (or `LSeries a s`) times
   `mellin g s`.
2. **Truncated logarithmic power monomials**: polar formulas on `(0, 1]` and `(1, ∞)`.
3. **Flajolet--Gourdon--Dumas Direct Mapping Theorem**: leftward (`mellinMeromorphicLeft`) and
   rightward (`mellinMeromorphicRight`) meromorphic continuations across punctured vertical strips.
4. **Canonical Mellin kernels and witnesses**: Euler Beta, Cauchy, Bose--Einstein, and Fermi--Dirac
   kernels, with concrete evaluations at `s = 1 / 2`, `s = 2`, and `Fin 2` continuation.

## Main declarations

- **Harmonic sums**: `mellinConvergent_of_hasSum_smul_comp_mul`,
  `mellinL1Norm_le_tsum_mul_mellinL1Norm`, `hasSum_mellin_of_hasSum_smul_comp_mul`,
  `mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul`, `hasMellin_tsum_nat_smul_eq_lSeries_smul`,
  `mellin_tsum_nat_smul_eq_lSeries_smul`.
- **Truncated monomials**: `hasMellin_indicator_Ioc_cpow_mul_log_pow`,
  `mellin_indicator_Ioc_cpow_mul_log_pow`, `hasMellin_indicator_Ioi_cpow_neg_mul_log_pow`,
  `mellin_indicator_Ioi_cpow_neg_mul_log_pow`.
- **Direct Mapping**: `mellinSingularRemZero`, `mellinPolarSumZero`, `mellinMeromorphicLeft`,
  `mellinLeftStripThreshold`, `analyticOnNhd_mellinMeromorphicLeft_regularPart`,
  `analyticOnNhd_mellinMeromorphicLeft`, `hasMellin_mellinMeromorphicLeft_on_strip`,
  `mellinMeromorphicLeft_eq_mellin`, `mellinSingularRemTop`, `mellinPolarSumTop`,
  `mellinMeromorphicRight`, `mellinRightStripThreshold`,
  `analyticOnNhd_mellinMeromorphicRight_regularPart`, `analyticOnNhd_mellinMeromorphicRight`,
  `hasMellin_mellinMeromorphicRight_on_strip`, `mellinMeromorphicRight_eq_mellin`.
- **Canonical kernels and witnesses**: `betaIntegral_sub_eq_Gamma_mul_Gamma_div_Gamma`,
  `hasMellin_one_add_cpow_neg_eq_betaIntegral`, `hasMellin_one_add_cpow_neg`,
  `mellin_one_add_cpow_neg`, `hasMellin_one_add_inv`, `mellin_one_add_inv`,
  `hasMellin_exp_sub_one_inv`, `mellin_exp_sub_one_inv`, `hasMellin_exp_add_one_inv`,
  `mellin_exp_add_one_inv`, `hasMellin_one_add_inv_half`, `mellin_one_add_inv_half_ne_zero`,
  `hasMellin_exp_sub_one_inv_two`, `mellin_exp_sub_one_inv_two_eq`,
  `mellin_exp_sub_one_inv_two_ne_zero`, `analyticOnNhd_mellinMeromorphicLeft_fin2`.

## References

* Xian-Jin Li, *On the spectrum of a differential operator on a Hilbert-Pólya space*,
  arXiv:2404.11902 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics Set Real Complex
open scoped Topology ENNReal

namespace MeasureTheory

/-! ### General Banach-space harmonic sum theorem and Dirichlet `LSeries` specialization -/

section HarmonicSum

private lemma mellinL1Norm_comp_mul_left_aux {E : Type*} [NormedAddCommGroup E]
    {a : ℝ} (ha : 0 < a) (f : ℝ → E) (σ : ℝ) :
    mellinL1Norm (fun t ↦ f (a * t)) σ = a ^ (-σ) * mellinL1Norm f σ := by
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (σ - 1) * ‖f (a * t)‖)
      (fun t : ℝ ↦ a ^ (1 - σ) * ((fun u : ℝ ↦ u ^ (σ - 1) * ‖f u‖) (a * t))) (Ioi 0) :=
    fun t ht ↦ by
      have ht0 : 0 < t := ht; dsimp only
      rw [Real.mul_rpow ha.le ht0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
        show 1 - σ + (σ - 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [mellinL1Norm_def, mellinL1Norm_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_const_mul, integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (σ - 1) * ‖f u‖) 0 ha,
    mul_zero, smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
  congr 2; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma mellinL1Norm_const_smul_aux (c : ℂ) (f : ℝ → E) (σ : ℝ) :
    mellinL1Norm (fun t ↦ c • f t) σ = ‖c‖ * mellinL1Norm f σ := by
  rw [mellinL1Norm_def, mellinL1Norm_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [norm_smul, mul_left_comm]

private lemma integrable_and_hasSum_integral_of_hasSum {α ι : Type*} [MeasurableSpace α]
    [Countable ι] {μ : Measure α} {H : ι → α → E} {G : α → E}
    (hH_int : ∀ i, Integrable (H i) μ) (hH_sum : Summable fun i ↦ ∫ a, ‖H i a‖ ∂μ)
    (h_lim : ∀ᵐ a ∂μ, HasSum (fun i ↦ H i a) (G a)) :
    Integrable G μ ∧ (∫ a, ‖G a‖ ∂μ) ≤ (∑' i, ∫ a, ‖H i a‖ ∂μ) ∧
      HasSum (fun i ↦ ∫ a, H i a ∂μ) (∫ a, G a ∂μ) := by
  have hen_eq : ∀ i, ∫⁻ a, ‖H i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖H i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_eNorm (hH_int i)).symm
  have hen_ne_top : (∑' i, ∫⁻ a, ‖H i a‖ₑ ∂μ) ≠ ∞ := by
    rw [funext hen_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ integral_nonneg fun a ↦ norm_nonneg (H i a)) hH_sum]
    exact ENNReal.ofReal_ne_top
  have hmeas_en : ∀ i, AEMeasurable (‖H i ·‖ₑ) μ := fun i ↦ (hH_int i).1.eNorm
  have hae_sum : ∀ᵐ a ∂μ, Summable fun i ↦ ‖H i a‖ := by
    rw [← lintegral_tsum hmeas_en] at hen_ne_top
    exact (ae_lt_top' (AEMeasurable.tsum hmeas_en) hen_ne_top).mono fun _ ha ↦
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ha.ne
  have hB_int : Integrable (fun a ↦ ∑' i, ‖H i a‖) μ := by
    refine ⟨by fun_prop, lt_of_eq_of_lt (lintegral_congr_ae ?_)
      (by rwa [lintegral_tsum hmeas_en, lt_top_iff_ne_top])⟩
    filter_upwards [hae_sum] with a ha
    rw [Real.eNorm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha]
    exact tsum_congr fun i ↦ (Real.eNorm_of_nonneg (norm_nonneg (H i a))).symm.trans
      (eNorm_norm (H i a))
  have hG_meas : AEStronglyMeasurable G μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun S : Finset ι ↦ S.aestronglyMeasurable_fun_sum fun i _ ↦ (hH_int i).1) h_lim
  have hG_le : ∀ᵐ a ∂μ, ‖G a‖ ≤ ∑' i, ‖H i a‖ := by
    filter_upwards [h_lim, hae_sum] with a ha_lim ha_sum
    exact le_of_tendsto' ha_lim.norm fun S ↦
      (norm_sum_le S _).trans (ha_sum.sum_le_tsum S fun _ _ ↦ norm_nonneg _)
  have hG_int : Integrable G μ := hB_int.mono' hG_meas hG_le
  have hnorm_le : (∫ a, ‖G a‖ ∂μ) ≤ ∑' i, ∫ a, ‖H i a‖ ∂μ := by
    refine (integral_mono_ae hG_int.norm hB_int hG_le).trans (le_of_eq ?_)
    symm; convert integral_tsum_of_summable_integral_norm (fun i ↦ (hH_int i).norm)
      (by simpa only [norm_norm] using hH_sum)
  exact ⟨hG_int, hnorm_le, hasSum_integral_of_dominated_convergence (fun i a ↦ ‖H i a‖)
    (fun i ↦ (hH_int i).1) (fun _ ↦ .of_forall fun _ ↦ le_rfl) hae_sum hB_int h_lim⟩

section HarmonicSumGeneral

variable {ι : Type*} [Countable ι] {lam : ι → ℂ} {mu : ι → ℝ} {g F : ℝ → E} {s : ℂ}

private lemma harmonicSum_core (hmu : ∀ i, lam i = 0 ∨ 0 < mu i) (hg : MellinConvergent g s)
    (hsum : Summable fun i ↦ ‖lam i‖ * mu i ^ (-s.re))
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ lam i • g (mu i * t)) (F t)) :
    MellinConvergent F s ∧
      mellinL1Norm F s.re ≤ (∑' i, ‖lam i‖ * mu i ^ (-s.re)) * mellinL1Norm g s.re ∧
      HasSum (fun i ↦ (lam i * (mu i : ℂ) ^ (-s)) • mellin g s) (mellin F s) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let H : ι → ℝ → E := fun i t ↦ (t : ℂ) ^ (s - 1) • (lam i • g (mu i * t))
  have hH_int : ∀ i, Integrable (H i) ν := fun i ↦ by
    rcases hmu i with h0 | hpos
    · simp [H, h0]
    · exact ((MellinConvergent.comp_mul_left hpos).mpr hg).const_smul (lam i)
  have hH_norm : ∀ i, (∫ t, ‖H i t‖ ∂ν) =
      (‖lam i‖ * mu i ^ (-s.re)) * mellinL1Norm g s.re := fun i ↦ by
    rcases hmu i with h0 | hpos
    · simp [H, h0]
    · change (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) • (lam i • g (mu i * t))‖) = _
      rw [integral_norm_cpow_smul_Ioi_eq_mellinL1Norm, mellinL1Norm_const_smul_aux,
        mellinL1Norm_comp_mul_left_aux hpos, mul_assoc]
  have hH_val : ∀ i, (∫ t, H i t ∂ν) = (lam i * (mu i : ℂ) ^ (-s)) • mellin g s := fun i ↦ by
    rcases hmu i with h0 | hpos
    · simp [H, h0]
    · change mellin (fun t ↦ lam i • g (mu i * t)) s = _
      rw [mellin_const_smul, mellin_comp_mul_left g s hpos, smul_smul]
  have hH_sum : Summable fun i ↦ ∫ t, ‖H i t‖ ∂ν := by
    simp_rw [hH_norm]; exact hsum.mul_right (mellinL1Norm g s.re)
  have h_lim : ∀ᵐ t ∂ν, HasSum (fun i ↦ H i t) ((t : ℂ) ^ (s - 1) • F t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF t ht).const_smul ((t : ℂ) ^ (s - 1))
  obtain ⟨hG_int, hnorm_le, hhasSum⟩ :=
    integrable_and_hasSum_integral_of_hasSum hH_int hH_sum h_lim
  refine ⟨hG_int, ?_, by simp_rw [hH_val] at hhasSum; exact hhasSum⟩
  rw [← integral_norm_cpow_smul_Ioi_eq_mellinL1Norm F s]
  simpa only [hH_norm, tsum_mul_right] using hnorm_le

/-- **Harmonic Sum Theorem (Mellin convergence)**: unconditional `∑' i, lam i • g (mu i * t) = F t`
with summable `‖lam i‖ * mu i ^ (-s.re)` transfers `MellinConvergent g s` to `F`. -/
theorem mellinConvergent_of_hasSum_smul_comp_mul (hmu : ∀ i, lam i = 0 ∨ 0 < mu i)
    (hg : MellinConvergent g s) (hsum : Summable fun i ↦ ‖lam i‖ * mu i ^ (-s.re))
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ lam i • g (mu i * t)) (F t)) : MellinConvergent F s :=
  (harmonicSum_core hmu hg hsum hF).1

/-- **Harmonic Sum Theorem (weighted $L^1$ seminorm bound)**:
`mellinL1Norm F s.re ≤ (∑' i, ‖lam i‖ * mu i ^ (-s.re)) * mellinL1Norm g s.re`. -/
theorem mellinL1Norm_le_tsum_mul_mellinL1Norm (hmu : ∀ i, lam i = 0 ∨ 0 < mu i)
    (hg : MellinConvergent g s) (hsum : Summable fun i ↦ ‖lam i‖ * mu i ^ (-s.re))
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ lam i • g (mu i * t)) (F t)) :
    mellinL1Norm F s.re ≤ (∑' i, ‖lam i‖ * mu i ^ (-s.re)) * mellinL1Norm g s.re :=
  (harmonicSum_core hmu hg hsum hF).2.1

/-- **Harmonic Sum Theorem (`HasSum` form)**: `(lam i * (mu i : ℂ) ^ (-s)) • mellin g s` sums
unconditionally to `mellin F s`. -/
theorem hasSum_mellin_of_hasSum_smul_comp_mul (hmu : ∀ i, lam i = 0 ∨ 0 < mu i)
    (hg : MellinConvergent g s) (hsum : Summable fun i ↦ ‖lam i‖ * mu i ^ (-s.re))
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ lam i • g (mu i * t)) (F t)) :
    HasSum (fun i ↦ (lam i * (mu i : ℂ) ^ (-s)) • mellin g s) (mellin F s) :=
  (harmonicSum_core hmu hg hsum hF).2.2

/-- **Harmonic Sum Theorem (factored `tsum` form)**:
`mellin F s = (∑' i, lam i * (mu i : ℂ) ^ (-s)) • mellin g s`. -/
theorem mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul (hmu : ∀ i, lam i = 0 ∨ 0 < mu i)
    (hg : MellinConvergent g s) (hsum : Summable fun i ↦ ‖lam i‖ * mu i ^ (-s.re))
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ lam i • g (mu i * t)) (F t)) :
    mellin F s = (∑' i, lam i * (mu i : ℂ) ^ (-s)) • mellin g s := by
  have hscalar : Summable fun i ↦ lam i * (mu i : ℂ) ^ (-s) := by
    refine Summable.of_norm (hsum.congr fun i ↦ ?_)
    rcases hmu i with h0 | hpos
    · simp [h0]
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact (hasSum_mellin_of_hasSum_smul_comp_mul hmu hg hsum hF).unique
    (hscalar.hasSum.smul_const (mellin g s))

end HarmonicSumGeneral

/-- **Dirichlet `LSeries` harmonic-sum factorization (`HasMellin` form)**: for `a 0 = 0` and
`LSeriesSummable a s`, `mellin (fun t ↦ ∑' n, a n • g (n * t)) s = LSeries a s • mellin g s`. -/
theorem hasMellin_tsum_nat_smul_eq_lSeries_smul {a : ℕ → ℂ} (ha0 : a 0 = 0) {g : ℝ → E} {s : ℂ}
    (hg : MellinConvergent g s) (ha : LSeriesSummable a s)
    (h_sum : ∀ t ∈ Ioi 0, Summable fun n : ℕ ↦ a n • g (n * t)) :
    HasMellin (fun t : ℝ ↦ ∑' n : ℕ, a n • g (n * t)) s (LSeries a s • mellin g s) := by
  have hmu : ∀ n : ℕ, a n = 0 ∨ 0 < (n : ℝ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl ha0
    · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hsum : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-s.re) := by
    refine ha.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    · rw [ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hF : ∀ t ∈ Ioi 0, HasSum (fun n : ℕ ↦ a n • g ((n : ℝ) * t))
      (∑' n : ℕ, a n • g (n * t)) := fun t ht ↦ (h_sum t ht).hasSum
  refine ⟨mellinConvergent_of_hasSum_smul_comp_mul hmu hg hsum hF, ?_⟩
  rw [mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul hmu hg hsum hF]; congr 1; rw [LSeries]
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_natCast, ← LSeries.term_def₀ ha0 s n]

/-- **Dirichlet `LSeries` harmonic-sum factorization (`mellin` equality form)**:
`mellin (fun t ↦ ∑' n : ℕ, a n • g (n * t)) s = LSeries a s • mellin g s`. -/
theorem mellin_tsum_nat_smul_eq_lSeries_smul {a : ℕ → ℂ} (ha0 : a 0 = 0) {g : ℝ → E} {s : ℂ}
    (hg : MellinConvergent g s) (ha : LSeriesSummable a s)
    (h_sum : ∀ t ∈ Ioi 0, Summable fun n : ℕ ↦ a n • g (n * t)) :
    mellin (fun t : ℝ ↦ ∑' n : ℕ, a n • g (n * t)) s = LSeries a s • mellin g s :=
  (hasMellin_tsum_nat_smul_eq_lSeries_smul ha0 hg ha h_sum).2

end HarmonicSum

/-! ### Mellin transforms of truncated logarithmic power monomials -/

section TruncatedLogPower

private lemma locallyIntegrableOn_indicator_aux {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {s t : Set ℝ} (hf : LocallyIntegrableOn f t) (hs : MeasurableSet s) :
    LocallyIntegrableOn (s.indicator f) t := fun x hx ↦
  let ⟨u, hu, hfu⟩ := hf x hx; ⟨u, hu, hfu.indicator hs⟩

private lemma locallyIntegrableOn_cpow_Ioi (α : ℂ) :
    LocallyIntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ α) (Ioi 0) :=
  (continuousOn_of_forall_continuousAt fun _ ht ↦
    Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).locallyIntegrableOn
    measurableSet_Ioi

private lemma isBigO_indicator_Ioc_atTop {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) (a : ℝ) :
    (Ioc 0 1).indicator f =O[atTop] (· ^ (-a)) := by
  refine IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)]

private lemma isBigO_indicator_Ioi_nhdsGT_zero {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (b : ℝ) : (Ioi 1).indicator f =O[𝓝[>] 0] (· ^ (-b)) := by
  refine IsBigO.of_bound 0 (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht.2; simp [indicator_of_notMem hnot]

private lemma isBigO_indicator_Ioc_nhdsGT_zero {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {b : ℝ} (hf : f =O[𝓝[>] 0] (· ^ (-b))) :
    (Ioc 0 1).indicator f =O[𝓝[>] 0] (· ^ (-b)) :=
  hf.congr' (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦
    (indicator_of_mem ht f).symm) EventuallyEq.rfl

private lemma isBigO_indicator_Ioi_atTop {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a : ℝ} (hf : f =O[atTop] (· ^ (-a))) :
    (Ioi 1).indicator f =O[atTop] (· ^ (-a)) :=
  hf.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦
    (indicator_of_mem (mem_Ioi.mpr ht) f).symm) EventuallyEq.rfl

private lemma hasMellin_log_pow_smul_of_inv_linear {a b : ℝ} {h₀ : ℝ → ℂ}
    (hfc : LocallyIntegrableOn h₀ (Ioi 0)) (htop : h₀ =O[atTop] (· ^ (-a)))
    (hbot : h₀ =O[𝓝[>] 0] (· ^ (-b))) (m : ℕ) {s c d : ℂ}
    (hs : s ∈ Complex.HadamardThreeLines.verticalStrip b a)
    (heq : mellin h₀ =ᶠ[𝓝 s] fun z : ℂ ↦ (c * z + d)⁻¹) :
    HasMellin (fun t : ℝ ↦ (Real.log t) ^ m • h₀ t) s
      ((-1 : ℂ) ^ m * (m.factorial : ℂ) * c ^ m / (c * s + d) ^ (m + 1)) := by
  refine ⟨mellinConvergent_log_pow_smul_of_isBigO_rpow hfc htop hbot m hs, ?_⟩
  rw [← iteratedDeriv_mellin_of_isBigO_rpow hfc htop hbot m hs,
    (heq.iteratedDeriv m).eq_of_nhds, iteratedDeriv_eq_iterate,
    congr_fun (iter_deriv_inv_linear m c d) s,
    show (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- For `0 < (s + α).re`, `(Set.Ioc 0 1).indicator (fun t ↦ (t : ℂ) ^ α * (Real.log t : ℂ) ^ m)`
has Mellin transform `(-1) ^ m * m! / (s + α) ^ (m + 1)`. -/
theorem hasMellin_indicator_Ioc_cpow_mul_log_pow (α : ℂ) (m : ℕ) {s : ℂ} (hs : 0 < (s + α).re) :
    HasMellin ((Ioc 0 1).indicator fun t : ℝ ↦ (t : ℂ) ^ α * (Real.log t : ℂ) ^ m) s
      ((-1 : ℂ) ^ m * (m.factorial : ℂ) / (s + α) ^ (m + 1)) := by
  let f₀ : ℝ → ℂ := (Ioc 0 1).indicator fun t : ℝ ↦ (t : ℂ) ^ α
  have hfc : LocallyIntegrableOn f₀ (Ioi 0) :=
    locallyIntegrableOn_indicator_aux (locallyIntegrableOn_cpow_Ioi α) measurableSet_Ioc
  have hf_bot : f₀ =O[𝓝[>] 0] (· ^ (-(-α.re))) := by
    refine IsBigO.of_bound 1 (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    rw [one_mul, neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      show f₀ t = (t : ℂ) ^ α from indicator_of_mem ht _, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  have hmem : s ∈ Complex.HadamardThreeLines.verticalStrip (-α.re) (s.re + 1) := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    exact ⟨by rw [Complex.add_re] at hs; linarith, lt_add_one s.re⟩
  have heq : mellin f₀ =ᶠ[𝓝 s] fun z : ℂ ↦ (1 * z + α)⁻¹ := by
    have hopen : IsOpen {z : ℂ | 0 < (z + α).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
    filter_upwards [hopen.mem_nhds hs] with z hz
    simpa [f₀, one_div, one_mul] using (hasMellin_cpow_Ioc α (by simpa [Complex.add_re] using hz)).2
  have h := hasMellin_log_pow_smul_of_inv_linear hfc (isBigO_indicator_Ioc_atTop _ _) hf_bot m
    hmem heq
  have hfun : (fun t : ℝ ↦ (Real.log t) ^ m • f₀ t) =
      (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ α * (Real.log t : ℂ) ^ m) := by
    ext t; by_cases ht : t ∈ Ioc 0 1 <;> simp [f₀, ht, Complex.real_smul, mul_comm]
  simpa only [hfun, one_pow, mul_one, one_mul] using h

/-- Value of `mellin ((Set.Ioc 0 1).indicator (fun t ↦ t ^ α * (log t) ^ m)) s` for
`0 < (s + α).re`. -/
theorem mellin_indicator_Ioc_cpow_mul_log_pow (α : ℂ) (m : ℕ) {s : ℂ} (hs : 0 < (s + α).re) :
    mellin ((Ioc 0 1).indicator fun t : ℝ ↦ (t : ℂ) ^ α * (Real.log t : ℂ) ^ m) s =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / (s + α) ^ (m + 1) :=
  (hasMellin_indicator_Ioc_cpow_mul_log_pow α m hs).2

private lemma hasMellin_cpow_neg_Ioi (β : ℂ) {s : ℂ} (hs : s.re < β.re) :
    HasMellin ((Ioi 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (-β)) s ((-1 * s + β)⁻¹) := by
  have hexp : (s - β - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hcongr : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (u : ℂ) ^ (-β))
      (fun u : ℝ ↦ (u : ℂ) ^ (s - β - 1)) (Ioi 1) := fun u hu ↦ by
    change (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (-β) = (u : ℂ) ^ (s - β - 1)
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne')]
    congr 1; ring
  refine ⟨(TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
    ((integrableOn_Ioi_cpow_of_lt hexp zero_lt_one).congr_fun hcongr.symm measurableSet_Ioi), ?_⟩
  rw [TauCeti.mellin_indicator_Ioi _ zero_le_one, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_cpow_of_lt hexp zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
    show s - β - 1 + 1 = -(β - s) by ring, div_neg, neg_div, neg_neg, one_div]
  congr 1; ring

/-- For `s.re < β.re`, `(Set.Ioi 1).indicator (fun t ↦ (t : ℂ) ^ (-β) * (Real.log t : ℂ) ^ m)` has
Mellin transform `m! / (β - s) ^ (m + 1)`. -/
theorem hasMellin_indicator_Ioi_cpow_neg_mul_log_pow (β : ℂ) (m : ℕ) {s : ℂ} (hs : s.re < β.re) :
    HasMellin ((Ioi 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (-β) * (Real.log t : ℂ) ^ m) s
      ((m.factorial : ℂ) / (β - s) ^ (m + 1)) := by
  let g₀ : ℝ → ℂ := (Ioi 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (-β)
  have hfc : LocallyIntegrableOn g₀ (Ioi 0) :=
    locallyIntegrableOn_indicator_aux (locallyIntegrableOn_cpow_Ioi (-β)) measurableSet_Ioi
  have hg_top : g₀ =O[atTop] (· ^ (-β.re)) := by
    refine IsBigO.of_bound 1 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      show g₀ t = (t : ℂ) ^ (-β) from indicator_of_mem (mem_Ioi.mpr ht) _,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re]
  have hmem : s ∈ Complex.HadamardThreeLines.verticalStrip (s.re - 1) β.re := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; exact ⟨sub_one_lt s.re, hs⟩
  have heq : mellin g₀ =ᶠ[𝓝 s] fun z : ℂ ↦ (-1 * z + β)⁻¹ :=
    Filter.Eventually.mono ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs)
      fun _ hz ↦ (hasMellin_cpow_neg_Ioi β hz).2
  have h := hasMellin_log_pow_smul_of_inv_linear hfc hg_top (isBigO_indicator_Ioi_nhdsGT_zero _ _)
    m hmem heq
  have hfun : (fun t : ℝ ↦ (Real.log t) ^ m • g₀ t) =
      (Ioi 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-β) * (Real.log t : ℂ) ^ m) := by
    ext t; by_cases ht : t ∈ Ioi 1 <;> simp [g₀, ht, Complex.real_smul, mul_comm]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ) * (-1 : ℂ) ^ m = (m.factorial : ℂ) := by
    rw [mul_right_comm, ← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow, one_mul]
  simpa only [hfun, hsign, show -1 * s + β = β - s by ring] using h

/-- Value of `mellin ((Set.Ioi 1).indicator (fun t ↦ t ^ (-β) * (log t) ^ m)) s` for
`s.re < β.re`. -/
theorem mellin_indicator_Ioi_cpow_neg_mul_log_pow (β : ℂ) (m : ℕ) {s : ℂ} (hs : s.re < β.re) :
    mellin ((Ioi 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (-β) * (Real.log t : ℂ) ^ m) s =
      (m.factorial : ℂ) / (β - s) ^ (m + 1) :=
  (hasMellin_indicator_Ioi_cpow_neg_mul_log_pow β m hs).2

end TruncatedLogPower

/-! ### Flajolet--Gourdon--Dumas Direct Mapping Theorem -/

section DirectMappingDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type*} [Fintype J]

/-- Singular remainder `f t - ∑ j, (t ^ α j * (log t) ^ m j) • c j` at `0⁺`. -/
noncomputable def mellinSingularRemZero (f : ℝ → E) (α : J → ℂ) (m : J → ℕ) (c : J → E)
    (t : ℝ) : E :=
  f t - ∑ j : J, ((t : ℂ) ^ α j * (Real.log t : ℂ) ^ m j) • c j

/-- Function-level unfolding equation for `MeasureTheory.mellinSingularRemZero`. -/
theorem mellinSingularRemZero_def (f : ℝ → E) (α : J → ℂ) (m : J → ℕ) (c : J → E) :
    mellinSingularRemZero f α m c =
      fun t ↦ f t - ∑ j : J, ((t : ℂ) ^ α j * (Real.log t : ℂ) ^ m j) • c j := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinSingularRemZero`. -/
@[simp, grind =]
theorem mellinSingularRemZero_apply (f : ℝ → E) (α : J → ℂ) (m : J → ℕ)
    (c : J → E) (t : ℝ) :
    mellinSingularRemZero f α m c t =
      f t - ∑ j : J, ((t : ℂ) ^ α j * (Real.log t : ℂ) ^ m j) • c j := by rfl

/-- Rational polar sum `∑ j, ((-1) ^ m j * (m j)! / (s + α j) ^ (m j + 1)) • c j` from `0⁺`. -/
noncomputable def mellinPolarSumZero (α : J → ℂ) (m : J → ℕ) (c : J → E) (s : ℂ) : E :=
  ∑ j : J, ((-1 : ℂ) ^ m j * ((m j).factorial : ℂ) / (s + α j) ^ (m j + 1)) • c j

/-- Function-level unfolding equation for `MeasureTheory.mellinPolarSumZero`. -/
theorem mellinPolarSumZero_def (α : J → ℂ) (m : J → ℕ) (c : J → E) : mellinPolarSumZero α m c =
    fun s ↦ ∑ j, ((-1 : ℂ) ^ m j * ((m j).factorial : ℂ) / (s + α j) ^ (m j + 1)) • c j := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinPolarSumZero`. -/
@[simp, grind =]
theorem mellinPolarSumZero_apply (α : J → ℂ) (m : J → ℕ) (c : J → E) (s : ℂ) :
    mellinPolarSumZero α m c s =
      ∑ j : J, ((-1 : ℂ) ^ m j * ((m j).factorial : ℂ) / (s + α j) ^ (m j + 1)) • c j := by rfl

/-- Leftward meromorphic continuation of `mellin f` across poles `-α j` from `0⁺`. -/
noncomputable def mellinMeromorphicLeft (f : ℝ → E) (α : J → ℂ) (m : J → ℕ) (c : J → E)
    (s : ℂ) : E :=
  mellin ((Ioc 0 1).indicator (mellinSingularRemZero f α m c)) s +
    mellin ((Ioi 1).indicator f) s + mellinPolarSumZero α m c s

/-- Function-level unfolding equation for `MeasureTheory.mellinMeromorphicLeft`. -/
theorem mellinMeromorphicLeft_def (f : ℝ → E) (α : J → ℂ) (m : J → ℕ) (c : J → E) :
    mellinMeromorphicLeft f α m c = fun s ↦
      mellin ((Ioc 0 1).indicator (mellinSingularRemZero f α m c)) s +
        mellin ((Ioi 1).indicator f) s + mellinPolarSumZero α m c s := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinMeromorphicLeft`. -/
@[simp, grind =]
theorem mellinMeromorphicLeft_apply (f : ℝ → E) (α : J → ℂ) (m : J → ℕ)
    (c : J → E) (s : ℂ) :
    mellinMeromorphicLeft f α m c s =
      mellin ((Ioc 0 1).indicator (mellinSingularRemZero f α m c)) s +
        mellin ((Ioi 1).indicator f) s + mellinPolarSumZero α m c s := by rfl

/-- Left abscissa threshold `max ({b'} ∪ {-(α j).re | j : J})` of the fundamental strip. -/
noncomputable def mellinLeftStripThreshold (b' : ℝ) (α : J → ℂ) : ℝ :=
  (insert b' (Finset.univ.image fun j : J ↦ -(α j).re)).max' (Finset.insert_nonempty _ _)

/-- Function-level unfolding equation for `MeasureTheory.mellinLeftStripThreshold`. -/
theorem mellinLeftStripThreshold_def : mellinLeftStripThreshold (J := J) = fun b' α ↦
    (insert b' (Finset.univ.image fun j : J ↦ -(α j).re)).max'
      (Finset.insert_nonempty _ _) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinLeftStripThreshold`. -/
@[simp, grind =]
theorem mellinLeftStripThreshold_apply (b' : ℝ) (α : J → ℂ) :
    mellinLeftStripThreshold b' α = (insert b' (Finset.univ.image fun j : J ↦ -(α j).re)).max'
      (Finset.insert_nonempty _ _) := by rfl

/-- Characterization of `mellinLeftStripThreshold b' α < σ`. -/
theorem mellinLeftStripThreshold_lt_iff {b' σ : ℝ} {α : J → ℂ} :
    mellinLeftStripThreshold b' α < σ ↔ b' < σ ∧ ∀ j : J, -(α j).re < σ := by
  rw [mellinLeftStripThreshold_apply, Finset.max'_lt_iff]; simp

/-- Asymptotic remainder `f t - ∑ j, (t ^ (-β j) * (log t) ^ m j) • d j` at `+∞`. -/
noncomputable def mellinSingularRemTop (f : ℝ → E) (β : J → ℂ) (m : J → ℕ) (d : J → E)
    (t : ℝ) : E :=
  f t - ∑ j : J, ((t : ℂ) ^ (-β j) * (Real.log t : ℂ) ^ m j) • d j

/-- Function-level unfolding equation for `MeasureTheory.mellinSingularRemTop`. -/
theorem mellinSingularRemTop_def (f : ℝ → E) (β : J → ℂ) (m : J → ℕ) (d : J → E) :
    mellinSingularRemTop f β m d =
      fun t ↦ f t - ∑ j : J, ((t : ℂ) ^ (-β j) * (Real.log t : ℂ) ^ m j) • d j := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinSingularRemTop`. -/
@[simp, grind =]
theorem mellinSingularRemTop_apply (f : ℝ → E) (β : J → ℂ) (m : J → ℕ)
    (d : J → E) (t : ℝ) :
    mellinSingularRemTop f β m d t =
      f t - ∑ j : J, ((t : ℂ) ^ (-β j) * (Real.log t : ℂ) ^ m j) • d j := by rfl

/-- Rational polar sum `∑ j, ((m j)! / (β j - s) ^ (m j + 1)) • d j` from `+∞`. -/
noncomputable def mellinPolarSumTop (β : J → ℂ) (m : J → ℕ) (d : J → E) (s : ℂ) : E :=
  ∑ j : J, (((m j).factorial : ℂ) / (β j - s) ^ (m j + 1)) • d j

/-- Function-level unfolding equation for `MeasureTheory.mellinPolarSumTop`. -/
theorem mellinPolarSumTop_def (β : J → ℂ) (m : J → ℕ) (d : J → E) :
    mellinPolarSumTop β m d =
      fun s ↦ ∑ j : J, (((m j).factorial : ℂ) / (β j - s) ^ (m j + 1)) • d j := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinPolarSumTop`. -/
@[simp, grind =]
theorem mellinPolarSumTop_apply (β : J → ℂ) (m : J → ℕ) (d : J → E) (s : ℂ) :
    mellinPolarSumTop β m d s =
      ∑ j : J, (((m j).factorial : ℂ) / (β j - s) ^ (m j + 1)) • d j := by rfl

/-- Rightward meromorphic continuation of `mellin f` across poles `β j` from `+∞`. -/
noncomputable def mellinMeromorphicRight (f : ℝ → E) (β : J → ℂ) (m : J → ℕ) (d : J → E)
    (s : ℂ) : E :=
  mellin ((Ioc 0 1).indicator f) s +
    mellin ((Ioi 1).indicator (mellinSingularRemTop f β m d)) s + mellinPolarSumTop β m d s

/-- Function-level unfolding equation for `MeasureTheory.mellinMeromorphicRight`. -/
theorem mellinMeromorphicRight_def (f : ℝ → E) (β : J → ℂ) (m : J → ℕ) (d : J → E) :
    mellinMeromorphicRight f β m d = fun s ↦
      mellin ((Ioc 0 1).indicator f) s +
        mellin ((Ioi 1).indicator (mellinSingularRemTop f β m d)) s +
        mellinPolarSumTop β m d s := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinMeromorphicRight`. -/
@[simp, grind =]
theorem mellinMeromorphicRight_apply (f : ℝ → E) (β : J → ℂ) (m : J → ℕ)
    (d : J → E) (s : ℂ) :
    mellinMeromorphicRight f β m d s =
      mellin ((Ioc 0 1).indicator f) s +
        mellin ((Ioi 1).indicator (mellinSingularRemTop f β m d)) s +
        mellinPolarSumTop β m d s := by rfl

/-- Right abscissa threshold `min ({a'} ∪ {(β j).re | j : J})` of the fundamental strip. -/
noncomputable def mellinRightStripThreshold (a' : ℝ) (β : J → ℂ) : ℝ :=
  (insert a' (Finset.univ.image fun j : J ↦ (β j).re)).min' (Finset.insert_nonempty _ _)

/-- Function-level unfolding equation for `MeasureTheory.mellinRightStripThreshold`. -/
theorem mellinRightStripThreshold_def : mellinRightStripThreshold (J := J) = fun a' β ↦
    (insert a' (Finset.univ.image fun j : J ↦ (β j).re)).min' (Finset.insert_nonempty _ _) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinRightStripThreshold`. -/
@[simp, grind =]
theorem mellinRightStripThreshold_apply (a' : ℝ) (β : J → ℂ) :
    mellinRightStripThreshold a' β = (insert a' (Finset.univ.image fun j : J ↦ (β j).re)).min'
      (Finset.insert_nonempty _ _) := by rfl

/-- Characterization of `σ < mellinRightStripThreshold a' β`. -/
theorem lt_mellinRightStripThreshold_iff {a' σ : ℝ} {β : J → ℂ} :
    σ < mellinRightStripThreshold a' β ↔ σ < a' ∧ ∀ j : J, σ < (β j).re := by
  rw [mellinRightStripThreshold_apply, Finset.lt_min'_iff]; simp

end DirectMappingDefs

section DirectMappingTheorems

private lemma hasMellin_congr_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f₁ f₂ : ℝ → F} {s : ℂ} {v : F} (h : EqOn f₁ f₂ (Ioi 0)) (hf₁ : HasMellin f₁ s v) :
    HasMellin f₂ s v := by
  refine ⟨hf₁.1.congr_fun (fun t ht ↦ congr_arg _ (h ht)) measurableSet_Ioi, ?_⟩
  rw [← hf₁.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congr_arg _ (h ht).symm

private lemma hasMellin_finset_sum {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : Finset κ) {g : κ → ℝ → F} {v : κ → F} {s : ℂ}
    (hg : ∀ k ∈ S, HasMellin (g k) s (v k)) :
    HasMellin (fun t ↦ ∑ k ∈ S, g k t) s (∑ k ∈ S, v k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert k₀ S hk₀ ih =>
    have h0 := hg k₀ (Finset.mem_insert_self k₀ S)
    have hS := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have hadd := hasMellin_add h0.1 hS.1
    rw [h0.2, hS.2, ← Finset.sum_insert hk₀] at hadd
    exact hasMellin_congr_Ioi (f₁ := fun t ↦ g k₀ t + ∑ k ∈ S, g k t)
      (fun t _ ↦ (Finset.sum_insert (f := fun k ↦ g k t) hk₀).symm) hadd

private lemma locallyIntegrableOn_mellinSingularRemZero {F J : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fintype J] {f : ℝ → F} (hfc : LocallyIntegrableOn f (Ioi 0))
    (α : J → ℂ) (m : J → ℕ) (c : J → F) :
    LocallyIntegrableOn (mellinSingularRemZero f α m c) (Ioi 0) := by
  rw [mellinSingularRemZero_def]
  refine hfc.sub ((continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_of_forall_continuousAt fun t ht ↦ ?_).locallyIntegrableOn measurableSet_Ioi)
  have ht0 : t ≠ 0 := ne_of_gt ht
  exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht0)).mul
    ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0)).pow (m j))).smul
    continuousAt_const

private lemma locallyIntegrableOn_mellinSingularRemTop {F J : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Fintype J] {f : ℝ → F} (hfc : LocallyIntegrableOn f (Ioi 0))
    (β : J → ℂ) (m : J → ℕ) (d : J → F) :
    LocallyIntegrableOn (mellinSingularRemTop f β m d) (Ioi 0) :=
  locallyIntegrableOn_mellinSingularRemZero hfc (fun j ↦ -β j) m d

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {J : Type*} [Fintype J]

private lemma hasMellin_smul_const_vec {φ : ℝ → ℂ} {s z : ℂ} (hφ : HasMellin φ s z) (v : E) :
    HasMellin (fun t : ℝ ↦ φ t • v) s (z • v) := by
  have hcongr : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (φ t • v) = (((t : ℂ) ^ (s - 1) • φ t) • v) :=
    fun _ ↦ (smul_assoc _ _ _).symm
  refine ⟨IntegrableOn.congr_fun (hφ.1.smul_const v) (fun t _ ↦ (hcongr t).symm)
    measurableSet_Ioi, ?_⟩
  rw [mellin]; simp_rw [hcongr]; rw [integral_smul_const, ← mellin, hφ.2]

section DirectMappingLeft

variable {a b' : ℝ} {f : ℝ → E} {α : J → ℂ} {m : J → ℕ} {c : J → E}

/-- The regular part of `mellinMeromorphicLeft f α m c` is analytic on `verticalStrip b' a`. -/
theorem analyticOnNhd_mellinMeromorphicLeft_regularPart (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a)))
    (hrem_bot : mellinSingularRemZero f α m c =O[𝓝[>] 0] (· ^ (-b'))) :
    AnalyticOnNhd ℂ (fun s ↦ mellin ((Ioc 0 1).indicator (mellinSingularRemZero f α m c)) s +
      mellin ((Ioi 1).indicator f) s) (Complex.HadamardThreeLines.verticalStrip b' a) :=
  (analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_indicator_aux
      (locallyIntegrableOn_mellinSingularRemZero hfc α m c) measurableSet_Ioc)
    (isBigO_indicator_Ioc_atTop _ a) (isBigO_indicator_Ioc_nhdsGT_zero hrem_bot)).add
    (analyticOnNhd_mellin_verticalStrip (locallyIntegrableOn_indicator_aux hfc measurableSet_Ioi)
      (isBigO_indicator_Ioi_atTop hf_top) (isBigO_indicator_Ioi_nhdsGT_zero f b'))

/-- **Direct Mapping Theorem (leftward)**: `mellinMeromorphicLeft f α m c` is analytic on
`verticalStrip b' a \ Set.range (fun j ↦ -α j)`. -/
theorem analyticOnNhd_mellinMeromorphicLeft (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a)))
    (hrem_bot : mellinSingularRemZero f α m c =O[𝓝[>] 0] (· ^ (-b'))) :
    AnalyticOnNhd ℂ (mellinMeromorphicLeft f α m c)
      (Complex.HadamardThreeLines.verticalStrip b' a \ Set.range fun j : J ↦ -α j) := by
  rw [mellinMeromorphicLeft_def]
  refine ((analyticOnNhd_mellinMeromorphicLeft_regularPart hfc hf_top hrem_bot).mono
    sdiff_subset).add fun s hs ↦ ?_
  rw [mellinPolarSumZero_def]; refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  have hne : s + α j ≠ 0 := fun h ↦ hs.2 ⟨j, (eq_neg_of_add_eq_zero_left h).symm⟩
  exact (analyticAt_const.div ((analyticAt_id.add analyticAt_const).pow (m j + 1))
    (pow_ne_zero _ hne)).smul analyticAt_const

/-- On `verticalStrip (mellinLeftStripThreshold b' α) a`, `f` has Mellin transform
`mellinMeromorphicLeft f α m c s`. -/
theorem hasMellin_mellinMeromorphicLeft_on_strip (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a)))
    (hrem_bot : mellinSingularRemZero f α m c =O[𝓝[>] 0] (· ^ (-b')))
    {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip (mellinLeftStripThreshold b' α) a) :
    HasMellin f s (mellinMeromorphicLeft f α m c s) := by
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, mem_Ioo,
    mellinLeftStripThreshold_lt_iff] at hs
  obtain ⟨⟨hb', hα⟩, hsa⟩ := hs
  have hR := mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_aux (locallyIntegrableOn_mellinSingularRemZero hfc α m c)
      measurableSet_Ioc)
    (isBigO_indicator_Ioc_atTop _ a) hsa (isBigO_indicator_Ioc_nhdsGT_zero hrem_bot) hb'
  have hf1 := mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_aux hfc measurableSet_Ioi)
    (isBigO_indicator_Ioi_atTop hf_top) hsa (isBigO_indicator_Ioi_nhdsGT_zero f b') hb'
  have hpol : HasMellin (fun t : ℝ ↦ ∑ j : J,
      ((Ioc 0 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ α j * (Real.log u : ℂ) ^ m j) t) • c j)
      s (mellinPolarSumZero α m c s) := by
    rw [mellinPolarSumZero_apply]
    exact hasMellin_finset_sum Finset.univ fun j _ ↦ hasMellin_smul_const_vec
      (hasMellin_indicator_Ioc_cpow_mul_log_pow (α j) (m j)
        (by rw [Complex.add_re]; linarith [hα j])) (c j)
  have htot := hasMellin_add (hasMellin_add hR hf1).1 hpol.1
  rw [(hasMellin_add hR hf1).2, hpol.2, ← mellinMeromorphicLeft_apply] at htot
  refine hasMellin_congr_Ioi (fun t ht ↦ ?_) htot
  rcases le_or_gt t 1 with ht1 | ht1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩; have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht1
    simp [indicator_of_mem hmem, indicator_of_notMem hnot, mellinSingularRemZero_apply]
  · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ h.2.not_gt ht1; have hmem : t ∈ Ioi (1 : ℝ) := ht1
    simp [indicator_of_notMem hnot, indicator_of_mem hmem]

/-- Leftward continuation equality `mellinMeromorphicLeft f α m c s = mellin f s` on
`verticalStrip (mellinLeftStripThreshold b' α) a`. -/
theorem mellinMeromorphicLeft_eq_mellin (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_top : f =O[atTop] (· ^ (-a)))
    (hrem_bot : mellinSingularRemZero f α m c =O[𝓝[>] 0] (· ^ (-b')))
    {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip (mellinLeftStripThreshold b' α) a) :
    mellinMeromorphicLeft f α m c s = mellin f s :=
  (hasMellin_mellinMeromorphicLeft_on_strip hfc hf_top hrem_bot hs).2.symm

end DirectMappingLeft

section DirectMappingRight

variable {a' b : ℝ} {f : ℝ → E} {β : J → ℂ} {m : J → ℕ} {d : J → E}

/-- The regular part of `mellinMeromorphicRight f β m d` is analytic on `verticalStrip b a'`. -/
theorem analyticOnNhd_mellinMeromorphicRight_regularPart (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (hrem_top : mellinSingularRemTop f β m d =O[atTop] (· ^ (-a'))) :
    AnalyticOnNhd ℂ (fun s ↦ mellin ((Ioc 0 1).indicator f) s +
      mellin ((Ioi 1).indicator (mellinSingularRemTop f β m d)) s)
      (Complex.HadamardThreeLines.verticalStrip b a') :=
  (analyticOnNhd_mellin_verticalStrip (locallyIntegrableOn_indicator_aux hfc measurableSet_Ioc)
    (isBigO_indicator_Ioc_atTop f a') (isBigO_indicator_Ioc_nhdsGT_zero hf_bot)).add
    (analyticOnNhd_mellin_verticalStrip
      (locallyIntegrableOn_indicator_aux
        (locallyIntegrableOn_mellinSingularRemTop hfc β m d) measurableSet_Ioi)
      (isBigO_indicator_Ioi_atTop hrem_top) (isBigO_indicator_Ioi_nhdsGT_zero _ b))

/-- **Direct Mapping Theorem (rightward)**: `mellinMeromorphicRight f β m d` is analytic on
`verticalStrip b a' \ Set.range β`. -/
theorem analyticOnNhd_mellinMeromorphicRight (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (hrem_top : mellinSingularRemTop f β m d =O[atTop] (· ^ (-a'))) :
    AnalyticOnNhd ℂ (mellinMeromorphicRight f β m d)
      (Complex.HadamardThreeLines.verticalStrip b a' \ Set.range β) := by
  rw [mellinMeromorphicRight_def]
  refine ((analyticOnNhd_mellinMeromorphicRight_regularPart hfc hf_bot hrem_top).mono
    sdiff_subset).add fun s hs ↦ ?_
  rw [mellinPolarSumTop_def]; refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  have hne : β j - s ≠ 0 := fun h ↦ hs.2 ⟨j, sub_eq_zero.mp h⟩
  exact (analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow (m j + 1))
    (pow_ne_zero _ hne)).smul analyticAt_const

/-- On `verticalStrip b (mellinRightStripThreshold a' β)`, `f` has Mellin transform
`mellinMeromorphicRight f β m d s`. -/
theorem hasMellin_mellinMeromorphicRight_on_strip (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (hrem_top : mellinSingularRemTop f β m d =O[atTop] (· ^ (-a')))
    {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip b (mellinRightStripThreshold a' β)) :
    HasMellin f s (mellinMeromorphicRight f β m d s) := by
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, mem_Ioo,
    lt_mellinRightStripThreshold_iff] at hs
  obtain ⟨hbs, ha', hβ⟩ := hs
  have hf0 := mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_aux hfc measurableSet_Ioc)
    (isBigO_indicator_Ioc_atTop f a') ha' (isBigO_indicator_Ioc_nhdsGT_zero hf_bot) hbs
  have hR := mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_aux (locallyIntegrableOn_mellinSingularRemTop hfc β m d)
      measurableSet_Ioi)
    (isBigO_indicator_Ioi_atTop hrem_top) ha' (isBigO_indicator_Ioi_nhdsGT_zero _ b) hbs
  have hpol : HasMellin (fun t : ℝ ↦ ∑ j : J,
      ((Ioi 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-β j) * (Real.log u : ℂ) ^ m j) t) • d j)
      s (mellinPolarSumTop β m d s) := by
    rw [mellinPolarSumTop_apply]
    exact hasMellin_finset_sum Finset.univ fun j _ ↦ hasMellin_smul_const_vec
      (hasMellin_indicator_Ioi_cpow_neg_mul_log_pow (β j) (m j) (hβ j)) (d j)
  have htot := hasMellin_add (hasMellin_add hf0 hR).1 hpol.1
  rw [(hasMellin_add hf0 hR).2, hpol.2, ← mellinMeromorphicRight_apply] at htot
  refine hasMellin_congr_Ioi (fun t ht ↦ ?_) htot
  rcases le_or_gt t 1 with ht1 | ht1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩; have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht1
    simp [indicator_of_mem hmem, indicator_of_notMem hnot]
  · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ h.2.not_gt ht1; have hmem : t ∈ Ioi (1 : ℝ) := ht1
    simp [indicator_of_notMem hnot, indicator_of_mem hmem, mellinSingularRemTop_apply]

/-- Rightward continuation equality `mellinMeromorphicRight f β m d s = mellin f s` on
`verticalStrip b (mellinRightStripThreshold a' β)`. -/
theorem mellinMeromorphicRight_eq_mellin (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf_bot : f =O[𝓝[>] 0] (· ^ (-b)))
    (hrem_top : mellinSingularRemTop f β m d =O[atTop] (· ^ (-a')))
    {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip b (mellinRightStripThreshold a' β)) :
    mellinMeromorphicRight f β m d s = mellin f s :=
  (hasMellin_mellinMeromorphicRight_on_strip hfc hf_bot hrem_top hs).2.symm

end DirectMappingRight

end DirectMappingTheorems

/-! ### Canonical analytic and statistical-mechanical Mellin kernels -/

section CanonicalKernels

private lemma hasMellin_exp_neg {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) z (Complex.Gamma z) := by
  refine ⟨by simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hz, ?_⟩
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- For `0 < s.re < w.re`, `Complex.betaIntegral s (w - s)` equals
`Complex.Gamma s * Complex.Gamma (w - s) / Complex.Gamma w`. -/
theorem betaIntegral_sub_eq_Gamma_mul_Gamma_div_Gamma {s w : ℂ}
    (hs : 0 < s.re) (hsw : s.re < w.re) :
    Complex.betaIntegral s (w - s) =
      Complex.Gamma s * Complex.Gamma (w - s) / Complex.Gamma w := by
  have hw : 0 < w.re := hs.trans hsw
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (t := w - s) hs
    (by rw [Complex.sub_re]; linarith)
  rw [add_sub_cancel] at h; rw [h, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hw)]

/-- **Complex Euler Beta Mellin kernel**: for `0 < s.re < w.re`, `t ↦ (1 + (t : ℂ)) ^ (-w)` has
Mellin transform `Complex.Gamma s * Complex.Gamma (w - s) / Complex.Gamma w`. -/
theorem hasMellin_one_add_cpow_neg {s w : ℂ} (hs : 0 < s.re) (hsw : s.re < w.re) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-w)) s
      (Complex.Gamma s * Complex.Gamma (w - s) / Complex.Gamma w) := by
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hw : 0 < w.re := hs.trans hsw
  have hgs := hasMellin_exp_neg hs; have hgw := hasMellin_exp_neg hw
  have hgws := hasMellin_exp_neg (z := w - s) (by rw [Complex.sub_re]; linarith)
  have hcorr := hasMellin_mellinCorr (B := ContinuousLinearMap.mul ℂ ℂ) hgs.1 hgws.1
  rw [ContinuousLinearMap.mul_apply', hgs.2, hgws.2] at hcorr
  have hcorr_eq : EqOn (mellinCorr (ContinuousLinearMap.mul ℂ ℂ) w g g)
      (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (-w) * Complex.Gamma w) (Ioi 0) := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) •
        (ContinuousLinearMap.mul ℂ ℂ (g (x * t)) (g t)))
        (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • g ((1 + x) * t)) (Ioi 0) := fun t _ ↦ by
      dsimp only [g, ContinuousLinearMap.mul_apply']
      congr 1; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [mellinCorr_def, setIntegral_congr_fun measurableSet_Ioi hcongr]
    change mellin (fun t : ℝ ↦ g ((1 + x) * t)) w = _
    rw [mellin_comp_mul_left g w hx1, hgw.2, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hprod := hasMellin_congr_Ioi hcorr_eq hcorr
  have hne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  refine ⟨(hprod.1.div_const (Complex.Gamma w)).congr_fun
    (fun _ _ ↦ by dsimp only; rw [mul_div_cancel_right₀ _ hne]) measurableSet_Ioi, ?_⟩
  simpa only [mul_div_cancel_right₀ _ hne, hprod.2] using
    mellin_div_const (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (-w) * Complex.Gamma w) s (Complex.Gamma w)

/-- Value of `mellin (fun t ↦ (1 + (t : ℂ)) ^ (-w)) s` for `0 < s.re < w.re`. -/
theorem mellin_one_add_cpow_neg {s w : ℂ} (hs : 0 < s.re) (hsw : s.re < w.re) :
    mellin (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-w)) s =
      Complex.Gamma s * Complex.Gamma (w - s) / Complex.Gamma w :=
  (hasMellin_one_add_cpow_neg hs hsw).2

/-- **Complex Euler Beta Mellin kernel (`betaIntegral` form)**: for `0 < s.re < w.re`,
`t ↦ (1 + (t : ℂ)) ^ (-w)` has Mellin transform `Complex.betaIntegral s (w - s)`. -/
theorem hasMellin_one_add_cpow_neg_eq_betaIntegral {s w : ℂ}
    (hs : 0 < s.re) (hsw : s.re < w.re) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-w)) s (Complex.betaIntegral s (w - s)) := by
  rw [betaIntegral_sub_eq_Gamma_mul_Gamma_div_Gamma hs hsw]
  exact hasMellin_one_add_cpow_neg hs hsw

/-- **Euler reflection and Cauchy Mellin kernel (`HasMellin` form)**: for `0 < s.re < 1`,
`t ↦ (1 + (t : ℂ))⁻¹` has Mellin transform `π / sin (π * s)`. -/
theorem hasMellin_one_add_inv {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) s (Real.pi / Complex.sin (Real.pi * s)) := by
  have h := hasMellin_one_add_cpow_neg hs0 (by simpa using hs1 : s.re < (1 : ℂ).re)
  rw [Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub] at h
  simpa only [Complex.cpow_neg_one] using h

/-- Value of `mellin (fun t ↦ (1 + (t : ℂ))⁻¹) s` for `0 < s.re < 1`. -/
theorem mellin_one_add_inv {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) s = Real.pi / Complex.sin (Real.pi * s) :=
  (hasMellin_one_add_inv hs0 hs1).2

/-- **Bose--Einstein Mellin kernel (`HasMellin` form)**: for `1 < s.re`,
`t ↦ ((Real.exp t : ℂ) - 1)⁻¹` has Mellin transform `Complex.Gamma s * riemannZeta s`. -/
theorem hasMellin_exp_sub_one_inv {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) s (Complex.Gamma s * riemannZeta s) := by
  let a₁ : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hgs := hasMellin_exp_neg (zero_lt_one.trans hs)
  have hterm : ∀ n : ℕ, LSeries.term a₁ s n = 1 / (n : ℂ) ^ s := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
    · simp [a₁, hn]
  have ha₁_sum : LSeriesSummable a₁ s :=
    (Complex.summable_one_div_nat_cpow.mpr hs).congr fun n ↦ (hterm n).symm
  have ha₁_val : LSeries a₁ s = riemannZeta s := by
    rw [LSeries, tsum_congr hterm, ← zeta_eq_tsum_one_div_nat_cpow hs]
  have hgeom : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ a₁ n • g (n * t)) (((Real.exp t : ℂ) - 1)⁻¹) := fun t ht ↦ by
    have ht0 : 0 < t := ht; let r : ℂ := (Real.exp (-t) : ℂ)
    have hr_norm : ‖r‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
    have hshift : HasSum (fun k : ℕ ↦ a₁ (k + 1) • g ((k + 1 : ℕ) * t)) (r * (1 - r)⁻¹) := by
      refine ((hasSum_geometric_of_norm_lt_one hr_norm).mul_left r).congr_fun fun k ↦ ?_
      dsimp only [a₁, g, r]
      rw [ite_eq_right (Nat.succ_ne_zero k), one_smul, ← pow_succ', ← Complex.ofReal_pow,
        ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    have hmul : r * (Real.exp t : ℂ) = 1 := by
      dsimp only [r]
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have hval : r * (1 - r)⁻¹ = ((Real.exp t : ℂ) - 1)⁻¹ := by
      rw [show 1 - r = ((Real.exp t : ℂ) - 1) * r by rw [sub_mul, one_mul, mul_comm _ r, hmul],
        mul_inv, mul_comm ((Real.exp t : ℂ) - 1)⁻¹,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-t)))]
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a₁, ↓reduceIte, zero_smul,
      sub_zero]; rwa [← hval]
  have hmain := hasMellin_tsum_nat_smul_eq_lSeries_smul (a := a₁) rfl hgs.1 ha₁_sum
    (fun t ht ↦ (hgeom t ht).summable)
  rw [ha₁_val, hgs.2, smul_eq_mul, mul_comm] at hmain
  exact hasMellin_congr_Ioi (fun t ht ↦ (hgeom t ht).tsum_eq) hmain

/-- Value of `mellin (fun t ↦ ((Real.exp t : ℂ) - 1)⁻¹) s` for `1 < s.re`. -/
theorem mellin_exp_sub_one_inv {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) s = Complex.Gamma s * riemannZeta s :=
  (hasMellin_exp_sub_one_inv hs).2

/-- **Fermi--Dirac Mellin kernel**: for `1 < s.re`, `t ↦ ((Real.exp t : ℂ) + 1)⁻¹` has Mellin
transform `(1 - 2 ^ (1 - s)) * Complex.Gamma s * riemannZeta s`. -/
theorem hasMellin_exp_add_one_inv {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ ((Real.exp t : ℂ) + 1)⁻¹) s
      ((1 - (2 : ℂ) ^ (1 - s)) * Complex.Gamma s * riemannZeta s) := by
  let B : ℝ → ℂ := fun t ↦ ((Real.exp t : ℂ) - 1)⁻¹
  have hB := hasMellin_exp_sub_one_inv hs
  have hB2_conv : MellinConvergent (fun t : ℝ ↦ (2 : ℂ) • B (2 * t)) s :=
    ((MellinConvergent.comp_mul_left (a := 2) zero_lt_two).mpr hB.1).const_smul (2 : ℂ)
  have hsub := hasMellin_sub hB.1 hB2_conv
  have hpow2 : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hB2_val : mellin (fun t : ℝ ↦ (2 : ℂ) • B (2 * t)) s =
      (2 : ℂ) ^ (1 - s) * (Complex.Gamma s * riemannZeta s) := by
    rw [mellin_const_smul, mellin_comp_mul_left B s zero_lt_two, hB.2, Complex.ofReal_ofNat,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hpow2]
  rw [hB.2, hB2_val,
    show Complex.Gamma s * riemannZeta s - (2 : ℂ) ^ (1 - s) * (Complex.Gamma s * riemannZeta s) =
      (1 - (2 : ℂ) ^ (1 - s)) * Complex.Gamma s * riemannZeta s by ring] at hsub
  refine hasMellin_congr_Ioi (fun t ht ↦ ?_) hsub
  have ht0 : 0 < t := ht; let w : ℂ := (Real.exp t : ℂ)
  have hexp2 : (Real.exp (2 * t) : ℂ) - 1 = (w - 1) * (w + 1) := by
    have hmul : (Real.exp (2 * t) : ℂ) = w * w := by
      dsimp only [w]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hmul]; ring
  have h1 : w - 1 ≠ 0 := by
    dsimp only [w]; rw [sub_ne_zero, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
    exact (Real.one_lt_exp_iff.mpr ht0).ne'
  have h2 : w + 1 ≠ 0 := by dsimp only [w]; exact mod_cast (by positivity : 0 < Real.exp t + 1).ne'
  change (w - 1)⁻¹ - 2 * ((Real.exp (2 * t) : ℂ) - 1)⁻¹ = (w + 1)⁻¹
  rw [hexp2]; field_simp [h1, h2]; ring

/-- Value of `mellin (fun t ↦ ((Real.exp t : ℂ) + 1)⁻¹) s` for `1 < s.re`. -/
theorem mellin_exp_add_one_inv {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) + 1)⁻¹) s =
      (1 - (2 : ℂ) ^ (1 - s)) * Complex.Gamma s * riemannZeta s :=
  (hasMellin_exp_add_one_inv hs).2

end CanonicalKernels

/-! ### Non-vacuity and concrete evaluation witnesses -/

section Witnesses

/-- Concrete evaluation witness: `t ↦ (1 + (t : ℂ))⁻¹` has Mellin transform `π` at `s = 1 / 2`. -/
theorem hasMellin_one_add_inv_half :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) (1 / 2 : ℂ) Real.pi := by
  have h := hasMellin_one_add_inv (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hsin : Complex.sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rwa [hsin, div_one] at h

/-- Non-triviality witness: `mellin (fun t ↦ (1 + (t : ℂ))⁻¹) (1 / 2) ≠ 0`. -/
theorem mellin_one_add_inv_half_ne_zero :
    mellin (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) (1 / 2 : ℂ) ≠ 0 := by
  rw [hasMellin_one_add_inv_half.2]; exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Concrete evaluation witness: `t ↦ ((Real.exp t : ℂ) - 1)⁻¹` has Mellin transform
`riemannZeta 2` at `s = 2`. -/
theorem hasMellin_exp_sub_one_inv_two :
    HasMellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) 2 (riemannZeta 2) := by
  have h := hasMellin_exp_sub_one_inv (s := (2 : ℂ)) (by norm_num)
  have hG2 : Complex.Gamma 2 = 1 := by simp
  rwa [hG2, one_mul] at h

/-- Basel specialization: `mellin (fun t ↦ ((Real.exp t : ℂ) - 1)⁻¹) 2 = π ^ 2 / 6`. -/
theorem mellin_exp_sub_one_inv_two_eq :
    mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  rw [hasMellin_exp_sub_one_inv_two.2, riemannZeta_two]

/-- Non-triviality witness: `mellin (fun t ↦ ((Real.exp t : ℂ) - 1)⁻¹) 2 ≠ 0`. -/
theorem mellin_exp_sub_one_inv_two_ne_zero :
    mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) 2 ≠ 0 := by
  rw [mellin_exp_sub_one_inv_two_eq]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

/-- Concrete Direct Mapping witness on `Fin 2`: subtracting `1 + t` from `(Ioc 0 1).indicator
(fun t ↦ 1 + t + t ^ 2)` continues `mellin` meromorphically to `verticalStrip (-2) 1 \ {0, -1}`. -/
theorem analyticOnNhd_mellinMeromorphicLeft_fin2 :
    AnalyticOnNhd ℂ
      (mellinMeromorphicLeft ((Ioc 0 1).indicator fun t : ℝ ↦ (1 : ℂ) + t + (t : ℂ) ^ 2)
        (fun j : Fin 2 ↦ (j.val : ℂ)) (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ (1 : ℂ)))
      (Complex.HadamardThreeLines.verticalStrip (-2) 1 \
        Set.range fun j : Fin 2 ↦ -((j.val : ℕ) : ℂ)) := by
  let f : ℝ → ℂ := (Ioc 0 1).indicator fun t : ℝ ↦ (1 : ℂ) + t + (t : ℂ) ^ 2
  have hcont : Continuous fun t : ℝ ↦ (1 : ℂ) + t + (t : ℂ) ^ 2 := by fun_prop
  have hfc : LocallyIntegrableOn f (Ioi 0) :=
    locallyIntegrableOn_indicator_aux (hcont.locallyIntegrable.locallyIntegrableOn _)
      measurableSet_Ioc
  have hrem_bot : mellinSingularRemZero f (fun j : Fin 2 ↦ (j.val : ℂ))
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ (1 : ℂ)) =O[𝓝[>] 0] (· ^ (-(-2 : ℝ))) := by
    refine IsBigO.of_bound 1 (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hrem : mellinSingularRemZero f (fun j : Fin 2 ↦ (j.val : ℂ))
        (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ (1 : ℂ)) t = (t : ℂ) ^ 2 := by
      rw [mellinSingularRemZero_apply, show f t = (1 : ℂ) + t + (t : ℂ) ^ 2 from
        indicator_of_mem ht _, Fin.sum_univ_two]
      simp only [Fin.val_zero, CharP.cast_eq_zero, Complex.cpow_zero, pow_zero, smul_eq_mul,
        mul_one, Fin.val_one, Nat.cast_one, Complex.cpow_one]; ring
    rw [hrem, one_mul, neg_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_two]
  exact analyticOnNhd_mellinMeromorphicLeft hfc (isBigO_indicator_Ioc_atTop _ 1) hrem_bot

end Witnesses

end MeasureTheory
