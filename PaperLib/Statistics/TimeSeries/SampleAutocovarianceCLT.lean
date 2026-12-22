module

public import PaperLib.Statistics.TimeSeries.SampleAutocovarianceConsistency
public import PaperLib.Probability.CentralLimitTheorem.MultivariateMDependent

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Moments.Variance

/-!
# Multivariate Central Limit Theorem for Sample Autocovariances

This module proves the multivariate central limit theorem for sample autocovariances of causal
linear processes $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$ driven by i.i.d. zero-mean innovations
$\{Z_t\}_{t \in \mathbb{Z}}$ with finite fourth moment and $\ell^1$-summable filter coefficients
$\sum_{j=0}^\infty |\psi_j| < \infty$ (Brockwell and Davis, *Time Series: Theory and Methods*,
Theorem 7.2.1), together with Bartlett's autocovariance matrix limit, positive semidefiniteness,
and non-vacuity and sharpness witnesses, all verified under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.tendsto_bartlettAutocovCovMatrix_maTrunc`: entrywise convergence of the
  finite-order moving-average Bartlett autocovariance matrices to
  `ProbabilityTheory.bartlettAutocovCovMatrix K γ η`.
- `ProbabilityTheory.posSemidef_bartlettAutocovCovMatrix`: positive semidefiniteness of
  `ProbabilityTheory.bartlettAutocovCovMatrix K γ η` for any $\ell^1$ causal linear process with
  i.i.d. finite-fourth-moment innovations.
- `ProbabilityTheory.tendstoInDistribution_sqrt_mul_linearSampleAutocov`: multivariate central limit
  theorem for `ProbabilityTheory.linearSampleAutocov` with asymptotic covariance matrix
  `ProbabilityTheory.bartlettAutocovCovMatrix K γ η`.
- `ProbabilityTheory.exists_nontrivial_bartlettAutocovCLT_witness`,
  `ProbabilityTheory.exists_nontrivial_zero_filter_bartlettAutocov_witness`: non-vacuity and
  zero-variance sharpness witnesses on $\mathbb{Z} \to \mathrm{Bool}$.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Private i.i.d., Truncation, and Measurable-Version Helpers -/

section PrivateHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma iid_memLp_four {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mem4 : MemLp (Z 0) 4 μ) (t : ℤ) :
    MemLp (Z t) 4 μ :=
  (hZ_ident t).symm.memLp_snd hZ_mem4

private lemma iid_memLp_two {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mem4 : MemLp (Z 0) 4 μ) (t : ℤ) :
    MemLp (Z t) 2 μ :=
  (iid_memLp_four hZ_ident hZ_mem4 t).mono_exponent (by norm_num)

private lemma iid_isWhiteNoise {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  refine ⟨iid_memLp_two hZ_ident hZ_mem4, fun t ↦ (hZ_ident t).integral_eq.trans hZ_mean,
    fun t ↦ (hZ_ident t).variance_eq.trans hZ_var, fun t s hts ↦ ?_⟩
  exact (hZ_indep.indepFun hts).covariance_eq_zero
    (iid_memLp_two hZ_ident hZ_mem4 t) (iid_memLp_two hZ_ident hZ_mem4 s)

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 2) 2 μ := by
  change MemLp (f ^ 2) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)]
  have h4 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at h4
  refine h4.congr (.of_forall fun ω ↦ ?_)
  have habs : |f ω| ^ (4 : ℕ) = (f ω ^ 2) ^ 2 := by
    calc |f ω| ^ (4 : ℕ) = (|f ω| ^ 2) ^ 2 := by ring
      _ = (f ω ^ 2) ^ 2 := by rw [sq_abs]
  exact_mod_cast habs

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_mul_of_memLp_four {f g : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  change MemLp (f * g) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  refine (((memLp_two_sq_of_memLp_four hf).integrable_sq.add
    (memLp_two_sq_of_memLp_four hg).integrable_sq).mul_const (1 / 2)).mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]

private lemma causalLinearProcess_memLp_four {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (t : ℤ) :
    MemLp (causalLinearProcess ψ Z t) 4 μ :=
  (eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ t).2

private lemma causalLinearProcess_mul_memLp_two {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) {α β : ℕ → ℝ}
    (hα : Summable (fun k : ℕ ↦ |α k|)) (hβ : Summable (fun k : ℕ ↦ |β k|)) (t s : ℤ) :
    MemLp (fun ω ↦ causalLinearProcess α Z t ω * causalLinearProcess β Z s ω) 2 μ :=
  memLp_two_mul_of_memLp_four
    (causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα t)
    (causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hβ s)

private lemma autocovariance_causalLinearProcess_eq_integral_mul {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) {ψ : ℕ → ℝ}
    (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (i : ℤ) :
    autocovariance (causalLinearProcess ψ Z) μ i =
      ∫ ω, causalLinearProcess ψ Z 0 ω * causalLinearProcess ψ Z i ω ∂μ := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  rw [autocovariance_apply, covariance_comm,
    covariance_eq_sub (hWN.memLp_causalLinearProcess hψ 0)
      (hWN.memLp_causalLinearProcess hψ i),
    hWN.integral_causalLinearProcess_eq_zero hψ 0,
    hWN.integral_causalLinearProcess_eq_zero hψ i, mul_zero, sub_zero]
  rfl

omit [IsProbabilityMeasure μ] in
private lemma measurable_iid_copy {Z : ℤ → Ω → ℝ} {σSq η : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2) :
    ∃ Z' : ℤ → Ω → ℝ,
      (∀ t : ℤ, Measurable (Z' t)) ∧ (∀ t : ℤ, Z t =ᵐ[μ] Z' t) ∧
      iIndepFun Z' μ ∧ (∀ t : ℤ, IdentDistrib (Z' t) (Z' 0) μ μ) ∧
      (∫ ω, Z' 0 ω ∂μ = 0) ∧ Var[Z' 0; μ] = σSq ∧ MemLp (Z' 0) 4 μ ∧
      (∫ ω, (Z' 0 ω) ^ 4 ∂μ - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2) := by
  let Z' : ℤ → Ω → ℝ := fun t ↦ ((hZ_ident t).aemeasurable_fst).mk (Z t)
  have hZ'_ae : ∀ t : ℤ, Z t =ᵐ[μ] Z' t := fun t ↦ ((hZ_ident t).aemeasurable_fst).ae_eq_mk
  refine ⟨Z', fun t ↦ ((hZ_ident t).aemeasurable_fst).measurable_mk, hZ'_ae,
    (iIndepFun_congr hZ'_ae).mp hZ_indep, fun t ↦ ?_,
    (integral_congr_ae (hZ'_ae 0)).symm.trans hZ_mean,
    (variance_congr (hZ'_ae 0).symm).trans hZ_var, hZ_mem4.ae_eq (hZ'_ae 0), ?_⟩
  · exact ((IdentDistrib.of_ae_eq ((hZ_ident t).aemeasurable_fst).measurable_mk.aemeasurable
      (hZ'_ae t).symm).trans (hZ_ident t)).trans
      (IdentDistrib.of_ae_eq (hZ_ident 0).aemeasurable_fst (hZ'_ae 0))
  · have h4 : (fun ω ↦ (Z' 0 ω) ^ 4) =ᵐ[μ] fun ω ↦ (Z 0 ω) ^ 4 :=
      (hZ'_ae 0).symm.mono fun _ hω ↦ by dsimp only; rw [hω]
    rwa [integral_congr_ae h4]

private lemma tendsto_tsum_abs_tailFilter {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) :
    Tendsto (fun M : ℕ ↦ ∑' j : ℕ, |tailFilter ψ M j|) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦ ∑' j : ℕ, |tailFilter ψ M j|) =
      fun M : ℕ ↦ (∑' j : ℕ, |ψ j|) - ∑ j ∈ Finset.range (M + 1), |ψ j| := by
    ext M
    have hsplit := hψ.sum_add_tsum_nat_add (M + 1)
    have hsub : (fun j : ℕ ↦ |tailFilter ψ M j|) = fun j ↦ if M < j then |ψ j| else 0 := by
      ext j; rw [tailFilter_apply]; split_ifs <;> simp
    have hss : Summable (fun j : ℕ ↦ if M < j then |ψ j| else 0) := by
      simpa only [← hsub] using summable_abs_tailFilter hψ M
    have hsum_eq := hss.sum_add_tsum_nat_add (M + 1)
    have hzero : ∑ j ∈ Finset.range (M + 1), (if M < j then |ψ j| else (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [show ¬ M < j by simp only [Finset.mem_range] at hj; omega]
    have hpos : (fun k : ℕ ↦ if M < k + (M + 1) then |ψ (k + (M + 1))| else 0) =
        fun k ↦ |ψ (k + (M + 1))| := by
      ext k; simp [show M < k + (M + 1) by omega]
    rw [hsub, ← hsum_eq, hzero, zero_add, hpos] at *
    linarith
  rw [heq]
  have hlim : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1), |ψ j|) atTop
      (𝓝 (∑' j : ℕ, |ψ j|)) := hψ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, |ψ j|)).sub hlim

omit [IsProbabilityMeasure μ] in
private lemma causalLinearProcess_ae_eq_of_ae_eq {Z Z' : ℤ → Ω → ℝ}
    (hZ_ae : ∀ t : ℤ, Z t =ᵐ[μ] Z' t) (α : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t : ℤ, causalLinearProcess α Z t ω = causalLinearProcess α Z' t ω := by
  filter_upwards [ae_all_iff.mpr hZ_ae] with ω hω t
  simp only [causalLinearProcess_apply]
  exact tsum_congr fun j ↦ by rw [hω (t - (j : ℤ))]

omit [IsProbabilityMeasure μ] in
private lemma autocovariance_causalLinearProcess_eq_of_ae_eq {Z Z' : ℤ → Ω → ℝ}
    (hZ_ae : ∀ t : ℤ, Z t =ᵐ[μ] Z' t) (α : ℕ → ℝ) (h : ℤ) :
    autocovariance (causalLinearProcess α Z) μ h =
      autocovariance (causalLinearProcess α Z') μ h := by
  have hae := causalLinearProcess_ae_eq_of_ae_eq hZ_ae α
  exact TauCeti.covariance_congr_ae (hae.mono fun _ hω ↦ hω h) (hae.mono fun _ hω ↦ hω 0)

omit [IsProbabilityMeasure μ] in
private lemma memLp_euclideanSpace_toLp {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i : ι, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ f i ω) 2 μ := by
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i : ι ↦ f i ω
  have hmeas : AEStronglyMeasurable S μ :=
    ((EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aestronglyMeasurable.aemeasurable))
      |>.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : (fun ω ↦ ‖S ω‖ ^ 2) = fun ω ↦ ∑ i : ι, (f i ω) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]
  rw [hsq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

private lemma summable_mul_shift_int {f : ℤ → ℝ}
    (hf2 : Summable (fun r : ℤ ↦ f r ^ 2)) (a b : ℤ) :
    Summable (fun r : ℤ ↦ f (r + a) * f (r + b)) := by
  have ha : Summable (fun r : ℤ ↦ f (r + a) ^ 2) := hf2.comp_injective fun _ _ h ↦ by omega
  have hb : Summable (fun r : ℤ ↦ f (r + b) ^ 2) := hf2.comp_injective fun _ _ h ↦ by omega
  refine Summable.of_norm_bounded ((ha.add hb).mul_left (1 / 2)) fun r ↦ ?_
  rw [Real.norm_eq_abs]; rcases le_or_gt 0 (f (r + a) * f (r + b)) with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f (r + a) - f (r + b))]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (f (r + a) + f (r + b))]

end PrivateHelpers

/-! ### 2. Convergence and Positive Semidefiniteness of Bartlett Autocovariance Matrices -/

section BartlettAutocovPSD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma tendsto_autocovariance_maTrunc {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (h : ℤ) :
    Tendsto (fun M : ℕ ↦ autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ h)
      atTop (𝓝 (autocovariance (causalLinearProcess ψ Z) μ h)) := by
  have hsum_abs : Summable (fun k : ℕ ↦ |ψ k| * |ψ (k + h.natAbs)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left (hψ.le_tsum (k + h.natAbs) fun _ _ ↦ abs_nonneg _)
        (abs_nonneg _)) (hψ.mul_right _)
  have ht : Tendsto (fun M : ℕ ↦
      ∑' k : ℕ, maTruncFilter ψ M k * maTruncFilter ψ M (k + h.natAbs)) atTop
      (𝓝 (∑' k : ℕ, ψ k * ψ (k + h.natAbs))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_abs (fun k ↦ ?_) (.of_forall fun M k ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k + h.natAbs)] with M hM
      simp [maTruncFilter_apply, show k ≤ M by omega, show k + h.natAbs ≤ M by omega]
    · rw [Real.norm_eq_abs, abs_mul, maTruncFilter_apply, maTruncFilter_apply]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _) <;> · split_ifs <;> simp [abs_nonneg]
  have heq : (fun M : ℕ ↦ autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ h) =
      fun M : ℕ ↦ σSq * ∑' k : ℕ, maTruncFilter ψ M k * maTruncFilter ψ M (k + h.natAbs) :=
    funext fun M ↦ hZ.autocovariance_causalLinearProcess_eq (summable_abs_maTruncFilter ψ M) h
  rw [heq, hZ.autocovariance_causalLinearProcess_eq hψ h]
  exact ht.const_mul σSq

/-- Entrywise convergence of the finite-order moving-average Bartlett autocovariance matrices to
`ProbabilityTheory.bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess ψ Z) μ) η` as
the truncation order tends to infinity. -/
theorem tendsto_bartlettAutocovCovMatrix_maTrunc
    {Z : ℤ → Ω → ℝ} {σSq η : ℝ} (hZ : IsWhiteNoise Z σSq μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (K : ℕ) (i j : Fin (K + 1)) :
    Tendsto (fun M : ℕ ↦
        bartlettAutocovCovMatrix K
          (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ) η i j)
      atTop
      (𝓝 (bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess ψ Z) μ) η i j)) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let absψ : ℕ → ℝ := fun k ↦ |ψ k|
  have habsψ : Summable (fun k : ℕ ↦ |absψ k|) := by simpa [absψ] using hψ
  let γabs : ℤ → ℝ := autocovariance (causalLinearProcess absψ rademacherCoordProcess) μrad
  have hWN_rad := isWhiteNoise_rademacherCoordProcess
  have hws_abs := hWN_rad.isWeaklyStationary_causalLinearProcess habsψ
  have hγabs_sum : Summable (fun r : ℤ ↦ |γabs r|) :=
    summable_abs_autocovariance_causalLinearProcess hWN_rad habsψ
  have hγabs_eq (h : ℤ) : γabs h = ∑' k : ℕ, |ψ k| * |ψ (k + h.natAbs)| := by
    dsimp only [γabs]; rw [hWN_rad.autocovariance_causalLinearProcess_eq habsψ h, one_mul]
  have hγabs_nn (h : ℤ) : 0 ≤ γabs h := by
    rw [hγabs_eq]; exact tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let g : ℤ → ℝ := fun h ↦ σSq * γabs h
  have hg_sum : Summable g :=
    (hγabs_sum.congr fun r ↦ abs_of_nonneg (hγabs_nn r)).mul_left σSq
  have hg_le_zero (h : ℤ) : g h ≤ g 0 := by
    have hle : γabs h ≤ γabs 0 := by
      have ha : |γabs h| ≤ γabs 0 := hws_abs.abs_autocovariance_le h
      rwa [abs_of_nonneg (hγabs_nn h)] at ha
    exact mul_le_mul_of_nonneg_left hle hZ.sigmaSq_nonneg
  have hM_le (M : ℕ) (h : ℤ) :
      |autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ h| ≤ g h := by
    rw [hZ.autocovariance_causalLinearProcess_eq (summable_abs_maTruncFilter ψ M) h,
      abs_mul, abs_of_nonneg hZ.sigmaSq_nonneg, show g h = σSq * γabs h from rfl, hγabs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hZ.sigmaSq_nonneg
    have hsum_bd : Summable (fun k : ℕ ↦ |ψ k| * |ψ (k + h.natAbs)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ mul_le_mul_of_nonneg_left (hψ.le_tsum (k + h.natAbs) fun _ _ ↦ abs_nonneg _)
          (abs_nonneg _)) (hψ.mul_right _)
    have hsumM : Summable (fun k : ℕ ↦ ‖maTruncFilter ψ M k * maTruncFilter ψ M (k + h.natAbs)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, maTruncFilter_apply, maTruncFilter_apply]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _) <;> · split_ifs <;> simp [abs_nonneg])
        hsum_bd
    refine (norm_tsum_le_tsum_norm hsumM).trans (hsumM.tsum_le_tsum (fun k ↦ ?_) hsum_bd)
    rw [Real.norm_eq_abs, abs_mul, maTruncFilter_apply, maTruncFilter_apply]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _) <;> · split_ifs <;> simp [abs_nonneg]
  have hbound_sum : Summable (fun r : ℤ ↦ g r * g 0 + g 0 * g (r - (i : ℤ))) :=
    (hg_sum.mul_right (g 0)).add
      (((Equiv.subRight (i : ℤ)).summable_iff.mpr hg_sum).mul_left (g 0))
  have htsum_tend : Tendsto (fun M : ℕ ↦
      ∑' r : ℤ, (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ r *
          autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r - (i : ℤ) + (j : ℤ)) +
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r + (j : ℤ)) *
          autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r - (i : ℤ))))
      atTop
      (𝓝 (∑' r : ℤ, (autocovariance (causalLinearProcess ψ Z) μ r *
          autocovariance (causalLinearProcess ψ Z) μ (r - (i : ℤ) + (j : ℤ)) +
        autocovariance (causalLinearProcess ψ Z) μ (r + (j : ℤ)) *
          autocovariance (causalLinearProcess ψ Z) μ (r - (i : ℤ))))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun r ↦ ?_) (.of_forall fun M r ↦ ?_)
    · exact ((tendsto_autocovariance_maTrunc hZ hψ r).mul
        (tendsto_autocovariance_maTrunc hZ hψ (r - (i : ℤ) + (j : ℤ)))).add
        ((tendsto_autocovariance_maTrunc hZ hψ (r + (j : ℤ))).mul
          (tendsto_autocovariance_maTrunc hZ hψ (r - (i : ℤ))))
    · rw [Real.norm_eq_abs]
      have hg_nn (h : ℤ) : 0 ≤ g h := mul_nonneg hZ.sigmaSq_nonneg (hγabs_nn h)
      have h1 : |autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ r *
          autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ
            (r - (i : ℤ) + (j : ℤ))| ≤ g r * g 0 := by
        rw [abs_mul]
        exact (mul_le_mul (hM_le M r) (hM_le M _) (abs_nonneg _) (hg_nn r)).trans
          (mul_le_mul_of_nonneg_left (hg_le_zero _) (hg_nn r))
      have h2 : |autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r + (j : ℤ)) *
          autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r - (i : ℤ))| ≤
          g 0 * g (r - (i : ℤ)) := by
        rw [abs_mul]
        exact (mul_le_mul (hM_le M _) (hM_le M (r - (i : ℤ))) (abs_nonneg _) (hg_nn _)).trans
          (mul_le_mul_of_nonneg_right (hg_le_zero _) (hg_nn _))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hfront_tend := ((tendsto_autocovariance_maTrunc hZ hψ (i : ℤ)).const_mul (η - 3)).mul
    (tendsto_autocovariance_maTrunc hZ hψ (j : ℤ))
  simp_rw [bartlettAutocovCovMatrix_apply]
  exact hfront_tend.add htsum_tend

private lemma memLp_truncLagVec {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) (ψ : ℕ → ℝ) (M K : ℕ) (t : ℤ) :
    MemLp (truncLagVec ψ Z μ M K t) 2 μ := by
  rw [truncLagVec_def]
  exact memLp_euclideanSpace_toLp fun i ↦
    (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter ψ M) (summable_abs_maTruncFilter ψ M) t (t + (i : ℤ))).sub
      (memLp_const _)

private lemma integral_truncLagVec_eq_zero {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) (ψ : ℕ → ℝ) (M K : ℕ) :
    ∫ ω, truncLagVec ψ Z μ M K 0 ω ∂μ = 0 := by
  have hL2 := memLp_truncLagVec hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 ψ M K 0
  ext i
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hL2.integrable one_le_two)
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, truncLagVec ψ Z μ M K 0 ω ∂μ) = 0
  rw [← hcomm]
  have hpt : (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (truncLagVec ψ Z μ M K 0 ω)) =
      fun ω ↦ causalLinearProcess (maTruncFilter ψ M) Z 0 ω *
        causalLinearProcess (maTruncFilter ψ M) Z (i : ℤ) ω -
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (i : ℤ) := by
    ext ω; simp [truncLagVec_apply]
  have hmem := causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
    (summable_abs_maTruncFilter ψ M) (summable_abs_maTruncFilter ψ M) 0 (i : ℤ)
  rw [hpt, integral_sub (hmem.integrable one_le_two) (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul,
    autocovariance_causalLinearProcess_eq_integral_mul hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter ψ M) (i : ℤ), sub_self]

/-- Positive semidefiniteness of the asymptotic sample autocovariance matrix
`ProbabilityTheory.bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess ψ Z) μ) η` for
any $\ell^1$ causal linear process driven by i.i.d. zero-mean finite-fourth-moment innovations. -/
theorem posSemidef_bartlettAutocovCovMatrix
    {Z : ℤ → Ω → ℝ} {σSq η : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (K : ℕ) :
    (bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess ψ Z) μ) η).PosSemidef := by
  obtain ⟨Z', hZ'_meas, hZ'_ae, hZ'_indep, hZ'_ident, hZ'_mean, hZ'_var, hZ'_mem4, hZ'_η⟩ :=
    measurable_iid_copy hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hη
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hws := hWN.isWeaklyStationary_causalLinearProcess hψ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_bartlettAutocovCovMatrix K
    hws.autocovariance_neg (summable_sq_autocovariance_causalLinearProcess hWN hψ) η) fun x ↦ ?_
  have hVM_psd (M : ℕ) :
      (bartlettAutocovCovMatrix K
        (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ) η).PosSemidef := by
    rw [show autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ =
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z') μ from
      funext fun h ↦ autocovariance_causalLinearProcess_eq_of_ae_eq hZ'_ae (maTruncFilter ψ M) h]
    exact posSemidef_sum_cov_Icc_of_isMDependentProcess
      (isIntStationaryProcess_truncLagVec hZ'_meas hZ'_indep hZ'_ident ψ M K)
      (isMDependentProcess_truncLagVec hZ'_meas hZ'_indep ψ M K)
      (memLp_truncLagVec hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 ψ M K 0)
      _ (fun a b ↦ (sum_cov_truncLagVec_entry_eq hZ'_indep hZ'_ident hZ'_mean
        hZ'_var hZ'_mem4 hZ'_η ψ M K a b).symm)
  have htend : Tendsto (fun M : ℕ ↦
      star x ⬝ᵥ (bartlettAutocovCovMatrix K
        (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ) η).mulVec x)
      atTop (𝓝 (star x ⬝ᵥ (bartlettAutocovCovMatrix K
        (autocovariance (causalLinearProcess ψ Z) μ) η).mulVec x)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((tendsto_bartlettAutocovCovMatrix_maTrunc hWN hψ (η := η) K i j).mul_const
        (x j)).const_mul (x i)
  exact ge_of_tendsto htend (.of_forall fun M ↦ (hVM_psd M).dotProduct_mulVec_nonneg x)

end BartlettAutocovPSD

/-! ### 3. Multivariate Sample Autocovariance Central Limit Theorem -/

section SampleAutocovarianceCLT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma norm_charFun_map_sub_le {A B : Ω → ℝ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (θ : ℝ) :
    ‖charFun (μ.map A) θ - charFun (μ.map B) θ‖ ≤ |θ| * √(∫ ω, (A ω - B ω) ^ 2 ∂μ) := by
  have hcont1 : Continuous fun x : ℝ ↦ (θ : ℂ) * (x : ℂ) * Complex.I := by fun_prop
  have hcont2 : Continuous fun x : ℝ ↦ (x : ℂ) * (θ : ℂ) * Complex.I := by fun_prop
  have hint (W : Ω → ℝ) (hW : MemLp W 2 μ) :
      Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (W ω : ℂ) * Complex.I)) μ :=
    Integrable.of_bound ((Complex.continuous_exp.comp hcont1).aemeasurable.comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [show (θ : ℂ) * (W ω : ℂ) * Complex.I = ((θ * W ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real θ, charFun_apply_real θ,
    integral_map hA.aemeasurable (by fun_prop), integral_map hB.aemeasurable (by fun_prop),
    ← integral_sub (hint A hA) (hint B hB)]
  simp_rw [mul_comm (θ : ℂ)]
  have hdiff_mem : MemLp (fun ω ↦ A ω - B ω) 2 μ := hA.sub hB
  calc ‖∫ ω, (Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I) -
          Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I)) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I) -
          Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |θ| * |A ω - B ω| ∂μ := by
        have hae1 : AEStronglyMeasurable
            (fun ω ↦ Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I) -
              Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I)) μ :=
          (((Complex.continuous_exp.comp hcont2).aemeasurable.comp_aemeasurable hA.aemeasurable).sub
            ((Complex.continuous_exp.comp hcont2).aemeasurable.comp_aemeasurable
              hB.aemeasurable)).aestronglyMeasurable
        refine integral_mono_ae (Integrable.of_bound hae1.norm 2 (.of_forall fun ω ↦ ?_))
          ((hdiff_mem.integrable one_le_two).norm.const_mul |θ|) (.of_forall fun ω ↦ ?_)
        · rw [Real.norm_eq_abs, abs_norm]
          calc ‖Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I) -
                  Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I)‖
              ≤ ‖Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I)‖ +
                  ‖Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [show (A ω : ℂ) * (θ : ℂ) * Complex.I =
                    ((A ω * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I,
                  show (B ω : ℂ) * (θ : ℂ) * Complex.I =
                    ((B ω * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]; norm_num
        · dsimp only
          rw [show Complex.exp ((A ω : ℂ) * (θ : ℂ) * Complex.I) -
              Complex.exp ((B ω : ℂ) * (θ : ℂ) * Complex.I) =
              Complex.exp (((B ω * θ : ℝ) : ℂ) * Complex.I) *
                (Complex.exp ((((A ω - B ω) * θ : ℝ) : ℂ) * Complex.I) - 1) by
            rw [show A ω = B ω + (A ω - B ω) by ring]
            push_cast; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring,
            norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            mul_comm (↑((A ω - B ω) * θ)) Complex.I]
          exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (A ω - B ω) * θ)).trans_eq
            (by rw [Real.norm_eq_abs, abs_mul, mul_comm])
    _ = |θ| * ∫ ω, |A ω - B ω| ∂μ := integral_const_mul _ _
    _ ≤ |θ| * √(∫ ω, (A ω - B ω) ^ 2 ∂μ) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (abs_nonneg _)
        have hsq : Integrable (fun ω ↦ |A ω - B ω| ^ 2) μ := by
          simpa only [sq_abs] using hdiff_mem.integrable_sq
        simpa only [sq_abs] using hsq.abs_integral_le_sqrt_integral_sq (by simp)

omit [IsProbabilityMeasure μ] in
private lemma integral_sq_inner_sub_le {K : ℕ} {f g : Ω → EuclideanSpace ℝ (Fin (K + 1))}
    (hf : ∀ i : Fin (K + 1), MemLp (fun ω ↦ f ω i) 2 μ)
    (hg : ∀ i : Fin (K + 1), MemLp (fun ω ↦ g ω i) 2 μ)
    (u : EuclideanSpace ℝ (Fin (K + 1))) {B : ℝ}
    (hB : ∀ i : Fin (K + 1), ∫ ω, (f ω i - g ω i) ^ 2 ∂μ ≤ B) :
    ∫ ω, ⟪f ω - g ω, u⟫ ^ 2 ∂μ ≤ ‖u‖ ^ 2 * ((K + 1 : ℝ) * B) := by
  have hint_i (i : Fin (K + 1)) : Integrable (fun ω ↦ (f ω i - g ω i) ^ 2) μ :=
    ((hf i).sub (hg i)).integrable_sq
  have hpt (ω : Ω) : ⟪f ω - g ω, u⟫ ^ 2 ≤ ‖u‖ ^ 2 * ∑ i : Fin (K + 1), (f ω i - g ω i) ^ 2 := by
    have hcs := abs_real_inner_le_norm (f ω - g ω) u
    have hsq : ⟪f ω - g ω, u⟫ ^ 2 ≤ (‖f ω - g ω‖ * ‖u‖) ^ 2 :=
      sq_abs ⟪f ω - g ω, u⟫ ▸ sq_le_sq.mpr (by
        rwa [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq (f ω - g ω), mul_comm _ (‖u‖ ^ 2)] at hsq
    simpa only [PiLp.sub_apply] using hsq
  have hsub_in : MemLp (fun ω ↦ ⟪f ω - g ω, u⟫) 2 μ := by
    have heq : (fun ω ↦ ⟪f ω - g ω, u⟫) = ⇑(innerSL ℝ u) ∘ fun ω ↦ f ω - g ω := by
      ext ω; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ u).comp_memLp'
      ((memLp_euclideanSpace_toLp hf).sub (memLp_euclideanSpace_toLp hg))
  calc ∫ ω, ⟪f ω - g ω, u⟫ ^ 2 ∂μ
      ≤ ∫ ω, ‖u‖ ^ 2 * ∑ i : Fin (K + 1), (f ω i - g ω i) ^ 2 ∂μ :=
        integral_mono hsub_in.integrable_sq
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) hpt
    _ = ‖u‖ ^ 2 * ∑ i : Fin (K + 1), ∫ ω, (f ω i - g ω i) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    _ ≤ ‖u‖ ^ 2 * ∑ _ : Fin (K + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i) (sq_nonneg _)
    _ = ‖u‖ ^ 2 * ((K + 1 : ℝ) * B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

/-- **Multivariate central limit theorem for sample autocovariances** (Brockwell–Davis): for any
$\ell^1$ causal linear process $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$ driven by i.i.d. zero-mean
innovations with variance $\sigma^2$, finite fourth moment, and kurtosis $\eta$ satisfying
$\mathbb{E}[Z_0^4] - 3\sigma^4 = (\eta - 3)\sigma^4$, the normalized sample autocovariance vector
$\sqrt{N}(\hat{\gamma}_N(i) - \gamma_X(i))_{i=0}^K$ converges in distribution to any centered
multivariate Gaussian vector with covariance matrix `bartlettAutocovCovMatrix K γ_X η`. -/
theorem tendstoInDistribution_sqrt_mul_linearSampleAutocov
    {Z : ℤ → Ω → ℝ} {σSq η : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    {K : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin (K + 1))}
    (hW : HasLaw W (multivariateGaussian 0
      (bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess ψ Z) μ) η)) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (K + 1) ↦
        linearSampleAutocov (causalLinearProcess ψ Z) N i.val ω -
          autocovariance (causalLinearProcess ψ Z) μ (i.val : ℤ))
      atTop W (fun _ ↦ μ) P' := by
  obtain ⟨Z', hZ'_meas, hZ'_ae, hZ'_indep, hZ'_ident, hZ'_mean, hZ'_var, hZ'_mem4, hZ'_η⟩ :=
    measurable_iid_copy hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hη
  let X := causalLinearProcess ψ Z'; let γ := autocovariance X μ
  have hγ_eq : autocovariance (causalLinearProcess ψ Z) μ = γ :=
    funext fun h ↦ autocovariance_causalLinearProcess_eq_of_ae_eq hZ'_ae ψ h
  have hW' : HasLaw W (multivariateGaussian 0 (bartlettAutocovCovMatrix K γ η)) P' := hγ_eq ▸ hW
  let YN : ℕ → Ω → EuclideanSpace ℝ (Fin (K + 1)) := fun N ω ↦
    Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (K + 1) ↦
      linearSampleAutocov X N i.val ω - γ (i.val : ℤ)
  have hYN_ae (N : ℕ) :
      (fun ω ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (K + 1) ↦
        linearSampleAutocov (causalLinearProcess ψ Z) N i.val ω -
          autocovariance (causalLinearProcess ψ Z) μ (i.val : ℤ)) =ᵐ[μ] YN N := by
    filter_upwards [causalLinearProcess_ae_eq_of_ae_eq hZ'_ae ψ] with ω hω
    congr 1; ext i; simp only [linearSampleAutocov_apply, hγ_eq]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ by rw [hω t, hω (t + (i.val : ℤ))]
  refine TendstoInDistribution.congr (fun N ↦ (hYN_ae N).symm) Filter.EventuallyEq.rfl ?_
  have hV_psd := posSemidef_bartlettAutocovCovMatrix hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4
    hZ'_η hψ K
  let V := bartlettAutocovCovMatrix K γ η
  have hsum_mem (α : ℕ → ℝ) (hα : Summable (fun k : ℕ ↦ |α k|))
      (S : Finset ℤ) (i : Fin (K + 1)) (c d : ℝ) :
      MemLp (fun ω ↦ c * ∑ t ∈ S, (causalLinearProcess α Z' t ω *
        causalLinearProcess α Z' (t + (i.val : ℤ)) ω - d)) 2 μ := by
    have hsum := memLp_finsetSum' S fun t _ ↦
      (causalLinearProcess_mul_memLp_two hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 hα hα t
        (t + (i.val : ℤ))).sub (memLp_const d)
    exact ((by convert hsum using 1; ext ω; simp : MemLp (fun ω ↦ ∑ t ∈ S,
      (causalLinearProcess α Z' t ω * causalLinearProcess α Z' (t + (i.val : ℤ)) ω - d))
      2 μ).const_mul c)
  have hYN_mem (N : ℕ) (i : Fin (K + 1)) : MemLp (fun ω ↦ YN N ω i) 2 μ := by
    rw [show (fun ω ↦ YN N ω i) = fun ω ↦ Real.sqrt (N : ℝ) *
        ((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (i.val : ℤ)),
          (X t ω * X (t + (i.val : ℤ)) ω - 0) - γ (i.val : ℤ)) by
      ext ω; simp [YN, linearSampleAutocov_apply]]
    exact ((hsum_mem ψ hψ _ i (N : ℝ)⁻¹ 0).sub (memLp_const _)).const_mul _
  have hYN_aem (N : ℕ) : AEMeasurable (YN N) μ :=
    (memLp_euclideanSpace_toLp (hYN_mem N)).aestronglyMeasurable.aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hV_psd hYN_aem hW']; intro u
  let v : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ V.mulVec u.ofLp) (hV_psd.dotProduct_mulVec_nonneg u.ofLp)
  refine TendstoInDistribution.mk
    (fun N ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hYN_aem N))
    aemeasurable_id ?_
  rw [inner_zero_left]; refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id]
  rw [Metric.tendsto_nhds]; intro η' hη'
  have hWN' := iid_isWhiteNoise hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4
  let YN_full : ℕ → Ω → EuclideanSpace ℝ (Fin (K + 1)) := fun N ω ↦
    (Real.sqrt (N : ℝ))⁻¹ • WithLp.toLp 2 fun i : Fin (K + 1) ↦
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))
  let YNM : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin (K + 1)) := fun M N ω ↦
    (Real.sqrt (N : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), truncLagVec ψ Z' μ M K t ω
  let VM (M : ℕ) :=
    bartlettAutocovCovMatrix K (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z') μ) η
  have hVM_psd (M : ℕ) : (VM M).PosSemidef :=
    posSemidef_bartlettAutocovCovMatrix hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 hZ'_η
      (summable_abs_maTruncFilter ψ M) K
  let vM (M : ℕ) : ℝ≥0 :=
    NNReal.mk (u.ofLp ⬝ᵥ (VM M).mulVec u.ofLp) ((hVM_psd M).dotProduct_mulVec_nonneg u.ofLp)
  let tailB (M : ℕ) : ℝ :=
    |θ| * √(‖u‖ ^ 2 * ((K + 1 : ℝ) * (16 * (∫ ω, (Z' 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
      (∑' k : ℕ, |tailFilter ψ M k|) ^ 2)))
  have htailB_tend : Tendsto tailB atTop (𝓝 0) := by
    have hp := ((tendsto_tsum_abs_tailFilter hψ).pow 2).const_mul
      (16 * (∫ ω, (Z' 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2)
    simpa only [tailB, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.sqrt_zero] using
      (((hp.const_mul (K + 1 : ℝ)).const_mul (‖u‖ ^ 2)).sqrt).const_mul |θ|
  have hvM_tend : Tendsto (fun M : ℕ ↦ (vM M : ℝ)) atTop (𝓝 (v : ℝ)) := by
    simp only [vM, v, NNReal.coe_mk, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
      ((tendsto_bartlettAutocovCovMatrix_maTrunc hWN' hψ (η := η) K a b).mul_const
        (u.ofLp b)).const_mul (u.ofLp a)
  have hgauss_tend : Tendsto (fun M : ℕ ↦ charFun (gaussianReal 0 (vM M)) θ) atTop
      (𝓝 (charFun (gaussianReal 0 v) θ)) := by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-((x : ℂ) * (θ : ℂ) ^ 2 / 2)) := by fun_prop
    have heq : (fun M : ℕ ↦ charFun (gaussianReal 0 (vM M)) θ) =
        fun M : ℕ ↦ Complex.exp (-(((vM M : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2)) := by
      ext M; rw [charFun_gaussianReal]; simp
    have heq' :
        charFun (gaussianReal 0 v) θ = Complex.exp (-(((v : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2)) := by
      rw [charFun_gaussianReal]; simp
    rw [heq, heq']; exact (hcont.tendsto (v : ℝ)).comp hvM_tend
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (((tendsto_order.mp htailB_tend).2 (η' / 4) (by positivity)).and
      ((Metric.tendsto_nhds.mp hgauss_tend) (η' / 4) (by positivity)))
  obtain ⟨hM₀_tail, hM₀_gauss⟩ := hM₀ M₀ le_rfl
  have hM₀_clt : TendstoInDistribution (YNM M₀) atTop (id : EuclideanSpace ℝ (Fin (K + 1)) → _)
      (fun _ ↦ μ) (multivariateGaussian 0 (VM M₀)) :=
    tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess
      (isIntStationaryProcess_truncLagVec hZ'_meas hZ'_indep hZ'_ident ψ M₀ K)
      (isMDependentProcess_truncLagVec hZ'_meas hZ'_indep ψ M₀ K)
      (memLp_truncLagVec hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 ψ M₀ K 0)
      (integral_truncLagVec_eq_zero hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 ψ M₀ K)
      (VM M₀) (fun a b ↦ (sum_cov_truncLagVec_entry_eq hZ'_indep hZ'_ident
        hZ'_mean hZ'_var hZ'_mem4 hZ'_η ψ M₀ K a b).symm) HasLaw.id
  have hM₀_cf := (hM₀_clt.continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin (K + 1)) ↦ ⟪z, u⟫)
    (continuous_id.inner continuous_const)).tendsto_charFun θ
  dsimp only [Function.comp_def, id_eq] at hM₀_cf
  rw [map_inner_right_multivariateGaussian 0 u (hVM_psd M₀), inner_zero_left] at hM₀_cf
  let γMax : ℝ := ⨆ i : Fin (K + 1), |γ (i.val : ℤ)|
  let C_edge : ℝ := 2 * (4 * (K : ℝ) * (∫ ω, (Z' 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 4) +
    2 * ((K : ℝ) * γMax) ^ 2
  have hC_edge_tend : Tendsto (fun N : ℕ ↦
      |θ| * √(‖u‖ ^ 2 * ((K + 1 : ℝ) * ((N : ℝ)⁻¹ * C_edge)))) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C_edge
    simpa only [Function.comp_def, zero_mul, mul_zero, Real.sqrt_zero] using
      (((hinv.const_mul (K + 1 : ℝ)).const_mul (‖u‖ ^ 2)).sqrt).const_mul |θ|
  filter_upwards [eventually_ge_atTop (max 1 K),
    (Metric.tendsto_nhds.mp hM₀_cf) (η' / 4) (by positivity),
    (tendsto_order.mp hC_edge_tend).2 (η' / 4) (by positivity)] with N hNK hN_clt hN_edge
  have hN1 : 1 ≤ N := (le_max_left 1 K).trans hNK
  have hKN : K ≤ N := (le_max_right 1 K).trans hNK
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hYN_full_mem (i : Fin (K + 1)) : MemLp (fun ω ↦ YN_full N ω i) 2 μ := by
    rw [show (fun ω ↦ YN_full N ω i) = fun ω ↦ (Real.sqrt (N : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ)) by
      ext ω; simp [YN_full]]
    exact hsum_mem ψ hψ _ i _ _
  have hYNM_mem (i : Fin (K + 1)) : MemLp (fun ω ↦ YNM M₀ N ω i) 2 μ := by
    simpa [YNM, truncLagVec_apply] using
      hsum_mem (maTruncFilter ψ M₀) (summable_abs_maTruncFilter ψ M₀) (Finset.Icc 1 N) i
        (Real.sqrt (N : ℝ))⁻¹
        (autocovariance (causalLinearProcess (maTruncFilter ψ M₀) Z') μ (i.val : ℤ))
  have hinner_mem {f : Ω → EuclideanSpace ℝ (Fin (K + 1))}
      (hf : ∀ i : Fin (K + 1), MemLp (fun ω ↦ f ω i) 2 μ) : MemLp (fun ω ↦ ⟪f ω, u⟫) 2 μ := by
    have heq : (⇑(innerSL ℝ u) ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ (f ω).ofLp i) =
        fun ω ↦ ⟪f ω, u⟫ := by
      ext ω; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm, WithLp.toLp_ofLp]
    exact heq ▸ (innerSL ℝ u).comp_memLp' (memLp_euclideanSpace_toLp hf)
  have h1_mem := hinner_mem (hYN_mem N)
  have h2_mem := hinner_mem hYN_full_mem
  have h3_mem := hinner_mem hYNM_mem
  have hterm1 : ‖charFun (μ.map fun ω ↦ ⟪YN N ω, u⟫) θ -
      charFun (μ.map fun ω ↦ ⟪YN_full N ω, u⟫) θ‖ < η' / 4 := by
    have h_edge_i (i : Fin (K + 1)) :
        ∫ ω, (YN N ω i - YN_full N ω i) ^ 2 ∂μ ≤ (N : ℝ)⁻¹ * C_edge := by
      let Se := Finset.Icc ((N : ℤ) - (i.val : ℤ) + 1) (N : ℤ)
      have hiN : i.val ≤ N := le_trans (Nat.lt_succ_iff.mp i.isLt) hKN
      have hSe_card : Se.card = i.val := by simp [Se, Int.card_Icc]
      have hsplit (ω : Ω) : YN_full N ω i - YN N ω i =
          (Real.sqrt (N : ℝ))⁻¹ *
            ((∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) +
              (i.val : ℝ) * γ (i.val : ℤ)) := by
        have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        have hsqrt_eq : Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            rw [mul_right_comm, Real.mul_self_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne'])
        have hsqrtN : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
          rw [inv_mul_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt hNpos.le]
        have hIcc :
            Finset.Icc (1 : ℤ) (N : ℤ) = Finset.Icc (1 : ℤ) ((N : ℤ) - (i.val : ℤ)) ∪ Se := by
          ext t; simp only [Se, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((N : ℤ) - (i.val : ℤ))) Se := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Se, Finset.mem_Icc] at h1 h2; omega
        simp only [YN, YN_full, PiLp.smul_apply, smul_eq_mul, linearSampleAutocov_apply]
        rw [Finset.sum_sub_distrib, Finset.sum_const,
          show (Finset.Icc (1 : ℤ) (N : ℤ)).card = N by simp [Int.card_Icc], nsmul_eq_mul,
          hIcc, Finset.sum_union hdisj,
          show (∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) +
            (i.val : ℝ) * γ (i.val : ℤ) = ∑ t ∈ Se, X t ω * X (t + (i.val : ℤ)) ω by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hSe_card, nsmul_eq_mul]; ring]
        simp_rw [mul_sub, mul_add, ← mul_assoc, hsqrtN, hsqrt_eq]; ring
      have hdiff_sq (ω : Ω) : (YN N ω i - YN_full N ω i) ^ 2 ≤
          (N : ℝ)⁻¹ * (2 * (∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) ^ 2 +
            2 * ((i.val : ℝ) * γ (i.val : ℤ)) ^ 2) := by
        let s := ∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))
        rw [← neg_sub (YN_full N ω i), neg_sq, hsplit ω, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (s - (i.val : ℝ) * γ (i.val : ℤ))])
          (inv_nonneg.mpr hNpos.le)
      have hint_Se : Integrable (fun ω ↦
          (∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) ^ 2) μ := by
        simpa only [one_mul] using (hsum_mem ψ hψ Se i 1 (γ (i.val : ℤ))).integrable_sq
      have hSe_bd := integral_sq_sub_mean_sum_finset_mul_causalLinearProcess_le
        hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 hψ hψ Se (i.val : ℤ)
      rw [← autocovariance_causalLinearProcess_eq_integral_mul
        hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 hψ (i.val : ℤ)] at hSe_bd
      have hγi_le : |γ (i.val : ℤ)| ≤ γMax :=
        le_ciSup (Finite.bddAbove_range (fun j : Fin (K + 1) ↦ |γ (j.val : ℤ)|)) i
      have hM4_nn : 0 ≤ ∫ ω, (Z' 0 ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
      calc ∫ ω, (YN N ω i - YN_full N ω i) ^ 2 ∂μ
          ≤ ∫ ω, (N : ℝ)⁻¹ *
              (2 * (∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) ^ 2 +
                2 * ((i.val : ℝ) * γ (i.val : ℤ)) ^ 2) ∂μ :=
            integral_mono ((hYN_mem N i).sub (hYN_full_mem i)).integrable_sq
              (((hint_Se.const_mul 2).add (integrable_const _)).const_mul _) hdiff_sq
        _ = (N : ℝ)⁻¹ *
              (2 * ∫ ω, (∑ t ∈ Se, (X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ))) ^ 2 ∂μ +
                2 * ((i.val : ℝ) * γ (i.val : ℤ)) ^ 2) := by
            rw [integral_const_mul, integral_add (hint_Se.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ (N : ℝ)⁻¹ * (2 * (4 * (Se.card : ℝ) * (∫ ω, (Z' 0 ω) ^ 4 ∂μ) *
              (∑' k : ℕ, |ψ k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2) +
              2 * ((i.val : ℝ) * γ (i.val : ℤ)) ^ 2) := by gcongr
        _ ≤ (N : ℝ)⁻¹ * C_edge := by
            dsimp only [C_edge]; rw [hSe_card]
            have hsq1 : ((i.val : ℝ) * γ (i.val : ℤ)) ^ 2 ≤ ((K : ℝ) * γMax) ^ 2 := by
              rw [← sq_abs ((i.val : ℝ) * γ (i.val : ℤ)), abs_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity),
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans (abs_nonneg _) hγi_le))]
                exact mul_le_mul (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) hγi_le
                  (abs_nonneg _) (Nat.cast_nonneg _))
            have hiK : (i.val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
            have hpow : (∑' k : ℕ, |ψ k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2 = (∑' k : ℕ, |ψ k|) ^ 4 := by
              ring
            rw [mul_assoc _ ((∑' k : ℕ, |ψ k|) ^ 2), hpow]; gcongr
    have hcf := norm_charFun_map_sub_le h1_mem h2_mem θ
    simp_rw [← inner_sub_left] at hcf
    exact hcf.trans_lt ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (integral_sq_inner_sub_le (hYN_mem N) hYN_full_mem u h_edge_i)) (abs_nonneg _)).trans_lt
        hN_edge)
  have hterm2 : ‖charFun (μ.map fun ω ↦ ⟪YN_full N ω, u⟫) θ -
      charFun (μ.map fun ω ↦ ⟪YNM M₀ N ω, u⟫) θ‖ < η' / 4 := by
    have h_tail_i (i : Fin (K + 1)) :
        ∫ ω, (YN_full N ω i - YNM M₀ N ω i) ^ 2 ∂μ ≤
          16 * (∫ ω, (Z' 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
            (∑' k : ℕ, |tailFilter ψ M₀ k|) ^ 2 := by
      rw [show (fun ω ↦ (YN_full N ω i - YNM M₀ N ω i) ^ 2) =
          fun ω ↦ ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ((X t ω * X (t + (i.val : ℤ)) ω - γ (i.val : ℤ)) -
              (causalLinearProcess (maTruncFilter ψ M₀) Z' t ω *
                causalLinearProcess (maTruncFilter ψ M₀) Z' (t + (i.val : ℤ)) ω -
                autocovariance (causalLinearProcess (maTruncFilter ψ M₀) Z') μ
                  (i.val : ℤ)))) ^ 2 by
        ext ω; simp [YN_full, YNM, truncLagVec_apply, Finset.sum_sub_distrib, mul_sub]]
      exact integral_sq_sum_Icc_causalLinearProcess_sub_maTrunc_le
        hZ'_indep hZ'_ident hZ'_mean hZ'_var hZ'_mem4 hψ M₀ hN1 i.val
    have hcf := norm_charFun_map_sub_le h2_mem h3_mem θ
    simp_rw [← inner_sub_left] at hcf
    exact hcf.trans_lt ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (integral_sq_inner_sub_le hYN_full_mem hYNM_mem u h_tail_i)) (abs_nonneg _)).trans_lt
        hM₀_tail)
  have hterm3 : ‖charFun (μ.map fun ω ↦ ⟪YNM M₀ N ω, u⟫) θ -
      charFun (gaussianReal 0 (vM M₀)) θ‖ < η' / 4 := by
    rw [dist_eq_norm] at hN_clt; exact hN_clt
  have hterm4 : ‖charFun (gaussianReal 0 (vM M₀)) θ - charFun (gaussianReal 0 v) θ‖ < η' / 4 := by
    simpa only [dist_eq_norm] using hM₀_gauss
  rw [dist_eq_norm]
  have h12 := norm_sub_le_norm_sub_add_norm_sub (charFun (μ.map fun ω ↦ ⟪YN N ω, u⟫) θ)
    (charFun (μ.map fun ω ↦ ⟪YN_full N ω, u⟫) θ) (charFun (gaussianReal 0 v) θ)
  have h23 := norm_sub_le_norm_sub_add_norm_sub (charFun (μ.map fun ω ↦ ⟪YN_full N ω, u⟫) θ)
    (charFun (μ.map fun ω ↦ ⟪YNM M₀ N ω, u⟫) θ) (charFun (gaussianReal 0 v) θ)
  have h34 := norm_sub_le_norm_sub_add_norm_sub (charFun (μ.map fun ω ↦ ⟪YNM M₀ N ω, u⟫) θ)
    (charFun (gaussianReal 0 (vM M₀)) θ) (charFun (gaussianReal 0 v) θ)
  linarith

end SampleAutocovarianceCLT

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma rademacherCoordProcess_iid :
    let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    iIndepFun rademacherCoordProcess μrad ∧
      (∀ t : ℤ, IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad) ∧
      (∫ ω, rademacherCoordProcess 0 ω ∂μrad = 0) ∧
      (Var[rademacherCoordProcess 0; μrad] = 1) ∧
      MemLp (rademacherCoordProcess 0) 4 μrad := by
  intro μrad
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas (t : ℤ) : Measurable (rademacherCoordProcess t) := by
    have heq : rademacherCoordProcess t = fun ω ↦ φ (ω t) := by
      ext ω; simp [φ, rademacherCoordProcess_apply]
    rw [heq]; exact hφ.comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherCoordProcess μrad := by
    have heq : rademacherCoordProcess = fun t (ω : ℤ → Bool) ↦ φ (ω t) := by
      ext t ω; simp [φ, rademacherCoordProcess_apply]
    change iIndepFun _ (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure))
    rw [heq]
    exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
      (X := fun (_ : ℤ) (b : Bool) ↦ φ b) (fun _ ↦ hφ)
  have hident (t : ℤ) :
      IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad := by
    refine ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    have hcomp (s : ℤ) : μrad.map (rademacherCoordProcess s) = fairCoinMeasure.map φ := by
      have heq : rademacherCoordProcess s = φ ∘ fun ω : ℤ → Bool ↦ ω s := by
        ext ω; simp [φ, rademacherCoordProcess_apply]
      rw [heq, ← Measure.map_map hφ (measurable_pi_apply s),
        show μrad.map (fun ω : ℤ → Bool ↦ ω s) = fairCoinMeasure from
          Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) s]
    rw [hcomp t, hcomp 0]
  have hmem4 : MemLp (rademacherCoordProcess 0) 4 μrad := by
    refine MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherCoordProcess_apply]; cases ω 0 <;> norm_num
  have hWN := isWhiteNoise_rademacherCoordProcess
  exact ⟨hind, hident, hWN.integral_eq_zero 0, hWN.variance_eq 0, hmem4⟩

private lemma rademacherCoordProcess_eta_one :
    let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    ∫ ω, (rademacherCoordProcess 0 ω) ^ 4 ∂μrad - 3 * (1 : ℝ) ^ 2 =
      ((1 : ℝ) - 3) * (1 : ℝ) ^ 2 := by
  intro μrad
  rw [show (fun ω : ℤ → Bool ↦ (rademacherCoordProcess 0 ω) ^ 4) = fun _ ↦ (1 : ℝ) by
    ext ω; rw [rademacherCoordProcess_apply]; cases ω 0 <;> norm_num,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  norm_num

/-- Positive witness for the sample autocovariance CLT on a nontrivial probability space: for the
$\mathrm{MA}(1)$ linear process ($\psi_k = \mathbf{1}_{k \le 1}$) driven by
`rademacherCoordProcess` on $\mathbb{Z} \to \mathrm{Bool}$, all innovation assumptions hold with
$\sigma^2 = 1$ and $\eta = 1$, the asymptotic covariance matrix $V$ is positive semidefinite with
$V_{0,0} = 4 \neq 0$, and the normalized sample autocovariances converge in distribution to
$\mathcal{N}_2(0, V)$. -/
theorem exists_nontrivial_bartlettAutocovCLT_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ψ : ℕ → ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        (∫ ω, (Z 0 ω) ^ 4 ∂μ - 3 * (1 : ℝ) ^ 2 = ((1 : ℝ) - 3) * (1 : ℝ) ^ 2) ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        V = bartlettAutocovCovMatrix 1 (autocovariance (causalLinearProcess ψ Z) μ) 1 ∧
        V.PosSemidef ∧ V ≠ 0 ∧ V 0 0 = 4 ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin 2 ↦
            linearSampleAutocov (causalLinearProcess ψ Z) N i.val ω -
              autocovariance (causalLinearProcess ψ Z) μ (i.val : ℤ))
          atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ)
          (multivariateGaussian 0 V) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ψ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  have hψ : Summable (fun k : ℕ ↦ |ψ k|) := summable_of_ne_finset_zero (s := Finset.range 2)
    fun k hk ↦ by simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hWN := isWhiteNoise_rademacherCoordProcess; have hη := rademacherCoordProcess_eta_one
  let γ : ℤ → ℝ := autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad
  have hγ (h : ℤ) : γ h = if h = 0 then 2 else if h.natAbs = 1 then 1 else 0 := by
    dsimp only [γ]
    rw [hWN.autocovariance_causalLinearProcess_eq hψ h, one_mul, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      rcases eq_or_ne h 0 with rfl | hh0
      · simp [ψ]; norm_num
      · rcases eq_or_ne h.natAbs 1 with h1 | h1
        · simp [ψ, hh0, h1]
        · have hge : 2 ≤ h.natAbs := by omega
          simp [ψ, hh0, h1, show ¬ 1 + h.natAbs ≤ 1 by omega, show ¬ h.natAbs ≤ 1 by omega]
    · intro k hk; simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  let V : Matrix (Fin 2) (Fin 2) ℝ := bartlettAutocovCovMatrix 1 γ 1
  have hV_psd := posSemidef_bartlettAutocovCovMatrix hind hident hmean hvar hmem4 hη hψ 1
  have hV00 : V 0 0 = 4 := by
    simp only [V, bartlettAutocovCovMatrix_apply, Fin.val_zero, Nat.cast_zero, sub_zero, add_zero]
    rw [tsum_eq_sum (s := Finset.Icc (-1 : ℤ) 1)]
    · rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; simp only [hγ]; norm_num
    · intro r hr; simp only [Finset.mem_Icc] at hr
      simp [hγ r, show r ≠ 0 by omega, show r.natAbs ≠ 1 by omega]
  have hV_ne : V ≠ 0 := fun h ↦ by
    have h0 : (0 : ℝ) = 4 := (congrFun (congrFun h 0) 0).symm.trans hV00
    norm_num at h0
  exact ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ψ, V,
    inferInstance, hind, hident, hmean, hvar, hmem4, hη, hψ, rfl, hV_psd, hV_ne, hV00,
    tendstoInDistribution_sqrt_mul_linearSampleAutocov (σSq := 1) (η := 1)
      hind hident hmean hvar hmem4 hη hψ (K := 1) HasLaw.id⟩

/-- Sharpness witness on a nontrivial probability space: taking the zero filter $\psi = 0$ keeps
all i.i.d. finite-fourth-moment innovation assumptions intact while yielding $\gamma_X(0) = 0$,
`bartlettAutocovCovMatrix 1 γ 1 = 0` (which is not positive definite), identically zero sample
autocovariances, and degenerate weak convergence to the Dirac mass $\mathcal{N}_2(0, 0)$. -/
theorem exists_nontrivial_zero_filter_bartlettAutocov_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ψ : ℕ → ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        (∫ ω, (Z 0 ω) ^ 4 ∂μ - 3 * (1 : ℝ) ^ 2 = ((1 : ℝ) - 3) * (1 : ℝ) ^ 2) ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        autocovariance (causalLinearProcess ψ Z) μ 0 = 0 ∧
        bartlettAutocovCovMatrix 1 (autocovariance (causalLinearProcess ψ Z) μ) 1 = 0 ∧
        ¬ (bartlettAutocovCovMatrix 1 (autocovariance (causalLinearProcess ψ Z) μ) 1).PosDef ∧
        (∀ (N : ℕ) (ω : Ω) (i : Fin 2),
          linearSampleAutocov (causalLinearProcess ψ Z) N i.val ω = 0) ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin 2 ↦
            linearSampleAutocov (causalLinearProcess ψ Z) N i.val ω -
              autocovariance (causalLinearProcess ψ Z) μ (i.val : ℤ))
          atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ)
          (multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ψ : ℕ → ℝ := 0; have hψ : Summable (fun k : ℕ ↦ |ψ k|) := by simp [ψ]
  have hWN := isWhiteNoise_rademacherCoordProcess; have hη := rademacherCoordProcess_eta_one
  have hγ (h : ℤ) : autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad h = 0 := by
    rw [hWN.autocovariance_causalLinearProcess_eq hψ h]; simp [ψ]
  have hV0 : bartlettAutocovCovMatrix 1
      (autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad) 1 = 0 := by
    ext i j; simp only [bartlettAutocovCovMatrix_apply, hγ]; norm_num
  have hnot_pd : ¬ (bartlettAutocovCovMatrix 1
      (autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad) 1).PosDef := fun h ↦ by
    rw [hV0] at h
    simpa using h.dotProduct_mulVec_pos (x := ![1, 0]) fun hh ↦ by
      have h0 := congrFun hh 0; norm_num at h0
  have hcov0 (N : ℕ) (ω : ℤ → Bool) (i : Fin 2) :
      linearSampleAutocov (causalLinearProcess ψ rademacherCoordProcess) N i.val ω = 0 := by
    simp [linearSampleAutocov_apply, ψ, causalLinearProcess_apply]
  exact ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ψ, inferInstance,
    hind, hident, hmean, hvar, hmem4, hη, hψ, hγ 0, hV0, hnot_pd, hcov0,
    hV0 ▸ tendstoInDistribution_sqrt_mul_linearSampleAutocov (σSq := 1) (η := 1)
      hind hident hmean hvar hmem4 hη hψ (K := 1) (by rw [hV0]; exact HasLaw.id)⟩

end Witnesses

end ProbabilityTheory
