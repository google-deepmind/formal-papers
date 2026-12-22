module

public import PaperLib.Statistics.TimeSeries.BartlettCLT
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import TauCeti.Probability.Moments.Variance

/-!
# Consistency of Sample Autocovariances and Sample Autocorrelations

This module establishes finite-sample variance bounds, uniform moving-average truncation $L^2$
tail estimates, mean-square consistency, and convergence in probability for sample autocovariances
and sample autocorrelations of causal linear processes $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$
driven by i.i.d. zero-mean innovations $\{Z_t\}_{t \in \mathbb{Z}}$ with finite fourth moment and
$\ell^1$-summable filter coefficients $\sum_{j=0}^\infty |\psi_j| < \infty$, all verified under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.variance_sum_finset_mul_causalLinearProcess_le`: finite-sample variance bound
  for lag-product sums of two $\ell^1$ causal linear processes driven by common i.i.d.
  finite-fourth-moment innovations.
- `ProbabilityTheory.integral_sum_finset_mul_causalLinearProcess_eq`: expectation identity for
  finite-set lag-product sums of two $\ell^1$ causal linear processes.
- `ProbabilityTheory.integral_sq_sub_mean_sum_finset_mul_causalLinearProcess_le`: centered
  second-moment bound for lag-product sums of two $\ell^1$ causal linear processes.
- `ProbabilityTheory.integral_sq_sum_Icc_causalLinearProcess_sub_maTrunc_le`: uniform-in-$N$
  $L^2$ tail bound for order-$M$ moving-average truncation of centered lag-product sums.
- `ProbabilityTheory.tendsto_integral_sq_linearSampleAutocov_sub`: $L^2$ (mean-square) consistency
  of `ProbabilityTheory.linearSampleAutocov`.
- `ProbabilityTheory.tendstoInMeasure_linearSampleAutocov`: consistency in probability of
  `ProbabilityTheory.linearSampleAutocov`.
- `ProbabilityTheory.tendstoInMeasure_linearSampleAutocorr`: consistency in probability of
  `ProbabilityTheory.linearSampleAutocorr` whenever $\gamma_X(0) > 0$.
- `ProbabilityTheory.exists_nontrivial_linearSampleAutocov_consistency_witness`: positive witness
  on $\mathbb{Z} \to \mathrm{Bool}$ driven by `ProbabilityTheory.rademacherCoordProcess`.
- `ProbabilityTheory.exists_nontrivial_zero_filter_linearSampleAutocorr_ne_one`: sharpness witness
  showing that the zero filter satisfies $\gamma_X(0) = 0$ and fails lag-$0$ autocorrelation
  consistency.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Private i.i.d. Moment and Truncation Filter Helpers -/

section Helpers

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
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  refine ⟨iid_memLp_two hZ_ident hZ_mem4, fun t ↦ ?_, fun t ↦ ?_, fun t s hts ↦ ?_⟩
  · exact (hZ_ident t).integral_eq.trans hZ_mean
  · exact (hZ_ident t).variance_eq.trans hZ_var
  · exact (hZ_indep.indepFun hts).covariance_eq_zero
      (iid_memLp_two hZ_ident hZ_mem4 t) (iid_memLp_two hZ_ident hZ_mem4 s)

omit [IsProbabilityMeasure μ] in
private lemma iid_integral_pow_four_eq {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (t : ℤ) :
    ∫ ω, (Z t ω) ^ 4 ∂μ = ∫ ω, (Z 0 ω) ^ 4 ∂μ :=
  ((hZ_ident t).comp (measurable_id.pow_const 4)).integral_eq

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 2) 2 μ := by
  change MemLp (f ^ 2) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)]
  have h4 : Integrable (fun ω ↦ ‖f ω‖ ^ (4 : ℝ≥0∞).toReal) μ :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at h4
  refine h4.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Pi.pow_apply,
    show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_mul_of_memLp_four {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  change MemLp (f * g) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  have h4f := (memLp_two_sq_of_memLp_four hf).integrable_sq
  have h4g := (memLp_two_sq_of_memLp_four hg).integrable_sq
  refine ((h4f.add h4g).mul_const (1 / 2)).mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_mul_two_le {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    eLpNorm (fun ω ↦ f ω * g ω) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  have hht : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (fun x y : ℝ ↦ x * y) 1 continuous_mul
      hf.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma causalLinearProcess_memLp_four {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (t : ℤ) :
    MemLp (causalLinearProcess ψ Z t) 4 μ :=
  (eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ t).2

private lemma causalLinearProcess_mul_memLp_two {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (hβ : Summable (fun k : ℕ ↦ |β k|))
    (t s : ℤ) :
    MemLp (fun ω ↦ causalLinearProcess α Z t ω * causalLinearProcess β Z s ω) 2 μ :=
  memLp_two_mul_of_memLp_four
    (causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα t)
    (causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hβ s)

private lemma sum_causalLinearProcess_mul_memLp_two {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|)) (hβ : Summable (fun k : ℕ ↦ |β k|))
    (S : Finset ℤ) (i : ℤ) :
    MemLp (fun ω ↦ ∑ t ∈ S, causalLinearProcess α Z t ω *
        causalLinearProcess β Z (t + i) ω) 2 μ := by
  have hsum := memLp_finsetSum' S fun t _ ↦
    causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ t (t + i)
  convert hsum using 1
  ext ω
  simp

private lemma tsum_abs_maTruncFilter_le {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|))
    (M : ℕ) :
    ∑' j : ℕ, |maTruncFilter ψ M j| ≤ ∑' j : ℕ, |ψ j| := by
  refine (summable_abs_maTruncFilter ψ M).tsum_le_tsum (fun j ↦ ?_) hψ
  rw [maTruncFilter_apply]
  split_ifs <;> simp

private lemma tendsto_tsum_abs_tailFilter {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) :
    Tendsto (fun M : ℕ ↦ ∑' j : ℕ, |tailFilter ψ M j|) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦ ∑' j : ℕ, |tailFilter ψ M j|) =
      fun M : ℕ ↦ (∑' j : ℕ, |ψ j|) - ∑ j ∈ Finset.range (M + 1), |ψ j| := by
    ext M
    have hsplit := hψ.sum_add_tsum_nat_add (M + 1)
    have htail : (∑' j : ℕ, |tailFilter ψ M j|) = ∑' k : ℕ, |ψ (k + (M + 1))| := by
      have hsub : (fun j : ℕ ↦ |tailFilter ψ M j|) =
          fun j : ℕ ↦ if M < j then |ψ j| else 0 := by
        ext j; rw [tailFilter_apply]; split_ifs <;> simp
      have hss : Summable (fun j : ℕ ↦ if M < j then |ψ j| else 0) := by
        simpa only [← hsub] using summable_abs_tailFilter hψ M
      have hsum_eq := hss.sum_add_tsum_nat_add (M + 1)
      have hzero : ∑ j ∈ Finset.range (M + 1), (if M < j then |ψ j| else (0 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [show ¬ M < j by simp only [Finset.mem_range] at hj; omega]
      have hpos : (fun k : ℕ ↦ if M < k + (M + 1) then |ψ (k + (M + 1))| else 0) =
          fun k : ℕ ↦ |ψ (k + (M + 1))| := by
        ext k; simp [show M < k + (M + 1) by omega]
      rw [hsub, ← hsum_eq, hzero, zero_add, hpos]
    linarith
  rw [heq]
  have hlim : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1), |ψ j|) atTop
      (𝓝 (∑' j : ℕ, |ψ j|)) :=
    hψ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, |ψ j|)).sub hlim

end Helpers

/-! ### 2. Finite-Sample Variance and Mean-Squared Bounds for Causal Linear Processes -/

section VarianceAndMeanSqBounds

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma abs_covariance_le_half_add_variance {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    |cov[U, V; μ]| ≤ (1 / 2 : ℝ) * (Var[U; μ] + Var[V; μ]) := by
  have hsub := variance_nonneg (U - V) μ
  have hadd := variance_nonneg (U + V) μ
  rw [variance_sub hU hV] at hsub
  rw [variance_add hU hV] at hadd
  rw [abs_le]; constructor <;> linarith

private lemma variance_mul_memLp_four_le {Z' : ℤ → Ω → ℝ} {M4 : ℝ}
    (hZ'_mem4 : ∀ t : ℤ, MemLp (Z' t) 4 μ)
    (hZ'_pow4 : ∀ t : ℤ, ∫ ω, (Z' t ω) ^ 4 ∂μ = M4) (a b : ℤ) :
    Var[fun ω ↦ Z' a ω * Z' b ω; μ] ≤ M4 := by
  have ha4 := hZ'_mem4 a
  have hb4 := hZ'_mem4 b
  have hab2 := memLp_two_mul_of_memLp_four ha4 hb4
  have hvar_le := variance_le_expectation_sq hab2.aestronglyMeasurable
  have h4a : Integrable (fun ω ↦ (Z' a ω) ^ 4) μ := by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
      (memLp_two_sq_of_memLp_four ha4).integrable_sq
  have h4b : Integrable (fun ω ↦ (Z' b ω) ^ 4) μ := by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
      (memLp_two_sq_of_memLp_four hb4).integrable_sq
  have hpt : ∫ ω, (Z' a ω * Z' b ω) ^ 2 ∂μ ≤
      (1 / 2 : ℝ) * (∫ ω, (Z' a ω) ^ 4 ∂μ + ∫ ω, (Z' b ω) ^ 4 ∂μ) := by
    rw [← integral_add h4a h4b, ← integral_const_mul]
    refine integral_mono hab2.integrable_sq ((h4a.add h4b).const_mul (1 / 2)) fun ω ↦ ?_
    nlinarith [sq_nonneg ((Z' a ω) ^ 2 - (Z' b ω) ^ 2)]
  rw [hZ'_pow4 a, hZ'_pow4 b] at hpt
  dsimp only [Pi.pow_apply] at hvar_le
  linarith

omit [IsProbabilityMeasure μ] in
private lemma cov_mul_iid_eq_zero_of_disjoint {Z' : ℤ → Ω → ℝ}
    (hZ'_meas : ∀ t : ℤ, Measurable (Z' t)) (hZ'_indep : iIndepFun Z' μ)
    (hZ'_mem4 : ∀ t : ℤ, MemLp (Z' t) 4 μ) {a b c d : ℤ}
    (hdisj : Disjoint ({a, b} : Set ℤ) ({c, d} : Set ℤ)) :
    cov[fun ω ↦ Z' a ω * Z' b ω, fun ω ↦ Z' c ω * Z' d ω; μ] = 0 := by
  have hind_sigma := TauCeti.Probability.indep_blockSigma_of_disjoint hZ'_indep hZ'_meas hdisj
  have hma : Measurable[TauCeti.Probability.blockSigma Z' ({a, b} : Set ℤ)] (Z' a) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hmb : Measurable[TauCeti.Probability.blockSigma Z' ({a, b} : Set ℤ)] (Z' b) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hmc : Measurable[TauCeti.Probability.blockSigma Z' ({c, d} : Set ℤ)] (Z' c) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hmd : Measurable[TauCeti.Probability.blockSigma Z' ({c, d} : Set ℤ)] (Z' d) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hind : IndepFun (fun ω ↦ Z' a ω * Z' b ω) (fun ω ↦ Z' c ω * Z' d ω) μ :=
    indep_of_indep_of_le hind_sigma (hma.mul hmb).comap_le (hmc.mul hmd).comap_le
  exact hind.covariance_eq_zero
    (memLp_two_mul_of_memLp_four (hZ'_mem4 a) (hZ'_mem4 b))
    (memLp_two_mul_of_memLp_four (hZ'_mem4 c) (hZ'_mem4 d))

omit [IsProbabilityMeasure μ] in
private lemma ae_finset_all {ι : Type*} (s : Finset ι) {P : ι → Ω → Prop}
    (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, P i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, P i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)
  | @insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω hωa hωs i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hωa
    · exact hωs i his

private lemma variance_sum_finset_mul_maTrunc_le {Z : ℤ → Ω → ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mem4 : MemLp (Z 0) 4 μ) (α β : ℕ → ℝ) (L : ℕ) (S : Finset ℤ) (i : ℤ) :
    Var[fun ω ↦ ∑ t ∈ S, causalLinearProcess (maTruncFilter α L) Z t ω *
        causalLinearProcess (maTruncFilter β L) Z (t + i) ω; μ] ≤
      4 * (S.card : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
        (∑ k ∈ Finset.range (L + 1), |α k|) ^ 2 *
        (∑ k ∈ Finset.range (L + 1), |β k|) ^ 2 := by
  let Z' : ℤ → Ω → ℝ := fun t ↦ ((hZ_ident t).aemeasurable_fst).mk (Z t)
  have hZ'_meas : ∀ t : ℤ, Measurable (Z' t) :=
    fun t ↦ ((hZ_ident t).aemeasurable_fst).measurable_mk
  have hZ'_ae : ∀ t : ℤ, Z t =ᵐ[μ] Z' t :=
    fun t ↦ ((hZ_ident t).aemeasurable_fst).ae_eq_mk
  have hZ'_indep : iIndepFun Z' μ := (iIndepFun_congr hZ'_ae).mp hZ_indep
  have hZ'_mem4 : ∀ t : ℤ, MemLp (Z' t) 4 μ := fun t ↦
    (iid_memLp_four hZ_ident hZ_mem4 t).ae_eq (hZ'_ae t)
  have hZ'_pow4 : ∀ t : ℤ, ∫ ω, (Z' t ω) ^ 4 ∂μ = ∫ ω, (Z 0 ω) ^ 4 ∂μ := fun t ↦ by
    have h4ae : (fun ω ↦ (Z' t ω) ^ 4) =ᵐ[μ] fun ω ↦ (Z t ω) ^ 4 := by
      filter_upwards [hZ'_ae t] with ω hω
      rw [hω]
    rw [integral_congr_ae h4ae, iid_integral_pow_four_eq hZ_ident t]
  let R := Finset.range (L + 1)
  have hcongr :
      (fun ω ↦ ∑ t ∈ S, causalLinearProcess (maTruncFilter α L) Z t ω *
        causalLinearProcess (maTruncFilter β L) Z (t + i) ω) =ᵐ[μ]
      (fun ω ↦ ∑ t ∈ S,
        (∑ p ∈ R, α p * Z' (t - (p : ℤ)) ω) *
        (∑ q ∈ R, β q * Z' (t + i - (q : ℤ)) ω)) := by
    have hae_fin : ∀ᵐ ω ∂μ, ∀ t ∈ S, ∀ j ∈ R,
        Z (t - (j : ℤ)) ω = Z' (t - (j : ℤ)) ω ∧
          Z (t + i - (j : ℤ)) ω = Z' (t + i - (j : ℤ)) ω :=
      ae_finset_all S fun t _ ↦ ae_finset_all R fun j _ ↦ (hZ'_ae _).and (hZ'_ae _)
    filter_upwards [hae_fin] with ω hω
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [causalLinearProcess_maTruncFilter_eq, causalLinearProcess_maTruncFilter_eq]
    congr 1
    · exact Finset.sum_congr rfl fun p hp ↦ by rw [(hω t ht p hp).1]
    · exact Finset.sum_congr rfl fun q hq ↦ by rw [(hω t ht q hq).2]
  rw [variance_congr hcongr]
  let P : ℤ → Ω → ℝ := fun t ω ↦
    (∑ p ∈ R, α p * Z' (t - (p : ℤ)) ω) * (∑ q ∈ R, β q * Z' (t + i - (q : ℤ)) ω)
  have hZ'prod_mem2 : ∀ a b : ℤ, MemLp (fun ω ↦ Z' a ω * Z' b ω) 2 μ := fun a b ↦
    memLp_two_mul_of_memLp_four (hZ'_mem4 a) (hZ'_mem4 b)
  have hP_eq : ∀ t : ℤ, P t = fun ω ↦ ∑ pq ∈ R ×ˢ R,
      (α pq.1 * β pq.2) * (Z' (t - (pq.1 : ℤ)) ω * Z' (t + i - (pq.2 : ℤ)) ω) := by
    intro t; ext ω; dsimp only [P]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hP_mem2 : ∀ t : ℤ, MemLp (P t) 2 μ := fun t ↦ by
    rw [hP_eq t]
    have hsum := memLp_finsetSum' (R ×ˢ R) fun pq _ ↦
      (hZ'prod_mem2 (t - (pq.1 : ℤ)) (t + i - (pq.2 : ℤ))).const_mul (α pq.1 * β pq.2)
    convert hsum using 1; ext ω; simp
  have hvar_exp :
      Var[fun ω ↦ ∑ t ∈ S, P t ω; μ] =
      ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, (α p * β q * α r * β u) *
        ∑ s ∈ S, ∑ t ∈ S,
          cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
              fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ] := by
    rw [variance_fun_sum' fun t _ ↦ hP_mem2 t]
    have hts_exp : ∀ t s : ℤ,
        cov[P t, P s; μ] =
        ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, (α p * β q * α r * β u) *
          cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
              fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ] := by
      intro t s
      rw [hP_eq t, hP_eq s, covariance_fun_sum_fun_sum'
        (fun pq _ ↦ (hZ'prod_mem2 _ _).const_mul _)
        (fun ru _ ↦ (hZ'prod_mem2 _ _).const_mul _)]
      simp_rw [Finset.sum_product, covariance_const_mul_left, covariance_const_mul_right]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    simp_rw [hts_exp]
    let K : ℤ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun t s p q r u ↦
      (α p * β q * α r * β u) *
        cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
            fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]
    change (∑ t ∈ S, ∑ s ∈ S, ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, K t s p q r u) =
      ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, (α p * β q * α r * β u) *
        ∑ s ∈ S, ∑ t ∈ S,
          cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
              fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]
    have h_inner : ∀ t s : ℤ,
        (∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, K t s p q r u) =
        ∑ pqru ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), K t s pqru.1.1 pqru.1.2 pqru.2.1 pqru.2.2 := by
      intro t s; simp only [Finset.sum_product]
    simp_rw [h_inner]
    rw [Finset.sum_comm]
    have h_swap_s : ∀ s ∈ S,
        (∑ t ∈ S, ∑ pqru ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), K t s pqru.1.1 pqru.1.2 pqru.2.1 pqru.2.2) =
        ∑ pqru ∈ (R ×ˢ R) ×ˢ (R ×ˢ R), ∑ t ∈ S, K t s pqru.1.1 pqru.1.2 pqru.2.1 pqru.2.2 :=
      fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl h_swap_s, Finset.sum_comm]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [K, ← Finset.mul_sum]
  have hM4_nn : 0 ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hcov_pair_le : ∀ a b c d : ℤ,
      |cov[fun ω ↦ Z' a ω * Z' b ω, fun ω ↦ Z' c ω * Z' d ω; μ]| ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := by
    intro a b c d
    linarith [abs_covariance_le_half_add_variance (hZ'prod_mem2 a b) (hZ'prod_mem2 c d),
      variance_mul_memLp_four_le hZ'_mem4 hZ'_pow4 a b,
      variance_mul_memLp_four_le hZ'_mem4 hZ'_pow4 c d]
  have hinner_t_le : ∀ (p q r u : ℕ) (s : ℤ),
      |∑ t ∈ S, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                    fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]| ≤
        4 * ∫ ω, (Z 0 ω) ^ 4 ∂μ := by
    intro p q r u s
    let T0 : Finset ℤ :=
      {s - (r : ℤ) + (p : ℤ), s + i - (u : ℤ) + (p : ℤ),
        s - (r : ℤ) + (q : ℤ) - i, s + i - (u : ℤ) + (q : ℤ) - i}
    have hT0_card : T0.card ≤ 4 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (by simp)))))
    have hsub :
        (∑ t ∈ S, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                      fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]) =
        ∑ t ∈ S ∩ T0, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                           fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ] := by
      refine (Finset.sum_subset Finset.inter_subset_left fun t _ ht_not ↦ ?_).symm
      have ht0 : t ∉ T0 := fun htT ↦ ht_not (Finset.mem_inter.mpr ⟨‹_›, htT⟩)
      have hdisj : Disjoint ({t - (p : ℤ), t + i - (q : ℤ)} : Set ℤ)
          ({s - (r : ℤ), s + i - (u : ℤ)} : Set ℤ) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
        simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht0
        omega
      exact cov_mul_iid_eq_zero_of_disjoint hZ'_meas hZ'_indep hZ'_mem4 hdisj
    rw [hsub]
    calc |∑ t ∈ S ∩ T0, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                            fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]|
        ≤ ∑ t ∈ S ∩ T0, |cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                              fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S ∩ T0, ∫ ω, (Z 0 ω) ^ 4 ∂μ :=
          Finset.sum_le_sum fun _ _ ↦ hcov_pair_le _ _ _ _
      _ = ((S ∩ T0).card : ℝ) * ∫ ω, (Z 0 ω) ^ 4 ∂μ := by simp
      _ ≤ (4 : ℝ) * ∫ ω, (Z 0 ω) ^ 4 ∂μ := by
          gcongr
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hT0_card
  have hsum_pqru :
      (∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, |α p * β q * α r * β u|) =
      (∑ k ∈ R, |α k|) ^ 2 * (∑ k ∈ R, |β k|) ^ 2 := by
    have h1 : ∀ p q r u : ℕ, |α p * β q * α r * β u| = |α p| * |α r| * (|β q| * |β u|) :=
      fun p q r u ↦ by simp only [abs_mul]; ring
    simp_rw [h1]
    calc ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, |α p| * |α r| * (|β q| * |β u|)
        = ∑ p ∈ R, ∑ r ∈ R, ∑ q ∈ R, ∑ u ∈ R, |α p| * |α r| * (|β q| * |β u|) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (∑ p ∈ R, ∑ r ∈ R, |α p| * |α r|) * (∑ q ∈ R, ∑ u ∈ R, |β q| * |β u|) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (∑ k ∈ R, |α k|) ^ 2 * (∑ k ∈ R, |β k|) ^ 2 := by
          have hA : (∑ k ∈ R, |α k|) ^ 2 = ∑ p ∈ R, ∑ r ∈ R, |α p| * |α r| := by
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          have hB : (∑ k ∈ R, |β k|) ^ 2 = ∑ q ∈ R, ∑ u ∈ R, |β q| * |β u| := by
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [hA, hB]
  calc Var[fun ω ↦ ∑ t ∈ S, P t ω; μ]
      ≤ |Var[fun ω ↦ ∑ t ∈ S, P t ω; μ]| := le_abs_self _
    _ = |∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, (α p * β q * α r * β u) *
          ∑ s ∈ S, ∑ t ∈ S,
            cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]| := by rw [hvar_exp]
    _ ≤ ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R, |α p * β q * α r * β u| *
          ∑ s ∈ S, |∑ t ∈ S, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                                  fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ p ∈ R, ∑ q ∈ R, ∑ r ∈ R, ∑ u ∈ R,
          |α p * β q * α r * β u| * (4 * (S.card : ℝ) * ∫ ω, (Z 0 ω) ^ 4 ∂μ) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ∑ s ∈ S, |∑ t ∈ S, cov[fun ω ↦ Z' (t - (p : ℤ)) ω * Z' (t + i - (q : ℤ)) ω,
                                     fun ω ↦ Z' (s - (r : ℤ)) ω * Z' (s + i - (u : ℤ)) ω; μ]|
            ≤ ∑ _ ∈ S, (4 * ∫ ω, (Z 0 ω) ^ 4 ∂μ) :=
              Finset.sum_le_sum fun s _ ↦ hinner_t_le p q r u s
          _ = 4 * (S.card : ℝ) * ∫ ω, (Z 0 ω) ^ 4 ∂μ := by simp; ring
    _ = 4 * (S.card : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
          (∑ k ∈ R, |α k|) ^ 2 * (∑ k ∈ R, |β k|) ^ 2 := by
        simp_rw [← Finset.sum_mul]
        rw [hsum_pqru]
        ring

private lemma tendsto_eLpNorm_mul_maTrunc_sub {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (hβ : Summable (fun k : ℕ ↦ |β k|)) (t i : ℤ) :
    Tendsto (fun L : ℕ ↦
        eLpNorm (fun ω ↦ causalLinearProcess (maTruncFilter α L) Z t ω *
            causalLinearProcess (maTruncFilter β L) Z (t + i) ω -
          causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω) 2 μ)
      atTop (𝓝 0) := by
  let AL (L : ℕ) := causalLinearProcess (maTruncFilter α L) Z t
  let BL (L : ℕ) := causalLinearProcess (maTruncFilter β L) Z (t + i)
  let A := causalLinearProcess α Z t
  let B := causalLinearProcess β Z (t + i)
  have hA4 := causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα t
  have hB4 := causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hβ (t + i)
  have hA_bound : eLpNorm A 4 μ ≤ ENNReal.ofReal (∑' k : ℕ, |α k|) * eLpNorm (Z 0) 4 μ := by
    have h4 :=
      (eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα t).1
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hα] at h4
  have hBL_bound : ∀ L, eLpNorm (BL L) 4 μ ≤
      ENNReal.ofReal (∑' k : ℕ, |β k|) * eLpNorm (Z 0) 4 μ := fun L ↦ by
    have h4 := (eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter β L) (t + i)).1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (summable_abs_maTruncFilter β L)] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (tsum_abs_maTruncFilter_le hβ L)) zero_le)
  let C1 := eLpNorm (Z 0) 4 μ * (ENNReal.ofReal (∑' k : ℕ, |β k|) * eLpNorm (Z 0) 4 μ)
  let C2 := eLpNorm (Z 0) 4 μ * (ENNReal.ofReal (∑' k : ℕ, |α k|) * eLpNorm (Z 0) 4 μ)
  have hC1_ne : C1 ≠ ⊤ := ENNReal.mul_ne_top hZ_mem4.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_mem4.eLpNorm_ne_top)
  have hC2_ne : C2 ≠ ⊤ := ENNReal.mul_ne_top hZ_mem4.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_mem4.eLpNorm_ne_top)
  have h1_le : ∀ L,
      eLpNorm (fun ω ↦ (AL L ω - A ω) * BL L ω) 2 μ ≤
        ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * C1 := by
    intro L
    have hae : (fun ω ↦ AL L ω - A ω) =ᵐ[μ] -causalLinearProcess (tailFilter α L) Z t := by
      filter_upwards [causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hα L t] with ω hω
      change AL L ω - A ω = -causalLinearProcess (tailFilter α L) Z t ω
      linarith
    have htail4 := eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_tailFilter hα L) t
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (summable_abs_tailFilter hα L)] at htail4
    have hsub_le : eLpNorm (fun ω ↦ AL L ω - A ω) 4 μ ≤
        ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * eLpNorm (Z 0) 4 μ := by
      rw [eLpNorm_congr_ae hae, eLpNorm_neg]; exact htail4.1
    have hAL4 := causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter α L) t
    have hBL4 := causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter β L) (t + i)
    calc eLpNorm (fun ω ↦ (AL L ω - A ω) * BL L ω) 2 μ
        ≤ eLpNorm (fun ω ↦ AL L ω - A ω) 4 μ * eLpNorm (BL L) 4 μ :=
          eLpNorm_mul_two_le (hAL4.sub hA4) hBL4
      _ ≤ (ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * eLpNorm (Z 0) 4 μ) *
            (ENNReal.ofReal (∑' k : ℕ, |β k|) * eLpNorm (Z 0) 4 μ) :=
          mul_le_mul' hsub_le (hBL_bound L)
      _ = ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * C1 := mul_assoc _ _ _
  have h2_le : ∀ L,
      eLpNorm (fun ω ↦ A ω * (BL L ω - B ω)) 2 μ ≤
        ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * C2 := by
    intro L
    have hae : (fun ω ↦ BL L ω - B ω) =ᵐ[μ]
        -causalLinearProcess (tailFilter β L) Z (t + i) := by
      filter_upwards [causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hβ L (t + i)] with ω hω
      change BL L ω - B ω = -causalLinearProcess (tailFilter β L) Z (t + i) ω
      linarith
    have htail4 := eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_tailFilter hβ L) (t + i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (summable_abs_tailFilter hβ L)] at htail4
    have hsub_le : eLpNorm (fun ω ↦ BL L ω - B ω) 4 μ ≤
        ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * eLpNorm (Z 0) 4 μ := by
      rw [eLpNorm_congr_ae hae, eLpNorm_neg]; exact htail4.1
    have hBL4 := causalLinearProcess_memLp_four hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter β L) (t + i)
    calc eLpNorm (fun ω ↦ A ω * (BL L ω - B ω)) 2 μ
        ≤ eLpNorm A 4 μ * eLpNorm (fun ω ↦ BL L ω - B ω) 4 μ :=
          eLpNorm_mul_two_le hA4 (hBL4.sub hB4)
      _ ≤ (ENNReal.ofReal (∑' k : ℕ, |α k|) * eLpNorm (Z 0) 4 μ) *
            (ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * eLpNorm (Z 0) 4 μ) :=
          mul_le_mul' hA_bound hsub_le
      _ = ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * C2 := by ring
  have hlim1 :
      Tendsto (fun L ↦ ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * C1) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_tsum_abs_tailFilter hα))
        (Or.inr hC1_ne)
  have hlim2 :
      Tendsto (fun L ↦ ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * C2) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_tsum_abs_tailFilter hβ))
        (Or.inr hC2_ne)
  have hsum_le : ∀ L,
      eLpNorm (fun ω ↦ AL L ω * BL L ω - A ω * B ω) 2 μ ≤
        ENNReal.ofReal (∑' k : ℕ, |tailFilter α L k|) * C1 +
          ENNReal.ofReal (∑' k : ℕ, |tailFilter β L k|) * C2 := by
    intro L
    have heq : (fun ω ↦ AL L ω * BL L ω - A ω * B ω) =
        (fun ω ↦ (AL L ω - A ω) * BL L ω) + (fun ω ↦ A ω * (BL L ω - B ω)) := by
      ext ω; simp only [Pi.add_apply]; ring
    rw [heq]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (h1_le L) (h2_le L))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlim1.add hlim2) (fun _ ↦ zero_le) hsum_le

end

/-- Finite-sample variance bound for lag-product sums of two $\ell^1$ causal linear processes
driven by common i.i.d. finite-fourth-moment innovations. -/
theorem variance_sum_finset_mul_causalLinearProcess_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (hβ : Summable (fun k : ℕ ↦ |β k|))
    (S : Finset ℤ) (i : ℤ) :
    Var[fun ω ↦ ∑ t ∈ S, causalLinearProcess α Z t ω *
        causalLinearProcess β Z (t + i) ω; μ] ≤
      4 * (S.card : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
        (∑' k : ℕ, |α k|) ^ 2 * (∑' k : ℕ, |β k|) ^ 2 := by
  let YL : ℕ → Ω → ℝ := fun L ω ↦
    ∑ t ∈ S, causalLinearProcess (maTruncFilter α L) Z t ω *
      causalLinearProcess (maTruncFilter β L) Z (t + i) ω
  let Y : Ω → ℝ := fun ω ↦
    ∑ t ∈ S, causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω
  have hY_mem2 : MemLp Y 2 μ :=
    sum_causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ S i
  have hYL_mem2 : ∀ L : ℕ, MemLp (YL L) 2 μ := fun L ↦
    sum_causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter α L) (summable_abs_maTruncFilter β L) S i
  have h_eLp_tend : Tendsto (fun L : ℕ ↦ eLpNorm (YL L - Y) 2 μ) atTop (𝓝 0) := by
    have hsum_le : ∀ L : ℕ, eLpNorm (YL L - Y) 2 μ ≤
        ∑ t ∈ S, eLpNorm (fun ω ↦
          causalLinearProcess (maTruncFilter α L) Z t ω *
            causalLinearProcess (maTruncFilter β L) Z (t + i) ω -
          causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω) 2 μ := by
      intro L
      have heq : YL L - Y = ∑ t ∈ S, fun ω ↦
          causalLinearProcess (maTruncFilter α L) Z t ω *
            causalLinearProcess (maTruncFilter β L) Z (t + i) ω -
          causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω := by
        ext ω; simp only [Pi.sub_apply, Finset.sum_apply, YL, Y, ← Finset.sum_sub_distrib]
      rw [heq]
      exact eLpNorm_sum_le one_le_two
    have hfin_tend : Tendsto (fun L : ℕ ↦ ∑ t ∈ S, eLpNorm (fun ω ↦
        causalLinearProcess (maTruncFilter α L) Z t ω *
          causalLinearProcess (maTruncFilter β L) Z (t + i) ω -
        causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω) 2 μ)
        atTop (𝓝 0) := by
      clear YL Y hY_mem2 hYL_mem2 hsum_le
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa only [zero_add] using
          (tendsto_eLpNorm_mul_maTrunc_sub hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ a i).add
            ih
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfin_tend
      (fun _ ↦ zero_le) hsum_le
  have hvar_tend := tendsto_variance_of_tendsto_eLpNorm_sub hY_mem2 hYL_mem2 h_eLp_tend
  have hM4_nn : 0 ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hbound : ∀ L : ℕ, Var[YL L; μ] ≤
      4 * (S.card : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
        (∑' k : ℕ, |α k|) ^ 2 * (∑' k : ℕ, |β k|) ^ 2 := fun L ↦ by
    refine (variance_sum_finset_mul_maTrunc_le hZ_indep hZ_ident hZ_mem4 α β L S i).trans ?_
    have hα_le := hα.sum_le_tsum (Finset.range (L + 1)) fun _ _ ↦ abs_nonneg _
    have hβ_le := hβ.sum_le_tsum (Finset.range (L + 1)) fun _ _ ↦ abs_nonneg _
    have hα_nn : 0 ≤ ∑ k ∈ Finset.range (L + 1), |α k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hβ_nn : 0 ≤ ∑ k ∈ Finset.range (L + 1), |β k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    gcongr
  exact le_of_tendsto hvar_tend (.of_forall hbound)

/-- Shift-invariance of the expectation of finite-set lag-product sums for two $\ell^1$ causal
linear processes driven by common i.i.d. finite-fourth-moment innovations. -/
theorem integral_sum_finset_mul_causalLinearProcess_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (hβ : Summable (fun k : ℕ ↦ |β k|))
    (S : Finset ℤ) (i : ℤ) :
    ∫ ω, (∑ t ∈ S, causalLinearProcess α Z t ω *
        causalLinearProcess β Z (t + i) ω) ∂μ =
      (S.card : ℝ) * ∫ ω, causalLinearProcess α Z 0 ω *
        causalLinearProcess β Z i ω ∂μ := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have h_pt : ∀ t : ℤ,
      ∫ ω, causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω ∂μ =
        ∫ ω, causalLinearProcess α Z 0 ω * causalLinearProcess β Z i ω ∂μ := by
    intro t
    have h_trunc : ∀ L : ℕ,
        ∫ ω, causalLinearProcess (maTruncFilter α L) Z t ω *
            causalLinearProcess (maTruncFilter β L) Z (t + i) ω ∂μ =
          ∫ ω, causalLinearProcess (maTruncFilter α L) Z 0 ω *
            causalLinearProcess (maTruncFilter β L) Z i ω ∂μ := by
      intro L
      let R := Finset.range (L + 1)
      have h_eval (u v : ℤ) :
          ∫ ω, causalLinearProcess (maTruncFilter α L) Z u ω *
              causalLinearProcess (maTruncFilter β L) Z v ω ∂μ =
            ∑ p ∈ R, ∑ q ∈ R, (α p * β q) *
              ∫ ω, Z (u - (p : ℤ)) ω * Z (v - (q : ℤ)) ω ∂μ := by
        have hfun : (fun ω ↦ causalLinearProcess (maTruncFilter α L) Z u ω *
              causalLinearProcess (maTruncFilter β L) Z v ω) =
            fun ω ↦ ∑ p ∈ R, ∑ q ∈ R, (α p * β q) * (Z (u - (p : ℤ)) ω * Z (v - (q : ℤ)) ω) := by
          ext ω
          rw [causalLinearProcess_maTruncFilter_eq, causalLinearProcess_maTruncFilter_eq,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
        have hint_pq : ∀ p q, Integrable
            (fun ω ↦ (α p * β q) * (Z (u - (p : ℤ)) ω * Z (v - (q : ℤ)) ω)) μ := fun p q ↦
          ((memLp_two_mul_of_memLp_four (iid_memLp_four hZ_ident hZ_mem4 _)
            (iid_memLp_four hZ_ident hZ_mem4 _)).const_mul _).integrable one_le_two
        rw [hfun, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pq p q]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
        exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
      rw [h_eval t (t + i), h_eval 0 i]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      by_cases hqp : (q : ℤ) - (p : ℤ) = i
      · rw [show t + i - (q : ℤ) = t - (p : ℤ) by omega, show i - (q : ℤ) = 0 - (p : ℤ) by omega]
        simp_rw [← sq]; rw [hWN.integral_sq_eq, hWN.integral_sq_eq]
      · rw [hWN.integral_mul_eq_zero (by omega), hWN.integral_mul_eq_zero (by omega)]
    have h_tend (u : ℤ) :
        Tendsto (fun L : ℕ ↦
            ∫ ω, causalLinearProcess (maTruncFilter α L) Z u ω *
              causalLinearProcess (maTruncFilter β L) Z (u + i) ω ∂μ)
          atTop (𝓝 (∫ ω, causalLinearProcess α Z u ω *
            causalLinearProcess β Z (u + i) ω ∂μ)) := by
      have h_diff_tend :
          Tendsto (fun L : ℕ ↦
              (eLpNorm (fun ω ↦ causalLinearProcess (maTruncFilter α L) Z u ω *
                  causalLinearProcess (maTruncFilter β L) Z (u + i) ω -
                causalLinearProcess α Z u ω * causalLinearProcess β Z (u + i) ω) 2 μ).toReal)
            atTop (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (tendsto_eLpNorm_mul_maTrunc_sub hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ u i)
        simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
      have h_norm_le : ∀ L : ℕ,
          ‖(∫ ω, causalLinearProcess (maTruncFilter α L) Z u ω *
                causalLinearProcess (maTruncFilter β L) Z (u + i) ω ∂μ) -
              (∫ ω, causalLinearProcess α Z u ω *
                causalLinearProcess β Z (u + i) ω ∂μ)‖ ≤
            (eLpNorm (fun ω ↦ causalLinearProcess (maTruncFilter α L) Z u ω *
                causalLinearProcess (maTruncFilter β L) Z (u + i) ω -
              causalLinearProcess α Z u ω * causalLinearProcess β Z (u + i) ω) 2 μ).toReal := by
        intro L
        have hm1 := causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
          (summable_abs_maTruncFilter α L) (summable_abs_maTruncFilter β L) u (u + i)
        have hm2 := causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
          hα hβ u (u + i)
        rw [← integral_sub (hm1.integrable one_le_two) (hm2.integrable one_le_two)]
        have h1 := (norm_integral_le_integral_norm _).trans
          ((hm1.sub hm2).integral_norm_le_mul_eLpNorm one_le_two)
        rw [Pi.sub_def] at h1
        simpa only [Measure.real_def, measure_univ, ENNReal.one_rpow,
          ENNReal.toReal_one, one_mul] using h1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_diff_tend
        (fun _ ↦ norm_nonneg _) h_norm_le
    have ht0 := h_tend 0
    simp only [zero_add] at ht0
    exact tendsto_nhds_unique (h_tend t) (ht0.congr fun L ↦ (h_trunc L).symm)
  have hint_t : ∀ t ∈ S, Integrable (fun ω ↦
      causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω) μ := fun t _ ↦
    (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hα hβ t (t + i)).integrable one_le_two
  rw [integral_finsetSum S hint_t]
  simp_rw [h_pt]
  simp only [Finset.sum_const, nsmul_eq_mul]

/-- Centered second-moment bound for finite-set lag-product sums of two $\ell^1$ causal linear
processes driven by common i.i.d. finite-fourth-moment innovations. -/
theorem integral_sq_sub_mean_sum_finset_mul_causalLinearProcess_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {α β : ℕ → ℝ} (hα : Summable (fun k : ℕ ↦ |α k|))
    (hβ : Summable (fun k : ℕ ↦ |β k|))
    (S : Finset ℤ) (i : ℤ) :
    ∫ ω, (∑ t ∈ S, (causalLinearProcess α Z t ω *
        causalLinearProcess β Z (t + i) ω -
          ∫ ω', causalLinearProcess α Z 0 ω' *
            causalLinearProcess β Z i ω' ∂μ)) ^ 2 ∂μ ≤
      4 * (S.card : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
        (∑' k : ℕ, |α k|) ^ 2 * (∑' k : ℕ, |β k|) ^ 2 := by
  let Y : Ω → ℝ := fun ω ↦
    ∑ t ∈ S, causalLinearProcess α Z t ω * causalLinearProcess β Z (t + i) ω
  have hY_mem2 :=
    sum_causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ S i
  have hmean := integral_sum_finset_mul_causalLinearProcess_eq
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ S i
  have heq : (fun ω ↦ (∑ t ∈ S, (causalLinearProcess α Z t ω *
        causalLinearProcess β Z (t + i) ω -
          ∫ ω', causalLinearProcess α Z 0 ω' * causalLinearProcess β Z i ω' ∂μ)) ^ 2) =
      fun ω ↦ (Y ω - μ[Y]) ^ 2 := by
    ext ω; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hmean]
  rw [heq, ← variance_eq_integral hY_mem2.aemeasurable]
  exact variance_sum_finset_mul_causalLinearProcess_le
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hα hβ S i

end VarianceAndMeanSqBounds

/-! ### 3. Uniform Moving-Average Truncation Bound and Sample Autocovariance Consistency -/

section Consistency

private lemma autocovariance_causalLinearProcess_eq_integral_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (i : ℤ) :
    autocovariance (causalLinearProcess ψ Z) μ i =
      ∫ ω, causalLinearProcess ψ Z 0 ω * causalLinearProcess ψ Z i ω ∂μ := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  rw [autocovariance_apply, covariance_comm,
    covariance_eq_sub (hWN.memLp_causalLinearProcess hψ 0) (hWN.memLp_causalLinearProcess hψ i),
    hWN.integral_causalLinearProcess_eq_zero hψ 0,
    hWN.integral_causalLinearProcess_eq_zero hψ i, mul_zero, sub_zero]
  rfl

/-- Uniform-in-$N$ $L^2$ tail bound for moving-average truncation of centered lag-product sums
at lag $i \in \mathbb{N}$. -/
theorem integral_sq_sum_Icc_causalLinearProcess_sub_maTrunc_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (M : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i : ℕ) :
    let X := causalLinearProcess ψ Z
    let XM := causalLinearProcess (maTruncFilter ψ M) Z
    ∫ ω, ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ((X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
          (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)))) ^ 2 ∂μ ≤
      16 * (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
        (∑' k : ℕ, |tailFilter ψ M k|) ^ 2 := by
  intro X XM
  let R := causalLinearProcess (tailFilter ψ M) Z
  have hψM := summable_abs_maTruncFilter ψ M
  have hψT := summable_abs_tailFilter hψ M
  let S := Finset.Icc (1 : ℤ) (N : ℤ)
  have hS_card : S.card = N := by simp only [S, Int.card_Icc]; omega
  have hae_t : ∀ᵐ ω ∂μ, ∀ t ∈ S,
      X t ω * X (t + (i : ℤ)) ω - XM t ω * XM (t + (i : ℤ)) ω =
        R t ω * X (t + (i : ℤ)) ω + XM t ω * R (t + (i : ℤ)) ω := by
    refine ae_finset_all S fun t _ ↦ ?_
    filter_upwards [causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hψ M t,
      causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hψ M (t + (i : ℤ))] with ω hω1 hω2
    change X t ω - XM t ω = R t ω at hω1
    change X (t + (i : ℤ)) ω - XM (t + (i : ℤ)) ω = R (t + (i : ℤ)) ω at hω2
    linear_combination (X (t + (i : ℤ)) ω) * hω1 + (XM t ω) * hω2
  have hcov_diff :
      autocovariance X μ (i : ℤ) - autocovariance XM μ (i : ℤ) =
        (∫ ω, R 0 ω * X (i : ℤ) ω ∂μ) + (∫ ω, XM 0 ω * R (i : ℤ) ω ∂μ) := by
    rw [autocovariance_causalLinearProcess_eq_integral_mul
        hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ (i : ℤ),
      autocovariance_causalLinearProcess_eq_integral_mul
        hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψM (i : ℤ)]
    have hintX := (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hψ hψ 0 (i : ℤ)).integrable one_le_two
    have hintXM := (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hψM hψM 0 (i : ℤ)).integrable one_le_two
    have hintRX := (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hψT hψ 0 (i : ℤ)).integrable one_le_two
    have hintXMR := (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hψM hψT 0 (i : ℤ)).integrable one_le_two
    have hae0 :
        (fun ω ↦ X 0 ω * X (i : ℤ) ω - XM 0 ω * XM (i : ℤ) ω) =ᵐ[μ]
        (fun ω ↦ R 0 ω * X (i : ℤ) ω + XM 0 ω * R (i : ℤ) ω) := by
      filter_upwards [causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
          hψ M 0,
        causalLinearProcess_sub_maTrunc_ae hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
          hψ M (i : ℤ)] with ω hω1 hω2
      change X 0 ω - XM 0 ω = R 0 ω at hω1
      change X (i : ℤ) ω - XM (i : ℤ) ω = R (i : ℤ) ω at hω2
      linear_combination (X (i : ℤ) ω) * hω1 + (XM 0 ω) * hω2
    rw [← integral_sub hintX hintXM, integral_congr_ae hae0, integral_add hintRX hintXMR]
  let F1 : Ω → ℝ := fun ω ↦ ∑ t ∈ S, (R t ω * X (t + (i : ℤ)) ω - ∫ ω', R 0 ω' * X (i : ℤ) ω' ∂μ)
  let F2 : Ω → ℝ := fun ω ↦
    ∑ t ∈ S, (XM t ω * R (t + (i : ℤ)) ω - ∫ ω', XM 0 ω' * R (i : ℤ) ω' ∂μ)
  have hF1_mem2 : MemLp F1 2 μ := by
    have hsum := memLp_finsetSum' S fun t _ ↦
      (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hψT hψ t (t + (i : ℤ))).sub (memLp_const (∫ ω', R 0 ω' * X (i : ℤ) ω' ∂μ))
    convert hsum using 1
    ext ω; simp only [F1, Finset.sum_apply, Pi.sub_apply]; dsimp only [R, X]
  have hF2_mem2 : MemLp F2 2 μ := by
    have hsum := memLp_finsetSum' S fun t _ ↦
      (causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
        hψM hψT t (t + (i : ℤ))).sub (memLp_const (∫ ω', XM 0 ω' * R (i : ℤ) ω' ∂μ))
    convert hsum using 1
    ext ω; simp only [F2, Finset.sum_apply, Pi.sub_apply]; dsimp only [XM, R]
  have hae_sq :
      (fun ω ↦ ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ S,
        ((X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
          (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)))) ^ 2) =ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * (F1 ω + F2 ω) ^ 2 := by
    filter_upwards [hae_t] with ω hω
    have hsum_eq :
        (∑ t ∈ S, ((X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
          (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)))) =
        F1 ω + F2 ω := by
      have hterm_eq : ∀ t ∈ S,
          (X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
            (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)) =
          (R t ω * X (t + (i : ℤ)) ω - ∫ ω', R 0 ω' * X (i : ℤ) ω' ∂μ) +
            (XM t ω * R (t + (i : ℤ)) ω - ∫ ω', XM 0 ω' * R (i : ℤ) ω' ∂μ) := by
        intro t ht; linarith [hω t ht, hcov_diff]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    rw [hsum_eq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hle_int :
      ∫ ω, ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ S,
        ((X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
          (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)))) ^ 2 ∂μ ≤
      (N : ℝ)⁻¹ * (2 * ∫ ω, F1 ω ^ 2 ∂μ + 2 * ∫ ω, F2 ω ^ 2 ∂μ) := by
    rw [integral_congr_ae hae_sq]
    have hint_bd : Integrable (fun ω ↦ (N : ℝ)⁻¹ * (2 * F1 ω ^ 2 + 2 * F2 ω ^ 2)) μ :=
      ((hF1_mem2.integrable_sq.const_mul 2).add (hF2_mem2.integrable_sq.const_mul 2)).const_mul _
    calc ∫ ω, (N : ℝ)⁻¹ * (F1 ω + F2 ω) ^ 2 ∂μ
        ≤ ∫ ω, (N : ℝ)⁻¹ * (2 * F1 ω ^ 2 + 2 * F2 ω ^ 2) ∂μ := by
          refine integral_mono ((hF1_mem2.add hF2_mem2).integrable_sq.const_mul _) hint_bd fun ω ↦
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (F1 ω - F2 ω)])
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = (N : ℝ)⁻¹ * (2 * ∫ ω, F1 ω ^ 2 ∂μ + 2 * ∫ ω, F2 ω ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add (hF1_mem2.integrable_sq.const_mul 2)
            (hF2_mem2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
  have hF1_le := integral_sq_sub_mean_sum_finset_mul_causalLinearProcess_le
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψT hψ S (i : ℤ)
  have hF2_le := integral_sq_sub_mean_sum_finset_mul_causalLinearProcess_le
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψM hψT S (i : ℤ)
  rw [hS_card] at hF1_le hF2_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM4_nn : 0 ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hψM_le := tsum_abs_maTruncFilter_le hψ M
  have hψM_nn : 0 ≤ ∑' k : ℕ, |maTruncFilter ψ M k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hF2_le' : ∫ ω, F2 ω ^ 2 ∂μ ≤
      4 * (N : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
        (∑' k : ℕ, |tailFilter ψ M k|) ^ 2 := hF2_le.trans (by gcongr)
  calc ∫ ω, ((Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ S,
        ((X t ω * X (t + (i : ℤ)) ω - autocovariance X μ (i : ℤ)) -
          (XM t ω * XM (t + (i : ℤ)) ω - autocovariance XM μ (i : ℤ)))) ^ 2 ∂μ
      ≤ (N : ℝ)⁻¹ * (2 * ∫ ω, F1 ω ^ 2 ∂μ + 2 * ∫ ω, F2 ω ^ 2 ∂μ) := hle_int
    _ ≤ (N : ℝ)⁻¹ * (2 * (4 * (N : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
          (∑' k : ℕ, |tailFilter ψ M k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2) +
          2 * (4 * (N : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
            (∑' k : ℕ, |tailFilter ψ M k|) ^ 2)) := by gcongr
    _ = 16 * (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 *
          (∑' k : ℕ, |tailFilter ψ M k|) ^ 2 := by
        field_simp [hNpos.ne']; ring

private lemma integral_sq_sub_const_eq_variance_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (c : ℝ) :
    ∫ ω, (Y ω - c) ^ 2 ∂μ = Var[Y; μ] + (μ[Y] - c) ^ 2 := by
  have hint_sub : Integrable (fun ω ↦ Y ω - μ[Y]) μ :=
    (hY.integrable one_le_two).sub (integrable_const _)
  have hint_sq : Integrable (fun ω ↦ (Y ω - μ[Y]) ^ 2) μ :=
    (hY.sub (memLp_const _)).integrable_sq
  have hmean0 : ∫ ω, (Y ω - μ[Y]) ∂μ = 0 := by
    rw [integral_sub (hY.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hexp : (fun ω ↦ (Y ω - c) ^ 2) =
      fun ω ↦ ((Y ω - μ[Y]) ^ 2 + 2 * (μ[Y] - c) * (Y ω - μ[Y])) + (μ[Y] - c) ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add (f := fun ω ↦ (Y ω - μ[Y]) ^ 2 + 2 * (μ[Y] - c) * (Y ω - μ[Y]))
      (g := fun _ ↦ (μ[Y] - c) ^ 2) (hint_sq.add (hint_sub.const_mul _)) (integrable_const _),
    integral_add (f := fun ω ↦ (Y ω - μ[Y]) ^ 2) (g := fun ω ↦ 2 * (μ[Y] - c) * (Y ω - μ[Y]))
      hint_sq (hint_sub.const_mul _),
    integral_const_mul, hmean0, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul, variance_eq_integral hY.aemeasurable]

/-- Mean-square ($L^2$) consistency of the sample autocovariance `linearSampleAutocov` for any
$\ell^1$ causal linear process driven by i.i.d. zero-mean innovations with finite fourth
moment. -/
theorem tendsto_integral_sq_linearSampleAutocov_sub
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (h : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (linearSampleAutocov (causalLinearProcess ψ Z) N h ω -
        autocovariance (causalLinearProcess ψ Z) μ (h : ℤ)) ^ 2 ∂μ) atTop (𝓝 0) := by
  let X := causalLinearProcess ψ Z
  let γh := autocovariance X μ (h : ℤ)
  let Y : ℕ → Ω → ℝ := fun N ω ↦ linearSampleAutocov X N h ω
  have hY_mem2 : ∀ N : ℕ, MemLp (Y N) 2 μ := fun N ↦ by
    simpa only [Y, linearSampleAutocov_def] using
      (sum_causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ hψ
        (Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))) (h : ℤ)).const_mul (N : ℝ)⁻¹
  have h_decomp : ∀ N : ℕ,
      ∫ ω, (Y N ω - γh) ^ 2 ∂μ = Var[Y N; μ] + (μ[Y N] - γh) ^ 2 :=
    fun N ↦ integral_sq_sub_const_eq_variance_add (hY_mem2 N) γh
  have hvar_tend : Tendsto (fun N : ℕ ↦ Var[Y N; μ]) atTop (𝓝 0) := by
    let C : ℝ := 4 * (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 4
    have hvar_le : ∀ᶠ N in atTop, Var[Y N; μ] ≤ (N : ℝ)⁻¹ * C := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [show Y N = fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)),
          X t ω * X (t + (h : ℤ)) ω from linearSampleAutocov_def X N h, variance_const_mul]
      have hvb := variance_sum_finset_mul_causalLinearProcess_le
        hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ hψ
        (Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))) (h : ℤ)
      have hcard : ((Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by rw [Int.card_Icc]; omega :
          (Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))).card ≤ N)
      have hM4 : 0 ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
      calc (N : ℝ)⁻¹ ^ 2 * Var[fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)),
              X t ω * X (t + (h : ℤ)) ω; μ]
          ≤ (N : ℝ)⁻¹ ^ 2 * (4 * ((Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))).card : ℝ) *
              (∫ ω, (Z 0 ω) ^ 4 ∂μ) * (∑' k : ℕ, |ψ k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2) :=
            mul_le_mul_of_nonneg_left hvb (sq_nonneg _)
        _ ≤ (N : ℝ)⁻¹ ^ 2 * (4 * (N : ℝ) * (∫ ω, (Z 0 ω) ^ 4 ∂μ) *
              (∑' k : ℕ, |ψ k|) ^ 2 * (∑' k : ℕ, |ψ k|) ^ 2) := by gcongr
        _ = (N : ℝ)⁻¹ * C := by dsimp only [C]; field_simp [hNpos.ne']
    have hrhs_tend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C) atTop (𝓝 0) := by
      have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
      simpa only [Function.comp_def, zero_mul] using ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (.of_forall fun _ ↦ variance_nonneg _ _) hvar_le
  have hmean_tend : Tendsto (fun N : ℕ ↦ (μ[Y N] - γh) ^ 2) atTop (𝓝 0) := by
    have heq_mean : ∀ᶠ (N : ℕ) in atTop, μ[Y N] - γh = -((h : ℝ) / (N : ℝ)) * γh := by
      filter_upwards [eventually_ge_atTop (max 1 h)] with N hN
      have hN1 : 1 ≤ N := (le_max_left 1 h).trans hN
      have hNh : h ≤ N := (le_max_right 1 h).trans hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hcard : ((Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))).card : ℝ) = (N : ℝ) - (h : ℝ) := by
        rw [Int.card_Icc, show ((N : ℤ) - (h : ℤ) + 1 - 1).toNat = N - h by omega,
          Nat.cast_sub hNh]
      have hint_eq := integral_sum_finset_mul_causalLinearProcess_eq
        hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ hψ
        (Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))) (h : ℤ)
      have hγ_eq := autocovariance_causalLinearProcess_eq_integral_mul
        hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ (h : ℤ)
      have hY_int : μ[Y N] = (N : ℝ)⁻¹ * ((N : ℝ) - (h : ℝ)) * γh := by
        change ∫ ω, linearSampleAutocov X N h ω ∂μ = _
        simp_rw [linearSampleAutocov_apply]
        rw [integral_const_mul, hint_eq, hcard, ← hγ_eq]; ring
      rw [hY_int]; field_simp [hNpos.ne']; ring
    have hrhs_tend : Tendsto (fun N : ℕ ↦ -((h : ℝ) / (N : ℝ)) * γh) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have heq : (fun N : ℕ ↦ -((h : ℝ) / (N : ℝ)) * γh) =
          fun N : ℕ ↦ (-(h : ℝ) * γh) * (N : ℝ)⁻¹ := by ext N; ring
      rw [heq]; simpa only [Function.comp_def, mul_zero] using hinv.const_mul (-(h : ℝ) * γh)
    have hdiff_tend := hrhs_tend.congr' (heq_mean.mono fun _ hN ↦ hN.symm)
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hdiff_tend.pow 2
  simpa only [add_zero, ← h_decomp] using hvar_tend.add hmean_tend

/-- Consistency in probability (`TendstoInMeasure`) of the sample autocovariance
`linearSampleAutocov` for any $\ell^1$ causal linear process driven by i.i.d. zero-mean
innovations with finite fourth moment. -/
theorem tendstoInMeasure_linearSampleAutocov
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (h : ℕ) :
    TendstoInMeasure μ (fun N : ℕ ↦ linearSampleAutocov (causalLinearProcess ψ Z) N h)
      atTop (fun _ ↦ autocovariance (causalLinearProcess ψ Z) μ (h : ℤ)) := by
  let X := causalLinearProcess ψ Z
  let γh := autocovariance X μ (h : ℤ)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hL2 := tendsto_integral_sq_linearSampleAutocov_sub
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ h
  have h_le : ∀ N : ℕ,
      μ {ω | ε ≤ ‖linearSampleAutocov X N h ω - γh‖} ≤
        ENNReal.ofReal ((∫ ω, (linearSampleAutocov X N h ω - γh) ^ 2 ∂μ) / ε ^ 2) := fun N ↦ by
    have hY : MemLp (linearSampleAutocov X N h) 2 μ := by
      simpa only [linearSampleAutocov_def] using
        (sum_causalLinearProcess_mul_memLp_two hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ hψ
          (Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ))) (h : ℤ)).const_mul (N : ℝ)⁻¹
    have hint : Integrable (fun ω ↦ ‖linearSampleAutocov X N h ω - γh‖ ^ 2) μ :=
      (hY.sub (memLp_const γh)).integrable_sq.congr
        (.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
    simpa only [Real.norm_eq_abs, sq_abs] using
      TauCeti.meas_ge_le_integral_sq_div_sq hint hε
  have hrhs : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal ((∫ ω, (linearSampleAutocov X N h ω - γh) ^ 2 ∂μ) / ε ^ 2)) atTop (𝓝 0) := by
    have hdiv := hL2.div_const (ε ^ 2)
    rw [zero_div] at hdiv
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ zero_le) h_le

private lemma tendstoInMeasure_div_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : ℕ → Ω → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hU : TendstoInMeasure μ U atTop (fun _ ↦ a))
    (hV : TendstoInMeasure μ V atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ U N ω / V N ω) atTop (fun _ ↦ a / b) := by
  rw [tendstoInMeasure_iff_norm] at hU hV ⊢
  intro ε hε
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / p.2) (a, b) :=
    continuousAt_fst.div continuousAt_snd hb
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have h_le : ∀ N : ℕ,
      μ {ω | ε ≤ ‖U N ω / V N ω - a / b‖} ≤
        μ {ω | δ ≤ ‖U N ω - a‖} + μ {ω | δ ≤ ‖V N ω - b‖} := fun N ↦ by
    have hsub : {ω | ε ≤ ‖U N ω / V N ω - a / b‖} ⊆
        {ω | δ ≤ ‖U N ω - a‖} ∪ {ω | δ ≤ ‖V N ω - b‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
      have hdist : dist (U N ω, V N ω) (a, b) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact hnot
      have hout := hδ hdist
      rw [Real.dist_eq] at hout
      exact (not_lt_of_ge hω) hout
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hsum := (hU δ hδ_pos).add (hV δ hδ_pos)
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) h_le

/-- Consistency in probability (`TendstoInMeasure`) of the sample autocorrelation
`linearSampleAutocorr` for any $\ell^1$ causal linear process driven by i.i.d. zero-mean
innovations with finite fourth moment and strictly positive lag-$0$ autocovariance
$\gamma_X(0) > 0$. -/
theorem tendstoInMeasure_linearSampleAutocorr
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (hγ0 : 0 < autocovariance (causalLinearProcess ψ Z) μ 0) (h : ℕ) :
    TendstoInMeasure μ (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ Z) N h)
      atTop (fun _ ↦ autocovariance (causalLinearProcess ψ Z) μ (h : ℤ) /
        autocovariance (causalLinearProcess ψ Z) μ 0) := by
  have hcov_h := tendstoInMeasure_linearSampleAutocov
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ h
  have hcov_0 := tendstoInMeasure_linearSampleAutocov
    hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ 0
  simpa only [linearSampleAutocorr_def, Int.ofNat_zero] using
    tendstoInMeasure_div_const hγ0.ne' hcov_h hcov_0

end Consistency

/-! ### 4. Positive Consistency Witness and Zero-Filter Sharpness Witness -/

section Witnesses

private noncomputable def rademacherMeas : Measure (ℤ → Bool) :=
  Measure.infinitePi (Function.const ℤ fairCoinMeasure)

private lemma isProbabilityMeasure_rademacherMeas : IsProbabilityMeasure rademacherMeas := by
  dsimp only [rademacherMeas]
  infer_instance

private lemma rademacherCoordProcess_iid :
    iIndepFun rademacherCoordProcess rademacherMeas ∧
      (∀ t : ℤ, IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0)
        rademacherMeas rademacherMeas) ∧
      (∫ ω, rademacherCoordProcess 0 ω ∂rademacherMeas = 0) ∧
      (Var[rademacherCoordProcess 0; rademacherMeas] = 1) ∧
      MemLp (rademacherCoordProcess 0) 4 rademacherMeas := by
  have : IsProbabilityMeasure rademacherMeas := isProbabilityMeasure_rademacherMeas
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦ by
    have heq : rademacherCoordProcess t = fun ω ↦ φ (ω t) := by
      ext ω; simp [φ, rademacherCoordProcess_apply]
    rw [heq]
    exact hφ.comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherCoordProcess rademacherMeas := by
    change iIndepFun (fun t (ω : ℤ → Bool) ↦ rademacherCoordProcess t ω)
      (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure))
    have heq : rademacherCoordProcess = fun t (ω : ℤ → Bool) ↦ φ (ω t) := by
      ext t ω; simp [φ, rademacherCoordProcess_apply]
    rw [heq]
    exact iIndepFun_infinitePi (Ω := fun _ : ℤ ↦ Bool) (𝓧 := fun _ : ℤ ↦ ℝ)
      (P := fun _ : ℤ ↦ fairCoinMeasure) (X := fun (_ : ℤ) (b : Bool) ↦ φ b) (fun _ ↦ hφ)
  have hident : ∀ t : ℤ, IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0)
      rademacherMeas rademacherMeas := fun t ↦ by
    refine ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    have hcomp (s : ℤ) :
        rademacherMeas.map (rademacherCoordProcess s) = fairCoinMeasure.map φ := by
      have heq : rademacherCoordProcess s = φ ∘ fun ω : ℤ → Bool ↦ ω s := by
        ext ω; simp [φ, rademacherCoordProcess_apply]
      rw [heq, ← Measure.map_map hφ (measurable_pi_apply s)]
      have hmap : rademacherMeas.map (fun ω : ℤ → Bool ↦ ω s) = fairCoinMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) s
      rw [hmap]
    rw [hcomp t, hcomp 0]
  have hmem4 : MemLp (rademacherCoordProcess 0) 4 rademacherMeas := by
    refine MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherCoordProcess_apply]
    cases ω 0 <;> norm_num
  have hWN := isWhiteNoise_rademacherCoordProcess
  refine ⟨hind, hident, ?_, ?_, hmem4⟩
  · simpa only [rademacherMeas] using hWN.integral_eq_zero 0
  · simpa only [rademacherMeas] using hWN.variance_eq 0

/-- Positive witness on a nontrivial probability space: the $\mathrm{MA}(1)$ linear process
$X_t = Z_t + Z_{t-1}$ driven by `rademacherCoordProcess` on $\mathbb{Z} \to \mathrm{Bool}$
satisfies all fourth-moment i.i.d. assumptions, has $\gamma_X(0) = 2 > 0$ and $\gamma_X(1) = 1$,
and exhibits consistency in probability $\hat{\gamma}_N(1) \to 1$ and
$\hat{\rho}_N(1) \to 1/2$. -/
theorem exists_nontrivial_linearSampleAutocov_consistency_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (Z : ℤ → Ω → ℝ)
      (ψ : ℕ → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        0 < autocovariance (causalLinearProcess ψ Z) μ 0 ∧
        autocovariance (causalLinearProcess ψ Z) μ 0 = 2 ∧
        autocovariance (causalLinearProcess ψ Z) μ 1 = 1 ∧
        TendstoInMeasure μ (fun N : ℕ ↦ linearSampleAutocov (causalLinearProcess ψ Z) N 1)
          atTop (fun _ ↦ (1 : ℝ)) ∧
        TendstoInMeasure μ (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ Z) N 1)
          atTop (fun _ ↦ (1 / 2 : ℝ)) := by
  have hprob := isProbabilityMeasure_rademacherMeas
  rcases rademacherCoordProcess_iid with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ψ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  have hψ : Summable (fun k : ℕ ↦ |ψ k|) :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
      simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hWN : IsWhiteNoise rademacherCoordProcess 1 rademacherMeas :=
    isWhiteNoise_rademacherCoordProcess
  have hγ0 :
      autocovariance (causalLinearProcess ψ rademacherCoordProcess) rademacherMeas 0 = 2 := by
    rw [hWN.autocovariance_causalLinearProcess_eq hψ 0, Int.natAbs_zero, one_mul,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [ψ, Finset.sum_range_succ]; norm_num
    · intro k hk; simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hγ1 :
      autocovariance (causalLinearProcess ψ rademacherCoordProcess) rademacherMeas 1 = 1 := by
    rw [hWN.autocovariance_causalLinearProcess_eq hψ 1, Int.natAbs_one, one_mul,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [ψ]
    · intro k hk; simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hγ0_pos :
      0 < autocovariance (causalLinearProcess ψ rademacherCoordProcess) rademacherMeas 0 := by
    rw [hγ0]; norm_num
  have hcov1 := tendstoInMeasure_linearSampleAutocov hind hident hmean hvar hmem4 hψ 1
  have hcorr1 := tendstoInMeasure_linearSampleAutocorr hind hident hmean hvar hmem4 hψ hγ0_pos 1
  rw [Nat.cast_one, hγ1] at hcov1
  rw [Nat.cast_one, hγ1, hγ0] at hcorr1
  exact ⟨ℤ → Bool, inferInstance, rademacherMeas, rademacherCoordProcess, ψ,
    inferInstance, hprob, hind, hident, hmean, hvar, hmem4, hψ, hγ0_pos, hγ0, hγ1,
    hcov1, hcorr1⟩

/-- Sharpness witness on a nontrivial probability space: taking the zero filter $\psi = 0$ keeps
all i.i.d. finite-fourth-moment innovation hypotheses intact while giving $\gamma_X(0) = 0$,
$\hat{\rho}_N(0) = 0 \neq 1$ everywhere, and failure of convergence in probability to $1$. -/
theorem exists_nontrivial_zero_filter_linearSampleAutocorr_ne_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (Z : ℤ → Ω → ℝ)
      (ψ : ℕ → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        autocovariance (causalLinearProcess ψ Z) μ 0 = 0 ∧
        (∀ (N : ℕ) (ω : Ω),
          linearSampleAutocorr (causalLinearProcess ψ Z) N 0 ω = 0 ∧
            linearSampleAutocorr (causalLinearProcess ψ Z) N 0 ω ≠ 1) ∧
        ¬ TendstoInMeasure μ
            (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ Z) N 0)
            atTop (fun _ ↦ (1 : ℝ)) := by
  have hprob := isProbabilityMeasure_rademacherMeas
  rcases rademacherCoordProcess_iid with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ψ : ℕ → ℝ := 0
  have hψ : Summable (fun k : ℕ ↦ |ψ k|) := by simp [ψ]
  have hWN : IsWhiteNoise rademacherCoordProcess 1 rademacherMeas :=
    isWhiteNoise_rademacherCoordProcess
  have hγ0 :
      autocovariance (causalLinearProcess ψ rademacherCoordProcess) rademacherMeas 0 = 0 := by
    rw [hWN.autocovariance_causalLinearProcess_eq hψ 0]; simp [ψ]
  have hX0 : ∀ (t : ℤ) (ω : ℤ → Bool), causalLinearProcess ψ rademacherCoordProcess t ω = 0 :=
    fun t ω ↦ by simp [ψ, causalLinearProcess_apply]
  have hcorr0 : ∀ (N : ℕ) (ω : ℤ → Bool),
      linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω = 0 ∧
        linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω ≠ 1 := by
    intro N ω
    have hcov0 :
        linearSampleAutocov (causalLinearProcess ψ rademacherCoordProcess) N 0 ω = 0 := by
      rw [linearSampleAutocov_apply]
      simp_rw [hX0]
      simp
    rw [linearSampleAutocorr_apply, hcov0, zero_div]
    exact ⟨rfl, zero_ne_one⟩
  have hnot_tend : ¬ TendstoInMeasure rademacherMeas
      (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0)
      atTop (fun _ ↦ (1 : ℝ)) := by
    intro ht
    rw [tendstoInMeasure_iff_norm] at ht
    have hhalf := ht (1 / 2) (by norm_num)
    have hset : ∀ N : ℕ,
        rademacherMeas {ω | (1 / 2 : ℝ) ≤
          ‖linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω - 1‖} = 1 :=
      fun N ↦ by
        have heq : {ω | (1 / 2 : ℝ) ≤
            ‖linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω - 1‖} =
            Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, (hcorr0 N ω).1, zero_sub,
            norm_neg, norm_one]
          norm_num
        rw [heq, measure_univ]
    simp_rw [hset] at hhalf
    exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ≥0∞))
      tendsto_const_nhds hhalf)
  exact ⟨ℤ → Bool, inferInstance, rademacherMeas, rademacherCoordProcess, ψ,
    inferInstance, hprob, hind, hident, hmean, hvar, hmem4, hψ, hγ0, hcorr0, hnot_tend⟩

end Witnesses

end ProbabilityTheory
