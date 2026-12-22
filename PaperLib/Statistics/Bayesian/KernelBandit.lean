/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Bayesian.KernelBanditPosterior
public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Self-Normalized RKHS Test Supermartingale and Kernel Bandit Confidence Bounds

This module builds on `PaperLib.Statistics.Bayesian.KernelBanditPosterior` and
`PaperLib.Statistics.Sequential.ConfidenceSequence` to develop self-normalized reproducing kernel
Hilbert space (RKHS) exponential martingales and anytime-valid Gaussian process (GP) confidence
bounds under conditional sub-Gaussian noise.

## Main definitions

- `ProbabilityTheory.seqPrefix`: finite prefix tuple extracting `(u 0 ω, ..., u (n - 1) ω)`.
- `ProbabilityTheory.kernelSelfNormProcess`: self-normalized RKHS exponential process
  `det(I + λ⁻¹ G_n)⁻¹/² exp(Q_n / (2 R²))`.
- `ProbabilityTheory.gpConfidenceBeta`: GP-UCB confidence width parameter
  `(B + (R / √λ) √(2 (γ + log (1 / δ)))) ^ 2`.
- `ProbabilityTheory.gpSlackConfidenceBeta`: unit-regularized slack GP confidence radius at
  `λ = 1`.

## Main results

- **Gaussian mixture identity and predictable Lebesgue step**:
  `ProbabilityTheory.inv_sqrt_one_add_mul_exp_eq_integral`,
  `ProbabilityTheory.setLIntegral_mul_exp_sub_half_sq_le`.
- **Self-normalized supermartingale, e-process, and noise concentration**:
  `ProbabilityTheory.seqPrefix_def`, `ProbabilityTheory.seqPrefix_apply`,
  `ProbabilityTheory.seqPrefix_succ_eq_snoc`, `ProbabilityTheory.kernelSelfNormProcess_def`,
  `ProbabilityTheory.kernelSelfNormProcess_zero`,
  `ProbabilityTheory.isTestSupermartingale_kernelSelfNormProcess`,
  `ProbabilityTheory.isEProcess_kernelSelfNormProcess`,
  `ProbabilityTheory.measureReal_exists_kernelNoiseQuad_gt_le`.
- **Confidence sequences and uniform GP confidence bounds**:
  `ProbabilityTheory.gpConfidenceBeta_def`, `ProbabilityTheory.gpConfidenceBeta_nonneg`,
  `ProbabilityTheory.sqrt_gpConfidenceBeta`, `ProbabilityTheory.gpConfidenceBeta_mono_gamma`,
  `ProbabilityTheory.gpSlackConfidenceBeta_def`,
  `ProbabilityTheory.gpConfidenceBeta_one_le_gpSlackConfidenceBeta`,
  `ProbabilityTheory.isConfidenceSequence_kernelSelfNorm`,
  `ProbabilityTheory.gpPosterior_confidence_prob_ge`,
  `ProbabilityTheory.gpPosterior_maxInfoGain_confidence_prob_ge`,
  `ProbabilityTheory.gpPosterior_slack_confidence_prob_ge`.
- **Norm-threshold sharpness**:
  `ProbabilityTheory.gpPosterior_deterministic_bound_sharpness`.

## References

- N. Srinivas, A. Krause, S. M. Kakade, and M. W. Seeger, "Information-Theoretic Regret Bounds for
  Gaussian Process Optimization in the Bandit Setting", *IEEE Trans. Inform. Theory* **58** (2012),
  no. 5, 3250–3265, `doi:10.1109/tit.2011.2182033`.
- C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, `ISBN 978-0-262-18253-9`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`,
  `ISBN 978-0-19-953525-5`.
* Dinesh Krishnamoorthy, Francis J. Doyle III, *Personalized Dose Guidance using Safe Bayesian
  Optimization*, arXiv:2210.16944 (2022) (source licensed under CC BY 4.0).

## Tags

kernel bandit, Gaussian process, reproducing kernel Hilbert space, test supermartingale,
e-process, confidence sequence, information gain
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Real

namespace ProbabilityTheory

/-! ### Self-normalized RKHS supermartingale and noise concentration bounds -/

section SelfNormalizedMartingale
private lemma gaussian_mixture_integrand_eq (a η : ℝ) {s : ℝ} (hs : 0 ≤ s) (w : ℝ) :
    Real.exp ((a + Real.sqrt s * w) * η - (a + Real.sqrt s * w) ^ 2 / 2) * Real.exp (-w ^ 2 / 2) =
      Real.exp ((2 * η * a + η ^ 2 * s - a ^ 2) / (2 * (1 + s))) *
        Real.exp (-((1 + s) / 2) * (w - Real.sqrt s * (η - a) / (1 + s)) ^ 2) := by
  set r := Real.sqrt s
  have hr : s = r ^ 2 := (Real.sq_sqrt hs).symm
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [hr]
  field_simp [show 1 + r ^ 2 ≠ 0 by positivity]
  ring

/-- **One-dimensional Gaussian mixture identity**. -/
theorem inv_sqrt_one_add_mul_exp_eq_integral (a η : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt (1 + s))⁻¹ * Real.exp ((2 * η * a + η ^ 2 * s - a ^ 2) / (2 * (1 + s))) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ w : ℝ, Real.exp ((a + Real.sqrt s * w) * η - (a + Real.sqrt s * w) ^ 2 / 2) *
          Real.exp (-w ^ 2 / 2) := by
  have h1s_pos : 0 < 1 + s := by linarith
  simp_rw [gaussian_mixture_integrand_eq a η hs, integral_const_mul]
  rw [integral_sub_right_eq_self (fun t ↦ Real.exp (-((1 + s) / 2) * t ^ 2)) _,
    integral_gaussian, show Real.pi / ((1 + s) / 2) = (2 * Real.pi) / (1 + s) by
      field_simp [h1s_pos.ne'], Real.sqrt_div (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr h1s_pos).ne']

private lemma tendsto_dyadic_int_floor (x : ℝ) :
    Tendsto (fun k : ℕ ↦ (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 x) := by
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hpow)
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl : x * 2 ^ k ≤ (⌊2 ^ k * x⌋ : ℝ) + 1 := by
      rw [mul_comm]
      exact (Int.lt_floor_add_one _).le
    have hdiv := div_le_div_of_nonneg_right hfl h2.le
    rw [mul_div_cancel_right₀ _ h2.ne', add_div, one_div] at hdiv
    linarith
  · exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
      ((Int.floor_le _).trans (by rw [mul_comm]))

private lemma measurable_dyadic_floor {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) (k : ℕ) :
    Measurable[m] (fun ω ↦ (⌊(2 : ℝ) ^ k * f ω⌋ : ℝ) / (2 : ℝ) ^ k) :=
  ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (Int.measurable_floor.comp (measurable_const.mul hf))).div_const _

private lemma setLIntegral_dyadic_floor_step {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : ∀ ξ : ℝ, Integrable (fun ω ↦ Real.exp (ξ * X ω)) P)
    (hX_mgf : ∀ ξ : ℝ,
      P[fun ω ↦ Real.exp (ξ * X ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (ξ ^ 2 / 2))
    {Ξ W : Ω → ℝ} (hΞ : Measurable[m] Ξ) (hW : Measurable[m] W) (hW_nn : ∀ ω, 0 ≤ W ω)
    {A : Set Ω} (hA : MeasurableSet[m] A) (k : ℕ) :
    ∫⁻ ω in A, ENNReal.ofReal
        (((⌊(2 : ℝ) ^ k * W ω⌋ : ℝ) / (2 : ℝ) ^ k) *
          Real.exp (((⌊(2 : ℝ) ^ k * Ξ ω⌋ : ℝ) / (2 : ℝ) ^ k) * X ω -
            ((⌊(2 : ℝ) ^ k * Ξ ω⌋ : ℝ) / (2 : ℝ) ^ k) ^ 2 / 2)) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P := by
  let Ξk : Ω → ℝ := fun ω ↦ (⌊(2 : ℝ) ^ k * Ξ ω⌋ : ℝ) / (2 : ℝ) ^ k
  let Wk : Ω → ℝ := fun ω ↦ (⌊(2 : ℝ) ^ k * W ω⌋ : ℝ) / (2 : ℝ) ^ k
  let S : ℤ × ℤ → Set Ω := fun p ↦
    A ∩ {ω | ⌊(2 : ℝ) ^ k * Ξ ω⌋ = p.1 ∧ ⌊(2 : ℝ) ^ k * W ω⌋ = p.2}
  have hS_m (p : ℤ × ℤ) : MeasurableSet[m] (S p) :=
    hA.inter ((measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul hΞ))
      measurable_const).inter (measurableSet_eq_fun
      (Int.measurable_floor.comp (measurable_const.mul hW)) measurable_const))
  have hS_disj : Pairwise (Disjoint on S) := fun p q hpq ↦ Set.disjoint_left.mpr
    fun _ hp hq ↦ hpq (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2))
  have hS_union : (⋃ p : ℤ × ℤ, S p) = A := by
    ext ω
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hωA, _⟩ ↦ hωA, fun hωA ↦ ⟨⟨_, _⟩, hωA, rfl, rfl⟩⟩
  have hpiece (p : ℤ × ℤ) :
      ∫⁻ ω in S p, ENNReal.ofReal (Wk ω * Real.exp (Ξk ω * X ω - Ξk ω ^ 2 / 2)) ∂P ≤
        ∫⁻ ω in S p, ENNReal.ofReal (Wk ω) ∂P := by
    by_cases hp2 : p.2 < 0
    · have hemp : S p = ∅ := by
        ext ω
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, _, h2⟩
        have h0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ k * W ω⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hW_nn ω))
        omega
      simp [hemp]
    · set ξ : ℝ := (p.1 : ℝ) / (2 : ℝ) ^ k
      set c : ℝ := (p.2 : ℝ) / (2 : ℝ) ^ k
      have hc_nn : 0 ≤ c := by
        have : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast not_lt.mp hp2
        positivity
      have hcongr1 : Set.EqOn
          (fun ω ↦ ENNReal.ofReal (Wk ω * Real.exp (Ξk ω * X ω - Ξk ω ^ 2 / 2)))
          (fun ω ↦ ENNReal.ofReal (c * Real.exp (-ξ ^ 2 / 2) * Real.exp (ξ * X ω))) (S p) := by
        intro ω hω
        simp only [S, mem_inter_iff, mem_ofPred_eq] at hω
        dsimp only [Wk, Ξk]
        rw [hω.2.1, hω.2.2]
        congr 1
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [ξ, c]
        ring
      have hcongr2 : Set.EqOn (fun ω ↦ ENNReal.ofReal (Wk ω)) (fun _ ↦ ENNReal.ofReal c)
          (S p) := fun ω hω ↦ by
        simp only [S, mem_inter_iff, mem_ofPred_eq] at hω
        simp [Wk, hω.2.2, c]
      rw [setLIntegral_congr_fun (hm _ (hS_m p)) hcongr1,
        setLIntegral_congr_fun (hm _ (hS_m p)) hcongr2,
        ← ofReal_integral_eq_lintegral_ofReal ((hX_int ξ).const_mul _).integrableOn
          (Eventually.of_forall fun _ ↦
            mul_nonneg (mul_nonneg hc_nn (Real.exp_nonneg _)) (Real.exp_nonneg _)),
        integral_const_mul]
      have hcond : ∫ ω in S p, Real.exp (ξ * X ω) ∂P ≤
          ∫ ω in S p, Real.exp (ξ ^ 2 / 2) ∂P := by
        rw [← setIntegral_condExp hm (hX_int ξ) (hS_m p)]
        exact setIntegral_mono_ae integrable_condExp.integrableOn
          (integrable_const _).integrableOn (hX_mgf ξ)
      calc ENNReal.ofReal (c * Real.exp (-ξ ^ 2 / 2) * ∫ ω in S p, Real.exp (ξ * X ω) ∂P)
          ≤ ENNReal.ofReal (c * Real.exp (-ξ ^ 2 / 2) * ∫ ω in S p, Real.exp (ξ ^ 2 / 2) ∂P) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left hcond (mul_nonneg hc_nn (Real.exp_nonneg _)))
        _ = ENNReal.ofReal (c * P.real (S p)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm (P.real (S p)), ← mul_assoc,
              mul_assoc c, ← Real.exp_add, show -ξ ^ 2 / 2 + ξ ^ 2 / 2 = 0 by ring,
              Real.exp_zero, mul_one, mul_comm]
        _ = ∫⁻ _ in S p, ENNReal.ofReal c ∂P := by
            rw [ENNReal.ofReal_mul hc_nn, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top P (S p)), setLIntegral_const]
  calc ∫⁻ ω in A, ENNReal.ofReal (Wk ω * Real.exp (Ξk ω * X ω - Ξk ω ^ 2 / 2)) ∂P
      = ∑' p : ℤ × ℤ, ∫⁻ ω in S p,
          ENNReal.ofReal (Wk ω * Real.exp (Ξk ω * X ω - Ξk ω ^ 2 / 2)) ∂P := by
        rw [← hS_union, lintegral_iUnion (fun p ↦ hm _ (hS_m p)) hS_disj]
    _ ≤ ∑' p : ℤ × ℤ, ∫⁻ ω in S p, ENNReal.ofReal (Wk ω) ∂P := tsum_le_tsum hpiece
    _ = ∫⁻ ω in A, ENNReal.ofReal (Wk ω) ∂P := by
        rw [← hS_union, lintegral_iUnion (fun p ↦ hm _ (hS_m p)) hS_disj]
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P := lintegral_mono fun ω ↦
        ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
          ((Int.floor_le _).trans (by rw [mul_comm])))

/-- **Predictable sub-Gaussian Lebesgue-integral step**. -/
theorem setLIntegral_mul_exp_sub_half_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hX_int : ∀ ξ : ℝ, Integrable (fun ω ↦ Real.exp (ξ * X ω)) P)
    (hX_mgf : ∀ ξ : ℝ, P[fun ω ↦ Real.exp (ξ * X ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (ξ ^ 2 / 2))
    {Ξ W : Ω → ℝ} (hΞ : Measurable[m] Ξ) (hW : Measurable[m] W) (hW_nn : ∀ ω, 0 ≤ W ω)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (W ω * Real.exp (Ξ ω * X ω - Ξ ω ^ 2 / 2)) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P := by
  -- Step 1: Approximate Ξ and W from below by m-measurable dyadic floor simple functions.
  let Ξk : ℕ → Ω → ℝ := fun k ω ↦ (⌊(2 : ℝ) ^ k * Ξ ω⌋ : ℝ) / (2 : ℝ) ^ k
  let Wk : ℕ → Ω → ℝ := fun k ω ↦ (⌊(2 : ℝ) ^ k * W ω⌋ : ℝ) / (2 : ℝ) ^ k
  let fk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal (Wk k ω * Real.exp (Ξk k ω * X ω - Ξk k ω ^ 2 / 2))
  -- Step 2: Verify measurability and pointwise convergence of the dyadic approximants.
  have hfk_meas (k : ℕ) : Measurable (fk k) :=
    Measurable.ennreal_ofReal (Measurable.mul ((measurable_dyadic_floor hW k).mono hm le_rfl)
      (Real.continuous_exp.measurable.comp
        ((((measurable_dyadic_floor hΞ k).mono hm le_rfl).mul hX).sub
          (((measurable_dyadic_floor hΞ k).mono hm le_rfl).pow_const 2 |>.div_const 2))))
  have htend (ω : Ω) : Tendsto (fun k ↦ fk k ω) atTop
      (𝓝 (ENNReal.ofReal (W ω * Real.exp (Ξ ω * X ω - Ξ ω ^ 2 / 2)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_dyadic_int_floor (W ω)).mul (Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_dyadic_int_floor (Ξ ω)).mul tendsto_const_nhds).sub
          (((tendsto_dyadic_int_floor (Ξ ω)).pow 2).div_const 2))))
  -- Step 3: Apply the cellwise conditional-MGF bound and pass to the limit via Fatou's lemma.
  have hstep (k : ℕ) : ∫⁻ ω in A, fk k ω ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P :=
    setLIntegral_dyadic_floor_step hm hX_int hX_mgf hΞ hW hW_nn hA k
  rw [show (fun ω ↦ ENNReal.ofReal (W ω * Real.exp (Ξ ω * X ω - Ξ ω ^ 2 / 2))) =
      fun ω ↦ Filter.liminf (fun k ↦ fk k ω) atTop from funext fun ω ↦ (htend ω).liminf_eq.symm]
  exact (lintegral_liminf_le hfk_meas).trans
    ((Filter.liminf_le_liminf (Eventually.of_forall hstep)).trans_eq (Filter.liminf_const _))

/-- Prefix tuple `seqPrefix u n ω : Fin n → α` extracting `(u 0 ω, ..., u (n - 1) ω)`. -/
@[expose] def seqPrefix {α Ω : Type*} (u : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin n → α :=
  fun i ↦ u i.val ω

/-- Unfolding formula for `seqPrefix`. -/
lemma seqPrefix_def {α Ω : Type*} (u : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    seqPrefix u n ω = fun i ↦ u i.val ω := rfl

@[simp, grind =] lemma seqPrefix_apply {α Ω : Type*} (u : ℕ → Ω → α) (n : ℕ) (ω : Ω) (i : Fin n) :
    seqPrefix u n ω i = u i.val ω := rfl

/-- Appending the `n`-th coordinate converts `seqPrefix u n ω` to `seqPrefix u (n + 1) ω`. -/
theorem seqPrefix_succ_eq_snoc {α Ω : Type*} (u : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    seqPrefix u (n + 1) ω = Fin.snoc (seqPrefix u n ω) (u n ω) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- Self-normalized RKHS exponential process. -/
@[expose] noncomputable def kernelSelfNormProcess {Z Ω : Type*} (K : Z → Z → ℝ) (lam R : ℝ)
    (Z_seq : ℕ → Ω → Z) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (1 + lam⁻¹ • kernelSampleGram K (seqPrefix Z_seq n ω)).det)⁻¹ *
    Real.exp (kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / (2 * R ^ 2))

/-- Unfolding formula for `kernelSelfNormProcess`. -/
lemma kernelSelfNormProcess_def {Z Ω : Type*} (K : Z → Z → ℝ) (lam R : ℝ)
    (Z_seq : ℕ → Ω → Z) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kernelSelfNormProcess K lam R Z_seq ε n ω =
      (Real.sqrt (1 + lam⁻¹ • kernelSampleGram K (seqPrefix Z_seq n ω)).det)⁻¹ *
        Real.exp (kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / (2 * R ^ 2)) :=
  rfl

@[simp, grind =] lemma kernelSelfNormProcess_zero {Z Ω : Type*} (K : Z → Z → ℝ) (lam R : ℝ)
    (Z_seq : ℕ → Ω → Z) (ε : ℕ → Ω → ℝ) :
    kernelSelfNormProcess K lam R Z_seq ε 0 = 1 := by
  ext ω
  simp [kernelSelfNormProcess_def]

section ProcessMeasurability
private lemma measurable_matrix_det {Ω n : Type*} [Fintype n] [DecidableEq n]
    {m : MeasurableSpace Ω} {A : Ω → Matrix n n ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) : Measurable[m] (fun ω ↦ (A ω).det) := by
  simp_rw [Matrix.det_apply]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i).const_smul _

private lemma measurable_matrix_inv_entry {Ω n : Type*} [Fintype n] [DecidableEq n]
    {m : MeasurableSpace Ω} {A : Ω → Matrix n n ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) (i j : n) :
    Measurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  simp_rw [show ∀ ω, (A ω)⁻¹ i j = (A ω).det⁻¹ * ((A ω).updateRow j (Pi.single i 1)).det from
    fun ω ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]]
  refine (measurable_matrix_det hA).inv.mul (measurable_matrix_det fun a b ↦ ?_)
  simp_rw [Matrix.updateRow_apply]
  by_cases ha : a = j
  · subst ha
    simp [measurable_const]
  · simp [ha, hA a b]

variable {Z Ω : Type*} [MeasurableSpace Z] {K : Z → Z → ℝ}
  (hK : Measurable (Function.uncurry K)) (lam : ℝ) {m : MeasurableSpace Ω}
  {Z_seq : ℕ → Ω → Z} (n : ℕ) (hZ : ∀ t < n, Measurable[m] (Z_seq t))
include hK hZ

private lemma measurable_kernelSampleGram_add_inv_entry (i j : Fin n) :
    Measurable[m] (fun ω ↦
      (kernelSampleGram K (seqPrefix Z_seq n ω) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ i j) :=
  measurable_matrix_inv_entry
    (A := fun ω ↦ kernelSampleGram K (seqPrefix Z_seq n ω) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun a b ↦ (hK.comp ((hZ a.val a.isLt).prodMk (hZ b.val b.isLt))).add measurable_const) i j

private lemma measurable_kernelRidgeMean_eval {ε : ℕ → Ω → ℝ} {X : Ω → Z}
    (hε : ∀ t < n, Measurable[m] (ε t)) (hX : Measurable[m] X) :
    Measurable[m] (fun ω ↦
      kernelRidgeMean K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) (X ω)) := by
  simp only [kernelRidgeMean_def, dotProduct, Matrix.mulVec, kernelCrossVec_apply, seqPrefix_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hK.comp ((hZ i.val i.isLt).prodMk hX)).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_kernelSampleGram_add_inv_entry hK lam n hZ i j).mul (hε j.val j.isLt))

private lemma measurable_kernelRidgeVar_eval {X : Ω → Z} (hX : Measurable[m] X) :
    Measurable[m] (fun ω ↦ kernelRidgeVar K lam (seqPrefix Z_seq n ω) (X ω)) := by
  simp only [kernelRidgeVar_def, dotProduct, Matrix.mulVec, kernelCrossVec_apply, seqPrefix_apply]
  exact (hK.comp (hX.prodMk hX)).sub (Finset.measurable_sum Finset.univ fun i _ ↦
    (hK.comp ((hZ i.val i.isLt).prodMk hX)).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_kernelSampleGram_add_inv_entry hK lam n hZ i j).mul
        (hK.comp ((hZ j.val j.isLt).prodMk hX))))

private lemma measurable_kernelNoiseQuad_seq {ε : ℕ → Ω → ℝ} (hε : ∀ t < n, Measurable[m] (ε t)) :
    Measurable[m] (fun ω ↦ kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)) := by
  simp only [kernelNoiseQuad_def, dotProduct, Matrix.mulVec, seqPrefix_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hε i.val i.isLt).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦ (hK.comp ((hZ i.val i.isLt).prodMk
        (hZ j.val j.isLt))).mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_kernelSampleGram_add_inv_entry hK lam n hZ j k).mul (hε k.val k.isLt)))

private lemma measurable_kernelInfoGain_seq :
    Measurable[m] (fun ω ↦ kernelInfoGain K lam (seqPrefix Z_seq n ω)) := by
  simp only [kernelInfoGain_def]
  exact measurable_const.mul (Real.measurable_log.comp (measurable_matrix_det fun i j ↦
    measurable_const.add (measurable_const.mul (hK.comp ((hZ i.val i.isLt).prodMk
        (hZ j.val j.isLt))))))
end ProcessMeasurability

private lemma measurable_kernelSelfNormProcess_at {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {K : Z → Z → ℝ}
    (hK : Measurable (Function.uncurry K)) (lam R : ℝ)
    {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
    {ε : ℕ → Ω → ℝ} (hε : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t)) (n : ℕ) :
    Measurable[ℱ n] (kernelSelfNormProcess K lam R Z_seq ε n) := by
  have hZn : ∀ t < n, Measurable[ℱ n] (Z_seq t) := fun t ht ↦ (hZ t).mono (ℱ.mono ht.le) le_rfl
  have hεn : ∀ t < n, Measurable[ℱ n] (ε t) := fun t ht ↦ (hε t).measurable.mono (ℱ.mono ht) le_rfl
  have hdet : Measurable[ℱ n]
      (fun ω ↦ (1 + lam⁻¹ • kernelSampleGram K (seqPrefix Z_seq n ω)).det) :=
    measurable_matrix_det fun i j ↦ measurable_const.add
      (measurable_const.mul (hK.comp ((hZn i.val i.isLt).prodMk (hZn j.val j.isLt))))
  exact hdet.sqrt.inv.mul (Real.continuous_exp.measurable.comp
    ((measurable_kernelNoiseQuad_seq hK lam n hZn hεn).div_const _))

/-- **Self-normalized RKHS exponential test supermartingale**. -/
theorem isTestSupermartingale_kernelSelfNormProcess {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Z → Z → ℝ} (hK_psd : Matrix.PosSemidef K) (hK_meas : Measurable (Function.uncurry K))
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_int : ∀ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε t ω)) P)
    (hε_mgf : ∀ (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2)) :
    IsTestSupermartingale (kernelSelfNormProcess K lam R Z_seq ε) ℱ P := by
  let M := kernelSelfNormProcess K lam R Z_seq ε
  have hadp : StronglyAdapted ℱ M :=
    fun n ↦ (measurable_kernelSelfNormProcess_at hK_meas lam R hZ hε_meas n).stronglyMeasurable
  have hnn : ∀ n ω, 0 ≤ M n ω := fun n ω ↦ by
    dsimp only [M]
    rw [kernelSelfNormProcess_def]
    positivity
  -- Step 1: Prove the one-step Lebesgue supermartingale inequality via Gaussian mixture + Tonelli.
  have hstep_lintegral (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P := by
    let sn : Ω → ℝ := fun ω ↦ kernelRidgeVar K lam (seqPrefix Z_seq n ω) (Z_seq n ω) / lam
    let an : Ω → ℝ :=
      fun ω ↦ kernelRidgeMean K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) (Z_seq n ω) / R
    let Xn : Ω → ℝ := fun ω ↦ ε n ω / R
    have hZn : ∀ t < n, Measurable[ℱ n] (Z_seq t) :=
      fun t ht ↦ (hZ t).mono (ℱ.mono ht.le) le_rfl
    have hεn : ∀ t < n, Measurable[ℱ n] (ε t) :=
      fun t ht ↦ (hε_meas t).measurable.mono (ℱ.mono ht) le_rfl
    have hsn_m : Measurable[ℱ n] sn :=
      (measurable_kernelRidgeVar_eval hK_meas lam n hZn (hZ n)).div_const _
    have han_m : Measurable[ℱ n] an :=
      (measurable_kernelRidgeMean_eval hK_meas lam n hZn hεn (hZ n)).div_const _
    have hMn_m : Measurable[ℱ n] (M n) :=
      measurable_kernelSelfNormProcess_at hK_meas lam R hZ hε_meas n
    have hXn_m : Measurable Xn := ((hε_meas n).measurable.mono (ℱ.le (n + 1)) le_rfl).div_const _
    have hsn_nn (ω : Ω) : 0 ≤ sn ω := div_nonneg (kernelRidgeVar_nonneg hK_psd hlam _ _) hlam.le
    have hM_succ (ω : Ω) : M (n + 1) ω = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ w : ℝ,
        M n ω * Real.exp ((an ω + Real.sqrt (sn ω) * w) * Xn ω -
          (an ω + Real.sqrt (sn ω) * w) ^ 2 / 2) * Real.exp (-w ^ 2 / 2) := by
      have hdet := det_one_add_inv_smul_kernelSampleGram_snoc hK_psd hlam (seqPrefix Z_seq n ω)
        (Z_seq n ω)
      have hquad := kernelNoiseQuad_snoc hK_psd hlam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)
        (Z_seq n ω) (ε n ω)
      have hdet_nn : 0 ≤ (1 + lam⁻¹ • kernelSampleGram K (seqPrefix Z_seq n ω)).det :=
        (one_le_det_one_add_inv_smul_kernelSampleGram hK_psd hlam _).trans' zero_le_one
      have hM_alg : M (n + 1) ω = M n ω * ((Real.sqrt (1 + sn ω))⁻¹ *
          Real.exp ((2 * Xn ω * an ω + Xn ω ^ 2 * sn ω - an ω ^ 2) / (2 * (1 + sn ω)))) := by
        simp only [M, kernelSelfNormProcess_def, seqPrefix_succ_eq_snoc, hdet, hquad,
          Real.sqrt_mul hdet_nn, mul_inv]
        have hexp_eq : kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / (2 * R ^ 2) +
            (2 * Xn ω * an ω + Xn ω ^ 2 * sn ω - an ω ^ 2) / (2 * (1 + sn ω)) =
            (kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) +
              (2 * ε n ω * kernelRidgeMean K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)
                  (Z_seq n ω) +
                ε n ω ^ 2 * (kernelRidgeVar K lam (seqPrefix Z_seq n ω) (Z_seq n ω) / lam) -
                kernelRidgeMean K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) (Z_seq n ω) ^ 2) /
                (1 + kernelRidgeVar K lam (seqPrefix Z_seq n ω) (Z_seq n ω) / lam)) /
              (2 * R ^ 2) := by
          dsimp only [sn, an, Xn]
          have h1sn : 1 + kernelRidgeVar K lam (seqPrefix Z_seq n ω) (Z_seq n ω) / lam ≠ 0 :=
            (add_pos_of_pos_of_nonneg one_pos (div_nonneg (kernelRidgeVar_nonneg hK_psd hlam _ _)
              hlam.le)).ne'
          field_simp [hR.ne', h1sn, hlam.ne']
        rw [← hexp_eq, Real.exp_add, show sn ω =
          lam⁻¹ * kernelRidgeVar K lam (seqPrefix Z_seq n ω) (Z_seq n ω) from
            div_eq_inv_mul _ _]
        ring
      rw [hM_alg, inv_sqrt_one_add_mul_exp_eq_integral (an ω) (Xn ω) (hsn_nn ω), ← mul_assoc,
        mul_comm (M n ω), mul_assoc, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by ring)
    let g : Ω → ℝ → ℝ := fun ω w ↦
      (M n ω * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2))) *
        Real.exp ((an ω + Real.sqrt (sn ω) * w) * Xn ω - (an ω + Real.sqrt (sn ω) * w) ^ 2 / 2)
    have hg_int (ω : Ω) : Integrable (g ω) volume := by
      have h1s_pos : 0 < 1 + sn ω := by linarith [hsn_nn ω]
      have heq : g ω = fun w ↦
          (M n ω * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp ((2 * Xn ω * an ω + Xn ω ^ 2 * sn ω - an ω ^ 2) / (2 * (1 + sn ω)))) *
            Real.exp (-((1 + sn ω) / 2) *
              (w - Real.sqrt (sn ω) * (Xn ω - an ω) / (1 + sn ω)) ^ 2) := by
        ext w
        dsimp only [g]
        rw [mul_assoc (M n ω), mul_assoc ((Real.sqrt (2 * Real.pi))⁻¹),
          mul_comm (Real.exp (-w ^ 2 / 2)),
          gaussian_mixture_integrand_eq (an ω) (Xn ω) (hsn_nn ω)]
        ring
      rw [heq]
      exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right _).const_mul _
    have hM_ofReal (ω : Ω) :
        ENNReal.ofReal (M (n + 1) ω) = ∫⁻ w : ℝ, ENNReal.ofReal (g ω w) ∂volume := by
      have hMg : M (n + 1) ω = ∫ w : ℝ, g ω w := by
        rw [hM_succ ω, ← integral_const_mul]
        congr 1
        ext w
        dsimp only [g]
        ring
      rw [hMg, ofReal_integral_eq_lintegral_ofReal (hg_int ω) (Eventually.of_forall fun w ↦
        mul_nonneg (mul_nonneg (hnn n ω) (by positivity)) (Real.exp_nonneg _))]
    have hg_meas : Measurable (Function.uncurry fun ω w ↦ ENNReal.ofReal (g ω w)) := by
      have hΞm : Measurable (fun p : Ω × ℝ ↦ an p.1 + Real.sqrt (sn p.1) * p.2) :=
        ((han_m.mono (ℱ.le n) le_rfl).comp measurable_fst).add
          (((hsn_m.mono (ℱ.le n) le_rfl).comp measurable_fst).sqrt.mul measurable_snd)
      exact Measurable.ennreal_ofReal <| (((hMn_m.mono (ℱ.le n) le_rfl).comp measurable_fst).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_snd.pow_const 2).neg.div_const 2)))).mul
        (Real.continuous_exp.measurable.comp
          ((hΞm.mul (hXn_m.comp measurable_fst)).sub ((hΞm.pow_const 2).div_const 2)))
    have hXn_int (ξ : ℝ) : Integrable (fun ω ↦ Real.exp (ξ * Xn ω)) P := by
      simpa only [Xn, div_eq_inv_mul, ← mul_assoc, mul_comm ξ R⁻¹] using hε_int (ξ / R) n
    have hXn_mgf (ξ : ℝ) :
        P[fun ω ↦ Real.exp (ξ * Xn ω) | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (ξ ^ 2 / 2) := by
      have hrew : (fun ω ↦ Real.exp (ξ * Xn ω)) = fun ω ↦ Real.exp ((ξ / R) * ε n ω) := by
        funext ω
        dsimp only [Xn]
        congr 1
        ring
      rw [hrew,
        ← show R ^ 2 * (ξ / R) ^ 2 / 2 = ξ ^ 2 / 2 by field_simp [hR.ne']]
      exact hε_mgf (ξ / R) n
    calc ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P
        = ∫⁻ ω in A, ∫⁻ w : ℝ, ENNReal.ofReal (g ω w) ∂volume ∂P :=
          setLIntegral_congr_fun (ℱ.le n A hA) fun ω _ ↦ hM_ofReal ω
      _ = ∫⁻ w : ℝ, ∫⁻ ω in A, ENNReal.ofReal (g ω w) ∂P ∂volume :=
          lintegral_lintegral_swap hg_meas.aemeasurable
      _ ≤ ∫⁻ w : ℝ, ∫⁻ ω in A, ENNReal.ofReal
            (M n ω * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2))) ∂P ∂volume :=
          lintegral_mono fun w ↦ setLIntegral_mul_exp_sub_half_sq_le (ℱ.le n) hXn_m hXn_int
            hXn_mgf (han_m.add (hsn_m.sqrt.mul measurable_const))
            (hMn_m.mul measurable_const) (fun ω ↦ mul_nonneg (hnn n ω) (by positivity)) hA
      _ = (∫⁻ w : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 w)) *
            ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P := by
          have hmul (w : ℝ) (ω : Ω) :
              ENNReal.ofReal (M n ω * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2))) =
                ENNReal.ofReal (gaussianPDFReal 0 1 w) * ENNReal.ofReal (M n ω) := by
            rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
            congr 2
            simp [gaussianPDFReal]
          simp_rw [hmul, lintegral_const_mul _ ((hMn_m.mono (ℱ.le n) le_rfl).ennreal_ofReal),
            lintegral_mul_const _ ((measurable_gaussianPDFReal 0 1).ennreal_ofReal)]
      _ = ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P := by
          rw [lintegral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  -- Step 2: Deduce integrability by induction from the n = 0 constant and the Lebesgue step.
  have hint : ∀ n, Integrable (M n) P := fun n ↦ by
    induction n with
    | zero =>
      rw [show M 0 = fun _ ↦ (1 : ℝ) from kernelSelfNormProcess_zero ..]
      exact integrable_const 1
    | succ n ih =>
      refine ⟨(hadp (n + 1)).mono (ℱ.le (n + 1)) |>.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn (n + 1)))).mpr ?_⟩
      have hle := hstep_lintegral n MeasurableSet.univ
      rw [setLIntegral_univ, setLIntegral_univ] at hle
      exact hle.trans_lt
        ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn n))).mp ih.hasFiniteIntegral)
  -- Step 3: Conclude the supermartingale and test supermartingale conditions.
  have hsuper : Supermartingale M ℱ P := by
    refine supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_
    have hle := hstep_lintegral n hA
    rw [← ofReal_integral_eq_lintegral_ofReal (hint (n + 1)).integrableOn
          (Eventually.of_forall (hnn (n + 1))),
        ← ofReal_integral_eq_lintegral_ofReal (hint n).integrableOn (Eventually.of_forall (hnn n)),
        ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le n A hA) fun ω _ ↦ hnn n ω)] at hle
    exact hle
  refine ⟨hsuper, fun n ↦ Eventually.of_forall (hnn n), ?_⟩
  simp

/-- The self-normalized RKHS process is an e-process under conditional sub-Gaussian noise. -/
theorem isEProcess_kernelSelfNormProcess {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Z → Z → ℝ} (hK_psd : Matrix.PosSemidef K) (hK_meas : Measurable (Function.uncurry K))
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_int : ∀ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε t ω)) P)
    (hε_mgf : ∀ (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2)) :
    IsEProcess (kernelSelfNormProcess K lam R Z_seq ε) ℱ P :=
  (isTestSupermartingale_kernelSelfNormProcess hK_psd hK_meas hlam hR hZ hε_meas hε_int
    hε_mgf).isEProcess

/-- **Self-normalized kernel noise concentration bound**. -/
theorem measureReal_exists_kernelNoiseQuad_gt_le {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Z → Z → ℝ} (hK_psd : Matrix.PosSemidef K) (hK_meas : Measurable (Function.uncurry K))
    {lam R δ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hδ : 0 < δ)
    {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_int : ∀ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε t ω)) P)
    (hε_mgf : ∀ (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ, 2 * R ^ 2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) +
        Real.log (1 / δ)) < kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)} ≤ δ := by
  have hE := isEProcess_kernelSelfNormProcess hK_psd hK_meas hlam hR hZ hε_meas hε_int hε_mgf
  have hsub : {ω | ∃ n : ℕ, 2 * R ^ 2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) +
      Real.log (1 / δ)) < kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)} ⊆
      {ω | ∃ n : ℕ, 1 / δ ≤ kernelSelfNormProcess K lam R Z_seq ε n ω} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, le_of_lt ?_⟩
    set d := (1 + lam⁻¹ • kernelSampleGram K (seqPrefix Z_seq n ω)).det
    have hd_pos : 0 < d :=
      lt_of_lt_of_le zero_lt_one (one_le_det_one_add_inv_smul_kernelSampleGram hK_psd hlam _)
    have hdiv : kernelInfoGain K lam (seqPrefix Z_seq n ω) + Real.log (1 / δ) <
        kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / (2 * R ^ 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hlog_sub : Real.log (1 / δ) <
        kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / (2 * R ^ 2) -
          (1 / 2 : ℝ) * Real.log d := by
      rw [kernelInfoGain_def] at hdiv
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_sub
    rw [Real.exp_log (one_div_pos.mpr hδ), Real.exp_sub,
      show Real.exp ((1 / 2 : ℝ) * Real.log d) = Real.sqrt d by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd_pos, mul_comm]] at hexp
    simpa [kernelSelfNormProcess_def, div_eq_inv_mul, mul_comm] using hexp
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hE.measureReal_exists_one_div_le hδ)

end SelfNormalizedMartingale

/-! ### GP confidence radii, uniform confidence bounds, and confidence sequences -/

section ConfidenceBounds

/-- GP confidence width parameter `β_n = (B + (R / √λ) √(2 (γ + log (1 / δ)))) ^ 2`. -/
@[expose] noncomputable def gpConfidenceBeta (B R lam γ δ : ℝ) : ℝ :=
  (B + R / Real.sqrt lam * Real.sqrt (2 * (γ + Real.log (1 / δ)))) ^ 2

/-- Unfolding formula for `gpConfidenceBeta`. -/
lemma gpConfidenceBeta_def (B R lam γ δ : ℝ) :
    gpConfidenceBeta B R lam γ δ =
      (B + R / Real.sqrt lam * Real.sqrt (2 * (γ + Real.log (1 / δ)))) ^ 2 := rfl

@[simp] lemma gpConfidenceBeta_nonneg (B R lam γ δ : ℝ) :
    0 ≤ gpConfidenceBeta B R lam γ δ := sq_nonneg _

/-- Exact square-root evaluation of `gpConfidenceBeta` for `0 ≤ B, R, γ`, `0 < lam`, `0 < δ ≤ 1`. -/
theorem sqrt_gpConfidenceBeta {B R lam γ δ : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (gpConfidenceBeta B R lam γ δ) =
      B + R / Real.sqrt lam * Real.sqrt (2 * (γ + Real.log (1 / δ))) := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hbase : 0 ≤ B + R / Real.sqrt lam * Real.sqrt (2 * (γ + Real.log (1 / δ))) := by
    have := hlam.le
    have := mul_nonneg zero_le_two (add_nonneg hγ hlog)
    positivity
  exact Real.sqrt_sq hbase

/-- Monotonicity of `gpConfidenceBeta` in the information-gain parameter `γ`. -/
theorem gpConfidenceBeta_mono_gamma {B R γ₁ γ₂ : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hγ : γ₁ ≤ γ₂) (lam δ : ℝ) :
    gpConfidenceBeta B R lam γ₁ δ ≤ gpConfidenceBeta B R lam γ₂ δ := by
  rw [gpConfidenceBeta_def, gpConfidenceBeta_def]
  exact pow_le_pow_left₀ (by positivity) (by gcongr) 2

/-- Unit-regularized slack GP confidence radius at `λ = 1`. -/
@[expose] noncomputable def gpSlackConfidenceBeta (B R γ δ : ℝ) : ℝ :=
  (B + R * Real.sqrt (2 * (γ + 1 + Real.log (1 / δ)))) ^ 2

/-- Unfolding formula for `gpSlackConfidenceBeta`. -/
lemma gpSlackConfidenceBeta_def (B R γ δ : ℝ) :
    gpSlackConfidenceBeta B R γ δ =
      (B + R * Real.sqrt (2 * (γ + 1 + Real.log (1 / δ)))) ^ 2 := rfl

/-- Comparison `gpConfidenceBeta B R 1 γ δ ≤ gpSlackConfidenceBeta B R γ δ` for `0 ≤ B, R`. -/
theorem gpConfidenceBeta_one_le_gpSlackConfidenceBeta {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (γ δ : ℝ) : gpConfidenceBeta B R 1 γ δ ≤ gpSlackConfidenceBeta B R γ δ := by
  have h : gpSlackConfidenceBeta B R γ δ = gpConfidenceBeta B R 1 (γ + 1) δ := by
    rw [gpSlackConfidenceBeta_def, gpConfidenceBeta_def, Real.sqrt_one, div_one]
  rw [h]
  exact gpConfidenceBeta_mono_gamma hB hR (by linarith) 1 δ

/-- Sequential RKHS residual confidence sets form a time-uniform `(1 - δ)`-confidence sequence. -/
theorem isConfidenceSequence_kernelSelfNorm {Z Ω : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {Θ : Type*}
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {K : Z → Z → ℝ} (hK_psd : Matrix.PosSemidef K) (hK_meas : Measurable (Function.uncurry K))
    {lam R δ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hδ : 0 < δ)
    {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
    (Y : Θ → ℕ → Ω → ℝ) (hY_meas : ∀ θ t, StronglyMeasurable[ℱ (t + 1)] (Y θ t))
    (hY_int : ∀ θ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * Y θ t ω)) (P θ))
    (hY_mgf : ∀ θ (ξ : ℝ) (t : ℕ),
      (P θ)[fun ω ↦ Real.exp (ξ * Y θ t ω) | ℱ t] ≤ᵐ[P θ] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2)) :
    IsConfidenceSequence ℱ P
      (eProcessConfidenceSeq (fun θ ↦ kernelSelfNormProcess K lam R Z_seq (Y θ)) δ) δ :=
  isConfidenceSequence_eProcessConfidenceSeq hδ fun θ ↦
    isEProcess_kernelSelfNormProcess hK_psd hK_meas hlam hR hZ (hY_meas θ) (hY_int θ) (hY_mgf θ)

section GPUniformBounds
variable {Z H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ] {K : Z → Z → ℝ} (hK : ∀ a b, RKHS.kernel H a b 1 = K a b)
  [MeasurableSpace Z] (hK_meas : Measurable (Function.uncurry K))
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {f : H} {B R δ : ℝ} (hfB : ‖f‖ ≤ B) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
  {Z_seq : ℕ → Ω → Z} (hZ : ∀ t, Measurable[ℱ t] (Z_seq t))
  {ε : ℕ → Ω → ℝ} (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
  (hε_int : ∀ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε t ω)) P)
  (hε_mgf : ∀ (ξ : ℝ) (t : ℕ),
    P[fun ω ↦ Real.exp (ξ * ε t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2))
include hK hK_meas hfB hR hδ0 hδ1 hZ hε_meas hε_int hε_mgf

/-- **Anytime-valid RKHS GP posterior confidence bound (empirical information gain)**. -/
theorem gpPosterior_confidence_prob_ge {lam : ℝ} (hlam : 0 < lam) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (x : Z),
      |f x - kernelRidgeMean K lam (seqPrefix Z_seq n ω)
        (fun i ↦ f (Z_seq i.val ω) + ε i.val ω) x| ≤
        Real.sqrt (gpConfidenceBeta B R lam (kernelInfoGain K lam (seqPrefix Z_seq n ω)) δ) *
          kernelRidgeStd K lam (seqPrefix Z_seq n ω) x} := by
  have hK_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1
  have hB : 0 ≤ B := (norm_nonneg f).trans hfB
  let bad : Set Ω := {ω | ∃ n : ℕ, 2 * R ^ 2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) +
      Real.log (1 / δ)) < kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)}
  have hbad_meas : MeasurableSet bad := by
    rw [show bad = ⋃ n : ℕ, {ω | 2 * R ^ 2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) +
        Real.log (1 / δ)) < kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω)} by
      ext ω
      simp [bad]]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_lt
      (measurable_const.mul ((measurable_kernelInfoGain_seq hK_meas lam n
        fun t _ ↦ (hZ t).mono (ℱ.le t) le_rfl).add measurable_const))
      (measurable_kernelNoiseQuad_seq hK_meas lam n (fun t _ ↦ (hZ t).mono (ℱ.le t) le_rfl)
        fun t _ ↦ (hε_meas t).measurable.mono (ℱ.le (t + 1)) le_rfl)
  have hgood_ge : 1 - δ ≤ P.real badᶜ := by
    rw [probReal_compl_eq_one_sub hbad_meas]
    linarith [measureReal_exists_kernelNoiseQuad_gt_le hK_psd hK_meas hlam hR hδ0 hZ hε_meas
      hε_int hε_mgf]
  refine hgood_ge.trans (measureReal_mono (fun ω hω n x ↦ ?_) (measure_ne_top P _))
  have hle_quad : kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) ≤
      2 * R ^ 2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) + Real.log (1 / δ)) := by
    by_contra hlt
    exact hω ⟨n, not_le.mp hlt⟩
  have hquad_div : kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / lam ≤
      (R / Real.sqrt lam) ^ 2 *
        (2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) + Real.log (1 / δ))) := by
    rw [div_pow, Real.sq_sqrt hlam.le]
    exact (div_le_div_of_nonneg_right hle_quad hlam.le).trans_eq (by ring)
  have hsqrt_le : Real.sqrt (kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / lam) ≤
      R / Real.sqrt lam *
        Real.sqrt (2 * (kernelInfoGain K lam (seqPrefix Z_seq n ω) + Real.log (1 / δ))) :=
    (Real.sqrt_le_sqrt hquad_div).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have hbeta : ‖f‖ +
      Real.sqrt (kernelNoiseQuad K lam (seqPrefix Z_seq n ω) (seqPrefix ε n ω) / lam) ≤
      Real.sqrt (gpConfidenceBeta B R lam (kernelInfoGain K lam (seqPrefix Z_seq n ω)) δ) := by
    rw [sqrt_gpConfidenceBeta hB hR.le hlam (kernelInfoGain_nonneg hK_psd hlam _) hδ0 hδ1]
    exact add_le_add hfB hsqrt_le
  exact (abs_sub_kernelRidgeMean_le hK hlam f _ _ x).trans
    (mul_le_mul_of_nonneg_right hbeta (kernelRidgeStd_nonneg _ _ _ _))

/-- **Anytime-valid RKHS GP posterior confidence bound (maximal information gain)**. -/
theorem gpPosterior_maxInfoGain_confidence_prob_ge {lam : ℝ} (hlam : 0 < lam)
    {s : Set Z} (hK_bdd : ∃ M, ∀ x ∈ s, K x x ≤ M) (hZs : ∀ t ω, Z_seq t ω ∈ s) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (x : Z),
      |f x - kernelRidgeMean K lam (seqPrefix Z_seq n ω)
        (fun i ↦ f (Z_seq i.val ω) + ε i.val ω) x| ≤
        Real.sqrt (gpConfidenceBeta B R lam (maxKernelInfoGain K lam s n) δ) *
          kernelRidgeStd K lam (seqPrefix Z_seq n ω) x} := by
  have hK_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1
  have hB : 0 ≤ B := (norm_nonneg f).trans hfB
  refine (gpPosterior_confidence_prob_ge hK hK_meas hfB hR hδ0 hδ1 hZ hε_meas hε_int hε_mgf
    hlam).trans (measureReal_mono (fun ω hω n x ↦ ?_) (measure_ne_top P _))
  have hγ_le := kernelInfoGain_le_maxKernelInfoGain hK_psd hlam hK_bdd (seqPrefix Z_seq n ω)
    fun i ↦ hZs i.val ω
  have hbeta_le := gpConfidenceBeta_mono_gamma hB hR.le hγ_le lam δ
  exact (hω n x).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbeta_le)
    (kernelRidgeStd_nonneg _ _ _ _))

/-- **Unit-regularized (`λ = 1`) slack uniform GP confidence bound**. -/
theorem gpPosterior_slack_confidence_prob_ge {s : Set Z}
    (hK_bdd : ∃ M, ∀ x ∈ s, K x x ≤ M) (hZs : ∀ t ω, Z_seq t ω ∈ s) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (x : Z),
      |f x - kernelRidgeMean K 1 (seqPrefix Z_seq n ω)
        (fun i ↦ f (Z_seq i.val ω) + ε i.val ω) x| ≤
        Real.sqrt (gpSlackConfidenceBeta B R (maxKernelInfoGain K 1 s n) δ) *
          kernelRidgeStd K 1 (seqPrefix Z_seq n ω) x} := by
  have hB : 0 ≤ B := (norm_nonneg f).trans hfB
  refine (gpPosterior_maxInfoGain_confidence_prob_ge hK hK_meas hfB hR hδ0 hδ1 hZ hε_meas
    hε_int hε_mgf zero_lt_one hK_bdd hZs).trans
    (measureReal_mono (fun ω hω n x ↦ (hω n x).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gpConfidenceBeta_one_le_gpSlackConfidenceBeta hB hR.le _ _))
      (kernelRidgeStd_nonneg _ _ _ _))) (measure_ne_top P _))

end GPUniformBounds
end ConfidenceBounds

/-! ### Norm-threshold sharpness -/

/-- General sharpness of `B` at `n = 0, ε = 0, δ = 1`. -/
theorem gpPosterior_deterministic_bound_sharpness {Z H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {K : Z → Z → ℝ} (hK : ∀ a b, RKHS.kernel H a b 1 = K a b)
    {c lam R B : ℝ} {x₀ : Z} (hKx : 0 < K x₀ x₀) (hB0 : 0 ≤ B)
    (hBlf : B < ‖c • RKHS.kerFun H x₀ 1‖) :
    let f : H := c • RKHS.kerFun H x₀ 1
    Real.sqrt (gpConfidenceBeta B R lam (kernelInfoGain K lam (Fin.elim0 : Fin 0 → Z)) 1) *
        kernelRidgeStd K lam (Fin.elim0 : Fin 0 → Z) x₀ <
      |f x₀ - kernelRidgeMean K lam (Fin.elim0 : Fin 0 → Z)
        (fun i ↦ f ((Fin.elim0 : Fin 0 → Z) i) + (Fin.elim0 : Fin 0 → ℝ) i) x₀| := by
  intro f
  have hKxx : ‖RKHS.kerFun H x₀ 1‖ = Real.sqrt (K x₀ x₀) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).2 x₀ x₀]
  have hf_norm : ‖f‖ = |c| * Real.sqrt (K x₀ x₀) := by rw [norm_smul, Real.norm_eq_abs, hKxx]
  have hf_val : |f x₀| = |c| * K x₀ x₀ := by
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply, hK x₀ x₀, abs_mul,
      abs_of_pos hKx]
  rw [kernelInfoGain_zero_samples, gpConfidenceBeta_def, div_one, Real.log_one, add_zero,
    mul_zero, Real.sqrt_zero, mul_zero, add_zero, Real.sqrt_sq hB0, kernelRidgeStd_zero_samples,
    kernelRidgeMean_zero_samples, sub_zero, hf_val]
  calc B * Real.sqrt (K x₀ x₀) < (|c| * Real.sqrt (K x₀ x₀)) * Real.sqrt (K x₀ x₀) :=
        mul_lt_mul_of_pos_right (hf_norm ▸ hBlf) (Real.sqrt_pos.mpr hKx)
    _ = |c| * K x₀ x₀ := by rw [mul_assoc, Real.mul_self_sqrt hKx.le]

end ProbabilityTheory
