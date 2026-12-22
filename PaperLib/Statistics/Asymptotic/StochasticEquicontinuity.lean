module

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stochastic Equicontinuity, Uniform Convergence in Probability, and Extremum Estimator Consistency

This module develops general asymptotic tools for convergence in probability and extremum
estimation on compact metric parameter spaces:

1. **Stochastic boundedness and $L^2$ convergence in probability**:
   `ProbabilityTheory.IsStochBounded`, Markov's inequality criterion
   (`ProbabilityTheory.isStochBounded_of_integral_le`), closure under sums and scalar products,
   Chebyshev's $L^2$ convergence-in-probability criterion
   (`ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero`), and arithmetic rules
   for sequences converging in probability to constants.
2. **Stochastic Lipschitz equicontinuity and uniform convergence in probability on compact sets
   (Newey–McFadden Lemma 2.9)**: `ProbabilityTheory.IsStochLipschitzOn` and
   `ProbabilityTheory.exists_measurable_envelope_tendstoInMeasure_of_isCompact`, which constructs a
   measurable uniform discrepancy envelope $U_n(\omega) \ge \sup_{\theta \in K} |L_n(\theta, \omega)
   - L_\infty(\theta)|$ converging to $0$ in probability whenever $K$ is compact, $L_\infty$ is
   continuous on $K$, $L_n(\theta) \overset{p}{\to} L_\infty(\theta)$ pointwise on $K$, and $L_n$
   is stochastically Lipschitz on $K$.
3. **Consistency of extremum estimators in probability (Newey–McFadden Theorem 2.1)**:
   `ProbabilityTheory.tendstoInMeasure_argmin_of_isCompact`, bridging uniform convergence in
   probability and unique minimization on compact sets to
   `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer` from
   `PaperLib.Statistics.Asymptotic.MEstimator`.

## Main declarations

* `ProbabilityTheory.IsStochBounded`, `ProbabilityTheory.isStochBounded_def`,
  `ProbabilityTheory.isStochBounded_iff`, `ProbabilityTheory.isStochBounded_of_integral_le`,
  `ProbabilityTheory.isStochBounded_const`, `ProbabilityTheory.IsStochBounded.add`,
  `ProbabilityTheory.IsStochBounded.const_mul`: stochastic boundedness ($O_p(1)$).
* `ProbabilityTheory.tendstoInMeasure_const_of_integral_sq_tendsto_zero`,
  `ProbabilityTheory.tendstoInMeasure_const_of_tendsto`,
  `ProbabilityTheory.tendstoInMeasure_add_const`,
  `ProbabilityTheory.tendstoInMeasure_sub_const`,
  `ProbabilityTheory.tendstoInMeasure_const_mul_const`,
  `ProbabilityTheory.tendstoInMeasure_mul_const`: $L^2$ and arithmetic convergence in probability.
* `ProbabilityTheory.IsStochLipschitzOn`, `ProbabilityTheory.isStochLipschitzOn_def`,
  `ProbabilityTheory.isStochLipschitzOn_iff`,
  `ProbabilityTheory.exists_measurable_envelope_tendstoInMeasure_of_isCompact`: stochastic Lipschitz
  equicontinuity and uniform convergence in probability on compact metric sets.
* `ProbabilityTheory.tendstoInMeasure_argmin_of_isCompact`: consistency in probability of
  approximate minimizers on compact metric sets.

## References

* Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen, *Wasserstein Exponential
  Smoothing for Distributional Time Series Forecasting*, arXiv:2606.05560 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Stochastic Boundedness and $L^2$ Convergence in Probability -/

section StochasticBoundedness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence of real-valued random variables `X : ℕ → Ω → ℝ` is stochastically bounded
($O_p(1)$) under `P` if for every `ε > 0`, there exists `M > 0` such that
`P.real {ω | M < |X n ω|} < ε` for all sufficiently large `n`. -/
@[expose] def IsStochBounded (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} < ε

/-- Function-level unfolding of `ProbabilityTheory.IsStochBounded`. -/
theorem isStochBounded_def (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    IsStochBounded P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} < ε :=
  rfl

/-- Characterization of `ProbabilityTheory.IsStochBounded`. -/
@[simp]
theorem isStochBounded_iff (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    IsStochBounded P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} < ε :=
  Iff.rfl

/-- **Markov criterion for stochastic boundedness**: if `X n` is integrable and
`∫ ω, |X n ω| ∂P ≤ B` for all sufficiently large `n`, then `X` is stochastically bounded. -/
theorem isStochBounded_of_integral_le {P : Measure Ω} (X : ℕ → Ω → ℝ) {B : ℝ}
    (hB : ∀ᶠ n in atTop, Integrable (X n) P ∧ ∫ ω, |X n ω| ∂P ≤ B) :
    IsStochBounded P X := by
  intro ε hε
  have hB0 : 0 ≤ B := by
    obtain ⟨n, _, hn2⟩ := hB.exists
    exact (integral_nonneg fun ω ↦ abs_nonneg (X n ω)).trans hn2
  refine ⟨(B + 1) / ε, by positivity, ?_⟩
  refine hB.mono fun n ⟨hint, hle⟩ ↦ ?_
  have hM_pos : 0 < (B + 1) / ε := by positivity
  have hsub : {ω | (B + 1) / ε < |X n ω|} ⊆ {ω | (B + 1) / ε ≤ ‖X n ω‖} :=
    fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; exact le_of_lt hω
  have hmarkov_mul : ((B + 1) / ε) * P.real {ω | (B + 1) / ε ≤ ‖X n ω‖} ≤
      ∫ ω, ‖X n ω‖ ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.norm ((B + 1) / ε)
  have hmarkov : P.real {ω | (B + 1) / ε ≤ ‖X n ω‖} ≤
      (∫ ω, ‖X n ω‖ ∂P) / ((B + 1) / ε) :=
    (le_div_iff₀' hM_pos).2 hmarkov_mul
  have hint_eq : ∫ ω, ‖X n ω‖ ∂P = ∫ ω, |X n ω| ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ Real.norm_eq_abs (X n ω))
  have hdiv : (∫ ω, |X n ω| ∂P) / ((B + 1) / ε) ≤ B / ((B + 1) / ε) :=
    div_le_div_of_nonneg_right hle hM_pos.le
  have hstrict : B / ((B + 1) / ε) < ε := by
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < B + 1)]
    nlinarith
  have hne : P {ω | (B + 1) / ε ≤ ‖X n ω‖} ≠ ⊤ :=
    (hint.norm.measure_ge_lt_top hM_pos).ne
  exact (measureReal_mono hsub hne).trans_lt (hmarkov.trans_lt ((hint_eq ▸ hdiv).trans_lt hstrict))

/-- Every deterministic constant sequence is stochastically bounded. -/
theorem isStochBounded_const (P : Measure Ω) (c : ℝ) :
    IsStochBounded P (fun _ _ ↦ c) := by
  intro ε hε
  refine ⟨|c| + 1, by positivity, Eventually.of_forall fun _ ↦ ?_⟩
  have hempty : {ω : Ω | |c| + 1 < |(fun _ : Ω ↦ c) ω|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; linarith
  rw [hempty, measureReal_empty]
  exact hε

/-- The sum of two stochastically bounded sequences is stochastically bounded on a finite measure
space. -/
theorem IsStochBounded.add {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : IsStochBounded P X) (hY : IsStochBounded P Y) :
    IsStochBounded P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨MX, hMX_pos, hMX⟩ := hX (ε / 2) (by positivity)
  obtain ⟨MY, hMY_pos, hMY⟩ := hY (ε / 2) (by positivity)
  refine ⟨MX + MY, by positivity, (hMX.and hMY).mono fun n ⟨hnX, hnY⟩ ↦ ?_⟩
  have hsub : {ω | MX + MY < |X n ω + Y n ω|} ⊆
      {ω | MX < |X n ω|} ∪ {ω | MY < |Y n ω|} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hle
    linarith [abs_add_le (X n ω) (Y n ω), hle.1, hle.2]
  have hunion : P.real ({ω | MX < |X n ω|} ∪ {ω | MY < |Y n ω|}) ≤
      P.real {ω | MX < |X n ω|} + P.real {ω | MY < |Y n ω|} :=
    measureReal_union_le _ _
  have hmono : P.real {ω | MX + MY < |X n ω + Y n ω|} ≤
      P.real ({ω | MX < |X n ω|} ∪ {ω | MY < |Y n ω|}) :=
    measureReal_mono hsub
  linarith

/-- Multiplying a stochastically bounded sequence by a constant preserves stochastic
boundedness. -/
theorem IsStochBounded.const_mul {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsStochBounded P X) (c : ℝ) :
    IsStochBounded P (fun n ω ↦ c * X n ω) := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have heq : {ω : Ω | (1 : ℝ) < |0 * X n ω|} = ∅ := by
      ext ω; simp
    rw [heq, measureReal_empty]
    exact hε
  · intro ε hε
    obtain ⟨M, hM_pos, hM⟩ := hX ε hε
    refine ⟨|c| * M, mul_pos (abs_pos.2 hc) hM_pos, hM.mono fun n hn ↦ ?_⟩
    have heq : {ω | |c| * M < |c * X n ω|} = {ω | M < |X n ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, abs_mul]
      exact mul_lt_mul_iff_right₀ (abs_pos.2 hc)
    rwa [heq]

end StochasticBoundedness

/-! ### 2. Chebyshev Criterion and Arithmetic for Convergence in Probability -/

section ConvergenceInProbability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Chebyshev criterion for convergence in probability**: if `∫ ω, (X n ω - c) ^ 2 ∂P → 0`,
then `X n` converges to `c` in probability under `P`. -/
theorem tendstoInMeasure_const_of_integral_sq_tendsto_zero (P : Measure Ω)
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω - c) ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, (X n ω - c) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hdiv : Tendsto (fun n ↦ (∫ ω, (X n ω - c) ^ 2 ∂P) / ε ^ 2) atTop (𝓝 (0 / ε ^ 2)) :=
    hlim.div_const (ε ^ 2)
  rw [zero_div] at hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiv
  refine hint.mono fun n hn ↦ ?_
  have hsub : {ω | ε ≤ dist (X n ω) c} ⊆ {ω | ε ^ 2 ≤ ‖(X n ω - c) ^ 2‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs, abs_sq] at hω ⊢
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).2 hω |>.trans_eq (sq_abs _)
  have hmarkov_mul : ε ^ 2 * P.real {ω | ε ^ 2 ≤ ‖(X n ω - c) ^ 2‖} ≤
      ∫ ω, ‖(X n ω - c) ^ 2‖ ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hn.norm (ε ^ 2)
  have hmarkov : P.real {ω | ε ^ 2 ≤ ‖(X n ω - c) ^ 2‖} ≤
      (∫ ω, ‖(X n ω - c) ^ 2‖ ∂P) / ε ^ 2 :=
    (le_div_iff₀' hε2).2 hmarkov_mul
  have hint_eq : (∫ ω, ‖(X n ω - c) ^ 2‖ ∂P) = ∫ ω, (X n ω - c) ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  exact (measureReal_mono hsub).trans (hmarkov.trans_eq (by rw [hint_eq]))

/-- Deterministic convergent sequences converge in probability. -/
theorem tendstoInMeasure_const_of_tendsto (P : Measure Ω) [IsFiniteMeasure P]
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun n _ ↦ a n) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hev : ∀ᶠ n in atTop, P.real {ω : Ω | ε ≤ dist (a n) c} = 0 := by
    refine (eventually_atTop.2 (Metric.tendsto_atTop.1 ha ε hε)).mono fun n hn ↦ ?_
    have hempty : {ω : Ω | ε ≤ dist (a n) c} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hn
    rw [hempty, measureReal_empty]
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)

/-- Sum of two real sequences converging in probability to constants converges in probability to
the sum of the constants. -/
theorem tendstoInMeasure_add_const (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ X n ω + Y n ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢
  intro ε hε
  have hdom : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ dist (X n ω) a} +
      P.real {ω | ε / 2 ≤ dist (Y n ω) b}) atTop (𝓝 (0 + 0)) :=
    (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at hdom
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom
  have hsub : {ω | ε ≤ dist (X n ω + Y n ω) (a + b)} ⊆
      {ω | ε / 2 ≤ dist (X n ω) a} ∪ {ω | ε / 2 ≤ dist (Y n ω) b} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra! hlt
    have htri : |X n ω + Y n ω - (a + b)| ≤ |X n ω - a| + |Y n ω - b| := by
      have : X n ω + Y n ω - (a + b) = (X n ω - a) + (Y n ω - b) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith [hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Difference of two real sequences converging in probability to constants converges in
probability to the difference of the constants. -/
theorem tendstoInMeasure_sub_const (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) atTop (fun _ ↦ a - b) := by
  have hY_neg : TendstoInMeasure P (fun n ω ↦ -Y n ω) atTop (fun _ ↦ -b) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hY ⊢
    intro ε hε
    have heq : ∀ n, {ω | ε ≤ dist (-Y n ω) (-b)} = {ω | ε ≤ dist (Y n ω) b} := fun n ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_neg_eq_add]
      rw [← abs_neg (-Y n ω + b)]
      ring_nf
    simp_rw [heq]
    exact hY ε hε
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add_const P hX hY_neg

/-- Scaling a real sequence converging in probability to a constant by a deterministic constant
preserves convergence in probability. -/
theorem tendstoInMeasure_const_mul_const (P : Measure Ω) [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} (c a : ℝ)
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ c * X n ω) atTop (fun _ ↦ c * a) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    exact tendstoInMeasure_const_of_tendsto P tendsto_const_nhds
  · rw [tendstoInMeasure_iff_measureReal_dist] at hX ⊢
    intro ε hε
    have heq : ∀ n, {ω | ε ≤ dist (c * X n ω) (c * a)} =
        {ω | ε / |c| ≤ dist (X n ω) a} := fun n ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul]
      exact (div_le_iff₀' (abs_pos.2 hc)).symm
    simp_rw [heq]
    exact hX (ε / |c|) (div_pos hε (abs_pos.2 hc))

/-- Product of two real sequences converging in probability to constants converges in probability
to the product of the constants. -/
theorem tendstoInMeasure_mul_const (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ X n ω * Y n ω) atTop (fun _ ↦ a * b) := by
  have hX0 : TendstoInMeasure P (fun n ω ↦ X n ω - a) atTop (fun _ ↦ (0 : ℝ)) := by
    have ht := tendstoInMeasure_sub_const P hX (tendstoInMeasure_const_of_tendsto P
      (a := fun _ ↦ a) tendsto_const_nhds)
    rwa [sub_self] at ht
  have hY0 : TendstoInMeasure P (fun n ω ↦ Y n ω - b) atTop (fun _ ↦ (0 : ℝ)) := by
    have ht := tendstoInMeasure_sub_const P hY (tendstoInMeasure_const_of_tendsto P
      (a := fun _ ↦ b) tendsto_const_nhds)
    rwa [sub_self] at ht
  have hXY0 : TendstoInMeasure P (fun n ω ↦ (X n ω - a) * (Y n ω - b)) atTop
      (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hX0 hY0 ⊢
    intro ε hε
    have hdom : Tendsto (fun n ↦ P.real {ω | Real.sqrt ε ≤ dist (X n ω - a) 0} +
        P.real {ω | Real.sqrt ε ≤ dist (Y n ω - b) 0}) atTop (𝓝 (0 + 0)) :=
      (hX0 (Real.sqrt ε) (Real.sqrt_pos.2 hε)).add (hY0 (Real.sqrt ε) (Real.sqrt_pos.2 hε))
    rw [add_zero] at hdom
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom
    have hsub : {ω | ε ≤ dist ((X n ω - a) * (Y n ω - b)) 0} ⊆
        {ω | Real.sqrt ε ≤ dist (X n ω - a) 0} ∪
          {ω | Real.sqrt ε ≤ dist (Y n ω - b) 0} := fun ω hω ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_mul] at hω ⊢
      by_contra! hlt
      have hmul : |X n ω - a| * |Y n ω - b| < Real.sqrt ε * Real.sqrt ε :=
        mul_lt_mul'' hlt.1 hlt.2 (abs_nonneg _) (abs_nonneg _)
      rw [Real.mul_self_sqrt hε.le] at hmul
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hdecomp : (fun n ω ↦ X n ω * Y n ω) = fun n ω ↦
      ((X n ω - a) * (Y n ω - b) + a * (Y n ω - b)) + (b * (X n ω - a) + a * b) := by
    ext n ω; ring
  rw [hdecomp]
  have h1 := tendstoInMeasure_add_const P hXY0 (tendstoInMeasure_const_mul_const P a 0 hY0)
  have h2 := tendstoInMeasure_add_const P (tendstoInMeasure_const_mul_const P b 0 hX0)
    (tendstoInMeasure_const_of_tendsto P (a := fun _ ↦ a * b) tendsto_const_nhds)
  have h3 := tendstoInMeasure_add_const P h1 h2
  have hz : (0 : ℝ) + a * 0 + (b * 0 + a * b) = a * b := by ring
  rwa [hz] at h3

end ConvergenceInProbability

/-! ### 3. Stochastic Lipschitz Equicontinuity and Uniform Convergence in Probability -/

section UniformConvergence

section Defs

variable {Ω Θ : Type*} [PseudoMetricSpace Θ]

/-- Stochastic Lipschitz condition on `K : Set Θ`: for all `n`, `ω`, and `θ, θ' ∈ K`,
`|L n θ ω - L n θ' ω| ≤ C n ω * dist θ θ'`. -/
@[expose] def IsStochLipschitzOn (L : ℕ → Θ → Ω → ℝ) (K : Set Θ) (C : ℕ → Ω → ℝ) : Prop :=
  ∀ n ω, ∀ θ ∈ K, ∀ θ' ∈ K, |L n θ ω - L n θ' ω| ≤ C n ω * dist θ θ'

/-- Function-level unfolding of `ProbabilityTheory.IsStochLipschitzOn`. -/
theorem isStochLipschitzOn_def (L : ℕ → Θ → Ω → ℝ) (K : Set Θ) (C : ℕ → Ω → ℝ) :
    IsStochLipschitzOn L K C =
      ∀ n ω, ∀ θ ∈ K, ∀ θ' ∈ K, |L n θ ω - L n θ' ω| ≤ C n ω * dist θ θ' :=
  rfl

/-- Characterization of `ProbabilityTheory.IsStochLipschitzOn`. -/
@[simp]
theorem isStochLipschitzOn_iff (L : ℕ → Θ → Ω → ℝ) (K : Set Θ) (C : ℕ → Ω → ℝ) :
    IsStochLipschitzOn L K C ↔
      ∀ n ω, ∀ θ ∈ K, ∀ θ' ∈ K, |L n θ ω - L n θ' ω| ≤ C n ω * dist θ θ' :=
  Iff.rfl

end Defs

variable {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]

/-- **Newey–McFadden uniform convergence in probability via stochastic Lipschitz equicontinuity**:
on a compact set `K : Set Θ`, if `L_inf` is continuous on `K`, `L n θ` converges in probability to
`L_inf θ` for each `θ ∈ K`, and `L` satisfies a stochastic Lipschitz condition on `K` with a
stochastically bounded measurable Lipschitz coefficient `C`, then there exists a sequence of
measurable uniform discrepancy envelopes `U : ℕ → Ω → ℝ` bounding `|L n θ ω - L_inf θ|` uniformly
over `θ ∈ K` and converging to `0` in probability. -/
theorem exists_measurable_envelope_tendstoInMeasure_of_isCompact
    (P : Measure Ω) [IsFiniteMeasure P] {L : ℕ → Θ → Ω → ℝ} {L_inf : Θ → ℝ}
    {K : Set Θ} (hK : IsCompact K) (hL_cont : ContinuousOn L_inf K)
    (hL_meas : ∀ n, ∀ θ ∈ K, Measurable (L n θ))
    (hL_pt : ∀ θ ∈ K, TendstoInMeasure P (fun n ω ↦ L n θ ω) atTop (fun _ ↦ L_inf θ))
    {C : ℕ → Ω → ℝ} (hC_bdd : IsStochBounded P C)
    (hLip : IsStochLipschitzOn L K C) :
    ∃ U : ℕ → Ω → ℝ, (∀ n, Measurable (U n)) ∧
      (∀ n ω, ∀ θ ∈ K, |L n θ ω - L_inf θ| ≤ U n ω) ∧
      TendstoInMeasure P U atTop (fun _ ↦ (0 : ℝ)) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨D, hDK, hDc, hDd⟩ := hK.exists_countable_dense_subset
    have : Countable D := hDc.to_subtype
    let U : ℕ → Ω → ℝ := fun n ω ↦ ⨆ d : D, |L n d.val ω - L_inf d.val|
    have hU_bddAbove : ∀ n ω, BddAbove (Set.range fun d : D ↦ |L n d.val ω - L_inf d.val|) := by
      intro n ω
      obtain ⟨d₀, hd₀⟩ := hK_ne
      obtain ⟨M_inf, hM_inf⟩ := hK.exists_bound_of_continuousOn hL_cont
      have hdiam : ∃ R : ℝ, ∀ θ ∈ K, ∀ θ' ∈ K, dist θ θ' ≤ R := by
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall d₀
        refine ⟨2 * R, fun θ hθ θ' hθ' ↦ ?_⟩
        have h1 : dist θ d₀ ≤ R := by simpa [Metric.mem_closedBall] using hR hθ
        have h2 : dist θ' d₀ ≤ R := by simpa [Metric.mem_closedBall] using hR hθ'
        linarith [dist_triangle_right θ θ' d₀]
      obtain ⟨R, hR⟩ := hdiam
      refine ⟨|L n d₀ ω| + |C n ω| * max R 0 + M_inf, ?_⟩
      rintro _ ⟨⟨d, hd⟩, rfl⟩
      have hdK : d ∈ K := hDK hd
      have h1 : |L n d ω - L n d₀ ω| ≤ C n ω * dist d d₀ := hLip n ω d hdK d₀ hd₀
      have h2 : C n ω * dist d d₀ ≤ |C n ω| * max R 0 :=
        mul_le_mul (le_abs_self _) ((hR d hdK d₀ hd₀).trans (le_max_left _ _))
          dist_nonneg (abs_nonneg _)
      have h3 : |L n d ω - L_inf d| ≤ |L n d ω - L n d₀ ω| + |L n d₀ ω| + |L_inf d| := by
        have htri1 : |L n d ω - L_inf d| ≤ |L n d ω| + |L_inf d| := abs_sub _ _
        have htri2 : |L n d ω| ≤ |L n d ω - L n d₀ ω| + |L n d₀ ω| := by
          simpa using abs_add_le (L n d ω - L n d₀ ω) (L n d₀ ω)
        linarith
      have hM_abs : |L_inf d| ≤ M_inf := by
        simpa only [Real.norm_eq_abs] using hM_inf d hdK
      exact h3.trans (by linarith)
    have hU_meas : ∀ n, Measurable (U n) := fun n ↦
      Measurable.iSup fun d : D ↦
        continuous_abs.measurable.comp ((hL_meas n d.val (hDK d.property)).sub_const _)
    have hU_bound : ∀ n ω, ∀ θ ∈ K, |L n θ ω - L_inf θ| ≤ U n ω := by
      intro n ω θ hθ
      have hcont_diff : ContinuousOn (fun θ' : Θ ↦ |L n θ' ω - L_inf θ'|) K := by
        have hcont_L : ContinuousOn (fun θ' : Θ ↦ L n θ' ω) K := by
          rw [Metric.continuousOn_iff]
          intro θ₁ hθ₁ ε hε
          refine ⟨ε / (|C n ω| + 1), by positivity, fun θ₂ hθ₂ hdist ↦ ?_⟩
          rw [Real.dist_eq]
          have hle1 : |L n θ₂ ω - L n θ₁ ω| ≤ C n ω * dist θ₂ θ₁ := hLip n ω θ₂ hθ₂ θ₁ hθ₁
          have hle2 : C n ω * dist θ₂ θ₁ ≤ |C n ω| * dist θ₂ θ₁ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
          have hle3 : |C n ω| * dist θ₂ θ₁ < ε := by
            by_cases hC0 : |C n ω| = 0
            · simpa [hC0] using hε
            · have hmul : |C n ω| * dist θ₂ θ₁ < |C n ω| * (ε / (|C n ω| + 1)) :=
                mul_lt_mul_of_pos_left hdist (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hC0))
              have hle4 : |C n ω| * (ε / (|C n ω| + 1)) ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
              exact hmul.trans_le hle4
          linarith
        exact (hcont_L.sub hL_cont).abs
      have hmem_closure : θ ∈ closure D := hDd hθ
      rw [Metric.mem_closure_iff] at hmem_closure
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [Metric.continuousOn_iff] at hcont_diff
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont_diff θ hθ ε hε
      obtain ⟨d, hdD, hd_dist⟩ := hmem_closure δ hδ_pos
      have hd_diff := hδ d (hDK hdD) (by rwa [dist_comm])
      rw [Real.dist_eq] at hd_diff
      have hle_iSup : |L n d ω - L_inf d| ≤ U n ω :=
        le_ciSup (hU_bddAbove n ω) ⟨d, hdD⟩
      linarith [(abs_lt.mp hd_diff).1]
    refine ⟨U, hU_meas, hU_bound, ?_⟩
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM_pos, hM⟩ := hC_bdd (η / 2) (by positivity)
    have hunif : UniformContinuousOn L_inf K := hK.uniformContinuousOn_of_continuous hL_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / 4) (by positivity)
    let δ : ℝ := min δ₁ (ε / (4 * M))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
    obtain ⟨S_set, hSK, hS_fin, hS_cover⟩ :=
      EMetric.totallyBounded_iff'.1 hK.totallyBounded
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ_pos)
    classical
    let S : Finset Θ := hS_fin.toFinset
    have hS_pt : ∀ᶠ n in atTop,
        ∀ θ₀ ∈ S, P.real {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)} < η / (2 * (S.card + 1)) := by
      rw [Finset.eventually_all]
      intro θ₀ hθ₀
      have hθ₀_set : θ₀ ∈ S_set := hS_fin.mem_toFinset.1 hθ₀
      have hθ₀K : θ₀ ∈ K := hSK hθ₀_set
      have hpt := (tendstoInMeasure_iff_measureReal_dist.1 (hL_pt θ₀ hθ₀K)) (ε / 4) (by positivity)
      exact (Metric.tendsto_atTop.1 hpt) (η / (2 * (S.card + 1))) (by positivity) |>
        eventually_atTop.2 |> fun h ↦ h.mono fun n hn ↦ by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn
    refine eventually_atTop.1 ((hM.and hS_pt).mono fun n ⟨hnM, hnS⟩ ↦ ?_)
    have hsub : {ω | ε ≤ dist (U n ω) 0} ⊆
        {ω | M < |C n ω|} ∪ ⋃ θ₀ ∈ S, {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
        at hω ⊢
      by_contra! hbad
      obtain ⟨hC_le, hS_lt⟩ := hbad
      have hC_le' : C n ω ≤ M := (le_abs_self _).trans hC_le
      have hU_le : U n ω ≤ 3 * ε / 4 := by
        obtain ⟨d₀, hd₀⟩ := hK_ne
        have hD_ne : Nonempty D := by
          obtain ⟨d, hd, _⟩ := Metric.mem_closure_iff.1 (hDd hd₀) 1 zero_lt_one
          exact ⟨⟨d, hd⟩⟩
        refine ciSup_le fun ⟨d, hdD⟩ ↦ ?_
        have hdK : d ∈ K := hDK hdD
        have hcov := hS_cover hdK
        simp only [Set.mem_iUnion, Metric.mem_eball, exists_prop] at hcov
        obtain ⟨θ₀, hθ₀_set, hed_lt⟩ := hcov
        have hθ₀S : θ₀ ∈ S := hS_fin.mem_toFinset.2 hθ₀_set
        have hdist : dist d θ₀ < δ := by
          rw [edist_dist] at hed_lt
          exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).1 hed_lt
        have h1 : |L n d ω - L n θ₀ ω| ≤ C n ω * dist d θ₀ := hLip n ω d hdK θ₀ (hSK hθ₀_set)
        have h2 : C n ω * dist d θ₀ ≤ M * (ε / (4 * M)) := by
          by_cases hC0 : 0 ≤ C n ω
          · exact mul_le_mul hC_le' (hdist.le.trans (min_le_right _ _)) dist_nonneg hM_pos.le
          · have hneg : C n ω * dist d θ₀ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) dist_nonneg
            exact hneg.trans (by positivity)
        have h2' : M * (ε / (4 * M)) = ε / 4 := by field_simp
        have h3 : |L n θ₀ ω - L_inf θ₀| < ε / 4 := by
          simpa [Real.dist_eq] using hS_lt θ₀ hθ₀S
        have h4 : |L_inf θ₀ - L_inf d| < ε / 4 := by
          simpa [Real.dist_eq] using
            hδ₁ θ₀ (hSK hθ₀_set) d hdK
              (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
        have htri : |L n d ω - L_inf d| ≤
            |L n d ω - L n θ₀ ω| + |L n θ₀ ω - L_inf θ₀| + |L_inf θ₀ - L_inf d| := by
          have : L n d ω - L_inf d =
              (L n d ω - L n θ₀ ω) + (L n θ₀ ω - L_inf θ₀) + (L_inf θ₀ - L_inf d) := by ring
          rw [this]
          linarith [abs_add_le (L n d ω - L n θ₀ ω) (L n θ₀ ω - L_inf θ₀),
            abs_add_le ((L n d ω - L n θ₀ ω) + (L n θ₀ ω - L_inf θ₀)) (L_inf θ₀ - L_inf d)]
        linarith
      have hU_nonneg : 0 ≤ U n ω := by
        obtain ⟨d₀, hd₀⟩ := hK_ne
        obtain ⟨d, hd, _⟩ := Metric.mem_closure_iff.1 (hDd hd₀) 1 zero_lt_one
        exact (abs_nonneg _).trans (le_ciSup (hU_bddAbove n ω) ⟨d, hd⟩)
      rw [abs_of_nonneg hU_nonneg] at hω
      linarith
    have hmeas_bound : P.real {ω | ε ≤ dist (U n ω) 0} ≤
        P.real {ω | M < |C n ω|} +
          ∑ θ₀ ∈ S, P.real {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)} := by
      have hm1 : P.real {ω | ε ≤ dist (U n ω) 0} ≤
          P.real ({ω | M < |C n ω|} ∪ ⋃ θ₀ ∈ S, {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)}) :=
        measureReal_mono hsub
      have hm2 := measureReal_union_le (μ := P) {ω | M < |C n ω|}
        (⋃ θ₀ ∈ S, {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)})
      have hm3 := measureReal_biUnion_finset_le (μ := P) S
        fun θ₀ ↦ {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)}
      linarith
    have hsum_lt : ∑ θ₀ ∈ S, P.real {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)} < η / 2 := by
      have hle_card : ∑ θ₀ ∈ S, P.real {ω | ε / 4 ≤ dist (L n θ₀ ω) (L_inf θ₀)} ≤
          ∑ _θ₀ ∈ S, (η / (2 * (S.card + 1))) :=
        Finset.sum_le_sum fun θ₀ hθ₀ ↦ (hnS θ₀ hθ₀).le
      rw [Finset.sum_const, nsmul_eq_mul] at hle_card
      have hcard_lt : (S.card : ℝ) * (η / (2 * (S.card + 1))) < η / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hle_card.trans_lt hcard_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ _ hθ ↦ False.elim hθ,
      tendstoInMeasure_const_of_tendsto P tendsto_const_nhds⟩

end UniformConvergence

/-! ### 4. Consistency of Extremum Estimators on Compact Metric Spaces -/

section Consistency

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MetricSpace Θ]

/-- **Newey–McFadden consistency theorem for extremum estimators**: on a compact metric set
`K : Set Θ` containing `θ₀`, if `L_inf` is continuous on `K` and uniquely minimized at `θ₀` on `K`,
`L n` converges uniformly in probability to `L_inf` on `K` (witnessed by discrepancy envelopes
`U n`), and `θ_hat n` takes values in `K` with probability tending to `1` and approximately
minimizes `L n · ω` relative to `θ₀`, then `θ_hat n` converges in probability to `θ₀`. -/
theorem tendstoInMeasure_argmin_of_isCompact (P : Measure Ω) [IsFiniteMeasure P]
    {K : Set Θ} (hK : IsCompact K) {θ₀ : Θ} (hθ₀ : θ₀ ∈ K)
    {L : ℕ → Θ → Ω → ℝ} {L_inf : Θ → ℝ}
    (hL_cont : ContinuousOn L_inf K)
    (hL_uniq : ∀ θ ∈ K, θ ≠ θ₀ → L_inf θ₀ < L_inf θ)
    {U : ℕ → Ω → ℝ} (hU_bound : ∀ n ω, ∀ θ ∈ K, |L n θ ω - L_inf θ| ≤ U n ω)
    (hU_tend : TendstoInMeasure P U atTop (fun _ ↦ (0 : ℝ)))
    {θ_hat : ℕ → Ω → Θ}
    (h_inK : Tendsto (fun n ↦ P.real {ω | θ_hat n ω ∉ K}) atTop (𝓝 0))
    {η : ℕ → Ω → ℝ} (hη_tend : TendstoInMeasure P η atTop (fun _ ↦ (0 : ℝ)))
    (h_min : ∀ᶠ n in atTop, ∀ ω, θ_hat n ω ∈ K → L n (θ_hat n ω) ω ≤ L n θ₀ ω + η n ω) :
    TendstoInMeasure P θ_hat atTop (fun _ ↦ θ₀) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M : K → ℝ := fun θ ↦ -L_inf θ.val
  have hM_cont : Continuous M := continuousOn_iff_continuous_domRestrict.mp hL_cont.neg
  have hsep : IsWellSeparatedMaximizer M ⟨θ₀, hθ₀⟩ := by
    refine isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous fun θ hne ↦ ?_
    have hne' : θ.val ≠ θ₀ := fun h ↦ hne (Subtype.ext h)
    simpa [M] using hL_uniq θ.val θ.property hne'
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  have hU_t : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ P.real {ω | c ≤ U n ω}) atTop (𝓝 0) :=
    fun c hc ↦ by
      have ht := (tendstoInMeasure_iff_measureReal_dist.1 hU_tend) c hc
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) ht
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      exact hω.trans (le_abs_self _)
  have hη_t : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ P.real {ω | c ≤ η n ω}) atTop (𝓝 0) :=
    fun c hc ↦ by
      have ht := (tendstoInMeasure_iff_measureReal_dist.1 hη_tend) c hc
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) ht
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      exact hω.trans (le_abs_self _)
  have h_dom : Tendsto (fun n ↦ P.real {ω | θ_hat n ω ∉ K} +
      P.real {ω | δ / 3 ≤ U n ω} + P.real {ω | δ / 3 ≤ η n ω}) atTop (𝓝 (0 + 0 + 0)) :=
    (h_inK.add (hU_t (δ / 3) (by positivity))).add (hη_t (δ / 3) (by positivity))
  rw [add_zero, add_zero] at h_dom
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_dom
  refine h_min.mono fun n hn ↦ ?_
  have hsub : {ω | ε ≤ dist (θ_hat n ω) θ₀} ⊆
      ({ω | θ_hat n ω ∉ K} ∪ {ω | δ / 3 ≤ U n ω}) ∪ {ω | δ / 3 ≤ η n ω} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hbad
    obtain ⟨⟨hK_in, hU_lt⟩, hη_lt⟩ := hbad
    have hK_in' : θ_hat n ω ∈ K := hK_in
    have hsep_bound : M ⟨θ_hat n ω, hK_in'⟩ ≤ M ⟨θ₀, hθ₀⟩ - δ :=
      hδ ⟨θ_hat n ω, hK_in'⟩ hω
    have hL_gap : L_inf θ₀ + δ ≤ L_inf (θ_hat n ω) := by
      simp only [M] at hsep_bound
      linarith
    have hU1 : L_inf (θ_hat n ω) - U n ω ≤ L n (θ_hat n ω) ω :=
      (abs_le.1 (hU_bound n ω (θ_hat n ω) hK_in')).1 |> fun h ↦ by linarith
    have hU2 : L n θ₀ ω ≤ L_inf θ₀ + U n ω :=
      (abs_le.1 (hU_bound n ω θ₀ hθ₀)).2 |> fun h ↦ by linarith
    have hopt := hn ω hK_in'
    linarith [hU_lt, hη_lt]
  have hmeas_union : P.real (({ω | θ_hat n ω ∉ K} ∪ {ω | δ / 3 ≤ U n ω}) ∪ {ω | δ / 3 ≤ η n ω}) ≤
      P.real {ω | θ_hat n ω ∉ K} + P.real {ω | δ / 3 ≤ U n ω} + P.real {ω | δ / 3 ≤ η n ω} :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  exact (measureReal_mono hsub).trans hmeas_union

end Consistency

end ProbabilityTheory
