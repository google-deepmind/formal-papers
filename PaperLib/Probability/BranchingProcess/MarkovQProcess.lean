module

public import PaperLib.Probability.BranchingProcess.ContinuousTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Markov Q-Processes and Invariant Measures for Critical Branching Semigroups

This module develops the survival asymptotics, Markov $Q$-process transition semigroup, and
invariant measures of critical homogeneous continuous-time Markov branching semigroups
 on canonical transition measures `P: ℝ → ℕ → Measure ℕ` and discrete
offspring intensities `a: ℕ → ℝ`. All declarations are proved under standard Lean axioms.

1. **First-moment conservation and survival decay**:
   Monotonicity of $R(t; s) = 1 - F(t; s)$ gives $(1 - s) e^{a_1 t} \le R(t; s) \le 1 - s$,
   $\lim_{s \to 1^-} R(t; s)/(1 - s) = 1$, $\sum_{j=0}^\infty j P_{ij}(t) = i$, and monotone
   extinction $R(t; s) \to 0$ and $q(t) = 1 - P_{10}(t) \to 0$ as $t \to \infty$.
2. **Markov $Q$-process transition measures $\mathcal{Q}_{ij}(t) = \frac{j}{i} P_{ij}(t)$**:
   `ProbabilityTheory.mbpQProcessMeasure`, `ProbabilityTheory.mbpQProcessPGF`, and
   `ProbabilityTheory.mbpQProcessCPGF`, establishing the Markov semigroup law, generating
   functions $Q(t; s) = s \partial_s F(t; s) = s f(F(t; s))/f(s)$ and $G_{\mathcal{Q}(t, i)}(s) =
   F(t; s)^{i-1} Q(t; s)$, and conditioned-survival limit
   $\lim_{u \to \infty} \mathbb{P}_i(X_t = j \mid X_{t+u} > 0) = \mathcal{Q}_{ij}(t)$.
3. **Invariant measures $(\pi_j)$ and $(\mu_j)$**:
   `ProbabilityTheory.mqpInvariantCoeff` and `ProbabilityTheory.mbpInvariantCoeff` with generating
   functions $\sum_{j=0}^\infty \pi_j s^j = s / f(s)$ and
   $\sum_{j=0}^\infty \mu_j s^j = \int_0^s f(u)^{-1}\,du$ on $(-1, 1)$ and semigroup invariance
   $\sum_{i=0}^\infty \pi_i \mathcal{Q}_{ij}(t) = \pi_j$ and
   $\sum_{i=0}^\infty \mu_i P_{ij}(t) = \mu_j$ for $j \ge 1$ and $t \ge 0$.

## Main declarations

- `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_nat_mul_mbp_one`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_nat_mul_mbp`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tendsto_mbpSurvivalPGF_atTop`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tendsto_mbpSurvivalProb_atTop`: first-moment
  conservation and survival decay.
- `ProbabilityTheory.mbpQProcessMeasure`, `ProbabilityTheory.mbpQProcessPGF`,
  `ProbabilityTheory.mbpQProcessCPGF`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.isProbabilityMeasure_mbpQProcessMeasure`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.mbpQProcessPGF_eq_mul_div`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.pgf_mbpQProcessMeasure`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.mbpQProcessMeasure_add`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tendsto_mbp_cond_survival`: Markov $Q$-process
  semigroup and conditioned-survival limit.
- `ProbabilityTheory.mqpInvariantCoeff`, `ProbabilityTheory.mbpInvariantCoeff`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_mqpInvariantCoeff_mul_pow`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_mbpInvariantCoeff_mul_pow`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_mqpInvariantCoeff_mul_qProcess`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tsum_mbpInvariantCoeff_mul_mbp`: invariant
  measures $(\pi_j)$ and $(\mu_j)$.

## References

* A. Imomov, A. Meyliyev, *On application of slowly varying functions with remainder in the
  theory of Markov branching processes with mean one and infinite variance*, arXiv:2108.12180
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. First-moment conservation and survival decay -/

section SurvivalAndMoments

private def tailRemainderPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  a 0 - ∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1)

private lemma continuousOn_tsum_pow_Icc {c : ℕ → ℝ} {R : ℝ}
    (hc : Summable (fun k : ℕ ↦ ‖c k‖ * R ^ k)) :
    ContinuousOn (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) (Set.Icc (-R) R) := by
  have hunif : TendstoUniformlyOn (fun (F : Finset ℕ) (s : ℝ) ↦ ∑ k ∈ F, c k * s ^ k)
      (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) atTop (Set.Icc (-R) R) := by
    refine tendstoUniformlyOn_tsum hc fun k s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) k) (norm_nonneg (c k))
  exact hunif.continuousOn ((Eventually.of_forall fun F : Finset ℕ ↦
    continuousOn_finsetSum F fun k _ ↦ continuousOn_const.mul (continuousOn_pow k))
    |>.frequently)

private lemma summable_tailSumCoeff_mul_pow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun k : ℕ ↦ tailSumCoeff a (k + 1) * s ^ (k + 1)) := by
  refine Summable.of_norm ((hP.summable_tailSumCoeff_succ hcrit).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.tailSumCoeff_nonneg (by omega)), abs_pow]
  exact mul_le_of_le_one_right (hP.tailSumCoeff_nonneg (by omega)) (pow_le_one₀ (abs_nonneg s) hs)

private lemma infinitesimalPGF_eq_one_sub_mul_tailRemainder {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : |s| ≤ 1) : infinitesimalPGF a s = (1 - s) * tailRemainderPGF a s := by
  have hC := hP.infinitesimalCPGF_eq_one_sub_mul hcrit (z := (s : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs)
  rw [hP.infinitesimalCPGF_ofReal hs] at hC
  have hsum_c : (∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * (s : ℂ) ^ (k + 1)) =
      ((∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1) : ℝ) : ℂ) := by
    have hm := Complex.ofRealCLM.map_tsum (summable_tailSumCoeff_mul_pow hP hcrit hs)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using hm.symm
  rw [hsum_c] at hC; rw [tailRemainderPGF]; exact_mod_cast hC

private lemma tailRemainderPGF_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ tailRemainderPGF a s := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hle : ∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1) ≤ a 0 :=
    (Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right
      (hP.tailSumCoeff_nonneg (by omega)) (pow_le_one₀ hs.1 hs.2))
      (summable_tailSumCoeff_mul_pow hP hcrit hs_abs)
      (hP.summable_tailSumCoeff_succ hcrit)).trans_eq (hP.tsum_tailSumCoeff_succ hcrit)
  rw [tailRemainderPGF]; linarith

private lemma antitoneOn_tailRemainderPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    AntitoneOn (tailRemainderPGF a) (Set.Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ h12; rw [tailRemainderPGF, tailRemainderPGF]
  have hle := Summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1 h12 _)
      (hP.tailSumCoeff_nonneg (by omega)))
    (summable_tailSumCoeff_mul_pow hP hcrit (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩))
    (summable_tailSumCoeff_mul_pow hP hcrit (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩))
  linarith

private lemma continuousOn_tailRemainderPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    ContinuousOn (tailRemainderPGF a) (Set.Icc (0 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ ‖tailSumCoeff a (k + 1)‖ * (1 : ℝ) ^ k) :=
    (hP.summable_tailSumCoeff_succ hcrit).congr fun k ↦ by
      rw [one_pow, mul_one, Real.norm_of_nonneg (hP.tailSumCoeff_nonneg (by omega))]
  have hcont := (continuousOn_tsum_pow_Icc hsum).mul continuousOn_id
  refine continuousOn_const.sub
    ((hcont.mono (Set.Icc_subset_Icc_left (by norm_num))).congr fun s _ ↦ ?_)
  dsimp only [Pi.mul_apply, id_eq]; rw [← tsum_mul_right]
  exact tsum_congr fun k ↦ by rw [pow_succ]; ring

private lemma tendsto_tailRemainderPGF_nhdsLT_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    Tendsto (tailRemainderPGF a) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1 : tailRemainderPGF a 1 = 0 := by
    simp [tailRemainderPGF, hP.tsum_tailSumCoeff_succ hcrit]
  have hm : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]; exact nhdsWithin_mono 1 Set.Ioo_subset_Icc_self
  rw [← h1]
  exact (continuousOn_tailRemainderPGF hP hcrit 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hm

private lemma antitoneOn_infinitesimalPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    AntitoneOn (infinitesimalPGF a) (Set.Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ h12; rw [infinitesimalPGF_eq_one_sub_mul_tailRemainder hP hcrit
      (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩),
    infinitesimalPGF_eq_one_sub_mul_tailRemainder hP hcrit
      (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩)]
  exact mul_le_mul (by linarith) (antitoneOn_tailRemainderPGF hP hcrit hs₁ hs₂ h12)
    (tailRemainderPGF_nonneg hP hcrit hs₂) (by linarith [hs₁.2])

/-- Strict positivity $R(t; s) > 0$ for $t \ge 0$ and $s \in [0, 1)$. -/
theorem IsMarkovBranchingSemigroup.mbpSurvivalPGF_pos {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 < mbpSurvivalPGF P t s :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hs.2) (Real.exp_pos _))
    (hP.one_sub_mul_exp_le_mbpSurvivalPGF ht ⟨hs.1, hs.2.le⟩)

/-- Strict positivity $q(t) > 0$ of the survival probability for all $t \ge 0$. -/
theorem IsMarkovBranchingSemigroup.mbpSurvivalProb_pos {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) : 0 < mbpSurvivalProb P t :=
  hP.mbpSurvivalPGF_pos ht ⟨le_rfl, zero_lt_one⟩

/-- Upper bound $q(t) \le 1$ for the survival probability for all $t \ge 0$. -/
theorem IsMarkovBranchingSemigroup.mbpSurvivalProb_le_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (_hP : IsMarkovBranchingSemigroup P a) (t : ℝ) : mbpSurvivalProb P t ≤ 1 := by
  rw [mbpSurvivalProb_def, mbpSurvivalPGF_def, TauCeti.Probability.pgf_zero]
  linarith [measureReal_nonneg (μ := P t 1) (s := ({0} : Set ℕ))]

private lemma pgf_mbp_one_mem_Icc {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (P t 1) s ∈ Set.Icc (0 : ℝ) 1 := by
  let _ := hP.isProbabilityMeasure t ht 1; refine ⟨?_, (le_abs_self _).trans
    (abs_pgf_le_one (P t 1) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))⟩
  rw [TauCeti.Probability.pgf_def]; exact integral_nonneg fun k ↦ pow_nonneg hs.1 k

/-- Antitonicity of $t \mapsto R(t; s)$ on $[0, \infty)$ for $s \in [0, 1]$ in the critical
regime. -/
theorem IsMarkovBranchingSemigroup.antitoneOn_mbpSurvivalPGF_time {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun t : ℝ ↦ mbpSurvivalPGF P t s) (Set.Ici (0 : ℝ)) := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici ht hs_abs).continuousWithinAt)
    (fun t ht ↦ (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici (interior_subset ht) hs_abs).mono
      interior_subset)
    (fun t ht ↦ ?_); have hf_nn :=
    hP.infinitesimalPGF_ge_mul_sq hcrit (pgf_mbp_one_mem_Icc hP (interior_subset ht) hs)
  have hsq_nn : 0 ≤ a 0 * (1 - TauCeti.Probability.pgf id (P t 1) s) ^ 2 :=
    mul_nonneg hP.a_zero_pos.le (sq_nonneg _)
  simp only [mbpSurvivalPGF_def, sub_sub_cancel]; linarith

/-- Upper bound $R(t; s) \le 1 - s$ for critical branching semigroups ($t \ge 0$,
$s \in [0, 1]$). -/
theorem IsMarkovBranchingSemigroup.mbpSurvivalPGF_le_one_sub {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mbpSurvivalPGF P t s ≤ 1 - s := by
  simpa only [hP.mbpSurvivalPGF_zero_time] using
    hP.antitoneOn_mbpSurvivalPGF_time hcrit hs (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- Asymptotic ratio $\lim_{s \to 1^-} R(t; s) / (1 - s) = 1$ for critical branching
semigroups. -/
theorem IsMarkovBranchingSemigroup.tendsto_mbpSurvivalPGF_div_one_sub {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℝ ↦ mbpSurvivalPGF P t s / (1 - s)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hlower : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-tailRemainderPGF a s * t) ≤ mbpSurvivalPGF P t s / (1 - s) := by
    intro s hs; have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
    let c : ℝ := tailRemainderPGF a s
    let g : ℝ → ℝ := fun u ↦ Real.exp (c * u) * mbpSurvivalPGF P u s
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g
        (Real.exp (c * u) * (c * mbpSurvivalPGF P u s -
          infinitesimalPGF a (TauCeti.Probability.pgf id (P u 1) s))) (Set.Icc 0 t) u :=
      fun u hu ↦ by
        have hd1 : HasDerivWithinAt (fun v : ℝ ↦ Real.exp (c * v))
            (c * Real.exp (c * u)) (Set.Icc 0 t) u := by
          refine (((hasDerivAt_id u).const_mul c).exp).hasDerivWithinAt.congr_deriv ?_
          simp only [id_eq]; ring
        refine (hd1.mul ((hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu.1 hs_abs).mono
          Set.Icc_subset_Ici_self)).congr_deriv ?_
        simp only [mbpSurvivalPGF_def, sub_sub_cancel]; ring
    have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ Real.exp (c * u) *
        (c * mbpSurvivalPGF P u s -
          infinitesimalPGF a (TauCeti.Probability.pgf id (P u 1) s)) := fun u hu ↦ by
      refine mul_nonneg (Real.exp_pos _).le ?_; have hF_mem := pgf_mbp_one_mem_Icc hP hu.1 hs_cc
      have hR_le := hP.mbpSurvivalPGF_le_one_sub hcrit hu.1 hs_cc
      have hs_le_F : s ≤ TauCeti.Probability.pgf id (P u 1) s := by
        rw [mbpSurvivalPGF_def] at hR_le; linarith
      have hc_le := antitoneOn_tailRemainderPGF hP hcrit hs_cc hF_mem hs_le_F
      rw [infinitesimalPGF_eq_one_sub_mul_tailRemainder hP hcrit
        (abs_le.mpr ⟨by linarith [hF_mem.1], hF_mem.2⟩), ← mbpSurvivalPGF_def]
      nlinarith [(hP.mbpSurvivalPGF_pos hu.1 ⟨hs.1.le, hs.2⟩).le]
    have hg0 : g 0 ≤ g t :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun u hu ↦ (hderiv u hu).continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
        (fun u hu ↦ hnonneg u (interior_subset hu)) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [g, mul_zero, Real.exp_zero, one_mul, hP.mbpSurvivalPGF_zero_time] at hg0
    have hR_ge : (1 - s) * Real.exp (-c * t) ≤ mbpSurvivalPGF P t s := by
      have heq : Real.exp (-c * t) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
      calc (1 - s) * Real.exp (-c * t)
          ≤ (Real.exp (c * t) * mbpSurvivalPGF P t s) * Real.exp (-c * t) :=
            mul_le_mul_of_nonneg_right hg0 (Real.exp_pos _).le
        _ = mbpSurvivalPGF P t s * (Real.exp (-c * t) * Real.exp (c * t)) := by ring
        _ = mbpSurvivalPGF P t s := by rw [heq, mul_one]
    exact (le_div_iff₀ (sub_pos.mpr hs.2)).mpr (by linarith)
  have hlim_low : Tendsto (fun s : ℝ ↦ Real.exp (-tailRemainderPGF a s * t))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ -tailRemainderPGF a s * t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero, zero_mul] using
        ((tendsto_tailRemainderPGF_nhdsLT_one hP hcrit).neg).mul_const t
    have hcomp : Tendsto (fun s : ℝ ↦ Real.exp (-tailRemainderPGF a s * t))
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h0; rwa [Real.exp_zero] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hlower)
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
      (div_le_one (sub_pos.mpr hs.2)).mpr
        (hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1.le, hs.2.le⟩))

private lemma one_sub_pow_div_one_sub {s : ℝ} (hs : s ≠ 1) (j : ℕ) :
    (1 - s ^ j) / (1 - s) = ∑ m ∈ Finset.range j, s ^ m := by
  rw [div_eq_iff (sub_ne_zero.mpr hs.symm)]; linarith [geom_sum_mul s j]

private lemma mbpSurvivalPGF_eq_tsum_one_sub_pow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ (P t 1).real {j} * (1 - s ^ j)) ∧
      mbpSurvivalPGF P t s = ∑' j : ℕ, (P t 1).real {j} * (1 - s ^ j) := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hP_sum : Summable (fun j : ℕ ↦ (P t 1).real {j}) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P t 1) (1 : ℝ))
  have hP_tsum : ∑' j : ℕ, (P t 1).real {j} = 1 := by simpa [TauCeti.Probability.pgf_one] using
      (TauCeti.Probability.hasSum_pgf (P t 1) (t := 1) (by simp)).tsum_eq
  have hF_sum := (TauCeti.Probability.hasSum_pgf (P t 1) hs).summable
  refine ⟨(hP_sum.sub hF_sum).congr fun j ↦ by ring, ?_⟩
  rw [mbpSurvivalPGF_def, TauCeti.Probability.pgf_eq_tsum (P t 1) hs]
  have hdiff : (∑' j : ℕ, (P t 1).real {j}) - ∑' j : ℕ, (P t 1).real {j} * s ^ j =
      ∑' j : ℕ, (P t 1).real {j} * (1 - s ^ j) :=
    (hP_sum.tsum_sub hF_sum).symm.trans (tsum_congr fun j ↦ by ring)
  linarith

private lemma sum_range_nat_mul_mbp_one_le_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) : (∑ j ∈ Finset.range N, (j : ℝ) * (P t 1).real {j}) ≤ 1 := by
  let _ := hP.isProbabilityMeasure t ht 1; have hle_s : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (∑ j ∈ Finset.range N, (P t 1).real {j} * ∑ m ∈ Finset.range j, s ^ m) ≤
        mbpSurvivalPGF P t s / (1 - s) := by
    intro s hs
    obtain ⟨hR_sum, hR_eq⟩ := mbpSurvivalPGF_eq_tsum_one_sub_pow hP ht
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    rw [le_div_iff₀ (sub_pos.mpr hs.2), Finset.sum_mul]; have hsum_eq : (∑ j ∈ Finset.range N,
        ((P t 1).real {j} * ∑ m ∈ Finset.range j, s ^ m) * (1 - s)) =
        ∑ j ∈ Finset.range N, (P t 1).real {j} * (1 - s ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, ← one_sub_pow_div_one_sub hs.2.ne j,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')]
    rw [hsum_eq, hR_eq]; exact hR_sum.sum_le_tsum (Finset.range N) fun j _ ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le))
  have hcont : Continuous (fun s : ℝ ↦
      ∑ j ∈ Finset.range N, (P t 1).real {j} * ∑ m ∈ Finset.range j, s ^ m) :=
    continuousOn_univ.mp (continuousOn_finsetSum (Finset.range N) fun j _ ↦
      continuousOn_const.mul (continuousOn_finsetSum (Finset.range j) fun m _ ↦
        continuousOn_pow m))
  have h1 : (∑ j ∈ Finset.range N, (P t 1).real {j} * ∑ m ∈ Finset.range j, (1 : ℝ) ^ m) =
      ∑ j ∈ Finset.range N, (j : ℝ) * (P t 1).real {j} :=
    Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  refine le_of_tendsto_of_tendsto ?_ (hP.tendsto_mbpSurvivalPGF_div_one_sub hcrit ht)
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle_s)
  rw [← h1]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Summability of `j ↦ j * P_{1j}(t)` for a critical continuous-time Markov branching
semigroup at `t ≥ 0`. -/
theorem IsMarkovBranchingSemigroup.summable_nat_mul_mbp_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) : Summable (fun j : ℕ ↦ (j : ℝ) * (P t 1).real {j}) :=
  summable_of_sum_range_le (c := 1) (fun j ↦ mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg)
    (sum_range_nat_mul_mbp_one_le_one hP hcrit ht)

/-- First-moment conservation $\sum_{j=0}^\infty j P_{1j}(t) = 1$ for a critical continuous-time
Markov branching semigroup at any $t \ge 0$. -/
theorem IsMarkovBranchingSemigroup.tsum_nat_mul_mbp_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) : ∑' j : ℕ, (j : ℝ) * (P t 1).real {j} = 1 := by
  let _ := hP.isProbabilityMeasure t ht 1; have hsum_j := hP.summable_nat_mul_mbp_one hcrit ht
  have hle_one := Real.tsum_le_of_sum_range_le
    (fun j ↦ mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg)
    (sum_range_nat_mul_mbp_one_le_one hP hcrit ht)
  have hge_one : 1 ≤ ∑' j : ℕ, (j : ℝ) * (P t 1).real {j} := by
    refine le_of_tendsto_of_tendsto (hP.tendsto_mbpSurvivalPGF_div_one_sub hcrit ht)
      tendsto_const_nhds (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ ?_)
    obtain ⟨hR_sum, hR_eq⟩ := mbpSurvivalPGF_eq_tsum_one_sub_pow hP ht
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    rw [div_le_iff₀ (sub_pos.mpr hs.2), hR_eq, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hR_sum (hsum_j.mul_right (1 - s))
    have hpow : 1 - s ^ j ≤ (j : ℝ) * (1 - s) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : s ^ j * (1 - s) ≤ 1 * (1 - s) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1.le hs.2.le) (sub_pos.mpr hs.2).le
        push_cast; nlinarith [show 1 - s ^ (j + 1) = (1 - s ^ j) + s ^ j * (1 - s) by ring]
    nlinarith [measureReal_nonneg (μ := P t 1) (s := ({j} : Set ℕ))]
  exact le_antisymm hle_one hge_one

private lemma hasFiniteOffspringMean_mbp_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) : HasFiniteOffspringMean (P t 1) := by
  let _ := hP.isProbabilityMeasure t ht 1
  refine ⟨inferInstance, ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hterm : (fun j : ℕ ↦ ENNReal.ofReal ‖(j : ℝ)‖ * (P t 1) {j}) =
      fun j : ℕ ↦ ENNReal.ofReal ((j : ℝ) * (P t 1).real {j}) := funext fun j ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg j), Measure.real,
      ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg)
    (hP.summable_nat_mul_mbp_one hcrit ht)]; exact ENNReal.ofReal_lt_top

/-- Summability of `j ↦ j * P_{ij}(t)` for any initial count `i : ℕ` and `t ≥ 0` in a critical
continuous-time Markov branching semigroup. -/
theorem IsMarkovBranchingSemigroup.summable_nat_mul_mbp {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : Summable (fun j : ℕ ↦ (j : ℝ) * (P t i).real {j}) := by
  let _ := hP.isProbabilityMeasure t ht i; have _ := hasFiniteOffspringMean_mbp_one hP hcrit ht
  have hmeani : HasFiniteOffspringMean (P t i) := by
    rw [hP.branching t ht i]; exact instHasFiniteOffspringMeanConvolutionPower (P t 1) i
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using
    summable_measureReal_mul_norm_of_integrable hmeani.integrable_natCast

/-- First-moment conservation $\sum_{j=0}^\infty j P_{ij}(t) = i$ for any initial count `i : ℕ`
and `t ≥ 0` in a critical continuous-time Markov branching semigroup. -/
theorem IsMarkovBranchingSemigroup.tsum_nat_mul_mbp {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : ∑' j : ℕ, (j : ℝ) * (P t i).real {j} = i := by
  let _ := hP.isProbabilityMeasure t ht 1; let _ := hP.isProbabilityMeasure t ht i
  have hmean1 := hasFiniteOffspringMean_mbp_one hP hcrit ht
  have hmeani : HasFiniteOffspringMean (P t i) := by
    rw [hP.branching t ht i]; exact instHasFiniteOffspringMeanConvolutionPower (P t 1) i
  have hoff1 : offspringMean (P t 1) = 1 := by
    rw [offspringMean_def, integral_countable hmean1.integrable_natCast]
    simpa only [smul_eq_mul, mul_comm] using hP.tsum_nat_mul_mbp_one hcrit ht
  have hoffi : offspringMean (P t i) = i := by
    rw [hP.branching t ht i, offspringMean_convolutionPower (P t 1) i, hoff1, mul_one]
  rw [offspringMean_def, integral_countable hmeani.integrable_natCast] at hoffi
  simpa only [smul_eq_mul, mul_comm] using hoffi

/-- Monotone extinction of the survival generating function: $\lim_{t \to \infty} R(t; s) = 0$
for every $s \in [0, 1)$ in a critical continuous-time Markov branching semigroup. -/
theorem IsMarkovBranchingSemigroup.tendsto_mbpSurvivalPGF_atTop {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ mbpSurvivalPGF P t s) atTop (𝓝 0) := by
  have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
  have hanti : Antitone (fun u : Set.Ici (0 : ℝ) ↦ mbpSurvivalPGF P u.val s) :=
    fun u₁ u₂ h12 ↦ hP.antitoneOn_mbpSurvivalPGF_time hcrit hs_cc u₁.property u₂.property h12
  have hbdd : BddBelow (Set.range fun u : Set.Ici (0 : ℝ) ↦ mbpSurvivalPGF P u.val s) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact (hP.mbpSurvivalPGF_pos u.property hs).le⟩
  set L : ℝ := ⨅ u : Set.Ici (0 : ℝ), mbpSurvivalPGF P u.val s
  have hlim_sub := tendsto_atTop_ciInf hanti hbdd
  have hlim : Tendsto (fun t : ℝ ↦ mbpSurvivalPGF P t s) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hlim_sub ⊢; intro ε hε; obtain ⟨⟨N, hN0⟩, hN⟩ := hlim_sub ε hε
    exact ⟨N, fun t ht ↦ hN ⟨t, le_trans hN0 ht⟩ ht⟩
  have hL_nn : 0 ≤ L := Real.iInf_nonneg fun u ↦ (hP.mbpSurvivalPGF_pos u.property hs).le
  have hL_zero : L = 0 := by
    by_contra hL_ne; have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    have hL_le : L ≤ 1 - s := (ciInf_le hbdd ⟨0, le_rfl⟩).trans_eq (hP.mbpSurvivalPGF_zero_time s)
    have h1L_mem : 1 - L ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    set δ : ℝ := infinitesimalPGF a (1 - L)
    have hf_pos : 0 < δ := hP.infinitesimalPGF_pos hcrit h1L_mem
    have hlin_le : ∀ t ≥ (0 : ℝ), mbpSurvivalPGF P t s + δ * t ≤ 1 - s := by
      intro t ht; let g : ℝ → ℝ := fun u ↦ mbpSurvivalPGF P u s + δ * u
      have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g
          (-infinitesimalPGF a (1 - mbpSurvivalPGF P u s) + δ) (Set.Icc 0 t) u := fun u hu ↦
        ((hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu.1 hs_abs).mono Set.Icc_subset_Ici_self).add
          (by simpa using ((hasDerivAt_id u).const_mul δ).hasDerivWithinAt)
      have hnonpos : ∀ u ∈ Set.Icc (0 : ℝ) t,
          -infinitesimalPGF a (1 - mbpSurvivalPGF P u s) + δ ≤ 0 := fun u hu ↦ by
        have hRu_nn := (hP.mbpSurvivalPGF_pos hu.1 hs).le
        have hRu_ge : L ≤ mbpSurvivalPGF P u s := ciInf_le hbdd ⟨u, hu.1⟩
        have hRu_le := hP.mbpSurvivalPGF_le_one_sub hcrit hu.1 hs_cc
        have hf_ge := antitoneOn_infinitesimalPGF hP hcrit
          ⟨by linarith [hs.1, hRu_le], sub_le_self 1 hRu_nn⟩
          ⟨h1L_mem.1, h1L_mem.2.le⟩ (sub_le_sub_left hRu_ge 1); linarith
      have hgt := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun u hu ↦ (hderiv u hu).continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
        (fun u hu ↦ hnonpos u (interior_subset hu)) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simpa only [g, mul_zero, add_zero, hP.mbpSurvivalPGF_zero_time] using hgt
    set T : ℝ := (1 - s) / δ + 1; have hT_pos : 0 < T :=
      add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hs.2.le) hf_pos.le) zero_lt_one
    have hcontra := hlin_le T hT_pos.le; have hR_pos := hP.mbpSurvivalPGF_pos hT_pos.le hs
    have hδT : δ * T = (1 - s) + δ := by dsimp only [T]; field_simp [hf_pos.ne']
    linarith
  rwa [hL_zero] at hlim

/-- Extinction of the survival probability $\lim_{t \to \infty} q(t) = 0$ in a critical
continuous-time Markov branching semigroup. -/
theorem IsMarkovBranchingSemigroup.tendsto_mbpSurvivalProb_atTop {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    Tendsto (mbpSurvivalProb P) atTop (𝓝 0) :=
  hP.tendsto_mbpSurvivalPGF_atTop hcrit ⟨le_rfl, zero_lt_one⟩

end SurvivalAndMoments

/-! ### 2. Markov Q-process transition measures and semigroup law -/

section QProcess

/-- The Markov $Q$-process transition measure $\mathcal{Q}(t, i)$ on $\mathbb{N}$ associated
with a branching semigroup $P$, having singleton masses
$\mathcal{Q}_{ij}(t) = \frac{j}{i} P_{ij}(t)$. -/
@[expose] def mbpQProcessMeasure (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (i : ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal ((j : ℝ) / (i : ℝ) * (P t i).real {j}) • Measure.dirac j

/-- Definitional unfolding of `ProbabilityTheory.mbpQProcessMeasure`. -/
theorem mbpQProcessMeasure_def (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (i : ℕ) :
    mbpQProcessMeasure P t i =
      Measure.sum fun j : ℕ ↦
        ENNReal.ofReal ((j : ℝ) / (i : ℝ) * (P t i).real {j}) • Measure.dirac j := rfl

/-- Singleton mass of `ProbabilityTheory.mbpQProcessMeasure` in `ℝ≥0∞`. -/
theorem mbpQProcessMeasure_singleton (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (i j : ℕ) :
    mbpQProcessMeasure P t i {j} =
      ENNReal.ofReal ((j : ℝ) / (i : ℝ) * (P t i).real {j}) := by
  rw [mbpQProcessMeasure_def, Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp
  · intro k hk; simp [Ne.symm hk]

/-- Singleton real mass $\mathcal{Q}_{ij}(t) = \frac{j}{i} P_{ij}(t)$ of
`ProbabilityTheory.mbpQProcessMeasure` for `1 ≤ i`. -/
@[simp]
theorem mbpQProcessMeasure_apply_singleton (P : ℝ → ℕ → Measure ℕ) (t : ℝ) {i : ℕ} (hi : 1 ≤ i)
    (j : ℕ) : (mbpQProcessMeasure P t i).real {j} = (j : ℝ) / (i : ℝ) * (P t i).real {j} := by
  have _ := hi; rw [Measure.real, mbpQProcessMeasure_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg i))
      measureReal_nonneg)]

/-- Zero absorption probability $\mathcal{Q}_{i0}(t) = 0$ for the Markov $Q$-process. -/
@[simp]
theorem mbpQProcessMeasure_apply_singleton_zero (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (i : ℕ) :
    (mbpQProcessMeasure P t i).real {0} = 0 := by
  rw [Measure.real, mbpQProcessMeasure_singleton]; simp

/-- The real probability generating function $Q(t; s) = \sum_{j=0}^\infty \mathcal{Q}_{1j}(t) s^j$
from one ancestor. -/
@[expose] def mbpQProcessPGF (P : ℝ → ℕ → Measure ℕ) (t s : ℝ) : ℝ :=
  TauCeti.Probability.pgf id (mbpQProcessMeasure P t 1) s

/-- Definitional unfolding of `ProbabilityTheory.mbpQProcessPGF`. -/
theorem mbpQProcessPGF_def (P : ℝ → ℕ → Measure ℕ) (t s : ℝ) :
    mbpQProcessPGF P t s = TauCeti.Probability.pgf id (mbpQProcessMeasure P t 1) s := rfl

/-- The complex probability generating function
$Q_{\mathbb{C}}(t; z) = \sum_{j=0}^\infty \mathcal{Q}_{1j}(t) z^j$ from one ancestor. -/
@[expose] def mbpQProcessCPGF (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, ((mbpQProcessMeasure P t 1).real {j} : ℂ) * z ^ j

/-- Definitional unfolding of `ProbabilityTheory.mbpQProcessCPGF`. -/
theorem mbpQProcessCPGF_def (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (z : ℂ) :
    mbpQProcessCPGF P t z = ∑' j : ℕ, ((mbpQProcessMeasure P t 1).real {j} : ℂ) * z ^ j := rfl

/-- Each transition measure $\mathcal{Q}(t, i)$ (`t ≥ 0`, `1 ≤ i`) of a critical branching
semigroup is a probability measure on `ℕ`. -/
theorem IsMarkovBranchingSemigroup.isProbabilityMeasure_mbpQProcessMeasure
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    IsProbabilityMeasure (mbpQProcessMeasure P t i) := by
  refine ⟨?_⟩; have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hsum : Summable (fun j : ℕ ↦ (j : ℝ) / (i : ℝ) * (P t i).real {j}) := by
    simpa only [div_mul_eq_mul_div] using (hP.summable_nat_mul_mbp hcrit ht i).div_const (i : ℝ)
  have htsum : ∑' j : ℕ, (j : ℝ) / (i : ℝ) * (P t i).real {j} = 1 := by
    have heq : (fun j : ℕ ↦ (j : ℝ) / (i : ℝ) * (P t i).real {j}) =
        fun j : ℕ ↦ ((j : ℝ) * (P t i).real {j}) / (i : ℝ) := funext fun j ↦ by ring
    rw [heq, tsum_div_const, hP.tsum_nat_mul_mbp hcrit ht i, div_self hi_pos.ne']
  rw [mbpQProcessMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum, htsum, ENNReal.ofReal_one]

/-- Initial condition $\mathcal{Q}(0, i) = \delta_i$ for `1 ≤ i`. -/
theorem IsMarkovBranchingSemigroup.mbpQProcessMeasure_zero_time
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    {i : ℕ} (hi : 1 ≤ i) : mbpQProcessMeasure P 0 i = Measure.dirac i := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [mbpQProcessMeasure_singleton, hP.zero_apply i, Measure.real,
    Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases hj : j = i
  · subst hj; simp [div_self hi_pos.ne']
  · simp [Ne.symm hj]

/-- Generating-function derivative formula $Q(t; s) = s \partial_s F(t; s)$ on `(-1, 1)`. -/
theorem IsMarkovBranchingSemigroup.mbpQProcessPGF_eq_mul_deriv
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| < 1) :
    mbpQProcessPGF P t s = s * deriv (TauCeti.Probability.pgf id (P t 1)) s := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  rw [mbpQProcessPGF_def, TauCeti.Probability.pgf_eq_tsum (mbpQProcessMeasure P t 1) hs.le,
    (hP.hasDerivAt_pgf_mbp_space ht hs).deriv, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_; rw [mbpQProcessMeasure_apply_singleton P t le_rfl j]
  cases j with
  | zero => simp
  | succ m => simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ']; ring

/-- Forward-Kolmogorov quotient formula $Q(t; s) = s f(F(t; s)) / f(s)$ on `(-1, 1)`. -/
theorem IsMarkovBranchingSemigroup.mbpQProcessPGF_eq_mul_div
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| < 1) :
    mbpQProcessPGF P t s =
      s * infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s) / infinitesimalPGF a s := by
  rw [hP.mbpQProcessPGF_eq_mul_deriv hcrit ht hs, hP.deriv_pgf_mbp_eq_div hcrit ht hs,
    mul_div_assoc]

private lemma continuousOn_pgf_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ContinuousOn (TauCeti.Probability.pgf id ν) (Set.Icc (-1 : ℝ) 1) := by
  have h1 : Summable (fun j : ℕ ↦ ‖ν.real {j}‖ * (1 : ℝ) ^ j) := by
    simpa [Real.norm_of_nonneg measureReal_nonneg] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (μ := ν) (1 : ℝ))
  exact (continuousOn_tsum_pow_Icc h1).congr fun s hs ↦
    TauCeti.Probability.pgf_eq_tsum ν (abs_le.mpr hs)

/-- Generating function $G_{\mathcal{Q}(t, i)}(s) = F(t; s)^{i - 1} Q(t; s)$ on `[-1, 1]`. -/
theorem IsMarkovBranchingSemigroup.pgf_mbpQProcessMeasure
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs : |s| ≤ 1) : TauCeti.Probability.pgf id (mbpQProcessMeasure P t i) s =
      (TauCeti.Probability.pgf id (P t 1) s) ^ (i - 1) * mbpQProcessPGF P t s := by
  let _ := hP.isProbabilityMeasure t ht 1; let _ := hP.isProbabilityMeasure t ht i
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht hi
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hopen : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      TauCeti.Probability.pgf id (mbpQProcessMeasure P t i) r =
        (TauCeti.Probability.pgf id (P t 1) r) ^ (i - 1) * mbpQProcessPGF P t r := by
    intro r hr; have hr_abs : |r| < 1 := abs_lt.mpr hr
    have hfps := TauCeti.Probability.hasFPowerSeriesOnBall_pgf (P t i)
    have hr_e : ‖r‖ₑ < 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_one]; simpa [Real.norm_eq_abs] using hr_abs
    have hderiv_i := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hr_e 1
    simp only [iteratedDeriv_one, Nat.descFactorial_one] at hderiv_i
    have hd_i_val : deriv (TauCeti.Probability.pgf id (P t i)) r =
        ∑' j : ℕ, (j : ℝ) * (P t i).real {j} * r ^ (j - 1) := hderiv_i ▸ rfl
    have heq_pow : (fun u : ℝ ↦ TauCeti.Probability.pgf id (P t i) u) =ᶠ[𝓝 r]
        fun u : ℝ ↦ (TauCeti.Probability.pgf id (P t 1) u) ^ i := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      rw [hP.branching t ht i, pgf_convolutionPower_of_abs_le_one (P t 1) i (abs_lt.mpr hu).le]
    have hdiff_1 : DifferentiableAt ℝ (TauCeti.Probability.pgf id (P t 1)) r :=
      (TauCeti.Probability.analyticOnNhd_pgf (P t 1)).differentiableOn.differentiableAt
        (Ioo_mem_nhds hr.1 hr.2)
    have hd_pow : deriv (TauCeti.Probability.pgf id (P t i)) r =
        (i : ℝ) * (TauCeti.Probability.pgf id (P t 1) r) ^ (i - 1) *
          deriv (TauCeti.Probability.pgf id (P t 1)) r := by
      rw [Filter.EventuallyEq.deriv_eq heq_pow]; exact (hdiff_1.hasDerivAt.pow i).deriv
    have hpgf_i : TauCeti.Probability.pgf id (mbpQProcessMeasure P t i) r =
        (r / (i : ℝ)) * deriv (TauCeti.Probability.pgf id (P t i)) r := by
      rw [TauCeti.Probability.pgf_eq_tsum (mbpQProcessMeasure P t i) hr_abs.le, hd_i_val,
        ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_; rw [mbpQProcessMeasure_apply_singleton P t hi j]
      cases j with
      | zero => simp
      | succ m => simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ']; ring
    rw [hpgf_i, hd_pow, hP.mbpQProcessPGF_eq_mul_deriv hcrit ht hr_abs]; field_simp [hi_pos.ne']
  have hcont_lhs := continuousOn_pgf_Icc (mbpQProcessMeasure P t i)
  have hcont_rhs : ContinuousOn (fun r : ℝ ↦
      (TauCeti.Probability.pgf id (P t 1) r) ^ (i - 1) * mbpQProcessPGF P t r)
      (Set.Icc (-1 : ℝ) 1) :=
    ((continuousOn_pgf_Icc (P t 1)).pow (i - 1)).mul
      (continuousOn_pgf_Icc (mbpQProcessMeasure P t 1))
  obtain ⟨hs_ge, hs_le⟩ := abs_le.mp hs
  rcases eq_or_lt_of_le hs_ge with rfl | hs_gt
  · have hm : 𝓝[>] (-1 : ℝ) ≤ 𝓝[Set.Icc (-1 : ℝ) 1] (-1) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 : ℝ) < 1)]
      exact nhdsWithin_mono (-1) Set.Ioo_subset_Icc_self
    exact tendsto_nhds_unique ((hcont_lhs (-1) ⟨le_rfl, by norm_num⟩).tendsto.mono_left hm)
      (((hcont_rhs (-1) ⟨le_rfl, by norm_num⟩).tendsto.mono_left hm).congr'
        (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun r hr ↦
          (hopen r hr).symm))
  · rcases eq_or_lt_of_le hs_le with rfl | hs_lt
    · have hm : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (-1 : ℝ) 1] 1 := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1 : ℝ) < 1)]
        exact nhdsWithin_mono 1 Set.Ioo_subset_Icc_self
      exact tendsto_nhds_unique ((hcont_lhs 1 ⟨by norm_num, le_rfl⟩).tendsto.mono_left hm)
        (((hcont_rhs 1 ⟨by norm_num, le_rfl⟩).tendsto.mono_left hm).congr'
          (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun r hr ↦
            (hopen r hr).symm))
    · exact hopen s ⟨hs_gt, hs_lt⟩

/-- Chapman–Kolmogorov semigroup identity
$\mathcal{Q}(t + u, i) = \mathcal{Q}(t, i).\mathrm{bind}\,\mathcal{Q}(u, \cdot)$ (`t, u ≥ 0`,
`1 ≤ i`). -/
theorem IsMarkovBranchingSemigroup.mbpQProcessMeasure_add
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    {i : ℕ} (hi : 1 ≤ i) : mbpQProcessMeasure P (t + u) i =
      (mbpQProcessMeasure P t i).bind (mbpQProcessMeasure P u) := by
  let _ := hP.isProbabilityMeasure t ht i; let _ := hP.isProbabilityMeasure u hu 1
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht hi
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton j) (measurable_of_countable _).aemeasurable]
  have htsum_P : ∑' k : ℕ, (P t i).real {k} * (P u k).real {j} = (P (t + u) i).real {j} := by
    have hsemi : ((P (t + u) i) {j}).toReal = ((P t i).bind (P u) {j}).toReal :=
      congrArg (fun μ : Measure ℕ ↦ μ.real {j}) (hP.semigroup t ht u hu i)
    rw [Measure.bind_apply (measurableSet_singleton j)
      (measurable_of_countable _).aemeasurable] at hsemi
    have hint : Integrable (fun k : ℕ ↦ (P u k).real {j}) (P t i) :=
      (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun k ↦ by
          let _ := hP.isProbabilityMeasure u hu k
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h_ofReal : (∫⁻ k : ℕ, P u k {j} ∂P t i).toReal = ∫ k : ℕ, (P u k).real {j} ∂P t i := by
      rw [← integral_toReal (measurable_of_countable _).aemeasurable
        (Eventually.of_forall fun k ↦ by
          let _ := hP.isProbabilityMeasure u hu k; exact (measure_ne_top (P u k) {j}).lt_top)]
      rfl
    rw [h_ofReal, integral_countable hint] at hsemi; exact hsemi.symm
  have h_fin : ∀ k : ℕ, mbpQProcessMeasure P u k {j} ≠ ⊤ := fun k ↦ by
    rw [mbpQProcessMeasure_singleton]; exact ENNReal.ofReal_ne_top
  have h_int_Q : (∫⁻ k : ℕ, mbpQProcessMeasure P u k {j} ∂mbpQProcessMeasure P t i).toReal =
      ∫ k : ℕ, (mbpQProcessMeasure P u k).real {j} ∂mbpQProcessMeasure P t i := by
    rw [← integral_toReal (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun k ↦ (h_fin k).lt_top)]; rfl
  have hint_Q : Integrable (fun k : ℕ ↦ (mbpQProcessMeasure P u k).real {j})
      (mbpQProcessMeasure P t i) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; cases k with
        | zero => rw [Measure.real, mbpQProcessMeasure_singleton]; simp
        | succ m =>
          let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit hu (by omega : 1 ≤ m + 1)
          exact measureReal_le_one)
  have h_rhs_ne_top : (∫⁻ k : ℕ, mbpQProcessMeasure P u k {j} ∂mbpQProcessMeasure P t i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (∫⁻ k : ℕ, mbpQProcessMeasure P u k {j} ∂mbpQProcessMeasure P t i)
        ≤ ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂mbpQProcessMeasure P t i := lintegral_mono fun k ↦ by
          cases k with
          | zero => rw [mbpQProcessMeasure_singleton]; simp
          | succ m =>
            let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit hu (by omega : 1 ≤ m + 1)
            exact prob_le_one
      _ = 1 := by simp
  rw [mbpQProcessMeasure_singleton, ← ENNReal.ofReal_toReal h_rhs_ne_top, h_int_Q,
    integral_countable hint_Q]
  congr 1; rw [← htsum_P, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [smul_eq_mul]
  cases k with
  | zero =>
    rw [mbpQProcessMeasure_apply_singleton P t hi 0, hP.branching u hu 0,
      Measure.convolutionPower_zero]
    by_cases hj : j = 0 <;> simp [hj, Measure.real, mbpQProcessMeasure_singleton]
  | succ m =>
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [mbpQProcessMeasure_apply_singleton P t hi (m + 1),
      mbpQProcessMeasure_apply_singleton P u (by omega : 1 ≤ m + 1) j]
    field_simp [hi_pos.ne', hm_pos.ne']

/-- Generating-function semigroup relation
$Q(t + \tau; s) = \frac{Q(t; s)}{F(t; s)} Q(\tau; F(t; s))$ for $t, \tau \ge 0$ and
$s \in (0, 1)$. -/
theorem IsMarkovBranchingSemigroup.mbpQProcessPGF_add
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : mbpQProcessPGF P (t + τ) s =
      (mbpQProcessPGF P t s / TauCeti.Probability.pgf id (P t 1) s) *
        mbpQProcessPGF P τ (TauCeti.Probability.pgf id (P t 1) s) := by
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  set w : ℝ := TauCeti.Probability.pgf id (P t 1) s
  have hR_pos := hP.mbpSurvivalPGF_pos ht ⟨hs.1.le, hs.2⟩
  have hR_le := hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1.le, hs.2.le⟩
  have hw_pos : 0 < w := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_le; linarith [hs.1]
  have hw_lt : w < 1 := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_pos; linarith
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw_lt⟩
  have hfs_ne : infinitesimalPGF a s ≠ 0 := (hP.infinitesimalPGF_pos hcrit ⟨hs.1.le, hs.2⟩).ne'
  have hfw_ne : infinitesimalPGF a w ≠ 0 := (hP.infinitesimalPGF_pos hcrit ⟨hw_pos.le, hw_lt⟩).ne'
  have hcomp : TauCeti.Probability.pgf id (P (t + τ) 1) s =
      TauCeti.Probability.pgf id (P τ 1) w := by
    rw [add_comm t τ]; exact hP.pgf_mbp_add hτ ht hs_abs.le
  rw [hP.mbpQProcessPGF_eq_mul_div hcrit (add_nonneg ht hτ) hs_abs,
    hP.mbpQProcessPGF_eq_mul_div hcrit ht hs_abs,
    hP.mbpQProcessPGF_eq_mul_div hcrit hτ hw_abs, hcomp]
  change s * infinitesimalPGF a (TauCeti.Probability.pgf id (P τ 1) w) / infinitesimalPGF a s =
    (s * infinitesimalPGF a w / infinitesimalPGF a s / w) *
      (w * infinitesimalPGF a (TauCeti.Probability.pgf id (P τ 1) w) / infinitesimalPGF a w)
  field_simp [hw_pos.ne', hfs_ne, hfw_ne]

/-- Conditioned-survival limit theorem (Yaglom/Athreya–Ney $Q$-process characterization):
$\lim_{u \to \infty} \mathbb{P}_i(X_t = j \mid X_{t+u} > 0) = \mathcal{Q}_{ij}(t)$ for all
$t \ge 0$, $i \ge 1$, and $j \in \mathbb{N}$. -/
theorem IsMarkovBranchingSemigroup.tendsto_mbp_cond_survival
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i)
    (j : ℕ) : Tendsto (fun u : ℝ ↦
        (P t i).real {j} * (1 - (P u j).real {0}) / (1 - (P (t + u) i).real {0}))
      atTop (𝓝 ((mbpQProcessMeasure P t i).real {j})) := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hP0_eq : ∀ v ≥ (0 : ℝ), ∀ k : ℕ, (P v k).real {0} = (1 - mbpSurvivalProb P v) ^ k := by
    intro v hv k; let _ := hP.isProbabilityMeasure v hv 1
    rw [← TauCeti.Probability.pgf_zero (P v k), hP.branching v hv k,
      pgf_convolutionPower_of_abs_le_one (P v 1) k (by simp), TauCeti.Probability.pgf_zero,
      mbpSurvivalProb_def, mbpSurvivalPGF_def, TauCeti.Probability.pgf_zero, sub_sub_cancel]
  rw [mbpQProcessMeasure_apply_singleton P t hi j]; cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_div, zero_mul]
    refine tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ ?_)
    dsimp only; rw [hP0_eq u hu 0, pow_zero, sub_self, mul_zero, zero_div]
  | succ m =>
    have hq_tend := hP.tendsto_mbpSurvivalProb_atTop hcrit; have hq_tu : ∀ u ≥ (0 : ℝ),
        mbpSurvivalProb P (t + u) = mbpSurvivalPGF P t (1 - mbpSurvivalProb P u) := by
      intro u hu; have hcomp := hP.pgf_mbp_add ht hu (r := 0) (by simp)
      rw [mbpSurvivalProb_def, mbpSurvivalPGF_def, hcomp, mbpSurvivalPGF_def,
        mbpSurvivalProb_def, mbpSurvivalPGF_def, TauCeti.Probability.pgf_zero, sub_sub_cancel]
    have h1q_tend : Tendsto (fun u : ℝ ↦ 1 - mbpSurvivalProb P u) atTop (𝓝[<] (1 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [sub_zero] using Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hq_tend,
         (eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ sub_lt_self 1 (hP.mbpSurvivalProb_pos hu)⟩
    have hratio_q : Tendsto (fun u : ℝ ↦ mbpSurvivalProb P (t + u) / mbpSurvivalProb P u)
        atTop (𝓝 1) :=
      ((hP.tendsto_mbpSurvivalPGF_div_one_sub hcrit ht).comp h1q_tend).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by
          dsimp only [Function.comp_apply]; rw [hq_tu u hu, sub_sub_cancel])
    have hratio_inv : Tendsto (fun u : ℝ ↦ mbpSurvivalProb P u / mbpSurvivalProb P (t + u))
        atTop (𝓝 1) := by
      simpa only [inv_one] using (hratio_q.inv₀ one_ne_zero).congr fun u ↦ inv_div _ _
    have hgeom_lim : ∀ (f : ℝ → ℝ) (k : ℕ), Tendsto f atTop (𝓝 1) →
        Tendsto (fun u : ℝ ↦ ∑ r ∈ Finset.range k, f u ^ r) atTop (𝓝 (k : ℝ)) := by
      intro f k hf; induction k with
      | zero => simp
      | succ k ih =>
        simp only [Finset.sum_range_succ, Nat.cast_succ]
        simpa only [one_pow] using ih.add (hf.pow k)
    have hgeom_num := hgeom_lim (fun u ↦ 1 - mbpSurvivalProb P u) (m + 1)
      (by simpa only [sub_zero] using Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hq_tend)
    have hq_tu_tend : Tendsto (fun u : ℝ ↦ mbpSurvivalProb P (t + u)) atTop (𝓝 0) :=
      hq_tend.comp (tendsto_atTop_add_const_left atTop t tendsto_id)
    have hgeom_den := hgeom_lim (fun u ↦ 1 - mbpSurvivalProb P (t + u)) i
      (by simpa only [sub_zero] using Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hq_tu_tend)
    have hprod : Tendsto (fun u : ℝ ↦
        (P t i).real {m + 1} *
          ((mbpSurvivalProb P u / mbpSurvivalProb P (t + u)) *
            ((∑ r ∈ Finset.range (m + 1), (1 - mbpSurvivalProb P u) ^ r) /
              (∑ r ∈ Finset.range i, (1 - mbpSurvivalProb P (t + u)) ^ r))))
        atTop (𝓝 ((P t i).real {m + 1} * (1 * (((m + 1 : ℕ) : ℝ) / (i : ℝ))))) :=
      tendsto_const_nhds.mul (hratio_inv.mul (hgeom_num.div hgeom_den hi_pos.ne'))
    have hlim_eq : (P t i).real {m + 1} * (1 * (((m + 1 : ℕ) : ℝ) / (i : ℝ))) =
        ((m + 1 : ℕ) : ℝ) / (i : ℝ) * (P t i).real {m + 1} := by ring
    rw [← hlim_eq]; refine hprod.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only; have htu_nn : 0 ≤ t + u := add_nonneg ht hu
    have hqtu_pos := hP.mbpSurvivalProb_pos htu_nn
    have hqtu_le := hP.mbpSurvivalProb_le_one (t + u)
    have hden_pos : 0 < 1 - (1 - mbpSurvivalProb P (t + u)) ^ i :=
      sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) (by omega))
    have hsum_den_pos : 0 < ∑ r ∈ Finset.range i, (1 - mbpSurvivalProb P (t + u)) ^ r := by
      have hsub := geom_sum_mul (1 - mbpSurvivalProb P (t + u)) i; nlinarith
    rw [hP0_eq u hu (m + 1), hP0_eq (t + u) htu_nn i]
    have hnum_fac : 1 - (1 - mbpSurvivalProb P u) ^ (m + 1) =
        mbpSurvivalProb P u * ∑ r ∈ Finset.range (m + 1), (1 - mbpSurvivalProb P u) ^ r := by
      have hsub := geom_sum_mul (1 - mbpSurvivalProb P u) (m + 1); linarith
    have hden_fac : 1 - (1 - mbpSurvivalProb P (t + u)) ^ i =
        mbpSurvivalProb P (t + u) *
          ∑ r ∈ Finset.range i, (1 - mbpSurvivalProb P (t + u)) ^ r := by
      have hsub := geom_sum_mul (1 - mbpSurvivalProb P (t + u)) i; linarith
    rw [hnum_fac, hden_fac]; field_simp [hqtu_pos.ne', hsum_den_pos.ne']

end QProcess

/-! ### 3. Invariant measures for the Markov Q-process and critical branching semigroup -/

section InvariantMeasures

/-- Recursive series coefficients $(v_n)_{n \in \mathbb{N}}$ of
$(a_0 - \sum_{k=1}^\infty c_k s^k)^{-1}$, with $v_0 = a_0^{-1}$ and
$v_{n+1} = a_0^{-1} \sum_{k=0}^n c_{k+1} v_{n-k}$. -/
def mqpSeriesCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => (a 0)⁻¹
  | n + 1 =>
      (a 0)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)
termination_by n => n

/-- Value of `ProbabilityTheory.mqpSeriesCoeff` at `0`. -/
@[simp, grind =]
theorem mqpSeriesCoeff_zero (a : ℕ → ℝ) : mqpSeriesCoeff a 0 = (a 0)⁻¹ := by simp [mqpSeriesCoeff]

/-- Recursive relation for `ProbabilityTheory.mqpSeriesCoeff` at `n + 1`. -/
theorem mqpSeriesCoeff_succ (a : ℕ → ℝ) (n : ℕ) : mqpSeriesCoeff a (n + 1) =
      (a 0)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k) := by
  simp [mqpSeriesCoeff]

/-- Invariant measure weights $(\pi_j)_{j \in \mathbb{N}}$ of the critical Markov $Q$-process,
defined by $\pi_0 = 0$ and $\pi_{n+1} = \sum_{m=0}^n v_m$. -/
def mqpInvariantCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∑ m ∈ Finset.range (n + 1), mqpSeriesCoeff a m

/-- Definitional unfolding of `ProbabilityTheory.mqpInvariantCoeff`. -/
theorem mqpInvariantCoeff_def (a : ℕ → ℝ) : mqpInvariantCoeff a = fun j ↦ match j with
      | 0 => 0
      | n + 1 => ∑ m ∈ Finset.range (n + 1), mqpSeriesCoeff a m := by
  funext j; cases j <;> simp [mqpInvariantCoeff]

/-- Zero weight $\pi_0 = 0$ of the Markov $Q$-process invariant measure at state `0`. -/
@[simp, grind =]
theorem mqpInvariantCoeff_zero (a : ℕ → ℝ) : mqpInvariantCoeff a 0 = 0 := by
  simp [mqpInvariantCoeff]

/-- Partial-sum representation $\pi_{n+1} = \sum_{m=0}^n v_m$ for `1 ≤ j = n + 1`. -/
theorem mqpInvariantCoeff_succ (a : ℕ → ℝ) (n : ℕ) :
    mqpInvariantCoeff a (n + 1) = ∑ m ∈ Finset.range (n + 1), mqpSeriesCoeff a m := by
  simp [mqpInvariantCoeff]

/-- Invariant measure weights $(\mu_j)_{j \in \mathbb{N}}$ of the critical branching process,
given by $\mu_j = \pi_j / j$ for $j \ge 1$ and $\mu_0 = 0$. -/
def mbpInvariantCoeff (a : ℕ → ℝ) (j : ℕ) : ℝ := mqpInvariantCoeff a j / (j : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.mbpInvariantCoeff`. -/
theorem mbpInvariantCoeff_def (a : ℕ → ℝ) (j : ℕ) :
    mbpInvariantCoeff a j = mqpInvariantCoeff a j / (j : ℝ) := by simp [mbpInvariantCoeff]

/-- Zero weight $\mu_0 = 0$ of the critical branching process invariant measure at state `0`. -/
@[simp, grind =]
theorem mbpInvariantCoeff_zero (a : ℕ → ℝ) : mbpInvariantCoeff a 0 = 0 := by
  simp [mbpInvariantCoeff_def]

private lemma mqpSeriesCoeff_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (n : ℕ) : 0 ≤ mqpSeriesCoeff a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [mqpSeriesCoeff_zero]; exact inv_nonneg.mpr hP.a_zero_pos.le
    | succ m =>
      rw [mqpSeriesCoeff_succ]
      refine mul_nonneg (inv_nonneg.mpr hP.a_zero_pos.le) (Finset.sum_nonneg fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk
      exact mul_nonneg (hP.tailSumCoeff_nonneg (by omega)) (ih (m - k) (by omega))

/-- Nonnegativity $\pi_j \ge 0$ of the Markov $Q$-process invariant measure weights. -/
theorem IsMarkovBranchingSemigroup.mqpInvariantCoeff_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (j : ℕ) : 0 ≤ mqpInvariantCoeff a j := by
  cases j with
  | zero => simp
  | succ n =>
    rw [mqpInvariantCoeff_succ]; exact Finset.sum_nonneg fun m _ ↦ mqpSeriesCoeff_nonneg hP m

/-- Nonnegativity $\mu_j \ge 0$ of the critical branching process invariant measure weights. -/
theorem IsMarkovBranchingSemigroup.mbpInvariantCoeff_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (j : ℕ) : 0 ≤ mbpInvariantCoeff a j :=
  div_nonneg (hP.mqpInvariantCoeff_nonneg j) (Nat.cast_nonneg j)

private lemma mqpInvariantCoeff_succ_sub (a : ℕ → ℝ) (n : ℕ) :
    mqpInvariantCoeff a (n + 1) - mqpInvariantCoeff a n = mqpSeriesCoeff a n := by
  cases n with
  | zero => simp [mqpInvariantCoeff_succ]
  | succ m => rw [mqpInvariantCoeff_succ, mqpInvariantCoeff_succ, Finset.sum_range_succ]; ring

private lemma summable_mqpSeriesCoeff_mul_pow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : |s| < 1) : Summable (fun n : ℕ ↦ mqpSeriesCoeff a n * s ^ n) := by
  set r : ℝ := |s|; have hr_nn : 0 ≤ r := abs_nonneg s
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hs.le⟩
  set θ : ℝ := (a 0)⁻¹ * ∑' k : ℕ, tailSumCoeff a (k + 1) * r ^ (k + 1)
  have hθ_nn : 0 ≤ θ := mul_nonneg (inv_nonneg.mpr hP.a_zero_pos.le)
    (tsum_nonneg fun k ↦ mul_nonneg (hP.tailSumCoeff_nonneg (by omega)) (pow_nonneg hr_nn _))
  have hθ_lt : θ < 1 := by
    have hsum_le : ∑' k : ℕ, tailSumCoeff a (k + 1) * r ^ (k + 1) ≤ a 0 * r :=
      (Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hr_nn hs.le (by omega)) (hP.tailSumCoeff_nonneg (by omega)))
        (summable_tailSumCoeff_mul_pow hP hcrit hr_abs)
        ((hP.summable_tailSumCoeff_succ hcrit).mul_right r)).trans_eq
        (by rw [tsum_mul_right, hP.tsum_tailSumCoeff_succ hcrit])
    have hθ_le : θ ≤ (a 0)⁻¹ * (a 0 * r) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hP.a_zero_pos.le)
    have hcancel : (a 0)⁻¹ * (a 0 * r) = r := by field_simp [hP.a_zero_pos.ne']
    linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  set C : ℝ := (a 0)⁻¹ / (1 - θ)
  have hbound : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), mqpSeriesCoeff a n * r ^ n) ≤ C := by
    intro N; induction N with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, mqpSeriesCoeff_zero,
        le_div_iff₀ h1θ_pos]; nlinarith [inv_pos.mpr hP.a_zero_pos]
    | succ N ih =>
      rw [Finset.sum_range_succ', pow_zero, mul_one, mqpSeriesCoeff_zero]
      let f : ℕ → ℕ → ℝ := fun m k ↦
        if k ≤ m then
          ((a 0)⁻¹ * (tailSumCoeff a (k + 1) * r ^ (k + 1))) *
            (mqpSeriesCoeff a (m - k) * r ^ (m - k))
        else 0; have hexp : ∀ m ∈ Finset.range (N + 1),
          mqpSeriesCoeff a (m + 1) * r ^ (m + 1) = ∑ k ∈ Finset.range (N + 1), f m k := by
        intro m hm; rw [Finset.mem_range] at hm
        rw [mqpSeriesCoeff_succ, mul_assoc, mul_comm _ (r ^ (m + 1)), ← mul_assoc, Finset.mul_sum,
          ← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N + 1))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk; dsimp only [f]; rw [ite_eq_left_iff.mpr (by omega)]
          have hpow : r ^ (m + 1) = r ^ (k + 1) * r ^ (m - k) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; ring
        · intro k _ hnot; rw [Finset.mem_range] at hnot
          dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega)]
      have hinner : ∀ k ∈ Finset.range (N + 1),
          (∑ m ∈ Finset.range (N + 1), f m k) ≤
            ((a 0)⁻¹ * (tailSumCoeff a (k + 1) * r ^ (k + 1))) *
              ∑ j ∈ Finset.range (N + 1), mqpSeriesCoeff a j * r ^ j := by
        intro k hk; rw [Finset.mem_range] at hk
        dsimp only [f]; rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (inv_nonneg.mpr hP.a_zero_pos.le)
            (mul_nonneg (hP.tailSumCoeff_nonneg (by omega)) (pow_nonneg hr_nn _)))
        let S := (Finset.range (N + 1)).filter (fun m : ℕ ↦ k ≤ m)
        have hinj : Set.InjOn (fun m : ℕ ↦ m - k) ↑S := by
          intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq
          simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm₁ hm₂
          have h1 := hm₁.2; have h2 := hm₂.2; omega
        have hsub_img : S.image (fun m : ℕ ↦ m - k) ⊆ Finset.range (N + 1) := by
          intro j hj; rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_range] at hm
          exact Finset.mem_range.mpr (by omega)
        have hsum_img : ∑ j ∈ S.image (fun m : ℕ ↦ m - k), mqpSeriesCoeff a j * r ^ j =
            ∑ m ∈ S, mqpSeriesCoeff a (m - k) * r ^ (m - k) := Finset.sum_image hinj
        rw [← hsum_img]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun j _ _ ↦
          mul_nonneg (mqpSeriesCoeff_nonneg hP j) (pow_nonneg hr_nn j)
      have hstep : (∑ m ∈ Finset.range (N + 1), mqpSeriesCoeff a (m + 1) * r ^ (m + 1)) ≤
          θ * ∑ j ∈ Finset.range (N + 1), mqpSeriesCoeff a j * r ^ j := by
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine (Finset.sum_le_sum hinner).trans ?_; rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((summable_tailSumCoeff_mul_pow hP hcrit hr_abs).sum_le_tsum
            (Finset.range (N + 1)) fun k _ ↦
              mul_nonneg (hP.tailSumCoeff_nonneg (by omega)) (pow_nonneg hr_nn _))
          (inv_nonneg.mpr hP.a_zero_pos.le))
          (Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mqpSeriesCoeff_nonneg hP j) (pow_nonneg hr_nn j))
      have hC_eq : θ * C + (a 0)⁻¹ = C := by dsimp only [C]; field_simp [h1θ_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left ih hθ_nn]
  have hsum_r : Summable (fun n : ℕ ↦ mqpSeriesCoeff a n * r ^ n) :=
    summable_of_sum_range_le
      (fun n ↦ mul_nonneg (mqpSeriesCoeff_nonneg hP n) (pow_nonneg hr_nn n))
      fun N ↦ (hbound N).trans' (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ N)) fun n _ _ ↦
          mul_nonneg (mqpSeriesCoeff_nonneg hP n) (pow_nonneg hr_nn n))
  refine Summable.of_norm (hsum_r.congr fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mqpSeriesCoeff_nonneg hP n), abs_pow]

private lemma tsum_mqpSeriesCoeff_mul_pow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : |s| < 1) :
    ∑' n : ℕ, mqpSeriesCoeff a n * s ^ n = (1 - s) / infinitesimalPGF a s := by
  let b : ℕ → ℝ := fun k ↦ match k with
    | 0 => a 0
    | m + 1 => -tailSumCoeff a (m + 1)
  have hb_sum : Summable (fun k : ℕ ↦ b k * s ^ k) :=
    (summable_nat_add_iff 1).mp <| by
      simpa only [b, neg_mul] using (summable_tailSumCoeff_mul_pow hP hcrit hs.le).neg
  have hb_tsum : ∑' k : ℕ, b k * s ^ k = tailRemainderPGF a s := by
    rw [hb_sum.tsum_eq_zero_add]
    simp only [b, pow_zero, mul_one, neg_mul, tsum_neg, tailRemainderPGF, sub_eq_add_neg]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_mqpSeriesCoeff_mul_pow hP hcrit hs).norm hb_sum.norm
  have hanti : (∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal m,
      (mqpSeriesCoeff a kl.1 * s ^ kl.1) * (b kl.2 * s ^ kl.2)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [b, hP.a_zero_pos.ne']
    · intro m hm; cases m with
      | zero => exact absurd rfl hm
      | succ n =>
        let g : ℕ → ℝ := fun x ↦ mqpSeriesCoeff a x * s ^ x * (b (n + 1 - x) * s ^ (n + 1 - x))
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ g (n + 1), ← Finset.sum_range_reflect g (n + 1)]
        have ha0 : a 0 ≠ 0 := hP.a_zero_pos.ne'
        have h1 : g (n + 1) = ∑ k ∈ Finset.range (n + 1),
            mqpSeriesCoeff a (n - k) * s ^ (n - k) * (tailSumCoeff a (k + 1) * s ^ (k + 1)) := by
          dsimp only [g, b]; rw [Nat.sub_self, pow_zero, mul_one, mqpSeriesCoeff_succ]
          have hcancel : (a 0)⁻¹ *
              (∑ k ∈ Finset.range (n + 1), tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)) *
              s ^ (n + 1) * a 0 =
              (∑ k ∈ Finset.range (n + 1), tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)) *
              s ^ (n + 1) := by
            have hinv : (a 0)⁻¹ * a 0 = 1 := inv_mul_cancel₀ ha0
            calc (a 0)⁻¹ *
                  (∑ k ∈ Finset.range (n + 1),
                    tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)) *
                  s ^ (n + 1) * a 0
                = ((a 0)⁻¹ * a 0) *
                    ((∑ k ∈ Finset.range (n + 1),
                      tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)) * s ^ (n + 1)) := by ring
              _ = (∑ k ∈ Finset.range (n + 1),
                    tailSumCoeff a (k + 1) * mqpSeriesCoeff a (n - k)) * s ^ (n + 1) := by
                  rw [hinv, one_mul]
          rw [hcancel, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hpow : s ^ (n + 1) = s ^ (n - k) * s ^ (k + 1) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; ring
        have h2 : (∑ k ∈ Finset.range (n + 1), g (n + 1 - 1 - k)) = -∑ k ∈ Finset.range (n + 1),
            mqpSeriesCoeff a (n - k) * s ^ (n - k) * (tailSumCoeff a (k + 1) * s ^ (k + 1)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk; have hk1 : n + 1 - (n + 1 - 1 - k) = k + 1 := by omega
          have hk0 : n + 1 - 1 - k = n - k := by omega
          dsimp only [g]; rw [hk1, hk0]; dsimp only [b]; ring
        rw [h2, h1, neg_add_cancel]
  rw [hb_tsum, hanti] at hprod; have hf_ne : infinitesimalPGF a s ≠ 0 := by
    have hC := hP.infinitesimalCPGF_ne_zero hcrit (z := (s : ℂ))
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs)
    rw [hP.infinitesimalCPGF_ofReal hs.le] at hC; exact fun h0 ↦ hC (by simp [h0])
  rw [eq_div_iff hf_ne, infinitesimalPGF_eq_one_sub_mul_tailRemainder hP hcrit hs.le]
  calc (∑' n : ℕ, mqpSeriesCoeff a n * s ^ n) * ((1 - s) * tailRemainderPGF a s)
      = ((∑' n : ℕ, mqpSeriesCoeff a n * s ^ n) * tailRemainderPGF a s) * (1 - s) := by ring
    _ = 1 * (1 - s) := by rw [hprod]
    _ = 1 - s := one_mul _

/-- Summability of `j ↦ mqpInvariantCoeff a j * s ^ j` on `(-1, 1)` under critical finite
mean. -/
theorem IsMarkovBranchingSemigroup.summable_mqpInvariantCoeff_mul_pow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {s : ℝ} (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ mqpInvariantCoeff a j * s ^ j) := by
  set r : ℝ := |s|; have hr_nn : 0 ≤ r := abs_nonneg s; set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp only [ρ]; linarith
  have hv_sum := summable_mqpSeriesCoeff_mul_pow hP hcrit (abs_lt.mpr ⟨by linarith, hρ_lt⟩)
  set C : ℝ := ∑' m : ℕ, mqpSeriesCoeff a m * ρ ^ m; have hC_nn : 0 ≤ C := tsum_nonneg fun m ↦
    mul_nonneg (mqpSeriesCoeff_nonneg hP m) (pow_nonneg hρ_pos.le m)
  have hv_le : ∀ m : ℕ, mqpSeriesCoeff a m ≤ C * ρ⁻¹ ^ m := fun m ↦ by
    have hm_le := hv_sum.le_tsum m fun k _ ↦
      mul_nonneg (mqpSeriesCoeff_nonneg hP k) (pow_nonneg hρ_pos.le k)
    have hρ_mul : mqpSeriesCoeff a m = (mqpSeriesCoeff a m * ρ ^ m) * ρ⁻¹ ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]
    rw [hρ_mul]; exact mul_le_mul_of_nonneg_right hm_le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m)
  have hρinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ_lt
  have hgeom : Summable (fun j : ℕ ↦ (C / (ρ⁻¹ - 1)) * (r / ρ) ^ j) :=
    (summable_geometric_of_lt_one (div_nonneg hr_nn hρ_pos.le)
      ((div_lt_one hρ_pos).mpr hr_lt_ρ)).mul_left _
  refine Summable.of_norm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.mqpInvariantCoeff_nonneg j), abs_pow]
  cases j with
  | zero =>
    simp only [mqpInvariantCoeff_zero, pow_zero, mul_one]; exact div_nonneg hC_nn (by linarith)
  | succ n =>
    rw [mqpInvariantCoeff_succ]
    have hsum_le : (∑ m ∈ Finset.range (n + 1), mqpSeriesCoeff a m) ≤
        C * ∑ m ∈ Finset.range (n + 1), ρ⁻¹ ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hv_le m
    have hgeom_part : (∑ m ∈ Finset.range (n + 1), ρ⁻¹ ^ m) ≤ ρ⁻¹ ^ (n + 1) / (ρ⁻¹ - 1) := by
      have hsub := geom_sum_mul ρ⁻¹ (n + 1); rw [le_div_iff₀ (sub_pos.mpr hρinv_gt)]; linarith
    calc (∑ m ∈ Finset.range (n + 1), mqpSeriesCoeff a m) * r ^ (n + 1)
        ≤ (C * (ρ⁻¹ ^ (n + 1) / (ρ⁻¹ - 1))) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_part hC_nn))
            (pow_nonneg hr_nn _)
      _ = (C / (ρ⁻¹ - 1)) * (r / ρ) ^ (n + 1) := by rw [div_pow, inv_pow]; ring

/-- Generating function $\sum_{j=0}^\infty \pi_j s^j = s / f(s)$ on `(-1, 1)`. -/
theorem IsMarkovBranchingSemigroup.tsum_mqpInvariantCoeff_mul_pow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {s : ℝ} (hs : |s| < 1) :
    ∑' j : ℕ, mqpInvariantCoeff a j * s ^ j = s / infinitesimalPGF a s := by
  have hsum := hP.summable_mqpInvariantCoeff_mul_pow hcrit hs
  have hshift : Summable (fun n : ℕ ↦ mqpInvariantCoeff a n * s ^ (n + 1)) :=
    (hsum.mul_right s).congr fun n ↦ by ring
  have hdiff_eq : (1 - s) * (∑' j : ℕ, mqpInvariantCoeff a j * s ^ j) =
      s * (∑' n : ℕ, mqpSeriesCoeff a n * s ^ n) := by
    have hmul : s * (∑' j : ℕ, mqpInvariantCoeff a j * s ^ j) =
        ∑' n : ℕ, mqpInvariantCoeff a n * s ^ (n + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    have h1 : (1 - s) * (∑' j : ℕ, mqpInvariantCoeff a j * s ^ j) =
        (∑' j : ℕ, mqpInvariantCoeff a j * s ^ j) -
          ∑' n : ℕ, mqpInvariantCoeff a n * s ^ (n + 1) := by linarith
    rw [h1, hsum.tsum_eq_zero_add, mqpInvariantCoeff_zero, zero_mul, zero_add,
      ← ((summable_nat_add_iff 1).mpr hsum).tsum_sub hshift, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; have hsub := mqpInvariantCoeff_succ_sub a n
    calc mqpInvariantCoeff a (n + 1) * s ^ (n + 1) - mqpInvariantCoeff a n * s ^ (n + 1)
        = (mqpInvariantCoeff a (n + 1) - mqpInvariantCoeff a n) * s ^ (n + 1) := by ring
      _ = s * (mqpSeriesCoeff a n * s ^ n) := by rw [hsub, pow_succ']; ring
  have hs1 : 1 - s ≠ 0 := by linarith [(abs_lt.mp hs).2]
  rw [tsum_mqpSeriesCoeff_mul_pow hP hcrit hs] at hdiff_eq
  calc ∑' j : ℕ, mqpInvariantCoeff a j * s ^ j
      = ((1 - s) * ∑' j : ℕ, mqpInvariantCoeff a j * s ^ j) / (1 - s) :=
        (mul_div_cancel_left₀ _ hs1).symm
    _ = ((1 - s) * (s / infinitesimalPGF a s)) / (1 - s) := by rw [hdiff_eq]; ring
    _ = s / infinitesimalPGF a s := mul_div_cancel_left₀ _ hs1

/-- Summability of `j ↦ mbpInvariantCoeff a j * s ^ j` on `(-1, 1)` under critical finite
mean. -/
theorem IsMarkovBranchingSemigroup.summable_mbpInvariantCoeff_mul_pow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {s : ℝ} (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ mbpInvariantCoeff a j * s ^ j) := by
  refine Summable.of_norm ((hP.summable_mqpInvariantCoeff_mul_pow hcrit hs).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (hP.mbpInvariantCoeff_nonneg j), abs_of_nonneg (hP.mqpInvariantCoeff_nonneg j)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); cases j with
  | zero => simp
  | succ n =>
    rw [mbpInvariantCoeff_def]; exact div_le_self (hP.mqpInvariantCoeff_nonneg (n + 1))
      (by exact_mod_cast (by omega : 1 ≤ n + 1))

private lemma hasFPowerSeriesOnBall_mbpInvariant {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    HasFPowerSeriesOnBall (fun s : ℝ ↦ ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j)
      (FormalMultilinearSeries.ofScalars ℝ (mbpInvariantCoeff a)) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℝ (mbpInvariantCoeff a)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    have hr_abs : |(r : ℝ)| < 1 := by rw [abs_of_nonneg r.coe_nonneg]; exact hr_lt
    exact p.le_radius_of_summable_norm
      ((hP.summable_mbpInvariantCoeff_mul_pow hcrit hr_abs).congr fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm,
          Real.norm_of_nonneg (hP.mbpInvariantCoeff_nonneg n)])
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩; have hy_lt : |y| < 1 := by
    rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs] at hy
    exact hy
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    (hP.summable_mbpInvariantCoeff_mul_pow hcrit hy_lt).hasSum

/-- Generating function $\sum_{j=0}^\infty \mu_j s^j = \int_0^s f(u)^{-1}\,du$ on `(-1, 1)`. -/
theorem IsMarkovBranchingSemigroup.tsum_mbpInvariantCoeff_mul_pow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {s : ℝ} (hs : |s| < 1) :
    ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j = ∫ u in (0 : ℝ)..s, (infinitesimalPGF a u)⁻¹ := by
  set Φ : ℝ → ℝ := fun u ↦ ∑' j : ℕ, mbpInvariantCoeff a j * u ^ j
  have hfps := hasFPowerSeriesOnBall_mbpInvariant hP hcrit
  have hderiv_Φ : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt Φ (infinitesimalPGF a u)⁻¹ u := by
    intro u hu; have hu_abs : |u| < 1 := abs_lt.mpr hu; have hu_e : ‖u‖ₑ < 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]; exact hu_abs
    have hdiff : DifferentiableAt ℝ Φ u :=
      (hfps.analyticOnNhd.differentiableOn).differentiableAt
        (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hu_e))
    have hd1 := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hu_e 1
    simp only [iteratedDeriv_one, Nat.descFactorial_one] at hd1
    have hd_val : deriv Φ u = ∑' j : ℕ, (j : ℝ) * mbpInvariantCoeff a j * u ^ (j - 1) :=
      hd1 ▸ rfl; have h_eq : deriv Φ u = (infinitesimalPGF a u)⁻¹ := by
      by_cases hu0 : u = 0
      · subst hu0; rw [hd_val, tsum_eq_single 1]
        · simp [mbpInvariantCoeff_def, mqpInvariantCoeff_succ, infinitesimalPGF_zero]
        · intro j hj; cases j with
          | zero => simp
          | succ m => simp [zero_pow (by omega : m ≠ 0)]
      · have hmul : u * deriv Φ u = u * (infinitesimalPGF a u)⁻¹ := by
          rw [hd_val, ← tsum_mul_left, ← div_eq_mul_inv,
            ← hP.tsum_mqpInvariantCoeff_mul_pow hcrit hu_abs]; refine tsum_congr fun j ↦ ?_
          cases j with
          | zero => simp
          | succ m =>
            have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mbpInvariantCoeff_def]; simp only [Nat.succ_sub_one, pow_succ']
            field_simp [hm_ne]
        exact mul_left_cancel₀ hu0 hmul
    exact h_eq ▸ hdiff.hasDerivAt
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ (infinitesimalPGF a u)⁻¹) (Set.Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.inv₀ ?_ fun u hu ↦ ?_
    · have hna : Summable (fun j : ℕ ↦ ‖a j‖ * (1 : ℝ) ^ j) := by
        simpa only [one_pow, mul_one] using hP.summable_norm_a
      exact (continuousOn_tsum_pow_Icc hna).mono Ioo_subset_Icc_self
    · have hu_abs : |u| < 1 := abs_lt.mpr hu
      have hC := hP.infinitesimalCPGF_ne_zero hcrit (z := (u : ℂ))
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu_abs)
      rw [hP.infinitesimalCPGF_ofReal hu_abs.le] at hC; exact fun h0 ↦ hC (by simp [h0])
  have huicc_sub : Set.uIcc (0 : ℝ) s ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro u hu; have hs_lt := abs_lt.mp hs
    rcases Set.mem_uIcc.mp hu with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hderiv_Φ u (huicc_sub hu)) ((hcont_inv.mono huicc_sub).intervalIntegrable)
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]; rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [hj]
  rw [hftc, hΦ0, sub_zero]

private lemma abs_pgf_mbp_one_lt_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| < 1) :
    |TauCeti.Probability.pgf id (P t 1) s| < 1 := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hP_sum : Summable (fun j : ℕ ↦ (P t 1).real {j}) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P t 1) (1 : ℝ))
  have hP_tsum : ∑' j : ℕ, (P t 1).real {j} = 1 := by simpa [TauCeti.Probability.pgf_one] using
      (TauCeti.Probability.hasSum_pgf (P t 1) (t := 1) (by simp)).tsum_eq
  rw [TauCeti.Probability.pgf_eq_tsum (P t 1) hs.le, ← Real.norm_eq_abs]
  have hsum_s := (TauCeti.Probability.hasSum_pgf (P t 1) hs.le).summable
  have h1s : 0 < 1 - |s| := sub_pos.mpr hs; have hq_pos : 0 < 1 - (P t 1).real {0} := by
    simpa only [mbpSurvivalProb_def, mbpSurvivalPGF_def, TauCeti.Probability.pgf_zero] using
      hP.mbpSurvivalProb_pos ht
  let d : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (P t 1).real {j} * (1 - |s|)
  have hd_sum : Summable d :=
    (hP_sum.mul_right (1 - |s|)).of_nonneg_of_le
      (fun j ↦ by dsimp only [d]; split_ifs <;> [exact le_rfl; positivity])
      (fun j ↦ by dsimp only [d]; split_ifs <;> [positivity; exact le_rfl])
  have hd_tsum : ∑' j : ℕ, d j = (1 - (P t 1).real {0}) * (1 - |s|) := by
    rw [hd_sum.tsum_eq_zero_add]
    have hP_tail : ∑' m : ℕ, (P t 1).real {m + 1} = 1 - (P t 1).real {0} := by
      have h0 := hP_sum.tsum_eq_zero_add; linarith
    simp only [d, ↓reduceIte, zero_add, Nat.succ_ne_zero, tsum_mul_right, hP_tail]
  have hbound : ∑' j : ℕ, ‖(P t 1).real {j} * s ^ j‖ ≤
      1 - (1 - (P t 1).real {0}) * (1 - |s|) := by
    have hterm : ∀ j : ℕ, ‖(P t 1).real {j} * s ^ j‖ ≤ (P t 1).real {j} - d j := by
      intro j; dsimp only [d]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow]; cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hpow : |s| ^ (m + 1) ≤ |s| := pow_le_of_le_one (abs_nonneg s) hs.le (by omega)
        nlinarith [measureReal_nonneg (μ := P t 1) (s := ({m + 1} : Set ℕ))]
    exact (Summable.tsum_le_tsum hterm hsum_s.norm (hP_sum.sub hd_sum)).trans_eq
      (by rw [hP_sum.tsum_sub hd_sum, hP_tsum, hd_tsum])
  calc ‖∑' j : ℕ, (P t 1).real {j} * s ^ j‖
      ≤ ∑' j : ℕ, ‖(P t 1).real {j} * s ^ j‖ := norm_tsum_le_tsum_norm hsum_s.norm
    _ ≤ 1 - (1 - (P t 1).real {0}) * (1 - |s|) := hbound
    _ < 1 := by nlinarith

private lemma summable_prod_mqpInvariantCoeff_mul_qProcess {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun p : ℕ × ℕ ↦
      mqpInvariantCoeff a p.1 * (mbpQProcessMeasure P t p.1).real {p.2} * r ^ p.2) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (mul_nonneg (hP.mqpInvariantCoeff_nonneg p.1) measureReal_nonneg) (pow_nonneg hr0 _))]
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i with
    | zero => simp [summable_zero]
    | succ m =>
      let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht (by omega : 1 ≤ m + 1)
      exact ((TauCeti.Probability.hasSum_pgf (mbpQProcessMeasure P t (m + 1)) hr_abs.le).summable
        |>.mul_left (mqpInvariantCoeff a (m + 1))).congr fun k ↦ by ring
  · set w : ℝ := TauCeti.Probability.pgf id (P t 1) r
    have hw_abs : |w| < 1 := abs_pgf_mbp_one_lt_one hP ht hr_abs
    have hpi_shift : Summable (fun m : ℕ ↦ mqpInvariantCoeff a (m + 1) * w ^ m) := by
      have hs1 :=
        (summable_nat_add_iff 1).mpr (hP.summable_mqpInvariantCoeff_mul_pow hcrit hw_abs)
      by_cases hw0 : w = 0
      · rw [hw0]; refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
        simp only [Finset.mem_singleton] at hm; simp [hm]
      · exact (hs1.div_const w).congr fun m ↦ by
          rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hw0]
    have hrow : ∀ i : ℕ, (∑' k : ℕ,
        mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {k} * r ^ k) =
        if i = 0 then 0 else mqpInvariantCoeff a i * (w ^ (i - 1) * mbpQProcessPGF P t r) := by
      intro i; cases i with
      | zero => simp
      | succ m =>
        let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht (by omega : 1 ≤ m + 1)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]; have hmul : (∑' k : ℕ,
            mqpInvariantCoeff a (m + 1) * (mbpQProcessMeasure P t (m + 1)).real {k} * r ^ k) =
            mqpInvariantCoeff a (m + 1) *
              ∑' k : ℕ, (mbpQProcessMeasure P t (m + 1)).real {k} * r ^ k := by
          rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
        rw [hmul, ← TauCeti.Probability.pgf_eq_tsum (mbpQProcessMeasure P t (m + 1)) hr_abs.le,
          hP.pgf_mbpQProcessMeasure hcrit ht (by omega : 1 ≤ m + 1) hr_abs.le]
        simp only [Nat.succ_sub_one]; rfl
    refine ((summable_nat_add_iff 1).mp ?_).congr fun i ↦ (hrow i).symm
    simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, ← mul_assoc] using
      hpi_shift.mul_right (mbpQProcessPGF P t r)

private lemma summable_prod_mqpInvariantCoeff_mul_qProcess_swap {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun p : ℕ × ℕ ↦
      mqpInvariantCoeff a p.2 * (mbpQProcessMeasure P t p.2).real {p.1} * r ^ p.1) :=
  (summable_prod_mqpInvariantCoeff_mul_qProcess hP hcrit ht hr0 hr1).comp_injective
    (Equiv.prodComm ℕ ℕ).injective

private def mqpRowSum (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {k}

private lemma mqpRowSum_apply (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    mqpRowSum P a t k = ∑' i : ℕ, mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {k} :=
  rfl

private lemma eq_of_tsum_pow_eq_on_Ioo {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k) (hβ_nn : ∀ k, 0 ≤ β k)
    (hα_sum : ∀ {s : ℝ}, |s| < 1 → Summable (fun k : ℕ ↦ α k * s ^ k))
    (hβ_sum : ∀ {s : ℝ}, |s| < 1 → Summable (fun k : ℕ ↦ β k * s ^ k))
    (heq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (∑' k : ℕ, α k * s ^ k) = ∑' k : ℕ, β k * s ^ k)
    (n : ℕ) : α n = β n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hpow_ne : (1 / 2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hbound : Summable (fun m : ℕ ↦ |α (n + m) - β (n + m)| * (1 / 2 : ℝ) ^ m) := by
      have h1' : Summable (fun m : ℕ ↦ α (n + m) * (1 / 2 : ℝ) ^ m) :=
        (((summable_nat_add_iff n).mpr (hα_sum hhalf)).div_const ((1 / 2 : ℝ) ^ n)).congr
          fun m ↦ by rw [add_comm m n, pow_add]; field_simp [hpow_ne]
      have h2' : Summable (fun m : ℕ ↦ β (n + m) * (1 / 2 : ℝ) ^ m) :=
        (((summable_nat_add_iff n).mpr (hβ_sum hhalf)).div_const ((1 / 2 : ℝ) ^ n)).congr
          fun m ↦ by rw [add_comm m n, pow_add]; field_simp [hpow_ne]
      refine (h1'.add h2').of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have habs_le : |α (n + m) - β (n + m)| ≤ α (n + m) + β (n + m) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hα_nn _), abs_of_nonneg (hβ_nn _)])
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    have hunif : TendstoUniformlyOn
        (fun (F : Finset ℕ) (s : ℝ) ↦ ∑ m ∈ F, (α (n + m) - β (n + m)) * s ^ m)
        (fun s : ℝ ↦ ∑' m : ℕ, (α (n + m) - β (n + m)) * s ^ m)
        atTop (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine tendstoUniformlyOn_tsum hbound fun m s hs ↦ ?_
      have hs_le : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le m) (abs_nonneg _)
    have hcont := hunif.continuousOn ((Eventually.of_forall fun F : Finset ℕ ↦
      continuousOn_finsetSum F fun m _ ↦ continuousOn_const.mul (continuousOn_pow m))
      |>.frequently)
    have hdiff_tail : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∑' m : ℕ, (α (n + m) - β (n + m)) * s ^ m) = 0 := by
      intro s hs; have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
      have h_tot : (∑' m : ℕ, (α (n + m) - β (n + m)) * s ^ m) * s ^ n =
          (∑' k : ℕ, α k * s ^ k) - ∑' k : ℕ, β k * s ^ k := by
        rw [← tsum_mul_right, ← (hα_sum hs_abs).tsum_sub (hβ_sum hs_abs)]
        have hsp := ((hα_sum hs_abs).sub (hβ_sum hs_abs)).sum_add_tsum_nat_add n
        have hpref : (∑ k ∈ Finset.range n, (α k * s ^ k - β k * s ^ k)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_range] at hk; rw [ih k hk, sub_self]
        rw [hpref, zero_add] at hsp; rw [← hsp]
        refine tsum_congr fun m ↦ ?_; rw [add_comm m n, pow_add]; ring
      rw [heq s hs, sub_self] at h_tot
      exact (mul_eq_zero.mp h_tot).resolve_right (pow_ne_zero n hs.1.ne')
    have h0_val : (∑' m : ℕ, (α (n + m) - β (n + m)) * (0 : ℝ) ^ m) = 0 := by
      have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (-1 / 2 : ℝ) (1 / 2)] 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
        exact nhdsWithin_mono 0 fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
      exact tendsto_nhds_unique ((hcont 0 ⟨by norm_num, by norm_num⟩).tendsto.mono_left hm)
        (tendsto_const_nhds.congr' (eventually_of_mem
          (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun s hs ↦ (hdiff_tail s hs).symm))
    rw [tsum_eq_single 0] at h0_val
    · simp only [add_zero, pow_zero, mul_one, sub_eq_zero] at h0_val; exact h0_val
    · intro m hm; simp [hm]

private lemma tsum_mqpRowSum_mul_pow_Ioo (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ)
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' k : ℕ, mqpRowSum P a t k * s ^ k) = ∑' k : ℕ, mqpInvariantCoeff a k * s ^ k := by
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  have hp := summable_prod_mqpInvariantCoeff_mul_qProcess hP hcrit ht hs.1.le hs.2
  have hp_swap := summable_prod_mqpInvariantCoeff_mul_qProcess_swap hP hcrit ht hs.1.le hs.2
  have hswap : (∑' k : ℕ, mqpRowSum P a t k * s ^ k) =
      ∑' i : ℕ, ∑' k : ℕ,
        mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {k} * s ^ k := by
    have h1 : (∑' k : ℕ, mqpRowSum P a t k * s ^ k) =
        ∑' k : ℕ, ∑' i : ℕ,
          mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {k} * s ^ k :=
      tsum_congr fun k ↦ by rw [mqpRowSum_apply, ← tsum_mul_right]
    have hcomm := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
      mqpInvariantCoeff a p.1 * (mbpQProcessMeasure P t p.1).real {p.2} * s ^ p.2)
    dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hcomm
    rw [hp.tsum_prod, hp_swap.tsum_prod] at hcomm; exact h1.trans hcomm
  set w : ℝ := TauCeti.Probability.pgf id (P t 1) s
  have hR_le := hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1.le, hs.2.le⟩
  have hR_pos := hP.mbpSurvivalPGF_pos ht ⟨hs.1.le, hs.2⟩
  have hw_pos : 0 < w := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_le; linarith [hs.1]
  have hw_lt : w < 1 := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_pos; linarith
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw_lt⟩
  have hfw_ne : infinitesimalPGF a w ≠ 0 := (hP.infinitesimalPGF_pos hcrit ⟨hw_pos.le, hw_lt⟩).ne'
  have hpi_shift_tsum : (∑' m : ℕ, mqpInvariantCoeff a (m + 1) * w ^ m) =
      (infinitesimalPGF a w)⁻¹ := by
    have hsp := (hP.summable_mqpInvariantCoeff_mul_pow hcrit hw_abs).tsum_eq_zero_add
    rw [hP.tsum_mqpInvariantCoeff_mul_pow hcrit hw_abs, mqpInvariantCoeff_zero, zero_mul,
      zero_add] at hsp; have hmul : w * (∑' m : ℕ, mqpInvariantCoeff a (m + 1) * w ^ m) =
        w * (infinitesimalPGF a w)⁻¹ := by
      rw [← tsum_mul_left, ← div_eq_mul_inv]
      calc ∑' m : ℕ, w * (mqpInvariantCoeff a (m + 1) * w ^ m)
          = ∑' m : ℕ, mqpInvariantCoeff a (m + 1) * w ^ (m + 1) :=
            tsum_congr fun m ↦ by rw [pow_succ']; ring
        _ = w / infinitesimalPGF a w := hsp.symm
    exact mul_left_cancel₀ hw_pos.ne' hmul
  rw [hswap, ((summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ mul_nonneg
    (mul_nonneg (hP.mqpInvariantCoeff_nonneg p.1) measureReal_nonneg)
    (pow_nonneg hs.1.le _))).mp hp).2.tsum_eq_zero_add]
  simp only [mqpInvariantCoeff_zero, zero_mul, tsum_zero, zero_add]
  have hterm_eq : (∑' m : ℕ, ∑' k : ℕ,
      mqpInvariantCoeff a (m + 1) * (mbpQProcessMeasure P t (m + 1)).real {k} * s ^ k) =
      (∑' m : ℕ, mqpInvariantCoeff a (m + 1) * w ^ m) * mbpQProcessPGF P t s := by
    rw [← tsum_mul_right]; refine tsum_congr fun m ↦ ?_
    let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht (by omega : 1 ≤ m + 1)
    have hmul : (∑' k : ℕ,
        mqpInvariantCoeff a (m + 1) * (mbpQProcessMeasure P t (m + 1)).real {k} * s ^ k) =
        mqpInvariantCoeff a (m + 1) *
          ∑' k : ℕ, (mbpQProcessMeasure P t (m + 1)).real {k} * s ^ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    rw [hmul, ← TauCeti.Probability.pgf_eq_tsum (mbpQProcessMeasure P t (m + 1)) hs_abs.le,
      hP.pgf_mbpQProcessMeasure hcrit ht (by omega : 1 ≤ m + 1) hs_abs.le]
    simp only [Nat.succ_sub_one, w, mul_assoc]
  rw [hterm_eq, hpi_shift_tsum, hP.mbpQProcessPGF_eq_mul_div hcrit ht hs_abs,
    hP.tsum_mqpInvariantCoeff_mul_pow hcrit hs_abs]
  change (infinitesimalPGF a w)⁻¹ * (s * infinitesimalPGF a w / infinitesimalPGF a s) =
    s / infinitesimalPGF a s; field_simp [hfw_ne]

/-- Semigroup invariance $\sum_{i=0}^\infty \pi_i \mathcal{Q}_{ij}(t) = \pi_j$ (`t ≥ 0`,
`1 ≤ j`). -/
theorem IsMarkovBranchingSemigroup.tsum_mqpInvariantCoeff_mul_qProcess
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    ∑' i : ℕ, mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {j} =
      mqpInvariantCoeff a j := by
  have _ := hj; have hα_nn : ∀ k : ℕ, 0 ≤ mqpRowSum P a t k := fun k ↦
    tsum_nonneg fun i ↦ mul_nonneg (hP.mqpInvariantCoeff_nonneg i) measureReal_nonneg
  have hα_sum : ∀ {s : ℝ}, |s| < 1 → Summable (fun k : ℕ ↦ mqpRowSum P a t k * s ^ k) := by
    intro s hs; have hp_swap :=
      summable_prod_mqpInvariantCoeff_mul_qProcess_swap hP hcrit ht (abs_nonneg s) hs
    have hcol := ((summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ mul_nonneg
      (mul_nonneg (hP.mqpInvariantCoeff_nonneg p.2) measureReal_nonneg)
      (pow_nonneg (abs_nonneg s) _))).mp hp_swap).2
    refine Summable.of_norm (hcol.congr fun k ↦ ?_); dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα_nn k), abs_pow, mqpRowSum_apply,
      tsum_mul_right]
  rw [← mqpRowSum_apply]
  exact eq_of_tsum_pow_eq_on_Ioo (α := mqpRowSum P a t) (β := mqpInvariantCoeff a)
    hα_nn hP.mqpInvariantCoeff_nonneg hα_sum
    (hP.summable_mqpInvariantCoeff_mul_pow hcrit) (tsum_mqpRowSum_mul_pow_Ioo P a hP hcrit t ht) j

/-- Semigroup invariance $\sum_{i=0}^\infty \mu_i P_{ij}(t) = \mu_j$ (`t ≥ 0`, `1 ≤ j`). -/
theorem IsMarkovBranchingSemigroup.tsum_mbpInvariantCoeff_mul_mbp
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    ∑' i : ℕ, mbpInvariantCoeff a i * (P t i).real {j} = mbpInvariantCoeff a j := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hrel : (fun i : ℕ ↦ mbpInvariantCoeff a i * (P t i).real {j}) =
      fun i : ℕ ↦ (j : ℝ)⁻¹ * (mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {j}) := by
    funext i; cases i with
    | zero => simp
    | succ m =>
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [mbpQProcessMeasure_apply_singleton P t (by omega : 1 ≤ m + 1) j, mbpInvariantCoeff_def]
      field_simp [hj_pos.ne', hm_pos.ne']
  rw [hrel, tsum_mul_left, hP.tsum_mqpInvariantCoeff_mul_qProcess hcrit ht hj,
    mbpInvariantCoeff_def, div_eq_inv_mul]

end InvariantMeasures

end ProbabilityTheory
