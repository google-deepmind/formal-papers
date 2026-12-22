module

public import PaperLib.Probability.Queueing.LindleyRegeneration
public import PaperLib.Probability.Queueing.PollaczekKhinchin

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.MarkovChain.Returns

/-!
# Second-Moment Bounds for Subcritical Lindley and $M/G/1$ Regeneration Cycles

This module establishes uniform second-moment ($L^2$) bounds for the positive zero-hitting
regeneration cycle lengths of negative-drift single-server Lindley Markov chains and subcritical
$M/G/1$ queues under standard Lean axioms (Asmussen, *Applied Probability and Queues*, 2nd ed.,
Springer, 2003, Ch. VI and X; Gut, *Stopped Random Walks*, 2nd ed., Springer, 2009, Ch. 3):

1. **Subcritical random-walk and Lindley cycle second-moment bound**: for any increment probability
   measure $\mu_Z$ with $\mathrm{id} \in L^2(\mu_Z)$ and $\int z\,\mu_Z(\mathrm{d}z) < 0$, lower
   truncation $Z_j \mapsto \max(Z_j, -B)$ at a threshold $B > 0$ preserving negative drift yields a
   downward-overshoot-bounded random walk whose first passage below $-w$ dominates the Lindley zero
   return time uniformly across initial workloads $w_0 \in [0, w]$. Orthogonal martingale-difference
   second-moment identities at bounded stopping horizons $\min(\tilde{\tau}, m)$ followed by
   monotone convergence as $m \to \infty$ give a uniform $L^2$ cycle-length bound across
   $w_0 \in [0, w]$, together with zero-started, walk-space, and post-initial cycle corollaries.
2. **Uniform $M/G/1$ cycle second-moment bound across compact arrival-rate intervals**: second
   moment membership $\mathrm{id} \in L^2(\mu_{\mathrm{inc}}(\lambda, \mu_S))$ for $\lambda > 0$ and
   $\mathrm{id} \in L^2(\mu_S)$, monotonicity of $M/G/1$ traffic intensity for nonnegative service
   times, and a pathwise unit-exponential scale coupling on
   $(\mu_S \otimes \mathrm{Exp}(1))^{\mathbb{N}}$ showing that the single endpoint bound at
   $\lambda_{\max}$ controls the initial regeneration cycle second moment uniformly over
   $(\lambda, w_0) \in [\lambda_{\min}, \lambda_{\max}] \times [0, w]$ whenever
   $\rho(\lambda_{\max}, \mu_S) < 1$.
3. **Concrete deterministic and $M/M/1$ / $M/D/1$ witnesses**: exact evaluation for deterministic
   $\delta_{-1}$ increments starting at $0$, and concrete uniform $M/M/1$ and $M/D/1$ cycle
   second-moment bounds on $[\frac{1}{2}, 1] \times [0, 1]$.

## Main declarations

* `ProbabilityTheory.exists_lindleyCycleLen_sq_bound`,
  `ProbabilityTheory.integrable_lindleyCycleLen_sq_dirac_zero`,
  `ProbabilityTheory.integrable_lindleyWalkCycleLen_sq`,
  `ProbabilityTheory.integrable_lindleyCycleLen_sq_succ`.
* `ProbabilityTheory.memLp_two_mg1IncrementLaw`,
  `ProbabilityTheory.mg1TrafficIntensity_mono_of_Iio_zero`,
  `ProbabilityTheory.exists_mg1_lindleyCycleLen_sq_uniform_bound`.
* `ProbabilityTheory.ae_lindleyCycleLen_zero_dirac_neg_one`,
  `ProbabilityTheory.integral_lindleyCycleLen_sq_dirac_neg_one`,
  `ProbabilityTheory.exists_mg1_lindleyCycleLen_sq_uniform_bound_expMeasure`,
  `ProbabilityTheory.exists_mg1_lindleyCycleLen_sq_uniform_bound_dirac`.

## References

* Yoshiaki Inoue, Michel Mandjes, Liron Ravner, *Structure-Aware Online Optimization of the Age
  of Information with Unknown System Statistics*, arXiv:2610.13142 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Subcritical Random-Walk and Lindley Cycle Second-Moment Bound -/

section StoppedWalkSecondMoment

private lemma abs_max_neg_le_abs {z B : ℝ} (hB : 0 ≤ B) : |max z (-B)| ≤ |z| := by
  rcases le_or_gt (-B) z with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h.le, abs_neg, abs_of_nonneg hB, abs_of_neg (by linarith)]
    linarith

private lemma exists_pos_integral_max_neg_lt_zero {μZ : Measure ℝ}
    (hZ1 : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∃ B : ℝ, 0 < B ∧ ∫ z, max z (-B) ∂μZ < 0 := by
  let f : ℕ → ℝ → ℝ := fun k z ↦ max z (-((k : ℝ) + 1))
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) μZ :=
    (measurable_id.max measurable_const).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ z ∂μZ, ‖f k z‖ ≤ ‖z‖ := fun k ↦
    Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, f] using abs_max_neg_le_abs (by positivity : 0 ≤ (k : ℝ) + 1)
  have hpt : ∀ᵐ z ∂μZ, Tendsto (fun k : ℕ ↦ f k z) atTop (𝓝 z) :=
    Filter.Eventually.of_forall fun z ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-z)) fun k hk ↦ ?_
      have hkz : -z ≤ (k : ℝ) := (Nat.le_ceil (-z)).trans (Nat.cast_le.mpr hk)
      exact max_eq_left (by linarith)
  have hlim : Tendsto (fun k : ℕ ↦ ∫ z, f k z ∂μZ) atTop (𝓝 (∫ z, z ∂μZ)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖z‖) hf_meas hZ1.norm hbound hpt
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hneg)).exists
  exact ⟨(k : ℝ) + 1, by positivity, hk⟩

private def truncPartialSum (B : ℝ) (n : ℕ) (ω : WalkStepSpace) : ℝ :=
  ∑ j ∈ Finset.range n, max (ω j) (-B)

private lemma truncPartialSum_zero (B : ℝ) (ω : WalkStepSpace) :
    truncPartialSum B 0 ω = 0 := by
  simp [truncPartialSum]

private lemma truncPartialSum_succ (B : ℝ) (n : ℕ) (ω : WalkStepSpace) :
    truncPartialSum B (n + 1) ω = truncPartialSum B n ω + max (ω n) (-B) := by
  simp [truncPartialSum, Finset.sum_range_succ]

private def truncHitTime (B w : ℝ) : WalkStepSpace → WithTop ℕ :=
  fun ω ↦ Function.hittingAfter (truncPartialSum B · ω) (Set.Iic (-w)) 1

private def truncHitCap (B w : ℝ) (m : ℕ) (ω : WalkStepSpace) : ℕ :=
  match truncHitTime B w ω with
  | ⊤ => m
  | (n : ℕ) => min n m

private lemma truncHitCap_le (B w : ℝ) (m : ℕ) (ω : WalkStepSpace) :
    truncHitCap B w m ω ≤ m := by
  simp only [truncHitCap]
  cases truncHitTime B w ω with
  | top => exact le_rfl
  | coe n => exact min_le_right n m

private lemma truncHitCap_mono (B w : ℝ) (ω : WalkStepSpace) :
    Monotone (fun m ↦ truncHitCap B w m ω) := by
  intro m₁ m₂ hm
  simp only [truncHitCap]
  cases truncHitTime B w ω with
  | top => exact hm
  | coe n => exact min_le_min_left n hm

private lemma lt_truncHitCap_iff (B w : ℝ) {j m : ℕ} (hjm : j < m) (ω : WalkStepSpace) :
    j < truncHitCap B w m ω ↔ (j : WithTop ℕ) < truncHitTime B w ω := by
  simp only [truncHitCap]
  cases truncHitTime B w ω with
  | top => simp [hjm]
  | coe n => simp [hjm]

private def preHitInd (B w : ℝ) (j : ℕ) (ω : WalkStepSpace) : ℝ :=
  {ω' : WalkStepSpace | (j : WithTop ℕ) < truncHitTime B w ω'}.indicator (fun _ ↦ 1) ω

private lemma preHitInd_nonneg (B w : ℝ) (j : ℕ) (ω : WalkStepSpace) :
    0 ≤ preHitInd B w j ω := by
  simp only [preHitInd]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma preHitInd_le_one (B w : ℝ) (j : ℕ) (ω : WalkStepSpace) :
    preHitInd B w j ω ≤ 1 := by
  simp only [preHitInd, Set.indicator_apply]
  split_ifs <;> norm_num

private lemma preHitInd_sq (B w : ℝ) (j : ℕ) (ω : WalkStepSpace) :
    (preHitInd B w j ω) ^ 2 = preHitInd B w j ω := by
  simp only [preHitInd, Set.indicator_apply]
  split_ifs <;> norm_num

private lemma exists_measurable_prefix_preHitInd (B w : ℝ) (j : ℕ) :
    ∃ g : (Fin j → ℝ) → ℝ, Measurable g ∧
      preHitInd B w j = fun ω : WalkStepSpace ↦ g (fun r : Fin j ↦ ω r.val) := by
  let Sfin (k : Fin (j + 1)) (u : Fin j → ℝ) : ℝ :=
    ∑ i : Fin k.val,
      max (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩) (-B)
  have hS_meas (k : Fin (j + 1)) : Measurable (Sfin k) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply _).max measurable_const
  have hS_eq (k : Fin (j + 1)) (ω : WalkStepSpace) :
      Sfin k (fun r : Fin j ↦ ω r.val) = truncPartialSum B k.val ω := by
    simp only [Sfin, truncPartialSum]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ max (ω i) (-B)) k.val
  let E : Set (Fin j → ℝ) := ⋂ k : Fin (j + 1), {u | 1 ≤ k.val → -w < Sfin k u}
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.iInter fun k ↦ ?_
    by_cases hk : 1 ≤ k.val
    · simp only [hk, forall_const]
      exact measurableSet_lt measurable_const (hS_meas k)
    · simp [hk]
  refine ⟨E.indicator (fun _ ↦ 1), measurable_const.indicator hE_meas, ?_⟩
  ext ω
  have hmem : (fun r : Fin j ↦ ω r.val) ∈ E ↔ (j : WithTop ℕ) < truncHitTime B w ω := by
    have hiff : truncHitTime B w ω ≤ (j : WithTop ℕ) ↔
        ∃ k ∈ Set.Icc 1 j, truncPartialSum B k ω ∈ Set.Iic (-w) :=
      Function.hittingAfter_le_iff
    rw [← not_le, hiff]
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Iic, hS_eq,
      not_exists, not_and, not_le]
    constructor
    · intro h k ⟨hk1, hkj⟩
      exact h ⟨k, Nat.lt_succ_of_le hkj⟩ hk1
    · intro h k hk1
      exact h k.val ⟨hk1, Nat.le_of_lt_succ k.isLt⟩
  by_cases hlt : (j : WithTop ℕ) < truncHitTime B w ω
  · rw [preHitInd, Set.indicator_of_mem hlt, Set.indicator_of_mem (hmem.mpr hlt)]
  · rw [preHitInd, Set.indicator_of_notMem hlt, Set.indicator_of_notMem ( mt hmem.mp hlt)]

private lemma measurable_preHitInd (B w : ℝ) (j : ℕ) : Measurable (preHitInd B w j) := by
  obtain ⟨g, hg, heq⟩ := exists_measurable_prefix_preHitInd B w j
  rw [heq]
  exact hg.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val)

private lemma sum_range_truncHitCap (B w : ℝ) (f : ℕ → ℝ) (m : ℕ) (ω : WalkStepSpace) :
    ∑ j ∈ Finset.range (truncHitCap B w m ω), f j =
      ∑ j ∈ Finset.range m, preHitInd B w j ω * f j := by
  have hsub : Finset.range (truncHitCap B w m ω) ⊆ Finset.range m :=
    Finset.range_mono (truncHitCap_le B w m ω)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_cap : j < truncHitCap B w m ω := Finset.mem_range.mp hj
    have hj_lt : (j : WithTop ℕ) < truncHitTime B w ω :=
      (lt_truncHitCap_iff B w (Finset.mem_range.mp (hsub hj)) ω).mp hj_cap
    simp [preHitInd, hj_lt]
  · intro j hj hnot
    have hj_m : j < m := Finset.mem_range.mp hj
    have hj_not_cap : ¬ j < truncHitCap B w m ω := by simpa [Finset.mem_range] using hnot
    have hj_not_lt : ¬ (j : WithTop ℕ) < truncHitTime B w ω := fun h ↦
      hj_not_cap ((lt_truncHitCap_iff B w hj_m ω).mpr h)
    simp [preHitInd, hj_not_lt]

private lemma truncHitCap_cast_eq_sum (B w : ℝ) (m : ℕ) (ω : WalkStepSpace) :
    (truncHitCap B w m ω : ℝ) = ∑ j ∈ Finset.range m, preHitInd B w j ω := by
  have h := sum_range_truncHitCap B w (fun _ ↦ 1) m ω
  simpa using h

private lemma measurable_truncHitCap_real (B w : ℝ) (m : ℕ) :
    Measurable (fun ω : WalkStepSpace ↦ (truncHitCap B w m ω : ℝ)) := by
  rw [funext (truncHitCap_cast_eq_sum B w m)]
  exact Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_preHitInd B w j

private lemma neg_le_add_truncPartialSum_truncHitCap {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (m : ℕ) (ω : WalkStepSpace) :
    -B ≤ w + truncPartialSum B (truncHitCap B w m ω) ω := by
  cases hcap : truncHitCap B w m ω with
  | zero =>
    rw [truncPartialSum_zero]
    linarith
  | succ k =>
    have hlt_cap : k < truncHitCap B w m ω := by omega
    have hkm : k < m := lt_of_lt_of_le hlt_cap (truncHitCap_le B w m ω)
    have hlt_hit : (k : WithTop ℕ) < truncHitTime B w ω :=
      (lt_truncHitCap_iff B w hkm ω).mp hlt_cap
    rw [truncPartialSum_succ]
    have hstep : -B ≤ max (ω k) (-B) := le_max_right _ _
    cases k with
    | zero =>
      rw [truncPartialSum_zero]
      linarith
    | succ r =>
      have hnot : truncPartialSum B (r + 1) ω ∉ Set.Iic (-w) :=
        Function.notMem_of_lt_hittingAfter (f := fun k ↦ truncPartialSum B k ω)
          (Nat.succ_pos r) hlt_hit
      have hgt : -w < truncPartialSum B (r + 1) ω := not_le.mp hnot
      linarith

private def stoppedMartingale (B w μt : ℝ) (m : ℕ) (ω : WalkStepSpace) : ℝ :=
  ∑ j ∈ Finset.range m, preHitInd B w j ω * (max (ω j) (-B) + μt)

private lemma stoppedMartingale_zero (B w μt : ℝ) (ω : WalkStepSpace) :
    stoppedMartingale B w μt 0 ω = 0 := by
  simp [stoppedMartingale]

private lemma stoppedMartingale_succ (B w μt : ℝ) (m : ℕ) (ω : WalkStepSpace) :
    stoppedMartingale B w μt (m + 1) ω =
      stoppedMartingale B w μt m ω + preHitInd B w m ω * (max (ω m) (-B) + μt) := by
  simp [stoppedMartingale, Finset.sum_range_succ]

private lemma mul_truncHitCap_le_add_stoppedMartingale {B w μt : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (m : ℕ) (ω : WalkStepSpace) :
    μt * (truncHitCap B w m ω : ℝ) ≤ (w + B) + stoppedMartingale B w μt m ω := by
  have h1 := sum_range_truncHitCap B w (fun j ↦ max (ω j) (-B)) m ω
  have h2 := truncHitCap_cast_eq_sum B w m ω
  have hdecomp : stoppedMartingale B w μt m ω =
      truncPartialSum B (truncHitCap B w m ω) ω + μt * (truncHitCap B w m ω : ℝ) := by
    simp only [stoppedMartingale, truncPartialSum]
    rw [h1, h2, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlow := neg_le_add_truncPartialSum_truncHitCap hB hw m ω
  linarith

private lemma exists_measurable_prefix_stoppedMartingale (B w μt : ℝ) (m : ℕ) :
    ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧
      stoppedMartingale B w μt m = fun ω : WalkStepSpace ↦ g (fun r : Fin m ↦ ω r.val) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, measurable_const, ?_⟩
    ext ω
    exact stoppedMartingale_zero B w μt ω
  | succ m ih =>
    obtain ⟨gm, hgm_meas, hgm_eq⟩ := ih
    obtain ⟨gi, hgi_meas, hgi_eq⟩ := exists_measurable_prefix_preHitInd B w m
    let gsucc : (Fin (m + 1) → ℝ) → ℝ := fun u ↦
      gm (fun r : Fin m ↦ u r.castSucc) +
        gi (fun r : Fin m ↦ u r.castSucc) * (max (u (Fin.last m)) (-B) + μt)
    have hcast_meas : Measurable (fun u : Fin (m + 1) → ℝ ↦ fun r : Fin m ↦ u r.castSucc) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.castSucc
    have hgsucc_meas : Measurable gsucc :=
      (hgm_meas.comp hcast_meas).add
        ((hgi_meas.comp hcast_meas).mul
          (((measurable_pi_apply (Fin.last m)).max measurable_const).add measurable_const))
    refine ⟨gsucc, hgsucc_meas, ?_⟩
    ext ω
    rw [stoppedMartingale_succ, hgm_eq, hgi_eq]
    rfl

private lemma lindleyCycleLen_le_truncHitCap {B w w₀ : ℝ} (hw₀_nn : 0 ≤ w₀) (hw₀_le : w₀ ≤ w)
    (ω : WalkStepSpace) :
    ∃ m₀ : ℕ,
      lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 (fun n ↦ lindleyWait w₀ ω (fun _ ↦ 0) n) ≤
        truncHitCap B w m₀ ω := by
  let X : ℕ → ℝ := fun n ↦ lindleyWait w₀ ω (fun _ ↦ 0) n
  let L : ℕ := lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 X
  cases hhit : truncHitTime B w ω with
  | top =>
    exact ⟨L, by simp [X, L, truncHitCap, hhit]⟩
  | coe n =>
    refine ⟨n, ?_⟩
    have hn_cap : truncHitCap B w n ω = n := by simp [truncHitCap, hhit]
    rw [hn_cap]
    obtain ⟨k, ⟨hk1, hkn⟩, hkle⟩ := (Function.hittingAfter_le_iff (t := n)).mp hhit.le
    have hexists_zero : ∃ j ∈ Set.Icc 1 k, X j = 0 := by
      by_contra hno
      push Not at hno
      have hpos : ∀ j ∈ Set.Icc 1 k, 0 < X j := fun j hj ↦
        lt_of_le_of_ne (lindleyWait_nonneg hw₀_nn ω (fun _ ↦ 0) j)
          (Ne.symm (hno j hj))
      have hdom : ∀ j ≤ k, X j ≤ w + truncPartialSum B j ω := by
        intro j hj
        induction j with
        | zero =>
          simpa [X, lindleyWait_zero, truncPartialSum_zero] using hw₀_le
        | succ j ih =>
          have hj1 : j + 1 ∈ Set.Icc 1 k := ⟨Nat.succ_pos j, hj⟩
          have hpos_succ : 0 < X (j + 1) := hpos (j + 1) hj1
          have hstep_pos : 0 < X j + ω j := by
            by_contra hle0
            have hzero : X (j + 1) = 0 := by
              simp only [X, lindleyWait_zero_interarrival_succ, lindleyStep_apply]
              exact max_eq_left (not_lt.mp hle0)
            linarith
          have hstep_eq : X (j + 1) = X j + ω j := by
            simp only [X, lindleyWait_zero_interarrival_succ, lindleyStep_apply]
            exact max_eq_right hstep_pos.le
          have hij := ih (Nat.le_of_succ_le hj)
          have hmax : ω j ≤ max (ω j) (-B) := le_max_left _ _
          rw [hstep_eq, truncPartialSum_succ]
          linarith
      have hk_pos : 0 < X k := hpos k ⟨hk1, le_rfl⟩
      have hk_dom : X k ≤ w + truncPartialSum B k ω := hdom k le_rfl
      have hk_le : truncPartialSum B k ω ≤ -w := hkle
      linarith
    obtain ⟨j, ⟨hj1, hjk⟩, hj0⟩ := hexists_zero
    have hhit_X : Function.hittingAfter X {0} 1 ≤ (n : WithTop ℕ) :=
      (Function.hittingAfter_le_of_mem (f := X) (A := {0}) (t₀ := 1)
        hj1 (Set.mem_singleton_iff.mpr hj0)).trans (WithTop.coe_le_coe.mpr (hjk.trans hkn))
    have hregen : lindleyRegenTimeWithTop (fun m (y : ℕ → ℝ) ↦ y m) 0 X ≤ (n : WithTop ℕ) := by
      rwa [lindleyRegenTimeWithTop_zero_eq_hittingAfter]
    change L ≤ n
    simp only [L, lindleyCycleLen_zero, lindleyRegenTime_def]
    cases hval : lindleyRegenTimeWithTop (fun m (y : ℕ → ℝ) ↦ y m) 0 X with
    | top =>
      rw [hval] at hregen
      exact absurd hregen (not_le_of_gt (WithTop.coe_lt_top n))
    | coe r =>
      rw [hval] at hregen
      simp only [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp hregen

private lemma indepFun_prefix_coord {μZ : Measure ℝ} [IsProbabilityMeasure μZ] (j : ℕ) :
    IndepFun (fun ω : WalkStepSpace ↦ fun r : Fin j ↦ ω r.val) (fun ω ↦ ω j) (walkStepLaw μZ) := by
  have hind : iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  exact hind.indepFun_prefix measurable_pi_apply j

private lemma lintegral_iSup_truncHitCap_sq_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hZ2 : MemLp id 2 μZ) {B w : ℝ} (hB : 0 < B) (hw : 0 ≤ w)
    (hB_neg : ∫ z, max z (-B) ∂μZ < 0) :
    ∃ C > 0,
      ∫⁻ ω, (⨆ m : ℕ, ((truncHitCap B w m ω : ℝ≥0∞) ^ 2)) ∂walkStepLaw μZ ≤
        ENNReal.ofReal C := by
  let P := walkStepLaw μZ
  let μt : ℝ := -∫ z, max z (-B) ∂μZ
  have hμt_pos : 0 < μt := neg_pos.mpr hB_neg
  have hmax_lp2 : MemLp (fun z : ℝ ↦ max z (-B)) 2 μZ :=
    hZ2.mono (measurable_id.max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        simpa only [id_eq, Real.norm_eq_abs] using abs_max_neg_le_abs hB.le)
  have hΔ_lp2_μZ : MemLp (fun z : ℝ ↦ max z (-B) + μt) 2 μZ :=
    hmax_lp2.add (memLp_const μt)
  have hΔ_mean_zero_μZ : ∫ z, (max z (-B) + μt) ∂μZ = 0 := by
    rw [integral_add (hmax_lp2.integrable one_le_two) (integrable_const μt),
      integral_const, probReal_univ, one_smul]
    simp [μt]
  let σSq : ℝ := ∫ z, (max z (-B) + μt) ^ 2 ∂μZ
  have hσSq_nn : 0 ≤ σSq := integral_nonneg fun _ ↦ sq_nonneg _
  let Δ (j : ℕ) (ω : WalkStepSpace) : ℝ := max (ω j) (-B) + μt
  have hΔ_lp2 (j : ℕ) : MemLp (Δ j) 2 P := by
    have hmp : MeasurePreserving (fun ω : WalkStepSpace ↦ ω j) P μZ :=
      ⟨measurable_pi_apply j, (hasLaw_eval_walkStepLaw μZ j).map_eq⟩
    exact hΔ_lp2_μZ.comp_measurePreserving hmp
  have hΔ_int (j : ℕ) : Integrable (Δ j) P := (hΔ_lp2 j).integrable one_le_two
  have hΔ_sq_int (j : ℕ) : Integrable (fun ω ↦ (Δ j ω) ^ 2) P := (hΔ_lp2 j).integrable_sq
  have hΔ_mean_zero (j : ℕ) : ∫ ω, Δ j ω ∂P = 0 := by
    have hmap := integral_map (f := fun z : ℝ ↦ max z (-B) + μt)
      (measurable_pi_apply j).aemeasurable (by fun_prop) (μ := P)
    rw [(hasLaw_eval_walkStepLaw μZ j).map_eq] at hmap
    exact hmap.symm.trans hΔ_mean_zero_μZ
  have hΔ_sq_mean (j : ℕ) : ∫ ω, (Δ j ω) ^ 2 ∂P = σSq := by
    have hmap := integral_map (f := fun z : ℝ ↦ (max z (-B) + μt) ^ 2)
      (measurable_pi_apply j).aemeasurable (by fun_prop) (μ := P)
    rw [(hasLaw_eval_walkStepLaw μZ j).map_eq] at hmap
    exact hmap.symm
  have hI_int (j : ℕ) : Integrable (preHitInd B w j) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_preHitInd B w j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (preHitInd_nonneg B w j ω)]
    exact preHitInd_le_one B w j ω
  have hY_lp2 (j : ℕ) : MemLp (fun ω ↦ preHitInd B w j ω * Δ j ω) 2 P := by
    refine (hΔ_lp2 j).mono
      ((measurable_preHitInd B w j).mul
        (((measurable_pi_apply j).max measurable_const).add measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (preHitInd_nonneg B w j ω)]
    exact mul_le_of_le_one_left (abs_nonneg _) (preHitInd_le_one B w j ω)
  have hY_mean_zero (j : ℕ) : ∫ ω, preHitInd B w j ω * Δ j ω ∂P = 0 := by
    obtain ⟨gi, hgi_meas, hgi_eq⟩ := exists_measurable_prefix_preHitInd B w j
    have hind : IndepFun (preHitInd B w j) (Δ j) P := by
      rw [hgi_eq]
      exact (indepFun_prefix_coord (μZ := μZ) j).comp hgi_meas
        ((measurable_id.max measurable_const).add measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_preHitInd B w j).aestronglyMeasurable
      (hΔ_int j).aestronglyMeasurable, hΔ_mean_zero j, mul_zero]
  have hM_lp2 (m : ℕ) : MemLp (stoppedMartingale B w μt m) 2 P := by
    induction m with
    | zero =>
      rw [funext (stoppedMartingale_zero B w μt)]
      exact MemLp.zero
    | succ m ih =>
      rw [funext (stoppedMartingale_succ B w μt m)]
      exact ih.add (hY_lp2 m)
  have hcap_int (m : ℕ) : Integrable (fun ω ↦ (truncHitCap B w m ω : ℝ)) P := by
    refine Integrable.mono' (integrable_const (m : ℝ))
      (measurable_truncHitCap_real B w m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (truncHitCap_le B w m ω)
  have hcap_sq_int (m : ℕ) : Integrable (fun ω ↦ (truncHitCap B w m ω : ℝ) ^ 2) P := by
    refine Integrable.mono' (integrable_const ((m : ℝ) ^ 2))
      ((measurable_truncHitCap_real B w m).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (truncHitCap_le B w m ω)) 2
  have hM_zero (m : ℕ) : ∫ ω, stoppedMartingale B w μt m ω ∂P = 0 := by
    induction m with
    | zero => simp [stoppedMartingale_zero]
    | succ m ih =>
      simp_rw [stoppedMartingale_succ]
      rw [integral_add ((hM_lp2 m).integrable one_le_two) ((hY_lp2 m).integrable one_le_two),
        ih, hY_mean_zero m, add_zero]
  have hcap_first_bound (m : ℕ) : ∫ ω, (truncHitCap B w m ω : ℝ) ∂P ≤ (w + B) / μt := by
    have hM_int : Integrable (stoppedMartingale B w μt m) P := (hM_lp2 m).integrable one_le_two
    have hrhs_int : Integrable (fun ω ↦ (w + B) + stoppedMartingale B w μt m ω) P :=
      (integrable_const (w + B)).add hM_int
    have hle := integral_mono ((hcap_int m).const_mul μt) hrhs_int
      (mul_truncHitCap_le_add_stoppedMartingale hB.le hw m)
    rw [integral_const_mul, integral_add (integrable_const (w + B)) hM_int,
      integral_const, probReal_univ, one_smul, hM_zero m, add_zero] at hle
    exact (le_div_iff₀' hμt_pos).mpr hle
  have hM_sq_eq (m : ℕ) :
      ∫ ω, (stoppedMartingale B w μt m ω) ^ 2 ∂P =
        σSq * ∫ ω, (truncHitCap B w m ω : ℝ) ∂P := by
    induction m with
    | zero =>
      simp [stoppedMartingale_zero, truncHitCap_cast_eq_sum]
    | succ m ih =>
      have hMm_sq : Integrable (fun ω ↦ (stoppedMartingale B w μt m ω) ^ 2) P :=
        (hM_lp2 m).integrable_sq
      have hYm_sq : Integrable (fun ω ↦ (preHitInd B w m ω * Δ m ω) ^ 2) P :=
        (hY_lp2 m).integrable_sq
      have hcross_int : Integrable
          (fun ω ↦ 2 * (stoppedMartingale B w μt m ω * (preHitInd B w m ω * Δ m ω))) P :=
        ((hM_lp2 m).integrable_mul (hY_lp2 m)).const_mul 2
      have hsum12_int : Integrable (fun ω ↦ (stoppedMartingale B w μt m ω) ^ 2 +
          2 * (stoppedMartingale B w μt m ω * (preHitInd B w m ω * Δ m ω))) P :=
        hMm_sq.add hcross_int
      have hexpand : (fun ω ↦ (stoppedMartingale B w μt (m + 1) ω) ^ 2) =
          fun ω ↦ ((stoppedMartingale B w μt m ω) ^ 2 +
            2 * (stoppedMartingale B w μt m ω * (preHitInd B w m ω * Δ m ω))) +
              (preHitInd B w m ω * Δ m ω) ^ 2 := by
        ext ω
        rw [stoppedMartingale_succ]
        ring
      have hcross_zero :
          ∫ ω, stoppedMartingale B w μt m ω * (preHitInd B w m ω * Δ m ω) ∂P = 0 := by
        obtain ⟨gm, hgm_meas, hgm_eq⟩ := exists_measurable_prefix_stoppedMartingale B w μt m
        obtain ⟨gi, hgi_meas, hgi_eq⟩ := exists_measurable_prefix_preHitInd B w m
        have hind : IndepFun (fun ω ↦ stoppedMartingale B w μt m ω * preHitInd B w m ω)
            (Δ m) P := by
          have hprod : (fun ω ↦ stoppedMartingale B w μt m ω * preHitInd B w m ω) =
              fun ω : WalkStepSpace ↦
                (fun u : Fin m → ℝ ↦ gm u * gi u) (fun r : Fin m ↦ ω r.val) := by
            ext ω; simp [hgm_eq, hgi_eq]
          rw [hprod]
          exact (indepFun_prefix_coord (μZ := μZ) m).comp (hgm_meas.mul hgi_meas)
            ((measurable_id.max measurable_const).add measurable_const)
        have hMI_meas : AEStronglyMeasurable
            (fun ω ↦ stoppedMartingale B w μt m ω * preHitInd B w m ω) P :=
          ((hM_lp2 m).aestronglyMeasurable.mul
            (measurable_preHitInd B w m).aestronglyMeasurable)
        have hassoc : (fun ω ↦ stoppedMartingale B w μt m ω * (preHitInd B w m ω * Δ m ω)) =
            fun ω ↦ (stoppedMartingale B w μt m ω * preHitInd B w m ω) * Δ m ω := by
          ext ω; ring
        rw [hassoc, hind.integral_fun_mul_eq_mul_integral hMI_meas (hΔ_int m).aestronglyMeasurable,
          hΔ_mean_zero m, mul_zero]
      have hdiag :
          ∫ ω, (preHitInd B w m ω * Δ m ω) ^ 2 ∂P = σSq * ∫ ω, preHitInd B w m ω ∂P := by
        obtain ⟨gi, hgi_meas, hgi_eq⟩ := exists_measurable_prefix_preHitInd B w m
        have hind : IndepFun (preHitInd B w m) (fun ω ↦ (Δ m ω) ^ 2) P := by
          rw [hgi_eq]
          exact (indepFun_prefix_coord (μZ := μZ) m).comp hgi_meas
            (((measurable_id.max measurable_const).add measurable_const).pow_const 2)
        have hsq_eq : (fun ω ↦ (preHitInd B w m ω * Δ m ω) ^ 2) =
            fun ω ↦ preHitInd B w m ω * (Δ m ω) ^ 2 := by
          ext ω
          rw [mul_pow, preHitInd_sq]
        rw [hsq_eq, hind.integral_fun_mul_eq_mul_integral
          (measurable_preHitInd B w m).aestronglyMeasurable (hΔ_sq_int m).aestronglyMeasurable,
          hΔ_sq_mean m, mul_comm]
      have hcap_succ : ∫ ω, (truncHitCap B w (m + 1) ω : ℝ) ∂P =
          (∫ ω, (truncHitCap B w m ω : ℝ) ∂P) + ∫ ω, preHitInd B w m ω ∂P := by
        have hstep_eq : (fun ω ↦ (truncHitCap B w (m + 1) ω : ℝ)) =
            fun ω ↦ (truncHitCap B w m ω : ℝ) + preHitInd B w m ω := by
          ext ω
          rw [truncHitCap_cast_eq_sum B w (m + 1), Finset.sum_range_succ,
            ← truncHitCap_cast_eq_sum B w m]
        rw [hstep_eq, integral_add (hcap_int m) (hI_int m)]
      rw [hexpand, integral_add hsum12_int hYm_sq, integral_add hMm_sq hcross_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero, ih, hdiag, hcap_succ]
      ring
  let C : ℝ := (2 * (w + B) ^ 2 + 2 * σSq * ((w + B) / μt)) / μt ^ 2
  have hC_pos : 0 < C := by
    have hwB : 0 < w + B := by linarith
    exact div_pos (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (pow_pos hμt_pos 2)
  have hcap_sq_bound (m : ℕ) : ∫ ω, (truncHitCap B w m ω : ℝ) ^ 2 ∂P ≤ C := by
    have hM_sq_int : Integrable (fun ω ↦ (stoppedMartingale B w μt m ω) ^ 2) P :=
      (hM_lp2 m).integrable_sq
    have hrhs_int : Integrable
        (fun ω ↦ 2 * (w + B) ^ 2 + 2 * (stoppedMartingale B w μt m ω) ^ 2) P :=
      (integrable_const (2 * (w + B) ^ 2)).add (hM_sq_int.const_mul 2)
    have hpt (ω : WalkStepSpace) :
        μt ^ 2 * (truncHitCap B w m ω : ℝ) ^ 2 ≤
          2 * (w + B) ^ 2 + 2 * (stoppedMartingale B w μt m ω) ^ 2 := by
      have h1 := mul_truncHitCap_le_add_stoppedMartingale (μt := μt) hB.le hw m ω
      have h0 : 0 ≤ μt * (truncHitCap B w m ω : ℝ) :=
        mul_nonneg hμt_pos.le (Nat.cast_nonneg _)
      have hsq : (μt * (truncHitCap B w m ω : ℝ)) ^ 2 ≤
          ((w + B) + stoppedMartingale B w μt m ω) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
      nlinarith [sq_nonneg ((w + B) - stoppedMartingale B w μt m ω)]
    have hle := integral_mono ((hcap_sq_int m).const_mul (μt ^ 2)) hrhs_int hpt
    rw [integral_const_mul, integral_add (integrable_const _) (hM_sq_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, hM_sq_eq m] at hle
    have hle2 : μt ^ 2 * ∫ ω, (truncHitCap B w m ω : ℝ) ^ 2 ∂P ≤
        2 * (w + B) ^ 2 + 2 * σSq * ((w + B) / μt) := by
      have hstep := mul_le_mul_of_nonneg_left (hcap_first_bound m) (by positivity : 0 ≤ 2 * σSq)
      linarith
    exact (le_div_iff₀' (pow_pos hμt_pos 2)).mpr hle2
  let F : ℕ → WalkStepSpace → ℝ≥0∞ := fun m ω ↦ ((truncHitCap B w m ω : ℝ≥0∞) ^ 2)
  have hF_eq (m : ℕ) (ω : WalkStepSpace) :
      F m ω = ENNReal.ofReal ((truncHitCap B w m ω : ℝ) ^ 2) := by
    simp [F, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  have hF_meas (m : ℕ) : Measurable (F m) := by
    rw [funext (hF_eq m)]
    exact ENNReal.measurable_ofReal.comp ((measurable_truncHitCap_real B w m).pow_const 2)
  have hF_mono : Monotone F := fun m₁ m₂ hm ω ↦
    pow_le_pow_left₀ zero_le (Nat.cast_le.mpr (truncHitCap_mono B w ω hm)) 2
  refine ⟨C, hC_pos, ?_⟩
  rw [lintegral_iSup hF_meas hF_mono]
  refine iSup_le fun m ↦ ?_
  simp_rw [hF_eq m]
  rw [← ofReal_integral_eq_lintegral_ofReal (hcap_sq_int m)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hcap_sq_bound m)

private lemma integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg_meas : Measurable g)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hle : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal C) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ C := by
  have hint : Integrable g μ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖g ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g ω) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (hg_nn ω)
    rw [heq]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn_ae : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall hg_nn
  have h1 : ENNReal.ofReal (∫ ω, g ω ∂μ) ≤ ENNReal.ofReal C := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn_ae]
    exact hle
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (integral_nonneg hg_nn), ENNReal.toReal_ofReal hC] at h2

/-- **Uniform second-moment bound for subcritical Lindley regeneration cycles**: if the i.i.d.
increment law $\mu_Z$ is a probability measure with $\mathrm{id} \in L^2(\mu_Z)$ and negative mean
$\int z\,\mu_Z(\mathrm{d}z) < 0$, then for any upper workload bound $w \ge 0$ there exists a
constant $C > 0$ such that for every initial workload $w_0 \in [0, w]$, the squared initial
regeneration cycle length $W_0^2$ is integrable under
`markovChainLaw (Measure.dirac w₀) (lindleyKernel μZ)` with second moment at most $C$. -/
theorem exists_lindleyCycleLen_sq_bound {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hZ2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) {w : ℝ} (hw : 0 ≤ w) :
    ∃ C > 0, ∀ w₀ ∈ Set.Icc 0 w,
      Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
        (markovChainLaw (Measure.dirac w₀) (lindleyKernel μZ)) ∧
      ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
        ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel μZ) ≤ C := by
  obtain ⟨B, hB_pos, hB_neg⟩ :=
    exists_pos_integral_max_neg_lt_zero (hZ2.integrable one_le_two) hneg
  obtain ⟨C, hC_pos, hC_lint⟩ := lintegral_iSup_truncHitCap_sq_le hZ2 hB_pos hw hB_neg
  refine ⟨C, hC_pos, fun w₀ hw₀ ↦ ?_⟩
  let Φ : WalkStepSpace → ℕ → ℝ := fun ω n ↦ lindleyWait w₀ ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  have hlaw : HasLaw Φ (markovChainLaw (Measure.dirac w₀) (lindleyKernel μZ))
      (walkStepLaw μZ) :=
    hasLaw_lindleyWait_markovChainLaw measurable_const ⟨aemeasurable_const, by simp⟩
      measurable_pi_apply
      (by rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
      (hasLaw_eval_walkStepLaw μZ) (indepFun_const_left w₀ _)
  let g : (ℕ → ℝ) → ℝ := fun y ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2
  have hg_meas : Measurable g :=
    (measurable_from_top.comp (measurable_lindleyCycleLen measurable_pi_apply 0)).pow_const 2
  have hg_ofReal_meas : Measurable (fun y ↦ ENNReal.ofReal (g y)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hlint : ∫⁻ y, ENNReal.ofReal (g y) ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel μZ) ≤
      ENNReal.ofReal C := by
    rw [← hlaw.map_eq, lintegral_map hg_ofReal_meas hΦ_meas]
    refine (lintegral_mono fun ω ↦ ?_).trans hC_lint
    obtain ⟨m₀, hm₀⟩ := lindleyCycleLen_le_truncHitCap (B := B) hw₀.1 hw₀.2 ω
    have h1 : ENNReal.ofReal (g (Φ ω)) =
        ((lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 (Φ ω) : ℝ≥0∞) ^ 2) := by
      simp [g, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    rw [h1]
    exact (pow_le_pow_left₀ zero_le (Nat.cast_le.mpr hm₀) 2).trans
      (le_iSup (fun m : ℕ ↦ ((truncHitCap B w m ω : ℝ≥0∞) ^ 2)) m₀)
  exact integrable_and_integral_le_of_lintegral_ofReal_le hC_pos.le hg_meas
    (fun _ ↦ sq_nonneg _) hlint

/-- **Zero-started Lindley cycle second-moment integrability**: under $\mathrm{id} \in L^2(\mu_Z)$
and $\int z\,\mu_Z(\mathrm{d}z) < 0$, the squared regeneration cycle length $W_0^2$ is integrable
under `markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)`. -/
theorem integrable_lindleyCycleLen_sq_dirac_zero {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hZ2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
      (markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)) := by
  obtain ⟨_, _, hC⟩ := exists_lindleyCycleLen_sq_bound hZ2 hneg (le_rfl : (0 : ℝ) ≤ 0)
  exact (hC 0 ⟨le_rfl, le_rfl⟩).1

/-- **Walk return-time second-moment integrability**: under $\mathrm{id} \in L^2(\mu_Z)$ and
$\int z\,\mu_Z(\mathrm{d}z) < 0$, the squared first nonpositive walk return time
`lindleyWalkCycleLen` is integrable under `walkStepLaw μZ`. -/
theorem integrable_lindleyWalkCycleLen_sq {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hZ2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Integrable (fun ω : WalkStepSpace ↦ (lindleyWalkCycleLen ω : ℝ) ^ 2) (walkStepLaw μZ) := by
  let Φ : WalkStepSpace → ℕ → ℝ := fun ω n ↦ lindleyWait 0 ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  have hint := integrable_lindleyCycleLen_sq_dirac_zero hZ2 hneg
  rw [← (hasLaw_lindleyWait_zero_markovChainLaw μZ).map_eq,
    integrable_map_measure hint.aestronglyMeasurable hΦ_meas.aemeasurable] at hint
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlen : lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 (Φ ω) = lindleyWalkCycleLen ω := by
    rw [lindleyCycleLen_zero, lindleyRegenTime_def, lindleyWalkCycleLen_def,
      lindleyRegenTimeWithTop_zero_eq_hittingAfter, lindleyFirstReturnWalk_def]
  dsimp only [Function.comp_def]
  rw [hlen]

/-- **Post-initial Lindley cycle second-moment integrability**: for any initial probability measure
$\nu$ and every $k \in \mathbb{N}$, the $(k + 1)$-st squared regeneration cycle length $W_{k+1}^2$
is integrable under `markovChainLaw ν (lindleyKernel μZ)` whenever $\mathrm{id} \in L^2(\mu_Z)$ and
$\int z\,\mu_Z(\mathrm{d}z) < 0$. -/
theorem integrable_lindleyCycleLen_sq_succ {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] (hZ2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) (k : ℕ) :
    Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) (k + 1) y : ℝ) ^ 2)
      (markovChainLaw ν (lindleyKernel μZ)) := by
  have hlaw_pair := hasLaw_lindleyCycle_succ (ν := ν) (hZ2.integrable one_le_two) hneg k
  have hmeas_fst_sq : Measurable (fun p : ℕ × ℝ ↦ (p.1 : ℝ) ^ 2) :=
    (measurable_from_top.comp measurable_fst).pow_const 2
  have hwalk := integrable_lindleyWalkCycleLen_sq hZ2 hneg
  have hmap_walk : Integrable (fun p : ℕ × ℝ ↦ (p.1 : ℝ) ^ 2)
      ((walkStepLaw μZ).map (fun ω ↦ (lindleyWalkCycleLen ω, lindleyWalkCycleMax ω))) := by
    rw [integrable_map_measure hmeas_fst_sq.aestronglyMeasurable
      (measurable_lindleyWalkCycleLen.prodMk measurable_lindleyWalkCycleMax).aemeasurable]
    exact hwalk
  rw [← hlaw_pair.map_eq, integrable_map_measure hmeas_fst_sq.aestronglyMeasurable
    ((measurable_lindleyCycleLen measurable_pi_apply (k + 1)).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply (k + 1))).aemeasurable] at hmap_walk
  exact hmap_walk

end StoppedWalkSecondMoment

/-! ### 2. Uniform $M/G/1$ Cycle Second-Moment Bound across Compact Arrival-Rate Intervals -/

section MG1UniformSecondMoment

/-- Under a probability service-time law $\mu_S$ with $\mathrm{id} \in L^2(\mu_S)$ and arrival rate
$\lambda > 0$, the $M/G/1$ increment law `mg1IncrementLaw lam μS` satisfies
$\mathrm{id} \in L^2(\mu_{\mathrm{inc}}(\lambda, \mu_S))$. -/
theorem memLp_two_mg1IncrementLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) {lam : ℝ} (hlam : 0 < lam) :
    MemLp id 2 (mg1IncrementLaw lam μS) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, mg1IncrementLaw_def]
  simp only [id_eq]
  rw [integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) _)
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2).aemeasurable]
  have hS_sq : Integrable (fun s : ℝ ↦ s ^ 2) μS :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hS2
  have hE_sq : Integrable (fun a : ℝ ↦ a ^ 2) (expMeasure lam) :=
    integrable_pow_expMeasure hlam 2
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * p.2 ^ 2)
      (μS.prod (expMeasure lam)) :=
    ((hS_sq.comp_fst (expMeasure lam)).const_mul 2).add ((hE_sq.comp_snd μS).const_mul 2)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (p.1 + p.2)]

/-- When $\mu_S((-\infty, 0)) = 0$, the $M/G/1$ traffic intensity
`mg1TrafficIntensity lam μS` is monotone in $\lambda$. -/
theorem mg1TrafficIntensity_mono_of_Iio_zero {μS : Measure ℝ} (hsupp : μS (Set.Iio 0) = 0)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    mg1TrafficIntensity lam₁ μS ≤ mg1TrafficIntensity lam₂ μS := by
  have hnn : 0 ≤ ∫ s, s ∂μS := by
    refine integral_nonneg_of_ae ?_
    change ∀ᵐ s ∂μS, 0 ≤ s
    rw [ae_iff, show {s : ℝ | ¬ (0 : ℝ) ≤ s} = Set.Iio 0 by ext s; simp]
    exact hsupp
  rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def]
  exact mul_le_mul_of_nonneg_right hle hnn

private lemma map_coupledMG1Increment {μS : Measure ℝ}
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    (μS.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ max 0 p.1 - lam⁻¹ * max 0 p.2) =
      mg1IncrementLaw lam μS := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmapS : μS.map (fun s : ℝ ↦ max 0 s) = μS := by
    have hae : (fun s : ℝ ↦ max 0 s) =ᵐ[μS] id := by
      have hnn : ∀ᵐ s ∂μS, 0 ≤ s := by
        rw [ae_iff, show {s : ℝ | ¬ (0 : ℝ) ≤ s} = Set.Iio 0 by ext s; simp]
        exact hsupp
      filter_upwards [hnn] with s hs
      exact max_eq_right hs
    exact (Measure.map_congr hae).trans Measure.map_id
  have hmapE : (expMeasure 1).map (fun e : ℝ ↦ lam⁻¹ * max 0 e) = expMeasure lam := by
    have hae : (fun e : ℝ ↦ lam⁻¹ * max 0 e) =ᵐ[expMeasure 1] (lam⁻¹ * ·) := by
      filter_upwards [ae_pos_expMeasure 1] with e he
      rw [max_eq_right he.le]
    rw [Measure.map_congr hae, expMeasure_map_const_mul (inv_pos.mpr hlam), div_inv_eq_mul,
      one_mul]
  have hprod : (μS.prod (expMeasure 1)).map
      (Prod.map (fun s : ℝ ↦ max 0 s) (fun e : ℝ ↦ lam⁻¹ * max 0 e)) =
        μS.prod (expMeasure lam) := by
    rw [← Measure.map_prod_map μS (expMeasure 1) (by fun_prop) (by fun_prop), hmapS, hmapE]
  rw [mg1IncrementLaw_def, ← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Uniform $M/G/1$ cycle second-moment bound across compact arrival-rate intervals**: for a
nonnegative service-time probability distribution $\mu_S$ with $\mathrm{id} \in L^2(\mu_S)$, a
compact arrival-rate interval $[\lambda_{\min}, \lambda_{\max}] \subseteq (0, \infty)$ satisfying
$\rho(\lambda_{\max}, \mu_S) < 1$, and any $w \ge 0$, there exists $C > 0$ such that for all
$\lambda \in [\lambda_{\min}, \lambda_{\max}]$ and all $w_0 \in [0, w]$, the squared initial
regeneration cycle length $W_0^2$ is integrable under
`markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw lam μS))` with integral at
most $C$. -/
theorem exists_mg1_lindleyCycleLen_sq_uniform_bound {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) {lamMin lamMax : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax)
    (hrho : mg1TrafficIntensity lamMax μS < 1) {w : ℝ} (hw : 0 ≤ w) :
    ∃ C > 0, ∀ (lam : ℝ) (hlam : lam ∈ Set.Icc lamMin lamMax),
      let _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
        isProbabilityMeasure_mg1IncrementLaw (hlamMin.trans_le hlam.1)
      ∀ w₀ ∈ Set.Icc 0 w,
        Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
          (markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw lam μS))) ∧
        ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
          ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw lam μS)) ≤ C := by
  have hlamMax : 0 < lamMax := hlamMin.trans_le hlamLe
  have _ : IsProbabilityMeasure (mg1IncrementLaw lamMax μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlamMax
  have hZMax2 : MemLp id 2 (mg1IncrementLaw lamMax μS) :=
    memLp_two_mg1IncrementLaw hS2 hlamMax
  have hZMax_neg : ∫ z, z ∂mg1IncrementLaw lamMax μS < 0 :=
    integral_id_mg1IncrementLaw_neg hlamMax (hS2.integrable one_le_two) hrho
  obtain ⟨C, hC_pos, hC_max⟩ := exists_lindleyCycleLen_sq_bound hZMax2 hZMax_neg hw
  refine ⟨C, hC_pos, fun lam hlam_mem ↦ ?_⟩
  dsimp only
  intro w₀ hw₀
  have hlam_pos : 0 < lam := hlamMin.trans_le hlam_mem.1
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam_pos
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν₁ : Measure (ℝ × ℝ) := μS.prod (expMeasure 1)
  let Pc : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν₁
  have hind_coord : iIndepFun (fun n (ω : ℕ → ℝ × ℝ) ↦ ω n) Pc :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  let stepFn (r : ℝ) (p : ℝ × ℝ) : ℝ := max 0 p.1 - r⁻¹ * max 0 p.2
  have hstep_meas (r : ℝ) : Measurable (stepFn r) := by fun_prop
  let pathFn (r : ℝ) (ω : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
    lindleyWait w₀ (fun j ↦ stepFn r (ω j)) (fun _ ↦ 0) n
  have hpath_meas (r : ℝ) : Measurable (pathFn r) := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const
      (fun k _ ↦ (hstep_meas r).comp (measurable_pi_apply k)) (fun _ _ ↦ measurable_const)
  have hpath_law {r : ℝ} (hr : 0 < r) [IsProbabilityMeasure (mg1IncrementLaw r μS)] :
      HasLaw (pathFn r)
        (markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw r μS))) Pc := by
    refine hasLaw_lindleyWait_markovChainLaw (X₀ := fun _ : ℕ → ℝ × ℝ ↦ w₀)
      (Z := fun n ω ↦ stepFn r (ω n)) measurable_const ⟨aemeasurable_const, by simp⟩
      (fun n ↦ (hstep_meas r).comp (measurable_pi_apply n))
      (hind_coord.comp (fun _ ↦ stepFn r) (fun _ ↦ hstep_meas r)) (fun n ↦ ?_)
      (indepFun_const_left w₀ _)
    refine ⟨((hstep_meas r).comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    have heval : Pc.map (fun ω : ℕ → ℝ × ℝ ↦ ω n) = ν₁ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₁) n).map_eq
    change Pc.map (stepFn r ∘ fun ω : ℕ → ℝ × ℝ ↦ ω n) = _
    rw [← Measure.map_map (hstep_meas r) (measurable_pi_apply n), heval]
    exact map_coupledMG1Increment hsupp hr
  have hlaw_lam := hpath_law hlam_pos
  have hlaw_max := hpath_law hlamMax
  have hae_fin : ∀ᵐ ω ∂Pc,
      Function.hittingAfter (pathFn lamMax ω) {0} 1 ≠ ⊤ := by
    have h1 := markovChainLaw_dirac_hittingAfter_zero_ne_top
      (hZMax2.integrable one_le_two) hZMax_neg w₀
    have hm := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℝ)) 1
    rw [← hlaw_max.map_eq, Measure.map_apply (hpath_meas lamMax) hm] at h1
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hm.preimage (hpath_meas lamMax))).mpr h1
  let g : (ℕ → ℝ) → ℝ := fun y ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2
  have hg_meas : Measurable g :=
    (measurable_from_top.comp (measurable_lindleyCycleLen measurable_pi_apply 0)).pow_const 2
  have hg_ofReal_meas : Measurable (fun y ↦ ENNReal.ofReal (g y)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hae_le : (fun ω ↦ ENNReal.ofReal (g (pathFn lam ω))) ≤ᵐ[Pc]
      fun ω ↦ ENNReal.ofReal (g (pathFn lamMax ω)) := by
    filter_upwards [hae_fin] with ω hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    obtain ⟨j, ⟨hj1, hjk⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := k)).mp hk.symm.le
    have hpath_le : pathFn lam ω j ≤ pathFn lamMax ω j := by
      refine lindleyWait_mono le_rfl (fun i _ ↦ ?_) (fun _ _ ↦ le_rfl)
      have hinv : lamMax⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam_pos hlam_mem.2
      have he_nn : 0 ≤ max 0 (ω i).2 := le_max_left 0 _
      have hmul : lamMax⁻¹ * max 0 (ω i).2 ≤ lam⁻¹ * max 0 (ω i).2 :=
        mul_le_mul_of_nonneg_right hinv he_nn
      simp only [stepFn]
      linarith
    have hlam_zero : pathFn lam ω j = 0 :=
      le_antisymm (hpath_le.trans (Set.mem_singleton_iff.mp hj0).le)
        (lindleyWait_nonneg hw₀.1 _ _ j)
    have hhit_lam : Function.hittingAfter (pathFn lam ω) {0} 1 ≤
        (k : WithTop ℕ) :=
      (Function.hittingAfter_le_of_mem (f := pathFn lam ω) (A := {0}) (t₀ := 1)
        hj1 (Set.mem_singleton_iff.mpr hlam_zero)).trans
        (WithTop.coe_le_coe.mpr hjk)
    have hregen_lam : lindleyRegenTimeWithTop (fun m (y : ℕ → ℝ) ↦ y m) 0 (pathFn lam ω) ≤
        (k : WithTop ℕ) := by
      rwa [lindleyRegenTimeWithTop_zero_eq_hittingAfter]
    have hlen_max : lindleyCycleLen (fun m (y : ℕ → ℝ) ↦ y m) 0 (pathFn lamMax ω) = k := by
      rw [lindleyCycleLen_zero, lindleyRegenTime_def, lindleyRegenTimeWithTop_zero_eq_hittingAfter,
        ← hk, WithTop.untopD_coe]
    have hlen_le : lindleyCycleLen (fun m (y : ℕ → ℝ) ↦ y m) 0 (pathFn lam ω) ≤
        lindleyCycleLen (fun m (y : ℕ → ℝ) ↦ y m) 0 (pathFn lamMax ω) := by
      rw [hlen_max, lindleyCycleLen_zero, lindleyRegenTime_def]
      cases hval : lindleyRegenTimeWithTop (fun m (y : ℕ → ℝ) ↦ y m) 0 (pathFn lam ω) with
      | top =>
        rw [hval] at hregen_lam
        exact absurd hregen_lam (not_le_of_gt (WithTop.coe_lt_top k))
      | coe r =>
        rw [hval] at hregen_lam
        simp only [WithTop.untopD_coe]
        exact WithTop.coe_le_coe.mp hregen_lam
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hlen_le) 2)
  obtain ⟨hmax_int, hmax_le⟩ := hC_max w₀ hw₀
  have hmax_lint : ∫⁻ y, ENNReal.ofReal (g y)
      ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw lamMax μS)) ≤
        ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmax_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmax_le
  have hlam_lint : ∫⁻ y, ENNReal.ofReal (g y)
      ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw lam μS)) ≤
        ENNReal.ofReal C := by
    rw [← hlaw_lam.map_eq, lintegral_map hg_ofReal_meas (hpath_meas lam)]
    refine (lintegral_mono_ae hae_le).trans ?_
    rw [← lintegral_map hg_ofReal_meas (hpath_meas lamMax), hlaw_max.map_eq]
    exact hmax_lint
  exact integrable_and_integral_le_of_lintegral_ofReal_le hC_pos.le hg_meas
    (fun _ ↦ sq_nonneg _) hlam_lint

end MG1UniformSecondMoment

/-! ### 3. Concrete Deterministic, $M/M/1$, and $M/D/1$ Witnesses -/

section Witnesses

private lemma markovChainLaw_dirac_zero_dirac_neg_one :
    markovChainLaw (Measure.dirac (0 : ℝ)) (lindleyKernel (Measure.dirac (-1 : ℝ))) =
      Measure.dirac (fun _ : ℕ ↦ (0 : ℝ)) := by
  let Φ : WalkStepSpace → ℕ → ℝ := fun ω n ↦ lindleyWait 0 ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  rw [← (hasLaw_lindleyWait_zero_markovChainLaw (Measure.dirac (-1 : ℝ))).map_eq, walkStepLaw_dirac]
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, Measure.dirac_apply' _ (hs.preimage hΦ_meas),
    Measure.dirac_apply' _ hs]
  have hΦ0 : Φ (fun _ : ℕ ↦ (-1 : ℝ)) = fun _ : ℕ ↦ (0 : ℝ) := by
    ext n
    exact lindleyWait_const_of_ge (by norm_num : (-1 : ℝ) ≤ 0) n
  by_cases h0 : (fun _ : ℕ ↦ (0 : ℝ)) ∈ s
  · have hpre : (fun _ : ℕ ↦ (-1 : ℝ)) ∈ Φ ⁻¹' s := by rwa [Set.mem_preimage, hΦ0]
    rw [Set.indicator_of_mem hpre, Set.indicator_of_mem h0]; rfl
  · have hpre : (fun _ : ℕ ↦ (-1 : ℝ)) ∉ Φ ⁻¹' s := by rwa [Set.mem_preimage, hΦ0]
    rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem h0]

private lemma lindleyCycleLen_zero_const_zero :
    lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 (fun _ : ℕ ↦ (0 : ℝ)) = 1 := by
  have hhit : Function.hittingAfter (fun _ : ℕ ↦ (0 : ℝ)) {0} 1 = 1 :=
    le_antisymm
      (Function.hittingAfter_le_of_mem (f := fun _ : ℕ ↦ (0 : ℝ)) (A := {0}) (t₀ := 1)
        le_rfl rfl)
      (Function.start_le_hittingAfter (fun _ : ℕ ↦ (0 : ℝ)) {0} 1)
  rw [lindleyCycleLen_zero, lindleyRegenTime_def, lindleyRegenTimeWithTop_zero_eq_hittingAfter,
    hhit]
  rfl

/-- Concrete base-case witness: for deterministic negative increment law $\mu_Z = \delta_{-1}$
starting at $w_0 = 0$, the initial regeneration cycle length equals $1$ almost surely. -/
theorem ae_lindleyCycleLen_zero_dirac_neg_one :
    ∀ᵐ y ∂markovChainLaw (Measure.dirac 0) (lindleyKernel (Measure.dirac (-1 : ℝ))),
      lindleyCycleLen (fun n y ↦ y n) 0 y = 1 := by
  have hmeas : MeasurableSet {y : ℕ → ℝ | lindleyCycleLen (fun n y ↦ y n) 0 y = 1} :=
    (measurable_lindleyCycleLen measurable_pi_apply 0) (measurableSet_singleton 1)
  rw [markovChainLaw_dirac_zero_dirac_neg_one, ae_dirac_iff hmeas]
  exact lindleyCycleLen_zero_const_zero

/-- Concrete base-case witness: for deterministic negative increment law $\mu_Z = \delta_{-1}$
starting at $w_0 = 0$, the second moment of the initial regeneration cycle length equals $1$. -/
theorem integral_lindleyCycleLen_sq_dirac_neg_one :
    ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
      ∂markovChainLaw (Measure.dirac 0) (lindleyKernel (Measure.dirac (-1 : ℝ))) = 1 := by
  rw [markovChainLaw_dirac_zero_dirac_neg_one,
    integral_dirac (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2),
    lindleyCycleLen_zero_const_zero]
  norm_num

/-- Concrete subcritical $M/M/1$ witness: for exponential service times $\mu_S = \mathrm{Exp}(2)$,
arrival rates $\lambda \in [\frac{1}{2}, 1]$ (with $\rho(1, \mathrm{Exp}(2)) = \frac{1}{2} < 1$),
and initial workloads $w_0 \in [0, 1]$, the initial regeneration cycle length admits a uniform
second-moment bound. -/
theorem exists_mg1_lindleyCycleLen_sq_uniform_bound_expMeasure :
    let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
    ∃ C > 0, ∀ (lam : ℝ) (hlam : lam ∈ Set.Icc (1 / 2 : ℝ) 1),
      let _ : IsProbabilityMeasure (mg1IncrementLaw lam (expMeasure 2)) :=
        isProbabilityMeasure_mg1IncrementLaw ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlam.1)
      ∀ w₀ ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
          (markovChainLaw (Measure.dirac w₀)
            (lindleyKernel (mg1IncrementLaw lam (expMeasure 2)))) ∧
        ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
          ∂markovChainLaw (Measure.dirac w₀)
            (lindleyKernel (mg1IncrementLaw lam (expMeasure 2))) ≤ C := by
  dsimp only
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  have hsupp : expMeasure 2 (Set.Iio 0) = 0 := by
    rw [show (Set.Iio (0 : ℝ)) = {a : ℝ | ¬ (0 : ℝ) ≤ a} by ext a; simp, ← ae_iff]
    filter_upwards [ae_pos_expMeasure 2] with x hx
    exact hx.le
  have hrho : mg1TrafficIntensity 1 (expMeasure 2) < 1 := by
    rw [mg1TrafficIntensity_expMeasure (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact exists_mg1_lindleyCycleLen_sq_uniform_bound hsupp
    (memLp_id_expMeasure (by norm_num)) (by norm_num) (by norm_num) hrho (by norm_num)

/-- Concrete subcritical $M/D/1$ witness: for deterministic service time $\mu_S = \delta_{1/2}$,
arrival rates $\lambda \in [\frac{1}{2}, 1]$ (with $\rho(1, \delta_{1/2}) = \frac{1}{2} < 1$),
and initial workloads $w_0 \in [0, 1]$, the initial regeneration cycle length admits a uniform
second-moment bound. -/
theorem exists_mg1_lindleyCycleLen_sq_uniform_bound_dirac :
    ∃ C > 0, ∀ (lam : ℝ) (hlam : lam ∈ Set.Icc (1 / 2 : ℝ) 1),
      let _ : IsProbabilityMeasure (mg1IncrementLaw lam (Measure.dirac (1 / 2 : ℝ))) :=
        isProbabilityMeasure_mg1IncrementLaw ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlam.1)
      ∀ w₀ ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
          (markovChainLaw (Measure.dirac w₀)
            (lindleyKernel (mg1IncrementLaw lam (Measure.dirac (1 / 2 : ℝ))))) ∧
        ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
          ∂markovChainLaw (Measure.dirac w₀)
            (lindleyKernel (mg1IncrementLaw lam (Measure.dirac (1 / 2 : ℝ)))) ≤ C := by
  have hsupp : Measure.dirac (1 / 2 : ℝ) (Set.Iio 0) = 0 := by simp
  have hS2 : MemLp id 2 (Measure.dirac (1 / 2 : ℝ)) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact integrable_dirac (by norm_num)
  have hrho : mg1TrafficIntensity 1 (Measure.dirac (1 / 2 : ℝ)) < 1 := by
    rw [mg1TrafficIntensity_dirac]
    norm_num
  exact exists_mg1_lindleyCycleLen_sq_uniform_bound hsupp hS2
    (by norm_num) (by norm_num) hrho (by norm_num)

end Witnesses

end ProbabilityTheory

end
