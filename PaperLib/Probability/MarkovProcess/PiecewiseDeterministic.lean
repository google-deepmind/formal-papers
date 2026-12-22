module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Renewal.Exponential.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise Deterministic Markov Processes, Trajectory Invariance, and Thinning

This module develops foundational definitions and structural theorems for Piecewise Deterministic
Markov Processes (PDMPs) in the sense of Davis (1984) on product state spaces
$E = \mathcal{X} \times K$, together with càdlàg path regularity, two-mechanism convex-combination
Markov transition kernels, Lewis–Shedler Poisson thinning acceptance probabilities, and canonical
Poisson-thinning probability spaces with almost-sure non-explosion.

## Main declarations

- `ProbabilityTheory.PDMPCharacteristic`:
  characteristic triplet $(\phi, \lambda, Q)$ consisting of a family of forward flows
  $\phi_k \colon \mathbb{R} \to \mathcal{X} \to \mathcal{X}$, a measurable non-negative jump rate
  $\lambda \colon \mathcal{X} \times K \to \mathbb{R}$, and a transition Markov kernel
  $Q$ on $\mathcal{X} \times K$.
- `ProbabilityTheory.IsProperPDMPKernel`:
  no-self-jump condition $Q(z, \{z\}) = 0$ for every state $z \in \mathcal{X} \times K$.
- `ProbabilityTheory.pdmpSurvival`, `ProbabilityTheory.pdmpSurvival_zero`,
  `ProbabilityTheory.pdmpSurvival_le_one`, `ProbabilityTheory.exp_neg_mul_le_pdmpSurvival`:
  inter-jump survival function $\exp(-\int_0^t \lambda(\phi_k(s, x), k)\,ds)$ and uniform
  exponential lower bound under a bounded jump rate.
- `ProbabilityTheory.pdmpIntervalIndex`, `ProbabilityTheory.pdmpTrajectory`,
  `ProbabilityTheory.isCadlag_pdmpTrajectory`, `ProbabilityTheory.pdmpIterateStates`,
  `ProbabilityTheory.pdmpIterateStates_mem`, `ProbabilityTheory.pdmpTrajectory_mem_of_invariant`,
  `ProbabilityTheory.pdmpTrajectory_conserved`:
  piecewise deterministic sample-path evaluation on inter-jump intervals $[T_i, T_{i+1})$,
  càdlàg regularity on $\mathbb{R}_{\ge 0}$, and general invariance and conservation theorems along
  hybrid trajectories.
- `ProbabilityTheory.Kernel.twoMechanismKernel`,
  `ProbabilityTheory.Kernel.isMarkovKernel_twoMechanismKernel`,
  `ProbabilityTheory.lewisShedlerAcceptProb`,
  `ProbabilityTheory.pdmpThinningMeasure`,
  `ProbabilityTheory.ae_strictMono_and_tendsto_pdmpCandidateTime`:
  state-dependent two-mechanism Dirac mixture Markov kernel, Lewis–Shedler thinning acceptance
  probability, and canonical Poisson-thinning product probability measure with almost-sure
  non-explosion of candidate event times.

## References

* Jonas Mayr, Amira Meddah, Irene Tubikanec, *Stochastic compliance/evasion dynamics in tax
  models: a piecewise deterministic Markov process approach*, arXiv:2605.23919 (2026) (source
  licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

public section

namespace ProbabilityTheory

universe u v

/-- Characteristic triplet $(\phi, \lambda, Q)$ of a Piecewise Deterministic Markov Process
(PDMP) on a product state space $\mathcal{X} \times K$ without boundary-induced jumps:
a mode-indexed forward flow $\phi_k(t, x)$, a measurable non-negative jump rate $\lambda(x, k)$,
and a Markov transition kernel $Q$ on $\mathcal{X} \times K$. -/
structure PDMPCharacteristic (𝒳 : Type u) (K : Type v) [MeasurableSpace 𝒳]
    [MeasurableSpace K] where
  /-- Mode-indexed deterministic forward flow $\phi_k(t, x)$. -/
  flow : K → ℝ → 𝒳 → 𝒳
  /-- Identity at elapsed time $t = 0$. -/
  flow_zero : ∀ (k : K) (x : 𝒳), flow k 0 x = x
  /-- Forward semigroup property $\phi_k(s + t, x) = \phi_k(t, \phi_k(s, x))$ for $s, t \ge 0$. -/
  flow_add : ∀ (k : K) (s t : ℝ) (x : 𝒳),
    0 ≤ s → 0 ≤ t → flow k (s + t) x = flow k t (flow k s x)
  /-- State-dependent jump intensity $\lambda(x, k) \ge 0$. -/
  rate : 𝒳 × K → ℝ
  /-- Measurability of the jump intensity. -/
  rate_measurable : Measurable rate
  /-- Non-negativity of the jump intensity. -/
  rate_nonneg : ∀ z : 𝒳 × K, 0 ≤ rate z
  /-- Post-jump transition kernel $Q(z, \cdot)$. -/
  kernel : Kernel (𝒳 × K) (𝒳 × K)
  /-- Markov property of the transition kernel. -/
  isMarkovKernel : IsMarkovKernel kernel

attribute [instance] PDMPCharacteristic.isMarkovKernel

/-- A transition kernel $Q$ on $E$ satisfies the no-self-jump condition if every jump alters the
state almost surely, i.e., $Q(z, \{z\}) = 0$ for all $z \in E$. -/
def IsProperPDMPKernel {E : Type u} [MeasurableSpace E] (Q : Kernel E E) : Prop :=
  ∀ z : E, Q z {z} = 0

@[simp, grind =]
theorem isProperPDMPKernel_iff {E : Type u} [MeasurableSpace E] (Q : Kernel E E) :
    IsProperPDMPKernel Q ↔ ∀ z : E, Q z {z} = 0 :=
  Iff.rfl

/-- Inter-jump survival function
$S(z, t) = \exp\bigl(-\int_0^t \lambda(\phi_k(s, x), k)\,ds\bigr)$ of the waiting time until
the next jump starting from $z = (x, k)$. -/
noncomputable def pdmpSurvival {𝒳 : Type u} {K : Type v} (rate : 𝒳 × K → ℝ)
    (flow : K → ℝ → 𝒳 → 𝒳) (z : 𝒳 × K) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, rate (flow z.2 s z.1, z.2))

theorem pdmpSurvival_def {𝒳 : Type u} {K : Type v} (rate : 𝒳 × K → ℝ)
    (flow : K → ℝ → 𝒳 → 𝒳) (z : 𝒳 × K) (t : ℝ) :
    pdmpSurvival rate flow z t = Real.exp (-∫ s in (0 : ℝ)..t, rate (flow z.2 s z.1, z.2)) := by
  unfold pdmpSurvival
  rfl

/-- At elapsed time $t = 0$, the inter-jump survival probability equals $1$. -/
@[simp]
theorem pdmpSurvival_zero {𝒳 : Type u} {K : Type v} (rate : 𝒳 × K → ℝ)
    (flow : K → ℝ → 𝒳 → 𝒳) (z : 𝒳 × K) :
    pdmpSurvival rate flow z 0 = 1 := by
  simp [pdmpSurvival]

/-- The inter-jump survival function is strictly positive everywhere. -/
theorem pdmpSurvival_pos {𝒳 : Type u} {K : Type v} (rate : 𝒳 × K → ℝ)
    (flow : K → ℝ → 𝒳 → 𝒳) (z : 𝒳 × K) (t : ℝ) :
    0 < pdmpSurvival rate flow z t :=
  Real.exp_pos _

/-- When the jump rate is non-negative, the inter-jump survival function is at most $1$ for all
$t \ge 0$. -/
theorem pdmpSurvival_le_one {𝒳 : Type u} {K : Type v} {rate : 𝒳 × K → ℝ}
    (hrate : ∀ w, 0 ≤ rate w) (flow : K → ℝ → 𝒳 → 𝒳) (z : 𝒳 × K) {t : ℝ} (ht : 0 ≤ t) :
    pdmpSurvival rate flow z t ≤ 1 := by
  rw [pdmpSurvival, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact intervalIntegral.integral_nonneg ht (fun s _ ↦ hrate _)

/-- When the jump rate along the flow is integrable on $[0, t]$ and bounded above by
$\bar{\Lambda}$, the inter-jump survival probability is bounded below by $e^{-\bar{\Lambda} t}$. -/
theorem exp_neg_mul_le_pdmpSurvival {𝒳 : Type u} {K : Type v} {rate : 𝒳 × K → ℝ}
    {flow : K → ℝ → 𝒳 → 𝒳} {z : 𝒳 × K} {t Λbar : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun s ↦ rate (flow z.2 s z.1, z.2)) volume 0 t)
    (hbound : ∀ s ∈ Icc (0 : ℝ) t, rate (flow z.2 s z.1, z.2) ≤ Λbar) :
    Real.exp (-Λbar * t) ≤ pdmpSurvival rate flow z t := by
  rw [pdmpSurvival, Real.exp_le_exp]
  have hle : (∫ s in (0 : ℝ)..t, rate (flow z.2 s z.1, z.2)) ≤ ∫ _ in (0 : ℝ)..t, Λbar :=
    intervalIntegral.integral_mono_on ht hint intervalIntegrable_const hbound
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  linarith

section Trajectory

/-- Whenever a jump-time sequence diverges to $+\infty$, only finitely many jump times lie in
$(-\infty, t]$ for every $t \in \mathbb{R}$. -/
theorem finite_jumpTimes_le_of_tendsto {T : ℕ → ℝ} (hT_tendsto : Tendsto T atTop atTop)
    (t : ℝ) :
    {i : ℕ | T (i + 1) ≤ t}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hT_tendsto (t + 1))
  refine (finite_Iio N).subset fun i (hi : T (i + 1) ≤ t) ↦ ?_
  change i < N
  by_contra! hge
  have := hN (i + 1) (by omega)
  linarith

/-- Given a strictly increasing unbounded sequence of jump times $T_0 = 0 < T_1 < T_2 < \cdots$,
every time $t \ge 0$ lies in a unique inter-jump interval $[T_i, T_{i+1})$. -/
theorem existsUnique_pdmpInterval {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃! i : ℕ, T i ≤ t ∧ t < T (i + 1) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hT_tendsto (t + 1)).exists
  have hstep : ∀ M : ℕ, t < T M → ∃ i : ℕ, T i ≤ t ∧ t < T (i + 1) := by
    intro M
    induction M with
    | zero => intro h0; linarith
    | succ k ih =>
      intro hlt
      by_cases hk : t < T k
      · exact ih hk
      · exact ⟨k, not_lt.mp hk, hlt⟩
  obtain ⟨i, hi1, hi2⟩ := hstep N (by linarith)
  refine ⟨i, ⟨hi1, hi2⟩, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : T (j + 1) ≤ T i := hT_mono.monotone (Nat.succ_le_of_lt hlt)
    linarith
  · have : T (i + 1) ≤ T j := hT_mono.monotone (Nat.succ_le_of_lt hgt)
    linarith

/-- Unique inter-jump interval index $i \in \mathbb{N}$ such that $T_i \le t < T_{i+1}$,
defaulting to $0$ when $t < T_0$ or no such index exists. -/
noncomputable def pdmpIntervalIndex (T : ℕ → ℝ) (t : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ i : ℕ, T i ≤ t ∧ t < T (i + 1) then Nat.find h else 0

/-- For a strictly increasing unbounded jump-time sequence starting at $T_0 = 0$, the index
`pdmpIntervalIndex T t` brackets every $t \ge 0$ inside $[T_i, T_{i+1})$. -/
theorem pdmpIntervalIndex_spec {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    T (pdmpIntervalIndex T t) ≤ t ∧ t < T (pdmpIntervalIndex T t + 1) := by
  classical
  have hex : ∃ i : ℕ, T i ≤ t ∧ t < T (i + 1) :=
    (existsUnique_pdmpInterval hT0 hT_mono hT_tendsto ht).exists
  have hidx : pdmpIntervalIndex T t = Nat.find hex := by
    simp only [pdmpIntervalIndex, hex, ↓reduceDIte]
  rw [hidx]
  exact Nat.find_spec hex

/-- Whenever $t \in [T_i, T_{i+1})$ for a strictly increasing unbounded jump-time sequence with
$T_0 = 0$, `pdmpIntervalIndex T t` equals $i$. -/
theorem pdmpIntervalIndex_eq_of_mem_Ico {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) {i : ℕ} {t : ℝ}
    (ht1 : T i ≤ t) (ht2 : t < T (i + 1)) :
    pdmpIntervalIndex T t = i := by
  have ht0 : 0 ≤ t := le_trans (hT0 ▸ hT_mono.monotone (Nat.zero_le i)) ht1
  exact (existsUnique_pdmpInterval hT0 hT_mono hT_tendsto ht0).unique
    (pdmpIntervalIndex_spec hT0 hT_mono hT_tendsto ht0) ⟨ht1, ht2⟩

/-- Measurability of the active inter-jump interval index $\omega \mapsto i(\omega, t)$ when each
jump time $\omega \mapsto T_i(\omega)$ is measurable. -/
theorem measurable_pdmpIntervalIndex {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℕ → ℝ}
    (hT : ∀ i : ℕ, Measurable (fun ω ↦ T ω i)) (t : ℝ) :
    Measurable (fun ω ↦ pdmpIntervalIndex (T ω) t) := by
  classical
  let P : Ω → ℕ → Prop := fun ω k ↦
    (T ω k ≤ t ∧ t < T ω (k + 1)) ∨ ¬ ∃ i : ℕ, T ω i ≤ t ∧ t < T ω (i + 1)
  have hP_ex : ∀ ω : Ω, ∃ k : ℕ, P ω k := by
    intro ω
    by_cases hex : ∃ i : ℕ, T ω i ≤ t ∧ t < T ω (i + 1)
    · rcases hex with ⟨i, hi⟩
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr hex⟩
  have hP_meas : ∀ k : ℕ, MeasurableSet {ω : Ω | P ω k} := by
    have hex_meas : MeasurableSet {ω : Ω | ∃ i : ℕ, T ω i ≤ t ∧ t < T ω (i + 1)} := by
      have heq : {ω : Ω | ∃ i : ℕ, T ω i ≤ t ∧ t < T ω (i + 1)} =
          ⋃ i : ℕ, ({ω : Ω | T ω i ≤ t} ∩ {ω : Ω | t < T ω (i + 1)}) := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦
        (measurableSet_le (hT i) measurable_const).inter
          (measurableSet_lt measurable_const (hT (i + 1)))
    intro k
    exact ((measurableSet_le (hT k) measurable_const).inter
      (measurableSet_lt measurable_const (hT (k + 1)))).union hex_meas.compl
  have heq : (fun ω : Ω ↦ pdmpIntervalIndex (T ω) t) = fun ω ↦ Nat.find (hP_ex ω) := by
    ext ω
    by_cases hex : ∃ i : ℕ, T ω i ≤ t ∧ t < T ω (i + 1)
    · have hidx : pdmpIntervalIndex (T ω) t = Nat.find hex := by
        simp only [pdmpIntervalIndex, hex, ↓reduceDIte]
      rw [hidx]
      apply le_antisymm
      · refine Nat.find_min' hex ?_
        rcases Nat.find_spec (hP_ex ω) with h1 | hnot
        · exact h1
        · exact (hnot hex).elim
      · exact Nat.find_min' (hP_ex ω) (Or.inl (Nat.find_spec hex))
    · have hidx : pdmpIntervalIndex (T ω) t = 0 := by
        simp only [pdmpIntervalIndex, hex, ↓reduceDIte]
      rw [hidx]
      symm
      rw [Nat.find_eq_zero]
      exact Or.inr hex
  rw [heq]
  exact measurable_find hP_ex hP_meas

/-- Piecewise deterministic trajectory
$Z(t) = (\phi_{k_i}(t - T_i, x_i), k_i)$ for $t \in [T_i, T_{i+1})$ constructed from a flow
$\phi$, jump times $(T_i)_{i \ge 0}$, and post-jump states $(x_i, k_i)_{i \ge 0}$. -/
noncomputable def pdmpTrajectory {𝒳 : Type u} {K : Type v} (flow : K → ℝ → 𝒳 → 𝒳)
    (T : ℕ → ℝ) (states : ℕ → 𝒳 × K) (t : ℝ) : 𝒳 × K :=
  let i := pdmpIntervalIndex T t
  (flow (states i).2 (t - T i) (states i).1, (states i).2)

theorem pdmpTrajectory_def {𝒳 : Type u} {K : Type v} (flow : K → ℝ → 𝒳 → 𝒳)
    (T : ℕ → ℝ) (states : ℕ → 𝒳 × K) (t : ℝ) :
    pdmpTrajectory flow T states t =
      let i := pdmpIntervalIndex T t
      (flow (states i).2 (t - T i) (states i).1, (states i).2) := by
  unfold pdmpTrajectory
  rfl

/-- On each inter-jump interval $[T_i, T_{i+1})$, `pdmpTrajectory` evaluates to
$(\phi_{k_i}(t - T_i, x_i), k_i)$. -/
theorem pdmpTrajectory_of_mem_Ico {𝒳 : Type u} {K : Type v} (flow : K → ℝ → 𝒳 → 𝒳)
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    (states : ℕ → 𝒳 × K) {i : ℕ} {t : ℝ} (ht1 : T i ≤ t) (ht2 : t < T (i + 1)) :
    pdmpTrajectory flow T states t = (flow (states i).2 (t - T i) (states i).1, (states i).2) := by
  simp [pdmpTrajectory, pdmpIntervalIndex_eq_of_mem_Ico hT0 hT_mono hT_tendsto ht1 ht2]

/-- At each jump time $T_i$, `pdmpTrajectory` equals the post-jump state $(x_i, k_i)$ whenever
$\phi_k(0, x) = x$. -/
theorem pdmpTrajectory_jumpTime {𝒳 : Type u} {K : Type v} {flow : K → ℝ → 𝒳 → 𝒳}
    (hflow0 : ∀ k x, flow k 0 x = x) {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) (states : ℕ → 𝒳 × K) (i : ℕ) :
    pdmpTrajectory flow T states (T i) = states i := by
  rw [pdmpTrajectory_of_mem_Ico flow hT0 hT_mono hT_tendsto states le_rfl
    (hT_mono (Nat.lt_succ_self i))]
  simp [hflow0]

private lemma nhdsLT_zero_nnreal_eq_bot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
  rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]

/-- Whenever $s \mapsto \phi_k(s, x)$ is continuous on $[0, \infty)$ for every mode $k$ and
state $x$, and the jump times satisfy $T_0 = 0$, strict monotonicity, and $T_i \to +\infty$,
the piecewise deterministic trajectory $t \mapsto Z(t)$ is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_pdmpTrajectory {𝒳 : Type u} {K : Type v} [TopologicalSpace 𝒳]
    [TopologicalSpace K] {flow : K → ℝ → 𝒳 → 𝒳}
    (hflow_cont : ∀ (k : K) (x : 𝒳), ContinuousOn (fun s ↦ flow k s x) (Ici 0))
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    (states : ℕ → 𝒳 × K) :
    IsCadlag (fun t : ℝ≥0 ↦ pdmpTrajectory flow T states (t : ℝ)) where
  isRightContinuous t := by
    set i := pdmpIntervalIndex T (t : ℝ)
    have hi := pdmpIntervalIndex_spec hT0 hT_mono hT_tendsto (NNReal.coe_nonneg t)
    have hhi1 : T i ≤ (t : ℝ) := hi.1
    have hhi2 : (t : ℝ) < T (i + 1) := hi.2
    let b : ℝ≥0 := Real.toNNReal (T (i + 1))
    have htb : t < b := by
      have hpos : 0 ≤ T (i + 1) := (NNReal.coe_nonneg t).trans hhi2.le
      exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hpos]; exact hhi2)
    have hcont_seg : Continuous
        (fun u : ℝ≥0 ↦ (flow (states i).2 (max ((u : ℝ) - T i) 0) (states i).1, (states i).2)) := by
      have harg : Continuous (fun u : ℝ≥0 ↦ max ((u : ℝ) - T i) 0) :=
        (NNReal.continuous_coe.sub continuous_const).max continuous_const
      have h1 : Continuous (fun u : ℝ≥0 ↦
          flow (states i).2 (max ((u : ℝ) - T i) 0) (states i).1) :=
        (hflow_cont (states i).2 (states i).1).comp_continuous harg (fun u ↦ le_max_right _ _)
      exact h1.prodMk continuous_const
    have hlim : Tendsto
        (fun u : ℝ≥0 ↦ (flow (states i).2 (max ((u : ℝ) - T i) 0) (states i).1, (states i).2))
        (𝓝[>] t) (𝓝 (pdmpTrajectory flow T states (t : ℝ))) := by
      have hval : (flow (states i).2 (max ((t : ℝ) - T i) 0) (states i).1, (states i).2) =
          pdmpTrajectory flow T states (t : ℝ) := by
        rw [pdmpTrajectory_of_mem_Ico flow hT0 hT_mono hT_tendsto states hhi1 hhi2,
          max_eq_left (sub_nonneg.mpr hhi1)]
      rw [← hval]
      exact hcont_seg.continuousAt.continuousWithinAt
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htb] with u hu
    have hu1 : T i ≤ (u : ℝ) := hhi1.trans (NNReal.coe_lt_coe.mpr hu.1).le
    have hu2 : (u : ℝ) < T (i + 1) := by
      have hpos : 0 ≤ T (i + 1) := (NNReal.coe_nonneg t).trans hhi2.le
      exact (NNReal.coe_lt_coe.mpr hu.2).trans_eq (Real.coe_toNNReal _ hpos)
    rw [pdmpTrajectory_of_mem_Ico flow hT0 hT_mono hT_tendsto states hu1 hu2,
      max_eq_left (sub_nonneg.mpr hu1)]
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · exact ⟨pdmpTrajectory flow T states 0, by rw [nhdsLT_zero_nnreal_eq_bot]; exact tendsto_bot⟩
    · set i := pdmpIntervalIndex T (t : ℝ)
      have hi : T i ≤ (t : ℝ) ∧ (t : ℝ) < T (i + 1) :=
        pdmpIntervalIndex_spec hT0 hT_mono hT_tendsto (NNReal.coe_nonneg t)
      rcases eq_or_lt_of_le hi.1 with h_eq | h_lt
      · have hi_pos : 0 < i := by
          by_contra! hi0
          have hi_zero : i = 0 := Nat.le_zero.mp hi0
          have ht0 : (t : ℝ) = 0 := by rw [← h_eq, hi_zero, hT0]
          exact (NNReal.coe_pos.mpr ht_pos).ne' ht0
        let m := i - 1
        have hm_succ : m + 1 = i := Nat.sub_add_cancel hi_pos
        have hTm_lt : T m < (t : ℝ) := by
          rw [← h_eq, ← hm_succ]
          exact hT_mono (Nat.lt_succ_self m)
        have hTm_nn : 0 ≤ T m := hT0 ▸ hT_mono.monotone (Nat.zero_le m)
        let a : ℝ≥0 := Real.toNNReal (T m)
        have hat : a < t :=
          NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hTm_nn]; exact hTm_lt)
        have hcont_seg : Continuous
            (fun u : ℝ≥0 ↦
              (flow (states m).2 (max ((u : ℝ) - T m) 0) (states m).1, (states m).2)) := by
          have harg : Continuous (fun u : ℝ≥0 ↦ max ((u : ℝ) - T m) 0) :=
            (NNReal.continuous_coe.sub continuous_const).max continuous_const
          exact ((hflow_cont (states m).2 (states m).1).comp_continuous harg
            (fun u ↦ le_max_right _ _)).prodMk continuous_const
        refine ⟨(flow (states m).2 ((t : ℝ) - T m) (states m).1, (states m).2), ?_⟩
        have hlim : Tendsto
            (fun u : ℝ≥0 ↦
              (flow (states m).2 (max ((u : ℝ) - T m) 0) (states m).1, (states m).2))
            (𝓝[<] t)
            (𝓝 (flow (states m).2 ((t : ℝ) - T m) (states m).1, (states m).2)) := by
          have hval :
              (flow (states m).2 (max ((t : ℝ) - T m) 0) (states m).1, (states m).2) =
              (flow (states m).2 ((t : ℝ) - T m) (states m).1, (states m).2) := by
            rw [max_eq_left (sub_nonneg.mpr hTm_lt.le)]
          rw [← hval]
          exact hcont_seg.continuousAt.continuousWithinAt
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hat] with u hu
        have hu1 : T m ≤ (u : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hu.1
          rw [Real.coe_toNNReal _ hTm_nn] at this
          exact this.le
        have hu2 : (u : ℝ) < T (m + 1) := by
          rw [hm_succ, h_eq]
          exact NNReal.coe_lt_coe.mpr hu.2
        rw [pdmpTrajectory_of_mem_Ico flow hT0 hT_mono hT_tendsto states hu1 hu2,
          max_eq_left (sub_nonneg.mpr hu1)]
      · have hTi_nn : 0 ≤ T i := hT0 ▸ hT_mono.monotone (Nat.zero_le i)
        let a : ℝ≥0 := Real.toNNReal (T i)
        have hat : a < t :=
          NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hTi_nn]; exact h_lt)
        have hcont_seg : Continuous
            (fun u : ℝ≥0 ↦
              (flow (states i).2 (max ((u : ℝ) - T i) 0) (states i).1, (states i).2)) := by
          have harg : Continuous (fun u : ℝ≥0 ↦ max ((u : ℝ) - T i) 0) :=
            (NNReal.continuous_coe.sub continuous_const).max continuous_const
          exact ((hflow_cont (states i).2 (states i).1).comp_continuous harg
            (fun u ↦ le_max_right _ _)).prodMk continuous_const
        refine ⟨(flow (states i).2 ((t : ℝ) - T i) (states i).1, (states i).2), ?_⟩
        have hlim : Tendsto
            (fun u : ℝ≥0 ↦
              (flow (states i).2 (max ((u : ℝ) - T i) 0) (states i).1, (states i).2))
            (𝓝[<] t)
            (𝓝 (flow (states i).2 ((t : ℝ) - T i) (states i).1, (states i).2)) := by
          have hval :
              (flow (states i).2 (max ((t : ℝ) - T i) 0) (states i).1, (states i).2) =
              (flow (states i).2 ((t : ℝ) - T i) (states i).1, (states i).2) := by
            rw [max_eq_left (sub_nonneg.mpr h_lt.le)]
          rw [← hval]
          exact hcont_seg.continuousAt.continuousWithinAt
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hat] with u hu
        have hu1 : T i ≤ (u : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hu.1
          rw [Real.coe_toNNReal _ hTi_nn] at this
          exact this.le
        have hu2 : (u : ℝ) < T (i + 1) := (NNReal.coe_lt_coe.mpr hu.2).trans hi.2
        rw [pdmpTrajectory_of_mem_Ico flow hT0 hT_mono hT_tendsto states hu1 hu2,
          max_eq_left (sub_nonneg.mpr hu1)]

/-- Recursive sequence of post-jump states $x_0, x_{i+1} = \Psi(\phi(T_{i+1} - T_i, x_i))$
for a single-mode PDMP with deterministic jump update map $\Psi$. -/
def pdmpIterateStates {𝒳 : Type u} (flow : ℝ → 𝒳 → 𝒳) (jumpMap : 𝒳 → 𝒳)
    (T : ℕ → ℝ) (x₀ : 𝒳) : ℕ → 𝒳
  | 0 => x₀
  | i + 1 => jumpMap (flow (T (i + 1) - T i) (pdmpIterateStates flow jumpMap T x₀ i))

@[simp]
theorem pdmpIterateStates_zero {𝒳 : Type u} (flow : ℝ → 𝒳 → 𝒳) (jumpMap : 𝒳 → 𝒳)
    (T : ℕ → ℝ) (x₀ : 𝒳) :
    pdmpIterateStates flow jumpMap T x₀ 0 = x₀ := by
  unfold pdmpIterateStates
  rfl

@[simp]
theorem pdmpIterateStates_succ {𝒳 : Type u} (flow : ℝ → 𝒳 → 𝒳) (jumpMap : 𝒳 → 𝒳)
    (T : ℕ → ℝ) (x₀ : 𝒳) (i : ℕ) :
    pdmpIterateStates flow jumpMap T x₀ (i + 1) =
      jumpMap (flow (T (i + 1) - T i) (pdmpIterateStates flow jumpMap T x₀ i)) := by
  conv_lhs => unfold pdmpIterateStates

/-- If a state subset $S \subseteq \mathcal{X}$ is forward-invariant under the deterministic
flow and preserved by the jump map $\Psi$, then every post-jump state $x_i$ remains in $S$. -/
theorem pdmpIterateStates_mem {𝒳 : Type u} {flow : ℝ → 𝒳 → 𝒳} {jumpMap : 𝒳 → 𝒳}
    {T : ℕ → ℝ} (hT_mono : Monotone T) {S : Set 𝒳}
    (hflow : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → flow t x ∈ S)
    (hjump : ∀ x ∈ S, jumpMap x ∈ S)
    {x₀ : 𝒳} (hx₀ : x₀ ∈ S) (i : ℕ) :
    pdmpIterateStates flow jumpMap T x₀ i ∈ S := by
  induction i with
  | zero => exact hx₀
  | succ k ih =>
    have hdt : 0 ≤ T (k + 1) - T k := sub_nonneg.mpr (hT_mono (Nat.le_succ k))
    exact hjump _ (hflow _ ih _ hdt)

/-- If an observable $H \colon \mathcal{X} \to \mathbb{R}$ is conserved along the deterministic
flow and by the jump map $\Psi$ on an invariant set $S$, then $H(x_i) = H(x_0)$ at every
post-jump state. -/
theorem pdmpIterateStates_conserved {𝒳 : Type u} {flow : ℝ → 𝒳 → 𝒳} {jumpMap : 𝒳 → 𝒳}
    {T : ℕ → ℝ} (hT_mono : Monotone T) {S : Set 𝒳}
    (hflow_mem : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → flow t x ∈ S)
    (hjump_mem : ∀ x ∈ S, jumpMap x ∈ S)
    {H : 𝒳 → ℝ}
    (hflow_H : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → H (flow t x) = H x)
    (hjump_H : ∀ x ∈ S, H (jumpMap x) = H x)
    {x₀ : 𝒳} (hx₀ : x₀ ∈ S) (i : ℕ) :
    H (pdmpIterateStates flow jumpMap T x₀ i) = H x₀ := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have hdt : 0 ≤ T (k + 1) - T k := sub_nonneg.mpr (hT_mono (Nat.le_succ k))
    have hmem_k : pdmpIterateStates flow jumpMap T x₀ k ∈ S :=
      pdmpIterateStates_mem hT_mono hflow_mem hjump_mem hx₀ k
    have hmem_flow : flow (T (k + 1) - T k) (pdmpIterateStates flow jumpMap T x₀ k) ∈ S :=
      hflow_mem _ hmem_k _ hdt
    rw [pdmpIterateStates_succ, hjump_H _ hmem_flow, hflow_H _ hmem_k _ hdt, ih]

/-- Forward invariance of a subset $S \subseteq \mathcal{X} \times K$ along a piecewise
deterministic trajectory whenever $S$ is forward-invariant under the flows and contains all
post-jump states $(x_i, k_i)$. -/
theorem pdmpTrajectory_mem_of_invariant {𝒳 : Type u} {K : Type v} {flow : K → ℝ → 𝒳 → 𝒳}
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    {states : ℕ → 𝒳 × K} {S : Set (𝒳 × K)}
    (hflow : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (flow z.2 t z.1, z.2) ∈ S)
    (hstates : ∀ i : ℕ, states i ∈ S)
    {t : ℝ} (ht : 0 ≤ t) :
    pdmpTrajectory flow T states t ∈ S := by
  have hi := pdmpIntervalIndex_spec hT0 hT_mono hT_tendsto ht
  have hdt : 0 ≤ t - T (pdmpIntervalIndex T t) := sub_nonneg.mpr hi.1
  exact hflow _ (hstates _) _ hdt

/-- Conservation of an observable $H \colon \mathcal{X} \times K \to \mathbb{R}$ along a
piecewise deterministic trajectory whenever $H$ is conserved by the flows on $S$ and takes the
common value $H(z_0)$ at every post-jump state $z_i = (x_i, k_i) \in S$. -/
theorem pdmpTrajectory_conserved {𝒳 : Type u} {K : Type v} {flow : K → ℝ → 𝒳 → 𝒳}
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    {states : ℕ → 𝒳 × K} {S : Set (𝒳 × K)}
    (hstates : ∀ i : ℕ, states i ∈ S)
    {H : 𝒳 × K → ℝ}
    (hflow_H : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → H (flow z.2 t z.1, z.2) = H z)
    (hstates_H : ∀ i : ℕ, H (states i) = H (states 0))
    {t : ℝ} (ht : 0 ≤ t) :
    H (pdmpTrajectory flow T states t) = H (states 0) := by
  have hi := pdmpIntervalIndex_spec hT0 hT_mono hT_tendsto ht
  have hdt : 0 ≤ t - T (pdmpIntervalIndex T t) := sub_nonneg.mpr hi.1
  rw [pdmpTrajectory, hflow_H _ (hstates _) _ hdt, hstates_H]

end Trajectory

section TwoMechanismAndThinning

/-- State-dependent convex combination of two deterministic transition maps $\Psi, \Phi \colon
\mathcal{X} \to \mathcal{X}$ with measurable weights $w_1(x), w_2(x) \ge 0$ summing to $1$:
$Q(x, \cdot) = w_1(x)\,\delta_{\Psi(x)} + w_2(x)\,\delta_{\Phi(x)}$. -/
noncomputable def Kernel.twoMechanismKernel {𝒳 : Type u} [MeasurableSpace 𝒳]
    (w₁ w₂ : 𝒳 → ℝ) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (Ψ Φ : 𝒳 → 𝒳) (hΨ : Measurable Ψ) (hΦ : Measurable Φ) : Kernel 𝒳 𝒳 where
  toFun x :=
    ENNReal.ofReal (w₁ x) • Measure.dirac (Ψ x) + ENNReal.ofReal (w₂ x) • Measure.dirac (Φ x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    have hm1 : Measurable fun x ↦ ENNReal.ofReal (w₁ x) * s.indicator 1 (Ψ x) :=
      (ENNReal.measurable_ofReal.comp hw₁).mul ((measurable_const.indicator hs).comp hΨ)
    have hm2 : Measurable fun x ↦ ENNReal.ofReal (w₂ x) * s.indicator 1 (Φ x) :=
      (ENNReal.measurable_ofReal.comp hw₂).mul ((measurable_const.indicator hs).comp hΦ)
    exact hm1.add hm2

theorem Kernel.twoMechanismKernel_apply {𝒳 : Type u} [MeasurableSpace 𝒳]
    {w₁ w₂ : 𝒳 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {Ψ Φ : 𝒳 → 𝒳} (hΨ : Measurable Ψ) (hΦ : Measurable Φ) (x : 𝒳) :
    Kernel.twoMechanismKernel w₁ w₂ hw₁ hw₂ Ψ Φ hΨ hΦ x =
      ENNReal.ofReal (w₁ x) • Measure.dirac (Ψ x) +
        ENNReal.ofReal (w₂ x) • Measure.dirac (Φ x) := by
  unfold Kernel.twoMechanismKernel
  rfl

/-- Whenever $w_1(x) \ge 0$, $w_2(x) \ge 0$, and $w_1(x) + w_2(x) = 1$ for every $x \in
\mathcal{X}$, `twoMechanismKernel` is a Markov kernel. -/
theorem Kernel.isMarkovKernel_twoMechanismKernel {𝒳 : Type u} [MeasurableSpace 𝒳]
    {w₁ w₂ : 𝒳 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {Ψ Φ : 𝒳 → 𝒳} (hΨ : Measurable Ψ) (hΦ : Measurable Φ)
    (hw₁_nonneg : ∀ x, 0 ≤ w₁ x) (hw₂_nonneg : ∀ x, 0 ≤ w₂ x)
    (hw_sum : ∀ x, w₁ x + w₂ x = 1) :
    IsMarkovKernel (Kernel.twoMechanismKernel w₁ w₂ hw₁ hw₂ Ψ Φ hΨ hΦ) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    rw [Kernel.twoMechanismKernel_apply]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (hw₁_nonneg x) (hw₂_nonneg x), hw_sum x, ENNReal.ofReal_one]

/-- When singletons are measurable and neither $\Psi(x)$ nor $\Phi(x)$ fixes $x$, the
two-mechanism Dirac mixture kernel assigns zero mass to $\{x\}$. -/
theorem Kernel.twoMechanismKernel_singleton_self_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳]
    {w₁ w₂ : 𝒳 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {Ψ Φ : 𝒳 → 𝒳} (hΨ : Measurable Ψ) (hΦ : Measurable Φ)
    {x : 𝒳} (hΨ_ne : Ψ x ≠ x) (hΦ_ne : Φ x ≠ x) :
    Kernel.twoMechanismKernel w₁ w₂ hw₁ hw₂ Ψ Φ hΨ hΦ x {x} = 0 := by
  rw [Kernel.twoMechanismKernel_apply]
  simp [hΨ_ne, hΦ_ne]

/-- Lewis–Shedler thinning acceptance probability $a(z) = \Lambda(z) / \bar{\Lambda}$ for a
jump intensity $\Lambda(z)$ dominated by a constant rate $\bar{\Lambda} > 0$. -/
noncomputable def lewisShedlerAcceptProb {E : Type u} (rate : E → ℝ) (Λbar : ℝ) (z : E) : ℝ :=
  rate z / Λbar

theorem lewisShedlerAcceptProb_def {E : Type u} (rate : E → ℝ) (Λbar : ℝ) (z : E) :
    lewisShedlerAcceptProb rate Λbar z = rate z / Λbar := by
  unfold lewisShedlerAcceptProb
  rfl

/-- Non-negativity of the Lewis–Shedler acceptance probability when $0 \le \Lambda(z)$ and
$0 \le \bar{\Lambda}$. -/
theorem lewisShedlerAcceptProb_nonneg {E : Type u} {rate : E → ℝ} {Λbar : ℝ} {z : E}
    (hrate : 0 ≤ rate z) (hΛbar : 0 ≤ Λbar) :
    0 ≤ lewisShedlerAcceptProb rate Λbar z :=
  div_nonneg hrate hΛbar

/-- Upper bound $a(z) \le 1$ on the Lewis–Shedler acceptance probability when
$\Lambda(z) \le \bar{\Lambda}$ and $\bar{\Lambda} > 0$. -/
theorem lewisShedlerAcceptProb_le_one {E : Type u} {rate : E → ℝ} {Λbar : ℝ} {z : E}
    (hle : rate z ≤ Λbar) (hΛbar : 0 < Λbar) :
    lewisShedlerAcceptProb rate Λbar z ≤ 1 :=
  (div_le_one hΛbar).mpr hle

/-- Under the uniform distribution on $[0, 1]$, the event $\{u \in [0, 1] \mid u \le a(z)\}$
has exact probability $\Lambda(z) / \bar{\Lambda}$ whenever $0 \le \Lambda(z) \le \bar{\Lambda}$
and $\bar{\Lambda} > 0$. -/
theorem volume_restrict_Icc_le_lewisShedlerAcceptProb {E : Type u} {rate : E → ℝ}
    {Λbar : ℝ} {z : E} (hrate : 0 ≤ rate z) (hle : rate z ≤ Λbar) (hΛbar : 0 < Λbar) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ lewisShedlerAcceptProb rate Λbar z} =
      ENNReal.ofReal (lewisShedlerAcceptProb rate Λbar z) := by
  have ha0 : 0 ≤ lewisShedlerAcceptProb rate Λbar z :=
    lewisShedlerAcceptProb_nonneg hrate hΛbar.le
  have ha1 : lewisShedlerAcceptProb rate Λbar z ≤ 1 :=
    lewisShedlerAcceptProb_le_one hle hΛbar
  change (volume.restrict (Icc (0 : ℝ) 1)) (Iic (lewisShedlerAcceptProb rate Λbar z)) = _
  rw [Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (lewisShedlerAcceptProb rate Λbar z) ∩ Icc (0 : ℝ) 1 =
      Icc (0 : ℝ) (lewisShedlerAcceptProb rate Λbar z) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 ha1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

private lemma isProbabilityMeasure_volume_restrict_unitIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma map_nnrealExpMeasure_coe {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  exact (Measure.map_congr <| (TauCeti.Probability.ae_pos_expMeasure r).mono fun x hx ↦
    Real.coe_toNNReal x hx.le).trans Measure.map_id

/-- Canonical sample space $\Omega_{\mathrm{thin}} = (\mathbb{R}_{\ge 0} \times \mathbb{R} \times
\mathbb{R})^{\mathbb{N}}$ of i.i.d. Poisson-thinning draws $(\omega_k, u_k, v_k)_{k \in \mathbb{N}}$
carrying exponential inter-arrival increments $\omega_k \sim \mathrm{Exp}(\bar{\Lambda})$ (or
$\delta_1$ when $\bar{\Lambda} \le 0$) and independent uniform acceptance/routing marks
$u_k, v_k \sim \mathcal{U}([0, 1])$. -/
abbrev PDMPThinningSample : Type := ℕ → ℝ≥0 × ℝ × ℝ

/-- Canonical infinite-product probability measure on `PDMPThinningSample` driving Lewis–Shedler
Poisson thinning at dominating rate $\bar{\Lambda}$ (falling back to deterministic unit steps when
$\bar{\Lambda} \le 0$). -/
noncomputable def pdmpThinningMeasure (Λbar : ℝ) : Measure PDMPThinningSample :=
  let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let wait : Measure ℝ≥0 :=
    if 0 < Λbar then TauCeti.Probability.nnrealExpMeasure Λbar else Measure.dirac 1
  Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)

/-- For every $\bar{\Lambda} \in \mathbb{R}$, `pdmpThinningMeasure Λbar` is a probability
measure on `PDMPThinningSample`. -/
instance isProbabilityMeasure_pdmpThinningMeasure (Λbar : ℝ) :
    IsProbabilityMeasure (pdmpThinningMeasure Λbar) := by
  unfold pdmpThinningMeasure
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_unitIcc
  have : IsProbabilityMeasure
      (if 0 < Λbar then TauCeti.Probability.nnrealExpMeasure Λbar
       else Measure.dirac (1 : ℝ≥0)) := by
    split_ifs with hpos
    · exact TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos
    · infer_instance
  infer_instance

/-- Cumulative candidate arrival clock $T^*_i(\xi) = \sum_{k=0}^{i-1} \omega_k$ of the dominating
Poisson process on `PDMPThinningSample`. -/
def pdmpCandidateTime (ξ : PDMPThinningSample) (i : ℕ) : ℝ :=
  (TauCeti.Probability.arrival (fun k (w : PDMPThinningSample) ↦ (w k).1) i ξ : ℝ)

@[simp]
theorem pdmpCandidateTime_zero (ξ : PDMPThinningSample) :
    pdmpCandidateTime ξ 0 = 0 := by
  simp [pdmpCandidateTime, TauCeti.Probability.arrival_zero]

/-- One-step recursion $T^*_{i+1}(\xi) = T^*_i(\xi) + \omega_i$ for the candidate arrival clock. -/
theorem pdmpCandidateTime_succ (ξ : PDMPThinningSample) (i : ℕ) :
    pdmpCandidateTime ξ (i + 1) = pdmpCandidateTime ξ i + ((ξ i).1 : ℝ) := by
  simp [pdmpCandidateTime, TauCeti.Probability.arrival_succ, NNReal.coe_add]

/-- Monotonicity of the candidate arrival clock $i \mapsto T^*_i(\xi)$. -/
theorem monotone_pdmpCandidateTime (ξ : PDMPThinningSample) :
    Monotone (pdmpCandidateTime ξ) := by
  intro a b hab
  exact NNReal.coe_le_coe.mpr
    (TauCeti.Probability.monotone_arrival (T := fun k (w : PDMPThinningSample) ↦ (w k).1) ξ hab)

/-- Measurability of the $i$-th candidate arrival time $\xi \mapsto T^*_i(\xi)$. -/
theorem measurable_pdmpCandidateTime (i : ℕ) :
    Measurable (fun ξ : PDMPThinningSample ↦ pdmpCandidateTime ξ i) := by
  unfold pdmpCandidateTime
  exact measurable_coe_nnreal_real.comp
    (TauCeti.Probability.measurable_arrival
      (fun n ↦ measurable_fst.comp (measurable_pi_apply n)) i)

/-- **Almost-sure non-explosion of PDMP candidate jump times**:
under `pdmpThinningMeasure Λbar`, almost surely $T^*_0(\xi) = 0$, the candidate clock sequence
$i \mapsto T^*_i(\xi)$ is strictly increasing, and $\lim_{i \to \infty} T^*_i(\xi) = +\infty$. -/
theorem ae_strictMono_and_tendsto_pdmpCandidateTime (Λbar : ℝ) :
    ∀ᵐ ξ ∂pdmpThinningMeasure Λbar,
      StrictMono (pdmpCandidateTime ξ) ∧
        Tendsto (pdmpCandidateTime ξ) atTop atTop := by
  let unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure unif := isProbabilityMeasure_volume_restrict_unitIcc
  by_cases hpos : 0 < Λbar
  · let wait : Measure ℝ≥0 := TauCeti.Probability.nnrealExpMeasure Λbar
    have : IsProbabilityMeasure wait :=
      TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos
    have hP : pdmpThinningMeasure Λbar =
        Measure.infinitePi (fun _ : ℕ ↦ wait.prod (unif.prod unif)) := by
      simp [pdmpThinningMeasure, hpos, wait, unif]
    rw [hP]
    let T : ℕ → PDMPThinningSample → ℝ≥0 := fun k ξ ↦ (ξ k).1
    have hindep : iIndepFun T (Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ wait.prod (unif.prod unif))
        (X := fun _ (z : ℝ≥0 × ℝ × ℝ) ↦ z.1) (fun _ ↦ measurable_fst)
    let rNN : ℝ≥0 := ⟨Λbar, hpos.le⟩
    have hlaw : ∀ n : ℕ, HasLaw (fun ξ : PDMPThinningSample ↦ (T n ξ : ℝ))
        (expMeasure rNN) (Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)) := by
      intro n
      have heval :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ wait.prod (unif.prod unif)) n).hasLaw
      have hfst : HasLaw (Prod.fst : ℝ≥0 × ℝ × ℝ → ℝ≥0) wait (wait.prod (unif.prod unif)) :=
        (measurePreserving_fst (μ := wait) (ν := unif.prod unif)).hasLaw
      have hwait : HasLaw (T n) wait
          (Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)) :=
        hfst.fun_comp heval
      have hcoe : HasLaw (NNReal.toReal : ℝ≥0 → ℝ) (expMeasure rNN) wait := by
        refine ⟨measurable_coe_nnreal_real.aemeasurable, ?_⟩
        change wait.map NNReal.toReal = expMeasure Λbar
        exact map_nnrealExpMeasure_coe hpos
      exact hcoe.fun_comp hwait
    have hae_pos : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)),
        ∀ n : ℕ, 0 < (T n ξ : ℝ) :=
      ae_all_iff.mpr fun n ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw n)
    have hae_div : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)),
        Tendsto (fun n ↦ TauCeti.Probability.arrival T n ξ) atTop atTop :=
      TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw
    filter_upwards [hae_pos, hae_div] with ξ hξ_pos hξ_div
    refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, NNReal.tendsto_coe_atTop.mpr hξ_div⟩
    rw [pdmpCandidateTime_succ]
    linarith [hξ_pos i]
  · let wait : Measure ℝ≥0 := Measure.dirac 1
    have : IsProbabilityMeasure wait := inferInstance
    have hP : pdmpThinningMeasure Λbar =
        Measure.infinitePi (fun _ : ℕ ↦ wait.prod (unif.prod unif)) := by
      simp [pdmpThinningMeasure, hpos, wait, unif]
    rw [hP]
    have hae_one : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)),
        ∀ n : ℕ, (ξ n).1 = 1 := by
      rw [ae_all_iff]
      intro n
      have heval :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ wait.prod (unif.prod unif)) n).hasLaw
      have hfst : HasLaw (Prod.fst : ℝ≥0 × ℝ × ℝ → ℝ≥0) wait (wait.prod (unif.prod unif)) :=
        (measurePreserving_fst (μ := wait) (ν := unif.prod unif)).hasLaw
      have hlaw := hfst.fun_comp heval
      have hm_fn : Measurable (fun ξ : PDMPThinningSample ↦ (ξ n).1) :=
        measurable_fst.comp (measurable_pi_apply n)
      have hcompl : (Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif))
          ((fun ξ : PDMPThinningSample ↦ (ξ n).1) ⁻¹' ({1} : Set ℝ≥0)ᶜ) = 0 := by
        rw [← Measure.map_apply hm_fn (measurableSet_singleton (1 : ℝ≥0)).compl]
        have hmap_eq : (Measure.infinitePi fun _ : ℕ ↦ wait.prod (unif.prod unif)).map
            (fun ξ : PDMPThinningSample ↦ (ξ n).1) = wait := hlaw.map_eq
        rw [hmap_eq]
        simp [wait]
      exact mem_ae_iff.mpr hcompl
    filter_upwards [hae_one] with ξ hξ
    have heq : pdmpCandidateTime ξ = fun i : ℕ ↦ (i : ℝ) := by
      funext i
      induction i with
      | zero => rw [pdmpCandidateTime_zero, Nat.cast_zero]
      | succ k ih =>
        rw [pdmpCandidateTime_succ, ih, hξ k]
        push_cast
        ring
    rw [heq]
    exact ⟨fun _ _ hab ↦ Nat.cast_lt.mpr hab, tendsto_natCast_atTop_atTop⟩

/-- Almost surely under `pdmpThinningMeasure Λbar`, only finitely many candidate jump times fall
in $(-\infty, t]$ for every finite horizon $t \in \mathbb{R}$. -/
theorem ae_finite_pdmpCandidateTime_le (Λbar : ℝ) :
    ∀ᵐ ξ ∂pdmpThinningMeasure Λbar,
      ∀ t : ℝ, {i : ℕ | pdmpCandidateTime ξ (i + 1) ≤ t}.Finite := by
  filter_upwards [ae_strictMono_and_tendsto_pdmpCandidateTime Λbar] with ξ ⟨_, htend⟩ t
  exact finite_jumpTimes_le_of_tendsto htend t

end TwoMechanismAndThinning

end ProbabilityTheory

end
