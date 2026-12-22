module

public import PaperLib.Probability.ExtremeValue.TailClass
public import PaperLib.Probability.Queueing.StationaryLindley
public import TauCeti.Probability.Process.SuccessiveVisits

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.MarkovChain.Returns
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.MarkovChain.Visits

/-!
# Zero-Hitting Regeneration, Kac's Formula, and Regenerative Independence for Lindley Chains

This module develops the zero-hitting regenerative decomposition of the stationary single-server
Lindley Markov chain $X_{j+1} = (X_j + Z_j)^+$ built on `StationaryLindley`:

1. **Zero-hitting regeneration times and cycle variables**: successive positive zero-hitting times
   `lindleyRegenTimeWithTop` / `lindleyRegenTime`, cycle lengths `lindleyCycleLen`, cycle maxima
   `lindleyCycleMax`, and zero-started walk analogues `lindleyFirstReturnWalk`,
   `lindleyWalkCycleLen`, `lindleyWalkCycleMax`.
2. **Recurrence, occupation identity, and Kac's formula**: a.s. recurrence to `0`, cycle occupation
   sums, and Kac's formula $\mathbb{E}[W_1] = \pi_L(\{0\})^{-1} < \infty$.
3. **Regenerative i.i.d. cycles and initial-cycle negligibility**: mutual independence of
   `(W_0, Y_0), (W_1, Y_1), ...`, identical distribution of `(W_k, Y_k)` (`k ≥ 1`), and
   `P(Y_0 > max_{1 ≤ j ≤ n} Y_j) → 0` under `HasInfiniteRightEndpoint (cdf μZ)`.

## Main declarations

* `ProbabilityTheory.lindleyRegenTimeWithTop`, `ProbabilityTheory.lindleyRegenTime`,
  `ProbabilityTheory.lindleyCycleLen`, `ProbabilityTheory.lindleyWindowMax`,
  `ProbabilityTheory.lindleyCycleMax`, `ProbabilityTheory.lindleyFirstReturnWalk`,
  `ProbabilityTheory.lindleyWalkCycleLen`, `ProbabilityTheory.lindleyWalkCycleMax`.
* `ProbabilityTheory.tsum_markovChainLaw_dirac_lt_hittingAfter_and_mem`,
  `ProbabilityTheory.tsum_walkStepLaw_lt_firstReturn_and_mem`,
  `ProbabilityTheory.integral_lindleyCycleLen_dirac_zero`,
  `ProbabilityTheory.integral_lindleyWalkCycleLen`.
* `ProbabilityTheory.hasLaw_lindleyCycle_succ`, `ProbabilityTheory.iIndepFun_lindleyCycle`.
* `ProbabilityTheory.tendsto_measureReal_initialCycle_gt_max_zero`,
  `ProbabilityTheory.tendsto_measureReal_lindleyCycleMax_zero_gt_max`.
* `ProbabilityTheory.integral_lindleyWalkCycleLen_dirac_neg_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Zero-Hitting Regeneration, Kac's Formula, and Regenerative Independence -/

section ZeroHittingRegeneration

variable {Ω : Type*}

/-- The $k$-th positive zero-hitting time $S_k(\omega) \in \mathbb{N} \cup \{\infty\}$. -/
def lindleyRegenTimeWithTop (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : WithTop ℕ :=
  successiveVisit (fun n ω ↦ X (n + 1) ω) 0 k ω + 1

/-- Definitional unfolding of `ProbabilityTheory.lindleyRegenTimeWithTop`. -/
lemma lindleyRegenTimeWithTop_def (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    lindleyRegenTimeWithTop X k ω = successiveVisit (fun n ω ↦ X (n + 1) ω) 0 k ω + 1 := by rfl

/-- The natural-valued $k$-th positive zero-hitting time $S_k(\omega) \in \mathbb{N}$. -/
def lindleyRegenTime (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℕ :=
  (lindleyRegenTimeWithTop X k ω).untopD 0

/-- Definitional unfolding of `ProbabilityTheory.lindleyRegenTime`. -/
lemma lindleyRegenTime_def (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    lindleyRegenTime X k ω = (lindleyRegenTimeWithTop X k ω).untopD 0 := by rfl

/-- Regeneration cycle lengths: $W_0 = S_0$ and $W_{k+1} = S_{k+1} - S_k$. -/
def lindleyCycleLen (X : ℕ → Ω → ℝ) : ℕ → Ω → ℕ
  | 0, ω => lindleyRegenTime X 0 ω
  | k + 1, ω => lindleyRegenTime X (k + 1) ω - lindleyRegenTime X k ω

/-- Zeroth regeneration cycle length $W_0 = S_0$. -/
@[simp, grind =]
lemma lindleyCycleLen_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    lindleyCycleLen X 0 ω = lindleyRegenTime X 0 ω := by rfl

/-- Successor regeneration cycle length $W_{k+1} = S_{k+1} - S_k$. -/
@[simp, grind =]
lemma lindleyCycleLen_succ (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    lindleyCycleLen X (k + 1) ω = lindleyRegenTime X (k + 1) ω - lindleyRegenTime X k ω := by rfl

/-- Maximum of `X j ω` over the half-open window `a ≤ j < b` (defaulting to `0` if `b ≤ a`). -/
def lindleyWindowMax (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) : ℝ :=
  if h : a < b then (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω) else 0

/-- Definitional unfolding of `ProbabilityTheory.lindleyWindowMax`. -/
lemma lindleyWindowMax_def (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) :
    lindleyWindowMax X a b ω =
      if h : a < b then (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω)
      else 0 := by rfl

/-- Regeneration cycle maxima: $Y_0 = \max_{0 \le j < S_0} X_j$ and
$Y_{k+1} = \max_{S_k \le j < S_{k+1}} X_j$. -/
def lindleyCycleMax (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => lindleyWindowMax X 0 (lindleyRegenTime X 0 ω) ω
  | k + 1, ω => lindleyWindowMax X (lindleyRegenTime X k ω) (lindleyRegenTime X (k + 1) ω) ω

/-- Zeroth regeneration cycle maximum. -/
@[simp, grind =]
lemma lindleyCycleMax_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    lindleyCycleMax X 0 ω = lindleyWindowMax X 0 (lindleyRegenTime X 0 ω) ω := by rfl

/-- Successor regeneration cycle maximum. -/
@[simp, grind =]
lemma lindleyCycleMax_succ (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    lindleyCycleMax X (k + 1) ω =
      lindleyWindowMax X (lindleyRegenTime X k ω) (lindleyRegenTime X (k + 1) ω) ω := by rfl

/-- First positive return time to `0` of the zero-started Lindley recursion on `WalkStepSpace`. -/
def lindleyFirstReturnWalk (ω : WalkStepSpace) : WithTop ℕ :=
  Function.hittingAfter (fun n ↦ lindleyWait 0 ω (fun _ ↦ 0) n) {0} 1

/-- Definitional unfolding of `ProbabilityTheory.lindleyFirstReturnWalk`. -/
lemma lindleyFirstReturnWalk_def (ω : WalkStepSpace) :
    lindleyFirstReturnWalk ω =
      Function.hittingAfter (fun n ↦ lindleyWait 0 ω (fun _ ↦ 0) n) {0} 1 := by rfl

/-- Natural-valued first return time $\tau(\omega) = \inf\{n \ge 1 \mid S_n(\omega) \le 0\}$. -/
def lindleyWalkCycleLen (ω : WalkStepSpace) : ℕ := (lindleyFirstReturnWalk ω).untopD 0

/-- Definitional unfolding of `ProbabilityTheory.lindleyWalkCycleLen`. -/
lemma lindleyWalkCycleLen_def (ω : WalkStepSpace) :
    lindleyWalkCycleLen ω = (lindleyFirstReturnWalk ω).untopD 0 := by rfl

/-- First cycle maximum $M_\tau(\omega) = \max_{0 \le j < \tau(\omega)} S_j(\omega)$. -/
def lindleyWalkCycleMax (ω : WalkStepSpace) : ℝ :=
  lindleyWindowMax (fun j ω ↦ walkPartialSum j ω) 0 (lindleyWalkCycleLen ω) ω

/-- Definitional unfolding of `ProbabilityTheory.lindleyWalkCycleMax`. -/
lemma lindleyWalkCycleMax_def (ω : WalkStepSpace) :
    lindleyWalkCycleMax ω =
      lindleyWindowMax (fun j ω ↦ walkPartialSum j ω) 0 (lindleyWalkCycleLen ω) ω := by rfl

/-- `lindleyRegenTimeWithTop X 0 ω = Function.hittingAfter (X · ω) {0} 1`. -/
theorem lindleyRegenTimeWithTop_zero_eq_hittingAfter (X : ℕ → Ω → ℝ) (ω : Ω) :
    lindleyRegenTimeWithTop X 0 ω = Function.hittingAfter (X · ω) {0} 1 := by
  rw [lindleyRegenTimeWithTop_def, successiveVisit_zero]
  refine le_antisymm ?_ ?_
  · cases h : Function.hittingAfter (X · ω) {0} 1 with
    | top => exact le_top
    | coe m =>
      obtain ⟨j, ⟨hj1, hjm⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := m)).mp h.le
      have hle : Function.hittingAfter (fun n ↦ X (n + 1) ω) {0} 0 ≤ ((j - 1 : ℕ) : WithTop ℕ) :=
        Function.hittingAfter_le_of_mem (Nat.zero_le _)
          (by simpa [Nat.sub_add_cancel hj1] using hj0)
      have hadd : ((j - 1 : ℕ) : WithTop ℕ) + 1 = (j : WithTop ℕ) :=
        (WithTop.coe_add (j - 1) 1).symm.trans
          (congrArg ((↑) : ℕ → WithTop ℕ) (Nat.sub_add_cancel hj1))
      exact (add_le_add_left hle 1).trans (hadd.trans_le (WithTop.coe_le_coe.mpr hjm))
  · dsimp only
    cases h : Function.hittingAfter (fun n ↦ X (n + 1) ω) {0} 0 with
    | top => simp
    | coe m =>
      obtain ⟨j, ⟨_, hjm⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := m)).mp h.le
      exact (Function.hittingAfter_le_of_mem (f := (X · ω)) (t := j + 1)
        (Nat.succ_pos j) hj0).trans (WithTop.coe_le_coe.mpr (Nat.succ_le_succ hjm))

/-- On `WalkStepSpace`, `n < lindleyFirstReturnWalk ω` iff `0 < S_j(ω)` for all `1 ≤ j ≤ n`. -/
theorem lt_lindleyFirstReturnWalk_iff {n : ℕ} {ω : WalkStepSpace} :
    (n : WithTop ℕ) < lindleyFirstReturnWalk ω ↔
      ∀ j ∈ Finset.Icc 1 n, 0 < walkPartialSum j ω := by
  have hrec : ∀ m : ℕ, (∀ j ∈ Finset.Icc 1 m, 0 < walkPartialSum j ω) →
      ∀ j ≤ m, lindleyWait 0 ω (fun _ ↦ 0) j = walkPartialSum j ω := by
    intro m hm j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [lindleyWait_zero_interarrival_succ, ih (Nat.le_of_succ_le hj), lindleyStep_apply,
        show walkPartialSum j ω + ω j = walkPartialSum (j + 1) ω by simp [walkPartialSum_def],
        max_eq_right (hm (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩)).le]
  constructor
  · intro hlt j hj
    have hall : ∀ m ≤ n, ∀ i ∈ Finset.Icc 1 m, 0 < walkPartialSum i ω := by
      intro m
      induction m with
      | zero => intro _ i hi; obtain ⟨h1, h0⟩ := Finset.mem_Icc.mp hi; omega
      | succ m ih =>
        intro hmn i hi
        obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
        by_cases hlt_im : i ≤ m
        · exact ih (Nat.le_of_succ_le hmn) i (Finset.mem_Icc.mpr ⟨hi1, hlt_im⟩)
        · have him_eq : i = m + 1 := by omega
          subst him_eq
          have hprev := ih (Nat.le_of_succ_le hmn)
          have hwait : lindleyWait 0 ω (fun _ ↦ 0) (m + 1) = max 0 (walkPartialSum (m + 1) ω) := by
            rw [lindleyWait_zero_interarrival_succ, hrec m hprev m le_rfl, lindleyStep_apply,
              show walkPartialSum m ω + ω m = walkPartialSum (m + 1) ω by simp [walkPartialSum_def]]
          by_contra hle
          have h0 : lindleyWait 0 ω (fun _ ↦ 0) (m + 1) = 0 := by
            rw [hwait, max_eq_left (not_lt.mp hle)]
          have hhit : lindleyFirstReturnWalk ω ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
            Function.hittingAfter_le_of_mem (f := fun k ↦ lindleyWait 0 ω (fun _ ↦ 0) k)
              (A := {0}) (t₀ := 1) (Nat.succ_pos m) (Set.mem_singleton_iff.mpr h0)
          exact (hlt.trans_le (hhit.trans (WithTop.coe_le_coe.mpr hmn))).false
    exact hall n le_rfl j hj
  · intro hpos
    by_contra hle
    obtain ⟨j, ⟨hj1, hjn⟩, h0⟩ := (Function.hittingAfter_le_iff (t := n)).mp (not_lt.mp hle)
    exact (hpos j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)).ne'
      (hrec n hpos j hjn ▸ Set.mem_singleton_iff.mp h0)

/-- While strictly before the first return to `0`, `lindleyWait 0 ω 0 j = walkPartialSum j ω`. -/
theorem lindleyWait_zero_eq_walkPartialSum_of_lt_firstReturn {j : ℕ} {ω : WalkStepSpace}
    (hj : (j : WithTop ℕ) < lindleyFirstReturnWalk ω) :
    lindleyWait 0 ω (fun _ ↦ 0) j = walkPartialSum j ω := by
  have hpos := lt_lindleyFirstReturnWalk_iff.mp hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt_j : (j : WithTop ℕ) < lindleyFirstReturnWalk ω :=
      lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)) hj
    rw [lindleyWait_zero_interarrival_succ, ih hlt_j (lt_lindleyFirstReturnWalk_iff.mp hlt_j),
      lindleyStep_apply,
      show walkPartialSum j ω + ω j = walkPartialSum (j + 1) ω by simp [walkPartialSum_def],
      max_eq_right (hpos (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, le_rfl⟩)).le]

/-- `lindleyRegenTimeWithTop` of zero-started Lindley at `k = 0` equals `lindleyFirstReturnWalk`. -/
theorem lindleyRegenTimeWithTop_zero_eq_firstReturn (ω : WalkStepSpace) :
    lindleyRegenTimeWithTop (fun n ω ↦ lindleyWait 0 ω (fun _ ↦ 0) n) 0 ω =
      lindleyFirstReturnWalk ω :=
  lindleyRegenTimeWithTop_zero_eq_hittingAfter _ ω

/-- Measurability of `lindleyRegenTimeWithTop`. -/
@[fun_prop]
theorem measurable_lindleyRegenTimeWithTop [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (k : ℕ) : Measurable (lindleyRegenTimeWithTop X k) :=
  (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ t + 1)).comp
    (measurable_successiveVisit (fun n ↦ hX (n + 1)) (measurableSet_singleton 0) k)

/-- Measurability of `lindleyRegenTime`. -/
@[fun_prop]
theorem measurable_lindleyRegenTime [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (k : ℕ) : Measurable (lindleyRegenTime X k) :=
  (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ t.untopD 0)).comp
    (measurable_lindleyRegenTimeWithTop hX k)

/-- Measurability of `lindleyCycleLen`. -/
@[fun_prop]
theorem measurable_lindleyCycleLen [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (k : ℕ) : Measurable (lindleyCycleLen X k) := by
  cases k with
  | zero => exact measurable_lindleyRegenTime hX 0
  | succ k =>
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
      ((measurable_lindleyRegenTime hX (k + 1)).prodMk (measurable_lindleyRegenTime hX k))

/-- Measurability of `lindleyWindowMax`. -/
@[fun_prop]
theorem measurable_lindleyWindowMax [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (a b : ℕ) : Measurable (lindleyWindowMax X a b) := by
  rw [funext (lindleyWindowMax_def X a b)]
  split_ifs with h
  · have hm : Measurable ((Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) X) :=
      Finset.measurable_sup' (Finset.nonempty_Ico.mpr h) fun j _ ↦ hX j
    rwa [show (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) X =
      fun ω ↦ (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) (fun j ↦ X j ω) by
      funext ω; simp [Finset.sup'_apply]] at hm
  · exact measurable_const

/-- Measurability of `lindleyCycleMax`. -/
@[fun_prop]
theorem measurable_lindleyCycleMax [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (k : ℕ) : Measurable (lindleyCycleMax X k) := by
  have hcomp (f g : Ω → ℕ) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun ω ↦ lindleyWindowMax X (f ω) (g ω) ω) := fun s hs ↦ by
    rw [show (fun ω ↦ lindleyWindowMax X (f ω) (g ω) ω) ⁻¹' s =
      ⋃ a : ℕ, ⋃ b : ℕ, (f ⁻¹' {a} ∩ g ⁻¹' {b}) ∩ lindleyWindowMax X a b ⁻¹' s by ext ω; simp]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
      ((hf (.singleton a)).inter (hg (.singleton b))).inter (measurable_lindleyWindowMax hX a b hs)
  cases k with
  | zero =>
    exact hcomp (fun _ ↦ 0) (lindleyRegenTime X 0) measurable_const
      (measurable_lindleyRegenTime hX 0)
  | succ k =>
    exact hcomp (lindleyRegenTime X k) (lindleyRegenTime X (k + 1))
      (measurable_lindleyRegenTime hX k) (measurable_lindleyRegenTime hX (k + 1))

/-- Measurability of `lindleyWalkCycleLen`. -/
@[fun_prop]
theorem measurable_lindleyWalkCycleLen : Measurable lindleyWalkCycleLen := by
  have heq : lindleyWalkCycleLen =
      lindleyRegenTime (fun n (ω : WalkStepSpace) ↦ lindleyWait 0 ω (fun _ ↦ 0) n) 0 := by
    ext ω
    simp [lindleyWalkCycleLen_def, lindleyRegenTime_def,
      lindleyRegenTimeWithTop_zero_eq_firstReturn]
  rw [heq]
  exact measurable_lindleyRegenTime (fun _ ↦ measurable_lindleyWait measurable_const
    (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const)) 0

/-- Measurability of `lindleyWalkCycleMax`. -/
@[fun_prop]
theorem measurable_lindleyWalkCycleMax : Measurable lindleyWalkCycleMax := fun s hs ↦ by
  rw [show lindleyWalkCycleMax ⁻¹' s = ⋃ b : ℕ, lindleyWalkCycleLen ⁻¹' {b} ∩
      lindleyWindowMax (fun j ω ↦ walkPartialSum j ω) 0 b ⁻¹' s by
    ext ω; simp [lindleyWalkCycleMax_def]]
  exact MeasurableSet.iUnion fun b ↦ (measurable_lindleyWalkCycleLen (.singleton b)).inter
    (measurable_lindleyWindowMax measurable_walkPartialSum 0 b hs)

/-- `lindleyRegenTimeWithTop coord k` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_lindleyRegenTimeWithTop (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ))
      (lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k) := by
  intro n
  cases n with
  | zero =>
    have hempty : {ω : ℕ → ℝ |
        lindleyRegenTimeWithTop (fun n y ↦ y n) k ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        lindleyRegenTimeWithTop_def]
      cases successiveVisit (fun m (y : ℕ → ℝ) ↦ y (m + 1)) 0 k y with
      | top => simp
      | coe m => exact WithTop.coe_lt_coe.mpr (Nat.succ_pos m)
    exact hempty ▸ @MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ ↦ ℝ) 0)
  | succ n =>
    have hset : {ω : ℕ → ℝ |
        lindleyRegenTimeWithTop (fun n y ↦ y n) k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} =
        (shift ℝ) ⁻¹' {y : ℕ → ℝ | successiveVisit (fun m y ↦ y m) 0 k y ≤ (n : WithTop ℕ)} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, lindleyRegenTimeWithTop_def]
      have hsv : successiveVisit (fun m (y : ℕ → ℝ) ↦ y (m + 1)) 0 k y =
          successiveVisit (fun m (y : ℕ → ℝ) ↦ y m) 0 k (shift ℝ y) :=
        (successiveVisit_comp (fun m (y : ℕ → ℝ) ↦ y m) (shift ℝ) 0 k) ▸ rfl
      rw [hsv]
      cases successiveVisit (fun m (y : ℕ → ℝ) ↦ y m) 0 k (shift ℝ y) with
      | top => simp
      | coe m =>
        change ((m + 1 : ℕ) : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ) ↔
          (m : WithTop ℕ) ≤ (n : WithTop ℕ)
        simp
    refine hset ▸ ?_
    have hst := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℝ)).isStoppingTime_successiveVisit
      (measurableSet_singleton 0) k n
    obtain ⟨A, hA_meas, hA_eq⟩ := (Filtration.piLE_eq_comap_prefix (α := ℝ) n) ▸ hst
    rw [Filtration.piLE_eq_comap_prefix (α := ℝ) (n + 1)]
    refine ⟨(fun w : Fin (n + 2) → ℝ ↦ fun i : Fin (n + 1) ↦ w i.succ) ⁻¹' A,
      hA_meas.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ), ?_⟩
    ext y; exact Set.ext_iff.mp hA_eq (shift ℝ y)

/-- Under negative drift, from any starting point `x`, the Lindley chain hits `0` at some time
`n ≥ 1` with probability `1`. -/
theorem markovChainLaw_dirac_hittingAfter_zero_ne_top {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) (x : ℝ) :
    markovChainLaw (Measure.dirac x) (lindleyKernel μZ)
      {y : ℕ → ℝ | Function.hittingAfter y {0} 1 ≠ ⊤} = 1 := by
  let Φ (ω : WalkStepSpace) (n : ℕ) : ℝ := lindleyWait x ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  have hlaw : HasLaw Φ (markovChainLaw (Measure.dirac x) (lindleyKernel μZ)) (walkStepLaw μZ) :=
    hasLaw_lindleyWait_markovChainLaw measurable_const ⟨aemeasurable_const, by simp⟩
      measurable_pi_apply
      (by rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
      (hasLaw_eval_walkStepLaw μZ) (indepFun_const_left x _)
  have hmeas := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℝ)) 1
  rw [← hlaw.map_eq, Measure.map_apply hΦ_meas hmeas]
  refine (measure_congr ?_).trans measure_univ
  filter_upwards [ae_tendsto_walkPartialSum_atBot hint hneg] with ω hbot
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_le_atBot (-max 0 x)))
  by_contra htop
  have hpos (n : ℕ) (hn : 1 ≤ n) : 0 < Φ ω n := by
    have hnn : 0 ≤ Φ ω n := by
      cases n with
      | zero => omega
      | succ m => simp only [Φ, lindleyWait_zero_interarrival_succ]; exact lindleyStep_nonneg _ _
    refine lt_of_le_of_ne hnn fun h0 ↦
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := n))
        (Function.hittingAfter_le_of_mem (f := Φ ω) (A := {0}) (t₀ := 1)
          hn (Set.mem_singleton_iff.mpr h0.symm))) htop
  have hle (n : ℕ) : Φ ω n ≤ max 0 x + walkPartialSum n ω := by
    induction n with
    | zero => simp [Φ]
    | succ m ih =>
      have hpos1 := hpos (m + 1) (Nat.succ_pos m)
      have hsum : 0 < Φ ω m + ω m := by
        by_contra hle0
        have : Φ ω (m + 1) = 0 := by
          simp only [Φ, lindleyWait_zero_interarrival_succ, lindleyStep_apply]
          exact max_eq_left (not_lt.mp hle0)
        linarith
      have hstep : Φ ω (m + 1) = Φ ω m + ω m := by
        simp only [Φ, lindleyWait_zero_interarrival_succ, lindleyStep_apply]
        exact max_eq_right hsum.le
      rw [hstep,
        show walkPartialSum (m + 1) ω = walkPartialSum m ω + ω m by simp [walkPartialSum_def]]
      linarith
  linarith [hpos (N + 1) (Nat.succ_pos N), hle (N + 1), hN (N + 1) (Nat.le_succ N)]

/-- Almost surely under `walkStepLaw μZ`, `lindleyFirstReturnWalk ω ≠ ⊤`. -/
theorem ae_lindleyFirstReturnWalk_ne_top {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂walkStepLaw μZ, lindleyFirstReturnWalk ω ≠ ⊤ := by
  have hΦ_meas : Measurable (fun (ω : WalkStepSpace) n ↦ lindleyWait 0 ω (fun _ ↦ 0) n) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_lindleyWait measurable_const
      (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const)
  have h1 := markovChainLaw_dirac_hittingAfter_zero_ne_top hint hneg 0
  have hm := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℝ)) 1
  rw [← (hasLaw_lindleyWait_zero_markovChainLaw μZ).map_eq, Measure.map_apply hΦ_meas hm] at h1
  have h0 := (prob_compl_eq_zero_iff (hΦ_meas hm)).mpr h1
  rw [ae_iff]
  exact h0

/-- Almost surely under `markovChainLaw ν (lindleyKernel μZ)`, the chain visits `0` infinitely
often. -/
theorem ae_infinite_zero_visits_markovChainLaw {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ y ∂markovChainLaw ν (lindleyKernel μZ), {n : ℕ | y n = 0}.Infinite := by
  have h1 : markovChainLaw ν (lindleyKernel μZ)
      {y : ℕ → ℝ | Function.hittingAfter y {0} 1 ≠ ⊤} = 1 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (measurableSet_hittingAfter_coord_ne_top (.singleton 0) 1)
        (Kernel.aemeasurable _)]
    simp_rw [Kernel.markovChainKernel_apply,
      markovChainLaw_dirac_hittingAfter_zero_ne_top hint hneg]
    simp
  have hhit0 : ∀ᵐ y ∂markovChainLaw ν (lindleyKernel μZ),
      Function.hittingAfter y {0} 0 ≠ ⊤ := by
    have hprob0 : markovChainLaw ν (lindleyKernel μZ)
        {y : ℕ → ℝ | Function.hittingAfter y {0} 0 ≠ ⊤} = 1 :=
      le_antisymm prob_le_one (h1.symm.trans_le (measure_mono fun y hy ↦ ne_top_of_le_ne_top hy
        (Function.hittingAfter_start_monotone y {0} (Nat.zero_le 1))))
    rw [ae_iff]
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using
      (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top (.singleton 0) 0)).mpr hprob0
  filter_upwards [hhit0, Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top ν (lindleyKernel μZ)
    (markovChainLaw_dirac_hittingAfter_zero_ne_top hint hneg 0)] with y hy hinf
  exact hinf hy

/-- Almost surely under `markovChainLaw ν (lindleyKernel μZ)`, all regeneration times are finite. -/
theorem ae_lindleyRegenTimeWithTop_ne_top {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ y ∂markovChainLaw ν (lindleyKernel μZ),
      ∀ k : ℕ, lindleyRegenTimeWithTop (fun n y ↦ y n) k y ≠ ⊤ := by
  filter_upwards [ae_infinite_zero_visits_markovChainLaw (ν := ν) hint hneg] with y hy k
  have hinf_sh : {n : ℕ | y (n + 1) = 0}.Infinite :=
    Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ hy.not_bddAbove ⟨M + 1, fun n hn ↦ by
      cases n with | zero => omega | succ m => exact Nat.succ_le_succ (hM hn)⟩
  have hlt := (forall_successiveVisit_lt_top_iff (X := fun n (y : ℕ → ℝ) ↦ y (n + 1)) (a := 0)
    (ω := y)).mpr hinf_sh k
  rw [lindleyRegenTimeWithTop_def]
  exact WithTop.add_ne_top.mpr ⟨hlt.ne, WithTop.coe_ne_top⟩

/-- One-step Markov transition identity on the pre-return event `{n < τ}`. -/
private lemma lintegral_lindleyKernel_preReturn_step {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    ∫⁻ x, lindleyKernel μZ x s ∂(((markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)).restrict
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1}).map (fun y ↦ y n)) =
      markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y (n + 1) ∈ s} := by
  set κ := lindleyKernel μZ
  set τ : (ℕ → ℝ) → WithTop ℕ := fun y ↦ Function.hittingAfter y {0} 1
  have hτ_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  rw [lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply n)]
  have hAn : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
      {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} := by
    rw [show {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} = {y | τ y ≤ (n : WithTop ℕ)}ᶜ by ext y; simp]
    exact (hτ_st n).compl
  obtain ⟨A, hA_meas, hA_eq⟩ := (Filtration.piLE_eq_comap_prefix (α := ℝ) n) ▸ hAn
  have hpref_m : Measurable (fun x : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hrect := congrArg (fun ρ : Measure ((Fin (n + 1) → ℝ) × ℝ) ↦ ρ (A ×ˢ s))
    (markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac 0) κ n)
  rw [Measure.map_apply (hpref_m.prodMk (measurable_pi_apply (n + 1))) (hA_meas.prod hs),
    Measure.compProd_apply_prod hA_meas hs,
    setLIntegral_map hA_meas (Kernel.measurable_coe _ hs) hpref_m] at hrect
  have hyA (y : ℕ → ℝ) : (fun i : Fin (n + 1) ↦ y i) ∈ A ↔ (n : WithTop ℕ) < τ y := by
    change y ∈ (fun x : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ x i) ⁻¹' A ↔ _; rw [hA_eq]; rfl
  rw [show (fun x : ℕ → ℝ ↦ (fun i : Fin (n + 1) ↦ x i, x (n + 1))) ⁻¹' (A ×ˢ s) =
    {y | (n : WithTop ℕ) < τ y ∧ y (n + 1) ∈ s} by ext y; exact and_congr_left' (hyA y),
    hA_eq] at hrect
  exact hrect.symm

/-- Sum of return-at-`n+1` probabilities equals the initial `n = 0` term. -/
private lemma tsum_markovChainLaw_dirac_hittingAfter_eq_succ {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) (s : Set ℝ) :
    ∑' n : ℕ, markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
        {y : ℕ → ℝ | Function.hittingAfter y {0} 1 = ((n + 1 : ℕ) : WithTop ℕ) ∧
          y (n + 1) ∈ s} =
      markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
        {y : ℕ → ℝ | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y 0 ∈ s} := by
  set κ := lindleyKernel μZ
  set P₀ := markovChainLaw (Measure.dirac 0) κ
  set τ : (ℕ → ℝ) → WithTop ℕ := fun y ↦ Function.hittingAfter y {0} 1
  have hτ_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  have hτ_fin : ∀ᵐ y ∂P₀, τ y ≠ ⊤ := by
    rw [ae_iff]
    have h1 := markovChainLaw_dirac_hittingAfter_zero_ne_top hint hneg 0
    have hm := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℝ)) 1
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using (prob_compl_eq_zero_iff hm).mpr h1
  have hτ_pos (y : ℕ → ℝ) : (0 : WithTop ℕ) < τ y := by
    by_contra hle
    obtain ⟨j, ⟨hj1, hj0⟩, _⟩ := (Function.hittingAfter_le_iff (t := 0)).mp (not_lt.mp hle)
    omega
  have hy_zero {n : ℕ} {y : ℕ → ℝ} (hτn : τ y = ((n + 1 : ℕ) : WithTop ℕ)) : y (n + 1) = 0 := by
    obtain ⟨j, ⟨hj1, hjn⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := n + 1)).mp hτn.le
    have hge_wt : τ y ≤ (j : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (f := y) (A := {0}) (t₀ := 1) hj1 hj0
    rw [hτn] at hge_wt
    have hge : n + 1 ≤ j := WithTop.coe_le_coe.mp hge_wt
    rw [← Nat.le_antisymm hjn hge]; exact Set.mem_singleton_iff.mp hj0
  by_cases h0s : (0 : ℝ) ∈ s
  · have hL : ∑' n : ℕ, P₀ {y | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s} = 1 := by
      simp_rw [show ∀ n, {y : ℕ → ℝ | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s} =
        {y | τ y = ((n + 1 : ℕ) : WithTop ℕ)} from fun n ↦ by
        ext y; exact and_iff_left_iff_imp.mpr fun h ↦ (hy_zero h).symm ▸ h0s]
      have hdisj : Pairwise fun m n : ℕ ↦
          Disjoint {y : ℕ → ℝ | τ y = ((m + 1 : ℕ) : WithTop ℕ)}
            {y | τ y = ((n + 1 : ℕ) : WithTop ℕ)} := fun m n hmn ↦
        Set.disjoint_left.mpr fun y hm hn ↦
          hmn (Nat.succ.inj (WithTop.coe_injective (Eq.trans hm.symm hn)))
      rw [← measure_iUnion hdisj (fun n ↦ hτ_st.measurable' (.singleton _))]
      refine (measure_congr ?_).trans measure_univ
      filter_upwards [hτ_fin] with y hy
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hy
      have hmpos : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hτ_pos y)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨m - 1, hm.symm.trans
        (congrArg ((↑) : ℕ → WithTop ℕ) (Nat.sub_add_cancel hmpos).symm)⟩
    rw [hL]
    exact ((measure_congr ((markovChainLaw_dirac_ae_apply_zero κ 0).mono fun y hy0 ↦ by
      simpa [hy0, h0s] using hτ_pos y)).trans measure_univ).symm
  · have hempty (n : ℕ) :
        {y : ℕ → ℝ | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h hmem ↦ h0s (hy_zero h ▸ hmem)
    have hL : ∑' n : ℕ, P₀ {y | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s} = 0 := by
      simp_rw [hempty]; simp
    rw [hL, eq_comm, measure_eq_zero_iff_ae_notMem]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ 0] with y hy0; simp [hy0, h0s]

/-- One-step split of `{n < τ ∧ y(n+1) ∈ s}` into `{τ = n+1}` and `{n+1 < τ}`. -/
private lemma markovChainLaw_dirac_lt_hittingAfter_split {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y (n + 1) ∈ s} =
      markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
          {y : ℕ → ℝ | Function.hittingAfter y {0} 1 = ((n + 1 : ℕ) : WithTop ℕ) ∧
            y (n + 1) ∈ s} +
        markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
          {y : ℕ → ℝ | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧
            y (n + 1) ∈ s} := by
  let τ : (ℕ → ℝ) → WithTop ℕ := fun y ↦ Function.hittingAfter y {0} 1
  have hτ_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  have hlt_meas : MeasurableSet {y : ℕ → ℝ | ((n + 1 : ℕ) : WithTop ℕ) < τ y} := by
    rw [show {y : ℕ → ℝ | ((n + 1 : ℕ) : WithTop ℕ) < τ y} =
      {y | τ y ≤ ((n + 1 : ℕ) : WithTop ℕ)}ᶜ by ext y; simp]
    exact (Filtration.piLE.le (n + 1) _ (hτ_st (n + 1))).compl
  have hunion : {y : ℕ → ℝ | (n : WithTop ℕ) < τ y ∧ y (n + 1) ∈ s} =
      {y | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s} ∪
        {y | ((n + 1 : ℕ) : WithTop ℕ) < τ y ∧ y (n + 1) ∈ s} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases h : τ y with
    | top => exact ⟨fun ⟨_, hy⟩ ↦ Or.inr ⟨WithTop.coe_lt_top _, hy⟩, fun h ↦ h.elim
        (fun ⟨hc, _⟩ ↦ absurd hc WithTop.top_ne_coe) fun ⟨_, hy⟩ ↦ ⟨WithTop.coe_lt_top _, hy⟩⟩
    | coe m =>
      have hord : (n : WithTop ℕ) < (m : WithTop ℕ) ↔
          (m : WithTop ℕ) = ((n + 1 : ℕ) : WithTop ℕ) ∨
            ((n + 1 : ℕ) : WithTop ℕ) < (m : WithTop ℕ) := by
        simp only [Nat.cast_lt, Nat.cast_inj]; omega
      exact (and_congr_left' hord).trans or_and_right
  have hdisj : Disjoint {y : ℕ → ℝ | τ y = ((n + 1 : ℕ) : WithTop ℕ) ∧ y (n + 1) ∈ s}
      {y | ((n + 1 : ℕ) : WithTop ℕ) < τ y ∧ y (n + 1) ∈ s} :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ by
      have h1' : τ y = ((n + 1 : ℕ) : WithTop ℕ) := h1.1
      have h2' : ((n + 1 : ℕ) : WithTop ℕ) < τ y := h2.1
      rw [h1'] at h2'; exact lt_irrefl _ h2'
  exact (congrArg _ hunion).trans
    (measure_union hdisj (hlt_meas.inter ((measurable_pi_apply (n + 1)) hs)))

/-- Shift identity for countable sums in `ℝ≥0∞`. -/
private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) : f 0 + ∑' n, f (n + 1) = ∑' n, f n := by
  have h1 : Tendsto (fun N ↦ f 0 + ∑ n ∈ Finset.range N, f (n + 1)) atTop
      (𝓝 (f 0 + ∑' n, f (n + 1))) :=
    tendsto_const_nhds.add (ENNReal.tendsto_nat_tsum _)
  have h2 : Tendsto (fun N ↦ f 0 + ∑ n ∈ Finset.range N, f (n + 1)) atTop (𝓝 (∑' n, f n)) :=
    ((ENNReal.tendsto_nat_tsum f).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      rw [Function.comp_apply, Finset.sum_range_succ', add_comm]
  exact tendsto_nhds_unique h1 h2

/-- Pointwise invariance of the pre-return occupation sum on measurable sets. -/
private lemma tsum_lintegral_lindleyKernel_preReturn {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {s : Set ℝ} (hs : MeasurableSet s) :
    ∑' n : ℕ, ∫⁻ x, lindleyKernel μZ x s ∂(((markovChainLaw (Measure.dirac 0)
        (lindleyKernel μZ)).restrict
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1}).map (fun y ↦ y n)) =
      ∑' n : ℕ, (((markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)).restrict
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1}).map
        (fun y ↦ y n)) s := by
  have hrhs (n : ℕ) :
      (((markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)).restrict
          {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1}).map
          (fun y ↦ y n)) s =
        markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
          {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y n ∈ s} := by
    rw [Measure.map_apply (measurable_pi_apply n) hs,
      Measure.restrict_apply ((measurable_pi_apply n) hs)]
    congr 1; ext y; simp [and_comm]
  rw [tsum_congr (lintegral_lindleyKernel_preReturn_step hs),
    tsum_congr (markovChainLaw_dirac_lt_hittingAfter_split hs), tsum_add,
    tsum_markovChainLaw_dirac_hittingAfter_eq_succ hint hneg s, tsum_congr hrhs]
  exact ennreal_tsum_zero_add fun n : ℕ ↦
    markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
      {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y n ∈ s}

/-- Pre-return occupation measure is invariant under `lindleyKernel μZ`. -/
private lemma invariant_lindleyPreReturnOccupation {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    (lindleyKernel μZ).Invariant (Measure.sum fun n : ℕ ↦
      ((markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)).restrict
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1}).map
        (fun y ↦ y n)) := by
  rw [Kernel.Invariant]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_sum_measure, Measure.sum_apply _ hs]
  exact tsum_lintegral_lindleyKernel_preReturn hint hneg hs

/-- **Cycle-occupation identity**: under negative drift,
`∑' n, P₀ {y | n < Function.hittingAfter y {0} 1 ∧ y n ∈ B} = (π_L {0})⁻¹ * π_L B`. -/
theorem tsum_markovChainLaw_dirac_lt_hittingAfter_and_mem {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∑' n : ℕ, markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y n ∈ B} =
      (lindleyStationaryMeasure μZ {0})⁻¹ * lindleyStationaryMeasure μZ B := by
  let κ := lindleyKernel μZ
  let π := lindleyStationaryMeasure μZ
  let P₀ := markovChainLaw (Measure.dirac 0) κ
  let Pπ := markovChainLaw π κ
  let τ : (ℕ → ℝ) → WithTop ℕ := fun y ↦ Function.hittingAfter y {0} 1
  have hτ_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  have hlt_meas (n : ℕ) : MeasurableSet {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} := by
    rw [show {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} = {y | τ y ≤ (n : WithTop ℕ)}ᶜ by ext y; simp]
    exact (Filtration.piLE.le n _ (hτ_st n)).compl
  let ν₀ : Measure ℝ :=
    Measure.sum fun n : ℕ ↦ (P₀.restrict {y | (n : WithTop ℕ) < τ y}).map (fun y ↦ y n)
  have hν₀_apply {s : Set ℝ} (hs : MeasurableSet s) :
      ν₀ s = ∑' n : ℕ, P₀ {y | (n : WithTop ℕ) < τ y ∧ y n ∈ s} := by
    rw [Measure.sum_apply _ hs]
    refine tsum_congr fun n ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply n) hs,
      Measure.restrict_apply ((measurable_pi_apply n) hs)]
    congr 1; ext y; simp [and_comm]
  have hshift_mp :=
    (invariant_lindleyStationaryMeasure hint hneg).measurePreserving_shift_markovChainLaw
  let a (n : ℕ) : ℝ≥0∞ := Pπ {y : ℕ → ℝ | ∀ j < n, y j ≠ 0}
  have ha_meas (n : ℕ) : MeasurableSet {y : ℕ → ℝ | ∀ j < n, y j ≠ 0} := by
    rw [show {y : ℕ → ℝ | ∀ j < n, y j ≠ 0} = ⋂ j ∈ Finset.range n, {y | y j ≠ 0} by ext y; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦ ((measurable_pi_apply j) (.singleton 0)).compl
  have ha_step (n : ℕ) : a n = π {0} * P₀ {y | (n : WithTop ℕ) < τ y} + a (n + 1) := by
    have hshift_eq : a n = Pπ {y : ℕ → ℝ | ∀ j < n, y (j + 1) ≠ 0} := by
      simpa [a, shift_apply] using (hshift_mp.measure_preimage (ha_meas n).nullMeasurableSet).symm
    have hunion : {y : ℕ → ℝ | ∀ j < n, y (j + 1) ≠ 0} =
        {y | y 0 = 0 ∧ (n : WithTop ℕ) < τ y} ∪ {y | ∀ j < n + 1, y j ≠ 0} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]
      have hlt_iff : (n : WithTop ℕ) < τ y ↔ ∀ j < n, y (j + 1) ≠ 0 := by
        refine ⟨fun hlt j hj h0 ↦ (hlt.trans_le ((Function.hittingAfter_le_of_mem (Nat.succ_pos j)
          (Set.mem_singleton_iff.mpr h0)).trans (WithTop.coe_le_coe.mpr hj))).false, fun hne ↦ ?_⟩
        by_contra hle
        obtain ⟨j, ⟨hj1, hjn⟩, h0⟩ := (Function.hittingAfter_le_iff (t := n)).mp (not_lt.mp hle)
        exact hne (j - 1) (by omega)
          (by rw [Nat.sub_add_cancel hj1]; exact Set.mem_singleton_iff.mp h0)
      rw [hlt_iff]
      by_cases hy0 : y 0 = 0
      · exact ⟨fun h ↦ Or.inl ⟨hy0, h⟩,
          fun h ↦ h.elim And.right fun h' ↦ absurd hy0 (h' 0 (Nat.succ_pos n))⟩
      · exact ⟨fun h ↦ Or.inr fun j hj ↦ by
            cases j with | zero => exact hy0 | succ m => exact h m (by omega),
          fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hy0) fun h2 j hj ↦ h2 (j + 1) (Nat.succ_lt_succ hj)⟩
    have hcomp_zero : Pπ {y | y 0 = 0 ∧ (n : WithTop ℕ) < τ y} =
        π {0} * P₀ {y | (n : WithTop ℕ) < τ y} := by
      have hmeas_int : MeasurableSet {y : ℕ → ℝ | y 0 = 0 ∧ (n : WithTop ℕ) < τ y} :=
        ((measurable_pi_apply 0) (.singleton 0)).inter (hlt_meas n)
      rw [show Pπ = markovChainLaw π κ from rfl, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hmeas_int (Kernel.aemeasurable _)]
      have hker (x : ℝ) : κ.markovChainKernel x {y | y 0 = 0 ∧ (n : WithTop ℕ) < τ y} =
          ({0} : Set ℝ).indicator (fun _ ↦ P₀ {y | (n : WithTop ℕ) < τ y}) x := by
        rw [Kernel.markovChainKernel_apply]
        by_cases hx0 : x = 0
        · subst hx0; simp only [Set.mem_singleton_iff, Set.indicator_of_mem, P₀]
          exact measure_congr ((markovChainLaw_dirac_ae_apply_zero κ 0).mono fun y hy0 ↦ by
            simp [hy0])
        · simp only [Set.mem_singleton_iff, hx0, not_false_eq_true, Set.indicator_of_notMem]
          rw [measure_eq_zero_iff_ae_notMem]
          exact (markovChainLaw_dirac_ae_apply_zero κ x).mono fun y hyx ↦ by simp [hyx, hx0]
      simp_rw [hker]
      rw [lintegral_indicator (.singleton 0), lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    have hdisj : Disjoint {y : ℕ → ℝ | y 0 = 0 ∧ (n : WithTop ℕ) < τ y}
        {y | ∀ j < n + 1, y j ≠ 0} :=
      Set.disjoint_left.mpr fun y h1 h2 ↦ h2 0 (Nat.succ_pos n) h1.1
    rw [hshift_eq, hunion, measure_union hdisj (ha_meas (n + 1)), hcomp_zero]
  have ha_telescope (N : ℕ) :
      (∑ n ∈ Finset.range N, π {0} * P₀ {y | (n : WithTop ℕ) < τ y}) + a N = 1 := by
    induction N with
    | zero => simp [a]
    | succ N ih => rw [Finset.sum_range_succ, add_assoc, ← ha_step N, ih]
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have hinter : Pπ (⋂ n : ℕ, {y : ℕ → ℝ | ∀ j < n, y j ≠ 0}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_infinite_zero_visits_markovChainLaw (ν := π) hint hneg] with y hy
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_not]
      obtain ⟨j, hj⟩ := hy.nonempty; exact ⟨j + 1, j, Nat.lt_succ_self j, hj⟩
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (ha_meas n).nullMeasurableSet)
      (fun _ _ hmn _ hy j hj ↦ hy j (lt_of_lt_of_le hj hmn)) ⟨0, measure_ne_top _ _⟩
  have hprod_one : π {0} * ν₀ Set.univ = 1 := by
    have htsum_eq : ∑' n : ℕ, π {0} * P₀ {y | (n : WithTop ℕ) < τ y} = 1 :=
      tendsto_nhds_unique (by simpa using (ENNReal.tendsto_nat_tsum _).add ha_tendsto)
        (tendsto_const_nhds.congr fun N ↦ (ha_telescope N).symm)
    rw [hν₀_apply MeasurableSet.univ, ← ENNReal.tsum_mul_left]
    simpa only [Set.mem_univ, and_true] using htsum_eq
  have hpi0_pos := lindleyStationaryMeasure_singleton_zero_pos hint hneg
  let π' : Measure ℝ := π {0} • ν₀
  have hπ'_prob : IsProbabilityMeasure π' := ⟨by simp [π', hprod_one]⟩
  have hν₀_inv : κ.Invariant ν₀ := invariant_lindleyPreReturnOccupation hint hneg
  have hπ'_inv : κ.Invariant π' := by
    rw [Kernel.Invariant]; ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_smul_measure,
      ← Measure.bind_apply hs (Kernel.aemeasurable _), hν₀_inv.def]; rfl
  have hB_eq : π {0} * ν₀ B = π B := by
    simpa [π'] using congrArg (fun ρ : Measure ℝ ↦ ρ B)
      (eq_lindleyStationaryMeasure_of_invariant hint hneg hπ'_inv)
  rw [← hν₀_apply hB, ← hB_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel hpi0_pos.ne' (measure_ne_top _ _), one_mul]

/-- **Kac's formula (extended expectation)** under `markovChainLaw (Measure.dirac 0)`. -/
theorem lintegral_lindleyCycleLen_dirac_zero {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∫⁻ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ≥0∞)
      ∂markovChainLaw (Measure.dirac 0) (lindleyKernel μZ) =
      (lindleyStationaryMeasure μZ {0})⁻¹ := by
  let P₀ := markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)
  let τ : (ℕ → ℝ) → WithTop ℕ := fun y ↦ Function.hittingAfter y {0} 1
  have hτ_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  have hlt_meas (n : ℕ) : MeasurableSet {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} := by
    rw [show {y : ℕ → ℝ | (n : WithTop ℕ) < τ y} = {y | τ y ≤ (n : WithTop ℕ)}ᶜ by ext y; simp]
    exact (Filtration.piLE.le n _ (hτ_st n)).compl
  have hτ_fin : ∀ᵐ y ∂P₀, τ y ≠ ⊤ := by
    rw [ae_iff]
    have h1 := markovChainLaw_dirac_hittingAfter_zero_ne_top hint hneg 0
    have hm := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℝ)) 1
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using (prob_compl_eq_zero_iff hm).mpr h1
  have hlen_eq : ∀ᵐ y ∂P₀, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ≥0∞) =
      ∑' n : ℕ, {y : ℕ → ℝ | (n : WithTop ℕ) < τ y}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    filter_upwards [hτ_fin] with y hy
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hy
    rw [lindleyCycleLen_zero, lindleyRegenTime_def, lindleyRegenTimeWithTop_zero_eq_hittingAfter]
    change (((τ y).untopD 0 : ℕ) : ℝ≥0∞) = _
    rw [← hm, WithTop.untopD_coe]
    rw [tsum_eq_sum (s := Finset.range m) (fun n hn ↦ by
      have hge : ¬ (n : WithTop ℕ) < τ y := by
        rw [← hm, not_lt]
        exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
      exact Set.indicator_of_notMem hge (fun _ ↦ (1 : ℝ≥0∞)))]
    calc (m : ℝ≥0∞) = ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
      _ = _ := Finset.sum_congr rfl fun n hn ↦ by
          have hlt : (n : WithTop ℕ) < τ y := hm ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn)
          exact (Set.indicator_of_mem hlt (fun _ ↦ (1 : ℝ≥0∞))).symm
  rw [lintegral_congr_ae hlen_eq,
    lintegral_tsum fun n ↦ (measurable_const.indicator (hlt_meas n)).aemeasurable]
  have hocc := tsum_markovChainLaw_dirac_lt_hittingAfter_and_mem hint hneg MeasurableSet.univ
  simpa [P₀, τ, lintegral_indicator (hlt_meas _)] using hocc

/-- Integrability of `lindleyCycleLen coord 0` under `P₀`. -/
theorem integrable_lindleyCycleLen_dirac_zero {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ))
      (markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)) := by
  refine ⟨((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_lindleyCycleLen measurable_pi_apply 0)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, show (fun y : ℕ → ℝ ↦ ‖(lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ)‖ₑ) =
    fun y ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ≥0∞) by ext y; simp,
    lintegral_lindleyCycleLen_dirac_zero hint hneg]
  exact ENNReal.inv_lt_top.mpr (lindleyStationaryMeasure_singleton_zero_pos hint hneg)

/-- **Kac's formula (Bochner expectation)** under `markovChainLaw (Measure.dirac 0)`. -/
theorem integral_lindleyCycleLen_dirac_zero {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ)
      ∂markovChainLaw (Measure.dirac 0) (lindleyKernel μZ) =
      ((lindleyStationaryMeasure μZ).real {0})⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (integrable_lindleyCycleLen_dirac_zero hint hneg).aestronglyMeasurable,
    show (fun y : ℕ → ℝ ↦ ENNReal.ofReal (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ)) =
      fun y ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ≥0∞) by ext y; simp,
    lintegral_lindleyCycleLen_dirac_zero hint hneg, ENNReal.toReal_inv]; rfl

/-- The expected cycle length under `P₀` is at least `1`. -/
theorem one_le_integral_lindleyCycleLen_dirac_zero {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    1 ≤ ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ)
      ∂markovChainLaw (Measure.dirac 0) (lindleyKernel μZ) := by
  rw [integral_lindleyCycleLen_dirac_zero hint hneg]
  exact (one_le_inv₀ (lindleyStationaryMeasure_real_singleton_zero_pos hint hneg)).mpr
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))

/-- Cycle-occupation identity on `WalkStepSpace`. -/
theorem tsum_walkStepLaw_lt_firstReturn_and_mem {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {B : Set ℝ} (hB : MeasurableSet B) :
    ∑' n : ℕ, walkStepLaw μZ
        {ω : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk ω ∧ walkPartialSum n ω ∈ B} =
      (lindleyStationaryMeasure μZ {0})⁻¹ * lindleyStationaryMeasure μZ B := by
  let Φ (ω : WalkStepSpace) (n : ℕ) : ℝ := lindleyWait 0 ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  rw [← tsum_markovChainLaw_dirac_lt_hittingAfter_and_mem hint hneg hB]
  refine tsum_congr fun n ↦ ?_
  have hst : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ))
      (fun y ↦ Function.hittingAfter y {0} 1) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton 0)
  have hm : MeasurableSet {y : ℕ → ℝ |
      (n : WithTop ℕ) < Function.hittingAfter y {0} 1 ∧ y n ∈ B} := by
    have h1 : MeasurableSet
        {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1} := by
      rw [show {y : ℕ → ℝ | (n : WithTop ℕ) < Function.hittingAfter y {0} 1} =
        {y | Function.hittingAfter y {0} 1 ≤ (n : WithTop ℕ)}ᶜ by ext y; simp]
      exact (Filtration.piLE.le n _ (hst n)).compl
    exact h1.inter ((measurable_pi_apply n) hB)
  rw [← (hasLaw_lindleyWait_zero_markovChainLaw μZ).map_eq, Measure.map_apply hΦ_meas hm]
  congr 1; ext ω
  exact and_congr_right fun hlt ↦ by
    change walkPartialSum n ω ∈ B ↔ lindleyWait 0 ω (fun _ ↦ 0) n ∈ B
    rw [lindleyWait_zero_eq_walkPartialSum_of_lt_firstReturn hlt]

/-- Kac's formula on `WalkStepSpace`. -/
theorem integral_lindleyWalkCycleLen {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ =
      ((lindleyStationaryMeasure μZ).real {0})⁻¹ := by
  let Φ (ω : WalkStepSpace) (n : ℕ) : ℝ := lindleyWait 0 ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  have hmap := integral_map hΦ_meas.aemeasurable
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_lindleyCycleLen measurable_pi_apply 0)).aestronglyMeasurable
    (μ := walkStepLaw μZ)
  rw [← integral_lindleyCycleLen_dirac_zero hint hneg,
    ← (hasLaw_lindleyWait_zero_markovChainLaw μZ).map_eq]
  change _ = ∫ y, ((fun n : ℕ ↦ (n : ℝ)) ∘ lindleyCycleLen (fun n y ↦ y n) 0) y
      ∂(walkStepLaw μZ).map Φ
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hreg : lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) 0 (Φ ω) =
      lindleyFirstReturnWalk ω :=
    lindleyRegenTimeWithTop_zero_eq_hittingAfter (fun n (y : ℕ → ℝ) ↦ y n) (Φ ω)
  simp [lindleyCycleLen_zero, lindleyRegenTime_def, hreg, lindleyWalkCycleLen_def]

/-- Pathwise shift identity: when all regeneration times of `y` are finite, the `(k + 1)`-st cycle
equals the `0`-th cycle of the path shifted to `S_k(y)`. -/
private lemma lindleyCycle_succ_eq_shift {y : ℕ → ℝ} {k : ℕ}
    (hy : ∀ j, lindleyRegenTimeWithTop (fun n y ↦ y n) j y ≠ ⊤) :
    (lindleyCycleLen (fun n y ↦ y n) (k + 1) y, lindleyCycleMax (fun n y ↦ y n) (k + 1) y) =
      (lindleyCycleLen (fun n y ↦ y n) 0
          (stoppedValue (fun n ↦ (shift ℝ)^[n]) (lindleyRegenTimeWithTop (fun n y ↦ y n) k) y),
        lindleyCycleMax (fun n y ↦ y n) 0
          (stoppedValue (fun n ↦ (shift ℝ)^[n])
            (lindleyRegenTimeWithTop (fun n y ↦ y n) k) y)) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hy k)
  obtain ⟨m', hm'⟩ := WithTop.ne_top_iff_exists.mp (hy (k + 1))
  have hr_ex : ∃ r : ℕ, successiveVisit (fun n y ↦ y (n + 1)) 0 k y = r ∧ r + 1 = m := by
    cases hs : successiveVisit (fun n y ↦ y (n + 1)) 0 k y with
    | top => simp [lindleyRegenTimeWithTop_def, hs] at hm
    | coe r =>
      exact ⟨r, rfl,
        WithTop.coe_injective (by simpa [lindleyRegenTimeWithTop_def, hs] using hm.symm)⟩
  obtain ⟨r, hr_sv, hr_eq⟩ := hr_ex
  have hlt_mm' : m < m' := by
    have hlt_sv := successiveVisit_lt_succ (by simp [hr_sv] :
      successiveVisit (fun n y ↦ y (n + 1)) 0 k y ≠ ⊤)
    cases hs' : successiveVisit (fun n y ↦ y (n + 1)) 0 (k + 1) y with
    | top => simp [lindleyRegenTimeWithTop_def, hs'] at hm'
    | coe r' =>
      have hr'_eq : r' + 1 = m' :=
        WithTop.coe_injective (by simpa [lindleyRegenTimeWithTop_def, hs'] using hm'.symm)
      rw [hr_sv, hs'] at hlt_sv; have : r < r' := WithTop.coe_lt_coe.mp hlt_sv; omega
  have hhit_eq : Function.hittingAfter (fun n ↦ y (n + 1)) {0} m = ((m' - 1 : ℕ) : WithTop ℕ) := by
    have h1 := successiveVisit_succ_eq_hittingAfter hr_sv
    rw [hr_eq] at h1
    cases hs' : successiveVisit (fun n y ↦ y (n + 1)) 0 (k + 1) y with
    | top => simp [lindleyRegenTimeWithTop_def, hs'] at hm'
    | coe r' =>
      have hr'_eq : r' + 1 = m' :=
        WithTop.coe_injective (by simpa [lindleyRegenTimeWithTop_def, hs'] using hm'.symm)
      rw [← h1, hs']; exact congrArg ((↑) : ℕ → WithTop ℕ) (by omega)
  have hshift_first : lindleyRegenTimeWithTop (fun n y ↦ y n) 0 ((shift ℝ)^[m] y) =
      ((m' - m : ℕ) : WithTop ℕ) := by
    rw [lindleyRegenTimeWithTop_zero_eq_hittingAfter]
    refine le_antisymm ?_ ?_
    · obtain ⟨j, ⟨hjm, hjm'⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := m' - 1)).mp hhit_eq.le
      have hge_wt := Function.hittingAfter_le_of_mem (f := fun n ↦ y (n + 1)) (A := {0})
        (t₀ := m) hjm hj0
      rw [hhit_eq] at hge_wt
      have hge : m' - 1 ≤ j := WithTop.coe_le_coe.mp hge_wt
      have hj_eq : j + 1 = m' := by omega
      have hmem : y m' = 0 := hj_eq ▸ Set.mem_singleton_iff.mp hj0
      exact Function.hittingAfter_le_of_mem (f := ((shift ℝ)^[m] y)) (A := {0}) (t₀ := 1)
        (t := m' - m) (by omega)
        (by simp [shift_iterate_apply, Nat.sub_add_cancel hlt_mm'.le, hmem])
    · cases hh : Function.hittingAfter ((shift ℝ)^[m] y) {0} 1 with
      | top => simp
      | coe d =>
        obtain ⟨j, ⟨hj1, hjd⟩, hj0⟩ := (Function.hittingAfter_le_iff (t := d)).mp hh.le
        have hmem : y (j + m) = 0 := by simpa [shift_iterate_apply] using hj0
        have hle := Function.hittingAfter_le_of_mem (f := fun n ↦ y (n + 1)) (A := {0})
          (t₀ := m) (t := j + m - 1) (by omega)
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j + m)] using hmem)
        rw [hhit_eq] at hle
        have hle_nat : m' - 1 ≤ j + m - 1 := WithTop.coe_le_coe.mp hle
        have hm'_le : m' - m ≤ d := by omega
        exact WithTop.coe_le_coe.mpr hm'_le
  have hθ : stoppedValue (fun n ↦ (shift ℝ)^[n]) (lindleyRegenTimeWithTop (fun n y ↦ y n) k) y =
      (shift ℝ)^[m] y := by
    simp only [stoppedValue, ← hm, WithTop.untopA, WithTop.untopD_coe]
  have hSm : lindleyRegenTime (fun n y ↦ y n) k y = m := by
    rw [lindleyRegenTime_def, ← hm, WithTop.untopD_coe]
  have hSm' : lindleyRegenTime (fun n y ↦ y n) (k + 1) y = m' := by
    rw [lindleyRegenTime_def, ← hm', WithTop.untopD_coe]
  have hS0 : lindleyRegenTime (fun n y ↦ y n) 0 ((shift ℝ)^[m] y) = m' - m := by
    rw [lindleyRegenTime_def, hshift_first]; rfl
  refine Prod.ext (by simp [lindleyCycleLen_succ, lindleyCycleLen_zero, hθ, hSm, hSm', hS0]) ?_
  dsimp only
  rw [lindleyCycleMax_succ, lindleyCycleMax_zero, hθ, hSm, hSm', hS0,
    lindleyWindowMax_def, lindleyWindowMax_def, dite_eq_left hlt_mm',
    dite_eq_left (Nat.sub_pos_of_lt hlt_mm')]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
  · obtain ⟨hjm, hjm'⟩ := Finset.mem_Ico.mp hj
    have hle := Finset.le_sup' (fun i ↦ ((shift ℝ)^[m] y) i)
      (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩ : j - m ∈ Finset.Ico 0 (m' - m))
    simpa only [shift_iterate_apply, Nat.sub_add_cancel hjm] using hle
  · obtain ⟨_, him⟩ := Finset.mem_Ico.mp hi
    have hle := Finset.le_sup' (fun j ↦ y j)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ : i + m ∈ Finset.Ico m m')
    simpa only [shift_iterate_apply] using hle

/-- First cycle under `markovChainLaw (Measure.dirac 0)` has the same law as
`(lindleyWalkCycleLen, lindleyWalkCycleMax)` under `walkStepLaw μZ`. -/
private lemma hasLaw_lindleyCycle_zero_dirac {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    HasLaw (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y,
        lindleyCycleMax (fun n y ↦ y n) 0 y))
      ((walkStepLaw μZ).map (fun ω ↦ (lindleyWalkCycleLen ω, lindleyWalkCycleMax ω)))
      (markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)) := by
  let Φ (ω : WalkStepSpace) (n : ℕ) : ℝ := lindleyWait 0 ω (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun _ ↦
    measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
      (fun _ _ ↦ measurable_const)
  have hcyc_meas : Measurable (fun y : ℕ → ℝ ↦
      (lindleyCycleLen (fun n y ↦ y n) 0 y, lindleyCycleMax (fun n y ↦ y n) 0 y)) :=
    (measurable_lindleyCycleLen measurable_pi_apply 0).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply 0)
  refine ⟨hcyc_meas.aemeasurable, ?_⟩
  rw [← (hasLaw_lindleyWait_zero_markovChainLaw μZ).map_eq, Measure.map_map hcyc_meas hΦ_meas]
  refine Measure.map_congr ?_
  filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hreg : lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) 0 (Φ ω) =
      lindleyFirstReturnWalk ω :=
    lindleyRegenTimeWithTop_zero_eq_hittingAfter (fun n (y : ℕ → ℝ) ↦ y n) (Φ ω)
  have hlen : lindleyCycleLen (fun n y ↦ y n) 0 (Φ ω) = lindleyWalkCycleLen ω := by
    simp [lindleyCycleLen_zero, lindleyRegenTime_def, hreg, lindleyWalkCycleLen_def]
  refine Prod.ext hlen ?_
  simp only [Function.comp_apply, lindleyCycleMax_zero, lindleyWalkCycleMax_def,
    lindleyRegenTime_def, hreg, lindleyWalkCycleLen_def, ← hm, WithTop.untopD_coe,
    lindleyWindowMax_def]
  split_ifs with h
  · exact Finset.sup'_congr (Finset.nonempty_Ico.mpr h) rfl fun j hj ↦
      lindleyWait_zero_eq_walkPartialSum_of_lt_firstReturn
        (hm ▸ WithTop.coe_lt_coe.mpr (Finset.mem_Ico.mp hj).2)
  · rfl

/-- For every `k : ℕ`, the `(k + 1)`-st cycle `(W_{k+1}, Y_{k+1})` has the same law as
`(lindleyWalkCycleLen, lindleyWalkCycleMax)` under `walkStepLaw μZ`. -/
theorem hasLaw_lindleyCycle_succ {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) (k : ℕ) :
    HasLaw (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) (k + 1) y,
        lindleyCycleMax (fun n y ↦ y n) (k + 1) y))
      ((walkStepLaw μZ).map (fun ω ↦ (lindleyWalkCycleLen ω, lindleyWalkCycleMax ω)))
      (markovChainLaw ν (lindleyKernel μZ)) := by
  let κ := lindleyKernel μZ
  let Pν := markovChainLaw ν κ
  let S := lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k
  have hS_st := isStoppingTime_lindleyRegenTimeWithTop k
  have hS_fin : ∀ᵐ y ∂Pν, S y ≠ ⊤ :=
    (ae_lindleyRegenTimeWithTop_ne_top (ν := ν) hint hneg).mono fun _ h ↦ h k
  have hS_zero : ∀ y ∈ Set.univ ∩ {y : ℕ → ℝ | S y ≠ ⊤},
      stoppedValue (fun n (y : ℕ → ℝ) ↦ y n) S y = 0 := by
    rintro y ⟨_, hy⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hy
    simp only [stoppedValue, ← hm, WithTop.untopA, WithTop.untopD_coe]
    cases hs : successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k y with
    | top => simp [S, lindleyRegenTimeWithTop_def, hs] at hm
    | coe r =>
      have hmr : r + 1 = m :=
        WithTop.coe_injective (by simpa [S, lindleyRegenTimeWithTop_def, hs] using hm.symm)
      rw [← hmr]; exact (successiveVisit_eq_coe_iff.mp hs).1
  have hstrong := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    ν κ hS_st MeasurableSet.univ hS_zero
  have hrestrict : Pν.restrict (Set.univ ∩ {y | S y ≠ ⊤}) = Pν := by
    rw [Set.univ_inter]; exact Measure.restrict_eq_self_of_ae_mem hS_fin
  have hprob : Pν (Set.univ ∩ {y | S y ≠ ⊤}) = 1 := by
    rw [Set.univ_inter, ← Measure.restrict_apply_univ,
      Measure.restrict_eq_self_of_ae_mem hS_fin, measure_univ]
  rw [hrestrict, hprob, one_smul] at hstrong
  let firstCyc (y : ℕ → ℝ) :=
    (lindleyCycleLen (fun n y ↦ y n) 0 y, lindleyCycleMax (fun n y ↦ y n) 0 y)
  have hfirst_meas : Measurable firstCyc :=
    (measurable_lindleyCycleLen measurable_pi_apply 0).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply 0)
  have hθ_meas : Measurable (stoppedValue (fun n ↦ (shift ℝ)^[n]) S) :=
    measurable_stoppedValue_of_countable measurable_shift_iterate hS_st.measurable'
  have hcyc_meas : Measurable (fun y : ℕ → ℝ ↦
      (lindleyCycleLen (fun n y ↦ y n) (k + 1) y, lindleyCycleMax (fun n y ↦ y n) (k + 1) y)) :=
    (measurable_lindleyCycleLen measurable_pi_apply (k + 1)).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply (k + 1))
  refine ⟨hcyc_meas.aemeasurable, ?_⟩
  rw [Measure.map_congr ((ae_lindleyRegenTimeWithTop_ne_top (ν := ν) hint hneg).mono
      fun _ hy ↦ lindleyCycle_succ_eq_shift hy),
    show (fun y ↦ firstCyc (stoppedValue (fun n ↦ (shift ℝ)^[n]) S y)) =
      firstCyc ∘ stoppedValue (fun n ↦ (shift ℝ)^[n]) S from rfl,
    ← Measure.map_map hfirst_meas hθ_meas, hstrong]
  exact (hasLaw_lindleyCycle_zero_dirac hint hneg).map_eq

/-- For `j ≤ k`, the `j`-th cycle `(W_j, Y_j)` is measurable with respect to the stopped
σ-algebra of `S_k`. -/
private lemma measurableSet_lindleyCycle_stopped {k j : ℕ} (hjk : j ≤ k)
    {E : Set (ℕ × ℝ)} (hE : MeasurableSet E) :
    MeasurableSet[(isStoppingTime_lindleyRegenTimeWithTop k).measurableSpace]
      ((fun y : ℕ → ℝ ↦
        (lindleyCycleLen (fun n y ↦ y n) j y, lindleyCycleMax (fun n y ↦ y n) j y)) ⁻¹' E) := by
  let cyc (i : ℕ) (y : ℕ → ℝ) : ℕ × ℝ :=
    (lindleyCycleLen (fun n y ↦ y n) i y, lindleyCycleMax (fun n y ↦ y n) i y)
  have hcyc_meas : Measurable (cyc j) :=
    (measurable_lindleyCycleLen measurable_pi_apply j).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply j)
  have hiSup_pi : ⨆ t : ℕ, Filtration.piLE (X := fun _ : ℕ ↦ ℝ) t = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun t ↦ Filtration.piLE.le t) (iSup_le fun n ↦ ?_)
    exact le_trans (fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := hs
      exact Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℝ) n ht)
      (le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) n)
  rw [(isStoppingTime_lindleyRegenTimeWithTop k).measurableSet]
  refine ⟨by rw [hiSup_pi]; exact hcyc_meas hE, fun n ↦ ?_⟩
  suffices hSn_eq : (cyc j ⁻¹' E) ∩
      {ω | lindleyRegenTimeWithTop (fun n y ↦ y n) k ω ≤ (n : WithTop ℕ)} =
      ⋃ a ≤ n, ⋃ b ≤ n,
        ({y | (if j = 0 then 0 else lindleyRegenTimeWithTop (fun n y ↦ y n) (j - 1) y) =
              (a : WithTop ℕ) ∧
              lindleyRegenTimeWithTop (fun n y ↦ y n) j y = (b : WithTop ℕ) ∧
              lindleyRegenTimeWithTop (fun n y ↦ y n) k y ≤ (n : WithTop ℕ)} ∩
          {y | (b - a, lindleyWindowMax (fun n y ↦ y n) a b y) ∈ E}) by
    refine hSn_eq ▸ ?_
    have hst_eq (i a : ℕ) (ha : a ≤ n) :
        MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
          {y | lindleyRegenTimeWithTop (fun n y ↦ y n) i y = (a : WithTop ℕ)} := by
      have h1 := Filtration.piLE.mono ha _ (isStoppingTime_lindleyRegenTimeWithTop i a)
      cases a with
      | zero =>
        exact (show {y : ℕ → ℝ | lindleyRegenTimeWithTop (fun n y ↦ y n) i y = (0 : WithTop ℕ)} =
          {y : ℕ → ℝ | lindleyRegenTimeWithTop (fun n y ↦ y n) i y ≤ (0 : WithTop ℕ)} by
          ext y; simp) ▸ h1
      | succ a =>
        have h2 := Filtration.piLE.mono (Nat.le_of_succ_le ha) _
          (isStoppingTime_lindleyRegenTimeWithTop i a)
        exact (show {y : ℕ → ℝ |
            lindleyRegenTimeWithTop (fun n y ↦ y n) i y = ((a + 1 : ℕ) : WithTop ℕ)} =
          {y : ℕ → ℝ | lindleyRegenTimeWithTop (fun n y ↦ y n) i y ≤ ((a + 1 : ℕ) : WithTop ℕ)} \
            {y : ℕ → ℝ | lindleyRegenTimeWithTop (fun n y ↦ y n) i y ≤ (a : WithTop ℕ)} by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          cases lindleyRegenTimeWithTop (fun n y ↦ y n) i y with
          | top =>
            exact ⟨fun h ↦ absurd h.symm (WithTop.natCast_ne_top _),
              fun ⟨h, _⟩ ↦ absurd (top_le_iff.mp h) (WithTop.natCast_ne_top _)⟩
          | coe m =>
            change (m : WithTop ℕ) = ((a + 1 : ℕ) : WithTop ℕ) ↔
              (m : WithTop ℕ) ≤ ((a + 1 : ℕ) : WithTop ℕ) ∧ ¬ (m : WithTop ℕ) ≤ (a : WithTop ℕ)
            simp only [Nat.cast_inj, Nat.cast_le]; omega) ▸ (h1.diff h2)
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun ha ↦
      MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun hb ↦ ?_
    have hm1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
        {y | (if j = 0 then 0 else lindleyRegenTimeWithTop (fun n y ↦ y n) (j - 1) y) =
          (a : WithTop ℕ)} := by
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte]
        by_cases ha0 : (0 : WithTop ℕ) = (a : WithTop ℕ) <;> simp [ha0]
      · simp only [hj0, ↓reduceIte]; exact hst_eq (j - 1) a ha
    have hm_win : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
        {y | (b - a, lindleyWindowMax (fun n y ↦ y n) a b y) ∈ E} := by
      have hcoord_m (i : ℕ) (hi : i ≤ n) :
          Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] (fun y : ℕ → ℝ ↦ y i) := by
        rw [Filtration.piLE_eq_comap_prefix (α := ℝ) n]
        exact (measurable_pi_apply (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1))).comp
          (comap_measurable (fun x : ℕ → ℝ ↦ fun j : Fin (n + 1) ↦ x j))
      have hwm : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
          (lindleyWindowMax (fun n y ↦ y n) a b) := by
        rw [funext (lindleyWindowMax_def (fun n (y : ℕ → ℝ) ↦ y n) a b)]
        split_ifs with h
        · have hm : ∀ s : Finset ℕ, (hs : s.Nonempty) → (∀ i ∈ s, i ≤ n) →
              Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
                (fun y : ℕ → ℝ ↦ s.sup' hs fun i ↦ y i) := by
            intro s hs
            induction hs using Finset.Nonempty.cons_induction with
            | singleton i => intro hi; simpa using hcoord_m i (hi i (Finset.mem_singleton_self i))
            | cons i s hi hs ih =>
              intro hle
              rw [show (fun y : ℕ → ℝ ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty _)
                  fun j ↦ y j) = fun y ↦ y i ⊔ s.sup' hs fun j ↦ y j from
                funext fun y ↦ Finset.sup'_cons hs _]
              exact (hcoord_m i (hle i (Finset.mem_cons_self i s))).max
                (ih fun j hj ↦ hle j (Finset.mem_cons_of_mem hj))
          exact hm (Finset.Ico a b) (Finset.nonempty_Ico.mpr h) fun i hi ↦
            (Finset.mem_Ico.mp hi).2.le.trans hb
        · exact @measurable_const _ _ _ (Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n) _
      exact (measurable_const.prodMk hwm) hE
    exact (hm1.inter ((hst_eq j b hb).inter (isStoppingTime_lindleyRegenTimeWithTop k n))).inter
      hm_win
  ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
    exists_prop]
  have hmono : ∀ i₁ i₂, i₁ ≤ i₂ →
      lindleyRegenTimeWithTop (fun n y ↦ y n) i₁ y ≤
        lindleyRegenTimeWithTop (fun n y ↦ y n) i₂ y :=
    fun _ _ h ↦ add_le_add_left (successiveVisit_monotone _ _ _ h) 1
  constructor
  · rintro ⟨hyE, hSk⟩
    have hSj := (hmono j k hjk).trans hSk
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hSj)
    have hbn : b ≤ n := WithTop.coe_le_coe.mp (hb ▸ hSj)
    have hSb : lindleyRegenTime (fun n y ↦ y n) j y = b := by
      rw [lindleyRegenTime_def, ← hb]; rfl
    cases j with
    | zero =>
      refine ⟨0, Nat.zero_le n, b, hbn, ⟨rfl, hb.symm, hSk⟩, ?_⟩
      simpa [cyc, lindleyCycleLen_zero, lindleyCycleMax_zero, hSb] using hyE
    | succ j' =>
      have hSj' := (hmono j' (j' + 1) (Nat.le_succ j')).trans hSj
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hSj')
      have hSa : lindleyRegenTime (fun n y ↦ y n) j' y = a := by
        rw [lindleyRegenTime_def, ← ha]; rfl
      refine ⟨a, WithTop.coe_le_coe.mp (ha ▸ hSj'), b, hbn, ⟨by simpa using ha.symm, hb.symm, hSk⟩,
        ?_⟩
      simpa [cyc, lindleyCycleLen_succ, lindleyCycleMax_succ, hSa, hSb] using hyE
  · rintro ⟨a, _, b, _, ⟨ha, hb, hSk⟩, hwin⟩
    have hSb : lindleyRegenTime (fun n y ↦ y n) j y = b := by
      rw [lindleyRegenTime_def, hb]; rfl
    refine ⟨?_, hSk⟩
    cases j with
    | zero =>
      have ha0 : a = 0 := WithTop.coe_injective (by simpa using ha.symm)
      subst ha0; simpa [cyc, lindleyCycleLen_zero, lindleyCycleMax_zero, hSb] using hwin
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ha
      have hSa : lindleyRegenTime (fun n y ↦ y n) j' y = a := by
        rw [lindleyRegenTime_def, ha]; rfl
      simpa [cyc, lindleyCycleLen_succ, lindleyCycleMax_succ, hSa, hSb] using hwin

/-- **Regenerative independence**: under negative drift and any initial probability measure `ν`,
the cycles `(W_k, Y_k)` are mutually independent under `markovChainLaw ν (lindleyKernel μZ)`. -/
theorem iIndepFun_lindleyCycle {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    iIndepFun (fun k (y : ℕ → ℝ) ↦
        (lindleyCycleLen (fun n y ↦ y n) k y, lindleyCycleMax (fun n y ↦ y n) k y))
      (markovChainLaw ν (lindleyKernel μZ)) := by
  let κ := lindleyKernel μZ
  let Pν := markovChainLaw ν κ
  let P₀ := markovChainLaw (Measure.dirac 0) κ
  let cyc (k : ℕ) (y : ℕ → ℝ) : ℕ × ℝ :=
    (lindleyCycleLen (fun n y ↦ y n) k y, lindleyCycleMax (fun n y ↦ y n) k y)
  have hcyc_meas (k : ℕ) : Measurable (cyc k) :=
    (measurable_lindleyCycleLen measurable_pi_apply k).prodMk
      (measurable_lindleyCycleMax measurable_pi_apply k)
  have hprefix : ∀ N : ℕ, ∀ sets : ℕ → Set (ℕ × ℝ),
      (∀ i < N, MeasurableSet (sets i)) →
      Pν (⋂ i ∈ Finset.range N, cyc i ⁻¹' sets i) =
        ∏ i ∈ Finset.range N, Pν (cyc i ⁻¹' sets i) := by
    intro N
    induction N with
    | zero => intro _ _; simp
    | succ N ih =>
      cases N with
      | zero => intro _ _; simp
      | succ k =>
        intro sets hsets
        rw [Finset.range_add_one, Finset.set_biInter_insert,
          Finset.prod_insert Finset.notMem_range_self, Set.inter_comm]
        let A : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range (k + 1), cyc i ⁻¹' sets i
        let Sk := lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k
        have hSk := isStoppingTime_lindleyRegenTimeWithTop k
        have hA_st : MeasurableSet[hSk.measurableSpace] A :=
          Finset.measurableSet_biInter _ fun i hi ↦
            measurableSet_lindleyCycle_stopped (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
              (hsets i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self _)))
        have hS_fin : ∀ᵐ y ∂Pν, Sk y ≠ ⊤ :=
          (ae_lindleyRegenTimeWithTop_ne_top (ν := ν) hint hneg).mono fun _ h ↦ h k
        have hS_zero : ∀ y ∈ A ∩ {y : ℕ → ℝ | Sk y ≠ ⊤},
            stoppedValue (fun n (y : ℕ → ℝ) ↦ y n) Sk y = 0 := by
          rintro y ⟨_, hy⟩
          obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hy
          simp only [stoppedValue, ← hm, WithTop.untopA, WithTop.untopD_coe]
          cases hs : successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k y with
          | top => simp [Sk, lindleyRegenTimeWithTop_def, hs] at hm
          | coe r =>
            have hmr : r + 1 = m :=
              WithTop.coe_injective (by simpa [Sk, lindleyRegenTimeWithTop_def, hs] using hm.symm)
            rw [← hmr]; exact (successiveVisit_eq_coe_iff.mp hs).1
        have hstrong := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
          ν κ hSk hA_st hS_zero
        have hθ_meas :=
          measurable_stoppedValue_of_countable measurable_shift_iterate hSk.measurable'
        have hB_meas : MeasurableSet (cyc 0 ⁻¹' sets (k + 1)) :=
          hcyc_meas 0 (hsets (k + 1) (Nat.lt_succ_self _))
        have hA_ae : Pν (A ∩ {y | Sk y ≠ ⊤}) = Pν A :=
          measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr hS_fin))
        have hLHS : Pν (A ∩ cyc (k + 1) ⁻¹' sets (k + 1)) =
            Pν (A ∩ {y | Sk y ≠ ⊤}) * P₀ (cyc 0 ⁻¹' sets (k + 1)) := by
          have h1 : Pν (A ∩ cyc (k + 1) ⁻¹' sets (k + 1)) =
              Pν (stoppedValue (fun n ↦ (shift ℝ)^[n]) Sk ⁻¹' (cyc 0 ⁻¹' sets (k + 1)) ∩
                (A ∩ {y | Sk y ≠ ⊤})) := by
            refine measure_congr ?_
            filter_upwards [ae_lindleyRegenTimeWithTop_ne_top (ν := ν) hint hneg] with y hy
            have hsh : cyc (k + 1) y = cyc 0 (stoppedValue (fun n ↦ (shift ℝ)^[n]) Sk y) :=
              lindleyCycle_succ_eq_shift (k := k) hy
            change (y ∈ A ∧ cyc (k + 1) y ∈ sets (k + 1)) ↔
              (cyc 0 (stoppedValue (fun n ↦ (shift ℝ)^[n]) Sk y) ∈ sets (k + 1) ∧ y ∈ A ∧ Sk y ≠ ⊤)
            rw [hsh]
            exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hB, hA, hy k⟩, fun ⟨hB, hA, _⟩ ↦ ⟨hA, hB⟩⟩
          rw [h1, ← Measure.restrict_apply (hθ_meas hB_meas), ← Measure.map_apply hθ_meas hB_meas,
            hstrong, smul_apply, smul_eq_mul]
        have hP₀_eq : P₀ (cyc 0 ⁻¹' sets (k + 1)) = Pν (cyc (k + 1) ⁻¹' sets (k + 1)) := by
          have hE := hsets (k + 1) (Nat.lt_succ_self _)
          rw [← Measure.map_apply (hcyc_meas 0) hE, ← Measure.map_apply (hcyc_meas (k + 1)) hE,
            (hasLaw_lindleyCycle_zero_dirac hint hneg).map_eq,
            (hasLaw_lindleyCycle_succ (ν := ν) hint hneg k).map_eq]
        rw [hLHS, hA_ae, hP₀_eq, ih sets fun i hi ↦ hsets i (lt_trans hi (Nat.lt_succ_self _)),
          mul_comm]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  let N : ℕ := if h : S.Nonempty then S.max' h + 1 else 0
  have hS_sub : S ⊆ Finset.range N := fun i hi ↦ by
    have hne : S.Nonempty := ⟨i, hi⟩
    rw [Finset.mem_range, show N = S.max' hne + 1 by simp [N, hne]]
    exact Nat.lt_succ_of_le (Finset.le_max' S i hi)
  let sets' (i : ℕ) : Set (ℕ × ℝ) := if i ∈ S then sets i else Set.univ
  have hL : (⋂ i ∈ S, cyc i ⁻¹' sets i) = ⋂ i ∈ Finset.range N, cyc i ⁻¹' sets' i := by
    ext y; simp only [Set.mem_iInter, Set.mem_preimage, sets']
    exact ⟨fun h i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, h],
      fun h i hi ↦ by simpa [hi] using h i (hS_sub hi)⟩
  have hR : ∏ i ∈ Finset.range N, Pν (cyc i ⁻¹' sets' i) = ∏ i ∈ S, Pν (cyc i ⁻¹' sets i) := by
    rw [← Finset.prod_subset hS_sub fun i _ hi ↦ by simp [sets', hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [sets', hi]
  rw [hL, hprefix N sets' (fun i _ ↦ by by_cases hi : i ∈ S <;> simp [sets', hi, hsets]), hR]

/-- **Initial-cycle negligibility (abstract)**: if `Y 0, Y 1, ...` are mutually independent with
`Y k` identically distributed to `Y 1` for `k ≥ 1` and
`HasInfiniteRightEndpoint (cdf (P.map (Y 1)))`, then
`P.real {ω | max_{1 ≤ j ≤ n+1} Y j ω < Y 0 ω} → 0`. -/
theorem tendsto_measureReal_initialCycle_gt_max_zero [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k, Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k ≥ 1, IdentDistrib (Y k) (Y 1) P P)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map (Y 1)))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.Icc 1 (n + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ Y j ω) < Y 0 ω})
      atTop (𝓝 0) := by
  let M (n : ℕ) (ω : Ω) : ℝ :=
    (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ Y j ω)
  have hM_meas (n : ℕ) : Measurable (M n) := by
    have hm : Measurable ((Finset.Icc 1 (n + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) Y) :=
      Finset.measurable_sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) fun j _ ↦ hY_meas j
    rwa [show (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) Y = M n by
      funext ω; simp [M, Finset.sup'_apply]] at hm
  have hM_le (n : ℕ) (y : ℝ) : P.real {ω | M n ω ≤ y} = (cdf (P.map (Y 1)) y) ^ (n + 1) := by
    have hset : {ω | M n ω ≤ y} = ⋂ j ∈ Finset.Icc 1 (n + 1), Y j ⁻¹' Set.Iic y := by
      ext ω; simp [M, Finset.sup'_le_iff]
    rw [Measure.real, hset, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY_indep _
      (fun _ _ ↦ measurableSet_Iic), ENNReal.toReal_prod]
    have hprob1 : IsProbabilityMeasure (P.map (Y 1)) :=
      ⟨by rw [Measure.map_apply (hY_meas 1) .univ]; simp⟩
    have hfac (j : ℕ) (hj : j ∈ Finset.Icc 1 (n + 1)) : (P (Y j ⁻¹' Set.Iic y)).toReal =
        cdf (P.map (Y 1)) y := by
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic,
        (hY_ident j (Finset.mem_Icc.mp hj).1).map_eq, cdf_eq_real]; rfl
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Icc]; simp
  have hindep_0M (n : ℕ) : IndepFun (Y 0) (M n) P := by
    have hset_ind := hY_indep.indepFun_set ({0} : Set ℕ) (Set.Ici 1)
      (Set.disjoint_singleton_left.mpr (by simp)) hY_meas
    let g (j : ℕ) (f : ∀ _ : Set.Ici (1 : ℕ), ℝ) : ℝ := if h : 1 ≤ j then f ⟨j, h⟩ else 0
    let ψ : (∀ _ : Set.Ici (1 : ℕ), ℝ) → ℝ := fun f ↦
      (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) (fun j ↦ g j f)
    have hψ_meas : Measurable ψ := by
      have hm : Measurable ((Finset.Icc 1 (n + 1)).sup'
          (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) g) :=
        Finset.measurable_sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          simpa only [g, hj1, ↓reduceDIte] using measurable_pi_apply (⟨j, hj1⟩ : Set.Ici (1 : ℕ))
      rwa [show (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) g = ψ by
        funext f; simp [ψ, Finset.sup'_apply]] at hm
    have hψ_eq : ψ ∘ (fun ω (j : Set.Ici (1 : ℕ)) ↦ Y j ω) = M n := by
      funext ω
      exact Finset.sup'_congr (Finset.nonempty_Icc.mpr (Nat.succ_pos n)) rfl fun j hj ↦ by
        simp [g, (Finset.mem_Icc.mp hj).1]
    have hcomp := hset_ind.comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ))) hψ_meas
    rwa [hψ_eq] at hcomp
  have hprob0 : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by rw [Measure.map_apply (hY_meas 0) .univ]; simp⟩
  have hle_int (n : ℕ) : P.real {ω | M n ω < Y 0 ω} ≤
      ∫ y, (cdf (P.map (Y 1)) y) ^ (n + 1) ∂(P.map (Y 0)) := by
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map (hY_meas 0).aemeasurable
      (hM_meas n).aemeasurable).mp (hindep_0M n)
    have hE_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have h1 : P {ω | M n ω < Y 0 ω} ≤ P {ω | M n ω ≤ Y 0 ω} :=
      measure_mono fun ω h ↦ by exact le_of_lt (show M n ω < Y 0 ω from h)
    have h2 : P {ω | M n ω ≤ Y 0 ω} =
        ∫⁻ y, ENNReal.ofReal ((cdf (P.map (Y 1)) y) ^ (n + 1)) ∂(P.map (Y 0)) := by
      rw [show {ω | M n ω ≤ Y 0 ω} = (fun ω ↦ (Y 0 ω, M n ω)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1} from rfl,
        ← Measure.map_apply ((hY_meas 0).prodMk (hM_meas n)) hE_meas, hprod,
        Measure.prod_apply hE_meas]
      refine lintegral_congr fun y ↦ ?_
      rw [show Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1} = Set.Iic y from rfl,
        Measure.map_apply (hM_meas n) measurableSet_Iic, ← hM_le n y, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
    have hint_f : Integrable (fun y ↦ (cdf (P.map (Y 1)) y) ^ (n + 1)) (P.map (Y 0)) :=
      Integrable.of_bound (((cdf (P.map (Y 1))).mono.measurable.pow_const _).aestronglyMeasurable) 1
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (cdf_nonneg _ y) _)]
          exact pow_le_one₀ (cdf_nonneg _ y) (cdf_le_one _ y))
    rw [Measure.real, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ pow_nonneg (cdf_nonneg _ y) _) hint_f.aestronglyMeasurable, ← h2]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y, (cdf (P.map (Y 1)) y) ^ (n + 1) ∂(P.map (Y 0)))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y, (0 : ℝ) ∂(P.map (Y 0)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((cdf (P.map (Y 1))).mono.measurable.pow_const _).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (cdf_nonneg _ y) _)]
        exact pow_le_one₀ (cdf_nonneg _ y) (cdf_le_one _ y))
      (ae_of_all _ fun y ↦ (tendsto_pow_atTop_nhds_zero_of_lt_one (cdf_nonneg _ y)
        (hasInfiniteRightEndpoint_iff.mp hinf y)).comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_int
    (fun _ ↦ measureReal_nonneg) hle_int

/-- Initial-cycle negligibility for a Lindley Markov chain with negative drift and
`HasInfiniteRightEndpoint (cdf μZ)`. -/
theorem tendsto_measureReal_lindleyCycleMax_zero_gt_max {μZ ν : Measure ℝ}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure ν] (hint : Integrable id μZ)
    (hneg : ∫ z, z ∂μZ < 0) (hinf : HasInfiniteRightEndpoint (cdf μZ)) :
    Tendsto (fun n : ℕ ↦ (markovChainLaw ν (lindleyKernel μZ)).real
        {y : ℕ → ℝ | (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos n))
          (fun j ↦ lindleyCycleMax (fun m y ↦ y m) j y) <
            lindleyCycleMax (fun m y ↦ y m) 0 y})
      atTop (𝓝 0) := by
  let Pν := markovChainLaw ν (lindleyKernel μZ)
  let Y (k : ℕ) (y : ℕ → ℝ) : ℝ := lindleyCycleMax (fun m y ↦ y m) k y
  have hY_meas (k : ℕ) : Measurable (Y k) := measurable_lindleyCycleMax measurable_pi_apply k
  have hY_law (k : ℕ) : HasLaw (Y (k + 1)) ((walkStepLaw μZ).map lindleyWalkCycleMax) Pν := by
    refine ⟨(hY_meas (k + 1)).aemeasurable, ?_⟩
    have h := congrArg (Measure.map Prod.snd)
      (hasLaw_lindleyCycle_succ (ν := ν) hint hneg k).map_eq
    rw [Measure.map_map measurable_snd
      ((measurable_lindleyCycleLen measurable_pi_apply (k + 1)).prodMk (hY_meas (k + 1))),
      Measure.map_map measurable_snd
      (measurable_lindleyWalkCycleLen.prodMk measurable_lindleyWalkCycleMax)] at h
    exact h
  have hY1_inf : HasInfiniteRightEndpoint (cdf (Pν.map (Y 1))) := by
    rw [hasInfiniteRightEndpoint_iff]
    intro x
    have hprob_Y1 : IsProbabilityMeasure (Pν.map (Y 1)) :=
      ⟨by rw [Measure.map_apply (hY_meas 1) .univ]; simp⟩
    rw [cdf_eq_real, ← sub_pos, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic,
      (hY_law 0).map_eq, Measure.real,
      Measure.map_apply measurable_lindleyWalkCycleMax measurableSet_Ioi]
    have hsub : {ω : WalkStepSpace | max 0 x < ω 0} ≤ᵐ[walkStepLaw μZ]
        (lindleyWalkCycleMax ⁻¹' Set.Ioi x : Set WalkStepSpace) := by
      filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin hω
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hlt1 : ((1 : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω :=
        lt_lindleyFirstReturnWalk_iff.mpr fun j hj ↦ by
          obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
          rw [Nat.le_antisymm hjn hj1, walkPartialSum_one]
          exact lt_of_le_of_lt (le_max_left 0 x) hω
      have hm1 : 1 < m := WithTop.coe_lt_coe.mp (hm ▸ hlt1)
      simp only [Set.mem_preimage, Set.mem_Ioi, lindleyWalkCycleMax_def, lindleyWalkCycleLen_def,
        ← hm, WithTop.untopD_coe, lindleyWindowMax_def]
      split_ifs with h0m
      · exact (lt_of_le_of_lt (le_max_right 0 x) hω).trans_le
          (walkPartialSum_one ω ▸ Finset.le_sup' (fun j ↦ walkPartialSum j ω)
            (Finset.mem_Ico.mpr ⟨Nat.zero_le 1, hm1⟩))
      · exact absurd (Nat.lt_trans Nat.zero_lt_one hm1) h0m
    have h0_pos : 0 < μZ (Set.Ioi (max 0 x)) := by
      have h1 := hinf.one_sub_pos (max 0 x)
      rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic,
        Measure.real] at h1
      exact (ENNReal.toReal_pos_iff.mp h1).1
    have hstep_pos : 0 < walkStepLaw μZ {ω : WalkStepSpace | max 0 x < ω 0} := by
      have h := Measure.map_apply (measurable_pi_apply (0 : ℕ))
        (measurableSet_Ioi (a := max 0 x)) (μ := walkStepLaw μZ)
      rw [(hasLaw_eval_walkStepLaw μZ 0).map_eq] at h
      rwa [h] at h0_pos
    exact ENNReal.toReal_pos (hstep_pos.trans_le (measure_mono_ae hsub)).ne' (measure_ne_top _ _)
  exact tendsto_measureReal_initialCycle_gt_max_zero hY_meas
    ((iIndepFun_lindleyCycle (ν := ν) hint hneg).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      exact (hY_law m).identDistrib (hY_law 0)) hY1_inf

end ZeroHittingRegeneration

/-! ### 2. Concrete Witness -/

section Witness

/-- Concrete Kac witness: for `μZ = Measure.dirac (-1)`, the expected return cycle length is `1`. -/
theorem integral_lindleyWalkCycleLen_dirac_neg_one :
    ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw (Measure.dirac (-1 : ℝ)) = 1 := by
  rw [integral_lindleyWalkCycleLen (integrable_dirac (by simp)) (by simp),
    lindleyStationaryMeasure_dirac_neg_one]
  simp [Measure.real]

end Witness

end ProbabilityTheory

end
