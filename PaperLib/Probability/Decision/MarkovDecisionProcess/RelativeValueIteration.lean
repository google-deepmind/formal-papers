module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Weakly Accessible Average-Cost MDPs and Relative Value Iteration

Average-cost Bellman optimality under Bertsekas's weak accessibility condition and global
convergence of relative value iteration (RVI) on finite state and action spaces:

1. **Weak accessibility (`ProbabilityTheory.IsWeaklyAccessibleMDP`)**: state-space partition
   $S = S_c \cup S_t$ where states in $S_c$ mutually communicate under stationary policies and
   states in $S_t$ belong to no closed communicating class under any stationary policy, with
   sufficient criteria from `IsUnichainMDP` and from a positive-support unichain policy plus
   deterministic reachability.
2. **Average-cost Bellman equation and state-independent `limsup` optimality**: existence of
   `IsAvgBellmanSol` under `IsWeaklyAccessibleMDP` via uniform vanishing-discount span bounds, and
   state-independent Cesàro `limsup` optimality and deterministic greedy attainment.
3. **Undiscounted Bellman operator and relative value iteration (`avgBellmanOp`, `rviValueIter`)**:
   monotonicity, constant-shift equivariance, `supNormDist` nonexpansiveness, exact iterate
   telescoping, self-loop mixing for matrix unichains, and global RVI convergence under unichain
   Bellman-greedy policies with an aperiodic optimal policy.
4. **Sharp `[Nontrivial]` witnesses**: `communicatingNonUnichainMDP` separating weak accessibility
   from `IsUnichainMDP`, and `periodicSwapMDP` showing RVI oscillation without aperiodicity.

## Main declarations

* `ProbabilityTheory.IsWeaklyAccessibleMDP`, `ProbabilityTheory.isWeaklyAccessibleMDP_iff`,
  `ProbabilityTheory.isWeaklyAccessibleMDP_of_unichain_policy`,
  `ProbabilityTheory.IsUnichainMDP.isWeaklyAccessibleMDP`
* `ProbabilityTheory.IsWeaklyAccessibleMDP.exists_isAvgBellmanSol`,
  `ProbabilityTheory.le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol`,
  `ProbabilityTheory.tendsto_cesaro_deterministic_of_isAvgBellmanSol`,
  `ProbabilityTheory.limsup_cesaro_deterministic_eq_of_isAvgBellmanSol`
* `ProbabilityTheory.avgBellmanOp`, `ProbabilityTheory.rviValueIter`,
  `ProbabilityTheory.rviValueIter_succ_eq_iterate_sub`,
  `ProbabilityTheory.tendsto_pow_mulVec_of_uniqueClosedClass_diag_pos`,
  `ProbabilityTheory.tendsto_rviValueIter_of_bellmanGreedy_unichain`,
  `ProbabilityTheory.tendsto_rviValueIter_of_isUnichainMDP`
* `ProbabilityTheory.communicatingNonUnichainMDP`,
  `ProbabilityTheory.isWeaklyAccessibleMDP_and_not_isUnichainMDP_communicatingNonUnichainMDP`,
  `ProbabilityTheory.periodicSwapMDP`, `ProbabilityTheory.periodicSwapCost`,
  `ProbabilityTheory.not_exists_tendsto_rviValueIter_periodicSwapMDP`

## References

* Mohammad Moltafet, Markus Leinonen, Marian Codreanu, Roy D. Yates, *Status Update Control and
  Analysis under Two-Way Delay*, arXiv:2208.06177 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix Topology
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Weak Accessibility and Sufficient Criteria -/

section WeakAccessibility

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private def IsClosedCommClass (M : Matrix S S ℝ) (C : Set S) : Prop :=
  (∃ y : S, C = {z : S | (∃ m : ℕ, 0 < (M ^ m) y z) ∧ (∃ k : ℕ, 0 < (M ^ k) z y)}) ∧
    ∀ x ∈ C, ∀ z ∉ C, M x z = 0

/-- A finite-state MDP transition family `P : S → A → S → ℝ` is **weakly accessible** if `P` is an
MDP transition kernel and `S` admits a partition `S = Sc ∪ St` (`Disjoint Sc St`) such that every
ordered pair in `Sc` communicates in `≥ 1` steps under some stationary randomized policy while no
state in `St` belongs to a closed communicating class under any stationary randomized policy. -/
def IsWeaklyAccessibleMDP (P : S → A → S → ℝ) : Prop :=
  IsMDPTransitionKernel P ∧
    ∃ Sc St : Set S, Sc ∪ St = Set.univ ∧ Disjoint Sc St ∧
      (∀ s ∈ Sc, ∀ s' ∈ Sc, ∃ π : Matrix S A ℝ, IsStochasticMatrix π ∧
        ∃ n ≥ 1, 0 < ((mdpPolicyTransitionMatrix P π) ^ n) s s') ∧
      (∀ s ∈ St, ∀ π : Matrix S A ℝ, IsStochasticMatrix π → ∀ C : Set S,
        ((∃ y : S, C = {z : S | (∃ m : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ m) y z) ∧
          (∃ k : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ k) z y)}) ∧
          ∀ x ∈ C, ∀ z ∉ C, mdpPolicyTransitionMatrix P π x z = 0) → s ∉ C)

lemma isWeaklyAccessibleMDP_def (P : S → A → S → ℝ) :
    IsWeaklyAccessibleMDP P = (IsMDPTransitionKernel P ∧
      ∃ Sc St : Set S, Sc ∪ St = Set.univ ∧ Disjoint Sc St ∧
        (∀ s ∈ Sc, ∀ s' ∈ Sc, ∃ π : Matrix S A ℝ, IsStochasticMatrix π ∧
          ∃ n ≥ 1, 0 < ((mdpPolicyTransitionMatrix P π) ^ n) s s') ∧
        (∀ s ∈ St, ∀ π : Matrix S A ℝ, IsStochasticMatrix π → ∀ C : Set S,
          ((∃ y : S, C = {z : S | (∃ m : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ m) y z) ∧
            (∃ k : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ k) z y)}) ∧
            ∀ x ∈ C, ∀ z ∉ C, mdpPolicyTransitionMatrix P π x z = 0) → s ∉ C)) := by rfl

@[simp, grind =]
lemma isWeaklyAccessibleMDP_iff (P : S → A → S → ℝ) :
    IsWeaklyAccessibleMDP P ↔ IsMDPTransitionKernel P ∧
      ∃ Sc St : Set S, Sc ∪ St = Set.univ ∧ Disjoint Sc St ∧
        (∀ s ∈ Sc, ∀ s' ∈ Sc, ∃ π : Matrix S A ℝ, IsStochasticMatrix π ∧
          ∃ n ≥ 1, 0 < ((mdpPolicyTransitionMatrix P π) ^ n) s s') ∧
        (∀ s ∈ St, ∀ π : Matrix S A ℝ, IsStochasticMatrix π → ∀ C : Set S,
          ((∃ y : S, C = {z : S | (∃ m : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ m) y z) ∧
            (∃ k : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ k) z y)}) ∧
            ∀ x ∈ C, ∀ z ∉ C, mdpPolicyTransitionMatrix P π x z = 0) → s ∉ C) := by rfl

/-- Every weakly accessible MDP has an MDP transition kernel. -/
lemma IsWeaklyAccessibleMDP.isMDPTransitionKernel {P : S → A → S → ℝ}
    (hWA : IsWeaklyAccessibleMDP P) : IsMDPTransitionKernel P := hWA.1

private lemma uniqueClosedClass_nonempty {M : Matrix S S ℝ} (hU : M.IsUnichain) :
    hU.uniqueClosedClass.Nonempty := by
  obtain ⟨⟨y, hy⟩, _⟩ := hU.uniqueClosedClass_spec
  exact ⟨y, hy ▸ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

private lemma closed_pow_eq_zero {M : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ M i j) {D : Set S}
    (hD : ∀ x ∈ D, ∀ z ∉ D, M x z = 0) :
    ∀ (n : ℕ) {x z : S}, x ∈ D → z ∉ D → (M ^ n) x z = 0
  | 0, _, _, hx, hz => by
    rw [pow_zero, Matrix.one_apply]; split_ifs with hxz
    · exact absurd (hxz ▸ hx) hz
    · rfl
  | n + 1, _, z, hx, hz => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ D
    · rw [hD w hw z hz, mul_zero]
    · rw [closed_pow_eq_zero hnn hD n hx hw, zero_mul]

private lemma pow_nonneg_of_nonneg {M : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ M i j) :
    ∀ (n : ℕ) (i j : S), 0 ≤ (M ^ n) i j
  | 0, _, _ => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (pow_nonneg_of_nonneg hnn n i w) (hnn w j)

private lemma pow_add_pos {M : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ M i j) {m k : ℕ} {x y z : S}
    (h1 : 0 < (M ^ m) x y) (h2 : 0 < (M ^ k) y z) : 0 < (M ^ (m + k)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum
    (fun w _ ↦ mul_nonneg (pow_nonneg_of_nonneg hnn m x w) (pow_nonneg_of_nonneg hnn k w z))
    (Finset.mem_univ y))

private lemma notMem_closedCommClass_of_reaches_closed {M : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) {D : Set S} (hD : ∀ x ∈ D, ∀ z ∉ D, M x z = 0)
    {s y : S} (hs : s ∉ D) (hy : y ∈ D) {n : ℕ} (hreach : 0 < (M ^ n) s y)
    {C : Set S} (hC : IsClosedCommClass M C) : s ∉ C := by
  intro hsC
  obtain ⟨⟨y₀, rfl⟩, hC_closed⟩ := hC
  have hyC : y ∈ {z : S | (∃ m : ℕ, 0 < (M ^ m) y₀ z) ∧ (∃ k : ℕ, 0 < (M ^ k) z y₀)} := by
    by_contra hyC; linarith [closed_pow_eq_zero hnn hC_closed n hsC hyC]
  obtain ⟨_, ⟨k₁, hk₁⟩⟩ := hyC; obtain ⟨⟨m₂, hm₂⟩, _⟩ := hsC
  linarith [pow_add_pos hnn hk₁ hm₂, closed_pow_eq_zero hnn hD (k₁ + m₂) hy hs]

private lemma exists_reaches_closedCommClass {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (x : S) : ∃ C : Set S, IsClosedCommClass M C ∧ ∃ w ∈ C, ∃ n : ℕ, 0 < (M ^ n) x w := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel hM.toRowStochastic
  obtain ⟨w, hxw, hw_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
  have hpow (m : ℕ) (u v : S) : 0 < (κ ^ m) u {v} ↔ 0 < (M ^ m) u v := by
    rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hM]
  let C : Set S := {z : S | (∃ m : ℕ, 0 < (M ^ m) w z) ∧ (∃ k : ℕ, 0 < (M ^ k) z w)}
  have hC_eq : κ.communicatingClass w = C := by
    ext z; simp [Kernel.mem_communicatingClass_iff, Kernel.communicates_def, Kernel.reaches_def,
      hpow, C]
  have hC_closed : ∀ u ∈ C, ∀ v ∉ C, M u v = 0 := by
    rw [hC_eq, Kernel.isClosedSet_def] at hw_closed
    intro u hu v hv
    have h0 := (MeasureTheory.measure_null_iff_singleton (Set.to_countable Cᶜ)).mp
      (hw_closed u hu) v hv
    rwa [rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hM] at h0
  obtain ⟨n, hn⟩ := (Kernel.reaches_def x w).mp hxw
  exact ⟨C, ⟨⟨w, rfl⟩, hC_closed⟩, w, ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, n, (hpow n x w).mp hn⟩

/-- **Sufficient criterion for weak accessibility via a positive-support unichain policy:** if a
strictly positive stationary policy `π₀` induces a unichain transition matrix with closed class `Sc`
and every state outside `Sc` reaches `Sc` under every deterministic policy, then `P` is weakly
accessible. -/
theorem isWeaklyAccessibleMDP_of_unichain_policy {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (hπ₀_pos : ∀ s a, 0 < π₀ s a) (hU₀ : (mdpPolicyTransitionMatrix P π₀).IsUnichain)
    (hreach : ∀ (d : S → A) (s : S), s ∉ hU₀.uniqueClosedClass →
      ∃ y ∈ hU₀.uniqueClosedClass, ∃ n : ℕ,
        0 < ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ n) s y) :
    IsWeaklyAccessibleMDP P := by
  let Sc := hU₀.uniqueClosedClass
  have hM₀ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₀
  have hP_zero (x : S) (hx : x ∈ Sc) (z : S) (hz : z ∉ Sc) (a : A) : P x a z = 0 := by
    have h0 : ∑ b : A, P x b z * π₀ x b = 0 := hU₀.eq_zero_of_mem_of_notMem hx hz
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hP.nonneg x b z) (hπ₀.nonneg x b)).mp h0 a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hterm).resolve_right (hπ₀_pos x a).ne'
  classical
  refine ⟨hP, Sc, Scᶜ, Set.union_compl_self Sc, disjoint_compl_right, ?_, ?_⟩
  · intro s hs s' hs'
    have hex_w : ∃ w ∈ Sc, 0 < mdpPolicyTransitionMatrix P π₀ s w := by
      by_contra hno; push Not at hno
      have hrow0 : ∑ w : S, mdpPolicyTransitionMatrix P π₀ s w = 0 := Finset.sum_eq_zero fun w _ ↦
        if hw : w ∈ Sc then le_antisymm (hno w hw) (hM₀.nonneg s w)
        else hU₀.eq_zero_of_mem_of_notMem hs hw
      linarith [hM₀.row_sum s]
    obtain ⟨w, _, hsw⟩ := hex_w
    obtain ⟨m, hws'⟩ := hU₀.forall_pow_pos_of_mem_uniqueClosedClass w hs'
    exact ⟨π₀, hπ₀, m + 1, by omega, Nat.add_comm 1 m ▸
      pow_add_pos hM₀.nonneg (m := 1) (k := m) (by simpa using hsw) hws'⟩
  · intro s hs π hπ C hC
    have hMπ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
    have hSc_closed : ∀ x ∈ Sc, ∀ z ∉ Sc, mdpPolicyTransitionMatrix P π x z = 0 := fun x hx z hz ↦
      Finset.sum_eq_zero fun a _ ↦ by rw [hP_zero x hx z hz a, zero_mul]
    have hex_d (u : S) : ∃ a : A, 0 < π u a := by
      by_contra hno; push Not at hno
      have h0 : ∑ a : A, π u a = 0 := Finset.sum_eq_zero fun a _ ↦
        le_antisymm (hno a) (hπ.nonneg u a)
      linarith [hπ.row_sum u]
    choose d hd using hex_d
    obtain ⟨y, hy, n, hdn⟩ := hreach d s hs
    have hMd := isStochasticMatrix_mdpPolicyTransitionMatrix hP
      (isStochasticMatrix_deterministicPolicyMatrix d)
    have hpow_pos : ∀ (k : ℕ) (u v : S),
        0 < ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ k) u v →
        0 < ((mdpPolicyTransitionMatrix P π) ^ k) u v := fun k ↦ by
      induction k with
      | zero => intro _ _ huv; simpa using huv
      | succ k ih =>
        intro u v huv; rw [pow_succ, Matrix.mul_apply] at huv
        obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero huv.ne'
        have hw_pos := lt_of_le_of_ne
          (mul_nonneg (pow_nonneg_of_nonneg hMd.nonneg k u w) (hMd.nonneg w v)) hw.symm
        have h1 := pos_of_mul_pos_left hw_pos (hMd.nonneg w v)
        have h2 := pos_of_mul_pos_right hw_pos (pow_nonneg_of_nonneg hMd.nonneg k u w)
        rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at h2
        have hπ_wv : 0 < mdpPolicyTransitionMatrix P π w v := lt_of_lt_of_le (mul_pos h2 (hd w))
          (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hP.nonneg w a v) (hπ.nonneg w a))
            (Finset.mem_univ (d w)))
        exact pow_add_pos hMπ.nonneg (ih u w h1) (by simpa using hπ_wv)
    exact notMem_closedCommClass_of_reaches_closed hMπ.nonneg hSc_closed hs hy
      (hpow_pos n s y hdn) hC

/-- Every finite unichain MDP is weakly accessible. -/
theorem IsUnichainMDP.isWeaklyAccessibleMDP {P : S → A → S → ℝ} (hU : IsUnichainMDP P) :
    IsWeaklyAccessibleMDP P := by
  have : Nonempty S := hU.nonempty_state
  by_cases hA : Nonempty A
  · let π₀ : Matrix S A ℝ := uniformPolicyMatrix
    have hπ₀ : IsStochasticMatrix π₀ := isStochasticMatrix_uniformPolicyMatrix
    have hπ₀_pos (s : S) (a : A) : 0 < π₀ s a := by
      simp only [π₀, uniformPolicyMatrix_apply]; positivity
    have hU₀ := hU.isUnichain_stochastic hπ₀
    refine isWeaklyAccessibleMDP_of_unichain_policy hU.isMDPTransitionKernel hπ₀ hπ₀_pos hU₀ ?_
    intro d s _
    have hd := hU.isUnichain_deterministic d
    have hSc_d : ∀ x ∈ hU₀.uniqueClosedClass, ∀ z ∉ hU₀.uniqueClosedClass,
        mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) x z = 0 := fun x hx z hz ↦ by
      rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      have h0 : ∑ a : A, P x a z * π₀ x a = 0 := hU₀.eq_zero_of_mem_of_notMem hx hz
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hU.isMDPTransitionKernel.nonneg x a z) (hπ₀.nonneg x a)).mp h0 (d x)
        (Finset.mem_univ _)
      exact (mul_eq_zero.mp hterm).resolve_right (hπ₀_pos x (d x)).ne'
    obtain ⟨y₀, hy₀⟩ := uniqueClosedClass_nonempty hU₀
    obtain ⟨w, hw⟩ := uniqueClosedClass_nonempty hd
    obtain ⟨m, hm⟩ := hd.forall_pow_pos_of_mem_uniqueClosedClass y₀ hw
    have hw_Sc : w ∈ hU₀.uniqueClosedClass := by
      by_contra hw_not
      linarith [closed_pow_eq_zero hd.isStochasticMatrix.nonneg hSc_d m hy₀ hw_not]
    obtain ⟨n, hn⟩ := hd.forall_pow_pos_of_mem_uniqueClosedClass s hw
    exact ⟨w, hw_Sc, n, hn⟩
  · have : IsEmpty A := not_nonempty_iff.mp hA
    refine ⟨hU.isMDPTransitionKernel, ∅, Set.univ, Set.empty_union _, Set.empty_disjoint _,
      by simp, fun s _ π hπ _ _ ↦ ?_⟩
    have hrow := hπ.row_sum s; simp at hrow

end WeakAccessibility

/-! ### 2. Bellman Equation and State-Independent Optimality under Weak Accessibility -/

section WeakAccessibilityACOE

private lemma inf'_add_const {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (K : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f a + K) =
      Finset.univ.inf' Finset.univ_nonempty f + K := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun b _ ↦
    by linarith [Finset.inf'_le f (Finset.mem_univ b)])
  rw [ha]; exact Finset.inf'_le (fun b ↦ f b + K) (Finset.mem_univ a)

private lemma tendsto_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ s.inf' hs (fun i ↦ f n i)) atTop (𝓝 (s.inf' hs l)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · simpa only [Finset.inf'_insert ht] using (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; simp [ht, hf a (Finset.mem_insert_self a t)]

private lemma pow_le_pow_of_mul_le {S : Type*} [Fintype S] [DecidableEq S]
    {N M : Matrix S S ℝ} (hN : ∀ i j, 0 ≤ N i j) (hM : ∀ i j, 0 ≤ M i j)
    {α : ℝ} (hα : 0 ≤ α) (hle : ∀ i j, α * N i j ≤ M i j) :
    ∀ (k : ℕ) (i j : S), α ^ k * (N ^ k) i j ≤ (M ^ k) i j
  | 0, _, _ => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    calc (α ^ k * α) * ((N ^ k) i w * N w j) = (α ^ k * (N ^ k) i w) * (α * N w j) := by ring
      _ ≤ (M ^ k) i w * M w j := mul_le_mul (pow_le_pow_of_mul_le hN hM hα hle k i w)
          (hle w j) (mul_nonneg hα (hN w j)) (pow_nonneg_of_nonneg hM k i w)

private lemma one_sub_pow_le_mul {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∀ k : ℕ, 1 - γ ^ k ≤ (k : ℝ) * (1 - γ)
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_le_mul hγ₀ hγ₁ k
    have hk : γ ^ k ≤ 1 := pow_le_one₀ hγ₀ hγ₁
    rw [show 1 - γ ^ (k + 1) = (1 - γ ^ k) + γ ^ k * (1 - γ) by rw [pow_succ]; ring,
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_left (by linarith) hk)

section SpanBounds

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

omit [DecidableEq S] in
private lemma mdpOptimalValue_nonneg_and_le {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c' : S → A → ℝ} {M : ℝ} (hc₀ : ∀ s a, 0 ≤ c' s a) (hcM : ∀ s a, c' s a ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (u : S) :
    0 ≤ mdpOptimalValue P c' γ u ∧ (1 - γ) * mdpOptimalValue P c' γ u ≤ M := by
  classical
  let d := mdpGreedyRule P c' γ
  let πd := deterministicPolicyMatrix d
  have hπd := isStochasticMatrix_deterministicPolicyMatrix d
  have hMd := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπd
  rw [show mdpOptimalValue P c' γ u = mdpPolicyValue P c' γ πd u from
    (congr_fun (mdpPolicyValue_mdpGreedyRule hP c' hγ₀ hγ₁) u).symm,
    mdpPolicyValue_eq_tsum_pow_mulVec]
  have hcd (w : S) : 0 ≤ mdpPolicyCost c' πd w ∧ mdpPolicyCost c' πd w ≤ M := by
    dsimp only [πd]; rw [mdpPolicyCost_deterministicPolicyMatrix]; exact ⟨hc₀ w (d w), hcM w (d w)⟩
  have hterm_bds (t : ℕ) :
      0 ≤ (((mdpPolicyTransitionMatrix P πd) ^ t) *ᵥ mdpPolicyCost c' πd) u ∧
        (((mdpPolicyTransitionMatrix P πd) ^ t) *ᵥ mdpPolicyCost c' πd) u ≤ M := by
    have hPt := hMd.pow t
    refine ⟨Finset.sum_nonneg fun w _ ↦ mul_nonneg (hPt.nonneg u w) (hcd w).1, ?_⟩
    calc ∑ w, ((mdpPolicyTransitionMatrix P πd) ^ t) u w * mdpPolicyCost c' πd w
        ≤ ∑ w, ((mdpPolicyTransitionMatrix P πd) ^ t) u w * M :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hcd w).2 (hPt.nonneg u w)
      _ = M := by rw [← Finset.sum_mul, hPt.row_sum u, one_mul]
  have hsum_val : Summable (fun t : ℕ ↦ γ ^ t *
      (((mdpPolicyTransitionMatrix P πd) ^ t) *ᵥ mdpPolicyCost c' πd) u) := by
    simpa only [← mdpStrategyTransitionOp_stationary_eq_pow_mulVec,
      mdpStrategyTransitionOp_stationary] using summable_mdpPolicyValue hP c' hγ₀ hγ₁ hπd u
  have hle_tsum := hsum_val.tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (hterm_bds t).2 (pow_nonneg hγ₀ t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁] at hle_tsum
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  exact ⟨tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (hterm_bds t).1,
    (mul_le_mul_of_nonneg_left hle_tsum h1γ.le).trans_eq (mul_inv_cancel_left₀ h1γ.ne' M)⟩

private lemma mdpOptimalValue_le_step_iter {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c' : S → A → ℝ} {M : ℝ} (hcM : ∀ s a, c' s a ≤ M) (hM₀ : 0 ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    ∀ (m : ℕ) (u : S), mdpOptimalValue P c' γ u ≤
      (m : ℝ) * M + γ ^ m * (((mdpPolicyTransitionMatrix P π) ^ m) *ᵥ mdpOptimalValue P c' γ) u
  | 0, _ => by simp
  | m + 1, u => by
    let V := mdpOptimalValue P c' γ
    let Pπ := mdpPolicyTransitionMatrix P π
    have hMπ : IsStochasticMatrix Pπ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
    have hstep : V u ≤ mdpPolicyCost c' π u + γ * (Pπ *ᵥ V) u := by
      have hfp : mdpBellmanValueOp P c' γ V u = V u :=
        congr_fun (mdpBellmanValueOp_mdpOptimalValue hP c' hγ₀ hγ₁) u
      rw [← hfp]
      calc mdpBellmanValueOp P c' γ V u
          = ∑ a, mdpBellmanValueOp P c' γ V u * π u a := by
              rw [← Finset.mul_sum, hπ.row_sum u, mul_one]
        _ ≤ ∑ a, (c' u a + γ * ∑ s', P u a s' * V s') * π u a := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ a)) (hπ.nonneg u a)
        _ = mdpPolicyCost c' π u + γ * (Pπ *ᵥ V) u := by
              simp only [mdpPolicyCost_apply, Pπ, mdpPolicyTransitionMatrix_apply, Matrix.mulVec,
                dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hc_le : mdpPolicyCost c' π u ≤ M :=
      (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcM u a) (hπ.nonneg u a)).trans_eq
        (by rw [← Finset.mul_sum, hπ.row_sum u, mul_one])
    have hPV : (Pπ *ᵥ V) u ≤ (m : ℝ) * M + γ ^ m * (((Pπ ^ (m + 1)) *ᵥ V) u) := by
      calc ∑ w, Pπ u w * V w
          ≤ ∑ w, Pπ u w * ((m : ℝ) * M + γ ^ m * (((Pπ ^ m) *ᵥ V) w)) := Finset.sum_le_sum
              fun w _ ↦ mul_le_mul_of_nonneg_left
                (mdpOptimalValue_le_step_iter hP hcM hM₀ hγ₀ hγ₁ hπ m w) (hMπ.nonneg u w)
        _ = (m : ℝ) * M + γ ^ m * (Pπ *ᵥ ((Pπ ^ m) *ᵥ V)) u := by
            change _ = (m : ℝ) * M + γ ^ m * ∑ w, Pπ u w * ((Pπ ^ m) *ᵥ V) w
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hMπ.row_sum u, one_mul,
              Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun w _ ↦ by ring
        _ = (m : ℝ) * M + γ ^ m * (((Pπ ^ (m + 1)) *ᵥ V) u) := by
            rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hγmM : γ * ((m : ℝ) * M) ≤ (m : ℝ) * M := mul_le_of_le_one_left (by positivity) hγ₁.le
    have h1 := (hstep.trans (add_le_add hc_le (mul_le_mul_of_nonneg_left hPV hγ₀))).trans_eq
      (by rw [pow_succ']; ring : M + γ * ((m : ℝ) * M + γ ^ m * (((Pπ ^ (m + 1)) *ᵥ V) u)) =
        M + γ * ((m : ℝ) * M) + γ ^ (m + 1) * (((Pπ ^ (m + 1)) *ᵥ V) u))
    rw [Nat.cast_succ]; change V u ≤ _; linarith

private lemma step_iter_le_mdpOptimalValue_greedy {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c' : S → A → ℝ} (hc₀ : ∀ s a, 0 ≤ c' s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let d := mdpGreedyRule P c' γ
    ∀ (k : ℕ) (u : S),
      γ ^ k * (((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ k) *ᵥ
        mdpOptimalValue P c' γ) u ≤ mdpOptimalValue P c' γ u := by
  intro d k
  let V := mdpOptimalValue P c' γ
  let πd := deterministicPolicyMatrix d
  let Pd := mdpPolicyTransitionMatrix P πd
  have hMd : IsStochasticMatrix Pd := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  have hV_fp (u : S) : V u = mdpPolicyCost c' πd u + γ * (Pd *ᵥ V) u := by
    have h2 := congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP c' hγ₀ hγ₁
      (isStochasticMatrix_deterministicPolicyMatrix d)) u
    rw [mdpPolicyValue_mdpGreedyRule hP c' hγ₀ hγ₁] at h2
    simpa [mdpPolicyBellmanOp_apply, Pd, Matrix.mulVec, dotProduct] using h2.symm
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro u
    have hc_nn : 0 ≤ mdpPolicyCost c' πd u := by
      dsimp only [πd]; rw [mdpPolicyCost_deterministicPolicyMatrix]; exact hc₀ u (d u)
    calc γ ^ (k + 1) * (((Pd ^ (k + 1)) *ᵥ V) u)
        = γ * ∑ w, Pd u w * (γ ^ k * (((Pd ^ k) *ᵥ V) w)) := by
            rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec]
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ γ * (Pd *ᵥ V) u := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih w) (hMd.nonneg u w)) hγ₀
      _ ≤ V u := by rw [hV_fp u]; linarith

/-- **Existence of ACOE solutions under weak accessibility:** on any finite nonempty state and
action MDP satisfying `IsWeaklyAccessibleMDP P`, the average-cost Bellman optimality equation admits
a solution `(g, h)` for every cost function `c : S → A → ℝ`. -/
theorem IsWeaklyAccessibleMDP.exists_isAvgBellmanSol [Nonempty S] {P : S → A → S → ℝ}
    (hWA : IsWeaklyAccessibleMDP P) (c : S → A → ℝ) :
    ∃ (g : ℝ) (h : S → ℝ), IsAvgBellmanSol P c g h := by
  classical
  obtain ⟨hP, Sc, St, huniv, _, hSc_comm, hSt_nocc⟩ := hWA
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun sa : S × A ↦ c sa.1 sa.2)
  let c' : S → A → ℝ := fun s a ↦ c s a - cmin
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ c' sa.1 sa.2)
  have hc'₀ (s : S) (a : A) : 0 ≤ c' s a :=
    sub_nonneg.mpr (Finset.inf'_le (fun sa : S × A ↦ c sa.1 sa.2) (Finset.mem_univ (s, a)))
  have hc'M (s : S) (a : A) : c' s a ≤ M :=
    Finset.le_sup' (fun sa : S × A ↦ c' sa.1 sa.2) (Finset.mem_univ (s, a))
  obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨a₀⟩ := ‹Nonempty A›
  have hM₀ : 0 ≤ M := (hc'₀ s₀ a₀).trans (hc'M s₀ a₀)
  have hex_Sc (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π) (x : S) :
      ∃ w ∈ Sc, ∃ k : ℕ, 0 < ((mdpPolicyTransitionMatrix P π) ^ k) x w := by
    obtain ⟨C, hC, w, hwC, k, hk⟩ :=
      exists_reaches_closedCommClass (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) x
    exact ⟨w, (huniv ▸ Set.mem_univ w).resolve_right fun hw_St ↦ hSt_nocc w hw_St π hπ C hC hwC,
      k, hk⟩
  obtain ⟨w₀, hw₀, _, _⟩ := hex_Sc uniformPolicyMatrix isStochasticMatrix_uniformPolicyMatrix s₀
  have : Nonempty Sc := ⟨⟨w₀, hw₀⟩⟩
  have hex_to_Sc (z : S) (sstar : Sc) : ∃ π : Matrix S A ℝ, IsStochasticMatrix π ∧
      ∃ m ≥ 1, 0 < ((mdpPolicyTransitionMatrix P π) ^ m) z sstar.val := by
    let π₁ : Matrix S A ℝ := uniformPolicyMatrix
    have hπ₁ : IsStochasticMatrix π₁ := isStochasticMatrix_uniformPolicyMatrix
    obtain ⟨w, hw, k₁, hk₁⟩ := hex_Sc π₁ hπ₁ z
    obtain ⟨π₂, hπ₂, k₂, hk₂_ge, hk₂⟩ := hSc_comm w hw sstar.val sstar.property
    let π : Matrix S A ℝ := (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂
    have hπ : IsStochasticMatrix π := ⟨fun u a ↦ add_nonneg
        (mul_nonneg (by norm_num) (hπ₁.nonneg u a)) (mul_nonneg (by norm_num) (hπ₂.nonneg u a)),
      fun u ↦ by
        simp only [π, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hπ₁.row_sum u, hπ₂.row_sum u]; norm_num⟩
    have hM₁ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₁
    have hM₂ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ₂
    have hMπ := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
    have hle₁ (u v : S) : (1 / 2 : ℝ) * mdpPolicyTransitionMatrix P π₁ u v ≤
        mdpPolicyTransitionMatrix P π u v := by
      simp only [π, mdpPolicyTransitionMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun a _ ↦ by linarith) (Finset.sum_nonneg
        fun a _ ↦ mul_nonneg (hP.nonneg u a v) (mul_nonneg (by norm_num) (hπ₂.nonneg u a)))
    have hle₂ (u v : S) : (1 / 2 : ℝ) * mdpPolicyTransitionMatrix P π₂ u v ≤
        mdpPolicyTransitionMatrix P π u v := by
      simp only [π, mdpPolicyTransitionMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hP.nonneg u a v)
        (mul_nonneg (by norm_num) (hπ₁.nonneg u a))) (Finset.sum_le_sum fun a _ ↦ by linarith)
    exact ⟨π, hπ, k₁ + k₂, by omega, pow_add_pos hMπ.nonneg
      (lt_of_lt_of_le (mul_pos (by positivity) hk₁)
        (pow_le_pow_of_mul_le hM₁.nonneg hMπ.nonneg (by norm_num) hle₁ k₁ z w))
      (lt_of_lt_of_le (mul_pos (by positivity) hk₂)
        (pow_le_pow_of_mul_le hM₂.nonneg hMπ.nonneg (by norm_num) hle₂ k₂ w sstar.val))⟩
  choose π_to hπ_to m_to _ hpos_to using fun p : S × Sc ↦ hex_to_Sc p.1 p.2
  obtain ⟨B₁_raw, hB₁_raw⟩ := (Set.finite_range fun p : S × Sc ↦
    (m_to p : ℝ) * M / ((mdpPolicyTransitionMatrix P (π_to p)) ^ m_to p) p.1 p.2.val).bddAbove
  let B₁ := max B₁_raw 0
  choose w_fr hw_fr k_fr hpos_fr using fun p : (S → A) × S ↦
    hex_Sc (deterministicPolicyMatrix p.1) (isStochasticMatrix_deterministicPolicyMatrix p.1) p.2
  obtain ⟨B₂_raw, hB₂_raw⟩ := (Set.finite_range fun p : (S → A) × S ↦ (k_fr p : ℝ) * M /
    ((1 / 2 : ℝ) ^ k_fr p *
      ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix p.1)) ^ k_fr p)
        p.2 (w_fr p))).bddAbove
  let B₂ := max B₂_raw 0
  let Cspan := B₁ + B₂
  let γ : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hγ_half (n : ℕ) : 1 / 2 ≤ γ n := by
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    dsimp only [γ]; linarith
  have hγ₀ (n : ℕ) : 0 ≤ γ n := by linarith [hγ_half n]
  have hγ₁ (n : ℕ) : γ n < 1 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    dsimp only [γ]; linarith
  let V : ℕ → S → ℝ := fun n ↦ mdpOptimalValue P c' (γ n)
  have hspan (n : ℕ) (u₁ u₂ : S) : V n u₁ - V n u₂ ≤ Cspan := by
    obtain ⟨zmax, _, hzmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (V n)
    obtain ⟨zmin, _, hzmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (V n)
    have hle_max (u : S) : V n u ≤ V n zmax := hzmax ▸ Finset.le_sup' (V n) (Finset.mem_univ u)
    have hge_min (u : S) : V n zmin ≤ V n u := hzmin ▸ Finset.inf'_le (V n) (Finset.mem_univ u)
    have hupper (sstar : Sc) : V n zmax - V n sstar.val ≤ B₁ := by
      let p : S × Sc := (zmax, sstar)
      let Q := (mdpPolicyTransitionMatrix P (π_to p)) ^ m_to p
      have hQ : IsStochasticMatrix Q :=
        (isStochasticMatrix_mdpPolicyTransitionMatrix hP (hπ_to p)).pow (m_to p)
      have hiter := mdpOptimalValue_le_step_iter hP hc'M hM₀ (hγ₀ n) (hγ₁ n) (hπ_to p) (m_to p) zmax
      have hQV_nn : 0 ≤ (Q *ᵥ V n) zmax := Finset.sum_nonneg fun w _ ↦ mul_nonneg
        (hQ.nonneg zmax w) (mdpOptimalValue_nonneg_and_le hP hc'₀ hc'M (hγ₀ n) (hγ₁ n) w).1
      have hpow_le : γ n ^ m_to p * (Q *ᵥ V n) zmax ≤ (Q *ᵥ V n) zmax :=
        mul_le_of_le_one_left hQV_nn (pow_le_one₀ (hγ₀ n) (hγ₁ n).le)
      have hrow_diff : Q zmax sstar.val * (V n zmax - V n sstar.val) ≤
          V n zmax - (Q *ᵥ V n) zmax := by
        have hid : V n zmax - (Q *ᵥ V n) zmax = ∑ w, Q zmax w * (V n zmax - V n w) := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            hQ.row_sum zmax, one_mul]
        exact hid ▸ Finset.single_le_sum (fun w _ ↦ mul_nonneg (hQ.nonneg zmax w)
          (sub_nonneg.mpr (hle_max w))) (Finset.mem_univ sstar.val)
      have hmul_le : Q zmax sstar.val * (V n zmax - V n sstar.val) ≤ (m_to p : ℝ) * M := by
        change V n zmax ≤ _ at hiter; linarith
      exact ((le_div_iff₀' (hpos_to p)).mpr hmul_le).trans
        ((hB₁_raw (Set.mem_range_self p)).trans (le_max_left _ _))
    let dn := mdpGreedyRule P c' (γ n)
    let p₂ : (S → A) × S := (dn, zmin)
    let wstar : Sc := ⟨w_fr p₂, hw_fr p₂⟩
    have hlower : V n wstar.val - V n zmin ≤ B₂ := by
      let k := k_fr p₂
      let Qd := (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dn)) ^ k
      have hQd : IsStochasticMatrix Qd := (isStochasticMatrix_mdpPolicyTransitionMatrix hP
        (isStochasticMatrix_deterministicPolicyMatrix dn)).pow k
      have hiter := step_iter_le_mdpOptimalValue_greedy hP hc'₀ (hγ₀ n) (hγ₁ n) k zmin
      change γ n ^ k * (Qd *ᵥ V n) zmin ≤ V n zmin at hiter
      have hrow_diff : V n zmin + Qd zmin wstar.val * (V n wstar.val - V n zmin) ≤
          (Qd *ᵥ V n) zmin := by
        have hid : (Qd *ᵥ V n) zmin - V n zmin = ∑ w, Qd zmin w * (V n w - V n zmin) := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            hQd.row_sum zmin, one_mul]
        have hle := hid ▸ Finset.single_le_sum (fun w _ ↦ mul_nonneg (hQd.nonneg zmin w)
          (sub_nonneg.mpr (hge_min w))) (Finset.mem_univ wstar.val)
        linarith
      have hmul₁ : γ n ^ k * (Qd zmin wstar.val * (V n wstar.val - V n zmin)) ≤
          (1 - γ n ^ k) * V n zmin := by
        linarith [mul_le_mul_of_nonneg_left hrow_diff (pow_nonneg (hγ₀ n) k)]
      have hbds_zmin := mdpOptimalValue_nonneg_and_le hP hc'₀ hc'M (hγ₀ n) (hγ₁ n) zmin
      have h1γk : (1 - γ n ^ k) * V n zmin ≤ (k : ℝ) * M := calc
        (1 - γ n ^ k) * V n zmin ≤ ((k : ℝ) * (1 - γ n)) * V n zmin :=
          mul_le_mul_of_nonneg_right (one_sub_pow_le_mul (hγ₀ n) (hγ₁ n).le k) hbds_zmin.1
        _ = (k : ℝ) * ((1 - γ n) * V n zmin) := by ring
        _ ≤ (k : ℝ) * M := mul_le_mul_of_nonneg_left hbds_zmin.2 (Nat.cast_nonneg k)
      have hhalf_le : ((1 / 2 : ℝ) ^ k * Qd zmin wstar.val) * (V n wstar.val - V n zmin) ≤
          (k : ℝ) * M := by
        have hdiff_nn := mul_nonneg (hQd.nonneg zmin wstar.val) (sub_nonneg.mpr (hge_min wstar.val))
        linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hγ_half n) k)
          hdiff_nn]
      exact ((le_div_iff₀' (mul_pos (by positivity) (hpos_fr p₂))).mpr hhalf_le).trans
        ((hB₂_raw (Set.mem_range_self p₂)).trans (le_max_left _ _))
    linarith [hle_max u₁, hge_min u₂, hupper wstar, hlower]
  let seq : ℕ → ℝ × (S → ℝ) := fun n ↦ ((1 - γ n) * V n s₀, fun u ↦ V n u - V n s₀)
  let Kcpt : Set (ℝ × (S → ℝ)) :=
    Set.Icc 0 M ×ˢ Set.pi Set.univ (fun _ : S ↦ Set.Icc (-Cspan) Cspan)
  have hKcpt : IsCompact Kcpt := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem (n : ℕ) : seq n ∈ Kcpt := by
    have hbds := mdpOptimalValue_nonneg_and_le hP hc'₀ hc'M (hγ₀ n) (hγ₁ n) s₀
    exact ⟨⟨mul_nonneg (sub_nonneg.mpr (hγ₁ n).le) hbds.1, hbds.2⟩,
      fun u _ ↦ ⟨by linarith [hspan n s₀ u], hspan n u s₀⟩⟩
  obtain ⟨⟨g', h⟩, _, φ, hφ_mono, hφ_lim⟩ := hKcpt.tendsto_subseq hmem
  have hg_lim : Tendsto (fun j ↦ (seq (φ j)).1) atTop (𝓝 g') :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hh_lim (u : S) : Tendsto (fun j ↦ (seq (φ j)).2 u) atTop (𝓝 (h u)) :=
    (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hφ_lim)) u
  have hγ_lim : Tendsto (fun j ↦ γ (φ j)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (φ j + 1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hsol_c' : IsAvgBellmanSol P c' g' h := fun s ↦ by
    have hstep (j : ℕ) : (seq (φ j)).1 + (seq (φ j)).2 s = Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ c' s a + γ (φ j) * ∑ s', P s a s' * (seq (φ j)).2 s') := by
      have hbell := congr_fun (mdpBellmanValueOp_mdpOptimalValue hP c' (hγ₀ (φ j)) (hγ₁ (φ j))) s
      change mdpBellmanValueOp P c' (γ (φ j)) (V (φ j)) s = V (φ j) s at hbell
      rw [mdpBellmanValueOp_apply] at hbell
      have hterm (a : A) : c' s a + γ (φ j) * ∑ s', P s a s' * (seq (φ j)).2 s' =
          (c' s a + γ (φ j) * ∑ s', P s a s' * V (φ j) s') + (-(γ (φ j) * V (φ j) s₀)) := by
        simp only [seq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one s a,
          one_mul]; ring
      simp_rw [hterm, inf'_add_const, hbell]; dsimp only [seq]; ring
    have hrhs : Tendsto (fun j ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ c' s a + γ (φ j) * ∑ s', P s a s' * (seq (φ j)).2 s')) atTop
        (𝓝 (Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c' s a + ∑ s', P s a s' * h s'))) :=
      tendsto_finset_inf' Finset.univ Finset.univ_nonempty fun a _ ↦ by
        simpa only [one_mul] using tendsto_const_nhds.add
          (hγ_lim.mul (tendsto_finsetSum Finset.univ fun s' _ ↦
            tendsto_const_nhds.mul (hh_lim s')))
    exact tendsto_nhds_unique ((hg_lim.add (hh_lim s)).congr hstep) hrhs
  refine ⟨g' + cmin, h, fun s ↦ ?_⟩
  have heq_a (a : A) : c s a + ∑ s', P s a s' * h s' =
      (c' s a + ∑ s', P s a s' * h s') + cmin := by dsimp only [c']; ring
  simp_rw [heq_a, inf'_add_const, ← hsol_c' s]; ring

end SpanBounds

section CesaroOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

omit [Nonempty A] in
private lemma isMarkovExpectationOp_strategy {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    IsMarkovExpectationOp (mdpStrategyTransitionOp P σ t) := by
  induction t with
  | zero => exact IsMarkovExpectationOp.id
  | succ t ih =>
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)
    exact ih.comp ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
      fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩

/-- **State-independent `liminf` lower bound for any ACOE solution:** every Markov strategy `σ`
and initial state `s₀` has Cesàro `liminf` cost at least `g`. -/
theorem le_liminf_cesaro_mdpStrategy_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (s₀ : S) :
    g ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀) atTop := by
  have hBdd := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c hσ s₀
  refine le_of_forall_lt fun b hb ↦ lt_of_lt_of_le (by linarith : b < g - (g - b) / 2)
    (le_liminf_of_le hBdd.1.isCoboundedUnder_ge ?_)
  have hlim : Tendsto (fun T : ℕ ↦ g - 2 * ‖h‖ / (T : ℝ)) atTop (𝓝 g) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := g)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖h‖))
  filter_upwards [hlim.eventually (eventually_gt_nhds (by linarith : g - (g - b) / 2 < g)),
    eventually_ge_atTop 1] with T hT hT1
  have htel := sum_mdpStrategyTransitionOp_ge_of_isAvgBellmanSol hP hsol hσ T s₀
  have hB (u : S) : |h u| ≤ ‖h‖ := Real.norm_eq_abs (h u) ▸ norm_le_pi_norm h u
  have h2 := (isMarkovExpectationOp_strategy hP hσ T).abs_apply_le hB s₀
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hlow : (T : ℝ) * g - 2 * ‖h‖ ≤
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ := by
    linarith [(abs_le.mp (hB s₀)).1, (abs_le.mp h2).2]
  exact hT.le.trans ((by field_simp [hTpos.ne'] :
    g - 2 * ‖h‖ / (T : ℝ) = (1 / (T : ℝ)) * ((T : ℝ) * g - 2 * ‖h‖)).trans_le
    (mul_le_mul_of_nonneg_left hlow (by positivity)))

/-- **State-independent `limsup` lower bound for any ACOE solution:** every Markov strategy `σ`
and initial state `s₀` has Cesàro `limsup` cost at least `g`. -/
theorem le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (s₀ : S) :
    g ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀) atTop := by
  have hBdd := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c hσ s₀
  exact (le_liminf_cesaro_mdpStrategy_of_isAvgBellmanSol hP hsol hσ s₀).trans
    (Filter.liminf_le_limsup hBdd.1 hBdd.2)

/-- **State-independent Cesàro convergence for any Bellman-minimizing deterministic rule:** if
`d : S → A` attains the Bellman minimum of an ACOE solution `(g, h)` at every state, its Cesàro
average expected costs converge to `g` from every initial state `s₀`. -/
theorem tendsto_cesaro_deterministic_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {d : S → A}
    (hd : ∀ s, c s (d s) + ∑ s', P s (d s) s' * h s' =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s', P s a s' * h s'))
    (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P (fun _ ↦ deterministicPolicyMatrix d) t
        (mdpPolicyCost c (deterministicPolicyMatrix d)) s₀) atTop (𝓝 g) := by
  let πd := deterministicPolicyMatrix d
  let σd : ℕ → Matrix S A ℝ := fun _ ↦ πd
  have hσd : IsMarkovStrategy σd :=
    IsMarkovStrategy.stationary (isStochasticMatrix_deterministicPolicyMatrix d)
  have hpt : (fun _ : S ↦ g) + h - mdpPolicyTransitionMatrix P πd *ᵥ h = mdpPolicyCost c πd := by
    ext u; simp only [Pi.sub_apply, Pi.add_apply, πd, mdpPolicyCost_deterministicPolicyMatrix,
      Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    linarith [hsol u, hd u]
  have htel (T : ℕ) : ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σd t (mdpPolicyCost c πd) s₀ =
      (T : ℝ) * g + h s₀ - mdpStrategyTransitionOp P σd T h s₀ := by
    have hstep (t : ℕ) : mdpStrategyTransitionOp P σd t (mdpPolicyCost c πd) s₀ =
        g + (mdpStrategyTransitionOp P σd t h s₀ - mdpStrategyTransitionOp P σd (t + 1) h s₀) := by
      have hcongr := congr_fun (congrArg (mdpStrategyTransitionOp P σd t) hpt) s₀
      have hconst := (isMarkovExpectationOp_strategy hP hσd t).map_const g s₀
      have hsucc : mdpStrategyTransitionOp P σd t (mdpPolicyTransitionMatrix P πd *ᵥ h) s₀ =
          mdpStrategyTransitionOp P σd (t + 1) h s₀ :=
        (congr_fun (mdpStrategyTransitionOp_succ P σd t h) s₀).symm
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hconst, hsucc] at hcongr
      linarith
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (fun t ↦ mdpStrategyTransitionOp P σd t h s₀) T,
      mdpStrategyTransitionOp_zero]; ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖h‖)))
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hB (u : S) : |h u| ≤ ‖h‖ := Real.norm_eq_abs (h u) ▸ norm_le_pi_norm h u
  have h2 := (isMarkovExpectationOp_strategy hP hσd T).abs_apply_le hB s₀
  rw [htel T, Real.norm_eq_abs, show (1 / (T : ℝ)) *
      ((T : ℝ) * g + h s₀ - mdpStrategyTransitionOp P σd T h s₀) - g =
      (h s₀ - mdpStrategyTransitionOp P σd T h s₀) / (T : ℝ) by field_simp [hTpos.ne']; ring,
    abs_div, abs_of_pos hTpos]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hB s₀) h2) |>.trans_eq
    (by ring)) hTpos.le

/-- Any Bellman-minimizing deterministic rule achieves Cesàro `limsup` equal to `g` at every
initial state `s₀`. -/
theorem limsup_cesaro_deterministic_eq_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {d : S → A}
    (hd : ∀ s, c s (d s) + ∑ s', P s (d s) s' * h s' =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s', P s a s' * h s'))
    (s₀ : S) :
    Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P (fun _ ↦ deterministicPolicyMatrix d) t
        (mdpPolicyCost c (deterministicPolicyMatrix d)) s₀) atTop = g :=
  (tendsto_cesaro_deterministic_of_isAvgBellmanSol hP hsol hd s₀).limsup_eq

/-- The canonical greedy rule `avgGreedyRule P c h` of any ACOE solution `(g, h)` has Cesàro
average expected costs converging to `g` from every initial state `s₀`. -/
theorem tendsto_cesaro_avgGreedyRule_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P
        (fun _ ↦ deterministicPolicyMatrix (avgGreedyRule P c h)) t
        (mdpPolicyCost c (deterministicPolicyMatrix (avgGreedyRule P c h))) s₀) atTop (𝓝 g) :=
  tendsto_cesaro_deterministic_of_isAvgBellmanSol hP hsol (avgGreedyRule_spec P c h) s₀

end CesaroOptimality

end WeakAccessibilityACOE

/-! ### 3. Undiscounted Bellman Operator and Relative Value Iteration -/

section RelativeValueIterationConvergence

section OperatorAndIterates

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Undiscounted cost-minimization Bellman operator
`(T V)(s) = min_{a ∈ A} (c(s, a) + ∑ s', P(s, a, s') * V(s'))`. -/
noncomputable def avgBellmanOp (P : S → A → S → ℝ) (c : S → A → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s', P s a s' * V s')

lemma avgBellmanOp_def (P : S → A → S → ℝ) (c : S → A → ℝ) (V : S → ℝ) :
    avgBellmanOp P c V = fun s ↦
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s', P s a s' * V s') := by rfl

@[simp, grind =]
lemma avgBellmanOp_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (V : S → ℝ) (s : S) :
    avgBellmanOp P c V s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s', P s a s' * V s') := by rfl

/-- Characterization of `IsAvgBellmanSol` via `avgBellmanOp`. -/
theorem isAvgBellmanSol_iff_avgBellmanOp (P : S → A → S → ℝ) (c : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    IsAvgBellmanSol P c g h ↔ ∀ s : S, g + h s = avgBellmanOp P c h s := by
  simp only [isAvgBellmanSol_iff, avgBellmanOp_apply]

/-- Monotonicity of `avgBellmanOp` for an MDP transition kernel `P`. -/
theorem avgBellmanOp_mono {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {V₁ V₂ : S → ℝ} (hV : ∀ u, V₁ u ≤ V₂ u) (s : S) :
    avgBellmanOp P c V₁ s ≤ avgBellmanOp P c V₂ s := by
  rw [avgBellmanOp_apply, avgBellmanOp_apply]
  refine Finset.le_inf' _ _ fun a _ ↦ (Finset.inf'_le _ (Finset.mem_univ a)).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (hV s') (hP.nonneg s a s'))

/-- Constant-shift equivariance `T(V + α) = T V + α` of `avgBellmanOp`. -/
theorem avgBellmanOp_add_const {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    (V : S → ℝ) (α : ℝ) (s : S) :
    avgBellmanOp P c (fun u ↦ V u + α) s = avgBellmanOp P c V s + α := by
  rw [avgBellmanOp_apply, avgBellmanOp_apply, ← inf'_add_const]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_eq_one s a, one_mul]; ring

/-- Constant-subtraction equivariance `T(V - α) = T V - α` of `avgBellmanOp`. -/
theorem avgBellmanOp_sub_const {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    (V : S → ℝ) (α : ℝ) (s : S) :
    avgBellmanOp P c (fun u ↦ V u - α) s = avgBellmanOp P c V s - α := by
  simpa only [sub_eq_add_neg] using avgBellmanOp_add_const hP c V (-α) s

/-- Supremum-norm (`supNormDist`) nonexpansiveness of `avgBellmanOp`. -/
theorem supNormDist_avgBellmanOp_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (V₁ V₂ : S → ℝ) :
    supNormDist (avgBellmanOp P c V₁) (avgBellmanOp P c V₂) ≤ supNormDist V₁ V₂ := by
  rw [supNormDist_le_iff]; intro s
  have h1 : avgBellmanOp P c V₁ s ≤ avgBellmanOp P c V₂ s + supNormDist V₁ V₂ := by
    rw [← avgBellmanOp_add_const hP c V₂ (supNormDist V₁ V₂) s]
    exact avgBellmanOp_mono hP c (fun u ↦ by
      linarith [(abs_le.mp (abs_sub_le_supNormDist V₁ V₂ u)).2]) s
  have h2 : avgBellmanOp P c V₂ s ≤ avgBellmanOp P c V₁ s + supNormDist V₁ V₂ := by
    rw [← avgBellmanOp_add_const hP c V₁ (supNormDist V₁ V₂) s]
    exact avgBellmanOp_mono hP c (fun u ↦ by
      linarith [(abs_le.mp (abs_sub_le_supNormDist V₁ V₂ u)).1]) s
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Relative value iteration (RVI) sequence initialized at `0`, updating at step `k + 1` by
`s ↦ (T R_k)(s) - R_k(s_ref)`. -/
noncomputable def rviValueIter (P : S → A → S → ℝ) (c : S → A → ℝ) (s_ref : S) : ℕ → (S → ℝ)
  | 0 => 0
  | k + 1 => fun s ↦ avgBellmanOp P c (rviValueIter P c s_ref k) s - rviValueIter P c s_ref k s_ref

lemma rviValueIter_def (P : S → A → S → ℝ) (c : S → A → ℝ) (s_ref : S) (k : ℕ) :
    rviValueIter P c s_ref (k + 1) =
      fun s ↦ avgBellmanOp P c (rviValueIter P c s_ref k) s - rviValueIter P c s_ref k s_ref := by
  rfl

@[simp, grind =]
lemma rviValueIter_zero (P : S → A → S → ℝ) (c : S → A → ℝ) (s_ref : S) :
    rviValueIter P c s_ref 0 = 0 := by rfl

@[simp, grind =]
lemma rviValueIter_succ (P : S → A → S → ℝ) (c : S → A → ℝ) (s_ref : S) (k : ℕ) (s : S) :
    rviValueIter P c s_ref (k + 1) s =
      avgBellmanOp P c (rviValueIter P c s_ref k) s - rviValueIter P c s_ref k s_ref := by rfl

/-- **Exact telescoping identity for relative value iteration:** for every `k : ℕ` and `s : S`,
`rviValueIter P c s_ref (k + 1) s =
  (avgBellmanOp P c)^[k + 1] 0 s - (avgBellmanOp P c)^[k] 0 s_ref`. -/
theorem rviValueIter_succ_eq_iterate_sub {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (s_ref : S) (k : ℕ) (s : S) :
    rviValueIter P c s_ref (k + 1) s =
      (avgBellmanOp P c)^[k + 1] 0 s - (avgBellmanOp P c)^[k] 0 s_ref := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [rviValueIter_succ, funext ih, avgBellmanOp_sub_const hP]
    simp only [Function.iterate_succ_apply']; ring

end OperatorAndIterates

section SelfLoopAndConvergence

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Self-loop mixing helper for matrix unichains:** if a unichain matrix `M` has a state `z` in
its unique closed communicating class with `0 < M z z`, then `(M ^ n) *ᵥ f` converges to the
constant vector `(hU.stationary ⬝ᵥ f) • 1` for every `f : S → ℝ`. -/
theorem tendsto_pow_mulVec_of_uniqueClosedClass_diag_pos {M : Matrix S S ℝ} (hU : M.IsUnichain)
    {z : S} (hz : z ∈ hU.uniqueClosedClass) (hloop : 0 < M z z) (f : S → ℝ) :
    Tendsto (fun n : ℕ ↦ (M ^ n) *ᵥ f) atTop (𝓝 (fun _ ↦ hU.stationary ⬝ᵥ f)) := by
  have hnn := hU.isStochasticMatrix.nonneg
  have hzz_pow : ∀ r : ℕ, 0 < (M ^ r) z z := fun r ↦ by
    induction r with
    | zero => simp
    | succ _ ih => exact pow_add_pos hnn ih (by simpa using hloop)
  have hAp (x : S) (hx : x ∈ hU.uniqueClosedClass) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (M ^ k) x x := by
    obtain ⟨n₁, hn₁⟩ := hU.forall_pow_pos_of_mem_uniqueClosedClass x hz
    obtain ⟨n₂, hn₂⟩ := hU.forall_pow_pos_of_mem_uniqueClosedClass z hx
    exact ⟨n₁ + n₂, fun k hk ↦ (by omega : k = (n₁ + (k - (n₁ + n₂))) + n₂) ▸
      pow_add_pos hnn (pow_add_pos hnn hn₁ (hzz_pow (k - (n₁ + n₂)))) hn₂⟩
  rw [tendsto_pi_nhds]; intro i; simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    (hU.tendsto_pow_of_isAperiodic_on_closedClass hAp i j).mul tendsto_const_nhds

private lemma tendsto_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ s.sup' hs (fun i ↦ f n i)) atTop (𝓝 (s.sup' hs l)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · simpa only [Finset.sup'_insert ht] using (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; simp [ht, hf a (Finset.mem_insert_self a t)]

omit [DecidableEq S] in
private lemma continuous_avgBellmanOp [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) :
    Continuous (avgBellmanOp P c) := by
  classical
  rw [continuous_pi_iff]; intro s
  have hsum (a : A) : ∀ u : Finset S, Continuous (fun V : S → ℝ ↦ ∑ s' ∈ u, P s a s' * V s') :=
    Finset.induction (by simp_rw [Finset.sum_empty]; exact continuous_const) fun s' u hs' ih ↦ by
      simp_rw [Finset.sum_insert hs']; exact (continuous_const.mul (continuous_apply s')).add ih
  have hcont_a (a : A) : Continuous (fun V : S → ℝ ↦ c s a + ∑ s', P s a s' * V s') :=
    continuous_const.add (hsum a Finset.univ)
  have hind : ∀ (t : Finset A) (ht : t.Nonempty),
      Continuous (fun V : S → ℝ ↦ t.inf' ht (fun a ↦ c s a + ∑ s', P s a s' * V s')) :=
    Finset.induction (fun ht ↦ absurd ht Finset.not_nonempty_empty) fun a t _ ih _ ↦
      if ht : t.Nonempty then by simp_rw [Finset.inf'_insert ht]; exact (hcont_a a).min (ih ht)
      else by
        rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        exact (hcont_a a).congr fun V ↦ by simp
  exact hind Finset.univ Finset.univ_nonempty

/-- **Global convergence of relative value iteration (Schweitzer–Federgruen / Bertsekas):** if
`(g, hstar)` solves `IsAvgBellmanSol P c g hstar`, every `hstar`-greedy deterministic policy is
unichain, and at least one `hstar`-greedy deterministic policy `dstar` has ergodic matrix powers,
then `rviValueIter P c s_ref` converges to an ACOE solution `V_inf` with `V_inf s_ref = g`,
vanishing step differences, and finite-time greedy policy optimality. -/
theorem tendsto_rviValueIter_of_bellmanGreedy_unichain [Nonempty S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {hstar : S → ℝ}
    (hsol : IsAvgBellmanSol P c g hstar)
    (huni : ∀ d : S → A, (∀ s, g + hstar s = c s (d s) + ∑ s', P s (d s) s' * hstar s') →
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (haper : ∃ dstar : S → A,
      (∀ s, g + hstar s = c s (dstar s) + ∑ s', P s (dstar s) s' * hstar s') ∧
      ∃ hU : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dstar)).IsUnichain,
        ∀ f : S → ℝ, Tendsto (fun n : ℕ ↦
          ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dstar)) ^ n) *ᵥ f)
          atTop (𝓝 (fun _ ↦ hU.stationary ⬝ᵥ f)))
    (s_ref : S) :
    ∃ V_inf : S → ℝ,
      Tendsto (rviValueIter P c s_ref) atTop (𝓝 V_inf) ∧
      Tendsto (fun k ↦ supNormDist (rviValueIter P c s_ref (k + 1)) (rviValueIter P c s_ref k))
        atTop (𝓝 0) ∧
      (V_inf s_ref = g ∧ IsAvgBellmanSol P c g V_inf) ∧
      (∃ K : ℕ, ∀ k ≥ K, ∀ d : S → A,
        (∀ s, c s (d s) + ∑ s', P s (d s) s' * rviValueIter P c s_ref k s' =
          avgBellmanOp P c (rviValueIter P c s_ref k) s) →
        ∀ s, g + V_inf s = c s (d s) + ∑ s', P s (d s) s' * V_inf s') := by
  classical
  obtain ⟨dstar, hdstar_opt, hU_star, hconv_star⟩ := haper
  let tildeT : (S → ℝ) → (S → ℝ) := fun u s ↦ avgBellmanOp P c u s - g
  have htilde_cont : Continuous tildeT :=
    continuous_pi fun s ↦ ((continuous_apply s).comp (continuous_avgBellmanOp P c)).sub
      continuous_const
  have htilde_fp : tildeT hstar = hstar := funext fun s ↦ by
    simp only [tildeT, ← (isAvgBellmanSol_iff_avgBellmanOp P c g hstar).mp hsol s]; ring
  have htilde_mono {u₁ u₂ : S → ℝ} (hu : ∀ s, u₁ s ≤ u₂ s) (s : S) :
      tildeT u₁ s ≤ tildeT u₂ s := sub_le_sub_right (avgBellmanOp_mono hP c hu s) g
  have htilde_add (u : S → ℝ) (α : ℝ) (s : S) :
      tildeT (fun x ↦ u x + α) s = tildeT u s + α := by
    simp only [tildeT, avgBellmanOp_add_const hP c u α s]; ring
  let maxD : (S → ℝ) → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ u s - hstar s)
  let minD : (S → ℝ) → ℝ := fun u ↦ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ u s - hstar s)
  have hmaxD_step (u : S → ℝ) : maxD (tildeT u) ≤ maxD u := Finset.sup'_le _ _ fun s _ ↦ by
    have h1 := htilde_mono (fun x ↦ by
      have := Finset.le_sup' (fun y ↦ u y - hstar y) (Finset.mem_univ x); linarith :
      ∀ x, u x ≤ hstar x + maxD u) s
    rw [htilde_add, congr_fun htilde_fp s] at h1; linarith
  have hminD_step (u : S → ℝ) : minD u ≤ minD (tildeT u) := Finset.le_inf' _ _ fun s _ ↦ by
    have h1 := htilde_mono (fun x ↦ by
      have := Finset.inf'_le (fun y ↦ u y - hstar y) (Finset.mem_univ x); linarith :
      ∀ x, hstar x + minD u ≤ u x) s
    rw [htilde_add, congr_fun htilde_fp s] at h1; linarith
  let u_seq : ℕ → S → ℝ := fun k ↦ tildeT^[k] 0
  have hM_anti : Antitone (fun k ↦ maxD (u_seq k)) := antitone_nat_of_succ_le fun k ↦ by
    simpa only [u_seq, Function.iterate_succ_apply'] using hmaxD_step (u_seq k)
  have hm_mono : Monotone (fun k ↦ minD (u_seq k)) := monotone_nat_of_le_succ fun k ↦ by
    simpa only [u_seq, Function.iterate_succ_apply'] using hminD_step (u_seq k)
  have hm_le_M (k : ℕ) : minD (u_seq k) ≤ maxD (u_seq k) := by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact (Finset.inf'_le (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s)).trans
      (Finset.le_sup' (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s))
  let Minf : ℝ := ⨅ k : ℕ, maxD (u_seq k)
  let minf : ℝ := ⨆ k : ℕ, minD (u_seq k)
  have hM_lim : Tendsto (fun k ↦ maxD (u_seq k)) atTop (𝓝 Minf) := tendsto_atTop_ciInf hM_anti
    ⟨minD (u_seq 0), by rintro _ ⟨k, rfl⟩; exact (hm_mono (Nat.zero_le k)).trans (hm_le_M k)⟩
  have hm_lim : Tendsto (fun k ↦ minD (u_seq k)) atTop (𝓝 minf) := tendsto_atTop_ciSup hm_mono
    ⟨maxD (u_seq 0), by rintro _ ⟨k, rfl⟩; exact (hm_le_M k).trans (hM_anti (Nat.zero_le k))⟩
  let Box : Set (S → ℝ) :=
    Set.pi Set.univ fun s ↦ Set.Icc (hstar s + minD (u_seq 0)) (hstar s + maxD (u_seq 0))
  have hBox_cpt : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_mem (k : ℕ) : u_seq k ∈ Box := fun s _ ↦
    ⟨by have := Finset.inf'_le (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s)
        linarith [hm_mono (Nat.zero_le k)],
     by have := Finset.le_sup' (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s)
        linarith [hM_anti (Nat.zero_le k)]⟩
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hBox_cpt.tendsto_subseq hu_mem
  let v_seq : ℕ → S → ℝ := fun m ↦ tildeT^[m] w
  have hv_lim (m : ℕ) : Tendsto (fun n ↦ u_seq (φ n + m)) atTop (𝓝 (v_seq m)) := by
    have heq (n : ℕ) : u_seq (φ n + m) = tildeT^[m] (u_seq (φ n)) := by
      simp only [u_seq, Nat.add_comm (φ n) m, Function.iterate_add_apply]
    simp_rw [heq]; exact (htilde_cont.iterate m).continuousAt.tendsto.comp hφ_lim
  have hv_maxD (m : ℕ) : maxD (v_seq m) = Minf := tendsto_nhds_unique
    (tendsto_finset_sup' Finset.univ Finset.univ_nonempty fun s _ ↦
      ((tendsto_pi_nhds.mp (hv_lim m)) s).sub tendsto_const_nhds)
    (hM_lim.comp ((tendsto_add_atTop_nat m).comp hφ_mono.tendsto_atTop))
  have hv_minD (m : ℕ) : minD (v_seq m) = minf := tendsto_nhds_unique
    (tendsto_finset_inf' Finset.univ Finset.univ_nonempty fun s _ ↦
      ((tendsto_pi_nhds.mp (hv_lim m)) s).sub tendsto_const_nhds)
    (hm_lim.comp ((tendsto_add_atTop_nat m).comp hφ_mono.tendsto_atTop))
  have hv_le_Minf (m : ℕ) (s : S) : v_seq m s - hstar s ≤ Minf :=
    hv_maxD m ▸ Finset.le_sup' (fun y ↦ v_seq m y - hstar y) (Finset.mem_univ s)
  have hminf_le_v (m : ℕ) (s : S) : minf ≤ v_seq m s - hstar s :=
    hv_minD m ▸ Finset.inf'_le (fun y ↦ v_seq m y - hstar y) (Finset.mem_univ s)
  let Pstar := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dstar)
  have htilde_le_dstar (u : S → ℝ) (s : S) : tildeT u s - hstar s ≤ (Pstar *ᵥ (u - hstar)) s := by
    have hle : avgBellmanOp P c u s ≤ c s (dstar s) + ∑ s', P s (dstar s) s' * u s' :=
      Finset.inf'_le _ (Finset.mem_univ (dstar s))
    have hopt := hdstar_opt s
    simp only [tildeT, Pstar, Matrix.mulVec, dotProduct, Pi.sub_apply,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hv_le_pow (m : ℕ) : ∀ (r : ℕ) (s : S),
      v_seq (m + r) s - hstar s ≤ ((Pstar ^ r) *ᵥ (v_seq m - hstar)) s := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro s
      have h1 : v_seq (m + (r + 1)) s - hstar s ≤ (Pstar *ᵥ (v_seq (m + r) - hstar)) s := by
        simpa only [v_seq, ← Nat.add_assoc, Function.iterate_succ_apply'] using
          htilde_le_dstar (v_seq (m + r)) s
      have h2 : (Pstar *ᵥ (v_seq (m + r) - hstar)) s ≤
          (Pstar *ᵥ ((Pstar ^ r) *ᵥ (v_seq m - hstar))) s :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih w)
          (hU_star.isStochasticMatrix.nonneg s w)
      simpa only [Matrix.mulVec_mulVec, ← pow_succ'] using h1.trans h2
  let Rstar := hU_star.uniqueClosedClass
  have hv_eq_Minf_on_Rstar (m : ℕ) {x : S} (hx : x ∈ Rstar) : v_seq m x - hstar x = Minf := by
    have hsup_lim : Tendsto (fun r ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ ((Pstar ^ r) *ᵥ (v_seq m - hstar)) s)) atTop
        (𝓝 (hU_star.stationary ⬝ᵥ (v_seq m - hstar))) := by
      simpa only [Finset.sup'_const] using tendsto_finset_sup' Finset.univ Finset.univ_nonempty
        fun s _ ↦ (tendsto_pi_nhds.mp (hconv_star (v_seq m - hstar))) s
    have hMinf_le_dot : Minf ≤ hU_star.stationary ⬝ᵥ (v_seq m - hstar) :=
      ge_of_tendsto hsup_lim (Eventually.of_forall fun r ↦ by
        rw [← hv_maxD (m + r)]
        exact Finset.sup'_le _ _ fun s _ ↦ (hv_le_pow m r s).trans
          (Finset.le_sup' (fun u ↦ ((Pstar ^ r) *ᵥ (v_seq m - hstar)) u) (Finset.mem_univ s)))
    have hsum0 : ∑ s : S, hU_star.stationary s * (Minf - (v_seq m s - hstar s)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hU_star.isProbDist_stationary.nonneg s) (sub_nonneg.mpr (hv_le_Minf m s)))
      have hid : ∑ s : S, hU_star.stationary s * (Minf - (v_seq m s - hstar s)) =
          Minf - hU_star.stationary ⬝ᵥ (v_seq m - hstar) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hU_star.isProbDist_stationary.sum_eq_one, one_mul, dotProduct, Pi.sub_apply]
      linarith
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (hU_star.isProbDist_stationary.nonneg s) (sub_nonneg.mpr (hv_le_Minf m s))).mp
      hsum0 x (Finset.mem_univ x)
    linarith [(mul_eq_zero.mp hterm0).resolve_left
      ((hU_star.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx).ne']
  let Smin : ℕ → Set S := fun m ↦ {s : S | v_seq m s - hstar s = minf}
  have hSmin_ne (m : ℕ) : (Smin m).Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ v_seq m u - hstar u)
    exact ⟨s, hs.symm.trans (hv_minD m)⟩
  have hSmin_step (j : ℕ) {s : S} (hs : s ∈ Smin (j + 1)) :
      let a := avgGreedyRule P c (v_seq j) s
      (g + hstar s = c s a + ∑ s', P s a s' * hstar s') ∧
        ∀ s' : S, 0 < P s a s' → s' ∈ Smin j := by
    intro a
    have hv_eq : v_seq (j + 1) s = c s a + ∑ s', P s a s' * v_seq j s' - g := by
      change tildeT^[j + 1] w s = c s a + ∑ s', P s a s' * v_seq j s' - g
      rw [Function.iterate_succ_apply']
      change avgBellmanOp P c (v_seq j) s - g = _
      rw [avgBellmanOp_apply, ← avgGreedyRule_spec P c (v_seq j) s]
    have hhs : v_seq (j + 1) s - hstar s = minf := hs
    let δ := c s a + (∑ s', P s a s' * hstar s') - (g + hstar s)
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (hsol.le_action s a)
    have hdecomp : δ + ∑ s', P s a s' * ((v_seq j s' - hstar s') - minf) = 0 := by
      have hp1 : ∑ s', P s a s' * minf = minf := by rw [← Finset.sum_mul, hP.sum_eq_one s a,
        one_mul]
      simp only [δ, mul_sub, Finset.sum_sub_distrib, hp1]; linarith
    have hsum_nn : 0 ≤ ∑ s', P s a s' * ((v_seq j s' - hstar s') - minf) :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hP.nonneg s a s') (sub_nonneg.mpr (hminf_le_v j s'))
    have hδ0 : δ = 0 := le_antisymm (by linarith) hδ_nn
    have hsum0 : ∑ s', P s a s' * ((v_seq j s' - hstar s') - minf) = 0 := by linarith
    refine ⟨by dsimp only [δ] at hδ0; linarith, fun s' hpos ↦ ?_⟩
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (hP.nonneg s a u) (sub_nonneg.mpr (hminf_le_v j u))).mp hsum0 s'
      (Finset.mem_univ s')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hpos.ne')
  let Kset : Set S := {s : S | ∃ᶠ j in atTop, s ∈ Smin j}
  have hK_ne : Kset.Nonempty := by
    by_contra hK_empty; rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have hall (s : S) : ∀ᶠ j in atTop, s ∉ Smin j := by
      have hs : s ∉ Kset := by simp [hK_empty]
      simpa only [Kset, Set.mem_ofPred_eq, Filter.not_frequently] using hs
    obtain ⟨j, hj⟩ := (Filter.eventually_all.mpr hall).exists
    obtain ⟨s, hs⟩ := hSmin_ne j; exact hj s hs
  have hex_J₀ : ∃ J₀ : ℕ, ∀ j ≥ J₀, Smin j ⊆ Kset := by
    have hall (s : S) : ∀ᶠ j in atTop, s ∈ Smin j → s ∈ Kset :=
      if hs : s ∈ Kset then Eventually.of_forall fun _ _ ↦ hs
      else by
        have hnot : ∀ᶠ j in atTop, s ∉ Smin j := by
          simpa only [Kset, Set.mem_ofPred_eq, Filter.not_frequently] using hs
        filter_upwards [hnot] with _ hj hmem using absurd hmem hj
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hall)
    exact ⟨J₀, fun j hj s hs ↦ hJ₀ j hj s hs⟩
  obtain ⟨J₀, hJ₀⟩ := hex_J₀
  have hex_js : ∀ s : Kset, ∃ j ≥ J₀, s.val ∈ Smin (j + 1) := fun ⟨s, hs⟩ ↦ by
    obtain ⟨k, hk_ge, hk_mem⟩ := (hs.and_eventually (eventually_ge_atTop (J₀ + 1))).exists
    exact ⟨k - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  choose js hjs_ge hjs_mem using hex_js
  let dsp : S → A := fun s ↦
    if hs : s ∈ Kset then avgGreedyRule P c (v_seq (js ⟨s, hs⟩)) s else dstar s
  have hdsp_opt (s : S) : g + hstar s = c s (dsp s) + ∑ s', P s (dsp s) s' * hstar s' := by
    by_cases hs : s ∈ Kset
    · simpa only [dsp, hs, ↓reduceDIte] using (hSmin_step (js ⟨s, hs⟩) (hjs_mem ⟨s, hs⟩)).1
    · simpa only [dsp, hs, ↓reduceDIte] using hdstar_opt s
  have hU_sp := huni dsp hdsp_opt
  let Psp := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dsp)
  have hK_closed : ∀ x ∈ Kset, ∀ z ∉ Kset, Psp x z = 0 := fun x hx z hz ↦ by
    dsimp only [Psp]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    by_contra hne
    have hpos : 0 < P x (dsp x) z := lt_of_le_of_ne (hP.nonneg x (dsp x) z) (Ne.symm hne)
    simp only [dsp, hx, ↓reduceDIte] at hpos
    exact hz (hJ₀ (js ⟨x, hx⟩) (hjs_ge ⟨x, hx⟩)
      ((hSmin_step (js ⟨x, hx⟩) (hjs_mem ⟨x, hx⟩)).2 z hpos))
  have hInter_ne : (Kset ∩ Rstar).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hEmpty
    have hR_closed : ∀ x ∈ Rstar, ∀ z ∉ Rstar, Psp x z = 0 := fun x hx z hz ↦ by
      have hx_notK : x ∉ Kset := Set.disjoint_right.mp hEmpty hx
      dsimp only [Psp]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        show dsp x = dstar x by simp [dsp, hx_notK]]
      simpa only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] using
        hU_star.eq_zero_of_mem_of_notMem hx hz
    obtain ⟨x₁, hx₁⟩ := hK_ne
    obtain ⟨x₂, hx₂⟩ := uniqueClosedClass_nonempty hU_star
    obtain ⟨y, hy⟩ := uniqueClosedClass_nonempty hU_sp
    obtain ⟨n₁, hn₁⟩ := hU_sp.forall_pow_pos_of_mem_uniqueClosedClass x₁ hy
    obtain ⟨n₂, hn₂⟩ := hU_sp.forall_pow_pos_of_mem_uniqueClosedClass x₂ hy
    have hyK : y ∈ Kset := by
      by_contra hy_not; linarith [closed_pow_eq_zero hU_sp.isStochasticMatrix.nonneg hK_closed n₁
        hx₁ hy_not]
    have hyR : y ∈ Rstar := by
      by_contra hy_not; linarith [closed_pow_eq_zero hU_sp.isStochasticMatrix.nonneg hR_closed n₂
        hx₂ hy_not]
    exact Set.disjoint_left.mp hEmpty hyK hyR
  obtain ⟨r₀, hr₀_K, hr₀_R⟩ := hInter_ne
  obtain ⟨j₀, hj₀_mem⟩ := hr₀_K.exists
  have hmin_eq_Max : minf = Minf :=
    (hj₀_mem : v_seq j₀ r₀ - hstar r₀ = minf).symm.trans (hv_eq_Minf_on_Rstar j₀ hr₀_R)
  have hu_lim (s : S) : Tendsto (fun k ↦ u_seq k s) atTop (𝓝 (hstar s + Minf)) := by
    have hdiff : Tendsto (fun k ↦ u_seq k s - hstar s) atTop (𝓝 Minf) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hmin_eq_Max ▸ hm_lim) hM_lim
        (fun k ↦ Finset.inf'_le (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s))
        (fun k ↦ Finset.le_sup' (fun y ↦ u_seq k y - hstar y) (Finset.mem_univ s))
    rw [add_comm]; simpa only [sub_add_cancel] using hdiff.add (tendsto_const_nhds (x := hstar s))
  have hT_eq_u : ∀ (m : ℕ) (s : S), (avgBellmanOp P c)^[m] 0 s = u_seq m s + (m : ℝ) * g := by
    intro m; induction m with
    | zero => intro _; simp [u_seq]
    | succ m ih =>
      intro s; rw [Function.iterate_succ_apply', funext ih, avgBellmanOp_add_const hP]
      have hu_succ : u_seq (m + 1) s = avgBellmanOp P c (u_seq m) s - g := by
        simp [u_seq, Function.iterate_succ_apply', tildeT]
      rw [Nat.cast_succ]; linarith
  let V_inf : S → ℝ := fun s ↦ hstar s + (g - hstar s_ref)
  have hR_succ_lim : Tendsto (fun k ↦ rviValueIter P c s_ref (k + 1)) atTop (𝓝 V_inf) := by
    rw [tendsto_pi_nhds]; intro s
    have heq (k : ℕ) : rviValueIter P c s_ref (k + 1) s = u_seq (k + 1) s - u_seq k s_ref + g := by
      rw [rviValueIter_succ_eq_iterate_sub hP, hT_eq_u (k + 1) s, hT_eq_u k s_ref, Nat.cast_succ]
      ring
    simp_rw [heq]
    have hlim := (((hu_lim s).comp (tendsto_add_atTop_nat 1)).sub (hu_lim s_ref)).add
      (tendsto_const_nhds (x := g))
    have hval : hstar s + Minf - (hstar s_ref + Minf) + g = V_inf s := by dsimp only [V_inf]; ring
    exact hval ▸ hlim
  have hR_lim : Tendsto (rviValueIter P c s_ref) atTop (𝓝 V_inf) :=
    (tendsto_add_atTop_iff_nat 1).mp hR_succ_lim
  have hsup_lim : Tendsto (fun k ↦
      supNormDist (rviValueIter P c s_ref (k + 1)) (rviValueIter P c s_ref k)) atTop (𝓝 0) := by
    have heq (k : ℕ) : supNormDist (rviValueIter P c s_ref (k + 1)) (rviValueIter P c s_ref k) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun s ↦ |rviValueIter P c s_ref (k + 1) s - rviValueIter P c s_ref k s|) := rfl
    simp_rw [heq]; simpa only [sub_self, abs_zero, Finset.sup'_const] using
      tendsto_finset_sup' Finset.univ Finset.univ_nonempty fun s _ ↦
        (((tendsto_pi_nhds.mp hR_succ_lim) s).sub ((tendsto_pi_nhds.mp hR_lim) s)).abs
  have hV_sol : IsAvgBellmanSol P c g V_inf := by
    rw [isAvgBellmanSol_iff_avgBellmanOp]; intro s
    have h1 := (isAvgBellmanSol_iff_avgBellmanOp P c g hstar).mp hsol s
    simpa only [V_inf, avgBellmanOp_add_const hP c hstar (g - hstar s_ref) s] using by linarith
  refine ⟨V_inf, hR_lim, hsup_lim, ⟨by simp [V_inf], hV_sol⟩, ?_⟩
  let Δ : S × A → ℝ := fun sa ↦ (c sa.1 sa.2 + ∑ s', P sa.1 sa.2 s' * V_inf s') - (g + V_inf sa.1)
  have hΔ_nn (sa : S × A) : 0 ≤ Δ sa := sub_nonneg.mpr (hV_sol.le_action sa.1 sa.2)
  let Bad : Finset (S × A) := Finset.univ.filter (fun sa ↦ 0 < Δ sa)
  have hzero_of_not_bad {s : S} {a : A} (hnot : (s, a) ∉ Bad) :
      g + V_inf s = c s a + ∑ s', P s a s' * V_inf s' := by
    have hle0 : Δ (s, a) ≤ 0 := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
    have h0 : Δ (s, a) = 0 := le_antisymm hle0 (hΔ_nn (s, a))
    dsimp only [Δ] at h0; linarith
  by_cases hBad : Bad.Nonempty
  · let ε : ℝ := Bad.inf' hBad Δ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hBad).mpr fun sa hsa ↦ (Finset.mem_filter.mp hsa).2
    have hdist_lim : Tendsto (fun k ↦ supNormDist (rviValueIter P c s_ref k) V_inf)
        atTop (𝓝 0) := by
      have heq (k : ℕ) : supNormDist (rviValueIter P c s_ref k) V_inf = Finset.univ.sup'
          Finset.univ_nonempty (fun s ↦ |rviValueIter P c s_ref k s - V_inf s|) := rfl
      simp_rw [heq]; simpa only [sub_self, abs_zero, Finset.sup'_const] using
        tendsto_finset_sup' Finset.univ Finset.univ_nonempty fun s _ ↦
          (((tendsto_pi_nhds.mp hR_lim) s).sub (tendsto_const_nhds (x := V_inf s))).abs
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hdist_lim.eventually (eventually_lt_nhds (half_pos hε_pos)))
    refine ⟨K, fun k hk d hd s ↦ hzero_of_not_bad fun hmem ↦ ?_⟩
    let Rk := rviValueIter P c s_ref k
    have hlt_half : supNormDist Rk V_inf < ε / 2 := hK k hk
    have hdiff_act : |(c s (d s) + ∑ s', P s (d s) s' * Rk s') -
        (c s (d s) + ∑ s', P s (d s) s' * V_inf s')| ≤ supNormDist Rk V_inf := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc |∑ s', (P s (d s) s' * Rk s' - P s (d s) s' * V_inf s')|
          ≤ ∑ s', |P s (d s) s' * (Rk s' - V_inf s')| := by
            simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', P s (d s) s' * supNormDist Rk V_inf := Finset.sum_le_sum fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (hP.nonneg s (d s) s')]
            exact mul_le_mul_of_nonneg_left (abs_sub_le_supNormDist Rk V_inf s')
              (hP.nonneg s (d s) s')
        _ = supNormDist Rk V_inf := by rw [← Finset.sum_mul, hP.sum_eq_one s (d s), one_mul]
    have hdiff_op : |avgBellmanOp P c Rk s - avgBellmanOp P c V_inf s| ≤ supNormDist Rk V_inf :=
      (abs_sub_le_supNormDist _ _ s).trans (supNormDist_avgBellmanOp_le hP c Rk V_inf)
    have hV_eq_op := (isAvgBellmanSol_iff_avgBellmanOp P c g V_inf).mp hV_sol s
    have hΔ_lt : Δ (s, d s) < ε := by
      dsimp only [Δ]; rw [hV_eq_op]; have hds := hd s
      linarith [(abs_le.mp hdiff_act).1, (abs_le.mp hdiff_op).2]
    exact (not_lt.mpr (Finset.inf'_le Δ hmem)) hΔ_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hBad
    exact ⟨0, fun _ _ d _ s ↦ hzero_of_not_bad (by simp [hBad])⟩

/-- **Relative value iteration convergence for unichain MDPs with closed-class self-loops:** if
`P` is a unichain MDP and every deterministic policy has a positive self-transition probability at
some state of its unique closed communicating class, then `rviValueIter` converges globally to an
ACOE solution attaining `optimalAverageCost hU c` at `s_ref`. -/
theorem tendsto_rviValueIter_of_isUnichainMDP [Nonempty S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (hloop : ∀ d : S → A, ∃ z ∈ (hU.isUnichain_deterministic d).uniqueClosedClass,
      0 < P z (d z) z)
    (s_ref : S) :
    ∃ V_inf : S → ℝ,
      Tendsto (rviValueIter P c s_ref) atTop (𝓝 V_inf) ∧
      Tendsto (fun k ↦ supNormDist (rviValueIter P c s_ref (k + 1)) (rviValueIter P c s_ref k))
        atTop (𝓝 0) ∧
      (V_inf s_ref = optimalAverageCost hU c ∧
        IsAvgBellmanSol P c (optimalAverageCost hU c) V_inf) ∧
      (∃ K : ℕ, ∀ k ≥ K, ∀ d : S → A,
        (∀ s, c s (d s) + ∑ s', P s (d s) s' * rviValueIter P c s_ref k s' =
          avgBellmanOp P c (rviValueIter P c s_ref k) s) →
        ∀ s, optimalAverageCost hU c + V_inf s = c s (d s) + ∑ s', P s (d s) s' * V_inf s') := by
  let dstar := optimalAvgGreedyRule hU c
  have hPoiss := isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol
    (isAvgBellmanSol_optimalAverageCost hU c)
  have hdstar_opt (s : S) : optimalAverageCost hU c + optimalAverageBias hU c s =
      c s (dstar s) + ∑ s', P s (dstar s) s' * optimalAverageBias hU c s' := by
    simpa only [dstar, optimalAvgGreedyRule_def, mdpPolicyCost_deterministicPolicyMatrix,
      Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix] using hPoiss s
  obtain ⟨z, hz, hPz⟩ := hloop dstar
  have hMz : 0 < mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dstar) z z := by
    rwa [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  exact tendsto_rviValueIter_of_bellmanGreedy_unichain hU.isMDPTransitionKernel
    (isAvgBellmanSol_optimalAverageCost hU c) (fun d _ ↦ hU.isUnichain_deterministic d)
    ⟨dstar, hdstar_opt, hU.isUnichain_deterministic dstar,
      tendsto_pow_mulVec_of_uniqueClosedClass_diag_pos (hU.isUnichain_deterministic dstar) hz hMz⟩
    s_ref

end SelfLoopAndConvergence

end RelativeValueIterationConvergence

/-! ### 4. Sharp `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Two-state communicating MDP on `Fin 2 × Bool` where `false` stays (`s' = s`) and `true` swaps
(`s' ≠ s`). -/
def communicatingNonUnichainMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s a s' ↦ if a then (if s ≠ s' then 1 else 0) else (if s = s' then 1 else 0)

lemma communicatingNonUnichainMDP_def :
    communicatingNonUnichainMDP =
      fun s a s' ↦ if a then (if s ≠ s' then 1 else 0) else (if s = s' then 1 else 0) := by rfl

@[simp, grind =]
lemma communicatingNonUnichainMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    communicatingNonUnichainMDP s a s' =
      if a then (if s ≠ s' then 1 else 0) else (if s = s' then 1 else 0) := by rfl

/-- `communicatingNonUnichainMDP` is an MDP transition kernel. -/
theorem isMDPTransitionKernel_communicatingNonUnichainMDP :
    IsMDPTransitionKernel communicatingNonUnichainMDP := by
  rw [isMDPTransitionKernel_iff]; refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [communicatingNonUnichainMDP]
  · fin_cases s <;> cases a <;> norm_num [communicatingNonUnichainMDP, Fin.sum_univ_two]

/-- **Separation witness:** `communicatingNonUnichainMDP` on `[Nontrivial (Fin 2)]` and
`[Nontrivial Bool]` is weakly accessible yet not a unichain MDP. -/
theorem isWeaklyAccessibleMDP_and_not_isUnichainMDP_communicatingNonUnichainMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      IsWeaklyAccessibleMDP communicatingNonUnichainMDP ∧
      ¬ IsUnichainMDP communicatingNonUnichainMDP := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨isMDPTransitionKernel_communicatingNonUnichainMDP, Set.univ, ∅, Set.union_empty _,
      Set.disjoint_empty _, fun s _ s' _ ↦ ?_, by simp⟩
    by_cases hss' : s = s'
    · subst hss'
      refine ⟨deterministicPolicyMatrix (fun _ ↦ false),
        isStochasticMatrix_deterministicPolicyMatrix _, 1, le_rfl, ?_⟩
      rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      fin_cases s <;> norm_num [communicatingNonUnichainMDP]
    · refine ⟨deterministicPolicyMatrix (fun _ ↦ true),
        isStochasticMatrix_deterministicPolicyMatrix _, 1, le_rfl, ?_⟩
      rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      fin_cases s <;> fin_cases s' <;> simp_all [communicatingNonUnichainMDP]
  · intro hU
    have hid : mdpPolicyTransitionMatrix communicatingNonUnichainMDP
        (deterministicPolicyMatrix fun _ : Fin 2 ↦ false) = 1 := by
      ext i j; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      fin_cases i <;> fin_cases j <;> simp [communicatingNonUnichainMDP]
    have hUni := hU.isUnichain_deterministic (fun _ : Fin 2 ↦ false)
    rw [hid] at hUni; exact Matrix.not_isUnichain_one_fin_two.2 hUni

/-- Periodic deterministic swap MDP on `Fin 2 × Bool` sending `0 ↔ 1` under every action. -/
def periodicSwapMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s _ s' ↦ if s ≠ s' then 1 else 0

lemma periodicSwapMDP_def :
    periodicSwapMDP = fun s _ s' ↦ if s ≠ s' then 1 else 0 := by rfl

@[simp, grind =]
lemma periodicSwapMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    periodicSwapMDP s a s' = if s ≠ s' then 1 else 0 := by rfl

/-- Stage cost `c(0, a) = 2`, `c(1, a) = 0` on `periodicSwapMDP`. -/
def periodicSwapCost : Fin 2 → Bool → ℝ :=
  fun s _ ↦ if s = 0 then 2 else 0

lemma periodicSwapCost_def :
    periodicSwapCost = fun s _ ↦ if s = 0 then 2 else 0 := by rfl

@[simp, grind =]
lemma periodicSwapCost_apply (s : Fin 2) (a : Bool) :
    periodicSwapCost s a = if s = 0 then 2 else 0 := by rfl

private lemma avgBellmanOp_periodicSwapMDP (V : Fin 2 → ℝ) :
    avgBellmanOp periodicSwapMDP periodicSwapCost V 0 = 2 + V 1 ∧
      avgBellmanOp periodicSwapMDP periodicSwapCost V 1 = V 0 := by
  have huniv : (Finset.univ : Finset Bool) = insert true {false} := by decide
  constructor <;>
    simp [avgBellmanOp_apply, huniv, Fin.sum_univ_two, periodicSwapMDP, periodicSwapCost]

private lemma iterate_avgBellmanOp_periodicSwapMDP :
    ∀ m : ℕ,
      ((avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * m] 0 0 = 2 * (m : ℝ) ∧
        (avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * m] 0 1 = 2 * (m : ℝ)) ∧
      ((avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * m + 1] 0 0 = 2 * (m : ℝ) + 2 ∧
        (avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * m + 1] 0 1 = 2 * (m : ℝ))
  | 0 => by simp
  | m + 1 => by
    obtain ⟨⟨_, _⟩, ⟨ho0, ho1⟩⟩ := iterate_avgBellmanOp_periodicSwapMDP m
    have hstep_even : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    obtain ⟨he0', he1'⟩ := avgBellmanOp_periodicSwapMDP
      ((avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * m + 1] 0)
    have h_even0 : (avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * (m + 1)] 0 0 =
        2 * (↑(m + 1) : ℝ) := by
      rw [hstep_even, Function.iterate_succ_apply', he0', ho1, Nat.cast_succ]; ring
    have h_even1 : (avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * (m + 1)] 0 1 =
        2 * (↑(m + 1) : ℝ) := by
      rw [hstep_even, Function.iterate_succ_apply', he1', ho0, Nat.cast_succ]; ring
    obtain ⟨ho0', ho1'⟩ := avgBellmanOp_periodicSwapMDP
      ((avgBellmanOp periodicSwapMDP periodicSwapCost)^[2 * (m + 1)] 0)
    exact ⟨⟨h_even0, h_even1⟩, ⟨by rw [Function.iterate_succ_apply', ho0', h_even1]; ring,
      by rw [Function.iterate_succ_apply', ho1', h_even0]⟩⟩

/-- **Necessity of aperiodicity for RVI convergence:** `periodicSwapMDP` is a unichain MDP on
`[Nontrivial (Fin 2)]` and `[Nontrivial Bool]`, yet
`rviValueIter periodicSwapMDP periodicSwapCost 0` oscillates between `2` and `0` at state `0` and
therefore fails to converge. -/
theorem not_exists_tendsto_rviValueIter_periodicSwapMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      IsUnichainMDP periodicSwapMDP ∧
      ¬ ∃ V : Fin 2 → ℝ, Tendsto (rviValueIter periodicSwapMDP periodicSwapCost 0) atTop (𝓝 V) := by
  have hP : IsMDPTransitionKernel periodicSwapMDP := by
    rw [isMDPTransitionKernel_iff]; refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases s <;> fin_cases s' <;> norm_num [periodicSwapMDP]
    · fin_cases s <;> norm_num [periodicSwapMDP, Fin.sum_univ_two]
  refine ⟨inferInstance, inferInstance, ⟨hP, fun d ↦ ?_⟩, ?_⟩
  · have hswap : mdpPolicyTransitionMatrix periodicSwapMDP (deterministicPolicyMatrix d) =
        swapMatrixFinTwo := by
      ext i j; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      fin_cases i <;> fin_cases j <;> simp [periodicSwapMDP, swapMatrixFinTwo_apply]
    rw [hswap]; exact Matrix.isUnichain_swapMatrixFinTwo
  · rintro ⟨V, hV⟩
    have hV0 : Tendsto (fun k ↦ rviValueIter periodicSwapMDP periodicSwapCost 0 k 0)
        atTop (𝓝 (V 0)) := (tendsto_pi_nhds.mp hV) 0
    have hodd_eq (m : ℕ) : rviValueIter periodicSwapMDP periodicSwapCost 0 (2 * m + 1) 0 = 2 := by
      rw [rviValueIter_succ_eq_iterate_sub hP, (iterate_avgBellmanOp_periodicSwapMDP m).2.1,
        (iterate_avgBellmanOp_periodicSwapMDP m).1.1]; ring
    have heven_eq (m : ℕ) : rviValueIter periodicSwapMDP periodicSwapCost 0 (2 * m + 2) 0 = 0 := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, rviValueIter_succ_eq_iterate_sub hP,
        show (2 * m + 1) + 1 = 2 * (m + 1) by omega,
        (iterate_avgBellmanOp_periodicSwapMDP (m + 1)).1.1,
        (iterate_avgBellmanOp_periodicSwapMDP m).2.1, Nat.cast_succ]; ring
    have hmono1 : StrictMono (fun m : ℕ ↦ 2 * m + 1) := fun _ _ hab ↦ by dsimp; omega
    have hmono2 : StrictMono (fun m : ℕ ↦ 2 * m + 2) := fun _ _ hab ↦ by dsimp; omega
    have hlim1 := hV0.comp hmono1.tendsto_atTop
    have hlim2 := hV0.comp hmono2.tendsto_atTop
    simp_rw [Function.comp_def, hodd_eq] at hlim1
    simp_rw [Function.comp_def, heven_eq] at hlim2
    linarith [tendsto_nhds_unique hlim1 tendsto_const_nhds,
      tendsto_nhds_unique hlim2 tendsto_const_nhds]

end Witnesses

end ProbabilityTheory
