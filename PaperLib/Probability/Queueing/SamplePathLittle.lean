module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Sample-Path Rate Duality, $H = \lambda G$, and Little's Law

Deterministic discrete-time sample-path queueing identities relating time averages of system
processes to customer averages without Markovian or distributional assumptions:

1. **Sample-path counting, queue lengths, and sojourn times**: arrival sublevel sets
   `discreteEventSet`, counts `discreteEventCount`, right- and left-closed queue sets and lengths
   (`discreteQueueSet`, `discreteQueueLength`, `discreteLeftQueueSet`, `discreteLeftQueueLength`),
   and customer sojourn times `discreteSojournTime` with indicator `tsum` bridges.
2. **Sample-path rate duality**: equivalence between $N_A(\tau) / \tau \to \lambda$ and
   $A_k / (k + 1) \to \lambda^{-1}$ (and $A_k / k \to \lambda^{-1}$) for $\lambda \in [0, \infty]$.
3. **Shift conservation and finite-horizon sandwich**: one-slot shift conservation
   $L^{\mathrm{left}}_{A, D}(\tau) = L_{A, D}(\tau + 1) = N_A(\tau) - N_D(\tau)$, exact remainder
   identities, and two-sided sandwich bounds.
4. **Sample-path $H = \lambda G$, Little's law, and sharpness**: `discreteSystemCostRate`,
   `discreteCustomerCost`, `HasFiniteCostWindow`, Cesàro limits $H = \lambda G$ and $L = \lambda W$,
   an arithmetic queue benchmark, and a counterexample showing sharpness of $W_k / A_k \to 0$.

## Main declarations

- `ProbabilityTheory.discreteEventSet`, `ProbabilityTheory.discreteEventCount`,
  `ProbabilityTheory.discreteQueueSet`, `ProbabilityTheory.discreteQueueLength`,
  `ProbabilityTheory.discreteLeftQueueSet`, `ProbabilityTheory.discreteLeftQueueLength`,
  `ProbabilityTheory.discreteSojournTime`.
- `ProbabilityTheory.tendsto_discreteEventCount_div_iff_div_succ`,
  `ProbabilityTheory.tendsto_discreteEventCount_div_iff_div`,
  `ProbabilityTheory.tendsto_discreteEventCount_div_zero_iff`,
  `ProbabilityTheory.tendsto_discreteEventCount_div_atTop_iff`.
- `ProbabilityTheory.discreteLeftQueueLength_eq_succ`,
  `ProbabilityTheory.discreteLeftQueueLength_eq_sub`,
  `ProbabilityTheory.sum_discreteQueueLength_add_rem_eq_sum_arrival`,
  `ProbabilityTheory.sum_discreteQueueLength_eq_sum_departure_add_elapsed`.
- `ProbabilityTheory.discreteSystemCostRate`, `ProbabilityTheory.discreteCustomerCost`,
  `ProbabilityTheory.HasFiniteCostWindow`,
  `ProbabilityTheory.tendsto_discreteSystemCostRate_cesaro`,
  `ProbabilityTheory.tendsto_discreteQueueLength_cesaro`,
  `ProbabilityTheory.tendsto_discreteLeftQueueLength_cesaro`.

## References

* Muhammad El-Taha, *Classification of Discrete-Time Queues*, arXiv:2509.01696 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace ProbabilityTheory

section SamplePathQueue
variable {A D : ℕ → ℕ}

/-- Finite set of indices $k \in \mathbb{N}$ with $A_k \le \tau$ when $A_k \to \infty$, else
$\emptyset$. -/
noncomputable def discreteEventSet (A : ℕ → ℕ) (τ : ℕ) : Finset ℕ := by
  classical
  exact if hA : Tendsto A atTop atTop then
    (by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hA (τ + 1))
      refine (Finset.range N).finite_toSet.subset fun k hk ↦ ?_
      rw [Finset.coe_range, Set.mem_Iio]; by_contra hge
      have hle : A k ≤ τ := by simpa [Set.mem_ofPred_eq] using hk
      exact absurd (hN k (Nat.le_of_not_lt hge)) (by omega) : {k : ℕ | A k ≤ τ}.Finite).toFinset
  else ∅

lemma discreteEventSet_def (hA : Tendsto A atTop atTop) (τ : ℕ) :
    (discreteEventSet A τ : Set ℕ) = {k : ℕ | A k ≤ τ} := by classical simp [discreteEventSet, hA]

@[simp, grind =] lemma discreteEventSet_of_not_tendsto (hA : ¬ Tendsto A atTop atTop) (τ : ℕ) :
    discreteEventSet A τ = ∅ := by classical simp [discreteEventSet, hA]

@[simp, grind =] lemma mem_discreteEventSet_iff (hA : Tendsto A atTop atTop) {τ k : ℕ} :
    k ∈ discreteEventSet A τ ↔ A k ≤ τ := by
  rw [← Finset.mem_coe, discreteEventSet_def hA, Set.mem_ofPred_eq]

/-- Monotonicity of `ProbabilityTheory.discreteEventSet` in the time horizon $\tau$. -/
theorem monotone_discreteEventSet (A : ℕ → ℕ) : Monotone (discreteEventSet A) := fun _ _ hτ ↦ by
  by_cases hA : Tendsto A atTop atTop
  · intro k hk; rw [mem_discreteEventSet_iff hA] at hk ⊢; exact hk.trans hτ
  · simp [hA]

/-- Cumulative event count $N_A(\tau) = \#\{k \in \mathbb{N} : A_k \le \tau\}$ when $A_k \to
\infty$, and $0$ otherwise. -/
noncomputable def discreteEventCount (A : ℕ → ℕ) (τ : ℕ) : ℕ := (discreteEventSet A τ).card

lemma discreteEventCount_def (A : ℕ → ℕ) (τ : ℕ) :
    discreteEventCount A τ = (discreteEventSet A τ).card := rfl

@[simp, grind =] lemma discreteEventCount_of_not_tendsto (hA : ¬ Tendsto A atTop atTop) (τ : ℕ) :
    discreteEventCount A τ = 0 := by simp [discreteEventCount_def, hA]

/-- Monotonicity of `ProbabilityTheory.discreteEventCount` in the time horizon $\tau$. -/
theorem monotone_discreteEventCount (A : ℕ → ℕ) : Monotone (discreteEventCount A) :=
  fun _ _ hτ ↦ Finset.card_le_card (monotone_discreteEventSet A hτ)

/-- Whenever $A_k \to \infty$, the cumulative count $N_A(\tau)$ diverges to $\infty$. -/
theorem tendsto_discreteEventCount_atTop (hA : Tendsto A atTop atTop) :
    Tendsto (discreteEventCount A) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨(Finset.range M).sup A, fun τ hτ ↦ ?_⟩
  have hsub : Finset.range M ⊆ discreteEventSet A τ := fun k hk ↦
    (mem_discreteEventSet_iff hA).mpr ((Finset.le_sup hk).trans hτ)
  simpa [discreteEventCount_def] using Finset.card_le_card hsub

/-- For nondecreasing $A_k \to \infty$, `discreteEventSet A τ` equals `{0, ..., N_A(τ) - 1}`. -/
theorem discreteEventSet_eq_range (hmono : Monotone A) (hA : Tendsto A atTop atTop) (τ : ℕ) :
    discreteEventSet A τ = Finset.range (discreteEventCount A τ) := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) (by simp [discreteEventCount_def])
  rw [Finset.mem_range]; by_contra hge
  have hk_le := (mem_discreteEventSet_iff hA).mp hk
  have hsub : Finset.range (k + 1) ⊆ discreteEventSet A τ := fun j hj ↦
    (mem_discreteEventSet_iff hA).mpr
      ((hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hk_le)
  have hcard : k + 1 ≤ discreteEventCount A τ := by
    simpa [discreteEventCount_def] using Finset.card_le_card hsub
  omega

/-- For nondecreasing $A_k \to \infty$, $n \le N_A(\tau) \iff \forall k < n,\, A_k \le \tau$. -/
theorem le_discreteEventCount_iff (hmono : Monotone A) (hA : Tendsto A atTop atTop) {n τ : ℕ} :
    n ≤ discreteEventCount A τ ↔ ∀ k < n, A k ≤ τ := by
  refine ⟨fun hn k hk ↦ (mem_discreteEventSet_iff hA).mp ?_, fun hall ↦ ?_⟩
  · rw [discreteEventSet_eq_range hmono hA]; exact Finset.mem_range.mpr (lt_of_lt_of_le hk hn)
  · have hsub : Finset.range n ⊆ discreteEventSet A τ := fun k hk ↦
      (mem_discreteEventSet_iff hA).mpr (hall k (Finset.mem_range.mp hk))
    simpa [discreteEventCount_def] using Finset.card_le_card hsub

/-- Galois correspondence $n + 1 \le N_A(\tau) \iff A_n \le \tau$ for nondecreasing $A_k \to
\infty$. -/
theorem succ_le_discreteEventCount_iff (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    {n τ : ℕ} : n + 1 ≤ discreteEventCount A τ ↔ A n ≤ τ := by
  rw [le_discreteEventCount_iff hmono hA]
  exact ⟨fun h ↦ h n (Nat.lt_succ_self n), fun hn k hk ↦ (hmono (Nat.le_of_lt_succ hk)).trans hn⟩

/-- For $n \ge 1$ and nondecreasing $A_k \to \infty$, $n \le N_A(\tau) \iff A_{n - 1} \le \tau$. -/
theorem le_discreteEventCount_iff_pred_le (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    {n τ : ℕ} (hn : 1 ≤ n) : n ≤ discreteEventCount A τ ↔ A (n - 1) ≤ τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using succ_le_discreteEventCount_iff hmono hA (n := m) (τ := τ)

/-- Whenever $N_A(\tau) \ge 1$ for nondecreasing $A_k \to \infty$, $A_{N_A(\tau) - 1} \le \tau$. -/
theorem arrival_pred_le_of_pos (hmono : Monotone A) (hA : Tendsto A atTop atTop) {τ : ℕ}
    (hpos : 1 ≤ discreteEventCount A τ) : A (discreteEventCount A τ - 1) ≤ τ :=
  (le_discreteEventCount_iff_pred_le hmono hA hpos).mp le_rfl

/-- For nondecreasing $A_k \to \infty$ and every $\tau \in \mathbb{N}$, $\tau < A_{N_A(\tau)}$. -/
theorem lt_arrival_discreteEventCount (hmono : Monotone A) (hA : Tendsto A atTop atTop) (τ : ℕ) :
    τ < A (discreteEventCount A τ) := by
  by_contra hge; have hmem := (mem_discreteEventSet_iff hA).mpr (Nat.le_of_not_lt hge)
  rw [discreteEventSet_eq_range hmono hA, Finset.mem_range] at hmem; exact lt_irrefl _ hmem

/-- Sandwich $N_A(A_k - 1) \le k$ and $k + 1 \le N_A(A_k)$ when $A_k \ge 1$. -/
theorem discreteEventCount_pred_le_and_lt (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    {k : ℕ} (hk : 1 ≤ A k) :
    discreteEventCount A (A k - 1) ≤ k ∧ k + 1 ≤ discreteEventCount A (A k) := by
  refine ⟨?_, (succ_le_discreteEventCount_iff hmono hA).mpr le_rfl⟩
  by_contra hlt; have hle : A k ≤ A k - 1 := (succ_le_discreteEventCount_iff hmono hA).mp (by omega)
  omega

/-- Right-closed queue set $\{k \in \mathbb{N} : A_k < \tau \le D_k\}$ when $A_k \to \infty$. -/
noncomputable def discreteQueueSet (A D : ℕ → ℕ) (τ : ℕ) : Finset ℕ :=
  {k ∈ discreteEventSet A τ | A k < τ ∧ τ ≤ D k}

lemma discreteQueueSet_def (A D : ℕ → ℕ) (τ : ℕ) :
    discreteQueueSet A D τ = {k ∈ discreteEventSet A τ | A k < τ ∧ τ ≤ D k} := rfl

@[simp, grind =] lemma mem_discreteQueueSet_iff (hA : Tendsto A atTop atTop) {τ k : ℕ} :
    k ∈ discreteQueueSet A D τ ↔ A k < τ ∧ τ ≤ D k := by
  rw [discreteQueueSet_def, Finset.mem_filter, mem_discreteEventSet_iff hA]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩

@[simp, grind =] lemma discreteQueueSet_zero (A D : ℕ → ℕ) : discreteQueueSet A D 0 = ∅ := by
  ext k; simp [discreteQueueSet_def]

/-- Right-closed queue length $L_{A, D}(\tau) = \#\{k \in \mathbb{N} : A_k < \tau \le D_k\}$. -/
noncomputable def discreteQueueLength (A D : ℕ → ℕ) (τ : ℕ) : ℕ := (discreteQueueSet A D τ).card

lemma discreteQueueLength_def (A D : ℕ → ℕ) (τ : ℕ) :
    discreteQueueLength A D τ = (discreteQueueSet A D τ).card := rfl

@[simp, grind =] lemma discreteQueueLength_zero (A D : ℕ → ℕ) :
    discreteQueueLength A D 0 = 0 := by simp [discreteQueueLength_def]

lemma discreteQueueLength_of_not_tendsto (hA : ¬ Tendsto A atTop atTop) (D : ℕ → ℕ) (τ : ℕ) :
    discreteQueueLength A D τ = 0 := by simp [discreteQueueLength_def, discreteQueueSet_def, hA]

/-- Indicator `tsum` bridge $(L_{A, D}(\tau) : \mathbb{R}) = \sum_{k = 0}^\infty
\mathbf{1}_{\{A_k < \tau \le D_k\}}$ when $A_k \to \infty$. -/
theorem natCast_discreteQueueLength_eq_tsum_ite (hA : Tendsto A atTop atTop) (D : ℕ → ℕ) (τ : ℕ) :
    (discreteQueueLength A D τ : ℝ) = ∑' k : ℕ, if A k < τ ∧ τ ≤ D k then (1 : ℝ) else 0 := by
  rw [tsum_eq_sum (s := discreteQueueSet A D τ)]
  · rw [discreteQueueLength_def, Finset.sum_congr rfl fun k hk ↦
      ite_eq_left ((mem_discreteQueueSet_iff hA).mp hk)]; simp
  · exact fun k hk ↦ ite_eq_right ((mem_discreteQueueSet_iff hA).not.mp hk)

/-- Left-closed queue set $\{k \in \mathbb{N} : A_k \le \tau < D_k\}$ when $A_k \to \infty$. -/
noncomputable def discreteLeftQueueSet (A D : ℕ → ℕ) (τ : ℕ) : Finset ℕ :=
  {k ∈ discreteEventSet A τ | A k ≤ τ ∧ τ < D k}

lemma discreteLeftQueueSet_def (A D : ℕ → ℕ) (τ : ℕ) :
    discreteLeftQueueSet A D τ = {k ∈ discreteEventSet A τ | A k ≤ τ ∧ τ < D k} := rfl

@[simp, grind =] lemma mem_discreteLeftQueueSet_iff (hA : Tendsto A atTop atTop) {τ k : ℕ} :
    k ∈ discreteLeftQueueSet A D τ ↔ A k ≤ τ ∧ τ < D k := by
  rw [discreteLeftQueueSet_def, Finset.mem_filter, mem_discreteEventSet_iff hA]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Left-closed queue length $L^{\mathrm{left}}_{A, D}(\tau) = \#\{k : A_k \le \tau < D_k\}$. -/
noncomputable def discreteLeftQueueLength (A D : ℕ → ℕ) (τ : ℕ) : ℕ :=
  (discreteLeftQueueSet A D τ).card

lemma discreteLeftQueueLength_def (A D : ℕ → ℕ) (τ : ℕ) :
    discreteLeftQueueLength A D τ = (discreteLeftQueueSet A D τ).card := rfl

/-- Sample-path sojourn time $W_{A, D}(k) = D_k - A_k$ of customer $k$. -/
def discreteSojournTime (A D : ℕ → ℕ) (k : ℕ) : ℕ := D k - A k

lemma discreteSojournTime_def (A D : ℕ → ℕ) (k : ℕ) : discreteSojournTime A D k = D k - A k := rfl

@[simp, grind =] lemma discreteSojournTime_apply (A D : ℕ → ℕ) (k : ℕ) :
    discreteSojournTime A D k = D k - A k := rfl

/-- Real-cast difference formula for `ProbabilityTheory.discreteSojournTime` when $A_k \le D_k$. -/
theorem natCast_discreteSojournTime_eq_sub {k : ℕ} (hk : A k ≤ D k) :
    (discreteSojournTime A D k : ℝ) = (D k : ℝ) - (A k : ℝ) := by
  rw [discreteSojournTime_def, Nat.cast_sub hk]

/-- When $A_k \le D_k$, the sojourn time $W_{A, D}(k)$ equals `#(Finset.Ioc (A k) (D k))`. -/
theorem discreteSojournTime_eq_card_Ioc {k : ℕ} (hk : A k ≤ D k) :
    #(Finset.Ioc (A k) (D k)) = discreteSojournTime A D k := by
  have hcard := congrArg Finset.card (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (A k)) hk)
  rw [Finset.card_union_of_disjoint (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Nat.card_Ioc 0 (A k),
    Nat.card_Ioc 0 (D k)] at hcard; rw [discreteSojournTime_def]; omega

/-- Indicator `tsum` bridge $(W_{A, D}(k) : \mathbb{R}) = \sum_{\tau = 0}^\infty
\mathbf{1}_{\{A_k < \tau \le D_k\}}$ when $A_k \le D_k$. -/
theorem natCast_discreteSojournTime_eq_tsum_ite {k : ℕ} (hk : A k ≤ D k) :
    (discreteSojournTime A D k : ℝ) = ∑' τ : ℕ, if A k < τ ∧ τ ≤ D k then (1 : ℝ) else 0 := by
  rw [← discreteSojournTime_eq_card_Ioc hk, tsum_eq_sum (s := Finset.Ioc (A k) (D k))]
  · rw [Finset.sum_congr rfl fun τ hτ ↦ ite_eq_left (Finset.mem_Ioc.mp hτ)]; simp
  · exact fun τ hτ ↦ ite_eq_right (Finset.mem_Ioc.not.mp hτ)
end SamplePathQueue

section RateDuality
variable {A : ℕ → ℕ}

private lemma tendsto_succ_div_natCast :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine hadd.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp

private lemma tendsto_natCast_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hinv := tendsto_succ_div_natCast.inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with _ _; rw [inv_div]

private lemma tendsto_pred_div_natCast :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hn, Nat.cast_one]; field_simp

private lemma tendsto_div_succ_iff_div_nhds {g : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun k : ℕ ↦ g k / ((k : ℝ) + 1)) atTop (𝓝 L) ↔
      Tendsto (fun k : ℕ ↦ g k / (k : ℝ)) atTop (𝓝 L) := by
  constructor <;> intro h
  · have hmul := tendsto_succ_div_natCast.mul h; rw [one_mul] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · have hmul := tendsto_natCast_div_succ.mul h; rw [one_mul] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma tendsto_div_succ_iff_div_atTop {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    Tendsto (fun k : ℕ ↦ g k / ((k : ℝ) + 1)) atTop atTop ↔
      Tendsto (fun k : ℕ ↦ g k / (k : ℝ)) atTop atTop := by
  constructor <;> intro h
  · refine tendsto_atTop_mono' atTop ?_ h; filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact div_le_div_of_nonneg_left (hg k) (Nat.cast_pos.mpr hk) (by linarith)
  · refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (r := (1 / 2 : ℝ)) (by positivity) h)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    calc (1 / 2 : ℝ) * (g k / (k : ℝ)) = g k / (2 * (k : ℝ)) := by ring
      _ ≤ g k / ((k : ℝ) + 1) := div_le_div_of_nonneg_left (hg k) (by positivity) (by linarith)

private lemma eventually_horizon_ratio_bounds (hmono : Monotone A) (hA : Tendsto A atTop atTop) :
    ∀ᶠ τ : ℕ in atTop, 1 ≤ τ ∧ 1 ≤ discreteEventCount A τ ∧
      (A (discreteEventCount A τ - 1) : ℝ) / (((discreteEventCount A τ - 1 : ℕ) : ℝ) + 1) ≤
        (τ : ℝ) / (discreteEventCount A τ : ℝ) ∧
      (τ : ℝ) / (discreteEventCount A τ : ℝ) ≤
        (((discreteEventCount A τ : ℝ) + 1) / (discreteEventCount A τ : ℝ)) *
          ((A (discreteEventCount A τ) : ℝ) / ((discreteEventCount A τ : ℝ) + 1)) := by
  filter_upwards [eventually_ge_atTop (max 1 (A 0))] with τ hτ
  have hn_pos := (succ_le_discreteEventCount_iff hmono hA (n := 0)).mpr
    ((le_max_right 1 (A 0)).trans hτ)
  have hn_cast_pos : (0 : ℝ) < (discreteEventCount A τ : ℝ) := Nat.cast_pos.mpr hn_pos
  refine ⟨(le_max_left 1 (A 0)).trans hτ, hn_pos, ?_, ?_⟩
  · rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (arrival_pred_le_of_pos hmono hA hn_pos)) hn_cast_pos.le
  · have hne1 : (discreteEventCount A τ : ℝ) + 1 ≠ 0 := by positivity
    have hn_ne : (discreteEventCount A τ : ℝ) ≠ 0 := hn_cast_pos.ne'
    rw [show (((discreteEventCount A τ : ℝ) + 1) / (discreteEventCount A τ : ℝ)) *
        ((A (discreteEventCount A τ) : ℝ) / ((discreteEventCount A τ : ℝ) + 1)) =
        (A (discreteEventCount A τ) : ℝ) / (discreteEventCount A τ : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (lt_arrival_discreteEventCount hmono hA τ).le) hn_cast_pos.le

private lemma eventually_arrival_ratio_bounds (hmono : Monotone A) (hA : Tendsto A atTop atTop) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ A k ∧
      (((A k - 1 : ℕ) : ℝ) / (A k : ℝ)) *
          ((discreteEventCount A (A k - 1) : ℝ) / ((A k - 1 : ℕ) : ℝ)) ≤
        ((k : ℝ) + 1) / (A k : ℝ) ∧
      ((k : ℝ) + 1) / (A k : ℝ) ≤ (discreteEventCount A (A k) : ℝ) / (A k : ℝ) := by
  filter_upwards [Filter.tendsto_atTop.mp hA 2] with k hk
  have hk1 : 1 ≤ A k := by omega
  obtain ⟨hpred, hsucc⟩ := discreteEventCount_pred_le_and_lt hmono hA hk1
  have hA_pos : (0 : ℝ) < (A k : ℝ) := Nat.cast_pos.mpr hk1
  have hAm1_ne : ((A k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_ne : (A k : ℝ) ≠ 0 := hA_pos.ne'
  refine ⟨hk, ?_, div_le_div_of_nonneg_right (by exact_mod_cast hsucc) hA_pos.le⟩
  rw [show (((A k - 1 : ℕ) : ℝ) / (A k : ℝ)) *
      ((discreteEventCount A (A k - 1) : ℝ) / ((A k - 1 : ℕ) : ℝ)) =
      (discreteEventCount A (A k - 1) : ℝ) / (A k : ℝ) by field_simp]
  have hk_cast : (discreteEventCount A (A k - 1) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hpred
  exact div_le_div_of_nonneg_right (by linarith) hA_pos.le

private lemma tendsto_sub_one_atTop_of_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ f n - 1) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [Filter.tendsto_atTop.mp hf (M + 1)] with _ _; omega

/-- Discrete-time sample-path rate duality for $r > 0$: $N_A(\tau) / \tau \to r \iff
A_k / (k + 1) \to r^{-1}$. -/
theorem tendsto_discreteEventCount_div_iff_div_succ (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop (𝓝 r⁻¹) := by
  have hn_top := tendsto_discreteEventCount_atTop hA
  have hevA := eventually_arrival_ratio_bounds hmono hA
  have hevτ := eventually_horizon_ratio_bounds hmono hA
  constructor
  · intro hcount
    have hlow_lim : Tendsto (fun k : ℕ ↦ (((A k - 1 : ℕ) : ℝ) / (A k : ℝ)) *
        ((discreteEventCount A (A k - 1) : ℝ) / ((A k - 1 : ℕ) : ℝ))) atTop (𝓝 r) := by
      simpa using (tendsto_pred_div_natCast.comp hA).mul
        (hcount.comp (tendsto_sub_one_atTop_of_atTop hA))
    have hinv_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim (hcount.comp hA)
      (hevA.mono fun _ hk ↦ hk.2.1) (hevA.mono fun _ hk ↦ hk.2.2)
    refine (hinv_lim.inv₀ hr.ne').congr' ?_; filter_upwards [hevA] with _ _; rw [inv_div]
  · intro harr
    have hhigh_lim : Tendsto (fun τ : ℕ ↦
        (((discreteEventCount A τ : ℝ) + 1) / (discreteEventCount A τ : ℝ)) *
          ((A (discreteEventCount A τ) : ℝ) / ((discreteEventCount A τ : ℝ) + 1)))
        atTop (𝓝 r⁻¹) := by
      simpa using (tendsto_succ_div_natCast.comp hn_top).mul (harr.comp hn_top)
    have htau_div := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (harr.comp (tendsto_sub_one_atTop_of_atTop hn_top)) hhigh_lim
      (hevτ.mono fun _ hτ ↦ hτ.2.2.1) (hevτ.mono fun _ hτ ↦ hτ.2.2.2)
    have hinv := htau_div.inv₀ (inv_ne_zero hr.ne'); rw [inv_inv] at hinv
    refine hinv.congr' ?_; filter_upwards [hevτ] with _ _; rw [inv_div]

/-- Discrete-time sample-path rate duality in $A_k / k$ normalization for $r > 0$. -/
theorem tendsto_discreteEventCount_div_iff_div (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop (𝓝 r⁻¹) :=
  (tendsto_discreteEventCount_div_iff_div_succ hmono hA hr).trans tendsto_div_succ_iff_div_nhds

/-- Boundary sample-path rate duality at $\lambda = 0$: $N_A(\tau) / \tau \to 0 \iff
A_k / (k + 1) \to \infty$. -/
theorem tendsto_discreteEventCount_div_zero_iff (hmono : Monotone A) (hA : Tendsto A atTop atTop) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop atTop := by
  have hn_top := tendsto_discreteEventCount_atTop hA
  have hevA := eventually_arrival_ratio_bounds hmono hA
  have hevτ := eventually_horizon_ratio_bounds hmono hA
  constructor
  · intro hcount
    have hzero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (A k : ℝ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcount.comp hA)
        (hevA.mono fun _ _ ↦ by positivity) (hevA.mono fun _ hk ↦ hk.2.2)
    have hgt : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (A k : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero ?_
      filter_upwards [hevA] with k hk; exact div_pos (by positivity) (Nat.cast_pos.mpr (by omega))
    refine (tendsto_inv_nhdsGT_zero.comp hgt).congr' ?_; filter_upwards [hevA] with _ _
    simp [inv_div]
  · intro harr
    have htau_top : Tendsto (fun τ : ℕ ↦ (τ : ℝ) / (discreteEventCount A τ : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop (hevτ.mono fun _ hτ ↦ hτ.2.2.1)
        (harr.comp (tendsto_sub_one_atTop_of_atTop hn_top))
    refine (tendsto_inv_atTop_zero.comp htau_top).congr' ?_; filter_upwards [hevτ] with _ _
    simp [inv_div]

/-- Boundary sample-path rate duality at $\lambda = 0$ in $A_k / k$ normalization. -/
theorem tendsto_discreteEventCount_div_zero_iff_div (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop atTop :=
  (tendsto_discreteEventCount_div_zero_iff hmono hA).trans
    (tendsto_div_succ_iff_div_atTop fun k ↦ Nat.cast_nonneg (A k))

/-- Boundary sample-path rate duality at $\lambda = \infty$: $N_A(\tau) / \tau \to \infty \iff
A_k / (k + 1) \to 0$. -/
theorem tendsto_discreteEventCount_div_atTop_iff (hmono : Monotone A) (hA : Tendsto A atTop atTop) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop atTop ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop (𝓝 0) := by
  have hn_top := tendsto_discreteEventCount_atTop hA
  have hevA := eventually_arrival_ratio_bounds hmono hA
  have hevτ := eventually_horizon_ratio_bounds hmono hA
  constructor
  · intro hcount
    have hpred_top := Tendsto.const_mul_atTop (r := (1 / 2 : ℝ)) (by positivity)
      (hcount.comp (tendsto_sub_one_atTop_of_atTop hA))
    have hratio_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (A k : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hpred_top; filter_upwards [hevA] with k hk
      have h2 : (2 : ℝ) ≤ (A k : ℝ) := Nat.ofNat_le_cast.mpr hk.1
      have hhalf_le : (1 / 2 : ℝ) ≤ ((A k - 1 : ℕ) : ℝ) / (A k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ A k), Nat.cast_one, le_div_iff₀ (by linarith)]; linarith
      exact (mul_le_mul_of_nonneg_right hhalf_le
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans hk.2.1
    refine (tendsto_inv_atTop_zero.comp hratio_top).congr' ?_; filter_upwards [hevA] with _ _
    simp [inv_div]
  · intro harr
    have hhigh_zero : Tendsto (fun τ : ℕ ↦
        (((discreteEventCount A τ : ℝ) + 1) / (discreteEventCount A τ : ℝ)) *
          ((A (discreteEventCount A τ) : ℝ) / ((discreteEventCount A τ : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_succ_div_natCast.comp hn_top).mul (harr.comp hn_top)
    have htau_zero : Tendsto (fun τ : ℕ ↦ (τ : ℝ) / (discreteEventCount A τ : ℝ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh_zero
        (hevτ.mono fun _ _ ↦ by positivity) (hevτ.mono fun _ hτ ↦ hτ.2.2.2)
    have htau_gt : Tendsto (fun τ : ℕ ↦ (τ : ℝ) / (discreteEventCount A τ : ℝ))
        atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htau_zero ?_
      filter_upwards [hevτ] with _ hτ
      exact div_pos (Nat.cast_pos.mpr hτ.1) (Nat.cast_pos.mpr hτ.2.1)
    refine (tendsto_inv_nhdsGT_zero.comp htau_gt).congr' ?_; filter_upwards [hevτ] with _ _
    simp [inv_div]

/-- Boundary sample-path rate duality at $\lambda = \infty$ in $A_k / k$ normalization. -/
theorem tendsto_discreteEventCount_div_atTop_iff_div (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop atTop ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop (𝓝 0) :=
  (tendsto_discreteEventCount_div_atTop_iff hmono hA).trans tendsto_div_succ_iff_div_nhds
end RateDuality

section ConservationAndSandwich
variable {A D : ℕ → ℕ}

/-- Whenever $A_k \le D_k$ for all $k$ and $A_k \to \infty$, we also have $D_k \to \infty$. -/
theorem tendsto_departure_atTop (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) :
    Tendsto D atTop atTop := tendsto_atTop_mono hAD hA

/-- Cumulative departures never exceed cumulative arrivals: $N_D(\tau) \le N_A(\tau)$. -/
theorem discreteEventCount_departure_le (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k)
    (τ : ℕ) : discreteEventCount D τ ≤ discreteEventCount A τ :=
  Finset.card_le_card fun k hk ↦ (mem_discreteEventSet_iff hA).mpr
    ((hAD k).trans ((mem_discreteEventSet_iff (tendsto_departure_atTop hA hAD)).mp hk))

@[grind =] lemma discreteLeftQueueSet_eq_succ (A D : ℕ → ℕ) (τ : ℕ) :
    discreteLeftQueueSet A D τ = discreteQueueSet A D (τ + 1) := by
  by_cases hA : Tendsto A atTop atTop
  · ext k; rw [mem_discreteLeftQueueSet_iff hA, mem_discreteQueueSet_iff hA]; omega
  · simp [discreteLeftQueueSet_def, discreteQueueSet_def, hA]

/-- Exact one-slot shift identity $L^{\mathrm{left}}_{A, D}(\tau) = L_{A, D}(\tau + 1)$. -/
@[simp, grind =] theorem discreteLeftQueueLength_eq_succ (A D : ℕ → ℕ) (τ : ℕ) :
    discreteLeftQueueLength A D τ = discreteQueueLength A D (τ + 1) := by
  rw [discreteLeftQueueLength_def, discreteQueueLength_def, discreteLeftQueueSet_eq_succ]

/-- Left-closed queue-length conservation $L^{\mathrm{left}}_{A, D}(\tau) = N_A(\tau) - N_D(\tau)$.
-/
theorem discreteLeftQueueLength_eq_sub (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k)
    (τ : ℕ) : discreteLeftQueueLength A D τ = discreteEventCount A τ - discreteEventCount D τ := by
  have hD := tendsto_departure_atTop hA hAD
  have hunion : discreteEventSet D τ ∪ discreteLeftQueueSet A D τ = discreteEventSet A τ := by
    ext k; rw [Finset.mem_union, mem_discreteEventSet_iff hD, mem_discreteLeftQueueSet_iff hA,
      mem_discreteEventSet_iff hA]
    exact ⟨fun h ↦ h.elim (fun hk ↦ (hAD k).trans hk) And.left,
      fun hk ↦ if hd : D k ≤ τ then Or.inl hd else Or.inr ⟨hk, Nat.lt_of_not_le hd⟩⟩
  have hdisj : Disjoint (discreteEventSet D τ) (discreteLeftQueueSet A D τ) := by
    rw [Finset.disjoint_left]; intro k hkD hkL
    have h1 := (mem_discreteEventSet_iff hD).mp hkD
    have h2 := (mem_discreteLeftQueueSet_iff hA).mp hkL; omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← discreteEventCount_def, ← discreteLeftQueueLength_def,
    ← discreteEventCount_def] at hcard; omega

/-- Shifted right-closed conservation $L_{A, D}(\tau + 1) = N_A(\tau) - N_D(\tau)$. -/
theorem discreteQueueLength_succ_eq_sub (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k)
    (τ : ℕ) : discreteQueueLength A D (τ + 1) =
      discreteEventCount A τ - discreteEventCount D τ := by
  rw [← discreteLeftQueueLength_eq_succ, discreteLeftQueueLength_eq_sub hA hAD]

/-- Predecessor right-closed conservation $L_{A, D}(\tau) = N_A(\tau - 1) - N_D(\tau - 1)$ for
$\tau \ge 1$. -/
theorem discreteQueueLength_eq_sub_pred (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    discreteQueueLength A D τ = discreteEventCount A (τ - 1) - discreteEventCount D (τ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hτ
  simpa using discreteQueueLength_succ_eq_sub hA hAD m

/-- Cumulative sum identity $\sum_{j = 0}^{\tau - 1} L^{\mathrm{left}}_{A, D}(j) =
\sum_{j = 1}^\tau L_{A, D}(j)$. -/
theorem sum_range_discreteLeftQueueLength_eq_sum_Icc (A D : ℕ → ℕ) (τ : ℕ) :
    ∑ j ∈ Finset.range τ, discreteLeftQueueLength A D j =
      ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j := by
  induction τ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, discreteLeftQueueLength_eq_succ,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

private lemma sum_Icc_discreteQueueLength_eq_sum_arrival (hA : Tendsto A atTop atTop) (τ : ℕ) :
    ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j =
      ∑ k ∈ discreteEventSet A τ, ∑ j ∈ Finset.Icc 1 τ, (if A k < j ∧ j ≤ D k then 1 else 0) := by
  have hj_eq : ∀ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j =
      ∑ k ∈ discreteEventSet A τ, (if A k < j ∧ j ≤ D k then 1 else 0) := fun j hj ↦ by
    have hfilter : discreteQueueSet A D j = {k ∈ discreteEventSet A τ | A k < j ∧ j ≤ D k} := by
      ext k; rw [mem_discreteQueueSet_iff hA, Finset.mem_filter, mem_discreteEventSet_iff hA]
      exact ⟨fun h ↦ ⟨h.1.le.trans (Finset.mem_Icc.mp hj).2, h⟩, fun h ↦ h.2⟩
    rw [discreteQueueLength_def, hfilter, Finset.card_filter]
  rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]

private lemma sum_Icc_ite_mem_interval (a d τ : ℕ) (had : a ≤ d) (haτ : a ≤ τ) :
    (∑ j ∈ Finset.Icc 1 τ, if a < j ∧ j ≤ d then 1 else 0) = min τ d - a := by
  have hfilter : {j ∈ Finset.Icc 1 τ | a < j ∧ j ≤ d} = Finset.Ioc a (min τ d) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.le_min]; omega
  have hcard := congrArg Finset.card (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (le_min haτ had))
  rw [Finset.card_union_of_disjoint (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Nat.card_Ioc 0 a,
    Nat.card_Ioc 0 (min τ d)] at hcard
  have hle : a ≤ min τ d := le_min haτ had
  rw [← Finset.card_filter, hfilter]; omega

/-- Exact finite-horizon arrival decomposition of cumulative queue length and remaining service. -/
theorem sum_discreteQueueLength_add_rem_eq_sum_arrival (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    (∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j) +
        ∑ k ∈ discreteLeftQueueSet A D τ, (D k - τ) =
      ∑ k ∈ discreteEventSet A τ, discreteSojournTime A D k := by
  rw [sum_Icc_discreteQueueLength_eq_sum_arrival hA τ, discreteLeftQueueSet_def,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := (mem_discreteEventSet_iff hA).mp hk
  rw [sum_Icc_ite_mem_interval (A k) (D k) τ (hAD k) hk_le, discreteSojournTime_def]
  by_cases hlt : τ < D k
  · rw [ite_eq_left ⟨hk_le, hlt⟩, min_eq_left hlt.le]; have hADk := hAD k; omega
  · rw [ite_eq_right (fun h ↦ hlt h.2), min_eq_right (Nat.le_of_not_lt hlt), add_zero]

/-- Real-cast exact finite-horizon arrival decomposition of cumulative queue length. -/
theorem natCast_sum_discreteQueueLength_add_rem_eq_sum_arrival (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    (∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ)) +
        ∑ k ∈ discreteLeftQueueSet A D τ, ((D k : ℝ) - (τ : ℝ)) =
      ∑ k ∈ discreteEventSet A τ, (discreteSojournTime A D k : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ))
    (sum_discreteQueueLength_add_rem_eq_sum_arrival hA hAD τ)
  push_cast at hnat
  rwa [Finset.sum_congr rfl fun k hk ↦ Nat.cast_sub ((mem_discreteLeftQueueSet_iff hA).mp hk).2.le]
    at hnat

/-- Exact finite-horizon departure decomposition into completed and elapsed sojourn times. -/
theorem sum_discreteQueueLength_eq_sum_departure_add_elapsed (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j =
      (∑ k ∈ discreteEventSet D τ, discreteSojournTime A D k) +
        ∑ k ∈ {m ∈ discreteEventSet A τ | A m < τ ∧ τ < D m}, (τ - A k) := by
  have hD := tendsto_departure_atTop hA hAD
  have hdep_filter : discreteEventSet D τ = {m ∈ discreteEventSet A τ | D m ≤ τ} := by
    ext k; rw [mem_discreteEventSet_iff hD, Finset.mem_filter, mem_discreteEventSet_iff hA]
    exact ⟨fun hk ↦ ⟨(hAD k).trans hk, hk⟩, fun hk ↦ hk.2⟩
  rw [sum_Icc_discreteQueueLength_eq_sum_arrival hA τ, hdep_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := (mem_discreteEventSet_iff hA).mp hk
  rw [sum_Icc_ite_mem_interval (A k) (D k) τ (hAD k) hk_le, discreteSojournTime_def]
  by_cases hd : D k ≤ τ
  · rw [ite_eq_left hd, ite_eq_right (fun h ↦ absurd h.2 (not_lt.mpr hd)), min_eq_right hd,
      add_zero]
  · have hltD := Nat.lt_of_not_le hd
    rw [ite_eq_right hd, min_eq_left hltD.le, zero_add]
    by_cases ha : A k < τ
    · rw [ite_eq_left ⟨ha, hltD⟩]
    · rw [ite_eq_right (fun h ↦ ha h.1), le_antisymm hk_le (Nat.le_of_not_lt ha), Nat.sub_self]

/-- Real-cast exact finite-horizon departure decomposition of cumulative queue length. -/
theorem natCast_sum_discreteQueueLength_eq_sum_departure_add_elapsed (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) =
      (∑ k ∈ discreteEventSet D τ, (discreteSojournTime A D k : ℝ)) +
        ∑ k ∈ {m ∈ discreteEventSet A τ | A m < τ ∧ τ < D m}, ((τ : ℝ) - (A k : ℝ)) := by
  have hnat := congrArg (Nat.cast (R := ℝ))
    (sum_discreteQueueLength_eq_sum_departure_add_elapsed hA hAD τ)
  push_cast at hnat
  rwa [Finset.sum_congr rfl fun _ hk ↦ Nat.cast_sub (Finset.mem_filter.mp hk).2.1.le] at hnat

/-- Finite-horizon departure lower bound $\sum_{D_k \le \tau} W_{A, D}(k) \le
\sum_{j = 1}^\tau L_{A, D}(j)$. -/
theorem sum_departure_le_sum_discreteQueueLength (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ k ∈ discreteEventSet D τ, discreteSojournTime A D k ≤
      ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j := by
  rw [sum_discreteQueueLength_eq_sum_departure_add_elapsed hA hAD τ]; exact Nat.le_add_right _ _

/-- Finite-horizon arrival upper bound $\sum_{j = 1}^\tau L_{A, D}(j) \le
\sum_{A_k \le \tau} W_{A, D}(k)$. -/
theorem sum_discreteQueueLength_le_sum_arrival (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j ≤
      ∑ k ∈ discreteEventSet A τ, discreteSojournTime A D k := by
  rw [← sum_discreteQueueLength_add_rem_eq_sum_arrival hA hAD τ]; exact Nat.le_add_right _ _

/-- Real-cast finite-horizon departure lower bound on cumulative queue length. -/
theorem natCast_sum_departure_le_sum_discreteQueueLength (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ k ∈ discreteEventSet D τ, (discreteSojournTime A D k : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) := by
  exact_mod_cast sum_departure_le_sum_discreteQueueLength hA hAD τ

/-- Real-cast finite-horizon arrival upper bound on cumulative queue length. -/
theorem natCast_sum_discreteQueueLength_le_sum_arrival (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) ≤
      ∑ k ∈ discreteEventSet A τ, (discreteSojournTime A D k : ℝ) := by
  exact_mod_cast sum_discreteQueueLength_le_sum_arrival hA hAD τ
end ConservationAndSandwich

section CostProcessesAndLittleLaw
variable {A D : ℕ → ℕ} {W : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {r G : ℝ}

/-- Instantaneous system cost rate $H_f(\tau) = \sum_{k = 0}^\infty f_k(\tau)$. -/
noncomputable def discreteSystemCostRate (f : ℕ → ℕ → ℝ) (τ : ℕ) : ℝ := ∑' k : ℕ, f k τ

lemma discreteSystemCostRate_def (f : ℕ → ℕ → ℝ) (τ : ℕ) :
    discreteSystemCostRate f τ = ∑' k : ℕ, f k τ := rfl

@[simp, grind =] lemma discreteSystemCostRate_zero_kernel (τ : ℕ) :
    discreteSystemCostRate 0 τ = 0 := by simp [discreteSystemCostRate_def]

/-- Nonnegativity of `ProbabilityTheory.discreteSystemCostRate` for nonnegative kernels. -/
theorem discreteSystemCostRate_nonneg (hf : ∀ k τ, 0 ≤ f k τ) (τ : ℕ) :
    0 ≤ discreteSystemCostRate f τ := tsum_nonneg fun k ↦ hf k τ

/-- Cumulative per-customer cost $G_f(k) = \sum_{j = 0}^\infty f_k(j)$. -/
noncomputable def discreteCustomerCost (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∑' j : ℕ, f k j

lemma discreteCustomerCost_def (f : ℕ → ℕ → ℝ) (k : ℕ) :
    discreteCustomerCost f k = ∑' j : ℕ, f k j := rfl

@[simp, grind =] lemma discreteCustomerCost_zero_kernel (k : ℕ) :
    discreteCustomerCost 0 k = 0 := by simp [discreteCustomerCost_def]

/-- Nonnegativity of `ProbabilityTheory.discreteCustomerCost` for nonnegative kernels. -/
theorem discreteCustomerCost_nonneg (hf : ∀ k τ, 0 ≤ f k τ) (k : ℕ) :
    0 ≤ discreteCustomerCost f k := tsum_nonneg fun j ↦ hf k j

/-- Finite-window support condition: $f_k(\tau) = 0$ outside $A_k < \tau \le A_k + W_k$ and
$W_k / A_k \to 0$. -/
def HasFiniteCostWindow (A : ℕ → ℕ) (W : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0) ∧
    Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 0)

@[simp, grind =] lemma hasFiniteCostWindow_iff :
    HasFiniteCostWindow A W f ↔
      (∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0) ∧
        Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- At horizon $\tau = 0$, any kernel supported on $(A_k, A_k + W_k]$ satisfies $H_f(0) = 0$. -/
theorem discreteSystemCostRate_zero_of_supp
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0) :
    discreteSystemCostRate f 0 = 0 := by
  have hz : ∀ k : ℕ, f k 0 = 0 := fun k ↦ hf_supp k 0 fun h ↦ by
    have hlt : (A k : ℝ) < 0 := by simpa using h.1
    linarith [Nat.cast_nonneg (α := ℝ) (A k)]
  simp [discreteSystemCostRate_def, hz]

private lemma discreteCustomerCost_eq_sum_Ioc (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (k : ℕ) : discreteCustomerCost f k = ∑ j ∈ Finset.Ioc (A k) (A k + ⌊W k⌋₊), f k j := by
  rw [discreteCustomerCost_def, tsum_eq_sum (s := Finset.Ioc (A k) (A k + ⌊W k⌋₊))]
  refine fun j hj ↦ hf_supp k j fun h ↦ hj ?_
  have hlt : A k < j := by exact_mod_cast h.1
  have hsub_le : ((j - A k : ℕ) : ℝ) ≤ W k := by rw [Nat.cast_sub hlt.le]; linarith [h.2]
  have hfloor := (Nat.le_floor_iff (hW_nonneg k)).mpr hsub_le
  exact Finset.mem_Ioc.mpr ⟨hlt, by omega⟩

private lemma sum_Icc_discreteSystemCostRate_eq_sum_arrival (hA : Tendsto A atTop atTop)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (τ : ℕ) : ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j =
      ∑ k ∈ discreteEventSet A τ, ∑ j ∈ Finset.Icc 1 τ, f k j := by
  have hj_eq : ∀ j ∈ Finset.Icc 1 τ,
      discreteSystemCostRate f j = ∑ k ∈ discreteEventSet A τ, f k j := fun j hj ↦ by
    rw [discreteSystemCostRate_def, tsum_eq_sum (s := discreteEventSet A τ)]
    intro k hk; have hj_le := (Finset.mem_Icc.mp hj).2
    exact hf_supp k j fun h ↦ ((mem_discreteEventSet_iff hA).not.mp hk)
      ((le_of_lt (by exact_mod_cast h.1)).trans hj_le)
  rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]

/-- Equality $\sum_{j = 0}^\tau H_f(j) = \sum_{j = 1}^\tau H_f(j)$ under window support. -/
theorem sum_range_succ_discreteSystemCostRate_eq_sum_Icc
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (τ : ℕ) : ∑ j ∈ Finset.range (τ + 1), discreteSystemCostRate f j =
      ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j := by
  induction τ with
  | zero => simp [discreteSystemCostRate_zero_of_supp hf_supp]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Completed-window lower bound $\sum_{A_k + W_k \le \tau} G_f(k) \le \sum_{j = 1}^\tau H_f(j)$. -/
theorem sum_discreteCustomerCost_completed_le_sum_discreteSystemCostRate
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (τ : ℕ) : ∑ k ∈ {m ∈ discreteEventSet A τ | (A m : ℝ) + W m ≤ (τ : ℝ)},
      discreteCustomerCost f k ≤ ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j := by
  rw [sum_Icc_discreteSystemCostRate_eq_sum_arrival hA hf_supp τ]
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun m ↦ (A m : ℝ) + W m ≤ (τ : ℝ)) (discreteEventSet A τ))
      fun k _ _ ↦ Finset.sum_nonneg fun j _ ↦ hf_nonneg k j)
  have hk_win := (Finset.mem_filter.mp hk).2
  rw [discreteCustomerCost_eq_sum_Ioc hW_nonneg hf_supp k]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hf_nonneg k j)
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
  have hj_le : (j : ℝ) ≤ (A k : ℝ) + (⌊W k⌋₊ : ℝ) := by exact_mod_cast hj2
  have hj_cast : (j : ℝ) ≤ (τ : ℝ) := by linarith [Nat.floor_le (hW_nonneg k)]
  exact Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hj_cast⟩

/-- Arrival upper bound $\sum_{j = 1}^\tau H_f(j) \le \sum_{A_k \le \tau} G_f(k)$. -/
theorem sum_discreteSystemCostRate_le_sum_discreteCustomerCost_arrived
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (τ : ℕ) : ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j ≤
      ∑ k ∈ discreteEventSet A τ, discreteCustomerCost f k := by
  rw [sum_Icc_discreteSystemCostRate_eq_sum_arrival hA hf_supp τ]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [discreteCustomerCost_eq_sum_Ioc hW_nonneg hf_supp k]
  have hfilter_eq : ∑ j ∈ Finset.Icc 1 τ, f k j =
      ∑ j ∈ {m ∈ Finset.Icc 1 τ | m ∈ Finset.Ioc (A k) (A k + ⌊W k⌋₊)}, f k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ hf_supp k j fun h ↦ hnot ?_
    have hlt : A k < j := by exact_mod_cast h.1
    have hsub_le : ((j - A k : ℕ) : ℝ) ≤ W k := by rw [Nat.cast_sub hlt.le]; linarith [h.2]
    have hfloor := (Nat.le_floor_iff (hW_nonneg k)).mpr hsub_le
    exact Finset.mem_filter.mpr ⟨hj, Finset.mem_Ioc.mpr ⟨hlt, by omega⟩⟩
  rw [hfilter_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
    fun j _ _ ↦ hf_nonneg k j

private lemma tendsto_sum_arrival_div {g : ℕ → ℝ} (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, g k) / n) atTop (𝓝 G)) :
    Tendsto (fun τ : ℕ ↦ (∑ k ∈ discreteEventSet A τ, g k) / (τ : ℝ)) atTop (𝓝 (r * G)) := by
  refine (hlam.mul (hG.comp (tendsto_discreteEventCount_atTop hA))).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (A 0))] with τ hτ
  have hn_pos := (succ_le_discreteEventCount_iff hmono hA (n := 0)).mpr
    ((le_max_right 1 (A 0)).trans hτ)
  have hn_ne : (discreteEventCount A τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, discreteEventSet_eq_range hmono hA τ]; field_simp

private lemma tendsto_floor_div_const_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℕ ↦ ⌊(τ : ℝ) / c⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.atTop_div_const hc)
    (M : ℝ)] with _ hτ using Nat.le_floor hτ

private lemma tendsto_floor_div_const_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℕ ↦ (⌊(τ : ℝ) / c⌋₊ : ℝ) / (τ : ℝ)) atTop (𝓝 c⁻¹) := by
  have hinv_tau : Tendsto (fun τ : ℕ ↦ (1 : ℝ) / (τ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun τ : ℕ ↦ c⁻¹ - 1 / (τ : ℝ)) atTop (𝓝 c⁻¹) := by
    simpa using tendsto_const_nhds.sub hinv_tau
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
    have hdiv := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor ((τ : ℝ) / c)).le hτ_pos.le
    rwa [show ((τ : ℝ) / c - 1) / (τ : ℝ) = c⁻¹ - 1 / (τ : ℝ) by field_simp [hτ_pos.ne']] at hdiv
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
    have hdiv := div_le_div_of_nonneg_right (Nat.floor_le (a := (τ : ℝ) / c) (by positivity))
      hτ_pos.le
    rwa [show ((τ : ℝ) / c) / (τ : ℝ) = c⁻¹ by field_simp [hτ_pos.ne']] at hdiv

/-- Discrete-time sample-path $H = \lambda G$: $\frac{1}{\tau} \sum_{j = 1}^\tau H_f(j) \to r G$. -/
theorem tendsto_discreteSystemCostRate_cesaro (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G))
    (hwin : r = 0 ∨ Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
      atTop (𝓝 (r * G)) := by
  have hU_lim := tendsto_sum_arrival_div hmono hA hlam hG
  have hS_le_U : ∀ τ : ℕ, (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / (τ : ℝ) ≤
      (∑ k ∈ discreteEventSet A τ, discreteCustomerCost f k) / (τ : ℝ) := fun τ ↦
    div_le_div_of_nonneg_right
      (sum_discreteSystemCostRate_le_sum_discreteCustomerCost_arrived hA hf_nonneg hW_nonneg
        hf_supp τ) (Nat.cast_nonneg τ)
  rcases hwin with rfl | hW_zero
  · rw [zero_mul] at hU_lim ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim
      (fun τ ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ discreteSystemCostRate_nonneg hf_nonneg j)
        (Nat.cast_nonneg τ)) hS_le_U
  · have hG_nonneg : 0 ≤ G := ge_of_tendsto' hG fun n ↦
      div_nonneg (Finset.sum_nonneg fun k _ ↦ discreteCustomerCost_nonneg hf_nonneg k)
        (Nat.cast_nonneg n)
    have hrG_nonneg : 0 ≤ r * G := mul_nonneg hlam_nonneg hG_nonneg
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / (2 * (r * G + 1))
    have hδ_pos : 0 < δ := by positivity
    have h1δ_pos : 0 < 1 + δ := by positivity
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((hW_zero.eventually (eventually_lt_nhds hδ_pos)).and (Filter.tendsto_atTop.mp hA 1))
    let m : ℕ → ℕ := fun τ ↦ ⌊(τ : ℝ) / (1 + δ)⌋₊
    let C : ℝ := ∑ k ∈ Finset.range N₁, discreteCustomerCost f k
    have hm_top := tendsto_floor_div_const_atTop h1δ_pos
    have hL_lim : Tendsto (fun τ : ℕ ↦ ((m τ : ℝ) / (τ : ℝ)) *
        ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) -
          C / (τ : ℝ)) atTop (𝓝 ((1 + δ)⁻¹ * (r * G) - 0)) :=
      ((tendsto_floor_div_const_ratio h1δ_pos).mul (hU_lim.comp hm_top)).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hL_lim
    have hgap : r * G - ε / 2 < (1 + δ)⁻¹ * (r * G) := by
      have hdiff : r * G - (1 + δ)⁻¹ * (r * G) = δ * (r * G) / (1 + δ) := by
        field_simp [h1δ_pos.ne']; ring
      have hδ_eval : δ * (r * G + 1) = ε / 2 := by
        dsimp [δ]; field_simp [show r * G + 1 ≠ 0 by positivity]
      linarith [div_le_self (show 0 ≤ δ * (r * G) by positivity) (by linarith : 1 ≤ 1 + δ),
        mul_lt_mul_of_pos_left (by linarith : r * G < r * G + 1) hδ_pos]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((hL_lim.eventually (eventually_gt_nhds hgap)).and
        ((hU_lim.eventually (eventually_lt_nhds (by linarith : r * G < r * G + ε / 2))).and
          ((Filter.tendsto_atTop.mp hm_top 1).and (eventually_ge_atTop (1 : ℕ)))))
    refine ⟨M, fun τ hτ ↦ ?_⟩; obtain ⟨hlow_τ, hhigh_τ, hm1_τ, hτ1⟩ := hM τ hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ1
    have hm_le_τ : m τ ≤ τ := by
      exact_mod_cast (Nat.floor_le (a := (τ : ℝ) / (1 + δ)) (by positivity)).trans
        (div_le_self hτ_pos.le (by linarith))
    have hsub_union : discreteEventSet A (m τ) ⊆
        Finset.range N₁ ∪ {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)} := fun k hk ↦ by
      by_cases hkN : k < N₁
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkN)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨monotone_discreteEventSet A hm_le_τ hk, ?_⟩)
        obtain ⟨hWk, hAk1⟩ := hN₁ k (Nat.le_of_not_lt hkN)
        have hW_le := le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hAk1)).mp hWk)
        have hAk_div : (A k : ℝ) ≤ (τ : ℝ) / (1 + δ) :=
          (Nat.cast_le.mpr ((mem_discreteEventSet_iff hA).mp hk)).trans
            (Nat.floor_le (by positivity))
        have hprod := mul_le_mul_of_nonneg_left hAk_div h1δ_pos.le
        rw [mul_div_cancel₀ _ h1δ_pos.ne'] at hprod; linarith
    have hsum_m_le : ∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k ≤
        C + ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_union
        fun k _ _ ↦ discreteCustomerCost_nonneg hf_nonneg k
      have h2 := Finset.sum_union_inter (s₁ := Finset.range N₁)
        (s₂ := {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)}) (f := discreteCustomerCost f)
      have h2_nn : 0 ≤ ∑ k ∈ Finset.range N₁ ∩
          {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)}, discreteCustomerCost f k :=
        Finset.sum_nonneg fun k _ ↦ discreteCustomerCost_nonneg hf_nonneg k
      linarith [sum_discreteCustomerCost_completed_le_sum_discreteSystemCostRate
        hA hf_nonneg hW_nonneg hf_supp τ]
    have hm_ne : (m τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm1_τ)
    have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    have hL_le_S : ((m τ : ℝ) / (τ : ℝ)) *
          ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) - C / (τ : ℝ) ≤
        (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / (τ : ℝ) := by
      rw [show ((m τ : ℝ) / (τ : ℝ)) *
          ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) =
          (∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (τ : ℝ) by field_simp,
        ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlow_τ.trans_le hL_le_S], by linarith [(hS_le_U τ).trans_lt hhigh_τ]⟩

/-- Range-indexed $\{0, \dots, \tau\}$ version of sample-path $H = \lambda G$. -/
theorem tendsto_discreteSystemCostRate_cesaro_range (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G))
    (hwin : r = 0 ∨ Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), discreteSystemCostRate f j) / τ)
      atTop (𝓝 (r * G)) := by
  simp_rw [sum_range_succ_discreteSystemCostRate_eq_sum_Icc hf_supp]
  exact tendsto_discreteSystemCostRate_cesaro hmono hA hf_nonneg hW_nonneg hf_supp hlam_nonneg hlam
    hG hwin

/-- Sample-path $H = \lambda G$ under `ProbabilityTheory.HasFiniteCostWindow`. -/
theorem tendsto_discreteSystemCostRate_cesaro_of_hasFiniteCostWindow (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hwin : HasFiniteCostWindow A W f) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
      atTop (𝓝 (r * G)) :=
  tendsto_discreteSystemCostRate_cesaro hmono hA hf_nonneg hW_nonneg hwin.1 hlam_nonneg hlam hG
    (Or.inr hwin.2)

/-- Range-indexed $\{0, \dots, \tau\}$ sample-path $H = \lambda G$ under `HasFiniteCostWindow`. -/
theorem tendsto_discreteSystemCostRate_cesaro_range_of_hasFiniteCostWindow (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hwin : HasFiniteCostWindow A W f) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), discreteSystemCostRate f j) / τ)
      atTop (𝓝 (r * G)) :=
  tendsto_discreteSystemCostRate_cesaro_range hmono hA hf_nonneg hW_nonneg hwin.1 hlam_nonneg hlam
    hG (Or.inr hwin.2)

private lemma tendsto_div_succ_zero_of_cesaro {a : ℕ → ℝ} {M : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 M)) :
    Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have hsub := (ha.comp (tendsto_add_atTop_nat 1)).sub (tendsto_natCast_div_succ.mul ha)
  rw [one_mul, sub_self] at hsub
  refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp; ring

/-- Discrete-time sample-path Little's law ($L = \lambda W$) for the right-closed queue length. -/
theorem tendsto_discreteQueueLength_cesaro {W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ)) / τ)
      atTop (𝓝 (r * W)) := by
  let fk : ℕ → ℕ → ℝ := fun k τ ↦ if A k < τ ∧ τ ≤ D k then 1 else 0
  let Wseq : ℕ → ℝ := fun k ↦ (discreteSojournTime A D k : ℝ)
  have hf_nonneg : ∀ k τ, 0 ≤ fk k τ := fun _ _ ↦ by dsimp [fk]; split_ifs <;> norm_num
  have hW_nonneg : ∀ k, 0 ≤ Wseq k := fun _ ↦ Nat.cast_nonneg _
  have hf_supp : ∀ (k τ : ℕ),
      ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + Wseq k) → fk k τ = 0 := by
    intro k τ hnot; dsimp [fk]; refine ite_eq_right fun h ↦ hnot ⟨by exact_mod_cast h.1, ?_⟩
    dsimp [Wseq]; rw [Nat.cast_sub (hAD k), add_sub_cancel]; exact_mod_cast h.2
  have hG_eq : ∀ k, discreteCustomerCost fk k = (discreteSojournTime A D k : ℝ) := fun k ↦ by
    rw [discreteCustomerCost_def, ← natCast_discreteSojournTime_eq_tsum_ite (hAD k)]
  have hH_eq : ∀ τ, discreteSystemCostRate fk τ = (discreteQueueLength A D τ : ℝ) := fun τ ↦ by
    rw [discreteSystemCostRate_def, ← natCast_discreteQueueLength_eq_tsum_ite hA D τ]
  have hwin : r = 0 ∨ Tendsto (fun k : ℕ ↦ Wseq k / (A k : ℝ)) atTop (𝓝 0) := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · refine Or.inr ?_; have hr_pos := lt_of_le_of_ne hlam_nonneg (Ne.symm hr0)
      have hdiv := (tendsto_div_succ_zero_of_cesaro hW).div
        ((tendsto_discreteEventCount_div_iff_div_succ hmono hA hr_pos).mp hlam)
        (inv_ne_zero hr_pos.ne')
      rw [zero_div] at hdiv; refine hdiv.congr' ?_
      filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
      have hAk_ne : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [Wseq]; field_simp
  have hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost fk k) / (n : ℝ))
      atTop (𝓝 W) := by simpa [hG_eq] using hW
  simpa [hH_eq] using tendsto_discreteSystemCostRate_cesaro hmono hA hf_nonneg hW_nonneg hf_supp
    hlam_nonneg hlam hG hwin

/-- Range-indexed $\{0, \dots, \tau\}$ version of Little's law for the right-closed queue length. -/
theorem tendsto_discreteQueueLength_cesaro_range {W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), (discreteQueueLength A D j : ℝ)) / τ)
      atTop (𝓝 (r * W)) := by
  have hsum_eq : ∀ τ : ℕ, ∑ j ∈ Finset.range (τ + 1), (discreteQueueLength A D j : ℝ) =
      ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) := fun τ ↦ by
    induction τ with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  simp_rw [hsum_eq]; exact tendsto_discreteQueueLength_cesaro hmono hA hAD hlam_nonneg hlam hW

/-- Discrete-time sample-path Little's law ($L = \lambda W$) for the left-closed queue length. -/
theorem tendsto_discreteLeftQueueLength_cesaro {W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range τ, (discreteLeftQueueLength A D j : ℝ)) / τ)
      atTop (𝓝 (r * W)) := by
  have hcast : ∀ τ : ℕ, ∑ j ∈ Finset.range τ, (discreteLeftQueueLength A D j : ℝ) =
      ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) :=
    fun τ ↦ by exact_mod_cast sum_range_discreteLeftQueueLength_eq_sum_Icc A D τ
  simp_rw [hcast]; exact tendsto_discreteQueueLength_cesaro hmono hA hAD hlam_nonneg hlam hW

/-- Range-indexed $\{0, \dots, \tau\}$ version of Little's law for the left-closed queue length. -/
theorem tendsto_discreteLeftQueueLength_cesaro_succ {W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), (discreteLeftQueueLength A D j : ℝ)) / τ)
      atTop (𝓝 (r * W)) := by
  have hmul := tendsto_succ_div_natCast.mul
    ((tendsto_discreteLeftQueueLength_cesaro hmono hA hAD hlam_nonneg hlam hW).comp
      (tendsto_add_atTop_nat 1))
  rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ1 : (τ : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; field_simp
end CostProcessesAndLittleLaw

section BenchmarksAndSharpness

/-- Off-by-one discrepancy on $A_k = 2(k + 1)$, $D_k = 2(k + 1) + 3$ at $\tau = 2$:
$L_{A, D}(2) = 0 \ne 1 = N_A(2) - N_D(2)$. -/
theorem discreteQueueLength_arithmetic_two_ne_sub :
    discreteQueueLength (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1) + 3) 2 = 0 ∧
      discreteEventCount (fun k ↦ 2 * (k + 1)) 2 -
        discreteEventCount (fun k ↦ 2 * (k + 1) + 3) 2 = 1 := by
  have hA : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨M, fun _ _ ↦ by omega⟩
  have hD := tendsto_departure_atTop hA (D := fun k ↦ 2 * (k + 1) + 3) fun _ ↦ by omega
  have hq : discreteQueueSet (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1) + 3) 2 = ∅ := by
    ext k; rw [mem_discreteQueueSet_iff hA]; simp only [Finset.notMem_empty, iff_false]; omega
  have hNA : discreteEventSet (fun k ↦ 2 * (k + 1)) 2 = {0} := by
    ext k; rw [mem_discreteEventSet_iff hA, Finset.mem_singleton]; omega
  have hND : discreteEventSet (fun k ↦ 2 * (k + 1) + 3) 2 = ∅ := by
    ext k; rw [mem_discreteEventSet_iff hD]; simp only [Finset.notMem_empty, iff_false]; omega
  exact ⟨by simp [discreteQueueLength_def, hq], by simp [discreteEventCount_def, hNA, hND]⟩

/-- Concrete verification of rate duality and Little's law on $A_k = 2(k + 1)$,
$D_k = 2(k + 1) + 3$ with $r = 1 / 2$, $W = 3$, and $L = 3 / 2 = r W$. -/
theorem tendsto_arithmetic_queue_little_law :
    Tendsto (fun τ : ℕ ↦ (discreteEventCount (fun k ↦ 2 * (k + 1)) τ : ℝ) / τ)
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n,
          (discreteSojournTime (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1) + 3) k : ℝ)) / n)
        atTop (𝓝 3) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ,
          (discreteQueueLength (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1) + 3) j : ℝ)) / τ)
        atTop (𝓝 (3 / 2)) := by
  have hmono : Monotone (fun k : ℕ ↦ 2 * (k + 1)) := fun _ _ h ↦ by dsimp; omega
  have hA : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨M, fun _ _ ↦ by omega⟩
  have hAD : ∀ k : ℕ, 2 * (k + 1) ≤ 2 * (k + 1) + 3 := fun _ ↦ by omega
  have hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount (fun k ↦ 2 * (k + 1)) τ : ℝ) / τ)
      atTop (𝓝 (1 / 2)) := by
    rw [tendsto_discreteEventCount_div_iff_div_succ hmono hA (by norm_num)]
    have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)⁻¹) := by norm_num
    refine hconst.congr fun k ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n,
        (discreteSojournTime (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1) + 3) k : ℝ)) / n)
      atTop (𝓝 3) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [mul_div_cancel_left₀ _ hn0]
  have hL := tendsto_discreteQueueLength_cesaro hmono hA hAD (by norm_num) hlam hW
  norm_num at hL; exact ⟨hlam, hW, hL⟩

/-- Sharpness counterexample for $H = \lambda G$: for $A_k = k + 1$, $W_k = k + 1$, and
$f_k(\tau) = \mathbf{1}_{\{\tau = 2(k + 1)\}}$, all hypotheses except $W_k / A_k \to 0$ hold with
$\lambda = 1$ and $G = 1$, yet $\frac{1}{\tau} \sum_{j = 1}^\tau H_f(j) \to \frac{1}{2} \ne 1$. -/
theorem tendsto_cost_cesaro_half_without_finite_window :
    let A : ℕ → ℕ := fun k ↦ k + 1
    let W : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let f : ℕ → ℕ → ℝ := fun k τ ↦ if τ = 2 * (k + 1) then 1 else 0
    Monotone A ∧ Tendsto A atTop atTop ∧
      (∀ k τ, 0 ≤ f k τ) ∧ (∀ k, 0 ≤ W k) ∧
      (∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0) ∧
      Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 1) ∧
      ¬ HasFiniteCostWindow A W f ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
        atTop (𝓝 (1 / 2)) ∧ (1 / 2 : ℝ) ≠ 1 * 1 := by
  intro A W f
  have hmono : Monotone A := fun _ _ h ↦ Nat.add_le_add_right h 1
  have hA : Tendsto A atTop atTop := tendsto_add_atTop_nat 1
  have hf_nonneg : ∀ k τ, 0 ≤ f k τ := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hW_nonneg : ∀ k, 0 ≤ W k := fun _ ↦ by positivity
  have hf_supp : ∀ (k τ : ℕ),
      ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0 := by
    intro k τ hnot; dsimp [f]; refine ite_eq_right fun hτ ↦ hnot ?_
    subst hτ; dsimp [A, W]; push_cast; exact ⟨by linarith, by linarith⟩
  have hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 1) := by
    rw [tendsto_discreteEventCount_div_iff_div_succ hmono hA zero_lt_one, inv_one]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [A]; push_cast; exact (div_self hk1).symm
  have hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n)
      atTop (𝓝 1) := by
    have hGk : ∀ k, discreteCustomerCost f k = 1 := fun k ↦ by simp [discreteCustomerCost_def, f]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hGk, hn0]
  have hnot_win : ¬ HasFiniteCostWindow A W f := fun hwin ↦ by
    have h1 : Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦ by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        dsimp [A, W]; push_cast; exact (div_self hk1).symm
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hwin.2; norm_num at heq
  have hsum_eval : ∀ τ : ℕ,
      ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j = ((τ / 2 : ℕ) : ℝ) := fun τ ↦ by
    have hj_eq : ∀ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j = ∑ k ∈ Finset.range τ, f k j :=
      fun j hj ↦ by
        rw [discreteSystemCostRate_def, tsum_eq_sum (s := Finset.range τ)]
        intro k hk; rw [Finset.mem_range] at hk; have hj_le := (Finset.mem_Icc.mp hj).2
        dsimp [f]; exact ite_eq_right (by omega)
    rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]
    have hk_eq : ∀ k ∈ Finset.range τ,
        ∑ j ∈ Finset.Icc 1 τ, f k j = if k < τ / 2 then (1 : ℝ) else 0 := fun k _ ↦ by
      dsimp [f]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_Icc]
      by_cases hk2 : k < τ / 2
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hk2]
      · rw [ite_eq_right (by omega), ite_eq_right hk2]
    rw [Finset.sum_congr rfl hk_eq, ← Finset.sum_filter]
    have hfilt : {k ∈ Finset.range τ | k < τ / 2} = Finset.range (τ / 2) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp [hfilt]
  have hH_half : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
      atTop (𝓝 (1 / 2)) := by
    simp_rw [hsum_eval]
    have hinv_tau : Tendsto (fun τ : ℕ ↦ (1 : ℝ) / (2 * (τ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (r := (2 : ℝ)) (by positivity) tendsto_natCast_atTop_atTop)
    have hlow : Tendsto (fun τ : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (τ : ℝ))) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub hinv_tau
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
      have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
      have hdiv_mod : (τ : ℝ) - 1 ≤ 2 * ((τ / 2 : ℕ) : ℝ) := by
        have hcast : ((τ - 1 : ℕ) : ℝ) ≤ ((2 * (τ / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_sub hτ, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
      calc (1 / 2 : ℝ) - 1 / (2 * (τ : ℝ)) = ((τ : ℝ) - 1) / (2 * (τ : ℝ)) := by
            field_simp [hτ_pos.ne']
        _ ≤ (2 * ((τ / 2 : ℕ) : ℝ)) / (2 * (τ : ℝ)) :=
            div_le_div_of_nonneg_right hdiv_mod (by positivity)
        _ = ((τ / 2 : ℕ) : ℝ) / (τ : ℝ) := mul_div_mul_left _ _ two_ne_zero
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
      have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
      have hle : 2 * ((τ / 2 : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.mul_div_le τ 2
      calc ((τ / 2 : ℕ) : ℝ) / (τ : ℝ) = (2 * ((τ / 2 : ℕ) : ℝ)) / (2 * (τ : ℝ)) :=
            (mul_div_mul_left _ _ two_ne_zero).symm
        _ ≤ (τ : ℝ) / (2 * (τ : ℝ)) := div_le_div_of_nonneg_right hle (by positivity)
        _ = 1 / 2 := by field_simp [hτ_pos.ne']
  exact ⟨hmono, hA, hf_nonneg, hW_nonneg, hf_supp, hlam, hG, hnot_win, hH_half, by norm_num⟩
end BenchmarksAndSharpness

end ProbabilityTheory
