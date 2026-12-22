module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary Integer Splits, Greedy Capacity Pooling, and Redistribution

Reusable single-constraint capacity-pooling linear programming, sequential greedy allocation,
integrality, complementary floor/ceiling partitioning, and integer budget redistribution.

## Main declarations

- **Complementary integer splits**: `Optimization.ceil_one_sub_mul_add_floor_mul`,
  `Optimization.natCeil_one_sub_mul_add_natFloor_mul`.
- **Capacity-pooling LP**: `Optimization.excessDemand`, `Optimization.excessDemand_def`,
  `Optimization.excessDemand_apply`, `Optimization.excessDemand_nonneg`,
  `Optimization.IsPoolingFeasible`, `Optimization.isPoolingFeasible_def`,
  `Optimization.isPoolingFeasible_iff`, `Optimization.sum_excessDemand_sub_le_sum_surge`,
  `Optimization.mul_max_sum_excessDemand_sub_le_sum_mul`.
- **Sequential greedy allocation and integrality**: `Optimization.greedyPrefixSum`,
  `Optimization.greedyStep`, `Optimization.greedyPrefixSum_eq_min`, `Optimization.greedyPool`,
  `Optimization.greedySurge`, `Optimization.greedyPool_apply_eq_ite`,
  `Optimization.sum_greedyPool_eq`, `Optimization.sum_greedySurge_eq`,
  `Optimization.isPoolingFeasible_greedyPool`, `Optimization.greedyPool_isOptimal`,
  `Optimization.sum_greedySurge_perm_invariant`, `Optimization.sum_mul_greedySurge_perm_invariant`,
  `Optimization.greedyPool_exists_natCast`, `Optimization.greedySurge_exists_natCast`,
  `Optimization.exists_integral_optimal_pooling`.
- **Integer budget redistribution**: `Optimization.exists_nat_le_sum_eq_min_of_finset`,
  `Optimization.exists_pooling_transfer_of_budget_shift`,
  `Optimization.exists_isPoolingFeasible_of_budget_shift`,
  `Optimization.exists_pooling_transfer_of_sharing_le`.

## References

* Arian Andam, Hossein Hashemi Doulabi, *Operating room planning with pooling downstream beds
  among specialties: A stochastic programming approach*, arXiv:2602.15269 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Section 1: Complementary integer ceiling and floor splits -/

section IntegerSplits

/-- Complementary integer ceiling/floor split: for every `α : ℝ` and `M : ℤ`,
`⌈(1 - α) * M⌉ + ⌊α * M⌋ = M`. -/
theorem ceil_one_sub_mul_add_floor_mul (α : ℝ) (M : ℤ) :
    ⌈(1 - α) * (M : ℝ)⌉ + ⌊α * (M : ℝ)⌋ = M := by
  have h : (1 - α) * (M : ℝ) = (M : ℝ) + -(α * (M : ℝ)) := by ring
  rw [h, Int.ceil_intCast_add, Int.ceil_neg]
  omega

/-- Complementary natural ceiling/floor split: for `0 ≤ α ≤ 1` and `M : ℕ`,
`⌈(1 - α) * M⌉₊ + ⌊α * M⌋₊ = M`. -/
theorem natCeil_one_sub_mul_add_natFloor_mul {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (M : ℕ) :
    ⌈(1 - α) * (M : ℝ)⌉₊ + ⌊α * (M : ℝ)⌋₊ = M := by
  have h1 : 0 ≤ (1 - α) * (M : ℝ) := mul_nonneg (sub_nonneg.mpr hα1) (Nat.cast_nonneg M)
  have h2 : 0 ≤ α * (M : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg M)
  have hcast : ((⌈(1 - α) * (M : ℝ)⌉₊ + ⌊α * (M : ℝ)⌋₊ : ℕ) : ℤ) = (M : ℤ) := by
    rw [Nat.cast_add, Int.natCast_ceil_eq_ceil h1, Int.natCast_floor_eq_floor h2]
    simpa only [Int.cast_natCast] using ceil_one_sub_mul_add_floor_mul α (M : ℤ)
  exact Int.ofNat.inj hcast

end IntegerSplits

/-! ### Section 2: Single-constraint capacity-pooling LP and lower bounds -/

section ExcessDemand

variable {𝒮 : Type*}

/-- Positive excess demand `max (d s) 0` at index `s : 𝒮`. -/
def excessDemand (d : 𝒮 → ℝ) (s : 𝒮) : ℝ := max (d s) 0

theorem excessDemand_def (d : 𝒮 → ℝ) : excessDemand d = fun s ↦ max (d s) 0 := by rfl

@[simp, grind =]
theorem excessDemand_apply (d : 𝒮 → ℝ) (s : 𝒮) : excessDemand d s = max (d s) 0 := by rfl

/-- Excess demand `excessDemand d s` is nonnegative for every `s`. -/
theorem excessDemand_nonneg (d : 𝒮 → ℝ) (s : 𝒮) : 0 ≤ excessDemand d s := by
  exact le_max_right (d s) 0

end ExcessDemand

section PoolingLP

variable {𝒮 : Type*} [Fintype 𝒮]

/-- Feasibility of a pooled-and-surge allocation `(q, v)` for net demands `d : 𝒮 → ℝ` and
shared capacity budget `Q : ℝ`: `q ≥ 0`, `v ≥ 0`, `d s ≤ q s + v s` for all `s`, and
`∑ s, q s ≤ Q`. -/
def IsPoolingFeasible (d : 𝒮 → ℝ) (Q : ℝ) (q v : 𝒮 → ℝ) : Prop :=
  (∀ s, 0 ≤ q s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, d s ≤ q s + v s) ∧ ∑ s, q s ≤ Q

theorem isPoolingFeasible_def (d : 𝒮 → ℝ) (Q : ℝ) (q v : 𝒮 → ℝ) :
    IsPoolingFeasible d Q q v =
      ((∀ s, 0 ≤ q s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, d s ≤ q s + v s) ∧ ∑ s, q s ≤ Q) := by
  rfl

theorem isPoolingFeasible_iff (d : 𝒮 → ℝ) (Q : ℝ) (q v : 𝒮 → ℝ) :
    IsPoolingFeasible d Q q v ↔
      (∀ s, 0 ≤ q s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, d s ≤ q s + v s) ∧ ∑ s, q s ≤ Q := by
  rfl

/-- Every pooled allocation entry of a feasible solution is nonnegative. -/
theorem IsPoolingFeasible.pool_nonneg {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) (s : 𝒮) : 0 ≤ q s := by exact h.1 s

/-- Every surge allocation entry of a feasible solution is nonnegative. -/
theorem IsPoolingFeasible.surge_nonneg {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) (s : 𝒮) : 0 ≤ v s := by exact h.2.1 s

/-- Each index `s` satisfies the demand coverage constraint `d s ≤ q s + v s`. -/
theorem IsPoolingFeasible.le_add {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) (s : 𝒮) : d s ≤ q s + v s := by exact h.2.2.1 s

/-- Total pooled allocation satisfies `∑ s, q s ≤ Q`. -/
theorem IsPoolingFeasible.sum_pool_le {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) : ∑ s, q s ≤ Q := by exact h.2.2.2

/-- Feasibility implies nonnegative shared capacity `0 ≤ Q`. -/
theorem IsPoolingFeasible.cap_nonneg {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) : 0 ≤ Q := by
  exact (Finset.sum_nonneg fun s _ ↦ h.pool_nonneg s).trans h.sum_pool_le

/-- Excess demand `excessDemand d s` is bounded above by `q s + v s`. -/
theorem IsPoolingFeasible.excessDemand_le_add {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) (s : 𝒮) : excessDemand d s ≤ q s + v s := by
  exact max_le (h.le_add s) (add_nonneg (h.pool_nonneg s) (h.surge_nonneg s))

/-- Conservation lower bound on total surge capacity for any feasible `(q, v)`:
`max ((∑ s, excessDemand d s) - Q) 0 ≤ ∑ s, v s`. -/
theorem sum_excessDemand_sub_le_sum_surge {d : 𝒮 → ℝ} {Q : ℝ} {q v : 𝒮 → ℝ}
    (h : IsPoolingFeasible d Q q v) :
    max ((∑ s, excessDemand d s) - Q) 0 ≤ ∑ s, v s := by
  have hsum : ∑ s, excessDemand d s ≤ (∑ s, q s) + ∑ s, v s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ ↦ h.excessDemand_le_add s
  have hsub : (∑ s, excessDemand d s) - Q ≤ ∑ s, v s := by linarith [h.sum_pool_le]
  exact max_le hsub (Finset.sum_nonneg fun s _ ↦ h.surge_nonneg s)

/-- Scaled cost lower bound for any uniform nonnegative penalty `0 ≤ c`:
`c * max ((∑ s, excessDemand d s) - Q) 0 ≤ ∑ s, c * v s`. -/
theorem mul_max_sum_excessDemand_sub_le_sum_mul {d : 𝒮 → ℝ} {Q c : ℝ} (hc : 0 ≤ c)
    {q v : 𝒮 → ℝ} (h : IsPoolingFeasible d Q q v) :
    c * max ((∑ s, excessDemand d s) - Q) 0 ≤ ∑ s, c * v s := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_excessDemand_sub_le_sum_surge h) hc

end PoolingLP

/-! ### Section 3: Sequential greedy allocation, optimality, and integrality -/

section GreedySeq

/-- Cumulative shared capacity consumed by the first `k` indices of `a : ℕ → ℝ` under
shared capacity budget `Q`. -/
noncomputable def greedyPrefixSum (a : ℕ → ℝ) (Q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let p := greedyPrefixSum a Q k
    p + if Q - p ≤ 0 then 0 else min (max (a k) 0) (Q - p)

/-- Greedy shared capacity allocated at index `k` along `a : ℕ → ℝ` under shared budget `Q`. -/
noncomputable def greedyStep (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) : ℝ :=
  if Q - greedyPrefixSum a Q k ≤ 0 then 0
  else min (max (a k) 0) (Q - greedyPrefixSum a Q k)

@[simp]
theorem greedyPrefixSum_zero (a : ℕ → ℝ) (Q : ℝ) : greedyPrefixSum a Q 0 = 0 := by rfl

theorem greedyStep_def (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) :
    greedyStep a Q k =
      if Q - greedyPrefixSum a Q k ≤ 0 then 0
      else min (max (a k) 0) (Q - greedyPrefixSum a Q k) := by rfl

@[simp]
theorem greedyPrefixSum_succ (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) :
    greedyPrefixSum a Q (k + 1) = greedyPrefixSum a Q k + greedyStep a Q k := by rfl

@[simp]
theorem greedyStep_zero (a : ℕ → ℝ) (Q : ℝ) :
    greedyStep a Q 0 = if Q ≤ 0 then 0 else min (max (a 0) 0) Q := by
  simp [greedyStep_def]

/-- Every greedy step allocation is nonnegative. -/
theorem greedyStep_nonneg (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) : 0 ≤ greedyStep a Q k := by
  rw [greedyStep_def]
  split_ifs with h
  · exact le_rfl
  · exact le_min (le_max_right (a k) 0) (by linarith)

/-- Every greedy step allocation is at most `max (a k) 0`. -/
theorem greedyStep_le_max (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) : greedyStep a Q k ≤ max (a k) 0 := by
  rw [greedyStep_def]
  split_ifs with h
  · exact le_max_right (a k) 0
  · exact min_le_left _ _

/-- `greedyPrefixSum a Q k` equals the sum of the first `k` greedy steps. -/
theorem greedyPrefixSum_eq_sum_greedyStep (a : ℕ → ℝ) (Q : ℝ) (k : ℕ) :
    greedyPrefixSum a Q k = ∑ j ∈ Finset.range k, greedyStep a Q j := by
  induction k with
  | zero => simp
  | succ k ih => rw [greedyPrefixSum_succ, Finset.sum_range_succ, ih]

/-- Closed-form characterization of `greedyPrefixSum` for `0 ≤ Q`:
`greedyPrefixSum a Q k = min (∑ j ∈ Finset.range k, max (a j) 0) Q`. -/
theorem greedyPrefixSum_eq_min (a : ℕ → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (k : ℕ) :
    greedyPrefixSum a Q k = min (∑ j ∈ Finset.range k, max (a j) 0) Q := by
  induction k with
  | zero => simp [min_eq_left hQ]
  | succ k ih =>
    rw [greedyPrefixSum_succ, greedyStep_def, ih, Finset.sum_range_succ]
    set S := ∑ j ∈ Finset.range k, max (a j) 0
    have hmax : 0 ≤ max (a k) 0 := le_max_right (a k) 0
    split_ifs with hle
    · have hminQ : min S Q = Q := le_antisymm (min_le_right S Q) (by linarith)
      have hQS : Q ≤ S := min_eq_right_iff.mp hminQ
      rw [hminQ, add_zero, min_eq_right (by linarith)]
    · have hmin_lt : min S Q < Q := lt_of_not_ge (by linarith)
      have hSQ : S < Q := by
        by_contra hQS
        rw [min_eq_right (le_of_not_gt hQS)] at hmin_lt
        exact lt_irrefl Q hmin_lt
      rw [min_eq_left hSQ.le]
      rcases le_total (S + max (a k) 0) Q with hleQ | hgeQ
      · rw [min_eq_left (by linarith), min_eq_left hleQ]
      · rw [min_eq_right (by linarith), min_eq_right hgeQ]
        ring

private lemma exists_natCast_max_zero {x : ℝ} (hx : ∃ z : ℤ, x = z) :
    ∃ n : ℕ, max x 0 = n := by
  obtain ⟨z, rfl⟩ := hx
  rcases le_total z 0 with hz | hz
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    exact ⟨0, by rw [Nat.cast_zero, max_eq_right hzr]⟩
  · have hzr : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    have hnat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    exact ⟨z.toNat, by rw [max_eq_left hzr, hnat]⟩

/-- If `a` is integer-valued and `Q ≥ 0` is an integer, then every `greedyPrefixSum a Q k` is a
natural number cast. -/
theorem greedyPrefixSum_exists_natCast {a : ℕ → ℝ} (ha : ∀ j, ∃ z : ℤ, a j = z)
    {Q : ℝ} (hQ : 0 ≤ Q) (hQ_int : ∃ m : ℤ, Q = m) (k : ℕ) :
    ∃ p : ℕ, greedyPrefixSum a Q k = p := by
  obtain ⟨m, rfl⟩ := hQ_int
  have hm0 : 0 ≤ m := by exact_mod_cast hQ
  have hQ_nat : (m : ℝ) = (m.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm0).symm
  have hsum : ∃ S : ℕ, ∑ j ∈ Finset.range k, max (a j) 0 = S := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨d, hd⟩ := exists_natCast_max_zero (ha k)
      exact ⟨S + d, by rw [Finset.sum_range_succ, hS, hd, Nat.cast_add]⟩
  obtain ⟨S, hS⟩ := hsum
  refine ⟨min S m.toNat, ?_⟩
  rw [greedyPrefixSum_eq_min a hQ k, hS, hQ_nat]
  rcases le_total S m.toNat with hle | hge
  · rw [min_eq_left hle, min_eq_left (Nat.cast_le.mpr hle)]
  · rw [min_eq_right hge, min_eq_right (Nat.cast_le.mpr hge)]

/-- If `a` is integer-valued and `Q ≥ 0` is an integer, then every `greedyStep a Q k` is a
natural number cast. -/
theorem greedyStep_exists_natCast {a : ℕ → ℝ} (ha : ∀ j, ∃ z : ℤ, a j = z)
    {Q : ℝ} (hQ : 0 ≤ Q) (hQ_int : ∃ m : ℤ, Q = m) (k : ℕ) :
    ∃ p : ℕ, greedyStep a Q k = p := by
  obtain ⟨p₀, hp₀⟩ := greedyPrefixSum_exists_natCast ha hQ hQ_int k
  obtain ⟨p₁, hp₁⟩ := greedyPrefixSum_exists_natCast ha hQ hQ_int (k + 1)
  have hstep_nonneg : 0 ≤ greedyStep a Q k := greedyStep_nonneg a Q k
  have hstep_eq : greedyStep a Q k = (p₁ : ℝ) - (p₀ : ℝ) := by
    have hs := greedyPrefixSum_succ a Q k
    rw [hp₁, hp₀] at hs
    linarith
  have hp_le_real : (p₀ : ℝ) ≤ (p₁ : ℝ) := by linarith
  have hp_le : p₀ ≤ p₁ := Nat.cast_le.mp hp_le_real
  exact ⟨p₁ - p₀, by rw [hstep_eq, Nat.cast_sub hp_le]⟩

end GreedySeq

section GreedyPooling

variable {𝒮 : Type*} {n : ℕ}

/-- Sequential greedy allocation of shared capacity `Q` to demands `d : 𝒮 → ℝ` along an ordering
`σ : Fin n ≃ 𝒮`. -/
noncomputable def greedyPool (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) : ℝ :=
  greedyStep (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (σ.symm s : ℕ)

theorem greedyPool_def (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) :
    greedyPool d Q σ =
      fun s ↦ greedyStep (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (σ.symm s : ℕ) := by
  rfl

theorem greedyPool_apply (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    greedyPool d Q σ s =
      greedyStep (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (σ.symm s : ℕ) := by
  rfl

/-- Residual surge allocation at index `s` under the sequential greedy pooled allocation
`greedyPool d Q σ`. -/
noncomputable def greedySurge (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) : ℝ :=
  max (d s - greedyPool d Q σ s) 0

theorem greedySurge_def (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) :
    greedySurge d Q σ = fun s ↦ max (d s - greedyPool d Q σ s) 0 := by rfl

@[simp, grind =]
theorem greedySurge_apply (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    greedySurge d Q σ s = max (d s - greedyPool d Q σ s) 0 := by rfl

private lemma greedyPool_perm_eq_step (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (k : Fin n) :
    greedyPool d Q σ (σ k) =
      greedyStep (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (k : ℕ) := by
  rw [greedyPool_apply, σ.symm_apply_apply]

private lemma greedyPrefixSum_perm_eq (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (k : Fin n) :
    greedyPrefixSum (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (k : ℕ) =
      ∑ j : Fin n with j < k, greedyPool d Q σ (σ j) := by
  rw [greedyPrefixSum_eq_sum_greedyStep]
  symm
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun j _ ↦ greedyPool_perm_eq_step d Q σ j)
  intro m hm
  rw [Finset.mem_range] at hm
  exact ⟨⟨m, lt_trans hm k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- Explicit recursive formula for sequential greedy allocation along `σ : Fin n ≃ 𝒮` in terms of
the remaining shared capacity `Q - ∑ j : Fin n with j < k, greedyPool d Q σ (σ j)`. -/
theorem greedyPool_apply_eq_ite (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (k : Fin n) :
    greedyPool d Q σ (σ k) =
      if Q - ∑ j : Fin n with j < k, greedyPool d Q σ (σ j) ≤ 0 then 0
      else min (excessDemand d (σ k))
        (Q - ∑ j : Fin n with j < k, greedyPool d Q σ (σ j)) := by
  rw [greedyPool_perm_eq_step, greedyStep_def, greedyPrefixSum_perm_eq]
  simp only [k.isLt, ↓reduceDIte, excessDemand_apply]

/-- Every greedy pooled allocation entry is nonnegative. -/
theorem greedyPool_nonneg (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    0 ≤ greedyPool d Q σ s := by exact greedyStep_nonneg _ Q _

/-- Every greedy surge allocation entry is nonnegative. -/
theorem greedySurge_nonneg (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    0 ≤ greedySurge d Q σ s := by exact le_max_right _ 0

/-- Each greedy pooled allocation entry is at most the excess demand `excessDemand d s`. -/
theorem greedyPool_le_excessDemand (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    greedyPool d Q σ s ≤ excessDemand d s := by
  have hle := greedyStep_le_max (fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0) Q (σ.symm s : ℕ)
  have hd : (if h : (σ.symm s : ℕ) < n then d (σ ⟨(σ.symm s : ℕ), h⟩) else 0) = d s := by
    rw [dite_eq_iff]
    exact Or.inl ⟨(σ.symm s).isLt, by congr 1; exact σ.apply_symm_apply s⟩
  rw [greedyPool_apply]
  rwa [hd] at hle

/-- Greedy pooled and surge allocations cover demand:
`d s ≤ greedyPool d Q σ s + greedySurge d Q σ s`. -/
theorem greedyPool_add_greedySurge_ge (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    d s ≤ greedyPool d Q σ s + greedySurge d Q σ s := by
  rw [greedySurge_apply]; linarith [le_max_left (d s - greedyPool d Q σ s) 0]

/-- Pointwise conservation identity:
`greedyPool d Q σ s + greedySurge d Q σ s = excessDemand d s`. -/
theorem greedyPool_add_greedySurge_eq (d : 𝒮 → ℝ) (Q : ℝ) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    greedyPool d Q σ s + greedySurge d Q σ s = excessDemand d s := by
  have h0 : 0 ≤ greedyPool d Q σ s := greedyPool_nonneg d Q σ s
  have hle : greedyPool d Q σ s ≤ excessDemand d s := greedyPool_le_excessDemand d Q σ s
  rw [excessDemand_apply] at hle
  rw [greedySurge_apply, excessDemand_apply]
  rcases le_total (d s) 0 with hd | hd
  · have hm : max (d s) 0 = 0 := max_eq_right hd
    rw [hm] at hle
    have hp : greedyPool d Q σ s = 0 := le_antisymm hle h0
    rw [hp, sub_zero, hm, add_zero]
  · have hm : max (d s) 0 = d s := max_eq_left hd
    rw [hm] at hle
    rw [max_eq_left (sub_nonneg.mpr hle), hm]
    ring

/-- Integrality of `greedyPool`: if all demands are integers and `Q ≥ 0` is an integer, then every
`greedyPool d Q σ s` is a natural number cast. -/
theorem greedyPool_exists_natCast {d : 𝒮 → ℝ} (hd : ∀ s, ∃ z : ℤ, d s = z)
    {Q : ℝ} (hQ : 0 ≤ Q) (hQ_int : ∃ m : ℤ, Q = m) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    ∃ k : ℕ, greedyPool d Q σ s = k := by
  have ha : ∀ j : ℕ, ∃ z : ℤ, (if h : j < n then d (σ ⟨j, h⟩) else 0) = z := by
    intro j
    by_cases hj : j < n
    · simp only [hj, ↓reduceDIte]
      exact hd (σ ⟨j, hj⟩)
    · exact ⟨0, by simp [hj]⟩
  exact greedyStep_exists_natCast ha hQ hQ_int (σ.symm s : ℕ)

/-- Integrality of `greedySurge`: if all demands are integers and `Q ≥ 0` is an integer, then
every `greedySurge d Q σ s` is a natural number cast. -/
theorem greedySurge_exists_natCast {d : 𝒮 → ℝ} (hd : ∀ s, ∃ z : ℤ, d s = z)
    {Q : ℝ} (hQ : 0 ≤ Q) (hQ_int : ∃ m : ℤ, Q = m) (σ : Fin n ≃ 𝒮) (s : 𝒮) :
    ∃ k : ℕ, greedySurge d Q σ s = k := by
  obtain ⟨z, hz⟩ := hd s
  obtain ⟨p, hp⟩ := greedyPool_exists_natCast hd hQ hQ_int σ s
  rw [greedySurge_apply, hz, hp]
  rcases le_total z (p : ℤ) with hle | hge
  · have hsub : (z : ℝ) - (p : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hle
    exact ⟨0, by rw [Nat.cast_zero, max_eq_right hsub]⟩
  · have hsub : 0 ≤ (z : ℝ) - (p : ℝ) := by exact_mod_cast sub_nonneg.mpr hge
    have hnat : ((z - p).toNat : ℝ) = (z : ℝ) - (p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    exact ⟨(z - p).toNat, by rw [max_eq_left hsub, hnat]⟩

section FiniteSums

variable [Fintype 𝒮]

/-- Total greedy pooled allocation equals `min (∑ s, excessDemand d s) Q` whenever `0 ≤ Q`. -/
theorem sum_greedyPool_eq (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (σ : Fin n ≃ 𝒮) :
    ∑ s, greedyPool d Q σ s = min (∑ s, excessDemand d s) Q := by
  let a : ℕ → ℝ := fun j ↦ if h : j < n then d (σ ⟨j, h⟩) else 0
  have h1 : ∑ s, greedyPool d Q σ s = ∑ k : Fin n, greedyPool d Q σ (σ k) := by
    rw [← Equiv.sum_comp σ (fun s ↦ greedyPool d Q σ s)]
  have h2 : ∑ k : Fin n, greedyPool d Q σ (σ k) = ∑ j ∈ Finset.range n, greedyStep a Q j := by
    rw [Finset.sum_range (fun j ↦ greedyStep a Q j)]
    exact Finset.sum_congr rfl fun k _ ↦ greedyPool_perm_eq_step d Q σ k
  have h3 : ∑ j ∈ Finset.range n, max (a j) 0 = ∑ s, excessDemand d s := by
    rw [Finset.sum_range (fun j ↦ max (a j) 0), ← Equiv.sum_comp σ (fun s ↦ excessDemand d s)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, k.isLt, ↓reduceDIte, excessDemand_apply]
  rw [h1, h2, ← greedyPrefixSum_eq_sum_greedyStep, greedyPrefixSum_eq_min a hQ n, h3]

/-- Total greedy surge capacity equals `max ((∑ s, excessDemand d s) - Q) 0` whenever `0 ≤ Q`. -/
theorem sum_greedySurge_eq (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (σ : Fin n ≃ 𝒮) :
    ∑ s, greedySurge d Q σ s = max ((∑ s, excessDemand d s) - Q) 0 := by
  have hsum : ∑ s, greedyPool d Q σ s + ∑ s, greedySurge d Q σ s = ∑ s, excessDemand d s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ greedyPool_add_greedySurge_eq d Q σ s
  rw [sum_greedyPool_eq d hQ σ] at hsum
  rcases le_total (∑ s, excessDemand d s) Q with hle | hge
  · rw [min_eq_left hle] at hsum
    rw [max_eq_right (sub_nonpos.mpr hle)]
    linarith
  · rw [min_eq_right hge] at hsum
    rw [max_eq_left (sub_nonneg.mpr hge)]
    linarith

/-- For `0 ≤ Q`, the sequential greedy allocation `(greedyPool d Q σ, greedySurge d Q σ)` is
pooling-feasible. -/
theorem isPoolingFeasible_greedyPool (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (σ : Fin n ≃ 𝒮) :
    IsPoolingFeasible d Q (greedyPool d Q σ) (greedySurge d Q σ) := by
  refine ⟨greedyPool_nonneg d Q σ, greedySurge_nonneg d Q σ,
    greedyPool_add_greedySurge_ge d Q σ, ?_⟩
  rw [sum_greedyPool_eq d hQ σ]
  exact min_le_right _ _

/-- Global optimality of sequential greedy pooling for any uniform nonnegative penalty `0 ≤ c`
and any ordering `σ : Fin n ≃ 𝒮`. -/
theorem greedyPool_isOptimal (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (σ : Fin n ≃ 𝒮)
    {c : ℝ} (hc : 0 ≤ c) {q' v' : 𝒮 → ℝ} (h' : IsPoolingFeasible d Q q' v') :
    ∑ s, c * greedySurge d Q σ s ≤ ∑ s, c * v' s := by
  rw [← Finset.mul_sum, sum_greedySurge_eq d hQ σ]
  exact mul_max_sum_excessDemand_sub_le_sum_mul hc h'

/-- Permutation invariance of total greedy surge capacity across any two orderings
`σ₁ σ₂ : Fin n ≃ 𝒮`. -/
theorem sum_greedySurge_perm_invariant (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (σ₁ σ₂ : Fin n ≃ 𝒮) :
    ∑ s, greedySurge d Q σ₁ s = ∑ s, greedySurge d Q σ₂ s := by
  rw [sum_greedySurge_eq d hQ σ₁, sum_greedySurge_eq d hQ σ₂]

/-- Permutation invariance of uniformly scaled greedy surge cost across any two orderings
`σ₁ σ₂ : Fin n ≃ 𝒮`. -/
theorem sum_mul_greedySurge_perm_invariant (d : 𝒮 → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (c : ℝ)
    (σ₁ σ₂ : Fin n ≃ 𝒮) :
    ∑ s, c * greedySurge d Q σ₁ s = ∑ s, c * greedySurge d Q σ₂ s := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_greedySurge_perm_invariant d hQ σ₁ σ₂]

/-- Existence of an integral optimal pooling solution `(q, v) : (𝒮 → ℕ) × (𝒮 → ℕ)` simultaneously
optimal for all uniform penalties `c ≥ 0` whenever demands and capacity `Q ≥ 0` are integral. -/
theorem exists_integral_optimal_pooling {d : 𝒮 → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hd : ∀ s, ∃ z : ℤ, d s = z) (hQ_int : ∃ m : ℤ, Q = m) :
    ∃ (q v : 𝒮 → ℕ),
      IsPoolingFeasible d Q (fun s ↦ (q s : ℝ)) (fun s ↦ (v s : ℝ)) ∧
      ∀ (c : ℝ), 0 ≤ c → ∀ (q' v' : 𝒮 → ℝ), IsPoolingFeasible d Q q' v' →
        ∑ s, c * (v s : ℝ) ≤ ∑ s, c * v' s := by
  classical
  let σ : Fin (Fintype.card 𝒮) ≃ 𝒮 := (Fintype.equivFin 𝒮).symm
  have hq_ex : ∀ s, ∃ k : ℕ, greedyPool d Q σ s = k := greedyPool_exists_natCast hd hQ hQ_int σ
  have hv_ex : ∀ s, ∃ k : ℕ, greedySurge d Q σ s = k := greedySurge_exists_natCast hd hQ hQ_int σ
  choose q hq using hq_ex
  choose v hv using hv_ex
  have hq_fun : (fun s ↦ (q s : ℝ)) = greedyPool d Q σ := funext fun s ↦ (hq s).symm
  have hv_fun : (fun s ↦ (v s : ℝ)) = greedySurge d Q σ := funext fun s ↦ (hv s).symm
  refine ⟨q, v, ?_, ?_⟩
  · rw [hq_fun, hv_fun]
    exact isPoolingFeasible_greedyPool d hQ σ
  · intro c hc q' v' h'
    have hsum : ∑ s, c * (v s : ℝ) = ∑ s, c * greedySurge d Q σ s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hv s]
    rw [hsum]
    exact greedyPool_isOptimal d hQ σ hc h'

end FiniteSums

end GreedyPooling

/-! ### Section 4: Integer budget redistribution under increased sharing -/

section BudgetRedistribution

/-- Subset budget trimming on `ℕ`: for any finite set `T : Finset 𝒮`, vector `u : 𝒮 → ℕ`, and
target budget `K : ℕ`, there exists `u' : 𝒮 → ℕ` pointwise bounded by `u` on `T`, equal to `u` off
`T`, and summing over `T` to `min (∑ s ∈ T, u s) K`. -/
theorem exists_nat_le_sum_eq_min_of_finset {𝒮 : Type*} (T : Finset 𝒮) (u : 𝒮 → ℕ) (K : ℕ) :
    ∃ u' : 𝒮 → ℕ, (∀ s ∈ T, u' s ≤ u s) ∧ (∀ s ∉ T, u' s = u s) ∧
      ∑ s ∈ T, u' s = min (∑ s ∈ T, u s) K := by
  classical
  induction T using Finset.induction_on generalizing K with
  | empty => exact ⟨u, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ ↦ rfl, by simp⟩
  | @insert a T ha ih =>
    let r : ℕ := min (u a) K
    obtain ⟨u₀, hle₀, hout₀, hsum₀⟩ := ih (K - r)
    refine ⟨fun s ↦ if s = a then r else u₀ s, ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hsT
      · simp only [↓reduceIte]
        exact min_le_left (u s) K
      · have hne : s ≠ a := fun h ↦ ha (h ▸ hsT)
        simp only [hne, ↓reduceIte]
        exact hle₀ s hsT
    · intro s hs
      rw [Finset.mem_insert, not_or] at hs
      simp only [hs.1, ↓reduceIte]
      exact hout₀ s hs.2
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsub : ∑ s ∈ T, (if s = a then r else u₀ s) = ∑ s ∈ T, u₀ s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ a := fun h ↦ ha (h ▸ hs)
        simp [hne]
      simp only [↓reduceIte, hsub, hsum₀]
      dsimp only [r]
      omega

section PoolingTransfer

variable {𝒮 : Type*} [Fintype 𝒮]

/-- Integer budget shift lemma: transferring dedicated capacity budget `K₁` down to `K₂ ≤ K₁`
while increasing shared capacity budget from `Q₁` to `Q₂` with `K₁ + Q₁ ≤ K₂ + Q₂` preserves
feasibility of any `(u, q, v)` via a trimmed integer allocation `u' ≤ u` and boosted shared
allocation `q' ≥ q`. -/
theorem exists_pooling_transfer_of_budget_shift {u : 𝒮 → ℕ} {K₁ K₂ Q₁ Q₂ : ℕ}
    (hu : ∑ s, u s ≤ K₁) (hK : K₂ ≤ K₁) (hKQ : K₁ + Q₁ ≤ K₂ + Q₂)
    {D q v : 𝒮 → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hD : ∀ s, D s ≤ (u s : ℝ) + q s + v s)
    (hqQ : ∑ s, q s ≤ (Q₁ : ℝ)) :
    ∃ (u' : 𝒮 → ℕ) (q' : 𝒮 → ℝ),
      ∑ s, u' s ≤ K₂ ∧ (∀ s, 0 ≤ q' s) ∧ (∀ s, D s ≤ (u' s : ℝ) + q' s + v s) ∧
      ∑ s, q' s ≤ (Q₂ : ℝ) := by
  obtain ⟨u', hle, _, hsum⟩ := exists_nat_le_sum_eq_min_of_finset Finset.univ u K₂
  refine ⟨u', fun s ↦ q s + ((u s : ℝ) - (u' s : ℝ)), ?_, ?_, ?_, ?_⟩
  · rw [hsum]
    exact min_le_right _ K₂
  · intro s
    have hus : (u' s : ℝ) ≤ (u s : ℝ) := Nat.cast_le.mpr (hle s (Finset.mem_univ s))
    linarith [hq0 s]
  · intro s
    linarith [hD s]
  · have hsum_diff : ∑ s, (q s + ((u s : ℝ) - (u' s : ℝ))) =
        (∑ s, q s) + ((∑ s, u s : ℕ) : ℝ) - ((∑ s, u' s : ℕ) : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_sum]
      ring
    rw [hsum_diff, hsum]
    rcases le_total (∑ s, u s) K₂ with hSK₂ | hK₂S
    · rw [min_eq_left hSK₂]
      have hQ₁₂ : Q₁ ≤ Q₂ := by omega
      have hQ_real : (Q₁ : ℝ) ≤ (Q₂ : ℝ) := Nat.cast_le.mpr hQ₁₂
      linarith
    · rw [min_eq_right hK₂S]
      have hK_real : (K₁ : ℝ) + (Q₁ : ℝ) ≤ (K₂ : ℝ) + (Q₂ : ℝ) := by exact_mod_cast hKQ
      have hu_real : ((∑ s, u s : ℕ) : ℝ) ≤ (K₁ : ℝ) := Nat.cast_le.mpr hu
      linarith

/-- Transfer of `IsPoolingFeasible` residual demand problems under an integer budget shift
`K₂ ≤ K₁`, `K₁ + Q₁ ≤ K₂ + Q₂`. -/
theorem exists_isPoolingFeasible_of_budget_shift {u : 𝒮 → ℕ} {K₁ K₂ Q₁ Q₂ : ℕ}
    (hu : ∑ s, u s ≤ K₁) (hK : K₂ ≤ K₁) (hKQ : K₁ + Q₁ ≤ K₂ + Q₂)
    {D q v : 𝒮 → ℝ} (h : IsPoolingFeasible (fun s ↦ D s - (u s : ℝ)) (Q₁ : ℝ) q v) :
    ∃ (u' : 𝒮 → ℕ) (q' : 𝒮 → ℝ),
      ∑ s, u' s ≤ K₂ ∧ IsPoolingFeasible (fun s ↦ D s - (u' s : ℝ)) (Q₂ : ℝ) q' v := by
  have hD : ∀ s, D s ≤ (u s : ℝ) + q s + v s := fun s ↦ by linarith [h.le_add s]
  obtain ⟨u', q', hu', hq'0, hD', hq'Q⟩ :=
    exists_pooling_transfer_of_budget_shift hu hK hKQ h.pool_nonneg hD h.sum_pool_le
  refine ⟨u', q', hu', hq'0, h.surge_nonneg, fun s ↦ by linarith [hD' s], hq'Q⟩

/-- Monotonicity under increased sharing fraction `0 ≤ α₁ ≤ α₂ ≤ 1` for a total integer budget
`M : ℕ`: any allocation `(u, q, v)` feasible at sharing fraction `α₁` transfers to a feasible
allocation `(u', q', v)` with the same surge vector `v` at sharing fraction `α₂`. -/
theorem exists_pooling_transfer_of_sharing_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (M : ℕ) {u : 𝒮 → ℕ} (hu : ∑ s, u s ≤ ⌈(1 - α₁) * (M : ℝ)⌉₊)
    {D q v : 𝒮 → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hD : ∀ s, D s ≤ (u s : ℝ) + q s + v s)
    (hqQ : ∑ s, q s ≤ (⌊α₁ * (M : ℝ)⌋₊ : ℝ)) :
    ∃ (u' : 𝒮 → ℕ) (q' : 𝒮 → ℝ),
      ∑ s, u' s ≤ ⌈(1 - α₂) * (M : ℝ)⌉₊ ∧ (∀ s, 0 ≤ q' s) ∧
      (∀ s, D s ≤ (u' s : ℝ) + q' s + v s) ∧ ∑ s, q' s ≤ (⌊α₂ * (M : ℝ)⌋₊ : ℝ) := by
  have hK : ⌈(1 - α₂) * (M : ℝ)⌉₊ ≤ ⌈(1 - α₁) * (M : ℝ)⌉₊ := by
    refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M))
    linarith
  have hsplit₁ : ⌈(1 - α₁) * (M : ℝ)⌉₊ + ⌊α₁ * (M : ℝ)⌋₊ = M :=
    natCeil_one_sub_mul_add_natFloor_mul hα₁ (hα.trans hα₂) M
  have hsplit₂ : ⌈(1 - α₂) * (M : ℝ)⌉₊ + ⌊α₂ * (M : ℝ)⌋₊ = M :=
    natCeil_one_sub_mul_add_natFloor_mul (hα₁.trans hα) hα₂ M
  exact exists_pooling_transfer_of_budget_shift hu hK (by omega) hq0 hD hqQ

end PoolingTransfer

end BudgetRedistribution

end Optimization
