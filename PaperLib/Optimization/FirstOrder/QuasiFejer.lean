module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Tactic.Linarith

/-!
# Quasi-Fejér Monotone Scalar Sequences

Deterministic convergence and boundedness criteria for real sequences $(\alpha_k)_{k \ge 0}$
satisfying the quasi-Fejér (summable-perturbation monotone) recurrence
$\alpha_{k + 1} \le \alpha_k + \eta_k$ with $\eta_k \ge 0$ and
$\sum_{k = 0}^{\infty} \eta_k < \infty$:

1. **Finite-horizon telescoping**: $\alpha_k \le \alpha_l + \sum_{j = l}^{k - 1} \eta_j$ for all
   $l \le k$.
2. **Global upper boundedness**:
   $\sup_{k \ge 0} \alpha_k \le \alpha_0 + \sum_{j = 0}^{\infty} \eta_j < \infty$.
3. **Tail limit superior bound**: if $(\alpha_k)$ is bounded below, then
   $\limsup_{k \to \infty} \alpha_k \le \alpha_l + \sum_{j = 0}^{\infty} \eta_{l + j}$ for every
   $l \in \mathbb{N}$.
4. **Robbins–Siegmund deterministic convergence**: every lower-bounded quasi-Fejér scalar sequence
   converges to a finite real limit $L \in \mathbb{R}$, with $L \ge 0$ when $\alpha_k \ge 0$.
5. **Non-vacuity and sharpness witnesses**: concrete geometric-perturbation witness and
   non-summable perturbation divergence witness showing necessity of summability.

## Main declarations

- `Optimization.le_add_sum_Ico_of_quasiFejer`
- `Optimization.bddAbove_of_quasiFejer`
- `Optimization.limsup_le_add_tsum_of_quasiFejer`
- `Optimization.tendsto_of_quasiFejer`
- `Optimization.tendsto_of_nonneg_quasiFejer`
- `Optimization.quasiFejer_geometric_witness`
- `Optimization.not_bddAbove_of_non_summable_quasiFejer`

## References

* Stephan Dempe, Joydeep Dutta, Tanushree Pandit, K. S. Mallikarjuna Rao, *A simple algorithm
  for the simple bilevel programming (SBP) problem*, arXiv:2504.12168 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization

open Filter Set Topology

/-! ### Finite-horizon telescoping and upper boundedness -/

/-- Finite-horizon telescoping bound for a quasi-Fejér scalar sequence: if
`α (k + 1) ≤ α k + η k` for all `k` and `l ≤ k`, then `α k ≤ α l + ∑ j ∈ Finset.Ico l k, η j`. -/
theorem le_add_sum_Ico_of_quasiFejer {α η : ℕ → ℝ}
    (hstep : ∀ k, α (k + 1) ≤ α k + η k) {l k : ℕ} (hlk : l ≤ k) :
    α k ≤ α l + ∑ j ∈ Finset.Ico l k, η j := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ m hlm ih =>
    rw [Finset.sum_Ico_succ_top hlm]
    linarith [hstep m]

/-- Any real sequence satisfying `α (k + 1) ≤ α k + η k` with `0 ≤ η k` and `Summable η` is
bounded above (by `α 0 + ∑' j, η j`). -/
theorem bddAbove_of_quasiFejer {α η : ℕ → ℝ}
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hstep : ∀ k, α (k + 1) ≤ α k + η k) :
    BddAbove (Set.range α) := by
  refine ⟨α 0 + ∑' j, η j, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := le_add_sum_Ico_of_quasiFejer hstep (Nat.zero_le k)
  have h2 := Summable.sum_le_tsum (Finset.Ico 0 k) (fun j _ ↦ hη_nonneg j) hη_sum
  linarith

/-! ### Limit superior tail bound and convergence -/

private lemma isBoundedUnder_le_of_bddAbove {α : ℕ → ℝ} (h : BddAbove (Set.range α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop α := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ hM ⟨k, rfl⟩)⟩

private lemma isBoundedUnder_ge_of_bddBelow {α : ℕ → ℝ} (h : BddBelow (Set.range α)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop α := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ hm ⟨k, rfl⟩)⟩

/-- Tail limit superior estimate for a lower-bounded quasi-Fejér sequence: for every `l : ℕ`,
`Filter.limsup α Filter.atTop ≤ α l + ∑' j, η (l + j)`. -/
theorem limsup_le_add_tsum_of_quasiFejer {α η : ℕ → ℝ}
    (hα_bdd : BddBelow (Set.range α)) (hη_nonneg : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hstep : ∀ k, α (k + 1) ≤ α k + η k) (l : ℕ) :
    Filter.limsup α Filter.atTop ≤ α l + ∑' j, η (l + j) := by
  have hshift_sum : Summable (fun j ↦ η (l + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff l).mpr hη_sum
  have hev : ∀ᶠ k in Filter.atTop, α k ≤ α l + ∑' j, η (l + j) := by
    refine Filter.eventually_atTop.mpr ⟨l, fun k hlk ↦ ?_⟩
    have h1 := le_add_sum_Ico_of_quasiFejer hstep hlk
    rw [Finset.sum_Ico_eq_sum_range] at h1
    have h2 := Summable.sum_le_tsum (Finset.range (k - l)) (fun j _ ↦ hη_nonneg (l + j)) hshift_sum
    linarith
  exact Filter.limsup_le_of_le (isBoundedUnder_ge_of_bddBelow hα_bdd).isCoboundedUnder_le hev

/-- Deterministic Robbins–Siegmund convergence theorem: if `BddBelow (Set.range α)`, `0 ≤ η k`,
`Summable η`, and `α (k + 1) ≤ α k + η k` for all `k`, then `α` converges to a finite limit. -/
theorem tendsto_of_quasiFejer {α η : ℕ → ℝ}
    (hα_bdd : BddBelow (Set.range α)) (hη_nonneg : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hstep : ∀ k, α (k + 1) ≤ α k + η k) :
    ∃ L, Filter.Tendsto α Filter.atTop (nhds L) := by
  refine ⟨Filter.limsup α Filter.atTop, ?_⟩
  have hbdd_above := isBoundedUnder_le_of_bddAbove (bddAbove_of_quasiFejer hη_nonneg hη_sum hstep)
  have hbdd_below := isBoundedUnder_ge_of_bddBelow hα_bdd
  have htail : Filter.Tendsto (fun l ↦ ∑' j, η (l + j)) Filter.atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add η
  have hsub_tendsto :
      Filter.Tendsto (fun l ↦ Filter.limsup α Filter.atTop - ∑' j, η (l + j))
        Filter.atTop (nhds (Filter.limsup α Filter.atTop)) := by
    simpa using tendsto_const_nhds.sub htail
  obtain ⟨φ, hφ_liminf, hφ_atTop⟩ :=
    exists_seq_tendsto_liminf hbdd_above.isCoboundedUnder_ge hbdd_below
  have hle_liminf : Filter.limsup α Filter.atTop ≤ Filter.liminf α Filter.atTop := by
    refine le_of_tendsto_of_tendsto' (hsub_tendsto.comp hφ_atTop) hφ_liminf fun n ↦ ?_
    have hls := limsup_le_add_tsum_of_quasiFejer hα_bdd hη_nonneg hη_sum hstep (φ n)
    dsimp only [Function.comp_apply]
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hle_liminf le_rfl hbdd_above hbdd_below

/-- Nonnegative quasi-Fejér convergence corollary: if `0 ≤ α k`, `0 ≤ η k`, `Summable η`, and
`α (k + 1) ≤ α k + η k` for all `k`, then `α` converges to a nonnegative limit `L ≥ 0`. -/
theorem tendsto_of_nonneg_quasiFejer {α η : ℕ → ℝ}
    (hα_nonneg : ∀ k, 0 ≤ α k) (hη_nonneg : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hstep : ∀ k, α (k + 1) ≤ α k + η k) :
    ∃ L, 0 ≤ L ∧ Filter.Tendsto α Filter.atTop (nhds L) := by
  have hα_bdd : BddBelow (Set.range α) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hα_nonneg k⟩
  obtain ⟨L, hL⟩ := tendsto_of_quasiFejer hα_bdd hη_nonneg hη_sum hstep
  exact ⟨L, ge_of_tendsto' hL hα_nonneg, hL⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the strictly increasing sequence `α k = 2 - (1 / 2) ^ k` with geometric
perturbation `η k = (1 / 2) ^ (k + 1)` satisfies all hypotheses of
`Optimization.tendsto_of_nonneg_quasiFejer` and converges to `2`. -/
theorem quasiFejer_geometric_witness :
    let α : ℕ → ℝ := fun k ↦ 2 - (1 / 2 : ℝ) ^ k
    let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ η k) ∧ Summable η ∧
      (∀ k, α (k + 1) ≤ α k + η k) ∧ Filter.Tendsto α Filter.atTop (nhds 2) := by
  dsimp only
  refine ⟨fun k ↦ ?_, fun k ↦ by positivity, ?_, fun k ↦ ?_, ?_⟩
  · have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  · have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    linarith
  · simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))

/-- Sharpness witness showing that summability of `η` cannot be omitted: for `α k = k` and
`η k = 1`, `α` is bounded below and satisfies `α (k + 1) ≤ α k + η k` with `0 ≤ η k`, yet
`Set.range α` is not bounded above. -/
theorem not_bddAbove_of_non_summable_quasiFejer :
    ∃ α η : ℕ → ℝ, BddBelow (Set.range α) ∧ (∀ k, 0 ≤ η k) ∧
      (∀ k, α (k + 1) ≤ α k + η k) ∧ ¬ BddAbove (Set.range α) := by
  refine ⟨fun k ↦ (k : ℝ), fun _ ↦ 1, ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩,
    fun _ ↦ zero_le_one, fun k ↦ by push_cast; linarith, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  linarith [hM ⟨k, rfl⟩]

end Optimization
