module

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.Combinatorial.Greedy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Greedy Submodular Maximization

Formalization of the Mirzasoleiman–Badanidiyuru–Karbasi–Vondrák–Krause (`AAAI 2015`)
Stochastic Greedy algorithm for maximizing a normalized, monotone nondecreasing submodular
set function under a cardinality constraint $\lvert S \rvert \le K$:

1. **Subset sampling distribution (`Optimization.stochasticGreedyStepPMF`,
   `Optimization.stochasticGreedyPMF`)**: at step $i$ from current subset $S \subseteq D$, draw a
   uniform random subset $R$ of size $\min(r, \lvert D \setminus S \rvert)$ without replacement
   from the remaining pool $D \setminus S$, and adjoin an element $e \in R$ maximizing the score.
2. **Hitting-probability and expected step-gain lemmas**:
   `Optimization.card_powersetCard_sdiff_div_le`, `Optimization.hit_prob_ge_one_sub_eps`,
   `Optimization.convex_eps_pow_le`, and `Optimization.expected_stochasticGreedyStep_gain`.
3. **Expected $(1 - 1/e - \varepsilon)$ approximation guarantee
   (`Optimization.stochasticGreedy_approx`)**: when $f : \mathrm{Finset}\ E \to \mathbb{R}$ is
   normalized, monotone, and submodular, $1 \le K$, $T \subseteq D$ satisfies $\lvert T \rvert \le
   K$, $\varepsilon \in (0, 1)$, and $(|D| / K) \log(1/\varepsilon) \le r$, $K$ iterations satisfy
   $(1 - 1/e - \varepsilon) f(T) \le \mathbb{E}[f(S_K)]$.
4. **Nontrivial `Fin 3` and `Fin 2` witnesses**: explicit positive gain witness on `Fin 3` and
   sharpness counterexample showing that $r = 0$ fails the approximation ratio.

## Main declarations

* `Optimization.uniformFinsetPMF`, `Optimization.uniformFinsetPMF_expect`.
* `Optimization.stochasticGreedyStepPMF`, `Optimization.stochasticGreedyPMF`,
  `Optimization.stochasticGreedyExpected`.
* `Optimization.stochasticGreedyStepPMF_supported_props`,
  `Optimization.stochasticGreedyPMF_supported_card_le`,
  `Optimization.stochasticGreedyPMF_supported_subset`.
* `Optimization.card_powersetCard_sdiff_div_le`, `Optimization.hit_prob_ge_one_sub_eps`,
  `Optimization.expected_stochasticGreedyStep_gain`.
* `Optimization.stochasticGreedy_approx_raw`, `Optimization.stochasticGreedy_approx`.
* `Optimization.exists_stochasticGreedy_witness_fin_three`,
  `Optimization.exists_stochasticGreedy_zero_sample_fails_fin_two`.

## References

* Ege C. Kaya, Abolfazl Hashemi, *Localized Distributional Robustness in Submodular Multi-Task
  Subset Selection*, arXiv:2404.03759 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace Optimization

/-! ### Uniform subset sampling and Stochastic Greedy Markov chain -/

section Defs

variable {E : Type*} [DecidableEq E]

/-- Uniform probability mass function on a nonempty finite set `cands : Finset α`, constructed via
`PMF.ofFinset`. -/
@[expose] noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (cands : Finset α)
    (hc : cands.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ cands then (cands.card : ℝ≥0∞)⁻¹ else 0) cands
    (by
      have hne : cands.card ≠ 0 := hc.card_pos.ne'
      calc
        ∑ a ∈ cands, (if a ∈ cands then (cands.card : ℝ≥0∞)⁻¹ else 0)
            = ∑ _a ∈ cands, (cands.card : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun a ha ↦ by simp [ha]
        _ = cands.card • (cands.card : ℝ≥0∞)⁻¹ := Finset.sum_const _
        _ = (cands.card : ℝ≥0∞) * (cands.card : ℝ≥0∞)⁻¹ := nsmul_eq_mul _ _
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
    (fun a ha ↦ by simp [ha])

/-- Definitional formula for `Optimization.uniformFinsetPMF`. -/
theorem uniformFinsetPMF_def {α : Type*} [DecidableEq α] (cands : Finset α)
    (hc : cands.Nonempty) :
    uniformFinsetPMF cands hc =
      PMF.ofFinset (fun a ↦ if a ∈ cands then (cands.card : ℝ≥0∞)⁻¹ else 0) cands
        (by
          have hne : cands.card ≠ 0 := hc.card_pos.ne'
          calc
            ∑ a ∈ cands, (if a ∈ cands then (cands.card : ℝ≥0∞)⁻¹ else 0)
                = ∑ _a ∈ cands, (cands.card : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun a ha ↦ by simp [ha]
            _ = cands.card • (cands.card : ℝ≥0∞)⁻¹ := Finset.sum_const _
            _ = (cands.card : ℝ≥0∞) * (cands.card : ℝ≥0∞)⁻¹ := nsmul_eq_mul _ _
            _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
        (fun a ha ↦ by simp [ha]) := rfl

/-- Pointwise evaluation of `Optimization.uniformFinsetPMF`. -/
@[simp, grind =]
theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (cands : Finset α)
    (hc : cands.Nonempty) (a : α) :
    uniformFinsetPMF cands hc a = if a ∈ cands then (cands.card : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Real expectation of `h : α → ℝ` under `Optimization.uniformFinsetPMF cands hc` equals the
arithmetic average `(∑ a ∈ cands, h a) / cands.card`. -/
theorem uniformFinsetPMF_expect {α : Type*} [Fintype α] [DecidableEq α]
    (cands : Finset α) (hc : cands.Nonempty) (h : α → ℝ) :
    ∑ a : α, (uniformFinsetPMF cands hc a).toReal * h a = (∑ a ∈ cands, h a) / cands.card := by
  have hterm : ∀ a : α, (uniformFinsetPMF cands hc a).toReal * h a =
      if a ∈ cands then h a / cands.card else 0 := fun a ↦ by
    rw [uniformFinsetPMF_apply]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_div]

/-- One randomized step of Stochastic Greedy from current set `S` over ground pool `D`:
draws a uniform random subset `R ⊆ D \ S` of cardinality `min r (D \ S).card` without replacement
and adjoins `e ∈ R` maximizing `score e S` via `greedyPoolStep score R S`. -/
@[expose] noncomputable def stochasticGreedyStepPMF (score : E → Finset E → ℝ) (D : Finset E)
    (r : ℕ) (S : Finset E) : PMF (Finset E) :=
  let cands := (D \ S).powersetCard (min r (D \ S).card)
  (uniformFinsetPMF cands (Finset.powersetCard_nonempty.mpr (Nat.min_le_right r (D \ S).card))).map
    fun R ↦ greedyPoolStep score R S

/-- Definitional formula for `Optimization.stochasticGreedyStepPMF`. -/
theorem stochasticGreedyStepPMF_def (score : E → Finset E → ℝ) (D : Finset E) (r : ℕ)
    (S : Finset E) :
    stochasticGreedyStepPMF score D r S =
      (uniformFinsetPMF ((D \ S).powersetCard (min r (D \ S).card))
        (Finset.powersetCard_nonempty.mpr (Nat.min_le_right r (D \ S).card))).map
        fun R ↦ greedyPoolStep score R S := rfl

/-- The `k`-step Stochastic Greedy output distribution `stochasticGreedyPMF score D r k`,
defined recursively by `PMF.pure ∅` at `k = 0` and binding `stochasticGreedyStepPMF` at `k + 1`. -/
@[expose] noncomputable def stochasticGreedyPMF (score : E → Finset E → ℝ) (D : Finset E) (r : ℕ) :
    ℕ → PMF (Finset E)
  | 0 => PMF.pure ∅
  | k + 1 => (stochasticGreedyPMF score D r k).bind (stochasticGreedyStepPMF score D r)

/-- Base case of `Optimization.stochasticGreedyPMF`. -/
@[simp, grind =]
theorem stochasticGreedyPMF_zero (score : E → Finset E → ℝ) (D : Finset E) (r : ℕ) :
    stochasticGreedyPMF score D r 0 = PMF.pure ∅ := rfl

/-- Step recurrence for `Optimization.stochasticGreedyPMF`. -/
theorem stochasticGreedyPMF_succ (score : E → Finset E → ℝ) (D : Finset E) (r k : ℕ) :
    stochasticGreedyPMF score D r (k + 1) =
      (stochasticGreedyPMF score D r k).bind (stochasticGreedyStepPMF score D r) := rfl

/-- Expected objective value `∑ S, (stochasticGreedyPMF score D r k S).toReal * f S` of running
`k` steps of Stochastic Greedy. -/
@[expose] noncomputable def stochasticGreedyExpected [Fintype E] (f : Finset E → ℝ)
    (score : E → Finset E → ℝ) (D : Finset E) (r k : ℕ) : ℝ :=
  ∑ S : Finset E, (stochasticGreedyPMF score D r k S).toReal * f S

/-- Definitional formula for `Optimization.stochasticGreedyExpected`. -/
theorem stochasticGreedyExpected_def [Fintype E] (f : Finset E → ℝ) (score : E → Finset E → ℝ)
    (D : Finset E) (r k : ℕ) :
    stochasticGreedyExpected f score D r k =
      ∑ S : Finset E, (stochasticGreedyPMF score D r k S).toReal * f S := rfl

/-- Base evaluation `stochasticGreedyExpected f score D r 0 = f ∅`. -/
@[simp, grind =]
theorem stochasticGreedyExpected_zero [Fintype E] (f : Finset E → ℝ) (score : E → Finset E → ℝ)
    (D : Finset E) (r : ℕ) :
    stochasticGreedyExpected f score D r 0 = f ∅ := by
  classical
  rw [stochasticGreedyExpected_def, stochasticGreedyPMF_zero]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

end Defs

/-! ### Support invariants and expectation law along the Markov chain -/

section SupportAndExpectation

variable {E : Type*} [DecidableEq E]

/-- Every set in the support of `stochasticGreedyStepPMF score D r S` contains `S`, lies in `D` if
`S ⊆ D`, and has cardinality at most `S.card + 1`. -/
theorem stochasticGreedyStepPMF_supported_props (score : E → Finset E → ℝ) (D : Finset E) (r : ℕ)
    {S S' : Finset E} (hS' : S' ∈ (stochasticGreedyStepPMF score D r S).support) :
    S ⊆ S' ∧ S'.card ≤ S.card + 1 ∧ (S ⊆ D → S' ⊆ D) := by
  rw [stochasticGreedyStepPMF_def, PMF.mem_support_map_iff] at hS'
  obtain ⟨R, hR, rfl⟩ := hS'
  have hRD : R ⊆ D := by
    rw [PMF.mem_support_iff, uniformFinsetPMF_apply] at hR
    split_ifs at hR with hmem
    · exact (Finset.mem_powersetCard.mp hmem).1.trans Finset.sdiff_subset
    · exact absurd rfl hR
  refine ⟨subset_greedyPoolStep score R S, card_greedyPoolStep_le score R S, fun hSD ↦ ?_⟩
  by_cases hRne : R.Nonempty
  · obtain ⟨m, hmR, hm_eq, _⟩ := exists_mem_greedyPoolStep (score := score) (S := S) hRne
    rw [hm_eq]
    exact Finset.insert_subset_iff.mpr ⟨hRD hmR, hSD⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    rw [hRne, greedyPoolStep_of_empty]
    exact hSD

/-- Every set in the support of `stochasticGreedyPMF score D r k` is contained in `D` and has
cardinality at most `k`. -/
theorem stochasticGreedyPMF_supported_subset_and_card_le (score : E → Finset E → ℝ) (D : Finset E)
    (r : ℕ) :
    ∀ k (S : Finset E), S ∈ (stochasticGreedyPMF score D r k).support → S ⊆ D ∧ S.card ≤ k
  | 0, S, hS => by
    rw [stochasticGreedyPMF_zero, PMF.mem_support_pure_iff] at hS
    subst hS
    exact ⟨Finset.empty_subset D, le_rfl⟩
  | k + 1, S', hS' => by
    rw [stochasticGreedyPMF_succ, PMF.mem_support_bind_iff] at hS'
    obtain ⟨S, hS, hstep⟩ := hS'
    obtain ⟨hSD, hScard⟩ := stochasticGreedyPMF_supported_subset_and_card_le score D r k S hS
    obtain ⟨_, hcard', hsub'⟩ := stochasticGreedyStepPMF_supported_props score D r hstep
    exact ⟨hsub' hSD, hcard'.trans (Nat.add_le_add_right hScard 1)⟩

/-- Every set in the support of `stochasticGreedyPMF score D r k` is a subset of `D`. -/
theorem stochasticGreedyPMF_supported_subset (score : E → Finset E → ℝ) (D : Finset E) (r k : ℕ)
    {S : Finset E} (hS : S ∈ (stochasticGreedyPMF score D r k).support) : S ⊆ D :=
  (stochasticGreedyPMF_supported_subset_and_card_le score D r k S hS).1

/-- Every set in the support of `stochasticGreedyPMF score D r k` has cardinality at most `k`. -/
theorem stochasticGreedyPMF_supported_card_le (score : E → Finset E → ℝ) (D : Finset E) (r k : ℕ)
    {S : Finset E} (hS : S ∈ (stochasticGreedyPMF score D r k).support) : S.card ≤ k :=
  (stochasticGreedyPMF_supported_subset_and_card_le score D r k S hS).2

variable [Fintype E]

/-- Expectation of `g` under a finite `PMF.bind p K` equals
`∑ a, (p a).toReal * ∑ b, (K a b).toReal * g b`. -/
private lemma expect_bind_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (K : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind K) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (K a b).toReal * g b := by
  have hsum : ∀ b : β, ((p.bind K) b).toReal = ∑ a : α, (p a).toReal * (K a b).toReal :=
    fun b ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((K a).apply_ne_top b)]
      exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hsum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Expectation of `g` under `stochasticGreedyStepPMF score D r S` equals the uniform average of
`g (greedyPoolStep score R S)` over subsets `R ⊆ D \ S` of size `min r (D \ S).card`. -/
theorem expect_stochasticGreedyStepPMF (score : E → Finset E → ℝ) (D : Finset E) (r : ℕ)
    (S : Finset E) (g : Finset E → ℝ) :
    ∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * g S' =
      (∑ R ∈ (D \ S).powersetCard (min r (D \ S).card), g (greedyPoolStep score R S)) /
        ((D \ S).powersetCard (min r (D \ S).card)).card := by
  let cands := (D \ S).powersetCard (min r (D \ S).card)
  have hc : cands.Nonempty := Finset.powersetCard_nonempty.mpr (Nat.min_le_right r (D \ S).card)
  rw [stochasticGreedyStepPMF_def]
  change ∑ S' : Finset E, (((uniformFinsetPMF cands hc).map
    fun R ↦ greedyPoolStep score R S) S').toReal * g S' = _
  have hmap : ∀ S' : Finset E,
      (((uniformFinsetPMF cands hc).map fun R ↦ greedyPoolStep score R S) S').toReal =
        ∑ R : Finset E, if S' = greedyPoolStep score R S then
          ((uniformFinsetPMF cands hc) R).toReal else 0 := fun S' ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun R _ ↦ by
      split_ifs
      · exact (uniformFinsetPMF cands hc).apply_ne_top R
      · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ R : Finset E,
      (∑ S' : Finset E, (if S' = greedyPoolStep score R S then
        ((uniformFinsetPMF cands hc) R).toReal else 0) * g S') =
        ((uniformFinsetPMF cands hc) R).toReal * g (greedyPoolStep score R S) := fun R ↦ by
    simp [ite_mul, zero_mul]
  simp_rw [hinner]
  exact uniformFinsetPMF_expect cands hc fun R ↦ g (greedyPoolStep score R S)

/-- One-step expectation recurrence for `Optimization.stochasticGreedyExpected`. -/
theorem stochasticGreedyExpected_succ (f : Finset E → ℝ) (score : E → Finset E → ℝ)
    (D : Finset E) (r k : ℕ) :
    stochasticGreedyExpected f score D r (k + 1) - stochasticGreedyExpected f score D r k =
      ∑ S : Finset E, (stochasticGreedyPMF score D r k S).toReal *
        (∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * (f S' - f S)) := by
  rw [stochasticGreedyExpected_def, stochasticGreedyExpected_def, stochasticGreedyPMF_succ,
    expect_bind_eq]
  have hstep : ∀ S : Finset E,
      (∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * (f S' - f S)) =
        (∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * f S') -
          f S := fun S ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one (stochasticGreedyStepPMF score D r S), one_mul]
  simp_rw [hstep, mul_sub, Finset.sum_sub_distrib]

end SupportAndExpectation

/-! ### Combinatorial hitting probability and convex exponential bounds -/

section HittingAndConvexBounds

private lemma descFactorial_div_descFactorial_le {a M r : ℕ} (haM : a ≤ M) (hM : 0 < M) :
    ((M - a).descFactorial r : ℝ) / (M.descFactorial r : ℝ) ≤ (1 - (a : ℝ) / M) ^ r := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbase_nn : 0 ≤ 1 - (a : ℝ) / M := by
    rw [sub_nonneg, div_le_one hM_pos]
    exact_mod_cast haM
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hrM : M < r + 1
    · have h1 : (M - a).descFactorial (r + 1) = 0 :=
        Nat.descFactorial_of_lt ((Nat.sub_le M a).trans_lt hrM)
      rw [h1, Nat.cast_zero, zero_div]
      exact pow_nonneg hbase_nn _
    · have hrM_le : r + 1 ≤ M := Nat.le_of_not_lt hrM
      have hM_r_pos : 0 < M - r := Nat.sub_pos_of_lt hrM_le
      have hdesc_pos : (0 : ℝ) < M.descFactorial r := by
        exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_of_lt hrM_le)
      have hfac_le : ((M - a - r : ℕ) : ℝ) / ((M - r : ℕ) : ℝ) ≤ 1 - (a : ℝ) / M := by
        have hMr_pos : (0 : ℝ) < ((M - r : ℕ) : ℝ) := Nat.cast_pos.mpr hM_r_pos
        rw [div_le_iff₀ hMr_pos]
        by_cases har : M - a < r
        · have hzero : M - a - r = 0 := Nat.sub_eq_zero_of_le har.le
          rw [hzero, Nat.cast_zero]
          exact mul_nonneg hbase_nn hMr_pos.le
        · have hle : a + r ≤ M := by omega
          have hcast1 : ((M - a - r : ℕ) : ℝ) = (M : ℝ) - a - r := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub haM]
          have hcast2 : ((M - r : ℕ) : ℝ) = (M : ℝ) - r := by
            rw [Nat.cast_sub (Nat.le_of_lt hrM_le)]
          rw [hcast1, hcast2]
          have hsub : 0 ≤ (a : ℝ) * (r : ℝ) := mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg r)
          calc
            (M : ℝ) - a - r = (M - r : ℝ) - a := by ring
            _ ≤ (M - r : ℝ) - (a : ℝ) * ((M - r : ℝ) / M) := by
              have hdiv_le : (M - r : ℝ) / M ≤ 1 := by
                rw [div_le_one hM_pos]
                linarith [Nat.cast_nonneg (α := ℝ) r]
              have : (a : ℝ) * ((M - r : ℝ) / M) ≤ (a : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg a)
              linarith
            _ = (1 - (a : ℝ) / M) * (M - r : ℝ) := by field_simp [hM_pos.ne']
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm]
      have hleft_nn : 0 ≤ ((M - a - r : ℕ) : ℝ) / ((M - r : ℕ) : ℝ) := by positivity
      calc
        (((M - a - r : ℕ) : ℝ) / ((M - r : ℕ) : ℝ)) *
            (((M - a).descFactorial r : ℝ) / (M.descFactorial r : ℝ))
            ≤ (1 - (a : ℝ) / M) * ((1 - (a : ℝ) / M) ^ r) :=
          mul_le_mul hfac_le ih (by positivity) hbase_nn
        _ = (1 - (a : ℝ) / M) ^ (r + 1) := by rw [pow_succ']

/-- Exact combinatorial miss-probability bound for uniform without-replacement sampling:
`((M - a).choose r : ℝ) / (M.choose r : ℝ) ≤ (1 - (a : ℝ) / m) ^ r` whenever `a ≤ M ≤ m` and
`0 < M`. -/
theorem choose_sdiff_div_choose_le {a M m r : ℕ} (haM : a ≤ M) (hMm : M ≤ m) (hM : 0 < M) :
    ((M - a).choose r : ℝ) / (M.choose r : ℝ) ≤ (1 - (a : ℝ) / m) ^ r := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hM.trans_le hMm)
  have hr_fac_pos : (0 : ℝ) < ((Nat.factorial r : ℕ) : ℝ) := by positivity
  have hid : ∀ n : ℕ, (n.choose r : ℝ) = (n.descFactorial r : ℝ) / (Nat.factorial r : ℝ) :=
    fun n ↦ by
      have h := Nat.descFactorial_eq_factorial_mul_choose n r
      have hR : (n.descFactorial r : ℝ) = (Nat.factorial r : ℝ) * (n.choose r : ℝ) := by
        exact_mod_cast h
      rw [hR, mul_div_cancel_left₀ _ hr_fac_pos.ne']
  rw [hid (M - a), hid M, div_div_div_cancel_right₀ hr_fac_pos.ne']
  refine (descFactorial_div_descFactorial_le haM hM).trans ?_
  have h1 : 1 - (a : ℝ) / M ≤ 1 - (a : ℝ) / m := by
    have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    gcongr
  have h2 : 0 ≤ 1 - (a : ℝ) / M := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hM)]
    exact_mod_cast haM
  exact pow_le_pow_left₀ h2 h1 r

/-- Number of subsets in `pool.powersetCard r` disjoint from `A ⊆ pool` equals
`(pool.card - A.card).choose r`, so its fraction in `pool.powersetCard r` is at most
`(1 - (A.card : ℝ) / m) ^ r` whenever `pool.card ≤ m` and `pool.Nonempty`. -/
theorem card_powersetCard_sdiff_div_le {E : Type*} [DecidableEq E] {pool A : Finset E}
    (hAp : A ⊆ pool) {m : ℕ} (r : ℕ) (hpm : pool.card ≤ m) (hpool : pool.Nonempty) :
    ((pool \ A).powersetCard r).card / ((pool.powersetCard r).card : ℝ) ≤
      (1 - (A.card : ℝ) / m) ^ r := by
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAp]
  exact choose_sdiff_div_choose_le (Finset.card_le_card hAp) hpm hpool.card_pos

/-- By convexity of `x ↦ ε ^ x` on `[0, 1]` for `0 < ε`, `ε ^ x ≤ 1 - (1 - ε) * x` for
`x ∈ [0, 1]`. -/
theorem convex_eps_pow_le {ε x : ℝ} (hε0 : 0 < ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ε ^ x ≤ 1 - (1 - ε) * x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (Real.log ε * t)) :=
    convexOn_exp.comp_affineMap (LinearMap.mul ℝ ℝ (Real.log ε)).toAffineMap
  have hpt : Real.exp (Real.log ε * ((1 - x) • (0 : ℝ) + x • (1 : ℝ))) ≤
      (1 - x) • Real.exp (Real.log ε * 0) + x • Real.exp (Real.log ε * 1) :=
    hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hx1) hx0 (by ring)
  have hlhs : Real.exp (Real.log ε * ((1 - x) • (0 : ℝ) + x • (1 : ℝ))) = ε ^ x := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, Real.rpow_def_of_pos hε0]
  have hrhs : (1 - x) • Real.exp (Real.log ε * 0) + x • Real.exp (Real.log ε * 1) =
      1 - (1 - ε) * x := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, Real.exp_zero, Real.exp_log hε0]
    ring
  rw [hlhs, hrhs] at hpt
  exact hpt

/-- Exponential-tail hitting probability lower bound: when `1 ≤ K`, `0 < ε ≤ 1`,
`(m / K) * Real.log (1 / ε) ≤ r`, `A ⊆ pool`, `pool.card ≤ m`, `0 < pool.card`, `r ≤ pool.card`,
and `A.card ≤ K`, the fraction of `r`-subsets of `pool` intersecting `A` is at least
`(1 - ε) * (A.card : ℝ) / K`. -/
theorem hit_prob_ge_one_sub_eps {E : Type*} [DecidableEq E] {pool A : Finset E}
    (hAp : A ⊆ pool) {m r K : ℕ} (hK : 1 ≤ K) (hpm : pool.card ≤ m) (hpool : pool.Nonempty)
    (hrp : r ≤ pool.card) (hAK : A.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lb : ((m : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    (1 - ε) * (A.card : ℝ) / K ≤
      (((pool.powersetCard r).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
        ((pool.powersetCard r).card : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hpool.card_pos.trans_le hpm)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpart : (pool.powersetCard r).filter (fun R ↦ (R ∩ A).Nonempty) ∪
      (pool \ A).powersetCard r = pool.powersetCard r := by
    ext R
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro (⟨hR, _⟩ | ⟨⟨hRp, _⟩, hRc⟩)
      · exact hR
      · exact ⟨hRp, hRc⟩
    · intro hR
      by_cases hhit : (R ∩ A).Nonempty
      · exact Or.inl ⟨hR, hhit⟩
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hhit
        exact Or.inr ⟨⟨hR.1, hhit⟩, hR.2⟩
  have hdisj : Disjoint ((pool.powersetCard r).filter fun R ↦ (R ∩ A).Nonempty)
      ((pool \ A).powersetCard r) := by
    rw [Finset.disjoint_left]
    intro R hhit hmiss
    rw [Finset.mem_filter] at hhit
    rw [Finset.mem_powersetCard, Finset.subset_sdiff] at hmiss
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hhit.2 hmiss.1.2
  have hcard_sum : ((pool.powersetCard r).filter fun R ↦ (R ∩ A).Nonempty).card +
      ((pool \ A).powersetCard r).card = (pool.powersetCard r).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hcands_pos : (0 : ℝ) < (pool.powersetCard r).card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr hrp).card_pos
  have hsplit : (((pool.powersetCard r).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
      ((pool.powersetCard r).card : ℝ) =
      1 - (((pool \ A).powersetCard r).card : ℝ) / ((pool.powersetCard r).card : ℝ) := by
    have hsumR : (((pool.powersetCard r).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) +
        (((pool \ A).powersetCard r).card : ℝ) = ((pool.powersetCard r).card : ℝ) := by
      exact_mod_cast hcard_sum
    field_simp [hcands_pos.ne']
    linarith
  have hmiss := card_powersetCard_sdiff_div_le hAp r hpm hpool
  have hexp_bound : (1 - (A.card : ℝ) / m) ^ r ≤ ε ^ ((A.card : ℝ) / K) := by
    have h1 : 1 - (A.card : ℝ) / m ≤ Real.exp (-((A.card : ℝ) / m)) := by
      linarith [Real.add_one_le_exp (-((A.card : ℝ) / m))]
    have h1_nn : 0 ≤ 1 - (A.card : ℝ) / m := by
      rw [sub_nonneg, div_le_one hm_pos]
      exact_mod_cast (Finset.card_le_card hAp).trans hpm
    have hpow : (1 - (A.card : ℝ) / m) ^ r ≤ (Real.exp (-((A.card : ℝ) / m))) ^ r :=
      pow_le_pow_left₀ h1_nn h1 r
    have hexp_pow : (Real.exp (-((A.card : ℝ) / m))) ^ r =
        Real.exp (-((r : ℝ) * (A.card : ℝ) / m)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    have hlog_nn : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hcoef_le : ((A.card : ℝ) / K) * Real.log (1 / ε) ≤ (r : ℝ) * (A.card : ℝ) / m := by
      have ha_nn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      calc
        ((A.card : ℝ) / K) * Real.log (1 / ε) =
            (A.card : ℝ) * (((m : ℝ) / K) * Real.log (1 / ε)) / m := by
          field_simp [hm_pos.ne', hK_pos.ne']
        _ ≤ (A.card : ℝ) * (r : ℝ) / m := by gcongr
        _ = (r : ℝ) * (A.card : ℝ) / m := by ring
    have hrhs_eq : Real.exp (-(((A.card : ℝ) / K) * Real.log (1 / ε))) =
        ε ^ ((A.card : ℝ) / K) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, mul_comm, Real.rpow_def_of_pos hε0]
    exact hpow.trans (hexp_pow ▸ (Real.exp_le_exp.mpr (neg_le_neg hcoef_le)).trans_eq hrhs_eq)
  have hconv : ε ^ ((A.card : ℝ) / K) ≤ 1 - (1 - ε) * ((A.card : ℝ) / K) :=
    convex_eps_pow_le hε0 (div_nonneg (Nat.cast_nonneg _) hK_pos.le)
      ((div_le_one hK_pos).mpr (by exact_mod_cast hAK))
  rw [hsplit]
  have hmul : (1 - ε) * (A.card : ℝ) / K = (1 - ε) * ((A.card : ℝ) / K) := by ring
  linarith [hmiss.trans (hexp_bound.trans hconv)]

/-- Convexity bound `Real.exp (-(1 - ε)) ≤ Real.exp (-1) + ε` for `ε ∈ [0, 1]`. -/
theorem exp_neg_one_sub_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (-(1 - ε)) ≤ Real.exp (-1) + ε := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-1) * Real.exp t) :=
    convexOn_exp.smul (Real.exp_pos (-1)).le
  have hpt : Real.exp (-1) * Real.exp ((1 - ε) • (0 : ℝ) + ε • (1 : ℝ)) ≤
      (1 - ε) • (Real.exp (-1) * Real.exp 0) + ε • (Real.exp (-1) * Real.exp 1) :=
    hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hε1) hε0 (by ring)
  have hlhs : Real.exp (-1) * Real.exp ((1 - ε) • (0 : ℝ) + ε • (1 : ℝ)) =
      Real.exp (-(1 - ε)) := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, ← Real.exp_add]
    ring_nf
  have hterm1 : (1 - ε) • (Real.exp (-1) * Real.exp 0) ≤ Real.exp (-1) := by
    rw [smul_eq_mul, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)
  have hterm2 : ε • (Real.exp (-1) * Real.exp 1) = ε := by
    rw [smul_eq_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hlhs] at hpt
  linarith

end HittingAndConvexBounds

/-! ### Expected one-step gain via Chebyshev's sum inequality and main theorem -/

section MainTheorem

variable {E : Type*} [DecidableEq E]

/-- **Expected one-step greedy gain over a random `r`-subset of `pool`**:
if `A ⊆ pool` is nonempty, `1 ≤ rEff ≤ pool.card`, and `g : E → ℝ`, then
the average over `R ∈ pool.powersetCard rEff` of `max_{e ∈ R} (max (g e) 0)` is at least
`hitProb * (∑ e ∈ A, g e) / A.card`, where `hitProb = #{R ∈ cands | (R ∩ A).Nonempty} / #cands`.
Proven by partitioning hitting subsets by their earliest (highest-value) hit along an antitone
ordering of `A` and applying Chebyshev's sum inequality. -/
private lemma avg_max_ge_hit_prob_mul_avg {pool A : Finset E} (hAp : A ⊆ pool) (hAne : A.Nonempty)
    {rEff : ℕ} (hr1 : 1 ≤ rEff) (hrp : rEff ≤ pool.card) (g : E → ℝ) :
    ((((pool.powersetCard rEff).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
        ((pool.powersetCard rEff).card : ℝ)) *
        ((∑ e ∈ A, g e) / (A.card : ℝ)) ≤
      (∑ R ∈ pool.powersetCard rEff,
        if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) /
          ((pool.powersetCard rEff).card : ℝ) := by
  let cands := pool.powersetCard rEff
  have hc_pos : (0 : ℝ) < cands.card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr hrp).card_pos
  have ha_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone (fun a : ↥A ↦ g a.val)
  let σ : Fin A.card ≃ ↥A := (finCongr (Fintype.card_coe A).symm).trans σ₀
  have hσ_anti : Antitone (fun i : Fin A.card ↦ g (σ i).val) :=
    fun i j hij ↦ hσ₀ (show (finCongr (Fintype.card_coe A).symm i) ≤
      (finCongr (Fintype.card_coe A).symm j) from hij)
  let elem : Fin A.card → E := fun i ↦ (σ i).val
  have helem_mem : ∀ i, elem i ∈ A := fun i ↦ (σ i).property
  have helem_inj : Function.Injective elem := fun i j hij ↦
    σ.injective (Subtype.ext hij)
  let B : Fin A.card → Finset (Finset E) := fun j ↦
    cands.filter fun R ↦ elem j ∈ R ∧ ∀ i : Fin A.card, i < j → elem i ∉ R
  have hB_sub : ∀ j, B j ⊆ cands := fun j ↦ Finset.filter_subset _ _
  have hB_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro R h1 h2
    rw [Finset.mem_filter] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h2.2.2 j₁ hlt h1.2.1
    · exact h1.2.2 j₂ hlt h2.2.1
  have hB_biUnion : (Finset.univ : Finset (Fin A.card)).biUnion B =
      cands.filter fun R ↦ (R ∩ A).Nonempty := by
    ext R
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, B]
    constructor
    · rintro ⟨j, hRc, hjR, _⟩
      exact ⟨hRc, ⟨elem j, Finset.mem_inter.mpr ⟨hjR, helem_mem j⟩⟩⟩
    · rintro ⟨hRc, ⟨e, he⟩⟩
      obtain ⟨heR, heA⟩ := Finset.mem_inter.mp he
      let Sidx : Finset (Fin A.card) := Finset.univ.filter fun i ↦ elem i ∈ R
      have hSidx_ne : Sidx.Nonempty := by
        refine ⟨σ.symm ⟨e, heA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [elem] using heR
      let j₀ := Sidx.min' hSidx_ne
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem Sidx hSidx_ne)
      refine ⟨j₀, hRc, hj₀_mem.2, fun i hi hmem ↦ ?_⟩
      have hi_mem : i ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      exact (Nat.not_lt_of_ge (Finset.min'_le Sidx i hi_mem)) hi
  have hB_card_eq : ∀ j : Fin A.card,
      (B j).card = (pool.card - (j.val + 1)).choose (rEff - 1) := fun j ↦ by
    let pref : Finset E := (Finset.univ.filter fun i : Fin A.card ↦ i ≤ j).image elem
    have hpref_sub : pref ⊆ pool := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact hAp (helem_mem i)
    have hpref_card : pref.card = j.val + 1 := by
      rw [Finset.card_image_of_injective _ helem_inj]
      have hfilt : (Finset.univ.filter fun i : Fin A.card ↦ i ≤ j) = Finset.Iic j := by
        ext i; simp
      rw [hfilt, Fin.card_Iic]
    have hbij : B j = ((pool \ pref).powersetCard (rEff - 1)).image (insert (elem j)) := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_sdiff,
        B, cands]
      constructor
      · rintro ⟨⟨hRpool, hRcard⟩, hjR, hprev⟩
        refine ⟨R.erase (elem j), ⟨⟨(Finset.erase_subset _ _).trans hRpool, ?_⟩, ?_⟩,
          Finset.insert_erase hjR⟩
        · rw [Finset.disjoint_left]
          intro x hx hxpref
          rw [Finset.mem_erase] at hx
          rw [Finset.mem_image] at hxpref
          obtain ⟨i, hi, rfl⟩ := hxpref
          rw [Finset.mem_filter] at hi
          rcases eq_or_lt_of_le hi.2 with rfl | hlt
          · exact hx.1 rfl
          · exact hprev i hlt hx.2
        · rw [Finset.card_erase_of_mem hjR, hRcard]
      · rintro ⟨R₀, ⟨⟨hR₀pool, hR₀disj⟩, hR₀card⟩, rfl⟩
        have hj_pref : elem j ∈ pref :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
        have hjR₀ : elem j ∉ R₀ := fun hmem ↦ Finset.disjoint_left.mp hR₀disj hmem hj_pref
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hAp (helem_mem j), hR₀pool⟩, ?_⟩,
          Finset.mem_insert_self _ _, fun i hi himem ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hjR₀, hR₀card]
          omega
        · rw [Finset.mem_insert] at himem
          rcases himem with heq | hmem
          · exact hi.ne (helem_inj heq)
          · exact Finset.disjoint_left.mp hR₀disj hmem
              (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.le⟩, rfl⟩)
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hpref_sub, hpref_card]
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_sdiff] at hR₁ hR₂
      have hj_pref : elem j ∈ pref :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
      have h1 : elem j ∉ R₁ := fun hm ↦ Finset.disjoint_left.mp hR₁.1.2 hm hj_pref
      have h2 : elem j ∉ R₂ := fun hm ↦ Finset.disjoint_left.mp hR₂.1.2 hm hj_pref
      have heq' := congrArg (fun S ↦ S.erase (elem j)) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using heq'
  have hB_anti : Antitone (fun j : Fin A.card ↦ ((B j).card : ℝ)) := by
    intro j₁ j₂ hj
    dsimp only
    rw [hB_card_eq j₁, hB_card_eq j₂]
    exact_mod_cast Nat.choose_le_choose (rEff - 1)
      (Nat.sub_le_sub_left (Nat.add_le_add_right hj 1) pool.card)
  have hcheb : (A.card : ℝ) * ∑ j : Fin A.card, ((B j).card : ℝ) * g (elem j) ≥
      (∑ j : Fin A.card, ((B j).card : ℝ)) * ∑ j : Fin A.card, g (elem j) := by
    have hmonov : Monovary (fun j : Fin A.card ↦ g (elem j))
        (fun j : Fin A.card ↦ ((B j).card : ℝ)) := by
      intro i j hij
      have hji : j < i := by
        by_contra! hle
        exact (hB_anti hle).not_gt hij
      exact hσ_anti hji.le
    have h := hmonov.sum_mul_sum_le_card_mul_sum
    simp only [Fintype.card_fin] at h
    calc
      (∑ j : Fin A.card, ((B j).card : ℝ)) * ∑ j : Fin A.card, g (elem j)
          = (∑ j : Fin A.card, g (elem j)) * ∑ j : Fin A.card, ((B j).card : ℝ) := mul_comm _ _
      _ ≤ (A.card : ℝ) * ∑ j : Fin A.card, g (elem j) * ((B j).card : ℝ) := h
      _ = (A.card : ℝ) * ∑ j : Fin A.card, ((B j).card : ℝ) * g (elem j) := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsum_A : ∑ j : Fin A.card, g (elem j) = ∑ e ∈ A, g e := by
    have h1 : ∑ j : Fin A.card, g (elem j) = ∑ a : ↥A, g a.val :=
      Equiv.sum_comp σ (fun a : ↥A ↦ g a.val)
    rw [h1]
    exact Finset.sum_coe_sort A g
  have hsum_B_cards : (∑ j : Fin A.card, ((B j).card : ℝ)) =
      (((pool.powersetCard rEff).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) := by
    have hcard_bi : ((Finset.univ : Finset (Fin A.card)).biUnion B).card =
        ∑ j : Fin A.card, (B j).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj hij)
    rw [← hB_biUnion]
    exact_mod_cast hcard_bi.symm
  have hlow_sum : ∑ j : Fin A.card, ((B j).card : ℝ) * g (elem j) ≤
      ∑ R ∈ cands, (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) := by
    have hterm_le : ∀ j : Fin A.card, ((B j).card : ℝ) * g (elem j) ≤
        ∑ R ∈ B j, (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) := fun j ↦ by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun R hR ↦ ?_
      have hjR : elem j ∈ R := (Finset.mem_filter.mp hR).2.1
      have hRne : R.Nonempty := ⟨elem j, hjR⟩
      simp only [hRne, ↓reduceDIte]
      exact (Finset.le_sup' g hjR).trans (le_max_left _ _)
    have hsub_sum : ∑ j : Fin A.card,
        ∑ R ∈ B j, (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) =
        ∑ R ∈ (Finset.univ : Finset (Fin A.card)).biUnion B,
          (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) :=
      (Finset.sum_biUnion (fun i _ j _ hij ↦ hB_disj hij)).symm
    have hbi_le : ∑ R ∈ (Finset.univ : Finset (Fin A.card)).biUnion B,
        (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) ≤
        ∑ R ∈ cands, (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun j _ ↦ hB_sub j)
        fun R _ _ ↦ ?_
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    exact (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans (hsub_sum.le.trans hbi_le)
  rw [hsum_A, hsum_B_cards] at hcheb
  have h1 : (((cands.filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) * ∑ e ∈ A, g e) ≤
      (A.card : ℝ) * ∑ R ∈ cands, (if hR : R.Nonempty then max (R.sup' hR g) 0 else 0) :=
    hcheb.trans (mul_le_mul_of_nonneg_left hlow_sum ha_pos.le)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc_pos ha_pos) hc_pos]
  nlinarith

variable [Fintype E]

/-- **Expected one-step greedy gain of Stochastic Greedy**:
for any monotone, submodular `f : Finset E → ℝ`, subset `S : Finset E`, target `T ⊆ D` with
`T.card ≤ K` (`1 ≤ K`), `0 < ε ≤ 1`, and sample size `1 ≤ r` satisfying
`(|D| / K) * log (1 / ε) ≤ r`, the expected marginal gain of `stochasticGreedyStepPMF` from `S` is
at least `((1 - ε) / K) * (f T - f S)`. -/
theorem expected_stochasticGreedyStep_gain {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) {D S T : Finset E} (hTD : T ⊆ D)
    {K r : ℕ} (hK : 1 ≤ K) (hTK : T.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) (hr1 : 1 ≤ r) :
    ((1 - ε) / K) * (f T - f S) ≤
      ∑ S' : Finset E,
        (stochasticGreedyStepPMF (fun x U ↦ f (insert x U)) D r S S').toReal * (f S' - f S) := by
  let pool := D \ S
  let rEff := min r pool.card
  let A := T \ S
  have hAp : A ⊆ pool := Finset.sdiff_subset_sdiff hTD le_rfl
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hc_ge0 : 0 ≤ (1 - ε) / K := div_nonneg (sub_nonneg.mpr hε1) hK_pos.le
  rw [expect_stochasticGreedyStepPMF]
  have hterm_nonneg : ∀ R : Finset E, 0 ≤ f (greedyPoolStep (fun x U ↦ f (insert x U)) R S) - f S :=
    fun R ↦ sub_nonneg.mpr (hf_mono (subset_greedyPoolStep _ R S))
  by_cases hrem : f T - f S ≤ 0
  · refine (mul_nonpos_of_nonneg_of_nonpos hc_ge0 hrem).trans (div_nonneg ?_ (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun R _ ↦ hterm_nonneg R
  · push Not at hrem
    have hAne : A.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hA0
      have hTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hA0
      linarith [hf_mono hTS]
    have hpool_ne : pool.Nonempty := hAne.mono hAp
    have hrEff_pos : 1 ≤ rEff := le_min hr1 hpool_ne.card_pos
    have hrEff_le : rEff ≤ pool.card := min_le_right r pool.card
    have hg_nn : ∀ e ∈ A, 0 ≤ marginalReturn f e S := fun e _ ↦ hf_mono.marginalReturn_nonneg e S
    have hT_sub_sum : f T - f S ≤ ∑ e ∈ A, marginalReturn f e S := by
      have h1 := submodular_le_sum_singleton (contractSetFn_empty_right f S)
        (hf_sub.contractSetFn S) A
      have h2 : f T - f S ≤ contractSetFn f S A := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ A ∪ S := fun x hx ↦ by
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right _ hxS
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        linarith [hf_mono hsubT]
      refine h2.trans (h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
      rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
    have hstep_match : ∀ R ∈ pool.powersetCard rEff,
        (if hR : R.Nonempty then max (R.sup' hR (fun x ↦ marginalReturn f x S)) 0 else 0) ≤
          f (greedyPoolStep (fun x U ↦ f (insert x U)) R S) - f S := fun R _ ↦ by
      split_ifs with hR
      · obtain ⟨m, _, hm_eq, hm_max⟩ :=
          exists_mem_greedyPoolStep (score := fun x U ↦ f (insert x U)) (S := S) hR
        rw [hm_eq]
        refine max_le ?_ (sub_nonneg.mpr (hf_mono (Finset.subset_insert m S)))
        rw [Finset.sup'_le_iff]
        intro x hxR
        rw [marginalReturn_def]
        exact sub_le_sub_right (hm_max x hxR) (f S)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hR, greedyPoolStep_of_empty, sub_self]
    have hhit_ge : (1 - ε) * (A.card : ℝ) / K ≤
        (((pool.powersetCard rEff).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
          ((pool.powersetCard rEff).card : ℝ) := by
      by_cases hr_le_pool : r ≤ pool.card
      · have heq : rEff = r := min_eq_left hr_le_pool
        rw [heq]
        exact hit_prob_ge_one_sub_eps hAp hK (Finset.card_le_card Finset.sdiff_subset) hpool_ne
          hr_le_pool ((Finset.card_le_card Finset.sdiff_subset).trans hTK) hε0 hε1 hr_lb
      · push Not at hr_le_pool
        have heq : rEff = pool.card := min_eq_right hr_le_pool.le
        have hfull : (pool.powersetCard pool.card).filter (fun R ↦ (R ∩ A).Nonempty) =
            pool.powersetCard pool.card := by
          rw [Finset.powersetCard_self, Finset.filter_singleton]
          have hinter : (pool ∩ A).Nonempty := by
            rwa [Finset.inter_eq_right.mpr hAp]
          simp [hinter]
        rw [heq, hfull, div_self (by
          exact_mod_cast (Finset.powersetCard_nonempty.mpr le_rfl).card_pos.ne')]
        have h1e : 1 - ε ≤ 1 := by linarith
        have haK : (A.card : ℝ) / K ≤ 1 := (div_le_one hK_pos).mpr
          (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hTK)
        calc
          (1 - ε) * (A.card : ℝ) / K = (1 - ε) * ((A.card : ℝ) / K) := by ring
          _ ≤ 1 * 1 := mul_le_mul h1e haK (div_nonneg (Nat.cast_nonneg _) hK_pos.le) zero_le_one
          _ = 1 := one_mul 1
    have havg := avg_max_ge_hit_prob_mul_avg hAp hAne hrEff_pos hrEff_le
      (fun x ↦ marginalReturn f x S)
    have ha_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
    have hsum_avg_pos : 0 ≤ (∑ e ∈ A, marginalReturn f e S) / (A.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun e he ↦ hg_nn e he) ha_pos.le
    have hcomb1 : ((1 - ε) / K) * (f T - f S) ≤
        (((pool.powersetCard rEff).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
          ((pool.powersetCard rEff).card : ℝ) *
          ((∑ e ∈ A, marginalReturn f e S) / (A.card : ℝ)) := by
      calc
        ((1 - ε) / K) * (f T - f S)
            ≤ ((1 - ε) / K) * (∑ e ∈ A, marginalReturn f e S) :=
          mul_le_mul_of_nonneg_left hT_sub_sum hc_ge0
        _ = ((1 - ε) * (A.card : ℝ) / K) * ((∑ e ∈ A, marginalReturn f e S) / (A.card : ℝ)) := by
          field_simp [hK_pos.ne', ha_pos.ne']
        _ ≤ (((pool.powersetCard rEff).filter fun R ↦ (R ∩ A).Nonempty).card : ℝ) /
              ((pool.powersetCard rEff).card : ℝ) *
              ((∑ e ∈ A, marginalReturn f e S) / (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hhit_ge hsum_avg_pos
    have hcomb2 : (∑ R ∈ pool.powersetCard rEff,
          if hR : R.Nonempty then max (R.sup' hR (fun x ↦ marginalReturn f x S)) 0 else 0) /
          ((pool.powersetCard rEff).card : ℝ) ≤
        (∑ R ∈ pool.powersetCard rEff,
          (f (greedyPoolStep (fun x U ↦ f (insert x U)) R S) - f S)) /
          ((pool.powersetCard rEff).card : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hstep_match) (Nat.cast_nonneg _)
    exact hcomb1.trans (havg.trans hcomb2)

private lemma stochasticGreedy_sum_range_diffs (f : Finset E → ℝ) (score : E → Finset E → ℝ)
    (D : Finset E) (r m : ℕ) :
    ∑ j ∈ Finset.range m,
        (stochasticGreedyExpected f score D r (j + 1) - stochasticGreedyExpected f score D r j) =
      stochasticGreedyExpected f score D r m - f ∅ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Mirzasoleiman et al. (AAAI 2015) Stochastic Greedy Approximation Theorem (exact
exponential form)**: under normalization `f ∅ = 0`, monotonicity, submodularity, `1 ≤ K`,
`T ⊆ D` with `T.card ≤ K`, `0 < ε ≤ 1`, `((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r`, and
`1 ≤ r`, `K` iterations produce expected value at least `(1 - Real.exp (-(1 - ε))) * f T`. -/
theorem stochasticGreedy_approx_raw {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) (D : Finset E) {K r : ℕ} (hK : 1 ≤ K) {T : Finset E}
    (hTD : T ⊆ D) (hTK : T.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) (hr1 : 1 ≤ r) :
    (1 - Real.exp (-(1 - ε))) * f T ≤
      stochasticGreedyExpected f (fun x U ↦ f (insert x U)) D r K := by
  let score : E → Finset E → ℝ := fun x U ↦ f (insert x U)
  let A : ℕ → ℝ := fun i ↦
    stochasticGreedyExpected f score D r (i + 1) - stochasticGreedyExpected f score D r i
  have hP : 0 ≤ f T := h0 ▸ hf_mono (Finset.empty_subset T)
  have hα_le : 1 - ε ≤ K := (show 1 - ε ≤ 1 by linarith).trans (by exact_mod_cast hK)
  have hstep : ∀ i < K, (1 - ε) / K * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    rw [stochasticGreedy_sum_range_diffs f score D r i, h0, sub_zero]
    dsimp [A]
    rw [stochasticGreedyExpected_succ]
    have havg_step : ∀ S : Finset E, S ⊆ D →
        ((1 - ε) / K) * (f T - f S) ≤
          ∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * (f S' - f S) :=
      fun S _ ↦ expected_stochasticGreedyStep_gain hf_mono hf_sub hTD hK hTK hε0 hε1 hr_lb hr1
    have hwt : ∑ S : Finset E,
          (stochasticGreedyPMF score D r i S).toReal * ((1 - ε) / K * (f T - f S)) ≤
        ∑ S : Finset E, (stochasticGreedyPMF score D r i S).toReal *
          ∑ S' : Finset E, (stochasticGreedyStepPMF score D r S S').toReal * (f S' - f S) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hS : S ∈ (stochasticGreedyPMF score D r i).support
      · exact mul_le_mul_of_nonneg_left
          (havg_step S (stochasticGreedyPMF_supported_subset score D r i hS)) ENNReal.toReal_nonneg
      · have hp0 : ((stochasticGreedyPMF score D r i) S).toReal = 0 := by
          rw [PMF.mem_support_iff, not_not] at hS
          simp [hS]
        simp [hp0]
    have hlhs_eq : ∑ S : Finset E,
          (stochasticGreedyPMF score D r i S).toReal * ((1 - ε) / K * (f T - f S)) =
        (1 - ε) / K * (f T - stochasticGreedyExpected f score D r i) := by
      have h1 : ∑ S : Finset E, (stochasticGreedyPMF score D r i S).toReal * (f T - f S) =
          f T - stochasticGreedyExpected f score D r i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one (stochasticGreedyPMF score D r i), one_mul,
          stochasticGreedyExpected_def]
      calc
        ∑ S : Finset E, (stochasticGreedyPMF score D r i S).toReal * ((1 - ε) / K * (f T - f S))
            = (1 - ε) / K *
              ∑ S : Finset E, (stochasticGreedyPMF score D r i S).toReal * (f T - f S) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ ↦ by ring
        _ = (1 - ε) / K * (f T - stochasticGreedyExpected f score D r i) := by rw [h1]
    exact hlhs_eq ▸ hwt
  have hgain := (greedy_approx_of_step_gain hK hP hα_le hstep).2
  have htot : ∑ j ∈ Finset.range K, A j = stochasticGreedyExpected f score D r K := by
    rw [stochasticGreedy_sum_range_diffs f score D r K, h0, sub_zero]
  exact htot ▸ hgain

/-- **Mirzasoleiman et al. (AAAI 2015) Stochastic Greedy Approximation Theorem
(`1 - 1/e - ε` form)**: under normalization `f ∅ = 0`, monotonicity, submodularity, `1 ≤ K`,
`T ⊆ D` with `T.card ≤ K`, `0 < ε < 1`, and `((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r`, `K`
iterations satisfy
`(1 - Real.exp (-1) - ε) * f T ≤ stochasticGreedyExpected f (fun x U ↦ f (insert x U)) D r K`. -/
theorem stochasticGreedy_approx {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) (D : Finset E) {K r : ℕ} (hK : 1 ≤ K) {T : Finset E}
    (hTD : T ⊆ D) (hTK : T.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    (1 - Real.exp (-1) - ε) * f T ≤
      stochasticGreedyExpected f (fun x U ↦ f (insert x U)) D r K := by
  have hP : 0 ≤ f T := h0 ▸ hf_mono (Finset.empty_subset T)
  by_cases hD_empty : D = ∅
  · subst hD_empty
    have hT0 : T = ∅ := Finset.subset_empty.mp hTD
    subst hT0
    have hexp0 : stochasticGreedyExpected f (fun x U ↦ f (insert x U)) ∅ r K = 0 := by
      have hsup : ∀ k S,
          S ∈ (stochasticGreedyPMF (fun x U ↦ f (insert x U)) ∅ r k).support → S = ∅ :=
        fun k S hS ↦ Finset.subset_empty.mp (stochasticGreedyPMF_supported_subset _ ∅ r k hS)
      rw [stochasticGreedyExpected_def]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hmem : S ∈ (stochasticGreedyPMF (fun x U ↦ f (insert x U)) ∅ r K).support
      · rw [hsup K S hmem, h0, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hmem
        simp [hmem]
    simp [h0, hexp0]
  · have hD_pos : (0 : ℝ) < D.card :=
      Nat.cast_pos.mpr (Finset.ne_empty_iff_nonempty.mp hD_empty).card_pos
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
    have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos (div_pos hD_pos hK_pos) hlog_pos) hr_lb
    have hr1 : 1 ≤ r := Nat.succ_le_of_lt (Nat.cast_pos.mp hr_pos)
    have hraw := stochasticGreedy_approx_raw h0 hf_mono hf_sub D hK hTD hTK hε0 hε1.le hr_lb hr1
    have hconv : 1 - Real.exp (-1) - ε ≤ 1 - Real.exp (-(1 - ε)) := by
      linarith [exp_neg_one_sub_le hε0.le hε1.le]
    exact (mul_le_mul_of_nonneg_right hconv hP).trans hraw

end MainTheorem

/-! ### Nontrivial `Fin 3` witness and `r = 0` sharpness counterexample -/

section Witnesses

/-- Concrete `Fin 3` positive witness for `stochasticGreedyExpected`: for the monotone normalized
submodular set function `f S = (min S.card 2 : ℝ)` on `Fin 3`, with `K = 2`, `r = 2`, and
`ε = 1 / 2`, the sampling threshold `(3 / 2) * log 2 < 2` holds and `stochasticGreedyExpected`
achieves value strictly above `1` and at least `(1 - e⁻¹ - 1/2) * 2`. -/
theorem exists_stochasticGreedy_witness_fin_three :
    ∃ (f : Finset (Fin 3) → ℝ), f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
      ((3 : ℝ) / 2) * Real.log (1 / (1 / 2 : ℝ)) ≤ (2 : ℕ) ∧
      (1 - Real.exp (-1) - (1 / 2 : ℝ)) * f Finset.univ ≤
        stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 2 2 ∧
      1 < stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 2 2 := by
  let f : Finset (Fin 3) → ℝ := fun S ↦ ((min S.card 2 : ℕ) : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := fun S T hST ↦ by
    dsimp [f]
    exact_mod_cast le_min ((Finset.card_le_card hST).trans' (min_le_left _ _)) (min_le_right _ _)
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST e he
    rw [marginalReturn_def, marginalReturn_def]
    dsimp [f]
    rw [Finset.card_insert_of_notMem (fun h ↦ he (hST h)), Finset.card_insert_of_notMem he]
    have hcard : S.card ≤ T.card := Finset.card_le_card hST
    rcases le_or_gt 2 T.card with hT2 | hT2
    · have hm1 : min (T.card + 1) 2 = 2 := min_eq_right (by omega)
      have hm2 : min T.card 2 = 2 := min_eq_right hT2
      rw [hm1, hm2, sub_self]
      exact sub_nonneg.mpr (by
        exact_mod_cast le_min ((min_le_left S.card 2).trans (Nat.le_succ S.card))
          (min_le_right S.card 2))
    · have hS2 : S.card < 2 := hcard.trans_lt hT2
      rw [min_eq_left hT2.le, min_eq_left hS2.le, min_eq_left (Nat.succ_le_of_lt hT2),
        min_eq_left (Nat.succ_le_of_lt hS2)]
      push_cast
      ring_nf
      exact le_rfl
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlb : ((Finset.univ : Finset (Fin 3)).card : ℝ) / 2 * Real.log (1 / (1 / 2 : ℝ)) ≤ 2 := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_div, inv_inv]
    linarith
  let T₂ : Finset (Fin 3) := Finset.erase Finset.univ 2
  have hT₂_card : T₂.card ≤ 2 := by decide
  have hT₂_eq : T₂.card = 2 := by decide
  have hf_T₂ : f T₂ = 2 := by simp [f, hT₂_eq]
  have hf_univ : f Finset.univ = 2 := by
    dsimp [f]
    simp [Fintype.card_fin]
  have happrox₀ := stochasticGreedy_approx h0 hf_mono hf_sub (Finset.univ : Finset (Fin 3))
    (K := 2) (r := 2) (T := T₂) (by decide) (Finset.subset_univ _) hT₂_card
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hlb
  have happrox : (1 - Real.exp (-1) - (1 / 2 : ℝ)) * f Finset.univ ≤
      stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 2 2 := by
    rwa [hf_T₂, ← hf_univ] at happrox₀
  have hex_ge : 1 < stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 2 2 := by
    have hsup1 : ∀ S ∈ (stochasticGreedyPMF (fun x U ↦ f (insert x U))
        (Finset.univ : Finset (Fin 3)) 2 1).support, S.card = 1 := by
      intro S hS
      rw [stochasticGreedyPMF_succ, stochasticGreedyPMF_zero, PMF.pure_bind,
        stochasticGreedyStepPMF_def, PMF.mem_support_map_iff] at hS
      obtain ⟨R, hR, rfl⟩ := hS
      rw [PMF.mem_support_iff, uniformFinsetPMF_apply] at hR
      have hR_mem : R ∈ ((Finset.univ \ (∅ : Finset (Fin 3))).powersetCard
          (min 2 (Finset.univ \ (∅ : Finset (Fin 3))).card)) := by
        split_ifs at hR with hmem
        · exact hmem
        · exact absurd rfl hR
      have hR_card : R.card = 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_powersetCard.mp hR_mem).2
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, _, hm_eq, _⟩ := exists_mem_greedyPoolStep
        (score := fun x U ↦ f (insert x U)) (S := ∅) hR_ne
      simp [hm_eq]
    have hsup2 : ∀ S' ∈ (stochasticGreedyPMF (fun x U ↦ f (insert x U))
        (Finset.univ : Finset (Fin 3)) 2 2).support, S'.card = 2 := by
      intro S' hS'
      rw [stochasticGreedyPMF_succ, PMF.mem_support_bind_iff] at hS'
      obtain ⟨S, hS, hstep⟩ := hS'
      have hScard : S.card = 1 := hsup1 S hS
      rw [stochasticGreedyStepPMF_def, PMF.mem_support_map_iff] at hstep
      obtain ⟨R, hR, rfl⟩ := hstep
      rw [PMF.mem_support_iff, uniformFinsetPMF_apply] at hR
      have hR_mem : R ∈ ((Finset.univ \ S).powersetCard (min 2 (Finset.univ \ S).card)) := by
        split_ifs at hR with hmem
        · exact hmem
        · exact absurd rfl hR
      obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR_mem
      have hdiff_card : (Finset.univ \ S : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hScard]
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmR, hm_eq, _⟩ := exists_mem_greedyPoolStep
        (score := fun x U ↦ f (insert x U)) (S := S) hR_ne
      have hmS : m ∉ S := (Finset.mem_sdiff.mp (hRsub hmR)).2
      rw [hm_eq, Finset.card_insert_of_notMem hmS, hScard]
    have hex_eq2 : stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 2 2 = 2 := by
      rw [stochasticGreedyExpected_def]
      calc
        ∑ S : Finset (Fin 3),
            (stochasticGreedyPMF (fun x U ↦ f (insert x U)) Finset.univ 2 2 S).toReal * f S
            = ∑ S : Finset (Fin 3),
              (stochasticGreedyPMF (fun x U ↦ f (insert x U)) Finset.univ 2 2 S).toReal * 2 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hS : S ∈ (stochasticGreedyPMF (fun x U ↦ f (insert x U))
              (Finset.univ : Finset (Fin 3)) 2 2).support
          · have hcard2 : S.card = 2 := hsup2 S hS
            simp [f, hcard2]
          · rw [PMF.mem_support_iff, not_not] at hS
            simp [hS]
        _ = (∑ S : Finset (Fin 3),
              (stochasticGreedyPMF (fun x U ↦ f (insert x U)) Finset.univ 2 2 S).toReal) * 2 :=
          (Finset.sum_mul _ _ _).symm
        _ = 1 * 2 := by
          rw [PMF.sum_toReal_eq_one
            (stochasticGreedyPMF (fun x U ↦ f (insert x U)) Finset.univ 2 2)]
        _ = 2 := one_mul 2
    linarith [hex_eq2]
  have hlb' : ((3 : ℝ) / 2) * Real.log (1 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    simpa [Finset.card_univ, Fintype.card_fin] using hlb
  exact ⟨f, h0, hf_mono, hf_sub, hlb', happrox, hex_ge⟩

/-- Hypothesis-sharpness witness on `Fin 2`: when sample size `r = 0`, `stochasticGreedyExpected`
stays stuck at `f ∅ = 0`, failing `(1 - e⁻¹ - 1/4) * f Finset.univ ≤ stochasticGreedyExpected`. -/
theorem exists_stochasticGreedy_zero_sample_fails_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ), f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
      stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 0 1 = 0 ∧
      stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 0 1 <
        (1 - Real.exp (-1) - (1 / 4 : ℝ)) * f Finset.univ := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := fun S T hST ↦ by
    dsimp [f]
    exact_mod_cast Finset.card_le_card hST
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp [f]
    have := Finset.card_union_add_card_inter S T
    have hR : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast this
    linarith
  have hstuck : stochasticGreedyExpected f (fun x U ↦ f (insert x U)) Finset.univ 0 1 = 0 := by
    rw [stochasticGreedyExpected_def, stochasticGreedyPMF_succ, stochasticGreedyPMF_zero,
      PMF.pure_bind]
    have hstep0 : stochasticGreedyStepPMF (fun x U ↦ f (insert x U))
        (Finset.univ : Finset (Fin 2)) 0 ∅ = PMF.pure ∅ := by
      rw [stochasticGreedyStepPMF_def]
      ext S'
      simp only [Nat.zero_min, Finset.powersetCard_zero]
      rw [PMF.map_apply, tsum_fintype]
      have hterm : ∀ R : Finset (Fin 2),
          (@ite ℝ≥0∞ (S' = greedyPoolStep (fun x U ↦ f (insert x U)) R ∅)
            (Classical.propDecidable _) (uniformFinsetPMF {∅} (by simp) R) 0) =
            if R = ∅ then (if S' = ∅ then 1 else 0) else 0 := fun R ↦ by
        by_cases hR : R = ∅
        · subst hR
          simp [uniformFinsetPMF_apply, greedyPoolStep_of_empty]
        · have hne : R ∉ ({∅} : Finset (Finset (Fin 2))) := by simp [hR]
          simp [uniformFinsetPMF_apply, hR, hne]
      calc
        (∑ R : Finset (Fin 2),
            (@ite ℝ≥0∞ (S' = greedyPoolStep (fun x U ↦ f (insert x U)) R ∅)
              (Classical.propDecidable _) (uniformFinsetPMF {∅} (by simp) R) 0))
            = ∑ R : Finset (Fin 2),
              if R = ∅ then (if S' = ∅ then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun R _ ↦ hterm R
        _ = PMF.pure ∅ S' := by
          rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin 2))]
          simp [PMF.pure_apply]
    rw [hstep0]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S = ∅
    · subst hS; simp [f]
    · simp [PMF.pure_apply, hS]
  have hgap : (0 : ℝ) < (1 - Real.exp (-1) - (1 / 4 : ℝ)) * f Finset.univ := by
    have he1 : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) / 2 ≠ 0 by norm_num)
      have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hfu : f Finset.univ = 2 := by simp [f]
    rw [hfu]
    linarith
  exact ⟨f, h0, hf_mono, hf_sub, hstuck, hstuck.symm ▸ hgap⟩

end Witnesses

end Optimization
