module

public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Thomassen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The Abbasi–Jamshed Degree Bound for Uniquely Hamiltonian Graphs

This module formalizes the Abbasi–Jamshed theorem on minimum-degree vertices in uniquely
Hamiltonian finite simple graphs. Every uniquely Hamiltonian graph `G` on `n` vertices contains at
least two distinct vertices `u ≠ v` with degree at most `abbasiJamshedLambda * Real.logb 2 n + 4`,
where `abbasiJamshedLambda = Real.log 2 / Real.log (3 / 2) = 1 / (Real.logb 2 3 - 1)`.

The proof splits into `n = 3` (where every vertex has degree at most `2`) and `n ≥ 4`, where
assuming at most one vertex satisfies the degree bound produces a non-empty, red-independent, weakly
green-dominating vertex subset via a stationary 3-state `ℚ`-valued Markov chain along the unique
Hamiltonian cycle and an inductive hitting-avoidance bound, contradicting Thomassen's red-green
lemma (`SimpleGraph.not_isUniquelyHamiltonian_of_redGreen`).

## Main declarations

* `SimpleGraph.abbasiJamshedLambda`: the constant `Real.log 2 / Real.log (3 / 2)`, with
  `SimpleGraph.abbasiJamshedLambda_def`, `SimpleGraph.abbasiJamshedLambda_eq_inv_logb`,
  `SimpleGraph.one_lt_abbasiJamshedLambda`, `SimpleGraph.abbasiJamshedLambda_lt_two`, and
  `SimpleGraph.six_lt_four_mul_abbasiJamshedLambda`.
* `SimpleGraph.exists_two_degree_le_of_isUniquelyHamiltonian`: every uniquely Hamiltonian finite
  simple graph has two distinct vertices `u ≠ v` of degree at most
  `abbasiJamshedLambda * Real.logb 2 (Fintype.card V) + 4`.
* Witnesses: `SimpleGraph.three_lt_abbasiJamshedLambda_mul_two`,
  `SimpleGraph.abbasiJamshed_top_fin_three`, `SimpleGraph.abbasiJamshed_cycleGraph_five`, and
  `SimpleGraph.not_isUniquelyHamiltonian_top_fin_sixteen`.

## References

* Jorik Jooken, Carol T. Zamfirescu, *Counting Hamiltonian paths between prescribed vertices in
  traceable graphs with a forbidden induced subgraph*, arXiv:2606.02279 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section LambdaBounds

/-- The Abbasi–Jamshed degree-bound constant `Real.log 2 / Real.log (3 / 2)`, equal to
`1 / (Real.logb 2 3 - 1)`. -/
noncomputable def abbasiJamshedLambda : ℝ := Real.log 2 / Real.log (3 / 2)

/-- Definitional expansion of `SimpleGraph.abbasiJamshedLambda`. -/
theorem abbasiJamshedLambda_def :
    abbasiJamshedLambda = Real.log 2 / Real.log (3 / 2) := rfl

/-- The constant `abbasiJamshedLambda` equals `1 / (Real.logb 2 3 - 1)`. -/
theorem abbasiJamshedLambda_eq_inv_logb :
    abbasiJamshedLambda = 1 / (Real.logb 2 3 - 1) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiv : Real.logb 2 3 - 1 = Real.log (3 / 2) / Real.log 2 := by
    rw [Real.logb]
    field_simp
    linarith [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [abbasiJamshedLambda_def, hdiv, one_div_div]

/-- Lower bound `1 < abbasiJamshedLambda`. -/
theorem one_lt_abbasiJamshedLambda : 1 < abbasiJamshedLambda := by
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [abbasiJamshedLambda_def]
  exact (one_lt_div hlog32_pos).mpr hlt

/-- Upper bound `abbasiJamshedLambda < 2`, proved from `2 < (3 / 2) ^ 2`. -/
theorem abbasiJamshedLambda_lt_two : abbasiJamshedLambda < 2 := by
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < 2 * Real.log (3 / 2) := by
    have hpow : Real.log 2 < Real.log ((3 / 2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at hpow
  rw [abbasiJamshedLambda_def, div_lt_iff₀ hlog32_pos]
  linarith

/-- Lower bound `6 < 4 * abbasiJamshedLambda`, proved from `3 ^ 3 < 2 ^ 5`. -/
theorem six_lt_four_mul_abbasiJamshedLambda : (6 : ℝ) < 4 * abbasiJamshedLambda := by
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hpow : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  have hlog32_eq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hmul : 3 * Real.log (3 / 2) < 2 * Real.log 2 := by
    norm_num at hpow
    linarith
  rw [abbasiJamshedLambda_def, mul_div_assoc', lt_div_iff₀ hlog32_pos]
  linarith

end LambdaBounds

section MarkovChain

private def markovPi : Fin 3 → ℚ := ![3 / 7, 3 / 7, 1 / 7]

private def markovM0 : Fin 3 → Fin 3 → ℚ :=
  ![![0, 1, 0], ![2 / 3, 0, 1 / 3], ![1, 0, 0]]

private def markovM1 : Fin 3 → Fin 3 → ℚ :=
  fun i j ↦ if j = 0 then 0 else markovM0 i j

private def markovB : Fin 3 → Fin 3 → ℚ :=
  fun i j ↦ (3 / 2) * markovM1 i j

private def markovU1 : Fin 3 → ℚ := ![1, 1, 1]

private def markovU2 : Fin 3 → ℚ := ![3 / 2, 3 / 4, 0]

private def markovU3 : Fin 3 → ℚ := ![3 / 4, 1, 3 / 2]

private def matMulVec (M : Fin 3 → Fin 3 → ℚ) (v : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  ∑ j : Fin 3, M i j * v j

private def vecDot (u v : Fin 3 → ℚ) : ℚ :=
  ∑ i : Fin 3, u i * v i

private lemma markovPi_nonneg (i : Fin 3) : 0 ≤ markovPi i := by
  fin_cases i <;> norm_num [markovPi]

private lemma markovM0_nonneg (i j : Fin 3) : 0 ≤ markovM0 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [markovM0]

private lemma markovB_nonneg (i j : Fin 3) : 0 ≤ markovB i j := by
  fin_cases i <;> fin_cases j <;> norm_num [markovB, markovM1, markovM0]

private lemma markovM0_zero_zero : markovM0 0 0 = 0 := by
  norm_num [markovM0]

private lemma markovM1_eq_two_thirds_mul_B (i j : Fin 3) :
    markovM1 i j = (2 / 3) * markovB i j := by
  simp only [markovB]
  ring

private lemma markovM0_mul_u1 : matMulVec markovM0 markovU1 = markovU1 := by
  ext i
  fin_cases i <;> simp [matMulVec, Fin.sum_univ_three, markovM0, markovU1]
  norm_num

private lemma markovM0_mul_u2 : matMulVec markovM0 markovU2 = markovU3 := by
  ext i
  fin_cases i <;> simp [matMulVec, Fin.sum_univ_three, markovM0, markovU2, markovU3]

private lemma markovM0_mul_u3 : matMulVec markovM0 markovU3 ≤ markovU1 := by
  intro i
  fin_cases i <;> simp [matMulVec, Fin.sum_univ_three, markovM0, markovU3, markovU1]
  all_goals norm_num

private lemma markovB_mul_u1 : matMulVec markovB markovU1 ≤ markovU2 := by
  intro i
  fin_cases i <;>
    simp [matMulVec, Fin.sum_univ_three, markovB, markovM1, markovM0, markovU1, markovU2]
  norm_num

private lemma markovB_mul_u2 : matMulVec markovB markovU2 ≤ markovU2 := by
  intro i
  fin_cases i <;>
    simp [matMulVec, Fin.sum_univ_three, markovB, markovM1, markovM0, markovU2]
  all_goals norm_num

private lemma markovB_mul_u3 : matMulVec markovB markovU3 = markovU2 := by
  ext i
  fin_cases i <;>
    simp [matMulVec, Fin.sum_univ_three, markovB, markovM1, markovM0, markovU3, markovU2]
  norm_num

private lemma markovPi_dot_u1 : vecDot markovPi markovU1 = 1 := by
  simp [vecDot, Fin.sum_univ_three, markovPi, markovU1]
  norm_num

private lemma markovPi_dot_u2 : vecDot markovPi markovU2 ≤ 1 := by
  simp [vecDot, Fin.sum_univ_three, markovPi, markovU2]
  norm_num

private lemma markovPi_dot_u3 : vecDot markovPi markovU3 ≤ 1 := by
  simp [vecDot, Fin.sum_univ_three, markovPi, markovU3]
  norm_num

private lemma matMulVec_mono {M : Fin 3 → Fin 3 → ℚ} (hM : ∀ i j, 0 ≤ M i j)
    {v w : Fin 3 → ℚ} (hvw : v ≤ w) : matMulVec M v ≤ matMulVec M w := by
  intro i
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvw j) (hM i j)

private lemma matMulVec_smul (M : Fin 3 → Fin 3 → ℚ) (c : ℚ) (v : Fin 3 → ℚ) :
    matMulVec M (c • v) = c • matMulVec M v := by
  ext i
  simp only [matMulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma matMulVec_le_smul {M : Fin 3 → Fin 3 → ℚ} (hM : ∀ i j, 0 ≤ M i j)
    {v w : Fin 3 → ℚ} {c : ℚ} (hvw : v ≤ c • w) :
    matMulVec M v ≤ c • matMulVec M w := by
  simpa only [matMulVec_smul] using matMulVec_mono hM hvw

private def chainProd : ∀ k : ℕ, (Fin (k + 1) → Fin 3) → ℚ
  | 0, _ => 1
  | k + 1, τ => markovM0 (τ 0) (τ 1) * chainProd k (fun i ↦ τ i.succ)

private lemma chainProd_nonneg : ∀ (k : ℕ) (τ : Fin (k + 1) → Fin 3), 0 ≤ chainProd k τ
  | 0, _ => zero_le_one
  | k + 1, τ => mul_nonneg (markovM0_nonneg (τ 0) (τ 1)) (chainProd_nonneg k (fun i ↦ τ i.succ))

private lemma chainProd_pos_not_zero_zero :
    ∀ (k : ℕ) (τ : Fin (k + 1) → Fin 3),
      0 < chainProd k τ → ∀ s : Fin k, ¬ (τ s.castSucc = 0 ∧ τ s.succ = 0)
  | 0, _, _, s => Fin.elim0 s
  | k + 1, τ, hpos, s => by
    have hM0_nn : 0 ≤ markovM0 (τ 0) (τ 1) := markovM0_nonneg (τ 0) (τ 1)
    have hc_nn : 0 ≤ chainProd k (fun i ↦ τ i.succ) := chainProd_nonneg k (fun i ↦ τ i.succ)
    have hmul : 0 < markovM0 (τ 0) (τ 1) * chainProd k (fun i ↦ τ i.succ) := hpos
    have hM0_pos : 0 < markovM0 (τ 0) (τ 1) := pos_of_mul_pos_left hmul hc_nn
    have hc_pos : 0 < chainProd k (fun i ↦ τ i.succ) := pos_of_mul_pos_right hmul hM0_nn
    refine Fin.cases ?_ (fun s' ↦ ?_) s
    · rintro ⟨h0, h1⟩
      change τ 0 = 0 at h0
      change τ 1 = 0 at h1
      rw [h0, h1, markovM0_zero_zero] at hM0_pos
      exact lt_irrefl 0 hM0_pos
    · exact chainProd_pos_not_zero_zero k (fun i ↦ τ i.succ) hc_pos s'

private def tailSet {k : ℕ} (S : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k ↦ t.succ ∈ S

private lemma card_tailSet_of_notMem {k : ℕ} {S : Finset (Fin (k + 1))}
    (h0 : (0 : Fin (k + 1)) ∉ S) : (tailSet S).card = S.card := by
  symm
  refine Finset.card_bij (fun (s : Fin (k + 1)) hs ↦ s.pred (fun h ↦ h0 (h ▸ hs)))
    (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Fin.pred_inj.mp h) (fun t ht ↦ ?_)
  · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
    exact hs
  · exact ⟨t.succ, (Finset.mem_filter.mp ht).2, Fin.pred_succ t⟩

private lemma card_tailSet_add_one_of_mem {k : ℕ} {S : Finset (Fin (k + 1))}
    (h0 : (0 : Fin (k + 1)) ∈ S) : (tailSet S).card + 1 = S.card := by
  have htail : tailSet S = tailSet (S.erase 0) := by
    ext t
    simp [tailSet, Fin.succ_ne_zero]
  rw [htail, card_tailSet_of_notMem (Finset.notMem_erase 0 S), Finset.card_erase_add_one h0]

private def dp (k : ℕ) (S : Finset (Fin k)) (a : Fin 3) : ℚ :=
  ∑ τ : Fin (k + 1) → Fin 3,
    if τ 0 = a ∧ ∀ t ∈ S, τ t.succ ≠ 0 then chainProd k τ else 0

private lemma dp_zero (S : Finset (Fin 0)) : dp 0 S = markovU1 := by
  ext a
  have hS : ∀ τ : Fin 1 → Fin 3, (τ 0 = a ∧ ∀ t ∈ S, τ t.succ ≠ 0) ↔ τ 0 = a := fun τ ↦
    ⟨And.left, fun h ↦ ⟨h, fun t _ ↦ Fin.elim0 t⟩⟩
  simp only [dp, chainProd]
  have hcongr : ∀ τ : Fin 1 → Fin 3,
      (if τ 0 = a ∧ ∀ t ∈ S, τ t.succ ≠ 0 then (1 : ℚ) else 0) =
        (if τ 0 = a then (1 : ℚ) else 0) := fun τ ↦ by simp only [hS]
  simp_rw [hcongr]
  let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
    { toFun := fun τ ↦ τ 0
      invFun := fun x _ ↦ x
      left_inv := fun τ ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun τ ↦ if τ 0 = a then (1 : ℚ) else 0)
    (fun x ↦ if x = a then (1 : ℚ) else 0) (fun _ ↦ rfl)]
  fin_cases a <;> simp [markovU1]

private def succSplitEquiv (k : ℕ) : (Fin (k + 2) → Fin 3) ≃ Fin 3 × (Fin (k + 1) → Fin 3) where
  toFun τ := (τ 0, fun i ↦ τ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv τ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := Prod.ext rfl (by ext i; rfl)

private lemma dp_succ_aux (k : ℕ) (S : Finset (Fin (k + 1))) (a : Fin 3) :
    dp (k + 1) S a =
      ∑ b : Fin 3, ∑ τ' : Fin (k + 1) → Fin 3,
        if τ' 0 = b ∧ (0 ∈ S → b ≠ 0) ∧ ∀ t ∈ tailSet S, τ' t.succ ≠ 0 then
          markovM0 a b * chainProd k τ'
        else 0 := by
  unfold dp
  let F : Fin 3 × (Fin (k + 1) → Fin 3) → ℚ := fun p ↦
    if p.1 = a ∧ (0 ∈ S → p.2 0 ≠ 0) ∧ ∀ t ∈ tailSet S, p.2 t.succ ≠ 0 then
      markovM0 p.1 (p.2 0) * chainProd k p.2
    else 0
  have hcongr : ∀ τ : Fin (k + 2) → Fin 3,
      (if τ 0 = a ∧ ∀ s ∈ S, τ s.succ ≠ 0 then chainProd (k + 1) τ else 0) =
        F (succSplitEquiv k τ) := fun τ ↦ by
    have hiff : (∀ s ∈ S, τ s.succ ≠ 0) ↔
        ((0 ∈ S → τ (Fin.succ 0) ≠ 0) ∧ ∀ t : Fin k, t.succ ∈ S → τ t.succ.succ ≠ 0) := by
      constructor
      · intro h
        exact ⟨fun h0 ↦ h 0 h0, fun t ht ↦ h t.succ ht⟩
      · rintro ⟨h0, ht⟩ s hs
        exact Fin.cases h0 ht s hs
    have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
    simp only [F, succSplitEquiv, Equiv.coe_fn_mk, chainProd, tailSet, Finset.mem_filter,
      Finset.mem_univ, true_and, h1, hiff]
  rw [Fintype.sum_equiv (succSplitEquiv k) _ F hcongr, Fintype.sum_prod_type]
  have hcollapse : ∀ a₀ : Fin 3, a₀ ≠ a →
      (∑ τ' : Fin (k + 1) → Fin 3, F (a₀, τ')) = 0 := fun a₀ ha₀ ↦ by
    refine Finset.sum_eq_zero fun τ' _ ↦ ?_
    simp [F, ha₀]
  rw [Finset.sum_eq_single a (fun a₀ _ ha₀ ↦ hcollapse a₀ ha₀)
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  have hpart : ∑ τ' : Fin (k + 1) → Fin 3, F (a, τ') =
      ∑ b : Fin 3, ∑ τ' : Fin (k + 1) → Fin 3, if τ' 0 = b then F (a, τ') else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    simp
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
  by_cases hb : τ' 0 = b
  · simp [F, hb]
  · simp [hb]

private lemma dp_succ_notMem {k : ℕ} {S : Finset (Fin (k + 1))}
    (h0 : (0 : Fin (k + 1)) ∉ S) :
    dp (k + 1) S = matMulVec markovM0 (dp k (tailSet S)) := by
  ext a
  rw [dp_succ_aux]
  simp only [h0, IsEmpty.forall_iff, true_and, matMulVec, dp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
  split_ifs <;> ring

private lemma dp_succ_mem {k : ℕ} {S : Finset (Fin (k + 1))}
    (h0 : (0 : Fin (k + 1)) ∈ S) :
    dp (k + 1) S = matMulVec markovM1 (dp k (tailSet S)) := by
  ext a
  rw [dp_succ_aux]
  simp only [h0, forall_true_left, matMulVec, dp, markovM1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp only [hb0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> ring

private lemma dp_le_bound (k : ℕ) (S : Finset (Fin k)) :
    dp k S ≤ ((2 / 3 : ℚ) ^ S.card) • markovU1 ∨
      dp k S ≤ ((2 / 3 : ℚ) ^ S.card) • markovU2 ∨
      dp k S ≤ ((2 / 3 : ℚ) ^ S.card) • markovU3 := by
  induction k with
  | zero =>
    left
    have hcard : S.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
    rw [dp_zero, hcard, pow_zero, one_smul]
  | succ k ih =>
    by_cases h0 : (0 : Fin (k + 1)) ∈ S
    · have hcard : S.card = (tailSet S).card + 1 := (card_tailSet_add_one_of_mem h0).symm
      have hm1 : matMulVec markovM1 (dp k (tailSet S)) =
          (2 / 3 : ℚ) • matMulVec markovB (dp k (tailSet S)) := by
        ext i
        simp only [matMulVec, markovM1_eq_two_thirds_mul_B, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [dp_succ_mem h0, hm1, hcard, pow_succ']
      right; left
      rcases ih (tailSet S) with h1 | h2 | h3
      · have hstep := matMulVec_le_smul markovB_nonneg h1
        have hsmul : (2 / 3 : ℚ) • matMulVec markovB (dp k (tailSet S)) ≤
            (2 / 3 : ℚ) • (((2 / 3 : ℚ) ^ (tailSet S).card) • matMulVec markovB markovU1) :=
          fun i ↦ mul_le_mul_of_nonneg_left (hstep i) (by norm_num)
        refine hsmul.trans ?_
        rw [smul_smul]
        exact fun i ↦ mul_le_mul_of_nonneg_left (markovB_mul_u1 i) (by positivity)
      · have hstep := matMulVec_le_smul markovB_nonneg h2
        have hsmul : (2 / 3 : ℚ) • matMulVec markovB (dp k (tailSet S)) ≤
            (2 / 3 : ℚ) • (((2 / 3 : ℚ) ^ (tailSet S).card) • matMulVec markovB markovU2) :=
          fun i ↦ mul_le_mul_of_nonneg_left (hstep i) (by norm_num)
        refine hsmul.trans ?_
        rw [smul_smul]
        exact fun i ↦ mul_le_mul_of_nonneg_left (markovB_mul_u2 i) (by positivity)
      · have hstep := matMulVec_le_smul markovB_nonneg h3
        have hsmul : (2 / 3 : ℚ) • matMulVec markovB (dp k (tailSet S)) ≤
            (2 / 3 : ℚ) • (((2 / 3 : ℚ) ^ (tailSet S).card) • matMulVec markovB markovU3) :=
          fun i ↦ mul_le_mul_of_nonneg_left (hstep i) (by norm_num)
        refine hsmul.trans ?_
        rw [smul_smul, markovB_mul_u3]
    · have hcard : S.card = (tailSet S).card := (card_tailSet_of_notMem h0).symm
      rw [dp_succ_notMem h0, hcard]
      rcases ih (tailSet S) with h1 | h2 | h3
      · left
        have hstep := matMulVec_le_smul markovM0_nonneg h1
        rwa [markovM0_mul_u1] at hstep
      · right; right
        have hstep := matMulVec_le_smul markovM0_nonneg h2
        rwa [markovM0_mul_u2] at hstep
      · left
        have hstep := matMulVec_le_smul markovM0_nonneg h3
        refine hstep.trans fun i ↦ ?_
        exact mul_le_mul_of_nonneg_left (markovM0_mul_u3 i) (by positivity)

private lemma dp_empty (k : ℕ) : dp k ∅ = markovU1 := by
  induction k with
  | zero => exact dp_zero ∅
  | succ k ih =>
    have h0 : (0 : Fin (k + 1)) ∉ (∅ : Finset (Fin (k + 1))) := Finset.notMem_empty _
    have htail : tailSet (∅ : Finset (Fin (k + 1))) = ∅ := by
      ext t
      simp [tailSet]
    rw [dp_succ_notMem h0, htail, ih, markovM0_mul_u1]

private def chainWeight (m : ℕ) (σ : Fin (m + 1) → Fin 3) : ℚ :=
  markovPi (σ 0) * chainProd m σ

private lemma chainWeight_nonneg (m : ℕ) (σ : Fin (m + 1) → Fin 3) : 0 ≤ chainWeight m σ :=
  mul_nonneg (markovPi_nonneg (σ 0)) (chainProd_nonneg m σ)

private lemma chainProd_pos_of_chainWeight_pos {m : ℕ} {σ : Fin (m + 1) → Fin 3}
    (h : 0 < chainWeight m σ) : 0 < chainProd m σ :=
  pos_of_mul_pos_right h (markovPi_nonneg (σ 0))

private lemma sum_avoid_eq_dot (m : ℕ) (S : Finset (Fin m)) :
    (∑ σ : Fin (m + 1) → Fin 3, if ∀ t ∈ S, σ t.succ ≠ 0 then chainWeight m σ else 0) =
      vecDot markovPi (dp m S) := by
  have hpart : ∀ σ : Fin (m + 1) → Fin 3,
      (if ∀ t ∈ S, σ t.succ ≠ 0 then chainWeight m σ else 0) =
        ∑ a : Fin 3, if σ 0 = a ∧ ∀ t ∈ S, σ t.succ ≠ 0 then
          markovPi a * chainProd m σ else 0 := fun σ ↦ by
    have hsum : (∑ a : Fin 3, if σ 0 = a ∧ ∀ t ∈ S, σ t.succ ≠ 0 then
        markovPi a * chainProd m σ else 0) =
        if ∀ t ∈ S, σ t.succ ≠ 0 then markovPi (σ 0) * chainProd m σ else 0 := by
      rw [Finset.sum_eq_single (σ 0)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · intro h
        exact absurd (Finset.mem_univ (σ 0)) h
    exact hsum.symm
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [dp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> ring

private lemma sum_chainWeight_eq_one (m : ℕ) :
    (∑ σ : Fin (m + 1) → Fin 3, chainWeight m σ) = 1 := by
  have h := sum_avoid_eq_dot m ∅
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte, dp_empty,
    markovPi_dot_u1] at h
  exact h

private lemma sum_avoid_le (m : ℕ) (S : Finset (Fin m)) :
    (∑ σ : Fin (m + 1) → Fin 3, if ∀ t ∈ S, σ t.succ ≠ 0 then chainWeight m σ else 0) ≤
      (2 / 3 : ℚ) ^ S.card := by
  rw [sum_avoid_eq_dot]
  have hdot : ∀ u : Fin 3 → ℚ, vecDot markovPi u ≤ 1 →
      dp m S ≤ ((2 / 3 : ℚ) ^ S.card) • u → vecDot markovPi (dp m S) ≤ (2 / 3 : ℚ) ^ S.card := by
    intro u hu hle
    have h1 : vecDot markovPi (dp m S) ≤ ((2 / 3 : ℚ) ^ S.card) * vecDot markovPi u := by
      simp only [vecDot, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hle i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      calc
        markovPi i * dp m S i ≤ markovPi i * ((2 / 3 : ℚ) ^ S.card * u i) :=
          mul_le_mul_of_nonneg_left hi (markovPi_nonneg i)
        _ = (2 / 3 : ℚ) ^ S.card * (markovPi i * u i) := by ring
    exact h1.trans (mul_le_of_le_one_right (by positivity) hu)
  rcases dp_le_bound m S with h1 | h2 | h3
  · exact hdot markovU1 markovPi_dot_u1.le h1
  · exact hdot markovU2 markovPi_dot_u2 h2
  · exact hdot markovU3 markovPi_dot_u3 h3

end MarkovChain

section MainTheorem

private lemma cycle_adj_only_step {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (he : s(c.getVert i, c.getVert j) ∈ c.edges) :
    (i + 1) % c.length = j ∨ (j + 1) % c.length = i := by
  obtain ⟨k, hk_lt, hk⟩ := List.mem_iff_getElem.mp he
  have hlen : c.edges.length = c.length := Walk.length_edges c
  have hdart : c.edges[k] = s(c.getVert k, c.getVert (k + 1)) := Walk.getElem_edges hk_lt
  have hpair : s(c.getVert k, c.getVert (k + 1)) = s(c.getVert i, c.getVert j) :=
    hdart.symm.trans hk
  have hinj : ∀ a b, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b :=
    fun a b ha hb hab ↦ hc.getVert_injOn' (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) hab
  have hkp1 : (k + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  have hvert_kp1 : c.getVert (k + 1) = c.getVert ((k + 1) % c.length) := by
    by_cases hlast : k + 1 = c.length
    · rw [hlast, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hvert_kp1] at hpair
  rcases Sym2.eq_iff.mp hpair with ⟨hk_i, hk_j⟩ | ⟨hk_j, hk_i⟩
  · have hki := hinj k i (by omega) hi hk_i
    have hkj := hinj ((k + 1) % c.length) j hkp1 hj hk_j
    left; rw [← hki, hkj]
  · have hkj := hinj k j (by omega) hj hk_j
    have hki := hinj ((k + 1) % c.length) i hkp1 hi hk_i
    right; rw [← hkj, hki]

private lemma two_thirds_pow_lt_inv_card {n k : ℕ} (hn : 4 ≤ n)
    (hk : abbasiJamshedLambda * Real.logb 2 n < (k : ℝ)) :
    (2 / 3 : ℝ) ^ k < 1 / (n : ℝ) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlam_logb : abbasiJamshedLambda * Real.logb 2 n = Real.log n / Real.log (3 / 2) := by
    rw [abbasiJamshedLambda_def, Real.logb]
    field_simp
  rw [hlam_logb, div_lt_iff₀ hlog32_pos] at hk
  have hlog_lt : Real.log (n : ℝ) < Real.log ((3 / 2 : ℝ) ^ k) := by
    rw [Real.log_pow]
    linarith
  have hpow_gt : (n : ℝ) < (3 / 2 : ℝ) ^ k :=
    (Real.log_lt_log_iff hn_pos (by positivity)).mp hlog_lt
  have hinv : ((3 / 2 : ℝ) ^ k)⁻¹ < (n : ℝ)⁻¹ := inv_strictAnti₀ hn_pos hpow_gt
  have hpow23 : ((3 / 2 : ℝ) ^ k)⁻¹ = (2 / 3 : ℝ) ^ k := by
    rw [← inv_pow]
    norm_num
  rw [hpow23, ← one_div] at hinv
  exact hinv

/-- **Abbasi–Jamshed Degree Bound**: Every uniquely Hamiltonian finite simple graph `G` on `n`
vertices contains at least two distinct vertices `u ≠ v` satisfying
`G.degree u ≤ abbasiJamshedLambda * Real.logb 2 n + 4` and
`G.degree v ≤ abbasiJamshedLambda * Real.logb 2 n + 4`. -/
theorem exists_two_degree_le_of_isUniquelyHamiltonian {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUniquelyHamiltonian) :
    ∃ u v : V, u ≠ v ∧
      (G.degree u : ℝ) ≤ abbasiJamshedLambda * Real.logb 2 (Fintype.card V) + 4 ∧
      (G.degree v : ℝ) ≤ abbasiJamshedLambda * Real.logb 2 (Fintype.card V) + 4 := by
  classical
  let n : ℕ := Fintype.card V
  let bound : ℝ := abbasiJamshedLambda * Real.logb 2 n + 4
  rcases hG.three_le_card.eq_or_lt with h3 | h4
  · have hlt1 : 1 < Fintype.card V := by omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hlt1
    have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by
      have : 1 ≤ n := by omega
      exact_mod_cast this)
    have hlam_pos : 0 < abbasiJamshedLambda := lt_trans zero_lt_one one_lt_abbasiJamshedLambda
    have hdeg_le : ∀ w : V, (G.degree w : ℝ) ≤ bound := fun w ↦ by
      have hlt : G.degree w < Fintype.card V := G.degree_lt_card_verts w
      have h2 : (G.degree w : ℝ) ≤ 2 := by exact_mod_cast (by omega : G.degree w ≤ 2)
      have h4le : (4 : ℝ) ≤ bound := by
        dsimp only [bound]
        linarith [mul_nonneg hlam_pos.le hlog_nn]
      linarith
    exact ⟨u, v, huv, hdeg_le u, hdeg_le v⟩
  · have hn4 : 4 ≤ n := h4
    let lowVerts : Finset V := Finset.univ.filter fun v : V ↦ (G.degree v : ℝ) ≤ bound
    by_cases hlow : 2 ≤ lowVerts.card
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlow
      exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
    · have hle1 : lowVerts.card ≤ 1 := by omega
      obtain ⟨w₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := if hne : lowVerts.Nonempty then hne.choose else w₀
      have hv₀_high : ∀ y : V, y ≠ v₀ → bound < (G.degree y : ℝ) := by
        intro y hy
        by_contra! hle
        have hy_mem : y ∈ lowVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩
        have hv₀_mem : v₀ ∈ lowVerts := by
          have hne : lowVerts.Nonempty := ⟨y, hy_mem⟩
          simp only [v₀, hne, dite_true]
          exact hne.choose_spec
        exact hy (Finset.card_le_one.mp hle1 y hy_mem v₀ hv₀_mem)
      obtain ⟨r, c₀, hc₀, -⟩ := isUniquelyHamiltonian_iff.mp hG
      let c : G.Walk v₀ v₀ := c₀.rotate v₀ (hc₀.mem_support v₀)
      have hc : c.IsHamiltonianCycle := hc₀.rotate (hc₀.mem_support v₀)
      have hclen : c.length = n := hc.length_eq
      let m : ℕ := n - 3
      have hm_add : m + 3 = n := by omega
      have hget_inj : Function.Injective (fun i : Fin n ↦ c.getVert i.val) := fun i j hij ↦
        Fin.ext (hc.isCycle.getVert_injOn'
          (Set.mem_Iio.mpr (by rw [hclen]; exact i.isLt))
          (Set.mem_Iio.mpr (by rw [hclen]; exact j.isLt)) hij)
      have hget_surj : ∀ w : V, ∃ i : Fin n, c.getVert i.val = w :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hget_inj, Fintype.card_fin n⟩ |>.2
      have hred_pair : ∀ {i j : ℕ}, i < n → j < n → s(c.getVert i, c.getVert j) ∈ c.edges →
          (i + 1) % n = j ∨ (j + 1) % n = i := fun hi hj he ↦ by
        simpa only [hclen] using cycle_adj_only_step hc.isCycle (hclen ▸ hi) (hclen ▸ hj) he
      have hred_card : ∀ y : V, (Finset.univ.filter fun w : V ↦ s(y, w) ∈ c.edges).card ≤ 2 := by
        intro y
        obtain ⟨k, hk⟩ := hget_surj y
        let a₁ : V := c.getVert ((k.val + 1) % n)
        let a₂ : V := c.getVert (if k.val = 0 then n - 1 else k.val - 1)
        have hsub : (Finset.univ.filter fun w : V ↦ s(y, w) ∈ c.edges) ⊆ {a₁, a₂} := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨j, hj⟩ := hget_surj w
          have hpair := hred_pair k.isLt j.isLt (by simpa only [hk, hj] using hw.2)
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hpair with h1 | h2
          · left; rw [← hj, ← h1]
          · right
            have hj_eq : j.val = if k.val = 0 then n - 1 else k.val - 1 := by
              by_cases hjlast : j.val + 1 = n
              · have hk0 : k.val = 0 := by rw [← h2, hjlast, Nat.mod_self]
                simp [hk0]; omega
              · have hlt : j.val + 1 < n := by omega
                rw [Nat.mod_eq_of_lt hlt] at h2
                have hk0 : k.val ≠ 0 := by omega
                simp [hk0]; omega
            rw [← hj, hj_eq]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      let greenNb (y : V) : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦
        G.Adj y (c.getVert (t.val + 2)) ∧ s(y, c.getVert (t.val + 2)) ∉ c.edges
      let badVerts : Finset V := Finset.univ.filter fun y : V ↦
        y ≠ v₀ ∧ ¬ (G.Adj v₀ y ∧ s(v₀, y) ∉ c.edges)
      have hbad_lt_n : badVerts.card < n := by
        have hsub : badVerts ⊆ Finset.univ.erase v₀ := fun y hy ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, Finset.mem_univ y⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
        change badVerts.card ≤ n - 1 at hle
        omega
      have hdeg_le_green : ∀ y ∈ badVerts, G.degree y ≤ (greenNb y).card + 4 := fun y hy ↦ by
        have hsub : G.neighborFinset y ⊆
            (Finset.univ.filter fun w : V ↦ s(y, w) ∈ c.edges) ∪
              {c.getVert 1, c.getVert (m + 2)} ∪
              (greenNb y).image (fun t : Fin m ↦ c.getVert (t.val + 2)) := by
          intro w hw
          rw [mem_neighborFinset] at hw
          by_cases hred : s(y, w) ∈ c.edges
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hred⟩))
          · obtain ⟨j, hj⟩ := hget_surj w
            by_cases hj0 : j.val = 0
            · exfalso
              have hwv₀ : w = v₀ := by rw [← hj, hj0, Walk.getVert_zero]
              have hybad := (Finset.mem_filter.mp hy).2.2
              rw [hwv₀] at hw hred
              exact hybad ⟨hw.symm, by rwa [Sym2.eq_swap]⟩
            · by_cases hj1 : j.val = 1
              · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                rw [Finset.mem_insert]; left; rw [← hj, hj1]
              · by_cases hjm : j.val = m + 2
                · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  rw [Finset.mem_insert, Finset.mem_singleton]; right; rw [← hj, hjm]
                · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
                  let t : Fin m := ⟨j.val - 2, by omega⟩
                  have ht_eq : t.val + 2 = j.val := by dsimp only [t]; omega
                  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_, ?_⟩, ?_⟩
                  · rwa [ht_eq, hj]
                  · rwa [ht_eq, hj]
                  · rw [ht_eq, hj]
        rw [← G.card_neighborFinset_eq_degree]
        have h1 := Finset.card_le_card hsub
        have h2 := h1.trans (Finset.card_union_le _ _)
        have h3 := Finset.card_union_le
          (Finset.univ.filter fun w : V ↦ s(y, w) ∈ c.edges)
          ({c.getVert 1, c.getVert (m + 2)} : Finset V)
        have h4c := hred_card y
        have h5c : ({c.getVert 1, c.getVert (m + 2)} : Finset V).card ≤ 2 := Finset.card_le_two
        have h6c : ((greenNb y).image (fun t : Fin m ↦ c.getVert (t.val + 2))).card ≤
            (greenNb y).card := Finset.card_image_le
        omega
      let avoid (y : V) : Finset (Fin (m + 1) → Fin 3) :=
        Finset.univ.filter fun σ ↦ ∀ t ∈ greenNb y, σ t.succ ≠ 0
      have havoid_lt : ∀ y ∈ badVerts,
          (∑ σ ∈ avoid y, (chainWeight m σ : ℝ)) < 1 / (n : ℝ) := fun y hy ↦ by
        have hq : (∑ σ ∈ avoid y, chainWeight m σ) ≤ (2 / 3 : ℚ) ^ (greenNb y).card := by
          simpa [avoid, Finset.sum_filter] using sum_avoid_le m (greenNb y)
        have hr : (∑ σ ∈ avoid y, (chainWeight m σ : ℝ)) ≤ (2 / 3 : ℝ) ^ (greenNb y).card := by
          have hr' : ((∑ σ ∈ avoid y, chainWeight m σ : ℚ) : ℝ) ≤
              (((2 / 3 : ℚ) ^ (greenNb y).card : ℚ) : ℝ) := by exact_mod_cast hq
          simpa using hr'
        have hy_ne : y ≠ v₀ := (Finset.mem_filter.mp hy).2.1
        have hdeg_gt := hv₀_high y hy_ne
        have hdeg_le : (G.degree y : ℝ) ≤ ((greenNb y).card : ℝ) + 4 := by
          exact_mod_cast hdeg_le_green y hy
        have hk_gt : abbasiJamshedLambda * Real.logb 2 n < ((greenNb y).card : ℝ) := by
          dsimp only [bound] at hdeg_gt
          linarith
        exact hr.trans_lt (two_thirds_pow_lt_inv_card hn4 hk_gt)
      have hex_good : ∃ σ : Fin (m + 1) → Fin 3,
          0 < chainWeight m σ ∧ ∀ y ∈ badVerts, σ ∉ avoid y := by
        by_contra! hall
        let uncov : (Fin (m + 1) → Fin 3) → ℝ := fun σ ↦
          ∑ y ∈ badVerts, if σ ∈ avoid y then (1 : ℝ) else 0
        have hle_uncov : ∀ σ : Fin (m + 1) → Fin 3,
            (chainWeight m σ : ℝ) ≤ (chainWeight m σ : ℝ) * uncov σ := fun σ ↦ by
          by_cases hpos : 0 < chainWeight m σ
          · obtain ⟨y, hy_bad, hy_av⟩ := hall σ hpos
            have h1_le : (1 : ℝ) ≤ uncov σ := by
              have hterm : (if σ ∈ avoid y then (1 : ℝ) else 0) = 1 := by simp [hy_av]
              have hsing := Finset.single_le_sum (f := fun z ↦ if σ ∈ avoid z then (1 : ℝ) else 0)
                (fun z _ ↦ by split_ifs <;> norm_num) hy_bad
              linarith
            have hposR : (0 : ℝ) ≤ (chainWeight m σ : ℝ) := by exact_mod_cast hpos.le
            exact le_mul_of_one_le_right hposR h1_le
          · have hzero : chainWeight m σ = 0 :=
              le_antisymm (not_lt.mp hpos) (chainWeight_nonneg m σ)
            simp [hzero]
        have hsum_w : (∑ σ : Fin (m + 1) → Fin 3, (chainWeight m σ : ℝ)) = 1 := by
          have hw : ((∑ σ : Fin (m + 1) → Fin 3, chainWeight m σ : ℚ) : ℝ) = 1 := by
            exact_mod_cast sum_chainWeight_eq_one m
          simpa using hw
        have hsum_ge : (1 : ℝ) ≤
            ∑ σ : Fin (m + 1) → Fin 3, (chainWeight m σ : ℝ) * uncov σ :=
          hsum_w ▸ Finset.sum_le_sum fun σ _ ↦ hle_uncov σ
        have hswap : (∑ σ : Fin (m + 1) → Fin 3, (chainWeight m σ : ℝ) * uncov σ) =
            ∑ y ∈ badVerts, ∑ σ ∈ avoid y, (chainWeight m σ : ℝ) := by
          simp only [uncov, Finset.mul_sum, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [avoid]
        have hsum_lt : (∑ y ∈ badVerts, ∑ σ ∈ avoid y, (chainWeight m σ : ℝ)) < 1 := by
          by_cases hne : badVerts.Nonempty
          · have hlt_sum := Finset.sum_lt_sum_of_nonempty hne havoid_lt
            rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hbad_ltR : (badVerts.card : ℝ) < (n : ℝ) := by exact_mod_cast hbad_lt_n
            have hmul_lt : (badVerts.card : ℝ) * (1 / (n : ℝ)) < (n : ℝ) * (1 / (n : ℝ)) :=
              mul_lt_mul_of_pos_right hbad_ltR (one_div_pos.mpr hn_pos)
            rw [mul_one_div_cancel hn_pos.ne'] at hmul_lt
            exact hlt_sum.trans hmul_lt
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact zero_lt_one
        linarith
      obtain ⟨σ, hσ_pos, hσ_cov⟩ := hex_good
      have hcp_pos : 0 < chainProd m σ := chainProd_pos_of_chainWeight_pos hσ_pos
      let X : Set V := insert v₀ {w : V | ∃ t : Fin m, σ t.succ = 0 ∧ w = c.getVert (t.val + 2)}
      have hXne : X.Nonempty := ⟨v₀, Set.mem_insert _ _⟩
      have hno_edge_v0 : ∀ t : Fin m, s(v₀, c.getVert (t.val + 2)) ∉ c.edges := fun t he ↦ by
        have hv0 : c.getVert 0 = v₀ := Walk.getVert_zero c
        have he0 : s(c.getVert 0, c.getVert (t.val + 2)) ∈ c.edges := by rwa [hv0]
        rcases hred_pair (by omega) (by omega) he0 with h1 | h2
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hred : G.IsRedIndependent {e | e ∈ c.edges} X := by
        intro x y hx hy hadj hmem
        rcases hx with rfl | ⟨t₁, hσ₁, rfl⟩
        · rcases hy with rfl | ⟨t₂, _, rfl⟩
          · exact G.loopless.irrefl _ hadj
          · exact hno_edge_v0 t₂ hmem
        · rcases hy with rfl | ⟨t₂, hσ₂, rfl⟩
          · exact hno_edge_v0 t₁ (Sym2.eq_swap ▸ hmem)
          · rcases hred_pair (by omega) (by omega) hmem with h1 | h2
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              let s : Fin m := ⟨t₁.val + 1, by omega⟩
              have hsc : s.castSucc = t₁.succ := Fin.ext rfl
              have hss : s.succ = t₂.succ := Fin.ext (by simp only [Fin.val_succ, s]; omega)
              exact chainProd_pos_not_zero_zero m σ hcp_pos s ⟨hsc ▸ hσ₁, hss ▸ hσ₂⟩
            · rw [Nat.mod_eq_of_lt (by omega)] at h2
              let s : Fin m := ⟨t₂.val + 1, by omega⟩
              have hsc : s.castSucc = t₂.succ := Fin.ext rfl
              have hss : s.succ = t₁.succ := Fin.ext (by simp only [Fin.val_succ, s]; omega)
              exact chainProd_pos_not_zero_zero m σ hcp_pos s ⟨hsc ▸ hσ₂, hss ▸ hσ₁⟩
      have hgreen : G.IsWeaklyGreenDominating {e | e ∈ c.edges} X := by
        intro x y hx hadj hmem
        have hy_ne_v0 : y ≠ v₀ := by
          rintro rfl
          rcases hx with rfl | ⟨t, _, rfl⟩
          · exact G.loopless.irrefl _ hadj
          · exact hno_edge_v0 t (Sym2.eq_swap ▸ hmem)
        by_cases hgv0 : G.Adj v₀ y ∧ s(v₀, y) ∉ c.edges
        · exact ⟨v₀, Set.mem_insert _ _, hgv0.1.symm, fun h ↦ hgv0.2 (Sym2.eq_swap ▸ h)⟩
        · have hy_bad : y ∈ badVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne_v0, hgv0⟩
          have hnot_av := hσ_cov y hy_bad
          simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
            not_not] at hnot_av
          obtain ⟨t, ht_green, hσt⟩ := hnot_av
          have ht_spec := (Finset.mem_filter.mp ht_green).2
          exact ⟨c.getVert (t.val + 2), Set.mem_insert_of_mem _ ⟨t, hσt, rfl⟩,
            ht_spec.1, ht_spec.2⟩
      exact absurd hG (not_isUniquelyHamiltonian_of_redGreen hc.isCycle hc.mem_support
        hXne hred hgreen)

end MainTheorem

section Witnesses

/-- Numerical lower bound `3 < abbasiJamshedLambda * 2` (since `abbasiJamshedLambda > 3 / 2`). -/
theorem three_lt_abbasiJamshedLambda_mul_two : (3 : ℝ) < abbasiJamshedLambda * 2 := by
  linarith [six_lt_four_mul_abbasiJamshedLambda]

/-- Concrete witness on `K₃ = ⊤ : SimpleGraph (Fin 3)`: `K₃` is uniquely Hamiltonian and its
vertices `0 ≠ 1` explicitly satisfy the Abbasi–Jamshed degree bound. -/
theorem abbasiJamshed_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsUniquelyHamiltonian ∧ (0 : Fin 3) ≠ 1 ∧
      ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℝ) ≤
        abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 3)) + 4 ∧
      ((⊤ : SimpleGraph (Fin 3)).degree 1 : ℝ) ≤
        abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 3)) + 4 := by
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin]
    exact Real.logb_nonneg (by norm_num) (by norm_num)
  have hlam_pos : 0 < abbasiJamshedLambda := lt_trans zero_lt_one one_lt_abbasiJamshedLambda
  have hdeg0 : ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℝ) = 2 := by norm_num
  have hdeg1 : ((⊤ : SimpleGraph (Fin 3)).degree 1 : ℝ) = 2 := by norm_num
  refine ⟨isUniquelyHamiltonian_top_fin_three, by decide, ?_, ?_⟩
  · linarith [mul_nonneg hlam_pos.le hlog_nn]
  · linarith [mul_nonneg hlam_pos.le hlog_nn]

/-- Non-vacuity witness on `cycleGraph 5`: `cycleGraph 5` is uniquely Hamiltonian, satisfies
`SimpleGraph.exists_two_degree_le_of_isUniquelyHamiltonian`, and has explicit degree `2` at
`0 ≠ 1`. -/
theorem abbasiJamshed_cycleGraph_five :
    (cycleGraph 5).IsUniquelyHamiltonian ∧
      (∃ u v : Fin 5, u ≠ v ∧
        ((cycleGraph 5).degree u : ℝ) ≤
          abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 5)) + 4 ∧
        ((cycleGraph 5).degree v : ℝ) ≤
          abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 5)) + 4) ∧
      (0 : Fin 5) ≠ 1 ∧
      ((cycleGraph 5).degree 0 : ℝ) ≤
        abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 5)) + 4 ∧
      ((cycleGraph 5).degree 1 : ℝ) ≤
        abbasiJamshedLambda * Real.logb 2 (Fintype.card (Fin 5)) + 4 := by
  have hUH : (cycleGraph 5).IsUniquelyHamiltonian := isUniquelyHamiltonian_cycleGraph (by decide)
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card (Fin 5)) := by
    rw [Fintype.card_fin]
    exact Real.logb_nonneg (by norm_num) (by norm_num)
  have hlam_pos : 0 < abbasiJamshedLambda := lt_trans zero_lt_one one_lt_abbasiJamshedLambda
  have hdeg0 : ((cycleGraph 5).degree 0 : ℝ) = 2 := by
    have hd : (cycleGraph 5).degree 0 = 2 := cycleGraph_degree_three_le
    exact_mod_cast hd
  have hdeg1 : ((cycleGraph 5).degree 1 : ℝ) = 2 := by
    have hd : (cycleGraph 5).degree 1 = 2 := cycleGraph_degree_three_le
    exact_mod_cast hd
  refine ⟨hUH, exists_two_degree_le_of_isUniquelyHamiltonian hUH, by decide, ?_, ?_⟩
  · linarith [mul_nonneg hlam_pos.le hlog_nn]
  · linarith [mul_nonneg hlam_pos.le hlog_nn]

/-- Obstruction witness on `K₁₆ = ⊤ : SimpleGraph (Fin 16)`: every vertex has degree `15`, which
exceeds `abbasiJamshedLambda * Real.logb 2 16 + 4 < 12`, so `K₁₆` is not uniquely Hamiltonian. -/
theorem not_isUniquelyHamiltonian_top_fin_sixteen :
    ¬ (⊤ : SimpleGraph (Fin 16)).IsUniquelyHamiltonian := by
  intro hUH
  obtain ⟨u, _, _, hu, _⟩ := exists_two_degree_le_of_isUniquelyHamiltonian hUH
  have hdeg : ((⊤ : SimpleGraph (Fin 16)).degree u : ℝ) = 15 := by
    have hd : (⊤ : SimpleGraph (Fin 16)).degree u = 15 := by simp
    exact_mod_cast hd
  have hlog : Real.logb 2 (Fintype.card (Fin 16)) = 4 := by
    rw [Fintype.card_fin]
    have hpow : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [hpow, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hdeg, hlog] at hu
  linarith [abbasiJamshedLambda_lt_two]

end Witnesses

end SimpleGraph
