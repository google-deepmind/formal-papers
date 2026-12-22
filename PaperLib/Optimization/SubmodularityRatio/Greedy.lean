module

public import PaperLib.Optimization.SubmodularityRatio.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate-Pool Greedy and Noisy-Surrogate Maximization under Submodularity Ratio

Trajectory operators and exponential approximation bounds for candidate-pool greedy maximization of
monotone set functions governed by the submodularity ratio $\gamma_{U, k}(f)$ and multiplicative
noisy surrogates:

1. **Step-gain defect recurrences**: `greedy_defect_le_pow`, `greedy_approx_of_step_gain`, and
   `noisy_greedy_defect_le`.
2. **Candidate-pool greedy iterator**: `greedyPoolStep`, `greedyPoolSeq`, `greedyPoolSet` with
   monotonicity, subset, cardinality, and telescoping step-gain identities.
3. **Exponential approximation guarantees**: `(1 - exp(-β * γ))` approximate-submodular bound
   (`greedy_approx_of_submodularityRatio`) and multiplicative noisy-surrogate bound
   (`noisy_greedy_approx_of_submodular`).

## Main declarations

* `greedy_defect_le_pow`, `greedy_approx_of_step_gain`, `noisy_greedy_defect_le`.
* `greedyPoolStep`, `greedyPoolSeq`, `greedyPoolSet`, `sum_step_gains_greedyPoolSeq`.
* `greedy_approx_of_submodularityRatio`, `noisy_greedy_approx_of_submodular`.
-/

@[expose] public section

/-! ### Active disjoint pairs and the submodularity ratio -/

section GreedyEngine

/-- Exact inductive remainder bound for a `k`-step greedy gain sequence satisfying
`α / k * (P - ∑ j < i, A j) ≤ A i` at each iteration `i < k`. -/
theorem greedy_defect_le_pow {P α : ℝ} {k : ℕ} {A : ℕ → ℝ} (hk : 1 ≤ k) (hα : α ≤ k)
    (hstep : ∀ i < k, α / k * (P - ∑ j ∈ Finset.range i, A j) ≤ A i) :
    ∀ m ≤ k, P - ∑ j ∈ Finset.range m, A j ≤ (1 - α / k) ^ m * P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase_nonneg : 0 ≤ 1 - α / k := by
    rw [sub_nonneg, div_le_one hk_pos]
    exact hα
  intro m hm
  induction m with
  | zero => simp
  | succ i ih =>
    have hi : i < k := Nat.lt_of_succ_le hm
    have hAi := hstep i hi
    have hih := ih (Nat.le_of_lt hi)
    let rem := P - ∑ j ∈ Finset.range i, A j
    rw [Finset.sum_range_succ]
    calc
      P - (∑ j ∈ Finset.range i, A j + A i) = rem - A i := by ring
      _ ≤ rem - α / k * rem := by linarith
      _ = (1 - α / k) * rem := by ring
      _ ≤ (1 - α / k) * ((1 - α / k) ^ i * P) := mul_le_mul_of_nonneg_left hih hbase_nonneg
      _ = (1 - α / k) ^ (i + 1) * P := by rw [pow_succ']; ring

/-- Both the exact `(1 - (1 - α / k) ^ k) * P` lower bound and the exponential
`(1 - Real.exp (-α)) * P` lower bound follow for any `k`-step greedy gain sequence. -/
theorem greedy_approx_of_step_gain {P α : ℝ} {k : ℕ} {A : ℕ → ℝ} (hk : 1 ≤ k) (hP : 0 ≤ P)
    (hα : α ≤ k) (hstep : ∀ i < k, α / k * (P - ∑ j ∈ Finset.range i, A j) ≤ A i) :
    (1 - (1 - α / k) ^ k) * P ≤ ∑ j ∈ Finset.range k, A j ∧
      (1 - Real.exp (-α)) * P ≤ ∑ j ∈ Finset.range k, A j := by
  have hdef := greedy_defect_le_pow hk hα hstep k le_rfl
  have hpoly : (1 - (1 - α / k) ^ k) * P ≤ ∑ j ∈ Finset.range k, A j := by linarith
  refine ⟨hpoly, ?_⟩
  have hexp : (1 - α / k) ^ k ≤ Real.exp (-α) := Real.one_sub_div_pow_le_exp_neg hα
  have hmul : (1 - Real.exp (-α)) * P ≤ (1 - (1 - α / k) ^ k) * P :=
    mul_le_mul_of_nonneg_right (by linarith) hP
  exact hmul.trans hpoly

/-- Exact inductive remainder bound for a `d`-step noisy greedy gain sequence satisfying
`A i ≥ 0` and `(q / d) * P - (1 - q + q / d) * ∑ j < i, A j ≤ A i` for `0 ≤ q ≤ 1`. -/
theorem noisy_greedy_defect_le {P q : ℝ} {d : ℕ} {A : ℕ → ℝ} (hd : 1 ≤ d)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA_nonneg : ∀ i < d, 0 ≤ A i)
    (hstep : ∀ i < d,
      q / d * P - (1 - q + q / d) * (∑ j ∈ Finset.range i, A j) ≤ A i) :
    ∀ m ≤ d, P - ∑ j ∈ Finset.range m, A j ≤
      (1 - q / d) ^ m * P + (m : ℝ) * (1 - q) * (∑ j ∈ Finset.range m, A j) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hqd_le : q ≤ d := hq1.trans (by exact_mod_cast hd)
  have hbase : 0 ≤ 1 - q / d := by
    rw [sub_nonneg, div_le_one hd_pos]
    exact hqd_le
  intro m hm
  induction m with
  | zero => simp
  | succ i ih =>
    have hi : i < d := Nat.lt_of_succ_le hm
    have hAi := hstep i hi
    have hAi0 := hA_nonneg i hi
    have hih := ih (Nat.le_of_lt hi)
    let Si := ∑ j ∈ Finset.range i, A j
    have hSi_nonneg : 0 ≤ Si :=
      Finset.sum_nonneg fun j hj ↦ hA_nonneg j ((Finset.mem_range.mp hj).trans hi)
    have hstep1 : P - (Si + A i) ≤ (1 - q / d) * (P - Si) + (1 - q) * Si := by
      linarith
    have hstep2 : (1 - q / d) * (P - Si) ≤
        (1 - q / d) ^ (i + 1) * P + (1 - q / d) * ((i : ℝ) * (1 - q) * Si) := by
      have hm1 := mul_le_mul_of_nonneg_left hih hbase
      simpa [pow_succ', mul_add, mul_assoc] using hm1
    have hqd_nonneg : 0 ≤ q / d := div_nonneg hq0 hd_pos.le
    have hi_nonneg : 0 ≤ (i : ℝ) * (1 - q) * Si :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg i) h1q) hSi_nonneg
    have hdrop : (1 - q / d) * ((i : ℝ) * (1 - q) * Si) ≤ (i : ℝ) * (1 - q) * Si := by
      nlinarith
    have hgrow : ((i : ℝ) + 1) * (1 - q) * Si ≤ ((i : ℝ) + 1) * (1 - q) * (Si + A i) := by
      have hc : 0 ≤ ((i : ℝ) + 1) * (1 - q) := mul_nonneg (by positivity) h1q
      exact mul_le_mul_of_nonneg_left (by linarith) hc
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    change P - (Si + A i) ≤ (1 - q / d) ^ (i + 1) * P + ((i : ℝ) + 1) * (1 - q) * (Si + A i)
    linarith

variable {E : Type*} [DecidableEq E]

/-- One greedy selection step over a finite candidate pool `D` under element-subset score
`score : E → Finset E → ℝ`, adjoining a maximizer of `fun x ↦ score x S` on `D` when `D` is
nonempty. -/
noncomputable def greedyPoolStep (score : E → Finset E → ℝ) (D S : Finset E) : Finset E :=
  if hD : D.Nonempty then
    insert (Classical.choose (Finset.exists_max_image D (fun x ↦ score x S) hD)) S
  else
    S

/-- On an empty candidate pool, `greedyPoolStep` leaves the current set `S` unchanged. -/
theorem greedyPoolStep_of_empty (score : E → Finset E → ℝ) (S : Finset E) :
    greedyPoolStep score ∅ S = S := by
  simp [greedyPoolStep]

/-- On a nonempty pool `D`, `greedyPoolStep` inserts a `score`-maximizing element `m ∈ D`. -/
theorem exists_mem_greedyPoolStep {score : E → Finset E → ℝ} {D S : Finset E} (hD : D.Nonempty) :
    ∃ m ∈ D, greedyPoolStep score D S = insert m S ∧ ∀ y ∈ D, score y S ≤ score m S := by
  let hmax := Finset.exists_max_image D (fun x ↦ score x S) hD
  refine ⟨Classical.choose hmax, (Classical.choose_spec hmax).1, ?_, (Classical.choose_spec hmax).2⟩
  simp [greedyPoolStep, hD]

/-- Each greedy step `greedyPoolStep score D S` contains the previous set `S`. -/
theorem subset_greedyPoolStep (score : E → Finset E → ℝ) (D S : Finset E) :
    S ⊆ greedyPoolStep score D S := by
  by_cases hD : D.Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_greedyPoolStep (score := score) (S := S) hD
    rw [heq]
    exact Finset.subset_insert m S
  · simp [greedyPoolStep, hD]

/-- If `S ⊆ D`, then `greedyPoolStep score D S` remains inside the candidate pool `D`. -/
theorem greedyPoolStep_subset {score : E → Finset E → ℝ} {D S : Finset E} (hSD : S ⊆ D) :
    greedyPoolStep score D S ⊆ D := by
  by_cases hD : D.Nonempty
  · obtain ⟨m, hmD, heq, _⟩ := exists_mem_greedyPoolStep (score := score) (S := S) hD
    rw [heq]
    exact Finset.insert_subset_iff.mpr ⟨hmD, hSD⟩
  · simp [greedyPoolStep, hD, hSD]

/-- One greedy step increases the cardinality of `S` by at most `1`. -/
theorem card_greedyPoolStep_le (score : E → Finset E → ℝ) (D S : Finset E) :
    (greedyPoolStep score D S).card ≤ S.card + 1 := by
  by_cases hD : D.Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_greedyPoolStep (score := score) (S := S) hD
    rw [heq]
    exact Finset.card_insert_le m S
  · simp [greedyPoolStep, hD]

/-- Iterated greedy subset sequence starting from `∅` over candidate pool `D`. -/
noncomputable def greedyPoolSeq (score : E → Finset E → ℝ) (D : Finset E) : ℕ → Finset E
  | 0 => ∅
  | i + 1 => greedyPoolStep score D (greedyPoolSeq score D i)

@[simp, grind =]
theorem greedyPoolSeq_zero (score : E → Finset E → ℝ) (D : Finset E) :
    greedyPoolSeq score D 0 = ∅ := rfl

/-- Step recurrence unfolding `greedyPoolSeq score D (i + 1)` via `greedyPoolStep`. -/
theorem greedyPoolSeq_succ (score : E → Finset E → ℝ) (D : Finset E) (i : ℕ) :
    greedyPoolSeq score D (i + 1) = greedyPoolStep score D (greedyPoolSeq score D i) := rfl

/-- The subset selected after `k` greedy iterations over candidate pool `D`. -/
noncomputable def greedyPoolSet (score : E → Finset E → ℝ) (D : Finset E) (k : ℕ) : Finset E :=
  greedyPoolSeq score D k

theorem greedyPoolSet_def (score : E → Finset E → ℝ) (D : Finset E) (k : ℕ) :
    greedyPoolSet score D k = greedyPoolSeq score D k := rfl

@[simp, grind =]
theorem greedyPoolSet_zero (score : E → Finset E → ℝ) (D : Finset E) :
    greedyPoolSet score D 0 = ∅ := rfl

@[simp, grind =]
theorem greedyPoolSet_of_empty (score : E → Finset E → ℝ) (k : ℕ) :
    greedyPoolSet score ∅ k = ∅ := by
  induction k with
  | zero => rfl
  | succ i ih =>
    change greedyPoolStep score ∅ (greedyPoolSet score ∅ i) = ∅
    rw [ih, greedyPoolStep_of_empty]

/-- The greedy sequence `greedyPoolSeq score D` is monotone under set inclusion. -/
theorem greedyPoolSeq_mono (score : E → Finset E → ℝ) (D : Finset E) :
    Monotone (greedyPoolSeq score D) :=
  monotone_nat_of_le_succ fun i ↦ subset_greedyPoolStep score D (greedyPoolSeq score D i)

/-- The greedy subset `greedyPoolSet score D` is monotone in the step budget. -/
theorem greedyPoolSet_mono (score : E → Finset E → ℝ) (D : Finset E) :
    Monotone (greedyPoolSet score D) :=
  greedyPoolSeq_mono score D

/-- Every iterate `greedyPoolSeq score D i` is contained in the candidate pool `D`. -/
theorem greedyPoolSeq_subset (score : E → Finset E → ℝ) (D : Finset E) (i : ℕ) :
    greedyPoolSeq score D i ⊆ D := by
  induction i with
  | zero => exact Finset.empty_subset D
  | succ j ih => exact greedyPoolStep_subset ih

/-- The `k`-step greedy output `greedyPoolSet score D k` is contained in `D`. -/
theorem greedyPoolSet_subset (score : E → Finset E → ℝ) (D : Finset E) (k : ℕ) :
    greedyPoolSet score D k ⊆ D :=
  greedyPoolSeq_subset score D k

/-- After `i` steps, `greedyPoolSeq score D i` has cardinality at most `i`. -/
theorem card_greedyPoolSeq_le (score : E → Finset E → ℝ) (D : Finset E) (i : ℕ) :
    (greedyPoolSeq score D i).card ≤ i := by
  induction i with
  | zero => simp
  | succ j ih =>
    exact (card_greedyPoolStep_le score D (greedyPoolSeq score D j)).trans
      (Nat.add_le_add_right ih 1)

/-- The `k`-step greedy output `greedyPoolSet score D k` has cardinality at most `k`. -/
theorem card_greedyPoolSet_le (score : E → Finset E → ℝ) (D : Finset E) (k : ℕ) :
    (greedyPoolSet score D k).card ≤ k :=
  card_greedyPoolSeq_le score D k

/-- Telescoping sum of single-step objective gains along `greedyPoolSeq` when `f ∅ = 0`. -/
theorem sum_step_gains_greedyPoolSeq (f : Finset E → ℝ) (h0 : f ∅ = 0)
    (score : E → Finset E → ℝ) (D : Finset E) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        (f (greedyPoolSeq score D (i + 1)) - f (greedyPoolSeq score D i)) =
      f (greedyPoolSet score D k) := by
  induction k with
  | zero => simp [h0]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    simp [greedyPoolSet_def]

section FintypeGreedy
variable [Fintype E]

/-- **General Approximate-Submodular Greedy Guarantee**: for any monotone set function
`f : Finset E → ℝ` with `f ∅ = 0`, `k ≥ 1` iterations of greedy marginal-gain maximization over a
candidate pool `D` produce `S_G = greedyPoolSet (fun x S ↦ f (insert x S)) D k` satisfying both
the exact polynomial bound and `(1 - exp(-γ_{S_G, k}(f))) * f T ≤ f S_G` for every `T ⊆ D` with
`T.card ≤ k`. -/
theorem greedy_approx_of_submodularityRatio {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    (D : Finset E) {k : ℕ} (hk : 1 ≤ k) {T : Finset E} (hTD : T ⊆ D) (hTk : T.card ≤ k) :
    (1 - (1 - submodularityRatio f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) k / k) ^ k) *
        f T ≤
        f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) ∧
      (1 - Real.exp (- submodularityRatio f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) k)) *
        f T ≤
        f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) := by
  let S_G := greedyPoolSet (fun x S ↦ f (insert x S)) D k
  let score : E → Finset E → ℝ := fun x S ↦ f (insert x S)
  let seq := greedyPoolSeq score D
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  let γ := submodularityRatio f S_G k
  have hP : 0 ≤ f T := h0 ▸ hf (Finset.empty_subset T)
  have hγ0 : 0 ≤ γ := hf.submodularityRatio_nonneg S_G k
  have hγk : γ ≤ k := (submodularityRatio_le_one f S_G hk).trans (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ i < k, γ / k * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i hi
    have hsum_i : ∑ j ∈ Finset.range i, A j = f (seq i) :=
      sum_step_gains_greedyPoolSeq f h0 score D i
    rw [hsum_i]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hf (subset_greedyPoolStep score D (seq i)))
    by_cases hrem : f T - f (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hγ0 hk_pos.le) hrem).trans hAi_nonneg
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hRi0
        have hTsub : T ⊆ seq i := Finset.sdiff_eq_empty_iff_subset.mp hRi0
        linarith [hf hTsub]
      have hD_ne : D.Nonempty := hRi_ne.mono ((Finset.sdiff_subset).trans hTD)
      obtain ⟨m, _, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hD_ne
      have hseq_sub : seq i ⊆ S_G := greedyPoolSeq_mono score D (Nat.le_of_lt hi)
      have hRi_card : Ri.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hTk
      have hdisj : Disjoint (seq i) Ri := Finset.disjoint_sdiff
      have hmul := hf.submodularityRatio_mul_contractSetFn_le hseq_sub hRi_card hdisj
      have hT_le : f T - f (seq i) ≤ contractSetFn f (seq i) Ri := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ Ri ∪ seq i := by
          intro x hx
          by_cases hx_seq : x ∈ seq i
          · exact Finset.mem_union_right _ hx_seq
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_seq⟩)
        linarith [hf hsubT]
      have hsum_le : ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ (Ri.card : ℝ) * A i := by
        have hterm : ∀ x ∈ Ri, marginalReturn f x (seq i) ≤ A i := by
          intro x hx
          have hxD : x ∈ D := hTD (Finset.sdiff_subset hx)
          have hsc := hm_max x hxD
          dsimp [A, seq]
          rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
          exact sub_le_sub_right hsc (f (seq i))
        calc
          ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le_Ai : (Ri.card : ℝ) * A i ≤ (k : ℝ) * A i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
      have hmain : γ * (f T - f (seq i)) ≤ (k : ℝ) * A i := by
        calc
          γ * (f T - f (seq i)) ≤ γ * contractSetFn f (seq i) Ri :=
            mul_le_mul_of_nonneg_left hT_le hγ0
          _ ≤ ∑ x ∈ Ri, marginalReturn f x (seq i) := hmul
          _ ≤ (Ri.card : ℝ) * A i := hsum_le
          _ ≤ (k : ℝ) * A i := hcard_le_Ai
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
  have htot : ∑ j ∈ Finset.range k, A j = f S_G :=
    sum_step_gains_greedyPoolSeq f h0 score D k
  have hgain := greedy_approx_of_step_gain hk hP hγk hstep
  rw [htot] at hgain
  exact hgain

end FintypeGreedy

/-- **Noisy-Surrogate Submodular Greedy Guarantee**: if `Fhat` is a polymatroid rank function
(`Fhat ∅ = 0`, monotone, and submodular) and `Ftilde` satisfies the two-sided multiplicative
sandwich `p * Fhat S ≤ Ftilde S ≤ Fhat S / γ` on subsets `S ⊆ D` with `0 ≤ p`, `0 < γ`, and
`p * γ ≤ 1`, then `d ≥ 1` greedy iterations maximizing `Ftilde` over `D` produce `D_G` satisfying
`Fhat Dhat * ((1 - exp(-(p * γ))) / (d - d * p * γ + 1)) ≤ Fhat D_G` for every `Dhat ⊆ D` with
`Dhat.card ≤ d`. -/
theorem noisy_greedy_approx_of_submodular {Fhat Ftilde : Finset E → ℝ}
    (hFhat : IsPolymatroidFn Fhat) (D : Finset E) {d : ℕ} (hd : 1 ≤ d) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hγ0 : 0 < γ) (hpγ1 : p * γ ≤ 1)
    (hsandwich : ∀ S ⊆ D, p * Fhat S ≤ Ftilde S ∧ Ftilde S ≤ Fhat S / γ)
    {Dhat : Finset E} (hDhatD : Dhat ⊆ D) (hDhat_card : Dhat.card ≤ d) :
    Fhat Dhat * ((1 - Real.exp (-(p * γ))) / (d - d * p * γ + 1)) ≤
      Fhat (greedyPoolSet (fun x S ↦ Ftilde (insert x S)) D d) := by
  let D_G := greedyPoolSet (fun x S ↦ Ftilde (insert x S)) D d
  rcases hFhat with ⟨h0, hmono, hsub⟩
  by_cases hD_ne : D.Nonempty
  · let score : E → Finset E → ℝ := fun x S ↦ Ftilde (insert x S)
    let seq := greedyPoolSeq score D
    let A : ℕ → ℝ := fun i ↦ Fhat (seq (i + 1)) - Fhat (seq i)
    let q := p * γ
    have hq0 : 0 ≤ q := mul_nonneg hp0 hγ0.le
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hP_nonneg : 0 ≤ Fhat Dhat := h0 ▸ hmono (Finset.empty_subset Dhat)
    have hA_nonneg : ∀ i < d, 0 ≤ A i := fun i _ ↦
      sub_nonneg.mpr (hmono (subset_greedyPoolStep score D (seq i)))
    have hstep : ∀ i < d,
        q / d * Fhat Dhat - (1 - q + q / d) * (∑ j ∈ Finset.range i, A j) ≤ A i := by
      intro i _
      have hsum_i : ∑ j ∈ Finset.range i, A j = Fhat (seq i) :=
        sum_step_gains_greedyPoolSeq Fhat h0 score D i
      rw [hsum_i]
      obtain ⟨m, hmD, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hD_ne
      have hseq_sub : seq i ⊆ D := greedyPoolSeq_subset score D i
      have hm_sub : insert m (seq i) ⊆ D := Finset.insert_subset_iff.mpr ⟨hmD, hseq_sub⟩
      have hex_cand : ∃ xhat ∈ D,
          (Fhat Dhat - Fhat (seq i)) / d ≤ Fhat (insert xhat (seq i)) - Fhat (seq i) := by
        let Ri := Dhat \ seq i
        by_cases hRi : Ri.Nonempty
        · obtain ⟨xhat, hxhat_Ri, hxhat_max⟩ :=
            Finset.exists_max_image Ri (fun x ↦ Fhat (insert x (seq i))) hRi
          refine ⟨xhat, hDhatD (Finset.sdiff_subset hxhat_Ri), ?_⟩
          have hRi_card : Ri.card ≤ d := (Finset.card_le_card Finset.sdiff_subset).trans hDhat_card
          have hsub_sum : Fhat Dhat - Fhat (seq i) ≤ ∑ x ∈ Ri, marginalReturn Fhat x (seq i) := by
            have h1 := submodular_le_sum_singleton (contractSetFn_empty_right Fhat (seq i))
              (hsub.contractSetFn (seq i)) Ri
            have h2 : Fhat Dhat - Fhat (seq i) ≤ contractSetFn Fhat (seq i) Ri := by
              rw [contractSetFn_def]
              have hsubD : Dhat ⊆ Ri ∪ seq i := by
                intro x hx
                by_cases hx_s : x ∈ seq i
                · exact Finset.mem_union_right _ hx_s
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_s⟩)
              linarith [hmono hsubD]
            refine h2.trans (h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
            rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
          have hmax_nonneg : 0 ≤ Fhat (insert xhat (seq i)) - Fhat (seq i) :=
            hmono.marginalReturn_nonneg xhat (seq i)
          have hsum_le : ∑ x ∈ Ri, marginalReturn Fhat x (seq i) ≤
              (d : ℝ) * (Fhat (insert xhat (seq i)) - Fhat (seq i)) := by
            calc
              ∑ x ∈ Ri, marginalReturn Fhat x (seq i)
                  ≤ ∑ _x ∈ Ri, (Fhat (insert xhat (seq i)) - Fhat (seq i)) :=
                Finset.sum_le_sum fun x hx ↦ sub_le_sub_right (hxhat_max x hx) _
              _ = (Ri.card : ℝ) * (Fhat (insert xhat (seq i)) - Fhat (seq i)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (d : ℝ) * (Fhat (insert xhat (seq i)) - Fhat (seq i)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hmax_nonneg
          exact (div_le_iff₀ hd_pos).mpr (by linarith)
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hRi
          obtain ⟨x0, hx0⟩ := hD_ne
          refine ⟨x0, hx0, ?_⟩
          have hneg : Fhat Dhat - Fhat (seq i) ≤ 0 := by linarith [hmono hRi]
          exact (div_nonpos_of_nonpos_of_nonneg hneg hd_pos.le).trans
            (hmono.marginalReturn_nonneg x0 (seq i))
      obtain ⟨xhat, hxhatD, hxhat_gain⟩ := hex_cand
      have hxhat_sub : insert xhat (seq i) ⊆ D := Finset.insert_subset_iff.mpr ⟨hxhatD, hseq_sub⟩
      have hsand_m := (hsandwich (insert m (seq i)) hm_sub).2
      have hsand_xhat := (hsandwich (insert xhat (seq i)) hxhat_sub).1
      have hopt_m : Ftilde (insert xhat (seq i)) ≤ Ftilde (insert m (seq i)) := hm_max xhat hxhatD
      have hchain : p * Fhat (insert xhat (seq i)) ≤ Fhat (insert m (seq i)) / γ :=
        hsand_xhat.trans (hopt_m.trans hsand_m)
      have hmul_q : q * Fhat (insert xhat (seq i)) ≤ Fhat (insert m (seq i)) := by
        have h := (le_div_iff₀ hγ0).mp hchain
        simpa [q, mul_assoc, mul_comm, mul_left_comm] using h
      have hAi_eq : A i = Fhat (insert m (seq i)) - Fhat (seq i) := by
        dsimp [A, seq]
        rw [greedyPoolSeq_succ, hm_eq]
      rw [hAi_eq]
      have hq_gain : q * ((Fhat Dhat - Fhat (seq i)) / d) ≤
          q * (Fhat (insert xhat (seq i)) - Fhat (seq i)) :=
        mul_le_mul_of_nonneg_left hxhat_gain hq0
      have hrew : q / d * Fhat Dhat - (1 - q + q / d) * Fhat (seq i) =
          q * ((Fhat Dhat - Fhat (seq i)) / d) - (1 - q) * Fhat (seq i) := by ring
      linarith
    have hdef := noisy_greedy_defect_le hd hq0 hpγ1 hA_nonneg hstep d le_rfl
    have htot : ∑ j ∈ Finset.range d, A j = Fhat D_G :=
      sum_step_gains_greedyPoolSeq Fhat h0 score D d
    rw [htot] at hdef
    have hexp : (1 - q / d) ^ d ≤ Real.exp (-q) :=
      Real.one_sub_div_pow_le_exp_neg (hpγ1.trans (by exact_mod_cast hd))
    have hmul_exp : (1 - q / d) ^ d * Fhat Dhat ≤ Real.exp (-q) * Fhat Dhat :=
      mul_le_mul_of_nonneg_right hexp hP_nonneg
    have hdenom_pos : 0 < (d : ℝ) - d * q + 1 := by
      have h1 : (0 : ℝ) ≤ (d : ℝ) * (1 - q) := mul_nonneg hd_pos.le (sub_nonneg.mpr hpγ1)
      linarith
    have hrearr : Fhat Dhat * (1 - Real.exp (-q)) ≤ Fhat D_G * ((d : ℝ) - d * q + 1) := by
      linarith
    have hdiv : (Fhat Dhat * (1 - Real.exp (-q))) / ((d : ℝ) - d * q + 1) ≤ Fhat D_G :=
      (div_le_iff₀ hdenom_pos).mpr hrearr
    calc
      Fhat Dhat * ((1 - Real.exp (-(p * γ))) / ((d : ℝ) - d * p * γ + 1))
          = (Fhat Dhat * (1 - Real.exp (-q))) / ((d : ℝ) - d * q + 1) := by
            simp only [q]; ring
      _ ≤ Fhat D_G := hdiv
  · rw [Finset.not_nonempty_iff_eq_empty] at hD_ne
    subst hD_ne
    have hDhat0 : Dhat = ∅ := Finset.subset_empty.mp hDhatD
    subst hDhat0
    simp [h0]

end GreedyEngine
