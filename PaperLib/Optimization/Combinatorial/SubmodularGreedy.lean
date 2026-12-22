module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nemhauser–Wolsey–Fisher Greedy Approximation for Submodular Optimization

This module formalizes the Nemhauser–Wolsey–Fisher (1978) approximation guarantees for cardinality-
constrained greedy optimization of submodular and supermodular set functions over finite ground
sets `Finset E` (with universe-polymorphic `E : Type*` and `[DecidableEq E]`):

* **Greedy maximization (`greedySubmodularStep`, `greedySubmodularSet`)**: starting from `∅`, each
  step selects an element `e ∈ Q \ S` maximizing `marginalReturn f e S = f (insert e S) - f S`
  when `Q \ S` is nonempty, and leaves `S` fixed once `Q ⊆ S`.
* **Primal approximation theorem (`nemhauser_wolsey_fisher_greedy_bound_pow`,
  `nemhauser_wolsey_fisher_greedy_bound`)**: for any normalized (`f ∅ = 0`), monotone, submodular
  function `f : Finset E → ℝ` and any `S ⊆ Q` with `S.card ≤ k`,
  `(1 - (1 - 1 / k)^k) * f S ≤ f (greedySubmodularSet f Q k)` and
  `(1 - Real.exp (-1)) * f S ≤ f (greedySubmodularSet f Q k)`.
* **Sharpness witness (`submodular_greedy_fin_two_witness`)**: explicit construction on `Fin 2`
  attaining exact equality in the finite-step bound for `k = 1`.
* **Dual greedy minimization (`greedySupermodularMinStep`, `greedySupermodularMinSet`,
  `nemhauser_wolsey_fisher_supermodular_min_bound`)**: for any antitone supermodular function
  `f : Finset E → ℝ` and any `S ⊆ Q` with `S.card ≤ k`, greedily maximizing one-step decrease
  `f S - f (insert e S)` achieves
  `(1 - Real.exp (-1)) * (f ∅ - f S) ≤ f ∅ - f (greedySupermodularMinSet f Q k)`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Optimization.Combinatorial.greedySubmodularStep`,
  `Optimization.Combinatorial.greedySubmodularSet`,
  `Optimization.Combinatorial.greedySubmodularStep_maximizes`,
  `Optimization.Combinatorial.card_greedySubmodularSet`.
* `Optimization.Combinatorial.nemhauser_wolsey_fisher_greedy_bound_pow`,
  `Optimization.Combinatorial.nemhauser_wolsey_fisher_greedy_bound`.
* `Optimization.Combinatorial.submodular_greedy_fin_two_witness`.
* `Optimization.Combinatorial.greedySupermodularMinStep`,
  `Optimization.Combinatorial.greedySupermodularMinSet`,
  `Optimization.Combinatorial.nemhauser_wolsey_fisher_supermodular_min_bound_pow`,
  `Optimization.Combinatorial.nemhauser_wolsey_fisher_supermodular_min_bound`.
-/

public section

namespace Optimization.Combinatorial

/-! ### Greedy Maximization of Monotone Submodular Functions -/

section GreedyMax

variable {E : Type*} [DecidableEq E]

/-- One greedy maximization step: if `Q \ S` is nonempty, insert an element `e ∈ Q \ S` maximizing
`marginalReturn f e S`; otherwise leave `S` unchanged. -/
@[expose] noncomputable def greedySubmodularStep (f : Finset E → ℝ) (Q S : Finset E) : Finset E :=
  if h : (Q \ S).Nonempty then
    insert (Finset.exists_max_image (Q \ S) (fun e ↦ marginalReturn f e S) h).choose S
  else S

/-- Definitional formula for `greedySubmodularStep`. -/
theorem greedySubmodularStep_def (f : Finset E → ℝ) (Q S : Finset E) :
    greedySubmodularStep f Q S =
      if h : (Q \ S).Nonempty then
        insert (Finset.exists_max_image (Q \ S) (fun e ↦ marginalReturn f e S) h).choose S
      else S := rfl

/-- When `Q ⊆ S`, `greedySubmodularStep f Q S` leaves `S` unchanged. -/
@[simp] theorem greedySubmodularStep_of_subset (f : Finset E → ℝ) {Q S : Finset E} (hQS : Q ⊆ S) :
    greedySubmodularStep f Q S = S := by
  have hnot : ¬ (Q \ S).Nonempty := by
    simp [Finset.sdiff_eq_empty_iff_subset.mpr hQS]
  rw [greedySubmodularStep_def]
  split_ifs
  rfl

/-- Every greedy maximization step contains the current set `S`. -/
theorem subset_greedySubmodularStep (f : Finset E → ℝ) (Q S : Finset E) :
    S ⊆ greedySubmodularStep f Q S := by
  rw [greedySubmodularStep_def]
  split_ifs
  · exact Finset.subset_insert _ S
  · exact Finset.Subset.rfl

/-- If `S ⊆ Q`, then `greedySubmodularStep f Q S ⊆ Q`. -/
theorem greedySubmodularStep_subset (f : Finset E → ℝ) {Q S : Finset E} (hSQ : S ⊆ Q) :
    greedySubmodularStep f Q S ⊆ Q := by
  rw [greedySubmodularStep_def]
  split_ifs with hne
  · exact Finset.insert_subset
      (Finset.mem_sdiff.mp
        (Finset.exists_max_image (Q \ S) (fun e ↦ marginalReturn f e S) hne).choose_spec.1).1 hSQ
  · exact hSQ

/-- When `Q \ S` is nonempty, `greedySubmodularStep f Q S` increases cardinality by `1`. -/
theorem card_greedySubmodularStep_of_nonempty (f : Finset E → ℝ) {Q S : Finset E}
    (hne : (Q \ S).Nonempty) :
    (greedySubmodularStep f Q S).card = S.card + 1 := by
  rw [greedySubmodularStep_def]
  split_ifs
  have hmem := (Finset.exists_max_image (Q \ S) (fun e ↦ marginalReturn f e S) hne).choose_spec.1
  exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2

/-- For `S ⊆ Q`, the cardinality of `greedySubmodularStep f Q S` is `min (S.card + 1) Q.card`. -/
theorem card_greedySubmodularStep (f : Finset E → ℝ) {Q S : Finset E} (hSQ : S ⊆ Q) :
    (greedySubmodularStep f Q S).card = min (S.card + 1) Q.card := by
  by_cases hne : (Q \ S).Nonempty
  · rw [card_greedySubmodularStep_of_nonempty f hne]
    have hle : S.card + 1 ≤ Q.card := by
      simpa [card_greedySubmodularStep_of_nonempty f hne] using
        Finset.card_le_card (greedySubmodularStep_subset f hSQ)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have hEq : S = Q := Finset.Subset.antisymm hSQ hne
    subst hEq
    rw [greedySubmodularStep_of_subset f Finset.Subset.rfl]
    omega

/-- Optimality of the greedy choice: for every `e ∈ Q \ S`, `marginalReturn f e S` is bounded
above by the objective gain `f (greedySubmodularStep f Q S) - f S`. -/
theorem greedySubmodularStep_maximizes (f : Finset E → ℝ) (Q S : Finset E) {e : E}
    (he : e ∈ Q \ S) :
    marginalReturn f e S ≤ f (greedySubmodularStep f Q S) - f S := by
  have hne : (Q \ S).Nonempty := ⟨e, he⟩
  rw [greedySubmodularStep_def]
  split_ifs
  rw [← marginalReturn_def]
  exact (Finset.exists_max_image (Q \ S) (fun x ↦ marginalReturn f x S) hne).choose_spec.2 e he

/-- The `k`-step greedy maximization set obtained by iterating `greedySubmodularStep f Q` `k`
times starting from `∅`. -/
@[expose] noncomputable def greedySubmodularSet (f : Finset E → ℝ) (Q : Finset E) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => greedySubmodularStep f Q (greedySubmodularSet f Q k)

/-- At `k = 0`, `greedySubmodularSet f Q 0` is `∅`. -/
@[simp] theorem greedySubmodularSet_zero (f : Finset E → ℝ) (Q : Finset E) :
    greedySubmodularSet f Q 0 = ∅ := rfl

/-- Step recurrence for `greedySubmodularSet f Q (k + 1)`. -/
@[simp] theorem greedySubmodularSet_succ (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    greedySubmodularSet f Q (k + 1) =
      greedySubmodularStep f Q (greedySubmodularSet f Q k) := rfl

/-- Every greedy iterate `greedySubmodularSet f Q k` is a subset of `Q`. -/
theorem greedySubmodularSet_subset (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    greedySubmodularSet f Q k ⊆ Q := by
  induction k with
  | zero => exact Finset.empty_subset Q
  | succ k ih => rw [greedySubmodularSet_succ]; exact greedySubmodularStep_subset f ih

/-- The sequence `k ↦ greedySubmodularSet f Q k` is monotone with respect to inclusion. -/
theorem greedySubmodularSet_mono (f : Finset E → ℝ) (Q : Finset E) :
    Monotone (greedySubmodularSet f Q) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [greedySubmodularSet_succ]; exact subset_greedySubmodularStep f Q _

/-- The `k`-th greedy maximization set has cardinality `min k Q.card`. -/
@[simp] theorem card_greedySubmodularSet (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    (greedySubmodularSet f Q k).card = min k Q.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [greedySubmodularSet_succ, card_greedySubmodularStep f (greedySubmodularSet_subset f Q k),
      ih]
    omega

private lemma submodular_union_sub_le_sum_marginalReturn {f : Finset E → ℝ}
    (hsub : TauCeti.IsSubmodular f) (G D : Finset E) :
    f (G ∪ D) - f G ≤ ∑ e ∈ D, marginalReturn f e G := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' heD ih =>
    rw [Finset.sum_insert heD, Finset.union_insert]
    have hstep : f (insert e (G ∪ D')) - f (G ∪ D') ≤ marginalReturn f e G := by
      by_cases heG : e ∈ G
      · have heGD : e ∈ G ∪ D' := Finset.mem_union_left D' heG
        rw [Finset.insert_eq_of_mem heGD, sub_self, marginalReturn_of_mem f heG]
      · have heGD : e ∉ G ∪ D' := by simp [heG, heD]
        rw [← marginalReturn_def]
        exact hsub.marginalReturn_le_of_subset Finset.subset_union_left heGD
    linarith

private lemma one_step_greedy_gap_bound {f : Finset E → ℝ} (hmono : Monotone f)
    (hsub : TauCeti.IsSubmodular f) {Q S : Finset E} (hSQ : S ⊆ Q) {k : ℕ} (hSk : S.card ≤ k)
    (G : Finset E) :
    f S - f G ≤ (k : ℝ) * (f (greedySubmodularStep f Q G) - f G) := by
  have h1 : f S - f G ≤ f (G ∪ (S \ G)) - f G := by
    have hSG : S ⊆ G ∪ (S \ G) := by
      intro x hx
      by_cases hxG : x ∈ G
      · exact Finset.mem_union_left _ hxG
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxG⟩)
    exact sub_le_sub_right (hmono hSG) _
  have h2 : f (G ∪ (S \ G)) - f G ≤ ∑ e ∈ S \ G, marginalReturn f e G :=
    submodular_union_sub_le_sum_marginalReturn hsub G (S \ G)
  have h3 : ∑ e ∈ S \ G, marginalReturn f e G ≤
      ((S \ G).card : ℝ) * (f (greedySubmodularStep f Q G) - f G) := by
    have hsum : ∑ e ∈ S \ G, marginalReturn f e G ≤
        ∑ _ ∈ S \ G, (f (greedySubmodularStep f Q G) - f G) :=
      Finset.sum_le_sum fun e he ↦
        greedySubmodularStep_maximizes f Q G
          (Finset.mem_sdiff.mpr ⟨hSQ (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩)
    rwa [Finset.sum_const, nsmul_eq_mul] at hsum
  have hstep_nonneg : 0 ≤ f (greedySubmodularStep f Q G) - f G :=
    sub_nonneg.mpr (hmono (subset_greedySubmodularStep f Q G))
  have hcard_le : ((S \ G).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hSk
  have h4 : ((S \ G).card : ℝ) * (f (greedySubmodularStep f Q G) - f G) ≤
      (k : ℝ) * (f (greedySubmodularStep f Q G) - f G) :=
    mul_le_mul_of_nonneg_right hcard_le hstep_nonneg
  linarith

private lemma greedy_residual_pow_bound {f : Finset E → ℝ} (hf0 : f ∅ = 0) (hmono : Monotone f)
    (hsub : TauCeti.IsSubmodular f) {Q S : Finset E} (hSQ : S ⊆ Q) {k : ℕ} (hk : 0 < k)
    (hSk : S.card ≤ k) (t : ℕ) :
    f S - f (greedySubmodularSet f Q t) ≤ (1 - 1 / (k : ℝ)) ^ t * f S := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbase_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
    linarith
  induction t with
  | zero => simp [hf0]
  | succ t ih =>
    rw [greedySubmodularSet_succ]
    have hgap := one_step_greedy_gap_bound hmono hsub hSQ hSk (greedySubmodularSet f Q t)
    have hrec : f S - f (greedySubmodularStep f Q (greedySubmodularSet f Q t)) ≤
        (1 - 1 / (k : ℝ)) * (f S - f (greedySubmodularSet f Q t)) := by
      have hmul : (k : ℝ) * (f S - f (greedySubmodularStep f Q (greedySubmodularSet f Q t))) ≤
          ((k : ℝ) - 1) * (f S - f (greedySubmodularSet f Q t)) := by linarith
      have hdiv := (div_le_div_iff_of_pos_right hk_pos).mpr hmul
      have hlhs : ((k : ℝ) * (f S - f (greedySubmodularStep f Q (greedySubmodularSet f Q t)))) /
          (k : ℝ) = f S - f (greedySubmodularStep f Q (greedySubmodularSet f Q t)) :=
        mul_div_cancel_left₀ _ hk_pos.ne'
      have hrhs : (((k : ℝ) - 1) * (f S - f (greedySubmodularSet f Q t))) / (k : ℝ) =
          (1 - 1 / (k : ℝ)) * (f S - f (greedySubmodularSet f Q t)) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
      rwa [hlhs, hrhs] at hdiv
    calc
      f S - f (greedySubmodularStep f Q (greedySubmodularSet f Q t))
        ≤ (1 - 1 / (k : ℝ)) * (f S - f (greedySubmodularSet f Q t)) := hrec
      _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * f S) :=
        mul_le_mul_of_nonneg_left ih hbase_nonneg
      _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * f S := by ring

/-- **Nemhauser–Wolsey–Fisher Finite-Step Greedy Bound**: if `f ∅ = 0`, `f` is monotone and
submodular, and `S ⊆ Q` satisfies `S.card ≤ k`, then
`(1 - (1 - 1 / k)^k) * f S ≤ f (greedySubmodularSet f Q k)`. -/
theorem nemhauser_wolsey_fisher_greedy_bound_pow {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : TauCeti.IsSubmodular f) {Q S : Finset E} (hSQ : S ⊆ Q)
    {k : ℕ} (hSk : S.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * f S ≤ f (greedySubmodularSet f Q k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSk)
    subst hS0
    simp [hf0]
  · have hres := greedy_residual_pow_bound hf0 hmono hsub hSQ hk hSk k
    linarith

/-- **Nemhauser–Wolsey–Fisher `(1 - e⁻¹)` Greedy Approximation Theorem**: if `f ∅ = 0`, `f` is
monotone and submodular, and `S ⊆ Q` satisfies `S.card ≤ k`, then
`(1 - Real.exp (-1)) * f S ≤ f (greedySubmodularSet f Q k)`. -/
theorem nemhauser_wolsey_fisher_greedy_bound {f : Finset E → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : TauCeti.IsSubmodular f) {Q S : Finset E} (hSQ : S ⊆ Q)
    {k : ℕ} (hSk : S.card ≤ k) :
    (1 - Real.exp (-1)) * f S ≤ f (greedySubmodularSet f Q k) := by
  have hpow := nemhauser_wolsey_fisher_greedy_bound_pow hf0 hmono hsub hSQ hSk
  have hfS_nonneg : 0 ≤ f S := by simpa [hf0] using hmono (Finset.empty_subset S)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSk)
    subst hS0
    simp [hf0]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbase_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
      have hdiv : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
      linarith
    have hexp_step : 1 - 1 / (k : ℝ) ≤ Real.exp (-1 / (k : ℝ)) := by
      have h := Real.add_one_le_exp (-1 / (k : ℝ))
      have hneg : -1 / (k : ℝ) = -(1 / (k : ℝ)) := neg_div (k : ℝ) 1
      linarith
    have hexp_pow : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) := by
      calc
        (1 - 1 / (k : ℝ)) ^ k ≤ (Real.exp (-1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ hbase_nonneg hexp_step k
        _ = Real.exp ((k : ℝ) * (-1 / (k : ℝ))) := (Real.exp_natCast_mul k (-1 / (k : ℝ))).symm
        _ = Real.exp (-1) := by
          congr 1
          field_simp
    have hcoeff : 1 - Real.exp (-1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff hfS_nonneg).trans hpow

end GreedyMax

/-! ### Base-Case Sharpness Witness on `Fin 2` -/

/-- Base-case sharpness witness on `Fin 2`: for the rank-1 uniform polymatroid
`f T = if T.Nonempty then (1 : ℝ) else 0` on `Q = Finset.univ` with budget `k = 1` and target
`S = {1}`, `f` is normalized, monotone, and submodular, and the greedy solution attains exact
equality `(1 - (1 - 1 / (1 : ℝ)) ^ 1) * f S = f (greedySubmodularSet f Q 1)` (with value `1`). -/
theorem submodular_greedy_fin_two_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (Q S : Finset (Fin 2)),
      f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
      S ⊆ Q ∧ S.card ≤ 1 ∧
      (1 - (1 - 1 / (1 : ℝ)) ^ 1) * f S = f (greedySubmodularSet f Q 1) ∧
      f (greedySubmodularSet f Q 1) = 1 := by
  let f : Finset (Fin 2) → ℝ := fun T ↦ if T.Nonempty then 1 else 0
  refine ⟨f, Finset.univ, {1}, ?_, ?_, ?_, Finset.subset_univ {1}, by simp, ?_, ?_⟩
  · simp [f]
  · intro A B hAB
    dsimp only [f]
    split_ifs with hA hB hB
    · exact le_rfl
    · exact False.elim (hB (hA.mono hAB))
    · exact zero_le_one
    · exact le_rfl
  · rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp only [f]
    split_ifs with hAB hA hB hB hB hB hB <;> simp_all
  · have hne : ((Finset.univ : Finset (Fin 2)) \ ∅).Nonempty := ⟨0, by simp⟩
    have hg1 : f (greedySubmodularSet f Finset.univ 1) = 1 := by
      rw [greedySubmodularSet_succ, greedySubmodularSet_zero, greedySubmodularStep_def]
      split_ifs
      simp [f]
    have hfS : f {1} = 1 := by simp [f]
    rw [hg1, hfS]
    norm_num
  · have hne : ((Finset.univ : Finset (Fin 2)) \ ∅).Nonempty := ⟨0, by simp⟩
    rw [greedySubmodularSet_succ, greedySubmodularSet_zero, greedySubmodularStep_def]
    split_ifs
    simp [f]

/-! ### Dual Greedy Minimization of Antitone Supermodular Functions -/

section GreedyMin

private lemma monotone_sub_empty_of_antitone {E : Type*} {f : Finset E → ℝ} (hanti : Antitone f) :
    Monotone (fun T ↦ f ∅ - f T) := fun _ _ hAB ↦
  sub_le_sub_left (hanti hAB) (f ∅)

private lemma isSubmodular_sub_empty_of_isSupermodular {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hsup : PaperLib.Optimization.PseudoBoolean.IsSupermodular f) :
    TauCeti.IsSubmodular (fun T ↦ f ∅ - f T) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have h := hsup.apply A B
  linarith

variable {E : Type*} [DecidableEq E]

/-- One greedy minimization step: if `Q \ S` is nonempty, insert an element `e ∈ Q \ S` maximizing
the one-step reduction `f S - f (insert e S)`; otherwise leave `S` unchanged. -/
@[expose] noncomputable def greedySupermodularMinStep (f : Finset E → ℝ) (Q S : Finset E) :
    Finset E :=
  if h : (Q \ S).Nonempty then
    insert (Finset.exists_max_image (Q \ S) (fun e ↦ f S - f (insert e S)) h).choose S
  else S

/-- Definitional formula for `greedySupermodularMinStep`. -/
theorem greedySupermodularMinStep_def (f : Finset E → ℝ) (Q S : Finset E) :
    greedySupermodularMinStep f Q S =
      if h : (Q \ S).Nonempty then
        insert (Finset.exists_max_image (Q \ S) (fun e ↦ f S - f (insert e S)) h).choose S
      else S := rfl

/-- `greedySupermodularMinStep f` coincides with `greedySubmodularStep` applied to the
normalized reduction `T ↦ f ∅ - f T`. -/
theorem greedySupermodularMinStep_eq_greedySubmodularStep (f : Finset E → ℝ) (Q S : Finset E) :
    greedySupermodularMinStep f Q S = greedySubmodularStep (fun T ↦ f ∅ - f T) Q S := by
  have hfn : (fun e ↦ f S - f (insert e S)) =
      (fun e ↦ marginalReturn (fun T ↦ f ∅ - f T) e S) := by
    ext e
    simp [marginalReturn_def]
  rw [greedySupermodularMinStep_def, greedySubmodularStep_def]
  split_ifs with hne
  · congr 1
    exact congrArg (fun φ : E → ℝ ↦ (Finset.exists_max_image (Q \ S) φ hne).choose) hfn
  · rfl

/-- When `Q ⊆ S`, `greedySupermodularMinStep f Q S` leaves `S` unchanged. -/
@[simp] theorem greedySupermodularMinStep_of_subset (f : Finset E → ℝ) {Q S : Finset E}
    (hQS : Q ⊆ S) :
    greedySupermodularMinStep f Q S = S := by
  rw [greedySupermodularMinStep_eq_greedySubmodularStep, greedySubmodularStep_of_subset _ hQS]

/-- Every greedy minimization step contains the current set `S`. -/
theorem subset_greedySupermodularMinStep (f : Finset E → ℝ) (Q S : Finset E) :
    S ⊆ greedySupermodularMinStep f Q S := by
  rw [greedySupermodularMinStep_eq_greedySubmodularStep]
  exact subset_greedySubmodularStep _ Q S

/-- If `S ⊆ Q`, then `greedySupermodularMinStep f Q S ⊆ Q`. -/
theorem greedySupermodularMinStep_subset (f : Finset E → ℝ) {Q S : Finset E} (hSQ : S ⊆ Q) :
    greedySupermodularMinStep f Q S ⊆ Q := by
  rw [greedySupermodularMinStep_eq_greedySubmodularStep]
  exact greedySubmodularStep_subset _ hSQ

/-- Optimality of the greedy minimization choice: for every `e ∈ Q \ S`, `f S - f (insert e S)`
is bounded above by `f S - f (greedySupermodularMinStep f Q S)`. -/
theorem greedySupermodularMinStep_maximizes (f : Finset E → ℝ) (Q S : Finset E) {e : E}
    (he : e ∈ Q \ S) :
    f S - f (insert e S) ≤ f S - f (greedySupermodularMinStep f Q S) := by
  have hmax := greedySubmodularStep_maximizes (fun T ↦ f ∅ - f T) Q S he
  rw [← greedySupermodularMinStep_eq_greedySubmodularStep] at hmax
  simp only [marginalReturn_def] at hmax
  linarith

/-- The `k`-step greedy minimization set obtained by iterating `greedySupermodularMinStep f Q` `k`
times starting from `∅`. -/
@[expose] noncomputable def greedySupermodularMinSet (f : Finset E → ℝ) (Q : Finset E) :
    ℕ → Finset E
  | 0 => ∅
  | k + 1 => greedySupermodularMinStep f Q (greedySupermodularMinSet f Q k)

/-- At `k = 0`, `greedySupermodularMinSet f Q 0` is `∅`. -/
@[simp] theorem greedySupermodularMinSet_zero (f : Finset E → ℝ) (Q : Finset E) :
    greedySupermodularMinSet f Q 0 = ∅ := rfl

/-- Step recurrence for `greedySupermodularMinSet f Q (k + 1)`. -/
@[simp] theorem greedySupermodularMinSet_succ (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    greedySupermodularMinSet f Q (k + 1) =
      greedySupermodularMinStep f Q (greedySupermodularMinSet f Q k) := rfl

/-- `greedySupermodularMinSet f` coincides with `greedySubmodularSet` applied to `T ↦ f ∅ - f T`. -/
theorem greedySupermodularMinSet_eq_greedySubmodularSet (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    greedySupermodularMinSet f Q k = greedySubmodularSet (fun T ↦ f ∅ - f T) Q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [greedySupermodularMinSet_succ, greedySubmodularSet_succ, ih,
      greedySupermodularMinStep_eq_greedySubmodularStep]

/-- Every greedy minimization iterate `greedySupermodularMinSet f Q k` is a subset of `Q`. -/
theorem greedySupermodularMinSet_subset (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    greedySupermodularMinSet f Q k ⊆ Q := by
  rw [greedySupermodularMinSet_eq_greedySubmodularSet]
  exact greedySubmodularSet_subset _ Q k

/-- The sequence `k ↦ greedySupermodularMinSet f Q k` is monotone with respect to inclusion. -/
theorem greedySupermodularMinSet_mono (f : Finset E → ℝ) (Q : Finset E) :
    Monotone (greedySupermodularMinSet f Q) := fun i j hij ↦ by
  rw [greedySupermodularMinSet_eq_greedySubmodularSet,
    greedySupermodularMinSet_eq_greedySubmodularSet]
  exact greedySubmodularSet_mono _ Q hij

/-- The `k`-th greedy minimization set has cardinality `min k Q.card`. -/
@[simp] theorem card_greedySupermodularMinSet (f : Finset E → ℝ) (Q : Finset E) (k : ℕ) :
    (greedySupermodularMinSet f Q k).card = min k Q.card := by
  rw [greedySupermodularMinSet_eq_greedySubmodularSet, card_greedySubmodularSet]

/-- **Nemhauser–Wolsey–Fisher Finite-Step Supermodular Minimization Bound**: if `f` is antitone
and supermodular and `S ⊆ Q` satisfies `S.card ≤ k`, then
`(1 - (1 - 1 / k)^k) * (f ∅ - f S) ≤ f ∅ - f (greedySupermodularMinSet f Q k)`. -/
theorem nemhauser_wolsey_fisher_supermodular_min_bound_pow {f : Finset E → ℝ}
    (hanti : Antitone f) (hsup : PaperLib.Optimization.PseudoBoolean.IsSupermodular f)
    {Q S : Finset E} (hSQ : S ⊆ Q) {k : ℕ} (hSk : S.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * (f ∅ - f S) ≤
      f ∅ - f (greedySupermodularMinSet f Q k) := by
  rw [greedySupermodularMinSet_eq_greedySubmodularSet]
  exact nemhauser_wolsey_fisher_greedy_bound_pow (sub_self (f ∅))
    (monotone_sub_empty_of_antitone hanti) (isSubmodular_sub_empty_of_isSupermodular hsup) hSQ hSk

/-- **Nemhauser–Wolsey–Fisher `(1 - e⁻¹)` Supermodular Minimization Bound**: if `f` is antitone
and supermodular and `S ⊆ Q` satisfies `S.card ≤ k`, then
`(1 - Real.exp (-1)) * (f ∅ - f S) ≤ f ∅ - f (greedySupermodularMinSet f Q k)`. -/
theorem nemhauser_wolsey_fisher_supermodular_min_bound {f : Finset E → ℝ}
    (hanti : Antitone f) (hsup : PaperLib.Optimization.PseudoBoolean.IsSupermodular f)
    {Q S : Finset E} (hSQ : S ⊆ Q) {k : ℕ} (hSk : S.card ≤ k) :
    (1 - Real.exp (-1)) * (f ∅ - f S) ≤
      f ∅ - f (greedySupermodularMinSet f Q k) := by
  rw [greedySupermodularMinSet_eq_greedySubmodularSet]
  exact nemhauser_wolsey_fisher_greedy_bound (sub_self (f ∅))
    (monotone_sub_empty_of_antitone hanti) (isSubmodular_sub_empty_of_isSupermodular hsup) hSQ hSk

end GreedyMin

end Optimization.Combinatorial
