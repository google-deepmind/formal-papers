module

public import PaperLib.Probability.GroupTesting.Nested
public import Mathlib.Analysis.Real.Sqrt

/-!
# Conditional State Weighted Cost and the Yao--Hwang Inductive Lower Bound

This module develops the quantitative machinery underlying Yao and Hwang's optimality proof for the
Pairwise Testing Algorithm (PTA) on top of `PaperLib.Probability.GroupTesting.Nested`:

1. **Exact closed form for PTA expected cost**: `ProbabilityTheory.ptaExpectedCost_diff_eq` and
   `ProbabilityTheory.ptaExpectedCost_eq_closedForm` for $p \ne 2$.
2. **Conditional state weighted cost**: `ProbabilityTheory.stateWeightedCost`, its empty-set
   reduction `ProbabilityTheory.stateWeightedCost_empty_right` to `binomExpectedCost`, and exact
   first-query conditioning recurrences under `IsNestedState`
   (`ProbabilityTheory.stateWeightedCost_node_empty`,
   `ProbabilityTheory.stateWeightedCost_node_nonempty`).
3. **Yao--Hwang inductive lower bound**: the division-free lower-bound function
   `ProbabilityTheory.yaoHwangLowerBound`, interval bounds on
   $[(2 - \sqrt{2})/2, (3 - \sqrt{5})/2]$, the one-step dynamic programming inequality
   `ProbabilityTheory.yaoHwangLowerBound_step_le`, and the structural lower bound
   `ProbabilityTheory.yaoHwangLowerBound_le_stateWeightedCost`.

## Main declarations

- `ProbabilityTheory.ptaExpectedCost_diff_eq`,
  `ProbabilityTheory.ptaExpectedCost_one_sub_diff_eq`,
  `ProbabilityTheory.ptaExpectedCost_eq_closedForm`,
  `ProbabilityTheory.ptaExpectedCost_diff_le_one`,
  `ProbabilityTheory.ptaExpectedCost_diff_two`,
  `ProbabilityTheory.ptaExpectedCost_diff_le_two`,
  `ProbabilityTheory.ptaExpectedCost_diff_chain_of_mem_Icc`,
  `ProbabilityTheory.ptaExpectedCost_diff_one_lt_three_of_mem_Ioo`,
  `ProbabilityTheory.ptaExpectedCost_diff_lt_one_of_pos`
- `ProbabilityTheory.stateWeightedCost`, `ProbabilityTheory.stateWeightedCost_empty_right`,
  `ProbabilityTheory.stateWeightedCost_card_one_right`,
  `ProbabilityTheory.stateWeightedCost_node_empty`,
  `ProbabilityTheory.stateWeightedCost_node_nonempty`
- `ProbabilityTheory.yaoHwangLowerBound`, `ProbabilityTheory.yaoHwangLowerBound_step_le`,
  `ProbabilityTheory.yaoHwangLowerBound_le_stateWeightedCost`

## References

* Viktor Skorniakov, Ugnė Čižikovienė, *On the Optimal Pairwise Group Testing Algorithm*,
  arXiv:2207.10331 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Exact Closed Form for PTA Expected Cost -/

section PTAClosedForm

/-- Exact first-difference formula for `ptaExpectedCost p` whenever `p ≠ 2`. -/
theorem ptaExpectedCost_diff_eq (p : ℝ) (hp : p ≠ 2) (n : ℕ) :
    ptaExpectedCost p (n + 1) - ptaExpectedCost p n =
      (2 - (1 - p) ^ 2) / (1 + (1 - p)) +
        (((1 - p) ^ 2 + (1 - p) - 1) / (1 + (1 - p))) * (-(1 - p)) ^ n := by
  have hq : 1 + (1 - p) ≠ 0 := by intro h; apply hp; linarith
  induction n with
  | zero => rw [ptaExpectedCost_one, ptaExpectedCost_zero]; field_simp; ring
  | succ n ih =>
      have hrec :
          ptaExpectedCost p (n + 2) - ptaExpectedCost p (n + 1) =
            (2 - (1 - p) ^ 2) - (1 - p) * (ptaExpectedCost p (n + 1) - ptaExpectedCost p n) := by
        rw [ptaExpectedCost_succ_succ]; ring
      rw [hrec, ih, pow_succ]; field_simp; ring

/-- Exact complementary step-difference formula
`1 - (ptaExpectedCost p (n + 1) - ptaExpectedCost p n)` whenever `p ≠ 2`. -/
theorem ptaExpectedCost_one_sub_diff_eq (p : ℝ) (hp : p ≠ 2) (n : ℕ) :
    1 - (ptaExpectedCost p (n + 1) - ptaExpectedCost p n) =
      (((1 - p) ^ 2 + (1 - p) - 1) / (1 + (1 - p))) * (1 - (-(1 - p)) ^ n) := by
  have hq : 1 + (1 - p) ≠ 0 := by intro h; apply hp; linarith
  rw [ptaExpectedCost_diff_eq p hp n]; field_simp; ring

/-- Exact closed-form expression for `ptaExpectedCost p n` whenever `p ≠ 2`. -/
theorem ptaExpectedCost_eq_closedForm (p : ℝ) (hp : p ≠ 2) (n : ℕ) :
    ptaExpectedCost p n =
      (n : ℝ) * ((2 - (1 - p) ^ 2) / (1 + (1 - p))) +
        (((1 - p) ^ 2 + (1 - p) - 1) / (1 + (1 - p)) ^ 2) * (1 - (-(1 - p)) ^ n) := by
  have hq : 1 + (1 - p) ≠ 0 := by intro h; apply hp; linarith
  induction n with
  | zero => simp
  | succ n ih =>
      have hdiff := ptaExpectedCost_diff_eq p hp n
      have hstep :
          ptaExpectedCost p (n + 1) =
            ptaExpectedCost p n + (ptaExpectedCost p (n + 1) - ptaExpectedCost p n) := by ring
      rw [hstep, hdiff, ih, Nat.cast_succ, pow_succ]; field_simp; ring

end PTAClosedForm

/-! ### Conditional State Weighted Cost and Nested Recurrences -/

section StateWeightedCost

/-- Unnormalized conditional binomial weighted query cost of `T` on nested state `(B, C)`, summing
`binomCostWeight (B ∪ C) p w * T.cost ...` over configurations `w : ↥(B ∪ C) → Bool` containing at
least one defective item in `C` whenever `C.Nonempty`. -/
def stateWeightedCost {α : Type*} [DecidableEq α] (B C : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : ↥(B ∪ C) → Bool ↦
      C.Nonempty → ∃ x : C, w ⟨x.val, Finset.mem_union_right B x.property⟩ = true),
    binomCostWeight (B ∪ C) p w *
      (T.cost (groupOracle fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) : ℝ)

lemma stateWeightedCost_def {α : Type*} [DecidableEq α] (B C : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    stateWeightedCost B C p T =
      ∑ w ∈ Finset.univ.filter (fun w : ↥(B ∪ C) → Bool ↦
          C.Nonempty → ∃ x : C, w ⟨x.val, Finset.mem_union_right B x.property⟩ = true),
        binomCostWeight (B ∪ C) p w *
          (T.cost (groupOracle fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) : ℝ) := rfl

/-- When `C = ∅`, `stateWeightedCost B ∅ p T` reduces to `binomExpectedCost B p T`. -/
@[simp, grind =] lemma stateWeightedCost_empty_right {α : Type*} [DecidableEq α] (B : Finset α)
    (p : ℝ) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    stateWeightedCost B ∅ p T = binomExpectedCost B p T := by
  rw [stateWeightedCost_def]
  have hf :
      Finset.univ.filter (fun w : ↥(B ∪ ∅) → Bool ↦
          (∅ : Finset α).Nonempty →
            ∃ x : (∅ : Finset α), w ⟨x.val, Finset.mem_union_right B x.property⟩ = true) =
        Finset.univ :=
    Finset.filter_true_of_mem fun _ _ h ↦ False.elim (Finset.not_nonempty_empty h)
  rw [hf, Finset.union_empty, ← binomExpectedCost_def]

@[simp, grind =] lemma stateWeightedCost_leaf {α : Type*} [DecidableEq α] (B C S : Finset α)
    (p : ℝ) : stateWeightedCost B C p (.leaf S) = 0 := by
  simp [stateWeightedCost_def]

lemma stateWeightedCost_nonneg {α : Type*} [DecidableEq α] (B C : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    0 ≤ stateWeightedCost B C p T :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (binomCostWeight_nonneg _ hp0 hp1 w) (Nat.cast_nonneg _)

private lemma stateWeightedCost_eq_sum_ite {α : Type*} [DecidableEq α] (B C : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    stateWeightedCost B C p T =
      ∑ w : ↥(B ∪ C) → Bool, binomCostWeight (B ∪ C) p w *
        if (C.Nonempty →
            groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true)
        then (T.cost (groupOracle fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) : ℝ)
        else 0 := by
  rw [stateWeightedCost_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcond :
      (C.Nonempty → ∃ x : C, w ⟨x.val, Finset.mem_union_right B x.property⟩ = true) ↔
        (C.Nonempty →
          groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true) :=
    forall_congr' fun _ ↦ by
      rw [groupOracle_eq_true_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, by simp [Finset.mem_union_right B x.property, hx]⟩,
        fun ⟨x, hxC, hwx⟩ ↦ ⟨⟨x, hxC⟩, by simpa [Finset.mem_union_right B hxC] using hwx⟩⟩
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rw [mul_zero]

private lemma sum_binomCostWeight_split_subset_erase_false {α : Type*} [DecidableEq α]
    {U Q : Finset α} (hQU : Q ⊆ U) (p : ℝ) (f : (α → Bool) → ℝ) :
    ∑ w : U → Bool, binomCostWeight U p w *
        f (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) =
      (1 - p) ^ Q.card *
        ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          f (fun x ↦ if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) +
      ∑ wQ ∈ Finset.univ.erase (fun _ : Q ↦ false), binomCostWeight Q p wQ *
        ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          f (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
            else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) := by
  rw [sum_binomCostWeight_split_subset hQU p f,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Q ↦ false)),
    binomCostWeight_false]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun wR _ ↦ congrArg _ (congrArg f (funext fun x ↦ ?_))
  by_cases hxQ : x ∈ Q
  · have hxR : x ∉ U \ Q := fun h ↦ (Finset.mem_sdiff.mp h).2 hxQ
    simp [hxQ, hxR]
  · simp [hxQ]

private lemma groupOracle_split_eq_true_of_mem_erase {α : Type*} [DecidableEq α] (Q : Finset α)
    {wQ : Q → Bool} (hwQ : wQ ∈ Finset.univ.erase (fun _ : Q ↦ false)) (g : α → Bool)
    (hg : ∀ (x : α) (hx : x ∈ Q), g x = wQ ⟨x, hx⟩) : groupOracle g Q = true := by
  have hne : wQ ≠ fun _ ↦ false := (Finset.mem_erase.mp hwQ).1
  have hex : ∃ i : Q, wQ i = true := by
    by_contra hnone; apply hne; funext i; cases hwi : wQ i
    · rfl
    · exact absurd ⟨i, hwi⟩ hnone
  obtain ⟨i, hi⟩ := hex
  exact (groupOracle_eq_true_iff g Q).mpr ⟨i.val, i.property, (hg i.val i.property).trans hi⟩

private lemma groupOracle_ite_sdiff_eq_false {α : Type*} [DecidableEq α] (R Q : Finset α)
    (wR : R → Bool) (hRQ : Disjoint R Q) :
    groupOracle (fun x ↦ if hxR : x ∈ R then wR ⟨x, hxR⟩ else false) Q = false := by
  rw [groupOracle_eq_false_iff]; intro x hxQ
  exact dite_eq_right (Finset.disjoint_right.mp hRQ hxQ)

private lemma sum_binomCostWeight_true_part {α : Type*} [DecidableEq α] {U Q : Finset α}
    (hQU : Q ⊆ U) (hQne : Q.Nonempty) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    ∑ wQ ∈ Finset.univ.erase (fun _ : Q ↦ false), binomCostWeight Q p wQ *
        ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          (T.cost (groupOracle fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
            else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) : ℝ) =
      stateWeightedCost (U \ Q) Q p T := by
  have hUeq : (U \ Q) ∪ Q = U := Finset.sdiff_union_of_subset hQU
  have hsw :
      stateWeightedCost (U \ Q) Q p T =
        ∑ w : U → Bool, binomCostWeight U p w *
          if groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) Q = true then
            (T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ)
          else 0 := by
    rw [stateWeightedCost_eq_sum_ite, hUeq]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg _ ?_
    simp [hQne]
  rw [hsw, sum_binomCostWeight_split_subset_erase_false hQU p
    (fun g ↦ if groupOracle g Q = true then (T.cost (groupOracle g) : ℝ) else 0)]
  have h0 :
      ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          (if groupOracle (fun x ↦ if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) Q = true then
            (T.cost (groupOracle fun x ↦
              if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun wR _ ↦ ?_
    rw [groupOracle_ite_sdiff_eq_false (U \ Q) Q wR disjoint_sdiff_self_left]
    simp
  rw [h0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun wQ hwQ ↦ congrArg _ (Finset.sum_congr rfl fun wR _ ↦ ?_)
  have hor := groupOracle_split_eq_true_of_mem_erase Q hwQ
    (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
      else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false)
    (fun x hxQ ↦ dite_eq_left hxQ)
  rw [hor]; rfl

private lemma stateWeightedCost_const_one {α : Type*} [DecidableEq α] {B C : Finset α}
    (hC : C.Nonempty) (p : ℝ) :
    ∑ w : ↥(B ∪ C) → Bool, binomCostWeight (B ∪ C) p w *
        (if (C.Nonempty →
            groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true)
        then (1 : ℝ) else 0) = 1 - (1 - p) ^ C.card := by
  rw [sum_binomCostWeight_split_subset_erase_false (Finset.subset_union_right : C ⊆ B ∪ C) p
    (fun g ↦ if C.Nonempty → groupOracle g C = true then (1 : ℝ) else 0)]
  have h0 :
      ∑ wR : ↥((B ∪ C) \ C) → Bool, binomCostWeight ((B ∪ C) \ C) p wR *
          (if (C.Nonempty →
              groupOracle (fun x ↦ if hxR : x ∈ (B ∪ C) \ C then wR ⟨x, hxR⟩ else false) C = true)
          then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun wR _ ↦ ?_
    rw [groupOracle_ite_sdiff_eq_false ((B ∪ C) \ C) C wR disjoint_sdiff_self_left]
    simp [hC]
  rw [h0, mul_zero, zero_add]
  have h1 :
      ∑ wC ∈ Finset.univ.erase (fun _ : C ↦ false), binomCostWeight C p wC *
          ∑ wR : ↥((B ∪ C) \ C) → Bool, binomCostWeight ((B ∪ C) \ C) p wR *
            (if (C.Nonempty →
                groupOracle (fun x ↦ if hxC : x ∈ C then wC ⟨x, hxC⟩
                  else if hxR : x ∈ (B ∪ C) \ C then wR ⟨x, hxR⟩ else false) C = true)
            then (1 : ℝ) else 0) =
        ∑ wC ∈ Finset.univ.erase (fun _ : C ↦ false), binomCostWeight C p wC := by
    refine Finset.sum_congr rfl fun wC hwC ↦ ?_
    have hin : ∀ wR : ↥((B ∪ C) \ C) → Bool,
        (if (C.Nonempty →
            groupOracle (fun x ↦ if hxC : x ∈ C then wC ⟨x, hxC⟩
              else if hxR : x ∈ (B ∪ C) \ C then wR ⟨x, hxR⟩ else false) C = true)
        then (1 : ℝ) else 0) = 1 := by
      intro wR
      have hor := groupOracle_split_eq_true_of_mem_erase C hwC
        (fun x ↦ if hxC : x ∈ C then wC ⟨x, hxC⟩
          else if hxR : x ∈ (B ∪ C) \ C then wR ⟨x, hxR⟩ else false)
        (fun x hxC ↦ dite_eq_left hxC)
      rw [hor]; simp
    simp_rw [hin, mul_one, sum_binomCostWeight, mul_one]
  rw [h1]
  have htot := sum_binomCostWeight C p
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : C ↦ false)),
    binomCostWeight_false] at htot
  linarith

/-- Whenever `S` is a singleton disjoint from `B` and `T` queries within `B`,
`stateWeightedCost B S p T` simplifies to `p * binomExpectedCost B p T`. -/
lemma stateWeightedCost_card_one_right {α : Type*} [DecidableEq α] {B S : Finset α}
    (hBS : Disjoint B S) (hS : S.card = 1) (p : ℝ)
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : QueriesSubset B T) :
    stateWeightedCost B S p T = p * binomExpectedCost B p T := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  have hSne : ({a} : Finset α).Nonempty := Finset.singleton_nonempty a
  have hSU : ({a} : Finset α) ⊆ B ∪ {a} := Finset.subset_union_right
  have hsdiff : (B ∪ {a}) \ {a} = B := Finset.union_sdiff_cancel_right hBS
  rw [stateWeightedCost_eq_sum_ite, sum_binomCostWeight_split_subset_erase_false hSU p
    (fun g ↦ if ({a} : Finset α).Nonempty → groupOracle g {a} = true
      then (T.cost (groupOracle g) : ℝ) else 0)]
  have h0 :
      ∑ wR : ↥((B ∪ {a}) \ {a}) → Bool, binomCostWeight ((B ∪ {a}) \ {a}) p wR *
          (if (({a} : Finset α).Nonempty →
              groupOracle (fun x ↦ if hxR : x ∈ (B ∪ {a}) \ {a} then wR ⟨x, hxR⟩ else false)
                {a} = true)
          then (T.cost (groupOracle fun x ↦
            if hxR : x ∈ (B ∪ {a}) \ {a} then wR ⟨x, hxR⟩ else false) : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun wR _ ↦ ?_
    rw [groupOracle_ite_sdiff_eq_false ((B ∪ {a}) \ {a}) {a} wR disjoint_sdiff_self_left]
    simp [hSne]
  rw [h0, mul_zero, zero_add]
  have herase :
      Finset.univ.erase (fun _ : ({a} : Finset α) ↦ false) =
        {fun _ : ({a} : Finset α) ↦ true} := by
    ext wQ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    refine ⟨fun hne ↦ funext fun i ↦ ?_, fun h heq ↦ ?_⟩
    · obtain rfl : i = ⟨a, Finset.mem_singleton_self a⟩ :=
        Subtype.ext (Finset.mem_singleton.mp i.property)
      cases hw : wQ ⟨a, Finset.mem_singleton_self a⟩
      · exact absurd (funext fun j ↦ by
          obtain rfl : j = ⟨a, Finset.mem_singleton_self a⟩ :=
            Subtype.ext (Finset.mem_singleton.mp j.property)
          exact hw) hne
      · rfl
    · subst h
      exact Bool.false_ne_true (congrFun heq ⟨a, Finset.mem_singleton_self a⟩).symm
  rw [herase, Finset.sum_singleton, binomCostWeight_true, Finset.card_singleton, pow_one,
    hsdiff, binomExpectedCost_def]
  congr 1; refine Finset.sum_congr rfl fun wR _ ↦ congrArg _ ?_
  have hor :
      groupOracle (fun x ↦ if hxQ : x ∈ ({a} : Finset α) then true
        else if hxR : x ∈ B then wR ⟨x, hxR⟩ else false) {a} = true := by simp
  rw [hor]; simp only [implies_true, ↓reduceIte]
  exact congrArg Nat.cast (hT.cost_eq_of_eqOn fun x hxB ↦ by
    have hxa : x ≠ a := Finset.disjoint_left.mp hBS hxB ∘ Finset.mem_singleton.mpr
    simp [hxa, hxB])

/-- Conditioning decomposition of `stateWeightedCost B ∅ p (.node Q k)` under
`IsNestedState D B ∅ (.node Q k)`. -/
lemma stateWeightedCost_node_empty {α : Type*} [DecidableEq α] {D B Q : Finset α}
    {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedState D B ∅ (.node Q k)) (p : ℝ) :
    stateWeightedCost B ∅ p (.node Q k) =
      1 + (1 - p) ^ Q.card * stateWeightedCost (B \ Q) ∅ p (k false) +
        stateWeightedCost (B \ Q) Q p (k true) := by
  obtain ⟨_, hQne, hQB, _, _⟩ := (isNestedState_node_empty D B Q k).mp hT
  rw [stateWeightedCost_empty_right, stateWeightedCost_empty_right, binomExpectedCost_def]
  simp only [QueryComplexity.DTree.cost_node, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Finset.sum_add_distrib, sum_binomCostWeight]
  rw [sum_binomCostWeight_split_subset_erase_false hQB p
    (fun g ↦ ((k (groupOracle g Q)).cost (groupOracle g) : ℝ))]
  have hfalse :
      ∑ wR : ↥(B \ Q) → Bool, binomCostWeight (B \ Q) p wR *
          ((k (groupOracle (fun x ↦ if hxR : x ∈ B \ Q then wR ⟨x, hxR⟩ else false) Q)).cost
            (groupOracle fun x ↦ if hxR : x ∈ B \ Q then wR ⟨x, hxR⟩ else false) : ℝ) =
        binomExpectedCost (B \ Q) p (k false) := by
    rw [binomExpectedCost_def]
    refine Finset.sum_congr rfl fun wR _ ↦ congrArg _ ?_
    rw [groupOracle_ite_sdiff_eq_false (B \ Q) Q wR disjoint_sdiff_self_left]
  have htrue :
      ∑ wQ ∈ Finset.univ.erase (fun _ : Q ↦ false), binomCostWeight Q p wQ *
          ∑ wR : ↥(B \ Q) → Bool, binomCostWeight (B \ Q) p wR *
            ((k (groupOracle (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
                else if hxR : x ∈ B \ Q then wR ⟨x, hxR⟩ else false) Q)).cost
              (groupOracle fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
                else if hxR : x ∈ B \ Q then wR ⟨x, hxR⟩ else false) : ℝ) =
        stateWeightedCost (B \ Q) Q p (k true) := by
    rw [← sum_binomCostWeight_true_part hQB hQne p (k true)]
    refine Finset.sum_congr rfl fun wQ hwQ ↦ congrArg _ (Finset.sum_congr rfl fun wR _ ↦ ?_)
    have hor := groupOracle_split_eq_true_of_mem_erase Q hwQ
      (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
        else if hxR : x ∈ B \ Q then wR ⟨x, hxR⟩ else false)
      (fun x hxQ ↦ dite_eq_left hxQ)
    rw [hor]
  rw [hfalse, htrue, add_assoc]

/-- Specialization of `stateWeightedCost_node_empty` when `Q.card = 1`. -/
lemma stateWeightedCost_node_empty_card_one {α : Type*} [DecidableEq α] {D B Q : Finset α}
    {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedState D B ∅ (.node Q k)) (hQ1 : Q.card = 1) (p : ℝ) :
    stateWeightedCost B ∅ p (.node Q k) =
      1 + p * stateWeightedCost (B \ Q) ∅ p (k true) +
        (1 - p) * stateWeightedCost (B \ Q) ∅ p (k false) := by
  obtain ⟨_, _, _, _, hkt⟩ := (isNestedState_node_empty D B Q k).mp hT
  simp only [hQ1, ↓reduceIte] at hkt
  rw [stateWeightedCost_node_empty hT p, hQ1, pow_one,
    stateWeightedCost_card_one_right disjoint_sdiff_self_left hQ1 p
      (by simpa using hkt.queriesSubset)]
  simp only [stateWeightedCost_empty_right]; ring

/-- Conditioning decomposition of `stateWeightedCost B C p (.node Q k)` under
`IsNestedState D B C (.node Q k)` when `C.Nonempty`. -/
lemma stateWeightedCost_node_nonempty {α : Type*} [DecidableEq α] {D B C Q : Finset α}
    (hC : C.Nonempty) {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedState D B C (.node Q k)) (p : ℝ) :
    stateWeightedCost B C p (.node Q k) =
      (1 - (1 - p) ^ C.card) + stateWeightedCost (B ∪ (C \ Q)) Q p (k true) +
        (1 - p) ^ Q.card * stateWeightedCost B (C \ Q) p (k false) := by
  obtain ⟨_, _, hBC, _, hQne, hQC, _, _⟩ := (isNestedState_node_nonempty D B C Q hC k).mp hT
  have hQC_sub : Q ⊆ C := hQC.subset
  have hQU : Q ⊆ B ∪ C := hQC_sub.trans Finset.subset_union_right
  have hCQne : (C \ Q).Nonempty := Finset.sdiff_nonempty.mpr hQC.not_subset
  have hsdiff : (B ∪ C) \ Q = B ∪ (C \ Q) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.imp_right fun hxC ↦ ⟨hxC, hxQ⟩,
      fun hx ↦ hx.elim
        (fun hxB ↦ ⟨Or.inl hxB, fun hxQ ↦ Finset.disjoint_left.mp hBC hxB (hQC_sub hxQ)⟩)
        fun ⟨hxC, hxQ⟩ ↦ ⟨Or.inr hxC, hxQ⟩⟩
  rw [stateWeightedCost_eq_sum_ite]
  simp only [QueryComplexity.DTree.cost_node, Nat.cast_add, Nat.cast_one]
  have hsplit :
      ∑ w : ↥(B ∪ C) → Bool, binomCostWeight (B ∪ C) p w *
          (if (C.Nonempty →
              groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true)
          then (1 + ((k (groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false)
              Q)).cost (groupOracle fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) : ℝ))
          else 0) =
        (∑ w : ↥(B ∪ C) → Bool, binomCostWeight (B ∪ C) p w *
          if (C.Nonempty →
              groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true)
          then (1 : ℝ) else 0) +
        ∑ w : ↥(B ∪ C) → Bool, binomCostWeight (B ∪ C) p w *
          if (C.Nonempty →
              groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) C = true)
          then ((k (groupOracle (fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) Q)).cost
            (groupOracle fun x ↦ if hx : x ∈ B ∪ C then w ⟨x, hx⟩ else false) : ℝ)
          else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
  rw [hsplit, stateWeightedCost_const_one hC p,
    sum_binomCostWeight_split_subset_erase_false hQU p (fun g ↦
      if C.Nonempty → groupOracle g C = true then ((k (groupOracle g Q)).cost (groupOracle g) : ℝ)
      else 0)]
  have hfalse :
      ∑ wR : ↥((B ∪ C) \ Q) → Bool, binomCostWeight ((B ∪ C) \ Q) p wR *
          (if (C.Nonempty →
              groupOracle (fun x ↦ if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) C = true)
          then ((k (groupOracle (fun x ↦
              if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) Q)).cost
            (groupOracle fun x ↦
              if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) : ℝ)
          else 0) =
        stateWeightedCost B (C \ Q) p (k false) := by
    rw [stateWeightedCost_eq_sum_ite, hsdiff]
    refine Finset.sum_congr rfl fun wR _ ↦ congrArg _ ?_
    have hdisjQ : Disjoint (B ∪ (C \ Q)) Q :=
      Finset.disjoint_union_left.mpr ⟨hBC.mono_right hQC_sub, disjoint_sdiff_self_left⟩
    have horQ :
        groupOracle (fun x ↦ if hxR : x ∈ B ∪ (C \ Q) then wR ⟨x, hxR⟩ else false) Q = false :=
      groupOracle_ite_sdiff_eq_false (B ∪ (C \ Q)) Q wR hdisjQ
    have hC_iff :
        groupOracle (fun x ↦ if hxR : x ∈ B ∪ (C \ Q) then wR ⟨x, hxR⟩ else false) C = true ↔
          groupOracle (fun x ↦ if hxR : x ∈ B ∪ (C \ Q) then wR ⟨x, hxR⟩ else false) (C \ Q) =
            true := by
      simp only [groupOracle_eq_true_iff]
      refine ⟨fun ⟨x, hxC, hwx⟩ ↦ ?_, fun ⟨x, hxCQ, hwx⟩ ↦ ⟨x, (Finset.mem_sdiff.mp hxCQ).1, hwx⟩⟩
      by_cases hxQ : x ∈ Q
      · have hx_not : x ∉ B ∪ (C \ Q) := Finset.disjoint_right.mp hdisjQ hxQ
        rw [dite_eq_right hx_not] at hwx; exact absurd hwx Bool.false_ne_true
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨hxC, hxQ⟩, hwx⟩
    simp only [horQ, hC, hCQne, true_implies, hC_iff]
  have htrue :
      ∑ wQ ∈ Finset.univ.erase (fun _ : Q ↦ false), binomCostWeight Q p wQ *
          ∑ wR : ↥((B ∪ C) \ Q) → Bool, binomCostWeight ((B ∪ C) \ Q) p wR *
            (if (C.Nonempty →
                groupOracle (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
                  else if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) C = true)
            then ((k (groupOracle (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
                  else if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) Q)).cost
              (groupOracle fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
                else if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false) : ℝ)
            else 0) =
        stateWeightedCost (B ∪ (C \ Q)) Q p (k true) := by
    rw [← hsdiff, ← sum_binomCostWeight_true_part hQU hQne p (k true)]
    refine Finset.sum_congr rfl fun wQ hwQ ↦ congrArg _ (Finset.sum_congr rfl fun wR _ ↦ ?_)
    have horQ := groupOracle_split_eq_true_of_mem_erase Q hwQ
      (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
        else if hxR : x ∈ (B ∪ C) \ Q then wR ⟨x, hxR⟩ else false)
      (fun x hxQ ↦ dite_eq_left hxQ)
    have horC := groupOracle_mono hQC_sub horQ
    rw [horQ, horC]; simp
  rw [hfalse, htrue]
  ring

/-- Specialization of `stateWeightedCost_node_nonempty` when `Q.card = 1`. -/
lemma stateWeightedCost_node_nonempty_card_one_left {α : Type*} [DecidableEq α]
    {D B C Q : Finset α} (hC : C.Nonempty)
    {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedState D B C (.node Q k)) (hQ1 : Q.card = 1) (p : ℝ) :
    stateWeightedCost B C p (.node Q k) =
      (1 - (1 - p) ^ C.card) + p * stateWeightedCost (B ∪ (C \ Q)) ∅ p (k true) +
        (1 - p) * stateWeightedCost B (C \ Q) p (k false) := by
  obtain ⟨_, _, hBC, _, _, hQC, hkt, _⟩ := (isNestedState_node_nonempty D B C Q hC k).mp hT
  simp only [hQ1, ↓reduceIte] at hkt
  have hdisj : Disjoint (B ∪ (C \ Q)) Q :=
    Finset.disjoint_union_left.mpr ⟨hBC.mono_right hQC.subset, disjoint_sdiff_self_left⟩
  rw [stateWeightedCost_node_nonempty hC hT p, hQ1, pow_one,
    stateWeightedCost_card_one_right hdisj hQ1 p (by simpa using hkt.queriesSubset)]
  simp only [stateWeightedCost_empty_right]

/-- Specialization of `stateWeightedCost_node_nonempty` when `(C \ Q).card = 1`. -/
lemma stateWeightedCost_node_nonempty_card_one_right {α : Type*} [DecidableEq α]
    {D B C Q : Finset α} (hC : C.Nonempty)
    {k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)}
    (hT : IsNestedState D B C (.node Q k)) (hCQ1 : (C \ Q).card = 1) (p : ℝ) :
    stateWeightedCost B C p (.node Q k) =
      (1 - (1 - p) ^ C.card) + stateWeightedCost (B ∪ (C \ Q)) Q p (k true) +
        (1 - p) ^ Q.card * (p * stateWeightedCost B ∅ p (k false)) := by
  obtain ⟨_, _, hBC, _, _, _, _, hkf⟩ := (isNestedState_node_nonempty D B C Q hC k).mp hT
  simp only [hCQ1, ↓reduceIte] at hkf
  have hdisj : Disjoint B (C \ Q) := hBC.mono_right Finset.sdiff_subset
  rw [stateWeightedCost_node_nonempty hC hT p,
    stateWeightedCost_card_one_right hdisj hCQ1 p (by simpa using hkf.queriesSubset)]
  simp only [stateWeightedCost_empty_right]

end StateWeightedCost

/-! ### Yao--Hwang Lower Bound and Step Inequality -/

section YaoHwangLowerBound

/-- Division-free Yao--Hwang inductive lower bound on `stateWeightedCost B C p T` as a function
of `p`, `b = B.card`, and `c = C.card`. -/
noncomputable def yaoHwangLowerBound (p : ℝ) (b : ℕ) : ℕ → ℝ
  | 0 => ptaExpectedCost p b
  | 1 => p * ptaExpectedCost p b
  | 2 => ptaExpectedCost p (b + 2) - 1 - (1 - p) ^ 2 * ptaExpectedCost p b
  | 3 => ptaExpectedCost p (b + 3) - 1 - (1 - p) ^ 3 * ptaExpectedCost p b +
      (1 - p) * (1 - 2 * (1 - p) ^ 2)
  | c + 4 => ptaExpectedCost p (b + (c + 4)) - 1 - (1 - p) ^ (c + 4) * ptaExpectedCost p b +
      (1 - (1 - p) - (1 - p) ^ 4) / 2

lemma yaoHwangLowerBound_def (p : ℝ) (b c : ℕ) :
    yaoHwangLowerBound p b c =
      match c with
      | 0 => ptaExpectedCost p b
      | 1 => p * ptaExpectedCost p b
      | 2 => ptaExpectedCost p (b + 2) - 1 - (1 - p) ^ 2 * ptaExpectedCost p b
      | 3 => ptaExpectedCost p (b + 3) - 1 - (1 - p) ^ 3 * ptaExpectedCost p b +
          (1 - p) * (1 - 2 * (1 - p) ^ 2)
      | c' + 4 => ptaExpectedCost p (b + (c' + 4)) - 1 - (1 - p) ^ (c' + 4) * ptaExpectedCost p b +
          (1 - (1 - p) - (1 - p) ^ 4) / 2 := by
  rcases c with _ | _ | _ | _ | c <;> rfl

@[simp, grind =] lemma yaoHwangLowerBound_zero (p : ℝ) (b : ℕ) :
    yaoHwangLowerBound p b 0 = ptaExpectedCost p b := rfl

@[simp, grind =] lemma yaoHwangLowerBound_one (p : ℝ) (b : ℕ) :
    yaoHwangLowerBound p b 1 = p * ptaExpectedCost p b := rfl

@[simp, grind =] lemma yaoHwangLowerBound_two (p : ℝ) (b : ℕ) :
    yaoHwangLowerBound p b 2 =
      ptaExpectedCost p (b + 2) - 1 - (1 - p) ^ 2 * ptaExpectedCost p b := rfl

@[simp, grind =] lemma yaoHwangLowerBound_three (p : ℝ) (b : ℕ) :
    yaoHwangLowerBound p b 3 =
      ptaExpectedCost p (b + 3) - 1 - (1 - p) ^ 3 * ptaExpectedCost p b +
        (1 - p) * (1 - 2 * (1 - p) ^ 2) := rfl

@[simp, grind =] lemma yaoHwangLowerBound_add_four (p : ℝ) (b c : ℕ) :
    yaoHwangLowerBound p b (c + 4) =
      ptaExpectedCost p (b + (c + 4)) - 1 - (1 - p) ^ (c + 4) * ptaExpectedCost p b +
        (1 - (1 - p) - (1 - p) ^ 4) / 2 := rfl

lemma yaoHwangLowerBound_of_four_le (p : ℝ) (b : ℕ) {c : ℕ} (hc : 4 ≤ c) :
    yaoHwangLowerBound p b c =
      ptaExpectedCost p (b + c) - 1 - (1 - p) ^ c * ptaExpectedCost p b +
        (1 - (1 - p) - (1 - p) ^ 4) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
  exact yaoHwangLowerBound_add_four p b m

/-- Elementary algebraic inequalities on the closed Yao--Hwang optimality interval
`[(2 - √2) / 2, (3 - √5) / 2]`. -/
lemma yaoHwangIntervalProps_of_mem_Icc {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    0 ≤ (1 - p) ^ 2 + (1 - p) - 1 ∧ 0 ≤ 1 - 2 * (1 - p) ^ 2 ∧
      3 / 5 < 1 - p ∧ 1 - p < 3 / 4 ∧ 0 < 1 - (1 - p) - (1 - p) ^ 4 := by
  set q := 1 - p
  have h5_low : (11 / 5 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq35 : 3 / 5 < q := by dsimp [q]; linarith
  have h2q1 : Real.sqrt 5 ≤ 2 * q + 1 := by dsimp [q]; linarith
  have hsq5 : 5 ≤ (2 * q + 1) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 5) h2q1
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  have hquad : 0 ≤ q ^ 2 + q - 1 := by linarith
  have h2q : 2 * q ≤ Real.sqrt 2 := by dsimp [q]; linarith
  have hsq2 : (2 * q) ^ 2 ≤ 2 := by
    have := mul_self_le_mul_self (by linarith) h2q
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  have h2q2 : 0 ≤ 1 - 2 * q ^ 2 := by linarith
  have hq34 : q < 3 / 4 := by nlinarith
  have hq4 : q ^ 4 ≤ 1 / 4 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
  exact ⟨hquad, h2q2, hq35, hq34, by linarith⟩

/-- Strict polynomial inequalities on the open Yao--Hwang uniqueness interval
`((2 - √2) / 2, (3 - √5) / 2)`. -/
lemma yaoHwangIntervalProps_of_mem_Ioo {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2) :
    0 < (1 - p) ^ 2 + (1 - p) - 1 ∧ 0 < 1 - 2 * (1 - p) ^ 2 ∧
      3 / 5 < 1 - p ∧ 1 - p < 3 / 4 ∧ 0 < 1 - (1 - p) - (1 - p) ^ 4 := by
  obtain ⟨_, _, hq35, hq34, hquart⟩ := yaoHwangIntervalProps_of_mem_Icc hpL.le hpR.le
  set q := 1 - p
  have h2q1 : Real.sqrt 5 < 2 * q + 1 := by dsimp [q]; linarith
  have hsq5 : 5 < (2 * q + 1) ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg 5) h2q1
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  have h2q : 2 * q < Real.sqrt 2 := by dsimp [q]; linarith
  have hsq2 : (2 * q) ^ 2 < 2 := by
    have := mul_self_lt_mul_self (by linarith) h2q
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  exact ⟨by linarith, by linarith, hq35, hq34, hquart⟩

private lemma neg_one_sub_pow_bounds {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) {m : ℕ} (hm : 2 ≤ m) :
    -((1 - p) ^ 3) ≤ (-(1 - p)) ^ m ∧ (-(1 - p)) ^ m ≤ (1 - p) ^ 2 := by
  obtain ⟨_, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  refine ⟨?_, (le_abs_self _).trans (by
    rw [abs_pow, abs_neg, abs_of_nonneg hq0]; exact pow_le_pow_of_le_one hq0 hq1 hm)⟩
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0 3
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    have heq : (-q) ^ 2 = q ^ 2 := neg_sq q
    linarith
  · have habs : -((-q) ^ m) ≤ q ^ 3 := (neg_le_abs _).trans (by
      rw [abs_pow, abs_neg, abs_of_nonneg hq0]
      exact pow_le_pow_of_le_one hq0 hq1 (Nat.succ_le_of_lt hm3))
    linarith

/-- Step-difference upper bound `ptaExpectedCost p (m + 1) - ptaExpectedCost p m ≤ 1` for all
`m : ℕ` on `[(2 - √2) / 2, (3 - √5) / 2]`. -/
lemma ptaExpectedCost_diff_le_one {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) (m : ℕ) :
    ptaExpectedCost p (m + 1) - ptaExpectedCost p m ≤ 1 := by
  obtain ⟨hquad, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hden : 0 < 1 + q := by linarith
  have hp2 : p ≠ 2 := by dsimp [q] at hq35; linarith
  have hpow : (-q) ^ m ≤ 1 := (le_abs_self _).trans (by
    rw [abs_pow, abs_neg, abs_of_nonneg (by linarith)]
    exact pow_le_one₀ (by linarith) (by linarith))
  rw [ptaExpectedCost_diff_eq p hp2 m]
  have hcoef : 0 ≤ (q ^ 2 + q - 1) / (1 + q) := div_nonneg hquad hden.le
  calc (2 - q ^ 2) / (1 + q) + ((q ^ 2 + q - 1) / (1 + q)) * (-q) ^ m
      ≤ (2 - q ^ 2) / (1 + q) + ((q ^ 2 + q - 1) / (1 + q)) * 1 := by gcongr
    _ = 1 := by field_simp [hden.ne']; ring

/-- Exact polynomial formula `2 - 2 * (1 - p) + (1 - p) ^ 3` for the second step difference
`ptaExpectedCost p 3 - ptaExpectedCost p 2`. -/
lemma ptaExpectedCost_diff_two (p : ℝ) :
    ptaExpectedCost p 3 - ptaExpectedCost p 2 = 2 - 2 * (1 - p) + (1 - p) ^ 3 := by
  rw [ptaExpectedCost_three, ptaExpectedCost_two]; ring

/-- Step-difference upper bound
`ptaExpectedCost p (m + 1) - ptaExpectedCost p m ≤ 2 - 2 * (1 - p) + (1 - p) ^ 3` for `m ≥ 2` on
`[(2 - √2) / 2, (3 - √5) / 2]`. -/
lemma ptaExpectedCost_diff_le_two {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) {m : ℕ} (hm : 2 ≤ m) :
    ptaExpectedCost p (m + 1) - ptaExpectedCost p m ≤ 2 - 2 * (1 - p) + (1 - p) ^ 3 := by
  obtain ⟨hquad, _, hq35, _, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hden : 0 < 1 + q := by linarith
  have hp2 : p ≠ 2 := by dsimp [q] at hq35; linarith
  have hpow : (-q) ^ m ≤ q ^ 2 := (neg_one_sub_pow_bounds hpL hpR hm).2
  rw [ptaExpectedCost_diff_eq p hp2 m]
  have hcoef : 0 ≤ (q ^ 2 + q - 1) / (1 + q) := div_nonneg hquad hden.le
  calc (2 - q ^ 2) / (1 + q) + ((q ^ 2 + q - 1) / (1 + q)) * (-q) ^ m
      ≤ (2 - q ^ 2) / (1 + q) + ((q ^ 2 + q - 1) / (1 + q)) * q ^ 2 := by gcongr
    _ = 2 - 2 * q + q ^ 3 := by field_simp [hden.ne']; ring

/-- Ordering chain `d_1 ≤ d_3 ≤ d_m ≤ d_2` of PTA expected-cost step differences for `m ≥ 2` on
`[(2 - √2) / 2, (3 - √5) / 2]`. -/
lemma ptaExpectedCost_diff_chain_of_mem_Icc {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) {m : ℕ} (hm : 2 ≤ m) :
    ptaExpectedCost p 2 - ptaExpectedCost p 1 ≤ ptaExpectedCost p 4 - ptaExpectedCost p 3 ∧
      ptaExpectedCost p 4 - ptaExpectedCost p 3 ≤ ptaExpectedCost p (m + 1) - ptaExpectedCost p m ∧
      ptaExpectedCost p (m + 1) - ptaExpectedCost p m ≤
        ptaExpectedCost p 3 - ptaExpectedCost p 2 := by
  obtain ⟨hquad, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hden : 0 < 1 + q := by linarith
  have hp2 : p ≠ 2 := by dsimp [q] at hq35; linarith
  have hcoef : 0 ≤ (q ^ 2 + q - 1) / (1 + q) := div_nonneg hquad hden.le
  have h13 : -q ≤ (-q) ^ 3 := by
    have : (-q) ^ 3 - (-q) = q * (1 - q ^ 2) := by ring
    nlinarith
  have h3m : (-q) ^ 3 ≤ (-q) ^ m := by
    have hlb := (neg_one_sub_pow_bounds hpL hpR hm).1
    have hcub : (-q) ^ 3 = -(q ^ 3) := by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ptaExpectedCost_diff_eq p hp2 1, ptaExpectedCost_diff_eq p hp2 3]
    simp only [pow_one]; gcongr
  · rw [ptaExpectedCost_diff_eq p hp2 3, ptaExpectedCost_diff_eq p hp2 m]
    gcongr
  · rw [ptaExpectedCost_diff_two]
    exact ptaExpectedCost_diff_le_two hpL hpR hm

/-- Strict inequality `d_1 < d_3` between the first and third PTA expected-cost step differences
on the open interval `((2 - √2) / 2, (3 - √5) / 2)`. -/
lemma ptaExpectedCost_diff_one_lt_three_of_mem_Ioo {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2) :
    ptaExpectedCost p 2 - ptaExpectedCost p 1 < ptaExpectedCost p 4 - ptaExpectedCost p 3 := by
  obtain ⟨hquad, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Ioo hpL hpR
  set q := 1 - p
  have hden : 0 < 1 + q := by linarith
  have hp2 : p ≠ 2 := by dsimp [q] at hq35; linarith
  have hcoef : 0 < (q ^ 2 + q - 1) / (1 + q) := div_pos hquad hden
  have h13 : -q < (-q) ^ 3 := by
    have : (-q) ^ 3 - (-q) = q * (1 - q) * (1 + q) := by ring
    nlinarith
  rw [ptaExpectedCost_diff_eq p hp2 1, ptaExpectedCost_diff_eq p hp2 3]
  simp only [pow_one]
  linarith [mul_lt_mul_of_pos_left h13 hcoef]

/-- Strict step-difference bound `ptaExpectedCost p (m + 1) - ptaExpectedCost p m < 1` for
`m ≥ 1` on the open interval `((2 - √2) / 2, (3 - √5) / 2)`. -/
lemma ptaExpectedCost_diff_lt_one_of_pos {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2) {m : ℕ} (hm : 1 ≤ m) :
    ptaExpectedCost p (m + 1) - ptaExpectedCost p m < 1 := by
  obtain ⟨_, _, _, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Ioo hpL hpR
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [ptaExpectedCost_two, ptaExpectedCost_one]; linarith
  · have hle := ptaExpectedCost_diff_le_two hpL.le hpR.le hm2
    have hlt : 2 - 2 * (1 - p) + (1 - p) ^ 3 < 1 := by
      have h1q : 0 < 1 - (1 - p) := by linarith
      nlinarith
    exact hle.trans_lt hlt

private lemma yaoHwangLowerBound_ge_core {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2)
    (b : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ptaExpectedCost p (b + c) - 1 - (1 - p) ^ c * ptaExpectedCost p b ≤
      yaoHwangLowerBound p b c := by
  obtain ⟨_, h2q2, hq35, _, hquart⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  rcases eq_or_lt_of_le hc with rfl | hc3
  · rw [yaoHwangLowerBound_two]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc3) with rfl | hc4
    · rw [yaoHwangLowerBound_three]
      have : 0 ≤ (1 - p) * (1 - 2 * (1 - p) ^ 2) := mul_nonneg (by linarith) h2q2
      linarith
    · rw [yaoHwangLowerBound_of_four_le p b hc4]; linarith

private lemma yaoHwangLowerBound_step_le_one {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2)
    (b : ℕ) {c : ℕ} (hc : 3 ≤ c) :
    yaoHwangLowerBound p b c ≤
      (1 - (1 - p) ^ c) + yaoHwangLowerBound p (b + c - 1) 1 +
        (1 - p) * yaoHwangLowerBound p b (c - 1) := by
  obtain ⟨_, h2q2, hq35, hq34, hquart⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hq2_le : q ^ 2 ≤ 1 / 2 := by linarith
  let H₀ : ℕ → ℕ → ℝ := fun m s ↦ ptaExpectedCost p (m + s) - 1 - q ^ s * ptaExpectedCost p m
  have hpow_add : q * q ^ (c - 1) = q ^ c := by
    rw [← pow_succ', show c - 1 + 1 = c by omega]
  have htele :
      (1 - q ^ c) + H₀ (b + c - 1) 1 + q * H₀ b (c - 1) - H₀ b c = 1 - q - q ^ c := by
    dsimp only [H₀]
    rw [show b + c - 1 + 1 = b + c by omega, show b + (c - 1) = b + c - 1 by omega]
    calc (1 - q ^ c) + (ptaExpectedCost p (b + c) - 1 - q ^ 1 * ptaExpectedCost p (b + c - 1)) +
          q * (ptaExpectedCost p (b + c - 1) - 1 - q ^ (c - 1) * ptaExpectedCost p b) -
          (ptaExpectedCost p (b + c) - 1 - q ^ c * ptaExpectedCost p b)
        = 1 - q - q ^ c + (q ^ c - q * q ^ (c - 1)) * ptaExpectedCost p b := by
          rw [pow_one]; ring
      _ = 1 - q - q ^ c := by rw [hpow_add]; ring
  have hd_top := ptaExpectedCost_diff_le_two hpL hpR (show 2 ≤ b + c - 1 by omega)
  rw [show b + c - 1 + 1 = b + c by omega] at hd_top
  have h1d : 2 * q - 1 - q ^ 3 ≤ yaoHwangLowerBound p (b + c - 1) 1 - H₀ (b + c - 1) 1 := by
    dsimp only [H₀]
    rw [yaoHwangLowerBound_one, show b + c - 1 + 1 = b + c by omega, pow_one]
    have hq_def : q = 1 - p := rfl
    linarith
  by_cases hc3 : c = 3
  · subst hc3
    have hy3 : yaoHwangLowerBound p b 3 - H₀ b 3 = q * (1 - 2 * q ^ 2) := by
      dsimp only [H₀]; rw [yaoHwangLowerBound_three]; ring
    have hy2 : yaoHwangLowerBound p b 2 - H₀ b 2 = 0 := by
      dsimp only [H₀]; rw [yaoHwangLowerBound_two]; ring
    have hq_hy2 : q * yaoHwangLowerBound p b 2 = q * H₀ b 2 := by linear_combination q * hy2
    have htele3 : 1 - q ^ 3 + H₀ (b + 2) 1 + q * H₀ b 2 - H₀ b 3 = 1 - q - q ^ 3 := by
      simpa using htele
    have h1d3 : 2 * q - 1 - q ^ 3 ≤ yaoHwangLowerBound p (b + 2) 1 - H₀ (b + 2) 1 := by
      simpa using h1d
    have hpoly : (1 - q - q ^ 3) + (2 * q - 1 - q ^ 3) - q * (1 - 2 * q ^ 2) = 0 := by ring
    change yaoHwangLowerBound p b 3 ≤
      (1 - q ^ 3) + yaoHwangLowerBound p (b + 2) 1 + q * yaoHwangLowerBound p b 2
    linarith [htele3, h1d3, hq_hy2, hy3, hpoly]
  · by_cases hc4 : c = 4
    · subst hc4
      have hy4 : yaoHwangLowerBound p b 4 - H₀ b 4 = (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b le_rfl]; ring
      have hy3 : yaoHwangLowerBound p b 3 - H₀ b 3 = q * (1 - 2 * q ^ 2) := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_three]; ring
      have hq_hy3 :
          q * yaoHwangLowerBound p b 3 = q * H₀ b 3 + q * (q * (1 - 2 * q ^ 2)) := by
        linear_combination q * hy3
      have htele4 : 1 - q ^ 4 + H₀ (b + 3) 1 + q * H₀ b 3 - H₀ b 4 = 1 - q - q ^ 4 := by
        simpa using htele
      have h1d4 : 2 * q - 1 - q ^ 3 ≤ yaoHwangLowerBound p (b + 3) 1 - H₀ (b + 3) 1 := by
        simpa using h1d
      have hpoly : 0 ≤ (1 - q - q ^ 4) + (2 * q - 1 - q ^ 3) + q * (q * (1 - 2 * q ^ 2)) -
          (1 - q - q ^ 4) / 2 := by
        have hq3_le : q ^ 3 ≤ q / 2 := by nlinarith
        have hq4_q2 : q ^ 4 ≤ q ^ 2 / 2 := by nlinarith
        have h2m : (2 - q) ^ 2 < 2 := by nlinarith
        have hmain : 0 ≤ -1 + 3 * q + 2 * q ^ 2 - 2 * q ^ 3 - 5 * q ^ 4 := by nlinarith
        linarith
      change yaoHwangLowerBound p b 4 ≤
        (1 - q ^ 4) + yaoHwangLowerBound p (b + 3) 1 + q * yaoHwangLowerBound p b 3
      linarith [htele4, h1d4, hy4, hq_hy3, hpoly]
    · have hc5 : 5 ≤ c := by omega
      have hyc : yaoHwangLowerBound p b c - H₀ b c = (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b (by omega)]; ring
      have hyc1 : yaoHwangLowerBound p b (c - 1) - H₀ b (c - 1) = (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b (by omega)]; ring
      have hq_pow : q ^ c ≤ q ^ 5 := pow_le_pow_of_le_one hq0 hq1 hc5
      have hq3_le : q ^ 3 ≤ q / 2 := by
        calc q ^ 3 = q ^ 2 * q := pow_succ q 2
          _ ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hq2_le hq0
          _ = q / 2 := by ring
      have hq4_le : q ^ 4 ≤ 1 / 4 := by
        have hsq : 0 ≤ q ^ 2 := sq_nonneg q
        nlinarith only [hsq, hq2_le]
      have hq5_le : q ^ 5 ≤ q / 4 := by
        calc q ^ 5 = q ^ 4 * q := pow_succ q 4
          _ ≤ (1 / 4) * q := mul_le_mul_of_nonneg_right hq4_le hq0
          _ = q / 4 := by ring
      have hq24 : q ^ 2 - q ^ 4 ≤ 1 / 4 := by
        have hsq : 0 ≤ (q ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
        linarith only [hsq]
      have hpoly : 0 ≤ (1 - q - q ^ c) + (2 * q - 1 - q ^ 3) + q * ((1 - q - q ^ 4) / 2) -
          (1 - q - q ^ 4) / 2 := by
        linarith only [hq35, hq_pow, hq3_le, hq5_le, hq24]
      have hmul : q * yaoHwangLowerBound p b (c - 1) =
          q * H₀ b (c - 1) + q * ((1 - q - q ^ 4) / 2) := by linear_combination q * hyc1
      linarith only [htele, h1d, hyc, hmul, hpoly]

private lemma yaoHwangLowerBound_step_le_pred {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2)
    (b : ℕ) {c : ℕ} (hc : 3 ≤ c) :
    yaoHwangLowerBound p b c ≤
      (1 - (1 - p) ^ c) + yaoHwangLowerBound p (b + 1) (c - 1) +
        (1 - p) ^ (c - 1) * yaoHwangLowerBound p b 1 := by
  obtain ⟨_, h2q2, hq35, hq34, hquart⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  set q := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hq2_le : q ^ 2 ≤ 1 / 2 := by linarith
  have hq4_le : q ^ 4 ≤ 1 / 4 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
  let H₀ : ℕ → ℕ → ℝ := fun m s ↦ ptaExpectedCost p (m + s) - 1 - q ^ s * ptaExpectedCost p m
  have hpow_add : q ^ (c - 1) * q ^ 1 = q ^ c := by
    rw [← pow_add, show c - 1 + 1 = c by omega]
  have htele :
      (1 - q ^ c) + H₀ (b + 1) (c - 1) + q ^ (c - 1) * H₀ b 1 - H₀ b c =
        1 - q ^ (c - 1) - q ^ c := by
    dsimp only [H₀]
    rw [show b + 1 + (c - 1) = b + c by omega]
    calc (1 - q ^ c) + (ptaExpectedCost p (b + c) - 1 - q ^ (c - 1) * ptaExpectedCost p (b + 1)) +
          q ^ (c - 1) * (ptaExpectedCost p (b + 1) - 1 - q ^ 1 * ptaExpectedCost p b) -
          (ptaExpectedCost p (b + c) - 1 - q ^ c * ptaExpectedCost p b)
        = 1 - q ^ (c - 1) - q ^ c + (q ^ c - q ^ (c - 1) * q ^ 1) * ptaExpectedCost p b := by ring
      _ = 1 - q ^ (c - 1) - q ^ c := by rw [hpow_add]; ring
  have hdb_term : q ^ (c - 1) * H₀ b 1 ≤ q ^ (c - 1) * yaoHwangLowerBound p b 1 := by
    have hd : yaoHwangLowerBound p b 1 - H₀ b 1 =
        1 - (ptaExpectedCost p (b + 1) - ptaExpectedCost p b) := by
      dsimp only [H₀]; rw [yaoHwangLowerBound_one, pow_one]; ring
    have hle : H₀ b 1 ≤ yaoHwangLowerBound p b 1 := by
      linarith [hd, ptaExpectedCost_diff_le_one hpL hpR b]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hq0 (c - 1))
  by_cases hc3 : c = 3
  · subst hc3
    have hy3 : yaoHwangLowerBound p b 3 - H₀ b 3 = q * (1 - 2 * q ^ 2) := by
      dsimp only [H₀]; rw [yaoHwangLowerBound_three]; ring
    have hy2 : yaoHwangLowerBound p (b + 1) 2 - H₀ (b + 1) 2 = 0 := by
      dsimp only [H₀]; rw [yaoHwangLowerBound_two]; ring
    have htele3 : 1 - q ^ 3 + H₀ (b + 1) 2 + q ^ 2 * H₀ b 1 - H₀ b 3 = 1 - q ^ 2 - q ^ 3 := by
      simpa using htele
    have hdb3 : q ^ 2 * H₀ b 1 ≤ q ^ 2 * yaoHwangLowerBound p b 1 := by simpa using hdb_term
    have hfac : 0 ≤ (1 - q) * (1 - q ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    have hpoly : 0 ≤ 1 - q ^ 2 - q ^ 3 - q * (1 - 2 * q ^ 2) := by linarith
    change yaoHwangLowerBound p b 3 ≤
      (1 - q ^ 3) + yaoHwangLowerBound p (b + 1) 2 + q ^ 2 * yaoHwangLowerBound p b 1
    linarith [htele3, hdb3, hy3, hy2, hpoly]
  · by_cases hc4 : c = 4
    · subst hc4
      have hy4 : yaoHwangLowerBound p b 4 - H₀ b 4 = (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b le_rfl]; ring
      have hy3 : yaoHwangLowerBound p (b + 1) 3 - H₀ (b + 1) 3 = q * (1 - 2 * q ^ 2) := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_three]; ring
      have htele4 : 1 - q ^ 4 + H₀ (b + 1) 3 + q ^ 3 * H₀ b 1 - H₀ b 4 = 1 - q ^ 3 - q ^ 4 := by
        simpa using htele
      have hdb4 : q ^ 3 * H₀ b 1 ≤ q ^ 3 * yaoHwangLowerBound p b 1 := by simpa using hdb_term
      have hpoly : 0 ≤ 1 - q ^ 3 - q ^ 4 + q * (1 - 2 * q ^ 2) - (1 - q - q ^ 4) / 2 := by
        have hq3_le : q ^ 3 ≤ q / 2 := by nlinarith
        linarith
      change yaoHwangLowerBound p b 4 ≤
        (1 - q ^ 4) + yaoHwangLowerBound p (b + 1) 3 + q ^ 3 * yaoHwangLowerBound p b 1
      linarith [htele4, hdb4, hy4, hy3, hpoly]
    · have hc5 : 5 ≤ c := by omega
      have hyc : yaoHwangLowerBound p b c - H₀ b c = (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b (by omega)]; ring
      have hyc1 : yaoHwangLowerBound p (b + 1) (c - 1) - H₀ (b + 1) (c - 1) =
          (1 - q - q ^ 4) / 2 := by
        dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p _ (by omega)]; ring
      have hq_c1 : q ^ (c - 1) ≤ q ^ 4 := pow_le_pow_of_le_one hq0 hq1 (by omega)
      have hq_c : q ^ c ≤ q ^ 4 := pow_le_pow_of_le_one hq0 hq1 (by omega)
      linarith

/-- One-step inequality for `yaoHwangLowerBound` across any proper split `1 ≤ k < c` (`c ≥ 2`)
on the Yao--Hwang optimality interval `[(2 - √2)/2, (3 - √5)/2]`. -/
lemma yaoHwangLowerBound_step_le {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2)
    (b : ℕ) {c k : ℕ} (hk1 : 1 ≤ k) (hkc : k < c) :
    yaoHwangLowerBound p b c ≤
      (1 - (1 - p) ^ c) + yaoHwangLowerBound p (b + c - k) k +
        (1 - p) ^ k * yaoHwangLowerBound p b (c - k) := by
  by_cases hc2 : c = 2
  · subst hc2; obtain rfl : k = 1 := by omega
    rw [yaoHwangLowerBound_two, yaoHwangLowerBound_one, yaoHwangLowerBound_one,
      show b + 2 - 1 = b + 1 by omega, ptaExpectedCost_succ_succ]
    ring_nf; exact le_rfl
  · have hc3 : 3 ≤ c := by omega
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simpa [pow_one] using yaoHwangLowerBound_step_le_one hpL hpR b hc3
    · by_cases hk_top : k = c - 1
      · subst hk_top
        simpa [show b + c - (c - 1) = b + 1 by omega, show c - (c - 1) = 1 by omega] using
          yaoHwangLowerBound_step_le_pred hpL hpR b hc3
      · obtain ⟨_, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
        set q := 1 - p
        have hq0 : 0 ≤ q := by linarith
        have hq1 : q ≤ 1 := by linarith
        have hq2_le : q ^ 2 ≤ 1 / 2 := by linarith
        have hq4_le : q ^ 4 ≤ 1 / 4 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
        have hk2 : 2 ≤ k := by omega
        have hck2 : 2 ≤ c - k := by omega
        have hc4 : 4 ≤ c := by omega
        let H₀ : ℕ → ℕ → ℝ := fun m s ↦ ptaExpectedCost p (m + s) - 1 - q ^ s * ptaExpectedCost p m
        have hpow_add : q ^ k * q ^ (c - k) = q ^ c := by rw [← pow_add]; congr 1; omega
        have htele :
            (1 - q ^ c) + H₀ (b + c - k) k + q ^ k * H₀ b (c - k) - H₀ b c = 1 - q ^ k - q ^ c := by
          dsimp only [H₀]
          rw [show b + c - k + k = b + c by omega, show b + (c - k) = b + c - k by omega]
          calc (1 - q ^ c) + (ptaExpectedCost p (b + c) - 1 - q ^ k * ptaExpectedCost p (b + c - k))
                + q ^ k * (ptaExpectedCost p (b + c - k) - 1 - q ^ (c - k) * ptaExpectedCost p b) -
                (ptaExpectedCost p (b + c) - 1 - q ^ c * ptaExpectedCost p b)
              = 1 - q ^ k - q ^ c + (q ^ c - q ^ k * q ^ (c - k)) * ptaExpectedCost p b := by ring
            _ = 1 - q ^ k - q ^ c := by rw [hpow_add]; ring
        have h1 := yaoHwangLowerBound_ge_core hpL hpR (b + c - k) hk2
        have h2 := yaoHwangLowerBound_ge_core hpL hpR b hck2
        have hq_k : q ^ k ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 hk2
        have hq_c : q ^ c ≤ q ^ 4 := pow_le_pow_of_le_one hq0 hq1 hc4
        have hyc : yaoHwangLowerBound p b c - H₀ b c = (1 - q - q ^ 4) / 2 := by
          dsimp only [H₀]; rw [yaoHwangLowerBound_of_four_le p b hc4]; ring
        have hqkm : q ^ k * H₀ b (c - k) ≤ q ^ k * yaoHwangLowerBound p b (c - k) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 _)
        linarith

private lemma yaoHwangLowerBound_empty_step {p : ℝ}
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2)
    (b : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ptaExpectedCost p (b + k) ≤
      1 + (1 - p) ^ k * ptaExpectedCost p b + yaoHwangLowerBound p b k := by
  obtain ⟨_, h2q2, hq35, _, hquart⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [yaoHwangLowerBound_two]; linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
    · rw [yaoHwangLowerBound_three]
      have : 0 ≤ (1 - p) * (1 - 2 * (1 - p) ^ 2) := mul_nonneg (by linarith) h2q2
      linarith
    · rw [yaoHwangLowerBound_of_four_le p b hk4]; linarith

/-- Yao--Hwang inductive lower bound: for any `p` in `[(2 - √2)/2, (3 - √5)/2]` and any
nested state tree `T` at `(D, B, C)`,
`yaoHwangLowerBound p B.card C.card ≤ stateWeightedCost B C p T`. -/
theorem yaoHwangLowerBound_le_stateWeightedCost {α : Type*} [DecidableEq α] {D B C : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsNestedState D B C T)
    {p : ℝ} (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    yaoHwangLowerBound p B.card C.card ≤ stateWeightedCost B C p T := by
  obtain ⟨_, _, hq35, hq34, _⟩ := yaoHwangIntervalProps_of_mem_Icc hpL hpR
  have hq0 : 0 ≤ 1 - p := by linarith
  have hp0 : 0 ≤ p := by linarith
  induction T generalizing D B C with
  | leaf S =>
      obtain ⟨rfl, rfl, rfl⟩ := (isNestedState_leaf D B C S).mp hT
      simp
  | node Q k ih =>
      by_cases hCE : C = ∅
      · subst hCE
        obtain ⟨_, hQne, hQB, hkf, hkt⟩ := (isNestedState_node_empty D B Q k).mp hT
        have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr hQne
        have hQle : Q.card ≤ B.card := Finset.card_le_card hQB
        have hsdiff : (B \ Q).card = B.card - Q.card := Finset.card_sdiff_of_subset hQB
        by_cases hQ1 : Q.card = 1
        · simp only [hQ1, ↓reduceIte] at hkt
          rw [Finset.card_empty, yaoHwangLowerBound_zero,
            stateWeightedCost_node_empty_card_one hT hQ1 p]
          have iht := ih true hkt; have ihf := ih false hkf
          rw [Finset.card_empty, yaoHwangLowerBound_zero, hsdiff, hQ1] at iht ihf
          have h1 := mul_le_mul_of_nonneg_left iht hp0
          have h2 := mul_le_mul_of_nonneg_left ihf hq0
          have hsum : p * ptaExpectedCost p (B.card - 1) +
              (1 - p) * ptaExpectedCost p (B.card - 1) = ptaExpectedCost p (B.card - 1) := by ring
          have hd := ptaExpectedCost_diff_le_one hpL hpR (B.card - 1)
          rw [show B.card - 1 + 1 = B.card by omega] at hd
          linarith
        · have hQ2 : 2 ≤ Q.card := by omega
          simp only [hQ1, ↓reduceIte] at hkt
          rw [Finset.card_empty, yaoHwangLowerBound_zero, stateWeightedCost_node_empty hT p]
          have ihf := ih false hkf; have iht := ih true hkt
          rw [Finset.card_empty, yaoHwangLowerBound_zero, hsdiff] at ihf
          rw [hsdiff] at iht
          have hstep := yaoHwangLowerBound_empty_step hpL hpR (B.card - Q.card) hQ2
          rw [show B.card - Q.card + Q.card = B.card by omega] at hstep
          have hmul := mul_le_mul_of_nonneg_left ihf (pow_nonneg hq0 Q.card)
          linarith
      · have hCne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp hCE
        obtain ⟨_, _, hBC, _, hQne, hQC, hkt, hkf⟩ :=
          (isNestedState_node_nonempty D B C Q hCne k).mp hT
        have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr hQne
        have hQlt : Q.card < C.card := Finset.card_lt_card hQC
        have hCQ_card : (C \ Q).card = C.card - Q.card := Finset.card_sdiff_of_subset hQC.subset
        have hBCQ_card : (B ∪ (C \ Q)).card = B.card + C.card - Q.card := by
          rw [Finset.card_union_of_disjoint (hBC.mono_right Finset.sdiff_subset), hCQ_card]; omega
        have htrue_lb :
            yaoHwangLowerBound p (B.card + C.card - Q.card) Q.card ≤
              stateWeightedCost (B ∪ (C \ Q)) Q p (k true) := by
          by_cases hQ1 : Q.card = 1
          · simp only [hQ1, ↓reduceIte] at hkt
            have hdisj : Disjoint (B ∪ (C \ Q)) Q :=
              Finset.disjoint_union_left.mpr ⟨hBC.mono_right hQC.subset, disjoint_sdiff_self_left⟩
            rw [stateWeightedCost_card_one_right hdisj hQ1 p (by simpa using hkt.queriesSubset),
              ← stateWeightedCost_empty_right, hQ1, yaoHwangLowerBound_one]
            have iht := ih true hkt
            rw [Finset.card_empty, yaoHwangLowerBound_zero, hBCQ_card, hQ1] at iht
            exact mul_le_mul_of_nonneg_left iht hp0
          · simp only [hQ1, ↓reduceIte] at hkt
            have iht := ih true hkt
            rwa [hBCQ_card] at iht
        have hfalse_lb :
            yaoHwangLowerBound p B.card (C.card - Q.card) ≤
              stateWeightedCost B (C \ Q) p (k false) := by
          by_cases hCQ1 : (C \ Q).card = 1
          · simp only [hCQ1, ↓reduceIte] at hkf
            have hdisj : Disjoint B (C \ Q) := hBC.mono_right Finset.sdiff_subset
            rw [stateWeightedCost_card_one_right hdisj hCQ1 p (by simpa using hkf.queriesSubset),
              ← stateWeightedCost_empty_right, ← hCQ_card, hCQ1, yaoHwangLowerBound_one]
            have ihf := ih false hkf
            rw [Finset.card_empty, yaoHwangLowerBound_zero] at ihf
            exact mul_le_mul_of_nonneg_left ihf hp0
          · simp only [hCQ1, ↓reduceIte] at hkf
            have ihf := ih false hkf
            rwa [hCQ_card] at ihf
        rw [stateWeightedCost_node_nonempty hCne hT p]
        have hstep := yaoHwangLowerBound_step_le hpL hpR B.card hQpos hQlt
        have hmul := mul_le_mul_of_nonneg_left hfalse_lb (pow_nonneg hq0 Q.card)
        linarith

end YaoHwangLowerBound

end ProbabilityTheory
