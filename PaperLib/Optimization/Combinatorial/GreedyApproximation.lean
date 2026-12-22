/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.SubmodularGreedy
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cardinality-Constrained Greedy Submodular Maximization

This module formalizes the deterministic greedy algorithm for maximizing a monotone submodular
set function subject to a cardinality constraint and proves the classical Nemhauser–Wolsey–Fisher
$(1 - 1/e)$ approximation guarantee:

  1. **Greedy single-step selection (`Optimization.greedyCardStep`)**: given a set function
     `f : Finset E → K` into a linearly ordered subtractive structure, a ground set `U : Finset E`,
     and a current subset `S : Finset E`, `Optimization.greedyCardStep f U S` adjoins an element
     `e ∈ U \ S` maximizing `marginalReturn f e S = f (insert e S) - f S` when `U \ S` is nonempty,
     and leaves `S` unchanged otherwise.
  2. **Greedy sequence and cardinality-constrained output (`Optimization.greedyCardSeq`,
     `Optimization.greedyCardSet`)**: iterating `Optimization.greedyCardStep f U` from `∅` produces
     an increasing chain of subsets of `U` with `(Optimization.greedyCardSeq f U k).card ≤ k` and
     `(Optimization.greedyCardSet f U r).card ≤ r`.
  3. **One-step diminishing returns inequality**: for every polymatroid rank function
     `f : Finset E → K` into a linearly ordered abelian group and subsets `S ⊆ U`, `O ⊆ U` with
     `O.card ≤ r`,
     `f O ≤ f S + r • (f (Optimization.greedyCardStep f U S) - f S)`.
  4. **Nemhauser–Wolsey–Fisher $(1 - 1/e)$ approximation bound**: for any monotone submodular
     function `f : Finset E → ℝ`, any `O ⊆ U` with `O.card ≤ r`,
     `(1 - Real.exp (-1)) * (f O - f ∅) ≤ f (Optimization.greedyCardSet f U r) - f ∅`,
     and when `f` is a polymatroid rank function (`f ∅ = 0`),
     `(1 - Real.exp (-1)) * f O ≤ f (Optimization.greedyCardSet f U r)`.
  5. **Non-modular coverage witness on `Fin 3`**: an explicit strictly submodular polymatroid
     coverage function on `Finset (Fin 3)` demonstrating that `Optimization.greedyCardSet` attains
     the exact optimum under cardinality budget `2`.

## Main declarations

* `Optimization.greedyCardStep`, `Optimization.greedyCardStep_def`,
  `Optimization.greedyCardStep_of_subset`, `Optimization.subset_greedyCardStep`,
  `Optimization.greedyCardStep_subset`, `Optimization.card_greedyCardStep_eq_of_sdiff_nonempty`,
  `Optimization.card_greedyCardStep_le`, `Optimization.le_marginalReturn_greedyCardStep`,
  `Monotone.le_greedyCardStep`: single-step greedy selection and its cardinality, subset, and
  marginal-optimality properties.
* `Optimization.greedyCardSeq`, `Optimization.greedyCardSet`, `Optimization.greedyCardSeq_subset`,
  `Optimization.greedyCardSeq_mono`, `Optimization.card_greedyCardSeq_le`,
  `Optimization.greedyCardSet_subset`, `Optimization.greedyCardSet_mono`,
  `Optimization.card_greedyCardSet_le`: iterated greedy selection sequence and
  cardinality-constrained output.
* `TauCeti.IsSubmodular.sub_union_le_sum_marginalReturn`,
  `IsPolymatroidFn.le_add_nsmul_sub_greedyCardStep`,
  `IsPolymatroidFn.le_add_mul_sub_greedyCardStep`: submodular union increment bound and one-step
  diminishing returns inequality.
* `Optimization.one_sub_inv_pow_le_exp_neg_one`,
  `Optimization.le_greedyCardSet_of_monotone_submodular`,
  `IsPolymatroidFn.le_greedyCardSet_of_card_le`, `IsPolymatroidFn.mul_le_greedyCardSet_of_card_le`:
  the Nemhauser–Wolsey–Fisher $(1 - 1/e)$ approximation theorem.
* `Optimization.covFnFinThree`, `Optimization.isPolymatroidFn_covFnFinThree`,
  `Optimization.not_modular_covFnFinThree`, `Optimization.covFnFinThree_greedyCardSet_two`,
  `Optimization.exists_isPolymatroidFn_greedyCardSet_eq_opt`: concrete strictly submodular
  polymatroid witness on `Fin 3`.
-/

public section

/-! ### Single-step greedy selection and iterated greedy sets -/

section GreedyStep
variable {E K : Type*} [DecidableEq E] [Sub K] [LinearOrder K]

namespace Optimization

/-- One step of the cardinality-constrained greedy algorithm for a set function `f : Finset E → K`
over a ground set `U : Finset E` from current subset `S : Finset E`: if `U \ S` is nonempty,
insert an element `e ∈ U \ S` maximizing `marginalReturn f e S`; otherwise return `S`. -/
@[expose] noncomputable def greedyCardStep (f : Finset E → K) (U S : Finset E) : Finset E :=
  if h : (U \ S).Nonempty then
    insert (Classical.choose (Finset.exists_max_image (U \ S) (fun e ↦ marginalReturn f e S) h)) S
  else
    S

/-- Definitional formula for `greedyCardStep`. -/
theorem greedyCardStep_def (f : Finset E → K) (U S : Finset E) :
    greedyCardStep f U S =
      if h : (U \ S).Nonempty then
        insert (Classical.choose
          (Finset.exists_max_image (U \ S) (fun e ↦ marginalReturn f e S) h)) S
      else S := rfl

/-- When `U ⊆ S`, `U \ S` is empty and `greedyCardStep f U S` returns `S`. -/
@[simp] theorem greedyCardStep_of_subset (f : Finset E → K) {U S : Finset E} (hUS : U ⊆ S) :
    greedyCardStep f U S = S := by
  rw [greedyCardStep_def]
  split_ifs with h
  · exact False.elim ((Finset.not_nonempty_iff_eq_empty.mpr
      (Finset.sdiff_eq_empty_iff_subset.mpr hUS)) h)
  · rfl

/-- A single greedy step with empty ground set leaves `S` unchanged. -/
theorem greedyCardStep_empty_left (f : Finset E → K) (S : Finset E) :
    greedyCardStep f ∅ S = S :=
  greedyCardStep_of_subset f (Finset.empty_subset S)

/-- A single greedy step at `S = U` leaves `U` unchanged. -/
theorem greedyCardStep_self (f : Finset E → K) (U : Finset E) :
    greedyCardStep f U U = U :=
  greedyCardStep_of_subset f Finset.Subset.rfl

/-- Every greedy step contains the current subset `S`. -/
theorem subset_greedyCardStep (f : Finset E → K) (U S : Finset E) :
    S ⊆ greedyCardStep f U S := by
  rw [greedyCardStep_def]
  split_ifs with h
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- If `S ⊆ U`, then `greedyCardStep f U S` remains a subset of `U`. -/
theorem greedyCardStep_subset (f : Finset E → K) {U S : Finset E} (hSU : S ⊆ U) :
    greedyCardStep f U S ⊆ U := by
  rw [greedyCardStep_def]
  split_ifs with h
  · have he := (Classical.choose_spec
      (Finset.exists_max_image (U \ S) (fun e ↦ marginalReturn f e S) h)).1
    exact Finset.insert_subset (Finset.mem_sdiff.mp he).1 hSU
  · exact hSU

/-- When `U \ S` is nonempty, `greedyCardStep f U S` increases cardinality by exactly `1`. -/
theorem card_greedyCardStep_eq_of_sdiff_nonempty (f : Finset E → K) {U S : Finset E}
    (h : (U \ S).Nonempty) :
    (greedyCardStep f U S).card = S.card + 1 := by
  rw [greedyCardStep_def]
  split_ifs
  have he := (Classical.choose_spec
    (Finset.exists_max_image (U \ S) (fun e ↦ marginalReturn f e S) h)).1
  exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2

/-- A single greedy step increases cardinality by at most `1`. -/
theorem card_greedyCardStep_le (f : Finset E → K) (U S : Finset E) :
    (greedyCardStep f U S).card ≤ S.card + 1 := by
  by_cases h : (U \ S).Nonempty
  · exact (card_greedyCardStep_eq_of_sdiff_nonempty f h).le
  · rw [greedyCardStep_def]
    split_ifs
    exact Nat.le_succ S.card

/-- **Marginal optimality of `greedyCardStep`**: every candidate element `e ∈ U \ S` has marginal
return at most `f (greedyCardStep f U S) - f S`. -/
theorem le_marginalReturn_greedyCardStep (f : Finset E → K) (U S : Finset E) {e : E}
    (he : e ∈ U \ S) :
    marginalReturn f e S ≤ f (greedyCardStep f U S) - f S := by
  have hne : (U \ S).Nonempty := ⟨e, he⟩
  rw [greedyCardStep_def]
  split_ifs
  exact (Classical.choose_spec
    (Finset.exists_max_image (U \ S) (fun x ↦ marginalReturn f x S) hne)).2 e he

end Optimization

/-- For a monotone set function `f`, a greedy step never decreases `f`. -/
theorem Monotone.le_greedyCardStep {f : Finset E → K} (hf : Monotone f) (U S : Finset E) :
    f S ≤ f (Optimization.greedyCardStep f U S) :=
  hf (Optimization.subset_greedyCardStep f U S)

namespace Optimization

/-- The sequence of subsets generated by iterating `greedyCardStep f U` starting from `∅`. -/
@[expose] noncomputable def greedyCardSeq (f : Finset E → K) (U : Finset E) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => greedyCardStep f U (greedyCardSeq f U k)

/-- At step `0`, `greedyCardSeq` starts at the empty set. -/
@[simp, grind =] theorem greedyCardSeq_zero (f : Finset E → K) (U : Finset E) :
    greedyCardSeq f U 0 = ∅ := rfl

/-- Step `k + 1` of `greedyCardSeq` applies `greedyCardStep` to step `k`. -/
@[simp, grind =] theorem greedyCardSeq_succ (f : Finset E → K) (U : Finset E) (k : ℕ) :
    greedyCardSeq f U (k + 1) = greedyCardStep f U (greedyCardSeq f U k) := rfl

/-- Every iterate `greedyCardSeq f U k` is a subset of the ground set `U`. -/
theorem greedyCardSeq_subset (f : Finset E → K) (U : Finset E) (k : ℕ) :
    greedyCardSeq f U k ⊆ U := by
  induction k with
  | zero => exact Finset.empty_subset U
  | succ k ih => exact greedyCardStep_subset f ih

/-- Each step of `greedyCardSeq` is a superset of the preceding step. -/
theorem greedyCardSeq_step_subset (f : Finset E → K) (U : Finset E) (k : ℕ) :
    greedyCardSeq f U k ⊆ greedyCardSeq f U (k + 1) :=
  subset_greedyCardStep f U (greedyCardSeq f U k)

/-- `greedyCardSeq f U` is monotone with respect to the iteration index. -/
theorem greedyCardSeq_mono (f : Finset E → K) (U : Finset E) :
    Monotone (greedyCardSeq f U) :=
  monotone_nat_of_le_succ (greedyCardSeq_step_subset f U)

/-- After `k` greedy steps, `(greedyCardSeq f U k).card ≤ k`. -/
theorem card_greedyCardSeq_le (f : Finset E → K) (U : Finset E) (k : ℕ) :
    (greedyCardSeq f U k).card ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => exact (card_greedyCardStep_le f U _).trans (Nat.add_le_add_right ih 1)

/-- The cardinality-constrained greedy solution of budget `r` over ground set `U`, defined as the
`r`-th iterate `greedyCardSeq f U r`. -/
@[expose] noncomputable def greedyCardSet (f : Finset E → K) (U : Finset E) (r : ℕ) : Finset E :=
  greedyCardSeq f U r

/-- Definitional equality for `greedyCardSet`. -/
theorem greedyCardSet_def (f : Finset E → K) (U : Finset E) (r : ℕ) :
    greedyCardSet f U r = greedyCardSeq f U r := rfl

/-- For budget `0`, `greedyCardSet` returns the empty set. -/
@[simp, grind =] theorem greedyCardSet_zero (f : Finset E → K) (U : Finset E) :
    greedyCardSet f U 0 = ∅ := rfl

/-- Increasing the cardinality budget from `r` to `r + 1` applies one additional greedy step. -/
@[simp, grind =] theorem greedyCardSet_succ (f : Finset E → K) (U : Finset E) (r : ℕ) :
    greedyCardSet f U (r + 1) = greedyCardStep f U (greedyCardSet f U r) := rfl

/-- `greedyCardSet f U r` is always a subset of the ground set `U`. -/
theorem greedyCardSet_subset (f : Finset E → K) (U : Finset E) (r : ℕ) :
    greedyCardSet f U r ⊆ U :=
  greedyCardSeq_subset f U r

/-- `greedyCardSet f U` is monotone in the cardinality budget `r`. -/
theorem greedyCardSet_mono (f : Finset E → K) (U : Finset E) :
    Monotone (greedyCardSet f U) :=
  greedyCardSeq_mono f U

/-- `greedyCardSet f U r` has cardinality at most `r`. -/
theorem card_greedyCardSet_le (f : Finset E → K) (U : Finset E) (r : ℕ) :
    (greedyCardSet f U r).card ≤ r :=
  card_greedyCardSeq_le f U r

end Optimization

end GreedyStep

section SubmodularGreedyBridge

/-- Over `ℝ`, `Optimization.greedyCardSeq f U k` coincides identically with
`Optimization.Combinatorial.greedySubmodularSet f U k`. -/
theorem Optimization.greedyCardSeq_eq_greedySubmodularSet {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) (k : ℕ) :
    Optimization.greedyCardSeq f U k = Optimization.Combinatorial.greedySubmodularSet f U k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Optimization.greedyCardSeq_succ, Optimization.Combinatorial.greedySubmodularSet_succ, ih]
    rfl

/-- Over `ℝ`, `Optimization.greedyCardSet f U r` coincides identically with
`Optimization.Combinatorial.greedySubmodularSet f U r`. -/
theorem Optimization.greedyCardSet_eq_greedySubmodularSet {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) (r : ℕ) :
    Optimization.greedyCardSet f U r = Optimization.Combinatorial.greedySubmodularSet f U r :=
  Optimization.greedyCardSeq_eq_greedySubmodularSet f U r

end SubmodularGreedyBridge

/-! ### One-step diminishing returns bound -/

section OneStepBound
variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma submodular_sub_union_le_sum_marginalReturn {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (S D : Finset E) :
    f (S ∪ D) - f S ≤ ∑ e ∈ D, marginalReturn f e S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' heD ih =>
    rw [Finset.sum_insert heD, Finset.union_insert]
    have hm : marginalReturn f e (S ∪ D') ≤ marginalReturn f e S := by
      by_cases heS : e ∈ S
      · rw [marginalReturn_of_mem f (Finset.mem_union_left D' heS), marginalReturn_of_mem f heS]
      · have heSD : e ∉ S ∪ D' := by simp [heS, heD]
        exact hf.marginalReturn_le_of_subset Finset.subset_union_left heSD
    calc
      f (insert e (S ∪ D')) - f S
          = marginalReturn f e (S ∪ D') + (f (S ∪ D') - f S) := by
            rw [marginalReturn_def, sub_add_sub_cancel]
      _ ≤ marginalReturn f e S + ∑ x ∈ D', marginalReturn f x S := add_le_add hm ih

/-- For any submodular function `f : Finset E → K` into a linearly ordered abelian group and any
finite subsets `S, O : Finset E`, the increment `f (S ∪ O) - f S` is bounded above by the sum of
the marginal returns of elements in `O \ S` at `S`. -/
theorem TauCeti.IsSubmodular.sub_union_le_sum_marginalReturn {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (S O : Finset E) :
    f (S ∪ O) - f S ≤ ∑ e ∈ O \ S, marginalReturn f e S := by
  simpa only [Finset.union_sdiff_self_eq_union] using
    submodular_sub_union_le_sum_marginalReturn hf S (O \ S)

/-- **One-step greedy diminishing returns bound** (ordered abelian group version): for a
polymatroid rank function `f : Finset E → K`, `O ⊆ U`, and `O.card ≤ r`,
`f O ≤ f S + r • (f (Optimization.greedyCardStep f U S) - f S)`. -/
theorem IsPolymatroidFn.le_add_nsmul_sub_greedyCardStep {f : Finset E → K}
    (hf : IsPolymatroidFn f) {U O : Finset E} (hOU : O ⊆ U) (S : Finset E) {r : ℕ}
    (hOr : O.card ≤ r) :
    f O ≤ f S + r • (f (Optimization.greedyCardStep f U S) - f S) := by
  have hstep_nonneg : 0 ≤ f (Optimization.greedyCardStep f U S) - f S :=
    sub_nonneg.mpr (hf.monotone.le_greedyCardStep U S)
  have hsum : ∑ e ∈ O \ S, marginalReturn f e S ≤
      (O \ S).card • (f (Optimization.greedyCardStep f U S) - f S) := by
    calc
      ∑ e ∈ O \ S, marginalReturn f e S
          ≤ ∑ _e ∈ O \ S, (f (Optimization.greedyCardStep f U S) - f S) :=
            Finset.sum_le_sum fun e he ↦ Optimization.le_marginalReturn_greedyCardStep f U S
              (Finset.sdiff_subset_sdiff hOU Finset.Subset.rfl he)
      _ = (O \ S).card • (f (Optimization.greedyCardStep f U S) - f S) := by
            rw [Finset.sum_const]
  have hcard : (O \ S).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hOr
  calc
    f O ≤ f (S ∪ O) := hf.monotone Finset.subset_union_right
    _ = f S + (f (S ∪ O) - f S) := (add_sub_cancel _ _).symm
    _ ≤ f S + ∑ e ∈ O \ S, marginalReturn f e S :=
          add_le_add le_rfl (hf.submodular.sub_union_le_sum_marginalReturn S O)
    _ ≤ f S + (O \ S).card • (f (Optimization.greedyCardStep f U S) - f S) :=
          add_le_add le_rfl hsum
    _ ≤ f S + r • (f (Optimization.greedyCardStep f U S) - f S) :=
          add_le_add le_rfl (nsmul_le_nsmul_left hstep_nonneg hcard)

/-- **One-step greedy diminishing returns bound** over `ℝ`: for a real-valued polymatroid rank
function `f : Finset E → ℝ`, `O ⊆ U`, and `O.card ≤ r`,
`f O ≤ f S + (r : ℝ) * (f (Optimization.greedyCardStep f U S) - f S)`. -/
theorem IsPolymatroidFn.le_add_mul_sub_greedyCardStep {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {U O : Finset E} (hOU : O ⊆ U) (S : Finset E) {r : ℕ} (hOr : O.card ≤ r) :
    f O ≤ f S + (r : ℝ) * (f (Optimization.greedyCardStep f U S) - f S) := by
  simpa only [nsmul_eq_mul] using hf.le_add_nsmul_sub_greedyCardStep hOU S hOr

end OneStepBound

/-! ### Nemhauser–Wolsey–Fisher `(1 - 1/e)` greedy approximation theorem -/

section GreedyApproxReal
variable {E : Type*} [DecidableEq E]

namespace Optimization

/-- Elementary exponential bound `(1 - 1 / r) ^ r ≤ exp (-1)` for every positive natural number
`r ≥ 1`. -/
theorem one_sub_inv_pow_le_exp_neg_one {r : ℕ} (hr : 1 ≤ r) :
    (1 - 1 / (r : ℝ)) ^ r ≤ Real.exp (-1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hbase_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr_ge)
  have hexp1 : 1 - 1 / (r : ℝ) ≤ Real.exp (-(1 / (r : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (r : ℝ)))
    linarith
  calc
    (1 - 1 / (r : ℝ)) ^ r ≤ (Real.exp (-(1 / (r : ℝ)))) ^ r :=
      pow_le_pow_left₀ hbase_nonneg hexp1 r
    _ = Real.exp ((r : ℝ) * -(1 / (r : ℝ))) := (Real.exp_natCast_mul r _).symm
    _ = Real.exp (-1) := by
      congr 1
      field_simp [hr_pos.ne']

end Optimization

/-- Single-step optimality-gap contraction for `Optimization.greedyCardSeq` under a real-valued
polymatroid rank function `f : Finset E → ℝ`. -/
theorem IsPolymatroidFn.sub_greedyCardSeq_succ_le {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {U O : Finset E} (hOU : O ⊆ U) {r : ℕ} (hr : 1 ≤ r) (hOr : O.card ≤ r) (k : ℕ) :
    f O - f (Optimization.greedyCardSeq f U (k + 1)) ≤
      (1 - 1 / (r : ℝ)) * (f O - f (Optimization.greedyCardSeq f U k)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hstep := hf.le_add_mul_sub_greedyCardStep hOU (Optimization.greedyCardSeq f U k) hOr
  rw [← Optimization.greedyCardSeq_succ] at hstep
  have hdiv : (f O - f (Optimization.greedyCardSeq f U k)) / (r : ℝ) ≤
      f (Optimization.greedyCardSeq f U (k + 1)) - f (Optimization.greedyCardSeq f U k) := by
    rw [div_le_iff₀ hr_pos]
    linarith
  calc
    f O - f (Optimization.greedyCardSeq f U (k + 1))
        = (f O - f (Optimization.greedyCardSeq f U k)) -
            (f (Optimization.greedyCardSeq f U (k + 1)) -
              f (Optimization.greedyCardSeq f U k)) := by ring
    _ ≤ (f O - f (Optimization.greedyCardSeq f U k)) -
          (f O - f (Optimization.greedyCardSeq f U k)) / (r : ℝ) := sub_le_sub_left hdiv _
    _ = (1 - 1 / (r : ℝ)) * (f O - f (Optimization.greedyCardSeq f U k)) := by ring

/-- Geometric decay of the optimality gap `f O - f (Optimization.greedyCardSeq f U k)` after `k`
greedy steps. -/
theorem IsPolymatroidFn.sub_greedyCardSeq_le_pow {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {U O : Finset E} (hOU : O ⊆ U) {r : ℕ} (hr : 1 ≤ r) (hOr : O.card ≤ r) (k : ℕ) :
    f O - f (Optimization.greedyCardSeq f U k) ≤ (1 - 1 / (r : ℝ)) ^ k * (f O - f ∅) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hfactor_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr_ge)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      f O - f (Optimization.greedyCardSeq f U (k + 1))
          ≤ (1 - 1 / (r : ℝ)) * (f O - f (Optimization.greedyCardSeq f U k)) :=
            hf.sub_greedyCardSeq_succ_le hOU hr hOr k
      _ ≤ (1 - 1 / (r : ℝ)) * ((1 - 1 / (r : ℝ)) ^ k * (f O - f ∅)) :=
            mul_le_mul_of_nonneg_left ih hfactor_nonneg
      _ = (1 - 1 / (r : ℝ)) ^ (k + 1) * (f O - f ∅) := by ring

/-- **Nemhauser–Wolsey–Fisher $(1 - 1/e)$ Greedy Approximation Theorem** (shifted form for any
polymatroid rank function `f : Finset E → ℝ`): for every `O ⊆ U` with `O.card ≤ r`, the greedy
solution `Optimization.greedyCardSet f U r` satisfies
`(1 - Real.exp (-1)) * (f O - f ∅) ≤ f (Optimization.greedyCardSet f U r) - f ∅`. -/
theorem IsPolymatroidFn.le_greedyCardSet_of_card_le {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {U O : Finset E} (hOU : O ⊆ U) {r : ℕ} (hOr : O.card ≤ r) :
    (1 - Real.exp (-1)) * (f O - f ∅) ≤ f (Optimization.greedyCardSet f U r) - f ∅ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hO : O = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hOr)
    subst hO
    simp
  · have hgap_nonneg : 0 ≤ f O - f ∅ := sub_nonneg.mpr (hf.monotone (Finset.empty_subset O))
    have hpow := hf.sub_greedyCardSeq_le_pow hOU hr hOr r
    have hexp : (1 - 1 / (r : ℝ)) ^ r * (f O - f ∅) ≤ Real.exp (-1) * (f O - f ∅) :=
      mul_le_mul_of_nonneg_right (Optimization.one_sub_inv_pow_le_exp_neg_one hr) hgap_nonneg
    rw [← Optimization.greedyCardSet_def] at hpow
    linarith

/-- **Nemhauser–Wolsey–Fisher $(1 - 1/e)$ Greedy Approximation Theorem** (normalized form): for
every polymatroid rank function `f : Finset E → ℝ` and every `O ⊆ U` with `O.card ≤ r`,
`(1 - Real.exp (-1)) * f O ≤ f (Optimization.greedyCardSet f U r)`. -/
theorem IsPolymatroidFn.mul_le_greedyCardSet_of_card_le {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {U O : Finset E} (hOU : O ⊆ U) {r : ℕ} (hOr : O.card ≤ r) :
    (1 - Real.exp (-1)) * f O ≤ f (Optimization.greedyCardSet f U r) := by
  have h := hf.le_greedyCardSet_of_card_le hOU hOr
  rwa [hf.map_empty, sub_zero, sub_zero] at h

namespace Optimization

private lemma greedyCardStep_sub_const (f : Finset E → ℝ) (c : ℝ) (U S : Finset E) :
    greedyCardStep (fun T ↦ f T - c) U S = greedyCardStep f U S := by
  have hfun : (fun e ↦ marginalReturn (fun T ↦ f T - c) e S) =
      (fun e ↦ marginalReturn f e S) :=
    funext fun _ ↦ sub_sub_sub_cancel_right _ _ _
  exact congrArg (fun m ↦ if h : (U \ S).Nonempty then
    insert (Classical.choose (Finset.exists_max_image (U \ S) m h)) S else S) hfun

private lemma greedyCardSeq_sub_const (f : Finset E → ℝ) (c : ℝ) (U : Finset E) (k : ℕ) :
    greedyCardSeq (fun T ↦ f T - c) U k = greedyCardSeq f U k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [greedyCardSeq_succ, ih, greedyCardStep_sub_const]

/-- **Nemhauser–Wolsey–Fisher $(1 - 1/e)$ Greedy Approximation Theorem** for arbitrary monotone
submodular functions `f : Finset E → ℝ` (without assuming `f ∅ = 0`). -/
theorem le_greedyCardSet_of_monotone_submodular {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) {U O : Finset E} (hOU : O ⊆ U) {r : ℕ} (hOr : O.card ≤ r) :
    (1 - Real.exp (-1)) * (f O - f ∅) ≤ f (greedyCardSet f U r) - f ∅ := by
  let g : Finset E → ℝ := fun T ↦ f T - f ∅
  have hg : IsPolymatroidFn g :=
    ⟨sub_self (f ∅), fun _ _ hST ↦ sub_le_sub_right (hf_mono hST) (f ∅),
      (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
        have h := hf_sub.apply A B
        dsimp [g]
        linarith⟩
  have h := hg.le_greedyCardSet_of_card_le hOU hOr
  have hset : greedyCardSet g U r = greedyCardSet f U r := greedyCardSeq_sub_const f (f ∅) U r
  simpa only [g, sub_self, sub_zero, hset] using h

end Optimization

end GreedyApproxReal

/-! ### Concrete strictly submodular polymatroid witness on `Fin 3` -/

section Witness

namespace Optimization

/-- Three-set cover family on `Fin 4`: `A₀ = {0, 1, 2}`, `A₁ = {0, 3}`, `A₂ = {1, 2, 3}`. -/
@[expose] def coverSetsFinThree : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {0, 3}
  | 2 => {1, 2, 3}

/-- Real-valued coverage function `S ↦ (S.biUnion coverSetsFinThree).card` on `Finset (Fin 3)`. -/
@[expose] def covFnFinThree (S : Finset (Fin 3)) : ℝ :=
  ((S.biUnion coverSetsFinThree).card : ℝ)

/-- Pointwise evaluation formula for `covFnFinThree`. -/
@[simp, grind =] theorem covFnFinThree_apply (S : Finset (Fin 3)) :
    covFnFinThree S = ((S.biUnion coverSetsFinThree).card : ℝ) := rfl

/-- `covFnFinThree` is a polymatroid rank function on `Finset (Fin 3)`. -/
theorem isPolymatroidFn_covFnFinThree : IsPolymatroidFn covFnFinThree := by
  refine ⟨by simp,
    fun S T hST ↦ Nat.cast_le.mpr
      (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left coverSetsFinThree hST)),
    (TauCeti.isSubmodular_def _).mpr fun S T ↦ ?_⟩
  have h1 : (S ∪ T).biUnion coverSetsFinThree =
      S.biUnion coverSetsFinThree ∪ T.biUnion coverSetsFinThree :=
    Finset.union_biUnion
  have h2 : (S ∩ T).biUnion coverSetsFinThree ⊆
      S.biUnion coverSetsFinThree ∩ T.biUnion coverSetsFinThree := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
    obtain ⟨haS, haT⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, haS, hxa⟩, Finset.mem_biUnion.mpr ⟨a, haT, hxa⟩⟩
  have hcard :
      ((S ∪ T).biUnion coverSetsFinThree).card + ((S ∩ T).biUnion coverSetsFinThree).card ≤
        (S.biUnion coverSetsFinThree).card + (T.biUnion coverSetsFinThree).card := by
    rw [h1, ← Finset.card_union_add_card_inter
      (S.biUnion coverSetsFinThree) (T.biUnion coverSetsFinThree)]
    exact Nat.add_le_add_left (Finset.card_le_card h2) _
  simp only [covFnFinThree_apply]
  exact_mod_cast hcard

/-- `covFnFinThree` is strictly submodular (not modular):
`f {0, 2} + f ∅ = 4 < 6 = f {0} + f {2}`. -/
theorem not_modular_covFnFinThree :
    covFnFinThree ({0, 2} : Finset (Fin 3)) + covFnFinThree ∅ <
      covFnFinThree {0} + covFnFinThree {2} := by
  have hcard :
      (({0, 2} : Finset (Fin 3)).biUnion coverSetsFinThree).card +
        ((∅ : Finset (Fin 3)).biUnion coverSetsFinThree).card <
      (({0} : Finset (Fin 3)).biUnion coverSetsFinThree).card +
        (({2} : Finset (Fin 3)).biUnion coverSetsFinThree).card := by decide
  simp only [covFnFinThree_apply]
  exact_mod_cast hcard

private lemma covFnFinThree_insert_zero_eq_four {e : Fin 3}
    (he : e ∈ Finset.univ \ ({0} : Finset (Fin 3))) :
    covFnFinThree (insert e {0}) = 4 := by
  simp only [covFnFinThree_apply]
  fin_cases e
  · exfalso; revert he; decide
  · have h : ((insert 1 ({0} : Finset (Fin 3))).biUnion coverSetsFinThree).card = 4 := by decide
    exact_mod_cast h
  · have h : ((insert 2 ({0} : Finset (Fin 3))).biUnion coverSetsFinThree).card = 4 := by decide
    exact_mod_cast h

private lemma covFnFinThree_insert_two_eq_four {e : Fin 3}
    (he : e ∈ Finset.univ \ ({2} : Finset (Fin 3))) :
    covFnFinThree (insert e {2}) = 4 := by
  simp only [covFnFinThree_apply]
  fin_cases e
  · have h : ((insert 0 ({2} : Finset (Fin 3))).biUnion coverSetsFinThree).card = 4 := by decide
    exact_mod_cast h
  · have h : ((insert 1 ({2} : Finset (Fin 3))).biUnion coverSetsFinThree).card = 4 := by decide
    exact_mod_cast h
  · exfalso; revert he; decide

/-- On `covFnFinThree` with budget `r = 2`, the greedy algorithm attains the exact maximum `4`. -/
theorem covFnFinThree_greedyCardSet_two :
    covFnFinThree (greedyCardSet covFnFinThree Finset.univ 2) = 4 := by
  have h1_mem : greedyCardSeq covFnFinThree Finset.univ 1 ∈
      ({({0} : Finset (Fin 3)), {2}} : Finset (Finset (Fin 3))) := by
    rw [greedyCardSeq_succ, greedyCardSeq_zero, greedyCardStep_def]
    split_ifs with hne
    swap
    · exact False.elim (hne (by decide))
    have h0 := (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ (∅ : Finset (Fin 3)))
        (fun x ↦ marginalReturn covFnFinThree x ∅) hne)).2 0 (by decide)
    generalize Classical.choose
      (Finset.exists_max_image (Finset.univ \ (∅ : Finset (Fin 3)))
        (fun x ↦ marginalReturn covFnFinThree x ∅) hne) = e at h0 ⊢
    fin_cases e
    · simp
    · exfalso
      have hc1 : ((insert 1 (∅ : Finset (Fin 3))).biUnion coverSetsFinThree).card = 2 := by decide
      have hc0 : ((insert 0 (∅ : Finset (Fin 3))).biUnion coverSetsFinThree).card = 3 := by decide
      have hlt : marginalReturn covFnFinThree 1 ∅ < marginalReturn covFnFinThree 0 ∅ := by
        simp only [marginalReturn_def, covFnFinThree_apply]
        have hr1 : (((insert 1 (∅ : Finset (Fin 3))).biUnion coverSetsFinThree).card : ℝ) = 2 := by
          exact_mod_cast hc1
        have hr0 : (((insert 0 (∅ : Finset (Fin 3))).biUnion coverSetsFinThree).card : ℝ) = 3 := by
          exact_mod_cast hc0
        linarith
      exact not_lt_of_ge h0 hlt
    · simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem
  rw [greedyCardSet_def, greedyCardSeq_succ]
  rcases h1_mem with h1 | h1 <;> rw [h1, greedyCardStep_def]
  · split_ifs with hne
    swap
    · exact False.elim (hne (by decide))
    exact covFnFinThree_insert_zero_eq_four (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ ({0} : Finset (Fin 3)))
        (fun x ↦ marginalReturn covFnFinThree x {0}) hne)).1
  · split_ifs with hne
    swap
    · exact False.elim (hne (by decide))
    exact covFnFinThree_insert_two_eq_four (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ ({2} : Finset (Fin 3)))
        (fun x ↦ marginalReturn covFnFinThree x {2}) hne)).1

/-- Non-vacuity and sharpness witness: there exist a real-valued polymatroid rank function `f` on
`Fin 3` and a `2`-element subset `O` with `f O > 0` such that `greedyCardSet f Finset.univ 2`
attains the optimal value `f O`. -/
theorem exists_isPolymatroidFn_greedyCardSet_eq_opt :
    ∃ (f : Finset (Fin 3) → ℝ) (O : Finset (Fin 3)),
      IsPolymatroidFn f ∧ O.card ≤ 2 ∧ f (greedyCardSet f Finset.univ 2) = f O ∧ 0 < f O := by
  refine ⟨covFnFinThree, {0, 2}, isPolymatroidFn_covFnFinThree, by decide, ?_, ?_⟩
  · rw [covFnFinThree_greedyCardSet_two]
    simp only [covFnFinThree_apply]
    have h : (({0, 2} : Finset (Fin 3)).biUnion coverSetsFinThree).card = 4 := by decide
    exact_mod_cast h.symm
  · simp only [covFnFinThree_apply]
    have h : (0 : ℕ) < (({0, 2} : Finset (Fin 3)).biUnion coverSetsFinThree).card := by decide
    exact_mod_cast h

end Optimization

end Witness

end
