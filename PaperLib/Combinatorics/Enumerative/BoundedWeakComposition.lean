module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Capacity-Bounded Weak Compositions and Reciprocal-Factorial Weight Sums

This module develops finite sets of capacity-bounded weak compositions indexed by an arbitrary
finite type `ι`, together with their reciprocal-factorial Poisson weight sums and binomial
domination bounds.

- **Capacity-bounded weak compositions (`boundedWeakCompositions`)**: For a capacity profile
  `a : ι → ℕ` and target total `r : ℕ`, `boundedWeakCompositions a r` is the finite set of
  functions `x : ι → ℕ` satisfying `∀ j, x j ≤ a j` and `∑ j, x j = r`, defined without requiring
  a `DecidableEq ι` instance. We establish membership, boundary evaluations (`r = 0`,
  `r = ∑ j, a j`, and `∑ j, a j < r`), exact nonemptiness (`r ≤ ∑ j, a j`), monotonicity in `a`,
  reindexing invariance along `e : ι ≃ κ`, the all-ones binomial count `(Fintype.card ι).choose r`,
  and the reverse balls-in-boxes binomial upper bound
  `#(boundedWeakCompositions a r) ≤ (∑ j, a j).choose r`.
- **Reciprocal-factorial weight sums (`boundedCompositionWeightSum`)**: The real sum
  `∑ x ∈ boundedWeakCompositions a r, ∏ j, ((x j).factorial : ℝ)⁻¹` satisfies nonnegativity,
  exact positivity iff `r ≤ ∑ j, a j`, monotonicity in `a`, reindexing invariance, exact evaluation
  at `r = 0`, `r = ∑ j, a j`, and `a = fun _ ↦ 1`, and the chain of upper bounds
  `boundedCompositionWeightSum a r ≤ #(boundedWeakCompositions a r) ≤ (∑ j, a j).choose r`.
- **Concrete witnesses (`exists_boundedWeakComposition_witness_fin_two`)**: Over the nontrivial
  type `Fin 2`, the capacity profile `![2, 0]` witnesses active and rejected memberships, strict
  inequality in the binomial cardinality bound at `r = 1`, strict inequality in the
  reciprocal-factorial weight bound at `r = 2`, and emptiness above total capacity at `r = 3`.

## Main declarations

- `Combinatorics.boundedWeakCompositions`, `Combinatorics.boundedWeakCompositions_def`,
  `Combinatorics.mem_boundedWeakCompositions_iff`, `Combinatorics.boundedWeakCompositions_zero`,
  `Combinatorics.boundedWeakCompositions_eq_empty_of_sum_lt`,
  `Combinatorics.boundedWeakCompositions_sum`,
  `Combinatorics.boundedWeakCompositions_nonempty_iff`,
  `Combinatorics.boundedWeakCompositions_mono`,
  `Combinatorics.card_boundedWeakCompositions_mono`,
  `Combinatorics.sum_boundedWeakCompositions_equiv`,
  `Combinatorics.card_boundedWeakCompositions_equiv`,
  `Combinatorics.card_boundedWeakCompositions_const_one`,
  `Combinatorics.card_boundedWeakCompositions_le_choose`.
- `Combinatorics.boundedCompositionWeightSum`, `Combinatorics.boundedCompositionWeightSum_def`,
  `Combinatorics.boundedCompositionWeightSum_nonneg`,
  `Combinatorics.boundedCompositionWeightSum_zero`,
  `Combinatorics.boundedCompositionWeightSum_eq_zero_of_sum_lt`,
  `Combinatorics.boundedCompositionWeightSum_sum`,
  `Combinatorics.boundedCompositionWeightSum_mono`,
  `Combinatorics.boundedCompositionWeightSum_pos_iff`,
  `Combinatorics.boundedCompositionWeightSum_equiv`,
  `Combinatorics.boundedCompositionWeightSum_const_one`,
  `Combinatorics.boundedCompositionWeightSum_le_card`,
  `Combinatorics.boundedCompositionWeightSum_le_choose`.
- `Combinatorics.exists_boundedWeakComposition_witness_fin_two`.
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Capacity-bounded weak compositions -/

section BoundedWeakCompositions

variable {ι : Type*} [Fintype ι]

/-- The finite set of weak compositions `x : ι → ℕ` summing to `r` and bounded coordinatewise by
the capacity profile `a : ι → ℕ`. -/
noncomputable def boundedWeakCompositions (a : ι → ℕ) (r : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun j ↦ Finset.range (a j + 1)).filter fun x ↦ ∑ j, x j = r

/-- Explicit `Fintype.piFinset`-filter formula for `Combinatorics.boundedWeakCompositions`. -/
theorem boundedWeakCompositions_def [DecidableEq ι] (a : ι → ℕ) (r : ℕ) :
    boundedWeakCompositions a r =
      (Fintype.piFinset fun j ↦ Finset.range (a j + 1)).filter fun x ↦ ∑ j, x j = r := by
  ext x
  classical
  simp [boundedWeakCompositions]

/-- Membership characterization for `Combinatorics.boundedWeakCompositions`: coordinatewise upper
bounds `∀ j, x j ≤ a j` together with total sum `∑ j, x j = r`. -/
@[simp, grind =]
theorem mem_boundedWeakCompositions_iff {a : ι → ℕ} {r : ℕ} {x : ι → ℕ} :
    x ∈ boundedWeakCompositions a r ↔ (∀ j, x j ≤ a j) ∧ ∑ j, x j = r := by
  classical
  simp [boundedWeakCompositions, Nat.lt_succ_iff]

/-- The unique capacity-bounded weak composition of `0` is the zero function `0`. -/
@[simp]
theorem boundedWeakCompositions_zero (a : ι → ℕ) : boundedWeakCompositions a 0 = {0} := by
  ext x
  simp only [mem_boundedWeakCompositions_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ by simp [h j], h⟩⟩

/-- There are no capacity-bounded weak compositions of `r` when `r` exceeds the total capacity
`∑ j, a j`. -/
theorem boundedWeakCompositions_eq_empty_of_sum_lt {a : ι → ℕ} {r : ℕ} (h : ∑ j, a j < r) :
    boundedWeakCompositions a r = ∅ := by
  ext x
  simp only [mem_boundedWeakCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hle, hsum⟩
  have hbound : ∑ j, x j ≤ ∑ j, a j := Finset.sum_le_sum fun j _ ↦ hle j
  omega

/-- The unique capacity-bounded weak composition achieving the full capacity `∑ j, a j` is `a`. -/
theorem boundedWeakCompositions_sum (a : ι → ℕ) :
    boundedWeakCompositions a (∑ j, a j) = {a} := by
  ext x
  simp only [mem_boundedWeakCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hle, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ ⟨fun j ↦ by simp [h], by simp [h]⟩⟩
  by_contra hne
  have hlt : x j < a j := lt_of_le_of_ne (hle j) hne
  have hsum_lt : ∑ i, x i < ∑ i, a i :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

/-- `boundedWeakCompositions a r` is nonempty if and only if `r ≤ ∑ j, a j`. -/
@[simp]
theorem boundedWeakCompositions_nonempty_iff (a : ι → ℕ) (r : ℕ) :
    (boundedWeakCompositions a r).Nonempty ↔ r ≤ ∑ j, a j := by
  constructor
  · rintro ⟨x, hx⟩
    rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    exact hsum ▸ Finset.sum_le_sum fun j _ ↦ hle j
  · intro hr
    induction r with
    | zero =>
      exact ⟨0, by simp⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hr) with ⟨x, hx⟩
      rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
      have hex : ∃ j : ι, x j < a j := by
        by_contra hall
        push Not at hall
        have hge : ∑ j, a j ≤ ∑ j, x j := Finset.sum_le_sum fun j _ ↦ hall j
        omega
      rcases hex with ⟨j₀, hj₀⟩
      classical
      refine ⟨Function.update x j₀ (x j₀ + 1), mem_boundedWeakCompositions_iff.mpr ⟨?_, ?_⟩⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          simp only [Function.update_self]
          omega
        · simp only [Function.update_of_ne hj]
          exact hle j
      · rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
        have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
        omega

/-- Monotonicity of `boundedWeakCompositions` with respect to the capacity profile `a`. -/
theorem boundedWeakCompositions_mono {a b : ι → ℕ} (h : ∀ j, a j ≤ b j) (r : ℕ) :
    boundedWeakCompositions a r ⊆ boundedWeakCompositions b r := by
  intro x hx
  rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
  exact mem_boundedWeakCompositions_iff.mpr ⟨fun j ↦ le_trans (hle j) (h j), hsum⟩

/-- Cardinality monotonicity of `boundedWeakCompositions` with respect to the capacity profile. -/
theorem card_boundedWeakCompositions_mono {a b : ι → ℕ} (h : ∀ j, a j ≤ b j) (r : ℕ) :
    #(boundedWeakCompositions a r) ≤ #(boundedWeakCompositions b r) :=
  Finset.card_le_card (boundedWeakCompositions_mono h r)

/-- The cardinality of `boundedWeakCompositions a 0` is `1`. -/
theorem card_boundedWeakCompositions_zero (a : ι → ℕ) :
    #(boundedWeakCompositions a 0) = 1 := by
  simp

/-- The cardinality of `boundedWeakCompositions a r` vanishes when `∑ j, a j < r`. -/
theorem card_boundedWeakCompositions_eq_zero_of_sum_lt {a : ι → ℕ} {r : ℕ} (h : ∑ j, a j < r) :
    #(boundedWeakCompositions a r) = 0 := by
  rw [boundedWeakCompositions_eq_empty_of_sum_lt h, Finset.card_empty]

/-- Reindexing invariance of sums over `boundedWeakCompositions` along `e : ι ≃ κ`. -/
theorem sum_boundedWeakCompositions_equiv {κ : Type*} [Fintype κ] {M : Type*} [AddCommMonoid M]
    (e : ι ≃ κ) (a : κ → ℕ) (r : ℕ) (f : (κ → ℕ) → M) :
    ∑ x ∈ boundedWeakCompositions (a ∘ e) r, f (x ∘ e.symm) =
      ∑ y ∈ boundedWeakCompositions a r, f y := by
  refine Finset.sum_bij (fun x _ ↦ x ∘ e.symm) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    refine mem_boundedWeakCompositions_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · simpa using hle (e.symm k)
    · rw [← hsum]
      exact Fintype.sum_equiv e.symm (fun k ↦ x (e.symm k)) x fun _ ↦ rfl
  · intro x₁ _ x₂ _ h
    funext i
    have hi := congrFun h (e i)
    simpa using hi
  · intro y hy
    rcases mem_boundedWeakCompositions_iff.mp hy with ⟨hle, hsum⟩
    refine ⟨y ∘ e, mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ hle (e i), ?_⟩, ?_⟩
    · rw [← hsum]
      exact Fintype.sum_equiv e (fun i ↦ y (e i)) y fun _ ↦ rfl
    · funext k
      simp

/-- Cardinality of `boundedWeakCompositions` is invariant under reindexing by `e : ι ≃ κ`. -/
theorem card_boundedWeakCompositions_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (a : κ → ℕ)
    (r : ℕ) :
    #(boundedWeakCompositions (a ∘ e) r) = #(boundedWeakCompositions a r) := by
  simpa using sum_boundedWeakCompositions_equiv e a r (fun _ ↦ (1 : ℕ))

/-- With unit capacities `a j = 1`, capacity-bounded weak compositions of `r` correspond bijectively
to `r`-element subsets of `ι`, so their count is `(Fintype.card ι).choose r`. -/
theorem card_boundedWeakCompositions_const_one (r : ℕ) :
    #(boundedWeakCompositions (fun _ : ι ↦ 1) r) = (Fintype.card ι).choose r := by
  classical
  have hbij :
      #(boundedWeakCompositions (fun _ : ι ↦ 1) r) =
        #((Finset.univ : Finset ι).powersetCard r) := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun j : ι ↦ x j = 1) ?_ ?_ ?_
    · intro x hx
      rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_filter, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hle j
      split_ifs with h1 <;> omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hle₁ := (mem_boundedWeakCompositions_iff.mp hx₁).1
      have hle₂ := (mem_boundedWeakCompositions_iff.mp hx₂).1
      funext j
      have hj : x₁ j = 1 ↔ x₂ j = 1 := by
        simpa using Finset.ext_iff.mp heq j
      have h1 := hle₁ j
      have h2 := hle₂ j
      omega
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun j ↦ if j ∈ S then 1 else 0, mem_boundedWeakCompositions_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro j
        split_ifs <;> decide
      · rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : Finset.univ.filter (fun j : ι ↦ j ∈ S) = S := by
          ext j
          simp
        rw [hfilt, hS.2]
      · ext j
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

private lemma card_filter_lt_fin {n m : ℕ} (hmn : m ≤ n) :
    #(Finset.univ.filter fun k : Fin n ↦ k.val < m) = m := by
  have hbij : #(Finset.univ.filter fun k : Fin n ↦ k.val < m) = #(Finset.range m) := by
    refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨⟨b, lt_of_lt_of_le hb hmn⟩, ?_, rfl⟩
      simp [hb]
  rw [hbij, Finset.card_range]

/-- Reverse balls-in-boxes binomial domination: the number of capacity-bounded weak compositions of
`r` under profile `a : ι → ℕ` is at most `(∑ j, a j).choose r`, proved by injecting each
composition `x` into the `r`-element subsets of the disjoint union `Σ j : ι, Fin (a j)`. -/
theorem card_boundedWeakCompositions_le_choose (a : ι → ℕ) (r : ℕ) :
    #(boundedWeakCompositions a r) ≤ (∑ j, a j).choose r := by
  classical
  let φ : (ι → ℕ) → Finset (Σ j : ι, Fin (a j)) :=
    fun x ↦ Finset.univ.filter fun p : Σ j : ι, Fin (a j) ↦ p.2.val < x p.1
  have hle :
      #(boundedWeakCompositions a r) ≤
        #((Finset.univ : Finset (Σ j : ι, Fin (a j))).powersetCard r) := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro x hx
      rcases mem_boundedWeakCompositions_iff.mp hx with ⟨hxa, hsum⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      change #(Finset.univ.filter fun p : Σ j : ι, Fin (a j) ↦ p.2.val < x p.1) = r
      rw [Finset.card_filter, Fintype.sum_sigma, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.card_filter, card_filter_lt_fin (hxa j)]
    · intro x hx y hy hxy
      have hxa := (mem_boundedWeakCompositions_iff.mp hx).1
      have hya := (mem_boundedWeakCompositions_iff.mp hy).1
      funext j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let p : Σ j : ι, Fin (a j) := ⟨j, ⟨x j, lt_of_lt_of_le hlt (hya j)⟩⟩
        have hp : p ∈ φ x ↔ p ∈ φ y := Finset.ext_iff.mp hxy p
        simp only [φ, p, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
          false_iff] at hp
        exact hp hlt
      · let p : Σ j : ι, Fin (a j) := ⟨j, ⟨y j, lt_of_lt_of_le hgt (hxa j)⟩⟩
        have hp : p ∈ φ x ↔ p ∈ φ y := Finset.ext_iff.mp hxy p
        simp only [φ, p, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
          iff_false] at hp
        exact hp hgt
  calc
    #(boundedWeakCompositions a r)
      ≤ #((Finset.univ : Finset (Σ j : ι, Fin (a j))).powersetCard r) := hle
    _ = (Fintype.card (Σ j : ι, Fin (a j))).choose r := by
        rw [Finset.card_powersetCard, Finset.card_univ]
    _ = (∑ j, a j).choose r := by
        simp [Fintype.card_sigma]

end BoundedWeakCompositions

/-! ### Reciprocal-factorial Poisson weight sums -/

section BoundedCompositionWeightSum

variable {ι : Type*} [Fintype ι]

/-- The reciprocal-factorial Poisson weight sum over all capacity-bounded weak compositions of `r`
under capacity profile `a : ι → ℕ`, namely
`∑ x ∈ boundedWeakCompositions a r, ∏ j, ((x j).factorial : ℝ)⁻¹`. -/
noncomputable def boundedCompositionWeightSum (a : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ x ∈ boundedWeakCompositions a r, ∏ j, ((x j).factorial : ℝ)⁻¹

/-- Definitional unfolding of `Combinatorics.boundedCompositionWeightSum`. -/
theorem boundedCompositionWeightSum_def (a : ι → ℕ) (r : ℕ) :
    boundedCompositionWeightSum a r =
      ∑ x ∈ boundedWeakCompositions a r, ∏ j, ((x j).factorial : ℝ)⁻¹ :=
  rfl

/-- Every reciprocal-factorial composition weight sum is nonnegative. -/
theorem boundedCompositionWeightSum_nonneg (a : ι → ℕ) (r : ℕ) :
    0 ≤ boundedCompositionWeightSum a r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- At `r = 0`, the unique zero composition contributes weight `1`. -/
@[simp]
theorem boundedCompositionWeightSum_zero (a : ι → ℕ) :
    boundedCompositionWeightSum a 0 = 1 := by
  rw [boundedCompositionWeightSum_def, boundedWeakCompositions_zero, Finset.sum_singleton]
  simp

/-- When `r` exceeds the total capacity `∑ j, a j`, the weight sum vanishes. -/
theorem boundedCompositionWeightSum_eq_zero_of_sum_lt {a : ι → ℕ} {r : ℕ} (h : ∑ j, a j < r) :
    boundedCompositionWeightSum a r = 0 := by
  rw [boundedCompositionWeightSum_def, boundedWeakCompositions_eq_empty_of_sum_lt h,
    Finset.sum_empty]

/-- At full capacity `r = ∑ j, a j`, the weight sum reduces to the single product
`∏ j, ((a j).factorial : ℝ)⁻¹`. -/
theorem boundedCompositionWeightSum_sum (a : ι → ℕ) :
    boundedCompositionWeightSum a (∑ j, a j) = ∏ j, ((a j).factorial : ℝ)⁻¹ := by
  rw [boundedCompositionWeightSum_def, boundedWeakCompositions_sum, Finset.sum_singleton]

/-- Monotonicity of `boundedCompositionWeightSum` with respect to the capacity profile `a`. -/
theorem boundedCompositionWeightSum_mono {a b : ι → ℕ} (h : ∀ j, a j ≤ b j) (r : ℕ) :
    boundedCompositionWeightSum a r ≤ boundedCompositionWeightSum b r := by
  rw [boundedCompositionWeightSum_def, boundedCompositionWeightSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (boundedWeakCompositions_mono h r)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- `boundedCompositionWeightSum a r` is strictly positive if and only if `r ≤ ∑ j, a j`. -/
theorem boundedCompositionWeightSum_pos_iff (a : ι → ℕ) (r : ℕ) :
    0 < boundedCompositionWeightSum a r ↔ r ≤ ∑ j, a j := by
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt
    have hzero := boundedCompositionWeightSum_eq_zero_of_sum_lt hlt
    exact lt_irrefl 0 (hzero ▸ hpos)
  · intro hr
    rw [boundedCompositionWeightSum_def]
    exact Finset.sum_pos
      (fun x _ ↦ Finset.prod_pos fun j _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      ((boundedWeakCompositions_nonempty_iff a r).mpr hr)

/-- Reindexing invariance of `boundedCompositionWeightSum` along an equivalence `e : ι ≃ κ`. -/
theorem boundedCompositionWeightSum_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (a : κ → ℕ)
    (r : ℕ) :
    boundedCompositionWeightSum (a ∘ e) r = boundedCompositionWeightSum a r := by
  rw [boundedCompositionWeightSum_def, boundedCompositionWeightSum_def,
    ← sum_boundedWeakCompositions_equiv e a r (fun y ↦ ∏ k, ((y k).factorial : ℝ)⁻¹)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact Fintype.prod_equiv e (fun i ↦ ((x i).factorial : ℝ)⁻¹)
    (fun k ↦ (((x ∘ e.symm) k).factorial : ℝ)⁻¹) fun i ↦ by simp

/-- For unit capacities `a j = 1`, every valid coordinate is `0` or `1` with factorial `1`, so the
weight sum equals the binomial coefficient `(Fintype.card ι).choose r`. -/
theorem boundedCompositionWeightSum_const_one (r : ℕ) :
    boundedCompositionWeightSum (fun _ : ι ↦ 1) r = ((Fintype.card ι).choose r : ℝ) := by
  rw [boundedCompositionWeightSum_def, ← card_boundedWeakCompositions_const_one]
  have hterm :
      ∑ x ∈ boundedWeakCompositions (fun _ : ι ↦ 1) r, ∏ j, ((x j).factorial : ℝ)⁻¹ =
        ∑ _x ∈ boundedWeakCompositions (fun _ : ι ↦ 1) r, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hle := (mem_boundedWeakCompositions_iff.mp hx).1
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle j) with h | h <;> simp [h]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every term `∏ j, ((x j).factorial : ℝ)⁻¹` is at most `1`, so `boundedCompositionWeightSum a r`
is bounded above by the cardinality `#(boundedWeakCompositions a r)`. -/
theorem boundedCompositionWeightSum_le_card (a : ι → ℕ) (r : ℕ) :
    boundedCompositionWeightSum a r ≤ (#(boundedWeakCompositions a r) : ℝ) := by
  rw [boundedCompositionWeightSum_def]
  calc
    ∑ x ∈ boundedWeakCompositions a r, ∏ j, ((x j).factorial : ℝ)⁻¹
      ≤ ∑ _x ∈ boundedWeakCompositions a r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.prod_le_one₀
          (fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun j _ ↦ ?_
        have h1 : (1 : ℝ) ≤ ((x j).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (x j)
        exact inv_le_one_of_one_le₀ h1
    _ = (#(boundedWeakCompositions a r) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Combining the reciprocal-factorial bound with reverse balls-in-boxes binomial domination gives
`boundedCompositionWeightSum a r ≤ ((∑ j, a j).choose r : ℝ)`. -/
theorem boundedCompositionWeightSum_le_choose (a : ι → ℕ) (r : ℕ) :
    boundedCompositionWeightSum a r ≤ ((∑ j, a j).choose r : ℝ) :=
  le_trans (boundedCompositionWeightSum_le_card a r)
    (Nat.cast_le.mpr (card_boundedWeakCompositions_le_choose a r))

end BoundedCompositionWeightSum

/-! ### Concrete witnesses on `Fin 2` -/

/-- Non-vacuity and strict-inequality witness on the nontrivial type `Fin 2`:
for `a = ![2, 0]` (total capacity `2`), `![1, 0]` lies in `boundedWeakCompositions a 1` while
`![0, 1]` does not, `#(boundedWeakCompositions a 1) = 1 < 2 = (∑ j, a j).choose 1` witnesses
strictness of `card_boundedWeakCompositions_le_choose`, `boundedCompositionWeightSum a 2 = 1 / 2 < 1
= #(boundedWeakCompositions a 2)` witnesses strictness of `boundedCompositionWeightSum_le_card`,
and `r = 3` witnesses emptiness and zero weight sum above total capacity. -/
theorem exists_boundedWeakComposition_witness_fin_two :
    Nontrivial (Fin 2) ∧
      ∃ a : Fin 2 → ℕ,
        (∃ x y : Fin 2 → ℕ,
          x ∈ boundedWeakCompositions a 1 ∧ y ∉ boundedWeakCompositions a 1) ∧
        #(boundedWeakCompositions a 1) = 1 ∧
        (∑ j, a j).choose 1 = 2 ∧
        #(boundedWeakCompositions a 1) < (∑ j, a j).choose 1 ∧
        boundedCompositionWeightSum a 1 = 1 ∧
        #(boundedWeakCompositions a 2) = 1 ∧
        boundedCompositionWeightSum a 2 = (1 : ℝ) / 2 ∧
        boundedCompositionWeightSum a 2 < (#(boundedWeakCompositions a 2) : ℝ) ∧
        boundedWeakCompositions a 3 = ∅ ∧
        boundedCompositionWeightSum a 3 = 0 := by
  refine ⟨inferInstance, ![2, 0], ?_⟩
  have hsum_a : ∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j = 2 := by
    simp [Fin.sum_univ_two]
  have h1 : boundedWeakCompositions (![2, 0] : Fin 2 → ℕ) 1 = {![1, 0]} := by
    ext x
    simp only [mem_boundedWeakCompositions_iff, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hsum⟩
      funext j
      fin_cases j <;> simp <;> omega
    · rintro rfl
      simp
  have h2 : boundedWeakCompositions (![2, 0] : Fin 2 → ℕ) 2 = {![2, 0]} := by
    simpa [hsum_a] using boundedWeakCompositions_sum (![2, 0] : Fin 2 → ℕ)
  have hcard1 : #(boundedWeakCompositions (![2, 0] : Fin 2 → ℕ) 1) = 1 := by
    rw [h1, Finset.card_singleton]
  have hcard2 : #(boundedWeakCompositions (![2, 0] : Fin 2 → ℕ) 2) = 1 := by
    rw [h2, Finset.card_singleton]
  have hweight1 : boundedCompositionWeightSum (![2, 0] : Fin 2 → ℕ) 1 = 1 := by
    rw [boundedCompositionWeightSum_def, h1, Finset.sum_singleton, Fin.prod_univ_two]
    norm_num
  have hweight2 : boundedCompositionWeightSum (![2, 0] : Fin 2 → ℕ) 2 = (1 : ℝ) / 2 := by
    rw [boundedCompositionWeightSum_def, h2, Finset.sum_singleton, Fin.prod_univ_two]
    norm_num
  have hchoose1 : (∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j).choose 1 = 2 := by
    rw [hsum_a]
    decide
  refine ⟨⟨![1, 0], ![0, 1], ?_, ?_⟩, hcard1, hchoose1, by omega, hweight1, hcard2, hweight2,
    by rw [hweight2, hcard2]; norm_num, ?_, ?_⟩
  · rw [h1, Finset.mem_singleton]
  · rw [h1, Finset.mem_singleton]
    intro h
    have h0 := congrFun h 0
    simp at h0
  · exact boundedWeakCompositions_eq_empty_of_sum_lt (by omega)
  · exact boundedCompositionWeightSum_eq_zero_of_sum_lt (by omega)

end Combinatorics
