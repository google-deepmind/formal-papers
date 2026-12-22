module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Additive Complements, Counting Functions, and Eventual Uniqueness

This module develops reusable additive-combinatorial infrastructure on `Set ℕ` and `ℕ → R` for
counting functions, consecutive elements, additive complements, sum/tail/difference representation
counts, difference rigidity under eventual uniqueness, the Sárközy–Szemerédi eventual-uniqueness
reduction, and extensions of `TauCeti.cauchyConv`:

1. **Counting functions and consecutive elements (`Set.natCount`, `Set.realCount`,
   `Set.IsConsecutive`)**: discrete counting `A.natCount n = (A ∩ Set.Iic n).ncard`, real-threshold
   counting `A.realCount x = {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.ncard`, and consecutive-element pairs
   `A.IsConsecutive x y`, with monotonicity, interval-difference formulas, floor/halving bridges,
   and divergence characterizations.
2. **Additive complements and representation counts (`Set.IsAdditiveComplement`, `Set.sumRepCount`,
   `Set.upperTailCount`, `Set.diffRepCount`)**: pairs of subsets `A, B : Set ℕ` whose pointwise
   sumset `A + B` contains all sufficiently large natural numbers, together with sum-representation
   counts (bridged to `TauCeti.cauchyConv`), upper-tail overflow counts, the rectangle counting
   identity, difference-representation counts, difference rigidity under eventual uniqueness,
   finite-exception sum defects (`Set.repDefect`, `Set.repDefectError`, `Set.repDefectSum`),
   the Sárközy–Szemerédi eventual-uniqueness reduction
   (`Set.exists_eventually_sumRepCount_eq_one_and_tight_seq`), and positive/negative/sharpness
   witnesses.
3. **Unilateral Cauchy convolution extensions (`TauCeti.cauchyConv`)**: associativity, linearity
   over subtraction, finite-prefix congruence, constant-`1` convolution, support vanishing, and
   triangle-inequality bounds for `TauCeti.cauchyConv`.

## Main declarations

- `Set.natCount`, `Set.natCount_def`, `Set.natCount_empty`, `Set.natCount_univ`,
  `Set.natCount_zero`, `Set.natCount_succ`, `Set.natCount_mono`, `Set.natCount_subset_le`,
  `Set.natCount_le_add_one`, `Set.natCount_eq_card_filter`, `Set.natCount_eq_sum_indicator`,
  `Set.natCount_eq_add_ncard_Ioc`, `Set.natCount_eq_of_disjoint_Ioc`,
  `Set.natCount_sub_natCount_eq_ncard_Ioc`, `Set.natCount_pos_of_mem_le`,
  `Set.tendsto_natCount_atTop_iff_infinite`: discrete counting function on `Set ℕ`.
- `Set.realCount`, `Set.realCount_def`, `Set.realCount_empty`, `Set.realCount_of_neg`,
  `Set.realCount_eq_natCount_floor`, `Set.realCount_natCast`, `Set.realCount_mono`,
  `Set.realCount_eq_natCount_div_two`, `Set.tendsto_realCount_atTop_iff_infinite`: real-argument
  counting function on `Set ℕ`.
- `Set.IsConsecutive`, `Set.isConsecutive_def`, `Set.isConsecutive_iff`,
  `Set.IsConsecutive.natCount_eq`, `Set.IsConsecutive.natCount_sub_one`,
  `Set.IsConsecutive.le_of_lt`, `Set.IsConsecutive.ge_of_gt`,
  `Set.Infinite.exists_isConsecutive_of_mem`: consecutive elements in `Set ℕ`.
- `Set.IsAdditiveComplement`, `Set.isAdditiveComplement_def`, `Set.isAdditiveComplement_iff`,
  `Set.IsAdditiveComplement.symm`, `Set.isAdditiveComplement_comm`,
  `Set.IsAdditiveComplement.mono`, `Set.isAdditiveComplement_univ_left`,
  `Set.isAdditiveComplement_univ_right`, `Set.not_isAdditiveComplement_empty_left`,
  `Set.not_isAdditiveComplement_empty_right`: additive complements on `Set ℕ`.
- `Set.sumRepCount`, `Set.sumRepCount_def`, `Set.sumRepCount_comm`, `Set.sumRepCount_pos_iff`,
  `Set.sumRepCount_eq_card_filter`, `Set.isAdditiveComplement_iff_eventually_sumRepCount_pos`,
  `Set.sumRepCount_eq_cauchyConv`, `Set.sumRepCount_cast_eq_cauchyConv`,
  `Set.sumRepCount_cast_eq_cauchyConv_int`, `Set.sumRepCount_eq_one_iff`,
  `Set.upperTailCount`, `Set.upperTailCount_def`, `Set.upperTailCount_comm`,
  `Set.upperTailCount_eq_card_filter`, `Set.natCount_mul_natCount_eq_sum_add_upperTailCount`:
  sum/tail counts, Cauchy convolution bridge, and the rectangle identity.
- `Set.diffRepCount`, `Set.diffRepCount_def`, `Set.diffRepCount_le_one_iff`,
  `Set.lt_of_ne_of_sub_eq_of_eventually_sumRepCount_eq_one`,
  `Set.diffRepCount_le_one_of_eventually_sumRepCount_eq_one`,
  `Set.finite_diffRepSet_of_eventually_sumRepCount_eq_one`,
  `Set.repDefect`, `Set.repDefect_def`, `Set.repDefectError`, `Set.repDefectError_def`,
  `Set.repDefectSum`, `Set.repDefectSum_def`, `Set.abs_repDefectSum_le`,
  `Set.sum_sumRepCount_eq_of_eventually_eq_one`,
  `Set.exists_eventually_sumRepCount_eq_one_and_tight_seq`: difference rigidity, defect sums, and
  Sárközy–Szemerédi eventual uniqueness.
- `Set.isAdditiveComplement_singleton_zero_univ`, `Set.isAdditiveComplement_even_odd`,
  `Set.not_isAdditiveComplement_even_even`, `Set.not_tendsto_excess_singleton_zero_univ`:
  non-vacuity and sharpness witnesses on `Set ℕ`.
- `TauCeti.cauchyConv_assoc`, `TauCeti.cauchyConv_sub_left`, `TauCeti.cauchyConv_sub_right`,
  `TauCeti.cauchyConv_congr_left`, `TauCeti.cauchyConv_congr_right`,
  `TauCeti.cauchyConv_const_one_right`, `TauCeti.cauchyConv_const_one_left`,
  `TauCeti.cauchyConv_eq_zero_of_support_le`, `TauCeti.abs_cauchyConv_le_sum_abs_right`:
  extensions for `TauCeti.cauchyConv`.

## References

* Fang-Yu Ma, *A Note on Additive Complements*, arXiv:2205.04128 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Set

/-! ### 1. Discrete and real-argument counting functions -/

section NatCount

/-- Discrete counting function `A.natCount n = #(A ∩ [0, n])` for a subset `A ⊆ ℕ`. -/
noncomputable def natCount (A : Set ℕ) (n : ℕ) : ℕ :=
  (A ∩ Set.Iic n).ncard

/-- Definitional unfolding of `Set.natCount`. -/
theorem natCount_def (A : Set ℕ) (n : ℕ) :
    A.natCount n = (A ∩ Set.Iic n).ncard := rfl

private lemma finite_inter_Iic (A : Set ℕ) (n : ℕ) : (A ∩ Set.Iic n).Finite :=
  (Set.finite_Iic n).subset Set.inter_subset_right

@[simp, grind =]
theorem natCount_empty (n : ℕ) : (∅ : Set ℕ).natCount n = 0 := by
  simp [natCount_def]

@[simp]
theorem natCount_univ (n : ℕ) : (Set.univ : Set ℕ).natCount n = n + 1 := by
  rw [natCount_def, Set.univ_inter]
  have hcoe : ((Finset.Iic n : Finset ℕ) : Set ℕ) = Set.Iic n := by ext k; simp
  rw [← hcoe, Set.ncard_coe_finset, Nat.card_Iic]

/-- Evaluation of `Set.natCount` at `0`. -/
theorem natCount_zero (A : Set ℕ) [Decidable (0 ∈ A)] :
    A.natCount 0 = if 0 ∈ A then 1 else 0 := by
  rw [natCount_def, show Set.Iic (0 : ℕ) = {0} by ext k; simp]
  by_cases h0 : 0 ∈ A <;> simp [h0]

/-- One-step recurrence for `Set.natCount`. -/
theorem natCount_succ (A : Set ℕ) (n : ℕ) [Decidable (n + 1 ∈ A)] :
    A.natCount (n + 1) = A.natCount n + if n + 1 ∈ A then 1 else 0 := by
  rw [natCount_def, natCount_def]
  have hIic : Set.Iic (n + 1) = insert (n + 1) (Set.Iic n) := by
    ext k; simp [Nat.le_succ_iff, or_comm]
  rw [hIic]
  by_cases hmem : n + 1 ∈ A
  · have hinter : A ∩ insert (n + 1) (Set.Iic n) = insert (n + 1) (A ∩ Set.Iic n) := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_insert_iff]; aesop
    have hnot : n + 1 ∉ A ∩ Set.Iic n := by simp
    rw [hinter, Set.ncard_insert_of_notMem hnot (finite_inter_Iic A n)]
    simp [hmem]
  · have hinter : A ∩ insert (n + 1) (Set.Iic n) = A ∩ Set.Iic n := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      exact ⟨fun ⟨hkA, h⟩ ↦ h.elim (fun heq ↦ (hmem (heq ▸ hkA)).elim) fun hle ↦ ⟨hkA, hle⟩,
        fun ⟨hkA, hle⟩ ↦ ⟨hkA, Or.inr hle⟩⟩
    rw [hinter]
    simp [hmem]

/-- Monotonicity of `Set.natCount` in the threshold `n`. -/
theorem natCount_mono (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    A.natCount m ≤ A.natCount n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hmn))
    (finite_inter_Iic A n)

/-- Monotonicity of `Set.natCount` with respect to subset inclusion. -/
theorem natCount_subset_le {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    A.natCount n ≤ B.natCount n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Iic n) hAB) (finite_inter_Iic B n)

/-- Universal upper bound `A.natCount n ≤ n + 1`. -/
theorem natCount_le_add_one (A : Set ℕ) (n : ℕ) : A.natCount n ≤ n + 1 := by
  simpa [natCount_univ] using natCount_subset_le (Set.subset_univ A) n

/-- Finset-filter formula `A.natCount n = ((Finset.Iic n).filter (· ∈ A)).card`. -/
theorem natCount_eq_card_filter (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    A.natCount n = ((Finset.Iic n).filter (· ∈ A)).card := by
  rw [natCount_def, ← Set.ncard_coe_finset]; congr 1; ext k; simp [and_comm]

/-- Indicator-sum formula `A.natCount n = ∑ k ∈ Finset.range (n + 1), if k ∈ A then 1 else 0`. -/
theorem natCount_eq_sum_indicator (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    A.natCount n = ∑ k ∈ Finset.range (n + 1), if k ∈ A then 1 else 0 := by
  rw [natCount_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp

/-- Interval-splitting identity `A.natCount n = A.natCount m + #(A ∩ (m, n])` for `m ≤ n`. -/
theorem natCount_eq_add_ncard_Ioc (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    A.natCount n = A.natCount m + (A ∩ Set.Ioc m n).ncard := by
  have hpart : A ∩ Set.Iic n = (A ∩ Set.Iic m) ∪ (A ∩ Set.Ioc m n) := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hkA, hkn⟩ ↦ (le_or_gt k m).elim (fun h ↦ Or.inl ⟨hkA, h⟩)
        (fun h ↦ Or.inr ⟨hkA, h, hkn⟩),
      fun h ↦ h.elim (fun ⟨hkA, hkm⟩ ↦ ⟨hkA, hkm.trans hmn⟩) fun ⟨hkA, _, hkn⟩ ↦ ⟨hkA, hkn⟩⟩
  have hdisj : Disjoint (A ∩ Set.Iic m) (A ∩ Set.Ioc m n) :=
    Set.disjoint_left.mpr fun _ ⟨_, hkm⟩ ⟨_, hmk, _⟩ ↦ (Nat.not_le.mpr hmk) hkm
  have hfin2 : (A ∩ Set.Ioc m n).Finite := (Set.finite_Ioc m n).subset Set.inter_subset_right
  rw [natCount_def, natCount_def, hpart, Set.ncard_union_eq hdisj (finite_inter_Iic A m) hfin2]

/-- Invariance of `Set.natCount` across a half-open interval `(m, n]` disjoint from `A`. -/
theorem natCount_eq_of_disjoint_Ioc {A : Set ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hdisj : Disjoint A (Set.Ioc m n)) : A.natCount n = A.natCount m := by
  have hinter : A ∩ Set.Ioc m n = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  simp [natCount_eq_add_ncard_Ioc A hmn, hinter]

/-- Interval difference formula `A.natCount n - A.natCount m = #(A ∩ (m, n])` for `m ≤ n`. -/
theorem natCount_sub_natCount_eq_ncard_Ioc (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    A.natCount n - A.natCount m = (A ∩ Set.Ioc m n).ncard := by
  rw [natCount_eq_add_ncard_Ioc A hmn]; omega

/-- Positivity of `A.natCount n` whenever some `a ∈ A` satisfies `a ≤ n`. -/
theorem natCount_pos_of_mem_le {A : Set ℕ} {a n : ℕ} (ha : a ∈ A) (han : a ≤ n) :
    0 < A.natCount n :=
  (Set.ncard_pos (finite_inter_Iic A n)).mpr ⟨a, ha, han⟩

/-- `A.natCount` tends to `+∞` if and only if `A` is infinite. -/
theorem tendsto_natCount_atTop_iff_infinite {A : Set ℕ} :
    Filter.Tendsto A.natCount Filter.atTop Filter.atTop ↔ A.Infinite := by
  constructor
  · intro ht hfin
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (Filter.Ici_mem_atTop (A.ncard + 1)))
    have hle : A.natCount N ≤ A.ncard := by
      rw [natCount_def]
      exact Set.ncard_le_ncard Set.inter_subset_left hfin
    have hge : A.ncard + 1 ≤ A.natCount N := hN N le_rfl
    omega
  · intro hA
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨s, hsA, hscard⟩ := hA.exists_subset_card_eq b
    let N : ℕ := s.sup id
    refine ⟨N, fun n hn ↦ ?_⟩
    have hs_sub : (s : Set ℕ) ⊆ A ∩ Set.Iic N :=
      fun x hx ↦ ⟨hsA hx, Finset.le_sup (f := id) hx⟩
    have hcard : (s : Set ℕ).ncard = b := by simpa using hscard
    exact (hcard ▸ Set.ncard_le_ncard hs_sub (finite_inter_Iic A N)).trans (A.natCount_mono hn)

end NatCount

section RealCount

/-- Real-argument counting function `A.realCount x = #{a ∈ A | (a : ℝ) ≤ x}` for `A ⊆ ℕ` and
`x : ℝ`. -/
noncomputable def realCount (A : Set ℕ) (x : ℝ) : ℕ :=
  {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.ncard

/-- Definitional unfolding of `Set.realCount`. -/
theorem realCount_def (A : Set ℕ) (x : ℝ) :
    A.realCount x = {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.ncard := rfl

private lemma finite_realCountSet (A : Set ℕ) (x : ℝ) :
    {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine (Set.finite_Iic N).subset fun a ⟨_, hax⟩ ↦ ?_
  exact_mod_cast (lt_of_le_of_lt hax hN).le

@[simp, grind =]
theorem realCount_empty (x : ℝ) : (∅ : Set ℕ).realCount x = 0 := by
  simp [realCount_def]

/-- `A.realCount x = 0` for negative `x`. -/
theorem realCount_of_neg (A : Set ℕ) {x : ℝ} (hx : x < 0) : A.realCount x = 0 := by
  rw [realCount_def]
  have hempty : ({a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} : Set ℕ) = ∅ := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hax; linarith [Nat.cast_nonneg (α := ℝ) a]
  simp [hempty]

/-- Bridge between `Set.realCount` and `Set.natCount` via `Nat.floor` for `0 ≤ x`. -/
theorem realCount_eq_natCount_floor (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    A.realCount x = A.natCount ⌊x⌋₊ := by
  rw [realCount_def, natCount_def]; congr 1; ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]
  rw [Nat.le_floor_iff hx]

@[simp, grind =]
theorem realCount_natCast (A : Set ℕ) (n : ℕ) : A.realCount (n : ℝ) = A.natCount n := by
  rw [realCount_eq_natCount_floor A (Nat.cast_nonneg n), Nat.floor_natCast]

/-- Monotonicity of `Set.realCount`. -/
theorem realCount_mono (A : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    A.realCount x ≤ A.realCount y :=
  Set.ncard_le_ncard (fun _ ⟨haA, hax⟩ ↦ ⟨haA, hax.trans hxy⟩) (finite_realCountSet A y)

/-- Half-integer bridge `A.realCount ((n : ℝ) / 2) = A.natCount (n / 2)`. -/
theorem realCount_eq_natCount_div_two (A : Set ℕ) (n : ℕ) :
    A.realCount ((n : ℝ) / 2) = A.natCount (n / 2) := by
  rw [realCount_eq_natCount_floor A (by positivity)]
  have hfl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
    have h2 : n < (n / 2 + 1) * 2 := by omega
    constructor
    · have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    · have : (n : ℝ) < ((n / 2 + 1 : ℕ) : ℝ) * 2 := by exact_mod_cast h2
      push_cast at this; linarith
  rw [hfl]

/-- `A.realCount` tends to `+∞` if and only if `A` is infinite. -/
theorem tendsto_realCount_atTop_iff_infinite {A : Set ℕ} :
    Filter.Tendsto A.realCount Filter.atTop Filter.atTop ↔ A.Infinite := by
  constructor
  · intro ht
    refine tendsto_natCount_atTop_iff_infinite.mp ?_
    rw [Filter.tendsto_atTop_atTop] at ht ⊢
    intro b
    obtain ⟨M, hM⟩ := ht b
    obtain ⟨N, hN⟩ := exists_nat_ge M
    exact ⟨N, fun n hn ↦ by simpa using hM (n : ℝ) (hN.trans (by exact_mod_cast hn))⟩
  · intro hA
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ :=
      (Filter.tendsto_atTop_atTop.mp (tendsto_natCount_atTop_iff_infinite.mpr hA)) b
    refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
    exact (hN N le_rfl).trans (by simpa using A.realCount_mono hx)

end RealCount

/-! ### 2. Consecutive elements in `Set ℕ` -/

section Consecutive

/-- `A.IsConsecutive x y` states that `x < y` are consecutive elements of `A ⊆ ℕ`. -/
def IsConsecutive (A : Set ℕ) (x y : ℕ) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x < y ∧ Disjoint A (Set.Ioo x y)

/-- Definitional unfolding of `Set.IsConsecutive`. -/
theorem isConsecutive_def (A : Set ℕ) (x y : ℕ) :
    A.IsConsecutive x y = (x ∈ A ∧ y ∈ A ∧ x < y ∧ Disjoint A (Set.Ioo x y)) := rfl

@[simp, grind =]
theorem isConsecutive_iff {A : Set ℕ} {x y : ℕ} :
    A.IsConsecutive x y ↔ x ∈ A ∧ y ∈ A ∧ x < y ∧ Disjoint A (Set.Ioo x y) := Iff.rfl

/-- `A.natCount` stays constant across `[x, y - 1]` when `x < y` are consecutive in `A`. -/
theorem IsConsecutive.natCount_eq {A : Set ℕ} {x y z : ℕ} (h : A.IsConsecutive x y)
    (hxz : x ≤ z) (hzy : z < y) : A.natCount z = A.natCount x := by
  refine natCount_eq_of_disjoint_Ioc hxz ?_
  exact h.2.2.2.mono_right (Set.Ioc_subset_Ioo_right hzy)

/-- `A.natCount (y - 1) = A.natCount x` when `x < y` are consecutive in `A`. -/
theorem IsConsecutive.natCount_sub_one {A : Set ℕ} {x y : ℕ} (h : A.IsConsecutive x y) :
    A.natCount (y - 1) = A.natCount x := by
  have hxy : x < y := h.2.2.1
  exact h.natCount_eq (by omega) (by omega)

/-- Any element of `A` strictly below `y` is at most `x` when `x < y` are consecutive in `A`. -/
theorem IsConsecutive.le_of_lt {A : Set ℕ} {x y a : ℕ} (h : A.IsConsecutive x y)
    (ha : a ∈ A) (hay : a < y) : a ≤ x := by
  by_contra hlt
  exact Set.disjoint_left.mp h.2.2.2 ha ⟨Nat.lt_of_not_le hlt, hay⟩

/-- Any element of `A` strictly above `x` is at least `y` when `x < y` are consecutive in `A`. -/
theorem IsConsecutive.ge_of_gt {A : Set ℕ} {x y a : ℕ} (h : A.IsConsecutive x y)
    (ha : a ∈ A) (hxa : x < a) : y ≤ a := by
  by_contra hlt
  exact Set.disjoint_left.mp h.2.2.2 ha ⟨hxa, Nat.lt_of_not_le hlt⟩

/-- Every element `x` of an infinite subset `A ⊆ ℕ` has a next consecutive element `y ∈ A`. -/
theorem Infinite.exists_isConsecutive_of_mem {A : Set ℕ} (hA : A.Infinite) {x : ℕ}
    (hx : x ∈ A) : ∃ y, A.IsConsecutive x y := by
  classical
  have hex : ∃ a, a ∈ A ∧ x < a := hA.exists_gt x
  refine ⟨Nat.find hex, hx, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  rw [Set.disjoint_left]
  intro w hw ⟨hxw, hwf⟩
  exact Nat.find_min hex hwf ⟨hw, hxw⟩

end Consecutive

/-! ### 3. Additive complements on `Set ℕ` -/

section AdditiveComplement

/-- `A.IsAdditiveComplement B` asserts that the pointwise sumset `A + B` contains all sufficiently
large natural numbers. -/
def IsAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, n ∈ A + B

/-- Definitional unfolding of `Set.IsAdditiveComplement`. -/
theorem isAdditiveComplement_def (A B : Set ℕ) :
    A.IsAdditiveComplement B = ∀ᶠ n in Filter.atTop, n ∈ A + B := rfl

/-- Explicit threshold characterization of `Set.IsAdditiveComplement`. -/
theorem isAdditiveComplement_iff {A B : Set ℕ} :
    A.IsAdditiveComplement B ↔ ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
  simp only [isAdditiveComplement_def, Filter.eventually_atTop, Set.mem_add]

/-- Symmetry of `Set.IsAdditiveComplement`. -/
theorem IsAdditiveComplement.symm {A B : Set ℕ} (h : A.IsAdditiveComplement B) :
    B.IsAdditiveComplement A := by
  rw [isAdditiveComplement_def] at h ⊢
  simpa [add_comm] using h

/-- Commutativity equivalence for `Set.IsAdditiveComplement`. -/
theorem isAdditiveComplement_comm (A B : Set ℕ) :
    A.IsAdditiveComplement B ↔ B.IsAdditiveComplement A :=
  ⟨IsAdditiveComplement.symm, IsAdditiveComplement.symm⟩

/-- Upward monotonicity of `Set.IsAdditiveComplement` in both set arguments. -/
theorem IsAdditiveComplement.mono {A A' B B' : Set ℕ} (h : A.IsAdditiveComplement B)
    (hA : A ⊆ A') (hB : B ⊆ B') : A'.IsAdditiveComplement B' := by
  rw [isAdditiveComplement_iff] at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn ↦ let ⟨a, ha, b, hb, hab⟩ := hN n hn; ⟨a, hA ha, b, hB hb, hab⟩⟩

@[simp]
theorem isAdditiveComplement_univ_left (B : Set ℕ) (hB : B.Nonempty) :
    (Set.univ : Set ℕ).IsAdditiveComplement B := by
  rw [isAdditiveComplement_iff]
  obtain ⟨b, hb⟩ := hB
  exact ⟨b, fun n hn ↦ ⟨n - b, trivial, b, hb, Nat.sub_add_cancel hn⟩⟩

@[simp]
theorem isAdditiveComplement_univ_right (A : Set ℕ) (hA : A.Nonempty) :
    A.IsAdditiveComplement Set.univ :=
  (isAdditiveComplement_univ_left A hA).symm

@[simp]
theorem not_isAdditiveComplement_empty_left (B : Set ℕ) :
    ¬ (∅ : Set ℕ).IsAdditiveComplement B := by
  rw [isAdditiveComplement_iff]
  rintro ⟨N, hN⟩
  obtain ⟨_, ha, _⟩ := hN N le_rfl
  exact ha

@[simp]
theorem not_isAdditiveComplement_empty_right (A : Set ℕ) :
    ¬ A.IsAdditiveComplement (∅ : Set ℕ) :=
  fun h ↦ not_isAdditiveComplement_empty_left A h.symm

end AdditiveComplement

/-! ### 4. Sum-representation, upper-tail, and difference-representation counts -/

section RepCounts

/-- Number of ordered pairs `(a, b) ∈ A × B` summing to `n`. -/
noncomputable def sumRepCount (A B : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}.ncard

/-- Definitional unfolding of `Set.sumRepCount`. -/
theorem sumRepCount_def (A B : Set ℕ) (n : ℕ) :
    sumRepCount A B n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}.ncard := rfl

private lemma finite_sumRepSet (A B : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}.Finite :=
  ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun ⟨_, _⟩ ⟨_, _, hab⟩ ↦
    ⟨by simp; omega, by simp; omega⟩

/-- Symmetry of `Set.sumRepCount` in `A` and `B`. -/
theorem sumRepCount_comm (A B : Set ℕ) (n : ℕ) :
    sumRepCount A B n = sumRepCount B A n := by
  rw [sumRepCount_def, sumRepCount_def]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun ⟨_, _⟩ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, by omega⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun ⟨b, a⟩ ⟨hb, ha, hba⟩ ↦ ⟨(a, b), ⟨ha, hb, by omega⟩, rfl⟩)

/-- `0 < sumRepCount A B n` if and only if `n ∈ A + B`. -/
theorem sumRepCount_pos_iff {A B : Set ℕ} {n : ℕ} :
    0 < sumRepCount A B n ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
  rw [sumRepCount_def, Set.ncard_pos (finite_sumRepSet A B n)]
  exact ⟨fun ⟨⟨a, b⟩, ha, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨(a, b), ha, hb, hab⟩⟩

/-- Finset-filter formula for `Set.sumRepCount`. -/
theorem sumRepCount_eq_card_filter (A B : Set ℕ) (n : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    sumRepCount A B n = ((Finset.range (n + 1)).filter fun j ↦ j ∈ A ∧ n - j ∈ B).card := by
  rw [sumRepCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ha, by rwa [show n - a = b by omega]⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ h
    dsimp only at h; exact Prod.ext h (by omega)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨(j, n - j), ⟨hj.2.1, hj.2.2, by omega⟩, rfl⟩

/-- `A.IsAdditiveComplement B` holds if and only if `sumRepCount A B n > 0` eventually. -/
theorem isAdditiveComplement_iff_eventually_sumRepCount_pos {A B : Set ℕ} :
    A.IsAdditiveComplement B ↔ ∀ᶠ n in Filter.atTop, 0 < sumRepCount A B n := by
  simp only [isAdditiveComplement_def, Set.mem_add, sumRepCount_pos_iff]

/-- Bridge between `Set.sumRepCount` and `TauCeti.cauchyConv` of `ℕ`-valued indicator
functions. -/
theorem sumRepCount_eq_cauchyConv (A B : Set ℕ) (n : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    sumRepCount A B n =
      TauCeti.cauchyConv (fun k ↦ if k ∈ A then 1 else 0)
        (fun k ↦ if k ∈ B then 1 else 0) n := by
  rw [sumRepCount_eq_card_filter, Finset.card_filter, TauCeti.cauchyConv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A <;> by_cases hnj : n - j ∈ B <;> simp [hj, hnj]

/-- Bridge between `(sumRepCount A B n : R)` and `TauCeti.cauchyConv` of `R`-valued indicator
functions over any semiring `R`. -/
theorem sumRepCount_cast_eq_cauchyConv {R : Type*} [Semiring R] (A B : Set ℕ) (n : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (sumRepCount A B n : R) =
      TauCeti.cauchyConv (fun k ↦ if k ∈ A then (1 : R) else 0)
        (fun k ↦ if k ∈ B then (1 : R) else 0) n := by
  rw [sumRepCount_eq_cauchyConv, TauCeti.cauchyConv_def, TauCeti.cauchyConv_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A <;> by_cases hnj : n - j ∈ B <;> simp [hj, hnj]

/-- Bridge between `(sumRepCount A B n : ℤ)` and `TauCeti.cauchyConv` of `ℤ`-valued indicator
functions. -/
theorem sumRepCount_cast_eq_cauchyConv_int (A B : Set ℕ) (n : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (sumRepCount A B n : ℤ) =
      TauCeti.cauchyConv (fun k ↦ if k ∈ A then (1 : ℤ) else 0)
        (fun k ↦ if k ∈ B then (1 : ℤ) else 0) n :=
  sumRepCount_cast_eq_cauchyConv A B n

/-- Unique-representation characterization `sumRepCount A B n = 1`. -/
theorem sumRepCount_eq_one_iff {A B : Set ℕ} {n : ℕ} :
    sumRepCount A B n = 1 ↔ ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n := by
  rw [sumRepCount_def, Set.ncard_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_, fun q hq ↦ ?_⟩
    · have hmem : p ∈ ({p} : Set (ℕ × ℕ)) := Set.mem_singleton p
      rwa [← hp] at hmem
    · have hqmem : q ∈ ({p} : Set (ℕ × ℕ)) := by rw [← hp]; exact hq
      exact Set.mem_singleton_iff.mp hqmem
  · rintro ⟨p, hp, huniq⟩
    exact ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨hp, huniq⟩⟩

/-- Number of upper-tail pairs `(a, b) ∈ A × B` with `a ≤ X`, `b ≤ X`, and `X < a + b`. -/
noncomputable def upperTailCount (A B : Set ℕ) (X : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ X < p.1 + p.2}.ncard

/-- Definitional unfolding of `Set.upperTailCount`. -/
theorem upperTailCount_def (A B : Set ℕ) (X : ℕ) :
    upperTailCount A B X =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ X < p.1 + p.2}.ncard := rfl

/-- Symmetry of `Set.upperTailCount` in `A` and `B`. -/
theorem upperTailCount_comm (A B : Set ℕ) (X : ℕ) :
    upperTailCount A B X = upperTailCount B A X := by
  rw [upperTailCount_def, upperTailCount_def]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun ⟨_, _⟩ ⟨ha, hb, haX, hbX, hgt⟩ ↦ ⟨hb, ha, hbX, haX, by omega⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun ⟨b, a⟩ ⟨hb, ha, hbX, haX, hgt⟩ ↦ ⟨(a, b), ⟨ha, hb, haX, hbX, by omega⟩, rfl⟩)

/-- Finset-filter formula for `Set.upperTailCount`. -/
theorem upperTailCount_eq_card_filter (A B : Set ℕ) (X : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    upperTailCount A B X =
      (((Finset.Iic X).filter (· ∈ A) ×ˢ (Finset.Iic X).filter (· ∈ B)).filter
        fun p ↦ X < p.1 + p.2).card := by
  rw [upperTailCount_def, ← Set.ncard_coe_finset]; congr 1; ext ⟨a, b⟩
  simp [and_assoc, and_left_comm, and_comm]

/-- **Rectangle counting identity**:
`A.natCount X * B.natCount X = (∑ n ∈ Finset.range (X + 1), sumRepCount A B n) +
upperTailCount A B X`. -/
theorem natCount_mul_natCount_eq_sum_add_upperTailCount (A B : Set ℕ) (X : ℕ) :
    A.natCount X * B.natCount X =
      (∑ n ∈ Finset.range (X + 1), sumRepCount A B n) + upperTailCount A B X := by
  classical
  let FA : Finset ℕ := (Finset.Iic X).filter (· ∈ A)
  let FB : Finset ℕ := (Finset.Iic X).filter (· ∈ B)
  have hL : A.natCount X * B.natCount X = (FA ×ˢ FB).card := by
    rw [natCount_eq_card_filter, natCount_eq_card_filter, Finset.card_product]
  have hsplit : (FA ×ˢ FB).card =
      ((FA ×ˢ FB).filter fun p ↦ p.1 + p.2 ≤ X).card +
        ((FA ×ˢ FB).filter fun p ↦ X < p.1 + p.2).card := by
    have h := Finset.card_filter_add_card_filter_not (fun p ↦ p.1 + p.2 ≤ X) (s := FA ×ˢ FB)
    simpa [not_le] using h.symm
  have hlow : ((FA ×ˢ FB).filter fun p ↦ p.1 + p.2 ≤ X).card =
      ∑ n ∈ Finset.range (X + 1), sumRepCount A B n := by
    have hbij : ((FA ×ˢ FB).filter fun p ↦ p.1 + p.2 ≤ X).card =
        ∑ n ∈ Finset.range (X + 1), ((FA ×ˢ FB).filter fun p ↦ p.1 + p.2 = n).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨hab, hle⟩ ↦ ⟨a + b, Nat.lt_succ_of_le hle, hab, rfl⟩,
          fun ⟨n, hn, hab, heq⟩ ↦ ⟨hab, heq ▸ Nat.lt_succ_iff.mp hn⟩⟩
      · intro m _ n _ hmn
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hmn (hp1.2.symm.trans hp2.2)
    rw [hbij]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [sumRepCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [FA, FB, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
        Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.1.1.2, by rw [show n - a = b by omega]; exact hp.1.2.2⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂; dsimp only at h; exact Prod.ext h (by omega)
    · intro a ha
      simp only [FA, FB, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_Iic] at ha ⊢
      exact ⟨(a, n - a), ⟨⟨⟨by omega, ha.2.1⟩, ⟨by omega, ha.2.2⟩⟩, by omega⟩, rfl⟩
  rw [hL, hsplit, hlow, upperTailCount_eq_card_filter]

/-- Extended difference-representation count `diffRepCount A B n = #{(a, b) ∈ A × B | a = b + n}`
taking values in `ℕ∞`. -/
noncomputable def diffRepCount (A B : Set ℕ) (n : ℕ) : ℕ∞ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 = p.2 + n}.encard

/-- Definitional unfolding of `Set.diffRepCount`. -/
theorem diffRepCount_def (A B : Set ℕ) (n : ℕ) :
    diffRepCount A B n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 = p.2 + n}.encard := rfl

/-- Characterization of `diffRepCount A B n ≤ 1` by uniqueness of pairs. -/
theorem diffRepCount_le_one_iff {A B : Set ℕ} {n : ℕ} :
    diffRepCount A B n ≤ 1 ↔
      ∀ a b a' b', a ∈ A → b ∈ B → a = b + n → a' ∈ A → b' ∈ B → a' = b' + n →
        a = a' ∧ b = b' := by
  rw [diffRepCount_def, Set.encard_le_one_iff]
  constructor
  · intro h a b a' b' ha hb hab ha' hb' ha'b'
    exact Prod.ext_iff.mp (h (a, b) (a', b') ⟨ha, hb, hab⟩ ⟨ha', hb', ha'b'⟩)
  · rintro h ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, hab⟩ ⟨ha', hb', ha'b'⟩
    have := h a b a' b' ha hb hab ha' hb' ha'b'
    exact Prod.ext this.1 this.2

/-- Eventual sum-representation uniqueness forces any two distinct pairs `(a, b), (a', b') ∈ A × B`
with equal integer differences `(b : ℤ) - a = (b' : ℤ) - a'` to have all four coordinates
strictly below `n₀`. -/
theorem lt_of_ne_of_sub_eq_of_eventually_sumRepCount_eq_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ n ≥ n₀, sumRepCount A B n = 1)
    {a b a' b' : ℕ} (ha : a ∈ A) (hb : b ∈ B) (ha' : a' ∈ A) (hb' : b' ∈ B)
    (hne : (a, b) ≠ (a', b')) (hdiff : (b : ℤ) - (a : ℤ) = (b' : ℤ) - (a' : ℤ)) :
    a < n₀ ∧ a' < n₀ ∧ b < n₀ ∧ b' < n₀ := by
  have hsum : a + b' = a' + b := by omega
  have hne' : (a, b') ≠ (a', b) := fun heq ↦ by
    have h12 := Prod.ext_iff.mp heq
    exact hne (Prod.ext h12.1 h12.2.symm)
  have hlt : a + b' < n₀ := by
    by_contra hge
    obtain ⟨p, _, hpuniq⟩ := sumRepCount_eq_one_iff.mp (huniq (a + b') (Nat.not_lt.mp hge))
    have hp1 : (a, b') = p := hpuniq (a, b') ⟨ha, hb', rfl⟩
    have hp2 : (a', b) = p := hpuniq (a', b) ⟨ha', hb, hsum.symm⟩
    exact hne' (hp1.trans hp2.symm)
  omega

/-- For `n ≥ n₀`, eventual sum-representation uniqueness forces both `diffRepCount A B n ≤ 1` and
`diffRepCount B A n ≤ 1`. -/
theorem diffRepCount_le_one_of_eventually_sumRepCount_eq_one {A B : Set ℕ} {n₀ n : ℕ}
    (huniq : ∀ m ≥ n₀, sumRepCount A B m = 1) (hn : n₀ ≤ n) :
    diffRepCount A B n ≤ 1 ∧ diffRepCount B A n ≤ 1 := by
  constructor
  · rw [diffRepCount_le_one_iff]
    intro a b a' b' ha hb hab ha' hb' ha'b'
    by_contra hne
    have hpne : (a, b) ≠ (a', b') := fun heq ↦ hne (Prod.ext_iff.mp heq)
    have hlt := lt_of_ne_of_sub_eq_of_eventually_sumRepCount_eq_one
      huniq ha hb ha' hb' hpne (by omega)
    omega
  · rw [diffRepCount_le_one_iff]
    intro b a b' a' hb ha hba hb' ha' hb'a'
    by_contra hne
    have hpne : (a, b) ≠ (a', b') := fun heq ↦
      hne ⟨(Prod.ext_iff.mp heq).2, (Prod.ext_iff.mp heq).1⟩
    have hlt := lt_of_ne_of_sub_eq_of_eventually_sumRepCount_eq_one
      huniq ha hb ha' hb' hpne (by omega)
    omega

/-- Under eventual sum-representation uniqueness, the set of difference representations of any
`n : ℕ` is finite. -/
theorem finite_diffRepSet_of_eventually_sumRepCount_eq_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, sumRepCount A B m = 1) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 = p.2 + n}.Finite := by
  by_cases hn : n₀ ≤ n
  · have hsub : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 = p.2 + n}.Subsingleton := by
      rw [← Set.encard_le_one_iff_subsingleton]
      exact (diffRepCount_le_one_of_eventually_sumRepCount_eq_one huniq hn).1
    exact hsub.finite
  · by_cases hne : ∃ p₀ : ℕ × ℕ, p₀.1 ∈ A ∧ p₀.2 ∈ B ∧ p₀.1 = p₀.2 + n
    · obtain ⟨⟨a₀, b₀⟩, ha₀, hb₀, hab₀⟩ := hne
      refine ((Set.finite_Iic (max a₀ n₀)).prod (Set.finite_Iic (max b₀ n₀))).subset ?_
      rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      by_cases heq : (a, b) = (a₀, b₀)
      · have h12 := Prod.ext_iff.mp heq
        exact ⟨le_trans (le_of_eq h12.1) (le_max_left a₀ n₀),
          le_trans (le_of_eq h12.2) (le_max_left b₀ n₀)⟩
      · have hlt := lt_of_ne_of_sub_eq_of_eventually_sumRepCount_eq_one
          huniq ha hb ha₀ hb₀ heq (by omega)
        exact ⟨le_trans hlt.1.le (le_max_right a₀ n₀), le_trans hlt.2.2.1.le (le_max_right b₀ n₀)⟩
    · have hempty : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 = p.2 + n} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp; exact hne ⟨p, hp⟩
      rw [hempty]; exact Set.finite_empty

/-- Signed representation defect `(sumRepCount A B n : ℤ) - 1`. -/
noncomputable def repDefect (A B : Set ℕ) (n : ℕ) : ℤ :=
  (sumRepCount A B n : ℤ) - 1

/-- Definitional unfolding of `Set.repDefect`. -/
theorem repDefect_def (A B : Set ℕ) (n : ℕ) :
    repDefect A B n = (sumRepCount A B n : ℤ) - 1 := rfl

/-- Total absolute representation error over `n < n₀`. -/
noncomputable def repDefectError (A B : Set ℕ) (n₀ : ℕ) : ℕ :=
  ∑ n ∈ Finset.range n₀, (repDefect A B n).natAbs

/-- Definitional unfolding of `Set.repDefectError`. -/
theorem repDefectError_def (A B : Set ℕ) (n₀ : ℕ) :
    repDefectError A B n₀ = ∑ n ∈ Finset.range n₀, (repDefect A B n).natAbs := rfl

/-- Signed sum of representation defects over `n < n₀`. -/
noncomputable def repDefectSum (A B : Set ℕ) (n₀ : ℕ) : ℤ :=
  ∑ n ∈ Finset.range n₀, repDefect A B n

/-- Definitional unfolding of `Set.repDefectSum`. -/
theorem repDefectSum_def (A B : Set ℕ) (n₀ : ℕ) :
    repDefectSum A B n₀ = ∑ n ∈ Finset.range n₀, repDefect A B n := rfl

/-- Triangle-inequality bound `|repDefectSum A B n₀| ≤ repDefectError A B n₀`. -/
theorem abs_repDefectSum_le (A B : Set ℕ) (n₀ : ℕ) :
    |repDefectSum A B n₀| ≤ repDefectError A B n₀ := by
  rw [repDefectSum_def, repDefectError_def, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Int.natCast_natAbs]

/-- Prefix sum of `sumRepCount A B n` under eventual uniqueness `sumRepCount A B n = 1` for
`n ≥ n₀`. -/
theorem sum_sumRepCount_eq_of_eventually_eq_one {A B : Set ℕ} {n₀ N : ℕ} (hn₀ : 1 ≤ n₀)
    (huniq : ∀ n ≥ n₀, sumRepCount A B n = 1) (hN : n₀ - 1 ≤ N) :
    (∑ n ∈ Finset.range (N + 1), (sumRepCount A B n : ℤ)) =
      (N : ℤ) + 1 + repDefectSum A B n₀ := by
  have hle : n₀ ≤ N + 1 := by omega
  have hsplit := Finset.sum_range_add (fun n ↦ (sumRepCount A B n : ℤ)) n₀ (N + 1 - n₀)
  rw [show n₀ + (N + 1 - n₀) = N + 1 by omega] at hsplit
  have htail : ∑ x ∈ Finset.range (N + 1 - n₀), (sumRepCount A B (n₀ + x) : ℤ) =
      ((N + 1 - n₀ : ℕ) : ℤ) := by
    calc ∑ x ∈ Finset.range (N + 1 - n₀), (sumRepCount A B (n₀ + x) : ℤ)
        = ∑ _x ∈ Finset.range (N + 1 - n₀), (1 : ℤ) := Finset.sum_congr rfl fun x _ ↦ by
            rw [huniq (n₀ + x) (Nat.le_add_right n₀ x)]; rfl
      _ = ((N + 1 - n₀ : ℕ) : ℤ) := by simp
  have hhead : ∑ n ∈ Finset.range n₀, (sumRepCount A B n : ℤ) =
      (n₀ : ℤ) + repDefectSum A B n₀ := by
    rw [repDefectSum_def]
    simp only [repDefect_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    omega
  rw [hsplit, hhead, htail, Nat.cast_sub hle]; push_cast; omega

/-- **Sárközy–Szemerédi eventual-uniqueness reduction.**
If `A, B ⊆ ℕ` satisfy `A.IsAdditiveComplement B` and their real counting excess
`(A.realCount x * B.realCount x : ℝ) - x` fails to diverge to `+∞`, then `sumRepCount A B n` is
eventually `1`, and there exist a strictly increasing sequence `X : ℕ → ℕ` and a bound `M : ℕ`
such that `|(A.natCount (X j) * B.natCount (X j) : ℤ) - X j| ≤ M` and
`upperTailCount A B (X j) ≤ M` for all `j`. -/
theorem exists_eventually_sumRepCount_eq_one_and_tight_seq {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B)
    (hnot : ¬ Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - x)
      Filter.atTop Filter.atTop) :
    ∃ n₀ ≥ 1, (∀ n ≥ n₀, sumRepCount A B n = 1) ∧
      ∃ (X : ℕ → ℕ) (M : ℕ), StrictMono X ∧
        (∀ j, |(A.natCount (X j) * B.natCount (X j) : ℤ) - (X j : ℤ)| ≤ M) ∧
        (∀ j, upperTailCount A B (X j) ≤ M) := by
  obtain ⟨N₀, hN₀⟩ := isAdditiveComplement_iff.mp hAB
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hrep_ge : ∀ n ≥ N, 1 ≤ sumRepCount A B n := fun n hn ↦
    sumRepCount_pos_iff.mpr (hN₀ n ((le_max_left N₀ 1).trans hn))
  rw [Filter.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨C, hC⟩ := hnot
  obtain ⟨Cnat, hCnat⟩ := exists_nat_gt C
  have hexists_int : ∀ k : ℕ, ∃ X : ℕ, k ≤ X ∧
      (A.natCount X * B.natCount X : ℤ) - (X : ℤ) ≤ (Cnat : ℤ) := by
    intro k
    obtain ⟨x, hxge, hxc⟩ := Filter.frequently_atTop.mp hC (max (k : ℝ) 0)
    have hx0 : 0 ≤ x := (le_max_right (k : ℝ) 0).trans hxge
    refine ⟨⌊x⌋₊, Nat.le_floor ((le_max_left (k : ℝ) 0).trans hxge), ?_⟩
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [realCount_eq_natCount_floor A hx0, realCount_eq_natCount_floor B hx0] at hxc
    have hlt : ((A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℤ) : ℝ) <
        ((Cnat : ℤ) : ℝ) + ((⌊x⌋₊ : ℤ) : ℝ) + 1 := by
      push_cast; linarith
    have hlt_int : (A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℤ) <
        (Cnat : ℤ) + (⌊x⌋₊ : ℤ) + 1 := by
      exact_mod_cast hlt
    omega
  choose nextX hnextX_ge hnextX_le using hexists_int
  let X : ℕ → ℕ := Nat.rec (nextX N) (fun _ prev ↦ nextX (prev + 1))
  have hX_strict : StrictMono X :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hnextX_ge (X j + 1))
  have hX_ge_N : ∀ j, N ≤ X j := fun j ↦ by
    induction j with
    | zero => exact hnextX_ge N
    | succ j ih => exact ih.trans (Nat.le_of_lt (hX_strict (Nat.lt_succ_self j)))
  have hX_le :
      ∀ j, (A.natCount (X j) * B.natCount (X j) : ℤ) - (Nat.cast (X j) : ℤ) ≤ (Cnat : ℤ) := by
    intro j; cases j with | zero => exact hnextX_le N | succ j => exact hnextX_le (X j + 1)
  let g : ℕ → ℕ := fun n ↦ sumRepCount A B n - 1
  have hpartial : ∀ m : ℕ, ∀ j : ℕ, m ≤ X j + 1 →
      ∑ n ∈ Finset.Ico N m, g n ≤ Cnat + N := by
    intro m j hm
    have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B (X j)
    have hNX : N ≤ X j + 1 := (hX_ge_N j).trans (Nat.le_succ _)
    have hle_sum : ∑ n ∈ Finset.Ico N (X j + 1), (g n + 1) =
        ∑ n ∈ Finset.Ico N (X j + 1), sumRepCount A B n :=
      Finset.sum_congr rfl fun n hn ↦ by
        have := hrep_ge n (Finset.mem_Ico.mp hn).1; dsimp only [g]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hle_sum
    have hIco_le : ∑ n ∈ Finset.Ico N (X j + 1), sumRepCount A B n ≤
        ∑ n ∈ Finset.range (X j + 1), sumRepCount A B n :=
      Finset.sum_le_sum_of_subset fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hle_m : ∑ n ∈ Finset.Ico N m, g n ≤ ∑ n ∈ Finset.Ico N (X j + 1), g n := by
      by_cases hmN : N ≤ m
      · exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hm)
      · simp [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hmN)]
    have hXj_le := hX_le j
    omega
  have hbound_g : ∃ n₀ ≥ N, ∀ n ≥ n₀, g n = 0 := by
    by_contra hnot_fin; push Not at hnot_fin
    have hinf_pos : ∀ K : ℕ, ∃ m : ℕ, K ≤ ∑ n ∈ Finset.Ico N m, g n := by
      intro K; induction K with
      | zero => exact ⟨N, Nat.zero_le _⟩
      | succ K ih =>
        obtain ⟨m₁, hm₁⟩ := ih
        obtain ⟨n, hn_ge, hn_pos⟩ := hnot_fin (max m₁ N) (le_max_right m₁ N)
        have hnN : N ≤ n := (le_max_right m₁ N).trans hn_ge
        refine ⟨n + 1, ?_⟩
        have hsub_erase : Finset.Ico N m₁ ⊆ (Finset.Ico N (n + 1)).erase n := fun x hx ↦ by
          rw [Finset.mem_erase, Finset.mem_Ico]; rw [Finset.mem_Ico] at hx
          exact ⟨by omega, hx.1, by omega⟩
        have h1 : ∑ x ∈ Finset.Ico N m₁, g x ≤ ∑ x ∈ (Finset.Ico N (n + 1)).erase n, g x :=
          Finset.sum_le_sum_of_subset hsub_erase
        have h2 : g n + ∑ x ∈ (Finset.Ico N (n + 1)).erase n, g x =
            ∑ x ∈ Finset.Ico N (n + 1), g x :=
          Finset.add_sum_erase _ g (Finset.mem_Ico.mpr ⟨hnN, Nat.lt_succ_self n⟩)
        omega
    obtain ⟨m, hm⟩ := hinf_pos (Cnat + N + 1)
    have hm_le : m ≤ X m + 1 := (hX_strict.id_le m).trans (Nat.le_succ _)
    have hle := hpartial m m hm_le
    omega
  obtain ⟨n₀, hn₀N, hn₀g⟩ := hbound_g
  have huniq : ∀ n ≥ n₀, sumRepCount A B n = 1 := fun n hn ↦ by
    have h1 := hrep_ge n (hn₀N.trans hn); have h0 := hn₀g n hn; dsimp only [g] at h0; omega
  have hn₀1 : 1 ≤ n₀ := hN1.trans hn₀N
  have hsum_X : ∀ j, n₀ ≤ X j + 1 →
      (∑ n ∈ Finset.range (X j + 1), (sumRepCount A B n : ℤ)) =
        (Nat.cast (X j) : ℤ) + 1 + repDefectSum A B n₀ :=
    fun j hj ↦ sum_sumRepCount_eq_of_eventually_eq_one hn₀1 huniq (Nat.sub_le_of_le_add hj)
  let M : ℕ := max Cnat (max (Cnat + (repDefectSum A B n₀).natAbs) (Cnat + n₀))
  refine ⟨n₀, hn₀1, huniq, X, M, hX_strict, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hupper := hX_le j
    have hlower : -((M : ℤ)) ≤
        (A.natCount (X j) * B.natCount (X j) : ℤ) - (Nat.cast (X j) : ℤ) := by
      have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B (X j)
      by_cases hj : n₀ ≤ X j + 1
      · have hs := hsum_X j hj
        have hge : (Nat.cast (X j) : ℤ) + 1 + repDefectSum A B n₀ ≤
            (A.natCount (X j) * B.natCount (X j) : ℤ) := by
          have : (∑ n ∈ Finset.range (X j + 1), (sumRepCount A B n : ℤ)) ≤
              (A.natCount (X j) * B.natCount (X j) : ℤ) := by
            exact_mod_cast (by omega : ∑ n ∈ Finset.range (X j + 1), sumRepCount A B n ≤
              A.natCount (X j) * B.natCount (X j))
          omega
        have : ((repDefectSum A B n₀).natAbs : ℤ) ≤ M := by
          exact_mod_cast (Nat.le_add_left (repDefectSum A B n₀).natAbs Cnat).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        omega
      · have hXM : (Nat.cast (X j) : ℤ) ≤ M := by
          exact_mod_cast (by omega : X j ≤ n₀).trans
            ((Nat.le_add_left n₀ Cnat).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hnonneg : (0 : ℤ) ≤ A.natCount (X j) * B.natCount (X j) := Int.natCast_nonneg _
        omega
    have hupperM :
        (A.natCount (X j) * B.natCount (X j) : ℤ) - (Nat.cast (X j) : ℤ) ≤ M := by
      have : Cnat ≤ M := le_max_left _ _; omega
    exact abs_le.mpr ⟨hlower, hupperM⟩
  · have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B (X j)
    have hupper := hX_le j
    by_cases hj : n₀ ≤ X j + 1
    · have hs := hsum_X j hj
      have hrectZ : (A.natCount (X j) * B.natCount (X j) : ℤ) =
          (∑ n ∈ Finset.range (X j + 1), (sumRepCount A B n : ℤ)) +
            (upperTailCount A B (X j) : ℤ) := by exact_mod_cast hrect
      have : (Cnat : ℤ) + (repDefectSum A B n₀).natAbs ≤ M := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      omega
    · have hM_n0C : Cnat + n₀ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have hAB_le : A.natCount (X j) * B.natCount (X j) ≤ X j + Cnat := by omega
      omega

end RepCounts

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive finite-complement witness: `{0}` and `Set.univ` form an additive complement pair. -/
theorem isAdditiveComplement_singleton_zero_univ :
    ({0} : Set ℕ).IsAdditiveComplement Set.univ := by
  rw [isAdditiveComplement_iff]
  exact ⟨0, fun n _ ↦ ⟨0, rfl, n, trivial, zero_add n⟩⟩

/-- Positive infinite-factor witness: `{n | Even n}` and `{0} ∪ {n | Odd n}` form an additive
complement pair with both factors infinite. -/
theorem isAdditiveComplement_even_odd :
    ({n : ℕ | Even n}).IsAdditiveComplement ({0} ∪ {n : ℕ | Odd n}) ∧
      ({n : ℕ | Even n}).Infinite ∧ ({0} ∪ {n : ℕ | Odd n} : Set ℕ).Infinite := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdditiveComplement_iff]
    refine ⟨0, fun n _ ↦ ?_⟩
    rcases Nat.even_or_odd n with hn | hn
    · exact ⟨n, hn, 0, Or.inl rfl, add_zero n⟩
    · exact ⟨0, ⟨0, rfl⟩, n, Or.inr hn, zero_add n⟩
  · rw [Set.infinite_iff_exists_gt]
    exact fun n ↦ ⟨2 * (n + 1), ⟨n + 1, by ring⟩, by omega⟩
  · rw [Set.infinite_iff_exists_gt]
    exact fun n ↦ ⟨2 * n + 1, Or.inr ⟨n, rfl⟩, by omega⟩

/-- Negative infinite-factor witness: `{n | Even n}` is not an additive complement with itself. -/
theorem not_isAdditiveComplement_even_even :
    ¬ ({n : ℕ | Even n}).IsAdditiveComplement {n : ℕ | Even n} := by
  rw [isAdditiveComplement_iff]
  rintro ⟨N, hN⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hN (2 * N + 1) (by omega)
  have heven : Even (a + b) := ha.add hb
  rw [hab] at heven
  exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N)) heven

/-- Sharpness witness: `{0}` and `Set.univ` form an additive complement pair whose counting excess
`({0}.realCount x * Set.univ.realCount x : ℝ) - x` fails to diverge to `+∞`, showing that
`A.Infinite` is essential for excess divergence. -/
theorem not_tendsto_excess_singleton_zero_univ :
    ¬ Filter.Tendsto (fun x : ℝ ↦
        (({0} : Set ℕ).realCount x * (Set.univ : Set ℕ).realCount x : ℝ) - x)
      Filter.atTop Filter.atTop := by
  intro ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (Filter.Ici_mem_atTop 2))
  obtain ⟨n, hn⟩ := exists_nat_ge N
  have hval : (({0} : Set ℕ).realCount (n : ℝ) * (Set.univ : Set ℕ).realCount (n : ℝ) : ℝ) -
      (n : ℝ) ≥ 2 := hN (n : ℝ) hn
  have hc0 : ({0} : Set ℕ).natCount n = 1 := by
    rw [natCount_def, show ({0} : Set ℕ) ∩ Set.Iic n = {0} by ext k; simp]
    simp
  rw [realCount_natCast, realCount_natCast, natCount_univ, hc0] at hval
  simp only [Nat.cast_one, one_mul, Nat.cast_add, add_sub_cancel_left] at hval
  linarith

end Witnesses

end Set

/-! ### 6. Extensions to `TauCeti.cauchyConv` -/

namespace TauCeti

section CauchyConvExt

/-- Associativity of `TauCeti.cauchyConv` over any semiring. -/
theorem cauchyConv_assoc {R : Type*} [Semiring R] (u v w : ℕ → R) :
    cauchyConv (cauchyConv u v) w = cauchyConv u (cauchyConv v w) := by
  have hmk : PowerSeries.mk (cauchyConv (cauchyConv u v) w) =
      PowerSeries.mk (cauchyConv u (cauchyConv v w)) := by
    simp [mul_assoc]
  funext n
  have hcoeff : ∀ s : ℕ → R, PowerSeries.coeff n (PowerSeries.mk s) = s n := fun s ↦ by
    simp
  have hc := congrArg (PowerSeries.coeff n) hmk
  rwa [hcoeff, hcoeff] at hc

/-- Left linearity of `TauCeti.cauchyConv` over subtraction. -/
theorem cauchyConv_sub_left {R : Type*} [Ring R] (u₁ u₂ v : ℕ → R) :
    cauchyConv (u₁ - u₂) v = cauchyConv u₁ v - cauchyConv u₂ v := by
  funext n; simp [cauchyConv_def, sub_mul, Finset.sum_sub_distrib]

/-- Right linearity of `TauCeti.cauchyConv` over subtraction. -/
theorem cauchyConv_sub_right {R : Type*} [Ring R] (u v₁ v₂ : ℕ → R) :
    cauchyConv u (v₁ - v₂) = cauchyConv u v₁ - cauchyConv u v₂ := by
  funext n; simp [cauchyConv_def, mul_sub, Finset.sum_sub_distrib]

/-- Left congruence of `TauCeti.cauchyConv` on indices `≤ n`. -/
theorem cauchyConv_congr_left {R : Type*} [AddCommMonoid R] [Mul R] {u₁ u₂ v : ℕ → R} {n : ℕ}
    (hu : ∀ j ≤ n, u₁ j = u₂ j) :
    cauchyConv u₁ v n = cauchyConv u₂ v n := by
  rw [cauchyConv_def, cauchyConv_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hu j (Nat.lt_succ_iff.mp hj)]

/-- Right congruence of `TauCeti.cauchyConv` on indices `≤ n`. -/
theorem cauchyConv_congr_right {R : Type*} [AddCommMonoid R] [Mul R] {u v₁ v₂ : ℕ → R} {n : ℕ}
    (hv : ∀ k ≤ n, v₁ k = v₂ k) :
    cauchyConv u v₁ n = cauchyConv u v₂ n := by
  rw [cauchyConv_def, cauchyConv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hv (n - j) (Nat.sub_le n j)]

/-- Convolution on the right with the constant `1` sequence yields partial sums. -/
theorem cauchyConv_const_one_right {R : Type*} [Semiring R] (u : ℕ → R) (n : ℕ) :
    cauchyConv u (fun _ ↦ (1 : R)) n = ∑ j ∈ Finset.range (n + 1), u j := by
  simp [cauchyConv_def]

/-- Convolution on the left with the constant `1` sequence yields partial sums. -/
theorem cauchyConv_const_one_left {R : Type*} [Semiring R] (v : ℕ → R) (n : ℕ) :
    cauchyConv (fun _ ↦ (1 : R)) v n = ∑ j ∈ Finset.range (n + 1), v j := by
  rw [cauchyConv_def]
  simp only [one_mul]
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Support vanishing: if `u j = 0` for `j > M` and `v k = 0` for `k ≥ N`, then
`cauchyConv u v n = 0` whenever `M + N ≤ n`. -/
theorem cauchyConv_eq_zero_of_support_le {R : Type*} [NonUnitalNonAssocSemiring R]
    {u v : ℕ → R} {M N n : ℕ}
    (hu : ∀ j > M, u j = 0) (hv : ∀ k ≥ N, v k = 0) (hn : M + N ≤ n) :
    cauchyConv u v n = 0 := by
  rw [cauchyConv_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j > M
  · simp [hu j hj]
  · simp [hv (n - j) (by omega)]

/-- Triangle-inequality bound on `cauchyConv`: if `|a k| ≤ 1` for all `k`, then
`|cauchyConv a b n| ≤ ∑ k ∈ Finset.range (n + 1), |b k|`. -/
theorem abs_cauchyConv_le_sum_abs_right {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : ℕ → R} (ha : ∀ k, |a k| ≤ 1) (n : ℕ) :
    |cauchyConv a b n| ≤ ∑ k ∈ Finset.range (n + 1), |b k| := by
  rw [cauchyConv_def]
  calc |∑ j ∈ Finset.range (n + 1), a j * b (n - j)|
      ≤ ∑ j ∈ Finset.range (n + 1), |a j * b (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (n + 1), |a j| * |b (n - j)| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul (a j) (b (n - j))
    _ ≤ ∑ j ∈ Finset.range (n + 1), 1 * |b (n - j)| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)
    _ = ∑ j ∈ Finset.range (n + 1), |b (n - j)| := by simp
    _ = ∑ k ∈ Finset.range (n + 1), |b k| := by
        refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl

end CauchyConvExt

end TauCeti
