module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Achievement Sets and Subsum Maps of Infinite Real Series

For a real sequence `u : ℕ → ℝ`, the *achievement set* (or *set of subsums*)
`PaperLib.Real.achievementSet u` is the range of the binary subsum map
`PaperLib.Real.achievementMap u : (ℕ → Bool) → ℝ` sending `ε` to
`∑' n, if ε n then u n else 0`, alongside the sequence of strict *series tails*
`PaperLib.Real.seriesTail u n = ∑' k, u (n + 1 + k)`.

This module develops the foundational analytic, order-theoretic, combinatorial, and topological
properties of series tails, subsum maps, and achievement sets:

1. **Series tails**: shift identity `PaperLib.Real.seriesTail_add`, one-step recurrence
   `PaperLib.Real.seriesTail_eq_add`, partial-sum decomposition
   `PaperLib.Real.sum_range_add_seriesTail`, vanishing at infinity
   `PaperLib.Real.tendsto_seriesTail_atTop_nhds_zero`, positivity, and monotonicity.
2. **Continuity, compactness, extrema, and midpoint symmetry**: continuity of
   `PaperLib.Real.achievementMap` on Cantor space `ℕ → Bool`, compactness/closedness/boundedness of
   `PaperLib.Real.achievementSet`, convex-hull bounds `[0, ∑' n, u n]` with `sInf` and `sSup`
   evaluations for non-negative terms, single-coordinate flip identities, and midpoint reflection
   symmetry `PaperLib.Real.sub_mem_achievementSet_iff`.
3. **Finite-prefix decompositions, permutation invariance, rearrangements, and perfectness**:
   depth-`N` shift decomposition `PaperLib.Real.achievementSet_eq_biUnion_shift`, invariance under
   permutations `ℕ ≃ ℕ` (`PaperLib.Real.achievementSet_comp_equiv`), existence of non-increasing
   rearrangements for positive summable sequences (`PaperLib.Real.exists_antitone_comp_equiv`), and
   Kakeya's perfectness theorem (`PaperLib.Real.perfect_achievementSet`).

## Main declarations

- `PaperLib.Real.seriesTail`
- `PaperLib.Real.seriesTail_eq_add`
- `PaperLib.Real.add_seriesTail_zero`
- `PaperLib.Real.sum_range_add_seriesTail`
- `PaperLib.Real.tendsto_seriesTail_atTop_nhds_zero`
- `PaperLib.Real.achievementMap`
- `PaperLib.Real.achievementSet`
- `PaperLib.Real.achievementMap_not`
- `PaperLib.Real.continuous_achievementMap`
- `PaperLib.Real.isCompact_achievementSet`
- `PaperLib.Real.isClosed_achievementSet`
- `PaperLib.Real.isBounded_achievementSet`
- `PaperLib.Real.achievementSet_subset_Icc`
- `PaperLib.Real.csInf_achievementSet`
- `PaperLib.Real.csSup_achievementSet`
- `PaperLib.Real.sub_mem_achievementSet_iff`
- `PaperLib.Real.achievementSet_eq_biUnion_shift`
- `PaperLib.Real.achievementSet_eq_union_shift_one`
- `PaperLib.Real.achievementSet_comp_equiv`
- `PaperLib.Real.exists_antitone_comp_equiv`
- `PaperLib.Real.perfect_achievementSet`
- `PaperLib.Real.not_isOpen_singleton_achievementSet`

## References

* Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar
  sets*, arXiv:2603.07575 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace PaperLib.Real

/-! ### Series tails -/

/-- The `n`-th strict tail `∑' k : ℕ, u (n + 1 + k)` of a real sequence `u : ℕ → ℝ`, summing all
terms strictly after index `n`. -/
noncomputable def seriesTail (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, u (n + 1 + k)

theorem seriesTail_def (u : ℕ → ℝ) (n : ℕ) :
    seriesTail u n = ∑' k : ℕ, u (n + 1 + k) := by
  rfl

@[simp]
theorem seriesTail_add (u : ℕ → ℝ) (N n : ℕ) :
    seriesTail (fun k ↦ u (N + k)) n = seriesTail u (N + n) := by
  simp only [seriesTail_def]
  congr 1 with k
  exact congrArg u (by omega)

private lemma summable_shift {u : ℕ → ℝ} (hu : Summable u) (m : ℕ) :
    Summable (fun k ↦ u (m + k)) := by
  have h := (_root_.summable_nat_add_iff m).mpr hu
  simpa only [Nat.add_comm] using h

/-- For a summable real sequence `u`, the `n`-th tail splits as `u (n + 1) + seriesTail u (n + 1)`.
-/
theorem seriesTail_eq_add {u : ℕ → ℝ} (hu : Summable u) (n : ℕ) :
    seriesTail u n = u (n + 1) + seriesTail u (n + 1) := by
  rw [seriesTail_def, (summable_shift hu (n + 1)).tsum_eq_zero_add]
  simp only [Nat.add_zero, seriesTail_def]
  congr 2 with k
  exact congrArg u (by omega)

/-- For a summable real sequence `u`, `u 0 + seriesTail u 0 = ∑' n, u n`. -/
theorem add_seriesTail_zero {u : ℕ → ℝ} (hu : Summable u) :
    u 0 + seriesTail u 0 = ∑' n, u n := by
  rw [hu.tsum_eq_zero_add, seriesTail_def]
  congr 2 with k
  exact congrArg u (by omega)

/-- For a summable real sequence `u` and any `n : ℕ`, the partial sum through index `n` plus
`seriesTail u n` equals the total sum `∑' k, u k`. -/
theorem sum_range_add_seriesTail {u : ℕ → ℝ} (hu : Summable u) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), u i) + seriesTail u n = ∑' k, u k := by
  rw [seriesTail_def]
  have hEq : (∑' k : ℕ, u (n + 1 + k)) = ∑' k : ℕ, u (k + (n + 1)) := by
    congr 1 with k
    exact congrArg u (by omega)
  rw [hEq]
  exact hu.sum_add_tsum_nat_add (n + 1)

/-- The strict tails `seriesTail u n` of a summable real sequence `u` converge to `0` as
`n → ∞`. -/
theorem tendsto_seriesTail_atTop_nhds_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (seriesTail u) atTop (𝓝 0) := by
  have hpart : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i) atTop (𝓝 (∑' k, u k)) :=
    hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun n ↦ (∑' k, u k) - ∑ i ∈ Finset.range (n + 1), u i) atTop
      (𝓝 ((∑' k, u k) - ∑' k, u k)) :=
    tendsto_const_nhds.sub hpart
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  linarith [sum_range_add_seriesTail hu n]

/-- If `u` has non-negative terms, every tail `seriesTail u n` is non-negative. -/
theorem seriesTail_nonneg {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k) (n : ℕ) :
    0 ≤ seriesTail u n :=
  tsum_nonneg fun k ↦ hu_nonneg (n + 1 + k)

/-- If `u` is a summable sequence of strictly positive real numbers, every tail `seriesTail u n`
is strictly positive. -/
theorem seriesTail_pos {u : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k) (hu_sum : Summable u) (n : ℕ) :
    0 < seriesTail u n := by
  rw [seriesTail_eq_add hu_sum n]
  linarith [hu_pos (n + 1), seriesTail_nonneg (fun k ↦ (hu_pos k).le) (n + 1)]

/-- If `u` is a summable sequence of non-negative real numbers, `seriesTail u` is non-increasing.
-/
theorem antitone_seriesTail {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k) (hu_sum : Summable u) :
    Antitone (seriesTail u) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [seriesTail_eq_add hu_sum n]
    linarith [hu_nonneg (n + 1)]

/-- If `u` is a summable sequence of strictly positive real numbers, `seriesTail u` is strictly
decreasing. -/
theorem strictAnti_seriesTail {u : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k) (hu_sum : Summable u) :
    StrictAnti (seriesTail u) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [seriesTail_eq_add hu_sum n]
    linarith [hu_pos (n + 1)]

/-! ### Subsum map and achievement set -/

/-- The binary subsum map sending `ε : ℕ → Bool` to `∑' n : ℕ, if ε n then u n else 0`. -/
noncomputable def achievementMap (u : ℕ → ℝ) (ε : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if ε n then u n else 0

/-- The achievement set (set of subsums) `Set.range (achievementMap u)` of a sequence `u : ℕ → ℝ`.
-/
noncomputable def achievementSet (u : ℕ → ℝ) : Set ℝ :=
  Set.range (achievementMap u)

theorem achievementMap_def (u : ℕ → ℝ) (ε : ℕ → Bool) :
    achievementMap u ε = ∑' n : ℕ, if ε n then u n else 0 := by
  rfl

theorem achievementSet_def (u : ℕ → ℝ) :
    achievementSet u = Set.range (achievementMap u) := by
  rfl

@[grind =]
theorem mem_achievementSet_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ achievementSet u ↔ ∃ ε : ℕ → Bool, achievementMap u ε = x :=
  Iff.rfl

/-- Every binary subsum value `achievementMap u ε` belongs to `achievementSet u`. -/
theorem achievementMap_mem_achievementSet (u : ℕ → ℝ) (ε : ℕ → Bool) :
    achievementMap u ε ∈ achievementSet u :=
  ⟨ε, rfl⟩

private lemma summable_ite_achievement {u : ℕ → ℝ} (hu : Summable u) (ε : ℕ → Bool) :
    Summable (fun n ↦ if ε n then u n else 0) :=
  Summable.of_norm_bounded hu.norm fun n ↦ by
    split_ifs <;> simp

@[simp, grind =]
theorem achievementMap_false (u : ℕ → ℝ) :
    achievementMap u (fun _ ↦ false) = 0 := by
  simp [achievementMap_def]

/-- Evaluating `achievementMap u` at the identically `true` sequence gives `∑' n, u n`. -/
theorem achievementMap_true {u : ℕ → ℝ} (hu : Summable u) :
    achievementMap u (fun _ ↦ true) = ∑' n, u n := by
  have h : HasSum (fun n ↦ if true then u n else 0) (∑' n, u n) := by simpa using hu.hasSum
  exact h.tsum_eq

/-- Complementing every coordinate of `ε : ℕ → Bool` reflects `achievementMap u ε` across the
midpoint `(∑' n, u n) / 2`. -/
theorem achievementMap_not {u : ℕ → ℝ} (hu : Summable u) (ε : ℕ → Bool) :
    achievementMap u (fun n ↦ !ε n) = (∑' n, u n) - achievementMap u ε := by
  have h1 := summable_ite_achievement hu ε
  have h2 := summable_ite_achievement hu (fun n ↦ !ε n)
  have hadd : achievementMap u ε + achievementMap u (fun n ↦ !ε n) = ∑' n, u n := by
    rw [achievementMap_def, achievementMap_def, ← h1.tsum_add h2]
    congr 1 with n
    cases ε n <;> simp
  linarith

/-- Evaluating `achievementMap u` at the indicator of a single index `n` yields `u n`. -/
@[simp]
theorem achievementMap_single (u : ℕ → ℝ) (n : ℕ) :
    achievementMap u (fun k ↦ decide (k = n)) = u n := by
  rw [achievementMap_def]
  simp only [decide_eq_true_eq]
  exact tsum_ite_eq n u

/-- Every individual term `u n` belongs to `achievementSet u`. -/
theorem term_mem_achievementSet (u : ℕ → ℝ) (n : ℕ) :
    u n ∈ achievementSet u :=
  ⟨fun k ↦ decide (k = n), achievementMap_single u n⟩

/-- For a summable sequence `u`, every strict tail `seriesTail u n` belongs to `achievementSet u`.
-/
theorem seriesTail_mem_achievementSet {u : ℕ → ℝ} (hu : Summable u) (n : ℕ) :
    seriesTail u n ∈ achievementSet u := by
  refine ⟨fun k ↦ decide (n + 1 ≤ k), ?_⟩
  rw [achievementMap_def]
  have hs := summable_ite_achievement hu (fun k ↦ decide (n + 1 ≤ k))
  rw [← hs.sum_add_tsum_nat_add (n + 1)]
  have hzero : (∑ i ∈ Finset.range (n + 1), if decide (n + 1 ≤ i) then u i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [Nat.not_le.mpr hi]
  rw [hzero, zero_add, seriesTail_def]
  congr 1 with k
  have hle : n + 1 ≤ k + (n + 1) := Nat.le_add_left (n + 1) k
  simp [hle, Nat.add_comm]

/-- Flipping the `k`-th coordinate of `ε` changes `achievementMap u ε` by `± u k`. -/
theorem achievementMap_update_not {u : ℕ → ℝ} (hu : Summable u) (ε : ℕ → Bool) (k : ℕ) :
    achievementMap u (Function.update ε k (!ε k)) =
      if ε k then achievementMap u ε - u k else achievementMap u ε + u k := by
  have h1 := summable_ite_achievement hu ε
  have h2 := summable_ite_achievement hu (Function.update ε k (!ε k))
  rw [achievementMap_def, achievementMap_def, h1.tsum_eq_add_tsum_ite k,
    h2.tsum_eq_add_tsum_ite k]
  have htail :
      (∑' i : ℕ, if i = k then 0 else if Function.update ε k (!ε k) i then u i else 0) =
        ∑' i : ℕ, if i = k then 0 else if ε i then u i else 0 := by
    congr 1 with i
    by_cases hik : i = k
    · simp [hik]
    · simp [hik]
  rw [htail, Function.update_self]
  cases ε k
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    ring

/-! ### Continuity, compactness, convex-hull bounds, and midpoint symmetry -/

/-- For a summable real sequence `u`, `achievementMap u : (ℕ → Bool) → ℝ` is continuous with
respect to the product topology on `ℕ → Bool`. -/
theorem continuous_achievementMap {u : ℕ → ℝ} (hu : Summable u) :
    Continuous (achievementMap u) := by
  refine continuous_tsum (fun n ↦ ?_) hu.norm (fun n ε ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then u n else 0)).comp
      (continuous_apply n)
  · split_ifs <;> simp

/-- For a summable real sequence `u`, `achievementSet u` is compact. -/
theorem isCompact_achievementSet {u : ℕ → ℝ} (hu : Summable u) :
    IsCompact (achievementSet u) :=
  isCompact_range (continuous_achievementMap hu)

/-- For a summable real sequence `u`, `achievementSet u` is closed in `ℝ`. -/
theorem isClosed_achievementSet {u : ℕ → ℝ} (hu : Summable u) :
    IsClosed (achievementSet u) :=
  (isCompact_achievementSet hu).isClosed

/-- For a summable real sequence `u`, `achievementSet u` is bounded in `ℝ`. -/
theorem isBounded_achievementSet {u : ℕ → ℝ} (hu : Summable u) :
    Bornology.IsBounded (achievementSet u) :=
  (isCompact_achievementSet hu).isBounded

/-- Zero belongs to `achievementSet u` for every real sequence `u` (via the all-false indicator). -/
theorem zero_mem_achievementSet (u : ℕ → ℝ) :
    0 ∈ achievementSet u :=
  ⟨fun _ ↦ false, achievementMap_false u⟩

@[simp]
theorem nonempty_achievementSet (u : ℕ → ℝ) :
    (achievementSet u).Nonempty :=
  ⟨0, zero_mem_achievementSet u⟩

/-- For a summable real sequence `u`, the total sum `∑' n, u n` belongs to `achievementSet u`. -/
theorem tsum_mem_achievementSet {u : ℕ → ℝ} (hu : Summable u) :
    (∑' n, u n) ∈ achievementSet u :=
  ⟨fun _ ↦ true, achievementMap_true hu⟩

/-- If `u` has non-negative terms, every subsum `achievementMap u ε` is non-negative. -/
theorem achievementMap_nonneg {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (ε : ℕ → Bool) :
    0 ≤ achievementMap u ε :=
  tsum_nonneg fun n ↦ by split_ifs <;> [exact hu_nonneg n; exact le_rfl]

/-- If `u` is a summable sequence of non-negative reals, every subsum is at most `∑' n, u n`. -/
theorem achievementMap_le_tsum {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (hu_sum : Summable u)
    (ε : ℕ → Bool) :
    achievementMap u ε ≤ ∑' n, u n :=
  (summable_ite_achievement hu_sum ε).tsum_le_tsum
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact hu_nonneg n]) hu_sum

/-- For a summable non-negative sequence `u`, `achievementSet u ⊆ Set.Icc 0 (∑' n, u n)`. -/
theorem achievementSet_subset_Icc {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (hu_sum : Summable u) :
    achievementSet u ⊆ Set.Icc 0 (∑' n, u n) := by
  rintro _ ⟨ε, rfl⟩
  exact ⟨achievementMap_nonneg hu_nonneg ε, achievementMap_le_tsum hu_nonneg hu_sum ε⟩

/-- For a non-negative sequence `u`, `sInf (achievementSet u) = 0`. -/
theorem csInf_achievementSet {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) :
    sInf (achievementSet u) = 0 := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨ε, rfl⟩; exact achievementMap_nonneg hu_nonneg ε⟩
      (zero_mem_achievementSet u)
  · refine le_csInf (nonempty_achievementSet u) ?_
    rintro _ ⟨ε, rfl⟩
    exact achievementMap_nonneg hu_nonneg ε

/-- For a summable non-negative sequence `u`, `sSup (achievementSet u) = ∑' n, u n`. -/
theorem csSup_achievementSet {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (hu_sum : Summable u) :
    sSup (achievementSet u) = ∑' n, u n := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_achievementSet u) ?_
    rintro _ ⟨ε, rfl⟩
    exact achievementMap_le_tsum hu_nonneg hu_sum ε
  · exact le_csSup ⟨∑' n, u n, fun _ hx ↦ (achievementSet_subset_Icc hu_nonneg hu_sum hx).2⟩
      (tsum_mem_achievementSet hu_sum)

/-- Midpoint reflection symmetry: for a summable real sequence `u`, `(∑' n, u n) - x` belongs to
`achievementSet u` if and only if `x` belongs to `achievementSet u`. -/
theorem sub_mem_achievementSet_iff {u : ℕ → ℝ} (hu : Summable u) {x : ℝ} :
    (∑' n, u n) - x ∈ achievementSet u ↔ x ∈ achievementSet u where
  mp := by
    rintro ⟨ε, hε⟩
    refine ⟨fun n ↦ !ε n, ?_⟩
    rw [achievementMap_not hu ε]
    linarith
  mpr := by
    rintro ⟨ε, rfl⟩
    exact ⟨fun n ↦ !ε n, achievementMap_not hu ε⟩

/-! ### Finite-prefix shift decompositions -/

/-- Splitting `achievementMap u ε` at depth `N : ℕ` into its finite prefix sum and shifted tail
subsum. -/
theorem achievementMap_eq_sum_add_shift {u : ℕ → ℝ} (hu : Summable u) (N : ℕ) (ε : ℕ → Bool) :
    achievementMap u ε =
      (∑ i : Fin N, if ε i then u i else 0) +
        achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k)) := by
  have hs := summable_ite_achievement hu ε
  rw [achievementMap_def, ← hs.sum_add_tsum_nat_add N,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if ε i then u i else 0) N, achievementMap_def]
  congr 2 with k
  rw [Nat.add_comm]

/-- Finite-prefix shift decomposition of `achievementSet u` at depth `N : ℕ`: `achievementSet u`
is the union over all `2 ^ N` binary words `w : Fin N → Bool` of translates of
`achievementSet (fun k ↦ u (N + k))`. -/
theorem achievementSet_eq_biUnion_shift {u : ℕ → ℝ} (hu : Summable u) (N : ℕ) :
    achievementSet u =
      ⋃ w : Fin N → Bool,
        (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) ''
          achievementSet (fun k ↦ u (N + k)) := by
  ext x
  simp only [mem_achievementSet_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨ε, rfl⟩
    refine ⟨fun i ↦ ε i, achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k)), ⟨_, rfl⟩, ?_⟩
    exact (achievementMap_eq_sum_add_shift hu N ε).symm
  · rintro ⟨w, _, ⟨δ, rfl⟩, rfl⟩
    let ε : ℕ → Bool := fun n ↦ if h : n < N then w ⟨n, h⟩ else δ (n - N)
    refine ⟨ε, ?_⟩
    rw [achievementMap_eq_sum_add_shift hu N ε]
    have hpre : (∑ i : Fin N, if ε i then u i else 0) = ∑ i : Fin N, if w i then u i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ε, i.isLt]
    have htail : (fun k ↦ ε (N + k)) = δ := by
      ext k
      have hnot : ¬ N + k < N := by omega
      simp [ε, hnot]
    rw [hpre, htail]

/-- Depth-`1` shift decomposition: `achievementSet u` is the union of
`achievementSet (fun k ↦ u (k + 1))` and its translate by `u 0`. -/
theorem achievementSet_eq_union_shift_one {u : ℕ → ℝ} (hu : Summable u) :
    achievementSet u =
      achievementSet (fun k ↦ u (k + 1)) ∪
        ((fun y ↦ u 0 + y) '' achievementSet (fun k ↦ u (k + 1))) := by
  have h1 := achievementSet_eq_biUnion_shift hu 1
  have hshift : (fun k ↦ u (1 + k)) = fun k ↦ u (k + 1) := by
    ext k
    rw [Nat.add_comm]
  rw [h1, hshift]
  ext x
  simp only [mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨w, y, hy, rfl⟩
    by_cases hw : w 0
    · right
      refine ⟨y, hy, ?_⟩
      simp [hw]
    · left
      simpa [hw] using hy
  · rintro (hx | ⟨y, hy, rfl⟩)
    · refine ⟨fun _ ↦ false, x, hx, ?_⟩
      simp
    · refine ⟨fun _ ↦ true, y, hy, ?_⟩
      simp

/-! ### Permutation invariance and non-increasing rearrangement -/

/-- Reindexing `ε` along `σ.symm` preserves `achievementMap`. -/
theorem achievementMap_comp_equiv {u : ℕ → ℝ} (σ : ℕ ≃ ℕ) (hu : Summable u) (ε : ℕ → Bool) :
    achievementMap (u ∘ σ) ε = achievementMap u (ε ∘ σ.symm) := by
  have hs := summable_ite_achievement hu (ε ∘ σ.symm)
  have heq : (fun n ↦ if ε n then u (σ n) else 0) =
      (fun m ↦ if (ε ∘ σ.symm) m then u m else 0) ∘ σ := by
    ext n
    simp
  rw [achievementMap_def, Function.comp_def, heq]
  exact (σ.hasSum_iff.mpr hs.hasSum).tsum_eq

/-- Reindexing a summable real sequence along any bijection `σ : ℕ ≃ ℕ` preserves its achievement
set. -/
theorem achievementSet_comp_equiv {u : ℕ → ℝ} (σ : ℕ ≃ ℕ) (hu : Summable u) :
    achievementSet (u ∘ σ) = achievementSet u := by
  ext x
  simp only [mem_achievementSet_iff]
  constructor
  · rintro ⟨ε, rfl⟩
    exact ⟨ε ∘ σ.symm, (achievementMap_comp_equiv σ hu ε).symm⟩
  · rintro ⟨ε, rfl⟩
    refine ⟨ε ∘ σ, ?_⟩
    rw [achievementMap_comp_equiv σ hu (ε ∘ σ)]
    congr 1
    ext m
    simp

section Rearrangement

private lemma finite_ge_of_tendsto_zero {u : ℕ → ℝ} (hu_zero : Tendsto u atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    {m : ℕ | c ≤ u m}.Finite := by
  have hev : ∀ᶠ m in atTop, u m < c := hu_zero.eventually (Iio_mem_nhds hc)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine (Set.finite_Iio M).subset fun m hm ↦ ?_
  by_contra hge
  exact not_lt_of_ge hm (hM m (not_lt.mp hge))

private lemma exists_max_outside {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_zero : Tendsto u atTop (𝓝 0)) (S : Finset ℕ) :
    ∃ n : ℕ, n ∉ S ∧ ∀ m : ℕ, m ∉ S → u m ≤ u n := by
  obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset S
  have hfin : {m : ℕ | m ∉ S ∧ u n₀ ≤ u m}.Finite :=
    (finite_ge_of_tendsto_zero hu_zero (hu_pos n₀)).subset fun _ h ↦ h.2
  let T : Finset ℕ := hfin.toFinset
  have hT_ne : T.Nonempty := ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, le_rfl⟩⟩
  obtain ⟨n, hnT, hn_max⟩ := Finset.exists_max_image T u hT_ne
  obtain ⟨hnS, hn₀_le⟩ := hfin.mem_toFinset.mp hnT
  refine ⟨n, hnS, fun m hmS ↦ ?_⟩
  by_cases hle : u n₀ ≤ u m
  · exact hn_max m (hfin.mem_toFinset.mpr ⟨hmS, hle⟩)
  · exact (not_le.mp hle).le.trans hn₀_le

/-- Every summable sequence of strictly positive real numbers admits a bijection `σ : ℕ ≃ ℕ`
such that `u ∘ σ` is non-increasing (`Antitone`). -/
theorem exists_antitone_comp_equiv {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) :
    ∃ σ : ℕ ≃ ℕ, Antitone (u ∘ σ) := by
  classical
  have hu_zero : Tendsto u atTop (𝓝 0) := hu_sum.tendsto_atTop_zero
  let pick : Finset ℕ → ℕ := fun S ↦ Nat.find (exists_max_outside hu_pos hu_zero S)
  have hpick_notMem (S : Finset ℕ) : pick S ∉ S :=
    (Nat.find_spec (exists_max_outside hu_pos hu_zero S)).1
  have hpick_max (S : Finset ℕ) {m : ℕ} (hm : m ∉ S) : u m ≤ u (pick S) :=
    (Nat.find_spec (exists_max_outside hu_pos hu_zero S)).2 m hm
  let used : ℕ → Finset ℕ := Nat.rec ∅ fun _ S ↦ insert (pick S) S
  let f : ℕ → ℕ := fun k ↦ pick (used k)
  have hused_succ (k : ℕ) : used (k + 1) = insert (f k) (used k) := rfl
  have hcard (k : ℕ) : (used k).card = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hused_succ, Finset.card_insert_of_notMem (hpick_notMem (used k)), ih]
  have hused_mono : Monotone used :=
    monotone_nat_of_le_succ fun k ↦ Finset.subset_insert _ _
  have hmem_used_of_lt {i j : ℕ} (hij : i < j) : f i ∈ used j :=
    hused_mono (Nat.succ_le_of_lt hij) (Finset.mem_insert_self _ _)
  have hf_inj : Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem := hmem_used_of_lt hlt
      rw [hij] at hmem
      exact absurd hmem (hpick_notMem (used j))
    · rfl
    · have hmem := hmem_used_of_lt hgt
      rw [← hij] at hmem
      exact absurd hmem (hpick_notMem (used i))
  have hf_anti : Antitone (u ∘ f) :=
    antitone_nat_of_succ_le fun k ↦ by
      refine hpick_max (used k) fun hmem ↦ ?_
      exact hpick_notMem (used (k + 1)) (Finset.mem_insert_of_mem hmem)
  have hf_surj : Surjective f := by
    intro m
    by_contra hm_not
    have hm_used (k : ℕ) : m ∉ used k := by
      induction k with
      | zero => simp [used]
      | succ k ih =>
        rw [hused_succ, Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ hm_not ⟨k, heq.symm⟩, ih⟩
    have hfin := finite_ge_of_tendsto_zero hu_zero (hu_pos m)
    let A : Finset ℕ := hfin.toFinset
    have hsub : used (A.card + 1) ⊆ A := by
      intro x hx
      have hex : ∃ i < A.card + 1, f i = x := by
        have h : ∀ n, ∀ y ∈ used n, ∃ i < n, f i = y := by
          intro n
          induction n with
          | zero => simp [used]
          | succ n ih =>
            intro y hy
            rw [hused_succ, Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact ⟨n, Nat.lt_succ_self n, rfl⟩
            · obtain ⟨i, hi, rfl⟩ := ih y hy
              exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        exact h (A.card + 1) x hx
      obtain ⟨i, _, rfl⟩ := hex
      exact hfin.mem_toFinset.mpr (hpick_max (used i) (hm_used i))
    have hle : A.card + 1 ≤ A.card := hcard (A.card + 1) ▸ Finset.card_le_card hsub
    omega
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

end Rearrangement

/-! ### Kakeya's perfectness theorem -/

/-- **Kakeya's Perfectness Theorem**: for every summable sequence `u : ℕ → ℝ` of strictly positive
real numbers, `achievementSet u` is a perfect subset of `ℝ`. -/
theorem perfect_achievementSet {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) :
    Perfect (achievementSet u) where
  isClosed := isClosed_achievementSet hu_sum
  preperfect := by
    rw [preperfect_iff_nhds]
    rintro x ⟨ε, rfl⟩ U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hev : ∀ᶠ k in atTop, u k < r := hu_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hr)
    obtain ⟨k, hk⟩ := hev.exists
    let ε' : ℕ → Bool := Function.update ε k (!ε k)
    refine ⟨achievementMap u ε', ⟨hball ?_, achievementMap_mem_achievementSet u ε'⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, achievementMap_update_not hu_sum ε k]
      have huk : 0 < u k := hu_pos k
      split_ifs <;> simp [abs_of_pos huk, abs_neg, hk]
    · rw [achievementMap_update_not hu_sum ε k]
      have huk : 0 < u k := hu_pos k
      split_ifs <;> linarith

/-- No point of `achievementSet u` is isolated in the subspace topology when `u` is a positive
summable sequence. -/
theorem not_isOpen_singleton_achievementSet {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (x : ↥(achievementSet u)) :
    ¬ IsOpen ({x} : Set ↥(achievementSet u)) := by
  intro hopen
  obtain ⟨U, hUo, hpre⟩ := isOpen_induced_iff.mp hopen
  have hxU : (x : ℝ) ∈ U := by
    have hmem : x ∈ Subtype.val ⁻¹' U := hpre.symm ▸ mem_singleton x
    exact hmem
  have hacc := (preperfect_iff_nhds.mp (perfect_achievementSet hu_pos hu_sum).preperfect)
    x.val x.property U (hUo.mem_nhds hxU)
  obtain ⟨y, ⟨hyU, hyS⟩, hy_ne⟩ := hacc
  have hy_sub : (⟨y, hyS⟩ : ↥(achievementSet u)) ∈ ({x} : Set ↥(achievementSet u)) :=
    hpre ▸ hyU
  exact hy_ne (congrArg Subtype.val (mem_singleton_iff.mp hy_sub))

end PaperLib.Real
