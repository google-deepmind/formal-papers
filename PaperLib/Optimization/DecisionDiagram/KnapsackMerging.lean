module

public import PaperLib.Optimization.DecisionDiagram.StateTransition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greedy Threshold Partitions and Knapsack Decision Diagram Merging

Greedy left-to-right sorted threshold partitions on `ℝ` and cumulative-weight dynamic-programming
compilation for `0`–`1` knapsack inequalities `g ⬝ᵥ y ≤ h`:
1. **Greedy sorted real threshold partition**: `Optimization.greedyDistancePartition` and
   `Optimization.isMaximalBoundedPartition_greedyDistancePartition`, establishing intra-cell
   diameter `≤ Q` and inter-cell witness separation `> Q` for any finite subset of `ℝ` and `0 ≤ Q`.
2. **Cumulative-weight knapsack formulation and state-merging polarity**:
   `Optimization.knapsackRecursiveFormulation`, `Optimization.minStateMerge`,
   `Optimization.maxStateMerge`, exact encoding of `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`
   under nonnegative item weights `0 ≤ g`, relaxedness of minimum-value merging (`minStateMerge`)
   under both width-bounded and greedy `Q`-distance-partitioned compilation, restrictedness of
   maximum-value merging (`maxStateMerge`), and sharp polarity counterexamples on `n = 2`,
   `g = ![2, 2]`, `h = 3`.

## Main declarations

- **Greedy sorted real threshold partition**:
  `Optimization.greedyDistancePartition`,
  `Optimization.isMaximalBoundedPartition_greedyDistancePartition`.
- **Knapsack cumulative-weight formulation and merging polarity**:
  `Optimization.knapsackRecursiveFormulation`, `Optimization.minStateMerge`,
  `Optimization.maxStateMerge`, `Optimization.minStateMerge_le`, `Optimization.le_maxStateMerge`,
  `Optimization.stateAt_knapsackRecursiveFormulation`,
  `Optimization.stateAt_last_knapsackRecursiveFormulation`,
  `Optimization.solutionSet_knapsackRecursiveFormulation`,
  `Optimization.isCompletionRelaxingMerge_minStateMerge`,
  `Optimization.isCompletionRestrictingMerge_maxStateMerge`,
  `Optimization.isRelaxedFor_compileWidthMerged_knapsack`,
  `Optimization.isRelaxedFor_compileDistanceMerged_greedy_knapsack`,
  `Optimization.isRestrictedFor_compileWidthMerged_knapsack`,
  `Optimization.isRestrictedFor_compileDistanceMerged_greedy_knapsack`,
  `Optimization.not_isRestrictedFor_minMerged_knapsack_two`,
  `Optimization.not_isRelaxedFor_maxMerged_knapsack_two`.

## References

* Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, *Network Flow Models for Robust Binary
  Optimization with Selective Adaptability*, arXiv:2403.19471 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

/-! ### Greedy sorted real threshold partition -/

section GreedyDistancePartition

private lemma of_mem_takeWhile {α : Type*} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => nomatch h
  | a :: l, h => by
    rw [List.takeWhile_cons] at h
    split_ifs at h with hpa
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact hpa
      · exact of_mem_takeWhile hmem
    · nomatch h

private lemma head_le_of_pairwise_lt :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → (hne : l ≠ []) → ∀ {v : ℝ}, v ∈ l → l.head hne ≤ v
  | [], _, hne, _, _ => absurd rfl hne
  | _ :: _, hPair, _, _, hv => by
    rcases List.mem_cons.mp hv with rfl | hvTl
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hPair).1 _ hvTl)

private noncomputable def greedyBlocks (Q : ℝ) : List ℝ → List (Finset ℝ)
  | [] => []
  | a :: tl =>
    let p : ℝ → Bool := fun x ↦ decide (x - a ≤ Q)
    (a :: tl.takeWhile p).toFinset :: greedyBlocks Q (tl.dropWhile p)
termination_by l => l.length
decreasing_by
  have hLen := congrArg List.length
    (List.takeWhile_append_dropWhile (p := fun x ↦ decide (x - a ≤ Q)) (l := tl))
  rw [List.length_append] at hLen
  simp only [List.length_cons]
  omega

private lemma greedyBlocks_spec {Q : ℝ} (hQ : 0 ≤ Q) :
    ∀ (l : List ℝ), l.Pairwise (· < ·) →
      (∀ C ∈ greedyBlocks Q l, C.Nonempty) ∧
      (greedyBlocks Q l).Nodup ∧
      (∀ C₁ ∈ greedyBlocks Q l, ∀ C₂ ∈ greedyBlocks Q l, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (greedyBlocks Q l).toFinset.biUnion id = l.toFinset ∧
      (∀ C ∈ greedyBlocks Q l, ∀ u ∈ C, ∀ v ∈ C, |u - v| ≤ Q) ∧
      (∀ C₁ ∈ greedyBlocks Q l, ∀ C₂ ∈ greedyBlocks Q l, C₁ ≠ C₂ →
        ∃ u ∈ C₁, ∃ v ∈ C₂, Q < |u - v|)
  | [], _ => by simp [greedyBlocks]
  | a :: tl, hPair => by
    let p : ℝ → Bool := fun x ↦ decide (x - a ≤ Q)
    let same := tl.takeWhile p
    let rem := tl.dropWhile p
    have hApp : same ++ rem = tl := List.takeWhile_append_dropWhile
    obtain ⟨haLt, hTlPair⟩ := List.pairwise_cons.mp hPair
    have hTlSplit : same.Pairwise (· < ·) ∧ rem.Pairwise (· < ·) ∧
        ∀ x ∈ same, ∀ y ∈ rem, x < y := by
      rw [← hApp] at hTlPair
      exact List.pairwise_append.mp hTlPair
    obtain ⟨hNeRem, hNodupRem, hDisjRem, hUnionRem, hIntraRem, hInterRem⟩ :=
      greedyBlocks_spec hQ rem hTlSplit.2.1
    let headCell : Finset ℝ := (a :: same).toFinset
    have hUnfold : greedyBlocks Q (a :: tl) = headCell :: greedyBlocks Q rem := by
      rw [greedyBlocks]
    rw [hUnfold]
    have hLtHeadRem : ∀ x ∈ headCell, ∀ y ∈ rem.toFinset, x < y := fun x hx y hy ↦ by
      rw [List.mem_toFinset] at hx hy
      rcases List.mem_cons.mp hx with rfl | hxSame
      · exact haLt y (hApp ▸ List.mem_append_right _ hy)
      · exact hTlSplit.2.2 x hxSame y hy
    have hSubRem : ∀ C ∈ greedyBlocks Q rem, C ⊆ rem.toFinset := fun C hC y hy ↦ by
      rw [← hUnionRem, Finset.mem_biUnion]
      exact ⟨C, List.mem_toFinset.mpr hC, hy⟩
    have hDisjHead : ∀ C ∈ greedyBlocks Q rem, Disjoint headCell C := fun C hC ↦
      Finset.disjoint_left.mpr fun x hxHead hxC ↦
        lt_irrefl x (hLtHeadRem x hxHead x (hSubRem C hC hxC))
    have hNotMemHead : headCell ∉ greedyBlocks Q rem := fun hMem ↦ by
      obtain ⟨w, hw⟩ := hNeRem headCell hMem
      exact Finset.disjoint_left.mp (hDisjHead headCell hMem) hw hw
    have hHeadBounds : ∀ u ∈ headCell, a ≤ u ∧ u ≤ a + Q := fun u hu ↦ by
      rw [List.mem_toFinset, List.mem_cons] at hu
      rcases hu with rfl | huSame
      · exact ⟨le_rfl, by linarith⟩
      · have hLeQ : u - a ≤ Q := decide_eq_true_eq.mp (of_mem_takeWhile (p := p) huSame)
        exact ⟨le_of_lt (haLt u (hApp ▸ List.mem_append_left _ huSame)), by linarith⟩
    have hSepHead : ∀ C ∈ greedyBlocks Q rem, ∃ u ∈ headCell, ∃ v ∈ C, Q < |u - v| := fun C hC ↦ by
      obtain ⟨v, hvC⟩ := hNeRem C hC
      have hvRem : v ∈ rem := List.mem_toFinset.mp (hSubRem C hC hvC)
      have hRemNe : rem ≠ [] := List.ne_nil_of_mem hvRem
      have hNotLe : ¬ (rem.head hRemNe - a ≤ Q) :=
        decide_eq_false_iff_not.mp (List.head_dropWhile_not p hRemNe)
      have hHeadLeV : rem.head hRemNe ≤ v := head_le_of_pairwise_lt hTlSplit.2.1 hRemNe hvRem
      refine ⟨a, List.mem_toFinset.mpr List.mem_cons_self, v, hvC, ?_⟩
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    refine ⟨fun C hC ↦ ?_, List.nodup_cons.mpr ⟨hNotMemHead, hNodupRem⟩,
      fun C₁ h₁ C₂ h₂ hne ↦ ?_, ?_, fun C hC u hu v hv ↦ ?_, fun C₁ h₁ C₂ h₂ hne ↦ ?_⟩
    · rcases List.mem_cons.mp hC with rfl | hCRem
      · exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
      · exact hNeRem C hCRem
    · rcases List.mem_cons.mp h₁ with rfl | h₁Rem <;>
        rcases List.mem_cons.mp h₂ with rfl | h₂Rem
      · exact absurd rfl hne
      · exact hDisjHead C₂ h₂Rem
      · exact (hDisjHead C₁ h₁Rem).symm
      · exact hDisjRem C₁ h₁Rem C₂ h₂Rem hne
    · rw [List.toFinset_cons, Finset.biUnion_insert, hUnionRem]; ext x
      simp only [id_eq, Finset.mem_union, List.mem_toFinset, headCell, List.mem_cons]
      rw [← hApp, List.mem_append]; tauto
    · rcases List.mem_cons.mp hC with rfl | hCRem
      · obtain ⟨hu1, hu2⟩ := hHeadBounds u hu
        obtain ⟨hv1, hv2⟩ := hHeadBounds v hv
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · exact hIntraRem C hCRem u hu v hv
    · rcases List.mem_cons.mp h₁ with rfl | h₁Rem <;>
        rcases List.mem_cons.mp h₂ with rfl | h₂Rem
      · exact absurd rfl hne
      · exact hSepHead C₂ h₂Rem
      · obtain ⟨u, hu, v, hv, hgt⟩ := hSepHead C₁ h₁Rem
        exact ⟨v, hv, u, hu, by rwa [abs_sub_comm]⟩
      · exact hInterRem C₁ h₁Rem C₂ h₂Rem hne
termination_by l => l.length
decreasing_by
  have hLen := congrArg List.length
    (List.takeWhile_append_dropWhile (p := fun x ↦ decide (x - a ≤ Q)) (l := tl))
  rw [List.length_append] at hLen; simp only [List.length_cons]; omega

/-- Greedy sorted real threshold partition `Π_Q(S)` of a finite set `S : Finset ℝ`: sorts `S` in
strictly increasing order via `S.sort (· ≤ ·)` and groups contiguous elements from left to right,
opening a new cell whenever `x - anchor > Q` relative to the current cell's minimum `anchor`. -/
noncomputable def greedyDistancePartition (Q : ℝ) (S : Finset ℝ) : Finset (Finset ℝ) :=
  (greedyBlocks Q (S.sort (· ≤ ·))).toFinset

/-- Whenever `0 ≤ Q`, `greedyDistancePartition Q S` forms a maximal `Q`-bounded partition of `S`
with respect to Euclidean absolute distance `|u - v|` on `ℝ`. -/
theorem isMaximalBoundedPartition_greedyDistancePartition {Q : ℝ} {S : Finset ℝ} (hQ : 0 ≤ Q) :
    IsMaximalBoundedPartition (fun u v : ℝ ↦ |u - v|) Q S (greedyDistancePartition Q S) := by
  have hPairLt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ (hle : _ ≤ _) (hne : _ ≠ _) ↦ lt_of_le_of_ne hle hne)
      (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  obtain ⟨hNe, _, hDisj, hUnion, hIntra, hInter⟩ := greedyBlocks_spec hQ (S.sort (· ≤ ·)) hPairLt
  have hSortFinset : (S.sort (· ≤ ·)).toFinset = S := by
    ext x; simp only [List.mem_toFinset, Finset.mem_sort]
  rw [isMaximalBoundedPartition_iff]
  exact ⟨fun C hC ↦ hNe C (List.mem_toFinset.mp hC),
    fun C₁ h₁ C₂ h₂ hne ↦ hDisj C₁ (List.mem_toFinset.mp h₁) C₂ (List.mem_toFinset.mp h₂) hne,
    by dsimp [greedyDistancePartition]; rw [hUnion, hSortFinset],
    fun C hC u hu v hv ↦ hIntra C (List.mem_toFinset.mp hC) u hu v hv,
    fun C₁ h₁ C₂ h₂ hne ↦ hInter C₁ (List.mem_toFinset.mp h₁) C₂ (List.mem_toFinset.mp h₂) hne⟩

end GreedyDistancePartition

/-! ### Knapsack cumulative-weight formulation and state-merging polarity -/

section KnapsackFormulation

/-- Cumulative-weight recursive formulation `R_{g, h}` on `ℝ` for the binary knapsack inequality
`g ⬝ᵥ y ≤ h`: starts at cumulative weight `0`, transitions via
`s ↦ s + g i * (if b then 1 else 0)`, and permits binary action `b` at stage `i` iff
`s + g i * (if b then 1 else 0) ≤ h`. -/
@[expose] noncomputable def knapsackRecursiveFormulation {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    RecursiveFormulation n ℝ where
  initState := 0
  feasibleActions i s := Finset.univ.filter fun b : Bool ↦ s + g i * (if b then 1 else 0) ≤ h
  transition i s b := s + g i * (if b then 1 else 0)

@[simp, grind =] lemma initState_knapsackRecursiveFormulation {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    (knapsackRecursiveFormulation g h).initState = 0 := rfl

@[simp, grind =] lemma transition_knapsackRecursiveFormulation {n : ℕ} (g : Fin n → ℝ) (h : ℝ)
    (i : Fin n) (s : ℝ) (b : Bool) :
    (knapsackRecursiveFormulation g h).transition i s b = s + g i * (if b then 1 else 0) := rfl

@[simp, grind =] lemma mem_feasibleActions_knapsackRecursiveFormulation_iff {n : ℕ}
    {g : Fin n → ℝ} {h : ℝ} {i : Fin n} {s : ℝ} {b : Bool} :
    b ∈ (knapsackRecursiveFormulation g h).feasibleActions i s ↔
      s + g i * (if b then 1 else 0) ≤ h := by
  simp only [knapsackRecursiveFormulation, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Minimum-value state-merging operator `μ_min(M) = min M` on nonempty finite subsets of `ℝ`
(defaulting to `0` on `∅`). -/
@[expose] noncomputable def minStateMerge (M : Finset ℝ) : ℝ :=
  if hM : M.Nonempty then M.min' hM else 0

lemma minStateMerge_def (M : Finset ℝ) :
    minStateMerge M = if hM : M.Nonempty then M.min' hM else 0 := rfl

@[simp, grind =] lemma minStateMerge_of_nonempty {M : Finset ℝ} (hM : M.Nonempty) :
    minStateMerge M = M.min' hM := by
  rw [minStateMerge_def, dite_eq_left_of_eq_true (eq_true hM)]

@[simp, grind =] lemma minStateMerge_empty : minStateMerge ∅ = 0 := rfl

/-- `minStateMerge M` lower-bounds every element `s ∈ M`. -/
theorem minStateMerge_le {M : Finset ℝ} {s : ℝ} (hs : s ∈ M) : minStateMerge M ≤ s := by
  have hM : M.Nonempty := ⟨s, hs⟩
  rw [minStateMerge_def, dite_eq_left_of_eq_true (eq_true hM)]
  exact M.min'_le s hs

/-- Maximum-value state-merging operator `μ_max(M) = max M` on nonempty finite subsets of `ℝ`
(defaulting to `0` on `∅`). -/
@[expose] noncomputable def maxStateMerge (M : Finset ℝ) : ℝ :=
  if hM : M.Nonempty then M.max' hM else 0

lemma maxStateMerge_def (M : Finset ℝ) :
    maxStateMerge M = if hM : M.Nonempty then M.max' hM else 0 := rfl

@[simp, grind =] lemma maxStateMerge_of_nonempty {M : Finset ℝ} (hM : M.Nonempty) :
    maxStateMerge M = M.max' hM := by
  rw [maxStateMerge_def, dite_eq_left_of_eq_true (eq_true hM)]

@[simp, grind =] lemma maxStateMerge_empty : maxStateMerge ∅ = 0 := rfl

/-- `maxStateMerge M` upper-bounds every element `s ∈ M`. -/
theorem le_maxStateMerge {M : Finset ℝ} {s : ℝ} (hs : s ∈ M) : s ≤ maxStateMerge M := by
  rw [maxStateMerge_of_nonempty ⟨s, hs⟩]; exact M.le_max' s hs

/-- At layer `k`, the cumulative weight along `knapsackRecursiveFormulation g h` equals the partial
sum `∑ i with i.castSucc < k, g i * bitsToRealVec b i`. -/
theorem stateAt_knapsackRecursiveFormulation {n : ℕ} (g : Fin n → ℝ) (h : ℝ) (b : Fin n → Bool)
    (k : Fin (n + 1)) : (knapsackRecursiveFormulation g h).stateAt b k =
      ∑ i : Fin n with i.castSucc < k, g i * bitsToRealVec b i := by
  refine Fin.induction (by simp) (fun j ih ↦ ?_) k
  rw [RecursiveFormulation.stateAt_succ, ih, transition_knapsackRecursiveFormulation]
  have hSplit : (Finset.univ.filter fun i : Fin n ↦ i.castSucc < j.succ) =
      insert j (Finset.univ.filter fun i : Fin n ↦ i.castSucc < j.castSucc) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]; exact le_iff_eq_or_lt
  have hNotMem : j ∉ Finset.univ.filter (fun i : Fin n ↦ i.castSucc < j.castSucc) := by simp
  rw [hSplit, Finset.sum_insert hNotMem, bitsToRealVec_apply, add_comm]

/-- At the terminal layer `Fin.last n`, the cumulative knapsack state equals
`g ⬝ᵥ bitsToRealVec b`. -/
theorem stateAt_last_knapsackRecursiveFormulation {n : ℕ} (g : Fin n → ℝ) (h : ℝ)
    (b : Fin n → Bool) :
    (knapsackRecursiveFormulation g h).stateAt b (Fin.last n) = g ⬝ᵥ bitsToRealVec b := by
  rw [stateAt_knapsackRecursiveFormulation]
  have hAll : (Finset.univ.filter fun i : Fin n ↦ i.castSucc < Fin.last n) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact i.castSucc_lt_last
  rw [hAll]; rfl

/-- Whenever `0 ≤ g` and `(1 ≤ n ∨ 0 ≤ h)`, the solution set of `knapsackRecursiveFormulation g h`
coincides with `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
theorem solutionSet_knapsackRecursiveFormulation {n : ℕ} {g : Fin n → ℝ} (hg : 0 ≤ g) {h : ℝ}
    (hn : 1 ≤ n ∨ 0 ≤ h) : (knapsackRecursiveFormulation g h).solutionSet =
      {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  let R := knapsackRecursiveFormulation g h
  ext y; simp only [RecursiveFormulation.mem_solutionSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hbFeas, rfl⟩
    refine ⟨isBinaryVec_bitsToRealVec b, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hnPos
    · rcases hn with h1 | hh0
      · omega
      · have hZero : g ⬝ᵥ bitsToRealVec b = 0 := by simp [dotProduct]
        linarith
    · let lastIdx : Fin n := ⟨n - 1, by omega⟩
      have hSuccLast : lastIdx.succ = Fin.last n :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last, lastIdx]; omega)
      have hAct := (R.isFeasibleBits_iff_forall b).mp hbFeas lastIdx
      rw [mem_feasibleActions_knapsackRecursiveFormulation_iff] at hAct
      have hEq : R.stateAt b lastIdx.castSucc + g lastIdx * (if b lastIdx then 1 else 0) =
          g ⬝ᵥ bitsToRealVec b := by
        rw [← transition_knapsackRecursiveFormulation g h, ← R.stateAt_succ b lastIdx, hSuccLast,
          stateAt_last_knapsackRecursiveFormulation]
      linarith
  · rintro ⟨hyBin, hDot⟩
    obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec hyBin
    refine ⟨b, (R.isFeasibleBits_iff_forall b).mpr fun i ↦ ?_, rfl⟩
    rw [mem_feasibleActions_knapsackRecursiveFormulation_iff,
      ← transition_knapsackRecursiveFormulation g h, ← R.stateAt_succ b i]
    have hLeLast : R.stateAt b i.succ ≤ R.stateAt b (Fin.last n) := by
      rw [stateAt_knapsackRecursiveFormulation, stateAt_knapsackRecursiveFormulation]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
        mul_nonneg (hg j) (by rcases isBinaryVec_bitsToRealVec b j with h | h <;> linarith)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact j.castSucc_lt_last
    rw [stateAt_last_knapsackRecursiveFormulation] at hLeLast
    exact hLeLast.trans hDot

private lemma knapsack_antitone {n : ℕ} (g : Fin n → ℝ) (h : ℝ) (i : Fin n) ⦃s' s : ℝ⦄
    (hle : s' ≤ s) :
    (knapsackRecursiveFormulation g h).feasibleActions i s ⊆
        (knapsackRecursiveFormulation g h).feasibleActions i s' ∧
      ∀ b : Bool, (knapsackRecursiveFormulation g h).transition i s' b ≤
        (knapsackRecursiveFormulation g h).transition i s b :=
  ⟨fun _ hb ↦ by rw [mem_feasibleActions_knapsackRecursiveFormulation_iff] at hb ⊢; linarith,
    fun _ ↦ by simp only [transition_knapsackRecursiveFormulation]; linarith⟩

/-- Minimum-value merging `minStateMerge` is completion-relaxing for
`knapsackRecursiveFormulation g h`. -/
theorem isCompletionRelaxingMerge_minStateMerge {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    IsCompletionRelaxingMerge (knapsackRecursiveFormulation g h) minStateMerge :=
  isCompletionRelaxingMerge_of_antitone (knapsackRecursiveFormulation g h)
    (knapsack_antitone g h) (fun _ _ _ hs ↦ minStateMerge_le hs)

/-- Maximum-value merging `maxStateMerge` is completion-restricting for
`knapsackRecursiveFormulation g h`. -/
theorem isCompletionRestrictingMerge_maxStateMerge {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    IsCompletionRestrictingMerge (knapsackRecursiveFormulation g h) maxStateMerge :=
  isCompletionRestrictingMerge_of_antitone (knapsackRecursiveFormulation g h)
    (knapsack_antitone g h) (fun _ _ _ hs ↦ le_maxStateMerge hs)

/-- Width-bounded merged compilation of `knapsackRecursiveFormulation g h` under `minStateMerge`
yields a relaxed decision diagram for `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
theorem isRelaxedFor_compileWidthMerged_knapsack {n : ℕ} {g : Fin n → ℝ} {h : ℝ} (W : ℕ)
    (selectExcess : ∀ S : Finset ℝ, W < S.card →
      {M : Finset ℝ // M ⊆ S ∧ M.card = S.card - W + 1})
    (hg : 0 ≤ g) (hn : 1 ≤ n ∨ 0 ≤ h) :
    ((knapsackRecursiveFormulation g h).compileWidthMerged W selectExcess
      minStateMerge).IsRelaxedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact (knapsackRecursiveFormulation g h).isRelaxedFor_compileWidthMerged W selectExcess
    (isCompletionRelaxingMerge_minStateMerge g h)

/-- Greedy `Q`-distance-partitioned compilation of `knapsackRecursiveFormulation g h` under
`minStateMerge` (`0 ≤ Q`) yields a relaxed decision diagram for
`{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
theorem isRelaxedFor_compileDistanceMerged_greedy_knapsack {n : ℕ} {g : Fin n → ℝ} {h : ℝ} {Q : ℝ}
    (hg : 0 ≤ g) (hn : 1 ≤ n ∨ 0 ≤ h) (hQ : 0 ≤ Q) :
    ((knapsackRecursiveFormulation g h).compileDistanceMerged (greedyDistancePartition Q)
      minStateMerge).IsRelaxedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact (knapsackRecursiveFormulation g h).isRelaxedFor_compileDistanceMerged
    (fun S ↦ (isMaximalBoundedPartition_greedyDistancePartition hQ).biUnion_eq.symm.subset)
    (isCompletionRelaxingMerge_minStateMerge g h)

/-- Width-bounded merged compilation of `knapsackRecursiveFormulation g h` under `maxStateMerge`
yields a restricted decision diagram for `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
theorem isRestrictedFor_compileWidthMerged_knapsack {n : ℕ} {g : Fin n → ℝ} {h : ℝ} (W : ℕ)
    (selectExcess : ∀ S : Finset ℝ, W < S.card →
      {M : Finset ℝ // M ⊆ S ∧ M.card = S.card - W + 1})
    (hg : 0 ≤ g) (hn : 1 ≤ n ∨ 0 ≤ h) :
    ((knapsackRecursiveFormulation g h).compileWidthMerged W selectExcess
      maxStateMerge).IsRestrictedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact (knapsackRecursiveFormulation g h).isRestrictedFor_compileWidthMerged W selectExcess
    (isCompletionRestrictingMerge_maxStateMerge g h)

/-- Greedy `Q`-distance-partitioned compilation of `knapsackRecursiveFormulation g h` under
`maxStateMerge` yields a restricted decision diagram for
`{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
theorem isRestrictedFor_compileDistanceMerged_greedy_knapsack {n : ℕ} {g : Fin n → ℝ} {h : ℝ}
    (Q : ℝ) (hg : 0 ≤ g) (hn : 1 ≤ n ∨ 0 ≤ h) :
    ((knapsackRecursiveFormulation g h).compileDistanceMerged (greedyDistancePartition Q)
      maxStateMerge).IsRestrictedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact (knapsackRecursiveFormulation g h).isRestrictedFor_compileDistanceMerged
    (greedyDistancePartition Q) (isCompletionRestrictingMerge_maxStateMerge g h)

/-! #### Sharpness of knapsack minimum/maximum merging polarity (`n = 2`, `g = ![2, 2]`, `h = 3`) -/

private lemma rawNextStates_zero_knapsack_two :
    (knapsackRecursiveFormulation (![2, 2] : Fin 2 → ℝ) 3).rawNextStates 0 {0} = {0, 2} := by
  ext t
  simp only [RecursiveFormulation.mem_rawNextStates_iff, Finset.mem_singleton, exists_eq_left,
    mem_feasibleActions_knapsackRecursiveFormulation_iff, transition_knapsackRecursiveFormulation,
    Finset.mem_insert, Matrix.cons_val_zero]
  exact ⟨fun ⟨b, _, hb⟩ ↦ by subst hb; cases b <;> norm_num,
    fun h ↦ h.elim (fun ht ↦ by subst ht; exact ⟨false, by norm_num, by norm_num⟩)
      (fun ht ↦ by subst ht; exact ⟨true, by norm_num, by norm_num⟩)⟩

private lemma card_pair_zero_two : 1 < ({0, 2} : Finset ℝ).card := by
  rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 2)]; exact Nat.one_lt_two

/-- Sharpness of `minStateMerge` polarity on `n = 2`, `g = ![2, 2]`, `h = 3`: merging the
layer-`1` state set `{0, 2}` at width `W = 1` under `minStateMerge` admits the infeasible vector
`![1, 1] ∉ {y | IsBinaryVec y ∧ ![2, 2] ⬝ᵥ y ≤ 3}`, so the compiled diagram is not restricted. -/
theorem not_isRestrictedFor_minMerged_knapsack_two :
    let R := knapsackRecursiveFormulation (![2, 2] : Fin 2 → ℝ) 3
    let D := R.compileWidthMerged 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩) minStateMerge
    (![1, 1] : Fin 2 → ℝ) ∈ D.solutionSet ∧
      (![1, 1] : Fin 2 → ℝ) ∉ {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} ∧
      ¬ D.IsRestrictedFor {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} := by
  dsimp only
  let R := knapsackRecursiveFormulation (![2, 2] : Fin 2 → ℝ) 3
  have hVec : (![1, 1] : Fin 2 → ℝ) = bitsToRealVec ![true, true] := by
    funext i; fin_cases i <;> rfl
  have hCard : 1 < (R.rawNextStates 0 {R.initState}).card := by
    change 1 < (R.rawNextStates 0 {0}).card
    rw [rawNextStates_zero_knapsack_two]; exact card_pair_zero_two
  have hMin : minStateMerge ({0, 2} : Finset ℝ) = 0 := by
    refine le_antisymm (minStateMerge_le (by simp)) ?_
    rw [minStateMerge_of_nonempty ⟨0, by simp⟩]
    refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hx2]; norm_num
  have hMemSol : (![1, 1] : Fin 2 → ℝ) ∈
      (R.compileWidthMerged 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩)
        minStateMerge).solutionSet := by
    rw [hVec, R.bitsToRealVec_mem_solutionSet_compileWidthMerged_one_two_iff _
      (fun _ _ ↦ rfl) minStateMerge hCard]
    change true ∈ R.feasibleActions 0 0 ∧
      true ∈ R.feasibleActions 1 (minStateMerge (R.rawNextStates 0 {0}))
    rw [rawNextStates_zero_knapsack_two, hMin]
    simp only [R, mem_feasibleActions_knapsackRecursiveFormulation_iff]
    norm_num
  have hNotFeas :
      (![1, 1] : Fin 2 → ℝ) ∉
        {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} := by
    simp only [Set.mem_ofPred_eq, not_and]; intro _
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨hMemSol, hNotFeas,
    fun hRestr ↦ hNotFeas (DecisionDiagram.isRestrictedFor_iff.mp hRestr hMemSol)⟩

/-- Sharpness of `maxStateMerge` polarity on `n = 2`, `g = ![2, 2]`, `h = 3`: merging the
layer-`1` state set `{0, 2}` at width `W = 1` under `maxStateMerge` omits the feasible vector
`![0, 1] ∈ {y | IsBinaryVec y ∧ ![2, 2] ⬝ᵥ y ≤ 3}`, so the compiled diagram is not relaxed. -/
theorem not_isRelaxedFor_maxMerged_knapsack_two :
    let R := knapsackRecursiveFormulation (![2, 2] : Fin 2 → ℝ) 3
    let D := R.compileWidthMerged 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩) maxStateMerge
    (![0, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} ∧
      (![0, 1] : Fin 2 → ℝ) ∉ D.solutionSet ∧
      ¬ D.IsRelaxedFor {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} := by
  dsimp only
  let R := knapsackRecursiveFormulation (![2, 2] : Fin 2 → ℝ) 3
  have hFeas :
      (![0, 1] : Fin 2 → ℝ) ∈
        {y : Fin 2 → ℝ | IsBinaryVec y ∧ (![2, 2] : Fin 2 → ℝ) ⬝ᵥ y ≤ 3} := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> [exact isBinary_zero; exact isBinary_one]
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hVec : (![0, 1] : Fin 2 → ℝ) = bitsToRealVec ![false, true] := by
    funext i; fin_cases i <;> rfl
  have hCard : 1 < (R.rawNextStates 0 {R.initState}).card := by
    change 1 < (R.rawNextStates 0 {0}).card
    rw [rawNextStates_zero_knapsack_two]; exact card_pair_zero_two
  have hMax : maxStateMerge ({0, 2} : Finset ℝ) = 2 := by
    refine le_antisymm ?_ (le_maxStateMerge (by simp))
    rw [maxStateMerge_of_nonempty ⟨2, by simp⟩]
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · norm_num
    · rw [Finset.mem_singleton.mp hx2]
  have hNotMemSol : (![0, 1] : Fin 2 → ℝ) ∉
      (R.compileWidthMerged 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩)
        maxStateMerge).solutionSet := by
    rw [hVec, R.bitsToRealVec_mem_solutionSet_compileWidthMerged_one_two_iff _
      (fun _ _ ↦ rfl) maxStateMerge hCard]
    rintro ⟨_, hb1⟩
    change true ∈ R.feasibleActions 1 (maxStateMerge (R.rawNextStates 0 {0})) at hb1
    rw [rawNextStates_zero_knapsack_two, hMax,
      mem_feasibleActions_knapsackRecursiveFormulation_iff] at hb1
    simp only [Matrix.cons_val_one] at hb1; norm_num at hb1
  exact ⟨hFeas, hNotMemSol,
    fun hRelax ↦ hNotMemSol (DecisionDiagram.isRelaxedFor_iff.mp hRelax hFeas)⟩

end KnapsackFormulation

end Optimization
