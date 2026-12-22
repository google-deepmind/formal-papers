module

public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.Probability.SpikedSampleCovariance.WalkCounting

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spanning-Tree Depth and Potential Step Bounds for Canonical Closed Walks

This module provides step-classification and spanning-tree depth invariants on
`ProbabilityTheory.CanonWalk` (from `PaperLib.Probability.SpikedSampleCovariance.WalkCounting`),
bounding the number of canonical closed walks `cw : CanonWalk m v` (`v = m + 1 - k`) with a
prescribed first-visit step set `I` (`|I| = v - 1 = m - k`) and `e = m - r` distinct undirected
edges (`0 ≤ r ≤ k`):

1. **Exact `(v, e)` potential bound**: `v - 1 ≤ e ≤ m`, and the set of non-forced (`isFreeStep'`)
   steps has cardinality at most `3 * k + r` and is disjoint from `I`.
2. **Spanning-tree depth balance when `e = v - 1` (`k = r`)**: every undirected edge of `cw` is a
   first-visit tree edge `{treeParent z, z}`, so `treeDepth` changes by `±1` at every step; hence
   `m` steps are downward (including all `v - 1` `TypeI` steps, leaving `m - (v - 1) = r`
   non-`TypeI` downward steps) and `m` steps are upward (where `w(s + 1) = treeParent(w(s))` is
   uniquely determined).
3. **Completion cardinality bound (`card_canonWalk_of_typeI_set_le`)**: at most
   `walkCompletionBound m k r` canonical walks share a fixed `TypeI` set `I` of size `m - k` and
   edge count `m - r`.

## Main declarations

* `ProbabilityTheory.canonStepEdge`, `ProbabilityTheory.canonEdgeCard`: undirected step edges and
  distinct-edge count of `CanonWalk m v`, with `canonEdgeCard_zero` and
  `canonEdgeCard_le_one_of_two`.
* `ProbabilityTheory.isCanonTypeI`: first-visit step predicate on `CanonWalk m v`.
* `ProbabilityTheory.walkCompletionBound`: combinatorial completion count `(m + r).choose r *
  (v - 1) ^ r` (`k = r`) vs `∑_{f=0}^{min (m + k) (3 * k + r)} (m + k).choose f * (v - 1) ^ f`
  (`k ≠ r`), with `walkCompletionBound_self`.
* `ProbabilityTheory.pair_min_max_eq_iff_symm`, `ProbabilityTheory.canonWalk_typeI_card_eq`,
  `ProbabilityTheory.canonWalk_edge_bounds`, `ProbabilityTheory.card_canonWalk_of_typeI_set_le`:
  unordered-pair equality, first-visit count, edge-count bounds, and completion cardinality bound.

## References

* Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng, *Sampling-Based Methods for Multi-Block
  Optimization Problems over Transport Polytopes*, arXiv:2306.16763 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

section CanonWalkTree

/-- Undirected edge traversed at step `s` of `cw : CanonWalk m v`. -/
@[expose] def canonStepEdge {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Fin v × Fin v :=
  (min (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩),
   max (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩))

/-- Unfolding lemma for `canonStepEdge`. -/
theorem canonStepEdge_def {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    canonStepEdge cw s =
      (min (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩),
       max (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩)) := rfl

/-- Number of distinct undirected edges traversed by `cw : CanonWalk m v`. -/
@[expose] def canonEdgeCard {m v : ℕ} (cw : CanonWalk m v) : ℕ :=
  (Finset.image (canonStepEdge cw) Finset.univ).card

/-- Unfolding lemma for `canonEdgeCard`. -/
theorem canonEdgeCard_def {m v : ℕ} (cw : CanonWalk m v) :
    canonEdgeCard cw = (Finset.image (canonStepEdge cw) Finset.univ).card := rfl

/-- A canonical walk of length `0` traverses `0` edges. -/
@[simp] theorem canonEdgeCard_zero {v : ℕ} (cw : CanonWalk 0 v) :
    canonEdgeCard cw = 0 := by
  simp [canonEdgeCard_def]

/-- On `v = 2` vertices, any `CanonWalk` traverses at most `1` distinct undirected edge `{0, 1}`. -/
theorem canonEdgeCard_le_one_of_two {m : ℕ} (cw : CanonWalk m 2) :
    canonEdgeCard cw ≤ 1 := by
  rw [canonEdgeCard_def]
  have hsub : Finset.image (canonStepEdge cw) Finset.univ ⊆ {(0, 1)} := by
    intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    rw [canonStepEdge_def, Finset.mem_singleton]
    have hne : cw.w ⟨s.val, by omega⟩ ≠ cw.w ⟨s.val + 1, by omega⟩ := cw.ne_succ s
    let a : Fin 2 := cw.w ⟨s.val, by omega⟩
    let b : Fin 2 := cw.w ⟨s.val + 1, by omega⟩
    have hne_val : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
    have ha : a.val < 2 := a.isLt
    have hb : b.val < 2 := b.isLt
    change (min a b, max a b) = (0, 1)
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (min a b).val = 0
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]; have : a.val ≤ b.val := hab; omega
      · rw [min_eq_right hba]; have : b.val ≤ a.val := hba; omega
    · change (max a b).val = 1
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; have : a.val ≤ b.val := hab; omega
      · rw [max_eq_left hba]; have : b.val ≤ a.val := hba; omega
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Predicate that step `s` of `cw : CanonWalk m v` discovers a vertex for the first time. -/
@[expose] def isCanonTypeI {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  ∀ r : Fin (2 * m), r.val ≤ s.val → cw.w ⟨r.val, by omega⟩ ≠ cw.w ⟨s.val + 1, by omega⟩

/-- Unfolding characterization of `isCanonTypeI`. -/
theorem isCanonTypeI_def {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    isCanonTypeI cw s ↔
      ∀ r : Fin (2 * m), r.val ≤ s.val → cw.w ⟨r.val, by omega⟩ ≠ cw.w ⟨s.val + 1, by omega⟩ :=
  Iff.rfl

/-- Decidability of `isCanonTypeI`. -/
instance instDecidableIsCanonTypeI {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isCanonTypeI cw s) := Fintype.decidableForallFintype

/-- Number of canonical walk completions given a fixed `isCanonTypeI` set of size `v - 1`
(`v = m + 1 - k`) and `e = m - r` distinct edges: `(m + r).choose r * (v - 1) ^ r` when `k = r`
(tree graph), and `∑_{f = 0}^{min (m + k) (3 * k + r)} (m + k).choose f * (v - 1) ^ f` when
`k > r`. -/
@[expose] def walkCompletionBound (m k r : ℕ) : ℕ :=
  let v := m + 1 - k
  if k = r then
    (m + r).choose r * (v - 1) ^ r
  else
    ∑ f ∈ Finset.range (min (m + k) (3 * k + r) + 1), (m + k).choose f * (v - 1) ^ f

/-- Unfolding lemma for `walkCompletionBound`. -/
theorem walkCompletionBound_def (m k r : ℕ) :
    walkCompletionBound m k r =
      let v := m + 1 - k
      if k = r then
        (m + r).choose r * (v - 1) ^ r
      else
        ∑ f ∈ Finset.range (min (m + k) (3 * k + r) + 1), (m + k).choose f * (v - 1) ^ f := rfl

/-- Tree-case evaluation (`k = r`) of `walkCompletionBound`. -/
@[simp] theorem walkCompletionBound_self (m r : ℕ) :
    walkCompletionBound m r r = (m + r).choose r * (m - r) ^ r := by
  simp only [walkCompletionBound_def, ↓reduceIte]
  rw [show m + 1 - r - 1 = m - r by omega]

private def prefixCount' {m v : ℕ} (cw : CanonWalk m v) (t : ℕ) (e : Fin v × Fin v) : ℕ :=
  (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < t ∧ canonStepEdge cw s = e)).card

private def singleDeg' {m v : ℕ} (cw : CanonWalk m v) (t : ℕ) (x : Fin v) : ℕ :=
  (Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount' cw t (min x y, max x y) = 1)).card

private def walkPotential' {m v : ℕ} (cw : CanonWalk m v) (t : Fin (2 * m + 1)) : ℕ :=
  (∑ x ∈ Finset.univ.erase (cw.w t), (singleDeg' cw t.val x - 2)) +
    (singleDeg' cw t.val (cw.w t) - 1)

private def isTypeC' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  ¬ isCanonTypeI cw s ∧ prefixCount' cw s.val (canonStepEdge cw s) = 0

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isTypeC' cw s) := instDecidableAnd

private def isTypeS' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  prefixCount' cw s.val (canonStepEdge cw s) = 1

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isTypeS' cw s) := Nat.decEq _ _

private def isTypeR' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  2 ≤ prefixCount' cw s.val (canonStepEdge cw s)

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isTypeR' cw s) := Nat.decLe _ _

private def isTypeSGe2' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  isTypeS' cw s ∧ 2 ≤ singleDeg' cw s.val (cw.w ⟨s.val, by omega⟩)

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isTypeSGe2' cw s) := instDecidableAnd

private def isFreeStep' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  isTypeC' cw s ∨ isTypeR' cw s ∨ isTypeSGe2' cw s

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isFreeStep' cw s) := instDecidableOr

/-- Two unordered pairs represented as `(min · ·, max · ·)` in a linear order are equal if and only
if their entries match directly or after swapping. -/
theorem pair_min_max_eq_iff_symm {α : Type*} [LinearOrder α] {a b c d : α} :
    (min a b, max a b) = (min c d, max c d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h1 : min a b = min c d := congrArg Prod.fst h
    have h2 : max a b = max c d := congrArg Prod.snd h
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at h1
      rw [max_eq_right hab, max_eq_right hcd] at h2; exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hab, min_eq_right hdc] at h1
      rw [max_eq_right hab, max_eq_left hdc] at h2; exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hba, min_eq_left hcd] at h1
      rw [max_eq_left hba, max_eq_right hcd] at h2; exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hba, min_eq_right hdc] at h1
      rw [max_eq_left hba, max_eq_left hdc] at h2; exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [min_comm, max_comm]

private lemma prefixCount_succ_eq' {m v : ℕ} (cw : CanonWalk m v)
    (s : Fin (2 * m)) (e : Fin v × Fin v) :
    prefixCount' cw (s.val + 1) e =
      prefixCount' cw s.val e + if canonStepEdge cw s = e then 1 else 0 := by
  unfold prefixCount'
  have hsplit : Finset.univ.filter (fun r : Fin (2 * m) ↦
        r.val < s.val + 1 ∧ canonStepEdge cw r = e) =
      (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < s.val ∧ canonStepEdge cw r = e)) ∪
      (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = s.val ∧ canonStepEdge cw r = e)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : canonStepEdge cw r = e <;> simp [h]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < s.val ∧ canonStepEdge cw r = e))
      (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = s.val ∧ canonStepEdge cw r = e)) := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]; congr 1
  by_cases he : canonStepEdge cw s = e
  · simp only [he, ↓reduceIte]
    have hsing : Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = s.val ∧ canonStepEdge cw r = e) =
        {s} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext h1, fun h ↦ by subst h; exact ⟨rfl, he⟩⟩
    rw [hsing, Finset.card_singleton]
  · simp only [he, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, h2⟩ ↦ ?_)
    exact he (by rwa [Fin.ext h1] at h2)

private lemma singleDeg_zero_of_typeI' {m v : ℕ} (cw : CanonWalk m v) {s : Fin (2 * m)}
    (hI : isCanonTypeI cw s) :
    prefixCount' cw s.val (canonStepEdge cw s) = 0 ∧
      singleDeg' cw s.val (cw.w ⟨s.val + 1, by omega⟩) = 0 := by
  have hno : ∀ (r : Fin (2 * m)), r.val < s.val → ∀ y : Fin v,
      canonStepEdge cw r ≠
        (min (cw.w ⟨s.val + 1, by omega⟩) y, max (cw.w ⟨s.val + 1, by omega⟩) y) := by
    intro r hr y heq
    rcases pair_min_max_eq_iff_symm.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hI r hr.le h1
    · exact hI ⟨r.val + 1, by omega⟩ (show r.val + 1 ≤ s.val by omega) h2
  refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, heq⟩ ↦ ?_),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ ⟨_, h1⟩ ↦ ?_)⟩
  · exact hno r hr (cw.w ⟨s.val, by omega⟩) (heq.trans (Prod.ext (min_comm _ _) (max_comm _ _)))
  · have h0 : prefixCount' cw s.val
        (min (cw.w ⟨s.val + 1, by omega⟩) y, max (cw.w ⟨s.val + 1, by omega⟩) y) = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, heq⟩ ↦ hno r hr y heq)
    omega

private lemma singleDeg_succ_other' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m))
    {x : Fin v} (hx1 : x ≠ cw.w ⟨s.val, by omega⟩) (hx2 : x ≠ cw.w ⟨s.val + 1, by omega⟩) :
    singleDeg' cw (s.val + 1) x = singleDeg' cw s.val x := by
  unfold singleDeg'; congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [prefixCount_succ_eq']
  have hne : canonStepEdge cw s ≠ (min x y, max x y) := fun h ↦ by
    rcases pair_min_max_eq_iff_symm.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hx1 h1.symm
    · exact hx2 h2.symm
  simp [hne]

private lemma singleDeg_succ_endpoint' {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m))
    {x y₀ : Fin v} (hxy : (min x y₀, max x y₀) = canonStepEdge cw s) (hne : y₀ ≠ x) :
    (prefixCount' cw s.val (canonStepEdge cw s) = 0 →
      singleDeg' cw (s.val + 1) x = singleDeg' cw s.val x + 1) ∧
    (prefixCount' cw s.val (canonStepEdge cw s) = 1 →
      1 ≤ singleDeg' cw s.val x ∧
      singleDeg' cw (s.val + 1) x = singleDeg' cw s.val x - 1) ∧
    (2 ≤ prefixCount' cw s.val (canonStepEdge cw s) →
      singleDeg' cw (s.val + 1) x = singleDeg' cw s.val x) := by
  let S₀ := Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount' cw s.val (min x y, max x y) = 1)
  let S₁ := Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount' cw (s.val + 1) (min x y, max x y) = 1)
  have hsame : ∀ y : Fin v, y ≠ x → y ≠ y₀ → canonStepEdge cw s ≠ (min x y, max x y) := by
    intro y hyx hyy heq
    rcases pair_min_max_eq_iff_symm.mp (hxy.trans heq) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hyy h2.symm
    · exact hyx h1.symm
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hS₁ : S₁ = insert y₀ S₀ := by
      ext y; simp only [S₀, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [prefixCount_succ_eq']
      by_cases hy : y = y₀
      · subst hy; simp [hxy, hne, h0]
      · by_cases hyx : y = x
        · subst hyx; simp [hne.symm]
        · simp [hsame y hyx hy, hy]
    have hnot : y₀ ∉ S₀ := by simp [S₀, hxy, h0]
    change S₁.card = S₀.card + 1; rw [hS₁, Finset.card_insert_of_notMem hnot]
  · have hy₀_mem : y₀ ∈ S₀ := by simp [S₀, hne, hxy, h1]
    have hS₁ : S₁ = S₀.erase y₀ := by
      ext y; simp only [S₀, S₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [prefixCount_succ_eq']
      by_cases hy : y = y₀
      · subst hy; simp [hxy, h1]
      · by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hsame y hyx hy, hy]
    exact ⟨Finset.card_pos.mpr ⟨y₀, hy₀_mem⟩, by
      change S₁.card = S₀.card - 1; rw [hS₁, Finset.card_erase_of_mem hy₀_mem]⟩
  · have hS₁ : S₁ = S₀ := by
      ext y; simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [prefixCount_succ_eq']
      by_cases hy : y = y₀
      · subst hy; simp only [hxy, ↓reduceIte]; omega
      · by_cases hyx : y = x
        · subst hyx; simp
        · simp [hsame y hyx hy]
    change S₁.card = S₀.card; rw [hS₁]

private lemma canonWalk_potential_bound' {m v : ℕ} (cw : CanonWalk m v) :
    (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeSGe2' cw s)).card ≤
      2 * (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeR' cw s)).card := by
  have hmain : ∀ t : ℕ, (ht : t ≤ 2 * m) →
      walkPotential' cw ⟨t, by omega⟩ +
        (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < t ∧ isTypeSGe2' cw s)).card ≤
      2 * (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < t ∧ isTypeC' cw s)).card +
        (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < t ∧ isTypeR' cw s)).card := by
    intro t; induction t with
    | zero =>
      intro _; have hsd0 : ∀ x : Fin v, singleDeg' cw 0 x = 0 := fun _ ↦ by
        simp [singleDeg', prefixCount']
      simp [walkPotential', hsd0]
    | succ t ih =>
      intro ht; have hprev := ih (by omega)
      let s : Fin (2 * m) := ⟨t, by omega⟩
      let u : Fin v := cw.w ⟨t, by omega⟩
      let w : Fin v := cw.w ⟨t + 1, by omega⟩
      have huw : u ≠ w := cw.ne_succ s
      have hcnt_step : ∀ (P : Fin (2 * m) → Prop) [DecidablePred P],
          (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < t + 1 ∧ P r)).card =
          (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < t ∧ P r)).card +
            if P s then 1 else 0 := fun P _ ↦ by
        have hsp : Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < t + 1 ∧ P r) =
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < t ∧ P r)) ∪
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = t ∧ P r)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases h : P r <;> simp [h]; omega
        have hdj : Disjoint
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < t ∧ P r))
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = t ∧ P r)) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
        rw [hsp, Finset.card_union_of_disjoint hdj]; congr 1
        by_cases hp : P s
        · simp only [hp, ↓reduceIte]
          have hsg : Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = t ∧ P r) = {s} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext h1, fun h ↦ by subst h; exact ⟨rfl, hp⟩⟩
          rw [hsg, Finset.card_singleton]
        · simp only [hp, ↓reduceIte]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, h2⟩ ↦ ?_)
          exact hp (by rwa [show r = s from Fin.ext h1] at h2)
      rw [hcnt_step (fun s ↦ isTypeSGe2' cw s), hcnt_step (fun s ↦ isTypeC' cw s),
        hcnt_step (fun s ↦ isTypeR' cw s)]
      let R := (Finset.univ.erase u).erase w
      have hR_eq : (Finset.univ.erase w).erase u = R := by
        ext x; simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hphi_t : walkPotential' cw ⟨t, by omega⟩ =
          (∑ x ∈ R, (singleDeg' cw t x - 2)) + (singleDeg' cw t w - 2) +
            (singleDeg' cw t u - 1) := by
        unfold walkPotential'
        have hwu : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hwu]
        change (singleDeg' cw t w - 2) + (∑ x ∈ R, (singleDeg' cw t x - 2)) +
          (singleDeg' cw t u - 1) = _; omega
      have hphi_t1 : walkPotential' cw ⟨t + 1, by omega⟩ =
          (∑ x ∈ R, (singleDeg' cw t x - 2)) + (singleDeg' cw (t + 1) u - 2) +
            (singleDeg' cw (t + 1) w - 1) := by
        unfold walkPotential'
        have huw' : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ huw', hR_eq]
        have hsum_R : ∑ x ∈ R, (singleDeg' cw (t + 1) x - 2) =
            ∑ x ∈ R, (singleDeg' cw t x - 2) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hx' : x ≠ w ∧ x ≠ u := by simpa [R] using hx
            rw [singleDeg_succ_other' cw s hx'.2 hx'.1]
        rw [hsum_R]
        change (singleDeg' cw (t + 1) u - 2) + (∑ x ∈ R, (singleDeg' cw t x - 2)) +
          (singleDeg' cw (t + 1) w - 1) = _; omega
      have hdu := singleDeg_succ_endpoint' cw s (x := u) (y₀ := w) rfl huw.symm
      have hdw := singleDeg_succ_endpoint' cw s (x := w) (y₀ := u)
        (by simp [canonStepEdge, u, w, s, min_comm, max_comm]) huw
      have hsval : s.val = t := rfl
      rw [hsval] at hdu hdw
      rcases lt_trichotomy (prefixCount' cw t (canonStepEdge cw s)) 1 with h0 | h1 | h2
      · have h0' : prefixCount' cw t (canonStepEdge cw s) = 0 := by omega
        have hu1 := hdu.1 h0'; have hw1 := hdw.1 h0'
        have hnotS : ¬ isTypeSGe2' cw s := fun h ↦ by
          have := h.1; unfold isTypeS' at this; rw [hsval] at this; omega
        have hnotR : ¬ isTypeR' cw s := fun h ↦ by unfold isTypeR' at h; rw [hsval] at h; omega
        by_cases hI : isCanonTypeI cw s
        · have hnotC : ¬ isTypeC' cw s := fun h ↦ h.1 hI
          have hdw0 : singleDeg' cw t w = 0 := (singleDeg_zero_of_typeI' cw hI).2
          simp only [hnotS, hnotC, hnotR, ↓reduceIte]; rw [hphi_t1]; rw [hphi_t] at hprev; omega
        · have hC : isTypeC' cw s := ⟨hI, h0'⟩
          simp only [hnotS, hC, hnotR, ↓reduceIte]; rw [hphi_t1]; rw [hphi_t] at hprev; omega
      · obtain ⟨hu_ge1, hu1⟩ := hdu.2.1 h1; obtain ⟨hw_ge1, hw1⟩ := hdw.2.1 h1
        have hnotC : ¬ isTypeC' cw s := fun h ↦ by have := h.2; rw [hsval] at this; omega
        have hnotR : ¬ isTypeR' cw s := fun h ↦ by unfold isTypeR' at h; rw [hsval] at h; omega
        simp only [hnotC, hnotR, ↓reduceIte]; rw [hphi_t1]; rw [hphi_t] at hprev
        by_cases hS2 : isTypeSGe2' cw s
        · have hge2 : 2 ≤ singleDeg' cw t u := hS2.2; simp only [hS2, ↓reduceIte]; omega
        · simp only [hS2, ↓reduceIte]; omega
      · have h2' : 2 ≤ prefixCount' cw t (canonStepEdge cw s) := by omega
        have hu1 := hdu.2.2 h2'; have hw1 := hdw.2.2 h2'
        have hR : isTypeR' cw s := h2'
        have hnotC : ¬ isTypeC' cw s := fun h ↦ by have := h.2; rw [hsval] at this; omega
        have hnotS : ¬ isTypeSGe2' cw s := fun h ↦ by
          have := h.1; unfold isTypeS' at this; rw [hsval] at this; omega
        simp only [hnotS, hnotC, hR, ↓reduceIte]; rw [hphi_t1]; rw [hphi_t] at hprev; omega
  have hfin := hmain (2 * m) le_rfl
  have hcongr : ∀ (P : Fin (2 * m) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < 2 * m ∧ P s)) =
        Finset.univ.filter P := fun P _ ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s.isLt]
  rw [hcongr (fun s ↦ isTypeSGe2' cw s), hcongr (fun s ↦ isTypeC' cw s),
    hcongr (fun s ↦ isTypeR' cw s)] at hfin
  omega

/-- Every `CanonWalk m v` has exactly `v - 1` first-visit (`isCanonTypeI`) steps. -/
theorem canonWalk_typeI_card_eq {m v : ℕ} (cw : CanonWalk m v) :
    (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)).card = v - 1 := by
  have hv_pos : 0 < v := by
    by_contra h; exact Fin.elim0 ((show v = 0 by omega) ▸ cw.w ⟨0, by omega⟩)
  have hbij : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)).card =
      (Finset.univ.erase (⟨0, hv_pos⟩ : Fin v)).card := by
    refine Finset.card_bij (fun s _ ↦ cw.w ⟨s.val + 1, by omega⟩) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
      have hm_pos : 0 < 2 * m := lt_of_le_of_lt (Nat.zero_le _) s.isLt
      exact hs.2 ⟨0, hm_pos⟩ (Nat.zero_le _) (cw.w_zero.trans h0.symm)
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_filter] at hs₁ hs₂
      have hs₁_lt := s₁.isLt; have hs₂_lt := s₂.isLt
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hs₂.2 ⟨s₁.val + 1, by omega⟩ (show s₁.val + 1 ≤ s₂.val by omega) heq
      · exact hs₁.2 ⟨s₂.val + 1, by omega⟩ (show s₂.val + 1 ≤ s₁.val by omega) heq.symm
    · intro x hx; rw [Finset.mem_erase] at hx
      obtain ⟨s₀, hs₀⟩ := cw.surj x
      let S := Finset.univ.filter (fun s : Fin (2 * m) ↦ cw.w ⟨s.val, by omega⟩ = x)
      have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
      let smin := S.min' hSne; have hsmin_lt := smin.isLt
      have hsmin_mem : cw.w ⟨smin.val, by omega⟩ = x := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hsmin_pos : 0 < smin.val := by
        by_contra h0; have hs0' : smin.val = 0 := by omega
        rw [show (⟨smin.val, by omega⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ from Fin.ext hs0',
          cw.w_zero] at hsmin_mem
        exact hx.1 hsmin_mem.symm
      refine ⟨⟨smin.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro r hr heq
        have hidx : (⟨smin.val - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨smin.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hle : smin.val ≤ r.val := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [heq, hidx, hsmin_mem]⟩)
        have hr' : r.val ≤ smin.val - 1 := hr; omega
      · have hidx : (⟨smin.val - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨smin.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, hsmin_mem]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma canonWalk_free_card_of_edges {m v : ℕ} (cw : CanonWalk m v) :
    v - 1 ≤ canonEdgeCard cw ∧ canonEdgeCard cw ≤ m ∧
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isFreeStep' cw s)).card ≤
        3 * (m + 1 - v) + (m - canonEdgeCard cw) := by
  let e := canonEdgeCard cw
  have hv_pos : 0 < v := by
    by_contra h; exact Fin.elim0 ((show v = 0 by omega) ▸ cw.w ⟨0, by omega⟩)
  have hI_card := canonWalk_typeI_card_eq cw
  have h0_eq : Finset.univ.filter (fun s : Fin (2 * m) ↦
        prefixCount' cw s.val (canonStepEdge cw s) = 0) =
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s) ∪
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isTypeC']
    exact ⟨fun h ↦ if hI : isCanonTypeI cw s then Or.inl hI else Or.inr ⟨hI, h⟩,
      fun h ↦ h.elim (fun hI ↦ (singleDeg_zero_of_typeI' cw hI).1) And.right⟩
  have hIC_disj : Disjoint
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s))
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s)) := by
    rw [Finset.disjoint_filter]; intro _ _ hI hC; exact hC.1 hI
  have h0_card : (Finset.univ.filter (fun s : Fin (2 * m) ↦
      prefixCount' cw s.val (canonStepEdge cw s) = 0)).card = e := by
    refine Finset.card_bij (fun s _ ↦ canonStepEdge cw s)
      (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_filter] at hs₁ hs₂
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : 0 < prefixCount' cw s₂.val (canonStepEdge cw s₂) :=
          Finset.card_pos.mpr ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
        omega
      · have : 0 < prefixCount' cw s₁.val (canonStepEdge cw s₁) :=
          Finset.card_pos.mpr ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, heq.symm⟩⟩
        omega
    · intro ed hed; obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp hed
      let S := Finset.univ.filter (fun s : Fin (2 * m) ↦ canonStepEdge cw s = ed)
      have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
      let smin := S.min' hSne
      have hsmin_e : canonStepEdge cw smin = ed := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      refine ⟨smin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsmin_e⟩
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, hre⟩ ↦ ?_)
      have := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre.trans hsmin_e⟩); omega
  have hS_card : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeS' cw s)).card = e := by
    refine Finset.card_bij (fun s _ ↦ canonStepEdge cw s)
      (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_filter] at hs₁ hs₂
      have hmono : ∀ a b : Fin (2 * m), a.val < b.val → canonStepEdge cw a = canonStepEdge cw b →
          prefixCount' cw a.val (canonStepEdge cw a) <
            prefixCount' cw b.val (canonStepEdge cw b) := by
        intro a b hab he; rw [← he]; unfold prefixCount'
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨lt_trans hr.1 hab, hr.2⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, rfl⟩, by simp⟩
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hmono s₁ s₂ hlt heq; unfold isTypeS' at hs₁ hs₂; omega
      · have := hmono s₂ s₁ hgt heq.symm; unfold isTypeS' at hs₁ hs₂; omega
    · intro ed hed; obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp hed
      let S := Finset.univ.filter (fun s : Fin (2 * m) ↦ canonStepEdge cw s = ed)
      have hS_ge2 : 2 ≤ S.card := by
        have h := cw.edge_mult_ge_two s₀
        change 2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦
          canonStepEdge cw t = canonStepEdge cw s₀)).card at h
        rwa [hs₀] at h
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let s₁ := S.min' hSne; have hs₁_mem : s₁ ∈ S := S.min'_mem hSne
      let S' := S.erase s₁
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hs₁_mem]; omega)
      let s₂ := S'.min' hS'ne; have hs₂_mem' : s₂ ∈ S' := S'.min'_mem hS'ne
      have hs₂_mem : s₂ ∈ S := Finset.mem_of_mem_erase hs₂_mem'
      have hs₂_ne : s₂ ≠ s₁ := Finset.ne_of_mem_erase hs₂_mem'
      have hs₁_lt : s₁.val < s₂.val :=
        lt_of_le_of_ne (S.min'_le s₂ hs₂_mem) (Fin.val_ne_of_ne hs₂_ne.symm)
      have hs₂_e : canonStepEdge cw s₂ = ed := (Finset.mem_filter.mp hs₂_mem).2
      refine ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs₂_e⟩
      unfold isTypeS' prefixCount'
      have hsing : Finset.univ.filter (fun r : Fin (2 * m) ↦
          r.val < s₂.val ∧ canonStepEdge cw r = ed) = {s₁} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hrlt, hre⟩ ↦ ?_, fun hr ↦ by
          subst hr; exact ⟨hs₁_lt, (Finset.mem_filter.mp hs₁_mem).2⟩⟩
        by_contra hne
        have := S'.min'_le r (Finset.mem_erase.mpr
          ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩⟩)
        omega
      rw [hs₂_e, hsing, Finset.card_singleton]
  have hpart :
      (Finset.univ.filter (fun s : Fin (2 * m) ↦
        prefixCount' cw s.val (canonStepEdge cw s) = 0)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeS' cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeR' cw s)).card = 2 * m := by
    let A0 := Finset.univ.filter (fun s : Fin (2 * m) ↦
      prefixCount' cw s.val (canonStepEdge cw s) = 0)
    let A1 := Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeS' cw s)
    let A2 := Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeR' cw s)
    have hd01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_filter]; intro _ _ _ h1; unfold isTypeS' at h1; omega
    have hd012 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_left]; intro s hs h2
      simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isTypeS', isTypeR'] at hs h2; omega
    have hunion : (A0 ∪ A1) ∪ A2 = Finset.univ := by
      ext s; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isTypeS', isTypeR', iff_true]; omega
    calc A0.card + A1.card + A2.card
        = (A0 ∪ A1).card + A2.card := by rw [Finset.card_union_of_disjoint hd01]
      _ = ((A0 ∪ A1) ∪ A2).card := (Finset.card_union_of_disjoint hd012).symm
      _ = 2 * m := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hIC_eq : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s)).card = e := by
    rw [← Finset.card_union_of_disjoint hIC_disj, ← h0_eq, h0_card]
  have hpot := canonWalk_potential_bound' cw
  have hfree_le :
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isFreeStep' cw s)).card ≤
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeR' cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeSGe2' cw s)).card := by
    have hsub : Finset.univ.filter (fun s : Fin (2 * m) ↦ isFreeStep' cw s) ⊆
        (Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeC' cw s) ∪
         Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeR' cw s)) ∪
        Finset.univ.filter (fun s : Fin (2 * m) ↦ isTypeSGe2' cw s) := fun s hs ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isFreeStep']
        at hs ⊢; tauto
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact ⟨by omega, by omega, by omega⟩

/-- Edge-count bounds for every `CanonWalk m v`: `v - 1 ≤ canonEdgeCard cw ≤ m`, hence
`v ≤ m + 1`. -/
theorem canonWalk_edge_bounds {m v : ℕ} (cw : CanonWalk m v) :
    v - 1 ≤ canonEdgeCard cw ∧ canonEdgeCard cw ≤ m ∧ v ≤ m + 1 := by
  obtain ⟨h1, h2, _⟩ := canonWalk_free_card_of_edges cw
  exact ⟨h1, h2, by omega⟩

private def firstStep' {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val ≠ 0) :
    Fin (2 * m) :=
  let S := Finset.univ.filter (fun s : Fin (2 * m) ↦ cw.w ⟨s.val, by omega⟩ = x)
  have hSne : S.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := cw.surj x
    exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  have hsmin_pos : 0 < (S.min' hSne).val := by
    by_contra h0; have hs0' : (S.min' hSne).val = 0 := by omega
    have hmem : cw.w ⟨(S.min' hSne).val, by omega⟩ = x :=
      (Finset.mem_filter.mp (S.min'_mem hSne)).2
    rw [show (⟨(S.min' hSne).val, by omega⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ from Fin.ext hs0',
      cw.w_zero] at hmem
    exact hx (congrArg Fin.val hmem.symm)
  have hsmin_lt := (S.min' hSne).isLt
  ⟨(S.min' hSne).val - 1, by omega⟩

private lemma firstStep_basic {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val ≠ 0) :
    isCanonTypeI cw (firstStep' cw hx) ∧ cw.w ⟨(firstStep' cw hx).val + 1, by omega⟩ = x := by
  let S := Finset.univ.filter (fun s : Fin (2 * m) ↦ cw.w ⟨s.val, by omega⟩ = x)
  have hSne : S.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := cw.surj x
    exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  let smin := S.min' hSne; have hsmin_lt := smin.isLt
  have hsmin_mem : cw.w ⟨smin.val, by omega⟩ = x := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hsmin_pos : 0 < smin.val := by
    by_contra h0; have hs0' : smin.val = 0 := by omega
    rw [show (⟨smin.val, by omega⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ from Fin.ext hs0',
      cw.w_zero] at hsmin_mem
    exact hx (congrArg Fin.val hsmin_mem.symm)
  have hidx : (⟨(firstStep' cw hx).val + 1, by omega⟩ : Fin (2 * m + 1)) =
      ⟨smin.val, by omega⟩ := Fin.ext (by change smin.val - 1 + 1 = smin.val; omega)
  refine ⟨fun r hr heq ↦ ?_, by rw [hidx, hsmin_mem]⟩
  have hle : smin.val ≤ r.val := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [heq, hidx, hsmin_mem]⟩)
  have hr' : r.val ≤ smin.val - 1 := hr; omega

private lemma firstStep_spec' {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val ≠ 0) :
    isCanonTypeI cw (firstStep' cw hx) ∧
      cw.w ⟨(firstStep' cw hx).val + 1, by omega⟩ = x ∧
      (cw.w ⟨(firstStep' cw hx).val, by omega⟩).val < x.val := by
  obtain ⟨hI, hw_eq⟩ := firstStep_basic cw hx
  refine ⟨hI, hw_eq, ?_⟩
  have hfo := cw.first_order (firstStep' cw hx) hI
  rw [hw_eq] at hfo
  let u := cw.w ⟨(firstStep' cw hx).val, by omega⟩
  by_cases hu0 : u.val = 0
  · omega
  · obtain ⟨hI_u, hw_u⟩ := firstStep_basic cw hu0
    have hsu_lt : (firstStep' cw hu0).val < (firstStep' cw hx).val := by
      by_contra hge
      exact hI_u (firstStep' cw hx) (by omega) hw_u.symm
    have hss : Finset.image (fun t : Fin ((firstStep' cw hu0).val + 1) ↦
          cw.w ⟨t.val, by omega⟩) Finset.univ ⊂
        Finset.image (fun t : Fin ((firstStep' cw hx).val + 1) ↦
          cw.w ⟨t.val, by omega⟩) Finset.univ := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, Finset.mem_image.mpr ⟨⟨(firstStep' cw hx).val, by omega⟩,
          Finset.mem_univ _, rfl⟩, fun hmem ↦ ?_⟩
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        exact hI_u ⟨t.val, by omega⟩ (Nat.lt_succ_iff.mp t.isLt) (ht.trans hw_u.symm)
      · intro z hz; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨⟨t.val, by omega⟩, Finset.mem_univ _, rfl⟩
    have hcard_lt := Finset.card_lt_card hss
    have hfo_u := cw.first_order (firstStep' cw hu0) hI_u
    rw [hw_u] at hfo_u; omega

private def treeParent {m v : ℕ} (cw : CanonWalk m v) (x : Fin v) : Fin v :=
  if hx : x.val = 0 then x else cw.w ⟨(firstStep' cw hx).val, by omega⟩

private lemma treeParent_lt {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val ≠ 0) :
    (treeParent cw x).val < x.val := by
  simp only [treeParent, hx, ↓reduceDIte]; exact (firstStep_spec' cw hx).2.2

private def treeDepth {m v : ℕ} (cw : CanonWalk m v) (x : Fin v) : ℕ :=
  if hx : x.val = 0 then 0
  else
    have : (treeParent cw x).val < x.val := treeParent_lt cw hx
    treeDepth cw (treeParent cw x) + 1
termination_by x.val

private lemma treeDepth_zero {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val = 0) :
    treeDepth cw x = 0 := by rw [treeDepth]; simp [hx]

private lemma treeDepth_ne_zero {m v : ℕ} (cw : CanonWalk m v) {x : Fin v} (hx : x.val ≠ 0) :
    treeDepth cw x = treeDepth cw (treeParent cw x) + 1 := by rw [treeDepth]; simp [hx]

private def isDownStep {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) : Prop :=
  (cw.w ⟨s.val, by omega⟩).val < (cw.w ⟨s.val + 1, by omega⟩).val

private instance {m v : ℕ} (cw : CanonWalk m v) (s : Fin (2 * m)) :
    Decidable (isDownStep cw s) := Nat.decLt _ _

private lemma firstStep_eq_of_isTypeI {m v : ℕ} (cw : CanonWalk m v) {t : Fin (2 * m)}
    (htI : isCanonTypeI cw t) (hz0 : (cw.w ⟨t.val + 1, by omega⟩).val ≠ 0) :
    firstStep' cw hz0 = t := by
  have hspec := firstStep_spec' cw hz0
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have ht_lt := t.isLt
    exact htI ⟨(firstStep' cw hz0).val + 1, by omega⟩
      (show (firstStep' cw hz0).val + 1 ≤ t.val by omega) hspec.2.1
  · have hfs_lt := (firstStep' cw hz0).isLt
    exact hspec.1 ⟨t.val + 1, by omega⟩
      (show t.val + 1 ≤ (firstStep' cw hz0).val by omega) hspec.2.1.symm

private lemma tree_walk_step_dichotomy {m v : ℕ} (cw : CanonWalk m v)
    (htree : canonEdgeCard cw = v - 1) (s : Fin (2 * m)) :
    (isDownStep cw s →
      (cw.w ⟨s.val + 1, by omega⟩).val ≠ 0 ∧
      cw.w ⟨s.val, by omega⟩ = treeParent cw (cw.w ⟨s.val + 1, by omega⟩) ∧
      treeDepth cw (cw.w ⟨s.val + 1, by omega⟩) = treeDepth cw (cw.w ⟨s.val, by omega⟩) + 1) ∧
    (¬ isDownStep cw s →
      (cw.w ⟨s.val, by omega⟩).val ≠ 0 ∧
      cw.w ⟨s.val + 1, by omega⟩ = treeParent cw (cw.w ⟨s.val, by omega⟩) ∧
      treeDepth cw (cw.w ⟨s.val, by omega⟩) = treeDepth cw (cw.w ⟨s.val + 1, by omega⟩) + 1) := by
  have hI_inj : ∀ s₁ s₂ : Fin (2 * m), isCanonTypeI cw s₁ → isCanonTypeI cw s₂ →
      canonStepEdge cw s₁ = canonStepEdge cw s₂ → s₁ = s₂ := by
    intro s₁ s₂ hI₁ hI₂ heq; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h0 := (singleDeg_zero_of_typeI' cw hI₂).1
      have : 0 < prefixCount' cw s₂.val (canonStepEdge cw s₂) :=
        Finset.card_pos.mpr ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
      omega
    · have h0 := (singleDeg_zero_of_typeI' cw hI₁).1
      have : 0 < prefixCount' cw s₁.val (canonStepEdge cw s₁) :=
        Finset.card_pos.mpr ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, heq.symm⟩⟩
      omega
  have himg_eq : Finset.image (canonStepEdge cw) (Finset.univ.filter (fun t ↦ isCanonTypeI cw t)) =
      Finset.image (canonStepEdge cw) Finset.univ := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    rw [show (Finset.image (canonStepEdge cw) Finset.univ).card = v - 1 from htree,
      Finset.card_image_of_injOn fun a ha b hb ↦
        hI_inj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2,
      canonWalk_typeI_card_eq]
  have hmem : canonStepEdge cw s ∈
      Finset.image (canonStepEdge cw) (Finset.univ.filter (fun t ↦ isCanonTypeI cw t)) :=
    himg_eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)
  obtain ⟨t, htI_mem, hst_edge⟩ := Finset.mem_image.mp hmem
  have htI : isCanonTypeI cw t := (Finset.mem_filter.mp htI_mem).2
  set z : Fin v := cw.w ⟨t.val + 1, by omega⟩
  have hz0 : z.val ≠ 0 := by
    intro h0; have hm_pos : 0 < 2 * m := lt_of_le_of_lt (Nat.zero_le _) t.isLt
    exact htI ⟨0, hm_pos⟩ (Nat.zero_le _) (cw.w_zero.trans (Fin.ext h0.symm))
  have hfs_t : firstStep' cw hz0 = t := firstStep_eq_of_isTypeI cw htI hz0
  have hpz : cw.w ⟨t.val, by omega⟩ = treeParent cw z := by
    simp only [treeParent, hz0, ↓reduceDIte, hfs_t]
  have hpz_lt : (treeParent cw z).val < z.val := treeParent_lt cw hz0
  have hce_t : canonStepEdge cw t = (min (treeParent cw z) z, max (treeParent cw z) z) := by
    simp only [canonStepEdge, hpz, z]
  rw [hce_t] at hst_edge
  have hpair := pair_min_max_eq_iff_symm.mp hst_edge
  refine ⟨fun hdown ↦ ?_, fun hup ↦ ?_⟩
  · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hz0' : (cw.w ⟨s.val + 1, by omega⟩).val ≠ 0 := h2 ▸ hz0
      have hp' : cw.w ⟨s.val, by omega⟩ = treeParent cw (cw.w ⟨s.val + 1, by omega⟩) := by
        rw [← h1, ← h2]
      exact ⟨hz0', hp', by rw [treeDepth_ne_zero cw hz0', ← hp']⟩
    · exfalso; unfold isDownStep at hdown; rw [← h1, ← h2] at hdown; omega
  · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; unfold isDownStep at hup; rw [← h1, ← h2] at hup; omega
    · have hz0' : (cw.w ⟨s.val, by omega⟩).val ≠ 0 := h2 ▸ hz0
      have hp' : cw.w ⟨s.val + 1, by omega⟩ = treeParent cw (cw.w ⟨s.val, by omega⟩) := by
        rw [← h1, ← h2]
      exact ⟨hz0', hp', by rw [treeDepth_ne_zero cw hz0', ← hp']⟩

private lemma tree_nonTypeI_down_card_eq {m v : ℕ} (cw : CanonWalk m v)
    (htree : canonEdgeCard cw = v - 1) :
    (Finset.univ.filter (fun s : Fin (2 * m) ↦ ¬ isCanonTypeI cw s ∧ isDownStep cw s)).card =
      m - (v - 1) := by
  have hdepth_bal : ∀ k : ℕ, (hk : k ≤ 2 * m) →
      treeDepth cw (cw.w ⟨k, by omega⟩) +
        2 * (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < k ∧ ¬ isDownStep cw s)).card =
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < k ∧ isDownStep cw s)).card +
        (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < k ∧ ¬ isDownStep cw s)).card := by
    intro k; induction k with
    | zero =>
      intro _
      have hd0 : treeDepth cw (cw.w ⟨0, by omega⟩) = 0 := treeDepth_zero cw (by rw [cw.w_zero])
      rw [hd0]; simp
    | succ k ih =>
      intro hk; have hprev := ih (by omega)
      let s : Fin (2 * m) := ⟨k, by omega⟩
      have hcnt_step : ∀ (P : Fin (2 * m) → Prop) [DecidablePred P],
          (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < k + 1 ∧ P r)).card =
          (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < k ∧ P r)).card +
            if P s then 1 else 0 := fun P _ ↦ by
        have hsp : Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < k + 1 ∧ P r) =
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < k ∧ P r)) ∪
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = k ∧ P r)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases h : P r <;> simp [h]; omega
        have hdj : Disjoint
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val < k ∧ P r))
            (Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = k ∧ P r)) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
        rw [hsp, Finset.card_union_of_disjoint hdj]; congr 1
        by_cases hp : P s
        · simp only [hp, ↓reduceIte]
          have hsg : Finset.univ.filter (fun r : Fin (2 * m) ↦ r.val = k ∧ P r) = {s} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext h1, fun h ↦ by subst h; exact ⟨rfl, hp⟩⟩
          rw [hsg, Finset.card_singleton]
        · simp only [hp, ↓reduceIte]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, h2⟩ ↦ ?_)
          exact hp (by rwa [show r = s from Fin.ext h1] at h2)
      rw [hcnt_step (fun r ↦ isDownStep cw r), hcnt_step (fun r ↦ ¬ isDownStep cw r)]
      have hdich := tree_walk_step_dichotomy cw htree s
      by_cases hds : isDownStep cw s
      · have hstep_d : treeDepth cw (cw.w ⟨k + 1, by omega⟩) =
            treeDepth cw (cw.w ⟨k, by omega⟩) + 1 := (hdich.1 hds).2.2
        simp only [hds, not_true_eq_false, ↓reduceIte]; omega
      · have hstep_u : treeDepth cw (cw.w ⟨k, by omega⟩) =
            treeDepth cw (cw.w ⟨k + 1, by omega⟩) + 1 := (hdich.2 hds).2.2
        simp only [hds, not_false_eq_true, ↓reduceIte]; omega
  have hfin := hdepth_bal (2 * m) le_rfl
  have hd_last : treeDepth cw (cw.w ⟨2 * m, by omega⟩) = 0 := by
    rw [cw.w_last]; exact treeDepth_zero cw (by rw [cw.w_zero])
  have hcongr : ∀ (P : Fin (2 * m) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ s.val < 2 * m ∧ P s)) =
        Finset.univ.filter P := fun P _ ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s.isLt]
  rw [hd_last, zero_add, hcongr (fun s ↦ isDownStep cw s),
    hcongr (fun s ↦ ¬ isDownStep cw s)] at hfin
  have hsum_all : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isDownStep cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ ¬ isDownStep cw s)).card = 2 * m := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun s ↦ isDownStep cw s)
  have hdown_m : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isDownStep cw s)).card = m := by omega
  have hI_down : ∀ s : Fin (2 * m), isCanonTypeI cw s → isDownStep cw s := fun s hI ↦ by
    have hz0 : (cw.w ⟨s.val + 1, by omega⟩).val ≠ 0 := by
      intro h0; have hm_pos : 0 < 2 * m := lt_of_le_of_lt (Nat.zero_le _) s.isLt
      exact hI ⟨0, hm_pos⟩ (Nat.zero_le _) (cw.w_zero.trans (Fin.ext h0.symm))
    have hfs_s := firstStep_eq_of_isTypeI cw hI hz0
    have hlt := (firstStep_spec' cw hz0).2.2
    unfold isDownStep; simpa [hfs_s] using hlt
  have hpart_down : (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)).card +
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ ¬ isCanonTypeI cw s ∧ isDownStep cw s)).card =
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ isDownStep cw s)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (hI_down s) And.right,
        fun hd ↦ if hI : isCanonTypeI cw s then Or.inl hI else Or.inr ⟨hI, hd⟩⟩
    · rw [Finset.disjoint_filter]; intro _ _ hI h2; exact h2.1 hI
  rw [canonWalk_typeI_card_eq, hdown_m] at hpart_down
  omega

/-- Bijection between `{w : Fin v // w ≠ u}` and `Fin (v - 1)` via rank skipping `u`. -/
private def skipSelf {v : ℕ} (hv : 2 ≤ v) (u w : Fin v) (hw : w ≠ u) : Fin (v - 1) :=
  if hlt : w.val < u.val then ⟨w.val, by have := u.isLt; omega⟩
  else ⟨w.val - 1, by have := w.isLt; have := Fin.val_ne_of_ne hw; omega⟩

private lemma skipSelf_inj {v : ℕ} (hv : 2 ≤ v) (u w₁ w₂ : Fin v) (hw₁ : w₁ ≠ u) (hw₂ : w₂ ≠ u)
    (heq : skipSelf hv u w₁ hw₁ = skipSelf hv u w₂ hw₂) : w₁ = w₂ := by
  have hval := congrArg Fin.val heq
  have hne₁ : w₁.val ≠ u.val := Fin.val_ne_of_ne hw₁
  have hne₂ : w₂.val ≠ u.val := Fin.val_ne_of_ne hw₂
  unfold skipSelf at hval
  by_cases h1 : w₁.val < u.val <;> by_cases h2 : w₂.val < u.val
  · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext (by omega)

/-- Cardinality of canonical walks `cw : CanonWalk m (m + 1 - k)` (`k < m`, `r ≤ k`) with fixed
`isCanonTypeI` step set `I` (`I.card = m - k`) and `canonEdgeCard cw = m - r` is bounded by
`walkCompletionBound m k r`. -/
theorem card_canonWalk_of_typeI_set_le {m k r : ℕ} (hk : k < m) (hr : r ≤ k)
    (I : Finset (Fin (2 * m))) (hI_card : I.card = m - k) :
    Nat.card {cw : CanonWalk m (m + 1 - k) //
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s) = I ∧
      canonEdgeCard cw = m - r} ≤ walkCompletionBound m k r := by
  set v := m + 1 - k
  have hv_ge2 : 2 ≤ v := by omega
  let compI : Finset (Fin (2 * m)) := Finset.univ \ I
  have hcompI_card : compI.card = m + k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
      hI_card]
    omega
  rw [walkCompletionBound_def]
  change _ ≤ if k = r then (m + r).choose r * (v - 1) ^ r
    else ∑ f ∈ Finset.range (min (m + k) (3 * k + r) + 1), (m + k).choose f * (v - 1) ^ f
  by_cases hkr : k = r
  · simp only [hkr, ↓reduceIte]
    subst hkr
    let PCard := {D : Finset (Fin (2 * m)) // D ∈ compI.powersetCard k}
    let CodeT := Σ (D : PCard), ({s : Fin (2 * m) // s ∈ D.val} → Fin (v - 1))
    let downSet (cw : CanonWalk m v) : Finset (Fin (2 * m)) :=
      Finset.univ.filter (fun s : Fin (2 * m) ↦ ¬ isCanonTypeI cw s ∧ isDownStep cw s)
    let SubT := {cw : CanonWalk m v //
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s) = I ∧ canonEdgeCard cw = m - k}
    have hdown_mem : ∀ x : SubT, downSet x.val ∈ compI.powersetCard k := fun ⟨cw, hI_eq, htree⟩ ↦ by
      rw [Finset.mem_powersetCard]
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · have hnotI : ¬ isCanonTypeI cw s := (Finset.mem_filter.mp hs).2.1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, fun hmI ↦
          hnotI (Finset.mem_filter.mp (hI_eq ▸ hmI)).2⟩
      · have h := tree_nonTypeI_down_card_eq cw (by rw [htree]; omega)
        change (downSet cw).card = m - (v - 1) at h
        rw [h]; dsimp only [v]; omega
    let encT : SubT → CodeT := fun x ↦
      ⟨⟨downSet x.val, hdown_mem x⟩, fun s ↦
        have hds : isDownStep x.val s.val := (Finset.mem_filter.mp s.property).2.2
        have hnz : (x.val.w ⟨s.val.val + 1, by omega⟩).val ≠ 0 :=
          ((tree_walk_step_dichotomy x.val (by rw [x.property.2]; omega) s.val).1 hds).1
        ⟨(x.val.w ⟨s.val.val + 1, by omega⟩).val - 1, by
          have := (x.val.w ⟨s.val.val + 1, by omega⟩).isLt; omega⟩⟩
    have hencT_inj : Function.Injective encT := by
      intro x₁ x₂ heq
      rcases x₁ with ⟨cw₁, hI₁, htr₁⟩; rcases x₂ with ⟨cw₂, hI₂, htr₂⟩
      have hD_val : downSet cw₁ = downSet cw₂ :=
        congrArg Subtype.val (congrArg Sigma.fst heq)
      have hsnd_eq : ∀ (s : Fin (2 * m)) (hs₁ : s ∈ downSet cw₁) (hs₂ : s ∈ downSet cw₂),
          (encT ⟨cw₁, hI₁, htr₁⟩).2 ⟨s, hs₁⟩ = (encT ⟨cw₂, hI₂, htr₂⟩).2 ⟨s, hs₂⟩ := by
        intro s hs₁ hs₂
        have hsigma : ∀ (a b : CodeT), a = b →
            ∀ (s : Fin (2 * m)) (ha : s ∈ a.1.val) (hb : s ∈ b.1.val),
              a.2 ⟨s, ha⟩ = b.2 ⟨s, hb⟩ := by
          rintro ⟨d₁, g₁⟩ ⟨d₂, g₂⟩ hab s ha hb
          cases hab; rfl
        exact hsigma _ _ heq s hs₁ hs₂
      have hw : ∀ t : ℕ, (ht : t ≤ 2 * m) →
          ∀ j : ℕ, (hj : j ≤ t) → cw₁.w ⟨j, by omega⟩ = cw₂.w ⟨j, by omega⟩ := by
        intro t; induction t with
        | zero =>
          intro _ j hj
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          exact cw₁.w_zero.trans cw₂.w_zero.symm
        | succ t ih =>
          intro ht j hj
          by_cases hjt : j ≤ t
          · exact ih (by omega) j hjt
          · have hjeq : j = t + 1 := by omega
            subst hjeq
            let s : Fin (2 * m) := ⟨t, by omega⟩
            have hsval : s.val = t := rfl
            have hpre_w : ∀ r : Fin (t + 1), cw₁.w ⟨r.val, by omega⟩ = cw₂.w ⟨r.val, by omega⟩ :=
              fun r ↦ ih (by omega) r.val (Nat.le_of_lt_succ r.isLt)
            by_cases hsI : s ∈ I
            · have hI_s₁ : isCanonTypeI cw₁ s := (Finset.mem_filter.mp (hI₁ ▸ hsI)).2
              have hI_s₂ : isCanonTypeI cw₂ s := (Finset.mem_filter.mp (hI₂ ▸ hsI)).2
              have hv1 := cw₁.first_order s hI_s₁; have hv2 := cw₂.first_order s hI_s₂
              have himg : Finset.image (fun r : Fin (t + 1) ↦ cw₁.w ⟨r.val, by omega⟩) Finset.univ =
                  Finset.image (fun r : Fin (t + 1) ↦ cw₂.w ⟨r.val, by omega⟩) Finset.univ := by
                congr 1; funext r; exact hpre_w r
              exact Fin.ext (by
                change (cw₁.w ⟨s.val + 1, by omega⟩).val = (cw₂.w ⟨s.val + 1, by omega⟩).val
                rw [hv1, hv2, himg])
            · have hnotI₁ : ¬ isCanonTypeI cw₁ s := fun h ↦ hsI (hI₁ ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h⟩)
              have hnotI₂ : ¬ isCanonTypeI cw₂ s := fun h ↦ hsI (hI₂ ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h⟩)
              by_cases hsD₁ : s ∈ downSet cw₁
              · have hsD₂ : s ∈ downSet cw₂ := hD_val ▸ hsD₁
                have hds₁ : isDownStep cw₁ s := (Finset.mem_filter.mp hsD₁).2.2
                have hds₂ : isDownStep cw₂ s := (Finset.mem_filter.mp hsD₂).2.2
                have hnz₁ := ((tree_walk_step_dichotomy cw₁ (by rw [htr₁]; omega) s).1 hds₁).1
                have hnz₂ := ((tree_walk_step_dichotomy cw₂ (by rw [htr₂]; omega) s).1 hds₂).1
                have hval_eq : (cw₁.w ⟨s.val + 1, by omega⟩).val - 1 =
                    (cw₂.w ⟨s.val + 1, by omega⟩).val - 1 :=
                  congrArg Fin.val (hsnd_eq s hsD₁ hsD₂)
                exact Fin.ext (by
                  change (cw₁.w ⟨s.val + 1, by omega⟩).val = (cw₂.w ⟨s.val + 1, by omega⟩).val
                  omega)
              · have hsD₂ : s ∉ downSet cw₂ := hD_val ▸ hsD₁
                have hup₁ : ¬ isDownStep cw₁ s := fun hd ↦
                  hsD₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotI₁, hd⟩)
                have hup₂ : ¬ isDownStep cw₂ s := fun hd ↦
                  hsD₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotI₂, hd⟩)
                have hp₁ := ((tree_walk_step_dichotomy cw₁ (by rw [htr₁]; omega) s).2 hup₁).2.1
                have hp₂ := ((tree_walk_step_dichotomy cw₂ (by rw [htr₂]; omega) s).2 hup₂).2.1
                have hnz₁ := ((tree_walk_step_dichotomy cw₁ (by rw [htr₁]; omega) s).2 hup₁).1
                have hnz₂ := ((tree_walk_step_dichotomy cw₂ (by rw [htr₂]; omega) s).2 hup₂).1
                have hu_eq : cw₁.w ⟨t, by omega⟩ = cw₂.w ⟨t, by omega⟩ := ih (by omega) t le_rfl
                have hfs₁_lt : (firstStep' cw₁ hnz₁).val < t := by
                  by_contra hge
                  exact (firstStep_basic cw₁ hnz₁).1 s (by omega) (firstStep_basic cw₁ hnz₁).2.symm
                have hfs_eq : (firstStep' cw₁ hnz₁).val = (firstStep' cw₂ hnz₂).val := by
                  have hb₁ := firstStep_basic cw₁ hnz₁
                  have hb₂ := firstStep_basic cw₂ hnz₂
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hle_t : (firstStep' cw₁ hnz₁).val + 1 ≤ t := by omega
                    have hw_eq := ih (by omega) ((firstStep' cw₁ hnz₁).val + 1) hle_t
                    exact hb₂.1 ⟨(firstStep' cw₁ hnz₁).val + 1, by omega⟩
                      (show (firstStep' cw₁ hnz₁).val + 1 ≤ (firstStep' cw₂ hnz₂).val by omega)
                      (hw_eq.symm.trans (hb₁.2.trans (hu_eq.trans hb₂.2.symm)))
                  · have hle_t : (firstStep' cw₂ hnz₂).val + 1 ≤ t := by omega
                    have hw_eq := ih (by omega) ((firstStep' cw₂ hnz₂).val + 1) hle_t
                    exact hb₁.1 ⟨(firstStep' cw₂ hnz₂).val + 1, by omega⟩
                      (show (firstStep' cw₂ hnz₂).val + 1 ≤ (firstStep' cw₁ hnz₁).val by omega)
                      (hw_eq.trans (hb₂.2.trans (hu_eq.symm.trans hb₁.2.symm)))
                have htp_eq : treeParent cw₁ (cw₁.w ⟨s.val, by omega⟩) =
                    treeParent cw₂ (cw₂.w ⟨s.val, by omega⟩) := by
                  simp only [treeParent, hnz₁, hnz₂, ↓reduceDIte]
                  simpa [hfs_eq] using ih (by omega) (firstStep' cw₁ hnz₁).val (by omega)
                exact hp₁.trans (htp_eq.trans hp₂.symm)
      apply Subtype.ext; cases cw₁; cases cw₂; congr; funext r
      exact hw (2 * m) le_rfl r.val (Nat.le_of_lt_succ r.isLt)
    have hcard_le : Nat.card SubT ≤ Fintype.card CodeT := by
      rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective encT hencT_inj
    refine hcard_le.trans ?_
    rw [Fintype.card_sigma]
    have hconst : ∀ d : PCard, Fintype.card ({s : Fin (2 * m) // s ∈ d.val} → Fin (v - 1)) =
        (v - 1) ^ k := fun d ↦ by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        (Finset.mem_powersetCard.mp d.property).2]
    simp_rw [hconst]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, hcompI_card]
  · simp only [hkr, ↓reduceIte]
    let fmax := min (m + k) (3 * k + r)
    let AllF : Finset (Finset (Fin (2 * m))) := compI.powerset.filter (fun F ↦ F.card ≤ fmax)
    let CodeC := Σ (F : {F : Finset (Fin (2 * m)) // F ∈ AllF}),
      ({s : Fin (2 * m) // s ∈ F.val} → Fin (v - 1))
    let freeSet (cw : CanonWalk m v) : Finset (Fin (2 * m)) :=
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isFreeStep' cw s)
    let SubC := {cw : CanonWalk m v //
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s) = I ∧ canonEdgeCard cw = m - r}
    have hfree_mem : ∀ x : SubC, freeSet x.val ∈ AllF := fun ⟨cw, hI_eq, hed⟩ ↦ by
      have hsub : freeSet cw ⊆ compI := fun s hs ↦ by
        have hFs : isFreeStep' cw s := (Finset.mem_filter.mp hs).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, fun hmI ↦ ?_⟩
        have hIs : isCanonTypeI cw s := (Finset.mem_filter.mp (hI_eq ▸ hmI)).2
        have h0 := (singleDeg_zero_of_typeI' cw hIs).1
        rcases hFs with hC | hR | hS2
        · exact hC.1 hIs
        · unfold isTypeR' at hR; omega
        · have := hS2.1; unfold isTypeS' at this; omega
      have h1 : (freeSet cw).card ≤ m + k := hcompI_card ▸ Finset.card_le_card hsub
      have h2 := (canonWalk_free_card_of_edges cw).2.2
      rw [hed] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
        le_min h1 (by simpa [freeSet] using (show (freeSet cw).card ≤ 3 * k + r by
          change (Finset.univ.filter _).card ≤ _ at h2 ⊢; omega))⟩
    let encC : SubC → CodeC := fun x ↦
      ⟨⟨freeSet x.val, hfree_mem x⟩, fun s ↦
        skipSelf hv_ge2 (x.val.w ⟨s.val.val, by omega⟩) (x.val.w ⟨s.val.val + 1, by omega⟩)
          (x.val.ne_succ s.val).symm⟩
    have hencC_inj : Function.Injective encC := by
      intro x₁ x₂ heq
      rcases x₁ with ⟨cw₁, hI₁, hed₁⟩; rcases x₂ with ⟨cw₂, hI₂, hed₂⟩
      have hF_val : freeSet cw₁ = freeSet cw₂ :=
        congrArg Subtype.val (congrArg Sigma.fst heq)
      have hsnd_eq : ∀ (s : Fin (2 * m)) (hs₁ : s ∈ freeSet cw₁) (hs₂ : s ∈ freeSet cw₂),
          (encC ⟨cw₁, hI₁, hed₁⟩).2 ⟨s, hs₁⟩ = (encC ⟨cw₂, hI₂, hed₂⟩).2 ⟨s, hs₂⟩ := by
        intro s hs₁ hs₂
        have hsigma : ∀ (a b : CodeC), a = b →
            ∀ (s : Fin (2 * m)) (ha : s ∈ a.1.val) (hb : s ∈ b.1.val),
              a.2 ⟨s, ha⟩ = b.2 ⟨s, hb⟩ := by
          rintro ⟨d₁, g₁⟩ ⟨d₂, g₂⟩ hab s ha hb; cases hab; rfl
        exact hsigma _ _ heq s hs₁ hs₂
      have hw : ∀ t : ℕ, (ht : t ≤ 2 * m) →
          ∀ j : ℕ, (hj : j ≤ t) → cw₁.w ⟨j, by omega⟩ = cw₂.w ⟨j, by omega⟩ := by
        intro t; induction t with
        | zero =>
          intro _ j hj
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          exact cw₁.w_zero.trans cw₂.w_zero.symm
        | succ t ih =>
          intro ht j hj
          by_cases hjt : j ≤ t
          · exact ih (by omega) j hjt
          · have hjeq : j = t + 1 := by omega
            subst hjeq
            let s : Fin (2 * m) := ⟨t, by omega⟩
            have hsval : s.val = t := rfl
            have hpre_w : ∀ r : Fin (t + 1), cw₁.w ⟨r.val, by omega⟩ = cw₂.w ⟨r.val, by omega⟩ :=
              fun r ↦ ih (by omega) r.val (Nat.le_of_lt_succ r.isLt)
            have hpre_cnt : ∀ ed : Fin v × Fin v,
                prefixCount' cw₁ t ed = prefixCount' cw₂ t ed := fun ed ↦ by
              unfold prefixCount'; congr 1; ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have he : r.val < t → canonStepEdge cw₁ r = canonStepEdge cw₂ r := fun hr ↦ by
                simp only [canonStepEdge, ih (by omega) r.val (by omega),
                  ih (by omega) (r.val + 1) (by omega)]
              exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, (he hr).symm.trans h⟩,
                fun ⟨hr, h⟩ ↦ ⟨hr, (he hr).trans h⟩⟩
            by_cases hsI : s ∈ I
            · have hI_s₁ : isCanonTypeI cw₁ s := (Finset.mem_filter.mp (hI₁ ▸ hsI)).2
              have hI_s₂ : isCanonTypeI cw₂ s := (Finset.mem_filter.mp (hI₂ ▸ hsI)).2
              have hv1 := cw₁.first_order s hI_s₁; have hv2 := cw₂.first_order s hI_s₂
              have himg : Finset.image (fun r : Fin (t + 1) ↦ cw₁.w ⟨r.val, by omega⟩) Finset.univ =
                  Finset.image (fun r : Fin (t + 1) ↦ cw₂.w ⟨r.val, by omega⟩) Finset.univ := by
                congr 1; funext r; exact hpre_w r
              exact Fin.ext (by
                change (cw₁.w ⟨s.val + 1, by omega⟩).val = (cw₂.w ⟨s.val + 1, by omega⟩).val
                rw [hv1, hv2, himg])
            · have hnotI₁ : ¬ isCanonTypeI cw₁ s := fun h ↦ hsI (hI₁ ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h⟩)
              have hnotI₂ : ¬ isCanonTypeI cw₂ s := fun h ↦ hsI (hI₂ ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h⟩)
              have hu_eq : cw₁.w ⟨t, by omega⟩ = cw₂.w ⟨t, by omega⟩ := ih (by omega) t le_rfl
              by_cases hsF₁ : s ∈ freeSet cw₁
              · have hsF₂ : s ∈ freeSet cw₂ := hF_val ▸ hsF₁
                have hsk : skipSelf hv_ge2 (cw₁.w ⟨t, by omega⟩) (cw₁.w ⟨t + 1, by omega⟩)
                    (cw₁.ne_succ s).symm =
                  skipSelf hv_ge2 (cw₂.w ⟨t, by omega⟩) (cw₂.w ⟨t + 1, by omega⟩)
                    (cw₂.ne_succ s).symm := hsnd_eq s hsF₁ hsF₂
                have hw₁_ne : cw₁.w ⟨t + 1, by omega⟩ ≠ cw₂.w ⟨t, by omega⟩ :=
                  fun h ↦ (cw₁.ne_succ s).symm (h.trans hu_eq.symm)
                have hsk_congr : ∀ (a b : Fin v) (hab : a = b) (w : Fin v)
                    (ha : w ≠ a) (hb : w ≠ b),
                    skipSelf hv_ge2 a w ha = skipSelf hv_ge2 b w hb := by
                  intro a b hab w ha hb; subst hab; rfl
                exact skipSelf_inj hv_ge2 (cw₂.w ⟨t, by omega⟩) (cw₁.w ⟨t + 1, by omega⟩)
                  (cw₂.w ⟨t + 1, by omega⟩) hw₁_ne (cw₂.ne_succ s).symm
                  ((hsk_congr _ _ hu_eq.symm _ _ _).trans hsk)
              · have hsF₂ : s ∉ freeSet cw₂ := hF_val ▸ hsF₁
                have hnotF₁ : ¬ isFreeStep' cw₁ s := fun h ↦
                  hsF₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hnotF₂ : ¬ isFreeStep' cw₂ s := fun h ↦
                  hsF₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                let u := cw₁.w ⟨t, by omega⟩
                have hS₁ : isTypeS' cw₁ s ∧ singleDeg' cw₁ t u ≤ 1 := by
                  unfold isFreeStep' isTypeC' isTypeR' isTypeSGe2' isTypeS' at hnotF₁
                  push Not at hnotF₁
                  have h1 := hnotF₁.1 hnotI₁; have h2 := hnotF₁.2.1; rw [hsval] at h1 h2
                  have hpc : prefixCount' cw₁ t (canonStepEdge cw₁ s) = 1 := by omega
                  have h3 : singleDeg' cw₁ t u < 2 := hnotF₁.2.2 hpc
                  exact ⟨hpc, by omega⟩
                have hS₂ : isTypeS' cw₂ s := by
                  unfold isFreeStep' isTypeC' isTypeR' isTypeSGe2' isTypeS' at hnotF₂
                  push Not at hnotF₂
                  have h1 := hnotF₂.1 hnotI₂; have h2 := hnotF₂.2.1
                  unfold isTypeS'; rw [hsval] at h1 h2 ⊢; omega
                let S := Finset.univ.filter (fun y : Fin v ↦
                  y ≠ u ∧ prefixCount' cw₁ t (min u y, max u y) = 1)
                have hm₁ : cw₁.w ⟨t + 1, by omega⟩ ∈ S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cw₁.ne_succ s).symm, hS₁.1⟩
                have hm₂ : cw₂.w ⟨t + 1, by omega⟩ ∈ S := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h ↦ (cw₂.ne_succ s).symm (h.trans hu_eq), ?_⟩
                  rw [hpre_cnt, show (min u (cw₂.w ⟨t + 1, by omega⟩),
                    max u (cw₂.w ⟨t + 1, by omega⟩)) = canonStepEdge cw₂ s by
                      dsimp only [canonStepEdge, s, u]; rw [hu_eq]]
                  exact hS₂
                exact Finset.card_le_one.mp hS₁.2 _ hm₁ _ hm₂
      apply Subtype.ext; cases cw₁; cases cw₂; congr; funext r
      exact hw (2 * m) le_rfl r.val (Nat.le_of_lt_succ r.isLt)
    have hcard_le : Nat.card SubC ≤ Fintype.card CodeC := by
      rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective encC hencC_inj
    refine hcard_le.trans ?_
    rw [Fintype.card_sigma]
    have hconst : ∀ d : {F : Finset (Fin (2 * m)) // F ∈ AllF},
        Fintype.card ({s : Fin (2 * m) // s ∈ d.val} → Fin (v - 1)) = (v - 1) ^ d.val.card :=
            fun d ↦ by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simp_rw [hconst]
    rw [Finset.sum_coe_sort AllF (fun F ↦ (v - 1) ^ F.card)]
    have hpart : AllF = (Finset.range (fmax + 1)).biUnion (fun f ↦ compI.powersetCard f) := by
      ext F; simp only [AllF, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨F.card, Nat.lt_succ_of_le h2, h1, rfl⟩,
        fun ⟨f, hf, h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine le_of_eq (Finset.sum_congr rfl fun f _ ↦ ?_)
      have hc : ∀ F ∈ compI.powersetCard f, (v - 1) ^ F.card = (v - 1) ^ f :=
        fun _ hF ↦ by rw [(Finset.mem_powersetCard.mp hF).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        hcompI_card]
    · intro f₁ _ f₂ _ hne
      exact Finset.disjoint_left.mpr fun F h1 h2 ↦
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

end CanonWalkTree

end ProbabilityTheory
