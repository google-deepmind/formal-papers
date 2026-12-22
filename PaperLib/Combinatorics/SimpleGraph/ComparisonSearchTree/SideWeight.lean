/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree.Irreducible
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort

/-!
# Side-Weight Monotonicity and Root Comparison Thresholds

This module formalizes node side-weights (`PaperLib.TwoWaySearchTree.sideWeight`), monotone
side-weight trees (`PaperLib.TwoWaySearchTree.HasMonotoneSideWeights`), side-weight monotonicity
for optimal irreducible 2-way comparison search trees, the root-maximum-weight (RMLK) property
for optimal equal-to roots, and the upper and lower root comparison thresholds
(`PaperLib.TwoWaySearchTree.upperRootThreshold`,
`PaperLib.TwoWaySearchTree.lowerRootThreshold`) together with their foundational bounds and
small-instance base cases.

## Main declarations

- `PaperLib.TwoWaySearchTree.sideWeight`: root side-weight of a `TwoWaySearchTree` on a finite
  key set `s`.
- `PaperLib.TwoWaySearchTree.HasMonotoneSideWeights`: recursive side-weight monotonicity
  invariant along root-to-leaf paths.
- `PaperLib.TwoWaySearchTree.IsOptimalOn.hasMonotoneSideWeights`: every irreducible optimal tree
  on nonnegative weights has monotone side-weights.
- `PaperLib.TwoWaySearchTree.IsOptimalOn.le_root_eqNode`: root-maximum-weight (RMLK) property
  for optimal equal-to roots when `3 ≤ s.card`.
- `PaperLib.TwoWaySearchTree.IsUpperRootThreshold`,
  `PaperLib.TwoWaySearchTree.IsLowerRootThreshold`,
  `PaperLib.TwoWaySearchTree.upperRootThreshold`,
  `PaperLib.TwoWaySearchTree.lowerRootThreshold`: universal root comparison weight thresholds and
  universe-polymorphic transfer.
- `PaperLib.TwoWaySearchTree.exists_optimal_eqNode_of_card_eq_two`,
  `PaperLib.TwoWaySearchTree.exists_optimal_eqNode_of_card_eq_three`,
  `PaperLib.TwoWaySearchTree.one_quarter_le_upperRootThreshold`,
  `PaperLib.TwoWaySearchTree.upperRootThreshold_le_one`,
  `PaperLib.TwoWaySearchTree.zero_le_lowerRootThreshold`,
  `PaperLib.TwoWaySearchTree.lowerRootThreshold_le_one_third`: threshold bounds `[1 / 4, 1]` and
  `[0, 1 / 3]` and `n ∈ {2, 3}` base cases.

## References

- T. C. Hu and A. C. Tucker, *Optimal Computer Search Trees and Variable-Length Alphabetical
  Codes*, SIAM J. Appl. Math. (1971), `doi:10.1137/0121057`.
- T. C. Hu and K. C. Tan, *Path Length of Binary Search Trees*, SIAM J. Appl. Math. (1972),
  `doi:10.1137/0122024`.
- L. Devroye, *A note on the height of binary search trees*, J. ACM (1986),
  `doi:10.1145/5925.5930`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer (1993), `doi:10.1007/978-3-642-78240-4`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge Univ. Press (2009),
  `doi:10.1017/cbo9780511801655`.
* Sunny Atalig, Marek Chrobak, *A Tight Threshold Bound for Search Trees with 2-way
  Comparisons*, arXiv:2312.03896 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace TwoWaySearchTree

section SideWeight
variable {α : Type*} [LinearOrder α]

/-- Root side-weight of a 2-way comparison search tree `T` with respect to key weights `w` and
active key subset `s`: `0` at a leaf, `w k` at `eqNode k`, and
`min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·)))` at `ltNode k`. -/
noncomputable def sideWeight (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) : ℝ :=
  match T with
  | .leaf _ => 0
  | .eqNode k _ _ => w k
  | .ltNode k _ _ => min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·)))

lemma sideWeight_def (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    T.sideWeight w s =
      match T with
      | .leaf _ => 0
      | .eqNode k _ _ => w k
      | .ltNode k _ _ => min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) := by
  cases T <;> rfl

@[simp, grind =]
theorem sideWeight_leaf (k : α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.leaf k).sideWeight w s = 0 := by
  dsimp only [sideWeight]

@[simp, grind =]
theorem sideWeight_eqNode (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.eqNode k l r).sideWeight w s = w k := by
  dsimp only [sideWeight]

@[simp, grind =]
theorem sideWeight_ltNode (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.ltNode k l r).sideWeight w s =
      min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) := by
  dsimp only [sideWeight]

/-- Evaluation of `sideWeight` at an unspecified comparison constructor `mkNode`. -/
theorem sideWeight_mkNode (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α)
    (w : α → ℝ) (s : Finset α) :
    (mkNode kind k eqGe neLt).sideWeight w s =
      match kind with
      | .eq => w k
      | .lt => min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) := by
  cases kind <;> rfl

/-- The root side-weight of any irreducible tree on nonnegative weights is nonnegative. -/
theorem sideWeight_nonneg {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hirr : T.IsIrreducibleOn s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    0 ≤ T.sideWeight w s := by
  cases T with
  | leaf k => rw [sideWeight_leaf]
  | eqNode k l r =>
      rw [sideWeight_eqNode]
      exact hw k (isIrreducibleOn_eqNode_iff.mp hirr).1
  | ltNode k l r =>
      rw [sideWeight_ltNode]
      exact le_min
        (weight_nonneg (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)))
        (weight_nonneg (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)))

/-- The root side-weight of any irreducible tree on nonnegative weights is bounded above by the
total active key weight `weight w s`. -/
theorem sideWeight_le_weight {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hirr : T.IsIrreducibleOn s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    T.sideWeight w s ≤ weight w s := by
  cases T with
  | leaf k =>
      rw [sideWeight_leaf]
      exact weight_nonneg hw
  | eqNode k l r =>
      rw [sideWeight_eqNode]
      exact single_le_weight (isIrreducibleOn_eqNode_iff.mp hirr).1 hw
  | ltNode k l r =>
      rw [sideWeight_ltNode]
      exact le_trans (min_le_left _ _)
        (weight_le_weight_of_subset (Finset.filter_subset _ _) hw)

/-- The root side-weight of `mkNode kind k eqGe neLt` is bounded above by
`weight w (eqGeKeys kind k s)` whenever `kind = .eq` implies `k ∈ s`. -/
theorem sideWeight_le_weight_eqGeKeys {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} (hk : kind = .eq → k ∈ s) :
    (mkNode kind k eqGe neLt).sideWeight w s ≤ weight w (eqGeKeys kind k s) := by
  cases kind
  · rw [sideWeight_mkNode, eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (hk rfl) h),
      weight_singleton]
  · rw [sideWeight_mkNode, eqGeKeys_lt]
    exact min_le_right _ _

/-- The side-weight of `ltNode k l r` is at most the total weight of the `< k` branch. -/
theorem sideWeight_ltNode_le_left (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.ltNode k l r).sideWeight w s ≤ weight w (s.filter (· < k)) :=
  min_le_left _ _

/-- The side-weight of `ltNode k l r` is at most the total weight of the `k ≤ ·` branch. -/
theorem sideWeight_ltNode_le_right (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.ltNode k l r).sideWeight w s ≤ weight w (s.filter (k ≤ ·)) :=
  min_le_right _ _

end SideWeight

section MonotoneSideWeights
variable {α : Type*} [LinearOrder α]

/-- `T.HasMonotoneSideWeights w s` holds when every internal node of `T` with active key subset
`sᵤ` has root side-weight at least the root side-weight of each of its direct children on their
induced active subsets. -/
def HasMonotoneSideWeights (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) : Prop :=
  match T with
  | .leaf _ => True
  | .eqNode k l r =>
      l.sideWeight w (if k ∈ s then {k} else ∅) ≤ w k ∧
        r.sideWeight w (s.erase k) ≤ w k ∧
        l.HasMonotoneSideWeights w (if k ∈ s then {k} else ∅) ∧
        r.HasMonotoneSideWeights w (s.erase k)
  | .ltNode k l r =>
      l.sideWeight w (s.filter (· < k)) ≤
          min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
        r.sideWeight w (s.filter (k ≤ ·)) ≤
          min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
        l.HasMonotoneSideWeights w (s.filter (· < k)) ∧
        r.HasMonotoneSideWeights w (s.filter (k ≤ ·))

lemma hasMonotoneSideWeights_def (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    T.HasMonotoneSideWeights w s =
      match T with
      | .leaf _ => True
      | .eqNode k l r =>
          l.sideWeight w (if k ∈ s then {k} else ∅) ≤ w k ∧
            r.sideWeight w (s.erase k) ≤ w k ∧
            l.HasMonotoneSideWeights w (if k ∈ s then {k} else ∅) ∧
            r.HasMonotoneSideWeights w (s.erase k)
      | .ltNode k l r =>
          l.sideWeight w (s.filter (· < k)) ≤
              min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
            r.sideWeight w (s.filter (k ≤ ·)) ≤
              min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
            l.HasMonotoneSideWeights w (s.filter (· < k)) ∧
            r.HasMonotoneSideWeights w (s.filter (k ≤ ·)) := by
  cases T <;> rfl

@[simp, grind =]
theorem hasMonotoneSideWeights_leaf (k : α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.leaf k).HasMonotoneSideWeights w s ↔ True :=
  Iff.rfl

@[grind =]
theorem hasMonotoneSideWeights_eqNode_iff {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} :
    (TwoWaySearchTree.eqNode k l r).HasMonotoneSideWeights w s ↔
      l.sideWeight w (if k ∈ s then {k} else ∅) ≤ w k ∧
        r.sideWeight w (s.erase k) ≤ w k ∧
        l.HasMonotoneSideWeights w (if k ∈ s then {k} else ∅) ∧
        r.HasMonotoneSideWeights w (s.erase k) :=
  Iff.rfl

@[grind =]
theorem hasMonotoneSideWeights_ltNode_iff {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} :
    (TwoWaySearchTree.ltNode k l r).HasMonotoneSideWeights w s ↔
      l.sideWeight w (s.filter (· < k)) ≤
          min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
        r.sideWeight w (s.filter (k ≤ ·)) ≤
          min (weight w (s.filter (· < k))) (weight w (s.filter (k ≤ ·))) ∧
        l.HasMonotoneSideWeights w (s.filter (· < k)) ∧
        r.HasMonotoneSideWeights w (s.filter (k ≤ ·)) :=
  Iff.rfl

theorem hasMonotoneSideWeights_mkNode_iff {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α} :
    (mkNode kind k eqGe neLt).HasMonotoneSideWeights w s ↔
      eqGe.sideWeight w (eqGeKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s ∧
        neLt.sideWeight w (neLtKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s ∧
        eqGe.HasMonotoneSideWeights w (eqGeKeys kind k s) ∧
        neLt.HasMonotoneSideWeights w (neLtKeys kind k s) := by
  cases kind
  · simp only [mkNode_eq, hasMonotoneSideWeights_eqNode_iff, eqGeKeys_eq, neLtKeys_eq,
      sideWeight_eqNode]
  · simp only [mkNode_lt, hasMonotoneSideWeights_ltNode_iff, sideWeight_ltNode,
      eqGeKeys_lt, neLtKeys_lt]
    tauto

/-- Child `eqGe` side-weight bound extracted from `HasMonotoneSideWeights` at `mkNode`. -/
theorem HasMonotoneSideWeights.eqGe_sideWeight_le {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : (mkNode kind k eqGe neLt).HasMonotoneSideWeights w s) :
    eqGe.sideWeight w (eqGeKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s :=
  (hasMonotoneSideWeights_mkNode_iff.mp h).1

/-- Child `neLt` side-weight bound extracted from `HasMonotoneSideWeights` at `mkNode`. -/
theorem HasMonotoneSideWeights.neLt_sideWeight_le {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : (mkNode kind k eqGe neLt).HasMonotoneSideWeights w s) :
    neLt.sideWeight w (neLtKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s :=
  (hasMonotoneSideWeights_mkNode_iff.mp h).2.1

/-- Monotone side-weight invariant inherited by the `eqGe` child of `mkNode`. -/
theorem HasMonotoneSideWeights.eqGe_of_mkNode {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : (mkNode kind k eqGe neLt).HasMonotoneSideWeights w s) :
    eqGe.HasMonotoneSideWeights w (eqGeKeys kind k s) :=
  (hasMonotoneSideWeights_mkNode_iff.mp h).2.2.1

/-- Monotone side-weight invariant inherited by the `neLt` child of `mkNode`. -/
theorem HasMonotoneSideWeights.neLt_of_mkNode {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : (mkNode kind k eqGe neLt).HasMonotoneSideWeights w s) :
    neLt.HasMonotoneSideWeights w (neLtKeys kind k s) :=
  (hasMonotoneSideWeights_mkNode_iff.mp h).2.2.2

/-- Monotone side-weight invariant inherited by the right (`≠`) child of `eqNode`. -/
theorem HasMonotoneSideWeights.right_of_eqNode {k : α} {l r : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (h : (TwoWaySearchTree.eqNode k l r).HasMonotoneSideWeights w s) :
    r.HasMonotoneSideWeights w (s.erase k) :=
  (hasMonotoneSideWeights_eqNode_iff.mp h).2.2.2

/-- Monotone side-weight invariant inherited by the left (`<`) child of `ltNode`. -/
theorem HasMonotoneSideWeights.left_of_ltNode {k : α} {l r : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (h : (TwoWaySearchTree.ltNode k l r).HasMonotoneSideWeights w s) :
    l.HasMonotoneSideWeights w (s.filter (· < k)) :=
  (hasMonotoneSideWeights_ltNode_iff.mp h).2.2.1

/-- Monotone side-weight invariant inherited by the right (`≥`) child of `ltNode`. -/
theorem HasMonotoneSideWeights.right_of_ltNode {k : α} {l r : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (h : (TwoWaySearchTree.ltNode k l r).HasMonotoneSideWeights w s) :
    r.HasMonotoneSideWeights w (s.filter (k ≤ ·)) :=
  (hasMonotoneSideWeights_ltNode_iff.mp h).2.2.2

private theorem filter_erase_comm (p : α → Prop) [DecidablePred p] (s : Finset α) (a : α) :
    (s.filter p).erase a = (s.erase a).filter p := by
  ext q
  simp only [Finset.mem_erase, Finset.mem_filter]
  tauto

private theorem filter_ge_eq_erase_filter_ge_of_lt {s : Finset α} {a b : α} (hab : a < b) :
    s.filter (b ≤ ·) = (s.erase a).filter (b ≤ ·) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hq, hqb⟩ ↦ ⟨⟨ne_of_gt (lt_of_lt_of_le hab hqb), hq⟩, hqb⟩,
    fun ⟨⟨_, hq⟩, hqb⟩ ↦ ⟨hq, hqb⟩⟩

private theorem filter_lt_eq_erase_filter_lt_of_le {s : Finset α} {a b : α} (hba : b ≤ a) :
    s.filter (· < b) = (s.erase a).filter (· < b) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hq, hqb⟩ ↦ ⟨⟨ne_of_lt (lt_of_lt_of_le hqb hba), hq⟩, hqb⟩,
    fun ⟨⟨_, hq⟩, hqb⟩ ↦ ⟨hq, hqb⟩⟩

private theorem eqNode_neLt_sideWeight_le {a : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (hirr : (TwoWaySearchTree.eqNode a l r).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.eqNode a l r).IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    r.sideWeight w (s.erase a) ≤ w a := by
  obtain ⟨ha, -, -, hr_irr⟩ := isIrreducibleOn_eqNode_iff.mp hirr
  obtain ⟨hl, hr⟩ := isSearchTreeOn_eqNode_iff.mp hopt.isSearchTreeOn
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)] at hl
  cases r with
  | leaf _ =>
      rw [sideWeight_leaf]
      exact hw a ha
  | eqNode b l₂ r₂ =>
      rw [sideWeight_eqNode]
      obtain ⟨hb, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hr_irr
      obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_eqNode_iff.mp hr
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)] at hl₂
      have her_comm : (s.erase b).erase a = (s.erase a).erase b := by
        ext q; simp only [Finset.mem_erase]; tauto
      have hr₂' : r₂.IsSearchTreeOn ((s.erase b).erase a) := by rwa [her_comm]
      have hT' : (TwoWaySearchTree.eqNode b l₂ (.eqNode a l r₂)).IsSearchTreeOn s := by
        rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hbs h)]
        refine ⟨hl₂, ?_⟩
        rw [isSearchTreeOn_eqNode_iff,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hba.symm, ha⟩) h)]
        exact ⟨hl, hr₂'⟩
      have hle := hopt.cost_le hT'
      rw [cost_eqNode_mem ha, cost_eqNode_mem hb, cost_eqNode_mem hbs,
        cost_eqNode_mem (Finset.mem_erase.mpr ⟨hba.symm, ha⟩), her_comm] at hle
      linarith [weight_erase_add ha (w := w), weight_erase_add hbs (w := w)]
  | ltNode b l₂ r₂ =>
      rw [sideWeight_ltNode]
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_ltNode_iff.mp hr
      rcases lt_or_ge a b with hab | hba
      · refine le_trans (min_le_right _ _) ?_
        have hmem_lt : a ∈ s.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
        have her := filter_erase_comm (· < b) s a
        have hge := filter_ge_eq_erase_filter_ge_of_lt (s := s) hab
        have hT' : (TwoWaySearchTree.ltNode b (.eqNode a l l₂) r₂).IsSearchTreeOn s := by
          rw [isSearchTreeOn_ltNode_iff]
          refine ⟨?_, by rwa [hge]⟩
          rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hmem_lt h), her]
          exact ⟨hl, hl₂⟩
        have hle := hopt.cost_le hT'
        rw [cost_eqNode_mem ha, cost_ltNode, cost_ltNode, cost_eqNode_mem hmem_lt,
          her, hge] at hle
        have hw1 := weight_erase_add ha (w := w)
        have hw2 := weight_filter_lt_add_ge w b s
        rw [hge] at hw2
        linarith
      · refine le_trans (min_le_left _ _) ?_
        have hmem_ge : a ∈ s.filter (b ≤ ·) := Finset.mem_filter.mpr ⟨ha, hba⟩
        have her := filter_erase_comm (b ≤ ·) s a
        have hlt := filter_lt_eq_erase_filter_lt_of_le (s := s) hba
        have hT' : (TwoWaySearchTree.ltNode b l₂ (.eqNode a l r₂)).IsSearchTreeOn s := by
          rw [isSearchTreeOn_ltNode_iff]
          refine ⟨by rwa [hlt], ?_⟩
          rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hmem_ge h), her]
          exact ⟨hl, hr₂⟩
        have hle := hopt.cost_le hT'
        rw [cost_eqNode_mem ha, cost_ltNode, cost_ltNode, cost_eqNode_mem hmem_ge,
          her, hlt] at hle
        have hw1 := weight_erase_add ha (w := w)
        have hw2 := weight_filter_lt_add_ge w b s
        rw [hlt] at hw2
        linarith

private theorem ltNode_right_sideWeight_le {a : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (hirr : (TwoWaySearchTree.ltNode a l r).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.ltNode a l r).IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    r.sideWeight w (s.filter (a ≤ ·)) ≤
      min (weight w (s.filter (· < a))) (weight w (s.filter (a ≤ ·))) := by
  obtain ⟨-, -, -, hr_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hl, hr⟩ := isSearchTreeOn_ltNode_iff.mp hopt.isSearchTreeOn
  refine le_min ?_ (sideWeight_le_weight hr_irr (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)))
  cases r with
  | leaf _ =>
      rw [sideWeight_leaf]
      exact weight_nonneg (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))
  | eqNode b l₂ r₂ =>
      rw [sideWeight_eqNode]
      obtain ⟨hb, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hr_irr
      obtain ⟨hbs, hab⟩ := Finset.mem_filter.mp hb
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_eqNode_iff.mp hr
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)] at hl₂
      have hflt := filter_lt_eq_erase_filter_lt_of_le (s := s) hab
      have hfge := filter_erase_comm (a ≤ ·) s b
      have hT' : (TwoWaySearchTree.eqNode b l₂ (.ltNode a l r₂)).IsSearchTreeOn s := by
        rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hbs h)]
        refine ⟨hl₂, ?_⟩
        rw [isSearchTreeOn_ltNode_iff, ← hflt, ← hfge]
        exact ⟨hl, hr₂⟩
      have hle := hopt.cost_le hT'
      rw [cost_ltNode, cost_eqNode_mem hb, cost_eqNode_mem hbs, cost_ltNode, ← hflt, ← hfge] at hle
      linarith [weight_filter_lt_add_ge w a s, weight_erase_add hbs (w := w)]
  | ltNode b l₂ r₂ =>
      rw [sideWeight_ltNode]
      refine le_trans (min_le_right _ _) ?_
      obtain ⟨⟨x, hx⟩, -, -, -⟩ := isIrreducibleOn_ltNode_iff.mp hr_irr
      obtain ⟨hx_ge, hxb⟩ := Finset.mem_filter.mp hx
      have hab : a < b := lt_of_le_of_lt (Finset.mem_filter.mp hx_ge).2 hxb
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_ltNode_iff.mp hr
      have h1 : (s.filter (· < b)).filter (· < a) = s.filter (· < a) := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hq, _⟩, hqa⟩ ↦ ⟨hq, hqa⟩, fun ⟨hq, hqa⟩ ↦ ⟨⟨hq, lt_trans hqa hab⟩, hqa⟩⟩
      have h2 : (s.filter (· < b)).filter (a ≤ ·) = (s.filter (a ≤ ·)).filter (· < b) := by
        ext q; simp only [Finset.mem_filter]; tauto
      have h3 : s.filter (b ≤ ·) = (s.filter (a ≤ ·)).filter (b ≤ ·) := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hq, hqb⟩ ↦ ⟨⟨hq, le_of_lt (lt_of_lt_of_le hab hqb)⟩, hqb⟩,
          fun ⟨⟨hq, _⟩, hqb⟩ ↦ ⟨hq, hqb⟩⟩
      have hT' : (TwoWaySearchTree.ltNode b (.ltNode a l l₂) r₂).IsSearchTreeOn s := by
        rw [isSearchTreeOn_ltNode_iff]
        refine ⟨?_, by rwa [h3]⟩
        rw [isSearchTreeOn_ltNode_iff, h1, h2]
        exact ⟨hl, hl₂⟩
      have hle := hopt.cost_le hT'
      rw [cost_ltNode, cost_ltNode, cost_ltNode, cost_ltNode, h1, h2, h3] at hle
      have hw1 := weight_filter_lt_add_ge w a s
      have hw2 := weight_filter_lt_add_ge w b s
      rw [h3] at hw2
      linarith

private theorem ltNode_left_sideWeight_le {a : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (hirr : (TwoWaySearchTree.ltNode a l r).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.ltNode a l r).IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    l.sideWeight w (s.filter (· < a)) ≤
      min (weight w (s.filter (· < a))) (weight w (s.filter (a ≤ ·))) := by
  obtain ⟨-, -, hl_irr, -⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hl, hr⟩ := isSearchTreeOn_ltNode_iff.mp hopt.isSearchTreeOn
  refine le_min (sideWeight_le_weight hl_irr (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))) ?_
  cases l with
  | leaf _ =>
      rw [sideWeight_leaf]
      exact weight_nonneg (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))
  | eqNode b l₂ r₂ =>
      rw [sideWeight_eqNode]
      obtain ⟨hb, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hl_irr
      obtain ⟨hbs, hba⟩ := Finset.mem_filter.mp hb
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_eqNode_iff.mp hl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)] at hl₂
      have hflt := filter_erase_comm (· < a) s b
      have hfge := filter_ge_eq_erase_filter_ge_of_lt (s := s) hba
      have hT' : (TwoWaySearchTree.eqNode b l₂ (.ltNode a r₂ r)).IsSearchTreeOn s := by
        rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hbs h)]
        refine ⟨hl₂, ?_⟩
        rw [isSearchTreeOn_ltNode_iff, ← hflt, ← hfge]
        exact ⟨hr₂, hr⟩
      have hle := hopt.cost_le hT'
      rw [cost_ltNode, cost_eqNode_mem hb, cost_eqNode_mem hbs, cost_ltNode, ← hflt, ← hfge] at hle
      linarith [weight_filter_lt_add_ge w a s, weight_erase_add hbs (w := w)]
  | ltNode b l₂ r₂ =>
      rw [sideWeight_ltNode]
      refine le_trans (min_le_left _ _) ?_
      obtain ⟨-, ⟨x, hx⟩, -, -⟩ := isIrreducibleOn_ltNode_iff.mp hl_irr
      obtain ⟨hx_lt, hbx⟩ := Finset.mem_filter.mp hx
      have hba : b < a := lt_of_le_of_lt hbx (Finset.mem_filter.mp hx_lt).2
      obtain ⟨hl₂, hr₂⟩ := isSearchTreeOn_ltNode_iff.mp hl
      have h1 : s.filter (· < b) = (s.filter (· < a)).filter (· < b) := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hq, hqb⟩ ↦ ⟨⟨hq, lt_trans hqb hba⟩, hqb⟩, fun ⟨⟨hq, _⟩, hqb⟩ ↦ ⟨hq, hqb⟩⟩
      have h2 : (s.filter (b ≤ ·)).filter (· < a) = (s.filter (· < a)).filter (b ≤ ·) := by
        ext q; simp only [Finset.mem_filter]; tauto
      have h3 : (s.filter (b ≤ ·)).filter (a ≤ ·) = s.filter (a ≤ ·) := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hq, _⟩, hqa⟩ ↦ ⟨hq, hqa⟩,
          fun ⟨hq, hqa⟩ ↦ ⟨⟨hq, le_trans (le_of_lt hba) hqa⟩, hqa⟩⟩
      have hT' : (TwoWaySearchTree.ltNode b l₂ (.ltNode a r₂ r)).IsSearchTreeOn s := by
        rw [isSearchTreeOn_ltNode_iff]
        refine ⟨by rwa [h1], ?_⟩
        rw [isSearchTreeOn_ltNode_iff, h2, h3]
        exact ⟨hr₂, hr⟩
      have hle := hopt.cost_le hT'
      rw [cost_ltNode, cost_ltNode, cost_ltNode, cost_ltNode, h1, h2, h3] at hle
      have hw1 := weight_filter_lt_add_ge w a s
      have hw2 := weight_filter_lt_add_ge w b s
      rw [h1] at hw2
      linarith

/-- Root-to-`eqGe` side-weight monotonicity for an optimal irreducible `mkNode` root. -/
theorem IsOptimalOn.sideWeight_eqGe_le {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hirr : (mkNode kind k eqGe neLt).IsIrreducibleOn s)
    (hopt : (mkNode kind k eqGe neLt).IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    eqGe.sideWeight w (eqGeKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s := by
  cases kind
  · rw [mkNode_eq] at hirr
    obtain ⟨hk, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hirr
    rw [mkNode_eq, eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      hirr.left_eq_leaf_of_eqNode, sideWeight_leaf, sideWeight_eqNode]
    exact hw k hk
  · exact ltNode_right_sideWeight_le hirr hopt hw

/-- Root-to-`neLt` side-weight monotonicity for an optimal irreducible `mkNode` root. -/
theorem IsOptimalOn.sideWeight_neLt_le {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hirr : (mkNode kind k eqGe neLt).IsIrreducibleOn s)
    (hopt : (mkNode kind k eqGe neLt).IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    neLt.sideWeight w (neLtKeys kind k s) ≤ (mkNode kind k eqGe neLt).sideWeight w s := by
  cases kind
  · exact eqNode_neLt_sideWeight_le hirr hopt hw
  · exact ltNode_left_sideWeight_le hirr hopt hw

/-- Every optimal irreducible 2-way comparison search tree on nonnegative key weights has
monotone side-weights along all root-to-leaf paths. -/
theorem IsOptimalOn.hasMonotoneSideWeights {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hirr : T.IsIrreducibleOn s) (hopt : T.IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    T.HasMonotoneSideWeights w s := by
  induction T generalizing s with
  | leaf k => simp
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, -, hl_irr, hr_irr⟩ := isIrreducibleOn_eqNode_iff.mp hirr
      have hl_sw := hopt.sideWeight_eqGe_le (kind := .eq) hirr hw
      have hr_sw := hopt.sideWeight_neLt_le (kind := .eq) hirr hw
      rw [mkNode_eq, eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        sideWeight_eqNode] at hl_sw
      rw [mkNode_eq, neLtKeys_eq, sideWeight_eqNode] at hr_sw
      rw [hasMonotoneSideWeights_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hl_opt := hopt.eqGe_of_mkNode (kind := .eq)
      rw [eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hl_opt
      refine ⟨hl_sw, hr_sw, ihl hl_irr hl_opt (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]; exact hw k hk),
        ihr hr_irr hopt.right_of_eqNode (fun q hq ↦ hw q (Finset.erase_subset _ _ hq))⟩
  | ltNode k l r ihl ihr =>
      obtain ⟨-, -, hl_irr, hr_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
      have hl_sw := hopt.sideWeight_neLt_le (kind := .lt) hirr hw
      have hr_sw := hopt.sideWeight_eqGe_le (kind := .lt) hirr hw
      rw [mkNode_lt, neLtKeys_lt, sideWeight_ltNode] at hl_sw
      rw [mkNode_lt, eqGeKeys_lt, sideWeight_ltNode] at hr_sw
      rw [hasMonotoneSideWeights_ltNode_iff]
      refine ⟨hl_sw, hr_sw,
        ihl hl_irr hopt.left_of_ltNode (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)),
        ihr hr_irr hopt.right_of_ltNode (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))⟩

end MonotoneSideWeights

section RMLK
variable {α : Type*} [LinearOrder α]

private def hasEqNodeAt : TwoWaySearchTree α → α → Prop
  | .leaf _, _ => False
  | .eqNode k l r, j => k = j ∨ l.hasEqNodeAt j ∨ r.hasEqNodeAt j
  | .ltNode _ l r, j => l.hasEqNodeAt j ∨ r.hasEqNodeAt j

private theorem le_sideWeight_of_hasEqNodeAt {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    {j : α} (hm : T.HasMonotoneSideWeights w s) (hj : T.hasEqNodeAt j) :
    w j ≤ T.sideWeight w s := by
  induction T generalizing s with
  | leaf _ => exact False.elim hj
  | eqNode k l r ihl ihr =>
      rw [hasMonotoneSideWeights_eqNode_iff] at hm
      rw [sideWeight_eqNode]
      rcases hj with rfl | hl | hr
      · exact le_rfl
      · exact le_trans (ihl hm.2.2.1 hl) hm.1
      · exact le_trans (ihr hm.2.2.2 hr) hm.2.1
  | ltNode k l r ihl ihr =>
      rw [hasMonotoneSideWeights_ltNode_iff] at hm
      rw [sideWeight_ltNode]
      rcases hj with hl | hr
      · exact le_trans (ihl hm.2.2.1 hl) hm.1
      · exact le_trans (ihr hm.2.2.2 hr) hm.2.1

private theorem exists_hasEqNodeAt_of_isIrreducibleOn {T : TwoWaySearchTree α} {s : Finset α}
    {j : α} (hirr : T.IsIrreducibleOn s) (hs : 2 ≤ s.card) (hj : j ∈ s) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsIrreducibleOn s ∧ (∀ x ∈ s, T'.depthOf x = T.depthOf x) ∧ T'.hasEqNodeAt j := by
  induction T generalizing s with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at hirr
      subst hirr
      simp at hs
  | eqNode k l r _ ihr =>
      obtain ⟨hk, hne, -, hr_irr⟩ := isIrreducibleOn_eqNode_iff.mp hirr
      have hl_eq : l = .leaf k := hirr.left_eq_leaf_of_eqNode
      subst hl_eq
      by_cases hjk : j = k
      · subst hjk; exact ⟨.eqNode j (.leaf j) r, hirr, fun _ _ ↦ rfl, Or.inl rfl⟩
      · have hj_er : j ∈ s.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
        by_cases hc : (s.erase k).card ≤ 1
        · have hs_er : s.erase k = {j} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hj_er, fun x hx ↦ Finset.card_le_one.mp hc x hx j hj_er⟩
          have hr_eq : r = .leaf j := by rw [hs_er] at hr_irr; exact hr_irr.eq_leaf_singleton
          subst hr_eq
          have hs_er_j : s.erase j = {k} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_singleton]
            refine ⟨fun ⟨hxj, hxs⟩ ↦ by_contra fun hxk ↦
              hxj (Finset.mem_singleton.mp (hs_er ▸ Finset.mem_erase.mpr ⟨hxk, hxs⟩)), ?_⟩
            rintro rfl; exact ⟨Ne.symm hjk, hk⟩
          refine ⟨.eqNode j (.leaf j) (.leaf k), ?_, ?_, Or.inl rfl⟩
          · rw [isIrreducibleOn_eqNode_iff, hs_er_j]
            exact ⟨hj, Finset.singleton_nonempty k,
              (isIrreducibleOn_leaf _ _).mpr rfl, (isIrreducibleOn_leaf _ _).mpr rfl⟩
          · intro x hx
            by_cases hxk : x = k
            · subst hxk; simp [Ne.symm hjk]
            · have hx_eq := Finset.mem_singleton.mp (hs_er ▸ Finset.mem_erase.mpr ⟨hxk, hx⟩)
              subst hx_eq; simp [hjk]
        · obtain ⟨r', hr'_irr, hr'_dep, hr'_eq⟩ := ihr hr_irr (by omega) hj_er
          refine ⟨.eqNode k (.leaf k) r', ?_, ?_, Or.inr (Or.inr hr'_eq)⟩
          · rw [isIrreducibleOn_eqNode_iff]
            exact ⟨hk, hne, (isIrreducibleOn_leaf _ _).mpr rfl, hr'_irr⟩
          · intro x hx
            rw [depthOf_eqNode, depthOf_eqNode]
            by_cases hxk : x = k
            · subst hxk; simp
            · simp [hxk, hr'_dep x (Finset.mem_erase.mpr ⟨hxk, hx⟩)]
  | ltNode k l r ihl ihr =>
      obtain ⟨hlt, hge, hl_irr, hr_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
      rcases lt_or_ge j k with hjk | hkj
      · have hjL : j ∈ s.filter (· < k) := Finset.mem_filter.mpr ⟨hj, hjk⟩
        by_cases hc : (s.filter (· < k)).card ≤ 1
        · have hsL : s.filter (· < k) = {j} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hjL, fun x hx ↦ Finset.card_le_one.mp hc x hx j hjL⟩
          have hl_eq : l = .leaf j := by rw [hsL] at hl_irr; exact hl_irr.eq_leaf_singleton
          subst hl_eq
          have hs_er_j : s.erase j = s.filter (k ≤ ·) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_filter]
            refine ⟨fun ⟨hxj, hxs⟩ ↦ ⟨hxs, le_of_not_gt fun hxk ↦
              hxj (Finset.mem_singleton.mp (hsL ▸ Finset.mem_filter.mpr ⟨hxs, hxk⟩))⟩,
              fun ⟨hxs, hkx⟩ ↦ ⟨ne_of_gt (lt_of_lt_of_le hjk hkx), hxs⟩⟩
          refine ⟨.eqNode j (.leaf j) r, ?_, ?_, Or.inl rfl⟩
          · rw [isIrreducibleOn_eqNode_iff, hs_er_j]
            exact ⟨hj, hge, (isIrreducibleOn_leaf _ _).mpr rfl, hr_irr⟩
          · intro x hx
            by_cases hxj : x = j
            · subst hxj; simp [hjk]
            · have hx_nlt : ¬ x < k := fun hxk ↦
                hxj (Finset.mem_singleton.mp (hsL ▸ Finset.mem_filter.mpr ⟨hx, hxk⟩))
              simp [hxj, hx_nlt]
        · obtain ⟨l', hl'_irr, hl'_dep, hl'_eq⟩ := ihl hl_irr (by omega) hjL
          refine ⟨.ltNode k l' r, ?_, ?_, Or.inl hl'_eq⟩
          · rw [isIrreducibleOn_ltNode_iff]; exact ⟨hlt, hge, hl'_irr, hr_irr⟩
          · intro x hx
            by_cases hxk : x < k
            · simp [hxk, hl'_dep x (Finset.mem_filter.mpr ⟨hx, hxk⟩)]
            · simp [hxk]
      · have hjR : j ∈ s.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hj, hkj⟩
        by_cases hc : (s.filter (k ≤ ·)).card ≤ 1
        · have hsR : s.filter (k ≤ ·) = {j} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hjR, fun x hx ↦ Finset.card_le_one.mp hc x hx j hjR⟩
          have hr_eq : r = .leaf j := by rw [hsR] at hr_irr; exact hr_irr.eq_leaf_singleton
          subst hr_eq
          have hs_er_j : s.erase j = s.filter (· < k) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_filter]
            refine ⟨fun ⟨hxj, hxs⟩ ↦ ⟨hxs, lt_of_not_ge fun hkx ↦
              hxj (Finset.mem_singleton.mp (hsR ▸ Finset.mem_filter.mpr ⟨hxs, hkx⟩))⟩,
              fun ⟨hxs, hxk⟩ ↦ ⟨ne_of_lt (lt_of_lt_of_le hxk hkj), hxs⟩⟩
          refine ⟨.eqNode j (.leaf j) l, ?_, ?_, Or.inl rfl⟩
          · rw [isIrreducibleOn_eqNode_iff, hs_er_j]
            exact ⟨hj, hlt, (isIrreducibleOn_leaf _ _).mpr rfl, hl_irr⟩
          · intro x hx
            by_cases hxj : x = j
            · subst hxj; simp [not_lt_of_ge hkj]
            · have hx_lt : x < k := lt_of_not_ge fun hkx ↦
                hxj (Finset.mem_singleton.mp (hsR ▸ Finset.mem_filter.mpr ⟨hx, hkx⟩))
              simp [hxj, hx_lt]
        · obtain ⟨r', hr'_irr, hr'_dep, hr'_eq⟩ := ihr hr_irr (by omega) hjR
          refine ⟨.ltNode k l r', ?_, ?_, Or.inr hr'_eq⟩
          · rw [isIrreducibleOn_ltNode_iff]; exact ⟨hlt, hge, hl_irr, hr'_irr⟩
          · intro x hx
            by_cases hxk : x < k
            · simp [hxk]
            · simp [hxk, hr'_dep x (Finset.mem_filter.mpr ⟨hx, le_of_not_gt hxk⟩)]

/-- RMLK (root-maximum-weight) property: if `3 ≤ s.card`, weights are nonnegative on `s`, and an
equal-to rooted tree `eqNode i l r` is optimal on `(s, w)` (and either irreducible on `s` or with
`i ∈ s`), then `w i` is maximal among all key weights in `s`. -/
theorem IsOptimalOn.le_root_eqNode {i : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (hs : 3 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q)
    (hopt : (TwoWaySearchTree.eqNode i l r).IsOptimalOn w s)
    (hirr : (TwoWaySearchTree.eqNode i l r).IsIrreducibleOn s ∨ i ∈ s) :
    ∀ q ∈ s, w q ≤ w i := by
  have hi : i ∈ s := hirr.elim (fun h ↦ (isIrreducibleOn_eqNode_iff.mp h).1) id
  have hne_er : (s.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨hsp_irr, hsp_opt⟩ := hopt.spliceRedundant hw ⟨i, hi⟩
  rw [spliceRedundant_root_eqNode hi hne_er] at hsp_irr hsp_opt
  set r₁ := r.spliceRedundant (s.erase i)
  obtain ⟨-, -, -, hr₁_irr⟩ := isIrreducibleOn_eqNode_iff.mp hsp_irr
  have h2_er : 2 ≤ (s.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  intro q hq
  by_cases hqi : q = i
  · subst hqi; exact le_rfl
  · obtain ⟨r', hr'_irr, hr'_dep, hr'_eq⟩ :=
      exists_hasEqNodeAt_of_isIrreducibleOn hr₁_irr h2_er (Finset.mem_erase.mpr ⟨hqi, hq⟩)
    let T' : TwoWaySearchTree α := .eqNode i (.leaf i) r'
    have hT'_irr : T'.IsIrreducibleOn s :=
      isIrreducibleOn_eqNode_iff.mpr ⟨hi, hne_er, (isIrreducibleOn_leaf _ _).mpr rfl, hr'_irr⟩
    have hT'_dep : ∀ x ∈ s, T'.depthOf x =
        (TwoWaySearchTree.eqNode i (l.spliceRedundant {i}) r₁).depthOf x := by
      intro x hx
      rw [hsp_irr.left_eq_leaf_of_eqNode]
      by_cases hxi : x = i
      · subst hxi; simp [T']
      · simp [T', hxi, hr'_dep x (Finset.mem_erase.mpr ⟨hxi, hx⟩)]
    have hT'_opt : T'.IsOptimalOn w s :=
      hsp_opt.of_cost_eq hT'_irr.isSearchTreeOn (cost_congr_depthOf hT'_dep)
    simpa [T', sideWeight_eqNode] using
      le_sideWeight_of_hasEqNodeAt (hT'_opt.hasMonotoneSideWeights hT'_irr hw)
        (Or.inr (Or.inr hr'_eq))

end RMLK

section Thresholds

private def liftSubtype {α : Type*} (s : Finset α) :
    TwoWaySearchTree ↥s → TwoWaySearchTree α
  | .leaf k => .leaf k.val
  | .eqNode k l r => .eqNode k.val (liftSubtype s l) (liftSubtype s r)
  | .ltNode k l r => .ltNode k.val (liftSubtype s l) (liftSubtype s r)

private theorem liftSubtype_search {α : Type*} [LinearOrder α] (s : Finset α)
    (T : TwoWaySearchTree ↥s) (q : ↥s) :
    (liftSubtype s T).search q.val = (T.search q).val := by
  induction T with
  | leaf _ => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [liftSubtype, ihl]
      · have hne : q.val ≠ k.val := fun h ↦ hq (Subtype.ext h)
        simp [liftSubtype, hq, hne, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [liftSubtype, hq, show q.val < k.val from hq, ihl]
      · simp [liftSubtype, hq, show ¬ q.val < k.val from hq, ihr]

private theorem liftSubtype_depthOf {α : Type*} [LinearOrder α] (s : Finset α)
    (T : TwoWaySearchTree ↥s) (q : ↥s) :
    (liftSubtype s T).depthOf q.val = T.depthOf q := by
  induction T with
  | leaf _ => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [liftSubtype, ihl]
      · have hne : q.val ≠ k.val := fun h ↦ hq (Subtype.ext h)
        simp [liftSubtype, hq, hne, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [liftSubtype, hq, show q.val < k.val from hq, ihl]
      · simp [liftSubtype, hq, show ¬ q.val < k.val from hq, ihr]

private theorem liftSubtype_isSearchTreeOn {α : Type*} [LinearOrder α] (s : Finset α)
    {T : TwoWaySearchTree ↥s} (hT : T.IsSearchTreeOn Finset.univ) :
    (liftSubtype s T).IsSearchTreeOn s := by
  rw [isSearchTreeOn_iff]
  intro q hq
  rw [liftSubtype_search s T ⟨q, hq⟩]
  exact congrArg Subtype.val (isSearchTreeOn_iff.mp hT ⟨q, hq⟩ (Finset.mem_univ _))

private theorem liftSubtype_cost {α : Type*} [LinearOrder α] (s : Finset α)
    (T : TwoWaySearchTree ↥s) (w : α → ℝ) :
    (liftSubtype s T).cost w s = T.cost (fun x : ↥s ↦ w x.val) Finset.univ := by
  rw [cost_def, cost_def]
  refine (Finset.sum_coe_sort s (fun q ↦ w q * ((liftSubtype s T).depthOf q : ℝ))).symm.trans ?_
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [liftSubtype_depthOf]

private def keysIn {α : Type*} (s : Finset α) : TwoWaySearchTree α → Prop
  | .leaf k => k ∈ s
  | .eqNode k l r => k ∈ s ∧ keysIn s l ∧ keysIn s r
  | .ltNode k l r => k ∈ s ∧ keysIn s l ∧ keysIn s r

private theorem isNormalOn_keysIn {α : Type*} [LinearOrder α] {s t : Finset α} (hts : t ⊆ s)
    {T : TwoWaySearchTree α} (hT : T.IsNormalOn t) :
    T.keysIn s := by
  induction T generalizing t with
  | leaf k =>
      rw [isNormalOn_leaf] at hT
      subst hT
      exact hts (Finset.mem_singleton_self k)
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, -, hl, hr⟩ := isNormalOn_eqNode_iff.mp hT
      exact ⟨hts hk, ihl (Finset.singleton_subset_iff.mpr (hts hk)) hl,
        ihr (Finset.Subset.trans (Finset.erase_subset _ _) hts) hr⟩
  | ltNode k l r ihl ihr =>
      obtain ⟨hk, -, -, hl, hr⟩ := isNormalOn_ltNode_iff.mp hT
      exact ⟨hts hk, ihl (Finset.Subset.trans (Finset.filter_subset _ _) hts) hl,
        ihr (Finset.Subset.trans (Finset.filter_subset _ _) hts) hr⟩

private def restrictSubtype {α : Type*} [DecidableEq α] (s : Finset α) (d : ↥s) :
    TwoWaySearchTree α → TwoWaySearchTree ↥s
  | .leaf k => if hk : k ∈ s then .leaf ⟨k, hk⟩ else .leaf d
  | .eqNode k l r =>
      .eqNode (if hk : k ∈ s then ⟨k, hk⟩ else d)
        (restrictSubtype s d l) (restrictSubtype s d r)
  | .ltNode k l r =>
      .ltNode (if hk : k ∈ s then ⟨k, hk⟩ else d)
        (restrictSubtype s d l) (restrictSubtype s d r)

private theorem liftSubtype_restrictSubtype {α : Type*} [DecidableEq α] {s : Finset α}
    (d : ↥s) {T : TwoWaySearchTree α} (h : T.keysIn s) :
    liftSubtype s (restrictSubtype s d T) = T := by
  induction T with
  | leaf k =>
      have hk : k ∈ s := h
      simp only [restrictSubtype, hk, ↓reduceDIte, liftSubtype]
  | eqNode k l r ihl ihr =>
      simp only [restrictSubtype, h.1, ↓reduceDIte, liftSubtype, ihl h.2.1, ihr h.2.2]
  | ltNode k l r ihl ihr =>
      simp only [restrictSubtype, h.1, ↓reduceDIte, liftSubtype, ihl h.2.1, ihr h.2.2]

private theorem restrictSubtype_isSearchTreeOn {α : Type*} [LinearOrder α] {s : Finset α}
    (d : ↥s) {T : TwoWaySearchTree α} (hk : T.keysIn s) (hT : T.IsSearchTreeOn s) :
    (restrictSubtype s d T).IsSearchTreeOn Finset.univ := by
  rw [isSearchTreeOn_iff]
  intro q _
  apply Subtype.ext
  have h1 := liftSubtype_search s (restrictSubtype s d T) q
  rw [liftSubtype_restrictSubtype d hk] at h1
  exact h1.symm.trans (isSearchTreeOn_iff.mp hT q.val q.property)

private theorem restrictSubtype_cost {α : Type*} [LinearOrder α] {s : Finset α} (d : ↥s)
    {T : TwoWaySearchTree α} (hk : T.keysIn s) (w : α → ℝ) :
    (restrictSubtype s d T).cost (fun x : ↥s ↦ w x.val) Finset.univ = T.cost w s := by
  rw [← liftSubtype_cost, liftSubtype_restrictSubtype d hk]

private theorem exists_normal_optimal_eqNode_of_exists_optimal_eqNode {α : Type*} [LinearOrder α]
    {s : Finset α} {w : α → ℝ} (hs : 2 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q)
    (hex : ∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s) :
    ∃ (k : α) (l r : TwoWaySearchTree α),
      (TwoWaySearchTree.eqNode k l r).IsNormalOn s ∧
        (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s := by
  by_cases hzero : ∀ q ∈ s, w q = 0
  · obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hne : (s.erase m).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
    obtain ⟨r, hr⟩ := normalTreesOn_nonempty hne
    have hnorm : (TwoWaySearchTree.eqNode m (.leaf m) r).IsNormalOn s :=
      isNormalOn_eqNode_iff.mpr
        ⟨hm, hne, (isNormalOn_leaf _ _).mpr rfl, mem_normalTreesOn_iff.mp hr⟩
    have hcost0 : (TwoWaySearchTree.eqNode m (.leaf m) r).cost w s = 0 := by
      rw [cost_def]; exact Finset.sum_eq_zero (fun q hq ↦ by rw [hzero q hq, zero_mul])
    refine ⟨m, .leaf m, r, hnorm, isOptimalOn_iff.mpr ⟨hnorm.isSearchTreeOn, fun T' _ ↦ ?_⟩⟩
    rw [hcost0]
    exact cost_nonneg T' hw
  · push Not at hzero
    obtain ⟨q₀, hq₀, hne0⟩ := hzero
    have hpos_w : 0 < weight w s :=
      lt_of_lt_of_le (lt_of_le_of_ne (hw q₀ hq₀) hne0.symm) (single_le_weight hq₀ hw)
    obtain ⟨k, l, r, hopt⟩ := hex
    have hk : k ∈ s := by
      by_contra hnk
      have hr_st : r.IsSearchTreeOn s := by
        have hst := (isSearchTreeOn_eqNode_iff.mp hopt.isSearchTreeOn).2
        rwa [Finset.erase_eq_of_notMem hnk] at hst
      have hle := hopt.cost_le hr_st
      rw [cost_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hnk),
        Finset.erase_eq_of_notMem hnk, cost_def] at hle
      simp only [Finset.sum_empty, add_zero] at hle
      linarith
    have hne : (s.erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega
    obtain ⟨hsp_irr, hsp_opt⟩ := hopt.spliceRedundant hw ⟨k, hk⟩
    obtain ⟨hnm, hnm_opt⟩ := hsp_opt.normalizeKeys hsp_irr
    rw [spliceRedundant_root_eqNode hk hne, normalizeKeys_eqNode] at hnm hnm_opt
    exact ⟨k, _, _, hnm, hnm_opt⟩

private theorem exists_optimal_eqNode_of_subtype_orderIso {α : Type*} {β : Type*}
    [LinearOrder α] [LinearOrder β] {s : Finset α} {t : Finset β} (e : ↥s ≃o ↥t)
    (hs : 2 ≤ s.card) {wα : α → ℝ} {wβ : β → ℝ} (hwα : ∀ q ∈ s, 0 ≤ wα q)
    (hwβ : ∀ q ∈ t, 0 ≤ wβ q) (hwe : ∀ x : ↥s, wβ (e x).val = wα x.val)
    (hex : ∃ (k : α) (l r : TwoWaySearchTree α),
      (TwoWaySearchTree.eqNode k l r).IsOptimalOn wα s) :
    ∃ (k' : β) (l' r' : TwoWaySearchTree β),
      (TwoWaySearchTree.eqNode k' l' r').IsOptimalOn wβ t := by
  obtain ⟨k, l, r, hnorm, hopt⟩ :=
    exists_normal_optimal_eqNode_of_exists_optimal_eqNode hs hwα hex
  have hk : k ∈ s := (isNormalOn_eqNode_iff.mp hnorm).1
  let d : ↥s := ⟨k, hk⟩
  have hkeys : (TwoWaySearchTree.eqNode k l r).keysIn s :=
    isNormalOn_keysIn (Finset.Subset.refl s) hnorm
  let T_s := restrictSubtype s d (.eqNode k l r)
  have hT_s_root : T_s = .eqNode d (restrictSubtype s d l) (restrictSubtype s d r) := by
    simp only [T_s, restrictSubtype, hk, ↓reduceDIte]
    rfl
  have hT_s_opt : T_s.IsOptimalOn (fun x : ↥s ↦ wα x.val) Finset.univ := by
    refine isOptimalOn_iff.mpr
      ⟨restrictSubtype_isSearchTreeOn d hkeys hopt.isSearchTreeOn, fun T' hT' ↦ ?_⟩
    rw [restrictSubtype_cost d hkeys wα, ← liftSubtype_cost s T' wα]
    exact hopt.cost_le (liftSubtype_isSearchTreeOn s hT')
  have hmap_univ : (Finset.univ : Finset ↥s).map e.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  have hT_t_opt : (T_s.mapOrderIso e).IsOptimalOn (fun y : ↥t ↦ wβ y.val) Finset.univ := by
    rw [← hmap_univ, isOptimalOn_mapOrderIso_iff]
    have hfun : (fun x : ↥s ↦ wβ (e x).val) = fun x : ↥s ↦ wα x.val := funext hwe
    rwa [hfun]
  let d' : ↥t := e d
  let T_t := liftSubtype t (T_s.mapOrderIso e)
  have hT_t_root : T_t =
      .eqNode d'.val (liftSubtype t ((restrictSubtype s d l).mapOrderIso e))
        (liftSubtype t ((restrictSubtype s d r).mapOrderIso e)) := by
    dsimp only [T_t]
    rw [hT_s_root, mapOrderIso_eqNode]
    rfl
  have hT_t_opt' : T_t.IsOptimalOn wβ t := by
    refine isOptimalOn_iff.mpr
      ⟨liftSubtype_isSearchTreeOn t hT_t_opt.isSearchTreeOn, fun T' hT' ↦ ?_⟩
    rw [liftSubtype_cost]
    have hnorm' : ((T'.spliceRedundant t).normalizeKeys t).IsNormalOn t :=
      normalizeKeys_isNormalOn (spliceRedundant_isIrreducibleOn hT' ⟨d'.val, d'.property⟩)
    have hkeys' : ((T'.spliceRedundant t).normalizeKeys t).keysIn t :=
      isNormalOn_keysIn (Finset.Subset.refl t) hnorm'
    have hcost_le' : ((T'.spliceRedundant t).normalizeKeys t).cost wβ t ≤ T'.cost wβ t := by
      rw [normalizeKeys_cost (spliceRedundant_isIrreducibleOn hT' ⟨d'.val, d'.property⟩) wβ]
      exact T'.spliceRedundant_cost_le hwβ
    have hres_st := restrictSubtype_isSearchTreeOn d' hkeys' hnorm'.isSearchTreeOn
    have hres_cost := restrictSubtype_cost d' hkeys' wβ
    exact le_trans (hT_t_opt.cost_le hres_st) (hres_cost.symm ▸ hcost_le')
  rw [hT_t_root] at hT_t_opt'
  exact ⟨d'.val, _, _, hT_t_opt'⟩

private theorem exists_optimal_eqNode_iff_of_subtype_orderIso {α : Type*} {β : Type*}
    [LinearOrder α] [LinearOrder β] {s : Finset α} {t : Finset β} (e : ↥s ≃o ↥t)
    (hs : 2 ≤ s.card) {wα : α → ℝ} {wβ : β → ℝ} (hwα : ∀ q ∈ s, 0 ≤ wα q)
    (hwe : ∀ x : ↥s, wβ (e x).val = wα x.val) :
    (∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn wα s) ↔
      (∃ (k' : β) (l' r' : TwoWaySearchTree β),
        (TwoWaySearchTree.eqNode k' l' r').IsOptimalOn wβ t) := by
  have ht_card : s.card = t.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  have hwβ : ∀ q ∈ t, 0 ≤ wβ q := by
    intro q hq
    have heq : q = (e (e.symm ⟨q, hq⟩)).val :=
        congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩).symm
    rw [heq, hwe]
    exact hwα _ (e.symm ⟨q, hq⟩).property
  refine ⟨exists_optimal_eqNode_of_subtype_orderIso e hs hwα hwβ hwe,
    exists_optimal_eqNode_of_subtype_orderIso e.symm (ht_card ▸ hs) hwβ hwα (fun y ↦ ?_)⟩
  have heq := hwe (e.symm y)
  have h1 : (e (e.symm y)).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  rw [h1] at heq
  exact heq.symm

private def univOrderIso (α : Type*) [LinearOrder α] [Fintype α] :
    ↥(Finset.univ : Finset α) ≃o α where
  toFun x := x.val
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem weight_fin_eq_weight {α : Type*} [LinearOrder α] (s : Finset α) (w : α → ℝ) :
    weight (fun i : Fin s.card ↦ w (s.orderEmbOfFin rfl i)) Finset.univ = weight w s := by
  conv_rhs => rw [weight_def, ← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
  rw [weight_def]
  rfl

private theorem exists_optimal_eqNode_fin_iff {α : Type*} [LinearOrder α]
    (s : Finset α) (w : α → ℝ) (hs : 2 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q) :
    (∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s) ↔
      (∃ (k' : Fin s.card) (l' r' : TwoWaySearchTree (Fin s.card)),
        (TwoWaySearchTree.eqNode k' l' r').IsOptimalOn
          (fun i : Fin s.card ↦ w (s.orderEmbOfFin rfl i)) Finset.univ) := by
  let eFin : ↥(Finset.univ : Finset (Fin s.card)) ≃o ↥s :=
    (univOrderIso (Fin s.card)).trans (s.orderIsoOfFin rfl)
  exact (exists_optimal_eqNode_iff_of_subtype_orderIso eFin (by simpa)
    (fun i _ ↦ hw _ (s.orderEmbOfFin_mem rfl i)) (fun _ ↦ rfl)).symm

/-- `IsUpperRootThreshold lam` holds when, for every linearly ordered type `α : Type`, finite
key set `s : Finset α` with `2 ≤ s.card`, and nonnegative weight function `w` on `s`, the presence
of a key `m ∈ s` with `lam * weight w s ≤ w m` guarantees the existence of an optimal tree on
`(s, w)` with an equal-to root. -/
def IsUpperRootThreshold (lam : ℝ) : Prop :=
  ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
    2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → ∀ m ∈ s, lam * weight w s ≤ w m →
      ∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s

lemma isUpperRootThreshold_def (lam : ℝ) :
    IsUpperRootThreshold lam =
      ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
        2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → ∀ m ∈ s, lam * weight w s ≤ w m →
          ∃ (k : α) (l r : TwoWaySearchTree α),
            (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s := by
  dsimp only [IsUpperRootThreshold]

theorem isUpperRootThreshold_iff {lam : ℝ} :
    IsUpperRootThreshold lam ↔
      ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
        2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → ∀ m ∈ s, lam * weight w s ≤ w m →
          ∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s :=
  Iff.rfl

/-- `IsLowerRootThreshold lam` holds when, for every linearly ordered type `α : Type`, finite
key set `s : Finset α` with `2 ≤ s.card`, and nonnegative weight function `w` on `s` satisfying
`w q < lam * weight w s` for all `q ∈ s`, no optimal tree on `(s, w)` has an equal-to root. -/
def IsLowerRootThreshold (lam : ℝ) : Prop :=
  ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
    2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → (∀ q ∈ s, w q < lam * weight w s) →
      ∀ (k : α) (l r : TwoWaySearchTree α), ¬ (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s

lemma isLowerRootThreshold_def (lam : ℝ) :
    IsLowerRootThreshold lam =
      ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
        2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → (∀ q ∈ s, w q < lam * weight w s) →
          ∀ (k : α) (l r : TwoWaySearchTree α),
            ¬ (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s := by
  dsimp only [IsLowerRootThreshold]

theorem isLowerRootThreshold_iff {lam : ℝ} :
    IsLowerRootThreshold lam ↔
      ∀ {α : Type} [LinearOrder α] (s : Finset α) (w : α → ℝ),
        2 ≤ s.card → (∀ q ∈ s, 0 ≤ w q) → (∀ q ∈ s, w q < lam * weight w s) →
          ∀ (k : α) (l r : TwoWaySearchTree α),
            ¬ (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s :=
  Iff.rfl

/-- Infimum of upper root comparison thresholds (`λ⁺`). -/
noncomputable def upperRootThreshold : ℝ :=
  sInf {lam : ℝ | IsUpperRootThreshold lam}

lemma upperRootThreshold_def :
    upperRootThreshold = sInf {lam : ℝ | IsUpperRootThreshold lam} := by
  dsimp only [upperRootThreshold]

/-- Supremum of lower root comparison thresholds (`λ⁻`). -/
noncomputable def lowerRootThreshold : ℝ :=
  sSup {lam : ℝ | IsLowerRootThreshold lam}

lemma lowerRootThreshold_def :
    lowerRootThreshold = sSup {lam : ℝ | IsLowerRootThreshold lam} := by
  dsimp only [lowerRootThreshold]

/-- An upper root comparison threshold holds over any universe `Type u`. -/
theorem IsUpperRootThreshold.holds.{u} {lam : ℝ} (h : IsUpperRootThreshold lam)
    {α : Type u} [LinearOrder α] (s : Finset α) (w : α → ℝ)
    (hs : 2 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q) {m : α} (hm : m ∈ s)
    (hwm : lam * weight w s ≤ w m) :
    ∃ (k : α) (l r : TwoWaySearchTree α), (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s := by
  let wFin : Fin s.card → ℝ := fun i ↦ w (s.orderEmbOfFin rfl i)
  let mFin : Fin s.card := (s.orderIsoOfFin rfl).symm ⟨m, hm⟩
  have hwmFin : lam * weight wFin Finset.univ ≤ wFin mFin := by
    have heq : s.orderEmbOfFin rfl mFin = m :=
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨m, hm⟩)
    rw [weight_fin_eq_weight]
    simpa only [wFin, heq] using hwm
  have hexFin := h Finset.univ wFin (by simpa)
    (fun i _ ↦ hw _ (s.orderEmbOfFin_mem rfl i)) mFin (Finset.mem_univ _) hwmFin
  exact (exists_optimal_eqNode_fin_iff s w hs hw).mpr hexFin

/-- An upper root comparison threshold is characterized equivalently on `Fin n` instances with
`2 ≤ n`. -/
theorem isUpperRootThreshold_iff_fin {lam : ℝ} :
    IsUpperRootThreshold lam ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (w : Fin n → ℝ),
        (∀ i, 0 ≤ w i) → ∀ (m : Fin n), lam * weight w Finset.univ ≤ w m →
          ∃ (k : Fin n) (l r : TwoWaySearchTree (Fin n)),
            (TwoWaySearchTree.eqNode k l r).IsOptimalOn w Finset.univ := by
  refine ⟨fun h n hn w hw m hwm ↦ h Finset.univ w (by simpa) (fun i _ ↦ hw i) m
    (Finset.mem_univ m) hwm, fun h α _ s w hs hw m hm hwm ↦ ?_⟩
  let wFin : Fin s.card → ℝ := fun i ↦ w (s.orderEmbOfFin rfl i)
  let mFin : Fin s.card := (s.orderIsoOfFin rfl).symm ⟨m, hm⟩
  have hwmFin : lam * weight wFin Finset.univ ≤ wFin mFin := by
    have heq : s.orderEmbOfFin rfl mFin = m :=
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨m, hm⟩)
    rw [weight_fin_eq_weight]
    simpa only [wFin, heq] using hwm
  exact (exists_optimal_eqNode_fin_iff s w hs hw).mpr
    (h s.card hs wFin (fun i ↦ hw _ (s.orderEmbOfFin_mem rfl i)) mFin hwmFin)

/-- A lower root comparison threshold holds over any universe `Type u`. -/
theorem IsLowerRootThreshold.holds.{u} {lam : ℝ} (h : IsLowerRootThreshold lam)
    {α : Type u} [LinearOrder α] (s : Finset α) (w : α → ℝ)
    (hs : 2 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q) (hlt : ∀ q ∈ s, w q < lam * weight w s) :
    ∀ (k : α) (l r : TwoWaySearchTree α), ¬ (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s := by
  intro k l r hopt
  let wFin : Fin s.card → ℝ := fun i ↦ w (s.orderEmbOfFin rfl i)
  have hltFin : ∀ i ∈ (Finset.univ : Finset (Fin s.card)),
      wFin i < lam * weight wFin Finset.univ := by
    intro i _
    rw [weight_fin_eq_weight]
    exact hlt _ (s.orderEmbOfFin_mem rfl i)
  obtain ⟨k', l', r', hopt'⟩ := (exists_optimal_eqNode_fin_iff s w hs hw).mp ⟨k, l, r, hopt⟩
  exact h Finset.univ wFin (by simpa)
    (fun i _ ↦ hw _ (s.orderEmbOfFin_mem rfl i)) hltFin k' l' r' hopt'

/-- A lower root comparison threshold is characterized equivalently on `Fin n` instances with
`2 ≤ n`. -/
theorem isLowerRootThreshold_iff_fin {lam : ℝ} :
    IsLowerRootThreshold lam ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (w : Fin n → ℝ),
        (∀ i, 0 ≤ w i) → (∀ i, w i < lam * weight w Finset.univ) →
          ∀ (k : Fin n) (l r : TwoWaySearchTree (Fin n)),
            ¬ (TwoWaySearchTree.eqNode k l r).IsOptimalOn w Finset.univ := by
  refine ⟨fun h n hn w hw hlt k l r ↦
    h Finset.univ w (by simpa) (fun i _ ↦ hw i) (fun i _ ↦ hlt i) k l r,
    fun h α _ s w hs hw hlt k l r hopt ↦ ?_⟩
  let wFin : Fin s.card → ℝ := fun i ↦ w (s.orderEmbOfFin rfl i)
  have hltFin : ∀ i : Fin s.card, wFin i < lam * weight wFin Finset.univ := by
    intro i
    rw [weight_fin_eq_weight]
    exact hlt _ (s.orderEmbOfFin_mem rfl i)
  obtain ⟨k', l', r', hopt'⟩ := (exists_optimal_eqNode_fin_iff s w hs hw).mp ⟨k, l, r, hopt⟩
  exact h s.card hs wFin (fun i ↦ hw _ (s.orderEmbOfFin_mem rfl i)) hltFin k' l' r' hopt'

end Thresholds

section BaseCasesAndBounds
variable {α : Type*} [LinearOrder α]

/-- On any two-key set with nonnegative weights, every key `m ∈ s` is the root of an irreducible
optimal equal-to tree. -/
theorem exists_optimal_eqNode_of_card_eq_two {s : Finset α} {w : α → ℝ} {m : α}
    (hs : s.card = 2) (hw : ∀ q ∈ s, 0 ≤ w q) (hm : m ∈ s) :
    ∃ T : TwoWaySearchTree α,
      T.IsIrreducibleOn s ∧ T.IsOptimalOn w s ∧ ∃ l r, T = .eqNode m l r := by
  have hc_er : (s.erase m).card = 1 := by
    rw [Finset.card_erase_of_mem hm, hs]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc_er
  let T : TwoWaySearchTree α := .eqNode m (.leaf m) (.leaf a)
  have hT_irr : T.IsIrreducibleOn s := by
    rw [isIrreducibleOn_eqNode_iff, ha]
    exact ⟨hm, Finset.singleton_nonempty a,
      (isIrreducibleOn_leaf _ _).mpr rfl, (isIrreducibleOn_leaf _ _).mpr rfl⟩
  have hT_cost : T.cost w s = weight w s := by
    dsimp only [T]
    rw [cost_eqNode_mem hm, cost_leaf, cost_leaf, add_zero, add_zero]
  refine ⟨T, hT_irr, isOptimalOn_iff.mpr ⟨hT_irr.isSearchTreeOn, fun T' hT' ↦ ?_⟩,
    .leaf m, .leaf a, rfl⟩
  rw [hT_cost]
  exact cost_ge_weight_of_two_le_card hT' hw (by omega)

private theorem cost_ge_two_weight_sub_of_card_eq_three {s : Finset α} {w : α → ℝ} {M : ℝ}
    (hs : s.card = 3) (hw : ∀ q ∈ s, 0 ≤ w q) (hM : ∀ q ∈ s, w q ≤ M) (hM0 : 0 ≤ M)
    {T : TwoWaySearchTree α} (hT : T.IsSearchTreeOn s) :
    2 * weight w s - M ≤ T.cost w s := by
  cases T with
  | leaf k =>
      exfalso
      have := one_le_depthOf_of_isSearchTreeOn hT (by omega) k
      simp at this
  | eqNode k l r =>
      obtain ⟨-, hr⟩ := isSearchTreeOn_eqNode_iff.mp hT
      by_cases hk : k ∈ s
      · have h_er : (s.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hs]
        have hr_ge := cost_ge_weight_of_two_le_card hr
          (fun q hq ↦ hw q (Finset.erase_subset _ _ hq)) (by omega)
        rw [cost_eqNode_mem hk]
        have hl0 : 0 ≤ l.cost w {k} :=
          cost_nonneg l (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hw k hk)
        have hw_er := weight_erase_add hk (w := w)
        have hkM := hM k hk
        linarith
      · have h_er : s.erase k = s := Finset.erase_eq_of_notMem hk
        have hr_st : r.IsSearchTreeOn s := by rwa [h_er] at hr
        have hr_ge := cost_ge_weight_of_two_le_card hr_st hw (by omega)
        rw [cost_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), h_er, cost_def]
        simp only [Finset.sum_empty, add_zero]
        linarith
  | ltNode k l r =>
      obtain ⟨hl, hr⟩ := isSearchTreeOn_ltNode_iff.mp hT
      have hcard := card_eqGeKeys_add_card_neLtKeys .lt k s
      rw [eqGeKeys_lt, neLtKeys_lt, hs] at hcard
      rw [cost_ltNode]
      have hw_split := weight_filter_lt_add_ge w k s
      rcases le_or_gt (s.filter (· < k)).card 1 with hL1 | hL2
      · have hr_ge := cost_ge_weight_of_two_le_card hr
          (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)) (by omega)
        have hl0 : 0 ≤ l.cost w (s.filter (· < k)) :=
          cost_nonneg l (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))
        by_cases hL0 : (s.filter (· < k)) = ∅
        · rw [hL0, weight_empty, zero_add] at hw_split; linarith
        · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hL0
          have hsL : s.filter (· < k) = {x} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hx, fun q hq ↦ Finset.card_le_one.mp hL1 q hq x hx⟩
          rw [hsL, weight_singleton] at hw_split
          linarith [hM x (Finset.filter_subset _ _ hx)]
      · have hl_ge := cost_ge_weight_of_two_le_card hl
          (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)) hL2
        have hr0 : 0 ≤ r.cost w (s.filter (k ≤ ·)) :=
          cost_nonneg r (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))
        rcases le_or_gt (s.filter (k ≤ ·)).card 1 with hR1 | hR2
        · by_cases hR0 : (s.filter (k ≤ ·)) = ∅
          · rw [hR0, weight_empty, add_zero] at hw_split; linarith
          · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hR0
            have hsR : s.filter (k ≤ ·) = {x} := Finset.eq_singleton_iff_unique_mem.mpr
              ⟨hx, fun q hq ↦ Finset.card_le_one.mp hR1 q hq x hx⟩
            rw [hsR, weight_singleton] at hw_split
            linarith [hM x (Finset.filter_subset _ _ hx)]
        · have hr_ge := cost_ge_weight_of_two_le_card hr
            (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)) hR2
          linarith

/-- On any three-key set with nonnegative weights, any maximum-weight key `m ∈ s` is the root of
an irreducible optimal equal-to tree. -/
theorem exists_optimal_eqNode_of_card_eq_three {s : Finset α} {w : α → ℝ} {m : α}
    (hs : s.card = 3) (hw : ∀ q ∈ s, 0 ≤ w q) (hm : m ∈ s) (hmax : ∀ q ∈ s, w q ≤ w m) :
    ∃ T : TwoWaySearchTree α,
      T.IsIrreducibleOn s ∧ T.IsOptimalOn w s ∧ ∃ l r, T = .eqNode m l r := by
  have hc_er : (s.erase m).card = 2 := by
    rw [Finset.card_erase_of_mem hm, hs]
  obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp hc_er
  let R : TwoWaySearchTree α := .eqNode y (.leaf y) (.leaf z)
  let T : TwoWaySearchTree α := .eqNode m (.leaf m) R
  have hy_mem : y ∈ s.erase m := by rw [hyz_eq]; simp
  have h_er_yz : (s.erase m).erase y = {z} := by
    rw [hyz_eq]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hqy, rfl | rfl⟩
      · exact absurd rfl hqy
      · rfl
    · rintro rfl
      exact ⟨hyz.symm, Or.inr rfl⟩
  have hT_irr : T.IsIrreducibleOn s := by
    rw [isIrreducibleOn_eqNode_iff]
    refine ⟨hm, ⟨y, hy_mem⟩, (isIrreducibleOn_leaf _ _).mpr rfl, ?_⟩
    rw [isIrreducibleOn_eqNode_iff, h_er_yz]
    exact ⟨hy_mem, Finset.singleton_nonempty z,
      (isIrreducibleOn_leaf _ _).mpr rfl, (isIrreducibleOn_leaf _ _).mpr rfl⟩
  have hT_cost : T.cost w s = 2 * weight w s - w m := by
    dsimp only [T, R]
    rw [cost_eqNode_mem hm, cost_leaf, cost_eqNode_mem hy_mem, cost_leaf, cost_leaf]
    linarith [weight_erase_add hm (w := w)]
  refine ⟨T, hT_irr, isOptimalOn_iff.mpr ⟨hT_irr.isSearchTreeOn, fun T' hT' ↦ ?_⟩,
    .leaf m, R, rfl⟩
  rw [hT_cost]
  exact cost_ge_two_weight_sub_of_card_eq_three hs hw hmax (hw m hm) hT'

/-- `λ = 1` is an upper root comparison threshold. -/
theorem isUpperRootThreshold_one : IsUpperRootThreshold 1 := by
  intro α _ s w hs hw m hm hwm
  rw [one_mul] at hwm
  have hw_er_le : weight w (s.erase m) ≤ 0 := by linarith [weight_erase_add hm (w := w)]
  have hw_er_zero : weight w (s.erase m) = 0 :=
    le_antisymm hw_er_le (weight_nonneg (fun q hq ↦ hw q (Finset.erase_subset _ _ hq)))
  have hw_zero_on_er : ∀ q ∈ s.erase m, w q = 0 := by
    rw [weight_def] at hw_er_zero
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun q hq ↦ hw q (Finset.erase_subset _ _ hq))).mp
      hw_er_zero
  have hne : (s.erase m).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
  obtain ⟨R, hR⟩ := normalTreesOn_nonempty hne
  have hR_st : R.IsSearchTreeOn (s.erase m) := (mem_normalTreesOn_iff.mp hR).isSearchTreeOn
  have hR_cost : R.cost w (s.erase m) = 0 := by
    rw [cost_def]
    exact Finset.sum_eq_zero (fun q hq ↦ by rw [hw_zero_on_er q hq, zero_mul])
  let T : TwoWaySearchTree α := .eqNode m (.leaf m) R
  have hT_st : T.IsSearchTreeOn s := by
    rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    exact ⟨isSearchTreeOn_singleton_leaf m, hR_st⟩
  have hT_cost : T.cost w s = weight w s := by
    dsimp only [T]
    rw [cost_eqNode_mem hm, cost_leaf, hR_cost, add_zero, add_zero]
  refine ⟨m, .leaf m, R, isOptimalOn_iff.mpr ⟨hT_st, fun T' hT' ↦ ?_⟩⟩
  rw [hT_cost]
  exact cost_ge_weight_of_two_le_card hT' hw hs

/-- On `{0, 1, 2, 3}` (`Fin 4`) with unit weights `w ≡ 1`, no optimal 2-way comparison search tree
has an equal-to root. -/
theorem uniformFour_not_exists_optimal_eqNode :
    ¬ ∃ (k : Fin 4) (l r : TwoWaySearchTree (Fin 4)),
      (TwoWaySearchTree.eqNode k l r).IsOptimalOn (fun _ ↦ (1 : ℝ)) Finset.univ := by
  rintro ⟨k, l, r, hopt⟩
  let T₄ : TwoWaySearchTree (Fin 4) :=
    .ltNode 2 (.eqNode 0 (.leaf 0) (.leaf 1)) (.eqNode 2 (.leaf 2) (.leaf 3))
  have hT₄_st : T₄.IsSearchTreeOn Finset.univ := by
    rw [isSearchTreeOn_iff]
    intro q _
    match q with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
  have hT₄_depth : ∀ q : Fin 4, T₄.depthOf q = 2 := fun q ↦
    match q with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  have hT₄_cost : T₄.cost (fun _ ↦ (1 : ℝ)) Finset.univ = 8 := by
    rw [cost_def]
    simp only [one_mul, hT₄_depth, Finset.sum_const, Finset.card_fin]
    norm_num
  have h_le := hopt.cost_le hT₄_st
  rw [hT₄_cost] at h_le
  have hk : k ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ k
  have h_er_card : ((Finset.univ : Finset (Fin 4)).erase k).card = 3 := by
    rw [Finset.card_erase_of_mem hk, Finset.card_fin]
  have hr_st : r.IsSearchTreeOn ((Finset.univ : Finset (Fin 4)).erase k) :=
    (isSearchTreeOn_eqNode_iff.mp hopt.isSearchTreeOn).2
  have hr_ge : 5 ≤ r.cost (fun _ ↦ (1 : ℝ)) ((Finset.univ : Finset (Fin 4)).erase k) := by
    have hlow := cost_ge_two_weight_sub_of_card_eq_three (w := fun _ : Fin 4 ↦ (1 : ℝ))
      (M := 1) h_er_card (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) zero_le_one hr_st
    have hw_er : weight (fun _ : Fin 4 ↦ (1 : ℝ)) ((Finset.univ : Finset (Fin 4)).erase k) = 3 := by
      rw [weight_def, Finset.sum_const, h_er_card]
      norm_num
    linarith
  have hw_univ : weight (fun _ : Fin 4 ↦ (1 : ℝ)) Finset.univ = 4 := by
    rw [weight_def, Finset.sum_const, Finset.card_fin]
    norm_num
  have hl0 : 0 ≤ l.cost (fun _ ↦ (1 : ℝ)) {k} := cost_nonneg l (fun _ _ ↦ zero_le_one)
  rw [cost_eqNode_mem hk, hw_univ] at h_le
  linarith

/-- Every upper root comparison threshold satisfies `1 / 4 < lam`. -/
theorem one_quarter_lt_of_isUpperRootThreshold {lam : ℝ} (h : IsUpperRootThreshold lam) :
    (1 : ℝ) / 4 < lam := by
  by_contra hle
  push Not at hle
  have hw_univ : weight (fun _ : Fin 4 ↦ (1 : ℝ)) Finset.univ = 4 := by
    rw [weight_def, Finset.sum_const, Finset.card_fin]
    norm_num
  have hwm : lam * weight (fun _ : Fin 4 ↦ (1 : ℝ)) Finset.univ ≤ (1 : ℝ) := by
    rw [hw_univ]
    linarith
  exact uniformFour_not_exists_optimal_eqNode
    (h Finset.univ (fun _ ↦ (1 : ℝ)) (by decide) (fun _ _ ↦ zero_le_one) 0 (Finset.mem_univ 0) hwm)

/-- `upperRootThreshold ≤ lam` for every upper root comparison threshold `lam`. -/
theorem upperRootThreshold_le_of_isUpperRootThreshold {lam : ℝ} (h : IsUpperRootThreshold lam) :
    upperRootThreshold ≤ lam := by
  rw [upperRootThreshold_def]
  exact csInf_le ⟨(1 : ℝ) / 4, fun _ hx ↦ le_of_lt (one_quarter_lt_of_isUpperRootThreshold hx)⟩ h

/-- Lower bound `1 / 4 ≤ upperRootThreshold`. -/
theorem one_quarter_le_upperRootThreshold : (1 : ℝ) / 4 ≤ upperRootThreshold := by
  rw [upperRootThreshold_def]
  exact le_csInf ⟨1, isUpperRootThreshold_one⟩
    (fun _ hx ↦ le_of_lt (one_quarter_lt_of_isUpperRootThreshold hx))

/-- Upper bound `upperRootThreshold ≤ 1`. -/
theorem upperRootThreshold_le_one : upperRootThreshold ≤ 1 :=
  upperRootThreshold_le_of_isUpperRootThreshold isUpperRootThreshold_one

/-- `λ = 0` is a lower root comparison threshold. -/
theorem isLowerRootThreshold_zero : IsLowerRootThreshold 0 := by
  intro α _ s w hs hw hlt _ _ _ _
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h0 := hw q hq
  have hltq := hlt q hq
  rw [zero_mul] at hltq
  linarith

/-- On `{0, 1, 2}` (`Fin 3`) with unit weights `w ≡ 1`, there exists an optimal 2-way comparison
search tree with an equal-to root. -/
theorem uniformThree_exists_optimal_eqNode :
    ∃ (k : Fin 3) (l r : TwoWaySearchTree (Fin 3)),
      (TwoWaySearchTree.eqNode k l r).IsOptimalOn (fun _ ↦ (1 : ℝ)) Finset.univ := by
  obtain ⟨T, -, hopt, l, r, rfl⟩ := exists_optimal_eqNode_of_card_eq_three
    (s := (Finset.univ : Finset (Fin 3))) (w := fun _ ↦ (1 : ℝ)) (m := 0)
    (Finset.card_fin 3) (fun _ _ ↦ zero_le_one) (Finset.mem_univ 0) (fun _ _ ↦ le_rfl)
  exact ⟨0, l, r, hopt⟩

/-- Every lower root comparison threshold satisfies `lam ≤ 1 / 3`. -/
theorem le_one_third_of_isLowerRootThreshold {lam : ℝ} (h : IsLowerRootThreshold lam) :
    lam ≤ (1 : ℝ) / 3 := by
  by_contra hlt
  push Not at hlt
  have hw_univ : weight (fun _ : Fin 3 ↦ (1 : ℝ)) Finset.univ = 3 := by
    rw [weight_def, Finset.sum_const, Finset.card_fin]
    norm_num
  have hlt_all : ∀ q ∈ (Finset.univ : Finset (Fin 3)),
      (1 : ℝ) < lam * weight (fun _ : Fin 3 ↦ (1 : ℝ)) Finset.univ := by
    intro _ _
    rw [hw_univ]
    linarith
  obtain ⟨k, l, r, hopt⟩ := uniformThree_exists_optimal_eqNode
  exact h Finset.univ (fun _ ↦ (1 : ℝ)) (by decide) (fun _ _ ↦ zero_le_one) hlt_all k l r hopt

/-- `lam ≤ lowerRootThreshold` for every lower root comparison threshold `lam`. -/
theorem le_lowerRootThreshold_of_isLowerRootThreshold {lam : ℝ} (h : IsLowerRootThreshold lam) :
    lam ≤ lowerRootThreshold := by
  rw [lowerRootThreshold_def]
  exact le_csSup ⟨(1 : ℝ) / 3, fun _ hx ↦ le_one_third_of_isLowerRootThreshold hx⟩ h

/-- Lower bound `0 ≤ lowerRootThreshold`. -/
theorem zero_le_lowerRootThreshold : 0 ≤ lowerRootThreshold :=
  le_lowerRootThreshold_of_isLowerRootThreshold isLowerRootThreshold_zero

/-- Upper bound `lowerRootThreshold ≤ 1 / 3`. -/
theorem lowerRootThreshold_le_one_third : lowerRootThreshold ≤ (1 : ℝ) / 3 := by
  rw [lowerRootThreshold_def]
  exact csSup_le ⟨0, isLowerRootThreshold_zero⟩
    (fun _ hx ↦ le_one_third_of_isLowerRootThreshold hx)

end BaseCasesAndBounds

end TwoWaySearchTree

end PaperLib
