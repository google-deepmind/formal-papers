module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Exact Grid Treewidth, Truncated-Cross Brambles, and Excluded-Grid Base Cases

This module develops (under standard Lean axioms) the exact pathwidth and treewidth theory of
finite rectangular grid graphs `Combinatorics.Grid.rectGridGraph`, together with base cases and
hypothesis-sharpness counterexamples for excluded-grid treewidth bounds on canonical `SimpleGraph`
carriers:

1. **Exact grid pathwidth and treewidth**:
   - Column-major sliding-window path decompositions establishing
     `SimpleGraph.pathwidth_rectGridGraph_le_left`,
     `SimpleGraph.pathwidth_rectGridGraph_le_min`, and
     `SimpleGraph.treewidth_rectGridGraph_le_min` (`tw(Γ_{m, n}) ≤ pw(Γ_{m, n}) ≤ min m n`).
   - The truncated-cross bramble (`rectGridCross`, `rectGridBottomRow`, `rectGridRightCol`)
     combined with Helly's subtree theorem (`SimpleGraph.IsTree.iInter_nonempty_of_preconnected`)
     establishing the exact lower bound `SimpleGraph.le_treewidth_rectGridGraph_self`, the exact
     identities `SimpleGraph.treewidth_rectGridGraph_self` and
     `SimpleGraph.pathwidth_rectGridGraph_self` (`tw(Γ_{r, r}) = pw(Γ_{r, r}) = r` for `2 ≤ r`),
     the small cases `SimpleGraph.treewidth_rectGridGraph_zero` and
     `SimpleGraph.treewidth_rectGridGraph_one`, and the converse
     `SimpleGraph.le_treewidth_of_isMinor_rectGridGraph`.
2. **Base cases and hypothesis-sharpness counterexamples
**:
   - Universal $0 \times 0$ grid minor (`SimpleGraph.isMinor_rectGridGraph_zero`), empty-graph
     collapse upon excluding the $1 \times 1$ grid
     (`SimpleGraph.treewidth_eq_zero_of_not_isMinor_rectGridGraph_one`), explicit isomorphism
     `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` (`Γ_{2, 2} ≃g C₄`), and $2 \times 2$ grid
     exclusion on forests and edgeless graphs
     (`SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_bot`,
     `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_le_one`).
   - Sharpness of the excluded-grid hypothesis (`SimpleGraph.lt_treewidth_rectGridGraph_add_two`)
     and necessity of finiteness (`SimpleGraph.not_hasTreewidthLe_of_infinite`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_bot_nat_and_not_hasTreewidthLe`,
     `SimpleGraph.not_isMinor_rectGridGraph_two_hasse_int_and_not_hasTreewidthLe`).

## Main declarations

* `SimpleGraph.pathwidth_rectGridGraph_le_left`, `SimpleGraph.pathwidth_rectGridGraph_le_min`,
  `SimpleGraph.treewidth_rectGridGraph_le_min`, `SimpleGraph.rectGridCross`,
  `SimpleGraph.rectGridBottomRow`, `SimpleGraph.rectGridRightCol`,
  `SimpleGraph.connected_induce_rectGridCross`, `SimpleGraph.connected_induce_rectGridBottomRow`,
  `SimpleGraph.connected_induce_rectGridRightCol`,
  `SimpleGraph.le_ncard_of_hits_rectGridTruncatedCross`,
  `SimpleGraph.le_treewidth_rectGridGraph_self`, `SimpleGraph.treewidth_rectGridGraph_self`,
  `SimpleGraph.pathwidth_rectGridGraph_self`, `SimpleGraph.treewidth_rectGridGraph_zero`,
  `SimpleGraph.treewidth_rectGridGraph_one`, `SimpleGraph.le_treewidth_of_isMinor_rectGridGraph`
* `SimpleGraph.isMinor_rectGridGraph_zero`,
  `SimpleGraph.treewidth_eq_zero_of_not_isMinor_rectGridGraph_one`,
  `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour`,
  `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_bot`,
  `SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_le_one`,
  `SimpleGraph.lt_treewidth_rectGridGraph_add_two`,
  `SimpleGraph.not_hasTreewidthLe_of_infinite`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_bot_nat_and_not_hasTreewidthLe`,
  `SimpleGraph.not_isMinor_rectGridGraph_two_hasse_int_and_not_hasTreewidthLe`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Exact grid pathwidth and treewidth -/

section GridTreewidth

private def colMajorIdx {m n : ℕ} (u : Fin m × Fin n) : ℕ :=
  u.2.val * m + u.1.val

private lemma colMajorIdx_lt {m n : ℕ} (u : Fin m × Fin n) : colMajorIdx u < m * n := by
  have h1 : u.2.val * m + u.1.val < (u.2.val + 1) * m := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left u.1.isLt _
  have h2 : (u.2.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m u.2.isLt
  rw [Nat.mul_comm n m] at h2
  exact lt_of_lt_of_le h1 h2

private lemma colMajorIdx_injective (m n : ℕ) : Function.Injective (@colMajorIdx m n) := by
  intro u v huv
  have h2 : u.2.val = v.2.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (u.2.val + 1) * m ≤ v.2.val * m := Nat.mul_le_mul_right m hlt
      have hlt' : colMajorIdx u < v.2.val * m := by
        calc
          colMajorIdx u = u.2.val * m + u.1.val := rfl
          _ < u.2.val * m + m := Nat.add_lt_add_left u.1.isLt _
          _ = (u.2.val + 1) * m := by rw [Nat.add_mul, one_mul]
          _ ≤ v.2.val * m := hstep
      have hle : v.2.val * m ≤ colMajorIdx v := Nat.le_add_right _ _
      omega
    · have hstep : (v.2.val + 1) * m ≤ u.2.val * m := Nat.mul_le_mul_right m hgt
      have hlt' : colMajorIdx v < u.2.val * m := by
        calc
          colMajorIdx v = v.2.val * m + v.1.val := rfl
          _ < v.2.val * m + m := Nat.add_lt_add_left v.1.isLt _
          _ = (v.2.val + 1) * m := by rw [Nat.add_mul, one_mul]
          _ ≤ u.2.val * m := hstep
      have hle : u.2.val * m ≤ colMajorIdx u := Nat.le_add_right _ _
      omega
  have h1 : u.1.val = v.1.val := by
    have : u.2.val * m + u.1.val = v.2.val * m + v.1.val := huv
    rw [h2] at this
    omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Sliding-window path decomposition upper bound: the $m \times n$ rectangular grid graph has
pathwidth at most `m`. -/
theorem pathwidth_rectGridGraph_le_left (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).pathwidth ≤ m := by
  by_cases hmn : m = 0 ∨ n = 0
  · have hbot : Combinatorics.Grid.rectGridGraph m n = ⊥ := by
      refine eq_bot_iff.mpr fun u _ _ ↦ ?_
      rcases hmn with rfl | rfl
      · exact Fin.elim0 u.1
      · exact Fin.elim0 u.2
    rw [hbot, pathwidth_bot]
    exact Nat.zero_le m
  · push Not at hmn
    obtain ⟨hm, hn⟩ := hmn
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [pathwidth_le_iff]
    let X : Fin (m * n) → Set (Fin m × Fin n) :=
      fun t ↦ {u | t.val ≤ colMajorIdx u ∧ colMajorIdx u ≤ t.val + m}
    refine ⟨m * n, X, ⟨Nat.mul_pos hm1 hn1, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨colMajorIdx u, colMajorIdx_lt u⟩, le_rfl, Nat.le_add_right _ _⟩
    · intro u v hadj
      rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp hadj with
        ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
      · refine ⟨⟨colMajorIdx u, colMajorIdx_lt u⟩, ⟨le_rfl, Nat.le_add_right _ _⟩, ?_⟩
        have hidx : colMajorIdx v = colMajorIdx u + m := by
          simp only [colMajorIdx, ← hcol, hrow, Nat.add_mul, one_mul]
          omega
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · refine ⟨⟨colMajorIdx v, colMajorIdx_lt v⟩, ?_, ⟨le_rfl, Nat.le_add_right _ _⟩⟩
        have hidx : colMajorIdx u = colMajorIdx v + m := by
          simp only [colMajorIdx, ← hcol, hrow, Nat.add_mul, one_mul]
          omega
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · refine ⟨⟨colMajorIdx u, colMajorIdx_lt u⟩, ⟨le_rfl, Nat.le_add_right _ _⟩, ?_⟩
        have hidx : colMajorIdx v = colMajorIdx u + 1 := by
          simp only [colMajorIdx, hcol, ← hrow]
          omega
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · refine ⟨⟨colMajorIdx v, colMajorIdx_lt v⟩, ?_, ⟨le_rfl, Nat.le_add_right _ _⟩⟩
        have hidx : colMajorIdx u = colMajorIdx v + 1 := by
          simp only [colMajorIdx, hcol, ← hrow]
          omega
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · intro i j l hij hjl u ⟨⟨hi1, hi2⟩, ⟨hl1, hl2⟩⟩
      have hij' := Fin.le_def.mp hij
      have hjl' := Fin.le_def.mp hjl
      exact ⟨by omega, by omega⟩
    · refine ⟨Set.toFinite _, ?_⟩
      have hmaps : ∀ u ∈ X t, colMajorIdx u ∈ (Finset.Icc t.val (t.val + m) : Set ℕ) := by
        intro u hu
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact hu
      have hinj : Set.InjOn colMajorIdx (X t) :=
        fun _ _ _ _ h ↦ colMajorIdx_injective m n h
      have hcard := Set.ncard_le_ncard_of_injOn colMajorIdx hmaps hinj (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Nat.card_Icc] at hcard
      omega

/-- Symmetric sliding-window upper bound: the $m \times n$ rectangular grid graph has pathwidth at
most `min m n`. -/
theorem pathwidth_rectGridGraph_le_min (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).pathwidth ≤ min m n :=
  le_min (pathwidth_rectGridGraph_le_left m n)
    ((Combinatorics.Grid.rectGridSwapIso m n).pathwidth_eq ▸ pathwidth_rectGridGraph_le_left n m)

/-- The $m \times n$ rectangular grid graph has treewidth at most `min m n`. -/
theorem treewidth_rectGridGraph_le_min (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).treewidth ≤ min m n :=
  (Combinatorics.Grid.rectGridGraph m n).treewidth_le_pathwidth.trans
    (pathwidth_rectGridGraph_le_min m n)

/-- The truncated `(i, j)`-cross inside the `r × r` rectangular grid graph: the union of row `i`
and column `j` restricted to the `(r - 1) × (r - 1)` top-left subgrid. -/
def rectGridCross {r : ℕ} (i j : Fin (r - 1)) : Set (Fin r × Fin r) :=
  {u | (u.1.val = i.val ∧ u.2.val < r - 1) ∨ (u.2.val = j.val ∧ u.1.val < r - 1)}

/-- Membership characterization for `SimpleGraph.rectGridCross`. -/
@[simp, grind =]
lemma mem_rectGridCross {r : ℕ} {i j : Fin (r - 1)} {u : Fin r × Fin r} :
    u ∈ rectGridCross i j ↔
      (u.1.val = i.val ∧ u.2.val < r - 1) ∨ (u.2.val = j.val ∧ u.1.val < r - 1) := Iff.rfl

/-- The truncated bottom row of the `r × r` rectangular grid graph, omitting the bottom-right
corner. -/
def rectGridBottomRow (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.1.val = r - 1 ∧ u.2.val < r - 1}

/-- Membership characterization for `SimpleGraph.rectGridBottomRow`. -/
@[simp, grind =]
lemma mem_rectGridBottomRow {r : ℕ} {u : Fin r × Fin r} :
    u ∈ rectGridBottomRow r ↔ u.1.val = r - 1 ∧ u.2.val < r - 1 := Iff.rfl

/-- The rightmost column of the `r × r` rectangular grid graph. -/
def rectGridRightCol (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.2.val = r - 1}

/-- Membership characterization for `SimpleGraph.rectGridRightCol`. -/
@[simp, grind =]
lemma mem_rectGridRightCol {r : ℕ} {u : Fin r × Fin r} :
    u ∈ rectGridRightCol r ↔ u.2.val = r - 1 := Iff.rfl

private lemma reachable_induce_horiz {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (i : Fin r) (hmem : ∀ c : ℕ, (hc : c < k) → (i, ⟨c, lt_of_lt_of_le hc hkr⟩) ∈ S)
    (c : ℕ) (hc : c < k) (h0 : 0 < k) :
    ((Combinatorics.Grid.rectGridGraph r r).induce S).Reachable
      ⟨(i, ⟨0, lt_of_lt_of_le h0 hkr⟩), hmem 0 h0⟩
      ⟨(i, ⟨c, lt_of_lt_of_le hc hkr⟩), hmem c hc⟩ := by
  induction c with
  | zero => exact .refl _
  | succ c ih =>
    have hc' : c < k := Nat.lt_of_succ_lt hc
    have hadj : ((Combinatorics.Grid.rectGridGraph r r).induce S).Adj
        ⟨(i, ⟨c, lt_of_lt_of_le hc' hkr⟩), hmem c hc'⟩
        ⟨(i, ⟨c + 1, lt_of_lt_of_le hc hkr⟩), hmem (c + 1) hc⟩ :=
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl rfl⟩)
    exact (ih hc').trans hadj.reachable

private lemma reachable_induce_vert {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (j : Fin r) (hmem : ∀ a : ℕ, (ha : a < k) → (⟨a, lt_of_lt_of_le ha hkr⟩, j) ∈ S)
    (a : ℕ) (ha : a < k) (h0 : 0 < k) :
    ((Combinatorics.Grid.rectGridGraph r r).induce S).Reachable
      ⟨(⟨0, lt_of_lt_of_le h0 hkr⟩, j), hmem 0 h0⟩
      ⟨(⟨a, lt_of_lt_of_le ha hkr⟩, j), hmem a ha⟩ := by
  induction a with
  | zero => exact .refl _
  | succ a ih =>
    have ha' : a < k := Nat.lt_of_succ_lt ha
    have hadj : ((Combinatorics.Grid.rectGridGraph r r).induce S).Adj
        ⟨(⟨a, lt_of_lt_of_le ha' hkr⟩, j), hmem a ha'⟩
        ⟨(⟨a + 1, lt_of_lt_of_le ha hkr⟩, j), hmem (a + 1) ha⟩ :=
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
    exact (ih ha').trans hadj.reachable

/-- Each truncated cross `SimpleGraph.rectGridCross i j` induces a connected subgraph of
`Combinatorics.Grid.rectGridGraph r r` for `2 ≤ r`. -/
theorem connected_induce_rectGridCross {r : ℕ} (hr : 2 ≤ r) (i j : Fin (r - 1)) :
    ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridCross i j)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let i' : Fin r := ⟨i.val, by omega⟩
  let j' : Fin r := ⟨j.val, by omega⟩
  have hcenter : (i', j') ∈ rectGridCross i j := .inl ⟨rfl, j.isLt⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (i', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridCross i j := fun _ hc ↦ .inl ⟨rfl, hc⟩
  have hcol : ∀ a : ℕ, (ha : a < r - 1) →
      (⟨a, lt_of_lt_of_le ha hk⟩, j') ∈ rectGridCross i j := fun _ ha ↦ .inr ⟨rfl, ha⟩
  have to_center : ∀ x : rectGridCross i j,
      ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridCross i j)).Reachable
        ⟨(i', j'), hcenter⟩ x := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · have ha_eq : a = i' := Fin.ext ha
      have h1 := reachable_induce_horiz hk i' hrow j.val j.isLt h0
      have h2 := reachable_induce_horiz hk i' hrow b.val hb h0
      have hres := h1.symm.trans h2
      have hsrc : (⟨(i', ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), hrow j.val j.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(i', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
          rectGridCross i j) = ⟨(a, b), .inl ⟨ha, hb⟩⟩ :=
        Subtype.ext (Prod.ext ha_eq.symm (Fin.ext rfl))
      rwa [hsrc, hdst] at hres
    · have hb_eq : b = j' := Fin.ext hb
      have h1 := reachable_induce_vert hk j' hcol i.val i.isLt h0
      have h2 := reachable_induce_vert hk j' hcol a.val ha h0
      have hres := h1.symm.trans h2
      have hsrc : (⟨(⟨i.val, lt_of_lt_of_le i.isLt hk⟩, j'), hcol i.val i.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(⟨a.val, lt_of_lt_of_le ha hk⟩, j'), hcol a.val ha⟩ :
          rectGridCross i j) = ⟨(a, b), .inr ⟨hb, ha⟩⟩ :=
        Subtype.ext (Prod.ext (Fin.ext rfl) hb_eq.symm)
      rwa [hsrc, hdst] at hres
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (to_center x).symm.trans (to_center y), ⟨⟨(i', j'), hcenter⟩⟩⟩

/-- The truncated bottom row `SimpleGraph.rectGridBottomRow r` induces a connected subgraph of
`Combinatorics.Grid.rectGridGraph r r` for `2 ≤ r`. -/
theorem connected_induce_rectGridBottomRow {r : ℕ} (hr : 2 ≤ r) :
    ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridBottomRow r)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (r', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridBottomRow r := fun _ hc ↦ ⟨rfl, hc⟩
  have to_base : ∀ x : rectGridBottomRow r,
      ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridBottomRow r)).Reachable
        ⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, ha, hb⟩
    have hres := reachable_induce_horiz hk r' hrow b.val hb h0
    have hdst : (⟨(r', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
        rectGridBottomRow r) = ⟨(a, b), ha, hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext ha.symm) (Fin.ext rfl))
    rwa [hdst] at hres
  exact (connected_iff _).mpr ⟨fun x y ↦ (to_base x).symm.trans (to_base y),
    ⟨⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩⟩⟩

/-- The rightmost column `SimpleGraph.rectGridRightCol r` induces a connected subgraph of
`Combinatorics.Grid.rectGridGraph r r` for `2 ≤ r`. -/
theorem connected_induce_rectGridRightCol {r : ℕ} (hr : 2 ≤ r) :
    ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridRightCol r)).Connected := by
  have h0 : 0 < r := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hcol : ∀ a : ℕ, (ha : a < r) → (⟨a, ha⟩, r') ∈ rectGridRightCol r :=
    fun _ _ ↦ rfl
  have to_base : ∀ x : rectGridRightCol r,
      ((Combinatorics.Grid.rectGridGraph r r).induce (rectGridRightCol r)).Reachable
        ⟨(⟨0, h0⟩, r'), hcol 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, hb⟩
    have hres := reachable_induce_vert le_rfl r' hcol a.val a.isLt h0
    have hdst : (⟨(⟨a.val, a.isLt⟩, r'), hcol a.val a.isLt⟩ :
        rectGridRightCol r) = ⟨(a, b), hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hb.symm))
    rwa [hdst] at hres
  exact (connected_iff _).mpr ⟨fun x y ↦ (to_base x).symm.trans (to_base y),
    ⟨⟨(⟨0, h0⟩, r'), hcol 0 h0⟩⟩⟩

/-- Any hitting set of all truncated crosses `rectGridCross i j`, the truncated bottom row
`rectGridBottomRow r`, and the rightmost column `rectGridRightCol r` in the `r × r` grid (`2 ≤ r`)
has cardinality at least `r + 1`. -/
theorem le_ncard_of_hits_rectGridTruncatedCross {r : ℕ} (hr : 2 ≤ r) {H : Set (Fin r × Fin r)}
    (hcross : ∀ i j : Fin (r - 1), (H ∩ rectGridCross i j).Nonempty)
    (hbot : (H ∩ rectGridBottomRow r).Nonempty)
    (hright : (H ∩ rectGridRightCol r).Nonempty) : r + 1 ≤ H.ncard := by
  classical
  let Hright : Set (Fin r × Fin r) := H ∩ rectGridRightCol r
  let Hbot : Set (Fin r × Fin r) := H ∩ rectGridBottomRow r
  let Hint : Set (Fin r × Fin r) := {u ∈ H | u.1.val < r - 1 ∧ u.2.val < r - 1}
  have h1 : 1 ≤ Hright.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hright
  have h2 : 1 ≤ Hbot.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hbot
  have hdisj_rb : Disjoint Hright Hbot := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    have hru : u.2.val = r - 1 := hu1.2
    have hbu : u.2.val < r - 1 := hu2.2.2
    omega
  have hdisj_rbi : Disjoint (Hright ∪ Hbot) Hint := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hu1 with hr_mem | hb_mem
    · have hru : u.2.val = r - 1 := hr_mem.2
      have hiu : u.2.val < r - 1 := hu2.2.2
      omega
    · have hbu : u.1.val = r - 1 := hb_mem.2.1
      have hiu : u.1.val < r - 1 := hu2.2.1
      omega
  have hsub : (Hright ∪ Hbot) ∪ Hint ⊆ H := by
    rintro u ((hu | hu) | hu)
    · exact hu.1
    · exact hu.1
    · exact hu.1
  have hrow_or_col :
      (∀ i : Fin (r - 1), ∃ u ∈ Hint, u.1.val = i.val) ∨
        (∀ j : Fin (r - 1), ∃ u ∈ Hint, u.2.val = j.val) := by
    by_contra! hboth
    rcases hboth with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨u, huH, huC⟩ := hcross i j
    rcases huC with ⟨hu1, hu2⟩ | ⟨hu2, hu1⟩
    · exact hi u ⟨huH, by omega, hu2⟩ hu1
    · exact hj u ⟨huH, hu1, by omega⟩ hu2
  have h3 : r - 1 ≤ Hint.ncard := by
    rcases hrow_or_col with hrows | hcols
    · choose f hf_mem hf_val using hrows
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun i₁ _ i₂ _ heq ↦
        Fin.ext (by rw [← hf_val i₁, ← hf_val i₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun i _ ↦ hf_mem i) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
    · choose f hf_mem hf_val using hcols
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun j₁ _ j₂ _ heq ↦
        Fin.ext (by rw [← hf_val j₁, ← hf_val j₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun j _ ↦ hf_mem j) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
  have hcard_u1 : (Hright ∪ Hbot).ncard = Hright.ncard + Hbot.ncard :=
    Set.ncard_union_eq hdisj_rb (Set.toFinite _) (Set.toFinite _)
  have hcard_u2 : ((Hright ∪ Hbot) ∪ Hint).ncard = (Hright ∪ Hbot).ncard + Hint.ncard :=
    Set.ncard_union_eq hdisj_rbi (Set.toFinite _) (Set.toFinite _)
  have hcard_le : ((Hright ∪ Hbot) ∪ Hint).ncard ≤ H.ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Lower bound via the truncated-cross bramble and Helly's subtree theorem: for every `r ≥ 2`,
the `r × r` grid graph has treewidth at least `r`. -/
theorem le_treewidth_rectGridGraph_self {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (Combinatorics.Grid.rectGridGraph r r).treewidth := by
  obtain ⟨n, T, X, hTD, hbags⟩ := (Combinatorics.Grid.rectGridGraph r r).hasTreewidthLe_treewidth
  let S : (Fin (r - 1) × Fin (r - 1)) ⊕ Bool → Set (Fin r × Fin r) := fun
    | .inl (i, j) => rectGridCross i j
    | .inr false => rectGridBottomRow r
    | .inr true => rectGridRightCol r
  have hconn : ∀ a, ((Combinatorics.Grid.rectGridGraph r r).induce (S a)).Connected := by
    rintro (⟨i, j⟩ | _ | _)
    · exact connected_induce_rectGridCross hr i j
    · exact connected_induce_rectGridBottomRow hr
    · exact connected_induce_rectGridRightCol hr
  have htouch_cb : ∀ (i j : Fin (r - 1)),
      ∃ x ∈ rectGridCross i j, ∃ y ∈ rectGridBottomRow r,
        (Combinatorics.Grid.rectGridGraph r r).Adj x y := fun i j ↦
    ⟨(⟨r - 2, by omega⟩, ⟨j.val, by omega⟩), .inr ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨j.val, by omega⟩), ⟨rfl, j.isLt⟩,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch_cr : ∀ (i j : Fin (r - 1)),
      ∃ x ∈ rectGridCross i j, ∃ y ∈ rectGridRightCol r,
        (Combinatorics.Grid.rectGridGraph r r).Adj x y := fun i j ↦
    ⟨(⟨i.val, by omega⟩, ⟨r - 2, by omega⟩), .inl ⟨rfl, by dsimp; omega⟩,
      (⟨i.val, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch_br :
      ∃ x ∈ rectGridBottomRow r, ∃ y ∈ rectGridRightCol r,
        (Combinatorics.Grid.rectGridGraph r r).Adj x y :=
    ⟨(⟨r - 1, by omega⟩, ⟨r - 2, by omega⟩), ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch : ∀ a b,
      (S a ∩ S b).Nonempty ∨
        ∃ x ∈ S a, ∃ y ∈ S b, (Combinatorics.Grid.rectGridGraph r r).Adj x y := by
    rintro (⟨i₁, j₁⟩ | _ | _) (⟨i₂, j₂⟩ | _ | _)
    · exact .inl ⟨(⟨i₁.val, by omega⟩, ⟨j₂.val, by omega⟩),
        .inl ⟨rfl, j₂.isLt⟩, .inr ⟨rfl, i₁.isLt⟩⟩
    · exact .inr (htouch_cb i₁ j₁)
    · exact .inr (htouch_cr i₁ j₁)
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_cb i₂ j₂
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · exact .inl ⟨(⟨r - 1, by omega⟩, ⟨0, by omega⟩),
        ⟨rfl, by dsimp; omega⟩, ⟨rfl, by dsimp; omega⟩⟩
    · exact .inr htouch_br
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_cr i₂ j₂
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_br
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · exact .inl ⟨(⟨0, by omega⟩, ⟨r - 1, by omega⟩), rfl, rfl⟩
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected
    (F := fun a ↦ bagFiber X (S a))
    (fun a ↦ (hTD.connected_bagFiber (hconn a)).preconnected)
    (fun a b ↦ hTD.bagFiber_inter_nonempty (htouch a b))
  have hcross : ∀ i j : Fin (r - 1), (X t ∩ rectGridCross i j).Nonempty :=
    fun i j ↦ Set.mem_iInter.mp ht (.inl (i, j))
  have hbot : (X t ∩ rectGridBottomRow r).Nonempty := Set.mem_iInter.mp ht (.inr false)
  have hright : (X t ∩ rectGridRightCol r).Nonempty := Set.mem_iInter.mp ht (.inr true)
  have hcard_ge : r + 1 ≤ (X t).ncard :=
    le_ncard_of_hits_rectGridTruncatedCross hr hcross hbot hright
  have hcard_le : (X t).ncard ≤ (Combinatorics.Grid.rectGridGraph r r).treewidth + 1 := (hbags t).2
  omega

/-- Exact square-grid treewidth: for every `r ≥ 2`, the `r × r` grid graph has treewidth `r`. -/
theorem treewidth_rectGridGraph_self {r : ℕ} (hr : 2 ≤ r) :
    (Combinatorics.Grid.rectGridGraph r r).treewidth = r :=
  le_antisymm (by simpa using treewidth_rectGridGraph_le_min r r)
    (le_treewidth_rectGridGraph_self hr)

/-- Exact square-grid pathwidth: for every `r ≥ 2`, the `r × r` grid graph has pathwidth `r`. -/
theorem pathwidth_rectGridGraph_self {r : ℕ} (hr : 2 ≤ r) :
    (Combinatorics.Grid.rectGridGraph r r).pathwidth = r :=
  le_antisymm (by simpa using pathwidth_rectGridGraph_le_min r r)
    ((le_treewidth_rectGridGraph_self hr).trans
      (Combinatorics.Grid.rectGridGraph r r).treewidth_le_pathwidth)

/-- The empty `0 × 0` grid graph has treewidth `0`. -/
@[simp]
theorem treewidth_rectGridGraph_zero :
    (Combinatorics.Grid.rectGridGraph 0 0).treewidth = 0 :=
  Nat.le_zero.mp (by simpa using treewidth_rectGridGraph_le_min 0 0)

/-- The single-vertex `1 × 1` grid graph has treewidth `0`. -/
@[simp]
theorem treewidth_rectGridGraph_one :
    (Combinatorics.Grid.rectGridGraph 1 1).treewidth = 0 := by
  refine treewidth_eq_zero_iff.mpr (eq_bot_iff.mpr fun u v hadj ↦ ?_)
  exact hadj.ne (Subsingleton.elim u v)

/-- Under standard Lean axioms, converse to the Excluded Grid Theorem: every finite simple graph
containing the `r × r` grid graph (`r ≥ 2`) as a minor has treewidth at least `r`. -/
theorem le_treewidth_of_isMinor_rectGridGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 2 ≤ r) (hmin : IsMinor (Combinatorics.Grid.rectGridGraph r r) G) :
    r ≤ G.treewidth :=
  (le_treewidth_rectGridGraph_self hr).trans hmin.treewidth_le

end GridTreewidth

/-! ### Base cases and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

/-- The empty `0 × 0` grid graph is a minor of every simple graph `G`. -/
theorem isMinor_rectGridGraph_zero {V : Type*} (G : SimpleGraph V) :
    IsMinor (Combinatorics.Grid.rectGridGraph 0 0) G :=
  IsMinor.of_injective_of_adj (f := fun u ↦ Fin.elim0 u.1)
    (fun u ↦ Fin.elim0 u.1) (fun u ↦ Fin.elim0 u.1)

/-- Any finite simple graph excluding the `1 × 1` grid as a minor has empty vertex set and hence
treewidth `0`. -/
theorem treewidth_eq_zero_of_not_isMinor_rectGridGraph_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ¬ IsMinor (Combinatorics.Grid.rectGridGraph 1 1) G) :
    G.treewidth = 0 := by
  have hempty : IsEmpty V := by
    refine ⟨fun v ↦ h ?_⟩
    exact IsMinor.of_injective_of_adj (f := fun _ ↦ v)
      (fun x y _ ↦ Subsingleton.elim x y)
      (fun x y hadj ↦ (hadj.ne (Subsingleton.elim x y)).elim)
  exact treewidth_eq_zero_iff.mpr (eq_bot_iff.mpr fun u ↦ isEmptyElim u)

/-- Explicit graph isomorphism identifying the `2 × 2` grid `Combinatorics.Grid.rectGridGraph 2 2`
with the `4`-cycle `SimpleGraph.cycleGraph 4`. -/
def rectGridGraphTwoIsoCycleGraphFour : Combinatorics.Grid.rectGridGraph 2 2 ≃g cycleGraph 4 where
  toFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 1) => 2
    | (1, 0) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | 3 => (1, 0)
  left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
  right_inv := fun c ↦ by fin_cases c <;> rfl
  map_rel_iff' := fun {u v} ↦ by
    rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;> decide

/-- Forward evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `(0, 0)`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_apply_zero_zero :
    rectGridGraphTwoIsoCycleGraphFour (0, 0) = 0 := rfl

/-- Forward evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `(0, 1)`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_apply_zero_one :
    rectGridGraphTwoIsoCycleGraphFour (0, 1) = 1 := rfl

/-- Forward evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `(1, 1)`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_apply_one_one :
    rectGridGraphTwoIsoCycleGraphFour (1, 1) = 2 := rfl

/-- Forward evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `(1, 0)`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_apply_one_zero :
    rectGridGraphTwoIsoCycleGraphFour (1, 0) = 3 := rfl

/-- Inverse evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `0`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_symm_apply_zero :
    rectGridGraphTwoIsoCycleGraphFour.symm 0 = (0, 0) := rfl

/-- Inverse evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `1`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_symm_apply_one :
    rectGridGraphTwoIsoCycleGraphFour.symm 1 = (0, 1) := rfl

/-- Inverse evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `2`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_symm_apply_two :
    rectGridGraphTwoIsoCycleGraphFour.symm 2 = (1, 1) := rfl

/-- Inverse evaluation of `SimpleGraph.rectGridGraphTwoIsoCycleGraphFour` at `3`. -/
@[simp] lemma rectGridGraphTwoIsoCycleGraphFour_symm_apply_three :
    rectGridGraphTwoIsoCycleGraphFour.symm 3 = (1, 0) := rfl

private lemma isMinor_completeGraph_fin3_rectGridGraph_two :
    IsMinor (completeGraph (Fin 3)) (Combinatorics.Grid.rectGridGraph 2 2) :=
  rectGridGraphTwoIsoCycleGraphFour.isMinor_congr_right.mpr
    isStepMinor_completeGraph_fin3_cycleGraph_four.isMinor

/-- Every acyclic simple graph (forest) excludes the `2 × 2` grid graph as a minor. -/
theorem IsAcyclic.not_isMinor_rectGridGraph_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) G :=
  fun hmin ↦ isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG
    (isMinor_completeGraph_fin3_rectGridGraph_two.trans hmin)

/-- The edgeless simple graph `⊥` on any vertex type `V` excludes the `2 × 2` grid graph as a
minor. -/
theorem not_isMinor_rectGridGraph_two_bot (V : Type*) :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) (⊥ : SimpleGraph V) :=
  IsAcyclic.not_isMinor_rectGridGraph_two (fun _ c hc ↦ c.adj_snd hc.not_nil)

/-- Base case (`r = 2` on forests): every finite acyclic simple graph excludes the `2 × 2` grid
graph as a minor and has treewidth at most `1`. -/
theorem IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) G ∧ G.treewidth ≤ 1 :=
  ⟨hG.not_isMinor_rectGridGraph_two, treewidth_le_one_iff_isAcyclic.mpr hG⟩

/-- Sharpness of the excluded-grid hypothesis: for every treewidth threshold `w`, the
`(w + 2) × (w + 2)` grid graph has treewidth strictly greater than `w`. -/
theorem lt_treewidth_rectGridGraph_add_two (w : ℕ) :
    w < (Combinatorics.Grid.rectGridGraph (w + 2) (w + 2)).treewidth := by
  rw [treewidth_rectGridGraph_self (by omega)]
  omega

/-- No simple graph on an infinite vertex type admits a finite-index bounded-width tree
decomposition (`HasTreewidthLe k`). -/
theorem not_hasTreewidthLe_of_infinite {V : Type*} [Infinite V] (G : SimpleGraph V) (k : ℕ) :
    ¬ G.HasTreewidthLe k := by
  rintro ⟨_, _, X, hTD, hbags⟩
  have hfin : (Set.univ : Set V).Finite := by
    rw [← hTD.iUnion_eq_univ]
    exact Set.finite_iUnion fun t ↦ (hbags t).1
  exact Set.infinite_univ hfin

/-- Finiteness-sharpness witness on `ℕ`: the edgeless graph `(⊥ : SimpleGraph ℕ)` excludes the
`2 × 2` grid minor yet satisfies `¬ HasTreewidthLe k` for every `k : ℕ`. -/
theorem not_isMinor_rectGridGraph_two_bot_nat_and_not_hasTreewidthLe :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) (⊥ : SimpleGraph ℕ) ∧
      ∀ k : ℕ, ¬ (⊥ : SimpleGraph ℕ).HasTreewidthLe k :=
  ⟨not_isMinor_rectGridGraph_two_bot ℕ, not_hasTreewidthLe_of_infinite (⊥ : SimpleGraph ℕ)⟩

/-- Connected finiteness-sharpness witness on `ℤ`: the doubly infinite integer Hasse path
`SimpleGraph.hasse ℤ` excludes the `2 × 2` grid minor yet satisfies `¬ HasTreewidthLe k` for every
`k : ℕ`. -/
theorem not_isMinor_rectGridGraph_two_hasse_int_and_not_hasTreewidthLe :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) (hasse ℤ) ∧
      ∀ k : ℕ, ¬ (hasse ℤ).HasTreewidthLe k :=
  ⟨fun hmin ↦ not_isMinor_completeGraph_fin3_hasse_int
      (isMinor_completeGraph_fin3_rectGridGraph_two.trans hmin),
    not_hasTreewidthLe_of_infinite (hasse ℤ)⟩

end BaseCasesAndSharpness

end SimpleGraph
