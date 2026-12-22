module

public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Metric Dimension of Paths, Cycles, and Trees

Neighborhood-symmetry and minimum-degree lower bounds for metric dimension, exact metric dimension
of path and cycle graphs, and the Harary--Melter (1976) / Slater (1975) metric dimension formula
and exterior-branch dichotomy for finite trees on `SimpleGraph` carriers:

1. **General lower bounds, paths, and cycles**: twin symmetry (`edist_eq_of_forall_adj_iff`,
   `dist_eq_of_forall_adj_iff`, `mem_or_mem_of_isMetricGenerator_of_forall_adj_iff`), minimum-degree
   `≥ 2` lower bounds (`two_le_metricDim_of_forall_isNonLeaf`,
   `two_le_metricDim_of_forall_two_le_degree`), subsingleton dimension `0`
   (`metricDim_of_subsingleton`, `metricDim_pathGraph_one`), paths and degree-`≤ 2` trees
   (`metricDim_pathGraph`, `IsTree.metricDim_eq_one_of_forall_degree_le_two`), and cycles
   (`metricDim_cycleGraph`).
2. **Terminal leaves, exterior branch vertices, and terminal branches**: building on
   `SimpleGraph.IsBranchVertex` (`PaperLib.Combinatorics.DistanceSpectrum.Starlike`), defines
   `IsTerminalLeafOf`, `terminalLeafSet`, `terminalDegree`, `IsExteriorBranchVertex`, and
   `exteriorBranchSet`, proves unique closest branch vertices to leaves
   (`IsTree.existsUnique_isTerminalLeafOf`), leaf partition over exterior branch vertices, and
   branch-vertex-free, unique-leaf, disjointness, and equidistance properties of terminal branches.
3. **Harary--Melter / Slater formula and exterior dichotomy**: proves
   `IsTree.exists_two_exteriorBranch_ge_two_or_unique_branch`,
   `IsTree.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet`, and the sharp lower bounds
   `IsTree.two_le_metricDim_of_exists_isBranchVertex` and
   `IsTree.two_le_metricDim_of_not_forall_degree_le_two`.
4. **Concrete witnesses**: evaluates all invariants on `starGraph (0 : Fin 4)` (`metricDim = 2`)
   and certifies sharpness of `∃ v, T.IsBranchVertex v` on `pathGraph 4` (`metricDim = 1 ≠ 2`).

## Main declarations

* `SimpleGraph.edist_eq_of_forall_adj_iff`, `SimpleGraph.dist_eq_of_forall_adj_iff`,
  `SimpleGraph.mem_or_mem_of_isMetricGenerator_of_forall_adj_iff`,
  `SimpleGraph.two_le_metricDim_of_forall_isNonLeaf`,
  `SimpleGraph.two_le_metricDim_of_forall_two_le_degree`, `SimpleGraph.metricDim_of_subsingleton`,
  `SimpleGraph.metricDim_pathGraph_one`, `SimpleGraph.metricDim_pathGraph`,
  `SimpleGraph.IsTree.metricDim_eq_one_of_forall_degree_le_two`, `SimpleGraph.metricDim_cycleGraph`.
* `SimpleGraph.isBranchVertex_iff_three_le_ncard_neighborSet`,
  `SimpleGraph.not_exists_isBranchVertex_iff_forall_degree_le_two`,
  `SimpleGraph.IsTerminalLeafOf`, `SimpleGraph.terminalLeafSet`, `SimpleGraph.terminalDegree`,
  `SimpleGraph.IsExteriorBranchVertex`, `SimpleGraph.exteriorBranchSet`,
  `SimpleGraph.IsTree.existsUnique_isTerminalLeafOf`,
  `SimpleGraph.IsTree.leafSet_eq_biUnion_terminalLeafSet`,
  `SimpleGraph.IsTree.ncard_exteriorBranchSet_le_ncard_leafSet`,
  `SimpleGraph.IsTree.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf`,
  `SimpleGraph.IsTree.not_isBranchVertex_of_mem_terminal_bridgeReachSet`,
  `SimpleGraph.IsTree.isLeaf_iff_eq_of_mem_terminal_bridgeReachSet`,
  `SimpleGraph.IsTree.disjoint_terminal_bridgeReachSet_of_ne`,
  `SimpleGraph.IsTree.exists_dist_eq_of_disjoint_terminal_branch`.
* `SimpleGraph.IsTree.exists_two_exteriorBranch_ge_two_or_unique_branch`,
  `SimpleGraph.IsTree.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet`,
  `SimpleGraph.IsTree.two_le_metricDim_of_exists_isBranchVertex`,
  `SimpleGraph.IsTree.two_le_metricDim_of_not_forall_degree_le_two`.
* `SimpleGraph.ncard_leafSet_starGraph_fin_four`,
  `SimpleGraph.ncard_exteriorBranchSet_starGraph_fin_four`,
  `SimpleGraph.metricDim_starGraph_fin_four`,
  `SimpleGraph.pathGraph_four_metricDim_ne_ncard_leafSet_sub_exteriorBranchSet`.

## References

* Michael A. Henning, Sandi Klavžar, Ismael G. Yero, *Resolvability and convexity properties in
  the Sierpiński product of graphs*, arXiv:2309.15196 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Twin Symmetry, Non-Leaf Lower Bound, Paths, and Cycles -/

section TwinsAndGeneralBounds

variable {V : Type*}

/-- If `u` and `v` have identical adjacencies outside `{u, v}`, then `G.edist s u = G.edist s v`
for every `s ∉ {u, v}`. -/
theorem edist_eq_of_forall_adj_iff {G : SimpleGraph V} {u v s : V}
    (hadj : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hsu : s ≠ u) (hsv : s ≠ v) : G.edist s u = G.edist s v := by
  classical
  let f : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := fun {a b} ↦ by
        by_cases hau : a = u
        · rw [hau, Equiv.swap_apply_left]
          by_cases hbu : b = u
          · rw [hbu, Equiv.swap_apply_left]; simp
          · by_cases hbv : b = v
            · rw [hbv, Equiv.swap_apply_right]; simp [adj_comm]
            · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]; exact (hadj b hbu hbv).symm
        · by_cases hav : a = v
          · rw [hav, Equiv.swap_apply_right]
            by_cases hbu : b = u
            · rw [hbu, Equiv.swap_apply_left]; simp [adj_comm]
            · by_cases hbv : b = v
              · rw [hbv, Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]; exact hadj b hbu hbv
          · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
            by_cases hbu : b = u
            · rw [hbu, Equiv.swap_apply_left, adj_comm, adj_comm G a u]; exact (hadj a hau hav).symm
            · by_cases hbv : b = v
              · rw [hbv, Equiv.swap_apply_right, adj_comm, adj_comm G a v]; exact hadj a hau hav
              · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv] }
  have hf : G.edist (f s) (f u) = G.edist s u := f.edist_eq s u
  rw [show f s = s from Equiv.swap_apply_of_ne_of_ne hsu hsv,
    show f u = v from Equiv.swap_apply_left u v] at hf
  exact hf.symm

/-- Natural-number distance version of `SimpleGraph.edist_eq_of_forall_adj_iff`. -/
theorem dist_eq_of_forall_adj_iff {G : SimpleGraph V} {u v s : V}
    (hadj : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hsu : s ≠ u) (hsv : s ≠ v) : G.dist s u = G.dist s v :=
  congrArg ENat.toNat (edist_eq_of_forall_adj_iff hadj hsu hsv)

/-- Any metric generator `S` contains at least one vertex from every twin pair `u ≠ v`. -/
theorem mem_or_mem_of_isMetricGenerator_of_forall_adj_iff {G : SimpleGraph V} {S : Set V}
    {u v : V} (hS : G.IsMetricGenerator S) (huv : u ≠ v)
    (hadj : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) : u ∈ S ∨ v ∈ S := by
  obtain ⟨s, hsS, hne⟩ := (G.isMetricGenerator_def S).mp hS huv
  by_contra hnot; push Not at hnot
  exact hne (edist_eq_of_forall_adj_iff hadj (fun h ↦ hnot.1 (h ▸ hsS)) (fun h ↦ hnot.2 (h ▸ hsS)))

/-- Every nontrivial finite graph in which every vertex is a non-leaf has `2 ≤ G.metricDim`. -/
theorem two_le_metricDim_of_forall_isNonLeaf [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (h : ∀ v : V, G.IsNonLeaf v) : 2 ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  have hpos : 1 ≤ G.metricDim := one_le_metricDim_of_nontrivial G
  by_contra hlt
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp (h s)
  obtain ⟨w, hw, hdiff⟩ := (G.isMetricGenerator_def _).mp hS hab
  obtain rfl : w = s := Finset.mem_singleton.mp hw
  exact hdiff ((edist_eq_one_iff_adj.mpr ha).trans (edist_eq_one_iff_adj.mpr hb).symm)

/-- Specialization of `two_le_metricDim_of_forall_isNonLeaf` to minimum degree `≥ 2`. -/
theorem two_le_metricDim_of_forall_two_le_degree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ∀ v : V, 2 ≤ G.degree v) : 2 ≤ G.metricDim := by
  have hnl : ∀ v : V, G.IsNonLeaf v := fun v ↦ isNonLeaf_iff_two_le_degree.mpr (h v)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf (hnl v₀)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact two_le_metricDim_of_forall_isNonLeaf hnl

/-- On a subsingleton vertex type, the empty set resolves vacuously, so `G.metricDim = 0`. -/
theorem metricDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.metricDim = 0 :=
  Nat.eq_zero_of_le_zero <| (metricDim_le_of_isMetricGenerator (S := ∅) <|
    (G.isMetricGenerator_def _).mpr fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim).trans_eq
    Finset.card_empty

end TwinsAndGeneralBounds

section PathsAndCycles

/-- The `1`-vertex path graph `pathGraph 1` has metric dimension `0`. -/
theorem metricDim_pathGraph_one : (pathGraph 1).metricDim = 0 :=
  metricDim_of_subsingleton (pathGraph 1)

private lemma pathGraph_val_le_add_walk_length {n : ℕ} {x y : Fin n} (p : (pathGraph n).Walk x y) :
    y.val ≤ x.val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih => have := pathGraph_adj.mp hadj; rw [Walk.length_cons]; omega

private lemma pathGraph_dist_zero_eq_val {n : ℕ} [NeZero n] (u : Fin n) :
    (pathGraph n).dist 0 u = u.val := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := u
    induction k with
    | zero => rw [show (⟨0, hk⟩ : Fin n) = 0 from Fin.ext rfl, dist_self]; exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hadj : (pathGraph n).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := pathGraph_adj.mpr (Or.inl rfl)
      have hstep : (pathGraph n).dist 0 ⟨k + 1, hk⟩ ≤
          (pathGraph n).dist 0 ⟨k, hk'⟩ + (pathGraph n).dist ⟨k, hk'⟩ ⟨k + 1, hk⟩ :=
        (connected_pathGraph.mpr (NeZero.ne n)).dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj] at hstep
      exact hstep.trans (Nat.add_le_add_right (ih hk') 1)
  · obtain ⟨p, hp⟩ := ((connected_pathGraph.mpr (NeZero.ne n)) 0 u).exists_walk_length_eq_dist
    have hle := pathGraph_val_le_add_walk_length p; rwa [Fin.val_zero, zero_add, hp] at hle

/-- In any nonempty path graph `pathGraph n`, the endpoint `{0}` is a metric generator. -/
theorem isMetricGenerator_pathGraph_singleton_zero {n : ℕ} [NeZero n] :
    (pathGraph n).IsMetricGenerator ({(0 : Fin n)} : Set (Fin n)) := by
  rw [(connected_pathGraph.mpr (NeZero.ne n)).isMetricGenerator_iff_dist]
  exact fun x y hxy ↦ ⟨0, Set.mem_singleton 0, by
    rw [pathGraph_dist_zero_eq_val, pathGraph_dist_zero_eq_val]; exact Fin.val_ne_of_ne hxy⟩

/-- For `2 ≤ n`, the path graph `pathGraph n` has metric dimension `1`. -/
theorem metricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).metricDim = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ (one_le_metricDim_of_nontrivial (pathGraph n))
  simpa using metricDim_le_of_isMetricGenerator (S := {(0 : Fin n)})
    (by simpa using isMetricGenerator_pathGraph_singleton_zero (n := n))

/-- Every nontrivial finite tree of maximum degree at most `2` has metric dimension `1`. -/
theorem IsTree.metricDim_eq_one_of_forall_degree_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] [Nontrivial V] (hT : G.IsTree)
    (hdeg : ∀ v : V, G.degree v ≤ 2) : G.metricDim = 1 := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
  exact e.metricDim_eq.trans (metricDim_pathGraph (Fintype.one_lt_card_iff_nontrivial.mpr ‹_›))

private lemma cycleGraph_min_step_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
    rw [Fin.val_neg]; split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (by simp [h1])).elim
    · exact (h1 (Fin.ext h2)).elim
    · rfl
  have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : x.val + 1 < n
    · simp [h, Nat.mod_eq_of_lt h]
    · simp [show x.val + 1 = n by omega]
  rw [hneg x, hneg (x + 1), hadd]
  by_cases h : x.val + 1 < n
  · simp only [h, show x.val + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
  · simp only [h, show x.val ≠ 0 by omega, ↓reduceIte]; omega

private lemma cycleGraph_min_le_walk_length {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (w : (cycleGraph n).Walk i j) : min (j - i).val (i - j).val ≤ w.length := by
  have : NeZero n := ⟨by omega⟩
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleGraph_min_step_le hn (c - (a + 1))).1
      rw [show c - (a + 1) + 1 = c - a by abel, show -(c - a) = a - c by abel,
        show -(c - (a + 1)) = a + 1 - c by abel] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleGraph_min_step_le hn (c - (b + 1))).2
      rw [show c - (b + 1) + 1 = c - b by abel, show -(c - b) = b - c by abel,
        show -(c - (b + 1)) = b + 1 - c by abel] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn k (i + 1)
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons (TauCeti.cycleGraph_adj_add_one hn i) w').copy rfl hEq, by simp [hw']⟩

private lemma cycleGraph_dist_eq_min {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).dist i j = min (j - i).val (i - j).val := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected :=
    (show n = (n - 1) + 1 by omega) ▸ connected_cycleGraph_add_one
  refine le_antisymm (le_min ?_ ?_) ?_
  · obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
    have hEq : i + Fin.ofNat n (j - i).val = j := by
      rw [show Fin.ofNat n (j - i).val = j - i by ext; simp, add_sub_cancel]
    exact (dist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
  · obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
    have hEq : j + Fin.ofNat n (i - j).val = i := by
      rw [show Fin.ofNat n (i - j).val = i - j by ext; simp, add_sub_cancel]
    exact (dist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
  · obtain ⟨w, hw⟩ := (hconn i j).exists_walk_length_eq_dist
    exact hw ▸ cycleGraph_min_le_walk_length hn w

private lemma cycleGraph_dist_zero_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) (hx : x ≠ 0) :
    (cycleGraph n).dist 0 x = min x.val (n - x.val) := by
  rw [cycleGraph_dist_eq_min hn 0 x, sub_zero, zero_sub, Fin.val_neg,
    ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

private lemma cycleGraph_dist_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) (hx : x ≠ 0) :
    (cycleGraph n).dist 1 x = min (x.val - 1) (n + 1 - x.val) := by
  have h1val : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
  have hle : (1 : Fin n) ≤ x := Fin.le_def.mpr (by omega)
  rw [cycleGraph_dist_eq_min hn 1 x, show (x - 1).val = x.val - 1 by
    rw [Fin.coe_sub_iff_le.mpr hle, h1val]]
  by_cases hx1 : x = 1
  · subst hx1; rw [h1val, Nat.sub_self, sub_self, Fin.val_zero]; omega
  · have hc := Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hle (Ne.symm hx1))
    rw [h1val] at hc; rw [show (1 - x).val = n + 1 - x.val by omega]

/-- For `3 ≤ n`, the adjacent pair `{0, 1}` is a metric generator of `cycleGraph n`. -/
theorem isMetricGenerator_cycleGraph_zero_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).IsMetricGenerator ({(0 : Fin n), (1 : Fin n)} : Set (Fin n)) := by
  have hconn : (cycleGraph n).Connected :=
    (show n = (n - 1) + 1 by omega) ▸ connected_cycleGraph_add_one
  rw [hconn.isMetricGenerator_iff_dist]
  intro x y hxy
  by_contra hnot; push Not at hnot
  have h0 := hnot 0 (Set.mem_insert 0 _)
  have h1 := hnot 1 (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
  by_cases hx0 : x = 0
  · subst hx0; rw [dist_self, eq_comm, hconn.dist_eq_zero_iff] at h0; exact hxy h0
  · by_cases hy0 : y = 0
    · subst hy0; rw [dist_self, hconn.dist_eq_zero_iff] at h0; exact hxy h0.symm
    · rw [cycleGraph_dist_zero_val hn x hx0, cycleGraph_dist_zero_val hn y hy0] at h0
      rw [cycleGraph_dist_one_val hn x hx0, cycleGraph_dist_one_val hn y hy0] at h1
      have := Fin.val_ne_of_ne hxy
      have : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
      have : 1 ≤ y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
      have := x.isLt; have := y.isLt; omega

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has metric dimension `2`. -/
theorem metricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).metricDim = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine le_antisymm ?_ (two_le_metricDim_of_forall_two_le_degree
    fun v ↦ (cycleGraph_degree_three_le (v := v)).ge)
  exact (metricDim_le_of_isMetricGenerator (S := {(0 : Fin (m + 3)), 1})
    (by simpa using isMetricGenerator_cycleGraph_zero_one hn)).trans Finset.card_le_two

end PathsAndCycles

/-! ### 2. Branch Vertices, Terminal Leaves, Exterior Branch Vertices, and Terminal Branches -/

section TerminalLeavesAndBranches

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- With finite open neighborhood, `G.IsBranchVertex v ↔ 3 ≤ (G.neighborSet v).ncard`. -/
theorem isBranchVertex_iff_three_le_ncard_neighborSet {v : V} (hfin : (G.neighborSet v).Finite) :
    G.IsBranchVertex v ↔ 3 ≤ (G.neighborSet v).ncard := by
  classical
  have : Fintype (G.neighborSet v) := hfin.fintype
  rw [isBranchVertex_iff_three_le_degree, ← ncard_neighborSet]

/-- On any locally finite graph, no branch vertex exists iff every vertex has degree at most `2`. -/
theorem not_exists_isBranchVertex_iff_forall_degree_le_two [G.LocallyFinite] :
    (¬ ∃ v : V, G.IsBranchVertex v) ↔ ∀ v : V, G.degree v ≤ 2 := by
  push Not; exact forall_congr' fun v ↦ by rw [isBranchVertex_iff_three_le_degree]; omega

/-- A finite tree has no branch vertices iff it is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph [Fintype V] [G.LocallyFinite]
    (hT : G.IsTree) :
    (¬ ∃ v : V, G.IsBranchVertex v) ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  rw [not_exists_isBranchVertex_iff_forall_degree_le_two]
  refine ⟨hT.nonempty_iso_pathGraph_of_degree_le_two, fun ⟨e⟩ v ↦ by_contra fun hgt ↦ ?_⟩
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := isBranchVertex_iff.mp
    ((e.isBranchVertex_iff v).mp (isBranchVertex_iff_three_le_degree.mpr (by omega)))
  rw [pathGraph_adj] at h1 h2 h3
  have := Fin.val_ne_of_ne h12; have := Fin.val_ne_of_ne h13; have := Fin.val_ne_of_ne h23; omega

/-- Every nontrivial finite tree without branch vertices has metric dimension `1`. -/
theorem IsTree.metricDim_eq_one_of_not_exists_isBranchVertex [Finite V] [G.LocallyFinite]
    [Nontrivial V] (hT : G.IsTree) (hb : ¬ ∃ v : V, G.IsBranchVertex v) : G.metricDim = 1 :=
  hT.metricDim_eq_one_of_forall_degree_le_two
    (not_exists_isBranchVertex_iff_forall_degree_le_two.mp hb)

/-- `u` is a *terminal leaf* of a branch vertex `v` in `G` if `v` is a branch vertex, `u` is a leaf,
and `v` is strictly closer to `u` in `G.dist` than every other branch vertex of `G`. -/
def IsTerminalLeafOf (G : SimpleGraph V) (v u : V) : Prop :=
  G.IsBranchVertex v ∧ G.IsLeaf u ∧ ∀ w : V, G.IsBranchVertex w → w ≠ v → G.dist u v < G.dist u w

/-- Definitional expansion of `SimpleGraph.IsTerminalLeafOf`. -/
theorem isTerminalLeafOf_def (G : SimpleGraph V) (v u : V) :
    G.IsTerminalLeafOf v u ↔ G.IsBranchVertex v ∧ G.IsLeaf u ∧
      ∀ w : V, G.IsBranchVertex w → w ≠ v → G.dist u v < G.dist u w := Iff.rfl

@[simp, grind =] theorem isTerminalLeafOf_iff {v u : V} :
    G.IsTerminalLeafOf v u ↔ G.IsBranchVertex v ∧ G.IsLeaf u ∧
      ∀ w : V, G.IsBranchVertex w → w ≠ v → G.dist u v < G.dist u w := Iff.rfl

/-- Every vertex admitting a terminal leaf is a branch vertex. -/
theorem IsTerminalLeafOf.isBranchVertex {v u : V} (h : G.IsTerminalLeafOf v u) :
    G.IsBranchVertex v := h.1

/-- Every terminal leaf is a leaf of `G`. -/
theorem IsTerminalLeafOf.isLeaf {v u : V} (h : G.IsTerminalLeafOf v u) : G.IsLeaf u := h.2.1

/-- A terminal leaf of `v` is strictly closer to `v` than to any other branch vertex `w ≠ v`. -/
theorem IsTerminalLeafOf.dist_lt {v u w : V} (h : G.IsTerminalLeafOf v u) (hw : G.IsBranchVertex w)
    (hne : w ≠ v) : G.dist u v < G.dist u w := h.2.2 w hw hne

/-- A terminal leaf is distinct from its associated branch vertex. -/
theorem IsTerminalLeafOf.ne {v u : V} (h : G.IsTerminalLeafOf v u) : u ≠ v :=
  fun huv ↦ h.isBranchVertex.not_isLeaf (huv ▸ h.isLeaf)

/-- A leaf can be a terminal leaf of at most one branch vertex. -/
theorem IsTerminalLeafOf.eq_of_isTerminalLeafOf {v₁ v₂ u : V} (h₁ : G.IsTerminalLeafOf v₁ u)
    (h₂ : G.IsTerminalLeafOf v₂ u) : v₁ = v₂ :=
  by_contra fun hne ↦
    lt_asymm (h₁.dist_lt h₂.isBranchVertex (Ne.symm hne)) (h₂.dist_lt h₁.isBranchVertex hne)

/-- Graph isomorphisms preserve `IsTerminalLeafOf`. -/
theorem Iso.isTerminalLeafOf_iff (e : G ≃g H) {v u : V} :
    H.IsTerminalLeafOf (e v) (e u) ↔ G.IsTerminalLeafOf v u := by
  refine ⟨fun ⟨hv, hu, hlt⟩ ↦ ⟨(e.isBranchVertex_iff v).mpr hv, (e.isLeaf_iff u).mpr hu,
      fun w hw hne ↦ ?_⟩,
    fun ⟨hv, hu, hlt⟩ ↦ ⟨(e.isBranchVertex_iff v).mp hv, (e.isLeaf_iff u).mp hu,
      fun w hw hne ↦ ?_⟩⟩
  · have hd := hlt (e w) ((e.isBranchVertex_iff w).mp hw) (e.injective.ne hne)
    rwa [e.dist_eq, e.dist_eq] at hd
  · have hd := hlt (e.symm w) ((e.isBranchVertex_iff (e.symm w)).mpr (by simpa using hw))
      (fun h ↦ hne (by simpa using congrArg e h))
    rwa [← e.apply_symm_apply w, e.dist_eq, e.dist_eq]

/-- The set of terminal leaves associated to a vertex `v` in `G`. -/
def terminalLeafSet (G : SimpleGraph V) (v : V) : Set V := {u | G.IsTerminalLeafOf v u}

/-- Definitional expansion of `SimpleGraph.terminalLeafSet`. -/
theorem terminalLeafSet_def (G : SimpleGraph V) (v : V) :
    G.terminalLeafSet v = {u | G.IsTerminalLeafOf v u} := rfl

@[simp, grind =] theorem mem_terminalLeafSet_iff {v u : V} :
    u ∈ G.terminalLeafSet v ↔ G.IsTerminalLeafOf v u := Iff.rfl

/-- Every terminal leaf set is a subset of `G.leafSet`. -/
theorem terminalLeafSet_subset_leafSet (G : SimpleGraph V) (v : V) :
    G.terminalLeafSet v ⊆ G.leafSet := fun _ hu ↦ hu.isLeaf

/-- A non-branch vertex has empty terminal leaf set. -/
theorem terminalLeafSet_eq_empty_of_not_isBranchVertex {v : V} (hv : ¬ G.IsBranchVertex v) :
    G.terminalLeafSet v = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hu ↦ hv hu.isBranchVertex

/-- Distinct vertices have disjoint terminal leaf sets. -/
theorem disjoint_terminalLeafSet_of_ne {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (G.terminalLeafSet v₁) (G.terminalLeafSet v₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.eq_of_isTerminalLeafOf h₂)

/-- The family `G.terminalLeafSet` is pairwise disjoint over any subset of vertices. -/
theorem pairwiseDisjoint_terminalLeafSet (G : SimpleGraph V) (S : Set V) :
    S.PairwiseDisjoint G.terminalLeafSet := fun _ _ _ _ hne ↦ disjoint_terminalLeafSet_of_ne hne

/-- Graph isomorphisms map `terminalLeafSet v` onto `terminalLeafSet (e v)`. -/
theorem Iso.image_terminalLeafSet (e : G ≃g H) (v : V) :
    e '' G.terminalLeafSet v = H.terminalLeafSet (e v) := Set.ext fun w ↦
  ⟨by rintro ⟨u, hu, rfl⟩; exact e.isTerminalLeafOf_iff.mpr hu,
   fun hw ↦ ⟨e.symm w, e.isTerminalLeafOf_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩

/-- The *terminal degree* of `v` in `G`, defined as `(G.terminalLeafSet v).ncard`. -/
noncomputable def terminalDegree (G : SimpleGraph V) (v : V) : ℕ := (G.terminalLeafSet v).ncard

/-- Definitional expansion of `SimpleGraph.terminalDegree`. -/
theorem terminalDegree_def (G : SimpleGraph V) (v : V) :
    G.terminalDegree v = (G.terminalLeafSet v).ncard := rfl

/-- A non-branch vertex has terminal degree `0`. -/
theorem terminalDegree_eq_zero_of_not_isBranchVertex {v : V} (hv : ¬ G.IsBranchVertex v) :
    G.terminalDegree v = 0 := by
  rw [terminalDegree_def, terminalLeafSet_eq_empty_of_not_isBranchVertex hv, Set.ncard_empty]

/-- Graph isomorphisms preserve `terminalDegree`. -/
theorem Iso.terminalDegree_eq (e : G ≃g H) (v : V) :
    H.terminalDegree (e v) = G.terminalDegree v := by
  rw [terminalDegree_def, terminalDegree_def, ← e.image_terminalLeafSet v,
    Set.ncard_image_of_injective _ e.injective]

/-- `v` is an *exterior branch vertex* of `G` if `G.IsBranchVertex v ∧ 0 < G.terminalDegree v`. -/
def IsExteriorBranchVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.IsBranchVertex v ∧ 0 < G.terminalDegree v

/-- Definitional expansion of `SimpleGraph.IsExteriorBranchVertex`. -/
theorem isExteriorBranchVertex_def (G : SimpleGraph V) (v : V) :
    G.IsExteriorBranchVertex v ↔ G.IsBranchVertex v ∧ 0 < G.terminalDegree v := Iff.rfl

@[simp, grind =] theorem isExteriorBranchVertex_iff {v : V} :
    G.IsExteriorBranchVertex v ↔ G.IsBranchVertex v ∧ 0 < G.terminalDegree v := Iff.rfl

/-- Every exterior branch vertex is a branch vertex. -/
theorem IsExteriorBranchVertex.isBranchVertex {v : V} (h : G.IsExteriorBranchVertex v) :
    G.IsBranchVertex v := h.1

/-- Every exterior branch vertex has positive terminal degree. -/
theorem IsExteriorBranchVertex.terminalDegree_pos {v : V} (h : G.IsExteriorBranchVertex v) :
    0 < G.terminalDegree v := h.2

/-- On a finite type, `G.IsExteriorBranchVertex v ↔ (G.terminalLeafSet v).Nonempty`. -/
theorem isExteriorBranchVertex_iff_nonempty_terminalLeafSet [Finite V] {v : V} :
    G.IsExteriorBranchVertex v ↔ (G.terminalLeafSet v).Nonempty := by
  rw [isExteriorBranchVertex_iff, terminalDegree_def, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun h ↦ h.2, fun ⟨u, hu⟩ ↦ ⟨hu.isBranchVertex, u, hu⟩⟩

/-- Graph isomorphisms preserve `IsExteriorBranchVertex`. -/
theorem Iso.isExteriorBranchVertex_iff (e : G ≃g H) {v : V} :
    H.IsExteriorBranchVertex (e v) ↔ G.IsExteriorBranchVertex v := by
  rw [SimpleGraph.isExteriorBranchVertex_iff, SimpleGraph.isExteriorBranchVertex_iff,
    (e.isBranchVertex_iff v).symm, e.terminalDegree_eq v]

/-- The set of exterior branch vertices of `G`. -/
def exteriorBranchSet (G : SimpleGraph V) : Set V := {v | G.IsExteriorBranchVertex v}

/-- Definitional expansion of `SimpleGraph.exteriorBranchSet`. -/
theorem exteriorBranchSet_def (G : SimpleGraph V) :
    G.exteriorBranchSet = {v | G.IsExteriorBranchVertex v} := rfl

@[simp, grind =] theorem mem_exteriorBranchSet_iff {v : V} :
    v ∈ G.exteriorBranchSet ↔ G.IsExteriorBranchVertex v := Iff.rfl

/-- Every exterior branch vertex belongs to `G.branchVertexSet`. -/
theorem exteriorBranchSet_subset_branchVertexSet (G : SimpleGraph V) :
    G.exteriorBranchSet ⊆ G.branchVertexSet := fun _ hv ↦ hv.isBranchVertex

/-- Graph isomorphisms map `exteriorBranchSet` onto `exteriorBranchSet`. -/
theorem Iso.image_exteriorBranchSet (e : G ≃g H) :
    e '' G.exteriorBranchSet = H.exteriorBranchSet := Set.ext fun w ↦
  ⟨by rintro ⟨v, hv, rfl⟩; exact e.isExteriorBranchVertex_iff.mpr hv,
   fun hw ↦ ⟨e.symm w, e.isExteriorBranchVertex_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩

/-! #### Confluent branching and terminal branch structure in trees -/

private lemma IsTree.sector_subset_bridgeReachSet_of_isChild {T : SimpleGraph V} (hT : T.IsTree)
    {o c y : V} (hy : hT.IsChild o c y) : hT.sector o y ⊆ T.bridgeReachSet y c := by
  rw [hT.bridgeReachSet_eq_sector hy.adj]; intro w hw
  rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq] at hw ⊢
  have := dist_eq_one_iff_adj.mpr hy.adj
  have := (hT.isChild_iff_adj_and_dist_eq.mp hy).2
  have := hT.connected.dist_triangle (u := o) (v := c) (w := w)
  have := hT.connected.dist_triangle (u := c) (v := y) (w := w); omega

private lemma IsTree.confluent_branch_split {T : SimpleGraph V} (hT : T.IsTree) {o a b : V}
    (hco : hT.confluent o a b ≠ o) (hca : hT.confluent o a b ≠ a)
    (hcb : hT.confluent o a b ≠ b) :
    T.IsBranchVertex (hT.confluent o a b) ∧
      ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ T.Adj (hT.confluent o a b) y₁ ∧ T.Adj (hT.confluent o a b) y₂ ∧
        a ∈ T.bridgeReachSet y₁ (hT.confluent o a b) ∧
        b ∈ T.bridgeReachSet y₂ (hT.confluent o a b) := by
  obtain ⟨y₁, ⟨hy₁_ch, ha_sec⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := hT.confluent o a b) (v := a)).mp
      ⟨hT.confluent_isAncestor_left o a b, hca.symm⟩
  obtain ⟨y₂, ⟨hy₂_ch, hb_sec⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := hT.confluent o a b) (v := b)).mp
      ⟨hT.confluent_isAncestor_right o a b, hcb.symm⟩
  have hy_ne : y₁ ≠ y₂ := fun hEq ↦ by
    subst hEq
    have := hT.vertexLength_le_of_isAncestor (hT.isAncestor_confluent_iff.mpr ⟨ha_sec, hb_sec⟩)
    have := hy₁_ch.vertexLength_eq; omega
  let p := hT.treeParent o (hT.confluent o a b)
  have hp_ch : hT.IsChild o p (hT.confluent o a b) := hT.isChild_treeParent hco
  have hpy₁ : p ≠ y₁ := fun h ↦ by
    have h1 := hp_ch.vertexLength_eq; have h2 := hy₁_ch.vertexLength_eq; rw [h] at h1; omega
  have hpy₂ : p ≠ y₂ := fun h ↦ by
    have h1 := hp_ch.vertexLength_eq; have h2 := hy₂_ch.vertexLength_eq; rw [h] at h1; omega
  exact ⟨⟨p, y₁, y₂, hp_ch.adj.symm, hy₁_ch.adj, hy₂_ch.adj, hpy₁, hpy₂, hy_ne⟩,
    y₁, y₂, hy_ne, hy₁_ch.adj, hy₂_ch.adj,
    hT.sector_subset_bridgeReachSet_of_isChild hy₁_ch ha_sec,
    hT.sector_subset_bridgeReachSet_of_isChild hy₂_ch hb_sec⟩

private lemma IsTree.not_isLeaf_of_isAncestor_ne {T : SimpleGraph V} (hT : T.IsTree) {o u z : V}
    (huo : u ≠ o) (hanc : hT.IsAncestor o u z) (huz : u ≠ z) : ¬ T.IsLeaf u := by
  obtain ⟨y, ⟨hy_ch, -⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := z)).mp ⟨hanc, huz.symm⟩
  have hp_ch : hT.IsChild o (hT.treeParent o u) u := hT.isChild_treeParent huo
  have hne : hT.treeParent o u ≠ y := fun h ↦ by
    have h1 := hp_ch.vertexLength_eq; have h2 := hy_ch.vertexLength_eq; rw [h] at h1; omega
  exact IsNonLeaf.not_isLeaf ⟨hT.treeParent o u, hp_ch.adj.symm, y, hy_ch.adj, hne⟩

/-- In a finite tree with a branch vertex, every leaf has a unique closest branch vertex. -/
theorem IsTree.existsUnique_isTerminalLeafOf [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) {u : V} (hu : T.IsLeaf u) :
    ∃! v : V, T.IsTerminalLeafOf v u := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ := hb
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image T.branchVertexFinset (T.dist u)
    ⟨v₀, mem_branchVertexFinset.mpr hv₀⟩
  have hv : T.IsBranchVertex v := mem_branchVertexFinset.mp hv_mem
  have hvt : T.IsTerminalLeafOf v u := ⟨hv, hu, fun w hw hne_wv ↦ by
    have hle : T.dist u v ≤ T.dist u w := hv_min w (mem_branchVertexFinset.mpr hw)
    by_contra hnot_lt
    by_cases hcv : hT.confluent u v w = v
    · have hvw : hT.IsAncestor u v w := by
        have h := hT.confluent_isAncestor_right u v w; rwa [hcv] at h
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hvw hne_wv.symm
      rw [vertexLength_def, vertexLength_def] at hlt; omega
    · by_cases hcw : hT.confluent u v w = w
      · have hwv : hT.IsAncestor u w v := by
          have h := hT.confluent_isAncestor_left u v w; rwa [hcw] at h
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hwv hne_wv
        rw [vertexLength_def, vertexLength_def] at hlt; omega
      · have hcu : hT.confluent u v w ≠ u := fun hcu_eq ↦ by
          obtain ⟨y₁, ⟨hy₁_ch, hv_sec⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := u) (v := v)).mp
              ⟨hT.isAncestor_root u v, fun h ↦ hv.not_isLeaf (h ▸ hu)⟩
          obtain ⟨y₂, ⟨hy₂_ch, hw_sec⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := u) (v := w)).mp
              ⟨hT.isAncestor_root u w, fun h ↦ hw.not_isLeaf (h ▸ hu)⟩
          obtain rfl : y₁ = y₂ := hu.eq_of_adj hy₁_ch.adj hy₂_ch.adj
          have hy_anc := hT.isAncestor_confluent_iff.mpr ⟨hv_sec, hw_sec⟩
          rw [hcu_eq, hT.isAncestor_root_iff] at hy_anc; exact hy₁_ch.ne.symm hy_anc
        obtain ⟨hc_br, -⟩ := hT.confluent_branch_split hcu hcv hcw
        have hlt := hT.vertexLength_lt_of_isAncestor_ne (hT.confluent_isAncestor_left u v w) hcv
        rw [vertexLength_def, vertexLength_def] at hlt
        have := hv_min (hT.confluent u v w) (mem_branchVertexFinset.mpr hc_br); omega⟩
  exact ⟨v, hvt, fun w hw ↦ hw.eq_of_isTerminalLeafOf hvt⟩

/-- In a finite tree with a branch vertex, `T.leafSet` partitions over `T.exteriorBranchSet`. -/
theorem IsTree.leafSet_eq_biUnion_terminalLeafSet [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) :
    T.leafSet = ⋃ v ∈ T.exteriorBranchSet, T.terminalLeafSet v := by
  ext u
  simp only [mem_leafSet_iff, Set.mem_iUnion, mem_exteriorBranchSet_iff, mem_terminalLeafSet_iff]
  refine ⟨fun hu ↦ ?_, fun ⟨_, _, hu⟩ ↦ hu.isLeaf⟩
  obtain ⟨v, hv, -⟩ := hT.existsUnique_isTerminalLeafOf hb hu
  exact ⟨v, isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mpr ⟨u, hv⟩, hv⟩

/-- In a finite tree with a branch vertex, `T.leafSet.ncard` sums `T.terminalDegree` over
`T.exteriorBranchSet`. -/
theorem IsTree.ncard_leafSet_eq_sum_terminalDegree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) :
    T.leafSet.ncard = ∑ v ∈ (Set.toFinite T.exteriorBranchSet).toFinset, T.terminalDegree v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E : Finset V := (Set.toFinite T.exteriorBranchSet).toFinset
  have hbiUnion : (E.biUnion fun v ↦ (T.terminalLeafSet v).toFinset) = T.leafFinset := by
    ext u
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_toFinset, mem_leafFinset, E]
    refine ⟨fun ⟨_, _, hu⟩ ↦ hu.isLeaf, fun hu ↦ ?_⟩
    obtain ⟨v, hv, -⟩ := hT.existsUnique_isTerminalLeafOf hb hu
    exact ⟨v, isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mpr ⟨u, hv⟩, hv⟩
  rw [← card_leafFinset_eq_ncard_leafSet, ← hbiUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [terminalDegree_def, Set.ncard_eq_toFinset_card']
  · exact fun _ _ _ _ hne ↦ Set.disjoint_toFinset.mpr (disjoint_terminalLeafSet_of_ne hne)

/-- In a finite tree with a branch vertex, `T.exteriorBranchSet.ncard ≤ T.leafSet.ncard`. -/
theorem IsTree.ncard_exteriorBranchSet_le_ncard_leafSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    T.exteriorBranchSet.ncard ≤ T.leafSet.ncard := by
  rw [hT.ncard_leafSet_eq_sum_terminalDegree hb,
    Set.ncard_eq_toFinset_card T.exteriorBranchSet (Set.toFinite _)]
  calc (Set.toFinite T.exteriorBranchSet).toFinset.card
      = ∑ _v ∈ (Set.toFinite T.exteriorBranchSet).toFinset, 1 := by simp
    _ ≤ ∑ v ∈ (Set.toFinite T.exteriorBranchSet).toFinset, T.terminalDegree v :=
        Finset.sum_le_sum fun v hv ↦ ((Set.Finite.mem_toFinset _).mp hv).terminalDegree_pos

/-- Every terminal leaf `u` of `v` in a tree `T` belongs to `T.bridgeReachSet y v` for a unique
neighbor `y` of `v`. -/
theorem IsTree.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} (h : T.IsTerminalLeafOf v u) :
    ∃! y : V, T.Adj v y ∧ u ∈ T.bridgeReachSet y v := by
  have huv : u ∈ ({v}ᶜ : Set V) := h.ne
  rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at huv
  obtain ⟨y, hyv, hu⟩ := huv
  refine ⟨y, ⟨hyv, hu⟩, fun y' ⟨hy'v, hu'⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp
    (hT.pairwise_disjoint_bridgeReachSet_neighborSet v (i := ⟨y', hy'v⟩) (j := ⟨y, hyv⟩)
      (fun heq ↦ hne (congrArg Subtype.val heq))) hu' hu⟩

/-- A terminal branch `T.bridgeReachSet y v` (`u ∈ T.terminalLeafSet v`) contains no branch
vertices of `T`. -/
theorem IsTree.not_isBranchVertex_of_mem_terminal_bridgeReachSet {T : SimpleGraph V}
    (hT : T.IsTree) {v u y z : V} (h : T.IsTerminalLeafOf v u) (hyv : T.Adj v y)
    (hu : u ∈ T.bridgeReachSet y v) (hz : z ∈ T.bridgeReachSet y v) : ¬ T.IsBranchVertex z := by
  intro hzb
  have hu_sec : hT.IsAncestor v y u := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hyv ▸ hu)
  have hz_sec : hT.IsAncestor v y z := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hyv ▸ hz)
  have hyc : hT.IsAncestor v y (hT.confluent v u z) :=
    hT.isAncestor_confluent_iff.mpr ⟨hu_sec, hz_sec⟩
  have hcv : hT.confluent v u z ≠ v := fun hEq ↦ by
    rw [hEq, hT.isAncestor_root_iff] at hyc; exact hyv.ne.symm hyc
  have hzu : z ≠ u := fun hEq ↦ hzb.not_isLeaf (hEq ▸ h.isLeaf)
  by_cases hcz : hT.confluent v u z = z
  · have hzu_anc : hT.IsAncestor v z u := by
      have h' := hT.confluent_isAncestor_left v u z; rwa [hcz] at h'
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hzu_anc
    have hzv : z ≠ v := fun hEq ↦ (hT.isBridge_of_adj hyv).notMem_bridgeReachSet_swap (hEq ▸ hz)
    have := hT.connected.pos_dist_of_ne hzv.symm; have := h.dist_lt hzb hzv
    rw [T.dist_comm (u := v) (v := u), T.dist_comm (u := z) (v := u)] at hadd; omega
  · by_cases hcu : hT.confluent v u z = u
    · have huz_anc : hT.IsAncestor v u z := by
        have h' := hT.confluent_isAncestor_right v u z; rwa [hcu] at h'
      exact hT.not_isLeaf_of_isAncestor_ne h.ne huz_anc hzu.symm h.isLeaf
    · obtain ⟨hc_br, -⟩ := hT.confluent_branch_split hcv hcu hcz
      have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.confluent_isAncestor_left v u z)
      have := hT.connected.pos_dist_of_ne hcv.symm; have := h.dist_lt hc_br hcv
      rw [T.dist_comm (u := v) (v := u), T.dist_comm (u := hT.confluent v u z) (v := u)] at hadd
      omega

/-- In a terminal branch `T.bridgeReachSet y v` containing `u ∈ T.terminalLeafSet v`, `u` is the
unique leaf of `T`. -/
theorem IsTree.isLeaf_iff_eq_of_mem_terminal_bridgeReachSet {T : SimpleGraph V} (hT : T.IsTree)
    {v u y w : V} (h : T.IsTerminalLeafOf v u) (hyv : T.Adj v y)
    (hu : u ∈ T.bridgeReachSet y v) (hw : w ∈ T.bridgeReachSet y v) : T.IsLeaf w ↔ w = u := by
  refine ⟨fun hwl ↦ by_contra fun hne ↦ ?_, fun hEq ↦ hEq ▸ h.isLeaf⟩
  have hu_sec : hT.IsAncestor v y u := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hyv ▸ hu)
  have hw_sec : hT.IsAncestor v y w := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hyv ▸ hw)
  have hyc : hT.IsAncestor v y (hT.confluent v u w) :=
    hT.isAncestor_confluent_iff.mpr ⟨hu_sec, hw_sec⟩
  have hcv : hT.confluent v u w ≠ v := fun hEq ↦ by
    rw [hEq, hT.isAncestor_root_iff] at hyc; exact hyv.ne.symm hyc
  have hc_mem : hT.confluent v u w ∈ T.bridgeReachSet y v :=
    hT.bridgeReachSet_eq_sector hyv ▸ hyc
  by_cases hcu : hT.confluent v u w = u
  · have huw_anc : hT.IsAncestor v u w := by
      have h' := hT.confluent_isAncestor_right v u w; rwa [hcu] at h'
    exact hT.not_isLeaf_of_isAncestor_ne h.ne huw_anc (Ne.symm hne) h.isLeaf
  · by_cases hcw : hT.confluent v u w = w
    · have hwu_anc : hT.IsAncestor v w u := by
        have h' := hT.confluent_isAncestor_left v u w; rwa [hcw] at h'
      have hwv : w ≠ v := fun hEq ↦ (hT.isBridge_of_adj hyv).notMem_bridgeReachSet_swap (hEq ▸ hw)
      exact hT.not_isLeaf_of_isAncestor_ne hwv hwu_anc hne hwl
    · obtain ⟨hc_br, -⟩ := hT.confluent_branch_split hcv hcu hcw
      exact hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet h hyv hu hc_mem hc_br

/-- Terminal bridge branches associated to distinct `(branch vertex, terminal leaf)` pairs are
disjoint. -/
theorem IsTree.disjoint_terminal_bridgeReachSet_of_ne {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ u₁ y₁ v₂ u₂ y₂ : V} (h₁ : T.IsTerminalLeafOf v₁ u₁) (h₂ : T.IsTerminalLeafOf v₂ u₂)
    (hy₁ : T.Adj v₁ y₁) (hu₁ : u₁ ∈ T.bridgeReachSet y₁ v₁)
    (hy₂ : T.Adj v₂ y₂) (hu₂ : u₂ ∈ T.bridgeReachSet y₂ v₂) (hne : (v₁, u₁) ≠ (v₂, u₂)) :
    Disjoint (T.bridgeReachSet y₁ v₁) (T.bridgeReachSet y₂ v₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  by_cases hv : v₁ = v₂
  · subst hv
    have hu_ne : u₁ ≠ u₂ := fun hu ↦ hne (Prod.ext rfl hu)
    by_cases hy : y₁ = y₂
    · subst hy
      exact hu_ne ((hT.isLeaf_iff_eq_of_mem_terminal_bridgeReachSet h₂ hy₁ hu₂ hu₁).mp h₁.isLeaf)
    · exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v₁
        (i := ⟨y₁, hy₁⟩) (j := ⟨y₂, hy₂⟩) (fun heq ↦ hy (congrArg Subtype.val heq))) hx₁ hx₂
  · have hv₂_not : v₂ ∉ T.bridgeReachSet y₁ v₁ := fun hv₂_mem ↦
      hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet h₁ hy₁ hu₁ hv₂_mem h₂.isBranchVertex
    have hbr₁ : T.IsBridge s(v₁, y₁) := hT.isBridge_of_adj hy₁
    have hv₂_swap : v₂ ∈ T.bridgeReachSet v₁ y₁ :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hy₁.symm) v₂).mpr hv₂_not
    have hd_v₂x := hbr₁.dist_eq_add_one_add_of_adj hy₁ hv₂_swap hx₁
    have hv₁_x : T.dist v₁ x = 1 + T.dist y₁ x := by
      simpa using hbr₁.dist_eq_add_one_add_of_adj hy₁ (T.self_mem_bridgeReachSet v₁ y₁) hx₁
    have hv₁_anc : hT.IsAncestor v₂ v₁ x := hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have hx₂_anc : hT.IsAncestor v₂ y₂ x :=
      hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hy₂ ▸ hx₂)
    have := hT.connected.pos_dist_of_ne (Ne.symm hv)
    have hy₂_v₁ : hT.IsAncestor v₂ y₂ v₁ := hT.isAncestor_of_isAncestor_of_dist_le hx₂_anc hv₁_anc
      (by rw [dist_eq_one_iff_adj.mpr hy₂]; omega)
    exact hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet h₂ hy₂ hu₂
      (hT.bridgeReachSet_eq_sector hy₂ ▸ hy₂_v₁) h₁.isBranchVertex

/-- If `u₁ ≠ u₂` are terminal leaves of `v` with neighbor steps `y₁, y₂`, then `y₁ ≠ y₂`, and every
`s ∉ T.bridgeReachSet y₁ v ∪ T.bridgeReachSet y₂ v` has distance `T.dist s v + 1` to both. -/
theorem IsTree.exists_dist_eq_of_disjoint_terminal_branch {T : SimpleGraph V} (hT : T.IsTree)
    {v u₁ u₂ y₁ y₂ : V} (h₁ : T.IsTerminalLeafOf v u₁) (h₂ : T.IsTerminalLeafOf v u₂)
    (hu_ne : u₁ ≠ u₂) (hy₁ : T.Adj v y₁) (hu₁ : u₁ ∈ T.bridgeReachSet y₁ v)
    (hy₂ : T.Adj v y₂) (hu₂ : u₂ ∈ T.bridgeReachSet y₂ v) :
    y₁ ≠ y₂ ∧ ∀ s : V, s ∉ T.bridgeReachSet y₁ v ∪ T.bridgeReachSet y₂ v →
      T.dist s y₁ = T.dist s v + 1 ∧ T.dist s y₂ = T.dist s v + 1 := by
  refine ⟨fun hy ↦ hu_ne ((hT.isLeaf_iff_eq_of_mem_terminal_bridgeReachSet h₂ hy₂ hu₂
      (hy ▸ hu₁)).mp h₁.isLeaf), fun s hs ↦ ?_⟩
  rw [Set.mem_union, not_or] at hs
  have hs₁ := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj hy₁.symm) s).mpr hs.1
  have hs₂ := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj hy₂.symm) s).mpr hs.2
  refine ⟨?_, ?_⟩
  · simpa using (hT.isBridge_of_adj hy₁).dist_eq_add_one_add_of_adj hy₁ hs₁
      (T.self_mem_bridgeReachSet y₁ v)
  · simpa using (hT.isBridge_of_adj hy₂).dist_eq_add_one_add_of_adj hy₂ hs₂
      (T.self_mem_bridgeReachSet y₂ v)

end TerminalLeavesAndBranches

/-! ### 3. Exterior Branch Dichotomy and Harary--Melter / Slater Formula -/

section HararyMelterSlater

variable {V : Type*}

private lemma exists_two_ne_of_three {a₁ a₂ a₃ p : V} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h23 : a₂ ≠ a₃) : ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ z₁ ≠ p ∧ z₂ ≠ p ∧
      (z₁ = a₁ ∨ z₁ = a₂ ∨ z₁ = a₃) ∧ (z₂ = a₁ ∨ z₂ = a₂ ∨ z₂ = a₃) := by
  by_cases h1 : a₁ = p
  · subst h1; exact ⟨a₂, a₃, h23, h12.symm, h13.symm, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · by_cases h2 : a₂ = p
    · subst h2; exact ⟨a₁, a₃, h13, h1, h23.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨a₁, a₂, h12, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl)⟩

private lemma exists_ne_ne_of_three {a₁ a₂ a₃ y₁ y₂ : V} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h23 : a₂ ≠ a₃) : ∃ y₃ : V, y₃ ≠ y₁ ∧ y₃ ≠ y₂ ∧ (y₃ = a₁ ∨ y₃ = a₂ ∨ y₃ = a₃) := by
  by_cases h1 : a₁ ≠ y₁ ∧ a₁ ≠ y₂
  · exact ⟨a₁, h1.1, h1.2, Or.inl rfl⟩
  · by_cases h2 : a₂ ≠ y₁ ∧ a₂ ≠ y₂
    · exact ⟨a₂, h2.1, h2.2, Or.inr (Or.inl rfl)⟩
    · refine ⟨a₃, fun h31 ↦ ?_, fun h32 ↦ ?_, Or.inr (Or.inr rfl)⟩
      · by_cases ha1 : a₁ = y₁
        · exact h13 (ha1.trans h31.symm)
        · have ha12 : a₁ = y₂ := not_not.mp (not_and.mp h1 ha1)
          by_cases ha2 : a₂ = y₁
          · exact h23 (ha2.trans h31.symm)
          · exact h12 (ha12.trans (not_not.mp (not_and.mp h2 ha2)).symm)
      · by_cases ha1 : a₁ = y₂
        · exact h13 (ha1.trans h32.symm)
        · have ha11 : a₁ = y₁ := by_contra fun hne ↦ h1 ⟨hne, ha1⟩
          by_cases ha2 : a₂ = y₂
          · exact h23 (ha2.trans h32.symm)
          · exact h12 (ha11.trans (by_contra fun hne ↦ h2 ⟨hne, ha2⟩).symm)

private lemma IsTree.exists_isLeaf_mem_bridgeReachSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) : ∃ u ∈ T.bridgeReachSet y x, T.IsLeaf u := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨u, huB, hu_max⟩ := Finset.exists_max_image (T.bridgeReachSet y x).toFinset (T.dist x)
    ⟨y, Set.mem_toFinset.mpr (T.self_mem_bridgeReachSet y x)⟩
  have hu : u ∈ T.bridgeReachSet y x := Set.mem_toFinset.mp huB
  have hu_sec : hT.IsAncestor x y u := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hxy ▸ hu)
  have hux : u ≠ x := fun hEq ↦ (hT.isBridge_of_adj hxy).notMem_bridgeReachSet_swap (hEq ▸ hu)
  have hp : hT.IsChild x (hT.treeParent x u) u := hT.isChild_treeParent hux
  refine ⟨u, hu, hT.treeParent x u, hp.adj.symm, fun w hwu ↦ ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hwu with hch | hch
  · have hw_mem : w ∈ T.bridgeReachSet y x :=
      hT.bridgeReachSet_eq_sector hxy ▸ hT.isAncestor_trans hu_sec hch.isAncestor
    have := hu_max w (Set.mem_toFinset.mpr hw_mem)
    have := (hT.isChild_iff_adj_and_dist_eq.mp hch).2; omega
  · exact hch.unique_parent hp

private lemma IsTree.isTerminalLeafOf_of_no_branch {T : SimpleGraph V} (hT : T.IsTree)
    {b z u : V} (hb : T.IsBranchVertex b) (hbz : T.Adj b z)
    (hno : ∀ w ∈ T.bridgeReachSet z b, ¬ T.IsBranchVertex w)
    (hu_mem : u ∈ T.bridgeReachSet z b) (hu : T.IsLeaf u) : T.IsTerminalLeafOf b u := by
  refine ⟨hb, hu, fun w hwb hne ↦ ?_⟩
  have hbr : T.IsBridge s(z, b) := hT.isBridge_of_adj hbz.symm
  have hw_swap := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr w).mpr
    fun hw ↦ hno w hw hwb
  have := hbr.dist_eq_add_one_add_of_adj hbz.symm hu_mem hw_swap
  have hd_ub := hbr.dist_eq_add_one_add_of_adj hbz.symm hu_mem (T.self_mem_bridgeReachSet b z)
  have := hT.connected.pos_dist_of_ne hne.symm; rw [dist_self, add_zero] at hd_ub; omega

private lemma IsTree.bridgeReachSet_eq_sector_of_isChild {T : SimpleGraph V} (hT : T.IsTree)
    {o b z : V} (hz : hT.IsChild o b z) : T.bridgeReachSet z b = hT.sector o z := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (hT.sector_subset_bridgeReachSet_of_isChild hz)
  have ho_not : o ∉ T.bridgeReachSet z b := fun ho ↦ by
    have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp
      (hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hz.adj ▸ ho))
    have := (hT.isChild_iff_adj_and_dist_eq.mp hz).2
    rw [dist_eq_one_iff_adj.mpr hz.adj, T.dist_comm (u := z) (v := o),
      T.dist_comm (u := b) (v := o)] at hd1; omega
  have ho_swap := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj hz.adj.symm) o).mpr ho_not
  have := (hT.isBridge_of_adj hz.adj).dist_eq_add_one_add_of_adj hz.adj ho_swap hw
  have := (hT.isChild_iff_adj_and_dist_eq.mp hz).2
  exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

private lemma IsTree.farthest_branch_two_terminalLeaves [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x₀ b : V} (hb : T.IsBranchVertex b) (hbx : b ≠ x₀)
    (hmax : ∀ w : V, T.IsBranchVertex w → hT.IsAncestor x₀ b w → T.dist x₀ w ≤ T.dist x₀ b) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ∈ T.terminalLeafSet b ∧ u₂ ∈ T.terminalLeafSet b ∧
      hT.IsAncestor x₀ b u₁ ∧ hT.IsAncestor x₀ b u₂ := by
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hb
  have hp : hT.IsChild x₀ (hT.treeParent x₀ b) b := hT.isChild_treeParent hbx
  obtain ⟨z₁, z₂, hz_ne, hz₁p, hz₂p, hz₁_mem, hz₂_mem⟩ :=
    exists_two_ne_of_three (p := hT.treeParent x₀ b) h12 h13 h23
  have hz₁_adj : T.Adj b z₁ := by rcases hz₁_mem with rfl | rfl | rfl <;> assumption
  have hz₂_adj : T.Adj b z₂ := by rcases hz₂_mem with rfl | rfl | rfl <;> assumption
  have mk_child : ∀ (z : V), T.Adj b z → z ≠ hT.treeParent x₀ b → hT.IsChild x₀ b z :=
    fun z hz hzp ↦ ((hT.adj_iff_isChild_or_isChild (o := x₀)).mp hz).resolve_right
      fun hch ↦ hzp (hch.unique_parent hp)
  have hz₁_ch := mk_child z₁ hz₁_adj hz₁p; have hz₂_ch := mk_child z₂ hz₂_adj hz₂p
  have no_br : ∀ (z : V), hT.IsChild x₀ b z → ∀ w ∈ T.bridgeReachSet z b, ¬ T.IsBranchVertex w :=
    fun z hz w hw hwb ↦ by
      have hw_sec := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector_of_isChild hz ▸ hw)
      have := hmax w hwb (hT.isAncestor_trans hz.isAncestor hw_sec)
      have := (hT.isChild_iff_adj_and_dist_eq.mp hz).2
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hw_sec; omega
  obtain ⟨u₁, hu₁_mem, hu₁_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet hz₁_adj
  obtain ⟨u₂, hu₂_mem, hu₂_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet hz₂_adj
  have hu_ne : u₁ ≠ u₂ := fun hEq ↦ Set.disjoint_left.mp
    (hT.pairwise_disjoint_bridgeReachSet_neighborSet b (i := ⟨z₁, hz₁_adj⟩) (j := ⟨z₂, hz₂_adj⟩)
      (fun h ↦ hz_ne (congrArg Subtype.val h))) hu₁_mem (hEq ▸ hu₂_mem)
  exact ⟨u₁, u₂, hu_ne,
    hT.isTerminalLeafOf_of_no_branch hb hz₁_adj (no_br z₁ hz₁_ch) hu₁_mem hu₁_l,
    hT.isTerminalLeafOf_of_no_branch hb hz₂_adj (no_br z₂ hz₂_ch) hu₂_mem hu₂_l,
    hT.isAncestor_trans hz₁_ch.isAncestor
      (hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector_of_isChild hz₁_ch ▸ hu₁_mem)),
    hT.isAncestor_trans hz₂_ch.isAncestor
      (hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector_of_isChild hz₂_ch ▸ hu₂_mem))⟩

/-- **Exterior Branch Vertex Dichotomy**: in any finite tree `T` with a branch vertex, either `T`
has at least two distinct exterior branch vertices each of terminal degree `≥ 2`, or `T` has a
unique branch vertex which is exterior of terminal degree `≥ 3`. -/
theorem IsTree.exists_two_exteriorBranch_ge_two_or_unique_branch [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    (∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ T.IsExteriorBranchVertex v₁ ∧ 2 ≤ T.terminalDegree v₁ ∧
      T.IsExteriorBranchVertex v₂ ∧ 2 ≤ T.terminalDegree v₂) ∨
    (∃ v : V, (∀ w : V, T.IsBranchVertex w ↔ w = v) ∧
      T.IsExteriorBranchVertex v ∧ 3 ≤ T.terminalDegree v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases T.branchVertexSet.subsingleton_or_nontrivial with hsub | hnt
  · obtain ⟨v, hv⟩ := hb
    have huniq : ∀ w : V, T.IsBranchVertex w ↔ w = v :=
      fun w ↦ ⟨fun hw ↦ hsub hw hv, fun h ↦ h ▸ hv⟩
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hv
    obtain ⟨u₁, hu₁_m, hu₁_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet ha₁
    obtain ⟨u₂, hu₂_m, hu₂_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet ha₂
    obtain ⟨u₃, hu₃_m, hu₃_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet ha₃
    have ne_nb : ∀ (y y' u u' : V), T.Adj v y → T.Adj v y' → y ≠ y' →
        u ∈ T.bridgeReachSet y v → u' ∈ T.bridgeReachSet y' v → u ≠ u' :=
      fun y y' _ _ hy hy' hne hu hu' hEq ↦ Set.disjoint_left.mp
        (hT.pairwise_disjoint_bridgeReachSet_neighborSet v (i := ⟨y, hy⟩) (j := ⟨y', hy'⟩)
          (fun h ↦ hne (congrArg Subtype.val h))) hu (hEq ▸ hu')
    have hu12 := ne_nb a₁ a₂ u₁ u₂ ha₁ ha₂ h12 hu₁_m hu₂_m
    have hu13 := ne_nb a₁ a₃ u₁ u₃ ha₁ ha₃ h13 hu₁_m hu₃_m
    have hu23 := ne_nb a₂ a₃ u₂ u₃ ha₂ ha₃ h23 hu₂_m hu₃_m
    have hsub3 : ({u₁, u₂, u₃} : Set V) ⊆ T.terminalLeafSet v := by
      rintro x (rfl | rfl | rfl) <;>
        refine ⟨hv, ?_, fun w hw hne ↦ (hne ((huniq w).mp hw)).elim⟩ <;> assumption
    have hle := Set.ncard_le_ncard hsub3 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hu12, hu13]), Set.ncard_pair hu23,
      ← terminalDegree_def] at hle
    exact Or.inr ⟨v, huniq, ⟨hv, by omega⟩, hle⟩
  · obtain ⟨a, ha⟩ := hb; obtain ⟨a', ha', haa'⟩ := hnt.exists_ne a
    have hB_ne : T.branchVertexFinset.Nonempty := ⟨a, mem_branchVertexFinset.mpr ha⟩
    obtain ⟨v₁, hv₁_m, hv₁_max⟩ := Finset.exists_max_image T.branchVertexFinset (T.dist a) hB_ne
    have hv₁ : T.IsBranchVertex v₁ := mem_branchVertexFinset.mp hv₁_m
    have hv₁a : v₁ ≠ a := fun hEq ↦ by
      have := hT.connected.pos_dist_of_ne haa'.symm
      have hle := hv₁_max a' (mem_branchVertexFinset.mpr ha'); rw [hEq, dist_self] at hle; omega
    obtain ⟨v₂, hv₂_m, hv₂_max⟩ := Finset.exists_max_image T.branchVertexFinset (T.dist v₁) hB_ne
    have hv₂ : T.IsBranchVertex v₂ := mem_branchVertexFinset.mp hv₂_m
    have hv₂v₁ : v₂ ≠ v₁ := fun hEq ↦ by
      have := hT.connected.pos_dist_of_ne hv₁a
      have hle := hv₂_max a (mem_branchVertexFinset.mpr ha); rw [hEq, dist_self] at hle; omega
    obtain ⟨p₁, q₁, hpq₁, hp₁, hq₁, -, -⟩ := hT.farthest_branch_two_terminalLeaves hv₁ hv₁a
      (fun w hw _ ↦ hv₁_max w (mem_branchVertexFinset.mpr hw))
    obtain ⟨p₂, q₂, hpq₂, hp₂, hq₂, -, -⟩ := hT.farthest_branch_two_terminalLeaves hv₂ hv₂v₁
      (fun w hw _ ↦ hv₂_max w (mem_branchVertexFinset.mpr hw))
    have hdeg₁ : 2 ≤ T.terminalDegree v₁ := by
      have hle := Set.ncard_le_ncard (Set.pair_subset hp₁ hq₁) (Set.toFinite _)
      rwa [Set.ncard_pair hpq₁, ← terminalDegree_def] at hle
    have hdeg₂ : 2 ≤ T.terminalDegree v₂ := by
      have hle := Set.ncard_le_ncard (Set.pair_subset hp₂ hq₂) (Set.toFinite _)
      rwa [Set.ncard_pair hpq₂, ← terminalDegree_def] at hle
    exact Or.inl ⟨v₁, v₂, hv₂v₁.symm, ⟨hv₁, by omega⟩, hdeg₁, ⟨hv₂, by omega⟩, hdeg₂⟩

private lemma IsTree.sum_terminalDegree_sub_one_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) :
    ∑ v ∈ (Set.toFinite T.exteriorBranchSet).toFinset, (T.terminalDegree v - 1) =
      T.leafSet.ncard - T.exteriorBranchSet.ncard := by
  classical
  let E := (Set.toFinite T.exteriorBranchSet).toFinset
  have h1 : ∑ v ∈ E, (T.terminalDegree v - 1) + E.card = ∑ v ∈ E, T.terminalDegree v := by
    rw [show E.card = ∑ _v ∈ E, 1 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have := ((Set.Finite.mem_toFinset _).mp hv).terminalDegree_pos; omega
  have hleaf := hT.ncard_leafSet_eq_sum_terminalDegree hb
  have hext := Set.ncard_eq_toFinset_card T.exteriorBranchSet (Set.toFinite _)
  change ∑ v ∈ E, (T.terminalDegree v - 1) = T.leafSet.ncard - T.exteriorBranchSet.ncard
  change T.leafSet.ncard = ∑ v ∈ E, T.terminalDegree v at hleaf
  change T.exteriorBranchSet.ncard = E.card at hext
  omega

private noncomputable def IsTree.terminalStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : V :=
  Classical.choose (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)

private lemma IsTree.terminalStep_adj {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : T.Adj v (hT.terminalStep h) :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.1

private lemma IsTree.mem_bridgeReachSet_terminalStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : u ∈ T.bridgeReachSet (hT.terminalStep h) v :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.2

private lemma IsTree.ncard_leafSet_sub_exteriorBranchSet_le_metricDim [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    T.leafSet.ncard - T.exteriorBranchSet.ncard ≤ T.metricDim := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hcard, hS⟩ := T.exists_finset_card_eq_metricDim; rw [← hcard]
  let B : (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.val) → Finset V :=
    fun q ↦ S ∩ (T.bridgeReachSet (hT.terminalStep q.2.property) q.1.val).toFinset
  let U : Finset (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.val) := Finset.univ
  have hdisj : (U : Set (Σ v : T.exteriorBranchSet, T.terminalLeafSet v.val)).PairwiseDisjoint B :=
    fun q₁ _ q₂ _ hne ↦ by
      have hpair : (q₁.1.val, q₁.2.val) ≠ (q₂.1.val, q₂.2.val) := fun hEq ↦ hne <| by
        rcases q₁ with ⟨⟨v₁, hv₁⟩, ⟨u₁, hu₁⟩⟩; rcases q₂ with ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq; rfl
      have hd := hT.disjoint_terminal_bridgeReachSet_of_ne q₁.2.property q₂.2.property
        (hT.terminalStep_adj q₁.2.property) (hT.mem_bridgeReachSet_terminalStep q₁.2.property)
        (hT.terminalStep_adj q₂.2.property) (hT.mem_bridgeReachSet_terminalStep q₂.2.property) hpair
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp hd
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hx₁).2)
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hx₂).2)
  have htot : ∑ v : T.exteriorBranchSet, ∑ u : T.terminalLeafSet v.val, (B ⟨v, u⟩).card ≤
      S.card := by
    rw [← (Fintype.sum_sigma (f := fun q ↦ (B q).card))]
    change ∑ q ∈ U, (B q).card ≤ S.card; rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨_, -, hxq⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxq).1
  have per_v : ∀ v : T.exteriorBranchSet,
      T.terminalDegree v.val - 1 ≤ ∑ u : T.terminalLeafSet v.val, (B ⟨v, u⟩).card := fun v ↦ by
    have hcard_L : Fintype.card (T.terminalLeafSet v.val) = T.terminalDegree v.val := by
      rw [terminalDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hcard_L]
    by_cases hall : ∀ u : T.terminalLeafSet v.val, 1 ≤ (B ⟨v, u⟩).card
    · calc Fintype.card (T.terminalLeafSet v.val) - 1
          ≤ Fintype.card (T.terminalLeafSet v.val) := Nat.sub_le _ _
        _ = ∑ _u : T.terminalLeafSet v.val, 1 := by simp
        _ ≤ ∑ u : T.terminalLeafSet v.val, (B ⟨v, u⟩).card := Finset.sum_le_sum fun u _ ↦ hall u
    · push Not at hall; obtain ⟨u₀, hu₀_zero⟩ := hall
      have hother : ∀ u ∈ (Finset.univ : Finset (T.terminalLeafSet v.val)).erase u₀,
          1 ≤ (B ⟨v, u⟩).card := fun u hu ↦ by
        have hne_u : u.val ≠ u₀.val := fun h ↦ (Finset.ne_of_mem_erase hu) (Subtype.ext h)
        by_contra hlt
        have he0 : B ⟨v, u₀⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
        have he1 : B ⟨v, u⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨hy_ne, hdist⟩ :=
            hT.exists_dist_eq_of_disjoint_terminal_branch u₀.property u.property hne_u.symm
          (hT.terminalStep_adj u₀.property) (hT.mem_bridgeReachSet_terminalStep u₀.property)
          (hT.terminalStep_adj u.property) (hT.mem_bridgeReachSet_terminalStep u.property)
        obtain ⟨s, hsS, hdiff⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hS hy_ne
        have hs_out : s ∉ T.bridgeReachSet (hT.terminalStep u₀.property) v.val ∪
            T.bridgeReachSet (hT.terminalStep u.property) v.val := by
          rintro (hm | hm)
          · have : s ∈ B ⟨v, u₀⟩ := Finset.mem_inter.mpr ⟨hsS, Set.mem_toFinset.mpr hm⟩
            simp [he0] at this
          · have : s ∈ B ⟨v, u⟩ := Finset.mem_inter.mpr ⟨hsS, Set.mem_toFinset.mpr hm⟩
            simp [he1] at this
        obtain ⟨hd1, hd2⟩ := hdist s hs_out; exact hdiff (hd1.trans hd2.symm)
      calc Fintype.card (T.terminalLeafSet v.val) - 1
          = (Finset.univ.erase u₀).card := (Finset.card_erase_of_mem (Finset.mem_univ u₀)).symm
        _ = ∑ _u ∈ Finset.univ.erase u₀, 1 := by simp
        _ ≤ ∑ u ∈ Finset.univ.erase u₀, (B ⟨v, u⟩).card := Finset.sum_le_sum hother
        _ ≤ ∑ u : T.terminalLeafSet v.val, (B ⟨v, u⟩).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset u₀ Finset.univ)
  have hbij : ∑ v : T.exteriorBranchSet, (T.terminalDegree v.val - 1) =
      ∑ v ∈ (Set.toFinite T.exteriorBranchSet).toFinset, (T.terminalDegree v - 1) :=
    Finset.sum_bij (fun v _ ↦ v.val) (fun v _ ↦ (Set.Finite.mem_toFinset _).mpr v.property)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Set.Finite.mem_toFinset _).mp hv⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  exact (hbij.trans (hT.sum_terminalDegree_sub_one_eq hb)) ▸
    (Finset.sum_le_sum fun v _ ↦ per_v v).trans htot

private noncomputable def exteriorDrop [Finite V] (T : SimpleGraph V)
    (v : T.exteriorBranchSet) : V :=
  Classical.choose (isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mp v.property)

private lemma exteriorDrop_mem [Finite V] (T : SimpleGraph V) (v : T.exteriorBranchSet) :
    exteriorDrop T v ∈ T.terminalLeafSet v.val :=
  Classical.choose_spec (isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mp v.property)

private lemma exteriorDrop_injective [Finite V] (T : SimpleGraph V) :
    Function.Injective (exteriorDrop T) := fun v₁ v₂ hEq ↦ Subtype.ext <| by_contra fun hne ↦
  Set.disjoint_left.mp (disjoint_terminalLeafSet_of_ne hne) (exteriorDrop_mem T v₁)
    (hEq ▸ exteriorDrop_mem T v₂)

private noncomputable def treeResolvingSet [Finite V] (T : SimpleGraph V) : Set V :=
  T.leafSet \ Set.range (exteriorDrop T)

private lemma IsTree.branch_miss_treeResolvingSet [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v y : V} (hv : T.IsBranchVertex v) (hvy : T.Adj v y)
    (hdisj : Disjoint (T.bridgeReachSet y v) (treeResolvingSet T)) :
    ∃ hv_ext : v ∈ T.exteriorBranchSet, exteriorDrop T ⟨v, hv_ext⟩ ∈ T.bridgeReachSet y v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have drop_uniq : ∀ {b u : V}, u ∈ Set.range (exteriorDrop T) → u ∈ T.terminalLeafSet b →
      ∃ hb_e : b ∈ T.exteriorBranchSet, u = exteriorDrop T ⟨b, hb_e⟩ := by
    rintro b u ⟨w, rfl⟩ hut; have hwb := (exteriorDrop_mem T w).eq_of_isTerminalLeafOf hut
    exact ⟨hwb ▸ w.property, congrArg (exteriorDrop T) (Subtype.ext hwb)⟩
  have hno_br : ∀ z ∈ T.bridgeReachSet y v, ¬ T.IsBranchVertex z := fun z hz hzb ↦ by
    obtain ⟨b, hbF, hb_max⟩ := Finset.exists_max_image
      (T.bridgeReachSet y v ∩ T.branchVertexSet).toFinset (T.dist v)
      ⟨z, Set.mem_toFinset.mpr ⟨hz, hzb⟩⟩
    obtain ⟨hb_reach, hb_br⟩ := Set.mem_toFinset.mp hbF
    have hbv : b ≠ v :=
      fun hEq ↦ (hT.isBridge_of_adj hvy).notMem_bridgeReachSet_swap (hEq ▸ hb_reach)
    have hb_sec := hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hvy ▸ hb_reach)
    obtain ⟨u₁, u₂, hu_ne, hu₁_t, hu₂_t, hu₁_anc, hu₂_anc⟩ :=
      hT.farthest_branch_two_terminalLeaves hb_br hbv fun w hwb hbw ↦
        hb_max w (Set.mem_toFinset.mpr ⟨hT.bridgeReachSet_eq_sector hvy ▸
          hT.isAncestor_trans hb_sec hbw, hwb⟩)
    have in_D : ∀ {u : V}, u ∈ T.terminalLeafSet b → hT.IsAncestor v b u →
        u ∈ Set.range (exteriorDrop T) := fun hut hua ↦ by_contra fun h ↦
      Set.disjoint_left.mp hdisj
        (hT.bridgeReachSet_eq_sector hvy ▸ hT.isAncestor_trans hb_sec hua) ⟨hut.isLeaf, h⟩
    obtain ⟨_, heq1⟩ := drop_uniq (in_D hu₁_t hu₁_anc) hu₁_t
    obtain ⟨_, heq2⟩ := drop_uniq (in_D hu₂_t hu₂_anc) hu₂_t
    exact hu_ne (heq1.trans heq2.symm)
  obtain ⟨u, hu_r, hu_l⟩ := hT.exists_isLeaf_mem_bridgeReachSet hvy
  have hut := hT.isTerminalLeafOf_of_no_branch hv hvy hno_br hu_r hu_l
  obtain ⟨hv_ext, rfl⟩ := drop_uniq
    (by_contra fun h ↦ Set.disjoint_left.mp hdisj hu_r ⟨hu_l, h⟩) hut
  exact ⟨hv_ext, hu_r⟩

private lemma IsTree.exists_hit_treeResolvingSet_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} (hv : T.IsBranchVertex v) (y₀ : V) :
    ∃ y : V, T.Adj v y ∧ y ≠ y₀ ∧ ∃ s ∈ treeResolvingSet T, s ∈ T.bridgeReachSet y v := by
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hv
  obtain ⟨z₁, z₂, hz_ne, hz₁0, hz₂0, hz₁_m, hz₂_m⟩ := exists_two_ne_of_three (p := y₀) h12 h13 h23
  have hz₁_adj : T.Adj v z₁ := by rcases hz₁_m with rfl | rfl | rfl <;> assumption
  have hz₂_adj : T.Adj v z₂ := by rcases hz₂_m with rfl | rfl | rfl <;> assumption
  by_cases h1 : ∃ s ∈ treeResolvingSet T, s ∈ T.bridgeReachSet z₁ v
  · exact ⟨z₁, hz₁_adj, hz₁0, h1⟩
  · refine ⟨z₂, hz₂_adj, hz₂0, by_contra fun h2 ↦ ?_⟩
    obtain ⟨_, hm1⟩ := hT.branch_miss_treeResolvingSet hv hz₁_adj
      (Set.disjoint_right.mpr fun s hsS hsr ↦ h1 ⟨s, hsS, hsr⟩)
    obtain ⟨_, hm2⟩ := hT.branch_miss_treeResolvingSet hv hz₂_adj
      (Set.disjoint_right.mpr fun s hsS hsr ↦ h2 ⟨s, hsS, hsr⟩)
    exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
      (i := ⟨z₁, hz₁_adj⟩) (j := ⟨z₂, hz₂_adj⟩) (fun h ↦ hz_ne (congrArg Subtype.val h))) hm1 hm2

private lemma IsTree.sep_two_branches_treeResolvingSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c y₁ y₂ x z : V} (hc : T.IsBranchVertex c) (hy₁ : T.Adj c y₁)
    (hy₂ : T.Adj c y₂) (hy_ne : y₁ ≠ y₂) (hx : x ∈ T.bridgeReachSet y₁ c)
    (hz : z ∈ T.bridgeReachSet y₂ c) : ∃ s ∈ treeResolvingSet T, T.dist s x ≠ T.dist s z := by
  wlog hle : T.dist y₁ x ≤ T.dist y₂ z generalizing y₁ y₂ x z
  · obtain ⟨s, hs, hne⟩ := this hy₂ hy₁ hy_ne.symm hz hx (by omega); exact ⟨s, hs, hne.symm⟩
  by_cases hhit₁ : ∃ s ∈ treeResolvingSet T, s ∈ T.bridgeReachSet y₁ c
  · obtain ⟨s, hsS, hsr⟩ := hhit₁
    have := hT.connected.dist_triangle (u := s) (v := y₁) (w := x)
    have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₁ hy₂ hy_ne hsr hz
    exact ⟨s, hsS, by omega⟩
  · obtain ⟨_, hm1⟩ := hT.branch_miss_treeResolvingSet hc hy₁
      (Set.disjoint_right.mpr fun s hsS hsr ↦ hhit₁ ⟨s, hsS, hsr⟩)
    have hit_ne : ∀ {y : V}, T.Adj c y → y ≠ y₁ →
        ∃ s ∈ treeResolvingSet T, s ∈ T.bridgeReachSet y c := fun {y} hy hne1 ↦
      by_contra fun hno ↦ by
        obtain ⟨_, hmy⟩ := hT.branch_miss_treeResolvingSet hc hy
          (Set.disjoint_right.mpr fun s hsS hsr ↦ hno ⟨s, hsS, hsr⟩)
        exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet c
          (i := ⟨y, hy⟩) (j := ⟨y₁, hy₁⟩) (fun h ↦ hne1 (congrArg Subtype.val h))) hmy hm1
    by_cases heq_d : T.dist y₁ x = T.dist y₂ z
    · obtain ⟨s, hsS, hsr⟩ := hit_ne hy₂ hy_ne.symm
      have := hT.connected.dist_triangle (u := s) (v := y₂) (w := z)
      have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₂ hy₁ hy_ne.symm hsr hx
      exact ⟨s, hsS, by omega⟩
    · obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hc
      obtain ⟨y₃, hy31, hy32, hy₃_m⟩ := exists_ne_ne_of_three (y₁ := y₁) (y₂ := y₂) h12 h13 h23
      have hy₃ : T.Adj c y₃ := by rcases hy₃_m with rfl | rfl | rfl <;> assumption
      obtain ⟨s, hsS, hsr⟩ := hit_ne hy₃ hy31
      have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₃ hy₁ hy31 hsr hx
      have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₃ hy₂ hy32 hsr hz
      exact ⟨s, hsS, by omega⟩

private lemma IsTree.isMetricGenerator_treeResolvingSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    T.IsMetricGenerator (treeResolvingSet T) := by
  rw [hT.connected.isMetricGenerator_iff_dist]; intro x z hxz; obtain ⟨v, hv⟩ := hb
  have sep_root : ∀ {w : V}, v ≠ w → ∃ s ∈ treeResolvingSet T, T.dist s v ≠ T.dist s w :=
    fun {w} hvw ↦ by
      have hwv : w ∈ ({v}ᶜ : Set V) := hvw.symm
      rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at hwv
      obtain ⟨y_w, hy_w, hwr⟩ := hwv
      obtain ⟨y, hy, hy_ne, s, hsS, hsr⟩ := hT.exists_hit_treeResolvingSet_ne hv y_w
      have hd_sv := (hT.isBridge_of_adj hy.symm).dist_eq_add_one_add_of_adj hy.symm hsr
        (T.self_mem_bridgeReachSet v y)
      have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy hy_w hy_ne hsr hwr
      exact ⟨s, hsS, by rw [dist_self, add_zero] at hd_sv; omega⟩
  by_cases hxv : x = v
  · subst hxv; exact sep_root hxz
  · by_cases hzv : z = v
    · subst hzv; obtain ⟨s, hs, hne⟩ := sep_root hxz.symm; exact ⟨s, hs, hne.symm⟩
    · have hxv' : x ∈ ({v}ᶜ : Set V) := hxv; have hzv' : z ∈ ({v}ᶜ : Set V) := hzv
      rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at hxv' hzv'
      obtain ⟨y_x, hy_x, hxr⟩ := hxv'; obtain ⟨y_z, hy_z, hzr⟩ := hzv'
      by_cases hy_eq : y_x = y_z
      · subst hy_eq
        have hyc := hT.isAncestor_confluent_iff.mpr
          ⟨hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hy_x ▸ hxr),
           hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hy_x ▸ hzr)⟩
        have hcv : hT.confluent v x z ≠ v := fun hEq ↦ by
          rw [hEq, hT.isAncestor_root_iff] at hyc; exact hy_x.ne.symm hyc
        have sep_anc : T.dist v x ≠ T.dist v z →
            ∃ s ∈ treeResolvingSet T, T.dist s x ≠ T.dist s z := fun hd_ne ↦ by
          obtain ⟨y, hy, hy_ne, s, hsS, hsr⟩ := hT.exists_hit_treeResolvingSet_ne hv y_x
          have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy hy_x hy_ne hsr hxr
          have := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy hy_x hy_ne hsr hzr
          have := (hT.isBridge_of_adj hy_x).dist_eq_add_one_add_of_adj hy_x
            (T.self_mem_bridgeReachSet v y_x) hxr
          have := (hT.isBridge_of_adj hy_x).dist_eq_add_one_add_of_adj hy_x
            (T.self_mem_bridgeReachSet v y_x) hzr
          exact ⟨s, hsS, by omega⟩
        by_cases hcx : hT.confluent v x z = x
        · have hlt := hT.vertexLength_lt_of_isAncestor_ne
            (hcx ▸ hT.confluent_isAncestor_right v x z) hxz
          rw [vertexLength_def, vertexLength_def] at hlt; exact sep_anc hlt.ne
        · by_cases hcz : hT.confluent v x z = z
          · have hlt := hT.vertexLength_lt_of_isAncestor_ne
              (hcz ▸ hT.confluent_isAncestor_left v x z) hxz.symm
            rw [vertexLength_def, vertexLength_def] at hlt; exact sep_anc hlt.ne'
          · obtain ⟨hc_br, w₁, w₂, hw_ne, hw₁, hw₂, hxw₁, hzw₂⟩ :=
              hT.confluent_branch_split hcv hcx hcz
            exact hT.sep_two_branches_treeResolvingSet hc_br hw₁ hw₂ hw_ne hxw₁ hzw₂
      · exact hT.sep_two_branches_treeResolvingSet hv hy_x hy_z hy_eq hxr hzr

/-- **Harary--Melter (1976) / Slater (1975) Tree Metric Dimension Formula**: for any finite tree
`T` possessing at least one branch vertex,
`T.metricDim = T.leafSet.ncard - T.exteriorBranchSet.ncard`. -/
theorem IsTree.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    T.metricDim = T.leafSet.ncard - T.exteriorBranchSet.ncard := by
  classical
  refine le_antisymm ?_ (hT.ncard_leafSet_sub_exteriorBranchSet_le_metricDim hb)
  have hfin : (treeResolvingSet T).Finite := Set.toFinite _
  have hgen : T.IsMetricGenerator (hfin.toFinset : Set V) := by
    rw [Set.Finite.coe_toFinset]; exact hT.isMetricGenerator_treeResolvingSet hb
  have hsub : Set.range (exteriorDrop T) ⊆ T.leafSet := by
    rintro u ⟨v, rfl⟩; exact (exteriorDrop_mem T v).isLeaf
  have hcard_range : (Set.range (exteriorDrop T)).ncard = T.exteriorBranchSet.ncard := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (exteriorDrop_injective T),
      Set.ncard_univ, Nat.card_coe_set_eq]
  have hcard_S : hfin.toFinset.card = T.leafSet.ncard - T.exteriorBranchSet.ncard := by
    rw [← Set.ncard_eq_toFinset_card (treeResolvingSet T) hfin, treeResolvingSet,
      Set.ncard_sdiff hsub (Set.toFinite _), hcard_range]
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard_S

/-- Every finite tree possessing at least one branch vertex has metric dimension at least `2`. -/
theorem IsTree.two_le_metricDim_of_exists_isBranchVertex [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) : 2 ≤ T.metricDim := by
  classical
  rw [hT.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb,
    ← hT.sum_terminalDegree_sub_one_eq hb]
  let E : Finset V := (Set.toFinite T.exteriorBranchSet).toFinset
  change 2 ≤ ∑ v ∈ E, (T.terminalDegree v - 1)
  rcases hT.exists_two_exteriorBranch_ge_two_or_unique_branch hb with
    ⟨v₁, v₂, hne, hv₁, hd₁, hv₂, hd₂⟩ | ⟨v, _, hv, hd⟩
  · have hpair : ({v₁, v₂} : Finset V) ⊆ E := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Set.Finite.mem_toFinset (Set.toFinite T.exteriorBranchSet)).mpr hv₁
      · rw [Finset.mem_singleton.mp hx]
        exact (Set.Finite.mem_toFinset (Set.toFinite T.exteriorBranchSet)).mpr hv₂
    have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ T.terminalDegree w - 1) hpair
    rw [Finset.sum_pair hne] at hle; omega
  · have hsing : ({v} : Finset V) ⊆ E := Finset.singleton_subset_iff.mpr
      ((Set.Finite.mem_toFinset (Set.toFinite T.exteriorBranchSet)).mpr hv)
    have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ T.terminalDegree w - 1) hsing
    rw [Finset.sum_singleton] at hle; omega

/-- Every finite tree whose vertex degrees are not all bounded above by `2` has metric dimension at
least `2`. -/
theorem IsTree.two_le_metricDim_of_not_forall_degree_le_two [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hdeg : ¬ ∀ v : V, T.degree v ≤ 2) : 2 ≤ T.metricDim :=
  hT.two_le_metricDim_of_exists_isBranchVertex <|
    by_contra fun hno ↦ hdeg (not_exists_isBranchVertex_iff_forall_degree_le_two.mp hno)

end HararyMelterSlater

/-! ### 4. Concrete Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- In `starGraph (0 : Fin 4)`, the leaf set is `{1, 2, 3}` of cardinality `3`. -/
theorem ncard_leafSet_starGraph_fin_four : (starGraph (0 : Fin 4)).leafSet.ncard = 3 := by
  have h0_not : ¬ (starGraph (0 : Fin 4)).IsLeaf 0 := fun hl ↦
    absurd (hl.eq_of_adj (by simp [starGraph_adj] : (starGraph (0 : Fin 4)).Adj 0 1)
      (by simp [starGraph_adj] : (starGraph (0 : Fin 4)).Adj 0 2)) (by decide)
  have heq : (starGraph (0 : Fin 4)).leafSet = ({1, 2, 3} : Set (Fin 4)) := by
    ext x; fin_cases x
    · exact iff_of_false h0_not (by decide)
    · exact iff_of_true ⟨0, by simp [starGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [starGraph_adj]⟩ (by decide)
    · exact iff_of_true ⟨0, by simp [starGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [starGraph_adj]⟩ (by decide)
    · exact iff_of_true ⟨0, by simp [starGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [starGraph_adj]⟩ (by decide)
  rw [heq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- In `starGraph (0 : Fin 4)`, `0` is the unique exterior branch vertex (`ncard = 1`). -/
theorem ncard_exteriorBranchSet_starGraph_fin_four :
    (starGraph (0 : Fin 4)).exteriorBranchSet.ncard = 1 := by
  have hb0 : (starGraph (0 : Fin 4)).IsBranchVertex 0 :=
    ⟨1, 2, 3, by simp [starGraph_adj], by simp [starGraph_adj], by simp [starGraph_adj],
      by decide, by decide, by decide⟩
  have hnb : ∀ x : Fin 4, x ≠ 0 → ¬ (starGraph (0 : Fin 4)).IsBranchVertex x := fun x hx hbx ↦ by
    obtain ⟨a, b, _, ha, hb, _, hab, -, -⟩ := isBranchVertex_iff.mp hbx
    rw [starGraph_adj] at ha hb
    exact hab ((ha.2.resolve_left hx).trans (hb.2.resolve_left hx).symm)
  have hl1 : (starGraph (0 : Fin 4)).IsLeaf 1 :=
    ⟨0, by simp [starGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [starGraph_adj]⟩
  have hext0 : (starGraph (0 : Fin 4)).IsExteriorBranchVertex 0 :=
    isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mpr
      ⟨1, hb0, hl1, fun w hw hne ↦ (hnb w hne hw).elim⟩
  have heq : (starGraph (0 : Fin 4)).exteriorBranchSet = {(0 : Fin 4)} :=
    Set.ext fun x ↦ ⟨fun hx ↦ by_contra fun hne ↦ hnb x hne hx.isBranchVertex,
      fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hext0⟩
  rw [heq, Set.ncard_singleton]

/-- Positive witness on `starGraph (0 : Fin 4)`: `IsTree` holds, `0` is a branch vertex, and
`(starGraph (0 : Fin 4)).metricDim = 2`. -/
theorem isTree_and_metricDim_starGraph_fin_four :
    (starGraph (0 : Fin 4)).IsTree ∧ (starGraph (0 : Fin 4)).IsBranchVertex 0 ∧
      (starGraph (0 : Fin 4)).metricDim = 2 := by
  have hb0 : (starGraph (0 : Fin 4)).IsBranchVertex 0 :=
    ⟨1, 2, 3, by simp [starGraph_adj], by simp [starGraph_adj], by simp [starGraph_adj],
      by decide, by decide, by decide⟩
  refine ⟨isTree_starGraph 0, hb0, ?_⟩
  rw [(isTree_starGraph (0 : Fin 4)).metricDim_eq_ncard_leafSet_sub_exteriorBranchSet ⟨0, hb0⟩,
    ncard_leafSet_starGraph_fin_four, ncard_exteriorBranchSet_starGraph_fin_four]

/-- Hypothesis-sharpness witness on `pathGraph 4`: `pathGraph 4` is a tree with no branch vertices,
and `(pathGraph 4).metricDim = 1` whereas
`(pathGraph 4).leafSet.ncard - (pathGraph 4).exteriorBranchSet.ncard = 2`. -/
theorem pathGraph_four_metricDim_ne_ncard_leafSet_sub_exteriorBranchSet :
    (pathGraph 4).IsTree ∧ (¬ ∃ v : Fin 4, (pathGraph 4).IsBranchVertex v) ∧
      (pathGraph 4).metricDim = 1 ∧
      (pathGraph 4).leafSet.ncard - (pathGraph 4).exteriorBranchSet.ncard = 2 ∧
      (pathGraph 4).metricDim ≠
        (pathGraph 4).leafSet.ncard - (pathGraph 4).exteriorBranchSet.ncard := by
  have hno_br : ¬ ∃ v : Fin 4, (pathGraph 4).IsBranchVertex v := fun ⟨v, hv⟩ ↦ by
    obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := isBranchVertex_iff.mp hv
    rw [pathGraph_adj] at h1 h2 h3
    have := Fin.val_ne_of_ne h12; have := Fin.val_ne_of_ne h13; have := Fin.val_ne_of_ne h23; omega
  have hext_empty : (pathGraph 4).exteriorBranchSet = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hno_br ⟨v, hv.isBranchVertex⟩
  have h1_not : ¬ (pathGraph 4).IsLeaf 1 := fun hl ↦
    absurd (hl.eq_of_adj (by decide : (pathGraph 4).Adj 1 0) (by decide : (pathGraph 4).Adj 1 2))
      (by decide)
  have h2_not : ¬ (pathGraph 4).IsLeaf 2 := fun hl ↦
    absurd (hl.eq_of_adj (by decide : (pathGraph 4).Adj 2 1) (by decide : (pathGraph 4).Adj 2 3))
      (by decide)
  have hleaf_eq : (pathGraph 4).leafSet = ({0, 3} : Set (Fin 4)) := by
    ext x; fin_cases x
    · exact iff_of_true ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
        (by decide)
    · exact iff_of_false h1_not (by decide)
    · exact iff_of_false h2_not (by decide)
    · exact iff_of_true ⟨2, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
        (by decide)
  have hmd : (pathGraph 4).metricDim = 1 := metricDim_pathGraph (by decide)
  have hsub : (pathGraph 4).leafSet.ncard - (pathGraph 4).exteriorBranchSet.ncard = 2 := by
    rw [hleaf_eq, hext_empty, Set.ncard_pair (by decide), Set.ncard_empty]
  exact ⟨isTree_pathGraph.mpr (by decide), hno_br, hmd, hsub, by omega⟩

end Witnesses

end SimpleGraph
