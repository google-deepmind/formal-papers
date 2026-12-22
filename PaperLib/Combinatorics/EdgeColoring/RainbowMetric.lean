module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Metric Bounds, Spanning-Tree Bounds, and Cycle and Bipartite Rainbow Connection Numbers

This module develops metric lower bounds, spanning-tree and order upper bounds, and exact
evaluations of the rainbow connection number $\mathrm{rc}(G)$
(`SimpleGraph.rainbowConnectionNumber`) on trees, paths, cycles, and complete bipartite graphs
$K_{2, n}$:

1. **Diameter lower bounds**: proves `G.ediam ≤ G.rainbowConnectionNumber` unconditionally for every
   simple graph `G`, together with the finite connected specializations
   `(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and `G.diam ≤ G.rainbowConnectionNumber.toNat`.
2. **Trees, spanning-tree upper bounds, and paths**: proves that every rainbow-connected edge
   labeling of a tree is injective on `T.edgeSet`, deduces
   `T.rainbowConnectionNumber = T.edgeSet.encard` for arbitrary trees and
   `T.rainbowConnectionNumber = Fintype.card V - 1` for finite trees, obtains the order upper bound
   `G.rainbowConnectionNumber ≤ Fintype.card V - 1` for finite connected graphs via spanning trees,
   and evaluates `(pathGraph n).rainbowConnectionNumber = n - 1` for all `n : ℕ`.
3. **Cycle graphs**: constructs the periodic modular coloring
   $e_i \mapsto i \bmod \lfloor (k + 1) / 2 \rfloor$ showing
   `(cycleGraph k).IsKRainbowConnected ((k + 1) / 2)` for `3 ≤ k`, proves the antipodal uniqueness
   and color-periodicity obstruction `¬ (cycleGraph (2 * m + 1)).IsKRainbowConnected m` for `2 ≤ m`,
   and establishes `(cycleGraph 3).rainbowConnectionNumber = 1`,
   `(cycleGraph k).rainbowConnectionNumber = (k + 1) / 2` for `4 ≤ k`, and
   `(cycleGraph k).rainbowConnectionNumber ≤ (cycleGraph k).diam + 1` for all `3 ≤ k`.
4. **Complete bipartite graphs $K_{2, n}$**: constructs the anchor-detour $4$-coloring showing
   `(completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected 4` for `1 ≤ n`, proves the
   color-pair pigeonhole obstruction for `k ≤ 3` and `k ^ 2 < n` (in particular
   `¬ (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected 3` for `10 ≤ n`), deduces
   `(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 4` for `10 ≤ n` (along with
   isomorphism transport to any $G \cong K_{A, B}$ with $|A| = 2$ and $10 \le |B|$), and completes
   the small-$n$ classification ($\infty$ at $n = 0$, $2$ for $1 \le n \le 4$, and $3$ for
   $5 \le n \le 9$, certifying sharpness at $n = 9$).

## Main declarations

- `SimpleGraph.ediam_le_rainbowConnectionNumber`,
  `SimpleGraph.Connected.diam_le_rainbowConnectionNumber`,
  `SimpleGraph.Connected.diam_le_toNat_rainbowConnectionNumber`
- `SimpleGraph.IsTree.injective_of_isRainbowConnectedColoring`,
  `SimpleGraph.IsTree.rainbowConnectionNumber_eq_encard_edgeSet`,
  `SimpleGraph.IsTree.rainbowConnectionNumber_eq`,
  `SimpleGraph.IsTree.toNat_rainbowConnectionNumber_eq`,
  `SimpleGraph.Connected.rainbowConnectionNumber_le_card_sub_one`,
  `SimpleGraph.Connected.toNat_rainbowConnectionNumber_le_card_sub_one`,
  `SimpleGraph.rainbowConnectionNumber_pathGraph`,
  `SimpleGraph.toNat_rainbowConnectionNumber_pathGraph`,
  `SimpleGraph.rainbowConnectionNumber_pathGraph_add_one`
- `SimpleGraph.isKRainbowConnected_cycleGraph`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph_le`,
  `SimpleGraph.not_isKRainbowConnected_cycleGraph_odd`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph_three`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph`,
  `SimpleGraph.toNat_rainbowConnectionNumber_cycleGraph`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph_eq_ite`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph_le_diam_add_one`,
  `SimpleGraph.toNat_rainbowConnectionNumber_cycleGraph_le_diam_add_one`
- `SimpleGraph.isKRainbowConnected_completeBipartiteGraph_fin_two_four`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two_le_four`,
  `SimpleGraph.not_isKRainbowConnected_completeBipartiteGraph_fin_two_two`,
  `SimpleGraph.not_isKRainbowConnected_completeBipartiteGraph_fin_two_three`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two`,
  `SimpleGraph.toNat_rainbowConnectionNumber_completeBipartiteGraph_fin_two`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_of_card_eq_two`,
  `SimpleGraph.Iso.rainbowConnectionNumber_eq_four_of_completeBipartiteGraph`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two_zero`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two_eq_two`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two_eq_three`,
  `SimpleGraph.isKRainbowConnected_completeBipartiteGraph_fin_two_nine_three`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_two_nine`

## References

* L. Sunil Chandran, Anita Das, Deepak Rajendraprasad, Nithin M. Varma, *Rainbow Connection
  Number and Connected Dominating Sets*, arXiv:1010.2296 (2010) (source licensed under CC BY
  3.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Extended and Finite Diameter Lower Bounds -/

section DiameterBounds

variable {V : Type*}

/-- For every simple graph `G`, its extended diameter is bounded above by its rainbow connection
number: `G.ediam ≤ G.rainbowConnectionNumber`. -/
theorem ediam_le_rainbowConnectionNumber (G : SimpleGraph V) :
    G.ediam ≤ G.rainbowConnectionNumber := by
  by_cases htop : G.rainbowConnectionNumber = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp (isKRainbowConnected_toNat_of_ne_top htop)
    rw [← ENat.natCast_toNat htop]
    refine ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hc u v
    calc
      G.edist u v ≤ p.length := edist_le p
      _ ≤ Fintype.card (Fin G.rainbowConnectionNumber.toNat) :=
        Nat.cast_le.mpr hp.length_le_card_of_fintype
      _ = G.rainbowConnectionNumber.toNat := by simp

/-- On a finite connected graph `G`, `(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem Connected.diam_le_rainbowConnectionNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber := by
  have : Nonempty V := hG.nonempty
  rw [natCast_diam_eq_ediam_iff.mpr (G.connected_iff_ediam_ne_top.mp hG)]
  exact ediam_le_rainbowConnectionNumber G

/-- On a finite connected graph `G`, `G.diam ≤ G.rainbowConnectionNumber.toNat`. -/
theorem Connected.diam_le_toNat_rainbowConnectionNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.diam ≤ G.rainbowConnectionNumber.toNat := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  simpa using ENat.toNat_le_toNat hG.diam_le_rainbowConnectionNumber hne

end DiameterBounds

/-! ### Trees, Spanning-Tree Upper Bounds, and Path Graphs -/

section TreesAndPaths

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hnd.1 (hxy ▸ List.mem_map_of_mem hy')).elim
    · exact (hnd.1 (hxy.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih hnd.2 hx' hy'

private lemma exists_max_dist_endpoints {V : Type*} {T : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂) :
    ∃ x x' y y' : V, T.Adj x x' ∧ T.Adj y' y ∧
      s(x, x') = s(u₁, v₁) ∧ s(y', y) = s(u₂, v₂) ∧
        T.dist x' y ≤ T.dist x y ∧ T.dist x y' ≤ T.dist x y := by
  set d₀₀ := T.dist u₁ u₂
  set d₀₁ := T.dist u₁ v₂
  set d₁₀ := T.dist v₁ u₂
  set d₁₁ := T.dist v₁ v₂
  rcases le_total (max d₀₀ d₀₁) (max d₁₀ d₁₁) with htop | htop
  · rcases le_total d₁₀ d₁₁ with h1 | h1
    · exact ⟨v₁, u₁, v₂, u₂, h₁.symm, h₂, Sym2.eq_swap, rfl, by omega, by omega⟩
    · exact ⟨v₁, u₁, u₂, v₂, h₁.symm, h₂.symm, Sym2.eq_swap, Sym2.eq_swap, by omega, by omega⟩
  · rcases le_total d₀₀ d₀₁ with h0 | h0
    · exact ⟨u₁, v₁, v₂, u₂, h₁, h₂, rfl, rfl, by omega, by omega⟩
    · exact ⟨u₁, v₁, u₂, v₂, h₁, h₂.symm, rfl, Sym2.eq_swap, by omega, by omega⟩

/-- Every rainbow-connected edge labeling of a tree `T` is injective on `T.edgeSet`. -/
theorem IsTree.injective_of_isRainbowConnectedColoring {V α : Type*} {T : SimpleGraph V}
    {c : T.EdgeLabeling α} (hT : T.IsTree) (hc : T.IsRainbowConnectedColoring c) :
    Function.Injective c := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hce
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      obtain ⟨x, x', y, y', hx, hy, hs₁, hs₂, hdx, hdy⟩ :=
        exists_max_dist_endpoints (T.mem_edgeSet.mp he₁) (T.mem_edgeSet.mp he₂)
      have hd₁ : T.dist x y = T.dist x' y + 1 := by
        have hstep := hT.dist_eq_dist_add_one_of_adj y hx
        rw [T.dist_comm (u := y) (v := x), T.dist_comm (u := y) (v := x')] at hstep
        omega
      have hd₂ : T.dist x y = T.dist x y' + 1 := by
        have hstep := hT.dist_eq_dist_add_one_of_adj x hy
        omega
      obtain ⟨p₁, -, hp₁⟩ := hT.connected.exists_path_of_dist x' y
      let q₁ : T.Walk x y := Walk.cons hx p₁
      have hq₁ : q₁.IsPath := Walk.isPath_of_length_eq_dist q₁ (by simp [q₁, hp₁, hd₁])
      obtain ⟨p₂, -, hp₂⟩ := hT.connected.exists_path_of_dist x y'
      let q₂ : T.Walk x y := p₂.concat hy
      have hq₂ : q₂.IsPath := Walk.isPath_of_length_eq_dist q₂ (by simp [q₂, hp₂, hd₂])
      obtain ⟨q, hq_path, hq_rb⟩ := isRainbowConnectedColoring_iff_isPath.mp hc x y
      have hqq₁ : q = q₁ := (hT.existsUnique_path x y).unique hq_path hq₁
      have hqq₂ : q = q₂ := (hT.existsUnique_path x y).unique hq_path hq₂
      have hm₁ : (⟨s(u₁, v₁), he₁⟩ : T.edgeSet) ∈ q.edgeList := by
        have hsub : (⟨s(u₁, v₁), he₁⟩ : T.edgeSet) = ⟨s(x, x'), hx⟩ := Subtype.ext hs₁.symm
        rw [hsub, hqq₁]
        simp [q₁]
      have hm₂ : (⟨s(u₂, v₂), he₂⟩ : T.edgeSet) ∈ q.edgeList := by
        have hsub : (⟨s(u₂, v₂), he₂⟩ : T.edgeSet) = ⟨s(y', y), hy⟩ := Subtype.ext hs₂.symm
        rw [hsub, hqq₂]
        simp [q₂]
      exact eq_of_nodup_map (Walk.isRainbow_iff.mp hq_rb) hm₁ hm₂ hce

/-- For every tree `T` (finite or infinite), `T.rainbowConnectionNumber = T.edgeSet.encard`. -/
theorem IsTree.rainbowConnectionNumber_eq_encard_edgeSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) : T.rainbowConnectionNumber = T.edgeSet.encard := by
  refine le_antisymm ?_ ?_
  · by_cases hfin : T.edgeSet.Finite
    · have : Finite T.edgeSet := hfin.to_subtype
      exact hT.connected.rainbowConnectionNumber_le_ncard_edgeSet.trans_eq hfin.cast_ncard_eq
    · rw [Set.encard_eq_top_iff.mpr hfin]
      exact le_top
  · by_cases htop : T.rainbowConnectionNumber = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp (isKRainbowConnected_toNat_of_ne_top htop)
      have hinj : Function.Injective c := hT.injective_of_isRainbowConnectedColoring hc
      calc
        T.edgeSet.encard = ENat.card T.edgeSet := (ENat.card_coe_set_eq T.edgeSet).symm
        _ ≤ ENat.card (Fin T.rainbowConnectionNumber.toNat) := ENat.card_le_card_of_injective hinj
        _ = (T.rainbowConnectionNumber.toNat : ℕ∞) := by simp
        _ = T.rainbowConnectionNumber := ENat.natCast_toNat htop

/-- Every finite tree `T` on `V` has rainbow connection number `Fintype.card V - 1`. -/
theorem IsTree.rainbowConnectionNumber_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.rainbowConnectionNumber = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  have hcard : T.edgeSet.ncard + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_add_one
  rw [hT.rainbowConnectionNumber_eq_encard_edgeSet, ← T.edgeSet.toFinite.cast_ncard_eq]
  congr 1
  omega

/-- Natural-number form of `SimpleGraph.IsTree.rainbowConnectionNumber_eq`: every finite tree `T`
satisfies `T.rainbowConnectionNumber.toNat = Fintype.card V - 1`. -/
theorem IsTree.toNat_rainbowConnectionNumber_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.rainbowConnectionNumber.toNat = Fintype.card V - 1 := by
  rw [hT.rainbowConnectionNumber_eq, ENat.toNat_natCast]

/-- Every finite connected graph `G` on `V` satisfies
`G.rainbowConnectionNumber ≤ Fintype.card V - 1` via a spanning tree. -/
theorem Connected.rainbowConnectionNumber_le_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (rainbowConnectionNumber_anti hTG).trans_eq hT.rainbowConnectionNumber_eq

/-- Natural-number form of `SimpleGraph.Connected.rainbowConnectionNumber_le_card_sub_one`. -/
theorem Connected.toNat_rainbowConnectionNumber_le_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.rainbowConnectionNumber.toNat ≤ Fintype.card V - 1 := by
  have h := ENat.toNat_le_toNat hG.rainbowConnectionNumber_le_card_sub_one (ENat.natCast_ne_top _)
  rwa [ENat.toNat_natCast] at h

/-- Exact rainbow connection number of the path graph `SimpleGraph.pathGraph n` for every `n : ℕ`:
`(pathGraph n).rainbowConnectionNumber = n - 1`. -/
theorem rainbowConnectionNumber_pathGraph (n : ℕ) :
    (pathGraph n).rainbowConnectionNumber = ((n - 1 : ℕ) : ℕ∞) := by
  cases n with
  | zero => simp
  | succ m =>
    simpa using (isTree_pathGraph_add_one m).rainbowConnectionNumber_eq

/-- Natural-number rainbow connection number of `SimpleGraph.pathGraph n`. -/
theorem toNat_rainbowConnectionNumber_pathGraph (n : ℕ) :
    (pathGraph n).rainbowConnectionNumber.toNat = n - 1 := by
  rw [rainbowConnectionNumber_pathGraph, ENat.toNat_natCast]

/-- Subtraction-free exact evaluation on nonempty path graphs:
`(pathGraph (n + 1)).rainbowConnectionNumber = n`. -/
theorem rainbowConnectionNumber_pathGraph_add_one (n : ℕ) :
    (pathGraph (n + 1)).rainbowConnectionNumber = n := by
  simpa using rainbowConnectionNumber_pathGraph (n + 1)

end TreesAndPaths

/-! ### Cycle Graphs -/

section CycleGraph

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {m : ℕ} [NeZero m] {u v : Fin m}
    (h : (cycleGraph m).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  obtain _ | n := n
  · exact absurd h cycleGraph_one_adj
  · have hv : v ∈ (cycleGraph (n + 2)).neighborSet u := h
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv
    · exact Or.inr (by rw [hv, sub_add_cancel])
    · exact Or.inl hv

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Fin m) :
    (cycleGraph m).Adj v (v + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hv : v + 1 ∈ (cycleGraph (n + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert_of_mem _ rfl
  exact hv

private def cycleDist (n : ℕ) (i j : Fin n) : ℕ := min (j - i).val (i - j).val

private lemma cycleDist_def (n : ℕ) (i j : Fin n) :
    cycleDist n i j = min (j - i).val (i - j).val := rfl

private lemma cycleDist_le_half {n : ℕ} (i j : Fin n) : cycleDist n i j ≤ n / 2 := by
  rcases eq_or_ne i j with rfl | hne
  · have : NeZero n := i.neZero
    simp [cycleDist]
  · rw [cycleDist]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt
      omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt
      omega

private lemma cycleDist_zero_step_le {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (by simp [h1])).elim
      · exact (h1 (Fin.ext h2)).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hlast : x.val + 1 = n := by omega
      have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]
      omega

private lemma cycleDist_le_walk_length {n : ℕ} {i j : Fin n} (w : (cycleGraph n).Walk i j) :
    cycleDist n i j ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp [cycleDist]
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDist_zero_step_le (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDist_zero_step_le (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn k (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph_eq {n : ℕ} (i j : Fin n) :
    (cycleGraph n).edist i j = cycleDist n i j := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (cycleDist_le_walk_length w))
  match n with
  | 0 => exact i.elim0
  | 1 =>
    obtain rfl := Subsingleton.elim i j
    simp [cycleDist]
  | 2 =>
    rw [cycleGraph_two_eq_top]
    rcases eq_or_ne i j with rfl | hne
    · simp [cycleDist]
    · rw [edist_top_of_ne hne, cycleDist]
      fin_cases i <;> fin_cases j <;> simp_all
  | m + 3 =>
    have hn : 3 ≤ m + 3 := by omega
    have h1 : (cycleGraph (m + 3)).edist i j ≤ (j - i).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
      have hEq : i + Fin.ofNat (m + 3) (j - i).val = j := by
        have hfin : Fin.ofNat (m + 3) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
    have h2 : (cycleGraph (m + 3)).edist i j ≤ (i - j).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
      have hEq : j + Fin.ofNat (m + 3) (i - j).val = i := by
        have hfin : Fin.ofNat (m + 3) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
    exact le_min h1 h2

private lemma dist_cycleGraph_eq {n : ℕ} (i j : Fin n) :
    (cycleGraph n).dist i j = cycleDist n i j := by
  rw [dist, edist_cycleGraph_eq, ENat.toNat_natCast]

private lemma ediam_cycleGraph_eq (k : ℕ) : (cycleGraph k).ediam = ((k / 2 : ℕ) : ℕ∞) := by
  cases k with
  | zero =>
    rw [ediam, iSup_of_empty]
    rfl
  | succ m =>
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun i j ↦ ?_
      rw [edist_cycleGraph_eq, Nat.cast_le]
      exact cycleDist_le_half i j
    · let j : Fin (m + 1) := Fin.ofNat (m + 1) ((m + 1) / 2)
      have hle : cycleDist (m + 1) 0 j = (m + 1) / 2 := by
        rw [cycleDist_def, sub_zero, zero_sub]
        have hjval : j.val = (m + 1) / 2 := by
          simp [j, Nat.mod_eq_of_lt (by omega : (m + 1) / 2 < m + 1)]
        have hneg : (-j).val = if j = 0 then 0 else (m + 1) - (m + 1) / 2 := by
          rw [Fin.val_neg, hjval]
        rw [hjval, hneg]
        split_ifs with h0
        · have hv := congrArg Fin.val h0
          rw [hjval, Fin.val_zero] at hv
          simp [hv]
        · omega
      calc (((m + 1) / 2 : ℕ) : ℕ∞)
          = ↑(cycleDist (m + 1) 0 j) := by rw [hle]
        _ = (cycleGraph (m + 1)).edist 0 j := (edist_cycleGraph_eq 0 j).symm
        _ ≤ (cycleGraph (m + 1)).ediam := edist_le_ediam

private lemma diam_cycleGraph_eq (k : ℕ) : (cycleGraph k).diam = k / 2 := by
  rw [diam, ediam_cycleGraph_eq, ENat.toNat_natCast]

private def cycleEdgeIndex {k : ℕ} (a b : Fin k) : ℕ :=
  if a.val + 1 = b.val then a.val
  else if b.val + 1 = a.val then b.val
  else k - 1

private lemma cycleEdgeIndex_symm {k : ℕ} (a b : Fin k) :
    cycleEdgeIndex a b = cycleEdgeIndex b a := by
  simp only [cycleEdgeIndex]
  split_ifs <;> omega

private lemma cycleEdgeIndex_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    cycleEdgeIndex i (i + 1) = i.val := by
  have hi : i.val < k := i.isLt
  have h1 : 1 < k := by omega
  have hadd : (i + 1).val = if i.val + 1 < k then i.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hlast : i.val + 1 = k := by omega
      simp [hlast]
  dsimp only [cycleEdgeIndex]
  rw [hadd]
  split_ifs <;> omega

private def cycleModSym2Coloring {k : ℕ} (hk : 3 ≤ k) :
    Sym2 (Fin k) → Fin ((k + 1) / 2) :=
  Sym2.lift ⟨fun a b ↦ ⟨cycleEdgeIndex a b % ((k + 1) / 2), Nat.mod_lt _ (by omega)⟩,
    fun a b ↦ Fin.ext (by simp [cycleEdgeIndex_symm a b])⟩

private lemma cycleModSym2Coloring_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    cycleModSym2Coloring hk s(i, i + 1) =
      ⟨i.val % ((k + 1) / 2), Nat.mod_lt _ (by omega)⟩ := by
  simp [cycleModSym2Coloring, cycleEdgeIndex_add_one hk i]

private lemma fin_add_one_add_ofNat {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) (d : ℕ) :
    i + 1 + Fin.ofNat k d = i + Fin.ofNat k (d + 1) := by
  have h1 : 1 < k := by omega
  rw [add_assoc]
  congr 1
  ext
  simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_eq_of_lt h1,
    Nat.add_mod_mod, Nat.add_comm 1 d]

private def cycleArc {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (i : Fin k) → (d : ℕ) → (cycleGraph k).Walk i (i + Fin.ofNat k d)
  | i, 0 => Walk.nil.copy rfl (by ext; simp)
  | i, d + 1 =>
    (Walk.cons (cycleGraph_adj_add_one hk i) (cycleArc hk (i + 1) d)).copy rfl
      (fin_add_one_add_ofNat hk i d)

private def cycleArcColors {k : ℕ} {α : Type*} [NeZero k] (col : Fin k → α) :
    Fin k → ℕ → List α
  | _, 0 => []
  | i, d + 1 => col i :: cycleArcColors col (i + 1) d

private lemma length_cycleArcColors {k : ℕ} {α : Type*} [NeZero k] (col : Fin k → α)
    (i : Fin k) (d : ℕ) : (cycleArcColors col i d).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [cycleArcColors, ih (i + 1)]

private lemma cycleArcColors_succ_snoc {k : ℕ} {α : Type*} [NeZero k] (hk : 3 ≤ k)
    (col : Fin k → α) (i : Fin k) (d : ℕ) :
    cycleArcColors col i (d + 1) = cycleArcColors col i d ++ [col (i + Fin.ofNat k d)] := by
  induction d generalizing i with
  | zero =>
    have h0 : i + Fin.ofNat k 0 = i := by ext; simp
    simp only [cycleArcColors, List.nil_append]
    rw [h0]
  | succ d ih =>
    conv_lhs => rw [cycleArcColors]
    conv_rhs => rw [cycleArcColors]
    rw [List.cons_append, ih (i + 1), fin_add_one_add_ofNat hk i d]

private lemma mem_cycleArcColors_iff {k : ℕ} {α : Type*} [NeZero k] (hk : 3 ≤ k)
    (col : Fin k → α) (i : Fin k) (d : ℕ) (x : α) :
    x ∈ cycleArcColors col i d ↔ ∃ t < d, col (i + Fin.ofNat k t) = x := by
  induction d generalizing i with
  | zero => simp [cycleArcColors]
  | succ d ih =>
    rw [cycleArcColors, List.mem_cons, ih (i + 1)]
    constructor
    · rintro (rfl | ⟨t, ht, hcol⟩)
      · exact ⟨0, Nat.zero_lt_succ d, by congr 1; ext; simp⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, by rwa [← fin_add_one_add_ofNat hk i t]⟩
    · rintro ⟨t, ht, hcol⟩
      cases t with
      | zero =>
        left
        have h0 : i + Fin.ofNat k 0 = i := by ext; simp
        exact (h0 ▸ hcol).symm
      | succ t =>
        right
        exact ⟨t, Nat.lt_of_succ_lt_succ ht, by rwa [fin_add_one_add_ofNat hk i t]⟩

private lemma map_edgeList_cycleArc {k : ℕ} {α : Type*} [NeZero k] (hk : 3 ≤ k)
    (c : (cycleGraph k).EdgeLabeling α) (i : Fin k) (d : ℕ) :
    (cycleArc hk i d).edgeList.map (c ·) =
      cycleArcColors (fun j ↦ c ⟨s(j, j + 1), cycleGraph_adj_add_one hk j⟩) i d := by
  induction d generalizing i with
  | zero => simp [cycleArc, cycleArcColors]
  | succ d ih => simp [cycleArc, cycleArcColors, ih (i + 1)]

private lemma mod_half_ceil_ne_of_shift {k : ℕ} [NeZero k] (i : Fin k)
    {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < k / 2) :
    i.val % ((k + 1) / 2) ≠ (i + Fin.ofNat k s).val % ((k + 1) / 2) := by
  set m := (k + 1) / 2
  have hi : i.val < k := i.isLt
  have hmod_m : ∀ x : ℕ, x < k → x % m = if x < m then x else x - m := by
    intro x hx
    split_ifs with hxm
    · exact Nat.mod_eq_of_lt hxm
    · have hlt : x - m < m := by omega
      have hadd : x = x - m + m := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hs_lt_k : s < k := by omega
  have hshift : (i + Fin.ofNat k s).val = if i.val + s < k then i.val + s else i.val + s - k := by
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hs_lt_k]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : i.val + s - k < k := by omega
      have hadd : i.val + s = i.val + s - k + k := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  have hshift_lt : (i + Fin.ofNat k s).val < k := (i + Fin.ofNat k s).isLt
  rw [hmod_m i.val hi, hmod_m (i + Fin.ofNat k s).val hshift_lt, hshift]
  split_ifs <;> omega

private lemma nodup_cycleArcColors_mod {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) {d : ℕ}
    (hd : d ≤ k / 2) :
    (cycleArcColors (fun j : Fin k ↦ (⟨j.val % ((k + 1) / 2), Nat.mod_lt _ (by omega)⟩ :
      Fin ((k + 1) / 2))) i d).Nodup := by
  induction d generalizing i with
  | zero => simp [cycleArcColors]
  | succ d ih =>
    rw [cycleArcColors, List.nodup_cons]
    refine ⟨?_, ih (i + 1) (by omega)⟩
    rw [mem_cycleArcColors_iff hk _ (i + 1) d]
    rintro ⟨t, ht, hEq⟩
    rw [fin_add_one_add_ofNat hk i t] at hEq
    exact mod_half_ceil_ne_of_shift i (by omega) (by omega) (congrArg Fin.val hEq).symm

private lemma isRainbow_cycleArc {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) {d : ℕ}
    (hd : d ≤ k / 2) :
    (cycleArc hk i d).IsRainbow (EdgeLabeling.ofSym2 (cycleGraph k) (cycleModSym2Coloring hk)) := by
  rw [Walk.isRainbow_iff, map_edgeList_cycleArc]
  have hcol : (fun j : Fin k ↦ EdgeLabeling.ofSym2 (cycleGraph k) (cycleModSym2Coloring hk)
      ⟨s(j, j + 1), cycleGraph_adj_add_one hk j⟩) =
      fun j : Fin k ↦ ⟨j.val % ((k + 1) / 2), Nat.mod_lt _ (by omega)⟩ := by
    funext j
    simp [cycleModSym2Coloring_add_one hk j]
  rw [hcol]
  exact nodup_cycleArcColors_mod hk i hd

/-- For every `3 ≤ k`, the cycle graph `SimpleGraph.cycleGraph k` is `((k + 1) / 2)`-rainbow-
connected via the periodic modular coloring $e_i \mapsto i \bmod \lfloor (k + 1) / 2 \rfloor$. -/
theorem isKRainbowConnected_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsKRainbowConnected ((k + 1) / 2) := by
  have : NeZero k := ⟨by omega⟩
  rw [isKRainbowConnected_iff_exists_sym2 (by omega)]
  refine ⟨cycleModSym2Coloring hk, fun u v _ ↦ ?_⟩
  have hmin : min (v - u).val (u - v).val ≤ k / 2 := by
    rw [← cycleDist_def]
    exact cycleDist_le_half u v
  rcases le_total (v - u).val (u - v).val with hle | hle
  · have hd : (v - u).val ≤ k / 2 := by omega
    have hEq : u + Fin.ofNat k (v - u).val = v := by
      have hfin : Fin.ofNat k (v - u).val = v - u := by ext; simp
      rw [hfin, add_sub_cancel]
    refine ⟨(cycleArc hk u (v - u).val).copy rfl hEq, ?_⟩
    rw [Walk.isRainbow_copy]
    exact isRainbow_cycleArc hk u hd
  · have hd : (u - v).val ≤ k / 2 := by omega
    have hEq : v + Fin.ofNat k (u - v).val = u := by
      have hfin : Fin.ofNat k (u - v).val = u - v := by ext; simp
      rw [hfin, add_sub_cancel]
    refine ⟨((cycleArc hk v (u - v).val).copy rfl hEq).reverse, ?_⟩
    rw [Walk.isRainbow_reverse_iff, Walk.isRainbow_copy]
    exact isRainbow_cycleArc hk v hd

/-- For every `3 ≤ k`, `(cycleGraph k).rainbowConnectionNumber ≤ (k + 1) / 2`. -/
theorem rainbowConnectionNumber_cycleGraph_le {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber ≤ (((k + 1) / 2 : ℕ) : ℕ∞) :=
  (isKRainbowConnected_cycleGraph hk).rainbowConnectionNumber_le

private lemma edgeList_eq_cycleArc_of_length_le_aux {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ∀ {d : ℕ}, 2 * d < k → ∀ {i j : Fin k} (p : (cycleGraph k).Walk i j),
      j = i + Fin.ofNat k d → p.length ≤ d → p.edgeList = (cycleArc hk i d).edgeList
  | 0, _, i, _, p, _, hp => by
    have hnil : p.Nil := Walk.length_eq_zero_iff.mp (Nat.le_zero.mp hp)
    simp [cycleArc, Walk.edgeList_eq_nil.mpr hnil]
  | d + 1, hd, i, j, p, hj, hp => by
    cases p with
    | nil =>
      exfalso
      have h0 : Fin.ofNat k (d + 1) = 0 := by simpa using hj.symm
      have hv := congrArg Fin.val h0
      simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : d + 1 < k)] at hv
      omega
    | @cons _ w _ hadj q =>
      rw [Walk.length_cons] at hp
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hprev
      · have hEq : j = i + 1 + Fin.ofNat k d := hj.trans (fin_add_one_add_ofNat hk i d).symm
        have hq : q.edgeList = (cycleArc hk (i + 1) d).edgeList :=
          edgeList_eq_cycleArc_of_length_le_aux hk (by omega) q hEq (Nat.le_of_succ_le_succ hp)
        simp [cycleArc, hq]
      · exfalso
        have hdist : (cycleGraph k).dist w j ≤ d :=
          (dist_le q).trans (Nat.le_of_succ_le_succ hp)
        rw [hj, dist_cycleGraph_eq, cycleDist_def, hprev,
          fin_add_one_add_ofNat hk w (d + 1)] at hdist
        have hlt : d + 2 < k := by omega
        have h1 : (w + Fin.ofNat k (d + 2) - w).val = d + 2 := by
          rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
        have h2 : (w - (w + Fin.ofNat k (d + 2))).val = k - (d + 2) := by
          have hsub : w - (w + Fin.ofNat k (d + 2)) = -Fin.ofNat k (d + 2) := by abel
          have hne0 : Fin.ofNat k (d + 2) ≠ 0 := by
            intro h0
            have hv := congrArg Fin.val h0
            simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hlt] at hv
            omega
          rw [hsub, Fin.val_neg]
          simp only [hne0, ↓reduceIte, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
        rw [h1, h2] at hdist
        omega

/-- For every `2 ≤ m`, the odd cycle `SimpleGraph.cycleGraph (2 * m + 1)` is not
`m`-rainbow-connected. -/
theorem not_isKRainbowConnected_cycleGraph_odd {m : ℕ} (hm : 2 ≤ m) :
    ¬ (cycleGraph (2 * m + 1)).IsKRainbowConnected m := by
  obtain ⟨d₁, rfl⟩ : ∃ d₁, m = d₁ + 2 := ⟨m - 2, by omega⟩
  let m' := d₁ + 2
  let k := 2 * m' + 1
  rintro ⟨c, hc⟩
  have hk : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  let col : Fin k → Fin m' := fun i ↦ c ⟨s(i, i + 1), cycleGraph_adj_add_one hk i⟩
  have hnd : ∀ i : Fin k, (cycleArcColors col i m').Nodup := by
    intro i
    obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hc i (i + Fin.ofNat k m')
    have hplen : p.length ≤ m' := by simpa using hp.length_le_card_of_fintype
    have hedge : p.edgeList = (cycleArc hk i m').edgeList :=
      edgeList_eq_cycleArc_of_length_le_aux hk (by omega) p rfl hplen
    have hmap : p.edgeList.map (c ·) = cycleArcColors col i m' := by
      rw [hedge, map_edgeList_cycleArc]
    exact hmap ▸ Walk.isRainbow_iff.mp hp
  have hmem_all : ∀ (i : Fin k) (x : Fin m'), x ∈ cycleArcColors col i m' := by
    intro i x
    have hcard : (cycleArcColors col i m').toFinset.card = Fintype.card (Fin m') := by
      rw [List.toFinset_card_of_nodup (hnd i), length_cycleArcColors, Fintype.card_fin]
    have huniv : (cycleArcColors col i m').toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
  have hshift : ∀ i : Fin k, col (i + Fin.ofNat k m') = col i := by
    intro i
    have hLi : cycleArcColors col i m' = col i :: cycleArcColors col (i + 1) (d₁ + 1) := rfl
    have hLi1 : cycleArcColors col (i + 1) m' =
        cycleArcColors col (i + 1) (d₁ + 1) ++ [col (i + Fin.ofNat k m')] := by
      change cycleArcColors col (i + 1) ((d₁ + 1) + 1) = _
      rw [cycleArcColors_succ_snoc hk col (i + 1) (d₁ + 1), fin_add_one_add_ofNat hk i (d₁ + 1)]
    have hnd1 := hnd (i + 1)
    rw [hLi1, List.nodup_append'] at hnd1
    have hnotmem : col (i + Fin.ofNat k m') ∉ cycleArcColors col (i + 1) (d₁ + 1) :=
      fun hm' ↦ hnd1.2.2 hm' (List.mem_singleton_self _)
    have hmem := hmem_all i (col (i + Fin.ofNat k m'))
    rw [hLi, List.mem_cons] at hmem
    exact hmem.resolve_right hnotmem
  have hstep : ∀ i : Fin k, col (i + 1) = col i := by
    intro i
    have htwice : i + 1 + Fin.ofNat k m' + Fin.ofNat k m' = i := by
      have hzero : (1 : Fin k) + Fin.ofNat k m' + Fin.ofNat k m' = 0 := by
        have h1k : 1 < k := by omega
        have hmk : m' < k := by omega
        ext
        simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat, Fin.val_zero,
          Nat.mod_eq_of_lt h1k, Nat.mod_eq_of_lt hmk]
        have hsum : (1 + m') % k + m' = k := by
          rw [Nat.mod_eq_of_lt (by omega : 1 + m' < k)]
          omega
        rw [hsum, Nat.mod_self]
      calc
        i + 1 + Fin.ofNat k m' + Fin.ofNat k m'
          = i + ((1 : Fin k) + Fin.ofNat k m' + Fin.ofNat k m') := by abel
        _ = i + 0 := by rw [hzero]
        _ = i := add_zero i
    calc
      col (i + 1) = col (i + 1 + Fin.ofNat k m') := (hshift (i + 1)).symm
      _ = col (i + 1 + Fin.ofNat k m' + Fin.ofNat k m') := (hshift (i + 1 + Fin.ofNat k m')).symm
      _ = col i := congrArg col htwice
  have hnd0 : (col 0 :: col (0 + 1) :: cycleArcColors col (0 + 1 + 1) d₁).Nodup := hnd 0
  rw [List.nodup_cons] at hnd0
  exact hnd0.1 (List.mem_cons.mpr (Or.inl (hstep 0).symm))

/-- The triangle `SimpleGraph.cycleGraph 3` has rainbow connection number `1`. -/
theorem rainbowConnectionNumber_cycleGraph_three :
    (cycleGraph 3).rainbowConnectionNumber = 1 := by
  rw [cycleGraph_three_eq_top]
  exact rainbowConnectionNumber_top_fin_three

/-- Exact rainbow connection number of `SimpleGraph.cycleGraph k` for every `4 ≤ k`:
`(cycleGraph k).rainbowConnectionNumber = (k + 1) / 2`. -/
theorem rainbowConnectionNumber_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber = (((k + 1) / 2 : ℕ) : ℕ∞) := by
  refine le_antisymm (rainbowConnectionNumber_cycleGraph_le (by omega)) ?_
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hhalf : (2 * m + 1) / 2 = (2 * m) / 2 := by omega
    rw [hhalf, ← ediam_cycleGraph_eq (2 * m)]
    exact ediam_le_rainbowConnectionNumber (cycleGraph (2 * m))
  · have hm : 2 ≤ m := by omega
    have hhalf : (((2 * m + 1 + 1) / 2 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by
      have : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hhalf]
    exact add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected
      (not_isKRainbowConnected_cycleGraph_odd hm)

/-- Natural-number rainbow connection number of `SimpleGraph.cycleGraph k` for `4 ≤ k`. -/
theorem toNat_rainbowConnectionNumber_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber.toNat = (k + 1) / 2 := by
  rw [rainbowConnectionNumber_cycleGraph hk, ENat.toNat_natCast]

/-- Unified exact formula for `(cycleGraph k).rainbowConnectionNumber` across all `3 ≤ k`:
`1` when `k = 3`, and `(k + 1) / 2` when `4 ≤ k`. -/
theorem rainbowConnectionNumber_cycleGraph_eq_ite {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber =
      if k = 3 then 1 else (((k + 1) / 2 : ℕ) : ℕ∞) := by
  split_ifs with h3
  · subst h3
    exact rainbowConnectionNumber_cycleGraph_three
  · exact rainbowConnectionNumber_cycleGraph (by omega)

/-- For every `3 ≤ k`, `(cycleGraph k).rainbowConnectionNumber ≤ (cycleGraph k).diam + 1`. -/
theorem rainbowConnectionNumber_cycleGraph_le_diam_add_one {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber ≤ ((cycleGraph k).diam : ℕ∞) + 1 := by
  refine (rainbowConnectionNumber_cycleGraph_le hk).trans ?_
  rw [diam_cycleGraph_eq, ← Nat.cast_add_one, Nat.cast_le]
  omega

/-- Natural-number form: for every `3 ≤ k`,
`(cycleGraph k).rainbowConnectionNumber.toNat ≤ (cycleGraph k).diam + 1`. -/
theorem toNat_rainbowConnectionNumber_cycleGraph_le_diam_add_one {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).rainbowConnectionNumber.toNat ≤ (cycleGraph k).diam + 1 := by
  have h := ENat.toNat_le_toNat (rainbowConnectionNumber_cycleGraph_le_diam_add_one hk) (by simp)
  rwa [← Nat.cast_add_one, ENat.toNat_natCast] at h

end CycleGraph

/-! ### Complete Bipartite Graphs $K_{2, n}$ -/

section CompleteBipartite

private def bipSym2Coloring {n k : ℕ} (hk : 0 < k) (f : Fin 2 → Fin n → Fin k) :
    Sym2 (Fin 2 ⊕ Fin n) → Fin k :=
  Sym2.lift ⟨fun u v ↦
    match u, v with
    | .inl r, .inr j => f r j
    | .inr j, .inl r => f r j
    | _, _ => ⟨0, hk⟩,
    fun u v ↦ by cases u <;> cases v <;> rfl⟩

@[simp]
private lemma bipSym2Coloring_inl_inr {n k : ℕ} (hk : 0 < k) (f : Fin 2 → Fin n → Fin k)
    (r : Fin 2) (j : Fin n) :
    bipSym2Coloring hk f s(.inl r, .inr j) = f r j := rfl

@[simp]
private lemma bipSym2Coloring_inr_inl {n k : ℕ} (hk : 0 < k) (f : Fin 2 → Fin n → Fin k)
    (j : Fin n) (r : Fin 2) :
    bipSym2Coloring hk f s(.inr j, .inl r) = f r j := rfl

/-- For every `1 ≤ n`, the complete bipartite graph
`SimpleGraph.completeBipartiteGraph (Fin 2) (Fin n)` is `4`-rainbow-connected. -/
theorem isKRainbowConnected_completeBipartiteGraph_fin_two_four {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected 4 := by
  let f₄ : Fin 2 → Fin n → Fin 4 := fun r j ↦
    if j.val = 0 then
      if r.val = 0 then 0 else 1
    else
      if r.val = 0 then 2 else 3
  rw [isKRainbowConnected_iff_exists_sym2 (by decide)]
  refine ⟨bipSym2Coloring (by decide) f₄, fun u v huv ↦ ?_⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hadj_lr : ∀ (r : Fin 2) (j : Fin n),
      (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inl r) (.inr j) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  have hadj_rl : ∀ (j : Fin n) (r : Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inr j) (.inl r) := fun _ _ ↦ Or.inr ⟨rfl, rfl⟩
  cases u with
  | inl r₁ =>
    cases v with
    | inr j => exact ⟨(hadj_lr r₁ j).toWalk, Walk.isRainbow_toWalk _ _⟩
    | inl r₂ =>
      have hr : r₁ ≠ r₂ := fun h ↦ huv (congrArg Sum.inl h)
      refine ⟨Walk.cons (hadj_lr r₁ j₀) (hadj_rl j₀ r₂).toWalk,
        (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
      change f₄ r₁ j₀ ≠ f₄ r₂ j₀
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [f₄, j₀]
  | inr j₁ =>
    cases v with
    | inl r => exact ⟨(hadj_rl j₁ r).toWalk, Walk.isRainbow_toWalk _ _⟩
    | inr j₂ =>
      have hj : j₁ ≠ j₂ := fun h ↦ huv (congrArg Sum.inr h)
      by_cases hj₁ : j₁.val = 0
      · have hj₂ : j₂.val ≠ 0 := fun h ↦ hj (Fin.ext (hj₁.trans h.symm))
        refine ⟨Walk.cons (hadj_rl j₁ 0) (hadj_lr 0 j₂).toWalk,
          (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
        change f₄ 0 j₁ ≠ f₄ 0 j₂
        simp [f₄, hj₁, hj₂]
      · by_cases hj₂ : j₂.val = 0
        · refine ⟨Walk.cons (hadj_rl j₁ 0) (hadj_lr 0 j₂).toWalk,
            (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
          change f₄ 0 j₁ ≠ f₄ 0 j₂
          simp [f₄, hj₁, hj₂]
        · let p : (completeBipartiteGraph (Fin 2) (Fin n)).Walk (.inr j₁) (.inr j₂) :=
            Walk.cons (hadj_rl j₁ 0)
              (Walk.cons (hadj_lr 0 j₀)
                (Walk.cons (hadj_rl j₀ 1) (hadj_lr 1 j₂).toWalk))
          refine ⟨p, ?_⟩
          rw [Walk.isRainbow_iff]
          have hlist : p.edgeList.map
              (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin n))
                (bipSym2Coloring (by decide) f₄) ·) = ([2, 0, 1, 3] : List (Fin 4)) := by
            simp [p, Adj.toWalk, f₄, j₀, hj₁, hj₂]
          rw [hlist]
          decide

/-- For every `1 ≤ n`, `(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber ≤ 4`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two_le_four {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber ≤ 4 :=
  (isKRainbowConnected_completeBipartiteGraph_fin_two_four hn).rainbowConnectionNumber_le

private lemma not_isKRainbowConnected_completeBipartiteGraph_of_sq_lt
    {n k : ℕ} (hk : k ≤ 3) (hn : k ^ 2 < n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected k := by
  rintro ⟨c, hc⟩
  have hadj : ∀ (r : Fin 2) (j : Fin n),
      (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inl r) (.inr j) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  let pair : Fin n → Fin k × Fin k :=
    fun j ↦ (c ⟨s(.inl 0, .inr j), hadj 0 j⟩, c ⟨s(.inl 1, .inr j), hadj 1 j⟩)
  have hcard : Fintype.card (Fin k × Fin k) < Fintype.card (Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    linarith [sq k]
  obtain ⟨j₁, j₂, hj, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc (Sum.inr_injective.ne hj)
  have hlen : p.length ≤ 3 := (hp.length_le_card_of_fintype.trans_eq (Fintype.card_fin k)).trans hk
  cases p with
  | nil => exact hj rfl
  | @cons _ v₁ _ h₁ q₁ =>
    cases v₁ with
    | inr _ => simp at h₁
    | inl r =>
      cases q₁ with
      | @cons _ v₂ _ h₂ q₂ =>
        cases v₂ with
        | inl _ => simp at h₂
        | inr j' =>
          cases q₂ with
          | nil =>
            have hne := (Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mp hp
            have he₁ : (⟨s(.inr j₁, .inl r), h₁⟩ :
                (completeBipartiteGraph (Fin 2) (Fin n)).edgeSet) =
                ⟨s(.inl r, .inr j₁), hadj r j₁⟩ := Subtype.ext Sym2.eq_swap
            fin_cases r
            · exact hne (he₁.symm ▸ congrArg Prod.fst hpair)
            · exact hne (he₁.symm ▸ congrArg Prod.snd hpair)
          | @cons _ v₃ _ h₃ q₃ =>
            cases v₃ with
            | inr _ => simp at h₃
            | inl _ =>
              cases q₃ with
              | cons _ _ =>
                simp only [Walk.length_cons] at hlen
                omega

/-- For every `5 ≤ n`, `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin n)` is not
`2`-rainbow-connected. -/
theorem not_isKRainbowConnected_completeBipartiteGraph_fin_two_two {n : ℕ} (hn : 5 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected 2 :=
  not_isKRainbowConnected_completeBipartiteGraph_of_sq_lt (by decide) (by omega)

/-- For every `10 ≤ n`, `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin n)` is not
`3`-rainbow-connected. -/
theorem not_isKRainbowConnected_completeBipartiteGraph_fin_two_three {n : ℕ} (hn : 10 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected 3 :=
  not_isKRainbowConnected_completeBipartiteGraph_of_sq_lt (by decide) (by omega)

/-- Exact rainbow connection number of $K_{2, n}$ for `10 ≤ n`:
`(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 4`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two {n : ℕ} (hn : 10 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 4 := by
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_completeBipartiteGraph_fin_two_four (by omega),
    not_isKRainbowConnected_completeBipartiteGraph_fin_two_three hn⟩

/-- Natural-number form: for `10 ≤ n`,
`(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber.toNat = 4`. -/
theorem toNat_rainbowConnectionNumber_completeBipartiteGraph_fin_two {n : ℕ} (hn : 10 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber.toNat = 4 := by
  rw [rainbowConnectionNumber_completeBipartiteGraph_fin_two hn]
  rfl

/-- Exact rainbow connection number of `SimpleGraph.completeBipartiteGraph α β` for arbitrary finite
types `α`, `β` with `Fintype.card α = 2` and `10 ≤ Fintype.card β`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_of_card_eq_two {α β : Type*}
    [Fintype α] [Fintype β] (hα : Fintype.card α = 2) (hβ : 10 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).rainbowConnectionNumber = 4 := by
  let eα : α ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hα])
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  exact (completeBipartiteGraphCongr eα eβ).rainbowConnectionNumber_eq.trans
    (rainbowConnectionNumber_completeBipartiteGraph_fin_two hβ)

/-- Any simple graph `G` isomorphic to `SimpleGraph.completeBipartiteGraph α β` with
`Fintype.card α = 2` and `10 ≤ Fintype.card β` has rainbow connection number `4`. -/
theorem Iso.rainbowConnectionNumber_eq_four_of_completeBipartiteGraph {V α β : Type*}
    [Fintype α] [Fintype β] {G : SimpleGraph V} (e : G ≃g completeBipartiteGraph α β)
    (hα : Fintype.card α = 2) (hβ : 10 ≤ Fintype.card β) :
    G.rainbowConnectionNumber = 4 :=
  e.rainbowConnectionNumber_eq.trans
    (rainbowConnectionNumber_completeBipartiteGraph_of_card_eq_two hα hβ)

private lemma isKRainbowConnected_completeBipartiteGraph_of_le_sq
    {n k : ℕ} (hk : 2 ≤ k) (hn₁ : 1 ≤ n) (hn₂ : n ≤ k ^ 2) :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsKRainbowConnected k := by
  have hk0 : 0 < k := by omega
  have hsq_pos : 0 < k * k := Nat.mul_pos hk0 hk0
  let q : Fin n → ℕ := fun j ↦ (j.val + 1) % (k * k)
  have hdiv_lt : ∀ j : Fin n, q j / k < k := fun j ↦
    Nat.div_lt_of_lt_mul (Nat.mod_lt (j.val + 1) hsq_pos)
  let fk : Fin 2 → Fin n → Fin k := fun r j ↦
    if r.val = 0 then ⟨q j / k, hdiv_lt j⟩ else ⟨q j % k, Nat.mod_lt _ hk0⟩
  rw [isKRainbowConnected_iff_exists_sym2 hk0]
  refine ⟨bipSym2Coloring hk0 fk, fun u v huv ↦ ?_⟩
  let j₀ : Fin n := ⟨0, hn₁⟩
  have hadj_lr : ∀ (r : Fin 2) (j : Fin n),
      (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inl r) (.inr j) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  have hadj_rl : ∀ (j : Fin n) (r : Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inr j) (.inl r) := fun _ _ ↦ Or.inr ⟨rfl, rfl⟩
  cases u with
  | inl r₁ =>
    cases v with
    | inr j => exact ⟨(hadj_lr r₁ j).toWalk, Walk.isRainbow_toWalk _ _⟩
    | inl r₂ =>
      have hr : r₁ ≠ r₂ := fun h ↦ huv (congrArg Sum.inl h)
      refine ⟨Walk.cons (hadj_lr r₁ j₀) (hadj_rl j₀ r₂).toWalk,
        (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
      change fk r₁ j₀ ≠ fk r₂ j₀
      have h1lt : 1 < k * k := by nlinarith
      have hqj₀ : q j₀ = 1 := by simp [q, j₀, Nat.mod_eq_of_lt h1lt]
      have hd0 : q j₀ / k = 0 := by rw [hqj₀]; exact Nat.div_eq_of_lt hk
      have hm0 : q j₀ % k = 1 := by rw [hqj₀]; exact Nat.mod_eq_of_lt hk
      intro hEq
      have hv : (fk r₁ j₀).val = (fk r₂ j₀).val := congrArg Fin.val hEq
      fin_cases r₁ <;> fin_cases r₂
      · exact hr rfl
      · dsimp [fk] at hv; omega
      · dsimp [fk] at hv; omega
      · exact hr rfl
  | inr j₁ =>
    cases v with
    | inl r => exact ⟨(hadj_rl j₁ r).toWalk, Walk.isRainbow_toWalk _ _⟩
    | inr j₂ =>
      have hj : j₁ ≠ j₂ := fun h ↦ huv (congrArg Sum.inr h)
      have hn_mul : n ≤ k * k := by simpa [sq] using hn₂
      have hq_ne : q j₁ ≠ q j₂ := by
        intro hEq
        have hj₁_lt : j₁.val < n := j₁.isLt
        have hj₂_lt : j₂.val < n := j₂.isLt
        have hmod : ∀ a : ℕ, 1 ≤ a → a ≤ k * k → a % (k * k) = if a < k * k then a else 0 := by
          intro a _ ha₂
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have heq : a = k * k := by omega
            simp [heq]
        have h1 := hmod (j₁.val + 1) (by omega) (by omega)
        have h2 := hmod (j₂.val + 1) (by omega) (by omega)
        dsimp only [q] at hEq
        rw [h1, h2] at hEq
        apply hj
        ext
        split_ifs at hEq <;> omega
      by_cases hdiv : q j₁ / k ≠ q j₂ / k
      · refine ⟨Walk.cons (hadj_rl j₁ 0) (hadj_lr 0 j₂).toWalk,
          (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
        change fk 0 j₁ ≠ fk 0 j₂
        intro hEq
        exact hdiv (congrArg Fin.val hEq)
      · push Not at hdiv
        have hmod_ne : q j₁ % k ≠ q j₂ % k := by
          intro hmod
          apply hq_ne
          rw [← Nat.div_add_mod (q j₁) k, ← Nat.div_add_mod (q j₂) k, hdiv, hmod]
        refine ⟨Walk.cons (hadj_rl j₁ 1) (hadj_lr 1 j₂).toWalk,
          (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
        change fk 1 j₁ ≠ fk 1 j₂
        intro hEq
        exact hmod_ne (congrArg Fin.val hEq)

/-- For `n = 0`, `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin 0)` is disconnected and has
rainbow connection number `⊤`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two_zero :
    (completeBipartiteGraph (Fin 2) (Fin 0)).rainbowConnectionNumber = ⊤ := by
  refine rainbowConnectionNumber_eq_top_of_not_preconnected fun hpre ↦ ?_
  obtain ⟨p⟩ := hpre (.inl 0) (.inl 1)
  cases p with
  | @cons _ w _ hadj _ =>
    cases w with
    | inl _ => simp at hadj
    | inr j => exact j.elim0

/-- For `1 ≤ n ≤ 4`, `(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 2`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two_eq_two {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ 4) :
    (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  refine ⟨isKRainbowConnected_completeBipartiteGraph_of_le_sq (by decide) hn₁ hn₂, ?_⟩
  rw [isKRainbowConnected_one_iff]
  intro htop
  have hadj : (completeBipartiteGraph (Fin 2) (Fin n)).Adj (.inl 0) (.inl 1) := by
    rw [htop, top_adj]
    exact Sum.inl_injective.ne (by decide : (0 : Fin 2) ≠ 1)
  simp at hadj

/-- For `5 ≤ n ≤ 9`, `(completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two_eq_three {n : ℕ}
    (hn₁ : 5 ≤ n) (hn₂ : n ≤ 9) :
    (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_completeBipartiteGraph_of_le_sq (by decide) (by omega) hn₂,
    not_isKRainbowConnected_completeBipartiteGraph_fin_two_two hn₁⟩

/-- Sharpness witness for the `10 ≤ n` threshold: $K_{2, 9}$ is `3`-rainbow-connected. -/
theorem isKRainbowConnected_completeBipartiteGraph_fin_two_nine_three :
    (completeBipartiteGraph (Fin 2) (Fin 9)).IsKRainbowConnected 3 :=
  isKRainbowConnected_completeBipartiteGraph_of_le_sq (by decide) (by decide) (by decide)

/-- Sharpness witness for `rainbowConnectionNumber_completeBipartiteGraph_fin_two`:
`(completeBipartiteGraph (Fin 2) (Fin 9)).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_two_nine :
    (completeBipartiteGraph (Fin 2) (Fin 9)).rainbowConnectionNumber = 3 :=
  rainbowConnectionNumber_completeBipartiteGraph_fin_two_eq_three (by decide) (by decide)

end CompleteBipartite

end SimpleGraph
