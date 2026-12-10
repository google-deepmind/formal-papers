/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Two antipath arguments

The descent for diamonds applies two results in the complement to an antipath whose internal
vertices have neighbours in a connected set `T` while its ends may not. This file states both forms
once. It also shows how a diamond with an extra edge gives a square of smaller height.

## Main results

* `exists_adj_end_of_odd_antipath`: an end with a neighbour in `T`
* `antipath_length_three_and_odd_path`: the short case
* `isYSquare_union_of_isYDiamond`: a diamond gives a square

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `Ḡ`-anticonnectedness is `G`-connectedness. -/
private theorem anticonnected_compl {G : SimpleGraph V} {S : Set V} (h : ConnectedSet G S) :
    AnticonnectedSet Gᶜ S := by
  unfold AnticonnectedSet
  rwa [compl_compl]

omit [Fintype V] [DecidableEq V] in
/-- Being `Ḡ`-complete to `S` means being distinct from and nonadjacent to every vertex
of `S`. -/
private theorem vertexComplete_compl_iff {G : SimpleGraph V} {v : V} {S : Set V} :
    VertexComplete Gᶜ v S ↔ ∀ s ∈ S, v ≠ s ∧ ¬ G.Adj v s := by
  constructor
  · intro h s hs
    have h2 := h s hs
    rw [SimpleGraph.compl_adj] at h2
    exact h2
  · intro h s hs
    rw [SimpleGraph.compl_adj]
    exact h s hs

omit [DecidableEq V] [Fintype V] in
/-- Only the ends of the antipath can be `Ḡ`-complete to `T`, and they are `G`-adjacent, so
there is no `T`-complete edge of `Ḡ` inside the antipath. -/
private theorem noedge [Finite V] {G : SimpleGraph V} {T : Set V} {Q : List V} {u v : V}
    (hQ : IsAntipathFrom G Q u v) (huvadj : G.Adj u v)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) :
    ¬ ∃ a ∈ Q, ∃ b ∈ Q, EdgeComplete Gᶜ T a b := by
  classical
  have := Fintype.ofFinite V
  have hQp : IsPathFrom Gᶜ Q u v := hQ
  have hends : ∀ w ∈ Q, VertexComplete Gᶜ w T → w = u ∨ w = v := by
    intro w hw hwC
    by_cases h1 : w = u
    · exact Or.inl h1
    by_cases h2 : w = v
    · exact Or.inr h2
    exfalso
    obtain ⟨a, ha, hadj⟩ := hintT w
      ((mem_interior_iff_of_pathFrom hQp).mpr ⟨hw, h1, h2⟩)
    exact (vertexComplete_compl_iff.mp hwC a ha).2 hadj
  rintro ⟨a, ha, b, hb, hadj, haC, hbC⟩
  rcases hends a ha haC with rfl | rfl <;> rcases hends b hb hbC with hb' | hb'
  · exact Gᶜ.irrefl (hb' ▸ hadj)
  · rw [hb', SimpleGraph.compl_adj] at hadj
    exact hadj.2 huvadj
  · rw [hb', SimpleGraph.compl_adj] at hadj
    exact hadj.2 huvadj.symm
  · exact Gᶜ.irrefl (hb' ▸ hadj)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, `T` connected, and `z ∉ T` with no neighbour in `T`. Let `Q` be an odd
antipath off `T` between adjacent vertices `u` and `v`, whose internal vertices all have neighbours
in `T` and are adjacent to `z`. Then `u` or `v` has a neighbour in `T`. -/
theorem exists_adj_end_of_odd_antipath [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {T : Set V} (hTcon : ConnectedSet G T) (hzT : z ∉ T)
    (hzTnadj : ∀ a ∈ T, ¬ G.Adj z a)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (hQT : ∀ w ∈ Q, w ∉ T)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a)
    (hintz : ∀ w ∈ interior Q, G.Adj z w) :
    (∃ a ∈ T, G.Adj u a) ∨ (∃ a ∈ T, G.Adj v a) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hv⟩ := hcon
  have hQp : IsPathFrom Gᶜ Q u v := hQ
  obtain ⟨humem, hvmem⟩ := isPathFrom_ends_mem hQp
  have huC : VertexComplete Gᶜ u T :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hQT u humem (h ▸ ha), hu a ha⟩
  have hvC : VertexComplete Gᶜ v T :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hQT v hvmem (h ▸ ha), hv a ha⟩
  have hzC : VertexComplete Gᶜ z T :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hzT (h ▸ ha), hzTnadj a ha⟩
  obtain ⟨w, hwint, hzw⟩ :=
    exists_interior_adj_of_vertexComplete Gᶜ hBerge.compl
      T (anticonnected_compl hTcon) Q u v hQp hQT hodd huC hvC
      (noedge hQ huvadj hintT) z hzC
  rw [SimpleGraph.compl_adj] at hzw
  exact hzw.2 (hintz w hwint)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅` and `T` connected. Let `Q` be an odd antipath off `T` between adjacent
vertices `u` and `v`, where `u` and `v` have no neighbours in `T` and every internal vertex does.
Then `Q` has length three, and its two internal vertices are joined by an odd path with interior in
`T`. -/
theorem antipath_length_three_and_odd_path [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {T : Set V} (hTcon : ConnectedSet G T)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (hQT : ∀ w ∈ Q, w ∉ T)
    (huT : ∀ a ∈ T, ¬ G.Adj u a) (hvT : ∀ a ∈ T, ¬ G.Adj v a)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) :
    pathLength Q = 3 ∧ ∃ c d : V, interior Q = [c, d] ∧
      ∃ P : List V, IsPathFrom G P c d ∧ Odd (pathLength P) ∧
        ∀ y ∈ interior P, y ∈ T := by
  classical
  have := Fintype.ofFinite V
  have hQp : IsPathFrom Gᶜ Q u v := hQ
  obtain ⟨humem, hvmem⟩ := isPathFrom_ends_mem hQp
  have huC : VertexComplete Gᶜ u T :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hQT u humem (h ▸ ha), huT a ha⟩
  have hvC : VertexComplete Gᶜ v T :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hQT v hvmem (h ▸ ha), hvT a ha⟩
  have hXP : T ⊆ {w : V | w ∈ Q}ᶜ := fun a ha hmem => hQT a hmem ha
  rcases complete_edge_or_short_of_odd_path Gᶜ
      (inF5_compl.mpr hF5) Q u v hQp hodd T hXP
      (anticonnected_compl hTcon) huC hvC with h1 | h2
  · exact absurd h1 (noedge hQ huvadj hintT)
  · obtain ⟨hlen, c, d, hcd, P, hP, hPodd, hPint⟩ := h2
    exact ⟨hlen, c, d, hcd, P, isAntipathFrom_compl.mp hP, hPodd, hPint⟩

omit [DecidableEq V] [Fintype V] in
/-- In the same setting, the antipath `Q` has length three. -/
theorem antipath_length_three_of_odd [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {T : Set V} (hTcon : ConnectedSet G T)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (hQT : ∀ w ∈ Q, w ∉ T)
    (huT : ∀ a ∈ T, ¬ G.Adj u a) (hvT : ∀ a ∈ T, ¬ G.Adj v a)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) :
    pathLength Q = 3 :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  (antipath_length_three_and_odd_path hF5 hTcon hQ hodd huvadj hQT huT hvT hintT).1

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`. Suppose `x_{t−1}` is adjacent to `x_{t−2}` and
has no neighbour in `A_{t−3}`, and some vertex of `A_{t−2}` adjacent to `x_{t−1}` has a neighbour in
`A_{t−3}`. Then `x₀, …, x_{t−1}` is a `Y ∪ {x_t}`-square of height `t − 1`. -/
theorem isYSquare_union_of_isYDiamond [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hadj : G.Adj (x (t - 1)) (x (t - 2)))
    (hno : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    (hq : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj a (x (t - 1)) ∧
      ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj a b) :
    IsYSquare G z A₀ x (t - 1) (Y ∪ {x t}) := by
  classical
  have := Fintype.ofFinite V
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, ht3, hXc, hA⟩ := hd
  obtain ⟨-, hinj, hout, -, -, -, -⟩ := id hws
  have h1 : t - 1 - 1 = t - 2 := by omega
  have h2 : t - 1 - 2 = t - 3 := by omega
  refine ⟨wheelSystem_truncate hws (by omega) (by omega), ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · exact hYne.mono Set.subset_union_left
  · exact anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC
  · rintro (hz | hz)
    · exact hzY hz
    · rw [Set.mem_singleton_iff] at hz
      exact (hout t le_rfl).2 hz.symm
  · rintro i hi (hy | hy)
    · exact hxY i (by omega) hy
    · rw [Set.mem_singleton_iff] at hy
      have := hinj i (by omega) t le_rfl hy
      omega
  · intro i hi y hy
    rcases hy with hy | hy
    · exact hVC i (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact (hXc (x i) (mem_wheelSystemX.2 ⟨i, by omega, rfl⟩)).symm
  · intro hcon
    exact hnonadj (hcon (x t) (Or.inr rfl)).symm
  · rw [h1]; exact hadj
  · rw [h2]; exact hno
  · rw [h1, h2]; exact hq

end PaperLib.PerfectGraph
