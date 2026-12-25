/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import Mathlib.Tactic.TypeStar

/-!
# The clique number of a set of vertices

For a set `X` of vertices, `ω(X)` is the clique number of the subgraph induced on `X`. This file
links cliques of `G` inside `X` with cliques of the induced subgraph, shows that `ω` is monotone,
and shows that a perfect graph can be coloured with `ω` colours.

## Main results

* `cliqueNum_induce_mono`: `ω` is monotone
* `cliqueNum_induce_union_le`: `ω(X ∪ Y) ≤ ω(X) + ω(Y)`
* `cliqueNum_induce_union_le_of_adj`: a bound on `ω(X ∪ Y)` when only some vertices of `X` and `Y`
  have neighbours in the other set
* `add_cliqueNum_induce_le_of_complete`: `ω(X) + ω(Y) ≤ ω(X ∪ Y)` if `X` is complete to `Y`
* `colorable_cliqueNum_of_isPerfect`: a perfect graph is `ω`-colourable
* `cliqueNum_le_ncard_of_colouring`: vertices with colours in a set `T` have clique number at most
  `|T|`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A clique of `G` all of whose vertices lie in `X` is no bigger than
`ω(X) = (G.induce X).cliqueNum`. -/
theorem card_le_cliqueNum_induce {V : Type*} [Finite V]
    (G : SimpleGraph V) {X : Set V} {K : Finset V}
    (hKX : (↑K : Set V) ⊆ X) (hK : G.IsClique (↑K : Set V)) :
    K.card ≤ (G.induce X).cliqueNum := by
  classical
  have h : (G.induce X).IsNClique K.card (K.subtype (· ∈ X)) := by
    rw [SimpleGraph.isNClique_induce_iff, Finset.subtype_map_of_mem hKX]
    exact ⟨hK, rfl⟩
  exact h.card_eq ▸ h.isClique.card_le_cliqueNum

/-- The bound of `card_le_cliqueNum_induce` is attained: there is a clique of `G` inside `X` with
exactly `ω(X)` vertices. -/
theorem exists_clique_card_eq_cliqueNum {V : Type*}
    (G : SimpleGraph V) (X : Set V) :
    ∃ K : Finset V, (↑K : Set V) ⊆ X ∧ G.IsClique (↑K : Set V) ∧
      K.card = (G.induce X).cliqueNum := by
  obtain ⟨s, hs⟩ := (G.induce X).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_induce_iff] at hs
  exact ⟨_, Finset.map_subtype_subset s, hs.isClique, hs.card_eq⟩

/-- If `X ⊆ Y`, then `ω(X) ≤ ω(Y)`, where `ω(X)` is the clique number of the subgraph induced on
`X`. -/
theorem cliqueNum_induce_mono {V : Type*} [Finite V]
    (G : SimpleGraph V) {X Y : Set V} (hXY : X ⊆ Y) :
    (G.induce X).cliqueNum ≤ (G.induce Y).cliqueNum := by
  obtain ⟨K, hKX, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G X
  exact hcard ▸ card_le_cliqueNum_induce G (hKX.trans hXY) hK

/-- The clique number of `X ∪ Y` is at most `ω(X) + ω(Y)`. -/
theorem cliqueNum_induce_union_le {V : Type*} [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    (G.induce (X ∪ Y)).cliqueNum ≤ (G.induce X).cliqueNum + (G.induce Y).cliqueNum := by
  classical
  obtain ⟨K, hKXY, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G (X ∪ Y)
  rw [← hcard, ← Finset.card_filter_add_card_filter_not (s := K) (· ∈ X)]
  refine Nat.add_le_add (card_le_cliqueNum_induce G (fun x hx => ?_) (hK.subset ?_))
    (card_le_cliqueNum_induce G (fun x hx => ?_) (hK.subset ?_))
  · exact (Finset.mem_filter.mp hx).2
  · exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
  · exact (hKXY (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2
  · exact Finset.coe_subset.mpr (Finset.filter_subset _ _)

/-- Let `X` and `Y` have clique number at most `m`, let every edge between them go from `X' ⊆ X` to
`Y' ⊆ Y`, and let `ω(X') + ω(Y') ≤ m`. Then `ω(X ∪ Y) ≤ m`, since a clique that is contained in
neither `X` nor `Y` lies in `X' ∪ Y'`. -/
theorem cliqueNum_induce_union_le_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {X Y X' Y' : Set V} {m : ℕ} (hX : (G.induce X).cliqueNum ≤ m) (hY : (G.induce Y).cliqueNum ≤ m)
    (hadj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ X' ∧ y ∈ Y')
    (h : (G.induce X').cliqueNum + (G.induce Y').cliqueNum ≤ m) :
    (G.induce (X ∪ Y)).cliqueNum ≤ m := by
  obtain ⟨K, hKXY, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G (X ∪ Y)
  rw [← hcard]
  by_cases hKX : (K : Set V) ⊆ X
  · exact (card_le_cliqueNum_induce G hKX hK).trans hX
  by_cases hKY : (K : Set V) ⊆ Y
  · exact (card_le_cliqueNum_induce G hKY hK).trans hY
  obtain ⟨y, hyK, hyX⟩ := Set.not_subset.mp hKX
  obtain ⟨x, hxK, hxY⟩ := Set.not_subset.mp hKY
  refine (card_le_cliqueNum_induce G (fun z hz => ?_) hK).trans
    ((cliqueNum_induce_union_le G X' Y').trans h)
  rcases hKXY hz with hzX | hzY
  · exact Or.inl (hadj z hzX y ((hKXY hyK).resolve_left hyX) (hK hz hyK fun h => hyX (h ▸ hzX))).1
  · exact Or.inr (hadj x ((hKXY hxK).resolve_right hxY) z hzY (hK hxK hz fun h => hxY (h ▸ hzY))).2

/-- If `X` is complete to `Y`, then `ω(X) + ω(Y) ≤ ω(X ∪ Y)`, since a clique of `X` and a clique of
`Y` form a clique together. -/
theorem add_cliqueNum_induce_le_of_complete {V : Type*} [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (h : G.IsCompleteBetween X Y) :
    (G.induce X).cliqueNum + (G.induce Y).cliqueNum ≤ (G.induce (X ∪ Y)).cliqueNum := by
  classical
  obtain ⟨K, hKX, hK, hKcard⟩ := exists_clique_card_eq_cliqueNum G X
  obtain ⟨L, hLY, hL, hLcard⟩ := exists_clique_card_eq_cliqueNum G Y
  rw [← hKcard, ← hLcard, ← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun x hxK hxL => G.irrefl (h (hKX hxK) (hLY hxL)))]
  refine card_le_cliqueNum_induce G ?_ ?_
  · rw [Finset.coe_union]
    exact Set.union_subset_union hKX hLY
  · rw [Finset.coe_union]
    rintro x (hx | hx) y (hy | hy) hne
    exacts [hK hx hy hne, h (hKX hx) (hLY hy), (h (hKX hy) (hLY hx)).symm, hL hx hy hne]

/-- A perfect graph has `χ = ω` as a graph, not only on each induced subgraph. This is the case
`X = Set.univ` of the definition of `IsPerfect`, moved along `SimpleGraph.induceUnivIso`. -/
theorem chromaticNumber_eq_cliqueNum_of_isPerfect {W : Type*} [Finite W]
    (K : SimpleGraph W) (hK : K.IsPerfect) :
    K.chromaticNumber = ((K.cliqueNum : ℕ) : ℕ∞) := by
  have h := hK Set.finite_univ
  rw [SimpleGraph.chromaticNumber_congr
      (SimpleGraph.induceUnivIso K),
    SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso K)] at h
  exact h

/-- A perfect graph is `ω`-colourable. -/
theorem colorable_cliqueNum_of_isPerfect {W : Type*} [Finite W]
    (K : SimpleGraph W) (hK : K.IsPerfect) :
    K.Colorable K.cliqueNum := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable,
    chromaticNumber_eq_cliqueNum_of_isPerfect K hK]

/-- In a colouring of `G` restricted to `X`, let every vertex of `Y ⊆ X` have its colour in `T`.
Then `ω(Y) ≤ |T|`, since the vertices of a clique have different colours. -/
theorem cliqueNum_le_ncard_of_colouring {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} {n : ℕ} (c : (G.induce X).Coloring (Fin n)) {T : Set (Fin n)}
    (hY : ∀ y ∈ Y, ∃ hy : y ∈ X, c ⟨y, hy⟩ ∈ T) : (G.induce Y).cliqueNum ≤ T.ncard := by
  obtain ⟨K, hKY, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G Y
  have hKX : ∀ x : K, ↑x ∈ X := fun x => (hY x (hKY x.property)).1
  have hinj : Function.Injective fun x : K => c ⟨x, hKX x⟩ := fun x y h => by_contra fun hne =>
    c.valid (v := ⟨x, hKX x⟩) (w := ⟨y, hKX y⟩)
      (hK x.property y.property fun h' => hne (Subtype.ext h')) h
  rw [← hcard, ← Nat.card_eq_finsetCard, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun x => (hY x (hKY x.property)).2)

/-- If a graph has a colouring with as many colours as its clique number, then its chromatic number
equals its clique number. -/
theorem chromaticNumber_eq_cliqueNum_of_colorable {W : Type*} {K : SimpleGraph W}
    (h : K.Colorable K.cliqueNum) : K.chromaticNumber = (K.cliqueNum : ℕ∞) :=
  le_antisymm h.chromaticNumber_le K.cliqueNum_le_chromaticNumber

/-- A graph with a colouring that only uses colours from the finite set `S` has a colouring with
`|S|` colours. -/
theorem colorable_ncard_of_mem {V α : Type*} {G : SimpleGraph V} {S : Set α} (c : G.Coloring α)
    (hS : S.Finite) (h : ∀ v, c v ∈ S) : G.Colorable S.ncard := by
  have := hS.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (SimpleGraph.Coloring.mk (fun v => (⟨c v, h v⟩ : S)) fun hvw he =>
    c.valid hvw (congrArg Subtype.val he)).colorable

end PaperLib.PerfectGraph
