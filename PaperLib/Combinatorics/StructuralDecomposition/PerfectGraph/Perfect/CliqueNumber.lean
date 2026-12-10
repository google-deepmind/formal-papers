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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The clique number of a set of vertices

For a set `X` of vertices, `ω(X)` is the clique number of the subgraph induced on `X`. This file
links cliques of `G` inside `X` with cliques of the induced subgraph, shows that `ω` is monotone,
and shows that a perfect graph can be coloured with `ω` colours. These facts are used throughout the
proof that a minimum imperfect graph has no balanced skew partition.

## Main results

* `cliqueNum_induce_mono`: `ω` is monotone
* `colorable_cliqueNum_of_isPerfect`: a perfect graph is `ω`-colourable
* `isPerfect_induce_of_subset`: perfection passes from `X` to a subset of `X`
* `cliqueNum_induce_le_ncard_image`: a colouring uses at least `ω(C ∩ T)` colours on `C`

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
  have := Fintype.ofFinite V
  classical
  -- carry `K` up into the subtype `↥X`
  set K' : Finset ↥X :=
    K.attach.map ⟨fun a => ⟨a.1, hKX (by simp)⟩,
      by intro a b hab; exact Subtype.ext (by simpa using hab)⟩ with hK'
  have hcard : K'.card = K.card := by
    rw [hK', Finset.card_map, Finset.card_attach]
  have hclique : (G.induce X).IsClique (↑K' : Set ↥X) := by
    rintro a ha b hb hab
    simp only [hK', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    have hxy : (x : V) ≠ (y : V) := fun h => hab (Subtype.ext h)
    exact hK x.2 y.2 hxy
  calc K.card = K'.card := hcard.symm
    _ ≤ (G.induce X).cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclique)

/-- The bound of `card_le_cliqueNum_induce` is attained: there is a clique of `G` inside `X` with
exactly `ω(X)` vertices. -/
theorem exists_clique_card_eq_cliqueNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (X : Set V) :
    ∃ K : Finset V, (↑K : Set V) ⊆ X ∧ G.IsClique (↑K : Set V) ∧
      K.card = (G.induce X).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G.induce X)
  refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact a.2
  · rintro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 (by simpa using ha) (by simpa using hb) (fun h => hxy (congrArg Subtype.val h))
  · rw [Finset.card_map]; exact hs.2

/-- If `X ⊆ Y`, then `ω(X) ≤ ω(Y)`, where `ω(X)` is the clique number of the subgraph induced on
`X`. -/
theorem cliqueNum_induce_mono {V : Type*} [Finite V]
    (G : SimpleGraph V) {X Y : Set V} (hXY : X ⊆ Y) :
    (G.induce X).cliqueNum ≤ (G.induce Y).cliqueNum := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨K, hKX, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G X
  exact hcard ▸ card_le_cliqueNum_induce G (hKX.trans hXY) hK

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
  have := Fintype.ofFinite W
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable,
    chromaticNumber_eq_cliqueNum_of_isPerfect K hK]

/-- If `S ⊆ Y` and `G` is perfect on `Y`, then `G` is perfect on `S`. -/
theorem isPerfect_induce_of_subset {V : Type*} (G : SimpleGraph V) {Y S : Set V}
    (hSY : S ⊆ Y) (h : (G.induce Y).IsPerfect) : (G.induce S).IsPerfect :=
  (SimpleGraph.induceHomOfLE (G := G) hSY).isPerfect h

/-- If `S ⊆ Y`, then the subgraph of `G.induce Y` induced on the vertices in `S` has the same
clique number as `G.induce S`. -/
theorem cliqueNum_induce_induce {V : Type*} (G : SimpleGraph V) {Y S : Set V}
    (hSY : S ⊆ Y) :
    ((G.induce Y).induce {v : ↥Y | (v : V) ∈ S}).cliqueNum = (G.induce S).cliqueNum := by
  let e : (G.induce Y).induce {v : ↥Y | (v : V) ∈ S} ≃g
      G.induce (Subtype.val '' {v : ↥Y | (v : V) ∈ S}) :=
    { Equiv.Set.image (Subtype.val : ↥Y → V) {v : ↥Y | (v : V) ∈ S} Subtype.val_injective with
      map_rel_iff' := Iff.rfl }
  have himg : (Subtype.val '' {v : ↥Y | (v : V) ∈ S}) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hSY hx⟩, hx, rfl⟩
  rw [SimpleGraph.cliqueNum_congr e, himg]

/-- A colouring of `G.induce T` uses at least `ω(C ∩ T)` colours on the vertices in `C`. -/
theorem cliqueNum_induce_le_ncard_image {V α : Type*} [Finite V] (G : SimpleGraph V)
    (T C : Set V) (col : (G.induce T).Coloring α) :
    (G.induce (C ∩ T)).cliqueNum ≤ (col '' {v : T | (v : V) ∈ C}).ncard := by
  classical
  obtain ⟨Q, hQsub, hQclique, hQcard⟩ := exists_clique_card_eq_cliqueNum G (C ∩ T)
  set Q' : Finset ↥T :=
    Q.attach.map ⟨fun a => ⟨a.1, (hQsub (Finset.mem_coe.mpr a.2)).2⟩,
      fun a b hab => Subtype.ext (by simpa using hab)⟩ with hQ'
  have hcard' : Q'.card = Q.card := by rw [hQ', Finset.card_map, Finset.card_attach]
  have hmem : ∀ a : ↥T, a ∈ (↑Q' : Set ↥T) → (a : V) ∈ (↑Q : Set V) := by
    intro a ha
    simp only [hQ', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach] at ha
    obtain ⟨x, -, rfl⟩ := ha
    exact Finset.mem_coe.mpr x.2
  have hsub : (↑Q' : Set ↥T) ⊆ {v : T | (v : V) ∈ C} := fun a ha => (hQsub (hmem a ha)).1
  have hinj : Set.InjOn col (↑Q' : Set ↥T) := by
    intro a ha b hb hcol
    by_contra hne
    have hne' : (a : V) ≠ (b : V) := fun h => hne (Subtype.ext h)
    exact col.valid (hQclique (hmem a ha) (hmem b hb) hne') hcol
  calc (G.induce (C ∩ T)).cliqueNum = Q.card := hQcard.symm
    _ = Q'.card := hcard'.symm
    _ = (col '' (↑Q' : Set ↥T)).ncard := by
        rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
    _ ≤ (col '' {v : T | (v : V) ∈ C}).ncard :=
        Set.ncard_le_ncard (Set.image_mono hsub) (Set.toFinite _)

end PaperLib.PerfectGraph
