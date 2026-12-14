/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# A vertex whose neighbours lie on two sides of a cube

Let `v` be a vertex outside a cube `(A, B, C, D)` of a Berge graph, with neighbours `X` in the cube.
This file shows that if `X` lies in one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`, then `X ∩ (A ∪ C)`
is complete to `X ∩ (B ∪ D)`. Otherwise a nonadjacent pair would give an odd hole of length five
through `v`. It is the first half of the result that every vertex outside a maximal cube is minor or
major.

## Main results

* `complete_of_neighbours_on_two_sides`: the completeness

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-! ### Edges supplied by (anti)square-connectedness -/

/-- A square-connected pair `(A, B)` contains a square. -/
private theorem exists_square_of_squareConnected {A B : Set V} (h : SquareConnected G A B) :
    ∃ a₁ b₁ b₂ a₂, IsSquare G A B a₁ b₁ b₂ a₂ := by
  obtain ⟨⟨⟨x, hx, y, hy, hxy⟩, -⟩, h1, -⟩ := h
  obtain ⟨a₁, b₁, b₂, a₂, hsq, -, -⟩ :=
    h1 {x} (A \ {x}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hx))
      (Set.disjoint_left.mpr fun _ hu hv => hv.2 hu) ⟨x, rfl⟩ ⟨y, hy, hxy.symm⟩
  exact ⟨a₁, b₁, b₂, a₂, hsq⟩

/-- A square-connected pair `(A, B)` contains an edge between `A` and `B`. -/
private theorem exists_edge_of_squareConnected {A B : Set V} (h : SquareConnected G A B) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a₁, b₁, b₂, a₂, hsq⟩ := exists_square_of_squareConnected h
  obtain ⟨hhole, ha₁, -, hb₁, -⟩ := hsq
  exact ⟨a₁, ha₁, b₁, hb₁, by simpa using hole_adj_succ hhole (i := 0) (by simp)⟩

/-- An antisquare-connected pair `(C, D)` contains an edge of `G` between `C` and `D`. -/
private theorem exists_edge_of_antisquareConnected {C D : Set V} (h : AntisquareConnected G C D) :
    ∃ c ∈ C, ∃ d ∈ D, G.Adj c d := by
  obtain ⟨c₁, d₁, d₂, c₂, hsq⟩ := exists_square_of_squareConnected h
  obtain ⟨hhole, hc₁, -, -, hd₂⟩ := hsq
  refine ⟨c₁, hc₁, d₂, hd₂, ?_⟩
  have hne : c₁ ≠ d₂ := by
    simpa using hole_ne_of_ne_index hhole (i := 0) (j := 2) (by simp) (by simp) (by omega)
  have hnadj : ¬ Gᶜ.Adj c₁ d₂ := by
    simpa using hole_not_adj_of_gap hhole (i := 0) (j := 2) (by simp) (by simp) (by simp) (by simp)
  by_contra hcon
  exact hnadj ⟨hne, hcon⟩

/-- A nonedge `p q` between `A` and `B` with `v` adjacent to `p, q` and an edge `c d` between `C`
and `D` off the neighbourhood of `v` forms a 5-hole `v-p-c-d-q-v`. -/
private theorem false_of_nonadj_cube_pair (hB : IsBerge G) {A B C D : Set V}
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D)
    (dBC : Disjoint B C) (dBD : Disjoint B D) (dCD : Disjoint C D)
    (cAC : G.IsCompleteBetween A C) (cBD : G.IsCompleteBetween B D)
    (aAD : G.IsAntiCompleteBetween A D) (aBC : G.IsAntiCompleteBetween B C)
    {v p q c d : V} (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C) (hvD : v ∉ D)
    (hpA : p ∈ A) (hqB : q ∈ B) (hcC : c ∈ C) (hdD : d ∈ D)
    (hvp : G.Adj v p) (hvq : G.Adj v q) (hcd : G.Adj c d)
    (hvc : ¬ G.Adj v c) (hvd : ¬ G.Adj v d) (hpq : ¬ G.Adj p q) : False :=
  five_hole_absurd (x := v) (y := p) (z := c) (w := d) (t := q) hB
    (nodup_five (fun h => hvA (h ▸ hpA)) (fun h => hvC (h ▸ hcC)) (fun h => hvD (h ▸ hdD))
      (fun h => hvB (h ▸ hqB))
      (fun h => Set.disjoint_left.mp dAC hpA (h ▸ hcC))
      (fun h => Set.disjoint_left.mp dAD hpA (h ▸ hdD))
      (fun h => Set.disjoint_left.mp dAB hpA (h ▸ hqB))
      (fun h => Set.disjoint_left.mp dCD hcC (h ▸ hdD))
      (fun h => Set.disjoint_left.mp dBC hqB (h ▸ hcC))
      (fun h => Set.disjoint_left.mp dBD hqB (h ▸ hdD)))
    hvp (cAC hpA hcC) hcd (cBD hqB hdD).symm hvq.symm
    hvc hvd (aAD hpA hdD) hpq (fun hadj => aBC hqB hcC hadj.symm)

/-! ### The statement -/

/-- Let `G` be Berge, let `(A, B, C, D)` be a cube, and let `v` be a vertex outside it with
neighbour set `X` in the cube. If `X` lies in one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`, then `X
∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. -/
theorem complete_of_neighbours_on_two_sides (hB : IsBerge G) {A B C D : Set V} (hcube : IsCube G A
    B C D)
    {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D) {X : Set V} (hX : X = G.neighborSet v ∩ (A ∪ B ∪ C ∪ D))
    (hsub : X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) :
    G.IsCompleteBetween (X ∩ (A ∪ C)) (X ∩ (B ∪ D)) := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -, -, -, -⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hvA : v ∉ A := fun h => hv (Or.inl (Or.inl (Or.inl h)))
  have hvB : v ∉ B := fun h => hv (Or.inl (Or.inl (Or.inr h)))
  have hvC : v ∉ C := fun h => hv (Or.inl (Or.inr h))
  have hvD : v ∉ D := fun h => hv (Or.inr h)
  have hadjX : ∀ {u : V}, u ∈ X → G.Adj v u := fun hu => (hX ▸ hu).1
  have hnadjX : ∀ {u : V}, u ∈ A ∪ B ∪ C ∪ D → u ∉ X → ¬ G.Adj v u := fun hu hnu hadj =>
    hnu (hX.symm ▸ ⟨hadj, hu⟩)
  rintro p ⟨hpX, hpAC⟩ q ⟨hqX, hqBD⟩
  by_contra hpq
  rcases hsub with hs | hs | hs | hs
  · have hpA : p ∈ A := hpAC.elim id fun hC =>
      ((hs hpX).elim (fun hA => Set.disjoint_left.mp dAC hA hC)
        (fun hB => Set.disjoint_left.mp dBC hB hC)).elim
    have hqB : q ∈ B := hqBD.elim id fun hD =>
      ((hs hqX).elim (fun hA => Set.disjoint_left.mp dAD hA hD)
        (fun hB => Set.disjoint_left.mp dBD hB hD)).elim
    obtain ⟨c, hc, d, hd, hcd⟩ := exists_edge_of_antisquareConnected sCD
    exact false_of_nonadj_cube_pair hB dAB dAC dAD dBC dBD dCD cAC cBD aAD aBC
      hvA hvB hvC hvD hpA hqB hc hd (hadjX hpX) (hadjX hqX) hcd
      (hnadjX (Or.inl (Or.inr hc)) fun h =>
        (hs h).elim (fun hA => Set.disjoint_left.mp dAC hA hc)
          (fun hB => Set.disjoint_left.mp dBC hB hc))
      (hnadjX (Or.inr hd) fun h =>
        (hs h).elim (fun hA => Set.disjoint_left.mp dAD hA hd)
          (fun hB => Set.disjoint_left.mp dBD hB hd)) hpq
  · have hpC : p ∈ C := hpAC.elim (fun hA =>
      ((hs hpX).elim (fun hC => Set.disjoint_left.mp dAC hA hC)
        (fun hD => Set.disjoint_left.mp dAD hA hD)).elim) id
    have hqD : q ∈ D := hqBD.elim (fun hB =>
      ((hs hqX).elim (fun hC => Set.disjoint_left.mp dBC hB hC)
        (fun hD => Set.disjoint_left.mp dBD hB hD)).elim) id
    obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_of_squareConnected sAB
    exact false_of_nonadj_cube_pair hB dCD dAC.symm dBC.symm dAD.symm dBD.symm dAB
      cAC.symm cBD.symm aBC.symm aAD.symm hvC hvD hvA hvB hpC hqD ha hb (hadjX hpX) (hadjX hqX) hab
      (hnadjX (Or.inl (Or.inl (Or.inl ha))) fun h =>
        (hs h).elim (Set.disjoint_left.mp dAC ha) (Set.disjoint_left.mp dAD ha))
      (hnadjX (Or.inl (Or.inl (Or.inr hb))) fun h =>
        (hs h).elim (Set.disjoint_left.mp dBC hb) (Set.disjoint_left.mp dBD hb)) hpq
  · exact (hs hqX).elim
      (fun h => hqBD.elim (Set.disjoint_left.mp dAB h) (Set.disjoint_left.mp dAD h))
      (fun h => hqBD.elim (fun h' => Set.disjoint_left.mp dBC h' h) (Set.disjoint_left.mp dCD h))
  · exact (hs hpX).elim
      (fun h => hpAC.elim (fun h' => Set.disjoint_left.mp dAB h' h) (Set.disjoint_left.mp dBC h))
      (fun h => hpAC.elim (fun h' => Set.disjoint_left.mp dAD h' h)
        (fun h' => Set.disjoint_left.mp dCD h' h))

end PaperLib.PerfectGraph
