/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.SquareConnectedAdjoin
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# A configuration of neighbours that cannot occur

Let `v` be a vertex outside a maximal cube `(A, B, C, D)` of a Berge graph, with neighbours `X` in
the cube. This file shows that `X` cannot meet both `A` and `D` while missing some vertex of `B` and
some vertex of `D`. The proof finds an odd hole of length five, or extends the cube, which
contradicts maximality. It is the last step of the result that every vertex outside a maximal cube
is minor or major.

## Main results

* `false_of_major_neighbourhood`: the configuration is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-! ### Reading off a square -/

/-- The six adjacency facts and the six distinctness facts of a square `a₁-b₁-b₂-a₂-a₁`. -/
theorem square_adj {S T : Set V} {a₁ b₁ b₂ a₂ : V} (h : IsSquare G S T a₁ b₁ b₂ a₂) :
    G.Adj a₁ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ a₂ ∧ G.Adj a₂ a₁ ∧
      ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂ ∧
      a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₂ := by
  have hh := h.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hole_adj_succ hh (i := 0) (by simp)
  · simpa using hole_adj_succ hh (i := 1) (by simp)
  · simpa using hole_adj_succ hh (i := 2) (by simp)
  · simpa using hole_adj_wrap hh
  · simpa using hole_not_adj_of_gap hh (i := 0) (j := 2) (by simp) (by simp)
      (by simp) (by simp)
  · simpa using hole_not_adj_of_gap hh (i := 1) (j := 3) (by simp) (by simp)
      (by simp) (by simp)
  · simpa using hole_ne_of_ne_index hh (i := 0) (j := 1) (by simp) (by simp) (by omega)
  · simpa using hole_ne_of_ne_index hh (i := 0) (j := 2) (by simp) (by simp) (by omega)
  · simpa using hole_ne_of_ne_index hh (i := 0) (j := 3) (by simp) (by simp) (by omega)
  · simpa using hole_ne_of_ne_index hh (i := 1) (j := 2) (by simp) (by simp) (by omega)
  · simpa using hole_ne_of_ne_index hh (i := 1) (j := 3) (by simp) (by simp) (by omega)
  · simpa using hole_ne_of_ne_index hh (i := 2) (j := 3) (by simp) (by simp) (by omega)

/-- A non-edge of `Gᶜ` between distinct vertices is an edge of `G`. -/
theorem adj_of_not_compl_adj {u w : V} (hne : u ≠ w) (h : ¬ Gᶜ.Adj u w) : G.Adj u w := by
  by_contra hcon
  exact h ⟨hne, hcon⟩

/-! ### The statement -/

/-- If `A` is contained in the neighbourhood `X` of `v` while `B` is not and `A ∩ X` is complete to
`B ∩ X`, then `B` misses `X` and `v` can be adjoined to `C`, contradicting maximality of the cube.
-/
private theorem not_subset_left_of_complete_ab {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D)
    {X : Set V} (hX : X = G.neighborSet v ∩ (A ∪ B ∪ C ∪ D))
    {bout c₁ c₂ d₁ d₂ : V} (hboutB : bout ∈ B) (hboutX : bout ∉ X)
    (hc₂C : c₂ ∈ C) (hc₂X : c₂ ∉ X) (hd₁D : d₁ ∈ D) (hd₁X : d₁ ∈ X)
    (hd₂D : d₂ ∈ D) (hd₂X : d₂ ∉ X)
    (hasq : IsSquare Gᶜ C D c₂ d₁ d₂ c₁)
    (hA1B1 : ∀ a ∈ A ∩ X, ∀ b ∈ B ∩ X, G.Adj a b) : ¬ (A ⊆ X) := by
  obtain ⟨⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, -, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩, hmax⟩ := hcube
  obtain ⟨e01, e12, -, -, n02, -, ne01, ne02, -, ne12, -, -⟩ := square_adj hasq
  have gc₂d₂ : G.Adj c₂ d₂ := adj_of_not_compl_adj ne02 n02
  have memA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inl (Or.inl hu))
  have memB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inl (Or.inr hu))
  have memC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inr hu)
  have memD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inr hu
  have hadjX : ∀ {u : V}, u ∈ X → G.Adj v u := fun hu => (hX ▸ hu).1
  have hnadjX : ∀ {u : V}, u ∈ A ∪ B ∪ C ∪ D → u ∉ X → ¬ G.Adj v u :=
    fun hu hnu hadj => hnu (hX.symm ▸ ⟨hadj, hu⟩)
  have hvne : ∀ {u : V}, u ∈ A ∪ B ∪ C ∪ D → v ≠ u := fun hu he => hv (he ▸ hu)
  intro hAX
  -- Every vertex of `B` must miss `X`, otherwise a square in `(A, B)` breaks completeness.
  have hB1empty : ∀ u, u ∈ B → u ∉ X := by
    intro u huB huX
    obtain ⟨a₁, b₁, b₂, a₂, hsq, hb₁, -⟩ :=
      sAB.2.2 (B ∩ X) (B \ X) (Set.inter_union_sdiff B X)
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        ⟨u, huB, huX⟩ ⟨bout, hboutB, hboutX⟩
    obtain ⟨-, -, ha₂A, -⟩ := id hsq
    obtain ⟨-, -, -, -, -, m13, -⟩ := square_adj hsq
    exact m13 (hA1B1 a₂ ⟨ha₂A, hAX ha₂A⟩ b₁ hb₁).symm
  -- Adjoin `v` to `C` using the new antisquare `v-d₂-d₁-c₂-v`.
  have hvC : v ∉ C := fun h => hv (memC h)
  have hnewcube : IsCube G A B (C ∪ {v}) D := by
    refine ⟨⟨⟨dAB, dAC.union_right (Set.disjoint_singleton_right.mpr (fun h => hv (memA h))),
      dAD, dBC.union_right (Set.disjoint_singleton_right.mpr (fun h => hv (memB h))),
      dBD, dCD.union_left (Set.disjoint_singleton_left.mpr (fun h => hv (memD h)))⟩,
      nA, nB, ⟨c₂, Or.inl hc₂C⟩, nD⟩, ⟨?_, cBD, aAD, ?_⟩, sAB, ?_⟩
    · rintro a haA u (hu | rfl)
      · exact cAC haA hu
      · exact (hadjX (hAX haA)).symm
    · rintro b hbB u (hu | rfl)
      · exact aBC hbB hu
      · exact fun hadj => hnadjX (memB hbB) (hB1empty b hbB) hadj.symm
    · refine squareConnected_union_singleton_of_square (G := Gᶜ) sCD
        ⟨c₂, hc₂C, d₂, hd₂D, d₁, hd₁D, ?_, Or.inr rfl, Or.inl hc₂C, hd₂D, hd₁D⟩
      refine isHoleList_four
        (nodup_four (hvne (memD hd₂D)) (hvne (memD hd₁D)) (hvne (memC hc₂C))
          ne12.symm ne02.symm ne01.symm)
        ⟨hvne (memD hd₂D), hnadjX (memD hd₂D) hd₂X⟩ e12.symm e01.symm
        ⟨fun he => hvne (memC hc₂C) he.symm, fun hadj => hnadjX (memC hc₂C) hc₂X hadj.symm⟩
        (fun hcadj => hcadj.2 (hadjX hd₁X)) (fun hcadj => hcadj.2 gc₂d₂.symm)
  obtain ⟨-, -, hCeq, -⟩ := hmax A B (C ∪ {v}) D hnewcube (le_refl A) (le_refl B)
    Set.subset_union_left (le_refl D)
  exact hvC (hCeq ▸ (Or.inr rfl : v ∈ C ∪ {v}))

/-- Let `G` be Berge, let `(A, B, C, D)` be a maximal cube, and let `v` be a vertex outside it with
neighbour set `X` in the cube. Then it is impossible that `X` meets `A` and `D`, does not contain
`B`, and does not contain `D`. -/
theorem false_of_major_neighbourhood [Finite V] (hB : IsBerge G) {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D)
    {X : Set V} (hX : X = G.neighborSet v ∩ (A ∪ B ∪ C ∪ D))
    (hA1 : (A ∩ X).Nonempty) (hD1 : (D ∩ X).Nonempty)
    (hB2 : ¬ (B ⊆ X)) (hD2 : ¬ (D ⊆ X)) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  have memA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inl (Or.inl hu))
  have memB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inl (Or.inr hu))
  have memC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inl (Or.inr hu)
  have memD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun hu => Or.inr hu
  have hadjX : ∀ {u : V}, u ∈ X → G.Adj v u := fun hu => (hX ▸ hu).1
  have hnadjX : ∀ {u : V}, u ∈ A ∪ B ∪ C ∪ D → u ∉ X → ¬ G.Adj v u :=
    fun hu hnu hadj => hnu (hX.symm ▸ ⟨hadj, hu⟩)
  have hvne : ∀ {u : V}, u ∈ A ∪ B ∪ C ∪ D → v ≠ u := fun hu he => hv (he ▸ hu)
  obtain ⟨bout, hboutB, hboutX⟩ := Set.not_subset.mp hB2
  obtain ⟨dout, hdoutD, hdoutX⟩ := Set.not_subset.mp hD2
  -- Choose an antisquare `c₂-d₁-d₂-c₁-c₂` crossing between `D ∩ X` and `D \ X`.
  obtain ⟨c₂, d₁, d₂, c₁, hasq, hd₁, hd₂⟩ :=
    sCD.2.2 (D ∩ X) (D \ X) (Set.inter_union_sdiff D X)
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      hD1 ⟨dout, hdoutD, hdoutX⟩
  obtain ⟨-, hc₂C, -, -, -⟩ := id hasq
  obtain ⟨e01, e12, -, -, n02, -, -, ne02, -, ne12, -, -⟩ := square_adj hasq
  obtain ⟨hd₁D, hd₁X⟩ := hd₁
  obtain ⟨hd₂D, hd₂X⟩ := hd₂
  have gc₂d₂ : G.Adj c₂ d₂ := adj_of_not_compl_adj ne02 n02
  -- Avoid the 5-hole `v-c₂-d₂-bout-d₁-v`, so `c₂ ∉ X`.
  have hc₂X : c₂ ∉ X := by
    intro hc₂X
    exact five_hole_absurd (x := v) (y := c₂) (z := d₂) (w := bout) (t := d₁) hB
      (nodup_five (hvne (memC hc₂C)) (hvne (memD hd₂D)) (hvne (memB hboutB))
        (hvne (memD hd₁D))
        (fun he => Set.disjoint_left.mp dCD hc₂C (he ▸ hd₂D))
        (fun he => Set.disjoint_left.mp dBC hboutB (he ▸ hc₂C))
        (fun he => Set.disjoint_left.mp dCD hc₂C (he ▸ hd₁D))
        (fun he => Set.disjoint_left.mp dBD hboutB (he ▸ hd₂D))
        (fun he => ne12 he.symm)
        (fun he => Set.disjoint_left.mp dBD hboutB (he ▸ hd₁D)))
      (hadjX hc₂X) gc₂d₂ (cBD hboutB hd₂D).symm (cBD hboutB hd₁D)
      (hadjX hd₁X).symm
      (hnadjX (memD hd₂D) hd₂X) (hnadjX (memB hboutB) hboutX)
      (fun hadj => aBC hboutB hc₂C hadj.symm) (fun hadj => e01.2 hadj)
      (fun hadj => e12.2 hadj.symm)
  -- Avoid the 5-hole `v-a-c₂-d₂-b-v`, so `A ∩ X` is complete to `B ∩ X`.
  have hA1B1 : ∀ a ∈ A ∩ X, ∀ b ∈ B ∩ X, G.Adj a b := by
    rintro a ⟨haA, haX⟩ b ⟨hbB, hbX⟩
    by_contra hab
    exact five_hole_absurd (x := v) (y := a) (z := c₂) (w := d₂) (t := b) hB
      (nodup_five (hvne (memA haA)) (hvne (memC hc₂C)) (hvne (memD hd₂D))
        (hvne (memB hbB))
        (fun he => Set.disjoint_left.mp dAC haA (he ▸ hc₂C))
        (fun he => Set.disjoint_left.mp dAD haA (he ▸ hd₂D))
        (fun he => Set.disjoint_left.mp dAB haA (he ▸ hbB))
        (fun he => Set.disjoint_left.mp dCD hc₂C (he ▸ hd₂D))
        (fun he => Set.disjoint_left.mp dBC hbB (he ▸ hc₂C))
        (fun he => Set.disjoint_left.mp dBD hbB (he ▸ hd₂D)))
      (hadjX haX) (cAC haA hc₂C) gc₂d₂ (cBD hbB hd₂D).symm (hadjX hbX).symm
      (hnadjX (memC hc₂C) hc₂X) (hnadjX (memD hd₂D) hd₂X) (aAD haA hd₂D) hab
      (fun hadj => aBC hbB hc₂C hadj.symm)
  -- Since `A` is not contained in `X`, choose a square crossing between `A ∩ X` and `A \ X`.
  have hA2 : ¬ (A ⊆ X) :=
    not_subset_left_of_complete_ab hcube hv hX hboutB hboutX hc₂C hc₂X hd₁D hd₁X hd₂D hd₂X
      hasq hA1B1
  obtain ⟨aout, haoutA, haoutX⟩ := Set.not_subset.mp hA2
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ⟨ha₁A, ha₁X⟩, ⟨ha₂A, ha₂X⟩⟩ :=
    sAB.2.1 (A ∩ X) (A \ X) (Set.inter_union_sdiff A X)
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      hA1 ⟨aout, haoutA, haoutX⟩
  obtain ⟨-, -, -, -, hb₂B⟩ := id hsq
  obtain ⟨-, -, f23, f30, m02, -, -, p02, p03, -, -, -⟩ := square_adj hsq
  -- Since `a₁ ∈ A ∩ X` is nonadjacent to `b₂`, completeness forces `b₂ ∉ X`.
  have hb₂X : b₂ ∉ X := fun h => m02 (hA1B1 a₁ ⟨ha₁A, ha₁X⟩ b₂ ⟨hb₂B, h⟩)
  -- Then `v-a₁-a₂-b₂-d₁-v` is an odd hole.
  exact five_hole_absurd (x := v) (y := a₁) (z := a₂) (w := b₂) (t := d₁) hB
    (nodup_five (hvne (memA ha₁A)) (hvne (memA ha₂A)) (hvne (memB hb₂B))
      (hvne (memD hd₁D)) p03 p02
      (fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hd₁D))
      (fun he => Set.disjoint_left.mp dAB ha₂A (he ▸ hb₂B))
      (fun he => Set.disjoint_left.mp dAD ha₂A (he ▸ hd₁D))
      (fun he => Set.disjoint_left.mp dBD hb₂B (he ▸ hd₁D)))
    (hadjX ha₁X) f30.symm f23.symm (cBD hb₂B hd₁D) (hadjX hd₁X).symm
    (hnadjX (memA ha₂A) ha₂X) (hnadjX (memB hb₂B) hb₂X) m02 (aAD ha₁A hd₁D)
    (aAD ha₂A hd₁D)

end PaperLib.PerfectGraph
