/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Every vertex outside a maximal cube is minor or major

Let `G` be in `F₅` and let `(A, B, C, D)` be a maximal cube in `G`. This file proves that every
vertex `v` outside the cube is minor or major for it, and not both.

If `v` is not minor, then an odd hole of length five shows that `v` has neighbours in both `A` and
`D`, or in both `B` and `C`. The same fact in the complement says that a vertex which is not major
has nonneighbours in both `B` and `D`, or in both `A` and `C`. The symmetries of the cube turn all
four combinations into one: `v` has neighbours in `A` and in `D`, and nonneighbours in `B` and in
`D`. Then `v` could be added to `C`, or there is an odd hole of length five.

## Main results

* `minor_or_major`: every vertex outside the cube is minor or major
* `IsCube.not_minorForCube_of_majorForCube`: no vertex is both

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C D : Set V} {v : V}

/-- Let `(A, B, C, D)` be a maximal cube in a Berge graph, and let `v` be a vertex outside it with
neighbours in `A` and in `D`. Then `v` is complete to `B` or to `D`. -/
private theorem false_of_adj_A_D (hG : IsBerge G) (hcube : MaximalCube G A B C D)
    (hv : v ∉ A ∪ B ∪ C ∪ D) (hA : ∃ a ∈ A, G.Adj v a) (hD : ∃ d ∈ D, G.Adj v d)
    (hB : ∃ b ∈ B, ¬ G.Adj v b) (hD' : ∃ d ∈ D, ¬ G.Adj v d) : False := by
  have h := hcube.toIsCube
  obtain ⟨b, hb, hvb⟩ := hB
  -- an antisquare `c-d₁-d₂-c'` with `d₁` adjacent to `v` and `d₂` not adjacent to `v`
  obtain ⟨c, d₁, d₂, c', hsq, hvd₁, hvd₂⟩ := h.antisquareConnected.exists_square_right hD hD'
  have hc := hsq.a₁_mem
  have hd₁ := hsq.b₁_mem
  have hd₂ := hsq.b₂_mem
  have hvc : ¬ G.Adj v c := fun hvc => false_of_induced_five_cycle hG hvc hsq.adj_compl₁
    (h.complete_B_D hb hd₂).symm (h.complete_B_D hb hd₁) hvd₁.symm hvd₂ hvb
    (h.anticomplete_B_C.symm hc hb) hsq.adj₁.2 fun hdd => hsq.adj_right.2 hdd.symm
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj v a → G.Adj v b → G.Adj a b := fun a ha b hb hva hvb => by
    by_contra hab
    exact false_of_induced_five_cycle hG hva (h.complete_A_C ha hc) hsq.adj_compl₁
      (h.complete_B_D hb hd₂).symm hvb.symm hvc hvd₂ (h.anticomplete_A_D ha hd₂) hab
      (h.anticomplete_B_C.symm hc hb)
  have hA' : ∃ a ∈ A, ¬ G.Adj v a := by
    by_contra! hvA
    -- `v` has no neighbour in `B`, so it can be added to `C`
    have hvB : VertexAnticomplete G v B := fun b hb hvb =>
      have ⟨a, ha, hba⟩ := h.squareConnected.symm.exists_not_adj hb
      hba (hAB a ha b hb (hvA a ha) hvb).symm
    refine hcube.false_of_add_vertices (U := {v}) (W := ∅) ⟨v, Or.inl rfl⟩ (Set.disjoint_empty _)
      ?_ (fun _ h => h.elim) ?_ (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) ?_ ?_
      fun _ h => h.elim
    · rintro _ rfl
      exact hv
    · rintro a ha _ rfl
      exact (hvA a ha).symm
    · rintro b hb _ rfl hadj
      exact hvB b hb hadj.symm
    · rintro _ rfl
      exact ⟨d₂, d₁, c, hc, isSquareIn_compl_of_adj (Or.inr rfl) (Or.inl hc) (Or.inl hd₂)
        (Or.inl hd₁) hvd₂ (fun hdd => hsq.adj_right.2 hdd.symm) hsq.adj₁.2 hvc hvd₁ hsq.adj_compl₁⟩
  obtain ⟨a₁, b₁, b₂, a₂, hsq', hva₁, hva₂⟩ := h.squareConnected.exists_square_left hA hA'
  exact false_of_induced_five_cycle hG hva₁ hsq'.adj_left hsq'.adj₂ (h.complete_B_D hsq'.b₂_mem hd₁)
    hvd₁.symm hva₂ (fun hvb₂ => hsq'.not_adj₁ (hAB a₁ hsq'.a₁_mem b₂ hsq'.b₂_mem hva₁ hvb₂))
    hsq'.not_adj₁ (h.anticomplete_A_D hsq'.a₁_mem hd₁) (h.anticomplete_A_D hsq'.a₂_mem hd₁)

/-- In a Berge graph, a vertex `v` with two nonadjacent neighbours, one in `A ∪ C` and one in
`B ∪ D`, has neighbours in both `A` and `D`, or in both `B` and `C`. If its neighbours all lie in
`A ∪ B`, say, then the two nonadjacent ones form an odd hole with `v` and an edge between `C` and
`D`. -/
private theorem exists_adj_of_not_minor (hG : IsBerge G) (h : IsCube G A B C D)
    (hv : ¬ ∀ p ∈ A ∪ C, ∀ q ∈ B ∪ D, G.Adj v p → G.Adj v q → G.Adj p q) :
    ((∃ a ∈ A, G.Adj v a) ∧ ∃ d ∈ D, G.Adj v d) ∨
      ((∃ b ∈ B, G.Adj v b) ∧ ∃ c ∈ C, G.Adj v c) := by
  push Not at hv
  obtain ⟨p, hp, q, hq, hvp, hvq, hpq⟩ := hv
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · obtain ⟨c, hc⟩ := h.nonempty_C
    obtain ⟨d, hd, hcd⟩ := h.antisquareConnected.exists_adj hc
    by_cases hvc : G.Adj v c
    · exact Or.inr ⟨⟨q, hq, hvq⟩, c, hc, hvc⟩
    by_cases hvd : G.Adj v d
    · exact Or.inl ⟨⟨p, hp, hvp⟩, d, hd, hvd⟩
    exact (false_of_induced_five_cycle hG hvp (h.complete_A_C hp hc) hcd (h.complete_B_D hq hd).symm
      hvq.symm hvc hvd (h.anticomplete_A_D hp hd) hpq (h.anticomplete_B_C.symm hc hq)).elim
  · exact Or.inl ⟨⟨p, hp, hvp⟩, q, hq, hvq⟩
  · exact Or.inr ⟨⟨q, hq, hvq⟩, p, hp, hvp⟩
  · obtain ⟨a, ha⟩ := h.nonempty_A
    obtain ⟨b, hb, hab⟩ := h.squareConnected.exists_adj ha
    by_cases hva : G.Adj v a
    · exact Or.inl ⟨⟨a, ha, hva⟩, q, hq, hvq⟩
    by_cases hvb : G.Adj v b
    · exact Or.inr ⟨⟨b, hb, hvb⟩, p, hp, hvp⟩
    exact (false_of_induced_five_cycle hG hvp (h.complete_A_C ha hp).symm hab (h.complete_B_D hb hq)
      hvq.symm hva hvb (h.anticomplete_B_C.symm hp hb) hpq
      (h.anticomplete_A_D ha hq)).elim

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `v` be a vertex outside it.
Then `v` is minor or major for the cube. This is statement 14.1 of Chudnovsky, Robertson, Seymour
and Thomas (2006). Its two outcomes are the definitions of minor and major vertices. -/
theorem minor_or_major (hG : InF5 G) (hcube : MaximalCube G A B C D) (hv : v ∉ A ∪ B ∪ C ∪ D) :
    MinorForCube G A B C D v ∨ MajorForCube G A B C D v := by
  have h := hcube.toIsCube
  have hB := hG.isBerge
  by_contra hcon
  rw [← h.minorForCube_compl_iff, h.minorForCube_iff, h.compl.minorForCube_iff, not_or] at hcon
  have hv' : v ∉ D ∪ C ∪ A ∪ B := fun h => hv (by grind)
  have hv₂ : v ∉ B ∪ A ∪ D ∪ C := fun h => hv (by grind)
  have hv₃ : v ∉ C ∪ D ∪ B ∪ A := fun h => hv (by grind)
  -- in the complement, `v` has the opposite neighbours in the cube
  have hadj : ∀ {S : Set V}, (∃ x ∈ S, Gᶜ.Adj v x) → ∃ x ∈ S, ¬ G.Adj v x :=
    fun ⟨x, hx, hvx⟩ => ⟨x, hx, hvx.2⟩
  have hadj' : ∀ {S : Set V}, (∃ x ∈ S, G.Adj v x) → ∃ x ∈ S, ¬ Gᶜ.Adj v x :=
    fun ⟨x, hx, hvx⟩ => ⟨x, hx, fun h => h.2 hvx⟩
  rcases exists_adj_of_not_minor hB h fun h' => hcon.1 ⟨hv, h'⟩ with ⟨hA, hD⟩ | ⟨hB', hC⟩ <;>
    rcases exists_adj_of_not_minor hB.compl h.compl fun h' => hcon.2 ⟨hv', h'⟩ with
      ⟨hD', hB''⟩ | ⟨hC', hA'⟩
  · exact false_of_adj_A_D hB hcube hv hA hD (hadj hB'') (hadj hD')
  · exact false_of_adj_A_D hB.compl hcube.compl.swap hv₃ hC' hA' (hadj' hD) (hadj' hA)
  · exact false_of_adj_A_D hB.compl hcube.compl hv' hD' hB'' (hadj' hC) (hadj' hB')
  · exact false_of_adj_A_D hB hcube.swap hv₂ hB' hC (hadj hA') (hadj hC')

/-- No vertex is both minor and major for a cube. -/
theorem IsCube.not_minorForCube_of_majorForCube (h : IsCube G A B C D)
    (hmajor : MajorForCube G A B C D v) : ¬ MinorForCube G A B C D v := by
  rw [h.majorForCube_iff] at hmajor
  rw [h.minorForCube_iff]
  rintro ⟨-, hminor⟩
  obtain ⟨-, hmajor⟩ := hmajor
  obtain ⟨a, ha⟩ := h.nonempty_A
  by_cases hva : G.Adj v a
  · -- `v` is adjacent neither to `d ∈ D` nor to a nonneighbour `b ∈ B` of `a`, but `bd` is an edge
    obtain ⟨b, hb, hab⟩ := h.squareConnected.exists_not_adj ha
    obtain ⟨d, hd⟩ := h.nonempty_D
    exact hmajor d (Or.inr hd) b (Or.inl hb)
      (fun hvd => h.anticomplete_A_D ha hd (hminor a (Or.inl ha) d (Or.inr hd) hva hvd))
      (fun hvb => hab (hminor a (Or.inl ha) b (Or.inl hb) hva hvb)) (h.complete_B_D hb hd).symm
  · -- `v` is adjacent to `c ∈ C` and to a neighbour `b ∈ B` of `a`, but `bc` is not an edge
    obtain ⟨b, hb, hab⟩ := h.squareConnected.exists_adj ha
    obtain ⟨c, hc⟩ := h.nonempty_C
    refine h.anticomplete_B_C hb hc (hminor c (Or.inr hc) b (Or.inl hb) ?_ ?_).symm
    · by_contra hvc
      exact hmajor a (Or.inl ha) c (Or.inr hc) hva hvc (h.complete_A_C ha hc)
    · by_contra hvb
      exact hmajor a (Or.inl ha) b (Or.inl hb) hva hvb hab

end PaperLib.PerfectGraph
