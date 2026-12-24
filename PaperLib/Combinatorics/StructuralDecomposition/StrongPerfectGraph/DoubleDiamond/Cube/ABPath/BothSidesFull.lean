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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SquareConnectedAdjoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import Mathlib.Tactic.TypeStar

/-!
# The case where both ends see a whole side

Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `f₁-⋯-f_k` be a path outside the
cube with `k ≥ 2`. Suppose `f₁` is complete to `A` and is the only vertex of the path with
neighbours in `A`, `f_k` is complete to `B` and is the only vertex with neighbours in `B`, and no
vertex of the path has a neighbour in `C ∪ D`. This file shows that this cannot happen. A square
`a₁-b₁-b₂-a₂` gives a prism with paths `a₁-b₁`, `a₂-b₂` and `f₁-⋯-f_k`, so `k = 2`. Then `f₁` can be
added to `C` and `f₂` to `D`, which contradicts the maximality of the cube.

## Main results

* `false_of_path_ends_complete_ab`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Adjacency between a two-vertex path `(a, b)` in `(A, B)` and a path `f` whose first vertex sees
all of `A`, whose last vertex sees all of `B`, and whose other vertices miss `A` and `B`. -/
private theorem adj_pair_path_iff {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {f : List V} (hfnd : f.Nodup) (hfpos : 0 < f.length) (hlast : f.length - 1 < f.length)
    (hAcomplete : ∀ a ∈ A, ∀ h0 : 0 < f.length, G.Adj (f[0]'h0) a)
    (hBcomplete : ∀ b ∈ B, ∀ hlast : f.length - 1 < f.length,
      G.Adj (f[f.length - 1]'hlast) b)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), i < f.length - 1 → ¬ G.Adj b (f[i]'hi))
    (hnoA : ∀ a ∈ A, ∀ (i : ℕ) (hi : i < f.length), 0 < i → ¬ G.Adj a (f[i]'hi))
    {a b : V} (haA : a ∈ A) (hbB : b ∈ B) (hab : a ≠ b) :
    ∀ u ∈ [a, b], ∀ v ∈ f,
      (G.Adj u v ↔ (u = a ∧ v = f[0]'hfpos) ∨ (u = b ∧ v = f[f.length - 1]'hlast)) := by
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · constructor
    · intro hadj
      have hi0 : i = 0 := by
        by_contra hi0
        exact hnoA u haA i hi (by omega) hadj
      exact Or.inl ⟨rfl, (List.Nodup.getElem_inj_iff hfnd).mpr hi0⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rw [h]
        exact (hAcomplete u haA hfpos).symm
      · exact absurd h hab
  · constructor
    · intro hadj
      have hilast : i = f.length - 1 := by
        by_contra hilast
        exact hnoB u hbB i hi (by omega) hadj
      exact Or.inr ⟨rfl, (List.Nodup.getElem_inj_iff hfnd).mpr hilast⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hab.symm
      · rw [h]
        exact (hBcomplete u hbB hlast).symm

/-- A path outside a cube whose ends are complete to `A` and `B` and whose interior misses `A ∪ B`
has length two in any graph in `F₅`, since a longer path combines with a square in `(A, B)` to form
a long prism. -/
private theorem length_eq_two_of_path_ends_complete_ab {V : Type*}
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : IsCube G A B C D)
    {f : List V} (hfpath : IsPathList G f) (hlen : 2 ≤ f.length)
    (hfout : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D)
    (hAcomplete : ∀ a ∈ A, ∀ h0 : 0 < f.length, G.Adj (f[0]'h0) a)
    (hBcomplete : ∀ b ∈ B, ∀ hlast : f.length - 1 < f.length,
      G.Adj (f[f.length - 1]'hlast) b)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), i < f.length - 1 → ¬ G.Adj b (f[i]'hi))
    (hnoA : ∀ a ∈ A, ∀ (i : ℕ) (hi : i < f.length), 0 < i → ¬ G.Adj a (f[i]'hi)) :
    f.length = 2 := by
  obtain ⟨⟨-, nA, -, -, -⟩, -, sAB, -⟩ := hcube
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  obtain ⟨a₁, ha₁A⟩ := nA
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left sAB ha₁A
  obtain ⟨-, -, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    square_adj hsq
  have hcross12 : ∀ u ∈ [a₁, b₁], ∀ v ∈ [a₂, b₂],
      (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
    · exact ⟨fun hadj => absurd hadj n02,
        by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [absurd h ne23, absurd h ne01]⟩
    · exact ⟨fun hadj => absurd hadj n13,
        by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h ne01.symm, absurd h ne23.symm]⟩
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => e12⟩
  have hcross13 := adj_pair_path_iff G A B hfnd hfpos hlast hAcomplete hBcomplete hnoB hnoA
    ha₁A hb₁B ne01
  have hcross23 := adj_pair_path_iff G A B hfnd hfpos hlast hAcomplete hBcomplete hnoB hnoA
    ha₂A hb₂B ne23.symm
  have hprism : FormPrism G ![a₁, a₂, f[0]'hfpos]
      ![b₁, b₂, f[f.length - 1]'hlast] [a₁, b₁] [a₂, b₂] f := by
    refine formPrism_of_data e30.symm (hAcomplete a₁ ha₁A hfpos).symm
      (hAcomplete a₂ ha₂A hfpos).symm e12
      (hBcomplete b₁ hb₁B hlast).symm (hBcomplete b₂ hb₂B hlast).symm
      ne01 ne02 (hfne _ (List.getElem_mem hlast) a₁ (Or.inl (Or.inl (Or.inl ha₁A)))).symm
      ne13.symm ne23.symm (hfne _ (List.getElem_mem hlast) a₂ (Or.inl (Or.inl (Or.inl ha₂A)))).symm
      (hfne _ (List.getElem_mem hfpos) b₁ (Or.inl (Or.inl (Or.inr hb₁B))))
      (hfne _ (List.getElem_mem hfpos) b₂ (Or.inl (Or.inl (Or.inr hb₂B)))) ?_
      ⟨isPathList_pair e01, rfl, rfl⟩
      ⟨isPathList_pair e23.symm, rfl, rfl⟩
      (isPathFrom_self hfpath hfpos) hcross12 hcross13 hcross23
    intro he
    have := (List.Nodup.getElem_inj_iff hfnd).mp he
    omega
  have hle : f.length ≤ 2 := by
    by_contra hle
    have hlong : 1 < pathLength f := by
      unfold pathLength
      omega
    exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩
  omega

/-- Adjoining an outside edge `(u, v)` with `u` complete to `A`, `v` complete to `B`, and all other
attachments to the cube absent enlarges `(A, B, C, D)` to a cube `(A, B, C ∪ {u}, D ∪ {v})`. -/
private theorem isCube_adjoin_edge {V : Type*}
    (G : SimpleGraph V) (A B C D : Set V) (hcube : IsCube G A B C D)
    {u v : V} (huout : u ∉ A ∪ B ∪ C ∪ D) (hvout : v ∉ A ∪ B ∪ C ∪ D)
    (huv : G.Adj u v)
    (huA : ∀ a ∈ A, G.Adj u a) (hvB : ∀ b ∈ B, G.Adj v b)
    (huB : ∀ b ∈ B, ¬ G.Adj b u) (hvA : ∀ a ∈ A, ¬ G.Adj a v)
    (huCD : ∀ z ∈ C ∪ D, ¬ G.Adj z u) (hvCD : ∀ z ∈ C ∪ D, ¬ G.Adj z v) :
    IsCube G A B (C ∪ {u}) (D ∪ {v}) := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hmA : ∀ {x : V}, x ∈ A → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {x : V}, x ∈ B → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {x : V}, x ∈ C → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {x : V}, x ∈ D → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hune : ∀ w ∈ A ∪ B ∪ C ∪ D, u ≠ w := fun w hw h => huout (h ▸ hw)
  have hvne : ∀ w ∈ A ∪ B ∪ C ∪ D, v ≠ w := fun w hw h => hvout (h ▸ hw)
  obtain ⟨d, hdD⟩ := nD
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have hnewSquare : IsSquare Gᶜ (C ∪ {u}) (D ∪ {v}) u d v c := by
    refine ⟨?_, Or.inr rfl, Or.inl hcC, Or.inl hdD, Or.inr rfl⟩
    apply isHoleList_four
    · apply nodup_four (hune d (hmD hdD)) huv.ne (hune c (hmC hcC))
        (hvne d (hmD hdD)).symm (fun h => Set.disjoint_left.mp dCD hcC (h ▸ hdD))
        (hvne c (hmC hcC))
    · exact ⟨hune d (hmD hdD), fun h => huCD d (Or.inr hdD) h.symm⟩
    · exact ⟨(hvne d (hmD hdD)).symm, fun h => hvCD d (Or.inr hdD) h⟩
    · exact ⟨hvne c (hmC hcC), fun h => hvCD c (Or.inl hcC) h.symm⟩
    · exact ⟨(hune c (hmC hcC)).symm, fun h => huCD c (Or.inl hcC) h⟩
    · simp only [SimpleGraph.compl_adj, not_and, not_not]
      exact fun _ => huv
    · simp only [SimpleGraph.compl_adj, not_and, not_not]
      exact fun _ => hcd.symm
  have hsCD' : SquareConnected Gᶜ (C ∪ {u}) (D ∪ {v}) :=
    squareConnected_adjoin_both sCD
      ⟨d, v, c, hnewSquare, hcC⟩ ⟨c, d, u, isSquare_rev hnewSquare, hdD⟩
  refine ⟨⟨⟨dAB, dAC.union_right (Set.disjoint_singleton_right.mpr (fun h => huout (hmA h))),
    dAD.union_right (Set.disjoint_singleton_right.mpr (fun h => hvout (hmA h))),
    dBC.union_right (Set.disjoint_singleton_right.mpr (fun h => huout (hmB h))),
    dBD.union_right (Set.disjoint_singleton_right.mpr (fun h => hvout (hmB h))),
    (dCD.union_right (Set.disjoint_singleton_right.mpr (fun h => hvout (hmC h)))).union_left
      ((Set.disjoint_singleton_left.mpr (fun h => huout (hmD h))).union_right
        (Set.disjoint_singleton.mpr huv.ne))⟩,
    nA, nB, nC.mono Set.subset_union_left, ⟨d, Or.inl hdD⟩⟩,
    ⟨?_, ?_, ?_, ?_⟩, sAB, hsCD'⟩
  · rintro x hxA y (hyC | rfl)
    · exact cAC hxA hyC
    · exact (huA x hxA).symm
  · rintro x hxB y (hyD | rfl)
    · exact cBD hxB hyD
    · exact (hvB x hxB).symm
  · rintro x hxA y (hyD | rfl)
    · exact aAD hxA hyD
    · exact hvA x hxA
  · rintro x hxB y (hyC | rfl)
    · exact aBC hxB hyC
    · exact huB x hxB

/-- Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `f` be a path outside the cube
with at least two vertices. Suppose the first vertex of `f` is complete to `A` and no other vertex
of `f` has a neighbour in `A`, the last vertex is complete to `B` and no other vertex has a
neighbour in `B`, and `C ∪ D` is anticomplete to `f`. Then we get a contradiction. -/
theorem false_of_path_ends_complete_ab {V : Type*}
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    {f : List V} (hfpath : IsPathList G f) (hlen : 2 ≤ f.length)
    (hfout : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D)
    (hAcomplete : ∀ a ∈ A, ∀ h0 : 0 < f.length, G.Adj (f[0]'h0) a)
    (hBcomplete : ∀ b ∈ B, ∀ hlast : f.length - 1 < f.length,
      G.Adj (f[f.length - 1]'hlast) b)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), i < f.length - 1 →
      ¬ G.Adj b (f[i]'hi))
    (hnoA : ∀ a ∈ A, ∀ (i : ℕ) (hi : i < f.length), 0 < i →
      ¬ G.Adj a (f[i]'hi))
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f}) : False := by
  have hflen : f.length = 2 :=
    length_eq_two_of_path_ends_complete_ab G hG A B C D hcube.1 hfpath hlen hfout
      hAcomplete hBcomplete hnoB hnoA
  have hfpos : 0 < f.length := by omega
  have hi1 : 1 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hf01 : G.Adj (f[0]'hfpos) (f[1]'hi1) := by
    rw [hfpath.adj_iff hfpos hi1]
    omega
  have hlast_eq_one : f[f.length - 1]'hlast = f[1]'hi1 :=
    (List.Nodup.getElem_inj_iff hfpath.2.1).mpr (by omega)
  have hnewCube : IsCube G A B (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1}) :=
    isCube_adjoin_edge G A B C D hcube.1
      (hfout _ (List.getElem_mem hfpos)) (hfout _ (List.getElem_mem hi1)) hf01
      (fun a ha => hAcomplete a ha hfpos)
      (fun b hb => hlast_eq_one ▸ hBcomplete b hb hlast)
      (fun b hb => hnoB b hb 0 hfpos (by omega))
      (fun a ha => hnoA a ha 1 hi1 (by omega))
      (fun z hz => hCD hz (List.getElem_mem hfpos))
      (fun z hz => hCD hz (List.getElem_mem hi1))
  obtain ⟨-, -, hCeq, -⟩ := hcube.2 A B (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1})
    hnewCube (le_refl A) (le_refl B) Set.subset_union_left Set.subset_union_left
  have hf0C : f[0]'hfpos ∈ C := hCeq ▸ Or.inr rfl
  exact hfout _ (List.getElem_mem hfpos) (Or.inl (Or.inr hf0C))

end PaperLib.PerfectGraph
