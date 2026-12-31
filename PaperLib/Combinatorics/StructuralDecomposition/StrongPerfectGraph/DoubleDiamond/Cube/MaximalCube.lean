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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Maximal cubes

A double diamond contains a cube in which each of the four sets has two vertices. So a finite graph
with a double diamond has a maximal cube. No vertices can be added to a maximal cube. This file
gives the ways to add vertices that later proofs rule out: a set `U` can be added to `C` and a set
`W` to `D` when they have the right neighbours in `A` and `B`, and antisquares join their vertices
to the old ones.

## Main results

* `IsDoubleDiamond.isCube`: the cube in a double diamond
* `IsCube.exists_maximalCube`: a finite graph with a cube has a maximal cube
* `MaximalCube.false_of_add_vertices`: no vertices can be added to `C` and `D`
* `MaximalCube.false_of_add_edge_CD`, `MaximalCube.false_of_add_edge_AB`: the two ends of an edge
  cannot be added to `C` and `D`, nor to `A` and `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C D : Set V}

/-- A double diamond `a₁, …, a₄, b₁, …, b₄` gives the cube with `A = {a₁, a₂}`, `B = {b₁, b₂}`,
`C = {a₃, a₄}` and `D = {b₄, b₃}`. -/
theorem IsDoubleDiamond.isCube {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V}
    (h : IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    IsCube G {a₁, a₂} {b₁, b₂} {a₃, a₄} {b₄, b₃} := by
  obtain ⟨hnd, ⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩, ⟨k₁₂, k₁₃, k₁₄, k₂₃, k₂₄, k₃₄⟩, ⟨e₁, e₂, e₃, e₄⟩,
    ⟨n₁₂, n₁₃, n₁₄, n₂₁, n₂₃, n₂₄, n₃₁, n₃₂, n₃₄, n₄₁, n₄₂, n₄₃⟩⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  have hsq : IsSquareIn G {a₁, a₂} {b₁, b₂} a₁ b₁ b₂ a₂ := isSquareIn_of_adj (by simp) (by simp)
    (by simp) (by simp) e₁ k₁₂ e₂ h₁₂ n₁₂ n₂₁ (by tauto) (by tauto)
  have hsq' : IsSquareIn Gᶜ {a₃, a₄} {b₄, b₃} a₃ b₄ b₃ a₄ := isSquareIn_compl_of_adj (by simp)
    (by simp) (by simp) (by simp) n₃₄ (fun h => k₃₄ h.symm) n₄₃ h₃₄ e₃ e₄
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨a₁, by simp⟩, ⟨b₁, by simp⟩, ⟨a₃, by simp⟩, ⟨b₄, by simp⟩,
    ?_, ?_, ?_, ?_, hsq.isHoleList.squareConnected_pair, hsq'.isHoleList.squareConnected_pair⟩
  any_goals
    rw [Set.disjoint_left]
    grind
  all_goals
    simp only [SimpleGraph.IsCompleteBetween, SimpleGraph.IsAntiCompleteBetween]
    grind [SimpleGraph.adj_comm]

/-- A finite graph with a cube has a maximal cube. -/
theorem IsCube.exists_maximalCube [Finite V] (h : IsCube G A B C D) :
    ∃ A B C D : Set V, MaximalCube G A B C D := by
  obtain ⟨⟨A, B, C, D⟩, h, hmax⟩ := (Set.toFinite
    {(A, B, C, D) : Set V × Set V × Set V × Set V | IsCube G A B C D}).exists_maximal
      ⟨(A, B, C, D), h⟩
  refine ⟨A, B, C, D, h, fun {A' B' C' D'} h' hA hB hC hD => ?_⟩
  obtain ⟨hA', hB', hC', hD'⟩ := hmax (y := (A', B', C', D')) h' ⟨hA, hB, hC, hD⟩
  exact ⟨hA.antisymm hA', hB.antisymm hB', hC.antisymm hC', hD.antisymm hD'⟩

/-- Let `(A, B, C, D)` be a maximal cube, and let `U` and `W` be disjoint sets outside it that are
not both empty. Suppose that `U` is complete to `A` and anticomplete to `B`, and `W` is complete to
`B` and anticomplete to `A`. Then there cannot be an antisquare from each vertex of `U` to `C` and
from each vertex of `W` to `D`, since `U` could be added to `C` and `W` to `D`. -/
theorem MaximalCube.false_of_add_vertices (h : MaximalCube G A B C D) {U W : Set V}
    (hne : (U ∪ W).Nonempty) (hUW : Disjoint U W) (hU : ∀ u ∈ U, u ∉ A ∪ B ∪ C ∪ D)
    (hW : ∀ w ∈ W, w ∉ A ∪ B ∪ C ∪ D) (hAU : G.IsCompleteBetween A U)
    (hBW : G.IsCompleteBetween B W) (hAW : G.IsAntiCompleteBetween A W)
    (hBU : G.IsAntiCompleteBetween B U)
    (hsqU : ∀ u ∈ U, ∃ d₁ d₂, ∃ c ∈ C, IsSquareIn Gᶜ (C ∪ U) (D ∪ W) u d₁ d₂ c)
    (hsqW : ∀ w ∈ W, ∃ c₁ c₂, ∃ d ∈ D, IsSquareIn Gᶜ (C ∪ U) (D ∪ W) c₁ w d c₂) : False := by
  have hcube := h.toIsCube
  have hdisj : ∀ {S T : Set V}, T ⊆ A ∪ B ∪ C ∪ D → (∀ u ∈ S, u ∉ A ∪ B ∪ C ∪ D) → Disjoint T S :=
    fun hT hS => Set.disjoint_right.mpr fun u hu huT => hS u hu (hT huT)
  have hA : A ⊆ A ∪ B ∪ C ∪ D := fun _ h => Or.inl (Or.inl (Or.inl h))
  have hB : B ⊆ A ∪ B ∪ C ∪ D := fun _ h => Or.inl (Or.inl (Or.inr h))
  have hC : C ⊆ A ∪ B ∪ C ∪ D := fun _ h => Or.inl (Or.inr h)
  have hD : D ⊆ A ∪ B ∪ C ∪ D := fun _ h => Or.inr h
  have hnew : IsCube G A B (C ∪ U) (D ∪ W) := by
    refine ⟨hcube.disjoint_A_B, hcube.disjoint_A_C.union_right (hdisj hA hU),
      hcube.disjoint_A_D.union_right (hdisj hA hW), hcube.disjoint_B_C.union_right (hdisj hB hU),
      hcube.disjoint_B_D.union_right (hdisj hB hW), ?_, hcube.nonempty_A, hcube.nonempty_B,
      hcube.nonempty_C.inl, hcube.nonempty_D.inl, ?_, ?_, ?_, ?_, hcube.squareConnected, ?_⟩
    · exact (hcube.disjoint_C_D.union_right (hdisj hC hW)).union_left
        ((hdisj hD hU).symm.union_right hUW)
    · exact fun a ha _ hc => hc.elim (hcube.complete_A_C ha ·) (hAU ha ·)
    · exact fun b hb _ hd => hd.elim (hcube.complete_B_D hb ·) (hBW hb ·)
    · exact fun a ha _ hd => hd.elim (hcube.anticomplete_A_D ha ·) (hAW ha ·)
    · exact fun b hb _ hc => hc.elim (hcube.anticomplete_B_C hb ·) (hBU hb ·)
    · exact hcube.antisquareConnected.extend Set.subset_union_left Set.subset_union_left
        (fun u hu => hsqU u (hu.1.resolve_left hu.2)) fun w hw => hsqW w (hw.1.resolve_left hw.2)
  obtain ⟨-, -, hC', hD'⟩ := h.eq_of_subset hnew subset_rfl subset_rfl Set.subset_union_left
    Set.subset_union_left
  obtain ⟨v, hv | hv⟩ := hne
  · exact hU v hv (hC (hC' ▸ Or.inr hv))
  · exact hW v hv (hD (hD' ▸ Or.inr hv))

/-- Let `uv` be an edge outside a maximal cube `(A, B, C, D)`, where `u` is complete to `A` and
anticomplete to `B`, and `v` is complete to `B` and anticomplete to `A`. Then no edge `cd` with
`c ∈ C` and `d ∈ D` is anticomplete to `{u, v}`, since `u` could be added to `C` and `v` to `D`. -/
theorem MaximalCube.false_of_add_edge_CD (h : MaximalCube G A B C D) {u v c d : V}
    (hu : u ∉ A ∪ B ∪ C ∪ D) (hv : v ∉ A ∪ B ∪ C ∪ D) (huv : G.Adj u v)
    (huA : VertexComplete G u A) (huB : VertexAnticomplete G u B) (hvB : VertexComplete G v B)
    (hvA : VertexAnticomplete G v A) (hc : c ∈ C) (hd : d ∈ D) (hcd : G.Adj c d)
    (huc : ¬ G.Adj u c) (hud : ¬ G.Adj u d) (hvc : ¬ G.Adj v c) (hvd : ¬ G.Adj v d) : False := by
  have hsq : IsSquareIn Gᶜ (C ∪ {u}) (D ∪ {v}) u d v c := isSquareIn_compl_of_adj (Or.inr rfl)
    (Or.inl hc) (Or.inl hd) (Or.inr rfl) hud (fun h => hvd h.symm) (fun h => hvc h.symm) huc huv hcd
  refine h.false_of_add_vertices (U := {u}) (W := {v}) ⟨u, Or.inl rfl⟩
    (Set.disjoint_singleton.mpr huv.ne) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ rfl
    exact hu
  · rintro _ rfl
    exact hv
  · rintro a ha _ rfl
    exact (huA a ha).symm
  · rintro b hb _ rfl
    exact (hvB b hb).symm
  · rintro a ha _ rfl hadj
    exact hvA a ha hadj.symm
  · rintro b hb _ rfl hadj
    exact huB b hb hadj.symm
  · rintro _ rfl
    exact ⟨d, v, c, hc, hsq⟩
  · rintro _ rfl
    exact ⟨c, u, d, hd, hsq.reverse⟩

/-- Let `uv` be an edge outside a maximal cube `(A, B, C, D)`, where `u` is complete to `C` and
anticomplete to `D`, and `v` is complete to `D` and anticomplete to `C`. Then no edge `ab` with
`a ∈ A` and `b ∈ B` has `ua` and `vb` as edges and `ub` and `va` as nonedges, since `u` could be
added to `A` and `v` to `B`. -/
theorem MaximalCube.false_of_add_edge_AB (h : MaximalCube G A B C D) {u v a b : V}
    (hu : u ∉ A ∪ B ∪ C ∪ D) (hv : v ∉ A ∪ B ∪ C ∪ D) (huv : G.Adj u v)
    (huC : VertexComplete G u C) (huD : VertexAnticomplete G u D) (hvD : VertexComplete G v D)
    (hvC : VertexAnticomplete G v C) (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b)
    (hua : G.Adj u a) (hub : ¬ G.Adj u b) (hvb : G.Adj v b) (hva : ¬ G.Adj v a) : False := by
  have hsq : IsSquareIn G (A ∪ {u}) (B ∪ {v}) u v b a := isSquareIn_of_adj (Or.inr rfl)
    (Or.inl ha) (Or.inr rfl) (Or.inl hb) huv hvb hab hua hub (fun h => hva h.symm)
    (fun h => hu (Or.inl (Or.inl (Or.inr (h ▸ hb)))))
    (fun h => hv (Or.inl (Or.inl (Or.inl (h ▸ ha)))))
  have hK : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by grind
  refine h.compl.false_of_add_vertices (U := {u}) (W := {v}) ⟨u, Or.inl rfl⟩
    (Set.disjoint_singleton.mpr huv.ne) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ rfl
    rwa [hK]
  · rintro _ rfl
    rwa [hK]
  · rintro d hd _ rfl
    exact ⟨fun h => hu (Or.inr (h ▸ hd)), fun h => huD d hd h.symm⟩
  · rintro c hc _ rfl
    exact ⟨fun h => hv (Or.inl (Or.inr (h ▸ hc))), fun h => hvC c hc h.symm⟩
  · rintro d hd _ rfl hadj
    exact hadj.2 (hvD d hd).symm
  · rintro c hc _ rfl hadj
    exact hadj.2 (huC c hc).symm
  · rintro _ rfl
    rw [compl_compl]
    exact ⟨v, b, a, ha, hsq⟩
  · rintro _ rfl
    rw [compl_compl]
    exact ⟨u, a, b, hb, hsq⟩

end PaperLib.PerfectGraph
