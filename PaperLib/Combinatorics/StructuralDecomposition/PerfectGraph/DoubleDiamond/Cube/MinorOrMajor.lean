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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.OneSideNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Vertices outside a maximal cube are minor or major

Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `X` be the set of neighbours in
the cube of a vertex `v` outside it. This file shows that one of two cases holds. In the first case,
`X` lies in one of `A ∪ B`, `C ∪ D`, `A ∪ C`, `B ∪ D`, and `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪
D)`. In the second case, `X` contains one of `A ∪ B`, `C ∪ D`, `A ∪ D`, `B ∪ C`, and the vertices of
`A ∪ D` outside `X` are anticomplete to those of `B ∪ C` outside `X`. The vertex `v` is called minor
in the first case and major in the second. The second case is the first case in the complement, for
the complementary cube `(D, C, A, B)`. The proof uses the results on vertices whose neighbours lie
on two sides of a cube and on a neighbourhood that cannot occur.

## Main results

* `minor_or_major_of_maximalCube`: the two cases

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 14.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `V(K)` written in the order the complementary cube `(D, C, A, B)` uses. -/
private theorem union4_DCAB (A B C D : Set V) : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by
  ext u; simp only [Set.mem_union]; tauto

omit [Fintype V] [DecidableEq V] in
/-- `V(K)` written in the order the swapped cube `(B, A, D, C)` uses. -/
private theorem union4_BADC (A B C D : Set V) : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := by
  ext u; simp only [Set.mem_union]; tauto

omit [Fintype V] [DecidableEq V] in
/-- `V(K)` written in the order the swapped complementary cube `(C, D, B, A)` uses. -/
private theorem union4_CDBA (A B C D : Set V) : C ∪ D ∪ B ∪ A = D ∪ C ∪ A ∪ B := by
  ext u; simp only [Set.mem_union]; tauto

omit [Fintype V] [DecidableEq V] in
/-- Swapping the two pairs of a maximal cube yields a maximal cube. -/
private theorem maximalCube_swap' {G : SimpleGraph V} {A B C D : Set V}
    (h : MaximalCube G A B C D) : MaximalCube G B A D C := by
  refine ⟨isCube_swap h.1, ?_⟩
  intro A' B' C' D' hcube hBA' hAB' hDC' hCD'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 B' A' D' C'
    (isCube_swap hcube) hAB' hBA' hCD' hDC'
  exact ⟨e2, e1, e4, e3⟩

omit [Fintype V] [DecidableEq V] in
/-- If `X` contains one of the four major two-side unions of a cube in a Berge graph, then
`(A ∪ D) \ X` is anticomplete to `(B ∪ C) \ X`. -/
private theorem anticomplete_of_major_sup {G : SimpleGraph V} (hBerge : IsBerge G)
    {A B C D X X' : Set V} (hcube : IsCube G A B C D) {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D)
    (hX'def : X' = Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B))
    (hX'mem : ∀ u : V, u ∈ A ∪ B ∪ C ∪ D → (u ∈ X' ↔ u ∉ X))
    (hX'sub : X' ⊆ A ∪ B ∪ C ∪ D)
    (h2 : A ∪ B ⊆ X ∨ C ∪ D ⊆ X ∨ A ∪ D ⊆ X ∨ B ∪ C ⊆ X) :
    G.IsAntiCompleteBetween ((A ∪ D) \ X) ((B ∪ C) \ X) := by
  have hv' : v ∉ D ∪ C ∪ A ∪ B := by rw [union4_DCAB]; exact hv
  have hsub' : X' ⊆ D ∪ C ∨ X' ⊆ A ∪ B ∨ X' ⊆ D ∪ A ∨ X' ⊆ C ∪ B := by
    have key : ∀ S T : Set V, (∀ u : V, u ∈ A ∪ B ∪ C ∪ D → u ∈ S ∨ u ∈ T) →
        S ⊆ X → X' ⊆ T := by
      intro S T hcov hSX u hu
      rcases hcov u (hX'sub hu) with h | h
      · exact absurd (hSX h) ((hX'mem u (hX'sub hu)).mp hu)
      · exact h
    rcases h2 with h | h | h | h
    · refine Or.inl (key (A ∪ B) (D ∪ C) ?_ h)
      rintro u (((hu | hu) | hu) | hu)
      exacts [Or.inl (Or.inl hu), Or.inl (Or.inr hu), Or.inr (Or.inr hu), Or.inr (Or.inl hu)]
    · refine Or.inr (Or.inl (key (C ∪ D) (A ∪ B) ?_ h))
      rintro u (((hu | hu) | hu) | hu)
      exacts [Or.inr (Or.inl hu), Or.inr (Or.inr hu), Or.inl (Or.inl hu), Or.inl (Or.inr hu)]
    · refine Or.inr (Or.inr (Or.inr (key (A ∪ D) (C ∪ B) ?_ h)))
      rintro u (((hu | hu) | hu) | hu)
      exacts [Or.inl (Or.inl hu), Or.inr (Or.inr hu), Or.inr (Or.inl hu), Or.inl (Or.inr hu)]
    · refine Or.inr (Or.inr (Or.inl (key (B ∪ C) (D ∪ A) ?_ h)))
      rintro u (((hu | hu) | hu) | hu)
      exacts [Or.inr (Or.inr hu), Or.inl (Or.inl hu), Or.inl (Or.inr hu), Or.inr (Or.inl hu)]
  have hcompl := complete_of_neighbours_on_two_sides
    (G := Gᶜ) hBerge.compl (isCube_compl hcube) hv' (X := X') hX'def hsub'
  intro p hp q hq hadj
  have hpK : p ∈ A ∪ B ∪ C ∪ D := hp.1.elim (fun h => Or.inl (Or.inl (Or.inl h))) Or.inr
  have hqK : q ∈ A ∪ B ∪ C ∪ D :=
    hq.1.elim (fun h => Or.inl (Or.inl (Or.inr h))) (fun h => Or.inl (Or.inr h))
  have hpX' : p ∈ X' ∩ (D ∪ A) := ⟨(hX'mem p hpK).mpr hp.2, hp.1.elim Or.inr Or.inl⟩
  have hqX' : q ∈ X' ∩ (C ∪ B) := ⟨(hX'mem q hqK).mpr hq.2, hq.1.elim Or.inr Or.inl⟩
  exact (hcompl hpX' hqX').2 hadj

omit [Fintype V] [DecidableEq V] in
/-- When `X` neither lies in any minor two-side union nor contains any major two-side union, one of
the four cube symmetries produces a forbidden major neighbourhood. -/
private theorem false_of_neither_side_condition [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {A B C D X X' : Set V} (hcube : MaximalCube G A B C D) {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D)
    (hX : X = G.neighborSet v ∩ (A ∪ B ∪ C ∪ D))
    (hX'def : X' = Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B))
    (hX'mem : ∀ u : V, u ∈ A ∪ B ∪ C ∪ D → (u ∈ X' ↔ u ∉ X))
    (h1 : ¬ (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D))
    (h2 : ¬ (A ∪ B ⊆ X ∨ C ∪ D ⊆ X ∨ A ∪ D ⊆ X ∨ B ∪ C ⊆ X)) : False := by
  have hXsub : X ⊆ A ∪ B ∪ C ∪ D := hX ▸ Set.inter_subset_right
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := union4_DCAB A B C D
  have hv' : v ∉ D ∪ C ∪ A ∪ B := by rw [hKeq]; exact hv
  have hmeetX' : ∀ S : Set V, S ⊆ A ∪ B ∪ C ∪ D → ¬ (S ⊆ X) → (S ∩ X').Nonempty := by
    intro S hSK hS
    obtain ⟨u, huS, huX⟩ := Set.not_subset.mp hS
    exact ⟨u, huS, (hX'mem u (hSK huS)).mpr huX⟩
  have hnotsubX' : ∀ S : Set V, (S ∩ X).Nonempty → ¬ (S ⊆ X') := by
    rintro S ⟨u, huS, huX⟩ hsub
    exact ((hX'mem u (hXsub huX)).mp (hsub huS)) huX
  push Not at h1 h2
  obtain ⟨hn1, hn2, hn3, hn4⟩ := h1
  obtain ⟨hm1, hm2, hm3, hm4⟩ := h2
  have wit : ∀ S T : Set V, ¬ (X ⊆ S ∪ T) → ∃ u, u ∈ X ∧ u ∉ S ∧ u ∉ T := by
    intro S T h
    obtain ⟨u, huX, huST⟩ := Set.not_subset.mp h
    exact ⟨u, huX, fun hs => huST (Or.inl hs), fun ht => huST (Or.inr ht)⟩
  have mCD : (C ∩ X).Nonempty ∨ (D ∩ X).Nonempty := by
    obtain ⟨u, huX, ha, hb⟩ := wit A B hn1
    rcases hXsub huX with ((h | h) | h) | h
    exacts [absurd h ha, absurd h hb, Or.inl ⟨u, h, huX⟩, Or.inr ⟨u, h, huX⟩]
  have mAB : (A ∩ X).Nonempty ∨ (B ∩ X).Nonempty := by
    obtain ⟨u, huX, hc, hd⟩ := wit C D hn2
    rcases hXsub huX with ((h | h) | h) | h
    exacts [Or.inl ⟨u, h, huX⟩, Or.inr ⟨u, h, huX⟩, absurd h hc, absurd h hd]
  have mBD : (B ∩ X).Nonempty ∨ (D ∩ X).Nonempty := by
    obtain ⟨u, huX, ha, hc⟩ := wit A C hn3
    rcases hXsub huX with ((h | h) | h) | h
    exacts [absurd h ha, Or.inl ⟨u, h, huX⟩, absurd h hc, Or.inr ⟨u, h, huX⟩]
  have mAC : (A ∩ X).Nonempty ∨ (C ∩ X).Nonempty := by
    obtain ⟨u, huX, hb, hd⟩ := wit B D hn4
    rcases hXsub huX with ((h | h) | h) | h
    exacts [Or.inl ⟨u, h, huX⟩, absurd h hb, Or.inr ⟨u, h, huX⟩, absurd h hd]
  have hsplit1 : ((A ∩ X).Nonempty ∧ (D ∩ X).Nonempty) ∨
      ((B ∩ X).Nonempty ∧ (C ∩ X).Nonempty) := by
    by_cases hA : (A ∩ X).Nonempty
    · by_cases hD : (D ∩ X).Nonempty
      · exact Or.inl ⟨hA, hD⟩
      · exact Or.inr ⟨mBD.resolve_right hD, mCD.resolve_right hD⟩
    · exact Or.inr ⟨mAB.resolve_left hA, mAC.resolve_left hA⟩
  have hsplit2 : (¬ (A ⊆ X) ∧ ¬ (C ⊆ X)) ∨ (¬ (B ⊆ X) ∧ ¬ (D ⊆ X)) := by
    by_cases hA : A ⊆ X
    · exact Or.inr ⟨fun hb => hm1 (Set.union_subset hA hb),
        fun hd => hm3 (Set.union_subset hA hd)⟩
    · by_cases hC : C ⊆ X
      · exact Or.inr ⟨fun hb => hm4 (Set.union_subset hb hC),
          fun hd => hm2 (Set.union_subset hC hd)⟩
      · exact Or.inl ⟨hA, hC⟩
  have sA : A ⊆ A ∪ B ∪ C ∪ D := fun _ hu => Or.inl (Or.inl (Or.inl hu))
  have sB : B ⊆ A ∪ B ∪ C ∪ D := fun _ hu => Or.inl (Or.inl (Or.inr hu))
  have sC : C ⊆ A ∪ B ∪ C ∪ D := fun _ hu => Or.inl (Or.inr hu)
  have sD : D ⊆ A ∪ B ∪ C ∪ D := fun _ hu => Or.inr hu
  have hKeq2 : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := union4_BADC A B C D
  have hKeq3 : C ∪ D ∪ B ∪ A = D ∪ C ∪ A ∪ B := union4_CDBA A B C D
  rcases hsplit1 with ⟨hα, hδ⟩ | ⟨hβ, hγ⟩
  · rcases hsplit2 with ⟨hA2, hC2⟩ | ⟨hB2, hD2⟩
    · exact false_of_major_neighbourhood hBerge.compl (maximalCube_swap' (maximalCube_compl hcube))
        (by rw [hKeq3, hKeq]; exact hv) (X := X') (by rw [hKeq3]; exact hX'def)
        (hmeetX' C sC hC2) (hmeetX' A sA hA2) (hnotsubX' D hδ) (hnotsubX' A hα)
    · exact false_of_major_neighbourhood hBerge hcube hv hX hα hδ hB2 hD2
  · rcases hsplit2 with ⟨hA2, hC2⟩ | ⟨hB2, hD2⟩
    · exact false_of_major_neighbourhood hBerge (maximalCube_swap' hcube)
        (by rw [hKeq2]; exact hv) (by rw [hKeq2]; exact hX) hβ hγ hA2 hC2
    · exact false_of_major_neighbourhood hBerge.compl (maximalCube_compl hcube) hv'
        (X := X') hX'def (hmeetX' D sD hD2) (hmeetX' B sB hB2)
        (hnotsubX' C hγ) (hnotsubX' B hβ)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `X` be the set of neighbours
in the cube of a vertex `v` outside it. Then either `X` lies in one of `A ∪ B`, `C ∪ D`, `A ∪ C`, `B
∪ D` and `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`, or `X` contains one of `A ∪ B`, `C ∪ D`, `A ∪
D`, `B ∪ C` and `(A ∪ D) \ X` is anticomplete to `(B ∪ C) \ X`. This is statement 14.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem minor_or_major_of_maximalCube [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (v : V) (hv : v ∉ A ∪ B ∪ C ∪ D)
    (X : Set V) (hX : X = G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) :
    ((X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) ∧
        G.IsCompleteBetween (X ∩ (A ∪ C)) (X ∩ (B ∪ D))) ∨
    ((A ∪ B ⊆ X ∨ C ∪ D ⊆ X ∨ A ∪ D ⊆ X ∨ B ∪ C ⊆ X) ∧
        G.IsAntiCompleteBetween ((A ∪ D) \ X) ((B ∪ C) \ X)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := hG
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := union4_DCAB A B C D
  obtain ⟨X', hX'def⟩ : ∃ Y : Set V, Y = Gᶜ.neighborSet v ∩ (D ∪ C ∪ A ∪ B) := ⟨_, rfl⟩
  have hX'mem : ∀ u : V, u ∈ A ∪ B ∪ C ∪ D → (u ∈ X' ↔ u ∉ X) := by
    intro u hu
    rw [hX'def]
    constructor
    · rintro ⟨hadj, -⟩ hcon
      rw [hX] at hcon
      exact hadj.2 hcon.1
    · intro hcon
      refine ⟨⟨fun he => hv (he ▸ hu), fun hadj => hcon (by rw [hX]; exact ⟨hadj, hu⟩)⟩, ?_⟩
      rw [hKeq]; exact hu
  have hX'sub : X' ⊆ A ∪ B ∪ C ∪ D := by
    intro u hu; rw [hX'def] at hu; rw [← hKeq]; exact hu.2
  by_cases h1 : X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D
  · exact Or.inl ⟨h1, complete_of_neighbours_on_two_sides hBerge hcube.1 hv hX h1⟩
  by_cases h2 : A ∪ B ⊆ X ∨ C ∪ D ⊆ X ∨ A ∪ D ⊆ X ∨ B ∪ C ⊆ X
  · exact Or.inr ⟨h2, anticomplete_of_major_sup hBerge hcube.1 hv hX'def hX'mem hX'sub h2⟩
  exact (false_of_neither_side_condition hBerge hcube hv hX hX'def hX'mem h1 h2).elim

end PaperLib.PerfectGraph
