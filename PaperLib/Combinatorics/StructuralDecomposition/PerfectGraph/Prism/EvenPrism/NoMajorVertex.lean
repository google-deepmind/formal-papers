/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.RungParity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No major vertex when the third path is avoided

Let `F` have no attachments on the third path of a prism, and no major vertex if the prism is even.
Then `F` has no major vertex at all. A major vertex would see `a₁` and `b₂`, and the hole through it
and the third path would make the prism even.

## Main results

* `not_major_of_no_attachment_in_third`: no vertex of `F` is major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If a vertex `v` has at least two neighbours in `{c 0, c 1, c 2}` and is not adjacent to `c 2`,
then `v` is adjacent to both `c 0` and `c 1`. -/
private lemma adj_first_two_of_two_le_ncard (G : SimpleGraph V) (c : Fin 3 → V) (v : V)
    (hc : 2 ≤ (({c 0, c 1, c 2} : Set V) ∩ G.neighborSet v).ncard)
    (hc2 : ¬ G.Adj v (c 2)) : G.Adj v (c 0) ∧ G.Adj v (c 1) := by
  have hnot_sub : ∀ u : V, ¬ (({c 0, c 1, c 2} : Set V) ∩ G.neighborSet v ⊆ {u}) := by
    intro u hsub
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle
    omega
  constructor
  · by_contra h
    refine hnot_sub (c 1) ?_
    rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
    rw [SimpleGraph.mem_neighborSet] at hx2
    rcases hx1 with rfl | rfl | rfl
    · exact absurd hx2 h
    · rfl
    · exact absurd hx2 hc2
  · by_contra h
    refine hnot_sub (c 0) ?_
    rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
    rw [SimpleGraph.mem_neighborSet] at hx2
    rcases hx1 with rfl | rfl | rfl
    · rfl
    · exact absurd hx2 h
    · exact absurd hx2 hc2

omit [DecidableEq V] [Fintype V] in
/-- A vertex `v` outside a prism that sees `a 0` and `b 1` and has no neighbour on `R 2` closes a
hole `[b 1, v, a 0] ++ R 2` with the third rung. -/
private lemma hole_through_vertex_and_third_rung (G : SimpleGraph V)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (v : V) (hvK : v ∉ K) (hvR2 : ∀ x ∈ R 2, ¬ G.Adj v x)
    (hva0 : G.Adj v (a 0)) (hvb1 : G.Adj v (b 1)) :
    IsHoleList G ([b 1, v, a 0] ++ R 2) := by
  obtain ⟨htA, htB, hab, hP0, hP1, hP2, h01, h02, h12⟩ := hprism
  have ha0mem : a 0 ∈ R 0 := List.mem_of_mem_head? hP0.2.1
  have hb0mem : b 0 ∈ R 0 := List.mem_of_mem_getLast? hP0.2.2
  have ha1mem : a 1 ∈ R 1 := List.mem_of_mem_head? hP1.2.1
  have hb1mem : b 1 ∈ R 1 := List.mem_of_mem_getLast? hP1.2.2
  have ha2mem : a 2 ∈ R 2 := List.mem_of_mem_head? hP2.2.1
  have hb2mem : b 2 ∈ R 2 := List.mem_of_mem_getLast? hP2.2.2
  have ha0b0 : a 0 ≠ b 0 := hab 0 0
  have ha0b1 : a 0 ≠ b 1 := hab 0 1
  have ha1b1 : a 1 ≠ b 1 := hab 1 1
  have ha0R2 : a 0 ∉ R 2 := fun hmem ↦ by
    rcases (h12 (a 1) ha1mem (a 0) hmem).mp (htA 1 0 (by decide)) with ⟨_, h⟩ | ⟨h, _⟩
    · exact (htA 0 2 (by decide)).ne h
    · exact ha1b1 h
  have hb1R2 : b 1 ∉ R 2 := fun hmem ↦ by
    rcases (h02 (b 0) hb0mem (b 1) hmem).mp (htB 0 1 (by decide)) with ⟨h, _⟩ | ⟨_, h⟩
    · exact ha0b0 h.symm
    · exact (htB 1 2 (by decide)).ne h
  have hvR2' : v ∉ R 2 := fun hmem ↦ hvK (by rw [hK]; exact Or.inr hmem)
  have hnb1a0 : ¬ G.Adj (b 1) (a 0) := fun hadj ↦ by
    rcases (h01 (a 0) ha0mem (b 1) hb1mem).mp hadj.symm with ⟨_, h⟩ | ⟨h, _⟩
    · exact ha1b1 h.symm
    · exact ha0b0 h
  have hPpath : IsPathFrom G [b 1, v, a 0] (b 1) (a 0) := by
    refine isPathFrom_cons ⟨isPathList_pair hva0, rfl, rfl⟩ hvb1.symm ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      push Not
      exact ⟨fun h ↦ hvK (by rw [hK]; exact Or.inl (Or.inr (h ▸ hb1mem))), fun h ↦ ha0b1 h.symm⟩
    · intro x hx hxv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd rfl hxv
      · exact hnb1a0
  refine glue_hole hPpath hP2 ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hb1R2, hvR2', ha0R2]
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · constructor
      · intro hadj
        rcases (h12 (b 1) hb1mem y hy).mp hadj with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h.symm ha1b1
        · exact Or.inr ⟨rfl, h⟩
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
        · exact absurd h.symm ha0b1
        · exact (h12 (b 1) hb1mem (b 2) hb2mem).mpr (Or.inr ⟨rfl, rfl⟩)
    · constructor
      · intro hadj
        exact absurd hadj (hvR2 y hy)
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd (h ▸ ha0mem) (fun hm ↦ hvK (by rw [hK]; exact Or.inl (Or.inl hm)))
        · exact absurd (h ▸ hb1mem) (fun hm ↦ hvK (by rw [hK]; exact Or.inl (Or.inr hm)))
    · constructor
      · intro hadj
        rcases (h02 (a 0) ha0mem y hy).mp hadj with ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl ⟨rfl, h⟩
        · exact absurd h ha0b0
      · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
        · exact (h02 (a 0) ha0mem (a 2) ha2mem).mpr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd h ha0b1
  · have : 0 < (R 2).length := path_length_pos hP2.1
    simp only [List.length_cons, List.length_nil]
    omega

omit [DecidableEq V] [Fintype V] in
/-- If no attachment of `F` lies on the third path, and no vertex of `F` is major when the prism is
even, then no vertex of `F` is major. A major vertex would close a hole with the third path, forcing
the prism to be even. -/
theorem not_major_of_no_attachment_in_third [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hFmaj : IsEvenPrism G a b (R 0) (R 1) (R 2) → ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hR₃ : ∀ v ∈ attachments G F K, v ∉ R 2) :
    ∀ v ∈ F, ¬ MajorForPrism G a b v := by
  classical
  have := Fintype.ofFinite V
  intro v hv hmaj
  obtain ⟨_, _, _, _, _, hP2, _⟩ := id hprism
  have hvR2 : ∀ x ∈ R 2, ¬ G.Adj v x := fun x hx hadj ↦
    hR₃ x ⟨by rw [hK]; exact Or.inr hx, v, hv, hadj.symm⟩ hx
  obtain ⟨hva0, _⟩ := adj_first_two_of_two_le_ncard G a v hmaj.1
    (hvR2 (a 2) (List.mem_of_mem_head? hP2.2.1))
  obtain ⟨_, hvb1⟩ := adj_first_two_of_two_le_ncard G b v hmaj.2
    (hvR2 (b 2) (List.mem_of_mem_getLast? hP2.2.2))
  have hhole : IsHoleList G ([b 1, v, a 0] ++ R 2) :=
    hole_through_vertex_and_third_rung G a b R K hprism hK v (hFK hv) hvR2 hva0 hvb1
  have heven2 : Even (pathLength (R 2)) := by
    have := hG.even_of_isHoleList hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at this
    rw [length_eq_pathLength_add_one hP2.1] at this
    rcases this with ⟨k, hk⟩
    exact ⟨k - 2, by omega⟩
  have hparity := formPrism_rungs_same_parity G hG a b (R 0) (R 1) (R 2) hprism
  have heven0 : Even (pathLength (R 0)) := hparity.2.mpr heven2
  have heven1 : Even (pathLength (R 1)) := hparity.1.mp heven0
  exact hFmaj ⟨hprism, heven0, heven1, heven2⟩ v hv hmaj

end PaperLib.PerfectGraph
