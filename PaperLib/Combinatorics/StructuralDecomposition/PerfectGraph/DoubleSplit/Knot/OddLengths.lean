/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.LongPathAntipath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Knots in Berge graphs

Let `(P₁, P₂, Q₁, Q₂)` be a knot in a Berge graph. This file shows that all four have odd length,
and that both paths or both antipaths have length one. Each path closes into a hole through private
neighbours at its ends, so it is odd, and the complement gives the same for the antipaths. A path
and an antipath that are both longer than one edge cannot occur together, by the result on vertices
complete to the interior of an odd path.

## Main results

* `odd_and_short_of_isKnot`: the result on knots in Berge graphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Two shape-lemmas used to read off the knot conditions -/

section Helpers

variable {V : Type*}

/-- Complementary adjacency to a vertex off the list. -/
private theorem compl_adj_iff_of_ne {G : SimpleGraph V} {u z : V} (hne : u ≠ z) :
    Gᶜ.Adj u z ↔ ¬ G.Adj z u := by
  rw [SimpleGraph.compl_adj, SimpleGraph.adj_comm]
  simp [hne]

/-- If every nonneighbour of `w` on an antipath `Q` is one of its ends, then `w` is complete to
the interior of `Q`. -/
private theorem vertexComplete_interior_of_nonadj {G : SimpleGraph V} {Q : List V} {x y w : V}
    (hQ : IsPathFrom Gᶜ Q x y) (h : ∀ u ∈ Q, ¬ G.Adj u w → (u = x ∨ u = y)) :
    VertexComplete G w {z : V | z ∈ interior Q} := by
  intro z hz
  obtain ⟨hzQ, hzx, hzy⟩ := (mem_interior_iff_of_pathFrom hQ).mp hz
  by_contra hadj
  rcases h z hzQ (fun hh => hadj hh.symm) with h1 | h1
  · exact hzx h1
  · exact hzy h1

/-- If every neighbour of `w` on a path `P` is one of its ends, then `w` has no neighbour in the
interior of `P`. -/
private theorem no_interior_adj_of_adj_ends {G : SimpleGraph V} {P : List V} {a b w : V}
    (hP : IsPathFrom G P a b) (h : ∀ u ∈ P, G.Adj u w → (u = a ∨ u = b)) :
    ∀ z ∈ interior P, ¬ G.Adj z w := by
  intro z hz hadj
  obtain ⟨hzP, hza, hzb⟩ := (mem_interior_iff_of_pathFrom hP).mp hz
  rcases h z hzP hadj with h1 | h1
  · exact hza h1
  · exact hzb h1

/-- Eliminate a long odd path `P` together with a long antipath `Q` using the knot edge and
nonedge clauses and a third vertex `c` complete to the interior of `Q`. -/
private theorem false_of_long_path_and_antipath_clauses [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {P Q : List V} {a b x y c : V}
    (hP : IsPathFrom G P a b) (hPodd : Odd (pathLength P)) (hPlong : 3 ≤ pathLength P)
    (hQ : IsPathFrom Gᶜ Q x y) (hQlong : 3 ≤ pathLength Q)
    (hdisj : ∀ w ∈ P, w ∉ Q) (hcP : ∀ w ∈ interior P, ¬ G.Adj c w)
    (hcQ : VertexComplete G c {z : V | z ∈ interior Q})
    (hE : ∀ u ∈ P, ∀ w ∈ ({x, y} : Set V), G.Adj u w ↔ ((u = a ∧ w = x) ∨ (u = b ∧ w = y)))
    (hN : ∀ u ∈ Q, ∀ w ∈ ({a, b} : Set V), ¬ G.Adj u w ↔ ((w = a ∧ u = y) ∨ (w = b ∧ u = x))) :
    False := by
  have haP : a ∈ P := (isPathFrom_ends_mem hP).1
  have hbP : b ∈ P := (isPathFrom_ends_mem hP).2
  have hab : a ≠ b := isPathFrom_ends_ne hP (by omega)
  have hxy : x ≠ y := isPathFrom_ends_ne hQ (by omega)
  refine no_long_path_and_antipath hG hP hPodd hPlong hQ hQlong hdisj ?_ ?_ hcQ hcP
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine vertexComplete_interior_of_nonadj hQ fun u hu hn => ?_
    rcases (hN u hu a (by simp)).mp hn with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact absurd h hab
  · refine vertexComplete_interior_of_nonadj hQ fun u hu hn => ?_
    rcases (hN u hu b (by simp)).mp hn with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h.symm hab
    · exact Or.inl h
  · exact (hE a haP x (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact (hE b hbP y (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)
  · intro hadj
    rcases (hE a haP y (by simp)).mp hadj with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy h.symm
    · exact hab h
  · intro hadj
    rcases (hE b hbP x (by simp)).mp hadj.symm with ⟨h, -⟩ | ⟨-, h⟩
    · exact hab h.symm
    · exact hxy h
  · refine no_interior_adj_of_adj_ends hP fun u hu hadj => ?_
    rcases (hE u hu x (by simp)).mp hadj with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h hxy
  · refine no_interior_adj_of_adj_ends hP fun u hu hadj => ?_
    rcases (hE u hu y (by simp)).mp hadj with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h.symm hxy
    · exact Or.inr h

end Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- All four paths and antipaths of a knot in a Berge graph have odd length. -/
private theorem odd_lengths_of_isKnot {G : SimpleGraph V} (hG : IsBerge G)
    {P₁ P₂ Q₁ Q₂ : List V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂) :
    Odd (pathLength P₁) ∧ Odd (pathLength P₂) ∧ Odd (pathLength Q₁) ∧ Odd (pathLength Q₂) := by
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP1, hP2, hQ1, hQ2,
    d12, d1q1, d1q2, d2q1, d2q2, -,
    lP1, lP2, lQ1, lQ2, hanti, hcomp, hE11, hE12, hE21, hE22, hN11, hN12, hN31, hN42⟩ := hknot
  have hGc : IsBerge Gᶜ := hG.compl
  have hb₁P₁ : b₁ ∈ P₁ := (isPathFrom_ends_mem hP1).2
  have ha₂P₂ : a₂ ∈ P₂ := (isPathFrom_ends_mem hP2).1
  have hb₂P₂ : b₂ ∈ P₂ := (isPathFrom_ends_mem hP2).2
  have hx₁Q₁ : x₁ ∈ Q₁ := (isPathFrom_ends_mem hQ1).1
  have hx₂Q₂ : x₂ ∈ Q₂ := (isPathFrom_ends_mem hQ2).1
  have hy₂Q₂ : y₂ ∈ Q₂ := (isPathFrom_ends_mem hQ2).2
  have ha₁b₁ : a₁ ≠ b₁ := isPathFrom_ends_ne hP1 lP1
  have ha₂b₂ : a₂ ≠ b₂ := isPathFrom_ends_ne hP2 lP2
  have hx₁y₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ1 lQ1
  have hx₂y₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ2 lQ2
  have hb₁a₂c : Gᶜ.Adj b₁ a₂ :=
    (SimpleGraph.compl_adj G b₁ a₂).mpr ⟨fun h => d12 b₁ hb₁P₁ (h ▸ ha₂P₂), hanti hb₁P₁ ha₂P₂⟩
  have hb₁b₂c : Gᶜ.Adj b₁ b₂ :=
    (SimpleGraph.compl_adj G b₁ b₂).mpr ⟨fun h => d12 b₁ hb₁P₁ (h ▸ hb₂P₂), hanti hb₁P₁ hb₂P₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine odd_of_two_attachments hG hP1 lP1
      (fun h => d1q1 x₁ h hx₁Q₁) (fun h => d1q2 y₂ h hy₂Q₂) (hcomp hx₁Q₁ hy₂Q₂) ?_ ?_
    · intro z hz; rw [SimpleGraph.adj_comm, hE11 z hz x₁ (by simp)]; simp [hx₁y₁]
    · intro z hz; rw [SimpleGraph.adj_comm, hE12 z hz y₂ (by simp)]; simp [hx₂y₂.symm]
  · refine odd_of_two_attachments hG hP2 lP2
      (fun h => d2q1 x₁ h hx₁Q₁) (fun h => d2q2 x₂ h hx₂Q₂) (hcomp hx₁Q₁ hx₂Q₂) ?_ ?_
    · intro z hz; rw [SimpleGraph.adj_comm, hE21 z hz x₁ (by simp)]; simp [hx₁y₁]
    · intro z hz; rw [SimpleGraph.adj_comm, hE22 z hz x₂ (by simp)]; simp [hx₂y₂]
  · refine odd_of_two_attachments hGc hQ1 lQ1 (d1q1 b₁ hb₁P₁) (d2q1 a₂ ha₂P₂) hb₁a₂c ?_ ?_
    · intro z hz
      rw [compl_adj_iff_of_ne (fun h => d1q1 b₁ hb₁P₁ (by rw [h]; exact hz)),
        hN11 z hz b₁ (by simp)]
      simp [ha₁b₁.symm]
    · intro z hz
      rw [compl_adj_iff_of_ne (fun h => d2q1 a₂ ha₂P₂ (by rw [h]; exact hz)),
        hN31 z hz a₂ (by simp)]
      simp [ha₂b₂]
  · refine odd_of_two_attachments hGc hQ2 lQ2 (d1q2 b₁ hb₁P₁) (d2q2 b₂ hb₂P₂) hb₁b₂c ?_ ?_
    · intro z hz
      rw [compl_adj_iff_of_ne (fun h => d1q2 b₁ hb₁P₁ (by rw [h]; exact hz)),
        hN12 z hz b₁ (by simp)]
      simp [ha₁b₁.symm]
    · intro z hz
      rw [compl_adj_iff_of_ne (fun h => d2q2 b₂ hb₂P₂ (by rw [h]; exact hz)),
        hN42 z hz b₂ (by simp)]
      simp [ha₂b₂.symm]

omit [DecidableEq V] [Fintype V] in
/-- Let `(P₁, P₂, Q₁, Q₂)` be a knot in a Berge graph. Then `P₁`, `P₂`, `Q₁` and `Q₂` all have odd
length, and either `P₁` and `P₂` both have length one or `Q₁` and `Q₂` both have length one. This is
statement 9.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_and_short_of_isKnot [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (P₁ P₂ Q₁ Q₂ :
    List V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂) :
    (Odd (pathLength P₁) ∧ Odd (pathLength P₂) ∧
      Odd (pathLength Q₁) ∧ Odd (pathLength Q₂)) ∧
    ((pathLength P₁ = 1 ∧ pathLength P₂ = 1) ∨
      (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨oddP₁, oddP₂, oddQ₁, oddQ₂⟩ := odd_lengths_of_isKnot hG hknot
  refine ⟨⟨oddP₁, oddP₂, oddQ₁, oddQ₂⟩, ?_⟩
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP1, hP2, hQ1, hQ2,
    -, d1q1, d1q2, d2q1, d2q2, -,
    lP1, lP2, -, -, hanti, -, hE11, hE12, hE21, hE22, hN11, hN12, hN31, hN42⟩ := hknot
  have ha₁P₁ : a₁ ∈ P₁ := (isPathFrom_ends_mem hP1).1
  have ha₂P₂ : a₂ ∈ P₂ := (isPathFrom_ends_mem hP2).1
  have ha₁b₁ : a₁ ≠ b₁ := isPathFrom_ends_ne hP1 lP1
  have ha₂b₂ : a₂ ≠ b₂ := isPathFrom_ends_ne hP2 lP2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hcP, hcQ⟩ := hcon
  have hlongP : 3 ≤ pathLength P₁ ∨ 3 ≤ pathLength P₂ := by
    by_contra h; push Not at h
    obtain ⟨k₁, hk₁⟩ := oddP₁; obtain ⟨k₂, hk₂⟩ := oddP₂; exact hcP ⟨by omega, by omega⟩
  have hlongQ : 3 ≤ pathLength Q₁ ∨ 3 ≤ pathLength Q₂ := by
    by_contra h; push Not at h
    obtain ⟨k₁, hk₁⟩ := oddQ₁; obtain ⟨k₂, hk₂⟩ := oddQ₂; exact hcQ ⟨by omega, by omega⟩
  have hcP₁ : ∀ w ∈ interior P₁, ¬ G.Adj a₂ w := fun w hw hadj =>
    hanti (interior_subset hw) ha₂P₂ hadj.symm
  have hcP₂ : ∀ w ∈ interior P₂, ¬ G.Adj a₁ w := fun w hw hadj =>
    hanti ha₁P₁ (interior_subset hw) hadj
  have ha₂Q₁ : VertexComplete G a₂ {z : V | z ∈ interior Q₁} :=
    vertexComplete_interior_of_nonadj hQ1 fun u hu hn =>
      ((hN31 u hu a₂ (by simp)).mp hn).elim (fun h => Or.inr h.2) fun h => absurd h.1 ha₂b₂
  have ha₂Q₂ : VertexComplete G a₂ {z : V | z ∈ interior Q₂} :=
    vertexComplete_interior_of_nonadj hQ2 fun u hu hn =>
      ((hN42 u hu a₂ (by simp)).mp hn).elim (fun h => Or.inl h.2) fun h => absurd h.1 ha₂b₂
  have ha₁Q₁ : VertexComplete G a₁ {z : V | z ∈ interior Q₁} :=
    vertexComplete_interior_of_nonadj hQ1 fun u hu hn =>
      ((hN11 u hu a₁ (by simp)).mp hn).elim (fun h => Or.inr h.2) fun h => absurd h.1 ha₁b₁
  rcases hlongP with hPlong | hPlong <;> rcases hlongQ with hQlong | hQlong
  · exact false_of_long_path_and_antipath_clauses hG hP1 oddP₁ hPlong hQ1 hQlong
      d1q1 hcP₁ ha₂Q₁ hE11 hN11
  · exact false_of_long_path_and_antipath_clauses hG hP1 oddP₁ hPlong hQ2 hQlong
      d1q2 hcP₁ ha₂Q₂ hE12 hN12
  · exact false_of_long_path_and_antipath_clauses hG hP2 oddP₂ hPlong hQ1 hQlong
      d2q1 hcP₂ ha₁Q₁ hE21 hN31
  · have hQ2r : IsPathFrom Gᶜ Q₂.reverse y₂ x₂ := isPathFrom_reverse hQ2
    have hQ2rlen : 3 ≤ pathLength Q₂.reverse := by rwa [pathLength_reverse]
    have ha₁Q₂r : VertexComplete G a₁ {z : V | z ∈ interior Q₂.reverse} :=
      vertexComplete_interior_of_nonadj hQ2r fun u hu hn =>
        ((hN12 u (List.mem_reverse.mp hu) a₁ (by simp)).mp hn).elim
          (fun h => Or.inl h.2) fun h => absurd h.1 ha₁b₁
    exact false_of_long_path_and_antipath_clauses hG hP2 oddP₂ hPlong hQ2r hQ2rlen
      (fun w hw hmem => d2q2 w hw (List.mem_reverse.mp hmem)) hcP₂ ha₁Q₂r
      (fun u hu w hw => hE22 u hu w
        (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto))
      (fun u hu w hw => hN42 u (List.mem_reverse.mp hu) w hw)

end PaperLib.PerfectGraph
