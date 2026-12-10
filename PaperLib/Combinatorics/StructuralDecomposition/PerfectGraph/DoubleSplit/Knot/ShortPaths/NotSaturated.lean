/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.AdjacentPair
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.EdgeImages
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.MajorPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The case where the common nonneighbours do not saturate

Let a knot have paths of length one and antipaths not both of length one, and let every vertex of
`F` be major for the line graph `L(H)` carried by the knot in the complement. Suppose the vertices
of the knot with no neighbour in `F` do not saturate `L(H)` in the complement. This file applies the
major attachment theorem in the complement. Its first two outcomes are overshadowed appearances of
`K₄` in the complement and in `G`, which are excluded. The third needs the graph `K₃,₃`. The fourth
says that `H` has six vertices, and then both antipaths would have length one. The last outcome
gives two adjacent vertices of `F` whose neighbours in the knot are those of the two ends of one
path, which is an `AdjacentCopyPair`.

## Main results

* `adjacentCopyPair_of_not_saturates`: an adjacent copy pair exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- An edge at a corner vertex distinct from its two cycle edges maps to the third vertex of that
corner triangle. -/
private theorem image_third_edge {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g Gᶜ.induce K) (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    {c : Fin n} {e₁ e₂ : Sym2 (Fin n)} {v₁ v₂ v₃ : V}
    (hNc : N c = ({v₁, v₂, v₃} : Set V))
    (he₁ : e₁ ∈ H.edgeSet) (hi₁ : (↑(phi ⟨e₁, he₁⟩) : V) = v₁)
    (he₂ : e₂ ∈ H.edgeSet) (hi₂ : (↑(phi ⟨e₂, he₂⟩) : V) = v₂)
    {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hinc : e ∈ incidentEdges H c)
    (hne₁ : e ≠ e₁) (hne₂ : e ≠ e₂) :
    (↑(phi ⟨e, he⟩) : V) = v₃ := by
  have hm : (↑(phi ⟨e, he⟩) : V) ∈ N c := lineGraphIso_mem_clique phi N hN c he hinc
  rw [hNc] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h | h
  · exact absurd (edge_eq_of_lineGraphIso_eq phi he he₁ (h.trans hi₁.symm)) hne₁
  · exact absurd (edge_eq_of_lineGraphIso_eq phi he he₂ (h.trans hi₂.symm)) hne₂
  · exact h

omit [DecidableEq V] [Fintype V] in
/-- If five edges of `H` lie in the prescribed lower bound for `f` in `Gᶜ`, then `f` is adjacent in
`Gᶜ` to their five images. -/
private theorem compl_adj_of_five_edges {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)}
    {K : Set V} (phi : H.lineGraph ≃g Gᶜ.induce K) {f : V} {E : Set (Sym2 (Fin n))}
    (hsup : E ⊆ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f (↑(phi ⟨e, he⟩) : V)})
    {e₁ e₂ e₃ e₄ e₅ : Sym2 (Fin n)} {w₁ w₂ w₃ w₄ w₅ : V}
    (he₁ : e₁ ∈ H.edgeSet) (hw₁ : (↑(phi ⟨e₁, he₁⟩) : V) = w₁) (hm₁ : e₁ ∈ E)
    (he₂ : e₂ ∈ H.edgeSet) (hw₂ : (↑(phi ⟨e₂, he₂⟩) : V) = w₂) (hm₂ : e₂ ∈ E)
    (he₃ : e₃ ∈ H.edgeSet) (hw₃ : (↑(phi ⟨e₃, he₃⟩) : V) = w₃) (hm₃ : e₃ ∈ E)
    (he₄ : e₄ ∈ H.edgeSet) (hw₄ : (↑(phi ⟨e₄, he₄⟩) : V) = w₄) (hm₄ : e₄ ∈ E)
    (he₅ : e₅ ∈ H.edgeSet) (hw₅ : (↑(phi ⟨e₅, he₅⟩) : V) = w₅) (hm₅ : e₅ ∈ E) :
    ∀ w ∈ ({w₁, w₂, w₃, w₄, w₅} : Set V), Gᶜ.Adj f w := by
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · rw [← hw₁]; exact adj_of_edge_mem phi hsup he₁ hm₁
  · rw [← hw₂]; exact adj_of_edge_mem phi hsup he₂ hm₂
  · rw [← hw₃]; exact adj_of_edge_mem phi hsup he₃ hm₃
  · rw [← hw₄]; exact adj_of_edge_mem phi hsup he₄ hm₄
  · rw [← hw₅]; exact adj_of_edge_mem phi hsup he₅ hm₅

omit [DecidableEq V] [Fintype V] in
/-- If every `Gᶜ`-neighbour of `f` in `K` comes from one of six prescribed edges, then every
`Gᶜ`-neighbour of `f` in `K` lies in the set of their images. -/
private theorem mem_six_of_compl_adj {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)}
    {K : Set V} (phi : H.lineGraph ≃g Gᶜ.induce K) {f : V}
    {e₁ e₂ e₃ e₄ e₅ e₆ : Sym2 (Fin n)} {T : Set V}
    (hsub : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f (↑(phi ⟨e, he⟩) : V)} ⊆
      ({e₁, e₂, e₃, e₄, e₅, e₆} : Set (Sym2 (Fin n))))
    (h1 : ∀ he : e₁ ∈ H.edgeSet, (↑(phi ⟨e₁, he⟩) : V) ∈ T)
    (h2 : ∀ he : e₂ ∈ H.edgeSet, (↑(phi ⟨e₂, he⟩) : V) ∈ T)
    (h3 : ∀ he : e₃ ∈ H.edgeSet, (↑(phi ⟨e₃, he⟩) : V) ∈ T)
    (h4 : ∀ he : e₄ ∈ H.edgeSet, (↑(phi ⟨e₄, he⟩) : V) ∈ T)
    (h5 : ∀ he : e₅ ∈ H.edgeSet, (↑(phi ⟨e₅, he⟩) : V) ∈ T)
    (h6 : ∀ he : e₆ ∈ H.edgeSet, (↑(phi ⟨e₆, he⟩) : V) ∈ T) :
    ∀ w ∈ K, Gᶜ.Adj f w → w ∈ T := by
  intro w hw hadjw
  obtain ⟨e, he, hmem, rfl⟩ := mem_image_of_adj phi hsub hw hadjw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1 he, h2 he, h3 he, h4 he, h5 he, h6 he]

omit [DecidableEq V] [Fintype V] in
/-- Package a pair of adjacent vertices `(f₁, f₂)` from the last major outcome into the first
`AdjacentCopyPair` pattern. -/
private theorem first_pattern_of_edges {n : ℕ} (G : SimpleGraph V)
    {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K)
    {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    {e12 e23 e34 e41 ex₁ ex₂ ey₁ ey₂ : Sym2 (Fin n)}
    (he12 : e12 ∈ H.edgeSet) (hi12 : (↑(phi ⟨e12, he12⟩) : V) = b₁)
    (he23 : e23 ∈ H.edgeSet) (hi23 : (↑(phi ⟨e23, he23⟩) : V) = a₂)
    (he34 : e34 ∈ H.edgeSet) (hi34 : (↑(phi ⟨e34, he34⟩) : V) = a₁)
    (he41 : e41 ∈ H.edgeSet) (hi41 : (↑(phi ⟨e41, he41⟩) : V) = b₂)
    (hex₁ : ex₁ ∈ H.edgeSet) (hix₁ : (↑(phi ⟨ex₁, hex₁⟩) : V) = x₁)
    (hex₂ : ex₂ ∈ H.edgeSet) (hix₂ : (↑(phi ⟨ex₂, hex₂⟩) : V) = x₂)
    (hey₁ : ey₁ ∈ H.edgeSet) (hiy₁ : (↑(phi ⟨ey₁, hey₁⟩) : V) = y₁)
    (hey₂ : ey₂ ∈ H.edgeSet) (hiy₂ : (↑(phi ⟨ey₂, hey₂⟩) : V) = y₂)
    {f₁ f₂ : V} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (h₁K : f₁ ∉ K) (h₂K : f₂ ∉ K)
    (hnadj : ¬ Gᶜ.Adj f₁ f₂)
    {E₁ E₂ : Set (Sym2 (Fin n))}
    (hsup₁ : E₁ ⊆ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₁ (↑(phi ⟨e, he⟩) : V)})
    (hm₁ : e34 ∈ E₁ ∧ e23 ∈ E₁ ∧ e41 ∈ E₁ ∧ ex₁ ∈ E₁ ∧ ex₂ ∈ E₁)
    (hsub₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₁ (↑(phi ⟨e, he⟩) : V)} ⊆
      ({e12, e23, e34, e41, ex₁, ex₂} : Set (Sym2 (Fin n))))
    (hsup₂ : E₂ ⊆ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₂ (↑(phi ⟨e, he⟩) : V)})
    (hm₂ : e12 ∈ E₂ ∧ e23 ∈ E₂ ∧ e41 ∈ E₂ ∧ ey₁ ∈ E₂ ∧ ey₂ ∈ E₂)
    (hsub₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₂ (↑(phi ⟨e, he⟩) : V)} ⊆
      ({e12, e23, e34, e41, ey₁, ey₂} : Set (Sym2 (Fin n)))) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm₁
  obtain ⟨n1, n2, n3, n4, n5⟩ := hm₂
  exact adjacentCopyPair_of_first_pattern G hknot hP₁ hP₂ hQ₁ hQ₂ hL hf₁ hf₂ h₁K h₂K hnadj
    (compl_adj_of_five_edges phi hsup₁ he34 hi34 m1 he23 hi23 m2 he41 hi41 m3
      hex₁ hix₁ m4 hex₂ hix₂ m5)
    (mem_six_of_compl_adj phi hsub₁ (fun _ => by rw [hi12]; simp) (fun _ => by rw [hi23]; simp)
      (fun _ => by rw [hi34]; simp) (fun _ => by rw [hi41]; simp)
      (fun _ => by rw [hix₁]; simp) (fun _ => by rw [hix₂]; simp))
    (compl_adj_of_five_edges phi hsup₂ he12 hi12 n1 he23 hi23 n2 he41 hi41 n3
      hey₁ hiy₁ n4 hey₂ hiy₂ n5)
    (mem_six_of_compl_adj phi hsub₂ (fun _ => by rw [hi12]; simp) (fun _ => by rw [hi23]; simp)
      (fun _ => by rw [hi34]; simp) (fun _ => by rw [hi41]; simp)
      (fun _ => by rw [hiy₁]; simp) (fun _ => by rw [hiy₂]; simp))

omit [DecidableEq V] [Fintype V] in
/-- Package a pair of adjacent vertices `(f₁, f₂)` from the last major outcome into the second
`AdjacentCopyPair` pattern. -/
private theorem second_pattern_of_edges {n : ℕ} (G : SimpleGraph V)
    {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K)
    {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    {e12 e23 e34 e41 ex₁ ex₂ ey₁ ey₂ : Sym2 (Fin n)}
    (he12 : e12 ∈ H.edgeSet) (hi12 : (↑(phi ⟨e12, he12⟩) : V) = b₁)
    (he23 : e23 ∈ H.edgeSet) (hi23 : (↑(phi ⟨e23, he23⟩) : V) = a₂)
    (he34 : e34 ∈ H.edgeSet) (hi34 : (↑(phi ⟨e34, he34⟩) : V) = a₁)
    (he41 : e41 ∈ H.edgeSet) (hi41 : (↑(phi ⟨e41, he41⟩) : V) = b₂)
    (hex₁ : ex₁ ∈ H.edgeSet) (hix₁ : (↑(phi ⟨ex₁, hex₁⟩) : V) = x₁)
    (hex₂ : ex₂ ∈ H.edgeSet) (hix₂ : (↑(phi ⟨ex₂, hex₂⟩) : V) = x₂)
    (hey₁ : ey₁ ∈ H.edgeSet) (hiy₁ : (↑(phi ⟨ey₁, hey₁⟩) : V) = y₁)
    (hey₂ : ey₂ ∈ H.edgeSet) (hiy₂ : (↑(phi ⟨ey₂, hey₂⟩) : V) = y₂)
    {f₁ f₂ : V} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (h₁K : f₁ ∉ K) (h₂K : f₂ ∉ K)
    (hnadj : ¬ Gᶜ.Adj f₁ f₂)
    {E₁ E₂ : Set (Sym2 (Fin n))}
    (hsup₁ : E₁ ⊆ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₁ (↑(phi ⟨e, he⟩) : V)})
    (hm₁ : e34 ∈ E₁ ∧ e12 ∈ E₁ ∧ e23 ∈ E₁ ∧ ex₁ ∈ E₁ ∧ ey₂ ∈ E₁)
    (hsub₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₁ (↑(phi ⟨e, he⟩) : V)} ⊆
      ({e12, e23, e34, e41, ex₁, ey₂} : Set (Sym2 (Fin n))))
    (hsup₂ : E₂ ⊆ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₂ (↑(phi ⟨e, he⟩) : V)})
    (hm₂ : e34 ∈ E₂ ∧ e12 ∈ E₂ ∧ e41 ∈ E₂ ∧ ey₁ ∈ E₂ ∧ ex₂ ∈ E₂)
    (hsub₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj f₂ (↑(phi ⟨e, he⟩) : V)} ⊆
      ({e12, e23, e34, e41, ey₁, ex₂} : Set (Sym2 (Fin n)))) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm₁
  obtain ⟨n1, n2, n3, n4, n5⟩ := hm₂
  exact adjacentCopyPair_of_second_pattern G hknot hP₁ hP₂ hQ₁ hQ₂ hL hf₁ hf₂ h₁K h₂K hnadj
    (compl_adj_of_five_edges phi hsup₁ he34 hi34 m1 he12 hi12 m2 he23 hi23 m3
      hex₁ hix₁ m4 hey₂ hiy₂ m5)
    (mem_six_of_compl_adj phi hsub₁ (fun _ => by rw [hi12]; simp) (fun _ => by rw [hi23]; simp)
      (fun _ => by rw [hi34]; simp) (fun _ => by rw [hi41]; simp)
      (fun _ => by rw [hix₁]; simp) (fun _ => by rw [hiy₂]; simp))
    (compl_adj_of_five_edges phi hsup₂ he34 hi34 n1 he12 hi12 n2 he41 hi41 n3
      hey₁ hiy₁ n4 hex₂ hix₂ n5)
    (mem_six_of_compl_adj phi hsub₂ (fun _ => by rw [hi12]; simp) (fun _ => by rw [hi23]; simp)
      (fun _ => by rw [hi34]; simp) (fun _ => by rw [hi41]; simp)
      (fun _ => by rw [hiy₁]; simp) (fun _ => by rw [hix₂]; simp))

omit [DecidableEq V] [Fintype V] in
/-- Dispatch the eight orientations of the four-cycle of branch-vertices in the last major
attachment outcome to produce an `AdjacentCopyPair`. -/
private theorem adjacentCopyPair_of_cycle_case {n : ℕ} (G : SimpleGraph V)
    {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K)
    (hFsub : F ⊆ Kᶜ) {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    {c₁ c₂ c₃ c₄ : Fin n} (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (hbv : branchVertices H = {c₁, c₂, c₃, c₄})
    (he12 : s(c₁, c₂) ∈ H.edgeSet) (hi12 : (↑(phi ⟨s(c₁, c₂), he12⟩) : V) = b₁)
    (he23 : s(c₂, c₃) ∈ H.edgeSet) (hi23 : (↑(phi ⟨s(c₂, c₃), he23⟩) : V) = a₂)
    (he34 : s(c₃, c₄) ∈ H.edgeSet) (hi34 : (↑(phi ⟨s(c₃, c₄), he34⟩) : V) = a₁)
    (he41 : s(c₄, c₁) ∈ H.edgeSet) (hi41 : (↑(phi ⟨s(c₄, c₁), he41⟩) : V) = b₂)
    (hNc₁ : N c₁ = {b₁, b₂, x₁}) (hNc₂ : N c₂ = {b₁, a₂, x₂})
    (hNc₃ : N c₃ = {a₁, a₂, y₁}) (hNc₄ : N c₄ = {a₁, b₂, y₂})
    (hn13 : ¬ H.Adj c₁ c₃) (hn24 : ¬ H.Adj c₂ c₄)
    {y y' : V} (hyF : y ∈ F) (hy'F : y' ∈ F) (hnadjyy' : ¬ Gᶜ.Adj y y')
    {v₁ v₂ v₃ v₄ : Fin n} {ea eb ec ed edp edq edr eds : Sym2 (Fin n)}
    (hvnd : [v₁, v₂, v₃, v₄].Nodup) (hbv' : branchVertices H = {v₁, v₂, v₃, v₄})
    (ha12 : H.Adj v₁ v₂) (ha23 : H.Adj v₂ v₃) (ha34 : H.Adj v₃ v₄) (ha41 : H.Adj v₄ v₁)
    (hea : ea = s(v₁, v₂)) (heb : eb = s(v₂, v₃)) (hec : ec = s(v₃, v₄)) (hed : ed = s(v₄, v₁))
    (hpi : edp ∈ incidentEdges H v₂) (hpa : edp ≠ ea) (hpb : edp ≠ eb)
    (hqi : edq ∈ incidentEdges H v₃) (hqb : edq ≠ eb) (hqc : edq ≠ ec)
    (hri : edr ∈ incidentEdges H v₄) (hrc : edr ≠ ec) (hrd : edr ≠ ed)
    (hsi : eds ∈ incidentEdges H v₁) (hsd : eds ≠ ed) (hsa : eds ≠ ea)
    (hysup : ({ea, eb, ed, edq, edr} : Set (Sym2 (Fin n))) ⊆
      {e | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj y (↑(phi ⟨e, he⟩) : V)})
    (hysub : {e | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj y (↑(phi ⟨e, he⟩) : V)} ⊆
      ({ea, eb, ec, ed, edq, edr} : Set (Sym2 (Fin n))))
    (hy'sup : ({eb, ec, ed, edp, eds} : Set (Sym2 (Fin n))) ⊆
      {e | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj y' (↑(phi ⟨e, he⟩) : V)})
    (hy'sub : {e | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj y' (↑(phi ⟨e, he⟩) : V)} ⊆
      ({ea, eb, ec, ed, edp, eds} : Set (Sym2 (Fin n)))) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  have hthird1 {e} := image_third_edge phi N hN hNc₁ he12 hi12 he41 hi41 (e := e)
  have hthird2 {e} := image_third_edge phi N hN hNc₂ he12 hi12 he23 hi23 (e := e)
  have hthird3 {e} := image_third_edge phi N hN hNc₃ he34 hi34 he23 hi23 (e := e)
  have hthird4 {e} := image_third_edge phi N hN hNc₄ he34 hi34 he41 hi41 (e := e)
  have hmem : ∀ v : Fin n, v ∈ ({v₁, v₂, v₃, v₄} : Set (Fin n)) →
      v ∈ ({c₁, c₂, c₃, c₄} : Set (Fin n)) := fun v hv => (hbv'.symm.trans hbv) ▸ hv
  rcases cycle_labels hvnd hmem hn13 hn24 ha12 ha23 ha34 ha41 with
    (hcase | hcase) | (hcase | hcase) | (hcase | hcase) | (hcase | hcase) <;>
    simp only [Prod.mk.injEq] at hcase <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
  · subst hea heb hec hed
    exact first_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hsi.1 (hthird1 hsi.1 hsi hsa hsd) hpi.1 (hthird2 hpi.1 hpi hpa hpb)
      hqi.1 (hthird3 hqi.1 hqi hqc hqb) hri.1 (hthird4 hri.1 hri hrc hrd)
      hy'F hyF (hFsub hy'F) (hFsub hyF) (fun h => hnadjyy' h.symm) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · subst hea heb hec hed
    exact second_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hri.1 (hthird1 hri.1 hri hrd hrc) hsi.1 (hthird2 hsi.1 hsi hsd hsa)
      hpi.1 (hthird3 hpi.1 hpi hpb hpa) hqi.1 (hthird4 hqi.1 hqi hqb hqc)
      hyF hy'F (hFsub hyF) (hFsub hy'F) hnadjyy' hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · subst hea heb hec hed
    exact first_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hqi.1 (hthird1 hqi.1 hqi hqc hqb) hri.1 (hthird2 hri.1 hri hrc hrd)
      hsi.1 (hthird3 hsi.1 hsi hsa hsd) hpi.1 (hthird4 hpi.1 hpi hpa hpb)
      hyF hy'F (hFsub hyF) (hFsub hy'F) hnadjyy' hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · subst hea heb hec hed
    exact second_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hpi.1 (hthird1 hpi.1 hpi hpb hpa) hqi.1 (hthird2 hqi.1 hqi hqb hqc)
      hri.1 (hthird3 hri.1 hri hrd hrc) hsi.1 (hthird4 hsi.1 hsi hsd hsa)
      hy'F hyF (hFsub hy'F) (hFsub hyF) (fun h => hnadjyy' h.symm) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · rw [Sym2.eq_swap] at hea heb hec hed; subst hea heb hec hed
    exact first_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hpi.1 (hthird1 hpi.1 hpi hpa hpb) hsi.1 (hthird2 hsi.1 hsi hsa hsd)
      hri.1 (hthird3 hri.1 hri hrc hrd) hqi.1 (hthird4 hqi.1 hqi hqc hqb)
      hy'F hyF (hFsub hy'F) (hFsub hyF) (fun h => hnadjyy' h.symm) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · rw [Sym2.eq_swap] at hea heb hec hed; subst hea heb hec hed
    exact second_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hsi.1 (hthird1 hsi.1 hsi hsd hsa) hri.1 (hthird2 hri.1 hri hrd hrc)
      hqi.1 (hthird3 hqi.1 hqi hqb hqc) hpi.1 (hthird4 hpi.1 hpi hpb hpa)
      hy'F hyF (hFsub hy'F) (hFsub hyF) (fun h => hnadjyy' h.symm) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · rw [Sym2.eq_swap] at hea heb hec hed; subst hea heb hec hed
    exact first_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hri.1 (hthird1 hri.1 hri hrc hrd) hqi.1 (hthird2 hqi.1 hqi hqc hqb)
      hpi.1 (hthird3 hpi.1 hpi hpa hpb) hsi.1 (hthird4 hsi.1 hsi hsa hsd)
      hyF hy'F (hFsub hyF) (hFsub hy'F) hnadjyy' hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  · rw [Sym2.eq_swap] at hea heb hec hed; subst hea heb hec hed
    exact second_pattern_of_edges G hknot hP₁ hP₂ hQ₁ hQ₂ hL phi he12 hi12 he23 hi23 he34 hi34
      he41 hi41 hqi.1 (hthird1 hqi.1 hqi hqb hqc) hpi.1 (hthird2 hpi.1 hpi hpb hpa)
      hsi.1 (hthird3 hsi.1 hsi hsd hsa) hri.1 (hthird4 hri.1 hri hrd hrc)
      hyF hy'F (hFsub hyF) (hFsub hy'F) hnadjyy' hysup (by simp)
      (hysub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)) hy'sup (by simp)
      (hy'sub.trans (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no overshadowed appearance of `K₄` in `G` or its complement. Let a knot
have paths of length one and antipaths not both of length one, and let `F` be a connected set
outside its vertex set `K`. Let `L(H)` be the appearance of `K₄` in the complement carried by `K`,
matched to the knot by `KnotAppearanceDictionary`. If every vertex of `F` is major for `L(H)` and
the vertices of `K` complete to `F` in the complement do not saturate `L(H)`, then `F` has an
`AdjacentCopyPair`. -/
theorem adjacentCopyPair_of_not_saturates [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (hnoovercompl : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' psi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f)
    (hnotsat : ¬ SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  classical
  have := Fintype.ofFinite V
  have hGc : IsBerge Gᶜ := hG.compl
  have hYanti : AnticonnectedSet Gᶜ F := by
    unfold AnticonnectedSet
    rw [compl_compl]
    exact hFconn
  have h61 := majorAttachmentOutcome_of_not_saturates Gᶜ hGc 4 (⊤ : SimpleGraph (Fin 4))
    k4_three_connected n H K happ.isBipartiteSubdivision phi F hYanti hallmajor hnotsat
  obtain ⟨hN, hnd, -, -, -, -, hbv, ⟨he12, hi12⟩, ⟨he23, hi23⟩, ⟨he34, hi34⟩, ⟨he41, hi41⟩,
    hNc₁, hNc₂, hNc₃, hNc₄, hbr₁, hbr₂⟩ := hdict
  have hL := shortPathKnotLabels_of_knot hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hK
  obtain ⟨⟨d1, d2, d3, d4, -, d6, -⟩, ⟨d8, d9, -, d11, -, d13⟩,
    ⟨d14, d15, -, -, d18⟩, ⟨-, d20, d21, -⟩, ⟨d23, -, -, -, -, d28⟩⟩ :=
    ShortPathKnotLabels.pairwise_ne hL
  have hn13 : ¬ H.Adj c₁ c₃ := not_adj_of_N_disjoint phi N hN fun v hv hv' => by
    rw [hNc₁] at hv; rw [hNc₃] at hv'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    rcases hv with rfl | rfl | rfl <;> rcases hv' with h | h | h
    exacts [d1 h.symm, d8 h, d11 h, d3 h.symm, d14 h.symm, d20 h, d4 h.symm, d15 h.symm, d23 h]
  have hn24 : ¬ H.Adj c₂ c₄ := not_adj_of_N_disjoint phi N hN fun v hv hv' => by
    rw [hNc₂] at hv; rw [hNc₄] at hv'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    rcases hv with rfl | rfl | rfl <;> rcases hv' with h | h | h
    exacts [d1 h.symm, d9 h, d13 h, d2 h.symm, d14 h, d18 h, d6 h.symm, d21 h.symm, d28 h]
  have hk33 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g
      completeBipartiteGraph (Fin 3) (Fin 3)) := by
    rintro ⟨e⟩
    have := Fintype.card_congr e.toEquiv
    simp at this
  rcases h61 with ⟨-, hover⟩ | ⟨-, -, hover⟩ | ⟨h33, -, -⟩ | ⟨-, hsix⟩ | ⟨-, -, hlast⟩
  · exact (hnoovercompl hover).elim
  · rw [compl_compl] at hover
    exact (hnoover hover).elim
  · exact (hk33 h33).elim
  · exfalso
    obtain ⟨⟨-, -, hoQ₁, hoQ₂⟩, -⟩ := odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot
    obtain ⟨q₁, hq₁, -, hset₁⟩ := hbr₁
    obtain ⟨q₂, hq₂, -, hset₂⟩ := hbr₂
    have hlen₁ : Q₁.length ≤ 3 :=
      (length_le_trackLength phi hQ₁.nodup hq₁.1.nodup hset₁).trans
        (trackLength_le_three hq₁ hnd hbv hsix)
    have hlen₂ : Q₂.length ≤ 3 :=
      (length_le_trackLength phi hQ₂.nodup hq₂.1.nodup hset₂).trans
        (trackLength_le_three hq₂ hnd hbv hsix)
    obtain ⟨k₁, hk₁⟩ := hoQ₁
    obtain ⟨k₂, hk₂⟩ := hoQ₂
    simp only [pathLength] at hk₁ hk₂
    exact hQlong ⟨by simp only [pathLength]; omega, by simp only [pathLength]; omega⟩
  · obtain ⟨y, hyF, y', hy'F, hnadjyy', v₁, v₂, v₃, v₄, ea, eb, ec, ed, edp, edq, edr, eds,
      hvnd, hbv', ha12, ha23, ha34, ha41, hea, heb, hec, hed,
      hpi, hpa, hpb, hqi, hqb, hqc, hri, hrc, hrd, hsi, hsd, hsa,
      hysup, hysub, hy'sup, hy'sub⟩ := hlast
    exact adjacentCopyPair_of_cycle_case G hknot hP₁ hP₂ hQ₁ hQ₂ hL hFsub phi N hN hbv
      he12 hi12 he23 hi23 he34 hi34 he41 hi41 hNc₁ hNc₂ hNc₃ hNc₄ hn13 hn24
      hyF hy'F hnadjyy' hvnd hbv' ha12 ha23 ha34 ha41 hea heb hec hed
      hpi hpa hpb hqi hqb hqc hri hrc hrd hsi hsd hsa hysup hysub hy'sup hy'sub

end PaperLib.PerfectGraph
