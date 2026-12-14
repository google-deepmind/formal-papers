/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Knots in the complement

A knot in `G` is made of two paths `P₁, P₂` and two antipaths `Q₁, Q₂` with prescribed edges between
them. This file shows that it is also a knot in the complement, with the paths and antipaths
exchanged and the paths reversed. It also shows that a set resolves the knot exactly when the rest
of the knot is local for the complementary knot.

## Main results

* `isKnot_compl`: a knot gives a knot in the complement
* `resolvesKnot_iff_localForKnot_compl`: resolving in terms of the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Adjacency in the complement, spelled out. -/
private theorem compl_adj_iff {G : SimpleGraph V} {u w : V} :
    Gᶜ.Adj u w ↔ (u ≠ w ∧ ¬ G.Adj u w) := Iff.rfl

/-- Translate a nonedge clause between a path and the ends of an antipath into an edge clause in
the complement. -/
private theorem compl_edge_clause {G : SimpleGraph V} {Q P : List V} {a b x y : V}
    (hP : IsPathFrom G P a b) (hdisj : ∀ v, v ∈ P → v ∉ Q)
    (hN : ∀ u ∈ Q, ∀ w ∈ ({a, b} : Set V), ¬ G.Adj u w ↔ (w = a ∧ u = y) ∨ (w = b ∧ u = x)) :
    ∀ u ∈ Q, ∀ w ∈ ({b, a} : Set V), Gᶜ.Adj u w ↔ (u = x ∧ w = b) ∨ (u = y ∧ w = a) := by
  intro u hu w hw
  have hne : u ≠ w := by
    rcases hw with rfl | hw
    · exact fun heq => hdisj w (heq ▸ (isPathFrom_ends_mem hP).2) (heq ▸ hu)
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact fun heq => hdisj w (heq ▸ (isPathFrom_ends_mem hP).1) (heq ▸ hu)
  have hw' : w ∈ ({a, b} : Set V) := by
    rcases hw with rfl | hw
    · exact Or.inr rfl
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact Or.inl rfl
  rw [compl_adj_iff, hN u hu w hw']
  tauto

/-- Translate an edge clause between a path and the ends of an antipath into a nonedge clause in
the complement. -/
private theorem compl_nonedge_clause {G : SimpleGraph V} {P Q : List V} {x y a b : V}
    (hQ : IsAntipathFrom G Q x y) (hdisj : ∀ v, v ∈ P → v ∉ Q)
    (hE : ∀ u ∈ P, ∀ w ∈ ({x, y} : Set V), G.Adj u w ↔ (u = a ∧ w = x) ∨ (u = b ∧ w = y)) :
    ∀ u ∈ P.reverse, ∀ w ∈ ({x, y} : Set V),
      ¬ Gᶜ.Adj u w ↔ (w = x ∧ u = a) ∨ (w = y ∧ u = b) := by
  intro u hu w hw
  have hu' : u ∈ P := List.mem_reverse.mp hu
  have hne : u ≠ w := by
    rcases hw with rfl | hw
    · exact fun heq => hdisj u hu' (heq ▸ (isPathFrom_ends_mem hQ).1)
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact fun heq => hdisj u hu' (heq ▸ (isPathFrom_ends_mem hQ).2)
  rw [compl_adj_iff, not_and_or, not_not, not_not, hE u hu' w hw]
  tauto

/-- If `(P₁, P₂, Q₁, Q₂)` is a knot in `G`, then `(Q₁, Q₂, P₁.reverse, P₂.reverse)` is a knot in
`Gᶜ`. -/
theorem isKnot_compl {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    (h : IsKnot G P₁ P₂ Q₁ Q₂) : IsKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse := by
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP1, hP2, hQ1, hQ2,
    d12, d1q1, d1q2, d2q1, d2q2, dq12,
    lP1, lP2, lQ1, lQ2, hanti, hcomp, hE11, hE12, hE21, hE22, hN11, hN12, hN31, hN42⟩ := h
  refine ⟨x₁, y₁, x₂, y₂, b₁, a₁, b₂, a₂, hQ1, hQ2, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsAntipathFrom
    rw [compl_compl]
    exact isPathFrom_reverse hP1
  · unfold IsAntipathFrom
    rw [compl_compl]
    exact isPathFrom_reverse hP2
  · exact dq12
  · exact fun v hv hv2 => d1q1 v (List.mem_reverse.mp hv2) hv
  · exact fun v hv hv2 => d2q1 v (List.mem_reverse.mp hv2) hv
  · exact fun v hv hv2 => d1q2 v (List.mem_reverse.mp hv2) hv
  · exact fun v hv hv2 => d2q2 v (List.mem_reverse.mp hv2) hv
  · exact fun v hv hv2 => d12 v (List.mem_reverse.mp hv) (List.mem_reverse.mp hv2)
  · exact lQ1
  · exact lQ2
  · rw [pathLength_reverse]; exact lP1
  · rw [pathLength_reverse]; exact lP2
  · exact fun u hu w hw hadj => hadj.2 (hcomp hu hw)
  · intro u hu w hw
    have hu' : u ∈ P₁ := List.mem_reverse.mp hu
    have hw' : w ∈ P₂ := List.mem_reverse.mp hw
    exact ⟨fun heq => d12 u hu' (heq ▸ hw'), hanti hu' hw'⟩
  · exact compl_edge_clause hP1 d1q1 hN11
  · exact compl_edge_clause hP2 d2q1 hN31
  · exact compl_edge_clause hP1 d1q2 hN12
  · intro u hu w hw
    rw [compl_edge_clause hP2 d2q2 hN42 u hu w hw]
    exact or_comm
  · exact compl_nonedge_clause hQ1 d1q1 hE11
  · exact compl_nonedge_clause hQ1 d2q1 hE21
  · exact compl_nonedge_clause hQ2 d1q2 hE12
  · intro u hu w hw
    have hE22' : ∀ u' ∈ P₂, ∀ w' ∈ ({x₂, y₂} : Set V),
        G.Adj u' w' ↔ (u' = b₂ ∧ w' = x₂) ∨ (u' = a₂ ∧ w' = y₂) := fun u' hu' w' hw' =>
      (hE22 u' hu' w' hw').trans or_comm
    exact compl_nonedge_clause hQ2 d2q2 hE22' u hu w hw

/-- The vertex set induced by a knot does not change when the paths and antipaths are
exchanged and the paths reversed. -/
theorem knotInduces_compl {P₁ P₂ Q₁ Q₂ : List V} {K : Set V}
    (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) :
    KnotInduces Q₁ Q₂ P₁.reverse P₂.reverse K := by
  unfold KnotInduces at hK ⊢
  subst hK
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
  tauto

/-- For a knot `(P₁, P₂, Q₁, Q₂)` in `G` with vertex set `K`, a set `X` resolves the knot exactly
when `K \ X` is local for the knot `(Q₁, Q₂, P₁.reverse, P₂.reverse)` in `Gᶜ`. -/
theorem resolvesKnot_iff_localForKnot_compl {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂) {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) {X : Set V} :
    ResolvesKnot G P₁ P₂ Q₁ Q₂ X ↔
      LocalForKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse (K \ X) := by
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hP1, hP2, hQ1, hQ2,
    d12, d1q1, d1q2, d2q1, d2q2, dq12, -⟩ := hknot
  subst hK
  -- every vertex of one of the four lists lies in `V(K)`
  have hinK : ∀ v : V, (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) →
      v ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} :
        Set V) := by
    intro v hv
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  -- a vertex of a `Q` and a vertex of a `P` are distinct
  have hPQne : ∀ u w : V, (u ∈ P₁ ∨ u ∈ P₂) → (w ∈ Q₁ ∨ w ∈ Q₂) → w ≠ u := by
    rintro u w (hu | hu) (hw | hw) rfl
    · exact d1q1 w hu hw
    · exact d1q2 w hu hw
    · exact d2q1 w hu hw
    · exact d2q2 w hu hw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl (Set.disjoint_left.mpr fun v hv hvQ => hv.2 (h hvQ))
      · exact Or.inr (Set.disjoint_left.mpr fun v hv hvQ => hv.2 (h hvQ))
    · intro hsub
      obtain ⟨v, hvX, hvP⟩ := h2
      exact (hsub (List.mem_reverse.mpr hvP)).2 hvX
    · intro hsub
      obtain ⟨v, hvX, hvP⟩ := h3
      exact (hsub (List.mem_reverse.mpr hvP)).2 hvX
    · rintro w ⟨⟨-, hwX⟩, hwQ⟩ u ⟨⟨-, huX⟩, huP⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse] at hwQ huP
      refine ⟨hPQne u w huP hwQ, fun hadj => ?_⟩
      rcases h4 u (by simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto) w
        (by simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto) hadj.symm with h | h
      · exact huX h
      · exact hwX h
  · rintro ⟨r1, r2, r3, r4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases r1 with h | h
      · refine Or.inl fun v hv => ?_
        by_contra hvX
        exact (Set.disjoint_left.mp h ⟨hinK v (by tauto), hvX⟩) hv
      · refine Or.inr fun v hv => ?_
        by_contra hvX
        exact (Set.disjoint_left.mp h ⟨hinK v (by tauto), hvX⟩) hv
    · obtain ⟨v, hvP, hvY⟩ := Set.not_subset.mp r2
      have hvP' : v ∈ P₁ := List.mem_reverse.mp hvP
      refine ⟨v, ?_, hvP'⟩
      by_contra hvX
      exact hvY ⟨hinK v (by tauto), hvX⟩
    · obtain ⟨v, hvP, hvY⟩ := Set.not_subset.mp r3
      have hvP' : v ∈ P₂ := List.mem_reverse.mp hvP
      refine ⟨v, ?_, hvP'⟩
      by_contra hvX
      exact hvY ⟨hinK v (by tauto), hvX⟩
    · intro u hu w hw hadj
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hu hw
      by_contra hcon
      obtain ⟨huX, hwX⟩ := not_or.mp hcon
      refine (r4 ⟨⟨hinK w (by tauto), hwX⟩, ?_⟩ ⟨⟨hinK u (by tauto), huX⟩, ?_⟩).2 hadj.symm
      · simpa only [Set.mem_union, Set.mem_ofPred_eq] using hw
      · simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
        exact hu

end PaperLib.PerfectGraph
