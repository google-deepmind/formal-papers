/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Edges between two strips

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. Two axioms of a strip system describe
the edges between different strips. Strips on disjoint edges of `J` are anticomplete, and for edges
`uv` and `uw` the only edges between `S_{uv}` and `S_{uw}` join `N_u ∩ S_{uv}` to `N_u ∩ S_{uw}`,
all of which are present. This file combines them into one statement: vertices in strips of two
different edges are adjacent exactly when the edges share an end `w` and both vertices lie in `N_w`.
This is what makes a choice of rungs a line graph.

## Main results

* `adj_iff_of_ne_edges`: adjacency between strips

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V}

/-- **Axiom 6, both halves at once.**  For two edges `wb`, `wd` of `J` sharing the end `w`, a
vertex of `S_{wb}` and a vertex of `S_{wd}` are adjacent in `G` exactly when both lie in
`N_w`. -/
private theorem adj_iff_of_shared (h : IsJStripSystem G J S N) {w b d : U} {x y : V}
    (hwb : J.Adj w b) (hwd : J.Adj w d) (hbd : b ≠ d)
    (hx : x ∈ S w b) (hy : y ∈ S w d) :
    G.Adj x y ↔ (x ∈ N w ∧ y ∈ N w) := by
  constructor
  · intro hadj
    exact mem_N_of_adj h hwb hwd hbd hx hy hadj
  · rintro ⟨hxn, hyn⟩
    exact stripSystemNuv_complete h hwb hwd hbd ⟨hxn, hx⟩ ⟨hyn, hy⟩

/-- If two distinct edges `ab` and `cd` of `J` share an endpoint `w`, then vertices of `S_{ab}`
and `S_{cd}` are adjacent in `G` exactly when both lie in `N_w`. -/
private theorem adj_iff_of_common_end (h : IsJStripSystem G J S N) {a b c d w : U} {x y : V}
    (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hx : x ∈ S a b) (hy : y ∈ S c d) (hw1 : w = a ∨ w = b) (hw2 : w = c ∨ w = d) :
    G.Adj x y ↔ x ∈ N w ∧ y ∈ N w := by
  have ⟨b', hwb', hxb', heq1⟩ : ∃ b', J.Adj w b' ∧ x ∈ S w b' ∧ s(w, b') = s(a, b) := by
    rcases hw1 with rfl | rfl
    · exact ⟨b, hab, hx, rfl⟩
    · exact ⟨a, hab.symm, (IsJStripSystem.symm h _ _ hab).symm ▸ hx, Sym2.eq_swap⟩
  have ⟨d', hwd', hyd', heq2⟩ : ∃ d', J.Adj w d' ∧ y ∈ S w d' ∧ s(w, d') = s(c, d) := by
    rcases hw2 with rfl | rfl
    · exact ⟨d, hcd, hy, rfl⟩
    · exact ⟨c, hcd.symm, (IsJStripSystem.symm h _ _ hcd).symm ▸ hy, Sym2.eq_swap⟩
  have hbd' : b' ≠ d' := fun hh => hne (by rw [← heq1, ← heq2, hh])
  exact adj_iff_of_shared h hwb' hwd' hbd' hxb' hyd'

/-- If `ab` and `cd` are distinct edges of `J`, `x ∈ S_{ab}` and `y ∈ S_{cd}`, then `x` and `y` are
adjacent exactly when the two edges have a common end `w` with `x, y ∈ N_w`. -/
theorem adj_iff_of_ne_edges (h : IsJStripSystem G J S N) {a b c d : U} {x y : V}
    (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hx : x ∈ S a b) (hy : y ∈ S c d) :
    G.Adj x y ↔ ∃ w : U, (w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ x ∈ N w ∧ y ∈ N w := by
  constructor
  · intro hadj
    by_cases hac : a = c
    · obtain ⟨h1, h2⟩ := (adj_iff_of_common_end h hab hcd hne hx hy
        (Or.inl rfl) (Or.inl hac)).mp hadj
      exact ⟨a, Or.inl rfl, Or.inl hac, h1, h2⟩
    · by_cases had : a = d
      · obtain ⟨h1, h2⟩ := (adj_iff_of_common_end h hab hcd hne hx hy
          (Or.inl rfl) (Or.inr had)).mp hadj
        exact ⟨a, Or.inl rfl, Or.inr had, h1, h2⟩
      · by_cases hbc : b = c
        · obtain ⟨h1, h2⟩ := (adj_iff_of_common_end h hab hcd hne hx hy
            (Or.inr rfl) (Or.inl hbc)).mp hadj
          exact ⟨b, Or.inr rfl, Or.inl hbc, h1, h2⟩
        · by_cases hbd : b = d
          · obtain ⟨h1, h2⟩ := (adj_iff_of_common_end h hab hcd hne hx hy
              (Or.inr rfl) (Or.inr hbd)).mp hadj
            exact ⟨b, Or.inr rfl, Or.inr hbd, h1, h2⟩
          · exfalso
            have h1 : a ≠ b := hab.ne
            have h2 : c ≠ d := hcd.ne
            have hnd : [a, b, c, d].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                or_false, not_or]
              tauto
            exact not_adj_of_disjoint_edges h hab hcd hnd hx hy hadj
  · rintro ⟨w, hw1, hw2, hxn, hyn⟩
    exact (adj_iff_of_common_end h hab hcd hne hx hy hw1 hw2).mpr ⟨hxn, hyn⟩

end PaperLib.PerfectGraph
