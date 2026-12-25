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

* `IsJStripSystem.adj_iff_exists_mem_N_of_ne_edges`: adjacency between the strips of two edges
* `isJStripSystem_of_adj_iff`: conversely, such an adjacency gives a strip system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V}

/-- If two distinct edges `ab` and `cd` of `J` share an endpoint `w`, then vertices of `S_{ab}`
and `S_{cd}` are adjacent in `G` exactly when both lie in `N_w`. -/
private theorem adj_iff_of_common_end (h : IsJStripSystem G J S N) {a b c d w : U} {x y : V}
    (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hx : x ∈ S a b) (hy : y ∈ S c d) (hw1 : w = a ∨ w = b) (hw2 : w = c ∨ w = d) :
    G.Adj x y ↔ x ∈ N w ∧ y ∈ N w := by
  have key : ∀ {a b : U} {x : V}, J.Adj a b → x ∈ S a b → w = a ∨ w = b →
      ∃ b', J.Adj w b' ∧ x ∈ S w b' ∧ s(w, b') = s(a, b) := by
    rintro a b x hab hx (rfl | rfl)
    exacts [⟨b, hab, hx, rfl⟩, ⟨a, hab.symm, (h.symm _ _ hab).subset hx, Sym2.eq_swap⟩]
  obtain ⟨b', hwb', hxb', heq1⟩ := key hab hx hw1
  obtain ⟨d', hwd', hyd', heq2⟩ := key hcd hy hw2
  have hbd' : b' ≠ d' := fun hh => hne (by rw [← heq1, ← heq2, hh])
  exact h.adj_iff_mem_N hwb' hwd' hbd' hxb' hyd'

/-- In a `J`-strip system, vertices in the strips of two different edges are adjacent exactly when
some set `N_w` contains both of them. -/
theorem IsJStripSystem.adj_iff_exists_mem_N_of_ne_edges (h : IsJStripSystem G J S N) {a b c d : U}
    {x y : V} (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hx : x ∈ S a b) (hy : y ∈ S c d) : G.Adj x y ↔ ∃ w : U, x ∈ N w ∧ y ∈ N w := by
  refine ⟨fun hadj => ?_, fun ⟨w, hxw, hyw⟩ =>
    (adj_iff_of_common_end h hab hcd hne hx hy (h.eq_or_eq_of_mem_strip_of_mem_N hab hx hxw)
      (h.eq_or_eq_of_mem_strip_of_mem_N hcd hy hyw)).mpr ⟨hxw, hyw⟩⟩
  by_cases hw : ∃ w, (w = a ∨ w = b) ∧ (w = c ∨ w = d)
  · obtain ⟨w, hw₁, hw₂⟩ := hw
    exact ⟨w, (adj_iff_of_common_end h hab hcd hne hx hy hw₁ hw₂).mp hadj⟩
  · push Not at hw
    have ha := hw a (Or.inl rfl)
    have hb := hw b (Or.inr rfl)
    exact absurd hadj (h.not_adj_of_disjoint_edges hab hcd
      (by simp [hab.ne, ha.1, ha.2, hb.1, hb.2, hcd.ne]) hx hy)

/-- Let `S u v = S v u` for every edge `uv` of `J`, let the sets `S u v` of different edges be
disjoint, let each `N u` lie in the union of the sets `S u v`, and let every vertex of `S u v` lie
on a `uv`-rung. Suppose that vertices in the sets of two different edges are adjacent exactly when
some `N c` contains both of them. Finally suppose that there are rungs as in the last condition on
strip systems. Then `(S, N)` is a `J`-strip system. So the condition on adjacency replaces the two
conditions on edges with and without a common end. -/
theorem isJStripSystem_of_adj_iff (hsymm : ∀ u v, J.Adj u v → S u v = S v u)
    (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → ∀ z ∈ S u v, z ∈ S w x → s(u, v) = s(w, x))
    (hN : ∀ u, ∀ x ∈ N u, ∃ v, J.Adj u v ∧ x ∈ S u v)
    (hrung : ∀ u v, J.Adj u v → ∀ x ∈ S u v, ∃ R : List V, IsUVRung G J S N u v R ∧ x ∈ R)
    (hadj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ a ∈ S u v, ∀ b ∈ S w x,
      (G.Adj a b ↔ ∃ c, a ∈ N c ∧ b ∈ N c))
    (hspecial : ∃ R : U → U → List V, (∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
      ∀ c : List U, 3 ≤ c.length → c.Nodup → (∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) →
        ((c.zip (c.rotate 1)).map fun p => pathLength (R p.1 p.2)).sum ≡ c.length [MOD 2]) :
    IsJStripSystem G J S N := by
  -- if a vertex of `S u v` lies in `N c`, then `c` is `u` or `v`
  have hend : ∀ {u v c a}, J.Adj u v → a ∈ S u v → a ∈ N c → c = u ∨ c = v := by
    intro u v c a huv ha hac
    obtain ⟨d, hcd, had⟩ := hN c a hac
    exact Sym2.mem_iff.mp (hdisj c d u v hcd huv a had ha ▸ Sym2.mem_mk_left c d)
  refine ⟨hsymm, fun u v w x huv hwx hne => Set.disjoint_left.mpr fun z hz hz' =>
    hne (hdisj u v w x huv hwx z hz hz'), fun u x hx => ?_, hrung,
    fun u v w x huv hwx hnd a ha b hb hab => ?_, fun u v w huv huw hvw => ?_, hspecial⟩
  · obtain ⟨v, huv, hxv⟩ := hN u x hx
    exact Set.mem_iUnion₂.mpr ⟨v, huv, hxv⟩
  · have hne : s(u, v) ≠ s(w, x) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hnd
    obtain ⟨c, hac, hbc⟩ := (hadj u v w x huv hwx hne a ha b hb).mp hab
    rcases hend huv ha hac with rfl | rfl <;> rcases hend hwx hb hbc with rfl | rfl <;>
      simp at hnd
  · have hne : s(u, v) ≠ s(u, w) := fun h => hvw (Sym2.congr_right.mp h)
    refine ⟨fun a ha b hb => (hadj u v u w huv huw hne a ha.2 b hb.2).mpr ⟨u, ha.1, hb.1⟩,
      fun a ha b hb hab => ?_⟩
    obtain ⟨c, hac, hbc⟩ := (hadj u v u w huv huw hne a ha b hb).mp hab
    rcases hend huv ha hac with rfl | rfl
    · exact ⟨hac, hbc⟩
    · exact ((hend huw hb hbc).elim huv.ne' hvw).elim

end PaperLib.PerfectGraph
