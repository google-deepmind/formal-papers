/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# A cycle of `H` gives a hole of `G`

Two edges of a cycle share an end exactly when they are consecutive on the cycle. So the edges of a
cycle of `H` of length at least four, in cyclic order, form an induced cycle of `L(H)` of the same
length, and through an appearance this is a hole of `G`. The file also describes cycles of a graph
as lists of vertices.

## Main definitions

* `nxt`: the next position on a cycle
* `IsCycleList`: a cycle given by the list of its vertices
* `cycleEdge`: the edge of a cycle at a given position
* `cycleRung`: the hole of `G` given by the edges of a cycle of `H`

## Main results

* `isHoleList_cycleRung`: the edges of a cycle of length at least four form a hole of `G`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-- The position after `i` on a cycle with `cy.length` vertices. -/
@[expose] def nxt (cy : List W) (i : ℕ) : ℕ := (i + 1) % cy.length

/-- The next position on a cycle is a valid position. -/
theorem nxt_lt {cy : List W} {i : ℕ} (hi : i < cy.length) : nxt cy i < cy.length :=
  Nat.mod_lt _ (by omega)

/-- A cycle of `H`, given by the list of its vertices in cyclic order: at least
three vertices, no repetition, and each vertex adjacent to the next one
cyclically. -/
@[expose] def IsCycleList (H : SimpleGraph W) (cy : List W) : Prop :=
  3 ≤ cy.length ∧ cy.Nodup ∧
    ∀ (i : ℕ) (hi : i < cy.length) (h2 : nxt cy i < cy.length), H.Adj cy[i] cy[nxt cy i]

/-- The `i`-th edge of a cycle. -/
@[expose] def cycleEdge (cy : List W) (i : ℕ) (hi : i < cy.length) : Sym2 W :=
  have h2 : nxt cy i < cy.length := nxt_lt hi
  s(cy[i], cy[nxt cy i])

/-- The edge at position `i` joins the vertex at `i` to the next vertex. -/
theorem cycleEdge_eq (cy : List W) (i : ℕ) (hi : i < cy.length) (h2 : nxt cy i < cy.length) :
    cycleEdge cy i hi = s(cy[i], cy[nxt cy i]) := rfl

/-- Each edge of a cycle is an edge of the graph. -/
theorem cycleEdge_mem {H : SimpleGraph W} {cy : List W} (hc : IsCycleList H cy)
    (i : ℕ) (hi : i < cy.length) : cycleEdge cy i hi ∈ H.edgeSet := hc.2.2 i hi (nxt_lt hi)

/-- Two edges of a cycle are equal only if their indices are. -/
private theorem cycleEdge_inj {H : SimpleGraph W} {cy : List W} (hc : IsCycleList H cy)
    {i j : ℕ} (hi : i < cy.length) (hj : j < cy.length)
    (h : cycleEdge cy i hi = cycleEdge cy j hj) : i = j := by
  obtain ⟨h3, hnd, -⟩ := hc
  have hi' : nxt cy i < cy.length := nxt_lt hi
  have hj' : nxt cy j < cy.length := nxt_lt hj
  rw [cycleEdge_eq cy i hi hi', cycleEdge_eq cy j hj hj'] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hnd.getElem_inj_iff.mp h1
  · have e1 : i = nxt cy j := hnd.getElem_inj_iff.mp h1
    have e2 : nxt cy i = j := hnd.getElem_inj_iff.mp h2
    rw [nxt, succ_mod_eq hi] at e2
    rw [nxt, succ_mod_eq hj] at e1
    split_ifs at e1 e2 <;> omega

/-- Two edges of a cycle share a vertex exactly when their indices are
cyclically consecutive.  This is what makes the line graph of a cycle an
*induced* cycle. -/
private theorem cycleEdge_meet_iff {H : SimpleGraph W} {cy : List W} (hc : IsCycleList H cy)
    {i j : ℕ} (hi : i < cy.length) (hj : j < cy.length) (hij : i ≠ j) :
    (∃ v : W, v ∈ cycleEdge cy i hi ∧ v ∈ cycleEdge cy j hj) ↔
      (j = nxt cy i ∨ i = nxt cy j) := by
  obtain ⟨h3, hnd, -⟩ := hc
  have hi' : nxt cy i < cy.length := nxt_lt hi
  have hj' : nxt cy j < cy.length := nxt_lt hj
  rw [cycleEdge_eq cy i hi hi', cycleEdge_eq cy j hj hj']
  constructor
  · rintro ⟨v, hvi, hvj⟩
    rcases Sym2.mem_iff.mp hvi with rfl | rfl <;> rcases Sym2.mem_iff.mp hvj with h2 | h2
    · exact absurd (hnd.getElem_inj_iff.mp h2) hij
    · exact Or.inr (hnd.getElem_inj_iff.mp h2)
    · exact Or.inl (hnd.getElem_inj_iff.mp h2).symm
    · have hh := hnd.getElem_inj_iff.mp h2
      rw [nxt, succ_mod_eq hi, nxt, succ_mod_eq hj] at hh
      split_ifs at hh <;> omega
  · rintro (h | h)
    · subst h
      exact ⟨cy[nxt cy i], Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    · subst h
      exact ⟨cy[nxt cy j], Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

/-- The hole of `G` carried by a cycle of `H`: its edges, in cyclic order, read
through the appearance isomorphism. -/
@[expose] def cycleRung {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {cy : List W} (hc : IsCycleList H cy) : List V :=
  List.ofFn (fun i : Fin cy.length =>
    (↑(φ ⟨cycleEdge cy i.val i.isLt, cycleEdge_mem hc i.val i.isLt⟩) : V))

/-- The hole given by a cycle has as many vertices as the cycle. -/
theorem cycleRung_length {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {cy : List W} (hc : IsCycleList H cy) :
    (cycleRung φ hc).length = cy.length := by
  simp [cycleRung]

/-- The vertex at position `i` of the hole is the image of the edge at position `i` of the cycle. -/
theorem cycleRung_getElem {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {cy : List W} (hc : IsCycleList H cy)
    (i : ℕ) (hi : i < (cycleRung φ hc).length) (hi' : i < cy.length) :
    (cycleRung φ hc)[i]'hi =
      (↑(φ ⟨cycleEdge cy i hi', cycleEdge_mem hc i hi'⟩) : V) := by
  simp [cycleRung]

/-- The hole given by a cycle lies in the appearance. -/
theorem cycleRung_subset_K {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {cy : List W} (hc : IsCycleList H cy) :
    ∀ x ∈ cycleRung φ hc, x ∈ K := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < cy.length := by rw [cycleRung_length] at hi; exact hi
  rw [cycleRung_getElem φ hc i hi hi']
  exact (φ _).property

/-- **The edges of a cycle of `H` form a hole of `G`.** -/
theorem isHoleList_cycleRung {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {cy : List W} (hc : IsCycleList H cy)
    (h4 : 4 ≤ cy.length) : IsHoleList G (cycleRung φ hc) := by
  have hlen := cycleRung_length φ hc
  refine ⟨by omega, ?_, ?_⟩
  · rw [cycleRung, List.nodup_ofFn]
    intro a b hab
    have hedge : cycleEdge cy a.val a.isLt = cycleEdge cy b.val b.isLt :=
      congrArg (fun e : H.edgeSet => e.val) (φ.injective (Subtype.ext hab))
    exact Fin.ext (cycleEdge_inj hc a.isLt b.isLt hedge)
  · intro i j hi hj
    have hi' : i < cy.length := by omega
    have hj' : j < cy.length := by omega
    rw [cycleRung_getElem φ hc i hi hi', cycleRung_getElem φ hc j hj hj', hlen]
    by_cases hij : i = j
    · subst hij
      constructor
      · intro hadj; exact absurd rfl (G.ne_of_adj hadj)
      · intro hh
        rw [succ_mod_eq hi'] at hh
        split_ifs at hh <;> omega
    · have hmap : G.Adj (↑(φ ⟨cycleEdge cy i hi', cycleEdge_mem hc i hi'⟩) : V)
          (↑(φ ⟨cycleEdge cy j hj', cycleEdge_mem hc j hj'⟩) : V) ↔
          H.lineGraph.Adj ⟨cycleEdge cy i hi', cycleEdge_mem hc i hi'⟩
            ⟨cycleEdge cy j hj', cycleEdge_mem hc j hj'⟩ := φ.map_rel_iff
      rw [hmap, SimpleGraph.lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨-, v, hv1, hv2⟩
        exact (cycleEdge_meet_iff hc hi' hj' hij).mp ⟨v, hv1, hv2⟩
      · intro hh
        refine ⟨fun hcon => hij (cycleEdge_inj hc hi' hj'
          (congrArg (fun e : H.edgeSet => e.val) hcon)), ?_⟩
        exact (cycleEdge_meet_iff hc hi' hj' hij).mpr hh

end PaperLib.PerfectGraph
