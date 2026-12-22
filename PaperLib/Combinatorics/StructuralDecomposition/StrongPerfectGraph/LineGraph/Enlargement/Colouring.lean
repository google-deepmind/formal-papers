/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Extending a two-colouring along the new track

A two-colouring of `H` extends to the graph with the new track exactly when the track has the parity
given by the colours of its ends. This file proves the direction needed to show that the new graph
is bipartite.

## Main results

* `bipartite_of_parity`: the new graph is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `D` be `H` with a new track `p` between `a` and `b`, and let `col` be a two-colouring of
`H`. If `p` is even exactly when `a` and `b` have the same colour, then `D` is bipartite. -/
theorem bipartite_of_parity {W Z : Type*} {H : SimpleGraph W} {D : SimpleGraph Z}
    {a b : W} {rho : W → Z} {p : List Z}
    (hext : IsBranchExtension H a b D rho p) (col : H.Coloring Bool)
    (hpar : Even (pathLength p) ↔ col a = col b) : D.IsBipartite := by
  classical
  rw [pathLength] at hpar
  obtain ⟨⟨-, hnd, -⟩, -, hlast⟩ := hext.track
  let color : Z → Bool := fun v =>
    if h : ∃ u, rho u = v then col h.choose
    else if p.idxOf v % 2 = 0 then col a else !(col a)
  have hold : ∀ u, color (rho u) = col u := by
    intro u
    dsimp only [color]
    rw [dite_eq_left (show ∃ w, rho w = rho u from ⟨u, rfl⟩)]
    congr 1
    exact hext.inj (Exists.choose_spec (show ∃ w, rho w = rho u from ⟨u, rfl⟩))
  have hpath : ∀ i (hi : i < p.length),
      color p[i] = if i % 2 = 0 then col a else !(col a) := by
    intro i hi
    by_cases hr : ∃ u, rho u = p[i]
    · obtain ⟨u, hu⟩ := hr
      have hiends : i = 0 ∨ i = p.length - 1 := by
        by_contra hn
        have hint : p[i] ∈ interior p := by
          apply (mem_interior_iff_exists_getElem_succ p _).mpr
          exact ⟨i - 1, by omega, getElem_eq_of_index_eq p (by omega) _ _⟩
        exact hext.notMem_range _ hint ⟨u, hu⟩
      rcases hiends with rfl | rfl
      · rw [track_head hext.track (by omega), hold]
        simp
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi] at hlast
        rw [Option.some.inj hlast, hold]
        by_cases he : Even (p.length - 1)
        · rw [ite_eq_left (Nat.even_iff.mp he)]
          exact (hpar.mp he).symm
        · rw [ite_eq_right (fun h => he (Nat.even_iff.mpr h))]
          have hn : col a ≠ col b := fun h => he (hpar.mpr h)
          exact (show ∀ x y : Bool, x ≠ y → y = !x by decide) _ _ hn
    · dsimp only [color]
      rw [dite_eq_right hr, hnd.idxOf_getElem i hi]
  have hvalid : ∀ u v, D.Adj u v → color u ≠ color v := by
    intro u v huv
    have he := (SimpleGraph.mem_edgeSet D).mpr huv
    rw [hext.edges] at he
    rcases he with ⟨e, he, heq⟩ | ⟨i, hi, heq⟩
    · induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [← hx, ← hy, hold, hold]
          exact col.valid he
        · rw [← hx, ← hy, hold, hold]
          exact (col.valid he).symm
    · have hd : (if i % 2 = 0 then col a else !(col a)) ≠
          (if (i + 1) % 2 = 0 then col a else !(col a)) := by
        by_cases h0 : i % 2 = 0
        · rw [ite_eq_left h0, ite_eq_right (by omega)]
          exact (show ∀ x : Bool, x ≠ !x by decide) _
        · rw [ite_eq_right h0, ite_eq_left (by omega)]
          exact ((show ∀ x : Bool, x ≠ !x by decide) _).symm
      rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv, hpath i (by omega), hpath (i + 1) hi]
        exact hd
      · rw [hu, hv, hpath i (by omega), hpath (i + 1) hi]
        exact hd.symm
  have c : D.Coloring Bool := SimpleGraph.Coloring.mk color (by
    intro u v huv
    exact hvalid u v huv)
  exact ⟨D.recolorOfEquiv finTwoEquiv.symm c⟩

end PaperLib.PerfectGraph
