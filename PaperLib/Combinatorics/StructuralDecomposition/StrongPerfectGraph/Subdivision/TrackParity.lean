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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.TypeStar

/-!
# Parity of tracks and bipartite graphs

In a bipartite graph every closed walk is even. This file uses that fact for a bipartite subdivision
`H` of a graph `J`. A track of `H` is even exactly when its ends get the same colour. So the rung of
a track, which is shorter by one, is odd exactly when the ends of the track get the same colour.
Then around a cycle of `J`, the total length of the rungs has the same parity as the length of the
cycle. This is the parity condition in the definition of a strip system.

Conversely, a graph is bipartite if every track that joins the ends of an edge, and does not use
this edge, is odd. In other words, the edge and the track together form an even cycle.

## Main results

* `IsTrackFrom.even_pathLength_iff`: a track is even exactly when its ends have the same colour
* `sum_modEq_length_of_odd_iff`: the parity condition around a cycle
* `isBipartite_of_odd_tracks`: a graph with only even cycles is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*}

/-! ### The parity of one track -/

/-- A two-colouring of `H`, as a `Bool`-colouring, exists whenever `H` is bipartite. -/
theorem exists_boolColoring_of_isBipartite {H : SimpleGraph W} (hbip : H.IsBipartite) :
    Nonempty (H.Coloring Bool) :=
  ⟨H.recolorOfEquiv finTwoEquiv hbip.some⟩

/-- A track is even exactly when its two ends get the same colour. -/
theorem IsTrackFrom.even_pathLength_iff {H : SimpleGraph W} (col : H.Coloring Bool) {q : List W}
    {a b : W} (h : IsTrackFrom H q a b) : Even (pathLength q) ↔ col a = col b := by
  obtain ⟨w, -, hw⟩ := h.exists_isPath_support_eq
  have hlen : pathLength q = w.length := by
    rw [pathLength, ← hw, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
  have h1 : Even w.length ↔ (col a = true ↔ col b = true) :=
    SimpleGraph.Coloring.even_length_iff_congr col w
  rw [hlen, h1]
  cases hca : col a <;> cases hcb : col b <;> simp

/-! ### Summing round a cycle -/

/-- Let the vertices of a cycle `c` have two colours, and let `ℓ u v` be a number for each edge `uv`
of the cycle that is odd exactly when `u` and `v` have the same colour. Then the sum of these
numbers over the edges of `c` is congruent to the length of `c` modulo `2`. In `ZMod 2` each number
is one more than the sum of the colours of the two ends, and every vertex is an end of two edges.
The proof does not use that the vertices of `c` are distinct. -/
theorem sum_modEq_length_of_odd_iff {ℓ : U → U → ℕ} (γ : U → Bool) {c : List U}
    (h : ∀ p ∈ c.zip (c.rotate 1), (Odd (ℓ p.1 p.2) ↔ γ p.1 = γ p.2)) :
    ((c.zip (c.rotate 1)).map fun p => ℓ p.1 p.2).sum ≡ c.length [MOD 2] := by
  let δ : U → ZMod 2 := fun u => if γ u then 1 else 0
  have hstep : ∀ p ∈ c.zip (c.rotate 1), ((ℓ p.1 p.2 : ℕ) : ZMod 2) = δ p.1 + δ p.2 + 1 := by
    intro p hp
    have hz : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
    refine hz _ _ ?_
    rw [ZMod.natCast_eq_one_iff_odd, h p hp]
    simp only [δ]
    cases γ p.1 <;> cases γ p.2 <;> decide
  have hfst : (c.zip (c.rotate 1)).map (fun p => δ p.1) = c.map δ := by
    rw [← Function.comp_def, ← List.map_map, List.map_fst_zip (by simp)]
  have hsnd : (c.zip (c.rotate 1)).map (fun p => δ p.2) = (c.rotate 1).map δ := by
    rw [← Function.comp_def, ← List.map_map, List.map_snd_zip (by simp)]
  have hself : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_list_sum, List.map_map, Function.comp_def,
    List.map_congr_left hstep, List.sum_map_add, List.sum_map_add, hfst, hsnd,
    ((c.rotate_perm 1).map δ).sum_eq, hself, zero_add]
  simp

/-- Suppose that for every edge `ab` of `H`, every track from `a` to `b` that does not use this edge
is odd. Then `H` is bipartite. Take the path that remains when all closed parts of a walk are left
out. Each such part is an edge `ab` followed by a path from `b` to `a`, so it is even. Hence every
walk has the same parity as its path, and closed walks are even. -/
theorem isBipartite_of_odd_tracks {H : SimpleGraph W}
    (h : ∀ a b q, H.Adj a b → IsTrackFrom H q a b → s(a, b) ∉ trackEdges q → Odd (pathLength q)) :
    H.IsBipartite := by
  classical
  have key : ∀ {a b : W} (p : H.Walk a b), (Even p.length ↔ Even p.bypass.length) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a c b hac p ih =>
      rw [SimpleGraph.Walk.bypass, SimpleGraph.Walk.length_cons]
      dsimp only
      split_ifs with hs
      · have hodd : Odd (p.bypass.takeUntil a hs).length := by
          have ht := isTrackFrom_support (p.bypass_isPath.takeUntil hs)
          have hlen := SimpleGraph.Walk.length_support (p.bypass.takeUntil a hs)
          rw [← Nat.add_sub_cancel (p.bypass.takeUntil a hs).length 1, ← hlen]
          by_cases h3 : 3 ≤ (p.bypass.takeUntil a hs).support.length
          · exact h _ _ _ hac.symm ht (ht.ends_edge_notMem h3)
          · have h2 := ht.two_le_length_iff.mpr hac.ne'
            exact Nat.odd_iff.mpr (by omega)
        have hsum := congrArg SimpleGraph.Walk.length (p.bypass.take_spec hs)
        rw [SimpleGraph.Walk.length_append] at hsum
        rw [Nat.even_add_one, ih, ← hsum, Nat.even_add]
        have := Nat.not_even_iff_odd.mpr hodd
        tauto
      · rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, Nat.even_add_one, ih]
  refine SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr fun v p => (key p).mpr ?_
  rw [(SimpleGraph.Walk.isPath_iff_nil.mp p.bypass_isPath).length_eq_zero]
  exact Even.zero

end PaperLib.PerfectGraph
