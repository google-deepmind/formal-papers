/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.LastTermsPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.HoleThroughCenter
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# The leap case

Let `x₀, …, x_{n+4}` be a `Y`-diamond, and let `P` be an even path of length at least four between
the last two terms with interior in `A_{n+2}`. Suppose two vertices `a, b` of `X_{n+2}` form a leap
for the hole `z-P` at the edge `zx_{n+4}`. Let `c` be the second vertex of `P`. Then `a` followed by
the part of `P` from `c` on is a path between two terms, and it closes with `z` to the rim of a
wheel.

## Main results

* `IsLastTermsPath.exists_isWheel_of_leap`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Let `G` be in `F₅`, and let `a, b` be a leap for the hole `u-v-c-N` of length at least six at
its edge `uv`. Let `X` be an anticonnected set that contains `v`. If `a` and `b` are `X`-complete,
then so is `c`. The path `a-c-N-b` is odd, so it has an `X`-complete internal vertex. This vertex is
adjacent to `v`, and `c` is the only neighbour of `v` among `c` and the vertices of `N`. -/
private theorem IsLeapForHole.vertexComplete_next (hG : InF5 G) {u v a b c : V} {N : List V}
    (h : IsLeapForHole G (u :: v :: c :: N) u v a b) (h6 : 6 ≤ (u :: v :: c :: N).length)
    {X : Set V} (hX : AnticonnectedSet G X) (hv : v ∈ X) (ha : VertexComplete G a X)
    (hb : VertexComplete G b X) : VertexComplete G c X := by
  have hC := h.isHoleList
  have hlen : (u :: v :: c :: N).length = pathLength (a :: (c :: N ++ [b])) + 1 := by
    rw [pathLength_cons_append_singleton, List.length_cons, List.length_cons]
  have heven := hG.isBerge.even_of_isHoleList hC
  rw [hlen, Nat.even_add_one, Nat.not_even_iff_odd] at heven
  obtain ⟨w, hw, hwX⟩ :=
    exists_vertexComplete_interior_of_odd_path hG h.isPathFrom heven (by omega) hX ha hb
  rw [interior_cons_append_singleton] at hw
  have huv : u ∉ c :: N := fun h =>
    (List.nodup_cons.mp hC.nodup).1 (List.mem_cons_of_mem _ h)
  have hvu : G.Adj u v := hC.adj_succ (i := 0) (by simp)
  have hvc : G.Adj v c := hC.adj_succ (i := 1) (by simp)
  rcases hC.eq_or_eq_of_adj (x := v) (a := u) (b := c) (c := w) (by simp) (by simp) (by simp)
    (by simp [List.mem_cons.mp hw]) hvu.symm hvc (hwX v hv).symm
    (fun h => huv (h ▸ List.mem_cons_self)) with rfl | rfl
  exacts [(huv hw).elim, hwX]

variable {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {Y : Set V} {P : List V}

/-- Let `G` be in `F₇`, let `x₀, …, x_{n+4}` be a `Y`-diamond, and let `P` be an even path from
`x_{n+4}` to `x_{n+3}` of length at least four with interior in `A_{n+2}`. If two vertices `a, b` of
`X_{n+2}` form a leap for the hole `z-P` at the edge `zx_{n+4}`, then `z` is `Y`-complete and there
is a wheel with hub `Y`. Both `a` and `b` are complete to `Y ∪ {x_{n+4}}`, so the second vertex `c`
of `P` is `Y`-complete. If `z` were not `Y`-complete, then we could add `z` to this set, but `c` is
not adjacent to `z`. The rim of the wheel is `z-a-c-⋯-x_{n+3}`, and its edge `ac` is
`Y`-complete. -/
theorem IsLastTermsPath.exists_isWheel_of_leap (hG : InF7 G) (hP : IsLastTermsPath G z A₀ x n P)
    (hd : IsYDiamond G z A₀ x (n + 4) Y) {a b : V} (haX : a ∈ wheelSystemX x (n + 2))
    (hbX : b ∈ wheelSystemX x (n + 2)) (hleap : IsLeapForHole G (z :: P) z (x (n + 4)) a b ∨
      IsLeapForHole G (z :: P) (x (n + 4)) z a b) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have hws := hd.isWheelSystem
  have hX : ∀ e ∈ wheelSystemX x (n + 2), VertexComplete G e (Y ∪ {x (n + 4)}) ∧ G.Adj e z := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨vertexComplete_union_singleton.mpr ⟨hd.vertexComplete_lt j (by omega),
      (hd.vertexComplete_last _ ⟨j, hj, rfl⟩).symm⟩, (hws.adj j (by omega)).symm⟩
  obtain ⟨ha, haz⟩ := hX a haX
  obtain ⟨hb, hbz⟩ := hX b hbX
  have h4 := hP.four_le
  have h6 := hP.six_le_length
  obtain ⟨c, N, rfl⟩ : ∃ c N, P = x (n + 4) :: c :: N := by
    obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.mp hP.isPathFrom.head?_eq
    cases M with
    | nil => simp [pathLength] at h4
    | cons c N => exact ⟨c, N, rfl⟩
  obtain ⟨c', hN, h4N, -⟩ := hP.isPathFrom.exists_of_cons (List.cons_ne_nil c N)
  obtain rfl : c = c' := by simpa using hN.head?_eq
  have hl : IsLeapForHole G (z :: x (n + 4) :: c :: N) z (x (n + 4)) a b :=
    hleap.resolve_right not_isLeapForHole_swap
  have hNA : ∀ w ∈ c :: N, w ≠ x (n + 3) → w ∈ wheelSystemA G z A₀ x (n + 2) := fun w hw hne =>
    hP.interior_mem w (hP.isPathFrom.mem_interior_iff.mpr
      ⟨List.mem_cons_of_mem _ hw, ne_of_mem_of_not_mem hw h4N, hne⟩)
  have h4Y := hd.anticonnected.union_singleton hd.not_vertexComplete_last
  have hcY : VertexComplete G c Y := (vertexComplete_union_singleton.mp
    (hl.vertexComplete_next hG.toInF5 h6 h4Y (Or.inr rfl) ha hb)).1
  rw [pathLength_cons] at h4
  have hc3 : c ≠ x (n + 3) := hN.ends_ne (by rw [pathLength]; omega)
  have hzY : VertexComplete G z Y := by
    by_contra hz
    refine wheelSystemA_no_nbr (hNA c List.mem_cons_self hc3) (hl.vertexComplete_next hG.toInF5 h6
      (h4Y.union_singleton fun h => hz (vertexComplete_union_singleton.mp h).1)
      (Or.inl (Or.inr rfl)) (vertexComplete_union_singleton.mpr ⟨ha, haz⟩)
      (vertexComplete_union_singleton.mpr ⟨hb, hbz⟩) z (Or.inr rfl)).symm
  have haN : a ∉ c :: N := fun h =>
    hl.notMem.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hac := (hl.adj_iff rfl hN.getLast?_eq).1
  have hR : IsPathFrom G (a :: c :: N) a (x (n + 3)) := hN.cons_of_seesOnly ⟨haN, hac⟩
  obtain ⟨i, hi, rfl⟩ := haX
  refine ⟨hzY, _, hd.isWheel_of_path hzY (by omega) (by omega) (k := n + 2) (by omega) hR
    (by rwa [pathLength_cons]) (fun w hw => ?_)
    ⟨x i, List.mem_cons_self, c, List.mem_cons_of_mem _ List.mem_cons_self,
      (hac c List.mem_cons_self).mpr rfl, hd.vertexComplete_lt i (by omega), hcY⟩⟩
  obtain ⟨hw, hwi, hw3⟩ := hR.mem_interior_iff.mp hw
  exact hNA w ((List.mem_cons.mp hw).resolve_left hwi) hw3

end PaperLib.PerfectGraph
