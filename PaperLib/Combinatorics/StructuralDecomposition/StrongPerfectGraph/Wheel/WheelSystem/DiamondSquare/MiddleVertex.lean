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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# A common neighbour of `q` and the next term

Let `x₀, …, x_t` be a wheel system, and let `q` be `X_s`-complete and not adjacent to `x_{s+1}`.
Suppose `q` and `x_{s+1}` have a common neighbour `p` that has no neighbour in `A_s`. Then they also
have a common neighbour `r ∈ A_s`, and there is an odd antipath from `x_{s+1}` to `r`. In the
descents for squares and polished diamonds this gives a diamond or a square with hub `{q}`, unless
`x_{s+1}` has a neighbour in `A_{s-1}` and is not `X_{s-1}`-complete.

## Main results

* `exists_middle_vertex`: the common neighbour in `A_s`
* `IsWheelSystem.adj_of_middle_edge`: when two terms are adjacent
* `exists_adj_and_not_vertexComplete`: what holds when no smaller system has the hub `{q}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t n : ℕ} {p q r : V}

/-- Let `G` be in `F₅` and let `x₀, …, x_t` be a wheel system with `s < t`. Let `p` be a neighbour
of `x_{s+1}` that has no neighbour in `A_s`. Let `q` be a nonneighbour of `z` that is
adjacent to `p`, `X_s`-complete and not adjacent to `x_{s+1}`. Let `S ⊆ A_s` be connected and
contain neighbours of `q` and of `x_{s+1}`. Then some vertex `r` of `S` is adjacent to both `q` and
`x_{s+1}`, and there is an odd antipath from `x_{s+1}` to `r` with interior in `X_s`. Take a path
from `q` to `x_{s+1}` with interior in `S`. With `p` it closes to a hole, so its length is even.
With `z` at its end it is an odd path between `X_s`-complete vertices, and no internal vertex of
this path is `X_s`-complete. So this odd path has length three. -/
theorem exists_middle_vertex [Finite V] (hG : InF5 G) (hws : IsWheelSystem G z A₀ x t) {s : ℕ}
    (hs : s < t) (hpx : G.Adj p (x (s + 1))) (hpA : ∀ a ∈ wheelSystemA G z A₀ x s, ¬ G.Adj p a)
    (hzq : ¬ G.Adj z q) (hqp : G.Adj q p) (hqX : VertexComplete G q (wheelSystemX x s))
    (hqx : ¬ G.Adj q (x (s + 1))) {S : Set V} (hS : ConnectedSet G S)
    (hSA : S ⊆ wheelSystemA G z A₀ x s) (hqS : ∃ b ∈ S, G.Adj q b)
    (hxS : ∃ a ∈ S, G.Adj (x (s + 1)) a) :
    ∃ r ∈ S, G.Adj q r ∧ G.Adj r (x (s + 1)) ∧ ∃ Q : List V, IsAntipathFrom G Q (x (s + 1)) r ∧
      Odd (pathLength Q) ∧ ∀ y ∈ interior Q, y ∈ wheelSystemX x s := by
  have hzx := hws.adj (s + 1) hs
  have hxX : ¬ VertexComplete G (x (s + 1)) (wheelSystemX x s) :=
    hws.not_vertexComplete (s + 1) (Nat.succ_pos s) hs
  obtain ⟨R, hR, hRS⟩ := hS.exists_path_interior_in hqS hxS
  have hRmem := fun y (hy : y ∈ R) => hR.mem_ends_or_mem_of_interior_subset hRS hy
  have heven : Even (pathLength R) := even_pathLength_of_common_neighbour hG.isBerge hR hqx
    hqp.symm hpx fun y hy => hpA y (hSA (hRS y hy))
  have hzR : z ∉ R := fun h => by
    rcases hRmem z h with rfl | h | h
    exacts [hqx hzx, hzx.ne h, hws.z_notMem_wheelSystemA hs.le (hSA h)]
  have hRz : IsPathFrom G (R ++ [z]) q z := by
    refine hR.concat hzx hzR fun y hy hyx => ?_
    rcases hRmem y hy with rfl | h | h
    exacts [hzq, (hyx h).elim, wheelSystemA_no_nbr (hSA h)]
  have hlen := hR.isPathList.pathLength_concat z
  have hint : ∀ y ∈ interior (R ++ [z]), ¬ VertexComplete G y (wheelSystemX x s) := by
    intro y hy
    obtain ⟨hy, hyq, hyz⟩ := hRz.mem_interior_iff.mp hy
    have hyR := (List.mem_append.mp hy).resolve_right fun h => hyz (List.mem_singleton.mp h)
    rcases (hRmem y hyR).resolve_left hyq with rfl | h
    exacts [hxX, wheelSystemA_no_complete (hSA h)]
  have hpos := hR.one_le_pathLength_of_ends_ne fun h => hxX (h ▸ hqX)
  obtain ⟨c, d, hcd, Q, hQ, hodd, hQX⟩ := exists_odd_antipath_of_odd_path hG hRz
    (hlen ▸ heven.add_one) (by omega) (hws.anticonnectedSet_wheelSystemX s hs.le) hint hqX
    (hws.vertexComplete_z_wheelSystemX hs.le)
  have h3 : pathLength (R ++ [z]) = 3 := by rw [hcd]; rfl
  obtain ⟨r, rfl, hqr, hrx⟩ := hR.exists_eq_triple_of_length_two (by omega)
  obtain ⟨rfl, rfl⟩ : r = c ∧ x (s + 1) = d := by simpa using hcd
  exact ⟨r, hRS r (by simp [interior]), hqr, hrx, Q.reverse, hQ.reverse,
    by rwa [pathLength_reverse], fun y hy => hQX y (mem_interior_reverse.mp hy)⟩

/-- Let `x₀, …, x_t` be a wheel system in a Berge graph, and let `q` and `r` be adjacent
nonneighbours of `z`. If `q` is adjacent to `x_i` and not to `x_j`, and `r` is adjacent to `x_j` and
not to `x_i`, then `x_i` and `x_j` are adjacent, since otherwise `z, x_i, q, r, x_j` is a hole of
length five. -/
theorem IsWheelSystem.adj_of_middle_edge (hG : IsBerge G) (hws : IsWheelSystem G z A₀ x t)
    {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (hzq : ¬ G.Adj z q) (hzr : ¬ G.Adj z r) (hqr : G.Adj q r)
    (hqi : G.Adj q (x i)) (hqj : ¬ G.Adj q (x j)) (hrj : G.Adj r (x j)) (hri : ¬ G.Adj r (x i)) :
    G.Adj (x i) (x j) :=
  by_contra fun h => false_of_induced_five_cycle hG (hws.adj i hi) hqi.symm hqr hrj
    (hws.adj j hj).symm hzq hzr (fun h => hri h.symm) h hqj

/-- Let `x₀, …, x_{n+4}` be a wheel system. If `q` is `X_{n+2}`-complete and not adjacent to
`x_{n+3}`, then `x₀, …, x_{n+3}` and the hub `{q}` satisfy the conditions of
`IsYWheelSystem`. -/
private theorem isYWheelSystem_singleton (hws : IsWheelSystem G z A₀ x (n + 4))
    (hqX : VertexComplete G q (wheelSystemX x (n + 2))) (hq3 : ¬ G.Adj q (x (n + 3))) :
    IsYWheelSystem G z A₀ x (n + 3) {q} :=
  IsPartialHub.isYWheelSystem
    { isWheelSystem := hws.truncate (by omega) (Nat.le_succ _)
      nonempty := Set.singleton_nonempty q
      anticonnected := anticonnectedSet_singleton q
      vertexComplete_lt := fun i hi _ h =>
        h ▸ (hqX (x i) (self_mem_wheelSystemX x (Nat.le_of_lt_succ hi))).symm
      not_vertexComplete_last := fun h => hq3 (h q rfl).symm }
    (fun h => hq3 (Set.mem_singleton_iff.mp h ▸ hws.adj (n + 3) (Nat.le_succ _))) (by omega)

/-- Let `G` be in `F₅`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a wheel system. Let
`p` be a neighbour of `x_{n+3}` that has no neighbour in `A_{n+2}`. Let `q ∈ A_{n+3}` be adjacent to
`p`, `X_{n+2}`-complete and not adjacent to `x_{n+3}`, and let `q` have a neighbour in `A_{n+2}`. If
no diamond or square with hub `{q}` is smaller than one of height `n + 4`, as in `HasSmallerSystem`,
then `x_{n+3}` has a neighbour in `A_{n+1}` and is not `X_{n+1}`-complete. If it has no neighbour in
`A_{n+1}`, then the common neighbour `r ∈ A_{n+2}` of `q` and `x_{n+3}` has one, because of the odd
antipath from `x_{n+3}` to `r`. Then `x_{n+3}` is adjacent to `x_{n+2}`, and we get a square. If it
has one and is `X_{n+1}`-complete, we get a diamond. -/
theorem exists_adj_and_not_vertexComplete [Finite V] (hG : InF5 G) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4)) (hp3 : G.Adj p (x (n + 3)))
    (hpA : ∀ a ∈ wheelSystemA G z A₀ x (n + 2), ¬ G.Adj p a)
    (hq : q ∈ wheelSystemA G z A₀ x (n + 3)) (hqp : G.Adj q p)
    (hqX : VertexComplete G q (wheelSystemX x (n + 2))) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 2), G.Adj q b)
    (hno : ¬ HasSmallerSystem G z A₀ (n + 4) {q}) :
    (∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) ∧
      ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)) := by
  have hY := isYWheelSystem_singleton hws hqX hq3
  have h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a := by
    by_contra! h3A
    obtain ⟨r, hr, hqr, hr3, Q, hQ, hodd, hQX⟩ := exists_middle_vertex hG hws (by omega) hp3 hpA
      (wheelSystemA_no_nbr hq) hqp hqX hq3 (connectedSet_wheelSystemA hframe.nonempty) subset_rfl
      hqA (hws.exists_nbr_wheelSystemA hframe (Nat.le_succ _) (by omega) le_rfl)
    have hrA := exists_adj_wheelSystemA_of_odd_antipath hG.isBerge hframe hws h3A hr3.symm hQ hodd
      hQX
    have hr2 := (hws.vertexComplete_and_not_adj_of_notMem hframe (Nat.succ_pos n) hr
      (fun h => h3A r h hr3.symm) hrA).2
    have h23 := hws.adj_of_middle_edge hG.isBerge (by omega) (by omega) (wheelSystemA_no_nbr hq)
      (wheelSystemA_no_nbr hr) hqr (hqX _ (self_mem_wheelSystemX x le_rfl)) hq3 hr3 hr2
    exact hno (Or.inr (Or.inl ⟨x, hY, h23.symm, h3A, r, hr, hr3, hrA⟩))
  exact ⟨h3A, fun h3X => hno (Or.inl ⟨x, hY, h3X, h3A⟩)⟩

end PaperLib.PerfectGraph
