/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Dropping complete vertices keeps balance

Let `A₀` be the set of vertices of `A` that are not `B`-complete. This file shows that if `(A₀, B)`
is balanced then so is `(A, B)`. An odd path between nonadjacent vertices of `B` cannot use a
`B`-complete vertex in its interior, and an antipath between adjacent vertices of `A` can be
shortened through such a vertex. It is used in the proof that a loose skew partition gives a
balanced skew partition.

## Main results

* `balanced_of_notComplete`: balance of `(A₀, B)` gives balance of `(A, B)`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- **`(A₀,B)` balanced implies `(A,B)` balanced**, where `A₀` is the set of vertices of `A`
that are not `B`-complete. -/
theorem balanced_of_notComplete {G : SimpleGraph V} {A B : Set V}
    (h : Balanced G {x : V | x ∈ A ∧ ¬ VertexComplete G x B}
        B) :
    Balanced G A B := by
  constructor
  · -- no odd path between nonadjacent vertices of `B` with interior in `A`
    intro u v p hu hv hnadj hp hint hodd
    refine h.1 u v p hu hv hnadj hp (fun x hx => ⟨hint x hx, ?_⟩) hodd
    intro hcomp
    -- `x` sits at some interior position `k`
    obtain ⟨k, hk, hk1, hk2, hkx⟩ :=
      exists_getElem_of_mem_interior hp.isPathList hx
    have hpos : 0 < p.length := path_length_pos hp.isPathList
    have h0 : p[0]'hpos = u :=
      getElem_zero_of_head? hp.head?_eq hpos
    have hl : p[p.length - 1]'(by omega) = v :=
      getElem_last_of_getLast? hp.getLast?_eq hpos
    -- `x` is adjacent to both ends
    have hxu : G.Adj (p[k]'hk) (p[0]'hpos) := by rw [hkx, h0]; exact hcomp u hu
    have hxv : G.Adj (p[k]'hk) (p[p.length - 1]'(by omega)) := by
      rw [hkx, hl]; exact hcomp v hv
    have e1 := (path_adj_iff hp.isPathList hk hpos).mp hxu
    have e2 := (path_adj_iff hp.isPathList hk (by omega)).mp hxv
    -- hence `p` has exactly three vertices, so its length is `2`, contradicting oddness
    have hlen3 : p.length = 3 := by omega
    rw [pathLength.eq_1, hlen3] at hodd
    exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd
  · -- no odd antipath between adjacent vertices of `A` with interior in `B`
    intro u v q hu hv hadj hq hint hodd
    have hqpos : 0 < q.length := path_length_pos hq.isAntipathList.isPathList
    have h0 : q[0]'hqpos = u :=
      getElem_zero_of_head? hq.head?_eq hqpos
    have hl : q[q.length - 1]'(by omega) = v :=
      getElem_last_of_getLast? hq.getLast?_eq hqpos
    -- the ends are `G`-adjacent, hence not `Ḡ`-adjacent, so the antipath has length `≥ 2`
    have hne1 : pathLength q ≠ 1 := by
      intro h1
      exact ((SimpleGraph.compl_adj G u v).mp
        (isPathFrom_ends_adj_of_length_one hq h1)).2
            hadj
    have hlen1 : 1 ≤ pathLength q := by obtain ⟨k, hk⟩ := hodd; omega
    have hlen4 : 4 ≤ q.length := by
      rw [pathLength.eq_1] at hne1 hlen1
      obtain ⟨k, hk⟩ := hodd
      rw [pathLength.eq_1] at hk
      omega
    -- position `1` is interior, and is a `Ḡ`-neighbour of `u`
    have h1int : (q[1]'(by omega)) ∈ interior q :=
      getElem_mem_interior hq.isAntipathList.isPathList (by omega) le_rfl (by omega)
    have h1adj : Gᶜ.Adj (q[0]'hqpos) (q[1]'(by omega)) :=
      (path_adj_iff hq.isAntipathList.isPathList hqpos (by omega)).mpr (Or.inl rfl)
    -- position `q.length - 2` is interior, and is a `Ḡ`-neighbour of `v`
    have h2int : (q[q.length - 2]'(by omega)) ∈ interior q :=
      getElem_mem_interior hq.isAntipathList.isPathList (by omega) (by omega) (by omega)
    have h2adj : Gᶜ.Adj (q[q.length - 1]'(by omega)) (q[q.length - 2]'(by omega)) :=
      (path_adj_iff hq.isAntipathList.isPathList (by omega) (by omega)).mpr (Or.inr (by omega))
    refine h.2 u v q ⟨hu, ?_⟩ ⟨hv, ?_⟩ hadj hq hint hodd
    · intro hcomp
      have := hcomp _ (hint _ h1int)
      rw [h0] at h1adj
      exact ((SimpleGraph.compl_adj G _ _).mp h1adj).2 this
    · intro hcomp
      have := hcomp _ (hint _ h2int)
      rw [hl] at h2adj
      exact ((SimpleGraph.compl_adj G _ _).mp h2adj).2 this

end PaperLib.PerfectGraph
