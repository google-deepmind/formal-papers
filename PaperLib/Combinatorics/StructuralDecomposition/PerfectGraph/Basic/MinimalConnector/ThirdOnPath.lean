/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.UniqueWitness
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The third vertex on the path

Let `F` be a minimum connected set meeting three sets `N 0, N 1, N 2`, with distinct `v i ∈ F ∩ N
i`, such that every connected subset of `F` containing all `v i` is `F`. Let `Q` be a path inside
`F` from `v 0` to `v 1`. This file shows that if `v 2` lies on `Q`, then `Q` is a path through `F`
of the kind described by `ThroughPath`, from `N 0` to `N 1`.

## Main results

* `throughPath_of_third_mem_path`: the path through `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem connectedSet_diff_first_of_isPathFrom
    {V : Type*} {G : SimpleGraph V} {Q : List V} {a b : V}
    (hQ : IsPathFrom G Q a b) (hab : a ≠ b) :
    ConnectedSet G ({w : V | w ∈ Q} \ {a}) := by
  have hpos : 0 < Q.length := path_length_pos hQ.isPathList
  have hlen : 1 < Q.length := by
    by_contra hnot
    have hlen_one : Q.length = 1 := by omega
    rcases Q with _ | ⟨q, t⟩
    · simp at hlen_one
    · rcases t with _ | ⟨r, s⟩
      · have hqa : q = a := by simpa using hQ.head?_eq
        have hqb : q = b := by simpa using hQ.getLast?_eq
        exact hab (hqa.symm.trans hqb)
      · simp at hlen_one
  have htailPath : IsPathList G (Q.drop 1) := isPathList_drop hQ.isPathList hlen
  have htailConn : ConnectedSet G {w : V | w ∈ Q.drop 1} :=
    connectedSet_setOf_mem_of_isPathList htailPath
  convert htailConn using 1
  ext w
  rcases Q with _ | ⟨q, t⟩
  · simp at hpos
  · have hqa : q = a := by simpa using hQ.head?_eq
    have hqnot : q ∉ t := (List.nodup_cons.mp hQ.nodup).1
    subst q
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      List.drop_succ_cons, List.drop_zero, List.mem_cons]
    constructor
    · rintro ⟨rfl | hwt, hwa⟩
      · exact absurd rfl hwa
      · exact hwt
    · intro hwt
      exact ⟨Or.inr hwt, fun hwa => hqnot (hwa ▸ hwt)⟩

/-- Let `F` be a connected set of minimum size meeting `N 0, N 1, N 2`, with distinct `v i ∈ F ∩ N
i`, such that every connected subset of `F` containing all `v i` is `F`. If `Q` is a path inside `F`
from `v 0` to `v 1` and `v 2` lies on `Q`, then `Q` is a path through `F` from `v 0 ∈ N 0` to `v 1 ∈
N 1`, as described by `ThroughPath`. -/
theorem throughPath_of_third_mem_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    (hfixed : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, v i ∈ S) → S = F)
    (Q : List V) (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F) (hv2Q : v 2 ∈ Q) :
    ThroughPath G F N 0 1 2 Q (v 0) (v 1) := by
  have := Fintype.ofFinite V
  classical
  have hQconn : ConnectedSet G {w : V | w ∈ Q} :=
    connectedSet_setOf_mem_of_isPathList hQ.isPathList
  have hQeq : {w : V | w ∈ Q} = F := by
    apply hfixed {w : V | w ∈ Q} hQF hQconn
    intro i
    fin_cases i
    · exact (isPathFrom_ends_mem hQ).1
    · exact (isPathFrom_ends_mem hQ).2
    · exact hv2Q
  have hconn0 : ConnectedSet G (F \ {v 0}) := by
    rw [← hQeq]
    exact connectedSet_diff_first_of_isPathFrom hQ (hpair 0 1 (by decide))
  have hconn1 : ConnectedSet G (F \ {v 1}) := by
    rw [← hQeq]
    simpa only [List.mem_reverse] using
      connectedSet_diff_first_of_isPathFrom
        (isPathFrom_reverse hQ)
        (hpair 1 0 (by decide))
  have hunique0 : ∀ w ∈ F, w ∈ N 0 → w = v 0 :=
    eq_witness_of_connected_delete
      G F N v hv hpair hmin 0 hconn0
  have hunique1 : ∀ w ∈ F, w ∈ N 1 → w = v 1 :=
    eq_witness_of_connected_delete
      G F N v hv hpair hmin 1 hconn1
  exact ⟨by decide, by decide, by decide, hQ, hQF, (hv 0).2, (hv 1).2,
    hunique0, hunique1, ⟨v 2, hv2Q, (hv 2).2⟩⟩

end PaperLib.PerfectGraph
