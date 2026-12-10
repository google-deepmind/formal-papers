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
# A path cannot skip the initial part

Let `F` be a path starting at `z` and disjoint from a set `A`, where only the last vertex of `F` may
have neighbours in `A`. If `P` is a path from `z` to a vertex of `A` and every vertex of `P` lies in
`F` or `A`, then `P` contains all of `F`. This records the effect of choosing the path of minimum
length.

## Main results

* `initial_path_subset`: `P` contains `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Here `F` is the initial path, including `z` but omitting its rim endpoint.
Its vertices lie outside `A`, and only its last vertex can have a neighbour
in `A`. Any path from its first vertex to `A` inside `F ∪ A` starts with `F`. -/
private theorem initial_indices {F P : List V} {A : Set V} {z pn : V}
    (hF : IsPathList G F) (hhead : F.head? = some z)
    (hP : IsPathFrom G P z pn) (hpn : pn ∈ A)
    (hdisj : ∀ v ∈ F, v ∉ A)
    (hallowed : ∀ v ∈ P, v ∈ F ∨ v ∈ A)
    (hattach : ∀ (i : ℕ) (hi : i + 1 < F.length),
      VertexAnticomplete G (F[i]'(by omega)) A) :
    ∀ (i : ℕ) (hi : i < F.length),
      ∃ hiP : i < P.length, P[i]'hiP = F[i]'hi := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi
      have hPpos := path_length_pos hP.1
      by_cases hi0 : i = 0
      · subst i
        exact ⟨hPpos, (getElem_zero_of_head? hP.2.1 hPpos).trans
          (getElem_zero_of_head? hhead hi).symm⟩
      have hp : i - 1 < F.length := by omega
      obtain ⟨hpP, he⟩ := ih (i - 1) (by omega) hp
      have hiP : i < P.length := by
        by_contra hnot
        have hidx : i - 1 = P.length - 1 := by omega
        have hlast : P[i - 1]'hpP = pn := by
          calc
            P[i - 1]'hpP = P[P.length - 1]'(by omega) :=
              (path_nodup hP.1).getElem_inj_iff.mpr hidx
            _ = pn := getElem_last_of_getLast? hP.2.2 hPpos
        exact hdisj _ (List.getElem_mem hp) (he ▸ hlast ▸ hpn)
      refine ⟨hiP, ?_⟩
      have hadj : G.Adj (F[i - 1]'hp) (P[i]'hiP) := by
        have ha := path_adj_succ hP.1 (i := i - 1) (by omega)
        have hsucc : P[i - 1 + 1]'(by omega) = P[i]'hiP :=
          (path_nodup hP.1).getElem_inj_iff.mpr (by omega)
        rwa [he, hsucc] at ha
      rcases hallowed _ (List.getElem_mem hiP) with hvF | hvA
      · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvF
        have hjadj := (path_adj_iff hF hp hj).mp (by rwa [hjv])
        rcases hjadj with hjnext | hjprev
        · have hji : j = i := by omega
          exact hjv.symm.trans ((path_nodup hF).getElem_inj_iff.mpr hji)
        · have hji : j < i := by omega
          obtain ⟨hjP, hjPval⟩ := ih j hji hj
          have hdup : P[j]'hjP = P[i]'hiP := hjPval.trans hjv
          have := (path_nodup hP.1).getElem_inj_iff.mp hdup
          omega
      · exact (hattach (i - 1) (by omega) _ hvA hadj).elim

/-- Let `F` be a path with first vertex `z`, disjoint from `A`, such that every vertex of `F` except
the last has no neighbour in `A`. Let `P` be a path from `z` to a vertex of `A` with every vertex in
`F` or in `A`. Then every vertex of `F` lies on `P`. -/
theorem initial_path_subset {F P : List V} {A : Set V} {z pn : V}
    (hF : IsPathList G F) (hhead : F.head? = some z)
    (hP : IsPathFrom G P z pn) (hpn : pn ∈ A)
    (hdisj : ∀ v ∈ F, v ∉ A)
    (hallowed : ∀ v ∈ P, v ∈ F ∨ v ∈ A)
    (hattach : ∀ (i : ℕ) (hi : i + 1 < F.length),
      VertexAnticomplete G (F[i]'(by omega)) A) :
    ∀ v ∈ F, v ∈ P := by
  intro v hv
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  obtain ⟨hiP, he⟩ := initial_indices hF hhead hP hpn hdisj hallowed hattach i hi
  exact he.trans hiv ▸ List.getElem_mem hiP

end PaperLib.PerfectGraph
