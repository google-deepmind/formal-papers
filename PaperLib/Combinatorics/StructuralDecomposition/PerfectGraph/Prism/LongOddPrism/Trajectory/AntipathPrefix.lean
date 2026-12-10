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
# Antipaths along a trajectory

An antipath from `a` to `b` with interior in the trajectory runs along an initial segment of the
trajectory. This holds because the antipath is induced and `a` has a unique neighbour in the
complement among the trajectory vertices.

## Main results

* `antipath_prefix`: such an antipath follows an initial segment

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The `j`-th element of `interior p` is the `(j + 1)`-th element of `p`. -/
private theorem interior_getElem {p : List V}
    (j : ℕ) (hj : j < (interior p).length) :
    (interior p)[j]'hj = p[j + 1]'(by
      have := length_interior p
      omega) := by
  have h1 : (interior p) = p.tail.dropLast := rfl
  simp only [h1] at hj ⊢
  rw [List.getElem_dropLast, List.getElem_tail]

omit [DecidableEq V] [Fintype V] in
/-- A path of length at least two splits into its first end, its interior, and its last end. -/
private theorem eq_cons_interior_append {G : SimpleGraph V} {p : List V} {u v : V}
    (h : IsPathFrom G p u v) (hlen : 2 ≤ p.length) :
    p = u :: (interior p ++ [v]) := by
  have hint := length_interior p
  have hu : p[0]'(by omega) = u := getElem_zero_of_head? h.2.1 (by omega)
  have hv : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? h.2.2 (by omega)
  apply List.ext_getElem
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · intro i hi hi'
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hu
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [List.getElem_cons_succ]
      by_cases hk : k < (interior p).length
      · rw [List.getElem_append_left hk]
        exact (interior_getElem k hk).symm
      · have hklen : k = (interior p).length := by
          simp only [List.length_cons, List.length_append, List.length_nil, hint] at hi'
          omega
        rw [List.getElem_append_right (by omega)]
        have hsub : k - (interior p).length = 0 := by omega
        simp only [hsub, List.getElem_cons_zero]
        rw [← hv]
        have hkEq : k + 1 = p.length - 1 := by omega
        exact getElem_congr rfl hkEq hi

omit [DecidableEq V] [Fintype V] in
/-- Let `a :: w` be an antipath and let `Q` be an antipath from `a` to `b` with at least three
vertices and interior in `w`. Then `Q = a :: (w.take m ++ [b])` for some `m` with `1 ≤ m ≤
w.length`. -/
theorem antipath_prefix {G : SimpleGraph V} {a b : V} {w Q : List V}
    (hw : IsAntipathList G (a :: w))
    (hQ : IsAntipathFrom G Q a b)
    (hQint : ∀ z ∈ interior Q, z ∈ w)
    (hQ3 : 3 ≤ Q.length) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ w.length ∧ Q = a :: (w.take m ++ [b]) := by
  have hIlen := length_interior Q
  have hInodup : (interior Q).Nodup :=
    List.Nodup.sublist ((List.dropLast_sublist Q.tail).trans (List.tail_sublist Q))
      (path_nodup hQ.1)
  have hQ0 : Q[0]'(by omega) = a := getElem_zero_of_head? hQ.2.1 (by omega)
  have hwadj : ∀ (i j : ℕ) (hi : i < (a :: w).length) (hj : j < (a :: w).length),
      (Gᶜ.Adj ((a :: w)[i]'hi) ((a :: w)[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun _ _ hi hj => path_adj_iff hw hi hj
  have hIQ : ∀ (j : ℕ) (hj : j < (interior Q).length),
      (interior Q)[j]'hj = Q[j + 1]'(by omega) := interior_getElem
  have key : ∀ (j : ℕ) (hj : j < (interior Q).length),
      ∃ hjw : j < w.length, (interior Q)[j]'hj = w[j]'hjw := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hmem : (interior Q)[j]'hj ∈ w := hQint _ (List.getElem_mem hj)
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hki : k + 1 < (a :: w).length := by rw [List.length_cons]; omega
      match j with
      | 0 =>
        have hadj : Gᶜ.Adj (Q[0]'(by omega)) (Q[0 + 1]'(by omega)) :=
          path_adj_succ hQ.1 (i := 0) (by omega)
        rw [hQ0, ← hIQ 0 hj, ← hkeq] at hadj
        have h0i : 0 < (a :: w).length := by rw [List.length_cons]; omega
        have hadj' : Gᶜ.Adj ((a :: w)[0]'h0i) ((a :: w)[k + 1]'hki) := hadj
        have := (hwadj 0 (k + 1) h0i hki).mp hadj'
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨hk, hkeq.symm⟩
      | (n + 1) =>
        obtain ⟨hnw, hn⟩ := ih n (by omega) (by omega)
        have hni : n + 1 < (a :: w).length := by rw [List.length_cons]; omega
        have hadj : Gᶜ.Adj (Q[n + 1]'(by omega)) (Q[n + 1 + 1]'(by omega)) :=
          path_adj_succ hQ.1 (i := n + 1) (by omega)
        rw [← hIQ n (by omega), ← hIQ (n + 1) hj, hn, ← hkeq] at hadj
        have hadj' : Gᶜ.Adj ((a :: w)[n + 1]'hni) ((a :: w)[k + 1]'hki) := hadj
        have hcase := (hwadj (n + 1) (k + 1) hni hki).mp hadj'
        have hkn : k = n + 1 := by
          rcases hcase with h | h
          · omega
          · exfalso
            obtain ⟨hmw, hm⟩ := ih (n - 1) (by omega) (by omega)
            have heq : (interior Q)[n - 1]'(by omega) = (interior Q)[n + 1]'hj := by
              rw [hm, ← hkeq]
              have hnk : n - 1 = k := by omega
              exact getElem_congr rfl hnk hmw
            have := (List.Nodup.getElem_inj_iff hInodup).mp heq
            omega
        subst hkn
        exact ⟨hk, hkeq.symm⟩
  set m : ℕ := (interior Q).length
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hlastw, -⟩ := key (m - 1) (by omega)
  have hmw : m ≤ w.length := by omega
  have htake : interior Q = w.take m := by
    apply List.ext_getElem
    · rw [List.length_take]
      omega
    · intro i hi hi'
      obtain ⟨_, hieq⟩ := key i hi
      rw [hieq, List.getElem_take]
  refine ⟨m, hm1, hmw, ?_⟩
  rw [eq_cons_interior_append hQ (by omega), htake]

end PaperLib.PerfectGraph
