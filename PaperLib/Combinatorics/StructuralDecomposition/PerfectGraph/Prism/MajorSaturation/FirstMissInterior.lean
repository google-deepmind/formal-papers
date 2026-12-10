/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The first missed vertex of an antipath

Let `Q = α₀-q-α₁` be an antipath with interior `q` in a set `Y` of major vertices of a prism. If
`α₂` misses some vertex of `q`, this file finds the first vertex `qⱼ` it misses and shows that `0 <
j` and `j + 1 < |q|`. This is the setting for building a shorter antipath.

## Main results

* `exists_first_miss_interior`: the first missed vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A vertex with at least two neighbours in a triple cannot miss two of its members. -/
private theorem false_of_ncard_inter_ge_two_of_two_nonadj
    {V : Type*} {G : SimpleGraph V} {u v w y : V}
    (hsat : 2 ≤ (({u, v, w} : Set V) ∩ G.neighborSet y).ncard)
    (hu : ¬ G.Adj u y) (hv : ¬ G.Adj v y) : False := by
  have hsub : (({u, v, w} : Set V) ∩ G.neighborSet y) ⊆ {w} := by
    rintro z ⟨hz, hzy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact (hu hzy.symm).elim
    · exact (hv hzy.symm).elim
    · rfl
  have hn := Set.ncard_le_ncard hsub (Set.finite_singleton w)
  rw [Set.ncard_singleton] at hn
  omega

/-- Let `Y` be a set of major vertices of a prism, and let `Q = α 0 :: (q ++ [α 1])` be an antipath
with `q ⊆ Y`. If `α 2` is not adjacent to some `x ∈ q`, then there is `j` with `0 < j` and `j + 1 <
q.length` such that `α 2` is not adjacent to `q[j]` and is adjacent to `q[k]` for all `k < j`. -/
theorem exists_first_miss_interior
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (Y : Set V)
    (alpha beta : Fin 3 -> V) (q Q : List V) (x : V)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQshape : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ y ∈ q, y ∈ Y)
    (hxq : x ∈ q)
    (hxmiss : ¬ G.Adj (alpha 2) x) :
    ∃ (j : ℕ) (hj : j < q.length),
      0 < j ∧
      j + 1 < q.length ∧
      ¬ G.Adj (alpha 2) (q[j]'hj) ∧
      ∀ (k : ℕ) (hk : k < j),
        G.Adj (alpha 2) (q[k]'(Nat.lt_trans hk hj)) := by
  have := Fintype.ofFinite V
  classical
  subst Q
  let Q : List V := alpha 0 :: (q ++ [alpha 1])
  have hQantipath' : IsAntipathFrom G Q (alpha 0) (alpha 1) := by
    simpa only [Q] using hQantipath
  have hmajor02 : ∀ y ∈ Y, ¬ G.Adj (alpha 0) y → ¬ G.Adj (alpha 2) y → False := by
    intro y hy h0 h2
    have hsat := (hYmajor y hy).1
    have hEq : ({alpha 0, alpha 1, alpha 2} : Set V) = {alpha 0, alpha 2, alpha 1} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hEq] at hsat
    exact false_of_ncard_inter_ge_two_of_two_nonadj hsat h0 h2
  have hmajor12 : ∀ y ∈ Y, ¬ G.Adj (alpha 1) y → ¬ G.Adj (alpha 2) y → False := by
    intro y hy h1 h2
    have hsat := (hYmajor y hy).1
    have hEq : ({alpha 0, alpha 1, alpha 2} : Set V) = {alpha 1, alpha 2, alpha 0} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hEq] at hsat
    exact false_of_ncard_inter_ge_two_of_two_nonadj hsat h1 h2
  let Bad : ℕ → Prop := fun j => ∃ hj : j < q.length, ¬ G.Adj (alpha 2) (q[j]'hj)
  have hbad_exists : ∃ j, Bad j := by
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxq
    refine ⟨i, hi, ?_⟩
    rw [hix]
    exact hxmiss
  let j := Nat.find hbad_exists
  have hjbad : Bad j := Nat.find_spec hbad_exists
  obtain ⟨hjlt, hjmiss⟩ := hjbad
  have hjmin : ∀ k, Bad k → j ≤ k := fun k hk => Nat.find_min' hbad_exists hk
  have hQlen : Q.length = q.length + 2 := by
    simp only [Q, List.length_cons, List.length_append, List.length_nil]
  have hQzero : Q[0]'(by omega) = alpha 0 := by
    simp only [Q, List.getElem_cons_zero]
  have hQsucc : ∀ k (hk : k < q.length), Q[k + 1]'(by omega) = q[k]'hk := by
    intro k hk
    simp only [Q, List.getElem_cons_succ]
    rw [List.getElem_append_left hk]
  have hfirstmiss : ¬ G.Adj (alpha 0) (q[0]'(by omega)) := by
    have hc : Gᶜ.Adj (alpha 0) (q[0]'(by omega)) := by
      rw [← hQzero, ← hQsucc 0 (by omega)]
      exact (path_adj_iff hQantipath'.1 (by omega) (by omega)).mpr (Or.inl rfl)
    exact ((G.compl_adj _ _).mp hc).2
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    have hjmiss0 : ¬ G.Adj (alpha 2) (q[0]'(by omega)) := by
      simpa only [hj0] using hjmiss
    exact hmajor02 _ (hqY _ (List.getElem_mem (by omega))) hfirstmiss hjmiss0
  have hlastmiss : ¬ G.Adj (alpha 1) (q[q.length - 1]'(by omega)) := by
    have hc : Gᶜ.Adj (alpha 1) (q[q.length - 1]'(by omega)) := by
      have hqone : 1 ≤ q.length := by omega
      have hlast : Q[q.length]'(by omega) = q[q.length - 1]'(by omega) := by
        simpa only [Nat.sub_add_cancel hqone] using hQsucc (q.length - 1) (by omega)
      have hend : Q[q.length + 1]'(by omega) = alpha 1 := by
        simp only [Q, List.getElem_cons_succ]
        rw [List.getElem_append_right (le_refl q.length)]
        simp only [Nat.sub_self, List.getElem_singleton]
      rw [← hend, ← hlast]
      exact (path_adj_iff hQantipath'.1 (by omega) (by omega)).mpr (Or.inr (by omega))
    exact ((G.compl_adj _ _).mp hc).2
  have hjnotlast : j ≠ q.length - 1 := by
    intro heq
    have hjmiss' : ¬ G.Adj (alpha 2) (q[q.length - 1]'(by omega)) := by
      simpa only [heq] using hjmiss
    exact hmajor12 _ (hqY _ (List.getElem_mem (by omega))) hlastmiss hjmiss'
  have hjplus : j + 1 < q.length := by omega
  refine ⟨j, hjlt, hjpos, hjplus, hjmiss, ?_⟩
  intro k hk
  by_contra hkmiss
  have hle := hjmin k ⟨Nat.lt_trans hk hjlt, hkmiss⟩
  omega

end PaperLib.PerfectGraph
