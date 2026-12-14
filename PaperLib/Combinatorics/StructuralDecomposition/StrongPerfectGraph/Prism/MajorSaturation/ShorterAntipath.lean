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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import Mathlib.Tactic.TypeStar

/-!
# A shorter antipath from a first missed vertex

Let `Q = a₀-q-a₁` be an antipath with interior `q` in `Y`, and let `a₂ ∉ Y` be adjacent to `a₀`. If
`qⱼ` is the first vertex of `q` not adjacent to `a₂`, then `a₀`, the first `j + 1` vertices of `q`
and `a₂` form a shorter antipath with interior in `Y`. This file proves this, which is used to show
that a shortest antipath through major vertices of a prism behaves well.

## Main results

* `shorter_antipath_of_first_miss`: the shorter antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `Q = a₀ :: (q ++ [a₁])` be an antipath from `a₀` to `a₁` with `q ⊆ Y`, and let `a₂ ∉ Y` be
adjacent to `a₀`. Suppose `q[j]` is the first vertex of `q` not adjacent to `a₂`, and `j + 1 <
q.length`. Then `S = a₀ :: (q.take (j + 1) ++ [a₂])` is an antipath from `a₀` to `a₂` with interior
in `Y`, `a₂` is not `Y`-complete, and `S` is shorter than `Q`. -/
theorem shorter_antipath_of_first_miss
    {V : Type*}
    (G : SimpleGraph V) (Y : Set V)
    (a0 a1 a2 : V) (q Q : List V) (j : ℕ)
    (hQshape : Q = a0 :: (q ++ [a1]))
    (hQantipath : IsAntipathFrom G Q a0 a1)
    (ha0a2 : G.Adj a0 a2)
    (ha2notY : a2 ∉ Y)
    (hqY : ∀ x ∈ q, x ∈ Y)
    (hj : j < q.length)
    (hjplus : j + 1 < q.length)
    (hmiss : ¬ G.Adj a2 (q[j]'hj))
    (hfirst : ∀ (k : ℕ) (hk : k < j),
      G.Adj a2 (q[k]'(Nat.lt_trans hk hj))) :
    let S := a0 :: (q.take (j + 1) ++ [a2])
    IsAntipathFrom G S a0 a2 ∧
    (∀ x ∈ interior S, x ∈ Y) ∧
    ¬ VertexComplete G a2 Y ∧
    pathLength S < pathLength Q := by
  classical
  dsimp only
  have hjY : q[j]'hj ∈ Y := hqY _ (List.getElem_mem hj)
  have hQlen : Q.length = q.length + 2 := by
    simp only [hQshape, List.length_cons, List.length_append, List.length_nil]
  have hprefixeq : Q.take (j + 2) = a0 :: q.take (j + 1) := by
    rw [hQshape, List.take_succ_cons]
    congr 1
    exact List.take_eq_left_iff.mpr (Or.inr (by omega))
  have hp : IsPathFrom Gᶜ (Q.take (j + 2)) a0 (q[j]'hj) := by
    have hs := isPathFrom_slice hQantipath.1 (i := 0) (j := j + 1) (by omega) (by omega)
    have h0 : Q[0]'(by omega) = a0 := by simp only [hQshape, List.getElem_cons_zero]
    have hj1 : Q[j + 1]'(by omega) = q[j]'hj := by
      simp only [hQshape, List.getElem_cons_succ]
      rw [List.getElem_append_left hj]
    rw [List.drop_zero, Nat.sub_zero, h0, hj1] at hs
    exact hs
  have hendpoint : Gᶜ.Adj a2 (q[j]'hj) :=
    (G.compl_adj _ _).mpr ⟨fun heq => ha2notY (heq ▸ hjY), hmiss⟩
  have ha2notprefix : a2 ∉ Q.take (j + 2) := by
    rw [hprefixeq]
    intro hm
    rcases List.mem_cons.mp hm with heq | hmq
    · exact ha0a2.ne heq.symm
    · exact ha2notY (hqY _ (List.mem_of_mem_take hmq))
  have hother : ∀ z ∈ Q.take (j + 2), z ≠ q[j]'hj → ¬ Gᶜ.Adj a2 z := by
    rw [hprefixeq]
    intro z hz hzj hcz
    rcases List.mem_cons.mp hz with hza0 | hzq
    · subst z
      exact ((G.compl_adj _ _).mp hcz).2 ha0a2.symm
    · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hzq
      have hlen : (q.take (j + 1)).length = j + 1 := by
        rw [List.length_take]
        omega
      have hklt : k < j := by
        by_contra hknot
        have hkj : k = j := by omega
        subst k
        have hqjz : q[j]'hj = z := by simpa only [List.getElem_take] using hkz
        exact hzj hqjz.symm
      have ha : G.Adj a2 z := by
        rw [← hkz, List.getElem_take]
        exact hfirst k hklt
      exact ((G.compl_adj _ _).mp hcz).2 ha
  have hS : IsAntipathFrom G (a0 :: (q.take (j + 1) ++ [a2])) a0 a2 := by
    have ha := isPathFrom_concat hp hendpoint ha2notprefix hother
    unfold IsAntipathFrom
    simpa only [hprefixeq, List.cons_append] using ha
  refine ⟨hS, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzmem, hzne0, hzne2⟩ := (mem_interior_iff_of_pathFrom hS).mp hz
    rcases List.mem_cons.mp hzmem with hza0 | hzrest
    · exact (hzne0 hza0).elim
    · rcases List.mem_append.mp hzrest with hztake | hza2
      · exact hqY z (List.mem_of_mem_take hztake)
      · exact (hzne2 (List.mem_singleton.mp hza2)).elim
  · intro hc
    exact hmiss (hc _ hjY)
  · simp only [hQshape, pathLength, List.length_cons, List.length_append, List.length_nil,
      List.length_take]
    omega

end PaperLib.PerfectGraph
