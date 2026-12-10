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
# Adding a vertex at the end of a path

If `p` is a path from `u` to `v` and `s` is a new vertex adjacent to `u` and to no other vertex of
`p`, then `s` followed by `p` is a path. This file proves this, the same at the other end, and the
version with a new vertex at each end. Applied to the complement, these lemmas extend antipaths.

## Main results

* `isPathFrom_cons`: a vertex at the front
* `isPathFrom_cons_concat`: a vertex at each end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V} {u v s t : V}

/-- If `p` is a path from `u` to `v`, and `s` is a vertex outside `p` adjacent to `u` and to no
other vertex of `p`, then `s :: p` is a path from `s` to `v`. -/
theorem isPathFrom_cons (hp : IsPathFrom G p u v) (hsu : G.Adj s u) (hs : s ∉ p)
    (hother : ∀ x ∈ p, x ≠ u → ¬ G.Adj s x) :
    IsPathFrom G (s :: p) s v := by
  obtain ⟨hpl, hhd, hlst⟩ := hp
  have hpos : 0 < p.length := path_length_pos hpl
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hhd hpos
  have hnd : p.Nodup := path_nodup hpl
  refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hs, hnd⟩, ?_⟩, rfl, ?_⟩
  · intro i j hi hj
    have hi' : i < p.length + 1 := by simpa using hi
    have hj' : j < p.length + 1 := by simpa using hj
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        simp only [List.getElem_cons_zero]
        exact iff_of_false G.irrefl (by omega)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hjp : j' < p.length := by omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        by_cases hj1 : j' = 0
        · subst hj1
          rw [h0]
          exact iff_of_true hsu (Or.inl rfl)
        · refine iff_of_false ?_ (by omega)
          refine hother _ (List.getElem_mem hjp) ?_
          intro he
          exact hj1 (hnd.getElem_inj_iff.mp (he.trans h0.symm))
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hip : i' < p.length := by omega
      by_cases hj0 : j = 0
      · subst hj0
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases hi1 : i' = 0
        · subst hi1
          rw [h0]
          exact iff_of_true hsu.symm (Or.inr rfl)
        · refine iff_of_false ?_ (by omega)
          intro hadj
          refine hother _ (List.getElem_mem hip) ?_ hadj.symm
          intro he
          exact hi1 (hnd.getElem_inj_iff.mp (he.trans h0.symm))
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hjp : j' < p.length := by omega
        simp only [List.getElem_cons_succ]
        rw [path_adj_iff hpl hip hjp]
        omega
  · rw [List.getLast?_cons_of_ne_nil (path_ne_nil hpl)]
    exact hlst

/-- If `p` is a path from `u` to `v`, and `t` is a vertex outside `p` adjacent to `v` and to no
other vertex of `p`, then `p ++ [t]` is a path from `u` to `t`. -/
theorem isPathFrom_concat (hp : IsPathFrom G p u v) (htv : G.Adj t v) (ht : t ∉ p)
    (hother : ∀ x ∈ p, x ≠ v → ¬ G.Adj t x) :
    IsPathFrom G (p ++ [t]) u t := by
  have hr : IsPathFrom G p.reverse v u := isPathFrom_reverse hp
  have hc : IsPathFrom G (t :: p.reverse) t u := by
    refine isPathFrom_cons hr htv (by simpa using ht) ?_
    intro x hx hxv
    exact hother x (by simpa using hx) hxv
  have hrr := isPathFrom_reverse hc
  simpa using hrr

/-- If `p` is a path from `u` to `v`, and `s` and `t` are distinct nonadjacent vertices outside `p`,
with `s` adjacent only to `u` on `p` and `t` adjacent only to `v` on `p`, then `s :: (p ++ [t])` is
a path from `s` to `t`. -/
theorem isPathFrom_cons_concat (hp : IsPathFrom G p u v)
    (hsu : G.Adj s u) (htv : G.Adj t v) (hst : ¬ G.Adj s t) (hne : s ≠ t)
    (hs : s ∉ p) (ht : t ∉ p)
    (hsother : ∀ x ∈ p, x ≠ u → ¬ G.Adj s x)
    (htother : ∀ x ∈ p, x ≠ v → ¬ G.Adj t x) :
    IsPathFrom G (s :: (p ++ [t])) s t := by
  have h1 : IsPathFrom G (p ++ [t]) u t := isPathFrom_concat hp htv ht htother
  refine isPathFrom_cons h1 hsu ?_ ?_
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hs h
    · exact hne (by simpa using h)
  · intro x hx hxu
    rcases List.mem_append.mp hx with h | h
    · exact hsother x h hxu
    · rw [List.mem_singleton] at h
      subst h
      exact hst

/-! ### Length and membership bookkeeping -/

/-- Adding a vertex at each end adds two to the number of vertices. -/
theorem length_cons_append_singleton (s t : V) (p : List V) :
    (s :: (p ++ [t])).length = p.length + 2 := by
  simp

/-- Adding a vertex at each end of `p` gives a list of length `p.length + 1`. -/
theorem pathLength_cons_append_singleton (s t : V) (p : List V) :
    pathLength (s :: (p ++ [t])) = p.length + 1 := by
  simp only [pathLength, length_cons_append_singleton]
  omega

/-- The vertices of `s :: (p ++ [t])` are `s`, `t` and the vertices of `p`. -/
theorem mem_cons_append_singleton {x : V} :
    x ∈ s :: (p ++ [t]) ↔ (x = s ∨ x ∈ p ∨ x = t) := by
  simp

end PaperLib.PerfectGraph
