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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Adding a vertex at the end of a path

If `p` is a path from `u` to `v` and `s` is a new vertex adjacent to `u` and to no other vertex of
`p`, then `s` followed by `p` is a path. This file proves this, the same at the other end, and the
version with a new vertex at each end. It also states the first two for antipaths.

## Main results

* `IsPathFrom.cons`: a vertex at the front
* `IsPathFrom.exists_of_cons`, `IsPathFrom.exists_of_concat`: removing the first or the last vertex
* `IsPathFrom.cons_concat`: a vertex at each end
* `IsAntipathFrom.cons`, `IsAntipathFrom.concat`: a vertex at one end of an antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V} {u v s t : V}

/-- If `p` is a path from `u` to `v`, and `s` is a vertex outside `p` adjacent to `u` and to no
other vertex of `p`, then `s :: p` is a path from `s` to `v`. -/
theorem IsPathFrom.cons (hp : IsPathFrom G p u v) (hsu : G.Adj s u) (hs : s ∉ p)
    (hother : ∀ x ∈ p, x ≠ u → ¬ G.Adj s x) :
    IsPathFrom G (s :: p) s v := by
  refine IsPathFrom.append (R := [s]) ⟨isPathList_singleton G s, rfl, rfl⟩ hp (by simpa using hs) ?_
  simp only [List.mem_singleton, forall_eq]
  exact fun y hy => ⟨fun h => ⟨rfl, by_contra fun hne => hother y hy hne h⟩, fun h => h.2 ▸ hsu⟩

/-- If `S` is an induced path from `x` to `b`, `v` is off `S`, and the only vertex of `S` adjacent
to `v` is `x`, then `v :: S` is an induced path from `v` to `b`. -/
theorem IsPathFrom.cons_of_seesOnly {x b : V} {S : List V} (hS : IsPathFrom G S x b)
    (hv : SeesOnly G S x v) : IsPathFrom G (v :: S) v b :=
  hS.cons ((hv.adj_iff x hS.ends_mem.1).mpr rfl) hv.notMem
    fun y hy hne h => hne ((hv.adj_iff y hy).mp h)

/-- Removing the first vertex `u` of a path gives a path. Its first vertex is the only neighbour of
`u` on it. -/
theorem IsPathFrom.exists_of_cons (h : IsPathFrom G (u :: p) u v) (hne : p ≠ []) :
    ∃ w, IsPathFrom G p w v ∧ SeesOnly G p w u := by
  obtain ⟨w, q, rfl⟩ := List.exists_cons_of_ne_nil hne
  have huw : G.Adj u w := h.isPathList.adj_succ (i := 0) (by simp)
  refine ⟨w, ⟨h.isPathList.tail (by simp), rfl, by simpa using h.getLast?_eq⟩,
    (List.nodup_cons.mp h.nodup).1, fun y hy => ⟨fun huy => ?_, ?_⟩⟩
  · exact h.eq_of_adj_head (List.mem_cons_of_mem _ hy) huy (by simp) huw
  · rintro rfl
    exact huw

/-- If `p` is a path from `u` to `v`, and `t` is a vertex outside `p` adjacent to `v` and to no
other vertex of `p`, then `p ++ [t]` is a path from `u` to `t`. -/
theorem IsPathFrom.concat (hp : IsPathFrom G p u v) (htv : G.Adj t v) (ht : t ∉ p)
    (hother : ∀ x ∈ p, x ≠ v → ¬ G.Adj t x) :
    IsPathFrom G (p ++ [t]) u t := by
  have hr : IsPathFrom G p.reverse v u := hp.reverse
  have hc : IsPathFrom G (t :: p.reverse) t u := by
    refine hr.cons htv (by simpa using ht) ?_
    intro x hx hxv
    exact hother x (by simpa using hx) hxv
  have hrr := hc.reverse
  simpa using hrr

/-- Removing the last vertex `v` of a path gives a path. Its last vertex is the only neighbour of
`v` on it. -/
theorem IsPathFrom.exists_of_concat (h : IsPathFrom G (p ++ [v]) u v) (hne : p ≠ []) :
    ∃ w, IsPathFrom G p u w ∧ SeesOnly G p w v := by
  have h' : IsPathFrom G (v :: p.reverse) v u := by simpa using h.reverse
  obtain ⟨w, hp, hv, hadj⟩ := h'.exists_of_cons (by simpa using hne)
  exact ⟨w, by simpa using hp.reverse, by simpa using hv,
    fun y hy => hadj y (List.mem_reverse.mpr hy)⟩

/-- If `p` is an antipath from `u` to `v`, and `u` is the only vertex of `p` that the vertex
`s ≠ u` misses, then `s :: p` is an antipath from `s` to `v`. -/
theorem IsAntipathFrom.cons (hp : IsAntipathFrom G p u v) (hsu : s ≠ u)
    (hs : ∀ x ∈ p, (¬ G.Adj s x ↔ x = u)) : IsAntipathFrom G (s :: p) s v :=
  hp.cons_of_seesOnly ⟨fun h => hsu ((hs s h).mp G.irrefl), fun x hx => by
    rw [SimpleGraph.compl_adj, hs x hx]
    exact and_iff_right_of_imp fun h => h ▸ hsu⟩

/-- If `p` is an antipath from `u` to `v`, and `v` is the only vertex of `p` that the vertex
`t ≠ v` misses, then `p ++ [t]` is an antipath from `u` to `t`. -/
theorem IsAntipathFrom.concat (hp : IsAntipathFrom G p u v) (htv : t ≠ v)
    (ht : ∀ x ∈ p, (¬ G.Adj t x ↔ x = v)) : IsAntipathFrom G (p ++ [t]) u t := by
  have h := IsPathFrom.reverse (hp.reverse.cons htv
    fun x hx => ht x (List.mem_reverse.mp hx))
  rwa [List.reverse_cons, List.reverse_reverse] at h

/-- If the only neighbour of a vertex `s` of a path on the path is the first vertex, then the path
has length one, and `s` is its other vertex. -/
theorem IsPathFrom.pathLength_eq_one_of_adj_iff (hp : IsPathFrom G p u v) (hs : s ∈ p)
    (hsp : ∀ x ∈ p, (G.Adj s x ↔ x = u)) : pathLength p = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have h0 := (hsp u hp.ends_mem.1).mpr rfl
  obtain rfl := (hp.adj_first_iff hi).mp h0.symm
  by_contra h
  rw [pathLength] at h
  have h2 := (hsp _ (List.getElem_mem (show 2 < p.length by omega))).mp
    (hp.isPathList.adj_succ _)
  exact absurd ((hp.getElem_eq_first_iff _).mp h2) (by decide)

/-- If `p` is a path from `u` to `v`, and `s` and `t` are distinct nonadjacent vertices, with `s`
adjacent only to `u` on `p` and `t` adjacent only to `v` on `p`, then `s :: (p ++ [t])` is a path
from `s` to `t`. Here `s` is not on `p`, since otherwise `s = v` would be adjacent to `t`. -/
theorem IsPathFrom.cons_concat (hp : IsPathFrom G p u v)
    (hsu : G.Adj s u) (htv : G.Adj t v) (hst : ¬ G.Adj s t) (hne : s ≠ t)
    (hsother : ∀ x ∈ p, x ≠ u → ¬ G.Adj s x)
    (htother : ∀ x ∈ p, x ≠ v → ¬ G.Adj t x) :
    IsPathFrom G (s :: (p ++ [t])) s t := by
  have key {p : List V} {u v s t : V} (hp : IsPathFrom G p u v) (hsu : G.Adj s u)
      (htv : G.Adj t v) (hst : ¬ G.Adj s t) (hsother : ∀ x ∈ p, x ≠ u → ¬ G.Adj s x) : s ∉ p := by
    intro hs
    have hlen := hp.pathLength_eq_one_of_adj_iff hs fun x hx =>
      ⟨fun h => by_contra fun hne => hsother x hx hne h, fun h => h ▸ hsu⟩
    rcases hp.eq_or_eq_of_pathLength_one hlen s hs with rfl | rfl
    exacts [G.irrefl hsu, hst htv.symm]
  have hs := key hp hsu htv hst hsother
  have ht := key hp.reverse htv hsu (fun h => hst h.symm) fun x hx =>
    htother x (List.mem_reverse.mp hx)
  replace ht : t ∉ p := fun h => ht (List.mem_reverse.mpr h)
  have h1 : IsPathFrom G (p ++ [t]) u t := hp.concat htv ht htother
  refine h1.cons hsu ?_ ?_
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

/-- Adding a vertex to the end of a path makes it longer by one. -/
theorem IsPathList.pathLength_concat (hp : IsPathList G p) (t : V) :
    pathLength (p ++ [t]) = pathLength p + 1 := by
  rw [pathLength, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact hp.length_eq_pathLength_add_one

/-- Adding a vertex at each end of `p` gives a list of length `p.length + 1`. -/
theorem pathLength_cons_append_singleton (s t : V) (p : List V) :
    pathLength (s :: (p ++ [t])) = p.length + 1 := by
  simp [pathLength]

/-- Adding one vertex at each end of a nonempty path adds two to its length. -/
theorem pathLength_cons_append_singleton_of_ne_nil (s t : V) {p : List V} (hp : p ≠ []) :
    pathLength (s :: (p ++ [t])) = pathLength p + 2 := by
  have := List.length_pos_iff.mpr hp
  rw [pathLength_cons_append_singleton, pathLength]
  omega

/-- Adding one vertex at each end of a list of odd length keeps the length odd. -/
theorem odd_pathLength_cons_append_singleton (s t : V) {p : List V} (hp : Odd (pathLength p)) :
    Odd (pathLength (s :: (p ++ [t]))) := by
  rw [pathLength_cons_append_singleton_of_ne_nil s t (by rintro rfl; simp [pathLength] at hp)]
  exact hp.add_even (by decide)

/-- The vertices of `s :: (p ++ [t])` are `s`, `t` and the vertices of `p`. -/
theorem mem_cons_append_singleton {x : V} :
    x ∈ s :: (p ++ [t]) ↔ (x = s ∨ x ∈ p ∨ x = t) := by
  simp

end PaperLib.PerfectGraph
