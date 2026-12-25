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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import Mathlib.Tactic.TypeStar

/-!
# Initial parts of a path

Let `P` and `L` be paths with the same first vertex. This file gives a condition under which `L`
runs along `P` first. The vertices of `P` other than the last one must have no neighbours on `L`
outside `P`.

## Main results

* `IsPathFrom.isPrefix_of_adj_mem`: a path that has to run along another path first
* `IsPathFrom.eq_of_isPrefix_of_mem`: an initial part that contains the last vertex is everything

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {P L : List V} {u v w : V}

/-- An initial part of a path that contains the last vertex is the whole path. -/
theorem IsPathFrom.eq_of_isPrefix_of_mem (hP : IsPathFrom G P u v) (hL : L <+: P) (hv : v ∈ L) :
    L = P := by
  obtain ⟨N, rfl⟩ := hL
  obtain ⟨L, x, rfl⟩ := (List.eq_nil_or_concat' L).resolve_left (List.ne_nil_of_mem hv)
  rcases eq_or_ne N [] with rfl | hN
  · rw [List.append_nil]
  · exact (IsPathFrom.last_notMem (by simpa using hP) hN hv).elim

/-- Let `P` be a path from `u` to `v`, and let `L` be a path from `u` to `w`. Suppose `w` is not on
`P`, except possibly as its last vertex. Suppose every vertex of `L` that is adjacent to a vertex of
`P` other than `v` is on `P`. Then `P` is an initial part of `L`. -/
theorem IsPathFrom.isPrefix_of_adj_mem (hP : IsPathFrom G P u v) (hL : IsPathFrom G L u w)
    (hw : w ∈ P → w = v) (h : ∀ x ∈ L, ∀ y ∈ P, y ≠ v → G.Adj y x → x ∈ P) : P <+: L := by
  induction P generalizing u L with
  | nil => exact List.nil_prefix
  | cons a P ih =>
    obtain rfl : a = u := by simpa using hP.head?_eq
    obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.mp hL.head?_eq
    rcases eq_or_ne P [] with rfl | hne
    · simp
    obtain ⟨b, hbP, haP, hab⟩ := hP.exists_of_cons hne
    have hav : a ≠ v := (ne_of_mem_of_not_mem hbP.ends_mem.2 haP).symm
    obtain ⟨c, hcL, haL, hac⟩ := hL.exists_of_cons (by
      rintro rfl
      obtain rfl : a = w := by simpa using hL.getLast?_eq
      exact hav (hw List.mem_cons_self))
    -- A vertex of `L` other than `a` that is adjacent to a vertex of `P` other than `v` is on `P`.
    have key : ∀ x ∈ L, ∀ y ∈ a :: P, y ≠ v → G.Adj y x → x ∈ P := fun x hx y hy hyv hyx =>
      (List.mem_cons.mp (h x (List.mem_cons_of_mem a hx) y hy hyv hyx)).resolve_left
        (ne_of_mem_of_not_mem hx haL)
    have hc := hcL.ends_mem.1
    have hadj : G.Adj a c := (hac c hc).mpr rfl
    obtain rfl : c = b := (hab c (key c hc a List.mem_cons_self hav hadj)).mp hadj
    exact List.cons_prefix_cons.mpr ⟨rfl, ih hbP hcL (fun hw' => hw (List.mem_cons_of_mem a hw'))
      fun x hx y hy => key x hx y (List.mem_cons_of_mem a hy)⟩

end PaperLib.PerfectGraph
