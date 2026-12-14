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
import Mathlib.Tactic.TypeStar

/-!
# Arcs of a hole and the class `F₁₁`

Deleting at least one vertex of a hole removes the edge that closes the cycle, so a proper initial
part of a hole is an induced path. This file proves that fact and reads off the clauses of the class
`F₁₁` used later: such graphs are Berge and in `F₅`, every antihole has length four, and no vertex
has three consecutive neighbours on a hole of length at least six. These facts are used for double
diamonds and for catching triangles.

## Main results

* `hole_take_isPathList`: a proper initial part of a hole is a path
* `antihole_length_of_inF11`: antiholes in `F₁₁` have length four

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-! ### Arcs -/

/-- If `2 ≤ m` and `m + 1 ≤ c.length`, then the first `m` vertices of a hole `c` form a path. -/
theorem hole_take_isPathList {cyc : List V} (hc : IsHoleList G cyc)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : m + 1 ≤ cyc.length) : IsPathList G (cyc.take m) := by
  obtain ⟨hlen4, hnd, hadj⟩ := hc
  refine ⟨?_, List.Nodup.sublist (List.take_sublist m cyc) hnd, ?_⟩
  · intro h
    have h0 : (cyc.take m).length = 0 := by rw [h]; rfl
    rw [List.length_take] at h0
    omega
  · intro i j hi hj
    have hilt : i < min m cyc.length := by rw [← List.length_take]; exact hi
    have hjlt : j < min m cyc.length := by rw [← List.length_take]; exact hj
    have hi' : i < cyc.length := by omega
    have hj' : j < cyc.length := by omega
    rw [List.getElem_take, List.getElem_take, hadj i j hi' hj']
    have e1 : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- The named-ends form of `hole_take_isPathList`. -/
private theorem hole_take_isPathFrom {cyc : List V} (hc : IsHoleList G cyc)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : m + 1 ≤ cyc.length) :
    IsPathFrom G (cyc.take m) (cyc[0]'(by omega)) (cyc[m - 1]'(by omega)) := by
  refine ⟨hole_take_isPathList hc hm2 hm, ?_, ?_⟩
  · rw [List.head?_take, ite_eq_right (by omega), List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
  · rw [List.getLast?_take, ite_eq_right (by omega),
      List.getElem?_eq_getElem (by omega), Option.some_or]

/-! ### Prefixes of three -/

/-- Three vertices at positions `0, 1, 2` of a list form a prefix of it. -/
theorem prefix_three {l : List V} {x y z : V} (h : 3 ≤ l.length)
    (h0 : l[0]'(by omega) = x) (h1 : l[1]'(by omega) = y) (h2 : l[2]'(by omega) = z) :
    [x, y, z] <+: l := by
  subst h0
  subst h1
  subst h2
  match l, h with
  | (a :: b :: c :: t), _ => exact ⟨t, by simp⟩

/-! ### The `F` chain -/

/-- Every graph in `F₁₁` is in `F₅`. -/
theorem inF5_of_inF11 (hG : InF11 G) : InF5 G :=
  hG.inF10.inF9.inF8.inF7.inF6.inF5

private theorem inF3_of_inF11 (hG : InF11 G) : InF3 G :=
  (inF5_of_inF11 hG).inF4.inF3

/-- `F₁₁ ≤ F₁₀ ≤ ⋯ ≤ F₃`, and `F₃`'s first conjunct is `IsBerge`. -/
theorem berge_of_inF11 (hG : InF11 G) : IsBerge G := hG.isBerge

/-- In a graph in `F₁₁`, no vertex has three consecutive neighbours on a hole of length at least
six. -/
theorem noThreeConsecutive_of_inF11 (hG : InF11 G) :
    ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
      ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
          G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := hG.inF10.2.1

/-- In a graph in `F₁₁`, every antihole has length four. -/
theorem antihole_length_of_inF11 (hG : InF11 G) :
    ∀ c : List V, IsAntiholeList G c → holeLength c = 4 :=
  fun _ hc => hG.holeLength_eq_four hc

end PaperLib.PerfectGraph
