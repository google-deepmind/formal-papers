/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Segment
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An isolated complete edge on a hole

In the last part of the no-wheel argument, a new hole has a `Y`-complete edge whose two neighbouring
vertices on the hole are not `Y`-complete. Since this hole is not the rim of an odd wheel, the ends
of this edge are its only `Y`-complete vertices.

## Main results

* `isSegment_of_isolated_complete_edge`: the edge is a segment
* `only_complete_of_isolated_edge`: the only complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `p-z-S` be a hole of length at least six, where `S` runs from `y` to `s`. If `p` and `z` are
`Y`-complete and `y` and `s` are not, then the edge `pz` is a segment of the hole. -/
theorem isSegment_of_isolated_complete_edge {G : SimpleGraph V} {Y : Set V} {S : List V} {p z y
    s : V}
    (hD : IsHoleList G (p :: z :: S)) (hD6 : 6 ≤ (p :: z :: S).length)
    (hS : IsPathFrom G S y s)
    (hpY : VertexComplete G p Y) (hzY : VertexComplete G z Y)
    (hyY : ¬ VertexComplete G y Y) (hsY : ¬ VertexComplete G s Y) :
    IsSegment G (p :: z :: S) Y [p,z] := by
  let D := p :: z :: S
  have hn : 0 < D.length := by simp [D]
  have hnext : D[2 % D.length]? = some y := by
    rw [Nat.mod_eq_of_lt (by dsimp only [D]; omega)]
    simp only [D, List.getElem?_cons_succ]
    simpa only [List.head?_eq_getElem?] using hS.2.1
  have hlast : D[D.length - 1]? = some s := by
    rw [← List.getLast?_eq_getElem?]
    have hDapp : D = [p, z] ++ S := rfl
    rw [hDapp, List.getLast?_append_of_ne_nil _ hS.1.1]
    exact hS.2.2
  have hseg := isSegment_of_run hD (k := 0) (L := 2) (by omega) (by omega)
    (by
      intro t ht
      interval_cases t
      · refine ⟨p, ?_, hpY⟩
        simp
      · refine ⟨z, ?_, hzY⟩
        simp)
    (by
      rintro ⟨a, ha, haY⟩
      rw [Nat.zero_add] at ha
      exact hyY (Option.some.inj (hnext.symm.trans ha) ▸ haY))
    (by
      rintro ⟨a, ha, haY⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at ha
      exact hsY (Option.some.inj (hlast.symm.trans ha) ▸ haY))
  simpa using hseg

/-- Let `G` be Berge and `Y` nonempty and anticonnected. Let `D` be a hole of length at least six
off `Y` that is not the rim of an odd wheel with hub `Y`. Let `pz` be a `Y`-complete edge of `D`
that is a segment, such that neither `p` nor `z` has another `Y`-complete neighbour on `D`. Then `p`
and `z` are the only `Y`-complete vertices of `D`. Otherwise `D` would have an even number of
`Y`-complete edges by the parity result, and a second one disjoint from `pz` would make `D` an odd
wheel. -/
theorem only_complete_of_isolated_edge [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {D : List V}
    {Y : Set V}
    (hD : IsHoleList G D) (hD6 : 6 ≤ D.length) (hYne : Y.Nonempty)
    (hY : AnticonnectedSet G Y) (hDY : ∀ w ∈ D, w ∉ Y)
    (hno : ¬ IsOddWheel G D Y) {p z : V} (hpD : p ∈ D) (hzD : z ∈ D)
    (he : EdgeComplete G Y p z) (hseg : IsSegment G D Y [p, z])
    (hpNbr : ∀ w ∈ D, G.Adj p w → VertexComplete G w Y → w = z)
    (hzNbr : ∀ w ∈ D, G.Adj z w → VertexComplete G w Y → w = p) :
    ∀ w ∈ D, VertexComplete G w Y → w = p ∨ w = z := by
  classical
  have := Fintype.ofFinite V
  have hnw : ¬ IsWheel G D Y := fun hw =>
    hno ⟨hw, [p, z], hseg,
      by simp only [pathLength.eq_1, List.length_cons, List.length_nil]; decide⟩
  let E : Set (Sym2 V) := {e | ∃ a ∈ D, ∃ b ∈ D, e = s(a,b) ∧ EdgeComplete G Y a b}
  have heE : s(p,z) ∈ E := ⟨p, hpD, z, hzD, rfl, he⟩
  rcases (completeEdge_parity G hG Y hY D hDY).2 hD with
      heven | ⟨a, b, hpair, hab, _⟩
  · have hother : ∃ e ∈ E, e ≠ s(p,z) := by
      by_contra hh
      push Not at hh
      have hE : E = {s(p,z)} := Set.Subset.antisymm
        (fun e he => hh e he) (by rintro e rfl; exact heE)
      dsimp only [E] at hE
      rw [hE, Set.ncard_singleton] at heven
      norm_num at heven
    obtain ⟨e, ⟨a, ha, b, hb, heab, hab⟩, hne⟩ := hother
    have hap : a ≠ p := by
      intro hh
      have hbz := hpNbr b hb (hh ▸ hab.1) hab.2.2
      exact hne (by rw [heab, hh, hbz])
    have haz : a ≠ z := by
      intro hh
      have hbp := hzNbr b hb (hh ▸ hab.1) hab.2.2
      exact hne (by rw [heab, hh, hbp, Sym2.eq_swap])
    have hbp : b ≠ p := by
      intro hh
      have haz := hpNbr a ha (hh ▸ hab.1.symm) hab.2.1
      exact hne (by rw [heab, hh, haz, Sym2.eq_swap])
    have hbz : b ≠ z := by
      intro hh
      have hap := hzNbr a ha (hh ▸ hab.1.symm) hab.2.1
      exact hne (by rw [heab, hh, hap])
    exact (hnw ⟨hD, hD6, hYne, hY, hDY, p, z, a, b, hpD, hzD, ha, hb,
      he, hab, hap.symm, hbp.symm, haz.symm, hbz.symm⟩).elim
  · have hpab : p = a ∨ p = b := by
      have hmem : p ∈ ({a, b} : Set V) := by rw [← hpair]; exact ⟨hpD, he.2.1⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hzab : z = a ∨ z = b := by
      have hmem : z ∈ ({a, b} : Set V) := by rw [← hpair]; exact ⟨hzD, he.2.2⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    intro w hw hwY
    have hwab : w = a ∨ w = b := by
      have hmem : w ∈ ({a, b} : Set V) := by rw [← hpair]; exact ⟨hw, hwY⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hpz := he.1.ne
    grind

end PaperLib.PerfectGraph
