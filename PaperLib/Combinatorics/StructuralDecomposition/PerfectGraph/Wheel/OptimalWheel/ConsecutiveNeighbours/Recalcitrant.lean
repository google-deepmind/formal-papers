/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.ConsecutiveNeighbours.NoThreeConsecutive
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs and three consecutive neighbours

A recalcitrant graph has no balanced skew partition and belongs to the class `F₉`. So no vertex has
three consecutive neighbours on a hole of length at least six, and the graph belongs to the class
`F₁₀`.

## Main results

* `inF10_of_recalcitrant`: every recalcitrant graph is in `F₁₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every recalcitrant graph belongs to the class `F₁₀`. This is the last sentence of statement 23.4
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem inF10_of_recalcitrant [Finite V] (G : SimpleGraph V) (hG : Recalcitrant G) :
    InF10 G := by
  classical
  have := Fintype.ofFinite V
  have hole_no3 : ∀ (H : SimpleGraph V) (C : List V), IsHoleList H C →
      6 ≤ holeLength C → ∀ v : V, v ∈ C →
      ¬ ∃ x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
        H.Adj v x ∧ H.Adj v y ∧ H.Adj v z := by
    rintro H C hC h6 v hv ⟨x, y, z, ⟨k, t, ht⟩, hvx, hvy, -⟩
    have hrot : (x :: y :: z :: t) = C.rotate k := ht
    have hD : IsHoleList H (x :: y :: z :: t) := by
      rw [hrot]; exact isHoleList_rotate hC k
    have hlen : (x :: y :: z :: t).length = C.length := by
      rw [hrot, List.length_rotate]
    have h6C : 6 ≤ C.length := h6
    have hn6 : 6 ≤ (x :: y :: z :: t).length := by omega
    have hvD : v ∈ (x :: y :: z :: t) := by
      rw [hrot]; exact List.mem_rotate.mpr hv
    obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvD
    have h0 : 0 < (x :: y :: z :: t).length := by omega
    have h1 : 1 < (x :: y :: z :: t).length := by omega
    have hx0 : (x :: y :: z :: t)[0]'h0 = x := rfl
    have hy1 : (x :: y :: z :: t)[1]'h1 = y := rfl
    have hax : H.Adj ((x :: y :: z :: t)[i]'hi) ((x :: y :: z :: t)[0]'h0) := by
      rw [hvi, hx0]; exact hvx
    have hay : H.Adj ((x :: y :: z :: t)[i]'hi) ((x :: y :: z :: t)[1]'h1) := by
      rw [hvi, hy1]; exact hvy
    have hix := (hole_adj_iff hD hi h0).mp hax
    have hiy := (hole_adj_iff hD hi h1).mp hay
    have e2 : (0 + 1) % (x :: y :: z :: t).length = 1 := Nat.mod_eq_of_lt (by omega)
    have e3 : (1 + 1) % (x :: y :: z :: t).length = 2 := Nat.mod_eq_of_lt (by omega)
    by_cases hc : i + 1 = (x :: y :: z :: t).length
    · have e1 : (i + 1) % (x :: y :: z :: t).length = 0 := by rw [hc, Nat.mod_self]
      rw [e1, e2] at hix
      rw [e1, e3] at hiy
      omega
    · have e1 : (i + 1) % (x :: y :: z :: t).length = i + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [e1, e2] at hix
      rw [e1, e3] at hiy
      omega
  have hF9 : InF9 G :=
    inF9_of_recalcitrant G hG
  have hF9c : InF9 Gᶜ :=
    inF9_compl.mpr hF9
  obtain ⟨-, -, -, -, hbsp⟩ := hG
  have hbspc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h =>
    hbsp (admitsBalancedSkewPartition_compl.mp h)
  have hno3G := not_exists_three_consecutive_neighbours G hF9 hbsp
  have hno3Gc := not_exists_three_consecutive_neighbours Gᶜ hF9c hbspc
  refine ⟨hF9, ?_, ?_⟩
  · intro C hC h6
    rintro ⟨v, x, y, z, hpre, hvx, hvy, hvz⟩
    by_cases hv : v ∈ C
    · exact hole_no3 G C hC h6 v hv ⟨x, y, z, hpre, hvx, hvy, hvz⟩
    · exact hno3G C hC h6 ⟨v, hv, x, y, z, hpre, hvx, hvy, hvz⟩
  · intro C hC h6
    rintro ⟨v, x, y, z, hpre, hvx, hvy, hvz⟩
    by_cases hv : v ∈ C
    · exact hole_no3 Gᶜ C hC h6 v hv ⟨x, y, z, hpre, hvx, hvy, hvz⟩
    · exact hno3Gc C hC h6 ⟨v, hv, x, y, z, hpre, hvx, hvy, hvz⟩

end PaperLib.PerfectGraph
