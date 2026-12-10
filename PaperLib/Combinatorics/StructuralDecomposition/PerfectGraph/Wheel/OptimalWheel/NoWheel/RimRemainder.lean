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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesMiddle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The rim without three consecutive vertices

Let `A₀` be the rim without three consecutive vertices `x₀, z, x₁`. Then `A₀` is the vertex set of
an arc, so it is connected. On a hole of length at least six, no rim vertex other than `z` is
adjacent to both `x₀` and `x₁`.

## Main results

* `not_adj_both_of_ne_middle`: only `z` sees both
* `connectedSet_rim_remainder`: `A₀` is connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- On a hole of length at least six with consecutive vertices `x₀, z, x₁`, no rim vertex other than
`z` is adjacent to both `x₀` and `x₁`. -/
theorem not_adj_both_of_ne_middle {C : List V} (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {k : ℕ} {x₀ z x₁ : V} (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (v : V) (hv : v ∈ C) (hvz : v ≠ z) :
    ¬ (G.Adj v x₀ ∧ G.Adj v x₁) := by
  rintro ⟨ha0, ha1⟩
  have hD : IsHoleList G (C.rotate k) := isHoleList_rotate hC k
  have hlen : (C.rotate k).length = C.length := by simp
  have hvD : v ∈ C.rotate k := List.mem_rotate.mpr hv
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hvD
  have e0 : (C.rotate k)[0]'(by omega) = x₀ :=
    (hpre1.getElem (show 0 < ([x₀, z, x₁] : List V).length by simp)).symm
  have e1 : (C.rotate k)[1]'(by omega) = z :=
    (hpre1.getElem (show 1 < ([x₀, z, x₁] : List V).length by simp)).symm
  have e2 : (C.rotate k)[2]'(by omega) = x₁ :=
    (hpre1.getElem (show 2 < ([x₀, z, x₁] : List V).length by simp)).symm
  have hi1 : i ≠ 1 := by
    intro he
    exact hvz (hiv.symm.trans ((hD.2.1.getElem_inj_iff.mpr he).trans e1))
  have h0 := hole_adj_index hD hi (show 0 < (C.rotate k).length by omega)
    (by rw [hiv, e0]; exact ha0)
  have h1 := hole_adj_index hD hi (show 2 < (C.rotate k).length by omega)
    (by rw [hiv, e2]; exact ha1)
  omega

/-- On a hole of length at least six with consecutive vertices `x₀, z, x₁`, the set of the other rim
vertices is connected, since it is the vertex set of an arc. -/
theorem connectedSet_rim_remainder [Finite V] {C : List V} (hC : IsHoleList G C) (hn6 : 6 ≤
    C.length)
    {k : ℕ} {x₀ z x₁ : V} (hpre1 : [x₀, z, x₁] <+: C.rotate k) :
    ConnectedSet G ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
  classical
  have := Fintype.ofFinite V
  have hn : 0 < C.length := by omega
  have p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ hn) = x₀ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 0) (j := k + 0) (by simp) rfl).symm
  have p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z :=
    (getElem_of_prefix_rotate hn hpre1 (i := 1) (j := k + 1) (by simp) rfl).symm
  have p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 2) (j := k + 2) (by simp) rfl).symm
  have harc : IsPathList G ((C.rotate (k + 3)).take (C.length - 3)) :=
    isPathList_rotate_take hC (by omega) (by omega)
  have hset : {v : V | v ∈ (C.rotate (k + 3)).take (C.length - 3)}
      = {v : V | v ∈ C} \ ({z, x₀, x₁} : Set V) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    constructor
    · intro hv
      obtain ⟨t, ht, rfl⟩ := (mem_rotate_take hn (by omega)).mp hv
      have hkey : k + 3 + t = k + (3 + t) := by omega
      rw [hkey]
      refine ⟨List.getElem_mem _, ?_, ?_, ?_⟩
      · rw [← p1]
        exact fun h => cyclic_getElem_ne hC.2.1 hn k (3 + t) 1
          (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)];
              split_ifs <;> omega) h
      · rw [← p0]
        exact fun h => cyclic_getElem_ne hC.2.1 hn k (3 + t) 0
          (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)];
              split_ifs <;> omega) h
      · rw [← p2]
        exact fun h => cyclic_getElem_ne hC.2.1 hn k (3 + t) 2
          (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)];
              split_ifs <;> omega) h
    · rintro ⟨hvC, hvz, hv0, hv1⟩
      obtain ⟨m, hm, hmv⟩ := List.getElem_of_mem hvC
      obtain ⟨t, ht, hkt⟩ := exists_offset_mod_eq (C := C) hn k m
      have hvpos : C[(k + t) % C.length]'(Nat.mod_lt _ hn) = v := by
        have hidx : (k + t) % C.length = m := hkt.trans (Nat.mod_eq_of_lt hm)
        exact (hC.2.1.getElem_inj_iff.mpr hidx).trans hmv
      have ht0 : t ≠ 0 := by rintro rfl; exact hv0 (hvpos.symm.trans p0)
      have ht1 : t ≠ 1 := by rintro rfl; exact hvz (hvpos.symm.trans p1)
      have ht2 : t ≠ 2 := by rintro rfl; exact hv1 (hvpos.symm.trans p2)
      refine (mem_rotate_take hn (by omega)).mpr ⟨t - 3, by omega, ?_⟩
      exact hvpos.symm.trans (hC.2.1.getElem_inj_iff.mpr
        (congrArg (fun a => a % C.length) (show k + t = k + 3 + (t - 3) by omega)))
  rw [← hset]
  exact connectedSet_setOf_mem_of_isPathList harc

end PaperLib.PerfectGraph
