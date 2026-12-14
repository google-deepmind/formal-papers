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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Positions of the two triples

This file compares the two triples `x₀-z-x₁` and `c₁-c₂-c₃` of consecutive rim vertices, which start
at positions `k` and `k + d` with `2 ≤ d` and `d + 2 ≤ n`. Their middle vertices differ, at most one
end can be shared, and no other overlap occurs.

## Main results

* `middle_ne_of_two_triples`: the middles differ
* `not_both_ends_overlap`: the ends do not both coincide
* `outer_ne_of_two_triples`: no other overlap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V}

/-- The middle vertices `z` and `c₂` are distinct, because their positions `k + 1` and `k + d + 1`
lie in the same turn of the rim. -/
theorem middle_ne_of_two_triples (hC : IsHoleList G C) {x₀ z x₁ c₁ c₂ c₃ : V} {k d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d)) : z ≠ c₂ := by
  have hn : 0 < C.length := by have := hC.1; omega
  have hz : C[(k + 1) % C.length]? = some z := by
    simpa using prefix_pos hn hpre1 (s := 1) (by simp)
  have hc : C[(k + (d + 1)) % C.length]? = some c₂ := by
    simpa only [Nat.add_assoc] using
      (show C[(k + d + 1) % C.length]? = some c₂ from
        prefix_pos hn hpre2 (s := 1) (by simp))
  intro he
  have hm := pos_unique hC (hz.trans (congrArg some he)) hc
  have heq : 1 % C.length = (d + 1) % C.length := Nat.ModEq.add_left_cancel' k hm
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  omega

/-- On a rim with at least six vertices, `x₀ = c₃` and `x₁ = c₁` cannot both hold. -/
theorem not_both_ends_overlap (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {x₀ z x₁ c₁ c₂ c₃ : V} {k d : ℕ}
    (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d)) : ¬ (x₀ = c₃ ∧ x₁ = c₁) := by
  have hn : 0 < C.length := by omega
  have h0 : C[(k + 0) % C.length]? = some x₀ := by
    simpa using prefix_pos hn hpre1 (s := 0) (by simp)
  have h1 : C[(k + 2) % C.length]? = some x₁ := by
    simpa using prefix_pos hn hpre1 (s := 2) (by simp)
  have hc1 : C[(k + d) % C.length]? = some c₁ := by
    simpa using prefix_pos hn hpre2 (s := 0) (by simp)
  have hc3 : C[(k + (d + 2)) % C.length]? = some c₃ := by
    simpa only [Nat.add_assoc] using
      (show C[(k + d + 2) % C.length]? = some c₃ from
        prefix_pos hn hpre2 (s := 2) (by simp))
  rintro ⟨he0, he1⟩
  have hm1 := pos_unique hC (h1.trans (congrArg some he1)) hc1
  have hd : 2 % C.length = d % C.length := Nat.ModEq.add_left_cancel' k hm1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd
  have hm0 := pos_unique hC (h0.trans (congrArg some he0)) hc3
  have he : 0 % C.length = (d + 2) % C.length := Nat.ModEq.add_left_cancel' k hm0
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at he
  omega

/-- Different offsets in one turn give different vertices of a hole. -/
private theorem offset_ne (hC : IsHoleList G C) {k a b : ℕ} {v w : V}
    (hv : C[(k + a) % C.length]? = some v)
    (hw : C[(k + b) % C.length]? = some w)
    (hne : a % C.length ≠ b % C.length) : v ≠ w := by
  intro he
  exact hne (Nat.ModEq.add_left_cancel' k
    (pos_unique hC (hv.trans (congrArg some he)) hw))

/-- Apart from the two allowed end coincidences, the triples do not share a vertex: `x₀ ≠ c₁`, `x₀ ≠
c₂`, `x₁ ≠ c₂` and `x₁ ≠ c₃`. -/
theorem outer_ne_of_two_triples (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {x₀ z x₁ c₁ c₂ c₃ : V} {k d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d)) :
    x₀ ≠ c₁ ∧ x₀ ≠ c₂ ∧ x₁ ≠ c₂ ∧ x₁ ≠ c₃ := by
  have hn : 0 < C.length := by omega
  have h0 : C[(k + 0) % C.length]? = some x₀ := by
    simpa using prefix_pos hn hpre1 (s := 0) (by simp)
  have h1 : C[(k + 2) % C.length]? = some x₁ := by
    simpa using prefix_pos hn hpre1 (s := 2) (by simp)
  have hc1 : C[(k + d) % C.length]? = some c₁ := by
    simpa using prefix_pos hn hpre2 (s := 0) (by simp)
  have hc2 : C[(k + (d + 1)) % C.length]? = some c₂ := by
    simpa only [Nat.add_assoc] using
      (show C[(k + d + 1) % C.length]? = some c₂ from
        prefix_pos hn hpre2 (s := 1) (by simp))
  have hc3 : C[(k + (d + 2)) % C.length]? = some c₃ := by
    simpa only [Nat.add_assoc] using
      (show C[(k + d + 2) % C.length]? = some c₃ from
        prefix_pos hn hpre2 (s := 2) (by simp))
  refine ⟨offset_ne hC h0 hc1 ?_, offset_ne hC h0 hc2 ?_,
    offset_ne hC h1 hc2 ?_, offset_ne hC h1 hc3 ?_⟩
  · rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    rcases lt_or_eq_of_le hdn with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · rw [heq, Nat.mod_self]
      omega

end PaperLib.PerfectGraph
