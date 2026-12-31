/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import Mathlib.Tactic.TypeStar

/-!
# Complete edges of a hole with a common end

Let `C` be a hole of length at least six, and let `Y` be a nonempty anticonnected set disjoint from
`C`. The pair `(C, Y)` is a wheel when `C` has two disjoint `Y`-complete edges. Suppose now that any
two `Y`-complete edges of `C` have a common end. A hole has no triangle, so if there are at least
two such edges, then one vertex is an end of all of them. Since a vertex of a hole has two
neighbours on it, there are at most two such edges. Hence `(C, Y)` is a wheel as soon as `C` has
three `Y`-complete edges.

## Main results

* `IsHoleList.isWheel_or_exists_common_end`: a wheel, or a common end of all complete edges
* `IsHoleList.isWheel_cons`: a wheel when both edges of the hole at one vertex are complete, and
  so is some edge on the rest of the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Let `C` be a hole of length at least six, and let `Y` be a nonempty anticonnected set disjoint
from `C`. If at least two edges of `C` are `Y`-complete, then `(C, Y)` is a wheel, or some vertex
`z` is an end of all these edges. -/
theorem IsHoleList.isWheel_or_exists_common_end (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (hY : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hCY : ∀ v ∈ C, v ∉ Y)
    (h2 : 1 < (listCompleteEdges G Y C).ncard) :
    IsWheel G C Y ∨ ∃ z ∈ C, ∃ x₀ ∈ C, ∃ x₁ ∈ C, x₀ ≠ x₁ ∧ EdgeComplete G Y z x₀ ∧
      EdgeComplete G Y z x₁ ∧ ∀ u ∈ C, ∀ v ∈ C, EdgeComplete G Y u v → u = z ∨ v = z := by
  refine or_iff_not_imp_left.mpr fun hnw => ?_
  -- Any two complete edges have a common end, since the pair is not a wheel.
  have h : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, EdgeComplete G Y a b → EdgeComplete G Y c d →
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a ha b hb c hc d hd hab hcd
    by_contra! hne
    exact hnw ⟨hC, h6, hY, hYanti, hCY, a, b, c, d, ha, hb, hc, hd, hab, hcd, hne⟩
  obtain ⟨z, hz, x₀, h₀, x₁, h₁, h0, h1, hx⟩ : ∃ z ∈ C, ∃ x₀ ∈ C, ∃ x₁ ∈ C,
      EdgeComplete G Y z x₀ ∧ EdgeComplete G Y z x₁ ∧ x₀ ≠ x₁ := by
    obtain ⟨_, ⟨a, ha, b, hb, rfl, hab⟩, _, ⟨c, hc, d, hd, rfl, hcd⟩, hne⟩ :=
      (Set.one_lt_ncard finite_listCompleteEdges).mp h2
    rcases h a ha b hb c hc d hd hab hcd with rfl | rfl | rfl | rfl
    · exact ⟨a, ha, b, hb, d, hd, hab, hcd, fun h => hne (h ▸ rfl)⟩
    · exact ⟨a, ha, b, hb, c, hc, hab, hcd.symm, fun h => hne (h ▸ Sym2.eq_swap)⟩
    · exact ⟨b, hb, a, ha, d, hd, hab.symm, hcd, fun h => hne (h ▸ Sym2.eq_swap)⟩
    · exact ⟨b, hb, a, ha, c, hc, hab.symm, hcd.symm, fun h => hne (h ▸ rfl)⟩
  refine ⟨z, hz, x₀, h₀, x₁, h₁, hx, h0, h1, fun u hu v hv huv => ?_⟩
  by_contra! hno
  -- An edge that meets `zx₀` and `zx₁` but does not contain `z` is `x₀x₁`.
  have h3 : u = x₀ ∨ v = x₀ := by have := h u hu v hv z hz x₀ h₀ huv h0; tauto
  have h4 : u = x₁ ∨ v = x₁ := by have := h u hu v hv z hz x₁ h₁ huv h1; tauto
  have hadj : G.Adj x₀ x₁ := by
    rcases h3 with rfl | rfl
    exacts [h4.resolve_left hx ▸ huv.1, h4.resolve_right hx ▸ huv.1.symm]
  exact hC.no_triangle hz h₀ h₁ h0.1 hadj h1.1

/-- If `C` is a hole of length at least six, `Y` is a nonempty anticonnected set disjoint from `C`,
and at least three edges of `C` are `Y`-complete, then `(C, Y)` is a wheel. -/
private theorem isWheel_of_three_completeEdges (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (hY : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hCY : ∀ v ∈ C, v ∉ Y)
    (h3 : 3 ≤ (listCompleteEdges G Y C).ncard) : IsWheel G C Y := by
  refine (hC.isWheel_or_exists_common_end h6 hY hYanti hCY
    (Nat.lt_of_succ_le (Nat.le_of_succ_le h3))).resolve_right ?_
  rintro ⟨z, hz, x₀, h₀, x₁, h₁, hne, h0, h1, hall⟩
  -- The vertex `z` has only the two neighbours `x₀` and `x₁` on the hole.
  have key : ∀ y ∈ C, G.Adj z y → s(z, y) ∈ ({s(z, x₀), s(z, x₁)} : Set (Sym2 V)) := by
    intro y hy hzy
    rcases hC.eq_or_eq_of_adj hz h₀ h₁ hy h0.1 h1.1 hzy hne with rfl | rfl <;> simp
  have hsub : listCompleteEdges G Y C ⊆ {s(z, x₀), s(z, x₁)} := by
    rintro _ ⟨u, hu, v, hv, rfl, huv⟩
    rcases hall u hu v hv huv with rfl | rfl
    exacts [key v hv huv.1, Sym2.eq_swap (a := u) ▸ key u hu huv.1.symm]
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  omega

/-- Let `p` be a path from `a` to `b` such that `z-p` is a hole of length at least six, and let `Y`
be a nonempty anticonnected set disjoint from it. If the edges `za` and `zb` and some edge of `p`
are `Y`-complete, then `z-p` and `Y` form a wheel. -/
theorem IsHoleList.isWheel_cons {p : List V} {z a b : V} (hC : IsHoleList G (z :: p))
    (hlen : 6 ≤ (z :: p).length) (hY : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hCY : ∀ v ∈ z :: p, v ∉ Y) (hp : IsPathFrom G p a b) (hza : EdgeComplete G Y z a)
    (hzb : EdgeComplete G Y z b) (huv : ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G Y u v) :
    IsWheel G (z :: p) Y := by
  obtain ⟨u, hu, v, hv, huv⟩ := huv
  obtain ⟨hap, hbp⟩ := hp.ends_mem
  have hz : ∀ w ∈ p, z ≠ w := fun w hw he => (List.nodup_cons.mp hC.nodup).1 (he ▸ hw)
  have hzuv : z ∉ s(u, v) := fun h => (Sym2.mem_iff.mp h).elim (hz u hu) (hz v hv)
  have hab : a ≠ b := hp.ends_ne (by
    rw [List.length_cons] at hlen
    unfold pathLength
    omega)
  refine isWheel_of_three_completeEdges hC hlen hY hYanti hCY ?_
  have hsub : ({s(z, a), s(z, b), s(u, v)} : Set (Sym2 V)) ⊆ listCompleteEdges G Y (z :: p) := by
    rintro e (rfl | rfl | rfl)
    exacts [⟨z, List.mem_cons_self, a, List.mem_cons_of_mem _ hap, rfl, hza⟩,
      ⟨z, List.mem_cons_self, b, List.mem_cons_of_mem _ hbp, rfl, hzb⟩,
      ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, rfl, huv⟩]
  have hcard : ({s(z, a), s(z, b), s(u, v)} : Set (Sym2 V)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨s(z, a), s(z, b), s(u, v), fun h => hab (Sym2.congr_right.mp h),
      fun h => hzuv (h ▸ Sym2.mem_mk_left z a), fun h => hzuv (h ▸ Sym2.mem_mk_left z b), rfl⟩
  exact hcard.symm.trans_le (Set.ncard_le_ncard hsub finite_listCompleteEdges)

end PaperLib.PerfectGraph
