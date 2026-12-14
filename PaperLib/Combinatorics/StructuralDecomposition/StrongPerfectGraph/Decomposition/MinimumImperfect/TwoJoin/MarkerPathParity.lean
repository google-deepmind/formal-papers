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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleCycleGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ShortestPathBetweenSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Marker paths of a 2-join have the same parity

Let `(X₁, X₂)` be a 2-join with `A₁, B₁ ⊆ X₁` and `A₂, B₂ ⊆ X₂`, where `A₁` is complete to `A₂`,
`B₁` is complete to `B₂`, and there are no other edges between the sides. Let `Qᵢ` be a shortest
path inside `Xᵢ` from `Aᵢ` to `Bᵢ`. This file shows that if `G` restricted to `X₁` and `Q₂` is
perfect, then `Q₁` and `Q₂` have lengths of the same parity. Otherwise the two paths close into an
odd hole.

## Main results

* `pathLength_mod_two_eq_of_twoJoin`: the parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `X₁, X₂` be disjoint, with the edges between them exactly those from `A₁` to `A₂` and from
`B₁` to `B₂`. For `i = 1, 2` let `Qᵢ` be a path inside `Xᵢ` from `Aᵢ` to `Bᵢ` of minimum length
among such paths. If `F` restricted to `X₁` and the vertices of `Q₂` is perfect, then the lengths of
`Q₁` and `Q₂` have the same parity. -/
theorem pathLength_mod_two_eq_of_twoJoin
    {V : Type*}
    (F : SimpleGraph V)
    (X₁ X₂ A₁ B₁ A₂ B₂ : Set V)
    (hsides : Disjoint X₁ X₂)
    (hAB₁ : Disjoint A₁ B₁) (hAB₂ : Disjoint A₂ B₂)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂,
      F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ : V)
    (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂)
    (hQ₁ : IsPathFrom F Q₁ a₁ b₁)
    (hQ₂ : IsPathFrom F Q₂ a₂ b₂)
    (hQ₁X₁ : ∀ v ∈ Q₁, v ∈ X₁)
    (hQ₂X₂ : ∀ v ∈ Q₂, v ∈ X₂)
    (hmin₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₁) →
        pathLength Q₁ ≤ pathLength p)
    (hmin₂ : ∀ a ∈ A₂, ∀ b ∈ B₂, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₂) →
        pathLength Q₂ ≤ pathLength p)
    (hblock₁ : (F.induce (X₁ ∪ {v : V | v ∈ Q₂})).IsPerfect) :
    pathLength Q₁ % 2 = pathLength Q₂ % 2 := by
  classical
  obtain ⟨-, hlen₁, -, hAmem₁, hBmem₁⟩ :=
    shortest_path_meets_ends_only F X₁ A₁ B₁ a₁ b₁ Q₁
      hAB₁ ha₁ hb₁ hQ₁ hQ₁X₁ hmin₁
  obtain ⟨-, hlen₂, -, hAmem₂, hBmem₂⟩ :=
    shortest_path_meets_ends_only F X₂ A₂ B₂ a₂ b₂ Q₂
      hAB₂ ha₂ hb₂ hQ₂ hQ₂X₂ hmin₂
  by_contra hpar
  -- the two path vertex sets are disjoint
  have hdisjPQ : ∀ x ∈ Q₁, x ∉ Q₂ := by
    intro x hx hx2
    exact Set.disjoint_left.mp hsides (hQ₁X₁ x hx) (hQ₂X₂ x hx2)
  have hdisj : ∀ x ∈ Q₁, x ∉ Q₂.reverse := by
    intro x hx
    rw [List.mem_reverse]
    exact hdisjPQ x hx
  have hcross' : ∀ x ∈ Q₁, ∀ y ∈ Q₂.reverse,
      (F.Adj x y ↔ (x = b₁ ∧ y = b₂) ∨ (x = a₁ ∧ y = a₂)) := by
    intro x hx y hy
    rw [List.mem_reverse] at hy
    have h := hcross x (hQ₁X₁ x hx) y (hQ₂X₂ y hy)
    rw [hAmem₁ x hx, hAmem₂ y hy, hBmem₁ x hx, hBmem₂ y hy] at h
    rw [h]
    tauto
  have hQ₂rev : IsPathFrom F Q₂.reverse b₂ a₂ := isPathFrom_reverse hQ₂
  have hlQ₁ : Q₁.length = pathLength Q₁ + 1 :=
    length_eq_pathLength_add_one hQ₁.1
  have hlQ₂ : Q₂.length = pathLength Q₂ + 1 :=
    length_eq_pathLength_add_one hQ₂.1
  have hrevlen : Q₂.reverse.length = Q₂.length := List.length_reverse
  have hlenC : (Q₁ ++ Q₂.reverse).length = Q₁.length + Q₂.length := by
    rw [List.length_append, hrevlen]
  have hhole : IsHoleList F (Q₁ ++ Q₂.reverse) :=
    glue_hole hQ₁ hQ₂rev hdisj hcross' (by omega)
  set c : List V := Q₁ ++ Q₂.reverse with hc
  have hcL : c.length = pathLength Q₁ + pathLength Q₂ + 2 := by
    rw [hc, hlenC]; omega
  have hodd : Odd c.length := by
    rw [Nat.odd_iff, hcL]
    omega
  have hge5 : 5 ≤ c.length := by
    rw [hcL]
    omega
  -- the hole lives inside the first marker block
  have hsub : (↑c.toFinset : Set V) ⊆ X₁ ∪ {v : V | v ∈ Q₂} := by
    intro x hx
    simp only [Finset.mem_coe,
      List.mem_toFinset] at hx
    rw [hc, List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx
    · exact Or.inl (hQ₁X₁ x hx)
    · exact Or.inr hx
  have hperfS : (F.induce (↑c.toFinset : Set V)).IsPerfect :=
    (SimpleGraph.induceHomOfLE (G := F) hsub).isPerfect hblock₁
  -- transport to the Mathlib cycle graph
  obtain ⟨e, -⟩ := exists_iso_cycleGraph_of_isHoleList F c hhole
  exact PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le hodd hge5
    ((SimpleGraph.Iso.isPerfect_iff e).mpr hperfS)

end PaperLib.PerfectGraph
