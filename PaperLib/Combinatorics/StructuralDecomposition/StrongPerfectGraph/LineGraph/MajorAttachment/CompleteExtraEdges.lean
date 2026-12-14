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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Complete edges and extra edges

This file defines the edge sets `X`, `X₁` and `X₂` used in the major attachment theorem. `X` is the
set of edges of `H` whose images are complete to a set `Y`, and `Xᵢ` is the set of edges complete to
`Y \ {yᵢ}` but not to `yᵢ`. It shows that these sets are disjoint and that `X ∪ X₁` and `X ∪ X₂`
saturate `L(H)`.

## Main definitions

* `completeEdges`: the edges whose vertices are `Y`-complete
* `extraEdges`: the edges complete to `Y` minus one vertex but not to that vertex

## Main results

* `completeEdges_extraEdges_disjoint_saturate`: the basic facts about the two edge classes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The edges of `H` whose images in `G` are complete to `Z`. -/
@[expose] def completeEdges {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Z : Set V) : Set (Sym2 W) :=
  {e : Sym2 W | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Z}

/-- The edges of `H` whose images in `G` are complete to `Y \ {y}` but not to `Y`. -/
@[expose] def extraEdges {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (y : V) : Set (Sym2 W) :=
  completeEdges G H K φ (Y \ {y}) \ completeEdges G H K φ Y

private theorem anticonnected_diff_head {V : Type*} {G : SimpleGraph V} {Y : Set V} {Q : List V}
    {u : V} (hp : IsPathList Gᶜ Q) (hhead : Q.head? = some u) (hlen : 1 < Q.length)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) : AnticonnectedSet G (Y \ {u}) := by
  have hset : {z : V | z ∈ Q.drop 1} = Y \ {u} := by
    obtain ⟨t, rfl⟩ : ∃ t : List V, Q = u :: t := by
      cases Q with
      | nil => simp at hhead
      | cons a t => exact ⟨t, congrArg (· :: t) (Option.some.inj hhead)⟩
    have hnd := hp.nodup
    have hut : u ∉ t := by
      simpa using (List.nodup_cons.mp hnd).1
    ext z
    simp only [List.drop_succ_cons, List.drop_zero, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨(hQY z).mp (List.mem_cons_of_mem _ hz), fun h => hut (h ▸ hz)⟩
    · rintro ⟨hzY, hzu⟩
      rcases List.mem_cons.mp ((hQY z).mpr hzY) with h | h
      · exact absurd h hzu
      · exact h
  have := connectedSet_setOf_mem_of_isPathList
    (G := Gᶜ) (isPathList_drop hp (k := 1) hlen)
  rw [hset] at this
  exact this

/-- The sets `X`, `X₁` and `X₂` are disjoint sets of edges of `H`, and both `X ∪ X₁` and `X ∪ X₂`
saturate `L(H)` when `Y` is minimal. -/
theorem completeEdges_extraEdges_disjoint_saturate
    {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) :
    completeEdges G H K φ Y ⊆ H.edgeSet ∧
    extraEdges G H K φ Y y₁ ⊆ H.edgeSet ∧
    extraEdges G H K φ Y y₂ ⊆ H.edgeSet ∧
    Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁) ∧
    Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂) ∧
    Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂) ∧
    SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁) ∧
    SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂) := by
  obtain ⟨hp, hhead, hlast⟩ := hQ
  -- `y₁` and `y₂` are members of `Y`.
  have hy₁Q : y₁ ∈ Q := List.mem_of_mem_head? hhead
  have hy₂Q : y₂ ∈ Q := List.mem_of_mem_getLast? hlast
  have hy₁Y : y₁ ∈ Y := (hQY y₁).mp hy₁Q
  have hy₂Y : y₂ ∈ Y := (hQY y₂).mp hy₂Q
  -- `Q` has at least two vertices, since its two ends are distinct.
  have hlen : 1 < Q.length := by
    rcases Nat.lt_or_ge 1 Q.length with h | h
    · exact h
    · exfalso
      have h1 : Q.length = 1 := by
        rcases Nat.eq_zero_or_pos Q.length with h0 | h0
        · exact absurd (List.eq_nil_of_length_eq_zero h0) hp.1
        · omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      rw [ha] at hy₁Q hy₂Q
      exact hy ((List.eq_of_mem_singleton hy₁Q).trans (List.eq_of_mem_singleton hy₂Q).symm)
  -- `Y \ {y₁}` and `Y \ {y₂}` are anticonnected.
  have hanti₁ : AnticonnectedSet G (Y \ {y₁}) := anticonnected_diff_head hp hhead hlen hQY
  have hanti₂ : AnticonnectedSet G (Y \ {y₂}) := by
    refine anticonnected_diff_head (Q := Q.reverse) (isPathList_reverse hp) ?_ ?_ ?_
    · rw [List.head?_reverse]; exact hlast
    · simpa using hlen
    · intro v; rw [List.mem_reverse]; exact hQY v
  -- `Y \ {yᵢ}` is a proper subset of `Y`.
  have hss₁ : Y \ {y₁} ⊂ Y := Set.sdiff_singleton_ssubset.mpr hy₁Y
  have hss₂ : Y \ {y₂} ⊂ Y := Set.sdiff_singleton_ssubset.mpr hy₂Y
  -- Monotonicity: a `Y`-complete vertex is `Z`-complete for any `Z ⊆ Y`.
  have hmono : ∀ Z : Set V, Z ⊆ Y →
      completeEdges G H K φ Y ⊆ completeEdges G H K φ Z := by
    rintro Z hZ e ⟨he, hc⟩
    exact ⟨he, fun x hx => hc x (hZ hx)⟩
  -- So `X ∪ Xᵢ` is the set of all `Y \ {yᵢ}`-complete vertices of `L(H)`.
  have hunion : ∀ y : V,
      completeEdges G H K φ Y ∪ extraEdges G H K φ Y y
        = completeEdges G H K φ (Y \ {y}) := by
    intro y
    rw [extraEdges, Set.union_sdiff_self]
    exact Set.union_eq_self_of_subset_left (hmono (Y \ {y}) Set.sdiff_subset)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e ⟨he, -⟩; exact he
  · rintro e ⟨⟨he, -⟩, -⟩; exact he
  · rintro e ⟨⟨he, -⟩, -⟩; exact he
  · exact Set.disjoint_sdiff_right
  · exact Set.disjoint_sdiff_right
  · -- An edge that is both `Y \ {y₁}`-complete and `Y \ {y₂}`-complete is `Y`-complete.
    rw [Set.disjoint_left]
    rintro e ⟨⟨he, hc₁⟩, hnot⟩ ⟨⟨he₂, hc₂⟩, -⟩
    refine hnot ⟨he, ?_⟩
    intro x hx
    by_cases hxy₁ : x = y₁
    · exact hc₂ x ⟨hx, by simp [hxy₁, hy]⟩
    · exact hc₁ x ⟨hx, by simpa using hxy₁⟩
  · rw [hunion y₁]; exact hmin _ hss₁ hanti₁
  · rw [hunion y₂]; exact hmin _ hss₂ hanti₂

end PaperLib.PerfectGraph
