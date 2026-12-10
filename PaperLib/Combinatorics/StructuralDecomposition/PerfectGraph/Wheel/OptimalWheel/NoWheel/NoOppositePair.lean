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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No two opposite nonadjacent rim neighbours

This is the consequence of the result on a vertex with neighbours of opposite parity that the
no-wheel argument uses. A vertex off an optimal wheel, not `Y`-complete, cannot have two nonadjacent
rim neighbours of opposite wheel parity. Each of the three outcomes of that result is ruled out by a
short local check.

## Main results

* `false_of_nonadj_opposite_rim_neighbours`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Every vertex of a consecutive triple on a rotation of `C` belongs to `C`. -/
private theorem mem_rim_of_block {C : List V} {a b c : V}
    (hblock : ∃ k : ℕ, [a, b, c] <+: C.rotate k ∨ [c, b, a] <+: C.rotate k) :
    a ∈ C ∧ b ∈ C ∧ c ∈ C := by
  obtain ⟨k, h | h⟩ := hblock
  · exact ⟨List.mem_rotate.mp (h.subset (by simp)),
      List.mem_rotate.mp (h.subset (by simp)), List.mem_rotate.mp (h.subset (by simp))⟩
  · exact ⟨List.mem_rotate.mp (h.subset (by simp)),
      List.mem_rotate.mp (h.subset (by simp)), List.mem_rotate.mp (h.subset (by simp))⟩

/-- Three consecutive neighbours plus one more rim neighbour give at least four rim neighbours. -/
private theorem four_neighbours_of_extra [Finite V] {G : SimpleGraph V} {C : List V}
    {v p₁ p₂ p₃ r : V} (hP : IsPathList G [p₁, p₂, p₃])
    (hp₁C : p₁ ∈ C) (hp₂C : p₂ ∈ C) (hp₃C : p₃ ∈ C) (hrC : r ∈ C)
    (hvp₁ : G.Adj v p₁) (hvp₂ : G.Adj v p₂) (hvp₃ : G.Adj v p₃) (hvr : G.Adj v r)
    (hr : r ∉ ({p₁, p₂, p₃} : Set V)) :
    4 ≤ {c : V | c ∈ C ∧ G.Adj v c}.ncard := by
  have := Fintype.ofFinite V
  have hnd : ([p₁, p₂, p₃] : List V).Nodup := hP.2.1
  have h12 : p₁ ≠ p₂ := by intro h; subst p₂; simp at hnd
  have h13 : p₁ ≠ p₃ := by intro h; subst p₃; simp at hnd
  have h23 : p₂ ≠ p₃ := by intro h; subst p₃; simp at hnd
  have hr1 : r ≠ p₁ := by intro h; apply hr; simp [h]
  have hr2 : r ≠ p₂ := by intro h; apply hr; simp [h]
  have hr3 : r ≠ p₃ := by intro h; apply hr; simp [h]
  have hcard : ({p₁, p₂, p₃, r} : Set V).ncard = 4 := by
    simp [h12, h13, h23, Ne.symm hr1, Ne.symm hr2, Ne.symm hr3]
  have hsub : ({p₁, p₂, p₃, r} : Set V) ⊆ {c : V | c ∈ C ∧ G.Adj v c} := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨hp₁C, hvp₁⟩
    · exact ⟨hp₂C, hvp₂⟩
    · exact ⟨hp₃C, hvp₃⟩
    · exact ⟨hrC, hvr⟩
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. A
vertex off `C` and `Y` that is not `Y`-complete has no two nonadjacent rim neighbours of opposite
wheel parity. -/
theorem false_of_nonadj_opposite_rim_neighbours [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (v a b : V) (hvC : v ∉ C) (hvY : v ∉ Y) (hvnc : ¬ VertexComplete G v Y)
    (haC : a ∈ C) (hbC : b ∈ C) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hnab : ¬ G.Adj a b) (hopp : OppositeWheelParity G C Y a b) : False := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hnokite : ¬ ∃ q : V, IsKite G C Y q :=
    not_exists_kite_of_optimalWheel G hG hbsp C Y hopt
  have htri := rim_neighbours_of_opposite_parity
    G hG.1.1 C Y hw v hvC hvY hvnc a b hva hvb hopp
  rcases htri.2 with ⟨a₁, a₂, ha₁a₂, hneighbors, ha₁a₂adj, -, -⟩ |
      ⟨p₁, p₂, p₃, hP, hblock, hp₁, hp₂, hp₃, -⟩ | hlarger
  · have hamem : a ∈ ({a₁, a₂} : Set V) := by
      rw [← hneighbors]
      exact ⟨haC, hva⟩
    have hbmem : b ∈ ({a₁, a₂} : Set V) := by
      rw [← hneighbors]
      exact ⟨hbC, hvb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hamem hbmem
    rcases hamem with rfl | rfl <;> rcases hbmem with rfl | rfl
    · exact hopp.ne rfl
    · exact hnab ha₁a₂adj
    · exact hnab ha₁a₂adj.symm
    · exact hopp.ne rfl
  · obtain ⟨hp₁C, hp₂C, hp₃C⟩ := mem_rim_of_block hblock
    have hvp₁ : G.Adj v p₁ := (hp₁ v (Or.inr rfl)).symm
    have hvp₂ : G.Adj v p₂ := (hp₂ v (Or.inr rfl)).symm
    have hvp₃ : G.Adj v p₃ := (hp₃ v (Or.inr rfl)).symm
    by_cases hfour : 4 ≤ {c : V | c ∈ C ∧ G.Adj v c}.ncard
    · apply hnokite
      refine ⟨v, hw, hvY, hvC, hvnc, hfour, ?_⟩
      obtain ⟨q, hq | hq⟩ := hblock
      · exact ⟨p₁, p₂, p₃, ⟨q, hq⟩, hvp₁, hvp₂, hvp₃,
          fun x hx => hp₁ x (Or.inl hx), fun x hx => hp₂ x (Or.inl hx),
          fun x hx => hp₃ x (Or.inl hx)⟩
      · exact ⟨p₃, p₂, p₁, ⟨q, hq⟩, hvp₃, hvp₂, hvp₁,
          fun x hx => hp₃ x (Or.inl hx), fun x hx => hp₂ x (Or.inl hx),
          fun x hx => hp₁ x (Or.inl hx)⟩
    · have haP : a ∈ ({p₁, p₂, p₃} : Set V) := by
        by_contra ha
        exact hfour (four_neighbours_of_extra hP hp₁C hp₂C hp₃C haC
          hvp₁ hvp₂ hvp₃ hva ha)
      have hbP : b ∈ ({p₁, p₂, p₃} : Set V) := by
        by_contra hb
        exact hfour (four_neighbours_of_extra hP hp₁C hp₂C hp₃C hbC
          hvp₁ hvp₂ hvp₃ hvb hb)
      have hnd : ([p₁, p₂, p₃] : List V).Nodup := hP.2.1
      have h12 : p₁ ≠ p₂ := by intro h; subst p₂; simp at hnd
      have h13 : p₁ ≠ p₃ := by intro h; subst p₃; simp at hnd
      have h23 : p₂ ≠ p₃ := by intro h; subst p₃; simp at hnd
      have heven := even_cycCount_of_wheel hBerge hw
      obtain ⟨π, hπlt, hπ⟩ :=
        exists_parity_function hC heven
      have hE12 : EdgeComplete G Y p₁ p₂ :=
        ⟨by simpa using path_adj_succ hP (i := 0) (by simp),
          fun x hx => hp₁ x (Or.inl hx), fun x hx => hp₂ x (Or.inl hx)⟩
      have hE23 : EdgeComplete G Y p₂ p₃ :=
        ⟨by simpa using path_adj_succ hP (i := 1) (by simp),
          fun x hx => hp₂ x (Or.inl hx), fun x hx => hp₃ x (Or.inl hx)⟩
      have hpi12 : π p₁ ≠ π p₂ := fun heq =>
        (not_sameWheelParity_of_edgeComplete
          hC heven hp₁C hp₂C hE12) ((hπ p₁ p₂ hp₁C hp₂C h12).mpr heq)
      have hpi23 : π p₂ ≠ π p₃ := fun heq =>
        (not_sameWheelParity_of_edgeComplete
          hC heven hp₂C hp₃C hE23) ((hπ p₂ p₃ hp₂C hp₃C h23).mpr heq)
      have hpi13 : π p₁ = π p₃ := by
        have hp₁lt := hπlt p₁
        have hp₂lt := hπlt p₂
        have hp₃lt := hπlt p₃
        omega
      have hsame13 : SameWheelParity G C Y p₁ p₃ :=
        (hπ p₁ p₃ hp₁C hp₃C h13).mpr hpi13
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haP hbP
      rcases haP with rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl
      · exact hopp.ne rfl
      · exact hnab hE12.1
      · exact hopp.not_same hsame13
      · exact hnab hE12.1.symm
      · exact hopp.ne rfl
      · exact hnab hE23.1
      · exact hopp.not_same (sameWheelParity_symm
            hsame13)
      · exact hnab hE23.1.symm
      · exact hopp.ne rfl
  · exact hopt.2 ⟨C, Y ∪ {v}, hlarger,
      ssubset_union_singleton hvY⟩

end PaperLib.PerfectGraph
