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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedFromSkew
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FromSeparator
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FourCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.FourCompleteEdges
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path from `z` to the rest of the rim

Let `A₀` be the rim without `z` and its two neighbours `x₀, x₁`. Since the graph has no balanced
skew partition, there is a path `T` from `z` to `A₀` that avoids `x₀` and `x₁`, with no internal
vertex in `Y` or `Y`-complete. Its second vertex is called `y`.

## Main results

* `exists_clean_path_to_rim_remainder`: the path `T`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel with as
few `Y`-complete rim edges as possible among wheels with hub `Y`. Let `z` be a rim vertex with rim
neighbours `x₀, x₁`, all three `Y`-complete. Then there is a path `T = z-y-⋯-w` to a rim vertex `w ∉
{z, x₀, x₁}`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not `Y`-complete.
-/
theorem exists_clean_path_to_rim_remainder [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (hmin : ∀ C' : List V, IsWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C')
    (z x₀ x₁ : V) (hz : z ∈ C) (hnb : IsRimNeighbours G C z x₀ x₁)
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) :
    ∃ (T R : List V) (y w : V),
      T = z :: y :: R ∧
      IsPathFrom G T z w ∧ w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁ ∧
      (∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁) ∧
      (∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) := by
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hCY : ∀ v ∈ C, v ∉ Y := hw.notMem
  have hYne : Y.Nonempty := hw.nonempty
  have hno : ¬ AdmitsSkewPartition G := fun h =>
    hbsp (admitsBalancedSkewPartition_of_admitsSkewPartition G hG.1.1 h)
  have hNne : {q : V | VertexComplete G q Y}.Nonempty := ⟨z, hzY⟩
  have hB := not_anticonnectedSet_separator_of_nonempty
    (G := G) hYne hNne
  have hAne : ((Y ∪ {q : V | VertexComplete G q Y})ᶜ).Nonempty := by
    have h4 : yEdgeCount G Y C = 4 :=
      exactly_four_yEdges G hG hbsp C Y hopt hmin
    obtain ⟨j, hj⟩ := exists_not_cycVert hC hn6 h4
    exact ⟨C[j % C.length]'(Nat.mod_lt _ hn),
      mem_compl_separator_iff.mpr
        ⟨hCY _ (List.getElem_mem _),
          fun hcc => hj ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), hcc⟩⟩⟩
  -- the far end of `T`: any rim vertex outside `{z, x₀, x₁}`, i.e. any vertex of `A₀`
  obtain ⟨w, hwC, hwz, hw0, hw1⟩ : ∃ w : V, w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁ := by
    by_contra hcon
    push Not at hcon
    have hsub : C.toFinset ⊆ ({z, x₀, x₁} : Finset V) := by
      intro v hv
      rw [List.mem_toFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases e1 : v = z
      · exact Or.inl e1
      · by_cases e2 : v = x₀
        · exact Or.inr (Or.inl e2)
        · exact Or.inr (Or.inr (hcon v hv e1 e2))
    have hcard : C.toFinset.card = C.length := by
      rw [List.card_toFinset, List.Nodup.dedup hC.2.1]
    have hle := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le z ({x₀, x₁} : Finset V)
    have a2 := Finset.card_insert_le x₀ ({x₁} : Finset V)
    have a3 : ({x₁} : Finset V).card = 1 := Finset.card_singleton _
    omega
  -- both ends are attached to `A` (an end that is `Y`-complete gets its neighbour in `A`
  -- from the absence of a skew partition)
  have hattach : ∀ u : V, u ∈ C →
      (u ∈ (Y ∪ {q : V | VertexComplete G q Y})ᶜ ∨
        ∃ a ∈ (Y ∪ {q : V | VertexComplete G q Y})ᶜ, G.Adj u a) := by
    intro u huC
    by_cases hcc : VertexComplete G u Y
    · refine Or.inr (exists_adj_compl_separator_of_no_skew_partition
        hno hYne hcc ?_ hAne)
      obtain ⟨a, b, c, e, -, -, -, -, hab, hce, hac, -, -, -⟩ := hw.exists_edges
      by_cases hua : u = a
      · exact ⟨c, hce.2.1, by rw [hua]; exact Ne.symm hac⟩
      · exact ⟨a, hab.2.1, fun h => hua h.symm⟩
    · exact Or.inl (mem_compl_separator_iff.mpr ⟨hCY u huC, hcc⟩)
  obtain ⟨P, hP, hPY, hPint⟩ :=
    exists_path_interior_avoiding_of_no_skew_partition
      hno hB (hCY z hz) (hCY w hwC) (hattach z hz) (hattach w hwC)
  obtain ⟨a, y, R, hPr⟩ : ∃ (a y : V) (R : List V), P = a :: y :: R := by
    rcases hPcase : P with _ | ⟨a, tl⟩
    · exact absurd hP.2.1 (by rw [hPcase]; simp)
    · rcases tl with _ | ⟨y, R⟩
      · exfalso
        have e1 : a = z := by have h := hP.2.1; rw [hPcase] at h; simpa using h
        have e2 : a = w := by have h := hP.2.2; rw [hPcase] at h; simpa using h
        exact hwz (e2.symm.trans e1)
      · exact ⟨a, y, R, rfl⟩
  have haz : a = z := by have h := hP.2.1; rw [hPr] at h; simpa using h
  rw [haz] at hPr
  have key : ∀ u : V, VertexComplete G u Y → u ≠ z → u ≠ w → u ∉ P := by
    intro u huY huz huw hup
    exact hPint u ((mem_interior_iff_of_pathFrom hP).mpr ⟨hup, huz, huw⟩) huY
  obtain ⟨-, -, -, hzx₀, hzx₁, -⟩ := hnb
  refine ⟨P, R, y, w, hPr, hP, hwC, hwz, hw0, hw1, ?_, ?_⟩
  · intro v hv
    refine ⟨fun he => ?_, fun he => ?_⟩
    · exact key x₀ h0Y hzx₀.ne' (fun h => hw0 h.symm) (he ▸ hv)
    · exact key x₁ h1Y hzx₁.ne' (fun h => hw1 h.symm) (he ▸ hv)
  · intro v hv
    exact ⟨hPY v (interior_subset hv), hPint v hv⟩

end PaperLib.PerfectGraph
