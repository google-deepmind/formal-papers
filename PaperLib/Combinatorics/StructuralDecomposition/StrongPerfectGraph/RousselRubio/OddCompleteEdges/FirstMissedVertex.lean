/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.CleanPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.HoleMeetsAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondCompleteVertex
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The first missed vertex of `Y`

The first vertex of `Y` missed by `p₁` is the first vertex of `Y`. The other end of the antipath
prefix is not complete to `X`, and all other vertices of `Y` are.

## Main results

* `FirstMissBlocks.missed_not_complete`: the missed vertex is not `W`-complete
* `first_miss_index_eq_zero`: the missed vertex comes first

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- The first vertex of `Y` missed by `p₁` is not complete to `W`. -/
theorem FirstMissBlocks.missed_not_complete (s : FirstMissBlocks c) :
    ¬ VertexComplete G (s.qY[s.t₀]'s.t₀_lt_length) (FirstMissBlocks.missSet s) := by
  classical
  have hp := FirstMissBlocks.isAntipathFrom_antiPrefix s
  have hl : 3 ≤ (FirstMissBlocks.antiPrefix s).length := by
    simp only [FirstMissBlocks.antiPrefix, List.length_append, List.length_take]
    have := s.one_lt_length_qX
    have := s.t₀_lt_length
    omega
  let i := (FirstMissBlocks.antiPrefix s).length - 2
  have hi : i < (FirstMissBlocks.antiPrefix s).length := by dsimp [i]; omega
  have hvW := FirstMissBlocks.interior_antiPrefix_subset_missSet s _
    (getElem_mem_interior hp.isAntipathList hi
      (by dsimp only [i]; omega) (by dsimp only [i]; omega))
  have ha : Gᶜ.Adj ((FirstMissBlocks.antiPrefix s)[i]'hi) (s.qY[s.t₀]'s.t₀_lt_length) := by
    rw [← getElem_last_of_getLast? hp.getLast?_eq (by omega)]
    exact (hp.isAntipathList.adj_iff hi (by omega)).mpr (Or.inl (by dsimp only [i]; omega))
  intro hc
  exact ((SimpleGraph.compl_adj G _ _).mp ha).2 (hc _ hvW).symm

/-- The prefix `A = X ∪ {qY[0], …, qY[t₀ - 1]}` is anticonnected, avoids the first missed vertex
`y = qY[t₀]`, and is complete to `p₁`. -/
private theorem anticonnectedSet_X_union_prefix (s : FirstMissBlocks c) :
    let y := s.qY[s.t₀]'s.t₀_lt_length
    let A : Set V := c.X ∪ {v | v ∈ s.qY.take s.t₀}
    AnticonnectedSet G A ∧ y ∉ A ∧ VertexComplete G c.core.p₁ A := by
  classical
  intro y A
  have hAc : AnticonnectedSet G A := by
    have ht := isPathList_take s.isAntipathFrom.isAntipathList
      (k := s.qX.length + s.t₀) (by have := s.one_lt_length_qX; omega)
    have hlist : (s.qX ++ s.qY).take (s.qX.length + s.t₀) = s.qX ++ s.qY.take s.t₀ := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp only [Nat.add_sub_cancel_left]
    rw [hlist] at ht
    have he : A = {v | v ∈ s.qX ++ s.qY.take s.t₀} := by
      ext v
      simp only [A, Set.mem_union, Set.mem_ofPred_eq, List.mem_append, s.mem_qX_iff]
    rw [he]
    exact connectedSet_setOf_mem_of_isPathList ht
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyX : y ∉ c.X := fun hx => Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) hx hyY
  have hyA : y ∉ A := by
    rintro (hx | hy)
    · exact hyX hx
    · obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hy
      have hit : i < s.t₀ := lt_of_lt_of_le hi (List.length_take_le _ _)
      have he : s.qY[i]'(by have := s.t₀_lt_length; omega) = s.qY[s.t₀]'s.t₀_lt_length := by
        simpa only [List.getElem_take] using hei
      have := (List.nodup_append.mp s.isAntipathFrom.nodup).2.1.getElem_inj_iff.mp he
      omega
  have hp₁A : VertexComplete G c.core.p₁ A := by
    rintro v (hx | hy)
    · exact c.core.vertexComplete_p₁ v hx
    · exact FirstMissBlocks.vertexComplete_p₁_missSet s v (Or.inr hy)
  exact ⟨hAc, hyA, hp₁A⟩

/-- Using the first neighbour `p[d]` of `y = qY[t₀]` on `P`, the path `p₁-⋯-p[d]-y` has odd length
and forces `y` not to be complete to `X`. -/
private theorem missed_not_complete_X_of_first_neighbour [Finite V] (hG : InF7 G)
    (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    {d : ℕ} (hd : d < c.core.p.length) (hd2 : 2 ≤ d)
    (hdy : G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[d]'hd))
    (hybefore : ∀ i (hi : i < c.core.p.length), i < d →
      ¬ G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi)) :
    ¬ VertexComplete G (s.qY[s.t₀]'s.t₀_lt_length) c.X := by
  classical
  let y := s.qY[s.t₀]'s.t₀_lt_length
  let A : Set V := c.X ∪ {v | v ∈ s.qY.take s.t₀}
  let T := c.core.p.take (d + 1)
  let R := T ++ [y]
  have hAxy : A ⊆ c.X ∪ c.Y := fun v hv => hv.elim Or.inl
    (fun hy => Or.inr ((s.mem_qY_iff v).mp (List.take_subset _ _ hy)))
  have hWA : FirstMissBlocks.missSet s ⊆ A := fun v hv => hv.elim (fun hx => Or.inl hx.1) Or.inr
  obtain ⟨hAc, hyA, hp₁A⟩ := anticonnectedSet_X_union_prefix s
  have hzA : VertexComplete G z A := fun v hv => c.vertexComplete_z v (hAxy hv)
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyP : y ∉ c.core.p := fun hy => c.core.notMem_Y y hy hyY
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hT : IsPathFrom G T c.core.p₁ (c.core.p[d]'hd) := by
    simpa only [List.drop_zero, Nat.sub_zero, hp0] using
      isPathFrom_slice c.core.isPathFrom.isPathList (by omega : 0 < d) hd
  have hTsub : ∀ v ∈ T, v ∈ c.core.p := fun v hv => List.take_subset _ _ hv
  have hR : IsPathFrom G R c.core.p₁ y := by
    apply isPathFrom_concat hT hdy (fun hy => hyP (hTsub y hy))
    intro v hv hne ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    dsimp only [T] at hi
    have hid : i ≤ d := by have := List.length_take_le (d + 1) c.core.p; omega
    have hip : i < c.core.p.length := by omega
    have hine : i ≠ d := fun he => hne (by simp [T, he])
    exact hybefore i hip (by omega) (by simpa [T] using ha)
  have hzR : z ∉ R := fun hz => (List.mem_append.mp hz).elim
    (fun h => c.core.z_notMem (hTsub z h))
    (fun h => (c.vertexComplete_z y (Or.inr hyY)).ne (List.mem_singleton.mp h))
  have hQ : IsPathFrom G (R ++ [z]) c.core.p₁ z := by
    apply isPathFrom_concat hR (c.vertexComplete_z y (Or.inr hyY)) hzR
    intro v hv hne
    rcases List.mem_append.mp hv with hv | hv
    · exact c.core.vertexAnticomplete_z v (hTsub v hv)
    · exact (hne (List.mem_singleton.mp hv)).elim
  have hQout : ∀ v ∈ R ++ [z], v ∉ A := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact fun ha => (hAxy ha).elim (c.core.notMem_X v (hTsub v hv))
          (c.core.notMem_Y v (hTsub v hv))
      · exact fun ha => by
          have he : v = s.qY[s.t₀]'s.t₀_lt_length := List.mem_singleton.mp hv
          exact hyA (he ▸ ha)
    · exact fun ha => c.z_notMem_union (List.mem_singleton.mp hv ▸ hAxy ha)
  have hcleanQ : ∀ v ∈ interior (R ++ [z]), ¬ VertexComplete G v A := by
    intro v hv hc
    have hparts := (mem_interior_iff_of_pathFrom hQ).mp hv
    rcases List.mem_append.mp hparts.1 with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact hparts.2.1 ((hfirst v (hTsub v hv)).mp (fun x hx => hc x (Or.inl hx)))
      · have he : v = y := List.mem_singleton.mp hv
        exact FirstMissBlocks.missed_not_complete s
          (fun x hx => by simpa only [he] using hc x (hWA hx))
    · exact hparts.2.2 (List.mem_singleton.mp hv)
  have hdle : d + 1 ≤ c.core.p.length := by omega
  have hQl : pathLength (R ++ [z]) = d + 2 := by simp [R, T, pathLength, Nat.min_eq_left hdle]
  have hQeven : Even (pathLength (R ++ [z])) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hthree := pathLength_eq_three_of_odd_clean hG.1.1 hAc hQ
      (by rw [hQl]; omega) hQout hp₁A hzA hcleanQ ho
    omega
  have hRl : pathLength R = d + 1 := by simp [R, T, pathLength, Nat.min_eq_left hdle]
  have hRodd : Odd (pathLength R) := by
    rw [Nat.odd_iff, hRl]; rw [Nat.even_iff, hQl] at hQeven; omega
  intro hyc
  have hRout : ∀ v ∈ R, v ∉ c.X := fun v hv hx =>
    hQout v (List.mem_append_left _ hv) (Or.inl hx)
  have hcleanR : ∀ v ∈ interior R, ¬ VertexComplete G v c.X := fun v hv hc => by
    have hparts := (mem_interior_iff_of_pathFrom hR).mp hv
    rcases List.mem_append.mp hparts.1 with hv | hv
    · exact hparts.2.1 ((hfirst v (hTsub v hv)).mp hc)
    · exact hparts.2.2 (List.mem_singleton.mp hv)
  have hzantiR : ∀ v ∈ interior R, ¬ G.Adj z v := fun v hv => by
    have hparts := (mem_interior_iff_of_pathFrom hR).mp hv
    rcases List.mem_append.mp hparts.1 with hv | hv
    · exact c.core.vertexAnticomplete_z v (hTsub v hv)
    · exact (hparts.2.2 (List.mem_singleton.mp hv)).elim
  have he := even_of_clean_path hG.isBerge c.anticonnectedSet_X hR (by rw [hRl]; omega)
    hRout c.core.vertexComplete_p₁ hyc hcleanR z
    (fun x hx => c.vertexComplete_z x (Or.inl hx)) hzantiR
  exact Nat.not_odd_iff_even.mpr he hRodd

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, the first vertex of `Y` missed by
`p₁` is the first vertex of `Y`. -/
theorem first_miss_index_eq_zero [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁)) :
    s.t₀ = 0 := by
  classical
  obtain ⟨d, hd, hd2, hdy, hybefore⟩ := exists_first_neighbour_of_missed hG s hfirst
  have hyNotX := missed_not_complete_X_of_first_neighbour hG s hfirst hd hd2 hdy hybefore
  let y := s.qY[s.t₀]'s.t₀_lt_length
  have hyX : y ∉ c.X := fun hx =>
    Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) hx
      ((s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length))
  by_contra htne
  apply hyNotX
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem ((s.mem_qX_iff x).mpr hx)
  have ht := s.t₀_lt_length
  have hij : s.qX.length + s.t₀ < (s.qX ++ s.qY).length := by rw [List.length_append]; omega
  have hii : i < (s.qX ++ s.qY).length := by rw [List.length_append]; omega
  have hn := path_not_adj_of_gap s.isAntipathFrom.isAntipathList hii hij (by omega) (by omega)
  have hxget : (s.qX ++ s.qY)[i]'hii = x := by rw [List.getElem_append_left hi]; exact hix
  have hyget : (s.qX ++ s.qY)[s.qX.length + s.t₀]'hij = y := by
    rw [List.getElem_append_right (le_add_right le_rfl)]
    simp only [y, Nat.add_sub_cancel_left]
  rw [hxget, hyget] at hn
  by_contra ha
  exact hn ((SimpleGraph.compl_adj G x y).mpr ⟨fun he => hyX (he ▸ hx), fun hh => ha hh.symm⟩)

end PaperLib.PerfectGraph
