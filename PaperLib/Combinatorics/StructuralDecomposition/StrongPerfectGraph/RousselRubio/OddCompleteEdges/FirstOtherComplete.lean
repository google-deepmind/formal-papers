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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.FirstMissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.HoleMeetsAntihole
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The first vertex complete to `X` without its last vertex

After `p₁`, the first vertex of the path complete to `X \ {x_s}` has a positive even index.

## Main results

* `first_other_complete`: its index is even and at least two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- When `t₀ = 0`, removing the last vertex `xs` of `qX` leaves an anticonnected set `U` to which
the first missed vertex `y` is complete, while `y` is not complete to `X`. -/
private theorem anticonnected_diff_last_and_missed_complete (s : FirstMissBlocks c)
    (ht0 : s.t₀ = 0) :
    let xs := s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)
    let U := c.X \ {xs}
    let y := s.qY[s.t₀]'s.t₀_lt_length
    s.x₁ ≠ xs ∧ AnticonnectedSet G U ∧ ¬ VertexComplete G y c.X ∧ VertexComplete G y U := by
  classical
  intro xs U y
  have hs := s.one_lt_length_qX
  have hW : FirstMissBlocks.missSet s = c.X \ {s.x₁} := by
    simp [FirstMissBlocks.missSet, ht0]
  have hqpath : IsPathList Gᶜ s.qX := by
    have hh := isPathList_take s.isAntipathFrom.isAntipathList (k := s.qX.length) (by omega)
    simpa only [List.take_left] using hh
  have hq : IsAntipathFrom G s.qX s.x₁ xs := by
    refine ⟨hqpath, s.head?_qX_eq, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hxne : s.x₁ ≠ xs := isPathFrom_ends_ne hq (by dsimp only [pathLength]; omega)
  have hUlist : U = {v | v ∈ s.qX.dropLast} := by
    ext v
    simp only [U, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [mem_dropLast_iff hqpath.nodup hqpath.ne_nil, s.mem_qX_iff]
    have he : s.qX.getLast hqpath.ne_nil = xs := by simp only [xs, List.getLast_eq_getElem]
    rw [he]
  have hUa : AnticonnectedSet G U := by
    rw [hUlist, List.dropLast_eq_take]
    exact connectedSet_setOf_mem_of_isPathList (isPathList_take hqpath (by omega))
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyX : y ∉ c.X := fun hx => Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) hx hyY
  have hyNotX : ¬ VertexComplete G y c.X := fun hc =>
    FirstMissBlocks.missed_not_complete s (by rw [hW]; exact fun v hv => hc v hv.1)
  have hyU : VertexComplete G y U := by
    intro v hv
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((s.mem_qX_iff v).mpr hv.1)
    have hil : i + 1 < s.qX.length := by
      have hine : i ≠ s.qX.length - 1 := fun he => hv.2 (by rw [← hiv]; dsimp only [xs]; congr 1)
      omega
    have ht := s.t₀_lt_length
    have hi' : i < (s.qX ++ s.qY).length := by rw [List.length_append]; omega
    have hy' : s.qX.length + s.t₀ < (s.qX ++ s.qY).length := by rw [List.length_append]; omega
    have hnon := path_not_adj_of_gap s.isAntipathFrom.isAntipathList hi' hy' (by omega) (by omega)
    have hvi : (s.qX ++ s.qY)[i]'hi' = v := by rw [List.getElem_append_left hi]; exact hiv
    have hyi : (s.qX ++ s.qY)[s.qX.length + s.t₀]'hy' = y := by
      rw [List.getElem_append_right (le_add_right le_rfl)]
      simp only [y, Nat.add_sub_cancel_left]
    rw [hvi, hyi] at hnon
    by_contra ha
    exact hnon ((SimpleGraph.compl_adj G v y).mpr ⟨fun he => hyX (he ▸ hv.1), fun hh => ha hh.symm⟩)
  exact ⟨hxne, hUa, hyNotX, hyU⟩

/-- Some vertex of `P` after `p₁` is complete to `U = X \ {x_s}`, since otherwise the odd path from
`p₁` through the first neighbour of `y` to `y` would be clean with respect to `U`. -/
private theorem exists_pos_complete_diff_last [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (hUa : AnticonnectedSet G
      (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}))
    (hyNotX : ¬ VertexComplete G (s.qY[s.t₀]'s.t₀_lt_length) c.X)
    (hyU : VertexComplete G (s.qY[s.t₀]'s.t₀_lt_length)
      (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)})) :
    ∃ i, ∃ hi : i < c.core.p.length, 0 < i ∧
      VertexComplete G (c.core.p[i]'hi)
        (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) := by
  classical
  let xs := s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)
  let U := c.X \ {xs}
  let y := s.qY[s.t₀]'s.t₀_lt_length
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyX : y ∉ c.X := fun hx => Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) hx hyY
  have hyP : y ∉ c.core.p := fun hy => c.core.notMem_Y y hy hyY
  obtain ⟨d, hd, hd2, hdy, hybefore⟩ := exists_first_neighbour_of_missed hG s hfirst
  let T := c.core.p.take (d + 1)
  let R := T ++ [y]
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
  have hRoutX : ∀ v ∈ R, v ∉ c.X := fun v hv => (List.mem_append.mp hv).elim
    (fun hv => c.core.notMem_X v (hTsub v hv))
    (fun hv hx => hyX (List.mem_singleton.mp hv ▸ hx))
  have hzR : z ∉ R := fun hz => (List.mem_append.mp hz).elim
    (fun hz => c.core.z_notMem (hTsub z hz))
    (fun hz => (c.vertexComplete_z y (Or.inr hyY)).ne (List.mem_singleton.mp hz))
  have hQ : IsPathFrom G (R ++ [z]) c.core.p₁ z := by
    apply isPathFrom_concat hR (c.vertexComplete_z y (Or.inr hyY)) hzR
    intro v hv hne
    rcases List.mem_append.mp hv with hv | hv
    · exact c.core.vertexAnticomplete_z v (hTsub v hv)
    · exact (hne (List.mem_singleton.mp hv)).elim
  have hQout : ∀ v ∈ R ++ [z], v ∉ c.X := fun v hv => (List.mem_append.mp hv).elim
    (hRoutX v) (fun hv hx => c.z_notMem_union (Or.inl (List.mem_singleton.mp hv ▸ hx)))
  have hcleanQ : ∀ v ∈ interior (R ++ [z]), ¬ VertexComplete G v c.X := fun v hv hc => by
    have hh := (mem_interior_iff_of_pathFrom hQ).mp hv
    rcases List.mem_append.mp hh.1 with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact hh.2.1 ((hfirst v (hTsub v hv)).mp hc)
      · have he : v = s.qY[s.t₀]'s.t₀_lt_length := List.mem_singleton.mp hv
        exact hyNotX (he ▸ hc)
    · exact hh.2.2 (List.mem_singleton.mp hv)
  have hdle : d + 1 ≤ c.core.p.length := by omega
  have hQl : pathLength (R ++ [z]) = d + 2 := by simp [R, T, pathLength, Nat.min_eq_left hdle]
  have hRl : pathLength R = d + 1 := by simp [R, T, pathLength, Nat.min_eq_left hdle]
  have hRodd : Odd (pathLength R) := by
    have he : Even (pathLength (R ++ [z])) := by
      apply Nat.not_odd_iff_even.mp
      intro ho
      have hthree := pathLength_eq_three_of_odd_clean hG.1.1 c.anticonnectedSet_X hQ
        (by rw [hQl]; omega) hQout c.core.vertexComplete_p₁
        (fun v hv => c.vertexComplete_z v (Or.inl hv)) hcleanQ ho
      omega
    rw [Nat.even_iff, hQl] at he; rw [Nat.odd_iff, hRl]; omega
  have hintR : ∀ v ∈ interior R, v ∈ c.core.p ∧ v ≠ c.core.p₁ := fun v hv => by
    have hh := (mem_interior_iff_of_pathFrom hR).mp hv
    rcases List.mem_append.mp hh.1 with hv | hv
    · exact ⟨hTsub v hv, hh.2.1⟩
    · exact (hh.2.2 (List.mem_singleton.mp hv)).elim
  by_contra hn
  have hclean : ∀ v ∈ interior R, ¬ VertexComplete G v U := fun v hv hc => by
    obtain ⟨hvP, hvne⟩ := hintR v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvP
    have hi0 : i ≠ 0 := fun he => by subst i; exact hvne hp0
    exact hn ⟨i, hi, by omega, hc⟩
  have he := even_of_clean_path hG.isBerge hUa hR (by rw [hRl]; omega)
    (fun v hv hu => hRoutX v hv hu.1) (fun v hv => c.core.vertexComplete_p₁ v hv.1) hyU hclean
    z (fun v hv => c.vertexComplete_z v (Or.inl hv.1))
    (fun v hv => c.core.vertexAnticomplete_z v (hintR v hv).1)
  exact Nat.not_odd_iff_even.mpr he hRodd

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, if the first missed vertex is the
first vertex of `Y` and `p₂` is `W`-complete, then some vertex of `P` at an even index `k ≥ 2` is
complete to `X \ {x_s}`. -/
theorem first_other_complete [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (ht0 : s.t₀ = 0) (h1 : 1 < c.core.p.length)
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s)) :
    ∃ k, ∃ hk : k < c.core.p.length, 2 ≤ k ∧ Even k ∧
      VertexComplete G (c.core.p[k]'hk)
        (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) ∧
      ∀ i (hi : i < c.core.p.length), 0 < i → i < k →
        ¬ VertexComplete G (c.core.p[i]'hi)
          (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) := by
  classical
  let xs := s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)
  let U := c.X \ {xs}
  obtain ⟨hxne, hUa, hyNotX, hyU⟩ := anticonnected_diff_last_and_missed_complete s ht0
  have hex := exists_pos_complete_diff_last hG s hfirst hUa hyNotX hyU
  obtain ⟨hk, hkpos, hkU⟩ := Nat.find_spec hex
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hmin : ∀ i (hi : i < c.core.p.length), 0 < i → i < Nat.find hex →
      ¬ VertexComplete G (c.core.p[i]'hi) U := fun i hi hip hik hc =>
    Nat.find_min hex hik ⟨hi, hip, hc⟩
  have hk2 : 2 ≤ Nat.find hex := by
    have hkne : Nat.find hex ≠ 1 := by
      intro he
      have hc : VertexComplete G (c.core.p[1]'h1) U := by
        have hget : c.core.p[Nat.find hex]'hk = c.core.p[1]'h1 :=
          c.core.isPathFrom.nodup.getElem_inj_iff.mpr he
        rw [← hget]; exact hkU
      have hx : G.Adj (c.core.p[1]'h1) s.x₁ := hc s.x₁ ⟨FirstMissBlocks.x₁_mem s, hxne⟩
      have heq := (hfirst _ (List.getElem_mem h1)).mp
        (FirstMissBlocks.vertexComplete_X_of_missSet s hp₂W hx.symm)
      have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (heq.trans hp0.symm)
      omega
    omega
  have hK : IsPathFrom G (c.core.p.take (Nat.find hex + 1)) c.core.p₁
      (c.core.p[Nat.find hex]'hk) := by
    simpa only [List.drop_zero, Nat.sub_zero, hp0] using
      isPathFrom_slice c.core.isPathFrom.isPathList hkpos hk
  have hKlen : pathLength (c.core.p.take (Nat.find hex + 1)) = Nat.find hex := by
    simp only [pathLength, List.length_take]; omega
  have hKclean : ∀ v ∈ interior (c.core.p.take (Nat.find hex + 1)),
      ¬ VertexComplete G v U := by
    intro v hv hc
    have hv' : v ∈ interior ((c.core.p.drop 0).take (Nat.find hex - 0 + 1)) := by
      simpa only [List.drop_zero, Nat.sub_zero] using hv
    obtain ⟨i, hi, hi0, hik, hiv⟩ :=
      (mem_interior_slice_iff c.core.isPathFrom.isPathList hkpos hk).mp hv'
    exact hmin i hi hi0 hik (hiv ▸ hc)
  have heven := even_of_clean_path hG.isBerge hUa hK (by rw [hKlen]; omega)
    (fun v hv hu => c.core.notMem_X v (List.take_subset _ _ hv) hu.1)
    (fun v hv => c.core.vertexComplete_p₁ v hv.1) hkU hKclean z
    (fun v hv => c.vertexComplete_z v (Or.inl hv.1))
    (fun v hv => c.core.vertexAnticomplete_z v (List.take_subset _ _ (interior_subset hv)))
  rw [hKlen] at heven
  exact ⟨Nat.find hex, hk, hk2, heven, hkU, hmin⟩

end PaperLib.PerfectGraph
