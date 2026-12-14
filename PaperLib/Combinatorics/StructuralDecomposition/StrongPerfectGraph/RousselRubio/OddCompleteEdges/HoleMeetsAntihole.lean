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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondVertexMisses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hole meeting an antihole

The first neighbour of the missed vertex on the path comes at the third vertex or later. With `x₁`
it closes a hole of length at least six. A long hole and an antihole sharing three vertices force
the antihole to have length four.

## Main results

* `exists_first_neighbour_of_missed`: the first neighbour
* `first_neighbor_hole`: the hole
* `length_eq_four_of_three_shared`: the antihole has length four

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, the first missed vertex has a
neighbour on `P`, and its first neighbour has index at least two. -/
theorem exists_first_neighbour_of_missed [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁)) :
    ∃ d, ∃ hd : d < c.core.p.length, 2 ≤ d ∧
      G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[d]'hd) ∧
      ∀ i (hi : i < c.core.p.length), i < d →
        ¬ G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi) := by
  classical
  have hpₙY := (c.core.vertexComplete_Y_iff c.core.pₙ
    (mem_of_getLast?_eq_some c.core.isPathFrom.getLast?_eq)).mpr rfl
  have hyY : s.qY[s.t₀]'s.t₀_lt_length ∈ c.Y := (s.mem_qY_iff _).mp
    (List.getElem_mem s.t₀_lt_length)
  have hpos := path_length_pos c.core.isPathFrom.isPathList
  have hlast := getElem_last_of_getLast? c.core.isPathFrom.getLast?_eq hpos
  let Good : ℕ → Prop := fun i => ∃ hi : i < c.core.p.length,
    G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi)
  have hex : ∃ i, Good i :=
    ⟨c.core.p.length - 1, by omega, by rw [hlast]; exact (hpₙY _ hyY).symm⟩
  obtain ⟨hd, hda⟩ := Nat.find_spec hex
  have hbefore : ∀ i (hi : i < c.core.p.length), i < Nat.find hex →
      ¬ G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi) := by
    intro i hi him ha
    exact Nat.find_min hex him ⟨hi, ha⟩
  refine ⟨Nat.find hex, hd, ?_, hda, hbefore⟩
  have hne0 : Nat.find hex ≠ 0 := by
    intro he
    have h0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq hpos
    have ha : G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[0]'hpos) := by simpa [he] using hda
    rw [h0] at ha
    exact s.not_adj_getElem_t₀ ha.symm
  have hne1 : Nat.find hex ≠ 1 := by
    intro he
    have h1 : 1 < c.core.p.length := by omega
    have ha : G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[1]'h1) := by simpa [he] using hda
    exact second_not_adj_missed hG s hfirst h1 ha.symm
  omega

/-- The vertex `x₁` is adjacent to the first missed vertex. -/
theorem FirstMissBlocks.x₁_adj_missed (s : FirstMissBlocks c) : G.Adj s.x₁
    (s.qY[s.t₀]'s.t₀_lt_length) := by
  classical
  have hlen : 3 ≤ (FirstMissBlocks.antiPrefix s).length := by
    simp only [FirstMissBlocks.antiPrefix, List.length_append, List.length_take]
    have := s.one_lt_length_qX
    have := s.t₀_lt_length
    omega
  have hp := FirstMissBlocks.isAntipathFrom_antiPrefix s
  have hnon := path_ends_not_adj hp.isAntipathList hlen
  rw [getElem_zero_of_head? hp.head?_eq (by omega),
    getElem_last_of_getLast? hp.getLast?_eq (by omega)] at hnon
  by_contra ha
  apply hnon
  exact (SimpleGraph.compl_adj G _ _).mpr
    ⟨fun he => Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) (FirstMissBlocks.x₁_mem s)
      (he ▸ (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)), ha⟩

/-- In the setting of `FirstMissBlocks`, if `p₁` is the only neighbour of `x₁` on `P` and `p_d` is
the first neighbour of the missed vertex on `P`, with `d ≥ 2`, then `x₁-p₁-⋯-p_d-y-x₁` is a hole,
where `y` is the missed vertex. -/
theorem first_neighbor_hole (s : FirstMissBlocks c)
    (hxonly : ∀ v ∈ c.core.p, G.Adj s.x₁ v → v = c.core.p₁)
    (d : ℕ) (hd : d < c.core.p.length) (hd2 : 2 ≤ d)
    (hda : G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[d]'hd))
    (hbefore : ∀ i (hi : i < c.core.p.length), i < d →
      ¬ G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi)) :
    IsHoleList G (s.x₁ :: (c.core.p.take (d + 1) ++ [s.qY[s.t₀]'s.t₀_lt_length])) := by
  classical
  let y := s.qY[s.t₀]'s.t₀_lt_length
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyP : y ∉ c.core.p := fun hy => c.core.notMem_Y y hy hyY
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hpre : IsPathFrom G (c.core.p.take (d + 1)) c.core.p₁ (c.core.p[d]'hd) := by
    simpa only [List.drop_zero, Nat.sub_zero, hp0] using
      isPathFrom_slice c.core.isPathFrom.isPathList (by omega : 0 < d) hd
  have hyonly : ∀ v ∈ c.core.p.take (d + 1), v ≠ c.core.p[d]'hd → ¬ G.Adj y v := by
    intro v hv hne ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hid : i ≤ d := by have := List.length_take_le (d + 1) c.core.p; omega
    have hip : i < c.core.p.length := by omega
    have hine : i ≠ d := by intro he; apply hne; simp [he]
    exact hbefore i hip (by omega) (by simpa using ha)
  have hprey : IsPathFrom G (c.core.p.take (d + 1) ++ [y]) c.core.p₁ y :=
    isPathFrom_concat hpre hda
      (fun hy => hyP (List.take_subset _ _ hy)) hyonly
  have hxout : s.x₁ ∉ c.core.p.take (d + 1) ++ [y] := by
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · exact FirstMissBlocks.x₁_notMem_path s (List.take_subset _ _ hx)
    · exact (FirstMissBlocks.x₁_adj_missed s).ne (by simpa using hx)
  apply isHoleList_of_path_add_vertex hprey
  · simp only [pathLength, List.length_append, List.length_take, List.length_singleton]
    omega
  · exact (c.core.vertexComplete_p₁ s.x₁ (FirstMissBlocks.x₁_mem s)).symm
  · exact FirstMissBlocks.x₁_adj_missed s
  · exact hxout
  · intro v hv ha
    have hparts := (mem_interior_iff_of_pathFrom hprey).mp hv
    rcases List.mem_append.mp hparts.1 with hv | hv
    · exact hparts.2.1 (hxonly v (List.take_subset _ _ hv) ha)
    · exact hparts.2.2 (by simpa using hv)

/-- Let `G` be in `F₆`. If a hole of length more than four and an antihole share three distinct
vertices, the antihole has length four. -/
theorem length_eq_four_of_three_shared [Finite V] (hG : InF6 G) (C D : List V)
    (hC : IsHoleList G C) (hCl : 4 < C.length) (hD : IsAntiholeList G D)
    (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huC : u ∈ C) (hvC : v ∈ C) (hwC : w ∈ C)
    (huD : u ∈ D) (hvD : v ∈ D) (hwD : w ∈ D) : D.length = 4 := by
  classical
  have hD4 : 4 ≤ D.length := hD.four_le_length
  by_contra hne
  have hle := ncard_hole_inter_antihole_le_two G hG C D hC hCl hD
    (by simp only [holeLength]; omega)
  have hsub : ({u, v, w} : Set V) ⊆ {x | x ∈ C} ∩ {x | x ∈ D} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨huC, huD⟩
    · exact ⟨hvC, hvD⟩
    · exact ⟨hwC, hwD⟩
  have hcard : ({u, v, w} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [huv, huw]),
      Set.ncard_pair hvw]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end PaperLib.PerfectGraph
