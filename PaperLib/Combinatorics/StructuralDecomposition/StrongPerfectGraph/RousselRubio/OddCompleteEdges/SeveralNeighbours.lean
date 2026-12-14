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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.HoleMeetsAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.LongPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondCompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.CompleteEdgesPrefix
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The vertex `x₁` has several neighbours on the path

Assume `p₁` is the only neighbour of `x₁` on the path. The two arguments in the complement, the
theorem on the penultimate vertex, the hole lemma and a long prism give a contradiction.

## Main results

* `not_unique_neighbor`: `p₁` is not the only neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- When `p₁` is the only neighbour of `x₁` on `P`, the antipath prefix collapses to `[x₁, x₂, y]`
with `t₀ = 0` and nonedges `x₁x₂`, `x₂y`. -/
private theorem antiPrefix_eq_triple_of_unique_neighbor [Finite V] (hG : InF7 G)
    (s : FirstMissBlocks c) (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (hxonly : ∀ v ∈ c.core.p, G.Adj s.x₁ v → v = c.core.p₁)
    {h1 : 1 < c.core.p.length}
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s))
    {d : ℕ} (hd : d < c.core.p.length) (hd2 : 2 ≤ d)
    (hdy : G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[d]'hd))
    (hybefore : ∀ i (hi : i < c.core.p.length), i < d →
      ¬ G.Adj (s.qY[s.t₀]'s.t₀_lt_length) (c.core.p[i]'hi)) :
    let y := s.qY[s.t₀]'s.t₀_lt_length
    ∃ x₂ ∈ c.X, s.qX = [s.x₁, x₂] ∧ s.t₀ = 0 ∧
      FirstMissBlocks.antiPrefix s = [s.x₁, x₂, y] ∧
      IsPathList Gᶜ [s.x₁, x₂, y] ∧ ¬ G.Adj s.x₁ x₂ ∧ ¬ G.Adj x₂ y := by
  classical
  intro y
  let p₂ := c.core.p[1]'h1
  let C := s.x₁ :: (c.core.p.take (d + 1) ++ [y])
  let D := p₂ :: FirstMissBlocks.antiPrefix s
  have hC := first_neighbor_hole s hxonly d hd hd2 hdy hybefore
  have hD := second_prefix_antihole hG s hfirst hxonly h1 hp₂W
  have hxy := FirstMissBlocks.x₁_adj_missed s
  have hp₂P : p₂ ∈ c.core.p := List.getElem_mem h1
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyP : y ∉ c.core.p := fun hm => c.core.notMem_Y y hm hyY
  have hxp₂ : s.x₁ ≠ p₂ := fun he => FirstMissBlocks.x₁_notMem_path s (he ▸ hp₂P)
  have hyp₂ : y ≠ p₂ := fun he => hyP (he ▸ hp₂P)
  have hxD : s.x₁ ∈ D := List.mem_cons_of_mem _
    (mem_of_head?_eq_some (FirstMissBlocks.isAntipathFrom_antiPrefix s).head?_eq)
  have hyD : y ∈ D := List.mem_cons_of_mem _
    (mem_of_getLast?_eq_some (FirstMissBlocks.isAntipathFrom_antiPrefix s).getLast?_eq)
  have hp₂C : p₂ ∈ C := List.mem_cons_of_mem _
    (List.mem_append_left _ (getElem_mem_take c.core.p h1 (by omega)))
  have hDlen : D.length = 4 := length_eq_four_of_three_shared hG.1 C D hC
    (by simp only [C, List.length_cons, List.length_append, List.length_take]; omega)
    hD s.x₁ y p₂ hxy.ne hxp₂ hyp₂ (by simp [C]) (by simp [C]) hp₂C hxD hyD (by simp [D])
  have hlenEq : s.qX.length + min (s.t₀ + 1) s.qY.length = 3 := by
    simp only [D, FirstMissBlocks.antiPrefix, List.length_cons, List.length_append,
      List.length_take] at hDlen
    omega
  have hs2 : s.qX.length = 2 := by have := s.one_lt_length_qX; have := s.t₀_lt_length; omega
  have ht0 : s.t₀ = 0 := by have := s.one_lt_length_qX; have := s.t₀_lt_length; omega
  obtain ⟨a, x₂, hq⟩ := exists_eq_pair_of_length_eq_two hs2
  have ha : a = s.x₁ := by have hh := s.head?_qX_eq; rw [hq] at hh; simpa using hh
  have hqX : s.qX = [s.x₁, x₂] := by simpa only [ha] using hq
  have hx₂X : x₂ ∈ c.X := (s.mem_qX_iff x₂).mp (by rw [hqX]; simp)
  have htake : s.qY.take (s.t₀ + 1) = [y] := by
    have h0lt : 0 < s.qY.length := by have := s.t₀_lt_length; omega
    have hy0 : s.qY[0]'h0lt = y := by dsimp only [y]; congr 1; omega
    rw [ht0]
    simp [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt, hy0]
  have hprefix : FirstMissBlocks.antiPrefix s = [s.x₁, x₂, y] := by
    rw [FirstMissBlocks.antiPrefix, hqX, htake]; rfl
  have hpref : IsPathList Gᶜ [s.x₁, x₂, y] := by
    rw [← hprefix]; exact (FirstMissBlocks.isAntipathFrom_antiPrefix s).isAntipathList
  have hx₁x₂ : ¬ G.Adj s.x₁ x₂ :=
    ((SimpleGraph.compl_adj G s.x₁ x₂).mp (by simpa using path_adj_succ hpref (i := 0) (by simp))).2
  have hx₂y : ¬ G.Adj x₂ y :=
    ((SimpleGraph.compl_adj G x₂ y).mp (by simpa using path_adj_succ hpref (i := 1) (by simp))).2
  exact ⟨x₂, hx₂X, hqX, ht0, hprefix, hpref, hx₁x₂, hx₂y⟩

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, `p₁` is not the only neighbour of
`x₁` on `P`. -/
theorem not_unique_neighbor [Finite V] (hG : InF7 G) (s : FirstMissBlocks c) (hopt :
    IsOptimalCounterexample c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (hxonly : ∀ v ∈ c.core.p, G.Adj s.x₁ v → v = c.core.p₁) : False := by
  classical
  obtain ⟨h1, hp₂W, hmax⟩ := last_complete_is_second hG s hopt hxonly
  obtain ⟨d, hd, hd2, hdy, hybefore⟩ := exists_first_neighbour_of_missed hG s hfirst
  let p₂ := c.core.p[1]'h1
  let y := s.qY[s.t₀]'s.t₀_lt_length
  obtain ⟨x₂, hx₂X, hqX, ht0, hprefix, hpref, hx₁x₂, hx₂y⟩ :=
    antiPrefix_eq_triple_of_unique_neighbor hG s hfirst hxonly hp₂W hd hd2 hdy hybefore
  have hxy := FirstMissBlocks.x₁_adj_missed s
  have hyY : y ∈ c.Y := (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)
  have hyP : y ∉ c.core.p := fun hm => c.core.notMem_Y y hm hyY
  have hz₁ : G.Adj z s.x₁ := c.vertexComplete_z _ (Or.inl (FirstMissBlocks.x₁_mem s))
  have hz₂ : G.Adj z x₂ := c.vertexComplete_z _ (Or.inl hx₂X)
  have hzy : G.Adj z y := c.vertexComplete_z _ (Or.inr hyY)
  have hnodup : [s.x₁, x₂, y, z].Nodup :=
    (List.nodup_append.mpr ⟨hpref.nodup, List.nodup_singleton z, by
      intro v hv w hw he
      have hvz : v = z := he.trans (List.mem_singleton.mp hw)
      have hvR : v ∈ FirstMissBlocks.antiPrefix s := by rw [hprefix]; exact hv
      exact c.z_notMem_union ((congrArg (fun u => u ∈ c.X ∪ c.Y) hvz).mp
        (FirstMissBlocks.antiPrefix_subset s v hvR))⟩ : ([s.x₁, x₂, y] ++ [z]).Nodup)
  have hW : FirstMissBlocks.missSet s = {x₂} := by
    rw [FirstMissBlocks.missSet_eq_list, hqX, ht0]; ext v; simp
  have hx₁iff : ∀ v ∈ c.core.p, G.Adj s.x₁ v ↔ v = c.core.p₁ := fun v hv =>
    ⟨hxonly v hv, fun he => he ▸ (c.core.vertexComplete_p₁ s.x₁ (FirstMissBlocks.x₁_mem s)).symm⟩
  have hx₂iff : ∀ v ∈ c.core.p, G.Adj x₂ v ↔ v = c.core.p₁ ∨ v = p₂ := by
    intro v hv
    refine ⟨fun ha => ?_, fun h => h.elim (fun he => he ▸ (c.core.vertexComplete_p₁ x₂ hx₂X).symm)
      (fun he => he ▸ (hp₂W x₂ (by rw [hW]; rfl)).symm)⟩
    have hvW : VertexComplete G v (FirstMissBlocks.missSet s) := by
      rw [hW]; intro w hw; have he : w = x₂ := hw; simpa only [he] using ha.symm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hk1 := hmax k hk hvW
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl (getElem_zero_of_head? c.core.isPathFrom.head?_eq hk)
    · exact Or.inr rfl
  exact false_of_long_prism_paths G hG.1.1 c.core.p c.core.p₁ c.core.pₙ
    s.x₁ x₂ y z c.core.isPathFrom h1 (FirstMissBlocks.x₁_notMem_path s) hyP c.core.z_notMem hnodup
    hx₁x₂ hx₂y hxy hz₁ hz₂ hzy hx₁iff hx₂iff c.core.vertexAnticomplete_z d hd hd2 hdy hybefore

end PaperLib.PerfectGraph
