/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import Mathlib.Tactic.TypeStar

/-!
# The two final contradictions

In the setting of the proof of the height-two theorem, let `p, q ∈ A`, where `p` is adjacent to `x₀`
and `q` is adjacent to `x₁`. Suppose `x₂` is adjacent to `p` and `q` but to neither `x₀` nor `x₁`.
This file restricts how `y` can attach to `p` and `q`, in two cases. In the first case `x₂` is
`Y \ {y}`-complete, and neither `p` nor `q` is `Y`-complete. If `y` were adjacent to `q`, then
`Y ∪ {p, q}` would catch the triangle `{x₀, x₁, x₂}` in the complement, which is impossible. In the
second case `p` and `q` are `Y \ {y}`-complete, and `x₂` is adjacent to `y`. If `y` missed both `p`
and `q`, then three antipaths would form a long prism in the complement.

## Main results

* `HeightTwoCounterexample.not_adj_hub_of_complete_x2`: the case where `x₂` is `Y \ {y}`-complete
* `HeightTwoCounterexample.adj_hub_or_adj_hub_of_complete`: the case where `p` and `q` are
  `Y \ {y}`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y p q : V} {Y A : Set V}

/-- In the setting of `HeightTwoCounterexample`, let `p, q ∈ A`, where `p` is adjacent to `x₀` and
`q` is adjacent to `x₁`, and neither is `Y`-complete. Suppose `x₂` is `Y \ {y}`-complete, is
adjacent to `p` and `q`, and is adjacent to neither `x₀` nor `x₁`. Then `y` is not adjacent to
`q`. -/
theorem HeightTwoCounterexample.not_adj_hub_of_complete_x2 [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hpA : p ∈ A) (hqA : q ∈ A)
    (h0p : G.Adj x₀ p) (h1q : G.Adj x₁ q) (h2p : G.Adj x₂ p) (h2q : G.Adj x₂ q)
    (h20 : ¬ G.Adj x₂ x₀) (h21 : ¬ G.Adj x₂ x₁) (h2Y : VertexComplete G x₂ (Y \ {y}))
    (hpY : ¬ VertexComplete G p Y) (hqY : ¬ VertexComplete G q Y) : ¬ G.Adj y q := by
  intro hyq
  have h1p := h.not_adj_x1 p hpA h0p
  have h0q : ¬ G.Adj x₀ q := fun h0q => h.not_adj_x1 q hqA h0q h1q
  have hne : ∀ {v w}, v ∉ A → w ∈ A → v ≠ w := fun hv hw => (ne_of_mem_of_not_mem hw hv).symm
  let F : Set V := (Y ∪ {p}) ∪ {q}
  have hF : AnticonnectedSet G F :=
    AnticonnectedSet.union_singleton (h.anticonnected.union_singleton hpY)
      fun hq => hqY (hq.mono Set.subset_union_left)
  have hnotMem : ∀ {v}, v ∉ Y → v ∉ A → v ∉ F := fun hvY hvA hvF =>
    hvF.elim (fun hvF => hvF.elim hvY (hne hvA hpA)) (hne hvA hqA)
  -- The set `F` catches the triangle `{x₀, x₁, x₂}` of the complement.
  have hcatch : Catches Gᶜ F {x₀, x₁, x₂} :=
    catches_of_adj ⟨h.ne_x0_x1, h.not_adj_x0_x1⟩ ⟨h.ne_x0_x2, fun h02 => h20 h02.symm⟩
      ⟨h.ne_x1_x2, fun h12 => h21 h12.symm⟩ hF (hnotMem h.x0_notMem_hub h.x0_notMem)
      (hnotMem h.x1_notMem_hub h.x1_notMem) (hnotMem h.x2_notMem_hub h.x2_notMem)
      ⟨q, Or.inr rfl, hne h.x0_notMem hqA, h0q⟩ ⟨p, Or.inl (Or.inr rfl), hne h.x1_notMem hpA, h1p⟩
      ⟨y, Or.inl (Or.inl h.hub_mem), (ne_of_mem_of_not_mem h.hub_mem h.x2_notMem_hub).symm,
        h.not_adj_of_complete_sdiff h2Y⟩
  -- In the complement, `q` is the only neighbour of `x₀` in `F`, and `p` is that of `x₁`.
  have h0F : ∀ v ∈ F, Gᶜ.Adj x₀ v → v = q := by
    rintro v ((hv | rfl) | hv) hadj
    exacts [(hadj.2 (h.complete_x0 v hv)).elim, (hadj.2 h0p).elim, hv]
  have h1F : ∀ v ∈ F, Gᶜ.Adj x₁ v → v = p := by
    rintro v ((hv | hv) | rfl) hadj
    exacts [(hadj.2 (h.complete_x1 v hv)).elim, hv, (hadj.2 h1q).elim]
  rcases cases_of_catches_of_two_unique_neighbours h.inF7.compl hcatch h0F h1F
      (fun he => h0q (he ▸ h0p)) with hq | hp | ⟨w, hw, hr⟩
  · exact hq.2 h2q
  · exact hp.2 h2p
  · have h2w := hr.adj₃
    have hqw := hr.reflection_adj₁₃
    rcases hw with (hwY | rfl) | rfl
    · obtain rfl : w = y := by_contra fun hwy => h2w.2 (h2Y w ⟨hwY, hwy⟩)
      exact hqw.2 hyq.symm
    · exact h2w.2 h2p
    · exact hqw.ne rfl

/-- Let `Q` be an antipath from `y` to `u` whose internal vertices are adjacent to `r` and `s`. If
`r` is adjacent to `u` but not to `y`, and `s` is adjacent to `y` but not to `u`, then the
nonadjacent pairs between `{r, s}` and `Q` are `ry` and `su`. -/
private theorem compl_adj_iff_of_antipath {Q : List V} {r s u : V} (hQ : IsAntipathFrom G Q y u)
    (hr : ∀ v ∈ interior Q, G.Adj r v) (hs : ∀ v ∈ interior Q, G.Adj s v) (hry : Gᶜ.Adj r y)
    (hsu : Gᶜ.Adj s u) (hru : G.Adj r u) (hsy : G.Adj s y) :
    ∀ t ∈ [r, s], ∀ v ∈ Q, (Gᶜ.Adj t v ↔ t = r ∧ v = y ∨ t = s ∧ v = u) := by
  intro t ht v hv
  constructor
  · intro hadj
    rcases (by simpa using ht : t = r ∨ t = s) with rfl | rfl <;>
      rcases hQ.eq_or_eq_or_mem_interior hv with rfl | rfl | hv
    exacts [Or.inl ⟨rfl, rfl⟩, (hadj.2 hru).elim, (hadj.2 (hr v hv)).elim, (hadj.2 hsy).elim,
      Or.inr ⟨rfl, rfl⟩, (hadj.2 (hs v hv)).elim]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hry, hsu]

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to `y`. Let `p, q ∈ A` be
`Y \ {y}`-complete, where `p` is adjacent to `x₀` and `q` is adjacent to `x₁`. If `x₂` is adjacent
to `p` and `q` but to neither `x₀` nor `x₁`, then `y` is adjacent to `p` or to `q`. Otherwise the
antipaths `p-x₁` and `q-x₀` and an antipath from `y` to `x₂` through `Y` form a long prism in the
complement. -/
theorem HeightTwoCounterexample.adj_hub_or_adj_hub_of_complete
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hpA : p ∈ A) (hqA : q ∈ A)
    (h0p : G.Adj x₀ p) (h1q : G.Adj x₁ q) (h2p : G.Adj x₂ p) (h2q : G.Adj x₂ q)
    (h20 : ¬ G.Adj x₂ x₀) (h21 : ¬ G.Adj x₂ x₁) (h2y : G.Adj x₂ y)
    (hpY : VertexComplete G p (Y \ {y})) (hqY : VertexComplete G q (Y \ {y})) :
    G.Adj y p ∨ G.Adj y q := by
  by_contra! hcon
  obtain ⟨Q, hQ, hQY⟩ :=
    h.anticonnected.exists_antipath_from_mem h.hub_mem h.not_complete_x2
  have hQlen := hQ.three_le_length_of_adj h2y.symm
  have h1p := h.not_adj_x1 p hpA h0p
  have h0q : ¬ G.Adj x₀ q := fun h0q => h.not_adj_x1 q hqA h0q h1q
  have hpy : Gᶜ.Adj p y :=
    ⟨fun he => h.notMem_hub hpA (he ▸ h.hub_mem), fun hpy => hcon.1 hpy.symm⟩
  have hqy : Gᶜ.Adj q y :=
    ⟨fun he => h.notMem_hub hqA (he ▸ h.hub_mem), fun hqy => hcon.2 hqy.symm⟩
  have hp1 : Gᶜ.Adj p x₁ := ⟨ne_of_mem_of_not_mem hpA h.x1_notMem, fun hp1 => h1p hp1.symm⟩
  have hq0 : Gᶜ.Adj q x₀ := ⟨ne_of_mem_of_not_mem hqA h.x0_notMem, fun hq0 => h0q hq0.symm⟩
  have hpq : Gᶜ.Adj p q := ⟨fun he => h0q (he ▸ h0p), h.not_adj hpA hqA h0p h1q⟩
  have h10 : Gᶜ.Adj x₁ x₀ := ⟨h.ne_x0_x1.symm, fun h10 => h.not_adj_x0_x1 h10.symm⟩
  refine h.inF7.not_isLongPrism_compl ⟨_, _, _, isPrism_of_paths hp1.ne hq0.ne h2y.ne'
    (isPathFrom_pair hp1) (isPathFrom_pair hq0) hQ
    (compl_adj_iff_of_antipath (isPathFrom_pair hq0) (by simp [interior]) (by simp [interior]) hpq
      h10 h0p.symm h1q)
    (compl_adj_iff_of_antipath hQ (fun v hv => hpY v (hQY v hv))
      (fun v hv => h.complete_x1 v (hQY v hv).1) hpy ⟨h.ne_x1_x2, fun h12 => h21 h12.symm⟩ h2p.symm
      (h.complete_x1 y h.hub_mem))
    (compl_adj_iff_of_antipath hQ (fun v hv => hqY v (hQY v hv))
      (fun v hv => h.complete_x0 v (hQY v hv).1) hqy ⟨h.ne_x0_x2, fun h02 => h20 h02.symm⟩ h2q.symm
      (h.complete_x0 y h.hub_mem)), 2, ?_⟩
  simp only [Matrix.cons_val, pathLength]
  omega

end PaperLib.PerfectGraph
