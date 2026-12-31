/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.RungSuffix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StripEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# A major vertex on a minimal crossing path

Let `f₁-⋯-f_k` be a minimal path outside a maximal staircase that crosses from the side of `A`, and
suppose `f₁` is not complete to `A`. This file shows that some vertex of the path is major. There is
a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `f₁` has a neighbour in `R₁ \ {b₁}` and misses `a₂`. The two
rungs and the banister form a prism, and the path has nonlocal attachments to it. If no vertex is
major, then the theorem on nonlocal attachments gives a path `q` of one of four kinds. No vertex of
the path sees `a₂`. So `q` is a new rung, or a path from two triangle vertices to the third path of
the prism, and then the staircase is not maximal or the path is not minimal.

## Main results

* `MinimalCrossingPath.exists_major`: a major vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ f : List V} {f₁ fk : V}

/-- In a Berge graph with no appearance of `K₄`, let `f` be a minimal path outside a maximal
staircase that crosses from the side of `A`. If its first vertex is not complete to `A`, then some
vertex of `f` is major for the staircase. -/
theorem MinimalCrossingPath.exists_major (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))) (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (h : MinimalCrossingPath G A C B a₀ R₀ b₀ f f₁ fk) (hf₁ : ¬ VertexComplete G f₁ A) :
    ∃ w ∈ f, MajorForStaircase G A C B R₀ w := by
  by_contra! hmaj
  have hban := hK.isBanister
  have ha₀ := hban.first_mem
  obtain ⟨hf₁f, hfkf⟩ := h.isPathFrom.ends_mem
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, ⟨y, hy, hyb, hfy⟩, hfa₂⟩ :=
    hK.stepConnected.exists_step_adj_left ((h.adj_left_iff f₁ hf₁f).2 rfl) hf₁
  obtain ⟨r, hr, hra, hfr⟩ := (h.adj_banister_iff fk hfkf).2 rfl
  have hR₁ := hstep.rung₁
  have hR₂ := hstep.rung₂
  have ha₂ : ∀ x ∈ f, ¬ G.Adj x a₂ := fun x hx hxa =>
    hfa₂ ((h.adj_left_iff x hx).1 ⟨a₂, Or.inl hR₂.left_mem, hxa⟩ ▸ hxa)
  have hprism := hban.isPrism hstep
  have hfR : ∀ x ∈ f, ∀ l, x ∉ ![R₀, R₁, R₂] l := fun x hx => hstep.notMem_prism (h.notMem x hx)
  -- A major vertex for the prism misses `a₂`, so it sees `a₀` and `a₁` and is major.
  have hmaj' : ∀ x ∈ f, ¬ MajorForPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] x := fun x hx hx' =>
    hmaj x hx ⟨h.notMem x hx,
      ⟨a₁, hR₁.left_mem, (hx'.adj_a (i := 1) (j := 2) (by decide)).resolve_right (ha₂ x hx)⟩,
      (hx'.adj_b (i := 1) (j := 2) (by decide)).elim (fun hb => ⟨b₁, hR₁.right_mem, hb⟩)
        (fun hb => ⟨b₂, hR₂.right_mem, hb⟩),
      a₀, ha₀, (hx'.adj_a (i := 0) (j := 2) (by decide)).resolve_right (ha₂ x hx)⟩
  obtain ⟨q, s, t, hq, hqf, hout⟩ := exists_attached_path (F := {x | x ∈ f}) hG hprism hfR
    h.isPathFrom.isPathList.connectedSet_setOf_mem hmaj'
    (hprism.not_localForPrism (i := 1) (j := 0) (by decide) hy ⟨f₁, hf₁f, hfy⟩ hr ⟨fk, hfkf, hfr⟩
      fun hyr => ((hprism.adj_iff (i := 1) (j := 0) (by decide) hy hr).mp hyr).elim
        (fun h => hra h.2) fun h => hyb h.1)
  obtain ⟨hs, ht⟩ := hq.ends_mem
  have hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀ := fun x hx => h.notMem x (hqf x hx)
  rcases hout with hout | ⟨hst, I, hI, hadj⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact hK4 (hout.exists_appearance hG ⟨hprism, hq, fun x hx => hfR x (hqf x hx)⟩
      (hmaj' s (hqf s hs)))
  · -- The path `q` is a new rung.
    have h2 : (2 : Fin 3) ∉ I := fun h2 => ha₂ s (hqf s hs)
      ((hadj s hs 2 a₂ hR₂.first_mem).mpr ⟨h2, Or.inl ⟨rfl, rfl⟩⟩)
    have hI' : ∀ l : Fin 3, l ≠ 2 → l ∈ I := by
      intro l hl
      obtain ⟨i, hi, j, hj, hij⟩ := hI
      have hi2 : i ≠ 2 := fun he => h2 (he ▸ hi)
      have hj2 : j ≠ 2 := fun he => h2 (he ▸ hj)
      obtain rfl | rfl : l = i ∨ l = j := by omega
      exacts [hi, hj]
    exact hK.false_of_new_rung hR₁ hq hst (fun x hx hxS => absurd (Or.inr hxS) (hqout x hx)) hs
      (fun h => hqout s hs (Or.inr h)) (fun x hx => hfR x (hqf x hx) 1)
      (fun x hx y hy => (hadj x hx 1 y hy).trans (and_iff_right (hI' 1 (by decide))))
      fun x hx _ => ⟨hfR x (hqf x hx) 0,
        fun y hy => (hadj x hx 0 y hy).trans (and_iff_right (hI' 0 (by decide)))⟩
  · obtain rfl := hK.eq_zero_of_joinsTriangleToRung hstep hq hqout hm
    exact ha₂ s (hqf s hs) (hm.adj (l := 2) (by decide))
  · -- The path `q` crosses from the side of `B`, so it is all of `f`.
    obtain rfl := hK.eq_zero_of_joinsTriangleToRung_right hstep hq hqout hm
    have hall := h.minimal {x | x ∈ q} (fun x hx => hqf x hx)
      hq.isPathList.connectedSet_setOf_mem (Or.inr
        ⟨⟨s, hs, b₁, Or.inl hR₁.right_mem, hm.adj (l := 1) (by decide)⟩, t, ht, hm.exists_adj⟩)
    rcases hm.eq_of_adj (hall f₁ hf₁f) (l := 1) hy
      (fun he => hprism.disjoint (i := 1) (j := 0) (by decide) hy (he ▸ hprism.b_mem 0)) hfy with
      ⟨-, -, hyb'⟩ | ⟨-, h⟩
    exacts [hyb hyb', absurd h (by decide)]

end PaperLib.PerfectGraph
