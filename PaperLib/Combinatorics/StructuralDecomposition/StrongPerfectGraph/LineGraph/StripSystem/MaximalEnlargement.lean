/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Enlarging a strip system to a maximal one

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. A strip system `(S', N')` enlarges `(S,
N)` if every vertex of `(S, N)` is a vertex of `(S', N')`, each `S'_{uv}` meets the vertex set of
`(S, N)` exactly in `S_{uv}`, and each `N_v` is contained in `N'_v`. A strip system is maximal if no
strip system with a strictly larger vertex set enlarges it. This file shows that over a finite
vertex type every strip system enlarges to a maximal one.

## Main results

* `IsJStripSystem.exists_maximal_enlargement`: a maximal enlargement exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

private theorem enlarges_refl (S : U → U → Set V) (N : U → Set V) : Enlarges J S N S N :=
  ⟨subset_rfl, fun _ _ huv => Set.inter_eq_left.mpr (strip_subset_vertices huv), fun _ =>
    subset_rfl⟩

private theorem enlarges_trans {S S' S'' : U → U → Set V} {N N' N'' : U → Set V}
    (h₁ : Enlarges J S N S' N') (h₂ : Enlarges J S' N' S'' N'') :
    Enlarges J S N S'' N'' := by
  refine ⟨h₁.subset.trans h₂.subset, fun u v huv => ?_,
    fun v => (h₁.N_subset v).trans (h₂.N_subset v)⟩
  have hkey : S'' u v ∩ stripSystemVertices J S
      = (S'' u v ∩ stripSystemVertices J S') ∩ stripSystemVertices J S := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr h₁.subset]
  rw [hkey, h₂.strip_inter u v huv, h₁.strip_inter u v huv]

/-- Over a finite vertex type, every `J`-strip system is enlarged by some maximal `J`-strip system.
-/
theorem IsJStripSystem.exists_maximal_enlargement [Finite V] {S : U → U → Set V} {N : U → Set V}
    (h : IsJStripSystem G J S N) :
    ∃ (S' : U → U → Set V) (N' : U → Set V),
      IsJStripSystem G J S' N' ∧ Enlarges J S N S' N' ∧ MaximalStripSystem G J S' N' := by
  obtain ⟨⟨S', N'⟩, ⟨hSN', hS'⟩, hmax⟩ := exists_max_nat
    (fun T : (U → U → Set V) × (U → Set V) => IsJStripSystem G J T.1 T.2 ∧ Enlarges J S N T.1 T.2)
    (fun T => (stripSystemVertices J T.1).ncard) (Nat.card V) (fun _ _ => Set.ncard_le_card _)
    ⟨(S, N), h, enlarges_refl S N⟩
  exact ⟨S', N', hSN', hS', fun S'' N'' hSN'' hS'' => Set.eq_of_subset_of_ncard_le hS''.subset
    (hmax (S'', N'') ⟨hSN'', enlarges_trans hS' hS''⟩) (Set.toFinite _)⟩

end PaperLib.PerfectGraph
