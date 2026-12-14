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

## Main definitions

* `Enlarges`: one strip system enlarges another

## Main results

* `exists_maximal_enlargement`: a maximal enlargement exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- `(S', N')` enlarges `(S, N)`: every vertex of `(S, N)` is a vertex of `(S', N')`, for every edge
`uv` of `J` the strip `S'_{uv}` meets the vertex set of `(S, N)` exactly in `S_{uv}`, and `N_v ⊆
N'_v` for every vertex `v`. The relation is not strict. -/
@[expose] def Enlarges (J : SimpleGraph U) (S : U → U → Set V) (N : U → Set V)
    (S' : U → U → Set V) (N' : U → Set V) : Prop :=
  stripSystemVertices J S ⊆ stripSystemVertices J S' ∧
  (∀ u v : U, J.Adj u v → S' u v ∩ stripSystemVertices J S = S u v) ∧
  (∀ v : U, N v ⊆ N' v)

private theorem strip_subset_vertices {S : U → U → Set V} {u v : U} (huv : J.Adj u v) :
    S u v ⊆ stripSystemVertices J S := by
  intro x hx
  simp only [stripSystemVertices, Set.mem_iUnion]
  exact ⟨u, v, huv, hx⟩

private theorem enlarges_refl (S : U → U → Set V) (N : U → Set V) : Enlarges J S N S N :=
  ⟨subset_rfl, fun _ _ huv => Set.inter_eq_left.mpr (strip_subset_vertices huv), fun _ =>
    subset_rfl⟩

private theorem enlarges_trans {S S' S'' : U → U → Set V} {N N' N'' : U → Set V}
    (h₁ : Enlarges J S N S' N') (h₂ : Enlarges J S' N' S'' N'') :
    Enlarges J S N S'' N'' := by
  refine ⟨h₁.1.trans h₂.1, fun u v huv => ?_, fun v => (h₁.2.2 v).trans (h₂.2.2 v)⟩
  have hkey : S'' u v ∩ stripSystemVertices J S
      = (S'' u v ∩ stripSystemVertices J S') ∩ stripSystemVertices J S := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr h₁.1]
  rw [hkey, h₂.2.1 u v huv, h₁.2.1 u v huv]

/-- Over a finite vertex type, every `J`-strip system is enlarged by some maximal `J`-strip system.
-/
theorem exists_maximal_enlargement [Finite V] {S : U → U → Set V} {N : U → Set V}
    (h : IsJStripSystem G J S N) :
    ∃ (S' : U → U → Set V) (N' : U → Set V),
      IsJStripSystem G J S' N' ∧ Enlarges J S N S' N' ∧ MaximalStripSystem G J S' N' := by
  have := Fintype.ofFinite V
  classical
  set T : Set ℕ :=
    {n | ∃ (S' : U → U → Set V) (N' : U → Set V),
        IsJStripSystem G J S' N' ∧ Enlarges J S N S' N' ∧
        (stripSystemVertices J S').ncard = n} with hT
  have hTne : T.Nonempty := ⟨_, S, N, h, enlarges_refl S N, rfl⟩
  have hTbdd : BddAbove T := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨S', N', -, -, rfl⟩
    calc (stripSystemVertices J S').ncard
        ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  obtain ⟨S', N', hSN', hext', hcard'⟩ : sSup T ∈ T := Nat.sSup_mem hTne hTbdd
  refine ⟨S', N', hSN', hext', ?_⟩
  rintro ⟨S'', N'', hSN'', hlt, hinter, hNsub⟩
  have hext'' : Enlarges J S N S'' N'' :=
    enlarges_trans hext' ⟨hlt.subset, hinter, hNsub⟩
  have hmem : (stripSystemVertices J S'').ncard ∈ T := ⟨S'', N'', hSN'', hext'', rfl⟩
  have hle : (stripSystemVertices J S'').ncard ≤ sSup T := le_csSup hTbdd hmem
  have hgt : (stripSystemVertices J S').ncard < (stripSystemVertices J S'').ncard :=
    Set.ncard_lt_ncard hlt (Set.toFinite _)
  omega

end PaperLib.PerfectGraph
