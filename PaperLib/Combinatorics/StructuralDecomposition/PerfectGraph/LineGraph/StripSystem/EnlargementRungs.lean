/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.MaximalEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Rungs survive enlarging a strip system

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. A strip system `(S, N)` enlarges `(S₀,
N₀)` if its vertex set is larger, it agrees with `S₀` on the old vertices, and each `N_v` grows.
This file shows that every rung of the small system is a rung of the large one when `J` is
3-connected. So a choice of rungs forms the same line graph in both systems, and a nondegenerate
system stays nondegenerate after enlargement. It also shows that a strip whose rungs all have the
same vertex set has not grown.

## Main results

* `nondegenerateStripSystem_of_enlarges`: nondegeneracy is kept
* `strip_eq_of_unique_rung`: strips with one rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S₀ S : U → U → Set V} {N₀ N : U → Set V}

/-! ## Elementary consequences of `Enlarges` -/

/-- An enlargement only grows the strips. -/
private theorem strip_subset (hE : Enlarges J S₀ N₀ S N) {u v : U} (huv : J.Adj u v) :
    S₀ u v ⊆ S u v := by
  intro x hx
  rw [← hE.2.1 u v huv] at hx
  exact hx.1

/-- An enlargement only grows the neighbourhood sets. -/
private theorem N_subset (hE : Enlarges J S₀ N₀ S N) (u : U) : N₀ u ⊆ N u := hE.2.2 u

/-- An enlargement only grows `N_{uv}`. -/
private theorem Nuv_subset (hE : Enlarges J S₀ N₀ S N) {u v : U} (huv : J.Adj u v) :
    stripSystemNuv S₀ N₀ u v ⊆ stripSystemNuv S N u v :=
  fun _ hx => ⟨N_subset hE u hx.1, strip_subset hE huv hx.2⟩

/-- A vertex of the small system that lands in an *enlarged* strip was already in the
corresponding small strip. -/
private theorem mem_strip_of_mem (hE : Enlarges J S₀ N₀ S N) {u v : U} (huv : J.Adj u v) {x : V}
    (hxV : x ∈ stripSystemVertices J S₀) (hx : x ∈ S u v) : x ∈ S₀ u v := by
  rw [← hE.2.1 u v huv]
  exact ⟨hx, hxV⟩

/-! ## `J` is 3-connected, so every vertex has a second neighbour -/

/-- In a 3-connected graph, every vertex has a neighbour different from any prescribed vertex.
(Used to produce the edge `uw` with `w ≠ v` in the proof below.) -/
private theorem exists_adj_ne [Finite U] (hJ : IsKConnected J 3) (u v : U) :
    ∃ w : U, J.Adj u w ∧ w ≠ v := by
  have := Fintype.ofFinite U
  have h3 : 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ u
  obtain ⟨w, hw, hwv⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet u) (by omega) v
  exact ⟨w, hw, hwv⟩

/-! ## The transport lemma -/

/-- **Rungs survive an enlargement.** -/
private theorem isUVRung_of_enlarges (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) {u v : U} {R : List V}
    (hwu : ∃ w : U, J.Adj u w ∧ w ≠ v) (hwv : ∃ w : U, J.Adj v w ∧ w ≠ u)
    (hR : IsUVRung G J S₀ N₀ u v R) : IsUVRung G J S N u v R := by
  obtain ⟨huv, s, t, hp, hsub₀, hs₀, ht₀⟩ := hR
  -- The key step, stated once and used at both ends of the rung.
  have key : ∀ (a b : U), J.Adj a b → (∃ w : U, J.Adj a w ∧ w ≠ b) →
      ∀ x ∈ R, (∀ y ∈ R, y ∈ S₀ a b) → x ∈ N a → x ∈ N₀ a := by
    rintro a b hab ⟨w, haw, hwb⟩ x hx hsubab hxN
    -- the small system's `w`-strip already has a `u`-end `z ∈ N₀_{aw}`
    obtain ⟨z, hzN₀, hzS₀⟩ := stripSystemNuv_nonempty h₀ haw
    have hzN : z ∈ N a := N_subset hE a hzN₀
    have hzS : z ∈ S a w := strip_subset hE haw hzS₀
    have hxS : x ∈ S a b := strip_subset hE hab (hsubab x hx)
    -- the big system: `N_a ∩ S_{ab}` is complete to `N_a ∩ S_{aw}`
    have hadj : G.Adj x z :=
      stripSystemNuv_complete h hab haw (Ne.symm hwb) ⟨hxN, hxS⟩ ⟨hzN, hzS⟩
    -- the small system: there are no other edges between `S₀_{ab}` and `S₀_{aw}`
    exact (mem_N_of_adj h₀ hab haw (Ne.symm hwb) (hsubab x hx) hzS₀ hadj).1
  refine ⟨huv, s, t, hp, fun x hx => strip_subset hE huv (hsub₀ x hx), fun x hx => ?_,
    fun x hx => ?_⟩
  · constructor
    · intro hxN
      exact (hs₀ x hx).mp (key u v huv hwu x hx hsub₀ hxN)
    · rintro rfl
      exact N_subset hE u ((hs₀ x hx).mpr rfl)
  · constructor
    · intro hxN
      have hsub₀' : ∀ y ∈ R, y ∈ S₀ v u := by
        intro y hy
        rw [← strip_symm h₀ huv]
        exact hsub₀ y hy
      exact (ht₀ x hx).mp (key v u huv.symm hwv x hx hsub₀' hxN)
    · rintro rfl
      exact N_subset hE v ((ht₀ x hx).mpr rfl)

/-- If `J` is 3-connected and `(S, N)` enlarges `(S₀, N₀)`, then every `uv`-rung of `(S₀, N₀)` is a
`uv`-rung of `(S, N)`. -/
theorem isUVRung_of_enlarges_of_threeConnected [Finite U] (hJ : IsKConnected J 3)
    (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) {u v : U} {R : List V}
    (hR : IsUVRung G J S₀ N₀ u v R) : IsUVRung G J S N u v R :=
  isUVRung_of_enlarges h₀ h hE (exists_adj_ne hJ u v) (exists_adj_ne hJ v u) hR

/-! ## Consequences -/

/-- If `(S, N)` enlarges `(S₀, N₀)` and `J` is 3-connected, then a choice of rungs of `(S₀, N₀)`
that forms a line graph forms the same line graph for `(S, N)`. -/
theorem formsLineGraph_of_enlarges [Finite U] {W : Type*} {H : SimpleGraph W}
    {R : U → U → List V} (hJ : IsKConnected J 3)
    (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) (hF : FormsLineGraph G J S₀ N₀ R H) :
    FormsLineGraph G J S N R H :=
  ⟨fun u v huv => isUVRung_of_enlarges_of_threeConnected hJ h₀ h hE (hF.1 u v huv), hF.2⟩

/-- If `J` is 3-connected, `(S, N)` enlarges `(S₀, N₀)`, and `(S₀, N₀)` is nondegenerate, then `(S,
N)` is nondegenerate. -/
theorem nondegenerateStripSystem_of_enlarges [Finite U] (hJ : IsKConnected J 3)
    (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) (hnd : NondegenerateStripSystem G J S₀ N₀) :
    NondegenerateStripSystem G J S N := by
  have := Fintype.ofFinite U
  obtain ⟨n, H, R, hF, hndeg⟩ := hnd
  exact ⟨n, H, R, formsLineGraph_of_enlarges hJ h₀ h hE hF, hndeg⟩

/-- Let `(S, N)` enlarge `(S₀, N₀)`, and let `R` be a `uv`-rung of the small system with vertex set
`S₀_{uv}`. If every `uv`-rung of the large system has the same vertex set as `R`, then `S_{uv} =
S₀_{uv}`, since every vertex of a strip lies on a rung. -/
theorem strip_eq_of_unique_rung [Finite U]
    (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) {u v : U} (huv : J.Adj u v) {R : List V}
    (hRS : S₀ u v = {x : V | x ∈ R})
    (huniq : ∀ R' : List V, IsUVRung G J S N u v R' → {x : V | x ∈ R'} = {x : V | x ∈ R}) :
    S u v = S₀ u v := by
  have := Fintype.ofFinite U
  refine Set.Subset.antisymm (fun x hx => ?_) (strip_subset hE huv)
  obtain ⟨R', hR', hxR'⟩ := exists_uvRung_of_mem_strip h huv hx
  have : x ∈ ({x : V | x ∈ R} : Set V) := by rw [← huniq R' hR']; exact hxR'
  rw [hRS]
  exact this

end PaperLib.PerfectGraph
