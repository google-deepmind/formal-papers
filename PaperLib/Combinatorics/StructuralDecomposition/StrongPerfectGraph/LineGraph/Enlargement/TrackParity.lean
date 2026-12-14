/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.TwoTrackHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The parity of the new track

Let `D` be `H` with a new track `p` between `a` and `b`, and let `r` be an old track from `a` to `b`
of length at least three. The two tracks give a hole in the line graph, so in a Berge graph their
lengths have the same parity. This file shows that `p` is even exactly when `a` and `b` get the same
colour in a two-colouring of `H`.

## Main results

* `even_trackLength_iff_of_branchExtension`: the parity of the new track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge, let `D` be `H` with a new track `p` between nonadjacent `a` and `b`, and let
`r` be a track of `H` from `a` to `b` of length at least three. If `L(D)` is isomorphic to an
induced subgraph of `G` and `col` is a two-colouring of `H`, then `p` is even exactly when `a` and
`b` have the same colour. -/
theorem even_trackLength_iff_of_branchExtension {V W Z : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {H : SimpleGraph W} {D : SimpleGraph Z} {a b : W}
    {rho : W → Z} {p : List Z} {r : List W}
    (hext : IsBranchExtension H a b D rho p) (hnadj : ¬ H.Adj a b)
    (hr : IsTrackFrom H r a b) (hrlen : 3 ≤ trackLength r)
    {K : Set V} (φ : D.lineGraph ≃g G.induce K) (col : H.Coloring Bool) :
    Even (trackLength p) ↔ col a = col b := by
  have hrD : IsTrackFrom D (r.map rho) (rho a) (rho b) := by
    refine ⟨⟨?_, hr.nodup.map hext.inj, ?_⟩, ?_, ?_⟩
    · intro hn
      exact hr.ne_nil (List.map_eq_nil_iff.mp hn)
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using hext.map_adj _ _ (hr.adj i hi)
    · simp only [List.head?_map, hr.head?_eq, Option.map_some]
    · simp only [List.getLast?_map, hr.getLast?_eq, Option.map_some]
  have hmeet : ∀ z ∈ p, z ∈ r.map rho → z = rho a ∨ z = rho b := by
    intro z hz hzr
    apply mem_ends_of_mem hext.track.2.1 hext.track.2.2 hz
    intro hzi
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hzr
    exact hext.notMem_range z hzi ⟨w, hw⟩
  have edge_vertex : ∀ {l : List Z} {e : Sym2 Z}, e ∈ trackEdges l →
      ∀ z ∈ e, z ∈ l := by
    rintro l e ⟨i, hi, rfl⟩ z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact List.getElem_mem _
  have hdisj : Disjoint (trackEdges p) (trackEdges (r.map rho)) := by
    rw [Set.disjoint_left, trackEdges_map]
    rintro e hep ⟨f, hfr, hfe⟩
    induction f using Sym2.ind with
    | _ u v =>
      have heq : s(rho u, rho v) = e := hfe
      have hfr' : H.Adj u v := by
        obtain ⟨i, hi, he⟩ := hfr
        rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
          exact hr.adj i hi
        · rw [hu, hv]
          exact (hr.adj i hi).symm
      have hu : rho u = rho a ∨ rho u = rho b :=
        hmeet (rho u) (edge_vertex hep _ (heq ▸ Sym2.mem_mk_left _ _))
          (edge_vertex (show e ∈ trackEdges (r.map rho) by
            rw [trackEdges_map]; exact ⟨s(u, v), hfr, hfe⟩) _
            (heq ▸ Sym2.mem_mk_left _ _))
      have hv : rho v = rho a ∨ rho v = rho b :=
        hmeet (rho v) (edge_vertex hep _ (heq ▸ Sym2.mem_mk_right _ _))
          (edge_vertex (show e ∈ trackEdges (r.map rho) by
            rw [trackEdges_map]; exact ⟨s(u, v), hfr, hfe⟩) _
            (heq ▸ Sym2.mem_mk_right _ _))
      have hu' : u = a ∨ u = b := hu.imp (fun h => hext.inj h) (fun h => hext.inj h)
      have hv' : v = a ∨ v = b := hv.imp (fun h => hext.inj h) (fun h => hext.inj h)
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact H.irrefl hfr'
      · exact hnadj hfr'
      · exact hnadj hfr'.symm
      · exact H.irrefl hfr'
  have hp2 := hext.length
  have hr2 : 2 ≤ (r.map rho).length := by
    simp only [List.length_map]
    dsimp only [trackLength] at hrlen
    omega
  have hsum := even_trackLength_add_of_common_ends hG φ hext.track hrD hp2 hr2
    hdisj hmeet (by simp only [trackLength, List.length_map] at *; omega)
  have hsame : Even (trackLength p) ↔ Even (trackLength r) := by
    simp only [Nat.even_iff, trackLength, List.length_map] at hsum ⊢
    omega
  exact hsame.trans (even_trackLength_iff col hr)

end PaperLib.PerfectGraph
