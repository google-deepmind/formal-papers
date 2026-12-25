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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.TypeStar

/-!
# All rungs of a strip have the same parity

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. This file states
that for every edge `uv` of `J`, any two `uv`-rungs have lengths of the same parity. Since `J` is
3-connected, some cycle of `J` with at least four vertices passes through `uv`. Choose a rung for
each edge of `J`. These rungs form the line graph of a subdivision `H` of `J`. The part of the cycle
other than `uv` becomes a track of `H`, and the edges of this track form a path `D` of `G`. Every
`uv`-rung closes this path into a hole, which is even since `G` is Berge. So the parity of a
`uv`-rung is the parity of `D`.

## Main results

* `even_pathLength_iff_of_isUVRung`: rungs of one strip have the same parity
* `sum_rung_lengths_modEq`: rung lengths around a cycle
* `odd_sum_rung_lengths_triangle`: rung lengths around a triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {u v : U}

/-- Two adjacent vertices `u` and `v` of a 3-connected graph are the ends of a track with at least
four vertices. This track and the edge `uv` form a cycle. -/
private theorem exists_long_track_of_adj [Finite U] (hJ : J.IsVertexConnected 3) (huv : J.Adj u v) :
    ∃ q, IsTrackFrom J q u v ∧ 4 ≤ q.length := by
  -- join a neighbour of `u` to a different neighbour of `v` by a track that avoids `u` and `v`
  obtain ⟨x, hvx, hxu, -⟩ := hJ.exists_adj_ne_ne v u u
  obtain ⟨y, huy, hyv, hyx⟩ := hJ.exists_adj_ne_ne u v x
  obtain ⟨P, hP, hPS⟩ := ConnectedSet.exists_isTrackFrom
    (hJ.connected_induce_compl_pair u v).preconnected (not_or.mpr ⟨huy.ne', hyv⟩)
    (not_or.mpr ⟨hxu, hvx.ne'⟩)
  have huP : u ∉ P := fun h => hPS u h (Or.inl rfl)
  have hvP : v ∉ u :: P := fun h =>
    (List.mem_cons.mp h).elim huv.ne' fun h => hPS v h (Or.inr rfl)
  refine ⟨_, (hP.cons huy huP).concat hvx.symm hvP, ?_⟩
  have := hP.two_le_length_iff.mpr hyx
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- For every edge `uv` of `J` there is a path `D` of `G` with at least three vertices that avoids
the strip of `uv` and is joined to every `uv`-rung only by its two ends. The first vertex `d` of `D`
is its only vertex adjacent to the vertices of the strip in `N u`, and the last vertex `d'` is its
only vertex adjacent to the vertices of the strip in `N v`. -/
private theorem exists_path_beside_strip [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (huv : J.Adj u v) :
    ∃ D d d', IsPathFrom G D d d' ∧ 3 ≤ D.length ∧ ∀ x ∈ S u v, x ∉ D ∧
      ∀ y ∈ D, (G.Adj x y ↔ (x ∈ N u ∧ y = d) ∨ (x ∈ N v ∧ y = d')) := by
  obtain ⟨R, hR, -⟩ := hSN.exists_rungChoice_meeting ∅
  obtain ⟨W, H, ι, T, φ, hT, -, hN, hTR⟩ := hSN.exists_subdivision_of_rungs hR
  have hS := hT.toSubdivWitness
  obtain ⟨q, hq, hq4⟩ := exists_long_track_of_adj hJ huv
  have hQ := hS.isTrackFrom_expandTracks hq
  have hlen := hq4.trans (hS.length_le_expandTracks hq.isTrackList.isChain)
  -- the expanded track has no edge of the track `T u v`, since they meet only in their ends
  have hoff : ∀ e ∈ trackEdges (expandTracks ι T q), e ∉ trackEdges (T u v) := by
    intro e he heT
    have hends : ∀ w ∈ e, w = ι u ∨ w = ι v := fun w hw =>
      hS.expandTracks_meet_only_ends hq (isTrackFrom_pair huv) (by simp)
        (Or.inl (hq.ends_edge_notMem (by omega))) w (ends_mem_of_mem_trackEdges he hw)
        (by rw [hS.expandTracks_pair huv]; exact ends_mem_of_mem_trackEdges heT hw)
    refine hQ.ends_edge_notMem (by omega) ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := SimpleGraph.Adj.ne (hQ.isTrackList.trackEdges_subset_edgeSet he)
      rcases hends a (Sym2.mem_mk_left a b) with rfl | rfl <;>
        rcases hends b (Sym2.mem_mk_right _ b) with rfl | rfl
      exacts [(hab rfl).elim, he, Sym2.eq_swap ▸ he, (hab rfl).elim]
  refine ⟨_, _, _, trackRung_isPathFrom_ends φ hQ (by omega), ?_, fun x hx => ?_⟩
  · rw [trackRung_length, pathLength]
    omega
  have hnot : ∀ y ∈ trackRung φ _ hQ.isTrackList, y ∉ S u v := by
    intro y hy hyS
    obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hQ.isTrackList).mp hy
    exact hoff e heq ((hTR u v huv ⟨e, he⟩).mpr
      (hR.mem_of_mem_strip hSN (φ ⟨e, he⟩).property huv hyS))
  refine ⟨fun h => hnot x h hx, fun y hy => ?_⟩
  obtain ⟨a, b, hab, hyR⟩ := mem_rungUnion.mp (trackRung_subset_K φ _ hQ.isTrackList y hy)
  have hyS := (hR.isUVRung a b hab).mem_strip y hyR
  have hyN : ∀ c, y ∈ N c ↔ y ∈ vertexStar φ (ι c) := by
    intro c
    obtain ⟨e, he, -, rfl⟩ := (mem_trackRung_iff φ hQ.isTrackList).mp hy
    rw [apply_mem_vertexStar_iff he]
    exact (hN c ⟨e, he⟩).symm
  rw [hSN.adj_iff_exists_mem_N_of_ne_edges huv hab
    (fun h => hnot y hy (hSN.strip_congr huv h ▸ hyS)) hx hyS,
    ← mem_star_iff_eq_firstRungVertex hQ (by omega) hy, ← hyN,
    ← mem_star_iff_eq_lastRungVertex hQ (by omega) hy, ← hyN]
  constructor
  · rintro ⟨c, hxc, hyc⟩
    rcases hSN.eq_or_eq_of_mem_strip_of_mem_N huv hx hxc with rfl | rfl
    exacts [Or.inl ⟨hxc, hyc⟩, Or.inr ⟨hxc, hyc⟩]
  · rintro (h | h)
    exacts [⟨u, h⟩, ⟨v, h⟩]

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Then for
every edge `uv` of `J`, any two `uv`-rungs `R` and `R'` have lengths of the same parity. This is
statement 8.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem even_pathLength_iff_of_isUVRung [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) {R R' : List V} (hR : IsUVRung G J S N u v R)
    (hR' : IsUVRung G J S N u v R') : Even (pathLength R) ↔ Even (pathLength R') := by
  obtain ⟨D, d, d', hD, hlen, hDS⟩ := exists_path_beside_strip hJ hSN (hR.adj)
  have key : ∀ {Q}, IsUVRung G J S N u v Q → (Even (pathLength Q) ↔ Even (pathLength D)) := by
    intro Q hQ
    obtain ⟨s, t, hp, hs, ht⟩ := hQ.exists_isPathFrom
    refine even_pathLength_iff_of_ends_joined hG hp hD
      (fun x hx => (hDS x (hQ.mem_strip x hx)).1) (fun x hx y hy => ?_) ?_
    · rw [(hDS x (hQ.mem_strip x hx)).2 y hy, hs x hx, ht x hx]
    · have := List.length_pos_of_ne_nil (hQ.ne_nil)
      omega
  exact (key hR).trans (key hR').symm

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Let `R` give
a rung for every edge of `J`. Then the total length of the rungs around a cycle of `J` has the same
parity as the length of the cycle. This holds for the special rungs in the definition of a strip
system, and all other rungs have the same parity. -/
theorem sum_rung_lengths_modEq [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) {R : U → U → List V}
    (hR : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v)) {c : List U} (hlen : 3 ≤ c.length)
    (hnd : c.Nodup) (hadj : ∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) :
    ((c.zip (c.rotate 1)).map fun p => pathLength (R p.1 p.2)).sum ≡ c.length [MOD 2] := by
  obtain ⟨R₀, hR₀, hcycle⟩ := IsJStripSystem.exists_special_rungs hSN
  refine (Nat.ModEq.listSum_map fun p hp => ?_).trans (hcycle c hlen hnd hadj)
  have h := even_pathLength_iff_of_isUVRung hG hJ hSN (hR _ _ (hadj p hp)) (hR₀ _ _ (hadj p hp))
  rw [Nat.even_iff, Nat.even_iff] at h
  rw [Nat.ModEq]
  omega

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Then the
lengths of the three rungs around a triangle `abc` of `J` have odd sum. -/
theorem odd_sum_rung_lengths_triangle [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) {R : U → U → List V}
    (hR : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v)) {a b c : U} (hab : J.Adj a b)
    (hbc : J.Adj b c) (hca : J.Adj c a) :
    Odd (pathLength (R a b) + pathLength (R b c) + pathLength (R c a)) := by
  have h := sum_rung_lengths_modEq hG hJ hSN hR (c := [a, b, c]) (by simp)
    (by simp [hab.ne, hbc.ne, hca.ne']) (by simp [hab, hbc, hca])
  rw [Nat.odd_iff, add_assoc]
  simpa [Nat.ModEq] using h

end PaperLib.PerfectGraph
