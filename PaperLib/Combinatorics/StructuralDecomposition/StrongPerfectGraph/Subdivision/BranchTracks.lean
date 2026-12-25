/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Branches of a subdivision are its tracks

When a graph `J` with minimum degree at least three is subdivided into `H`, each edge of `J` becomes
a track of `H`. This file shows that the branches of `H` are exactly these tracks, up to reversal.

For one direction, a track whose ends are branch-vertices and whose interior has none is a branch.
For the other, the edges of a branch all lie on the same subdividing track, since two different
tracks meet only in branch-vertices. A track is determined by its ends and its edges, so a branch is
determined by its two ends.

## Main results

* `IsBranch.incidenceSet_subset_trackEdges`: every edge at an internal vertex of a branch lies on
  the branch
* `IsBranch.notMem_track_of_last_notMem`: a track that misses an end of a branch misses its interior
* `isBranch_pair`: an edge between branch-vertices is a branch
* `isBranch_of_isSubdivisionWith`: every subdividing track is a branch
* `IsSubdivisionWith.length_track_eq_two_of_adj`: an edge between branch-vertices is a whole track
* `IsSubdivisionWith.exists_eq_track_of_isBranch`: every branch is a subdividing track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Every edge at an interior vertex of a branch is an edge of the branch. A third edge there would
make the vertex a branch-vertex. -/
theorem IsBranch.incidenceSet_subset_trackEdges {q : List W} (hq : IsBranch H q) {w : W}
    (hw : w ∈ interior q) : H.incidenceSet w ⊆ trackEdges q := by
  rintro f ⟨hf, hwf⟩
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hwf
  obtain ⟨x, y, hxy, h⟩ := exists_two_neighbours_of_mem_interior hq.isTrackList.nodup hw
  rw [h z]
  by_contra! hz
  exact hq.notMem_branchVertices w hw (mem_branchVertices_of_three_adj hf
    (hq.isTrackList.trackEdges_subset_edgeSet ((h x).mpr (Or.inl rfl)))
    (hq.isTrackList.trackEdges_subset_edgeSet ((h y).mpr (Or.inr rfl))) hz.1 hz.2 hxy)

/-- An edge that is not on a branch has no end in the interior of the branch. -/
theorem IsBranch.notMem_interior {q : List W} (hq : IsBranch H q) {e : Sym2 W} (he : e ∈ H.edgeSet)
    (heq : e ∉ trackEdges q) {w : W} (hw : w ∈ e) : w ∉ interior q := fun hint =>
  heq (hq.incidenceSet_subset_trackEdges hint ⟨he, hw⟩)

/-- Let `q` be a branch from `a` to `b`, and let `D` be a track whose ends are not interior vertices
of `q`. If `D` misses `b`, then `D` misses the interior of `q`. Otherwise `D` would follow `q` from
an interior vertex to `b`, since all edges at the interior vertices lie on `q`. -/
theorem IsBranch.notMem_track_of_last_notMem {q D : List W} (hq : IsBranch H q) {a b c d : W}
    (hqe : IsTrackFrom H q a b) (hD : IsTrackFrom H D c d) (hc : c ∉ interior q)
    (hd : d ∉ interior q) (hb : b ∉ D) : ∀ x ∈ interior q, x ∉ D := by
  intro x hxq hxD
  -- the part `R` of `q` from `x` to `b` has an edge `yz` that leaves `D`
  obtain ⟨A, R, hA, hR, hAR, -, -, hmem⟩ := hqe.exists_split (interior_subset hxq)
  obtain ⟨y, hy, hyD, z, -, hzD, hyz⟩ := (hR.reachableIn (X := {w | w ∈ R}) fun _ h =>
    h).exists_adj_of_mem_of_notMem (C := {w | w ∈ D}) hxD hb
  have hyq : y ∈ interior q := by
    rcases hqe.eq_or_eq_or_mem_interior ((hmem y).mpr (Or.inr hy)) with rfl | rfl | h
    · exact (((mem_interior_iff_of_nodup hqe.nodup hqe.head?_eq hqe.getLast?_eq).mp hxq).2.1
        (hAR y (List.mem_of_mem_head? hA.head?_eq) hy).symm).elim
    · exact (hb hyD).elim
    · exact h
  -- so `y` is an internal vertex of `D`, and it has two more neighbours on `D`
  have hyD' : y ∈ interior D := by
    rcases hD.eq_or_eq_or_mem_interior hyD with rfl | rfl | h
    exacts [(hc hyq).elim, (hd hyq).elim, h]
  obtain ⟨u, v, huv, h⟩ := exists_two_neighbours_of_mem_interior hD.nodup hyD'
  have hu := (h u).mpr (Or.inl rfl)
  have hv := (h v).mpr (Or.inr rfl)
  have hDH := hD.isTrackList.trackEdges_subset_edgeSet
  exact hq.notMem_branchVertices y hyq (mem_branchVertices_of_three_adj (hDH hu) (hDH hv) hyz huv
    (fun h => hzD (h ▸ (mem_of_mem_trackEdges hu).2))
    fun h => hzD (h ▸ (mem_of_mem_trackEdges hv).2))

/-! ### Tracks between branch-vertices are branches -/

/-- A track between two branch-vertices with no internal branch-vertex is a branch. A longer such
track would have one of the two ends as an internal vertex. -/
private theorem isBranch_of_ends_branch {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) (hab : a ≠ b) (hint : ∀ w ∈ interior q, w ∉ branchVertices H)
    (ha : a ∈ branchVertices H) (hb : b ∈ branchVertices H) : IsBranch H q := by
  refine ⟨hq.isTrackList, hint, fun q' hq' hint' hsub hverts => ?_⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, IsTrackFrom H q' x y :=
    ⟨_, _, hq'.isTrackFrom (List.length_pos_of_ne_nil hq'.ne_nil)⟩
  have ha' := hxy.eq_or_eq_of_notMem_interior (hverts a (List.mem_of_mem_head? hq.head?_eq))
    fun h => hint' a h ha
  have hb' := hxy.eq_or_eq_of_notMem_interior (hverts b (List.mem_of_getLast? hq.getLast?_eq))
    fun h => hint' b h hb
  rcases ha' with rfl | rfl
  · obtain rfl : b = y := hb'.resolve_left hab.symm
    rw [hq.eq_of_trackEdges_subset hxy hsub]
  · obtain rfl : b = x := hb'.resolve_right hab.symm
    rw [← trackEdges_reverse q'] at hsub ⊢
    rw [hq.eq_of_trackEdges_subset hxy.reverse hsub]

/-- An edge joining two branch-vertices is a branch. -/
theorem isBranch_pair {u v : W} (h : H.Adj u v)
    (hu : u ∈ branchVertices H) (hv : v ∈ branchVertices H) : IsBranch H [u, v] :=
  isBranch_of_ends_branch (isTrackFrom_pair h) h.ne (by simp [interior]) hu hv

/-- If every vertex of `J` has degree at least three, then every subdividing track of a subdivision
of `J` is a branch. -/
theorem isBranch_of_isSubdivisionWith (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard)
    (hS : IsSubdivisionWith J H ι T) {u v : U} (huv : J.Adj u v) : IsBranch H (T u v) :=
  have hrange := hS.toSubdivWitness.range_subset_branchVertices hdeg
  isBranch_of_ends_branch (hS.track u v huv) (hS.inj.ne huv.ne)
    (fun w hw hbranch => hS.new u v huv w hw (hS.branchVertices_subset_range hbranch))
    (hrange ⟨u, rfl⟩) (hrange ⟨v, rfl⟩)

/-- Suppose that two branch-vertices `ι p` and `ι q` are adjacent in the subdivision. Then `pq` is
an edge of `J`, and it is not subdivided: the track `T p q` has exactly two vertices. -/
private theorem adj_and_length_track_eq_two (hS : IsSubdivisionWith J H ι T) {p q : U}
    (hadj : H.Adj (ι p) (ι q)) : J.Adj p q ∧ (T p q).length = 2 := by
  obtain ⟨v, hpv, he⟩ := hS.edge_at_embedded_vertex hadj (Sym2.mem_mk_left _ _)
  obtain rfl : q = v := (hS.eq_or_eq_of_mem hpv (mem_of_mem_trackEdges he).2).resolve_left
    fun h => hadj.ne (h ▸ rfl)
  obtain ⟨i, hi, heq⟩ := he
  refine ⟨hpv, track_edge_len_two (T p q) i hi (fun h => ?_) fun h => ?_⟩ <;>
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [hS.new p q hpv _ h ⟨p, h₁⟩, hS.new p q hpv _ h ⟨q, h₂⟩,
    hS.new p q hpv _ h ⟨q, h₂⟩, hS.new p q hpv _ h ⟨p, h₁⟩]

/-- If two branch-vertices `ι p` and `ι q` are adjacent in the subdivision, then `p` and `q` are
adjacent in `J`. -/
theorem IsSubdivisionWith.adj_of_adj_branchVertices (hS : IsSubdivisionWith J H ι T) {p q : U}
    (hadj : H.Adj (ι p) (ι q)) : J.Adj p q :=
  (adj_and_length_track_eq_two hS hadj).1

/-- An edge of a subdivision between two branch-vertices `ι p` and `ι q` is a whole track: the track
`T p q` joining them has exactly two vertices. -/
theorem IsSubdivisionWith.length_track_eq_two_of_adj (hS : IsSubdivisionWith J H ι T) {p q : U}
    (hadj : H.Adj (ι p) (ι q)) : (T p q).length = 2 :=
  (adj_and_length_track_eq_two hS hadj).2

/-! ### Branches are subdividing tracks -/

/-- Every branch of a subdivision has the same edges as one of the subdividing tracks. The
hypotheses say that the tracks `T u v` form a subdivision of `J` with branch-vertices `ι u`, and
that `J` has minimum degree at least three, as every 3-connected graph does. -/
theorem IsSubdivisionWith.exists_trackEdges_eq_of_isBranch (hS : IsSubdivisionWith J H ι T)
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard)
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length) :
    ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (T u v) := by
  obtain ⟨hqT, hqint, hqmax⟩ := hq
  obtain ⟨u₀, v₀, hu₀v₀, h0⟩ := hS.adj_iff.mp (hqT.adj 0 (by omega))
  have hB := isBranch_of_isSubdivisionWith hdeg hS hu₀v₀
  have hrange := hS.toSubdivWitness.range_subset_branchVertices hdeg
  -- all edges of `q` lie on the same track `T u₀ v₀`
  have hall : ∀ (i : ℕ) (hi : i + 1 < q.length),
      s(q[i]'(by omega), q[i + 1]'hi) ∈ trackEdges (T u₀ v₀) := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hi
      -- the vertex between the two edges is not a branch-vertex, so it is internal on `T u₀ v₀`
      have hk := hqint _ (getElem_mem_interior (k := k + 1) (by omega) (by omega))
      rcases (hS.track u₀ v₀ hu₀v₀).eq_or_eq_or_mem_interior
        (mem_of_mem_trackEdges (ih (by omega))).2 with h | h | h
      · exact (hk (h ▸ hrange ⟨u₀, rfl⟩)).elim
      · exact (hk (h ▸ hrange ⟨v₀, rfl⟩)).elim
      · exact hB.incidenceSet_subset_trackEdges h ⟨hqT.adj (k + 1) hi, Sym2.mem_mk_left _ _⟩
  have hsub : trackEdges q ⊆ trackEdges (T u₀ v₀) := by
    rintro e ⟨i, hi, rfl⟩
    exact hall i hi
  exact ⟨u₀, v₀, hu₀v₀, (hqmax _ hB.isTrackList hB.notMem_branchVertices hsub fun _ =>
    mem_of_trackEdges_subset hq2 hsub).symm⟩

/-- Every branch of a subdivision is one of the subdividing tracks: a branch from `d₁` to `d₂` is
the track `T u v` of an edge `uv` of `J` with `ι u = d₁` and `ι v = d₂`. The hypotheses say that the
tracks form a subdivision of `J`, and that `J` has minimum degree at least three. -/
theorem IsSubdivisionWith.exists_eq_track_of_isBranch (hS : IsSubdivisionWith J H ι T)
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard) {q : List W} {d₁ d₂ : W} (hq : IsBranch H q)
    (hq2 : 2 ≤ q.length) (hqe : IsTrackFrom H q d₁ d₂) :
    ∃ u v : U, J.Adj u v ∧ ι u = d₁ ∧ ι v = d₂ ∧ q = T u v := by
  obtain ⟨u, v, huv, hE⟩ := hS.exists_trackEdges_eq_of_isBranch hdeg hq hq2
  have hT := hS.track u v huv
  -- an end of `q` lies on one edge of `q` only, so it is an end of `T u v`
  have hend : ∀ d ∈ q, d ∉ interior q → d = ι u ∨ d = ι v := fun d hd hint =>
    hT.eq_or_eq_of_notMem_interior (mem_of_trackEdges_subset hq2 (le_of_eq hE) hd) fun h => by
      obtain ⟨e, he, f, hf, hef, hde, hdf⟩ := exists_two_edges_of_mem_interior hT.nodup h
      exact hint (mem_interior_of_two_edges hqe.nodup (hE ▸ he) (hE ▸ hf) hef hde hdf)
  have hne : d₁ ≠ d₂ := hqe.two_le_length_iff.mp hq2
  have hint {x : W} := mem_interior_iff_of_nodup (x := x) hqe.nodup hqe.head?_eq hqe.getLast?_eq
  have h₁ := hend d₁ (List.mem_of_mem_head? hqe.head?_eq) fun h => (hint.mp h).2.1 rfl
  have h₂ := hend d₂ (List.mem_of_mem_getLast? hqe.getLast?_eq) fun h => (hint.mp h).2.2 rfl
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨u, v, huv, rfl, rfl, hqe.eq_of_trackEdges_subset hT (le_of_eq hE)⟩
  · refine ⟨v, u, huv.symm, rfl, rfl, hqe.eq_of_trackEdges_subset (hS.track v u huv.symm) ?_⟩
    rw [hE, hS.rev u v huv, trackEdges_reverse]
  · exact absurd rfl hne

end PaperLib.PerfectGraph
