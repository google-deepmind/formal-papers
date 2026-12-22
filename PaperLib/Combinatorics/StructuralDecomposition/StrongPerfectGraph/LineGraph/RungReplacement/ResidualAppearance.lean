/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# The appearance after deleting a branch

Let `φ` be an isomorphism from the line graph of `H` to `G` restricted to `K`, where `H` is a
bipartite subdivision of a 3-connected graph `J`. Each edge of `H` is labelled by a vertex of `G`.
The rung of a track of `H` is the set of labels of its edges, and `N_v` is the clique of labels of
edges at `v`. Rung replacement removes a branch `q` of `H`, from `b₁` to `b₂`, and puts in its place
a new track whose edges are labelled by the vertices of a new path `R'`. This file records facts
about the appearance after the branch `q` is deleted. Each end `bᵢ` of `q` loses exactly the vertex
`rᵢ` of `N_{bᵢ}` that lies on the old rung, and every other `N_v` and every other rung is unchanged.
The two ends of `q` are nonadjacent in the remaining graph, which is what lets a new track be added
between them.

## Main results

* `nset_resGraph`: the cliques at the ends
* `not_resGraph_adj_ends`: the ends are nonadjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W U : Type*}

/-- **The residual endpoint clique.**  `N_b` loses exactly the vertex `r` it had on the old
rung. -/
theorem nset_resGraph
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (q : List W)
    (hclosed : ∀ e ∈ H.edgeSet, e ∉ trackEdges q → ∀ w ∈ e, w ∉ interior q)
    (φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q))
    (hlab : ∀ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
      (↑(φ₀ ⟨f, hf⟩) : V)
        = (↑(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩) : V))
    (b : W) (hb : b ∉ interior q) (r : V)
    (hr : vertexStar G H K φ b ∩ rungSet G H K φ q = {r}) :
    vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨b, hb⟩ = vertexStar G H K φ b \
        {r} := by
  have hrmem : r ∈ vertexStar G H K φ b ∩ rungSet G H K φ q := by rw [hr]; rfl
  ext x
  constructor
  · rintro ⟨f, hf, ⟨-, hbf⟩, rfl⟩
    have hmap := (mem_resGraph_edgeSet f).mp hf
    have hbe : b ∈ Sym2.map Subtype.val f := Sym2.mem_map.mpr ⟨⟨b, hb⟩, hbf, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨Sym2.map Subtype.val f, hmap.1, ⟨hmap.1, hbe⟩, hlab f hf⟩
    · intro hcon
      have hnr := (resLabel_mem G H K φ q hf).2
      rw [hlab f hf] at hcon
      exact hnr (hcon ▸ hrmem.2)
  · rintro ⟨⟨e, he, ⟨-, hbe⟩, rfl⟩, hxr⟩
    have henot : e ∉ trackEdges q := by
      intro hcon
      refine hxr ?_
      have : (↑(φ ⟨e, he⟩) : V) ∈ vertexStar G H K φ b ∩ rungSet G H K φ q :=
        ⟨⟨e, he, ⟨he, hbe⟩, rfl⟩, ⟨e, he, hcon, rfl⟩⟩
      rw [hr] at this
      exact this
    obtain ⟨f, hfval⟩ := exists_sym2_lift (q := q) e (hclosed e he henot)
    have hf : f ∈ (resGraph H q).edgeSet := by
      rw [mem_resGraph_edgeSet, hfval]; exact ⟨he, henot⟩
    have hbf : (⟨b, hb⟩ : resVerts q) ∈ f := by
      have : b ∈ Sym2.map Subtype.val f := hfval ▸ hbe
      obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.mp this
      have : w = ⟨b, hb⟩ := Subtype.ext hwv
      rwa [this] at hw
    refine ⟨f, hf, ⟨hf, hbf⟩, ?_⟩
    rw [hlab f hf,
      -- unfold the goal: the steps below need this form
      show (⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩ : H.edgeSet)
        = ⟨e, he⟩ from Subtype.ext hfval]

/-- The two ends of a deleted branch are nonadjacent in the remaining graph. If the branch has one
edge, that edge is deleted. If it is longer, its ends are already nonadjacent in `H`. -/
theorem not_resGraph_adj_ends [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ interior q) (hb₂ : b₂ ∉ interior q) :
    ¬ (resGraph H q).Adj ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ := by
  rintro ⟨hadj, hnot⟩
  rcases Nat.lt_or_ge q.length 3 with hlt | hge
  · have hlen : q.length = 2 := by omega
    have h0 : q[0]'(by omega) = b₁ :=
      track_head hqf (by omega)
    have h1 : q[1]'(by omega) = b₂ :=
      track_last hqf hlen
    exact hnot ⟨0, by omega, by rw [h0, h1]⟩
  · have hlen : 2 ≤ pathLength q := by simp only [pathLength]; omega
    exact (branchEnds_ne_and_not_adj J hJ H hsub q b₁ b₂
      hq hqf hlen).2.2.2 hadj

/-- Every vertex of a track is one of its two ends or an internal vertex. -/
theorem mem_track_cases {H : SimpleGraph W} {q : List W} {b₁ b₂ w : W}
    (hqf : IsTrackFrom H q b₁ b₂) (hq2 : 2 ≤ q.length) (hw : w ∈ q) :
    w = b₁ ∨ w = b₂ ∨ w ∈ interior q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have h0 : q[0]'(by omega) = b₁ :=
    track_head hqf (by omega)
  have hL : q[q.length - 1]'(by omega) = b₂ := by
    have h' := hqf.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact Or.inl h0
  · rcases Nat.lt_or_ge j (q.length - 1) with hlt | hge
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact Or.inr (Or.inr
        (getElem_succ_mem_interior q k
            (by omega)))
    · refine Or.inr (Or.inl ?_)
      rw [getElem_eq_of_index_eq q
        (show j = q.length - 1 by omega) hj (by omega)]
      exact hL

/-- **A clique away from the deleted branch is unchanged.** -/
theorem nset_resGraph_of_notMem
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (q : List W)
    (hclosed : ∀ e ∈ H.edgeSet, e ∉ trackEdges q → ∀ w ∈ e, w ∉ interior q)
    (φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q))
    (hlab : ∀ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
      (↑(φ₀ ⟨f, hf⟩) : V)
        = (↑(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩) : V))
    (c : W) (hc : c ∉ q) (hc' : c ∉ interior q) :
    vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨c, hc'⟩ = vertexStar G H K φ c := by
  ext x
  constructor
  · rintro ⟨f, hf, ⟨-, hcf⟩, rfl⟩
    have hmap := (mem_resGraph_edgeSet f).mp hf
    exact ⟨Sym2.map Subtype.val f, hmap.1,
      ⟨hmap.1, Sym2.mem_map.mpr ⟨⟨c, hc'⟩, hcf, rfl⟩⟩, hlab f hf⟩
  · rintro ⟨e, he, ⟨-, hce⟩, rfl⟩
    have henot : e ∉ trackEdges q := fun hcon =>
      hc (ends_mem_of_mem_trackEdges
          hcon hce)
    obtain ⟨f, hfval⟩ := exists_sym2_lift (q := q) e (hclosed e he henot)
    have hf : f ∈ (resGraph H q).edgeSet := by
      rw [mem_resGraph_edgeSet, hfval]; exact ⟨he, henot⟩
    have hcf : (⟨c, hc'⟩ : resVerts q) ∈ f := by
      have hmem : c ∈ Sym2.map Subtype.val f := hfval ▸ hce
      obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.mp hmem
      have hweq : w = ⟨c, hc'⟩ := Subtype.ext hwv
      rwa [hweq] at hw
    refine ⟨f, hf, ⟨hf, hcf⟩, ?_⟩
    rw [hlab f hf,
      -- unfold the goal: the steps below need this form
      show (⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩ : H.edgeSet)
        = ⟨e, he⟩ from Subtype.ext hfval]

/-- **The rung of a retained track is unchanged.** -/
theorem rung_resGraph
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (q : List W) (b : W) (hb : b ∉ interior q)
    (φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q))
    (hlab : ∀ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
      (↑(φ₀ ⟨f, hf⟩) : V)
        = (↑(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩) : V))
    (p : List W) (hpin : ∀ w ∈ p, w ∉ interior q)
    (hpE : ∀ (i : ℕ) (hi : i + 1 < p.length),
      s(p[i]'(by omega), p[i + 1]'hi) ∈ H.edgeSet)
    (hpq : ∀ (i : ℕ) (hi : i + 1 < p.length),
      s(p[i]'(by omega), p[i + 1]'hi) ∉ trackEdges q) :
    {x : V | ∃ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
        f ∈ trackEdges (p.map (resEmb q b hb)) ∧ x = (↑(φ₀ ⟨f, hf⟩) : V)}
      = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges p ∧
        x = (↑(φ ⟨e, he⟩) : V)} := by
  have hkey : ∀ (i : ℕ) (hi : i + 1 < p.length),
      Sym2.map Subtype.val (Sym2.map (resEmb q b hb) s(p[i]'(by omega), p[i + 1]'hi))
        = s(p[i]'(by omega), p[i + 1]'hi) := by
    intro i hi
    rw [Sym2.map_map]
    -- unfold the goal: the steps below need this form
    change s(_, _) = _
    rw [Function.comp_apply, Function.comp_apply,
      resEmb_of_notMem q b hb (hpin _ (List.getElem_mem _)),
      resEmb_of_notMem q b hb (hpin _ (List.getElem_mem _))]
  have hlift : ∀ (i : ℕ) (hi : i + 1 < p.length),
      Sym2.map (resEmb q b hb) s(p[i]'(by omega), p[i + 1]'hi) ∈ (resGraph H q).edgeSet := by
    intro i hi
    rw [mem_resGraph_edgeSet, hkey i hi]
    exact ⟨hpE i hi, hpq i hi⟩
  ext x
  constructor
  · rintro ⟨f, hf, hfm, rfl⟩
    rw [trackEdges_map] at hfm
    obtain ⟨e, ⟨i, hi, rfl⟩, rfl⟩ := hfm
    refine ⟨s(p[i]'(by omega), p[i + 1]'hi), hpE i hi, ⟨i, hi, rfl⟩, ?_⟩
    rw [hlab _ hf,
      -- unfold the goal: the steps below need this form
      show (⟨Sym2.map Subtype.val (Sym2.map (resEmb q b hb)
          s(p[i]'(by omega), p[i + 1]'hi)), _⟩ : H.edgeSet)
        = ⟨s(p[i]'(by omega), p[i + 1]'hi), hpE i hi⟩ from Subtype.ext (hkey i hi)]
  · rintro ⟨e, he, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨Sym2.map (resEmb q b hb) s(p[i]'(by omega), p[i + 1]'hi), hlift i hi, ?_, ?_⟩
    · rw [trackEdges_map]
      exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · rw [hlab _ (hlift i hi),
        -- unfold the goal: the steps below need this form
        show (⟨Sym2.map Subtype.val (Sym2.map (resEmb q b hb)
            s(p[i]'(by omega), p[i + 1]'hi)), _⟩ : H.edgeSet)
          = ⟨s(p[i]'(by omega), p[i + 1]'hi), he⟩ from Subtype.ext (hkey i hi)]

end PaperLib.PerfectGraph
