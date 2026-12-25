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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Transitivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Cutting the tracks at the attachment vertices

Before a new branch can be added between two vertices `c₁` and `c₂` of a subdivision `H` of a
3-connected graph `J`, both must be vertices of the skeleton. This file makes them so. If `c` is an
internal vertex of the track of an edge `ij` of `J`, then `c` cuts this track in two. Let `B` be `J`
with the edge `ij` replaced by a path `i, c, j`. Then `B` is a subdivision of `J`, and `H` is a
subdivision of `B`. Doing this for `c₁` and then for `c₂` gives the refined skeleton. Every vertex
of it other than `c₁` and `c₂` comes from `J`, so it is a branch-vertex.

## Main results

* `exists_refined_skeleton`: the refined skeleton for two vertices on no common branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

universe u

variable {U : Type u} {W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W}
  {T : U → U → List W}

/-- The graph `J` without the edge `ij`, with one more vertex `none`. -/
private def uncutPart (J : SimpleGraph U) (i j : U) : SimpleGraph (Option U) :=
  (J.deleteEdges {s(i, j)}).map Function.Embedding.some

private theorem uncutPart_adj {i j : U} {x y : Option U} : (uncutPart J i j).Adj x y ↔
    ∃ u v, J.Adj u v ∧ s(u, v) ≠ s(i, j) ∧ some u = x ∧ some v = y :=
  (SimpleGraph.map_adj ..).trans (by simp only [SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, and_assoc, Function.Embedding.some_apply, ne_eq])

/-- The graph `J` with the edge `ij` replaced by a path `i, none, j`. -/
private def cutEdge (J : SimpleGraph U) (i j : U) : SimpleGraph (Option U) :=
  uncutPart J i j ⊔ SimpleGraph.edge (some i) none ⊔ SimpleGraph.edge none (some j)

/-- Replacing the edge `ij` by a path `i, none, j` is a subdivision. -/
private theorem exists_isSubdivisionWith_cutEdge {i j : U} (hij : J.Adj i j) :
    ∃ S, IsSubdivisionWith J (cutEdge J i j) some S := by
  have hext : IsBranchExtension (J.deleteEdges {s(i, j)}) i j (cutEdge J i j) some
      [some i, none, some j] := by
    refine ⟨Option.some_injective U, fun x y h => ?_, isTrackFrom_triple ?_ ?_ ?_, by simp, ?_,
      fun x => ?_, ?_⟩
    · have h := SimpleGraph.deleteEdges_adj.mp h
      exact Or.inl (Or.inl (uncutPart_adj.mpr ⟨x, y, h.1, h.2, rfl, rfl⟩))
    · simp [cutEdge, SimpleGraph.edge_adj]
    · simp [cutEdge, SimpleGraph.edge_adj]
    · simpa using hij.ne
    · simp [interior]
    · cases x <;> simp [interior]
    · rw [cutEdge, uncutPart, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_edge_of_ne (by simp),
        SimpleGraph.edgeSet_edge_of_ne (by simp), trackEdges_triple, Set.union_assoc]
      rfl
  obtain ⟨S, hS, -⟩ := (isSubdivisionWith_self _).exists_sup_edge (by simp) hext
  have hedge : J.deleteEdges {s(i, j)} ⊔ SimpleGraph.edge i j = J :=
    sdiff_sup_cancel ((SimpleGraph.edge_le_iff J).mpr (Or.inr hij))
  rw [hedge] at hS
  exact ⟨S, hS⟩

/-- The tracks of the edges of `J` other than `ij` form a subdivision of `J` without the edge `ij`,
where an internal vertex `c` of the track of `ij` is the image of the new vertex `none`. -/
private theorem subdivWitness_uncutPart (hS : IsSubdivisionWith J H ι T) {i j : U}
    (hij : J.Adj i j) {c : W} (hc : c ∈ interior (T i j)) :
    SubdivWitness (uncutPart J i j) H (fun x => x.elim c ι)
      (fun x y => x.elim [] fun u => y.elim [] (T u)) := by
  have hcι := hS.new i j hij c hc
  refine ⟨?_, fun x y h => ?_, fun x y h => ?_, fun x y h => ?_, fun x y x' y' h h' => ?_,
    fun x y h => ?_⟩
  · rintro (_ | u) (_ | v) h
    exacts [rfl, absurd ⟨v, h.symm⟩ hcι, absurd ⟨u, h⟩ hcι, congrArg some (hS.inj h)]
  all_goals obtain ⟨u, v, huv, hne, rfl, rfl⟩ := uncutPart_adj.mp h
  · exact hS.track u v huv
  · exact hS.len u v huv
  · exact hS.rev u v huv
  · obtain ⟨u', v', huv', -, rfl, rfl⟩ := uncutPart_adj.mp h'
    exact fun h => hS.disj u v u' v' huv huv' fun he => h (congrArg (Sym2.map some) he)
  · rintro w hw ⟨_ | x, rfl⟩
    exacts [hS.disj u v i j huv hij hne _ hw (interior_subset hc), hS.new u v huv _ hw ⟨x, rfl⟩]

/-- Let `c` be an internal vertex of the track of the edge `ij`. Then `H` is also a subdivision of
`J` with the edge `ij` replaced by a path `i, c, j`. -/
private theorem exists_isSubdivisionWith_of_cutEdge (hS : IsSubdivisionWith J H ι T) {i j : U}
    (hij : J.Adj i j) {c : W} (hc : c ∈ interior (T i j)) :
    ∃ T', IsSubdivisionWith (cutEdge J i j) H (fun x => x.elim c ι) T' := by
  -- the two halves of the track, which meet only in `c`
  obtain ⟨l, t, hlt⟩ := List.append_of_mem (interior_subset hc)
  have hT := hS.track i j hij
  rw [hlt] at hT
  obtain ⟨hl, ht⟩ := hT.split
  have hint : interior (T i j) = interior (l ++ [c]) ++ c :: interior (c :: t) := by
    rw [hlt]
    refine interior_append_cons c ?_ ?_ <;> rintro rfl
    exacts [hS.new i j hij c hc ⟨i, (Option.some.inj hT.head?_eq).symm⟩,
      hS.new i j hij c hc ⟨j, by simpa using hT.getLast?_eq.symm⟩]
  obtain ⟨-, hct, hdisj⟩ := List.nodup_append.mp (hint ▸ interior_nodup (hlt ▸ hT.nodup))
  have hintl : ∀ w ∈ interior (l ++ [c]), w ∈ interior (T i j) ∧ w ≠ c := fun w hw =>
    ⟨hint ▸ List.mem_append_left _ hw, hdisj w hw c List.mem_cons_self⟩
  have hintt : ∀ w ∈ interior (c :: t), w ∈ interior (T i j) ∧ w ≠ c := fun w hw =>
    ⟨hint ▸ List.mem_append_right _ (List.mem_cons_of_mem c hw),
      fun h => (List.nodup_cons.mp hct).1 (h ▸ hw)⟩
  have hnew : ∀ w, w ∈ interior (T i j) ∧ w ≠ c →
      w ∉ Set.range fun x : Option U => x.elim c ι := by
    rintro w ⟨hw, hwc⟩ ⟨_ | u, rfl⟩
    exacts [hwc rfl, hS.new i j hij _ hw ⟨u, rfl⟩]
  have hdisj₀ : ∀ w ∈ interior (T i j), ∀ x y, (uncutPart J i j).Adj x y →
      w ∉ x.elim [] fun u => y.elim [] (T u) := by
    intro w hw x y h
    obtain ⟨u, v, huv, hne, rfl, rfl⟩ := uncutPart_adj.mp h
    exact hS.disj i j u v hij huv hne.symm w hw
  -- add the edge from `i` to `c` and the edge from `c` to `j`
  obtain ⟨T₁, h₁, hT₁, hT₁₀⟩ := (subdivWitness_uncutPart hS hij hc).exists_sup_edge (a := some i)
    (b := none) (by simp) (by simp [uncutPart_adj]) hl (fun w hw => hnew w (hintl w hw))
    fun w hw => hdisj₀ w (hintl w hw).1
  obtain ⟨T₂, h₂, hT₂, hT₂₁⟩ := h₁.exists_sup_edge (a := none) (b := some j) (by simp)
    (by simp [uncutPart_adj, SimpleGraph.edge_adj, hij.ne']) ht (fun w hw => hnew w (hintt w hw))
    fun w hw x y h hwT => by
      rcases h with h | h
      · exact hdisj₀ w (hintt w hw).1 x y h (hT₁₀ x y h ▸ hwT)
      · have he := Sym2.eq_iff.mpr ((SimpleGraph.edge_adj ..).mp h).1
        rcases hl.eq_or_eq_or_mem_interior (hT₁ ▸ h₁.mem_track_of_sym2_eq (Or.inr h) he
          hwT) with h | h | h
        exacts [hnew w (hintt w hw) ⟨some i, h.symm⟩, (hintt w hw).2 h,
          hdisj w h w (List.mem_cons_of_mem c hw) rfl]
  -- the track of an edge of `J` is an old track or consists of the two halves
  have hic : (cutEdge J i j).Adj (some i) none := by simp [cutEdge, SimpleGraph.edge_adj]
  have hcj : (cutEdge J i j).Adj none (some j) := by simp [cutEdge, SimpleGraph.edge_adj]
  replace hT₁ := (hT₂₁ (some i) none (Or.inr (by simp [SimpleGraph.edge_adj]))).trans hT₁
  have hold : ∀ u v, J.Adj u v → s(u, v) ≠ s(i, j) →
      (cutEdge J i j).Adj (some u) (some v) ∧ T₂ (some u) (some v) = T u v := fun u v huv hne =>
    have h := uncutPart_adj.mpr ⟨u, v, huv, hne, rfl, rfl⟩
    ⟨Or.inl (Or.inl h), (hT₂₁ _ _ (Or.inl h)).trans (hT₁₀ _ _ h)⟩
  refine ⟨T₂, h₂.isSubdivisionWith (fun w => ?_) fun e he => ?_⟩
  · rcases hS.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
    · exact Or.inl ⟨some u, rfl⟩
    · by_cases hne : s(u, v) = s(i, j)
      · have hw := hS.toSubdivWitness.mem_track_of_sym2_eq huv hne (interior_subset hw)
        rw [hlt, List.mem_append] at hw
        exact Or.inr (hw.elim (fun hw => ⟨_, _, hic, hT₁ ▸ List.mem_append_left _ hw⟩)
          fun hw => ⟨_, _, hcj, hT₂ ▸ hw⟩)
      · obtain ⟨h, h'⟩ := hold u v huv hne
        exact Or.inr ⟨_, _, h, h' ▸ interior_subset hw⟩
  · obtain ⟨u, v, huv, he⟩ := hS.mem_edgeSet_iff.mp he
    by_cases hne : s(u, v) = s(i, j)
    · rw [← hS.toSubdivWitness.trackEdges_eq_of_sym2_eq huv hne, hlt, trackEdges_append_cons] at he
      exact he.elim (fun he => ⟨_, _, hic, hT₁ ▸ he⟩) fun he => ⟨_, _, hcj, hT₂ ▸ he⟩
    · obtain ⟨h, h'⟩ := hold u v huv hne
      exact ⟨_, _, h, h' ▸ he⟩

/-- The skeleton `J` of a subdivision `H` can be refined to a subdivision `B` of `J` that has a
given vertex `c` of `H` as a vertex, where all other vertices come from `J`. -/
private theorem exists_refined_skeleton_of_vertex (hS : IsSubdivisionWith J H ι T) (c : W) :
    ∃ (X : Type u) (B : SimpleGraph X) (κ : U → X) (S : U → U → List X) (ι' : X → W)
      (T' : X → X → List W), IsSubdivisionWith J B κ S ∧ IsSubdivisionWith B H ι' T' ∧
        ι' ∘ κ = ι ∧ c ∈ Set.range ι' ∧ ∀ x, x ∈ Set.range κ ∨ ι' x = c := by
  rcases hS.cover c with ⟨u, rfl⟩ | ⟨i, j, hij, hc⟩
  · exact ⟨U, J, id, _, ι, T, isSubdivisionWith_self J, hS, rfl, ⟨u, rfl⟩, fun x => Or.inl ⟨x, rfl⟩⟩
  · obtain ⟨S, hκ⟩ := exists_isSubdivisionWith_cutEdge hij
    obtain ⟨T', hι⟩ := exists_isSubdivisionWith_of_cutEdge hS hij hc
    exact ⟨Option U, _, some, S, _, T', hκ, hι, rfl, ⟨none, rfl⟩, fun x =>
      x.rec (Or.inr rfl) fun u => Or.inl ⟨u, rfl⟩⟩

/-- Let `H` be a subdivision of a 3-connected graph `J`, and let `c₁` and `c₂` be vertices of `H` on
no common branch. Then there is a subdivision `B` of `J` such that `H` is a subdivision of `B` in
which `c₁` and `c₂` are the images of two vertices `a` and `b` of `B`. Every vertex of `B` is a
branch-vertex or one of `a` and `b`, and no branch of `B` contains both `a` and `b`. -/
theorem exists_refined_skeleton [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hsub : IsSubdivision J H) {c₁ c₂ : W}
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (a b : Fin m) (ι : Fin m → W)
      (T : Fin m → Fin m → List W), IsSubdivision J B ∧ IsSubdivisionWith B H ι T ∧ ι a = c₁ ∧
        ι b = c₂ ∧ (∀ v, v ∈ branchVertices B ∨ v = a ∨ v = b) ∧
        ¬ ∃ q, IsBranch B q ∧ a ∈ q ∧ b ∈ q := by
  have hne := ((hsub.cyclicallyThreeConnected hJ).ne_and_not_adj_of_no_common_branch hnb).1
  have hdeg := hJ.three_le_ncard_neighborSet
  obtain ⟨ι₀, T₀, h₀⟩ := hsub
  obtain ⟨X₁, B₁, κ₁, S₁, ι₁, T₁, hκ₁, h₁, -, ⟨x, rfl⟩, hcov₁⟩ :=
    exists_refined_skeleton_of_vertex h₀ c₁
  obtain ⟨X₂, B₂, κ₂, S₂, ι₂, T₂, hκ₂, h₂, rfl, ⟨y, rfl⟩, hcov₂⟩ :=
    exists_refined_skeleton_of_vertex h₁ c₂
  have := Finite.of_injective ι₂ h₂.inj
  have := Fintype.ofFinite X₂
  obtain ⟨B, ⟨ψ⟩⟩ : ∃ B, Nonempty (B₂ ≃g B) := ⟨_, ⟨B₂.overFinIso rfl⟩⟩
  have hκ := (hκ₁.trans hκ₂).of_iso ψ
  have hι := h₂.of_iso_base ψ
  refine ⟨_, B, ψ (κ₂ x), ψ y, _, _, ⟨_, _, hκ⟩, hι, by simp, by simp, fun v => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := ψ.surjective v
    rcases hcov₂ z with ⟨w, rfl⟩ | hz
    · rcases hcov₁ w with ⟨u, rfl⟩ | hw
      · exact Or.inl (hκ.toSubdivWitness.range_subset_branchVertices hdeg ⟨u, rfl⟩)
      · exact Or.inr (Or.inl (congrArg ψ (h₂.inj hw)))
    · exact Or.inr (Or.inr (congrArg ψ (h₂.inj hz)))
  · -- a branch of `B` is the track of an edge `uv` of `J`, and the track of `uv` in `H` is a branch
    rintro ⟨q, hq, ha, hb⟩
    have hq2 : 2 ≤ q.length := by
      by_contra h
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp
        (show q.length = 1 by have := List.length_pos_of_mem ha; omega)
      rw [List.mem_singleton] at ha hb
      exact hne (congrArg ι₂ (ψ.injective (ha.trans hb.symm)))
    obtain ⟨u, v, huv, he⟩ := hκ.exists_trackEdges_eq_of_isBranch hdeg hq hq2
    have hmem := fun {z} (hz : z ∈ q) => hι.toSubdivWitness.map_mem_expandTracks
      (hκ.track u v huv).isTrackList.isChain (mem_of_trackEdges_subset hq2 he.le hz)
    exact hnb ⟨_, isBranch_of_isSubdivisionWith hdeg (hκ.trans hι) huv, by simpa using hmem ha,
      by simpa using hmem hb⟩

end PaperLib.PerfectGraph
