/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbourData
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchBetweenStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CompletionsFromTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.HoleCompletion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.OffBranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path from the clique at the common neighbour to the rung

Deleting `c₂` and the edge of `a₁` from `H` leaves a connected graph, so it has a track from `c₁` to
`w`. Its rung is a path `T` from a vertex `a₃` in the clique at `w` to `r₁` that avoids the clique
at `c₂` and `a₁`. The track is built from `c₁`: it has a third neighbour off the branch, and the
vertices off the branch are connected.

## Main results

* `CommonNeighbourCase.exists_path_from_star_w`: the path `T` exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ w : Fin n}
  {q : List (Fin n)} {R : List V} {r₁ r₂ : V}

variable (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q R r₁ r₂)

include hc

/-- The first vertex of the branch after `v₁`. -/
private theorem head_branch_edge :
    ∃ (z : Fin n) (hz : H.Adj c₁ z), z ≠ w ∧ z ∈ q ∧ s(c₁, z) ∈ trackEdges q ∧
      (∀ e ∈ trackEdges q, c₁ ∈ e → e = s(c₁, z)) ∧ r₁ = (φ ⟨s(c₁, z), hz⟩ : V) := by
  have h3 := CommonNeighbourCase.three_le_branch_length hc
  have h2 : 2 ≤ q.length := hc.len2
  have hq0 : q[0]'(by omega) = c₁ := getElem_zero_of_head? hc.from'.2.1 (by omega)
  have hadj : H.Adj c₁ (q[1]'(by omega)) := by
    have := hc.from'.1.2.2 0 (by omega)
    rwa [hq0] at this
  have hfe : firstTrackEdge q h2 = s(c₁, q[1]'(by omega)) := by
    simp only [firstTrackEdge]
    rw [hq0]
  refine ⟨q[1]'(by omega), hadj, ?_, List.getElem_mem _, ?_, ?_, ?_⟩
  · intro hcon
    apply hc.off₁
    rw [← hcon, ← hfe]
    exact firstTrackEdge_mem_trackEdges h2
  · rw [← hfe]; exact firstTrackEdge_mem_trackEdges h2
  · intro e he hce
    rw [← hfe]
    exact edge_eq_firstTrackEdge hc.from' h2 he hce
  · -- `r₁` is the vertex of `L(H)` given by the first edge of the branch
    have hr₁K : r₁ ∈ K := StarStarContext.star_subset hc.ctx c₁
        (CommonNeighbourCase.r₁_mem_star₁ hc)
    obtain ⟨e, he, hre⟩ := exists_edge (φ := φ) hr₁K
    have heq : e ∈ trackEdges q := by
      rw [← CommonNeighbourCase.edge_mem_rung_iff hc he, ← hre]; exact
          CommonNeighbourCase.r₁_mem_rung hc
    have hce : c₁ ∈ e := by
      apply (mem_star_iff (StarStarContext.star_eq hc.ctx) he).mp
      rw [← hre]; exact CommonNeighbourCase.r₁_mem_star₁ hc
    have : e = s(c₁, q[1]'(by omega)) := by
      rw [← hfe]; exact edge_eq_firstTrackEdge hc.from' h2 heq hce
    subst this
    exact hre

/-- The common neighbour `w` is off the branch. -/
private theorem w_not_mem_branch : w ∉ q := by
  intro hmem
  have hint : w ∉ trackInterior q := by
    intro hw
    obtain ⟨j, hj, hjw⟩ := (mem_trackInterior_iff q w).mp hw
    have hsub : incidentEdges H (q[j + 1]'(by omega)) ⊆ trackEdges q :=
      incidentEdges_internal_subset hc.branch (by omega) (by omega)
    rw [hjw] at hsub
    exact hc.off₁ (hsub ⟨hc.adjw₁, Sym2.mem_mk_right _ _⟩)
  rcases mem_ends_of_mem hc.from'.2.1 hc.from'.2.2 hmem hint with h | h
  · exact CommonNeighbourCase.w_ne₁ hc h
  · exact CommonNeighbourCase.w_ne₂ hc h

private theorem exists_third_neighbour {z : Fin n} (hzedge : s(c₁, z) ∈ trackEdges q) :
    ∃ a : Fin n, H.Adj c₁ a ∧ a ≠ z ∧ a ≠ w ∧ a ∉ q := by
  classical
  have h3 := CommonNeighbourCase.three_le_branch_length hc
  have h2 : 2 ≤ q.length := hc.len2
  have hdeg : 3 ≤ (H.neighborSet c₁).ncard := mem_branchVertices_iff.mp hc.ctx.star₁
  have hex : ∃ a : Fin n, H.Adj c₁ a ∧ a ≠ z ∧ a ≠ w := by
    by_contra hcon
    push Not at hcon
    have hsub : H.neighborSet c₁ ⊆ {z, w} := by
      intro y hy
      rcases eq_or_ne y z with h | h
      · exact Or.inl h
      · exact Or.inr (hcon y hy h)
    have h1 : (H.neighborSet c₁).ncard ≤ ({z, w} : Set (Fin n)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2' : ({z, w} : Set (Fin n)).ncard ≤ 2 := by
      refine le_trans (Set.ncard_insert_le _ _) ?_
      simp
    omega
  obtain ⟨a, ha, haz, haw⟩ := hex
  refine ⟨a, ha, haz, haw, ?_⟩
  intro haq
  have hnotint : a ∉ trackInterior q := by
    intro hai
    obtain ⟨j, hj, hja⟩ := (mem_trackInterior_iff q a).mp hai
    have hsub : incidentEdges H (q[j + 1]'(by omega)) ⊆ trackEdges q :=
      incidentEdges_internal_subset hc.branch (by omega) (by omega)
    rw [hja] at hsub
    have hmem : s(c₁, a) ∈ trackEdges q := hsub ⟨ha, Sym2.mem_mk_right _ _⟩
    obtain ⟨z', hz', -, -, -, hall, -⟩ := head_branch_edge hc
    have e1 : s(c₁, a) = s(c₁, z') := hall _ hmem (Sym2.mem_mk_left _ _)
    have e2 : s(c₁, z) = s(c₁, z') := hall _ hzedge (Sym2.mem_mk_left _ _)
    have hfe : s(c₁, a) = s(c₁, z) := e1.trans e2.symm
    have : a = z := by
      rcases Sym2.eq_iff.mp hfe with ⟨-, h⟩ | ⟨-, h'⟩
      · exact h
      · exact absurd h'.symm ha.ne
    exact haz this
  rcases mem_ends_of_mem hc.from'.2.1 hc.from'.2.2 haq hnotint with h | h
  · exact ha.ne' h
  · -- `a = v₂` would make `v₁v₂` an edge of `H`, hence an edge of the branch, impossible
    have hadj12 : H.Adj c₁ c₂ := h ▸ ha
    have hmem : (φ ⟨s(c₁, c₂), hadj12⟩ : V) ∈ N c₁ ∩ N c₂ := by
      constructor
      · exact (mem_star_iff (StarStarContext.star_eq hc.ctx) hadj12).mpr
          (Sym2.mem_mk_left _ _)
      · exact (mem_star_iff (StarStarContext.star_eq hc.ctx) hadj12).mpr
          (Sym2.mem_mk_right _ _)
    have hsub := stars_inter_subset_rung hc.ctx hc.branch hc.from' h2 hmem
    have hin : s(c₁, c₂) ∈ trackEdges q := (image_mem_iff hadj12).mp hsub
    exact ends_edge_not_mem hc.from' h3 hin

private theorem exists_track_to_w :
    ∃ (W : List (Fin n)) (_h2 : 2 ≤ W.length) (_hW : IsTrackFrom H W c₁ w),
      (∀ e ∈ trackEdges W, e ∉ trackEdges q) ∧
      (∀ y ∈ W, y ≠ c₁ → y ∉ q) ∧ s(c₁, w) ∉ trackEdges W := by
  classical
  have h3 := CommonNeighbourCase.three_le_branch_length hc
  have h2q : 2 ≤ q.length := hc.len2
  obtain ⟨z, hz, hzw, hzq, hzedge, hall, hr₁eq⟩ := head_branch_edge hc
  obtain ⟨a, ha, haz, haw, haq⟩ := exists_third_neighbour hc hzedge
  have hc3 : CyclicallyThreeConnected H :=
    ⟨m, J, hc.ctx.ready.isKConnected, hc.ctx.ready.isSubdivision⟩
  have hS : ConnectedSet H ({x : Fin n | x ∈ q}ᶜ) :=
    connectedSet_compl_of_isBranch hc3 hc.branch h2q
  have hwq : w ∉ q := w_not_mem_branch hc
  obtain ⟨a', ha', w', hw', Pt, hPt, hPtS, -, -⟩ :=
    exists_track_meeting_sets_only_at_ends H ({x : Fin n | x ∈ q}ᶜ) {a} {w} hS ⟨a, rfl⟩ ⟨w, rfl⟩
      (by simpa using haq) (by simpa using hwq)
  have haa : a' = a := by simpa using ha'
  have hww : w' = w := by simpa using hw'
  rw [haa, hww] at hPt
  have hc₁q : c₁ ∈ q := List.mem_of_head? hc.from'.2.1
  have hcPt : c₁ ∉ Pt := fun hmem => (hPtS c₁ hmem) hc₁q
  have hPtpos : 0 < Pt.length := List.length_pos_of_ne_nil hPt.1.1
  have hPt0 : Pt[0]'hPtpos = a := getElem_zero_of_head? hPt.2.1 hPtpos
  have hW : IsTrackFrom H (c₁ :: Pt) c₁ w := isTrackFrom_cons hPt ha hcPt
  have h2 : 2 ≤ (c₁ :: Pt).length := by simp only [List.length_cons]; omega
  have hoff : ∀ y ∈ (c₁ :: Pt), y ≠ c₁ → y ∉ q := by
    intro y hy hyne
    rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd rfl hyne
    · exact hPtS y hy
  have hmemq : ∀ e : Sym2 (Fin n), e ∈ trackEdges q → ∀ y ∈ e, y ∈ q := by
    rintro e ⟨i, hi, rfl⟩ y hy
    rcases Sym2.mem_iff.mp hy with h | h <;> rw [h] <;> exact List.getElem_mem _
  have hdisj : ∀ e ∈ trackEdges (c₁ :: Pt), e ∉ trackEdges q := by
    rintro e ⟨i, hi, rfl⟩ hq'
    have hA : (c₁ :: Pt)[i]'(by omega) ∈ q := hmemq _ hq' _ (Sym2.mem_mk_left _ _)
    have hB : (c₁ :: Pt)[i + 1]'hi ∈ q := hmemq _ hq' _ (Sym2.mem_mk_right _ _)
    have e1 : (c₁ :: Pt)[i]'(by omega) = c₁ := by
      by_contra hcon
      exact hoff _ (List.getElem_mem _) hcon hA
    have e2 : (c₁ :: Pt)[i + 1]'hi = c₁ := by
      by_contra hcon
      exact hoff _ (List.getElem_mem _) hcon hB
    have := hW.nodup.getElem_inj_iff.mp (e1.trans e2.symm)
    omega
  have hfirst : firstTrackEdge (c₁ :: Pt) h2 = s(c₁, a) := by
    simp only [firstTrackEdge, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hPt0]
  refine ⟨c₁ :: Pt, h2, hW, hdisj, hoff, ?_⟩
  intro hin
  have hEq := edge_eq_firstTrackEdge hW h2 hin (Sym2.mem_mk_left _ _)
  rw [hfirst] at hEq
  rcases Sym2.eq_iff.mp hEq with ⟨-, h⟩ | ⟨h1, -⟩
  · exact haw h.symm
  · exact ha.ne h1

/-- There is a path `T` with at least two vertices in the appearance, from a vertex `a₃` of the
clique at `w` to `r₁`. It avoids the clique at `c₂` and the vertex `a₁`, it meets the rung only in
`r₁`, and it meets the clique at `w` only in `a₃`. -/
theorem CommonNeighbourCase.exists_path_from_star_w :
    ∃ (T : List V) (a₃ : V),
      IsPathFrom G T a₃ r₁ ∧ 2 ≤ T.length ∧ (∀ x ∈ T, x ∈ K) ∧ a₃ ∈ N w ∧
      (∀ x ∈ T, x ∉ N c₂) ∧ hc.a₁ ∉ T ∧
      (∀ x ∈ T, x ∈ R → x = r₁) ∧ (∀ x ∈ T, x ∈ N w → x = a₃) := by
  classical
  have h3 := CommonNeighbourCase.three_le_branch_length hc
  obtain ⟨z, hz, hzw, hzq, hzedge, hall, hr₁eq⟩ := head_branch_edge hc
  obtain ⟨W, h2, hW, hdisj, hoff, hnot⟩ := exists_track_to_w hc
  have hmemW : ∀ e : Sym2 (Fin n), e ∈ trackEdges W → ∀ y ∈ e, y ∈ W := by
    rintro e ⟨i, hi, rfl⟩ y hy
    rcases Sym2.mem_iff.mp hy with h | h <;> rw [h] <;> exact List.getElem_mem _
  have hzW : z ∉ W := fun hmem => hoff z hmem hz.ne' hzq
  have hc₂W : c₂ ∉ W := fun hmem =>
    hoff c₂ hmem (CommonNeighbourCase.stars_ne hc).symm (List.mem_of_getLast? hc.from'.2.2)
  have hRwPath : IsPathFrom G (trackRung φ W hW.1) (firstRungVertex φ W hW.1 h2)
      (lastRungVertex φ W hW.1 h2) := trackRung_isPathFrom_ends φ hW h2
  have hr₁notRw : r₁ ∉ trackRung φ W hW.1 := by
    intro hmem
    obtain ⟨f, hf, hfW, hfeq⟩ := (mem_trackRung_iff φ hW.1).mp hmem
    have hEq : s(c₁, z) = f :=
      congrArg Subtype.val (φ.injective (Subtype.ext (hr₁eq.symm.trans hfeq)))
    exact hdisj f hfW (hEq ▸ hzedge)
  have hcross : ∀ y ∈ trackRung φ W hW.1,
      (G.Adj r₁ y ↔ y = firstRungVertex φ W hW.1 h2) := by
    intro y hy
    obtain ⟨f, hf, hfW, rfl⟩ := (mem_trackRung_iff φ hW.1).mp hy
    constructor
    · intro hadj
      rw [hr₁eq] at hadj
      have hL : H.lineGraph.Adj ⟨s(c₁, z), hz⟩ ⟨f, hf⟩ := φ.map_rel_iff.mp hadj
      obtain ⟨-, v, hv1, hv2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hL
      have hvc : v = c₁ := by
        rcases Sym2.mem_iff.mp hv1 with h | h
        · exact h
        · exact absurd (h ▸ hmemW f hfW v hv2) hzW
      rw [hvc] at hv2
      have hEq := edge_eq_firstTrackEdge hW h2 hfW hv2
      exact congrArg (fun t : H.edgeSet => (φ t : V)) (Subtype.ext hEq)
    · intro hEq
      rw [hEq]
      refine star_adj (StarStarContext.star_eq hc.ctx) c₁ (CommonNeighbourCase.r₁_mem_star₁ hc)
        (firstRungVertex_mem_star (StarStarContext.star_eq hc.ctx) hW h2) ?_
      intro hcon
      exact hr₁notRw (hcon ▸ firstRungVertex_mem φ hW.1 h2)
  have hT0 : IsPathFrom G ([r₁] ++ trackRung φ W hW.1) r₁ (lastRungVertex φ W hW.1 h2) := by
    refine glue_path ⟨isPathList_singleton G r₁, rfl, rfl⟩ hRwPath ?_ ?_
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hr₁notRw
    · intro x hx y hy
      rw [List.mem_singleton] at hx
      subst hx
      simpa using hcross y hy
  refine ⟨([r₁] ++ trackRung φ W hW.1).reverse, lastRungVertex φ W hW.1 h2,
    isPathFrom_reverse hT0, ?_, ?_, lastRungVertex_mem_star (StarStarContext.star_eq hc.ctx) hW h2,
    ?_, ?_, ?_, ?_⟩
  · have hlen : (trackRung φ W hW.1).length = trackLength W := trackRung_length φ W hW.1
    simp only [List.length_reverse, List.length_append, List.length_singleton, hlen, trackLength]
    omega
  · intro x hx
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · exact StarStarContext.star_subset hc.ctx c₁ (CommonNeighbourCase.r₁_mem_star₁ hc)
    · exact trackRung_subset_K φ W hW.1 x hx
  · intro x hx hmem
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · exact CommonNeighbourCase.r₁_not_mem_star₂ hc hmem
    · obtain ⟨f, hf, hfW, rfl⟩ := (mem_trackRung_iff φ hW.1).mp hx
      have hin := (mem_star_iff (StarStarContext.star_eq hc.ctx) hf).mp hmem
      exact hc₂W (hmemW f hfW c₂ hin)
  · intro hx
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact (CommonNeighbourCase.r₁_ne_a₁ hc) hx.symm
    · obtain ⟨f, hf, hfW, hfeq⟩ := (mem_trackRung_iff φ hW.1).mp hx
      have hEq : s(c₁, w) = f := congrArg Subtype.val (φ.injective (Subtype.ext hfeq))
      exact hnot (hEq ▸ hfW)
  · intro x hx hxR
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · rfl
    · obtain ⟨f, hf, hfW, rfl⟩ := (mem_trackRung_iff φ hW.1).mp hx
      exact absurd ((CommonNeighbourCase.edge_mem_rung_iff hc hf).mp hxR) (hdisj f hfW)
  · intro x hx hxw
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx
    · exfalso
      rw [hr₁eq] at hxw
      have hin := (mem_star_iff (StarStarContext.star_eq hc.ctx) hz).mp hxw
      rcases Sym2.mem_iff.mp hin with h | h
      · exact CommonNeighbourCase.w_ne₁ hc h
      · exact hzw h.symm
    · obtain ⟨f, hf, hfW, rfl⟩ := (mem_trackRung_iff φ hW.1).mp hx
      have hwf := (mem_star_iff (StarStarContext.star_eq hc.ctx) hf).mp hxw
      have hEq := edge_eq_lastTrackEdge hW h2 hfW hwf
      exact congrArg (fun t : H.edgeSet => (φ t : V)) (Subtype.ext hEq)

end PaperLib.PerfectGraph
