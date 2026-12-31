/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for knots on a twist

Let `(S, T)` be a maximal striation, under the hypotheses `MaximalStriationHypotheses`. Let `F` be a
connected set off it that is minimal with attachments that are not local, and suppose that no vertex
of `F` that sees a whole antirung has neighbours on two strips. Take two strips and two antistrips
that form a twist, and choose rungs `P, P'` and antirungs `Q, Q'` in them. Up to reversal they form
a knot. This file reads the attachment theorem for knots in terms of the striation. If the
attachments of `F` are not local for this knot, then `F` is the vertex set of a path that copies one
end or both ends of `P` on the antirungs, and `F` has no neighbours on `P'`. Or the same holds with
`P` and `P'` exchanged. The path is all of `F`, since its attachments are already not local. The
other outcomes of the attachment theorem give a vertex that sees both rungs and all of one antirung.

## Main definitions

* `IsMinimalConnectedSet`: a minimal connected set with attachments that are not local
* `CopiesRung`: the vertex set of a path that copies ends of a rung

## Main results

* `MaximalStriationHypotheses.copiesRung_on_twist`: the attachment theorem on a twist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {F : Set V}

/-- The set `F` is connected and lies off the striation `(S, T)`, no vertex of `F` that sees a whole
antirung has neighbours on two strips, and no smaller connected subset of `F` has attachments that
are not local. -/
structure IsMinimalConnectedSet (G : SimpleGraph V) (S : ι → StripTriple V)
    (T : κ → StripTriple V) (F : Set V) : Prop where
  /-- The set `F` lies off the striation. -/
  subset_compl : F ⊆ (striationVertices S T)ᶜ
  /-- The set `F` is connected. -/
  connected : ConnectedSet G F
  /-- A vertex of `F` that sees a whole antirung has neighbours on at most one strip. -/
  eq_of_sees_antirung : ∀ f ∈ F, ∀ j Q, IsSRung Gᶜ (T j) Q → (∀ w ∈ Q, G.Adj f w) → ∀ i i',
    (∃ v ∈ (S i).vertices, G.Adj f v) → (∃ v ∈ (S i').vertices, G.Adj f v) → i = i'
  /-- Every connected subset of `F` whose attachments are not local is equal to `F`. -/
  eq_of_subset : ∀ F' ⊆ F, ConnectedSet G F' →
    ¬ LocalForStriation G S T (attachments G F' (striationVertices S T)) → F' = F

/-- The set `F` has no neighbours on `P'`, and it is the vertex set of a path that copies one end or
both ends of the path `P` on the set `M`. -/
@[expose] def CopiesRung (G : SimpleGraph V) (F : Set V) (P P' : List V) (M : Set V) : Prop :=
  (∀ f ∈ F, ∀ v ∈ P', ¬ G.Adj f v) ∧
    ((∃ c d R r s, (IsPathFrom G P c d ∨ IsPathFrom G P d c) ∧ IsPathCopyingEnd G F P c M R r s) ∨
      ∃ a b R r s, IsPathFrom G P a b ∧ IsPathCopyingEnds G F a b M R r s)

section Rungs

variable {i i' : ι} {j : κ} {P P' Q R : List V} {M N : Set V} {r s : V}

/-- Let `P` and `P'` be rungs of different strips, let `M` contain an antirung, and let `N` contain
`P'` and `M`. If a path in `F` copies one end of `P` on `N`, then the path is all of `F`, and `F`
copies the rung `P`. -/
private theorem copiesRung_of_end (hL : IsStriation G S T) (hF : IsMinimalConnectedSet G S T F)
    (hii' : i ≠ i') (hP : IsSRung G (S i) P) (hP' : IsSRung G (S i') P')
    (hQ : IsSRung Gᶜ (T j) Q) (hQM : {v | v ∈ Q} ⊆ M) (hMN : M ⊆ N) (hPN : ∀ v ∈ P', v ∈ N)
    {c d : V}
    (hcd : IsPathFrom G P c d ∨ IsPathFrom G P d c) (hRF : ∀ v ∈ R, v ∈ F)
    (h : IsPathCopyingEnd G {v | v ∈ R} P c N R r s) : CopiesRung G F P P' M := by
  obtain ⟨hr, hs⟩ := h.ends_mem
  obtain ⟨z, hzQ, hz⟩ :=
    exists_private_neighbour_on_antirung (hL.parallel_or_coParallel i j) hP hcd hQ
  obtain ⟨w, hwP, hwc, hsw⟩ := h.exists_adj
  have hc := mem_of_isPathFrom_or hcd
  -- the attachments `w` and `z` of the path are not adjacent
  have hset : {v | v ∈ R} = F := by
    refine hF.eq_of_subset _ hRF
      h.isPathFrom.isPathList.connectedSet_setOf_mem fun hloc => ?_
    have hrz : G.Adj r z := (h.adj_iff z (hMN (hQM hzQ))).mpr ((hz c hc).mpr rfl).symm
    have hwz : G.Adj w z := hloc.isCompleteBetween
      ⟨⟨hP.mem_striationVertices_left hwP, s, hs, hsw.symm⟩,
        Set.mem_iUnion_of_mem i (hP.mem_vertices hwP)⟩
      ⟨⟨hQ.mem_striationVertices_right hzQ, r, hr, hrz.symm⟩,
        Set.mem_iUnion_of_mem j (hQ.mem_vertices hzQ)⟩
    exact hwc ((hz w hwP).mp hwz.symm)
  rw [hset] at h
  refine ⟨fun f hf v hv hadj => ?_, Or.inl ⟨c, d, R, r, s, hcd, h.mono hMN⟩⟩
  by_cases hfr : f = r
  · rw [hfr] at hadj
    exact hL.anticomplete_strips hii' (hP.mem_vertices hc)
      (hP'.mem_vertices hv) ((h.adj_iff v (hPN v hv)).mp hadj)
  · exact h.not_adj f hf hfr v (hPN v hv) hadj

/-- Let `P` and `P'` be rungs of different strips, let `M` contain an antirung, and let `N` contain
`P'` and `M`. If an odd path in `F` copies both ends of `P` on `N`, then the path is all of `F`, and
`F` copies the rung `P`. -/
private theorem copiesRung_of_ends (hL : IsStriation G S T) (hF : IsMinimalConnectedSet G S T F)
    (hii' : i ≠ i') (hP : IsSRung G (S i) P) (hP' : IsSRung G (S i') P')
    (hQ : IsSRung Gᶜ (T j) Q) (hQM : {v | v ∈ Q} ⊆ M) (hMN : M ⊆ N) (hPN : ∀ v ∈ P', v ∈ N)
    {a b : V}
    (hab : IsPathFrom G P a b ∨ IsPathFrom G P b a) (hRF : ∀ v ∈ R, v ∈ F)
    (h : IsPathCopyingEnds G {v | v ∈ R} a b N R r s) : CopiesRung G F P P' M := by
  -- every vertex of `Q` sees one end of `P`, so it is an attachment of the path
  have hcov : ∀ w ∈ Q, G.Adj a w ∨ G.Adj b w := by
    intro w hw
    have hor : ∀ {a b : V}, IsPathFrom G P a b → G.Adj a w ∨ G.Adj b w := fun hab =>
      adj_or_adj_of_parallel_or_coParallel (hL.parallel_or_coParallel i j)
        (hP.ends_mem hab).1 (hP.ends_mem hab).2 w
        (hQ.mem_vertices hw)
    exact hab.elim hor fun h => (hor h).symm
  have hset : {v | v ∈ R} = F := by
    refine hF.eq_of_subset _ hRF
      h.isPathFrom.isPathList.connectedSet_setOf_mem fun hloc => ?_
    obtain ⟨w, hw, hwn⟩ := hloc.exists_notMem j hQ
    exact hwn ⟨hQ.mem_striationVertices_right hw, h.exists_adj (hMN (hQM hw)) (hcov w hw)⟩
  rw [hset] at h
  refine ⟨fun f hf v hv hadj => ?_, Or.inr ?_⟩
  · have hnot : ∀ c ∈ P, ¬ G.Adj c v := fun c hc =>
      hL.anticomplete_strips hii' (hP.mem_vertices hc)
        (hP'.mem_vertices hv)
    by_cases hfr : f = r
    · rw [hfr] at hadj
      exact hnot a (mem_of_isPathFrom_or hab) ((h.adj_iff_first v (hPN v hv)).mp hadj)
    by_cases hfs : f = s
    · rw [hfs] at hadj
      exact hnot b (mem_of_isPathFrom_or hab.symm) ((h.adj_iff_last v (hPN v hv)).mp hadj)
    · exact h.not_adj f hf hfr hfs v (hPN v hv) hadj
  · rcases hab with hab | hab
    · exact ⟨a, b, R, r, s, hab, h.mono hMN⟩
    · exact ⟨b, a, R.reverse, s, r, hab, (h.mono hMN).reverse⟩

end Rungs

/-- Let `(S, T)` be a striation satisfying `MaximalStriationHypotheses`, and let `F` be a set as in
`IsMinimalConnectedSet`. Let `P, P'` be rungs of two strips and `Q, Q'` antirungs of two antistrips,
where the strips and antistrips form a twist. Suppose that `F` has neighbours on both `P` and `P'`,
or that every vertex of `Q` has a neighbour in `F`, or that two nonadjacent vertices of `P` and `Q`
have neighbours in `F`. Then `F` copies one of the two rungs on `Q ∪ Q'` and has no neighbours on
the other. -/
theorem MaximalStriationHypotheses.copiesRung_on_twist [Finite V]
    (hs : MaximalStriationHypotheses G S T) (hF : IsMinimalConnectedSet G S T F) {i i' : ι}
    (hii' : i ≠ i') {j j' : κ} (hjj' : j ≠ j') (htw : IsTwist G (S i) (S i') (T j) (T j'))
    {P P' Q Q' : List V} (hP : IsSRung G (S i) P) (hP' : IsSRung G (S i') P')
    (hQ : IsSRung Gᶜ (T j) Q) (hQ' : IsSRung Gᶜ (T j') Q')
    (hnl : ((∃ v ∈ P, ∃ f ∈ F, G.Adj v f) ∧ ∃ v ∈ P', ∃ f ∈ F, G.Adj v f) ∨
      (∀ w ∈ Q, ∃ f ∈ F, G.Adj w f) ∨
      ∃ u ∈ P, ∃ w ∈ Q, (∃ f ∈ F, G.Adj u f) ∧ (∃ f ∈ F, G.Adj w f) ∧ ¬ G.Adj u w) :
    CopiesRung G F P P' ({v | v ∈ Q} ∪ {v | v ∈ Q'}) ∨
      CopiesRung G F P' P ({v | v ∈ Q} ∪ {v | v ∈ Q'}) := by
  have hL := hs.toIsStriation
  obtain ⟨k, hkP, hkQ⟩ := hL.exists_knot_of_twist (i := ![i, i']) (j := ![j, j']) hii' hjj' htw
    (P := ![P, P']) (Q := ![Q, Q']) (Fin.forall_fin_two.mpr ⟨hP, hP'⟩)
    (Fin.forall_fin_two.mpr ⟨hQ, hQ'⟩)
  obtain rfl : k.P 0 = P := congrFun hkP 0
  obtain rfl : k.P 1 = P' := congrFun hkP 1
  obtain rfl : k.Q 0 = Q := congrFun hkQ 0
  obtain rfl : k.Q 1 = Q' := congrFun hkQ 1
  have hP₂ : ∀ l, IsSRung G (S (![i, i'] l)) (k.P l) := Fin.forall_fin_two.mpr ⟨hP, hP'⟩
  have hQ₂ : ∀ l, IsSRung Gᶜ (T (![j, j'] l)) (k.Q l) := Fin.forall_fin_two.mpr ⟨hQ, hQ'⟩
  have hne : ∀ l, ![i, i'] l ≠ ![i, i'] (l + 1) := Fin.forall_fin_two.mpr ⟨hii', hii'.symm⟩
  have hFk : F ⊆ k.vertsᶜ := by
    rintro f hf (⟨l, hl⟩ | ⟨l, hl⟩)
    · exact hF.subset_compl hf ((hP₂ l).mem_striationVertices_left hl)
    · exact hF.subset_compl hf ((hQ₂ l).mem_striationVertices_right hl)
  have hloc : ¬ k.IsLocal (attachments G F k.verts) := by
    rintro ⟨⟨l, hl⟩, hall, hcomp⟩
    rcases hnl with h | h | ⟨u, hu, w, hw, huF, hwF, huw⟩
    · obtain ⟨v, hv, hvF⟩ :=
        Fin.forall_fin_two (p := fun l => ∃ v ∈ k.P l, ∃ f ∈ F, G.Adj v f).mpr h l
      exact hl v hv ⟨Or.inl ⟨l, hv⟩, hvF⟩
    · obtain ⟨w, hw, hwn⟩ := hall 0
      exact hwn ⟨Or.inr ⟨0, hw⟩, h w hw⟩
    · exact huw (hcomp hu hw ⟨Or.inl ⟨0, hu⟩, huF⟩ ⟨Or.inr ⟨0, hw⟩, hwF⟩)
  -- no vertex of `F` sees all of one antirung and has neighbours on both rungs
  have hnot : ∀ f ∈ F, ∀ l, (∀ w ∈ k.Q l, G.Adj f w) → ¬ ∀ l, ∃ v ∈ k.P l, G.Adj f v :=
    fun f hf l hcov hv => by
      have hv' : ∀ l, ∃ v ∈ (S (![i, i'] l)).vertices, G.Adj f v := fun l =>
        (hv l).imp fun v => And.imp_left (IsSRung.mem_vertices (hP₂ l))
      exact hii' (hF.eq_of_sees_antirung f hf _ _ (hQ₂ l) hcov _ _ (hv' 0) (hv' 1))
  have key : ∀ l, CopiesRung G F (k.P l) (k.P (l + 1)) ({v | v ∈ k.Q 0} ∪ {v | v ∈ k.Q 1}) →
      CopiesRung G F (k.P 0) (k.P 1) ({v | v ∈ k.Q 0} ∪ {v | v ∈ k.Q 1}) ∨
        CopiesRung G F (k.P 1) (k.P 0) ({v | v ∈ k.Q 0} ∪ {v | v ∈ k.Q 1}) :=
    Fin.forall_fin_two.mpr ⟨Or.inl, Or.inr⟩
  have hMN : ∀ l, {v | v ∈ k.Q 0} ∪ {v | v ∈ k.Q 1} ⊆ k.offP l := by
    rintro l v (hv | hv)
    exacts [Or.inr ⟨0, hv⟩, Or.inr ⟨1, hv⟩]
  rcases k.attachmentOutcome_of_not_isLocal hs.isBerge hs.not_enlargementAppears
      hs.not_hasOvershadowedAppearance hs.not_hasOvershadowedAppearance_compl hFk hF.connected
      hloc with
    ⟨f, hf, ⟨l, hcov⟩, hmeet, -⟩ | ⟨l, s, R, r₁, r₂, hRF, hR⟩ | ⟨l, s, R, r₁, r₂, hRF, hR, -⟩ |
    ⟨l, t, f, hf, hcopy, -⟩
  · exact (hnot f hf l hcov hmeet).elim
  · exact key l (copiesRung_of_end hL hF (hne l) (hP₂ l) (hP₂ (l + 1)) hQ Set.subset_union_left
      (hMN l) (fun v hv => Or.inl hv) (k.isPathFrom_or l s) hRF hR)
  · exact key l (copiesRung_of_ends hL hF (hne l) (hP₂ l) (hP₂ (l + 1)) hQ Set.subset_union_left
      (hMN l) (fun v hv => Or.inl hv) (k.isPathFrom_or l s) hRF hR)
  · -- a copy of an end of an antirung sees the other antirung and both rungs
    refine (hnot f hf (l + 1) (fun w hw => (hcopy w (Or.inl hw)).mpr
      (k.complete l _ (k.q_mem l t) w hw)) fun l' => ?_).elim
    have hp := k.p_mem l' (t + k.sign l' l)
    exact ⟨_, hp, (hcopy _ (Or.inr ⟨l', hp⟩)).mpr ((k.adj_iff l' l t _ hp).mpr rfl).symm⟩

end PaperLib.PerfectGraph
