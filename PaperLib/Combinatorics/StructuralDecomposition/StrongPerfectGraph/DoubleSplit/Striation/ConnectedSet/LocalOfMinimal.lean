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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.KnotOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.LargerStriation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.OneEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.LongAntirung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Connected sets have local attachments

Let `(S, T)` be a maximal striation, under the hypotheses `MaximalStriationHypotheses`. Let `F` be a
connected set off it such that no vertex of `F` that sees a whole antirung has neighbours on two
strips. This file shows that the attachments of `F` are local. If not, take such a set `F` that is
minimal. On each twist, `F` is the vertex set of a path that copies ends of a rung on two antirungs,
by the attachment theorem for knots. The copied ends and the ends of the path do not depend on the
antirungs, so the path has the same pattern on all antistrips. This gives a larger striation, in one
of three ways. If no antirung consists of attachments, the path copies one end of a rung `P`, and it
is added to the strip of `P`. If some antirung consists of attachments and `F` meets a strip, the
path copies both ends of a rung, and it is added to that strip. If `F` meets no strip, the path
becomes a new strip.

## Main results

* `MaximalStriationHypotheses.localForStriation_of_connected`: connected sets have local attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {F : Set V}

/-- Let `N` be a property of antirungs, and let `C x` say that the choice `x` fits an antirung.
Suppose that for every antirung with `N` and every antirung of another antistrip, some choice fits
both. Suppose also that an antirung with a fitting choice has `N` and has only one fitting choice.
If some antirung has `N`, then one choice fits all antirungs. -/
private theorem exists_forall_of_pairs {α : Type*} (hn : ∀ j : Fin n, ∃ j', j ≠ j')
    (hT : ∀ j, ∃ Q, IsSRung Gᶜ (T j) Q) {N : List V → Prop} {C : α → List V → Prop}
    (hpair : ∀ j k, j ≠ k → ∀ Q Q', IsSRung Gᶜ (T j) Q → IsSRung Gᶜ (T k) Q' → N Q →
      ∃ x, C x Q ∧ C x Q')
    (hN : ∀ j x Q, IsSRung Gᶜ (T j) Q → C x Q → N Q)
    (huniq : ∀ j x y Q, IsSRung Gᶜ (T j) Q → C x Q → C y Q → x = y)
    {j : Fin n} {Q : List V} (hQ : IsSRung Gᶜ (T j) Q) (hNQ : N Q) :
    ∃ x, ∀ k Q', IsSRung Gᶜ (T k) Q' → C x Q' := by
  obtain ⟨k, hjk⟩ := hn j
  obtain ⟨Q₁, hQ₁⟩ := hT k
  obtain ⟨x, hx, hx₁⟩ := hpair j k hjk Q Q₁ hQ hQ₁ hNQ
  refine ⟨x, fun l Q' hQ' => ?_⟩
  by_cases hjl : j = l
  · obtain ⟨y, hy, hy'⟩ := hpair k l (fun h => hjk (hjl.trans h.symm)) Q₁ Q' hQ₁ hQ'
      (hN k x Q₁ hQ₁ hx₁)
    rwa [huniq k x y Q₁ hQ₁ hx₁ hy]
  · obtain ⟨y, hy, hy'⟩ := hpair j l hjl Q Q' hQ hQ' hNQ
    rwa [huniq j x y Q hQ hx hy]

/-- Every vertex of an antistrip of a striation lies on an antirung. -/
private theorem exists_antirung_mem (hL : IsStriation G S T) {w : V}
    (hw : w ∈ ⋃ j, (T j).vertices) : ∃ j Q, IsSRung Gᶜ (T j) Q ∧ w ∈ Q := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
  obtain ⟨Q, hQ, hwQ⟩ := (hL.isAntistrip j).exists_isSRung_mem hj
  exact ⟨j, Q, hQ, hwQ⟩

/-! ### Minimal connected sets -/

/-- The set `F` has neighbours on at most one strip. -/
private theorem eq_of_attachments_meet_strips [Finite V]
    (hs : MaximalStriationHypotheses G S T) (hF : IsMinimalConnectedSet G S T F)
    {i i' : Fin m} {u u' : V}
    (hu : u ∈ (S i).vertices) (huF : ∃ f ∈ F, G.Adj u f) (hu' : u' ∈ (S i').vertices)
    (huF' : ∃ f ∈ F, G.Adj u' f) : i = i' := by
  have hL := hs.toIsStriation
  by_contra hii'
  obtain ⟨P, hP, huP⟩ := (hL.isStrip i).exists_isSRung_mem hu
  obtain ⟨P', hP', huP'⟩ := (hL.isStrip i').exists_isSRung_mem hu'
  obtain ⟨j, j', hjj', htw⟩ := hL.exists_isTwist_of_strips hii'
  obtain ⟨Q, hQ⟩ := (hL.isAntistrip j).exists_isSRung
  obtain ⟨Q', hQ'⟩ := (hL.isAntistrip j').exists_isSRung
  have h := hs.copiesRung_on_twist hF hii' hjj' htw hP hP' hQ hQ'
    (Or.inl ⟨⟨u, huP, huF⟩, u', huP', huF'⟩)
  obtain ⟨f, hf, huf⟩ := huF
  obtain ⟨f', hf', huf'⟩ := huF'
  rcases h with h | h
  · exact h.1 f' hf' u' huP' huf'.symm
  · exact h.1 f hf u huP huf.symm

/-- If `F` has a neighbour in the strip `Sᵢ`, then it has none in the other strips. -/
private theorem anticomplete_of_attachment [Finite V]
    (hs : MaximalStriationHypotheses G S T) (hF : IsMinimalConnectedSet G S T F)
    {i : Fin m} {u : V} (hu : u ∈ (S i).vertices)
    (huF : ∃ f ∈ F, G.Adj u f) (k : Fin m) (hki : k ≠ i) :
    G.IsAntiCompleteBetween F (S k).vertices := fun f hf _ hv hadj =>
  hki (eq_of_attachments_meet_strips hs hF hv ⟨f, hf, hadj.symm⟩ hu huF)

/-- If no antirung consists of attachments of `F`, then the attachments on strips are complete to
those on antistrips. Otherwise `F` is a path that can be added to a strip at one end. -/
private theorem adj_of_attachments [Finite V] (hs : MaximalStriationHypotheses G S T)
    (hF : IsMinimalConnectedSet G S T F)
    (hanti : ∀ j Q, IsSRung Gᶜ (T j) Q → ¬ ∀ w ∈ Q, ∃ f ∈ F, G.Adj w f)
    {i : Fin m} {j : Fin n} {u w : V} (hu : u ∈ (S i).vertices) (huF : ∃ f ∈ F, G.Adj u f)
    (hw : w ∈ (T j).vertices) (hwF : ∃ f ∈ F, G.Adj w f) : G.Adj u w := by
  have hL := hs.toIsStriation
  by_contra huw
  obtain ⟨P, hP, huP⟩ := (hL.isStrip i).exists_isSRung_mem hu
  obtain ⟨Q₀, hQ₀, hwQ₀⟩ := (hL.isAntistrip j).exists_isSRung_mem hw
  -- for every antirung, `F` contains a path from the same `r` to the same `s` that copies the same
  -- end `c` of `P`
  obtain ⟨⟨c, r, s⟩, hall⟩ : ∃ x : V × V × V, ∀ k Q, IsSRung Gᶜ (T k) Q →
      ∃ d R, (IsPathFrom G P x.1 d ∨ IsPathFrom G P d x.1) ∧
        IsPathCopyingEnd G F P x.1 {v | v ∈ Q} R x.2.1 x.2.2 := by
    refine exists_forall_of_pairs (N := fun Q => ∃ u ∈ P, (∃ f ∈ F, G.Adj u f) ∧
      ∃ w ∈ Q, (∃ f ∈ F, G.Adj w f) ∧ ¬ G.Adj u w) hL.exists_ne_antistrip
      (fun j => (hL.isAntistrip j).exists_isSRung) ?_ ?_ ?_ hQ₀
      ⟨u, huP, huF, w, hwQ₀, hwF, huw⟩
    · -- antirungs of two different antistrips have `c`, `r` and `s` in common
      rintro j k hjk Q Q' hQ hQ' ⟨u, hu, huF, w, hw, hwF, huw⟩
      obtain ⟨i', hii', htw⟩ := hL.exists_twist_with_fixed_strip i hjk
      obtain ⟨P', hP'⟩ := (hL.isStrip i').exists_isSRung
      rcases hs.copiesRung_on_twist hF hii' hjk htw hP hP' hQ hQ'
          (Or.inr (Or.inr ⟨u, hu, w, hw, huF, hwF, huw⟩)) with
        ⟨-, ⟨c, d, R, r, s, hcd, hR⟩ | ⟨a, b, R, r, s, hab, hR⟩⟩ | ⟨hnone, -⟩
      · exact ⟨(c, r, s), ⟨d, R, hcd, hR.mono Set.subset_union_left⟩,
          d, R, hcd, hR.mono Set.subset_union_right⟩
      · -- the path would see every vertex of `Q`
        obtain ⟨ha, hb⟩ := hP.ends_mem hab
        refine (hanti j Q hQ fun w hw => ?_).elim
        exact hR.exists_adj (Or.inl hw) (adj_or_adj_of_parallel_or_coParallel
          (hL.parallel_or_coParallel i j) ha hb w (hQ.mem_vertices hw))
      · obtain ⟨f, hf, huf⟩ := huF
        exact (hnone f hf u hu huf.symm).elim
    · -- a copied end gives two nonadjacent attachments on `P` and `Q`
      rintro j ⟨c, r, s⟩ Q hQ ⟨d, R, hcd, hR⟩
      obtain ⟨z, hz, hzP⟩ :=
        exists_private_neighbour_on_antirung (hL.parallel_or_coParallel i j) hP hcd hQ
      obtain ⟨v, hv, hvc, hsv⟩ := hR.exists_adj
      have hc := mem_of_isPathFrom_or hcd
      exact ⟨v, hv, ⟨s, hR.ends_mem.2, hsv.symm⟩, z, hz,
        ⟨r, hR.ends_mem.1, ((hR.adj_iff z hz).mpr ((hzP c hc).mpr rfl).symm).symm⟩,
        fun h => hvc ((hzP v hv).mp h.symm)⟩
    · -- the antirung determines `c`, `r` and `s`
      rintro j ⟨c, r, s⟩ ⟨c', r', s'⟩ Q hQ ⟨d, R, hcd, hR⟩ ⟨d', R', hcd', hR'⟩
      obtain ⟨z, hz, hzP⟩ :=
        exists_private_neighbour_on_antirung (hL.parallel_or_coParallel i j) hP hcd hQ
      have hrz : G.Adj r z :=
        (hR.adj_iff z hz).mpr ((hzP c (mem_of_isPathFrom_or hcd)).mpr rfl).symm
      have hr : r = r' := by
        by_contra hne
        exact hR'.not_adj r hR.ends_mem.1 hne z hz hrz
      have hcc' : c' = c := (hzP c' (mem_of_isPathFrom_or hcd')).mp
        ((hR'.adj_iff z hz).mp (by rw [← hr]; exact hrz)).symm
      obtain ⟨v, hv, hvc, hsv⟩ := hR.exists_adj
      have hs : s = s' := by
        by_contra hne
        exact hR'.not_adj_path s hR.ends_mem.2 hne v hv (by rw [hcc']; exact hvc) hsv
      rw [hr, hcc', hs]
  -- so `F` can be added to the strip of `P` at the end `c`, which contradicts the maximality
  obtain ⟨d, R, hcd, hR⟩ := hall j Q₀ hQ₀
  refine hs.not_hasStriationOn_union hF.subset_compl ⟨r, hR.ends_mem.1⟩
    (hasStriationOn_union_of_copied_end hs.isBerge hL hF.subset_compl
      (anticomplete_of_attachment hs hF hu huF) hP hcd (hR.of_cover fun w hw => ?_))
  obtain ⟨k, Q, hQ, hwQ⟩ := exists_antirung_mem hL hw
  obtain ⟨-, R', -, hR'⟩ := hall k Q hQ
  exact ⟨_, R', hwQ, hR'⟩

/-- If some antirung consists of attachments of `F`, then `F` has no neighbours on strips. Otherwise
`F` is a path that can be added to a strip at both ends. -/
private theorem not_attachment_on_strip [Finite V] (hs : MaximalStriationHypotheses G S T)
    (hF : IsMinimalConnectedSet G S T F) {j : Fin n} {Q₀ : List V} (hQ₀ : IsSRung Gᶜ (T j) Q₀)
    (hcov : ∀ w ∈ Q₀, ∃ f ∈ F, G.Adj w f) {i : Fin m} {u : V} (hu : u ∈ (S i).vertices) :
    ¬ ∃ f ∈ F, G.Adj u f := by
  have hL := hs.toIsStriation
  intro huF
  obtain ⟨P, hP, huP⟩ := (hL.isStrip i).exists_isSRung_mem hu
  obtain ⟨a, b, hab, ha, hb⟩ := hP.exists_ends
  have hne := (hL.isStrip i).ends_ne_of_isSRung hP hab
  obtain ⟨haP, hbP⟩ := hab.ends_mem
  -- for every antirung, `F` contains a path from the same `r` to the same `s` that copies both ends
  -- of `P`
  obtain ⟨⟨r, s⟩, hall⟩ : ∃ x : V × V, ∀ k Q, IsSRung Gᶜ (T k) Q →
      ∃ R, IsPathCopyingEnds G F a b {v | v ∈ Q} R x.1 x.2 := by
    refine exists_forall_of_pairs (N := fun Q => ∀ w ∈ Q, ∃ f ∈ F, G.Adj w f)
      hL.exists_ne_antistrip (fun j => (hL.isAntistrip j).exists_isSRung) ?_ ?_ ?_ hQ₀ hcov
    · -- antirungs of two different antistrips have `r` and `s` in common
      intro j k hjk Q Q' hQ hQ' hcov
      obtain ⟨i', hii', htw⟩ := hL.exists_twist_with_fixed_strip i hjk
      obtain ⟨P', hP'⟩ := (hL.isStrip i').exists_isSRung
      rcases hs.copiesRung_on_twist hF hii' hjk htw hP hP' hQ hQ' (Or.inr (Or.inl hcov)) with
        ⟨-, ⟨c, d, R, r, s, hcd, hR⟩ | ⟨a', b', R, r, s, hab', hR⟩⟩ | ⟨hnone, -⟩
      · -- some vertex of `Q` sees the end `d` of `P` and not `c`, so it is not an attachment
        obtain ⟨z, hz, hzP⟩ :=
          exists_private_neighbour_on_antirung (hL.parallel_or_coParallel i j) hP hcd.symm hQ
        obtain ⟨f, hf, hzf⟩ := hcov z hz
        have hcd' : c ≠ d := hcd.elim ((hL.isStrip i).ends_ne_of_isSRung hP) fun h =>
          ((hL.isStrip i).ends_ne_of_isSRung hP h).symm
        have hfr : f = r := by
          by_contra hfr
          exact hR.not_adj f hf hfr z (Or.inl hz) hzf.symm
        rw [hfr] at hzf
        exact (hcd' ((hzP c (mem_of_isPathFrom_or hcd)).mp
          ((hR.adj_iff z (Or.inl hz)).mp hzf.symm).symm)).elim
      · obtain ⟨rfl, rfl⟩ := hab.ends_unique hab'
        exact ⟨(r, s), ⟨R, hR.mono Set.subset_union_left⟩, R, hR.mono Set.subset_union_right⟩
      · obtain ⟨f, hf, huf⟩ := huF
        exact (hnone f hf u huP huf.symm).elim
    · -- a path that copies both ends of `P` sees every vertex of `Q`
      rintro j ⟨r, s⟩ Q hQ ⟨R, hR⟩ w hw
      exact hR.exists_adj hw (adj_or_adj_of_parallel_or_coParallel
        (hL.parallel_or_coParallel i j) ha hb w (hQ.mem_vertices hw))
    · -- the antirung determines `r` and `s`
      rintro j ⟨r, s⟩ ⟨r', s'⟩ Q hQ ⟨R, hR⟩ ⟨R', hR'⟩
      obtain ⟨z, hz, z', hz', hzP, hzP'⟩ := exists_rung_end_private_neighbours_on_antirung
        (hL.parallel_or_coParallel i j) hP hab hQ
      exact Prod.ext
        (hR.first_eq hR' hz ((hzP a haP).mpr rfl).symm fun h => hne ((hzP b hbP).mp h.symm).symm)
        (hR.reverse.first_eq hR'.reverse hz' ((hzP' b hbP).mpr rfl).symm
          fun h => hne ((hzP' a haP).mp h.symm))
  -- so `F` can be added to the strip of `P` at both ends, which contradicts the maximality
  obtain ⟨R, hR⟩ := hall j Q₀ hQ₀
  refine hs.not_hasStriationOn_union hF.subset_compl ⟨r, hR.ends_mem.1⟩
    (hasStriationOn_union_of_copied_ends hs.isBerge hL hF.subset_compl
      (anticomplete_of_attachment hs hF hu huF) ha hb (hR.of_cover fun w hw => ?_))
  obtain ⟨k, Q, hQ, hwQ⟩ := exists_antirung_mem hL hw
  obtain ⟨R', hR'⟩ := hall k Q hQ
  exact ⟨_, R', hwQ, hR'⟩

/-- The set `F` is the vertex set of a path that copies both ends of some rung on `Q`, and `M` is
the set of ends of this path. -/
private def CopiesSomeRung (G : SimpleGraph V) (S : Fin m → StripTriple V) (F M : Set V)
    (Q : List V) : Prop :=
  ∃ i P a b R r s, IsSRung G (S i) P ∧ IsPathFrom G P a b ∧
    IsPathCopyingEnds G F a b {v | v ∈ Q} R r s ∧ M = {r, s}

/-- Let `F` have no neighbours on strips. Let `R` be a path of odd length with ends `r` and `s` and
with vertex set `F`. If `F` copies the ends of some rung on every antirung, and the ends of the
copying path are always `r` and `s`, then `R` is a path off the strips. -/
private theorem isPathOffStrips_of_copiesSomeRung (hL : IsStriation G S T)
    (hF : F ⊆ (striationVertices S T)ᶜ)
    (hnone : ∀ i, ∀ w ∈ (S i).vertices, ∀ f ∈ F, ¬ G.Adj f w) {R : List V} {r s : V}
    (hR : IsPathFrom G R r s) (hRF : {v | v ∈ R} = F) (hodd : Odd (pathLength R))
    (hall : ∀ j Q, IsSRung Gᶜ (T j) Q → CopiesSomeRung G S F {r, s} Q) :
    IsPathOffStrips G S T R r s := by
  have hpat : ∀ j, ∀ w ∈ (T j).vertices, (G.Adj r w ∨ G.Adj s w) ∧
      (w ∈ (T j).middle → G.Adj r w ∧ G.Adj s w) ∧
      (w ∈ (T j).left ∪ (T j).right → ¬ (G.Adj r w ∧ G.Adj s w)) ∧
      ∀ f ∈ F, f ≠ r → f ≠ s → ¬ G.Adj f w := by
    intro j w hw
    obtain ⟨Q, hQ, hwQ⟩ := (hL.isAntistrip j).exists_isSRung_mem hw
    obtain ⟨i, P, a, b, R', r', s', hP, hab, hR', hM⟩ := hall j Q hQ
    obtain ⟨ha, hb⟩ := hP.ends_mem hab
    have hpar := hL.parallel_or_coParallel i j
    have hor := adj_or_adj_of_parallel_or_coParallel hpar ha hb w hw
    obtain ⟨hmid, hends⟩ := adj_pattern_of_parallel_or_coParallel hpar ha hb
    have hmid := hmid w
    have hends := hends w
    rw [← hR'.adj_iff_first w hwQ, ← hR'.adj_iff_last w hwQ] at hor hmid hends
    rcases Set.pair_eq_pair_iff.mp hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hor, hmid, hends, fun f hf hfr hfs => hR'.not_adj f hf hfr hfs w hwQ⟩
    · exact ⟨hor.symm, fun h => (hmid h).symm, fun h h' => hends h h'.symm,
        fun f hf hfr hfs => hR'.not_adj f hf hfs hfr w hwQ⟩
  exact
    { isPathFrom := hR
      odd := hodd
      notMem := fun v hv => hF (hRF.subset hv)
      not_adj_strip := fun v hv i w hw => hnone i w hw v (hRF.subset hv)
      adj_or_adj := fun j w hw => (hpat j w hw).1
      adj_middle := fun j w hw =>
        have ⟨_, hmid, _⟩ := hpat j w (Or.inr hw)
        hmid hw
      not_adj_both := fun j w hw =>
        have ⟨_, _, hends, _⟩ := hpat j w (Or.inl hw)
        hends hw
      not_adj_interior := fun v hv j w hw => by
        obtain ⟨hvR, hvr, hvs⟩ := hR.mem_interior_iff.mp hv
        obtain ⟨-, -, -, hint⟩ := hpat j w hw
        exact hint v (hRF.subset hvR) hvr hvs }

/-- No antirung consists of attachments of `F`. Otherwise `F` is a path that gives a new strip. -/
private theorem not_antirung_attachments [Finite V] (hs : MaximalStriationHypotheses G S T)
    (hF : IsMinimalConnectedSet G S T F) {j : Fin n} {Q₀ : List V} (hQ₀ : IsSRung Gᶜ (T j) Q₀) :
    ¬ ∀ w ∈ Q₀, ∃ f ∈ F, G.Adj w f := by
  have hL := hs.toIsStriation
  intro hcov
  have hnone : ∀ i, ∀ v ∈ (S i).vertices, ¬ ∃ f ∈ F, G.Adj v f := fun i v hv =>
    not_attachment_on_strip hs hF hQ₀ hcov hv
  obtain ⟨M, hall⟩ : ∃ M, ∀ k Q, IsSRung Gᶜ (T k) Q → CopiesSomeRung G S F M Q := by
    refine exists_forall_of_pairs (N := fun Q => ∀ w ∈ Q, ∃ f ∈ F, G.Adj w f)
      hL.exists_ne_antistrip (fun j => (hL.isAntistrip j).exists_isSRung) ?_ ?_ ?_ hQ₀ hcov
    · intro j k hjk Q Q' hQ hQ' hcov
      obtain ⟨i, i', hii', htw⟩ := hL.exists_isTwist_of_antistrips hjk
      obtain ⟨P, hP⟩ := (hL.isStrip i).exists_isSRung
      obtain ⟨P', hP'⟩ := (hL.isStrip i').exists_isSRung
      have key : ∀ {l p p'}, IsSRung G (S l) p →
          CopiesRung G F p p' ({v | v ∈ Q} ∪ {v | v ∈ Q'}) →
          ∃ M, CopiesSomeRung G S F M Q ∧ CopiesSomeRung G S F M Q' := by
        rintro l p p' hp ⟨-, ⟨c, d, R, r, s, -, hR⟩ | ⟨a, b, R, r, s, hab, hR⟩⟩
        · obtain ⟨v, hv, -, hsv⟩ := hR.exists_adj
          exact (hnone l v (hp.mem_vertices hv) ⟨s, hR.ends_mem.2, hsv.symm⟩).elim
        · exact ⟨{r, s},
            ⟨l, p, a, b, R, r, s, hp, hab, hR.mono Set.subset_union_left, rfl⟩,
            l, p, a, b, R, r, s, hp, hab, hR.mono Set.subset_union_right, rfl⟩
      exact (hs.copiesRung_on_twist hF hii' hjk htw hP hP' hQ hQ'
        (Or.inr (Or.inl hcov))).elim (key hP) (key hP')
    · rintro j M Q hQ ⟨i, P, a, b, R, r, s, hP, hab, hR, -⟩ w hw
      obtain ⟨ha, hb⟩ := hP.ends_mem hab
      exact hR.exists_adj hw (adj_or_adj_of_parallel_or_coParallel
        (hL.parallel_or_coParallel i j) ha hb w (hQ.mem_vertices hw))
    · -- the ends of the path are the vertices of `F` with a neighbour on the antirung
      have key : ∀ {j M Q}, IsSRung Gᶜ (T j) Q → CopiesSomeRung G S F M Q →
          M = {f ∈ F | ∃ w ∈ Q, G.Adj f w} := by
        rintro j M Q hQ ⟨i, P, a, b, R, r, s, hP, hab, hR, rfl⟩
        obtain ⟨z, hz, z', hz', hzP, hzP'⟩ := exists_rung_end_private_neighbours_on_antirung
          (hL.parallel_or_coParallel i j) hP hab hQ
        obtain ⟨haP, hbP⟩ := hab.ends_mem
        exact hR.ends_eq ⟨z, hz, ((hzP a haP).mpr rfl).symm⟩ ⟨z', hz', ((hzP' b hbP).mpr rfl).symm⟩
      exact fun j M M' Q hQ h h' => (key hQ h).trans (key hQ h').symm
  obtain ⟨-, -, a, b, R, r, s, -, -, hR, rfl⟩ := hall j Q₀ hQ₀
  refine hs.not_hasStriationOn_union hF.subset_compl ⟨r, hR.ends_mem.1⟩ ?_
  rw [← hR.vertices_eq]
  exact (isPathOffStrips_of_copiesSomeRung hL hF.subset_compl
    (fun i w hw f hf h => hnone i w hw ⟨f, hf, h.symm⟩) hR.isPathFrom hR.vertices_eq hR.odd
    hall).hasStriationOn_union hs.isBerge hL

/-! ### Local attachments -/

/-- Let `(S, T)` be a striation satisfying `MaximalStriationHypotheses`, and let `F` be a connected
set off it. If no vertex of `F` that sees a whole antirung has neighbours on two strips, then the
attachments of `F` are local. -/
theorem MaximalStriationHypotheses.localForStriation_of_connected [Finite V]
    (hs : MaximalStriationHypotheses G S T) (hFsub : F ⊆ (striationVertices S T)ᶜ)
    (hFconn : ConnectedSet G F) (hsep : ∀ f ∈ F, ∀ j Q, IsSRung Gᶜ (T j) Q → (∀ w ∈ Q, G.Adj f w) →
      ∀ i i', (∃ v ∈ (S i).vertices, G.Adj f v) → (∃ v ∈ (S i').vertices, G.Adj f v) → i = i') :
    LocalForStriation G S T (attachments G F (striationVertices S T)) := by
  by_contra hnl
  obtain ⟨F₀, hF₀F, ⟨-, hconn, hnl₀⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun F' : Set V => F' ⊆ F ∧ ConnectedSet G F' ∧
      ¬ LocalForStriation G S T (attachments G F' (striationVertices S T))) F
    ⟨Set.Subset.rfl, hFconn, hnl⟩
  have hF₀ : IsMinimalConnectedSet G S T F₀ :=
    ⟨hF₀F.trans hFsub, hconn, fun f hf => hsep f (hF₀F hf), fun F' hF' hconn' hnl' =>
      hF'.antisymm (hmin ⟨hF'.trans hF₀F, hconn', hnl'⟩ hF')⟩
  have hanti : ∀ j Q, IsSRung Gᶜ (T j) Q → ¬ ∀ w ∈ Q, ∃ f ∈ F₀, G.Adj w f := fun j Q hQ =>
    not_antirung_attachments hs hF₀ hQ
  refine hnl₀ ⟨?_, fun j Q hQ => ?_, ?_⟩
  · rintro i i' ⟨u, hu, hui⟩ ⟨u', hu', hui'⟩
    exact eq_of_attachments_meet_strips hs hF₀ hui hu.2 hui' hu'.2
  · by_contra! hall
    exact hanti j Q hQ fun w hw => (hall w hw).2
  · rintro u ⟨hu, hui⟩ w ⟨hw, hwj⟩
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hui
    obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hwj
    exact adj_of_attachments hs hF₀ hanti hui hu.2 hwj hw.2

end PaperLib.PerfectGraph
