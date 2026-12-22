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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedAppearanceData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacementPathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungLength
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CliqueSwapPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacementPathInputs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungBoundary
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Tactic.TypeStar

/-!
# Replacing a rung of another branch

This file carries out a rung replacement on a branch other than the distinguished one. The
distinguished branch keeps its rung, at most one of its end cliques changes, and the new appearance
contains the first vertex of the link path.

## Main results

* `other_branch_rung_replacement_outcome`: the new appearance after replacing another rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- **A branch is determined, as an unordered pair of ends, by its edge set.**

An end of a branch is a branch-vertex, while no internal vertex of a branch is one.  So an end
of one branch that lies on another branch with the same edges must be an end of that one too. -/
private theorem sym2_ends_eq_of_trackEdges_eq {W : Type*} {H : SimpleGraph W}
    {q q' : List W} {d₁ d₂ d₁' d₂' : W}
    (hq : IsBranch H q) (hqe : IsTrackFrom H q d₁ d₂) (hq2 : 2 ≤ q.length)
    (hqe' : IsTrackFrom H q' d₁' d₂') (hq2' : 2 ≤ q'.length)
    (hd₁' : d₁' ∈ branchVertices H) (hd₂' : d₂' ∈ branchVertices H)
    (heq : trackEdges q = trackEdges q') :
    s(d₁, d₂) = s(d₁', d₂') := by
  have hq0 : q[0]'(by omega) = d₁ :=
    track_head hqe (by omega)
  have hqL : q[q.length - 1]'(by omega) = d₂ :=
    track_getLast hqe (by omega)
  have hq'0 : q'[0]'(by omega) = d₁' :=
    track_head hqe' (by omega)
  have hq'L : q'[q'.length - 1]'(by omega) = d₂' :=
    track_getLast hqe' (by omega)
  have hmem : ∀ d : W, (d = d₁' ∨ d = d₂') → d ∈ q := by
    intro d hd
    have hedge : ∃ e ∈ trackEdges q', d ∈ e := by
      rcases hd with rfl | rfl
      · exact ⟨s(q'[0]'(by omega), q'[0 + 1]'(by omega)), ⟨0, by omega, rfl⟩,
          by rw [hq'0]; exact Sym2.mem_mk_left _ _⟩
      · refine ⟨s(q'[q'.length - 2]'(by omega), q'[q'.length - 2 + 1]'(by omega)),
          ⟨q'.length - 2, by omega, rfl⟩, ?_⟩
        have hidx : q'[q'.length - 2 + 1]'(by omega) = q'[q'.length - 1]'(by omega) :=
          getElem_eq_of_index_eq q' (by omega)
            (by omega) (by omega)
        rw [hidx, hq'L]
        exact Sym2.mem_mk_right _ _
    obtain ⟨e, he, hde⟩ := hedge
    rw [← heq] at he
    obtain ⟨i, hi, rfl⟩ := he
    rcases Sym2.mem_iff.mp hde with rfl | rfl
    · exact List.getElem_mem _
    · exact List.getElem_mem _
  have hends : ∀ d : W, (d = d₁' ∨ d = d₂') → d ∈ branchVertices H → d = d₁ ∨ d = d₂ := by
    intro d hd hdb
    have hnot : d ∉ interior q := fun hc => hq.2.1 d hc hdb
    rcases mem_ends_of_notMem_interior
      (hmem d hd) hnot (by omega) with h | h
    · exact Or.inl (by rw [h, hq0])
    · exact Or.inr (by rw [h, hqL])
  have hne' : d₁' ≠ d₂' := by
    intro hcon
    rw [← hq'0, ← hq'L] at hcon
    have := (List.Nodup.getElem_inj_iff hqe'.nodup).mp hcon
    omega
  rcases hends d₁' (Or.inl rfl) hd₁' with h₁ | h₁ <;>
    rcases hends d₂' (Or.inr rfl) hd₂' with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hne'
  · rw [h₁, h₂]
  · rw [h₁, h₂]; exact Sym2.eq_swap
  · exact absurd (h₁.trans h₂.symm) hne'

/-- Package the four attachment cases into a single replacement path `R'` from `p₁` to `s₂` with
matching parity and boundary attachments. -/
private theorem replacement_path_of_cases {V U : Type*} [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {m : ℕ} {H : SimpleGraph (Fin m)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    (happ : IsAppearance G J H K)
    {q : List (Fin m)} {b₁ b₂ : Fin m}
    (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂) (hqlen2 : 2 ≤ q.length)
    {R Q : List V} {r₁ r₂ : V} (hQdef : Q = trackRung φ q hq.1)
    (hQset : {x : V | x ∈ Q} = {x : V | x ∈ R}) (hQlen : pathLength Q = pathLength R)
    (hQfrom : IsPathFrom G Q r₁ r₂) (hQK : ∀ x ∈ Q, x ∈ K)
    (hr₁Q : vertexStar G H K φ b₁ ∩ {x : V | x ∈ Q} = {r₁})
    (hr₂Q : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Q} = {r₂})
    (hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q →
      (G.Adj x y ↔ (x = r₁ ∧ y ∈ vertexStar G H K φ b₁) ∨ (x = r₂ ∧ y ∈ vertexStar G H K φ b₂)))
    {P : List V} {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (hcases :
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂}) ∨
          (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
        (Even (pathLength P) ↔ Even (pathLength R))) ∨
      (p₁ = p₂ ∧
        (∀ x ∈ (vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
        (∀ y ∈ K, G.Adj p₁ y →
          y ∈ vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂ ∪ {z : V | z ∈ R}) ∧
        Even (pathLength R)) ∨
      (r₁ = r₂ ∧ (∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})) ∧
        Even (pathLength P))) :
    ∃ (R' : List V) (s₂ : V), IsPathFrom G R' p₁ s₂ ∧
      (∀ x ∈ R', x ∈ K → x ∈ Q) ∧
      (∀ x ∈ R', ∀ y ∈ K, y ∉ Q →
        (G.Adj x y ↔ (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = s₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂}))) ∧
      (Even (pathLength R') ↔ Even (pathLength Q)) ∧
      p₁ ∈ R' ∧ (s₂ ∉ K ∨ s₂ = r₂) := by
  have hp₁P : p₁ ∈ P := (isPathFrom_ends_mem hP).1
  have hp₂P : p₂ ∈ P := (isPathFrom_ends_mem hP).2
  have hp₁K : p₁ ∉ K := hPK p₁ hp₁P
  have hp₂K : p₂ ∉ K := hPK p₂ hp₂P
  rcases hcases with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ |
    ⟨hc1, hc2, hc3, hc4, hc5⟩
  · obtain ⟨R', h1, h2, h3, -, h5⟩ :=
      rung_splice_replacement_path
          (G := G) K (vertexStar G H K φ b₁) (vertexStar G H K φ b₂) Q r₁ r₂
        hQfrom hQK hr₁Q hbdry P p₁ p₂ hP hPK hc1
        (by
          obtain ⟨x, hx, hadj⟩ := hc2
          exact ⟨x, ⟨by rw [hQset]; exact hx.1, hx.2⟩, hadj⟩)
        (fun x hx y hy hyr hadj => by
          rcases hc3 x hx y hy hyr hadj with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by rw [hQset]; exact h.2.1, h.2.2⟩)
    refine ⟨R', r₂, h1, h2, h5, ?_, h3, Or.inr rfl⟩
    subst hQdef
    exact parity_from_return_track G hG hJ K φ happ q b₁ b₂ hb₁ hb₂ hq hqf hqlen2 r₁ r₂ hr₁Q hr₂Q
      R' p₁ r₂ h1
      (fun hcon => hp₁K (hcon ▸ hQK r₂ (List.mem_of_mem_getLast? hQfrom.getLast?_eq))) h2 h5
  · obtain ⟨hd, hb⟩ := replacement_path_of_end_attachments (G := G) K (vertexStar G H K φ b₁)
      (vertexStar G H K φ b₂) Q r₁ r₂ hQfrom P p₁ p₂ hPK hc1 hc2 hc3
    exact ⟨P, p₂, hP, hd, hb, by rw [hQlen]; exact hc4, hp₁P, Or.inl hp₂K⟩
  · have hP' : IsPathFrom G P p₁ p₁ := by rwa [← hc1] at hP
    obtain ⟨hPeq, hd, hb⟩ := replacement_path_of_single_vertex (G := G) K (vertexStar G H K φ b₁)
      (vertexStar G H K φ b₂) Q r₁ r₂ hQfrom P p₁ hP' hPK hc2
      (fun y hy hadj => by have h := hc3 y hy hadj; rwa [← hQset] at h)
    have hQeven : Even (pathLength Q) := by rw [hQlen]; exact hc4
    have hPeven : Even (pathLength P) := by rw [hPeq]; exact ⟨0, rfl⟩
    exact ⟨P, p₁, hP', hd, hb, iff_of_true hPeven hQeven, hp₁P, Or.inl hp₁K⟩
  · obtain ⟨hQeven, hd, hb⟩ := replacement_path_of_single_vertex_rung (G := G) K
      (vertexStar G H K φ b₁) (vertexStar G H K φ b₂) Q r₁ r₂ hQfrom hc1 P p₁ p₂ hPK hc2 hc3 hc4
    exact ⟨P, p₂, hP, hd, hb, iff_of_true hc5 hQeven, hp₁P, Or.inl hp₂K⟩

/-- Each non-interior branch-vertex clique in the replaced appearance intersects `K` inside the old
clique at that branch-vertex. -/
private theorem new_nset_inter_K_subset {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {m : ℕ} {H : SimpleGraph (Fin m)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {q : List (Fin m)} {b₁ b₂ : Fin m} {r₁ r₂ p₁ s₂ : V} {Q R' : List V}
    {m' : ℕ} {H' : SimpleGraph (Fin m')} {K' : Set V} {φ' : H'.lineGraph ≃g G.induce K'}
    {ι : Fin m → Fin m'} {q' : List (Fin m')}
    (res : IsRungReplacement G J H K φ q b₁ b₂ Q R' r₁ r₂ p₁ s₂ H' K' φ' ι q')
    (hp₁K : p₁ ∉ K) (hs₂ : s₂ ∉ K ∨ s₂ = r₂) (hr₂ : r₂ ∈ vertexStar G H K φ b₂)
    {c : Fin m} (hcint : c ∉ interior q) :
    vertexStar G H' K' φ' (ι c) ∩ K ⊆ vertexStar G H K φ c := by
  intro x hx
  by_cases h1 : c = b₁
  · subst h1
    rw [res.vertexStar_left] at hx
    rcases hx.1 with h | h
    · exact h.1
    · exact absurd hx.2 (h ▸ hp₁K)
  · by_cases h2 : c = b₂
    · subst h2
      rw [res.vertexStar_right] at hx
      rcases hx.1 with h | h
      · exact h.1
      · rcases hs₂ with hout | heq
        · exact absurd hx.2 (h ▸ hout)
        · rw [Set.mem_singleton_iff.mp h, heq]; exact hr₂
    · rw [res.vertexStar_other c hcint h1 h2] at hx; exact hx.1

/-- Replacing the rung of another branch `q` changes at most one end clique of the distinguished
branch `B`, and when it does so the swap is a single-clique replacement. -/
private theorem oneCliqueReplacement_of_rungReplacement {V U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {m : ℕ} {H : SimpleGraph (Fin m)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    (happ : IsAppearance G J H K)
    {B : List (Fin m)} {c₁ c₂ : Fin m} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B) (hcne : c₁ ≠ c₂)
    {q : List (Fin m)} {b₁ b₂ : Fin m} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hendsne : s(b₁, b₂) ≠ s(c₁, c₂)) (hdiff : trackEdges q ≠ trackEdges B)
    (hc₁int : c₁ ∉ interior q) (hc₂int : c₂ ∉ interior q)
    {Q R' : List V} {r₁ r₂ p₁ s₂ : V}
    (hQlist : IsPathList G Q) (hQrung : {x : V | x ∈ Q} = rungSet G H K φ q)
    (hr₁Q : vertexStar G H K φ b₁ ∩ {x : V | x ∈ Q} = {r₁})
    (hr₂Q : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Q} = {r₂})
    (hr₂ : r₂ ∈ vertexStar G H K φ b₂)
    (hR'from : IsPathFrom G R' p₁ s₂) (hR'disj : ∀ x ∈ R', x ∈ K → x ∈ Q)
    (hR'bdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Q →
      (G.Adj x y ↔ (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = s₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength Q))
    (hp₁K : p₁ ∉ K) (hs₂ : s₂ ∉ K ∨ s₂ = r₂)
    {m' : ℕ} {H' : SimpleGraph (Fin m')} {K' : Set V} {φ' : H'.lineGraph ≃g G.induce K'}
    {ι : Fin m → Fin m'} {q' : List (Fin m')}
    (res : IsRungReplacement G J H K φ q b₁ b₂ Q R' r₁ r₂ p₁ s₂ H' K' φ' ι q') :
    OneCliqueReplacement G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂)
      (vertexStar G H' K' φ' (ι c₁)) (vertexStar G H' K' φ' (ι c₂)) := by
  have hnb : ¬ (c₁ = b₁ ∧ c₂ = b₂) := fun h => hendsne (by rw [h.1, h.2])
  have hnb' : ¬ (c₁ = b₂ ∧ c₂ = b₁) := fun h => hendsne (by rw [h.1, h.2]; exact Sym2.eq_swap)
  have hbranchR : IsBranch H B.reverse := IsBranch.reverse hbranch
  have hfromR : IsTrackFrom H B.reverse c₂ c₁ := isTrackFrom_reverse hfrom
  have hlenR : pathLength B.reverse = pathLength B := by
    simp only [pathLength, List.length_reverse]
  have hdiffR : trackEdges q ≠ trackEdges B.reverse := by rw [trackEdges_reverse]; exact hdiff
  have hdiff_self : (vertexStar G H K φ b₂ \ {r₂}) ∪ {r₂} = vertexStar G H K φ b₂ :=
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hr₂)
  by_cases h11 : c₁ = b₁
  · have h21 : c₂ ≠ b₁ := fun hc => hcne (h11.trans hc.symm)
    have h22 : c₂ ≠ b₂ := fun hc => hnb ⟨h11, hc⟩
    refine Or.inr (Or.inl ⟨res.vertexStar_other c₂ hc₂int h21 h22, ?_⟩)
    rw [h11, res.vertexStar_left]
    exact shared_end_single_clique_swap G J hJ H K φ happ B b₁ c₂ hbranch (h11 ▸ hfrom)
      hodd hlen q b₁ b₂ hq hqf hdiff Q hQlist hQrung r₁ r₂ p₁ s₂ hr₁Q hr₂Q R' hR'from hR'disj
      hR'bdry hpar r₁ p₁ hp₁K (Or.inl ⟨rfl, rfl, rfl⟩)
  · by_cases h12 : c₁ = b₂
    · have h21 : c₂ ≠ b₂ := fun hc => hcne (h12.trans hc.symm)
      have h22 : c₂ ≠ b₁ := fun hc => hnb' ⟨h12, hc⟩
      rcases hs₂ with hout | heq
      · refine Or.inr (Or.inl ⟨res.vertexStar_other c₂ hc₂int h22 h21, ?_⟩)
        rw [h12, res.vertexStar_right]
        exact shared_end_single_clique_swap G J hJ H K φ happ B b₂ c₂ hbranch (h12 ▸ hfrom)
          hodd hlen q b₁ b₂ hq hqf hdiff Q hQlist hQrung r₁ r₂ p₁ s₂ hr₁Q hr₂Q R' hR'from hR'disj
          hR'bdry hpar r₂ s₂ hout (Or.inr ⟨rfl, rfl, rfl⟩)
      · refine Or.inl ⟨?_, res.vertexStar_other c₂ hc₂int h22 h21⟩
        rw [h12, res.vertexStar_right, heq, hdiff_self]
    · by_cases h21 : c₂ = b₁
      · refine Or.inr (Or.inr ⟨res.vertexStar_other c₁ hc₁int h11 h12, ?_⟩)
        rw [h21, res.vertexStar_left]
        exact shared_end_single_clique_swap G J hJ H K φ happ B.reverse b₁ c₁ hbranchR
          (h21 ▸ hfromR) (by rw [hlenR]; exact hodd) (by rw [hlenR]; exact hlen) q b₁ b₂ hq hqf
          hdiffR Q hQlist hQrung r₁ r₂ p₁ s₂ hr₁Q hr₂Q R' hR'from hR'disj hR'bdry hpar
          r₁ p₁ hp₁K (Or.inl ⟨rfl, rfl, rfl⟩)
      · by_cases h22 : c₂ = b₂
        · rcases hs₂ with hout | heq
          · refine Or.inr (Or.inr ⟨res.vertexStar_other c₁ hc₁int h11 h12, ?_⟩)
            rw [h22, res.vertexStar_right]
            exact shared_end_single_clique_swap G J hJ H K φ happ B.reverse b₂ c₁ hbranchR
              (h22 ▸ hfromR) (by rw [hlenR]; exact hodd) (by rw [hlenR]; exact hlen) q b₁ b₂ hq hqf
              hdiffR Q hQlist hQrung r₁ r₂ p₁ s₂ hr₁Q hr₂Q R' hR'from hR'disj hR'bdry hpar
              r₂ s₂ hout (Or.inr ⟨rfl, rfl, rfl⟩)
          · refine Or.inl ⟨res.vertexStar_other c₁ hc₁int h11 h12, ?_⟩
            rw [h22, res.vertexStar_right, heq, hdiff_self]
        · exact Or.inl ⟨res.vertexStar_other c₁ hc₁int h11 h12,
            res.vertexStar_other c₂ hc₂int h21 h22⟩

/-- Replacing the rung of a branch other than the distinguished one gives a new appearance in which
the distinguished branch keeps its rung, at most one of its end cliques changes, and the first
vertex `p₁` of the link path lies in the new appearance. -/
theorem other_branch_rung_replacement_outcome {V U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List (Fin m)) (c₁ c₂ : Fin m) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (q : List (Fin m)) (b₁ b₂ : Fin m)
    (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hendsne : s(b₁, b₂) ≠ s(c₁, c₂))
    (R : List V) (hR : IsPathList G R) (hRs : {x : V | x ∈ R} = rungSet G H K φ q)
    (r₁ r₂ : V)
    (hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (hcases :
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂}) ∨
          (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
        (Even (pathLength P) ↔ Even (pathLength R))) ∨
      (p₁ = p₂ ∧
        (∀ x ∈ (vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
        (∀ y ∈ K, G.Adj p₁ y →
          y ∈ vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂ ∪ {z : V | z ∈ R}) ∧
        Even (pathLength R)) ∨
      (r₁ = r₂ ∧ (∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})) ∧
        Even (pathLength P))) :
    ∃ a : BranchAppearance G J,
      (a.leftClique ∪ a.rightClique) ∩ K ⊆ vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂ ∧
      OneCliqueReplacement G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) a.leftClique
          a.rightClique ∧
      a.rung = rungSet G H K φ B ∧ rungSet G H K φ B ⊆ a.K ∧ p₁ ∈ a.K := by
  classical
  have hp₁K : p₁ ∉ K := hPK p₁ (isPathFrom_ends_mem hP).1
  have hr₁mem : r₁ ∈ vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} := by rw [hr₁]; rfl
  have hr₂mem : r₂ ∈ vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} := by rw [hr₂]; rfl
  have hqlen2 : 2 ≤ q.length := by
    obtain ⟨e, -, ⟨i, hi, -⟩, -⟩ := hRs ▸ hr₁mem.2
    omega
  have hBlen2 : 2 ≤ B.length := by simp only [pathLength] at hlen; omega
  obtain ⟨hcne, hc₁b, hc₂b, -⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂
      hbranch hfrom (by omega)
  have hdiff : trackEdges q ≠ trackEdges B := fun hc =>
    hendsne (sym2_ends_eq_of_trackEdges_eq hq hqf hqlen2 hfrom hBlen2 hc₁b hc₂b hc)
  set Q : List V := trackRung φ q hq.1 with hQdef
  have hQset : {x : V | x ∈ Q} = {x : V | x ∈ R} := by
    rw [hRs]; ext x; exact mem_trackRung_iff φ hq.1
  have hQrung : {x : V | x ∈ Q} = rungSet G H K φ q := by rw [hQset, hRs]
  have hQK : ∀ x ∈ Q, x ∈ K := trackRung_subset_K φ q hq.1
  have hr₁Q : vertexStar G H K φ b₁ ∩ {x : V | x ∈ Q} = {r₁} := by rw [hQset]; exact hr₁
  have hr₂Q : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Q} = {r₂} := by rw [hQset]; exact hr₂
  have hfirst : firstRungVertex φ q hq.1 hqlen2 = r₁ := by
    have hmem : firstRungVertex φ q hq.1 hqlen2 ∈ vertexStar G H K φ b₁ ∩ {x : V | x ∈ Q} :=
      ⟨⟨firstTrackEdge q hqlen2, firstTrackEdge_mem hq.1 hqlen2,
        ⟨firstTrackEdge_mem hq.1 hqlen2, firstTrackEdge_contains hqf hqlen2⟩, rfl⟩,
        firstRungVertex_mem φ hq.1 hqlen2⟩
    rwa [hr₁Q] at hmem
  have hlast : lastRungVertex φ q hq.1 hqlen2 = r₂ := by
    have hmem : lastRungVertex φ q hq.1 hqlen2 ∈ vertexStar G H K φ b₂ ∩ {x : V | x ∈ Q} :=
      ⟨⟨lastTrackEdge q hqlen2, lastTrackEdge_mem hq.1 hqlen2,
        ⟨lastTrackEdge_mem hq.1 hqlen2, lastTrackEdge_contains hqf hqlen2⟩, rfl⟩,
        lastRungVertex_mem φ hq.1 hqlen2⟩
    rwa [hr₂Q] at hmem
  have hQfrom : IsPathFrom G Q r₁ r₂ := by
    have h := trackRung_isPathFrom_ends φ hqf hqlen2
    rwa [hfirst, hlast] at h
  have hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q →
      (G.Adj x y ↔ (x = r₁ ∧ y ∈ vertexStar G H K φ b₁) ∨ (x = r₂ ∧ y ∈ vertexStar G H K φ
          b₂)) := by
    intro x hx y hyK hyQ
    have h := rung_boundary φ hq hqf hqlen2 (x := x) (y := y) hx hyK hyQ
    rwa [hfirst, hlast] at h
  have hQlen : pathLength Q = pathLength R := by
    have h := rung_length_eq_pathLength φ q hq.1 (by simp only [pathLength]; omega) R hR hRs
    have h2 : Q.length = pathLength q := by rw [hQdef, trackRung_length]
    simp only [pathLength]
    omega
  obtain ⟨R', s₂, hR'from, hR'disj, hR'bdry, hpar, hp₁R', hs₂⟩ :=
    replacement_path_of_cases hG hJ happ hb₁ hb₂ hq hqf hqlen2 hQdef hQset hQlen hQfrom hQK
      hr₁Q hr₂Q hbdry hP hPK hcases
  obtain ⟨m', H', K', φ', ι, q', res⟩ :=
    exists_isRungReplacement G J hJ H K φ happ q b₁ b₂ hb₁ hb₂ hq hqf
    Q hQfrom.isPathList hQrung r₁ r₂ hr₁Q hr₂Q R' p₁ s₂ hR'from hR'disj hR'bdry hpar
  obtain ⟨hBb, hBf, hBr⟩ := res.map_other_branch B c₁ c₂ hbranch hfrom (fun hc => hdiff hc.symm)
  have hlenmap : pathLength (B.map ι) = pathLength B := by
    simp only [pathLength, List.length_map]
  have hc₁int : c₁ ∉ interior q := fun hc => hq.2.1 c₁ hc hc₁b
  have hc₂int : c₂ ∉ interior q := fun hc => hq.2.1 c₂ hc hc₂b
  refine ⟨{ m := m', H := H', K := K', φ := φ', isAppearance := res.isAppearance,
            B := B.map ι, c₁ := ι c₁, c₂ := ι c₂, isBranch := hBb, isTrackFrom := hBf,
            odd_pathLength := by rw [hlenmap]; exact hodd,
            three_le_pathLength := by rw [hlenmap]; exact hlen },
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx | hx, hxK⟩
    · exact Or.inl (new_nset_inter_K_subset res hp₁K hs₂ hr₂mem.1 hc₁int ⟨hx, hxK⟩)
    · exact Or.inr (new_nset_inter_K_subset res hp₁K hs₂ hr₂mem.1 hc₂int ⟨hx, hxK⟩)
  · exact oneCliqueReplacement_of_rungReplacement hJ happ hbranch hfrom hodd hlen hcne hq hqf
      hendsne hdiff hc₁int hc₂int hQfrom.isPathList hQrung hr₁Q hr₂Q hr₂mem.1 hR'from hR'disj
      hR'bdry hpar hp₁K hs₂ res
  · exact hBr
  · rw [← hBr]
    rintro x ⟨e, he, -, rfl⟩
    exact (φ' ⟨e, he⟩).property
  · dsimp only
    rw [res.K'_eq]
    exact Or.inr hp₁R'

end PaperLib.PerfectGraph
