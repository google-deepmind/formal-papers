/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SharedEndPrismPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchInterior
import Mathlib.Tactic.TypeStar

/-!
# Replacing a branch that shares an end with the distinguished branch

This file treats a rung replacement on a branch that shares the end `c₁` with the distinguished
branch. The clique at `c₁` loses one vertex and gains one, while the other clique and the
distinguished rung do not change. It produces the two prisms related by rung replacement that
transfer dominance.

## Main results

* `shared_end_swap_normalized`: the clique swap at a shared end, with the replaced branch read away
  from `c₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- **The clique at an end of a branch meets that branch's rung in exactly one vertex**, namely
the vertex representing the branch's end edge at that vertex. -/
private theorem nset_inter_trackRung {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {q : List W} {a b : W} (hq : IsTrackFrom H q a b)
    (h2 : 2 ≤ q.length) :
    vertexStar G H K φ a ∩ {x : V | x ∈ trackRung φ q hq.isTrackList} =
      {firstRungVertex φ q hq.isTrackList h2} := by
  ext w
  constructor
  · rintro ⟨⟨g, hg, hga, hwg⟩, hwQ⟩
    obtain ⟨e, he, heq, hwe⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hwQ
    have hef : e = g := phi_inj φ he hg (hwe ▸ hwg)
    have hae : a ∈ e := hef ▸ hga.2
    have hfst := edge_eq_firstTrackEdge hq h2 heq hae
    rw [hwe]
    simp only [firstRungVertex]
    exact congrArg (fun y : H.edgeSet => (φ y : V)) (Subtype.ext hfst)
  · intro hw
    have hw' : w = firstRungVertex φ q hq.isTrackList h2 := hw
    subst hw'
    exact ⟨⟨firstTrackEdge q h2, firstTrackEdge_mem hq.isTrackList h2,
        ⟨firstTrackEdge_mem hq.isTrackList h2, firstTrackEdge_contains hq h2⟩, rfl⟩,
      firstRungVertex_mem φ hq.isTrackList h2⟩

/-- **The matched prisms of the shared-end case.** -/
private theorem shared_end_prism_pair {V U W : Type*} [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (t : List W) (b₂ : W) (ht : IsBranch H t) (htf : IsTrackFrom H t c₁ b₂)
    (hne : trackEdges t ≠ trackEdges B)
    (Rt : List V) (hRt : IsPathList G Rt) (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t)
    (r r₂ : V)
    (hr : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Rt} = {r})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂})
    (R' : List V) (p s₂ : V) (hR' : IsPathFrom G R' p s₂) (hpK : p ∉ K)
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt →
      (G.Adj x y ↔ (x = p ∧ y ∈ vertexStar G H K φ c₁ \ {r}) ∨
        (x = s₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength Rt))
    (hB2 : 2 ≤ B.length)
    (x z : V) (hx : x ∈ vertexStar G H K φ c₁ \ {r}) (hz : z ∈ vertexStar G H K φ c₁ \ {r}) (hxz :
        x ≠ z)
    (hanchor : x = firstRungVertex φ B hfrom.isTrackList hB2 ∨ z = firstRungVertex φ B
        hfrom.isTrackList hB2) :
    ∃ (bb : Fin 3 → V) (P₁ P₂ P₃ P₁' : List V),
      bb 0 ∈ vertexStar G H K φ c₂ ∧ bb 1 ∈ vertexStar G H K φ c₂ ∧ bb 2 ∈ vertexStar G H K φ c₂ ∧
      bb 0 ≠ bb 1 ∧ bb 0 ≠ bb 2 ∧ bb 1 ≠ bb 2 ∧
      FormPrism G ![r, x, z] bb P₁ P₂ P₃ ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧
      2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧
      Even (pathLength P₁') ∧ 2 ≤ pathLength P₁' ∧
      IsPathFrom G P₁ r (bb 0) ∧ IsPathFrom G P₁' p (bb 0) ∧
      FormPrism G ![p, x, z] bb P₁' P₂ P₃ := by
  classical
  rcases hanchor with hax | haz
  · -- the distinguished rung end is the second triangle vertex: run the core lemma with the
    -- two non-`r` vertices exchanged, then exchange the second and third paths back
    obtain ⟨bb, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hn01, hn02, hn12, hpr1,
      he1, he2, he3, hl1, hl2, hl3, he1', hl1', hpath1, hpath1', hpr2⟩ :=
      shared_end_prism_pair_core
        G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen t b₂ ht htf hne
        Rt hRt hRtset r r₂ hr hr₂ R' p s₂ hR' hpK hdisj hbdry hpar hB2
        z x hz hx (Ne.symm hxz) hax
    exact ⟨![bb 0, bb 2, bb 1], P₁, P₃, P₂, P₁', by simpa using hb0, by simpa using hb2,
      by simpa using hb1, by simpa using hn02, by simpa using hn01,
      by simpa using (Ne.symm hn12),
      by simpa using
        formPrism_swap_second_third
            hpr1,
      he1, he3, he2, hl1, hl3, hl2, he1', hl1', by simpa using hpath1,
      by simpa using hpath1',
      by simpa using
        formPrism_swap_second_third
            hpr2⟩
  · exact shared_end_prism_pair_core
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen t b₂ ht htf hne
      Rt hRt hRtset r r₂ hr hr₂ R' p s₂ hR' hpK hdisj hbdry hpar hB2
      x z hx hz hxz haz

/-- **The shared-end clique swap, with the replaced branch oriented away from `c₁`.** -/
theorem shared_end_swap_normalized {V U W : Type*} [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (t : List W) (b₂ : W) (ht : IsBranch H t) (htf : IsTrackFrom H t c₁ b₂)
    (hne : trackEdges t ≠ trackEdges B)
    (Rt : List V) (hRt : IsPathList G Rt) (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t)
    (r r₂ : V)
    (hr : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Rt} = {r})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂})
    (R' : List V) (p s₂ : V) (hR' : IsPathFrom G R' p s₂) (hpK : p ∉ K)
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt →
      (G.Adj x y ↔ (x = p ∧ y ∈ vertexStar G H K φ c₁ \ {r}) ∨
        (x = s₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength Rt)) :
    SingleCliqueSwap G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂)
      ((vertexStar G H K φ c₁ \ {r}) ∪ {p}) := by
  classical
  have hB2 : 2 ≤ B.length := by simp only [pathLength] at hlen; omega
  set ρ₁ : V := firstRungVertex φ B hfrom.isTrackList hB2 with hρ₁def
  have hρ₁ : vertexStar G H K φ c₁ ∩ {y : V | y ∈ trackRung φ B hfrom.isTrackList} = {ρ₁} :=
    nset_inter_trackRung φ hfrom hB2
  have hρ₁N : ρ₁ ∈ vertexStar G H K φ c₁ := by
    have : ρ₁ ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ trackRung φ B hfrom.isTrackList} := by
      rw [hρ₁]; rfl
    exact this.1
  have hrmem : r ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ Rt} := by rw [hr]; rfl
  have hrN : r ∈ vertexStar G H K φ c₁ := hrmem.1
  -- the replaced branch has at least one edge
  have ht2 : 2 ≤ t.length := by
    have hmem : r ∈ rungSet G H K φ t := by rw [← hRtset]; exact hrmem.2
    obtain ⟨e, -, ⟨i, hi, -⟩, -⟩ := hmem
    omega
  -- the two branches share no edge, so their rung ends at `c₁` differ
  have hrρ : r ≠ ρ₁ := by
    intro hc
    obtain ⟨e, he, het, hre⟩ : r ∈ rungSet G H K φ t := by rw [← hRtset]; exact hrmem.2
    have hρmem : ρ₁ ∈ trackRung φ B hfrom.isTrackList := by
      have : ρ₁ ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ trackRung φ B hfrom.isTrackList} := by
        rw [hρ₁]; rfl
      exact this.2
    obtain ⟨f, hf, hfB, hρf⟩ := (mem_trackRung_iff φ hfrom.isTrackList).mp hρmem
    have hef : e = f := phi_inj φ he hf
        (by rw [← hre, hc, hρf])
    exact trackEdges_disjoint_of_ne
      hJ happ.isBipartiteSubdivision.1 hbranch hB2 ht ht2 hne e het (hef ▸ hfB)
  have hpN₁ : p ∉ vertexStar G H K φ c₁ := fun hc =>
    hpK (nset_subset_K G H K φ c₁ hc)
  have hρ₁N' : ρ₁ ∈ (vertexStar G H K φ c₁ \ {r}) ∪ {p} := Or.inl ⟨hρ₁N, fun hc => hrρ hc.symm⟩
  refine ⟨r, p, ρ₁, ρ₁, hrN, Or.inr rfl, hρ₁N, hρ₁N', rfl, ?_, ?_, ?_⟩
  · ext w
    constructor
    · intro hw
      by_cases hwr : w = r
      · exact Or.inr hwr
      · exact Or.inl ⟨Or.inl ⟨hw, hwr⟩, fun hc => hpN₁ ((show w = p from hc) ▸ hw)⟩
    · rintro (⟨hw, hwp⟩ | hw)
      · rcases hw with h | h
        · exact h.1
        · exact absurd h hwp
      · exact (show w = r from hw) ▸ hrN
  · intro y hy w hw hyw hanch
    have hanchor : y = ρ₁ ∨ w = ρ₁ := by
      rcases hanch with h | h | h
      · exact absurd h hrρ
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨bb, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hn01, hn02, hn12, hpr1,
      he1, he2, he3, hl1, hl2, hl3, he1', hl1', hpath1, hpath1', hpr2⟩ :=
      shared_end_prism_pair G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen
        t b₂ ht htf hne Rt hRt hRtset r r₂ hr hr₂ R' p s₂ hR' hpK hdisj hbdry hpar hB2
        y w hy hw hyw hanchor
    exact ⟨bb, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hn01, hn02, hn12, hpr1,
      he1, he2, he3, hl1, hl2, hl3, hpath1', hpr2⟩
  · intro y hy w hw hyw hanch
    have hconv : ∀ v : V, v ∈ ((vertexStar G H K φ c₁ \ {r}) ∪ {p}) \ {p} →
        v ∈ vertexStar G H K φ c₁ \ {r} := by
      rintro v ⟨hv, hvp⟩
      rcases hv with h | h
      · exact h
      · exact absurd h hvp
    have hanchor : y = ρ₁ ∨ w = ρ₁ := by
      rcases hanch with h | h | h
      · exact absurd h (fun hc => hpN₁ (hc ▸ hρ₁N))
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨bb, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hn01, hn02, hn12, hpr1,
      he1, he2, he3, hl1, hl2, hl3, he1', hl1', hpath1, hpath1', hpr2⟩ :=
      shared_end_prism_pair G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen
        t b₂ ht htf hne Rt hRt hRtset r r₂ hr hr₂ R' p s₂ hR' hpK hdisj hbdry hpar hB2
        y w (hconv y hy) (hconv w hw) hyw hanchor
    exact ⟨bb, P₁', P₂, P₃, P₁, hb0, hb1, hb2, hn01, hn02, hn12, hpr2,
      he1', he2, he3, hl1', hl2, hl3, hpath1, hpr1⟩

end PaperLib.PerfectGraph
