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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacementPathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CliqueSwapPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacementPathInputs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungBoundary
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import Mathlib.Tactic.TypeStar

/-!
# Replacing the distinguished rung

This file carries out the rung replacement of the first pattern when the replaced branch is the
distinguished one. It describes the new appearance: the clique at `c₁` exchanges `r₁` for `p₁`, the
clique at `c₂` is unchanged, and the new rung is placed as required.

## Main results

* `distinguished_rung_replacement_outcome`: the new appearance after replacing the distinguished
  rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The last step of `distinguished_rung_replacement_outcome`. Replace the rung `Q` of `B` by the
path `R'` from `p₁` to `r₂`. The result is a branch appearance whose left clique is
`N(c₁) \ {r₁} ∪ {p₁}` and whose right clique is `N(c₂)`. It keeps the rest of `K`, and its new rung
contains `p₁`. -/
private theorem distinguished_outcome_of_replacement {V U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {m : ℕ}
    {H : SimpleGraph (Fin m)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    (happ : IsAppearance G J H K) {B : List (Fin m)} {c₁ c₂ : Fin m} (hbranch : IsBranch H B)
    (hfrom : IsTrackFrom H B c₁ c₂) (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    {R : List V} {r₁ r₂ p₁ : V} (hb₁ : c₁ ∈ branchVertices H) (hb₂ : c₂ ∈ branchVertices H)
    (Q : List V) (hQdef : Q = trackRung φ B hbranch.1) (hQset : {x : V | x ∈ Q} = {x : V | x ∈ R})
    (hQrung : {x : V | x ∈ Q} = rungSet G H K φ B) (hQK : ∀ x ∈ Q, x ∈ K)
    (hr₁Q : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Q} = {r₁})
    (hr₂Q : vertexStar G H K φ c₂ ∩ {x : V | x ∈ Q} = {r₂}) (hQfrom : IsPathFrom G Q r₁ r₂)
    (hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q → (G.Adj x y ↔ x = r₁ ∧ y ∈ vertexStar G H K φ c₁ ∨ x = r₂ ∧
      y ∈ vertexStar G H K φ c₂)) {R' : List V} (hR'from : IsPathFrom G R' p₁ r₂)
    (hR'disj : ∀ x ∈ R', x ∈ K → x ∈ Q) (hp₁R' : p₁ ∈ R')
    (hR'bdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Q → (G.Adj x y ↔ x = p₁ ∧ y ∈ vertexStar G H K φ c₁ \ {r₁} ∨
      x = r₂ ∧ y ∈ vertexStar G H K φ c₂ \ {r₂})) (hp₁K : p₁ ∉ K) (hQeven : Even (pathLength Q))
    (hpar : Even (pathLength R') ↔ Even (pathLength Q)) (hR'even : Even (pathLength R'))
    (hR'len : 2 ≤ pathLength R') :
    ∃ (a : BranchAppearance G J), a.leftClique = vertexStar G H K φ c₁ \ {r₁} ∪ {p₁} ∧
      a.rightClique = vertexStar G H K φ c₂ ∧
      SingleCliqueSwap G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) a.leftClique ∧ K \ {x :
      V | x ∈ R} ⊆ a.K ∧ a.rung ∩ K ⊆ {x : V | x ∈ R} ∧ p₁ ∈ a.rung := by
  subst hQdef
  set Q : List V := trackRung φ B hbranch.1 with hQdef
  -- the replacement
  obtain ⟨m', H', K', φ', ι, q', res⟩ := exists_isRungReplacement
    G J hJ H K φ happ B c₁ c₂ hb₁ hb₂ hbranch hfrom Q hQfrom.isPathList hQrung r₁ r₂ hr₁Q hr₂Q
    R' p₁ r₂ hR'from hR'disj hR'bdry hpar
  have hr₂N : r₂ ∈ vertexStar G H K φ c₂ := by
    have : r₂ ∈ vertexStar G H K φ c₂ ∩ {x : V | x ∈ Q} := by rw [hr₂Q]; rfl
    exact this.1
  refine ⟨{ m := m'
            H := H'
            K := K'
            φ := φ'
            isAppearance := res.isAppearance
            B := q'
            c₁ := ι c₁
            c₂ := ι c₂
            isBranch := res.isBranch
            isTrackFrom := res.isTrackFrom
            odd_pathLength := ?_
            three_le_pathLength := ?_ }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [res.pathLength_eq]; exact hR'even.add_one
  · rw [res.pathLength_eq]; omega
  · -- unfold the goal: the steps below need this form
    change vertexStar G H' K' φ' (ι c₁) = _
    rw [res.vertexStar_left]
  · -- unfold the goal: the steps below need this form
    change vertexStar G H' K' φ' (ι c₂) = _
    rw [res.vertexStar_right]
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact (show x = r₂ from hx) ▸ hr₂N
    · intro hx
      by_cases hxr : x = r₂
      · exact Or.inr hxr
      · exact Or.inl ⟨hx, hxr⟩
  · have hleft : vertexStar G H' K' φ' (ι c₁) = (vertexStar G H K φ c₁ \ {r₁}) ∪ {p₁} :=
      res.vertexStar_left
    -- unfold the goal: the steps below need this form
    change SingleCliqueSwap G _ _ (vertexStar G H' K' φ' (ι c₁))
    rw [hleft]
    exact distinguished_branch_single_clique_swap
      G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen r₁ r₂ p₁ hr₁Q hr₂Q hp₁K
      R' hR'from hR'bdry hR'even hR'len
  · rintro x ⟨hxK, hxR⟩
    -- unfold the goal: the steps below need this form
    change x ∈ K'
    rw [res.K'_eq]
    refine Or.inl ⟨hxK, ?_⟩
    intro hcon
    exact hxR (by rw [← hQset]; exact hcon)
  · rintro x ⟨hxrung, hxK⟩
    have hx' : x ∈ R' := by
      have hx0 : x ∈ rungSet G H' K' φ' q' := hxrung
      rw [res.rungSet_eq] at hx0
      exact hx0
    rw [← hQset]
    exact hR'disj x hx' hxK
  · -- unfold the goal: the steps below need this form
    change p₁ ∈ rungSet G H' K' φ' q'
    rw [res.rungSet_eq]
    exact hp₁R'

/-- Replacing the distinguished rung by a path attached in the first pattern gives a new appearance
of `J`. Its end cliques are described, the new clique at `c₁` is related to the old one by rung
replacement, and the location of the new rung is recorded. -/
theorem distinguished_rung_replacement_outcome {V U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List (Fin m)) (c₁ c₂ : Fin m) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (pathLength B)) (hlen : 3 ≤ pathLength B)
    (R : List V) (hRs : {x : V | x ∈ R} = rungSet G H K φ B)
    (r₁ r₂ : V)
    (hr₁ : vertexStar G H K φ c₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ c₂ ∩ {x : V | x ∈ R} = {r₂})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (hcase : (∀ x ∈ vertexStar G H K φ c₁ \ {r₁}, G.Adj p₁ x) ∧
      (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
        (x = p₁ ∧ y ∈ vertexStar G H K φ c₁ \ {r₁}) ∨
        (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) :
    ∃ a : BranchAppearance G J,
      a.leftClique = (vertexStar G H K φ c₁ \ {r₁}) ∪ {p₁} ∧
      a.rightClique = vertexStar G H K φ c₂ ∧
      SingleCliqueSwap G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) a.leftClique ∧
      K \ {x : V | x ∈ R} ⊆ a.K ∧
      a.rung ∩ K ⊆ {x : V | x ∈ R} ∧
      p₁ ∈ a.rung := by
  classical
  -- the canonical oriented rung of the distinguished branch
  have h2 : 2 ≤ B.length := by simp only [pathLength] at hlen; omega
  obtain ⟨-, hb₁, hb₂, -⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂
      hbranch hfrom (by omega)
  set Q : List V := trackRung φ B hbranch.1 with hQdef
  have hQset : {x : V | x ∈ Q} = {x : V | x ∈ R} := by
    rw [hRs]
    ext x
    exact mem_trackRung_iff φ hbranch.1
  have hQrung : {x : V | x ∈ Q} = rungSet G H K φ B := by rw [hQset, hRs]
  have hQK : ∀ x ∈ Q, x ∈ K := trackRung_subset_K φ B hbranch.1
  have hr₁Q : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Q} = {r₁} := by rw [hQset]; exact hr₁
  have hr₂Q : vertexStar G H K φ c₂ ∩ {x : V | x ∈ Q} = {r₂} := by rw [hQset]; exact hr₂
  -- the ends of the canonical rung are `r₁` and `r₂`
  have hfirst : firstRungVertex φ B hbranch.1 h2 = r₁ := by
    have hmem : firstRungVertex φ B hbranch.1 h2 ∈ vertexStar G H K φ c₁ ∩ {x : V | x ∈ Q} :=
      ⟨by
        refine ⟨firstTrackEdge B h2, firstTrackEdge_mem hbranch.1 h2, ?_, rfl⟩
        exact ⟨firstTrackEdge_mem hbranch.1 h2, firstTrackEdge_contains hfrom h2⟩,
        firstRungVertex_mem φ hbranch.1 h2⟩
    rw [hr₁Q] at hmem
    exact hmem
  have hlast : lastRungVertex φ B hbranch.1 h2 = r₂ := by
    have hmem : lastRungVertex φ B hbranch.1 h2 ∈ vertexStar G H K φ c₂ ∩ {x : V | x ∈ Q} :=
      ⟨by
        refine ⟨lastTrackEdge B h2, lastTrackEdge_mem hbranch.1 h2, ?_, rfl⟩
        exact ⟨lastTrackEdge_mem hbranch.1 h2, lastTrackEdge_contains hfrom h2⟩,
        lastRungVertex_mem φ hbranch.1 h2⟩
    rw [hr₂Q] at hmem
    exact hmem
  have hQfrom : IsPathFrom G Q r₁ r₂ := by
    have := trackRung_isPathFrom_ends φ hfrom h2
    rwa [hfirst, hlast] at this
  -- the boundary dictionary of the old rung
  have hbdry : ∀ x ∈ Q, ∀ y ∈ K, y ∉ Q →
      (G.Adj x y ↔ (x = r₁ ∧ y ∈ vertexStar G H K φ c₁) ∨ (x = r₂ ∧ y ∈ vertexStar G H K φ
          c₂)) := by
    intro x hx y hyK hyQ
    have := rung_boundary
      φ hbranch hfrom h2 (x := x) (y := y) hx hyK hyQ
    rwa [hfirst, hlast] at this
  -- the splice
  obtain ⟨R', hR'from, hR'disj, hp₁R', hr₂R', hR'bdry⟩ :=
    rung_splice_replacement_path
      (G := G) K (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) Q r₁ r₂ hQfrom hQK hr₁Q hbdry
      P p₁ p₂ hP hPK hcase.1 (by
        obtain ⟨x, hx, hadj⟩ := hcase.2.1
        exact ⟨x, ⟨by rw [hQset]; exact hx.1, hx.2⟩, hadj⟩)
      (fun x hx y hy hyr hadj => by
        rcases hcase.2.2 x hx y hy hyr hadj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by rw [hQset]; exact h.2.1, h.2.2⟩)
  -- the two ends of the replacement path are distinct, because `p₁` is outside the appearance
  have hp₁K : p₁ ∉ K := hPK p₁ (isPathFrom_ends_mem
      hP).1
  have hr₂K : r₂ ∈ K := hQK r₂ (List.mem_of_mem_getLast? hQfrom.getLast?_eq)
  have hne : p₁ ≠ r₂ := fun hc => hp₁K (hc ▸ hr₂K)
  -- parity, and hence the length of the new branch
  have hQeven : Even (pathLength Q) := by
    rw [hQdef, trackRung_pathLength]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hpar : Even (pathLength R') ↔ Even (pathLength Q) :=
    parity_from_return_track G hG hJ K φ happ B c₁ c₂ hb₁ hb₂ hbranch hfrom h2 r₁ r₂ hr₁Q hr₂Q
      R' p₁ r₂ hR'from hne hR'disj hR'bdry
  have hR'even : Even (pathLength R') := hpar.mpr hQeven
  have hR'len : 2 ≤ pathLength R' := by
    have h1 : 1 ≤ pathLength R' := by
      rcases Nat.eq_zero_or_pos (pathLength R') with h0 | hpos
      · exfalso
        have hlen1 : R'.length = 1 := by
          have := length_eq_pathLength_add_one
              hR'from.1
          omega
        obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen1
        have hh := hR'from.2.1
        have hl := hR'from.2.2
        rw [hu] at hh hl
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
        exact hne (hh.symm.trans hl)
      · exact hpos
    obtain ⟨k, hk⟩ := hR'even
    omega
  exact distinguished_outcome_of_replacement hJ happ hbranch hfrom hodd hlen hb₁ hb₂ Q rfl hQset
    hQrung hQK hr₁Q hr₂Q hQfrom hbdry hR'from hR'disj hp₁R' hR'bdry hp₁K hQeven hpar hR'even hR'len

end PaperLib.PerfectGraph
