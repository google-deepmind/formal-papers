/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An odd branch makes the appearance nondegenerate

This file shows that an appearance of `K₄` with an odd branch of length at least three is
nondegenerate. In a degenerate appearance all branches would have the wrong parity.

## Main results

* `nondegenerate_of_long_odd_branch`: an odd branch of length at least three makes the appearance
  nondegenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `J` is `K₄` and the appearance has a branch of odd length at least three, then the appearance
is nondegenerate. -/
theorem nondegenerate_of_long_odd_branch {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  intro hJK₄ hdeg
  rcases hdeg with ⟨_, hdeg⟩ | ⟨hnK₄, -, -⟩
  · obtain ⟨a, b, c, d, -, hab, hbc, hcd, hda, hcycle⟩ := hdeg
    have hends := branchEnds_ne_and_not_adj
      J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂ hbranch hfrom (by omega)
    have hc₁ := hcycle hends.2.1
    have hc₂ := hcycle hends.2.2.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂
    obtain ⟨col⟩ :=
      exists_boolColoring_of_isBipartite
        happ.isBipartiteSubdivision.2
    have hac : col a = col c := by
      have hab' := col.valid hab
      have hbc' := col.valid hbc
      cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all
    have hbd : col b = col d := by
      have hbc' := col.valid hbc
      have hcd' := col.valid hcd
      cases hb : col b <;> cases hc : col c <;> cases hd : col d <;> simp_all
    have hcol : col c₁ = col c₂ := by
      rcases hc₁ with h₁ | h₁ | h₁ | h₁ <;>
        rcases hc₂ with h₂ | h₂ | h₂ | h₂ <;>
        subst c₁ <;> subst c₂
      all_goals first
        | exact hac
        | exact hac.symm
        | exact hbd
        | exact hbd.symm
        | exact False.elim (hends.1 rfl)
        | exact False.elim (hends.2.2.2 hab)
        | exact False.elim (hends.2.2.2 hab.symm)
        | exact False.elim (hends.2.2.2 hbc)
        | exact False.elim (hends.2.2.2 hbc.symm)
        | exact False.elim (hends.2.2.2 hcd)
        | exact False.elim (hends.2.2.2 hcd.symm)
        | exact False.elim (hends.2.2.2 hda)
        | exact False.elim (hends.2.2.2 hda.symm)
    have heven : Even (trackLength B) :=
      (even_trackLength_iff col hfrom).2
          hcol
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at heven
    omega
  · exact hnK₄ hJK₄

end PaperLib.PerfectGraph
