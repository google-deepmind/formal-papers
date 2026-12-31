/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.PathStripParallel
import Mathlib.Tactic.TypeStar

/-!
# Twists with the path strip

Let `R` be an odd path from `r` to `s` off a striation of a Berge graph, with no neighbours on the
strips, whose ends share the antistrips. This file shows that for every strip `Sᵢ`, either the path
strip of `R` and `Sᵢ` form a twist with two nonempty offspring, or the path strip agrees with `Sᵢ`
on all nonempty offspring, or it agrees with the reverse of `Sᵢ` on all of them. On each offspring
the path strip agrees with `Sᵢ` or with its reverse. If both cases happen, for different offspring,
then these two offspring give the twist.

## Main results

* `IsPathOffStrips.exists_isTwist_or_agreeOn`: a twist, or a strip that agrees with the path strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The strip `S₁` and the reverse of `S₂` agree on `T` exactly when `S₁` and `S₂` disagree on `T`.
-/
private theorem agreeOn_reverse_iff {V : Type*} {G : SimpleGraph V} {S₁ S₂ T : StripTriple V} :
    AgreeOn G S₁ S₂.reverse T ↔ DisagreeOn G S₁ S₂ T := by
  rw [AgreeOn, parallel_reverse_left, coParallel_reverse_left, DisagreeOn]

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {R : List V} {r s : V}

/-- Let `G` be Berge with a striation, let `R` be a path from `r` to `s` off the strips that shares
the antistrips, and let `Sᵢ` be a strip. Then one of two things holds. Either the path strip of `R`
and `Sᵢ` form a twist with two different nonempty offspring, or the path strip agrees with `Sᵢ` on
all nonempty offspring or with the reverse of `Sᵢ` on all of them. -/
theorem IsPathOffStrips.exists_isTwist_or_agreeOn (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (i : ι) :
    (∃ p q : κ × Bool, p ≠ q ∧ (pathOffspring G T r s p).vertices.Nonempty ∧
        (pathOffspring G T r s q).vertices.Nonempty ∧
        IsTwist G (pathStrip R r s) (S i) (pathOffspring G T r s p) (pathOffspring G T r s q)) ∨
      ∃ S₀, (S₀ = S i ∨ S₀ = (S i).reverse) ∧
        ∀ p, (pathOffspring G T r s p).vertices.Nonempty →
          AgreeOn G (pathStrip R r s) S₀ (pathOffspring G T r s p) := by
  have hor : ∀ p, AgreeOn G (pathStrip R r s) (S i) (pathOffspring G T r s p) ∨
      AgreeOn G (pathStrip R r s) (S i).reverse (pathOffspring G T r s p) := by
    intro p
    have hS : ParallelStripAntistrip G (S i) (pathOffspring G T r s p) ∨
        CoParallel G (S i) (pathOffspring G T r s p) :=
      (hL.parallel_or_coParallel i p.1).imp (fun h => h.to_offspring _) fun h => h.to_offspring _
    rcases hR.parallel_or_coParallel_pathOffspring hG hL p with h | h <;> rcases hS with h' | h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inr (agreeOn_reverse_iff.mpr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (agreeOn_reverse_iff.mpr (Or.inr ⟨h, h'⟩))
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  by_cases h₁ : ∀ p, (pathOffspring G T r s p).vertices.Nonempty →
      AgreeOn G (pathStrip R r s) (S i) (pathOffspring G T r s p)
  · exact Or.inr ⟨S i, Or.inl rfl, h₁⟩
  by_cases h₂ : ∀ p, (pathOffspring G T r s p).vertices.Nonempty →
      AgreeOn G (pathStrip R r s) (S i).reverse (pathOffspring G T r s p)
  · exact Or.inr ⟨(S i).reverse, Or.inr rfl, h₂⟩
  push Not at h₁ h₂
  obtain ⟨q, hq, hqn⟩ := h₁
  obtain ⟨p, hp, hpn⟩ := h₂
  have hpa := (hor p).resolve_right hpn
  exact Or.inl ⟨p, q, fun hpq => hqn (by rw [← hpq]; exact hpa), hp, hq,
    Or.inl ⟨hpa, agreeOn_reverse_iff.mp ((hor q).resolve_left hqn)⟩⟩

end PaperLib.PerfectGraph
