/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.MaxFlowMinCut
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.PathSubtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.SourceSinkPath
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.TypeStar

/-!
# Two paths from a flow of value two

An integral flow of value at least two from `s` to `t` contains two directed paths from `s` to `t`
that together use each arc at most as often as the flow does. This file proves this for networks
with labelled arcs. It is used to find two internally disjoint paths in a version of Menger's
theorem.

## Main results

* `exists_two_paths_of_flow`: the two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `f` be a feasible integral flow of value `k ≥ 2` from `s` to `t ≠ s`. Then there are two
nonempty arc sequences, each a directed path from `s` to `t` with no repeated vertex, such that
every arc is used by them in total at most `f a` times. -/
theorem exists_two_paths_of_flow
    {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq A]
    (tail head : A → V) (cap f : A → ℕ) (s t : V) (k : ℕ)
    (hst : s ≠ t)
    (hflow : IsFeasibleIntegralFlow tail head cap f s t k)
    (hk : 2 ≤ k) :
    ∃ ρ₁ ρ₂ : List A,
      ρ₁ ≠ [] ∧
      ρ₂ ≠ [] ∧
      (∀ ρ ∈ [ρ₁, ρ₂],
        (∃ a, ρ.head? = some a ∧ tail a = s) ∧
        (∃ a, ρ.getLast? = some a ∧ head a = t) ∧
        (∀ ab ∈ ρ.zip ρ.tail, head ab.1 = tail ab.2) ∧
        (s :: ρ.map head).Nodup) ∧
      ∀ a, ρ₁.count a + ρ₂.count a ≤ f a := by
  have := Fintype.ofFinite V
  classical
  have hkpos : 0 < k := by omega
  obtain ⟨ρ₁, hρ₁ne, hρ₁head, hρ₁last, hρ₁link, hρ₁nodup,
      _hρ₁positive, hρ₁load⟩ :=
    exists_route_of_pos_flow
      tail head cap f s t k hst hflow hkpos
  let f₁ : A → ℕ := fun a => f a - ρ₁.count a
  have hflow₁ : IsFeasibleIntegralFlow tail head cap f₁ s t (k - 1) := by
    simpa [f₁] using
      isFeasibleIntegralFlow_sub_route
        tail head cap f s t k hst hkpos hflow ρ₁ hρ₁ne hρ₁head hρ₁last
          hρ₁link hρ₁load
  have hk₁pos : 0 < k - 1 := by omega
  obtain ⟨ρ₂, hρ₂ne, hρ₂head, hρ₂last, hρ₂link, hρ₂nodup,
      _hρ₂positive, hρ₂load⟩ :=
    exists_route_of_pos_flow
      tail head cap f₁ s t (k - 1) hst hflow₁ hk₁pos
  refine ⟨ρ₁, ρ₂, hρ₁ne, hρ₂ne, ?_, ?_⟩
  · intro ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact ⟨hρ₁head, hρ₁last, hρ₁link, hρ₁nodup⟩
    · exact ⟨hρ₂head, hρ₂last, hρ₂link, hρ₂nodup⟩
  · intro a
    have h₂ : ρ₂.count a ≤ f a - ρ₁.count a := by
      simpa [f₁] using hρ₂load a
    have hsum : ρ₂.count a + ρ₁.count a ≤ f a :=
      Nat.add_le_of_le_sub (hρ₁load a) h₂
    simpa [Nat.add_comm] using hsum

end PaperLib.PerfectGraph
