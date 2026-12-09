/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Knots
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KnotFromTwist
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StriationCompl

/-!
# Striation bookkeeping for the closing paragraph of 9.4
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm94ClosingStriation

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Knots PaperLib.PerfectGraph.Types.Knots.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- **PAPER (9.4, printed p. 52):** *"Now `T₁,T₂` agree on `S₁`, and so there is some
`Sᵢ` on which they disagree."*

The same statement without choosing orientations says that any two distinct antistrips and any
fixed strip occur together in a twist with some other strip. -/
theorem exists_twist_with_fixed_strip {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) (i : Fin m) {j j' : Fin n} (hjj' : j ≠ j') :
    ∃ i' : Fin m, i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  have hLc : IsStriation Gᶜ T S :=
    PaperLib.PerfectGraph.ProofLemmas.StriationCompl.isStriation_compl hL
  obtain ⟨hTc, hSc, -, -, -, -, -, -, -, -, -, hpcC, htwC, -⟩ := hLc
  have htw0 : ∃ a b : Fin m, a ≠ b ∧ IsTwist Gᶜ (T j) (T j') (S a) (S b) := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact htwC j j' hlt
    · exact absurd heq hjj'
    · obtain ⟨a, b, hab, htw⟩ := htwC j' j hgt
      refine ⟨a, b, hab, ?_⟩
      simp only [IsTwist, AgreeOn] at htw ⊢
      tauto
  let Ag : Fin m → Prop := fun k => AgreeOn Gᶜ (T j) (T j') (S k)
  let Ds : Fin m → Prop := fun k =>
    (ParallelStripAntistrip Gᶜ (T j) (S k) ∧ CoParallel Gᶜ (T j') (S k)) ∨
      (CoParallel Gᶜ (T j) (S k) ∧ ParallelStripAntistrip Gᶜ (T j') (S k))
  have hstatus : ∀ k : Fin m, Ag k ∨ Ds k := by
    intro k
    rcases hpcC j k with hj | hj <;> rcases hpcC j' k with hj' | hj'
    · exact Or.inl (Or.inl ⟨hj, hj'⟩)
    · exact Or.inr (Or.inl ⟨hj, hj'⟩)
    · exact Or.inr (Or.inr ⟨hj, hj'⟩)
    · exact Or.inl (Or.inr ⟨hj, hj'⟩)
  have hnotBoth : ∀ k : Fin m, ¬ (Ag k ∧ Ds k) := by
    intro k h
    have hn1 := PaperLib.PerfectGraph.ProofLemmas.StriationCompl.not_parallel_and_coParallel
      (G := Gᶜ) (hTc j) (hSc k)
    have hn2 := PaperLib.PerfectGraph.ProofLemmas.StriationCompl.not_parallel_and_coParallel
      (G := Gᶜ) (hTc j') (hSc k)
    simp only [Ag, Ds, AgreeOn] at h
    tauto
  obtain ⟨a, b, hab, htw⟩ := htw0
  have htw' : (Ag a ∧ Ds b) ∨ (Ag b ∧ Ds a) := by
    simpa only [Ag, Ds, IsTwist] using htw
  obtain ⟨k, hik, htwik⟩ : ∃ k : Fin m, i ≠ k ∧ IsTwist Gᶜ (T j) (T j') (S i) (S k) := by
    rcases htw' with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases hstatus i with hi | hi
    · refine ⟨b, ?_, Or.inl ⟨hi, hb⟩⟩
      intro h
      subst b
      exact hnotBoth i ⟨hi, hb⟩
    · refine ⟨a, ?_, Or.inr ⟨ha, hi⟩⟩
      intro h
      subst a
      exact hnotBoth i ⟨ha, hi⟩
    · refine ⟨a, ?_, Or.inl ⟨hi, ha⟩⟩
      intro h
      subst a
      exact hnotBoth i ⟨hi, ha⟩
    · refine ⟨b, ?_, Or.inr ⟨hb, hi⟩⟩
      intro h
      subst b
      exact hnotBoth i ⟨hb, hi⟩
  refine ⟨k, hik, ?_⟩
  exact (PaperLib.PerfectGraph.ProofLemmas.StriationCompl.isTwist_compl
    (hL.1 i) (hL.1 k) (hL.2.1 j) (hL.2.1 j')
    (hL.2.2.2.2.1 i j) (hL.2.2.2.2.1 i j')
    (hL.2.2.2.2.1 k j) (hL.2.2.2.2.1 k j')
    (hL.2.2.2.2.2.2.2.2.2.2.2.1 i j)
    (hL.2.2.2.2.2.2.2.2.2.2.2.1 i j')
    (hL.2.2.2.2.2.2.2.2.2.2.2.1 k j)
    (hL.2.2.2.2.2.2.2.2.2.2.2.1 k j')).mp htwik

end PaperLib.PerfectGraph.ProofLemmas.Thm94ClosingStriation
