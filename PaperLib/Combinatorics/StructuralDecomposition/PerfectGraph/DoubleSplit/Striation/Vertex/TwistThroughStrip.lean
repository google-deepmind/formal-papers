/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.TypeStar

/-!
# Twists through a fixed strip

In a striation, any two strips lie in a twist with some two antistrips, and any two antistrips lie
in a twist with some two strips. This file shows a version with one strip fixed. For any strip `Sᵢ`
and any two distinct antistrips `Tⱼ, Tⱼ'`, some other strip `Sᵢ'` forms a twist `(Sᵢ, Sᵢ', Tⱼ,
Tⱼ')`. Since `Tⱼ` and `Tⱼ'` lie in some twist, they agree on one strip and disagree on another. So
some strip `Sᵢ'` behaves differently from `Sᵢ`, and it forms the twist.

## Main results

* `exists_twist_with_fixed_strip`: a twist through the given strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- In a striation `(S, T)`, for every strip `Sᵢ` and every two distinct antistrips `Tⱼ` and `Tⱼ'`,
there is a strip `Sᵢ'` with `i ≠ i'` such that `(Sᵢ, Sᵢ', Tⱼ, Tⱼ')` is a twist. -/
theorem exists_twist_with_fixed_strip {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) (i : Fin m) {j j' : Fin n} (hjj' : j ≠ j') :
    ∃ i' : Fin m, i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  have hLc : IsStriation Gᶜ T S :=
    isStriation_compl hL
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
    have hn1 := not_parallel_and_coParallel
      (G := Gᶜ) (hTc j) (hSc k)
    have hn2 := not_parallel_and_coParallel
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
  obtain ⟨-, -, -, -, hdisjST, -, -, -, -, -, -, -, -⟩ := hL
  exact (isTwist_compl (hdisjST i j) (hdisjST i j') (hdisjST k j) (hdisjST k j')).mp htwik

end PaperLib.PerfectGraph
