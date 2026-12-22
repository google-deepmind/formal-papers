module

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Semi-Convergents and Three-Term Convergent Recurrences

This module develops the arithmetic of intermediate fractions (semi-convergents) and three-term
convergent recurrences for regular continued fractions on top of
`PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable` and
`PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange`:

- Three-term recurrences `Real.num_convergent_add_two` and `Real.den_convergent_add_two` for
  `(ξ.convergent (i + 2)).num` and `(ξ.convergent (i + 2)).den` in terms of the partial quotient
  `ξ.partialQuotient (i + 1)` ($= a_{i+2}(\xi)$).
- Semi-convergents `Real.semiconvergent ξ i k = (p_i + k p_{i+1}) / (q_i + k q_{i+1})`, automatic
  coprimality of numerator and denominator (`Real.coprime_semiconvergent_num_den`), exact reduced
  numerator and denominator formulas (`Real.num_semiconvergent`, `Real.den_semiconvergent`),
  endpoint identification with `ξ.convergent i` and `ξ.convergent (i + 2)`
  (`Real.semiconvergent_zero`, `Real.semiconvergent_partialQuotient`), and downward indexing
  `q_{i+2} - k' q_{i+1} = (ξ.semiconvergent i (a_{i+2} - k')).den`
  (`Real.den_convergent_sub_mul_eq_den_semiconvergent`).
- The predicate `Real.IsSemiconvergentDen ξ n` characterizing denominators of
  semi-convergents of `ξ`.

## Main declarations

- `Real.semiconvergent`: the `(i, k)`-th semi-convergent `(p_i + k p_{i+1}) / (q_i + k q_{i+1})`.
- `Real.IsSemiconvergentDen`: predicate asserting that `n : ℕ` is the denominator of a
  semi-convergent of `ξ`.
- `Real.num_convergent_add_two`, `Real.den_convergent_add_two`: three-term recurrences for
  convergent numerators and denominators.
- `Real.num_semiconvergent`, `Real.den_semiconvergent`: reduced numerator and denominator of
  `Real.semiconvergent ξ i k`.
- `Real.semiconvergent_zero`, `Real.semiconvergent_partialQuotient`: endpoint convergents.
- `Real.den_convergent_sub_mul_eq_den_semiconvergent`: downward semi-convergent denominator
  reparametrization.

## References

* Emily Clader, Vanessa Jelmyer, *The Two-Step Property and the Mathematics of Musical Scale
  Size*, arXiv:2512.09956 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open GenContFract
open GenContFract (of)

namespace Real

/-! ### Three-term convergent recurrences -/

/-- Three-term recurrence for the numerators of convergents of a real number before termination:
`p_{i+2} = a_{i+2} * p_{i+1} + p_i`, where `a_{i+2} = ξ.partialQuotient (i + 1)`. -/
theorem num_convergent_add_two {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt (i + 1)) :
    (ξ.convergent (i + 2)).num =
      (ξ.partialQuotient (i + 1) : ℤ) * (ξ.convergent (i + 1)).num + (ξ.convergent i).num := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp ht
  obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
  have hb := partDen_eq_s_b hs
  have hcast := cast_partialQuotient_of_not_terminatedAt ht
  rw [hb, Option.getD_some, hz] at hcast
  have hz_eq : (ξ.partialQuotient (i + 1) : ℤ) = z := by exact_mod_cast hcast
  have hrec := nums_recurrence hs (rfl : (of ξ).nums i = _) (rfl : (of ξ).nums (i + 1) = _)
  rw [← num_convergent, ← num_convergent, ← num_convergent, ha, hz, ← hz_eq] at hrec
  have hrecZ : (ξ.convergent (i + 2)).num =
      (ξ.partialQuotient (i + 1) : ℤ) * (ξ.convergent (i + 1)).num +
        1 * (ξ.convergent i).num := by
    exact_mod_cast hrec
  simpa only [one_mul] using hrecZ

/-- Three-term recurrence for the denominators of convergents of a real number before termination:
`q_{i+2} = a_{i+2} * q_{i+1} + q_i`, where `a_{i+2} = ξ.partialQuotient (i + 1)`. -/
theorem den_convergent_add_two {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt (i + 1)) :
    (ξ.convergent (i + 2)).den =
      ξ.partialQuotient (i + 1) * (ξ.convergent (i + 1)).den + (ξ.convergent i).den := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp ht
  obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
  have hb := partDen_eq_s_b hs
  have hcast := cast_partialQuotient_of_not_terminatedAt ht
  rw [hb, Option.getD_some, hz] at hcast
  have hz_eq : (ξ.partialQuotient (i + 1) : ℤ) = z := by exact_mod_cast hcast
  have hrec := dens_recurrence hs (rfl : (of ξ).dens i = _) (rfl : (of ξ).dens (i + 1) = _)
  rw [← den_convergent, ← den_convergent, ← den_convergent, ha, hz, ← hz_eq] at hrec
  have hrecZ : ((ξ.convergent (i + 2)).den : ℤ) =
      (ξ.partialQuotient (i + 1) : ℤ) * ((ξ.convergent (i + 1)).den : ℤ) +
        1 * ((ξ.convergent i).den : ℤ) := by
    exact_mod_cast hrec
  rw [one_mul] at hrecZ
  exact_mod_cast hrecZ

/-! ### Semi-convergents and their reduced representations -/

/-- The `(i, k)`-th semi-convergent `(p_i + k p_{i+1}) / (q_i + k q_{i+1})` interpolating between
the `i`-th and `(i + 2)`-th convergents of `ξ : ℝ` for `0 ≤ k ≤ ξ.partialQuotient (i + 1)`. -/
noncomputable def semiconvergent (ξ : ℝ) (i k : ℕ) : ℚ :=
  (((ξ.convergent i).num + (k : ℤ) * (ξ.convergent (i + 1)).num : ℤ) : ℚ) /
    (((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den : ℕ) : ℚ)

/-- Definitional equality for `Real.semiconvergent`. -/
theorem semiconvergent_def (ξ : ℝ) (i k : ℕ) :
    semiconvergent ξ i k =
      (((ξ.convergent i).num + (k : ℤ) * (ξ.convergent (i + 1)).num : ℤ) : ℚ) /
        (((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den : ℕ) : ℚ) := rfl

/-- Predicate asserting that `n : ℕ` is the denominator of a semi-convergent of `ξ : ℝ`. -/
def IsSemiconvergentDen (ξ : ℝ) (n : ℕ) : Prop :=
  ∃ (i k : ℕ), k ≤ ξ.partialQuotient (i + 1) ∧ n = (ξ.semiconvergent i k).den

/-- Definitional equality for `Real.IsSemiconvergentDen`. -/
theorem isSemiconvergentDen_def (ξ : ℝ) (n : ℕ) :
    IsSemiconvergentDen ξ n =
      ∃ (i k : ℕ), k ≤ ξ.partialQuotient (i + 1) ∧ n = (ξ.semiconvergent i k).den := rfl

/-- Unfolding characterization of `Real.IsSemiconvergentDen`. -/
@[grind =]
theorem isSemiconvergentDen_iff {ξ : ℝ} {n : ℕ} :
    IsSemiconvergentDen ξ n ↔
      ∃ (i k : ℕ), k ≤ ξ.partialQuotient (i + 1) ∧ n = (ξ.semiconvergent i k).den := Iff.rfl

/-- Before termination at `i`, the raw numerator and denominator of `Real.semiconvergent ξ i k`
are coprime. -/
theorem coprime_semiconvergent_num_den {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt i) (k : ℕ) :
    Nat.Coprime
      ((ξ.convergent i).num + (k : ℤ) * (ξ.convergent (i + 1)).num).natAbs
      ((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den) := by
  have hcop : IsCoprime
      ((ξ.convergent i).num + (k : ℤ) * (ξ.convergent (i + 1)).num)
      (((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den : ℕ) : ℤ) := by
    have hdet := num_convergent_mul_den_sub ht
    set a₀ := (ξ.convergent i).num
    set b₀ : ℤ := ((ξ.convergent i).den : ℤ)
    set a₁ := (ξ.convergent (i + 1)).num
    set b₁ : ℤ := ((ξ.convergent (i + 1)).den : ℤ)
    set u : ℤ := (-1 : ℤ) ^ (i + 1)
    have hu : u * u = 1 := by rw [← mul_pow]; simp
    push_cast
    refine ⟨b₁ * u, -a₁ * u, ?_⟩
    linear_combination u * hdet + hu
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast] at hcop
  exact hcop

/-- Before termination at `i`, the reduced denominator of `Real.semiconvergent ξ i k` is
`(ξ.convergent i).den + k * (ξ.convergent (i + 1)).den`. -/
theorem den_semiconvergent {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt i) (k : ℕ) :
    (ξ.semiconvergent i k).den = (ξ.convergent i).den + k * (ξ.convergent (i + 1)).den := by
  have hpos : 0 < ((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den : ℤ) := by
    exact_mod_cast Nat.add_pos_left (ξ.convergent i).pos (k * (ξ.convergent (i + 1)).den)
  have hcop := coprime_semiconvergent_num_den ht k
  have hden := Rat.den_div_eq_of_coprime hpos hcop
  rw [semiconvergent_def]
  exact_mod_cast hden

/-- Before termination at `i`, the reduced numerator of `Real.semiconvergent ξ i k` is
`(ξ.convergent i).num + k * (ξ.convergent (i + 1)).num`. -/
theorem num_semiconvergent {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt i) (k : ℕ) :
    (ξ.semiconvergent i k).num =
      (ξ.convergent i).num + (k : ℤ) * (ξ.convergent (i + 1)).num := by
  have hpos : 0 < ((ξ.convergent i).den + k * (ξ.convergent (i + 1)).den : ℤ) := by
    exact_mod_cast Nat.add_pos_left (ξ.convergent i).pos (k * (ξ.convergent (i + 1)).den)
  have hcop := coprime_semiconvergent_num_den ht k
  have hnum := Rat.num_div_eq_of_coprime hpos hcop
  rw [semiconvergent_def]
  exact_mod_cast hnum

/-- At `k = 0`, `Real.semiconvergent ξ i 0` recovers the `i`-th convergent `ξ.convergent i`. -/
@[simp]
theorem semiconvergent_zero (ξ : ℝ) (i : ℕ) : semiconvergent ξ i 0 = ξ.convergent i := by
  simp [semiconvergent, Rat.num_div_den]

/-- At `k = ξ.partialQuotient (i + 1)`, `Real.semiconvergent ξ i k` recovers the `(i + 2)`-th
convergent `ξ.convergent (i + 2)`. -/
theorem semiconvergent_partialQuotient {ξ : ℝ} {i : ℕ} (ht : ¬(of ξ).TerminatedAt (i + 1)) :
    semiconvergent ξ i (ξ.partialQuotient (i + 1)) = ξ.convergent (i + 2) := by
  have ht0 : ¬(of ξ).TerminatedAt i := mt (terminated_stable i.le_succ) ht
  apply Rat.ext
  · rw [num_semiconvergent ht0, num_convergent_add_two ht, add_comm]
  · rw [den_semiconvergent ht0, den_convergent_add_two ht, add_comm]

/-- Downward reparametrization of semi-convergent denominators: for `k' ≤ a_{i+2}`,
`q_{i+2} - k' * q_{i+1} = (ξ.semiconvergent i (a_{i+2} - k')).den`. -/
theorem den_convergent_sub_mul_eq_den_semiconvergent {ξ : ℝ} {i k' : ℕ}
    (ht : ¬(of ξ).TerminatedAt (i + 1)) (hk' : k' ≤ ξ.partialQuotient (i + 1)) :
    (ξ.convergent (i + 2)).den - k' * (ξ.convergent (i + 1)).den =
      (ξ.semiconvergent i (ξ.partialQuotient (i + 1) - k')).den := by
  have ht0 : ¬(of ξ).TerminatedAt i := mt (terminated_stable i.le_succ) ht
  rw [den_semiconvergent ht0, den_convergent_add_two ht, Nat.sub_mul,
    add_comm (ξ.partialQuotient (i + 1) * (ξ.convergent (i + 1)).den)]
  exact Nat.add_sub_assoc (Nat.mul_le_mul_right _ hk') _

end Real
