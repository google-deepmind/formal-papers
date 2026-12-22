/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Analytic.CircleMethod.DiagonalQuadTheta
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloosterman
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloostermanInv
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases

/-!
# Quaternary Kloosterman-Type Sums

Specialization of the general diagonal quaternary Kloosterman sums
(`PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanInvSum` and
`PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanSum`) and integer sign
(`PaperLib.NumberTheory.Analytic.CircleMethod.intSign`) to the balanced-signature diagonal form
$x_0^2 + x_1^2 - x_2^2 - x_3^2$ with squared divisibility coefficients $\varepsilon_j D_j^2$.

All declarations are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.quatSign`: diagonal signs $(1, 1, -1, -1)$ realized via
  `PaperLib.NumberTheory.Analytic.CircleMethod.intSign`.
- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum`: quaternary Kloosterman-type sum
  $S(q; D, h, m, u)$ realized as `diagQuadKloostermanInvSum` at $a_j = \varepsilon_j D_j^2$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_eq_diagQuadKloostermanInvSum`,
  `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_zero_u_eq_diagQuadKloostermanSum`:
  identification with the canonical `CircleMethod` diagonal quaternary Kloosterman sums.
- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_mul_of_coprime`,
  `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_zero_h_zero_u_mul_of_coprime`:
  CRT multiplicativity of `quatKloostermanSum`.
- `PaperLib.NumberTheory.RomanoffSumset.norm_quatKloostermanSum_prime_pow_le`: uniform prime-power
  bound.
- `PaperLib.NumberTheory.RomanoffSumset.exists_norm_quatKloostermanSum_le`: global bound for
  squarefree $D_j$.

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica **49** (1926), 407–464. DOI: `10.1007/BF02564120`.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**,
  Amer. Math. Soc., Providence, RI, 2004. DOI: `10.1090/coll/053`.
- T. Estermann, *On Kloosterman's sum*, Mathematika **8** (1961), 83–86.
  DOI: `10.1112/s0025579300002187`.
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

open Finset
open PaperLib.NumberTheory.Analytic

/-! ### 1. Quaternary Signs and Kloosterman-Type Sums -/

/-- Signs `(1, 1, -1, -1)` for the diagonal quaternary quadratic form
`x₁² + x₂² - x₃² - x₄²`, specialized from `CircleMethod.intSign`. -/
def quatSign (j : Fin 4) : ℤ :=
  CircleMethod.intSign (3 - 2 * (j.val : ℤ))

/-- Identification of `quatSign` with `CircleMethod.intSign`. -/
theorem quatSign_eq_intSign (j : Fin 4) :
    quatSign j = CircleMethod.intSign (3 - 2 * (j.val : ℤ)) := by
  rfl

@[simp] theorem quatSign_zero : quatSign 0 = 1 := by
  exact CircleMethod.intSign_eq_one_of_pos (by norm_num)

@[simp] theorem quatSign_one : quatSign 1 = 1 := by
  exact CircleMethod.intSign_eq_one_of_pos (by norm_num)

@[simp] theorem quatSign_two : quatSign 2 = -1 := by
  exact CircleMethod.intSign_eq_neg_one_of_neg (by norm_num)

@[simp] theorem quatSign_three : quatSign 3 = -1 := by
  exact CircleMethod.intSign_eq_neg_one_of_neg (by norm_num)

/-- Every entry of `quatSign` squares to `1`. -/
@[simp] theorem quatSign_sq (j : Fin 4) : quatSign j ^ 2 = 1 := by
  exact CircleMethod.intSign_sq _

/-- Every entry of `quatSign` has unit absolute value. -/
@[simp] theorem quatSign_natAbs (j : Fin 4) : (quatSign j).natAbs = 1 := by
  fin_cases j <;> simp [quatSign_zero, quatSign_one, quatSign_two, quatSign_three]

/-- Complete quaternary Kloosterman-type sum over `(ZMod q)ˣ`:
`S(q; D, h, m, u) = ∑_{(a, q) = 1} (∏_{j=0}^3 G(q, ε_j a D_j², h_j)) e((-m a + u a⁻¹) / q)`,
realized as a specialization of `CircleMethod.diagQuadKloostermanInvSum`. -/
noncomputable def quatKloostermanSum (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) : ℂ :=
  CircleMethod.diagQuadKloostermanInvSum q (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h m u

/-- Identification of `quatKloostermanSum` with `CircleMethod.diagQuadKloostermanInvSum`. -/
theorem quatKloostermanSum_eq_diagQuadKloostermanInvSum
    (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum q D h m u =
      CircleMethod.diagQuadKloostermanInvSum q (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h m u := by
  rfl

/-- At `u = 0`, `quatKloostermanSum` coincides with `CircleMethod.diagQuadKloostermanSum`. -/
theorem quatKloostermanSum_zero_u_eq_diagQuadKloostermanSum
    (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m : ℤ) :
    quatKloostermanSum q D h m 0 =
      CircleMethod.diagQuadKloostermanSum q (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h m 0 := by
  exact CircleMethod.diagQuadKloostermanInvSum_zero_u q (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h m

/-- Definitional equality for `quatKloostermanSum`. -/
theorem quatKloostermanSum_def (q : ℕ) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum q D h m u =
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        (∏ j : Fin 4, quadGaussSum q (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) (h j)) *
          addCharZMod q (-m * (a : ℤ) + u * ((ZMod.val ((a : ZMod q)⁻¹) : ℕ) : ℤ)) := by
  rw [quatKloostermanSum, CircleMethod.diagQuadKloostermanInvSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  · congr 1
    ring

/-- At modulus `1`, `quatKloostermanSum` evaluates to `1`. -/
@[simp] theorem quatKloostermanSum_one (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum 1 D h m u = 1 := by
  exact CircleMethod.diagQuadKloostermanInvSum_one _ h m u

/-! ### 2. CRT Multiplicativity and Uniform Bounds -/

/-- General Chinese Remainder Theorem multiplicativity for `quatKloostermanSum`. -/
theorem quatKloostermanSum_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (D : Fin 4 → ℕ) (h : Fin 4 → ℤ) (m u : ℤ) :
    quatKloostermanSum (q₁ * q₂) D h m u =
      quatKloostermanSum q₁ D
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ) ^ 2) *
      quatKloostermanSum q₂ D
        (fun j ↦ h j * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ) ^ 2) := by
  exact CircleMethod.diagQuadKloostermanInvSum_mul_of_coprime hq₁ hq₂ hcop
    (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h m u

/-- Exact multiplicativity of `quatKloostermanSum` at `h = 0` and `u = 0`. -/
theorem quatKloostermanSum_zero_h_zero_u_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁)
    (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) (D : Fin 4 → ℕ) (m : ℤ) :
    quatKloostermanSum (q₁ * q₂) D 0 m 0 =
      quatKloostermanSum q₁ D 0 m 0 * quatKloostermanSum q₂ D 0 m 0 := by
  simp only [quatKloostermanSum_zero_u_eq_diagQuadKloostermanSum]
  exact CircleMethod.diagQuadKloostermanSum_zero_h_zero_u_mul_of_coprime hq₁ hq₂ hcop _ m

private lemma quatCoeff_ne_zero {D : Fin 4 → ℕ} (hD : ∀ j, Squarefree (D j)) (j : Fin 4) :
    quatSign j * (D j : ℤ) ^ 2 ≠ 0 := by
  have hDj : (D j : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hD j).ne_zero
  have hs : quatSign j ≠ 0 := fun h0 ↦ by
    have hsq := quatSign_sq j
    rw [h0] at hsq
    norm_num at hsq
  exact mul_ne_zero hs (pow_ne_zero 2 hDj)

private lemma quatCoeff_natAbs (D : Fin 4 → ℕ) (j : Fin 4) :
    (quatSign j * (D j : ℤ) ^ 2).natAbs = (D j) ^ 2 := by
  rw [Int.natAbs_mul, quatSign_natAbs, one_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- Uniform prime-power bound for `quatKloostermanSum` with squarefree `D j`. -/
theorem norm_quatKloostermanSum_prime_pow_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {D : Fin 4 → ℕ} (hD : ∀ j, Squarefree (D j)) (h : Fin 4 → ℤ) (m u : ℤ) :
    ‖quatKloostermanSum (p ^ r) D h m u‖ ≤
      (if p = 2 then (2 ^ 12 : ℝ) else 4) *
        (∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
        ((Nat.gcd (p ^ r) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have hgen := CircleMethod.norm_diagQuadKloostermanInvSum_prime_pow_le hp hr
    (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h (quatCoeff_ne_zero hD) m u
  have hconst : (if p = 2 then (64 : ℝ) else 4) ≤ (if p = 2 then (2 ^ 12 : ℝ) else 4) := by
    split_ifs <;> norm_num
  have hprod :
      (∏ j : Fin 4, (Nat.gcd (p ^ r) (quatSign j * (D j : ℤ) ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 2)) =
        ∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [quatCoeff_natAbs]
  rw [hprod] at hgen
  calc ‖quatKloostermanSum (p ^ r) D h m u‖
      ≤ (if p = 2 then (64 : ℝ) else 4) * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := hgen
    _ ≤ (if p = 2 then (2 ^ 12 : ℝ) else 4) * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
        gcongr
    _ = (if p = 2 then (2 ^ 12 : ℝ) else 4) *
          (∏ j : Fin 4, ((Nat.gcd (p ^ r) ((D j) ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd (p ^ r) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        ring

/-- Global bound for `quatKloostermanSum` with squarefree `D j`:
for every `ε > 0`, there exists `C > 0` such that for all `q ≥ 1`, squarefree `D : Fin 4 → ℕ`,
`h : Fin 4 → ℤ`, and `m u : ℤ`,
`‖quatKloostermanSum q D h m u‖ ≤ C * (∏ j, (D j : ℝ) ^ 2) * q^(11/4 + ε) * gcd(q, |m|)^(1/4)`. -/
theorem exists_norm_quatKloostermanSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (D : Fin 4 → ℕ), (∀ j, Squarefree (D j)) →
      ∀ (h : Fin 4 → ℤ) (m u : ℤ),
        ‖quatKloostermanSum q D h m u‖ ≤
          C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
            ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C, hC, hbound⟩ := CircleMethod.exists_norm_diagQuadKloostermanInvSum_le_abs hε
  refine ⟨C, hC, fun q hq D hD h m u ↦ ?_⟩
  have hgen := hbound q hq (fun j ↦ quatSign j * (D j : ℤ) ^ 2) h (quatCoeff_ne_zero hD) m u
  have hD_le :
      (∏ j : Fin 4, ((quatSign j * (D j : ℤ) ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 2)) ≤
        ∏ j : Fin 4, ((D j : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [quatCoeff_natAbs, Nat.cast_pow, ← Real.rpow_natCast (D j : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg (D j))]
    norm_num
    have hD1 : (1 : ℝ) ≤ (D j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hD j).ne_zero
    nlinarith
  calc ‖quatKloostermanSum q D h m u‖
      ≤ C * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) * ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((quatSign j * (D j : ℤ) ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := hgen
    _ ≤ C * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) * ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, ((D j : ℝ) ^ 2)) := by
        gcongr
    _ = C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
          ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        ring

end PaperLib.NumberTheory.RomanoffSumset
