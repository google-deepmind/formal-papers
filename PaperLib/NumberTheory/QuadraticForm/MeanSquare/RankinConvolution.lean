module

public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.HyperbolaEngine
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.QuadraticOrder.Field

import PaperLib.NumberTheory.QuadraticForm.MeanSquare.IdealReprBijection
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic

/-!
# Picard-Character Ideal-Norm Coefficients and Global Rankin–Selberg Convolution

This module defines the Picard-group character-weighted ideal-norm arithmetic function
`ModularForm.picCharCoeff` and its real nonnegative majorant `ModularForm.picTrivialCoeff` for a
quadratic order `O = TauCeti.QuadraticOrder.numberFieldOrder D hD` (`D % 4 = 0 ∨ D % 4 = 1`,
`[Fact (¬ IsSquare D)]`), establishes their multiplicativity and uniform majorization bounds, and
proves the exact global Rankin–Selberg convolution identity for pointwise products of two
Picard-character ideal-norm arithmetic functions under standard Lean axioms.

## Main declarations

* `ModularForm.picCharCoeff`, `ModularForm.picCharCoeff_def`, `ModularForm.picCharCoeff_apply`,
  `ModularForm.picCharCoeff_eq_zero_of_not_coprime`, `ModularForm.isMultiplicative_picCharCoeff`:
  character-weighted ideal-norm arithmetic function supported on ideals prime to the conductor,
  together with vanishing at non-coprime norms and multiplicativity.
* `ModularForm.picTrivialCoeff`, `ModularForm.picTrivialCoeff_def`,
  `ModularForm.picTrivialCoeff_apply`, `ModularForm.picTrivialCoeff_nonneg`,
  `ModularForm.picCharCoeff_one`, `ModularForm.norm_picCharCoeff_le`: real nonnegative majorant
  counting ideals of norm `n` coprime to the conductor, its identification with the trivial
  character coefficient, and the bound `‖picCharCoeff D hD χ n‖ ≤ picTrivialCoeff D hD n`.
* `ModularForm.picCharCoeff_pmul_eq_convolution`: exact global Rankin–Selberg convolution
  identity expressing `(picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)` as the Dirichlet
  convolution of `picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)` with the
  square-Möbius and finite ramified correction factors `sqMob (C₀ ∪ R₀) * ramFin R₀ ε`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace ModularForm

open TauCeti TauCeti.GlobalNumberFields TauCeti.QuadraticOrder

/-! ### 1. Picard-Character Ideal Arithmetic Function and Majorant -/

private noncomputable def picCharIdealFn (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    IdealArithmeticFunction (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  fun J ↦
    @dite ℂ ((J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
        integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
      (Classical.propDecidable _)
      (fun hJ ↦ ((χ ((numberFieldOrder D hD).picClass ⟨J, hJ⟩) : ℂˣ) : ℂ))
      (fun _ ↦ 0)

private theorem picCharIdealFn_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    picCharIdealFn D hD χ 1 = 1 := by
  have h1 : ((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰) :
      Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
      integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus :=
    one_mem _
  dsimp only [picCharIdealFn]
  rw [dite_eq_left h1]
  have hpic : (numberFieldOrder D hD).picClass
      ⟨((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰) :
        Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))), h1⟩ = 1 :=
    map_one (numberFieldOrder D hD).picClass
  rw [hpic, map_one, Units.val_one]

private theorem picCharIdealFn_mul {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ)
    (A B : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰) :
    picCharIdealFn D hD χ (A * B) = picCharIdealFn D hD χ A * picCharIdealFn D hD χ B := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have hAB_iff : ((A * B : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∈
        integralIdealsPrimeTo O.conductorModulus ↔
      ((A : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus ∧
        (B : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus) := by
    rw [mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD (A * B),
      mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD A,
      mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD B,
      Submonoid.coe_mul, map_mul, Nat.coprime_mul_iff_left]
  dsimp only [picCharIdealFn]
  by_cases hA : (A : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus
  · by_cases hB : (B : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus
    · have hAB : ((A * B : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∈
          integralIdealsPrimeTo O.conductorModulus := hAB_iff.mpr ⟨hA, hB⟩
      rw [dite_eq_left hA, dite_eq_left hB, dite_eq_left hAB]
      have hsub : (⟨((A * B : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)), hAB⟩ :
          integralIdealsPrimeTo O.conductorModulus) =
          ⟨(A : Ideal (𝓞 K)), hA⟩ * ⟨(B : Ideal (𝓞 K)), hB⟩ :=
        Subtype.ext rfl
      rw [hsub, map_mul, map_mul, Units.val_mul]
    · have hAB : ((A * B : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∉
          integralIdealsPrimeTo O.conductorModulus := fun h ↦ hB (hAB_iff.mp h).2
      rw [dite_eq_right hB, dite_eq_right hAB, mul_zero]
  · have hAB : ((A * B : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∉
        integralIdealsPrimeTo O.conductorModulus := fun h ↦ hA (hAB_iff.mp h).1
    rw [dite_eq_right hA, dite_eq_right hAB, zero_mul]

private theorem isMultiplicative_picCharIdealFn {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    (picCharIdealFn D hD χ).IsMultiplicative :=
  ⟨picCharIdealFn_one hD χ, fun _ ↦ picCharIdealFn_mul hD χ _ _⟩

private theorem picCharIdealFn_primeIdealPow {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ)
    (P : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (n : ℕ) :
    picCharIdealFn D hD χ (P.primeIdealPow n) =
      (picCharIdealFn D hD χ (P.primeIdealPow 1)) ^ n := by
  induction n with
  | zero =>
    rw [P.primeIdealPow_zero, picCharIdealFn_one, pow_zero]
  | succ k ih =>
    have hpow : P.primeIdealPow (k + 1) = P.primeIdealPow k * P.primeIdealPow 1 := by
      ext
      simp [HeightOneSpectrum.coe_primeIdealPow, pow_succ]
    rw [hpow, picCharIdealFn_mul, ih, pow_succ]

/-- Character-weighted ideal-norm arithmetic function for the quadratic order of discriminant `D`
and a Picard group character `χ : Pic O →* ℂˣ`, supported on ideals coprime to the conductor. -/
noncomputable def picCharCoeff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    ArithmeticFunction ℂ :=
  normCoeff (QuadraticAlgebra ℚ (D : ℚ) 0) (picCharIdealFn D hD χ)

/-- Function-level unfolding of `picCharCoeff`. -/
theorem picCharCoeff_def (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    ⇑(picCharCoeff D hD χ) = fun n ↦
      ∑ J ∈ Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n,
        @dite ℂ ((J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
            integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
          (Classical.propDecidable _)
          (fun hJ ↦ ((χ ((numberFieldOrder D hD).picClass ⟨J, hJ⟩) : ℂˣ) : ℂ))
          (fun _ ↦ 0) := by
  funext n
  exact normCoeff_eq_sum_absNormFiber (QuadraticAlgebra ℚ (D : ℚ) 0) (picCharIdealFn D hD χ) n

/-- Pointwise evaluation of `picCharCoeff`. -/
@[simp]
theorem picCharCoeff_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) (n : ℕ) :
    picCharCoeff D hD χ n =
      ∑ J ∈ Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n,
        @dite ℂ ((J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
            integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
          (Classical.propDecidable _)
          (fun hJ ↦ ((χ ((numberFieldOrder D hD).picClass ⟨J, hJ⟩) : ℂˣ) : ℂ))
          (fun _ ↦ 0) :=
  normCoeff_eq_sum_absNormFiber (QuadraticAlgebra ℚ (D : ℚ) 0) (picCharIdealFn D hD χ) n

/-- `picCharCoeff D hD χ n` vanishes whenever `n` is not coprime to `D.conductorPart`. -/
theorem picCharCoeff_eq_zero_of_not_coprime {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {n : ℕ} (hcop : ¬ n.Coprime D.conductorPart) :
    picCharCoeff D hD χ n = 0 := by
  rw [picCharCoeff_apply]
  refine Finset.sum_eq_zero fun J hJ ↦ ?_
  have hN : Ideal.absNorm (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = n :=
    Ideal.mem_absNormFiber.mp hJ
  have hnot : (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∉
      integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus := by
    rw [mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD J, hN]
    exact hcop
  exact dite_eq_right hnot

/-- `picCharCoeff D hD χ` is a multiplicative arithmetic function. -/
theorem isMultiplicative_picCharCoeff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    (picCharCoeff D hD χ).IsMultiplicative :=
  (isMultiplicative_picCharIdealFn hD χ).normCoeff

private theorem picCharCoeff_one_eq_ite {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (n : ℕ) :
    picCharCoeff D hD 1 n =
      if n.Coprime D.conductorPart then
        (#(Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n) : ℂ)
      else 0 := by
  by_cases hcop : n.Coprime D.conductorPart
  · rw [picCharCoeff_apply, ite_eq_left hcop]
    have hsum : ∀ J ∈ Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n,
        (@dite ℂ ((J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
            integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
          (Classical.propDecidable _)
          (fun hJ ↦ (((1 : Pic (numberFieldOrder D hD) →* ℂˣ)
            ((numberFieldOrder D hD).picClass ⟨J, hJ⟩) : ℂˣ) : ℂ))
          (fun _ ↦ 0)) = 1 := by
      intro J hJ
      have hmem : (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
          integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus := by
        rw [mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD J,
          Ideal.mem_absNormFiber.mp hJ]
        exact hcop
      rw [dite_eq_left hmem]
      simp
    rw [Finset.sum_congr rfl hsum]
    simp
  · rw [picCharCoeff_eq_zero_of_not_coprime hD 1 hcop, ite_eq_right hcop]

/-- Real nonnegative majorant counting nonzero ideals of norm `n` coprime to the conductor. -/
noncomputable def picTrivialCoeff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    ArithmeticFunction ℝ where
  toFun n := (picCharCoeff D hD 1 n).re
  map_zero' := by simp

/-- Pointwise evaluation of `picTrivialCoeff`. -/
@[simp]
theorem picTrivialCoeff_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] (n : ℕ) :
    picTrivialCoeff D hD n =
      if n.Coprime D.conductorPart then
        (#(Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n) : ℝ)
      else 0 := by
  change (picCharCoeff D hD 1 n).re = _
  rw [picCharCoeff_one_eq_ite hD n]
  split_ifs <;> simp

/-- Function-level unfolding of `picTrivialCoeff`. -/
theorem picTrivialCoeff_def (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    ⇑(picTrivialCoeff D hD) = fun n ↦
      if n.Coprime D.conductorPart then
        (#(Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n) : ℝ)
      else 0 := by
  funext n
  exact picTrivialCoeff_apply D hD n

/-- `picTrivialCoeff D hD` is nonnegative everywhere. -/
theorem picTrivialCoeff_nonneg {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (n : ℕ) : 0 ≤ picTrivialCoeff D hD n := by
  rw [picTrivialCoeff_apply]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- At the trivial character `1`, `picCharCoeff D hD 1` equals `picTrivialCoeff D hD` cast to
`ℂ`. -/
theorem picCharCoeff_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] (n : ℕ) :
    picCharCoeff D hD 1 n = (picTrivialCoeff D hD n : ℂ) := by
  rw [picCharCoeff_one_eq_ite hD n, picTrivialCoeff_apply]
  split_ifs <;> simp

private theorem norm_picChar_eq_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) (g : Pic (numberFieldOrder D hD)) :
    ‖(χ g : ℂ)‖ = 1 := by
  obtain ⟨m, hm_pos, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
  have hpow : ((χ g : ℂˣ) : ℂ) ^ m = 1 := by
    calc ((χ g : ℂˣ) : ℂ) ^ m
        = ((χ g ^ m : ℂˣ) : ℂ) := by norm_cast
      _ = ((χ (g ^ m) : ℂˣ) : ℂ) := by rw [map_pow]
      _ = 1 := by rw [hgm, map_one, Units.val_one]
  have hnorm_pow : ‖((χ g : ℂˣ) : ℂ)‖ ^ m = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp hnorm_pow

/-- Uniform majorization `‖picCharCoeff D hD χ n‖ ≤ picTrivialCoeff D hD n`. -/
theorem norm_picCharCoeff_le {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ : Pic (numberFieldOrder D hD) →* ℂˣ) (n : ℕ) :
    ‖picCharCoeff D hD χ n‖ ≤ picTrivialCoeff D hD n := by
  by_cases hcop : n.Coprime D.conductorPart
  · rw [picCharCoeff_apply, picTrivialCoeff_apply, ite_eq_left hcop]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ J ∈ Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n,
            ‖@dite ℂ ((J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
                integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
              (Classical.propDecidable _)
              (fun hJ ↦ ((χ ((numberFieldOrder D hD).picClass ⟨J, hJ⟩) : ℂˣ) : ℂ))
              (fun _ ↦ 0)‖
        ≤ ∑ _J ∈ Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun J _ ↦ ?_
          split_ifs
          · exact (norm_picChar_eq_one hD χ _).le
          · simp
      _ = (#(Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n) : ℝ) := by simp
  · rw [picCharCoeff_eq_zero_of_not_coprime hD χ hcop, picTrivialCoeff_apply, ite_eq_right hcop,
      norm_zero]

/-! ### 2. Local Prime-Power Computations and Global Rankin–Selberg Identity -/

private theorem arith_mul_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_nbij' (fun x ↦ x.1.factorization p) (fun i ↦ (p ^ i, p ^ (k - i)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxy, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, _, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.mem_divisorsAntidiagonal, ← pow_add, Nat.add_sub_of_le hik]
    exact ⟨rfl, pow_ne_zero k hp.ne_zero⟩
  · intro x hx
    obtain ⟨hxy, hpk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, hi, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    have hpi : x.1.factorization p = i := by
      rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    rw [hpi, ← hxi]
    have hx10 : x.1 ≠ 0 := by intro h0; simp [h0] at hxy; exact hpk hxy.symm
    have hx2 : x.2 = p ^ (k - i) := by
      apply mul_left_cancel₀ hx10
      rw [hxy, hxi, ← pow_add, Nat.add_sub_of_le hi]
    exact Prod.ext rfl hx2.symm
  · intro i _; rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro x hx
    obtain ⟨hxy, hpk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨i, hi, hxi⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hxy.symm⟩
    have hpi : x.1.factorization p = i := by
      rw [hxi, hp.factorization_pow, Finsupp.single_eq_same]
    have hx10 : x.1 ≠ 0 := by intro h0; simp [h0] at hxy; exact hpk hxy.symm
    have hx2 : x.2 = p ^ (k - i) := by
      apply mul_left_cancel₀ hx10
      rw [hxy, hxi, ← pow_add, Nat.add_sub_of_le hi]
    rw [hpi, hxi, hx2]

private theorem sqMob_mul_ramFin_prime_pow_of_mem_left {S R : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (ε : ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpS : p ∈ S) (hpR : p ∉ R) :
    (sqMob S * ramFin R ε) (p ^ e) = 0 := by
  rw [arith_mul_prime_pow _ _ hp e]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [Nat.sub_zero, ramFin_prime_pow R ε hp he, ite_eq_right (fun h ↦ hpR h.1), mul_zero]
  · rw [sqMob_prime_pow hS hp (Nat.one_le_iff_ne_zero.mpr hj0), ite_eq_left hpS, zero_mul]

private theorem sqMob_mul_ramFin_prime_pow_of_not_mem {S R : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (ε : ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (hpS : p ∉ S) (hpR : p ∉ R) :
    (sqMob S * ramFin R ε) (p ^ e) = if e = 0 then 1 else if e = 2 then -1 else 0 := by
  rw [arith_mul_prime_pow _ _ hp e, Finset.sum_eq_single e]
  · rw [Nat.sub_self, pow_zero, (isMultiplicative_ramFin R ε).map_one, mul_one]
    rcases eq_or_ne e 0 with rfl | he0
    · simp [(isMultiplicative_sqMob hS).map_one]
    · rw [ite_eq_right he0, sqMob_prime_pow hS hp (Nat.one_le_iff_ne_zero.mpr he0),
        ite_eq_right hpS]
  · intro j hj hje
    have hjlt : j < e := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hje
    rw [ramFin_prime_pow R ε hp (by omega), ite_eq_right (fun h ↦ hpR h.1), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self e)) h

private theorem sqMob_mul_ramFin_prime_pow_of_mem_both {S R : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (ε : ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (hpS : p ∈ S) (hpR : p ∈ R) :
    (sqMob S * ramFin R ε) (p ^ e) = if e = 0 then 1 else if e = 1 then -ε p else 0 := by
  rw [arith_mul_prime_pow _ _ hp e, Finset.sum_eq_single 0]
  · rw [pow_zero, Nat.sub_zero, (isMultiplicative_sqMob hS).map_one, one_mul]
    rcases eq_or_ne e 0 with rfl | he0
    · simp [(isMultiplicative_ramFin R ε).map_one]
    · rw [ite_eq_right he0, ramFin_prime_pow R ε hp (Nat.one_le_iff_ne_zero.mpr he0)]
      simp [hpR]
  · intro j _ hj0
    rw [sqMob_prime_pow hS hp (Nat.one_le_iff_ne_zero.mpr hj0), ite_eq_left hpS, zero_mul]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos e)) h

private theorem conv_with_sqMob_prime_pow (F G : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime)
    (hG : ∀ e, G (p ^ e) = if e = 0 then 1 else if e = 2 then -1 else 0) (k : ℕ) :
    (F * G) (p ^ k) = F (p ^ k) - (if 2 ≤ k then F (p ^ (k - 2)) else 0) := by
  rw [arith_mul_prime_pow F G hp k]
  simp_rw [hG]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    have hsplit : ∑ j ∈ range (k + 1),
          F (p ^ j) * (if k - j = 0 then (1 : ℂ) else if k - j = 2 then -1 else 0) =
        (∑ j ∈ ({k, k - 2} : Finset ℕ),
          F (p ^ j) * (if k - j = 0 then (1 : ℂ) else if k - j = 2 then -1 else 0)) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
      · intro j hj hnot
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have h0 : k - j ≠ 0 := by omega
        have h2 : k - j ≠ 2 := by omega
        simp [h0, h2]
    rw [hsplit, Finset.sum_pair (by omega : k ≠ k - 2)]
    have hsub2 : k - (k - 2) = 2 := by omega
    simp [hsub2, sub_eq_add_neg]
  · rw [ite_eq_right hk, sub_zero, Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h0 : k - j ≠ 0 := by omega
      have h2 : k - j ≠ 2 := by omega
      simp [h0, h2]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) h

private theorem conv_with_ramFin_prime_pow (F G : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime)
    (u : ℂ) (hG : ∀ e, G (p ^ e) = if e = 0 then 1 else if e = 1 then -u else 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (F * G) (p ^ k) = F (p ^ k) - u * F (p ^ (k - 1)) := by
  rw [arith_mul_prime_pow F G hp k]
  simp_rw [hG]
  have hsplit : ∑ j ∈ range (k + 1),
        F (p ^ j) * (if k - j = 0 then (1 : ℂ) else if k - j = 1 then -u else 0) =
      (∑ j ∈ ({k, k - 1} : Finset ℕ),
        F (p ^ j) * (if k - j = 0 then (1 : ℂ) else if k - j = 1 then -u else 0)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
    · intro j hj hnot
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp only [mem_insert, mem_singleton, not_or] at hnot
      have h0 : k - j ≠ 0 := by omega
      have h1 : k - j ≠ 1 := by omega
      simp [h0, h1]
  rw [hsplit, Finset.sum_pair (by omega : k ≠ k - 1)]
  have hsub1 : k - (k - 1) = 1 := by omega
  simp only [Nat.sub_self, ↓reduceIte, mul_one, hsub1, one_ne_zero]
  ring

private theorem sum_range_even_indicator (r : ℕ) :
    (∑ j ∈ range (2 * r + 1), if Even j then (1 : ℂ) else 0) = ((r + 1 : ℕ) : ℂ) := by
  induction r with
  | zero =>
    rw [mul_zero, zero_add, Finset.sum_range_one]
    simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have h2 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    simp [h1, h2]

private theorem eq_of_prime_sq_eq_span {D : ℤ} [Fact (¬ IsSquare D)] {p : ℕ}
    {𝔭 𝔮 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) (h𝔮 : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    (h𝔭_sq : 𝔭 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (h𝔮_sq : 𝔮 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :
    𝔭 = 𝔮 := by
  have hdvd : 𝔭 ∣ 𝔮 ^ 2 := by
    rw [h𝔮_sq, ← h𝔭_sq, sq]
    exact dvd_mul_right 𝔭 𝔭
  have hdvd1 : 𝔭 ∣ 𝔮 := (Ideal.prime_of_isPrime h𝔭0 h𝔭).dvd_of_dvd_pow hdvd
  exact ((h𝔮.isMaximal h𝔮0).eq_of_le h𝔭.ne_top (Ideal.le_of_dvd hdvd1)).symm

private theorem picCharCoeff_prime_pow_of_split {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {p : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart)
    {𝔭₁ 𝔭₂ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h₁ : 𝔭₁.IsPrime) (h₂ : 𝔭₂.IsPrime) (hne : 𝔭₁ ≠ 𝔭₂)
    (hmul : 𝔭₁ * 𝔭₂ = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (hN₁ : Ideal.absNorm 𝔭₁ = p) (hN₂ : Ideal.absNorm 𝔭₂ = p)
    (hmem₁ : 𝔭₁ ∈ integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
    (η : Pic (numberFieldOrder D hD) →* ℂˣ) (j : ℕ) :
    picCharCoeff D hD η (p ^ j) =
      chebyshevRankinSum ((η ((numberFieldOrder D hD).picClass ⟨𝔭₁, hmem₁⟩) : ℂˣ) : ℂ) j := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have h₁0 : 𝔭₁ ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN₁, h0, Ideal.absNorm_bot])
  have h₂0 : 𝔭₂ ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN₂, h0, Ideal.absNorm_bot])
  have hmem₂ : 𝔭₂ ∈ integralIdealsPrimeTo O.conductorModulus := by
    have hcop : Nat.Coprime p D.conductorPart := hp.coprime_iff_not_dvd.mpr hpc
    exact (mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD
      ⟨𝔭₂, mem_nonZeroDivisors_iff_ne_zero.mpr h₂0⟩).mpr (by simpa [hN₂] using hcop)
  let P₁ : HeightOneSpectrum (𝓞 K) := ⟨𝔭₁, h₁, h₁0⟩
  let P₂ : HeightOneSpectrum (𝓞 K) := ⟨𝔭₂, h₂, h₂0⟩
  have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg HeightOneSpectrum.asIdeal h)
  have hcover : ∀ Q : HeightOneSpectrum (𝓞 K),
      (p : 𝓞 K) ∈ Q.asIdeal → Q ∈ ({P₁, P₂} : Finset _) := by
    intro Q hQ
    have hdvd : Q.asIdeal ∣ 𝔭₁ * 𝔭₂ := by
      rw [hmul, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hQ
    rcases (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime).dvd_or_dvd hdvd with h | h
    · exact mem_insert.mpr (Or.inl (HeightOneSpectrum.ext
        ((h₁.isMaximal h₁0).eq_of_le Q.isPrime.ne_top (Ideal.le_of_dvd h)).symm))
    · exact mem_insert_of_mem (mem_singleton.mpr (HeightOneSpectrum.ext
        ((h₂.isMaximal h₂0).eq_of_le Q.isPrime.ne_top (Ideal.le_of_dvd h)).symm))
  have hg_mul : O.picClass ⟨𝔭₁, hmem₁⟩ * O.picClass ⟨𝔭₂, hmem₂⟩ = 1 := by
    rw [← map_mul]
    have hsub : (⟨𝔭₁, hmem₁⟩ * ⟨𝔭₂, hmem₂⟩ : integralIdealsPrimeTo O.conductorModulus) =
        ⟨Ideal.span {(p : 𝓞 K)},
          span_natPrime_mem_integralIdealsPrimeTo_conductorModulus hD hp hpc⟩ :=
      Subtype.ext hmul
    rw [hsub]
    exact picClass_span_natPrime hD hp hpc
  have hg₂ : O.picClass ⟨𝔭₂, hmem₂⟩ = (O.picClass ⟨𝔭₁, hmem₁⟩)⁻¹ :=
    eq_inv_of_mul_eq_one_right hg_mul
  have hfP₁ : picCharIdealFn D hD η (P₁.primeIdealPow 1) =
      ((η (O.picClass ⟨𝔭₁, hmem₁⟩) : ℂˣ) : ℂ) := by
    have hcoe : ((P₁.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 𝔭₁ := by
      simp [P₁, HeightOneSpectrum.coe_primeIdealPow]
    dsimp only [picCharIdealFn]
    rw [dite_eq_left (hcoe.symm ▸ hmem₁)]
    have hsub : (⟨((P₁.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)),
        hcoe.symm ▸ hmem₁⟩ : integralIdealsPrimeTo O.conductorModulus) = ⟨𝔭₁, hmem₁⟩ :=
      Subtype.ext hcoe
    rw [hsub]
  have hfP₂ : picCharIdealFn D hD η (P₂.primeIdealPow 1) =
      (((η (O.picClass ⟨𝔭₁, hmem₁⟩) : ℂˣ) : ℂ))⁻¹ := by
    have hcoe : ((P₂.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 𝔭₂ := by
      simp [P₂, HeightOneSpectrum.coe_primeIdealPow]
    dsimp only [picCharIdealFn]
    rw [dite_eq_left (hcoe.symm ▸ hmem₂)]
    have hsub : (⟨((P₂.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)),
        hcoe.symm ▸ hmem₂⟩ : integralIdealsPrimeTo O.conductorModulus) = ⟨𝔭₂, hmem₂⟩ :=
      Subtype.ext hcoe
    rw [hsub, hg₂, map_inv, Units.val_inv_eq_inv_val]
  change normCoeff K (picCharIdealFn D hD η) (p ^ j) = _
  rw [IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    (isMultiplicative_picCharIdealFn hD η) hp {P₁, P₂} hcover j,
    Finset.prod_pair hPne, arith_mul_prime_pow _ _ hp j, chebyshevRankinSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Ideal.absNorm P₁.asIdeal = p := hN₁
  have h2 : Ideal.absNorm P₂.asIdeal = p := hN₂
  rw [← h1, IdealArithmeticFunction.localArithmeticFactor_apply_pow,
    picCharIdealFn_primeIdealPow, hfP₁, h1,
    ← h2, IdealArithmeticFunction.localArithmeticFactor_apply_pow,
    picCharIdealFn_primeIdealPow, hfP₂]

private theorem picCharCoeff_prime_pow_of_inert {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {p : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart)
    (hprime : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}).IsPrime)
    (hN : Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p ^ 2)
    (η : Pic (numberFieldOrder D hD) →* ℂˣ) (j : ℕ) :
    picCharCoeff D hD η (p ^ j) = if Even j then 1 else 0 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have hP0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := fun h0 ↦
    hp.ne_zero (eq_zero_of_pow_eq_zero (by rw [← hN, h0, Ideal.absNorm_bot]))
  let P : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {(p : 𝓞 K)}, hprime, hP0⟩
  have hcover : ∀ Q : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ Q.asIdeal → Q = P := by
    intro Q hQ
    have hle : Ideal.span {(p : 𝓞 K)} ≤ Q.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hQ
    exact HeightOneSpectrum.ext ((hprime.isMaximal hP0).eq_of_le Q.isPrime.ne_top hle).symm
  change normCoeff K (picCharIdealFn D hD η) (p ^ j) = _
  rw [IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_localArithmeticFactor
    (isMultiplicative_picCharIdealFn hD η) hp P hcover j]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
  · rw [ite_eq_left ⟨m, rfl⟩, ← two_mul, pow_mul]
    have hPnorm : Ideal.absNorm P.asIdeal = p ^ 2 := hN
    rw [← hPnorm, IdealArithmeticFunction.localArithmeticFactor_apply_pow,
      picCharIdealFn_primeIdealPow]
    have hmem : Ideal.span {(p : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus :=
      span_natPrime_mem_integralIdealsPrimeTo_conductorModulus hD hp hpc
    have hcoe : ((P.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      simp [P, HeightOneSpectrum.coe_primeIdealPow]
    have hf1 : picCharIdealFn D hD η (P.primeIdealPow 1) = 1 := by
      dsimp only [picCharIdealFn]
      rw [dite_eq_left (hcoe.symm ▸ hmem)]
      have hsub : (⟨((P.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)),
          hcoe.symm ▸ hmem⟩ : integralIdealsPrimeTo O.conductorModulus) =
          ⟨Ideal.span {(p : 𝓞 K)}, hmem⟩ :=
        Subtype.ext hcoe
      rw [hsub, picClass_span_natPrime hD hp hpc, map_one, Units.val_one]
    rw [hf1, one_pow]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    refine IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ P ?_
    rintro ⟨n, hn⟩
    have hPnorm : Ideal.absNorm P.asIdeal = p ^ 2 := hN
    rw [hPnorm, ← pow_mul, (Nat.pow_right_injective hp.two_le).eq_iff] at hn
    exact Nat.not_even_iff_odd.mpr hodd ⟨n, by omega⟩

private theorem picCharCoeff_prime_pow_of_ramified {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {p : ℕ} (hp : p.Prime)
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔭 : 𝔭.IsPrime) (hsq : 𝔭 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (hN : Ideal.absNorm 𝔭 = p)
    (hmem : 𝔭 ∈ integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus)
    (η : Pic (numberFieldOrder D hD) →* ℂˣ) (j : ℕ) :
    picCharCoeff D hD η (p ^ j) =
      ((η ((numberFieldOrder D hD).picClass ⟨𝔭, hmem⟩) : ℂˣ) : ℂ) ^ j := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN, h0, Ideal.absNorm_bot])
  let P : HeightOneSpectrum (𝓞 K) := ⟨𝔭, h𝔭, h𝔭0⟩
  have hcover : ∀ Q : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ Q.asIdeal → Q = P := by
    intro Q hQ
    have hdvd : Q.asIdeal ∣ 𝔭 ^ 2 := by
      rw [hsq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hQ
    have hdvd1 : Q.asIdeal ∣ 𝔭 := (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime).dvd_of_dvd_pow hdvd
    exact HeightOneSpectrum.ext
      ((h𝔭.isMaximal h𝔭0).eq_of_le Q.isPrime.ne_top (Ideal.le_of_dvd hdvd1)).symm
  change normCoeff K (picCharIdealFn D hD η) (p ^ j) = _
  rw [IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_localArithmeticFactor
    (isMultiplicative_picCharIdealFn hD η) hp P hcover j]
  have hPnorm : Ideal.absNorm P.asIdeal = p := hN
  rw [← hPnorm, IdealArithmeticFunction.localArithmeticFactor_apply_pow,
    picCharIdealFn_primeIdealPow]
  have hcoe : ((P.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 𝔭 := by
    simp [P, HeightOneSpectrum.coe_primeIdealPow]
  have hf1 : picCharIdealFn D hD η (P.primeIdealPow 1) =
      ((η (O.picClass ⟨𝔭, hmem⟩) : ℂˣ) : ℂ) := by
    dsimp only [picCharIdealFn]
    rw [dite_eq_left (hcoe.symm ▸ hmem)]
    have hsub : (⟨((P.primeIdealPow 1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)),
        hcoe.symm ▸ hmem⟩ : integralIdealsPrimeTo O.conductorModulus) = ⟨𝔭, hmem⟩ :=
      Subtype.ext hcoe
    rw [hsub]
  rw [hf1]

private noncomputable def ramWeight {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ) (p : ℕ) : ℂ :=
  @dite ℂ
    (p.Prime ∧ ¬ p ∣ D.conductorPart ∧
      ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        𝔭.IsPrime ∧ 𝔭 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ∧
        Ideal.absNorm 𝔭 = p)
    (Classical.propDecidable _)
    (fun h ↦
      (((χ * ψ) ((numberFieldOrder D hD).picClass
        ⟨h.2.2.choose, by
          have hN := h.2.2.choose_spec.2.2
          have hne : h.2.2.choose ≠ ⊥ := fun h0 ↦ h.1.ne_zero (by rw [← hN, h0, Ideal.absNorm_bot])
          have hcop : Nat.Coprime p D.conductorPart := h.1.coprime_iff_not_dvd.mpr h.2.1
          exact (mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD
            ⟨h.2.2.choose, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩).mpr
            (by simpa [hN] using hcop)⟩) : ℂˣ) : ℂ))
    (fun _ ↦ 1)

private theorem ramWeight_eq_one_of_mul_eq_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ}
    (h1 : χ * ψ = 1) (p : ℕ) :
    ramWeight hD χ ψ p = 1 := by
  dsimp only [ramWeight]
  split_ifs
  · rw [h1]; simp
  · rfl

private theorem ramWeight_eq_of_ramified {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {p : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart)
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔭 : 𝔭.IsPrime) (hsq : 𝔭 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (hN : Ideal.absNorm 𝔭 = p)
    (hmem : 𝔭 ∈ integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus) :
    ramWeight hD χ ψ p = (((χ * ψ) ((numberFieldOrder D hD).picClass ⟨𝔭, hmem⟩) : ℂˣ) : ℂ) := by
  have hram : p.Prime ∧ ¬ p ∣ D.conductorPart ∧
      ∃ 𝔮 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        𝔮.IsPrime ∧ 𝔮 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ∧
        Ideal.absNorm 𝔮 = p :=
    ⟨hp, hpc, 𝔭, h𝔭, hsq, hN⟩
  dsimp only [ramWeight]
  rw [dite_eq_left hram]
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN, h0, Ideal.absNorm_bot])
  have hN' := hram.2.2.choose_spec.2.2
  have h0' : hram.2.2.choose ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN', h0, Ideal.absNorm_bot])
  have hchoose_eq : hram.2.2.choose = 𝔭 :=
    eq_of_prime_sq_eq_span hram.2.2.choose_spec.1 h0' h𝔭 h𝔭0 hram.2.2.choose_spec.2.1 hsq
  have hsub : (⟨hram.2.2.choose, hchoose_eq.symm ▸ hmem⟩ :
      integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus) = ⟨𝔭, hmem⟩ :=
    Subtype.ext hchoose_eq
  rw [hsub]

private theorem pmul_prime_pow_of_dvd_conductor {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {S₀ R₀ : Finset ℕ} (hS₀ : ∀ q ∈ S₀, q.Prime) (ε : ℕ → ℂ)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpc : p ∣ D.conductorPart)
    (hpS : p ∈ S₀) (hpR : p ∉ R₀) :
    ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)) (p ^ k) =
      ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
        (sqMob S₀ * ramFin R₀ ε)) (p ^ k) := by
  have hnotcop : ∀ {j : ℕ}, 1 ≤ j → ¬ (p ^ j).Coprime D.conductorPart := by
    intro j hj hcop
    have hd : p ∣ (p ^ j).gcd D.conductorPart := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpc
    rw [hcop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hL0 : ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)) (p ^ k) = 0 := by
    simp [picCharCoeff_eq_zero_of_not_coprime hD χ (hnotcop hk)]
  have hF0 : (picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) (p ^ k) = 0 := by
    rw [arith_mul_prime_pow _ _ hp k]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Nat.sub_zero, picCharCoeff_eq_zero_of_not_coprime hD (χ * ψ) (hnotcop hk), mul_zero]
    · rw [picCharCoeff_eq_zero_of_not_coprime hD (χ * ψ⁻¹)
        (hnotcop (Nat.one_le_iff_ne_zero.mpr hj0)), zero_mul]
  have hR0 : ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
      (sqMob S₀ * ramFin R₀ ε)) (p ^ k) = 0 := by
    rw [arith_mul_prime_pow _ _ hp k, Finset.sum_eq_single k]
    · rw [hF0, zero_mul]
    · intro j hj hjk
      have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
      rw [sqMob_mul_ramFin_prime_pow_of_mem_left hS₀ ε hp (by omega) hpS hpR, mul_zero]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) h
  rw [hL0, hR0]

private theorem pmul_prime_pow_of_split {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {S₀ R₀ : Finset ℕ} (hS₀ : ∀ q ∈ S₀, q.Prime) (ε : ℕ → ℂ)
    {p k : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart)
    (hpS : p ∉ S₀) (hpR : p ∉ R₀)
    {𝔭₁ 𝔭₂ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h₁ : 𝔭₁.IsPrime) (h₂ : 𝔭₂.IsPrime) (hne : 𝔭₁ ≠ 𝔭₂)
    (hmul : 𝔭₁ * 𝔭₂ = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (hN₁ : Ideal.absNorm 𝔭₁ = p) (hN₂ : Ideal.absNorm 𝔭₂ = p) :
    ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)) (p ^ k) =
      ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
        (sqMob S₀ * ramFin R₀ ε)) (p ^ k) := by
  let O := numberFieldOrder D hD
  have h₁0 : 𝔭₁ ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN₁, h0, Ideal.absNorm_bot])
  have hmem₁ : 𝔭₁ ∈ integralIdealsPrimeTo O.conductorModulus := by
    have hcop : Nat.Coprime p D.conductorPart := hp.coprime_iff_not_dvd.mpr hpc
    exact (mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD
      ⟨𝔭₁, mem_nonZeroDivisors_iff_ne_zero.mpr h₁0⟩).mpr (by simpa [hN₁] using hcop)
  set g₁ : Pic O := O.picClass ⟨𝔭₁, hmem₁⟩
  set α : ℂ := ((χ g₁ : ℂˣ) : ℂ)
  set β : ℂ := ((ψ g₁ : ℂˣ) : ℂ)
  have hα : α ≠ 0 := Units.ne_zero _
  have hβ : β ≠ 0 := Units.ne_zero _
  have hval : ∀ (η : Pic O →* ℂˣ) (j : ℕ),
      picCharCoeff D hD η (p ^ j) = chebyshevRankinSum ((η g₁ : ℂˣ) : ℂ) j :=
    fun η j ↦ picCharCoeff_prime_pow_of_split hD hp hpc h₁ h₂ hne hmul hN₁ hN₂ hmem₁ η j
  set F : ArithmeticFunction ℂ := picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)
  set G : ArithmeticFunction ℂ := sqMob S₀ * ramFin R₀ ε
  have hF_eval : ∀ m : ℕ, F (p ^ m) =
      ∑ j ∈ range (m + 1),
        chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (m - j) := by
    intro m
    rw [arith_mul_prime_pow _ _ hp m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hval (χ * ψ⁻¹) j, hval (χ * ψ) (m - j)]
    have hsub : (((χ * ψ⁻¹) g₁ : ℂˣ) : ℂ) = α * β⁻¹ := by
      simp [α, β, Units.val_inv_eq_inv_val]
    have hadd : (((χ * ψ) g₁ : ℂˣ) : ℂ) = α * β := by simp [α, β]
    rw [hsub, hadd]
  have hG : ∀ e, G (p ^ e) = if e = 0 then 1 else if e = 2 then -1 else 0 :=
    fun e ↦ sqMob_mul_ramFin_prime_pow_of_not_mem hS₀ ε hp hpS hpR
  rw [ArithmeticFunction.pmul_apply, hval χ k, hval ψ k,
    conv_with_sqMob_prime_pow F G hp hG k, hF_eval k, chebyshevRankinSum_mul_eq hα hβ k]
  congr 1
  split_ifs with hk2
  · rw [hF_eval (k - 2), show k - 2 + 1 = k - 1 by omega]
  · rfl

private theorem pmul_prime_pow_of_inert {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {S₀ R₀ : Finset ℕ} (hS₀ : ∀ q ∈ S₀, q.Prime) (ε : ℕ → ℂ)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpc : ¬ p ∣ D.conductorPart)
    (hpS : p ∉ S₀) (hpR : p ∉ R₀)
    (hprime : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}).IsPrime)
    (hN : Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p ^ 2) :
    ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)) (p ^ k) =
      ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
        (sqMob S₀ * ramFin R₀ ε)) (p ^ k) := by
  let O := numberFieldOrder D hD
  have hval : ∀ (η : Pic O →* ℂˣ) (j : ℕ),
      picCharCoeff D hD η (p ^ j) = if Even j then 1 else 0 :=
    fun η j ↦ picCharCoeff_prime_pow_of_inert hD hp hpc hprime hN η j
  set F : ArithmeticFunction ℂ := picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)
  set G : ArithmeticFunction ℂ := sqMob S₀ * ramFin R₀ ε
  have hF_even : ∀ r : ℕ, F (p ^ (2 * r)) = ((r + 1 : ℕ) : ℂ) := by
    intro r
    rw [arith_mul_prime_pow _ _ hp (2 * r)]
    have hterm : ∀ j ∈ range (2 * r + 1),
        picCharCoeff D hD (χ * ψ⁻¹) (p ^ j) * picCharCoeff D hD (χ * ψ) (p ^ (2 * r - j)) =
          if Even j then (1 : ℂ) else 0 := by
      intro j hj
      have hjle : j ≤ 2 * r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [hval (χ * ψ⁻¹) j, hval (χ * ψ) (2 * r - j)]
      by_cases he : Even j
      · obtain ⟨t, rfl⟩ := he
        have he2 : Even (2 * r - (t + t)) := ⟨r - t, by omega⟩
        simp [Even.add_self, he2]
      · simp [he]
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_even_indicator r
  have hF_odd : ∀ {m : ℕ}, Odd m → F (p ^ m) = 0 := by
    intro m hm
    rw [arith_mul_prime_pow _ _ hp m]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hval (χ * ψ⁻¹) j, hval (χ * ψ) (m - j)]
    by_cases he : Even j
    · obtain ⟨t, rfl⟩ := he
      obtain ⟨s, rfl⟩ := hm
      have hne : ¬ Even (2 * s + 1 - (t + t)) := by
        rw [Nat.not_even_iff_odd]; exact ⟨s - t, by omega⟩
      simp [hne]
    · simp [he]
  have hG : ∀ e, G (p ^ e) = if e = 0 then 1 else if e = 2 then -1 else 0 :=
    fun e ↦ sqMob_mul_ramFin_prime_pow_of_not_mem hS₀ ε hp hpS hpR
  rw [ArithmeticFunction.pmul_apply, hval χ k, hval ψ k,
    conv_with_sqMob_prime_pow F G hp hG k]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have h2 : 2 ≤ (r + 1) + (r + 1) := by omega
    rw [ite_eq_left ⟨r + 1, rfl⟩, ite_eq_left h2,
      show (r + 1) + (r + 1) = 2 * (r + 1) by omega,
      show 2 * (r + 1) - 2 = 2 * r by omega, hF_even (r + 1), hF_even r]
    push_cast; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hF_odd hodd]
    split_ifs with hk2
    · obtain ⟨s, rfl⟩ := hodd
      have hodd2 : Odd (2 * s + 1 - 2) := ⟨s - 1, by omega⟩
      rw [hF_odd hodd2]; simp
    · simp

private theorem pmul_prime_pow_of_ramified {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ)
    {S₀ R₀ : Finset ℕ} (hS₀ : ∀ q ∈ S₀, q.Prime)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpc : ¬ p ∣ D.conductorPart)
    (hpS : p ∈ S₀) (hpR : p ∈ R₀)
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔭 : 𝔭.IsPrime) (hsq : 𝔭 ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))})
    (hN : Ideal.absNorm 𝔭 = p) :
    ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)) (p ^ k) =
      ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
        (sqMob S₀ * ramFin R₀ (ramWeight hD χ ψ))) (p ^ k) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hN, h0, Ideal.absNorm_bot])
  have hmem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus := by
    have hcop : Nat.Coprime p D.conductorPart := hp.coprime_iff_not_dvd.mpr hpc
    exact (mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hD
      ⟨𝔭, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭0⟩).mpr (by simpa [hN] using hcop)
  set g : Pic O := O.picClass ⟨𝔭, hmem⟩
  have hg_sq : g ^ 2 = 1 := by
    rw [← map_pow]
    have hsub : (⟨𝔭, hmem⟩ ^ 2 : integralIdealsPrimeTo O.conductorModulus) =
        ⟨Ideal.span {(p : 𝓞 K)},
          span_natPrime_mem_integralIdealsPrimeTo_conductorModulus hD hp hpc⟩ :=
      Subtype.ext hsq
    rw [hsub]
    exact picClass_span_natPrime hD hp hpc
  have hg_inv : g⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one, ← sq]; exact hg_sq
  set u : ℂ := ramWeight hD χ ψ p
  have hu_eq : u = (((χ * ψ) g : ℂˣ) : ℂ) :=
    ramWeight_eq_of_ramified hD χ ψ hp hpc h𝔭 hsq hN hmem
  have hval : ∀ (η : Pic O →* ℂˣ) (j : ℕ),
      picCharCoeff D hD η (p ^ j) = ((η g : ℂˣ) : ℂ) ^ j :=
    fun η j ↦ picCharCoeff_prime_pow_of_ramified hD hp h𝔭 hsq hN hmem η j
  have hsub_eq : (((χ * ψ⁻¹) g : ℂˣ) : ℂ) = u := by
    rw [hu_eq]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    have hψ_inv : ((ψ g : ℂˣ) : ℂ)⁻¹ = ((ψ g : ℂˣ) : ℂ) := by
      rw [← Units.val_inv_eq_inv_val, ← map_inv, hg_inv]
    rw [hψ_inv]
  set F : ArithmeticFunction ℂ := picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)
  set G : ArithmeticFunction ℂ := sqMob S₀ * ramFin R₀ (ramWeight hD χ ψ)
  have hF_eval : ∀ m : ℕ, F (p ^ m) = ((m + 1 : ℕ) : ℂ) * u ^ m := by
    intro m
    rw [arith_mul_prime_pow _ _ hp m]
    have hterm : ∀ j ∈ range (m + 1),
        picCharCoeff D hD (χ * ψ⁻¹) (p ^ j) * picCharCoeff D hD (χ * ψ) (p ^ (m - j)) =
          u ^ m := by
      intro j hj
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [hval (χ * ψ⁻¹) j, hval (χ * ψ) (m - j), hsub_eq, ← hu_eq, ← pow_add,
        Nat.add_sub_of_le hjle]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hG : ∀ e, G (p ^ e) = if e = 0 then 1 else if e = 1 then -u else 0 :=
    fun e ↦ sqMob_mul_ramFin_prime_pow_of_mem_both hS₀ _ hp hpS hpR
  rw [ArithmeticFunction.pmul_apply, hval χ k, hval ψ k,
    conv_with_ramFin_prime_pow F G hp u hG hk, hF_eval k, hF_eval (k - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, ← mul_pow]
  have hmul_u : ((χ g : ℂˣ) : ℂ) * ((ψ g : ℂˣ) : ℂ) = u := by
    rw [hu_eq]; simp
  rw [hmul_u]
  push_cast
  rw [pow_succ']
  ring

/-- Exact global Rankin–Selberg convolution identity for pointwise products of Picard-character
ideal-norm functions on a quadratic order of discriminant `D`. -/
theorem picCharCoeff_pmul_eq_convolution {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)]
    (χ ψ : Pic (numberFieldOrder D hD) →* ℂˣ) :
    ∃ ε : ℕ → ℂ,
      (χ * ψ = 1 → ∀ p, ε p = 1) ∧
      (picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ) =
        (picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
          (sqMob (D.conductorPart.primeFactors ∪
              (D.fundamentalDiscrPart.natAbs.primeFactors \ D.conductorPart.primeFactors)) *
            ramFin (D.fundamentalDiscrPart.natAbs.primeFactors \
              D.conductorPart.primeFactors) ε) := by
  set C₀ : Finset ℕ := D.conductorPart.primeFactors
  set R₀ : Finset ℕ := D.fundamentalDiscrPart.natAbs.primeFactors \ C₀
  set S₀ : Finset ℕ := C₀ ∪ R₀
  have hD0 : D ≠ 0 := ne_zero_of_fact_not_isSquare D
  have hc0 : D.conductorPart ≠ 0 :=
    Int.conductorPart_ne_zero (Int.isQuadraticDiscr_iff.mpr hD) hD0
  have hD₀0 : D.fundamentalDiscrPart ≠ 0 := Int.fundamentalDiscrPart_ne_zero hD0
  have hS₀ : ∀ q ∈ S₀, q.Prime := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  refine ⟨ramWeight hD χ ψ, fun h1 p ↦ ramWeight_eq_one_of_mul_eq_one hD h1 p, ?_⟩
  have hL_mult : ((picCharCoeff D hD χ).pmul (picCharCoeff D hD ψ)).IsMultiplicative :=
    (isMultiplicative_picCharCoeff hD χ).pmul (isMultiplicative_picCharCoeff hD ψ)
  have hR_mult :
      ((picCharCoeff D hD (χ * ψ⁻¹) * picCharCoeff D hD (χ * ψ)) *
        (sqMob S₀ * ramFin R₀ (ramWeight hD χ ψ))).IsMultiplicative :=
    ((isMultiplicative_picCharCoeff hD (χ * ψ⁻¹)).mul
      (isMultiplicative_picCharCoeff hD (χ * ψ))).mul
      ((isMultiplicative_sqMob hS₀).mul (isMultiplicative_ramFin R₀ (ramWeight hD χ ψ)))
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hL_mult _ hR_mult]
  intro p k hp
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hL_mult.map_one, hR_mult.map_one]
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hpC_iff : p ∈ C₀ ↔ p ∣ D.conductorPart :=
    (Nat.mem_primeFactors_of_ne_zero hc0).trans (and_iff_right hp)
  have hpD0_iff : p ∈ D.fundamentalDiscrPart.natAbs.primeFactors ↔
      (p : ℤ) ∣ D.fundamentalDiscrPart := by
    rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr hD₀0), and_iff_right hp,
      Int.natCast_dvd]
  by_cases hpc : p ∣ D.conductorPart
  · have hpC : p ∈ C₀ := hpC_iff.mpr hpc
    exact pmul_prime_pow_of_dvd_conductor hD χ ψ hS₀ (ramWeight hD χ ψ) hp hk hpc
      (mem_union_left _ hpC) (fun h ↦ (mem_sdiff.mp h).2 hpC)
  · have hpC : p ∉ C₀ := fun h ↦ hpc (hpC_iff.mp h)
    rcases quadratic_prime_splitting_cases hD hp with
      ⟨𝔭₁, 𝔭₂, h₁, h₂, hne, hmul, hN₁, hN₂, hndvd⟩ |
      ⟨hprime, hN, hndvd⟩ |
      ⟨𝔭, h𝔭, hsq, hN, hdvd⟩
    · have hpR : p ∉ R₀ := fun h ↦ hndvd (hpD0_iff.mp (mem_sdiff.mp h).1)
      have hpS : p ∉ S₀ := fun h ↦ (mem_union.mp h).elim hpC hpR
      exact pmul_prime_pow_of_split hD χ ψ hS₀ (ramWeight hD χ ψ) hp hpc hpS hpR
        h₁ h₂ hne hmul hN₁ hN₂
    · have hpR : p ∉ R₀ := fun h ↦ hndvd (hpD0_iff.mp (mem_sdiff.mp h).1)
      have hpS : p ∉ S₀ := fun h ↦ (mem_union.mp h).elim hpC hpR
      exact pmul_prime_pow_of_inert hD χ ψ hS₀ (ramWeight hD χ ψ) hp hk hpc hpS hpR hprime hN
    · have hpR : p ∈ R₀ := mem_sdiff.mpr ⟨hpD0_iff.mpr hdvd, hpC⟩
      exact pmul_prime_pow_of_ramified hD χ ψ hS₀ hp hk hpc (mem_union_right _ hpR) hpR
        h𝔭 hsq hN

end ModularForm
