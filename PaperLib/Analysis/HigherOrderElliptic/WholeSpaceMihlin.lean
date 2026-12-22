/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Space Mihlin–Hörmander Multipliers and Constant-Coefficient Elliptic Resolvents

This module establishes scale-invariant Mihlin–Hörmander multiplier bounds for constant-coefficient
strongly elliptic resolvent and Bessel-derivative symbols on `EuclideanSpace ℝ (Fin N)`, packages
the bounded `L^r` Fourier multiplier operator `mihlinLpCLM` (`1 < r < ∞`), proves the complex
Calderón Sobolev–Bessel equivalence `memSobolev_natCast_iff_exists_complexWkp`, and constructs the
whole-space constant-coefficient strongly elliptic resolvent `wholeSpaceConstResolvent` with its
two-sided inverse identities, scale-invariant derivative bounds, and Schwartz compatibility.
Everything is proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal SchwartzMap Topology

/-! ### 1. Constant-Coefficient Strongly Elliptic Symbols and Mihlin Derivative Bounds -/

section ConstSymbols

variable {N : ℕ}

/-- Constant-coefficient top-order principal symbol `∑_{|α| = 2m} c_α ξ^α` on `ℝ^N`. -/
def constPrincipalSymbol (m : ℕ) (c : MultiIndex N → ℂ) (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ α ∈ multiIndicesEq N (2 * m), c α * (monomialSymbol α ξ : ℂ)

theorem constPrincipalSymbol_def (m : ℕ) (c : MultiIndex N → ℂ) (ξ : EuclideanSpace ℝ (Fin N)) :
    constPrincipalSymbol m c ξ = ∑ α ∈ multiIndicesEq N (2 * m), c α * (monomialSymbol α ξ : ℂ) :=
  by rfl

theorem constPrincipalSymbol_eq_principalSymbol_const (m : ℕ) (c : MultiIndex N → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    constPrincipalSymbol m c ξ = principalSymbol m (fun α _ ↦ c α) x ξ := by
  rw [constPrincipalSymbol_def, principalSymbol_def]

theorem constPrincipalSymbol_smul (m : ℕ) (c : MultiIndex N → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    constPrincipalSymbol m c (t • ξ) = (t : ℂ) ^ (2 * m) * constPrincipalSymbol m c ξ := by
  rw [constPrincipalSymbol_eq_principalSymbol_const (x := 0),
    constPrincipalSymbol_eq_principalSymbol_const (x := 0), principalSymbol_smul_right]

/-- Strong ellipticity of a constant-coefficient top-order symbol of order `2m`. -/
def IsStronglyEllipticConst (m : ℕ) (c : MultiIndex N → ℂ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ (2 * m) ≤ (constPrincipalSymbol m c ξ).re

theorem isStronglyEllipticConst_def (m : ℕ) (c : MultiIndex N → ℂ) :
    IsStronglyEllipticConst m c ↔ ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam * ‖ξ‖ ^ (2 * m) ≤ (constPrincipalSymbol m c ξ).re := by rfl

@[simp] theorem isStronglyEllipticConst_iff (m : ℕ) (c : MultiIndex N → ℂ) :
    IsStronglyEllipticConst m c ↔ ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam * ‖ξ‖ ^ (2 * m) ≤ (constPrincipalSymbol m c ξ).re := by rfl

/-- Resolvent denominator symbol `(2π)^{2m} P_{2m}(ξ) + μ^{2m}`. -/
def ellipticResDenom (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (2 * m)) * constPrincipalSymbol m c ξ + (μ : ℂ) ^ (2 * m)

theorem ellipticResDenom_def (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ellipticResDenom m c μ ξ =
      ((2 * Real.pi : ℂ) ^ (2 * m)) * constPrincipalSymbol m c ξ + (μ : ℂ) ^ (2 * m) := by rfl

theorem ellipticResDenom_scaling (m : ℕ) (c : MultiIndex N → ℂ) {μ : ℝ} (hμ : μ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    ellipticResDenom m c μ ξ = (μ : ℂ) ^ (2 * m) * ellipticResDenom m c 1 (μ⁻¹ • ξ) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
  rw [ellipticResDenom_def, ellipticResDenom_def, constPrincipalSymbol_smul]
  push_cast; rw [inv_pow]; field_simp [hμc]; ring

theorem ellipticResDenom_ne_zero {m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (ξ : EuclideanSpace ℝ (Fin N)) :
    ellipticResDenom m c μ ξ ≠ 0 := by
  obtain ⟨lam, hlam, hbound⟩ := hc
  have hre : 0 < (ellipticResDenom m c μ ξ).re := by
    rw [ellipticResDenom_def,
      show ((2 * Real.pi : ℂ) ^ (2 * m)) = (((2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
      show ((μ : ℂ) ^ (2 * m)) = ((μ ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
      Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith [mul_nonneg (show (0 : ℝ) ≤ (2 * Real.pi) ^ (2 * m) by positivity)
      ((mul_nonneg hlam.le (by positivity)).trans (hbound ξ)), pow_pos hμ (2 * m)]
  intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

/-- Fourier-side multi-index differentiation symbol `(2π i)^{|α|} ξ^α`. -/
def coordFourierMonomial (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (2 * Real.pi * Complex.I) ^ MultiIndex.degree α * (monomialSymbol α ξ : ℂ)

theorem coordFourierMonomial_def (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    coordFourierMonomial α ξ =
      (2 * Real.pi * Complex.I) ^ MultiIndex.degree α * (monomialSymbol α ξ : ℂ) := by rfl

@[simp] theorem coordFourierMonomial_zero (ξ : EuclideanSpace ℝ (Fin N)) :
    coordFourierMonomial (0 : MultiIndex N) ξ = 1 := by simp [coordFourierMonomial_def]

theorem coordFourierMonomial_add (α β : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    coordFourierMonomial (α + β) ξ = coordFourierMonomial α ξ * coordFourierMonomial β ξ := by
  simp only [coordFourierMonomial_def, MultiIndex.degree_add, monomialSymbol_add, pow_add,
    Complex.ofReal_mul]; ring

theorem coordFourierMonomial_smul (α : MultiIndex N) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    coordFourierMonomial α (t • ξ) = (t : ℂ) ^ MultiIndex.degree α * coordFourierMonomial α ξ := by
  simp only [coordFourierMonomial_def, monomialSymbol_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Resolvent-derivative Fourier multiplier symbol
`(2π i)^{|α|} ξ^α (μ^2 + ‖ξ‖^2)^{j/2} / ((2π)^{2m} P_{2m}(ξ) + μ^{2m})`. -/
def resDerivMultiplier (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ) (α : MultiIndex N) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  coordFourierMonomial α ξ * (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ) /
    ellipticResDenom m c μ ξ

theorem resDerivMultiplier_def (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ) (α : MultiIndex N) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : resDerivMultiplier m c μ α j ξ =
      coordFourierMonomial α ξ * (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ) /
        ellipticResDenom m c μ ξ := by rfl

/-- Bessel-derivative Fourier multiplier symbol `(2π i)^{|α|} ξ^α / (μ^2 + ‖ξ‖^2)^{j/2}`. -/
def besselDerivMultiplier (μ : ℝ) (α : MultiIndex N) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  coordFourierMonomial α ξ / (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)

theorem besselDerivMultiplier_def (μ : ℝ) (α : MultiIndex N) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : besselDerivMultiplier μ α j ξ =
      coordFourierMonomial α ξ / (((μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ) := by rfl

private lemma mu_sq_add_norm_sq_rpow_scaling {μ : ℝ} (hμ : 0 < μ) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    (μ ^ 2 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) = μ ^ j * (1 + ‖μ⁻¹ • ξ‖ ^ 2) ^ ((j : ℝ) / 2) := by
  have h1 : μ ^ 2 + ‖ξ‖ ^ 2 = μ ^ 2 * (1 + ‖μ⁻¹ • ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]; field_simp [hμ.ne']
  rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast μ 2,
    ← Real.rpow_mul hμ.le, show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private lemma coordFourierMonomial_inv_smul (α : MultiIndex N) {μ : ℝ} (hμ : μ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    coordFourierMonomial α ξ =
      (μ : ℂ) ^ MultiIndex.degree α * coordFourierMonomial α (μ⁻¹ • ξ) := by
  rw [coordFourierMonomial_smul, Complex.ofReal_inv, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hμ), one_pow, one_mul]

theorem resDerivMultiplier_scaling (m : ℕ) (c : MultiIndex N → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (α : MultiIndex N) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    resDerivMultiplier m c μ α j ξ =
      (μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ)) : ℝ) •
        resDerivMultiplier m c 1 α j (μ⁻¹ • ξ) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  rw [resDerivMultiplier_def, resDerivMultiplier_def, coordFourierMonomial_inv_smul α hμ.ne' ξ,
    mu_sq_add_norm_sq_rpow_scaling hμ j ξ, ellipticResDenom_scaling m c hμ.ne' ξ,
    Complex.real_smul, Complex.ofReal_zpow, zpow_sub₀ hμc, zpow_add₀ hμc, zpow_natCast,
    zpow_natCast, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, one_pow]
  push_cast; ring

theorem besselDerivMultiplier_scaling {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    besselDerivMultiplier μ α j ξ =
      (μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ)) : ℝ) •
        besselDerivMultiplier 1 α j (μ⁻¹ • ξ) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  rw [besselDerivMultiplier_def, besselDerivMultiplier_def,
    coordFourierMonomial_inv_smul α hμ.ne' ξ, mu_sq_add_norm_sq_rpow_scaling hμ j ξ,
    Complex.real_smul, Complex.ofReal_zpow, zpow_sub₀ hμc, zpow_natCast, zpow_natCast, one_pow]
  push_cast; ring

/-! #### Bracket-order symbol calculus (private helpers) -/

section BracketOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def HasBracketOrder (s : ℝ) (f : E → F) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : E, ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s - k) / 2)

private lemma hasBracketOrder_zero (s : ℝ) : HasBracketOrder (E := E) s (fun _ ↦ (0 : F)) :=
  ⟨contDiff_const, fun k ↦ ⟨0, fun ξ ↦ by
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]⟩⟩

private lemma hasBracketOrder_const (c : F) : HasBracketOrder (E := E) 0 (fun _ ↦ c) :=
  ⟨contDiff_const, fun k ↦ by
    cases k with
    | zero => exact ⟨‖c‖, fun ξ ↦ by rw [norm_iteratedFDeriv_zero]; simp⟩
    | succ k => exact ⟨0, fun ξ ↦ by rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp⟩⟩

private lemma hasBracketOrder_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {f : E → F}
    (hf : HasBracketOrder s₁ f) : HasBracketOrder s₂ f :=
  ⟨hf.1, fun k ↦ let ⟨C, hC⟩ := hf.2 k; ⟨max C 0, fun ξ ↦ (hC ξ).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (by positivity)) (by linarith)) (le_max_right C 0)⟩⟩

private lemma hasBracketOrder_add {s : ℝ} {f g : E → F} (hf : HasBracketOrder s f)
    (hg : HasBracketOrder s g) : HasBracketOrder s (fun ξ ↦ f ξ + g ξ) :=
  ⟨hf.1.add hg.1, fun k ↦ let ⟨C₁, hC₁⟩ := hf.2 k; let ⟨C₂, hC₂⟩ := hg.2 k; ⟨C₁ + C₂, fun ξ ↦ by
    change ‖iteratedFDeriv ℝ k (f + g) ξ‖ ≤ _
    rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (mod_cast le_top))
      (hg.1.contDiffAt.of_le (mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ ξ) (hC₂ ξ))⟩⟩

private lemma hasBracketOrder_const_smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {s : ℝ} (c : ℂ)
    {f : E → F} (hf : HasBracketOrder s f) : HasBracketOrder s (fun ξ ↦ c • f ξ) :=
  ⟨hf.1.const_smul c, fun k ↦ let ⟨C, hC⟩ := hf.2 k; ⟨‖c‖ * C, fun ξ ↦ by
    rw [iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (mod_cast le_top)), norm_smul,
      mul_assoc]; exact mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg c)⟩⟩

private lemma hasBracketOrder_sum {ι : Type*} {s : ℝ} (t : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ t, HasBracketOrder s (f i)) : HasBracketOrder s (fun ξ ↦ ∑ i ∈ t, f i ξ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasBracketOrder_zero (E := E) (F := F) s
  | @insert a t ha ih =>
    rw [show (fun ξ ↦ ∑ i ∈ insert a t, f i ξ) = fun ξ ↦ f a ξ + ∑ i ∈ t, f i ξ from
      funext fun ξ ↦ Finset.sum_insert ha]
    exact hasBracketOrder_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasBracketOrder_smul_up_to [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {s₁ s₂ : ℝ} {f : E → ℂ} {g : E → F} {k : ℕ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ i ≤ k, ∃ C : ℝ, ∀ ξ : E, ‖iteratedFDeriv ℝ i f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - i) / 2))
    (hgb : ∀ i ≤ k, ∃ C : ℝ, ∀ ξ : E, ‖iteratedFDeriv ℝ i g ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - i) / 2)) :
    ∃ C : ℝ, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun x ↦ f x • g x) ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ + s₂ - k) / 2) := by
  choose! Cf hCf using hfb; choose! Cg hCg using hgb
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (Cf i) 0 * max (Cg (k - i)) 0,
    fun ξ ↦ (norm_iteratedFDeriv_smul_le hf hg ξ (mod_cast le_top)).trans ?_⟩
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := (hCf i hik ξ).trans (mul_le_mul_of_nonneg_right (le_max_left (Cf i) 0) (by positivity))
  have h2 := (hCg (k - i) (Nat.sub_le k i) ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left (Cg (k - i)) 0) (by positivity))
  have hexp : (1 + ‖ξ‖ ^ 2) ^ ((s₁ - i) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - (k - i : ℕ)) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((s₁ + s₂ - k) / 2) := by
    rw [← Real.rpow_add (by positivity), Nat.cast_sub hik]; ring_nf
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ * ‖iteratedFDeriv ℝ (k - i) g ξ‖
      ≤ (k.choose i : ℝ) * (max (Cf i) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - i) / 2)) *
          (max (Cg (k - i)) 0 * (1 + ‖ξ‖ ^ 2) ^ ((s₂ - (k - i : ℕ)) / 2)) := by gcongr
    _ = (k.choose i : ℝ) * max (Cf i) 0 * max (Cg (k - i)) 0 *
          (1 + ‖ξ‖ ^ 2) ^ ((s₁ + s₂ - k) / 2) := by rw [← hexp]; ring

private lemma hasBracketOrder_mul {s₁ s₂ : ℝ} {f g : E → ℂ} (hf : HasBracketOrder s₁ f)
    (hg : HasBracketOrder s₂ g) : HasBracketOrder (s₁ + s₂) (fun ξ ↦ f ξ * g ξ) :=
  ⟨hf.1.mul hg.1,
    fun _ ↦ hasBracketOrder_smul_up_to hf.1 hg.1 (fun i _ ↦ hf.2 i) (fun i _ ↦ hg.2 i)⟩

private lemma hasBracketOrder_pow {s : ℝ} {f : E → ℂ} (hf : HasBracketOrder s f) (n : ℕ) :
    HasBracketOrder ((n : ℝ) * s) (fun ξ ↦ (f ξ) ^ n) := by
  induction n with
  | zero => simpa using hasBracketOrder_const (E := E) (1 : ℂ)
  | succ n ih =>
    rw [show (fun ξ ↦ (f ξ) ^ (n + 1)) = fun ξ ↦ (f ξ) ^ n * f ξ from funext fun ξ ↦ pow_succ _ n,
      show ((n + 1 : ℕ) : ℝ) * s = (n : ℝ) * s + s by push_cast; ring]
    exact hasBracketOrder_mul ih hf

private lemma hasBracketOrder_inv {s : ℝ} {g : E → ℂ} (hg : HasBracketOrder s g) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hlo : ∀ ξ : E, c₀ * (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ ‖g ξ‖) :
    HasBracketOrder (-s) (fun ξ ↦ (g ξ)⁻¹) := by
  have hne : ∀ ξ : E, g ξ ≠ 0 := fun ξ h0 ↦ by
    have hle := hlo ξ; rw [h0, norm_zero] at hle
    linarith [mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) (s / 2))]
  have hcont : ContDiff ℝ ∞ (fun ξ ↦ (g ξ)⁻¹) := hg.1.inv hne
  refine ⟨hcont, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨c₀⁻¹, fun ξ ↦ by
        rw [norm_iteratedFDeriv_zero, norm_inv]
        refine (inv_anti₀ (by positivity) (hlo ξ)).trans_eq ?_
        rw [mul_inv, ← Real.rpow_neg (by positivity)]; congr 2; ring⟩
    · have hfderiv : fderiv ℝ (fun ξ ↦ (g ξ)⁻¹) =
          fun ξ ↦ (-((g ξ)⁻¹ * (g ξ)⁻¹)) • fderiv ℝ g ξ := funext fun ξ ↦ by
        have hinv := (hasDerivAt_inv (hne ξ)).comp_hasFDerivAt ξ
          (hg.1.differentiable (by simp) ξ).hasFDerivAt
        rw [show (fun x ↦ (g x)⁻¹) = Inv.inv ∘ g from rfl, hinv.fderiv]; ext v; simp [sq]
      have hsq : ∀ i ≤ k, ∃ C : ℝ, ∀ ξ : E,
          ‖iteratedFDeriv ℝ i (fun x ↦ -((g x)⁻¹ * (g x)⁻¹)) ξ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ ((-s + -s - i) / 2) := fun i hi ↦ by
        obtain ⟨C, hC⟩ := hasBracketOrder_smul_up_to (s₁ := -s) (s₂ := -s) (k := i) hcont hcont
          (fun j hj ↦ ih j (Nat.lt_succ_of_le (hj.trans hi)))
          (fun j hj ↦ ih j (Nat.lt_succ_of_le (hj.trans hi)))
        exact ⟨C, fun ξ ↦ by
          change ‖iteratedFDeriv ℝ i (-(fun x ↦ (g x)⁻¹ • (g x)⁻¹)) ξ‖ ≤ _
          rw [iteratedFDeriv_neg_apply, norm_neg]; exact hC ξ⟩
      obtain ⟨C, hC⟩ := hasBracketOrder_smul_up_to (s₁ := -s + -s) (s₂ := s - 1) (k := k)
        (hcont.mul hcont).neg (hg.1.fderiv_right (by simp)) hsq
        (fun i _ ↦ let ⟨C, hC⟩ := hg.2 (i + 1); ⟨C, fun ξ ↦ by
          rw [norm_iteratedFDeriv_fderiv]; convert hC ξ using 3; push_cast; ring⟩)
      exact ⟨C, fun ξ ↦ by
        rw [← norm_iteratedFDeriv_fderiv, hfderiv]; convert hC ξ using 3; push_cast; ring⟩

private lemma hasBracketOrder_mihlin_of_nonpos {s : ℝ} (hs : s ≤ 0) {f : E → ℂ}
    (hf : HasBracketOrder s f) (K : ℕ) :
    ∃ A : ℝ≥0, ∀ k ≤ K, ∀ ξ : E, ξ ≠ 0 → ‖iteratedFDeriv ℝ k f ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  choose C hC using (hasBracketOrder_mono hs hf).2
  refine ⟨∑ k ∈ Finset.range (K + 1), ‖C k‖₊, fun k hk ξ hξ ↦ ?_⟩
  have hCk : ‖C k‖ ≤ (∑ i ∈ Finset.range (K + 1), ‖C i‖₊ : ℝ≥0) := by
    exact_mod_cast Finset.single_le_sum (f := fun i ↦ ‖C i‖₊) (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← mul_one_div]
  calc ‖iteratedFDeriv ℝ k f ξ‖
      ≤ C k * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
        simpa [show (0 - (k : ℝ)) / 2 = -(k : ℝ) / 2 by ring] using hC k ξ
    _ ≤ ‖C k‖ * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (Real.le_norm_self _) (by positivity)
    _ ≤ (∑ i ∈ Finset.range (K + 1), ‖C i‖₊ : ℝ≥0) * (1 / ‖ξ‖ ^ k) := by
        gcongr
        have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
        calc (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)
            ≤ (‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos hpos (by linarith)
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg k)) zero_le_two)
          _ = 1 / ‖ξ‖ ^ k := by
              rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ),
                show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
                Real.rpow_neg (norm_nonneg ξ), Real.rpow_natCast, one_div]

private lemma hasTemperateGrowth_of_hasBracketOrder {s : ℝ} {f : E → ℂ}
    (hf : HasBracketOrder s f) : f.HasTemperateGrowth :=
  Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := s) hf.1 hf.2

private lemma hasTemperateGrowth_of_scaling {f g : E → ℂ} (hg : g.HasTemperateGrowth) (s a : ℝ)
    (hfg : ∀ ξ, f ξ = s • g (a • ξ)) : f.HasTemperateGrowth := by
  rw [show f = fun ξ ↦ (s : ℂ) * g ((a • ContinuousLinearMap.id ℝ E) ξ) from
    funext fun ξ ↦ by simpa [Complex.real_smul] using hfg ξ]
  exact (Function.HasTemperateGrowth.const _).mul
    (hg.comp (a • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)

private lemma mihlin_bound_of_scaling {s_ord : ℝ} (hs_ord : s_ord ≤ 0) {g : E → ℂ}
    (hg : HasBracketOrder s_ord g) (K : ℕ) (e : ℤ) (F : ℝ → E → ℂ)
    (hscale : ∀ {μ : ℝ}, 0 < μ → ∀ ξ : E, F μ ξ = (μ ^ e : ℝ) • g (μ⁻¹ • ξ)) :
    ∃ A : ℝ≥0, ∀ {μ : ℝ}, 0 < μ → ∀ k ≤ K, ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (F μ) ξ‖ ≤ (A : ℝ) * μ ^ e / ‖ξ‖ ^ k := by
  obtain ⟨A, hA⟩ := hasBracketOrder_mihlin_of_nonpos hs_ord hg K
  refine ⟨A, fun {μ} hμ k hk ξ hξ ↦ ?_⟩
  let L : E →L[ℝ] E := μ⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ μ⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
    simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le)]
  have hcomp : ‖iteratedFDeriv ℝ k (g ∘ L) ξ‖ ≤ (μ⁻¹) ^ k * ‖iteratedFDeriv ℝ k g (μ⁻¹ • ξ)‖ := by
    rw [L.iteratedFDeriv_comp_right hg.1 (x := ξ) (i := k) (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [show L ξ = μ⁻¹ • ξ by simp [L]]
    calc ‖iteratedFDeriv ℝ k g (μ⁻¹ • ξ)‖ * ∏ _i : Fin k, ‖L‖
        ≤ ‖iteratedFDeriv ℝ k g (μ⁻¹ • ξ)‖ * ∏ _i : Fin k, μ⁻¹ := by gcongr
      _ = (μ⁻¹) ^ k * ‖iteratedFDeriv ℝ k g (μ⁻¹ • ξ)‖ := by
          rw [Finset.prod_const, Finset.card_fin, mul_comm]
  have hξ' : μ⁻¹ • ξ ≠ 0 := fun h0 ↦ hξ ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hμ.ne'))
  rw [show F μ = fun x ↦ (μ ^ e : ℝ) • (g ∘ L) x from funext (hscale hμ),
    iteratedFDeriv_const_smul_apply' ((hg.1.comp L.contDiff).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ μ ^ e)]
  calc μ ^ e * ‖iteratedFDeriv ℝ k (g ∘ L) ξ‖
      ≤ μ ^ e * ((μ⁻¹) ^ k * ‖iteratedFDeriv ℝ k g (μ⁻¹ • ξ)‖) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ μ ^ e * ((μ⁻¹) ^ k * ((A : ℝ) / ‖μ⁻¹ • ξ‖ ^ k)) := by
        gcongr; exact hA k hk (μ⁻¹ • ξ) hξ'
    _ = (A : ℝ) * μ ^ e / ‖ξ‖ ^ k := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]
        have hμk : (μ⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hμ.ne'); field_simp [hμk]

end BracketOrder

private lemma hasBracketOrder_monomialSymbol (α : MultiIndex N) :
    HasBracketOrder (MultiIndex.degree α : ℝ)
      (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (monomialSymbol α ξ : ℂ)) := by
  rw [show (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (monomialSymbol α ξ : ℂ)) =
      fun ξ ↦ ∏ i : Fin N, ((ξ i : ℝ) : ℂ) ^ (α i) from funext fun ξ ↦ by simp [monomialSymbol_def]]
  have hgen : ∀ s : Finset (Fin N), HasBracketOrder ((∑ i ∈ s, α i : ℕ) : ℝ)
      (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ∏ i ∈ s, ((ξ i : ℝ) : ℂ) ^ (α i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using hasBracketOrder_const (E := EuclideanSpace ℝ (Fin N)) (1 : ℂ)
    | @insert a s ha ih =>
      rw [show (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ∏ i ∈ insert a s, ((ξ i : ℝ) : ℂ) ^ (α i)) =
          fun ξ ↦ ((ξ a : ℝ) : ℂ) ^ (α a) * ∏ i ∈ s, ((ξ i : ℝ) : ℂ) ^ (α i) from
          funext fun ξ ↦ Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add]
      let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj a)
      have hpow := hasBracketOrder_pow
        (⟨L.contDiff, fun k ↦ ⟨‖L‖, fun ξ ↦ L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow k ξ⟩⟩ :
          HasBracketOrder 1 (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ((ξ a : ℝ) : ℂ))) (α a)
      rw [mul_one] at hpow; exact hasBracketOrder_mul hpow ih
  simpa [MultiIndex.degree_def] using hgen Finset.univ

private lemma hasBracketOrder_coordFourierMonomial (α : MultiIndex N) :
    HasBracketOrder (MultiIndex.degree α : ℝ) (coordFourierMonomial α) :=
  hasBracketOrder_const_smul ((2 * Real.pi * Complex.I) ^ MultiIndex.degree α)
    (hasBracketOrder_monomialSymbol α)

private lemma hasBracketOrder_bracket_rpow (r : ℝ) :
    HasBracketOrder r (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) := by
  have hcont_r : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ξ ↦ by positivity
  refine ⟨Complex.ofRealCLM.contDiff.comp hcont_r, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le
    (E := EuclideanSpace ℝ (Fin N)) (r / 2) k
  refine ⟨C, fun ξ ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k
    (Complex.ofRealLI ∘ fun x : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖x‖ ^ 2) ^ (r / 2)) ξ‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hcont_r.contDiffAt (mod_cast le_top)]
  convert hC ξ using 3; ring

private lemma ellipticResDenom_lower_bound {m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin N),
      c₀ * (1 + ‖ξ‖ ^ 2) ^ (((2 * m : ℕ) : ℝ) / 2) ≤ ‖ellipticResDenom m c μ ξ‖ := by
  obtain ⟨lam, hlam, hbound⟩ := hc
  let c₁ : ℝ := min ((2 * Real.pi) ^ (2 * m) * lam) (μ ^ (2 * m))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁ / (2 : ℝ) ^ m, by positivity, fun ξ ↦ ?_⟩
  have hre : c₁ * (1 + ‖ξ‖ ^ (2 * m)) ≤ (ellipticResDenom m c μ ξ).re := by
    rw [ellipticResDenom_def,
      show ((2 * Real.pi : ℂ) ^ (2 * m)) = (((2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
      show ((μ : ℂ) ^ (2 * m)) = ((μ ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
      Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h1 : c₁ * ‖ξ‖ ^ (2 * m) ≤ (2 * Real.pi) ^ (2 * m) * (constPrincipalSymbol m c ξ).re :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound ξ) (by positivity)
    linarith [min_le_right ((2 * Real.pi) ^ (2 * m) * lam) (μ ^ (2 * m))]
  have hpow_le : (1 + ‖ξ‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ (2 * m)) := by
    refine (pow_le_pow_left₀ (b := 2 * max 1 (‖ξ‖ ^ 2)) (by positivity)
      (by linarith [le_max_left (1 : ℝ) (‖ξ‖ ^ 2), le_max_right (1 : ℝ) (‖ξ‖ ^ 2)]) m).trans ?_
    rw [mul_pow]; gcongr
    rcases le_total (1 : ℝ) (‖ξ‖ ^ 2) with h | h
    · rw [max_eq_right h, ← pow_mul, mul_comm 2 m]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) (2 * m)]
  rw [show ((1 + ‖ξ‖ ^ 2) ^ (((2 * m : ℕ) : ℝ) / 2) : ℝ) = (1 + ‖ξ‖ ^ 2) ^ m by
    rw [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]]
  calc c₁ / (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ 2) ^ m
      ≤ c₁ / (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (1 + ‖ξ‖ ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = c₁ * (1 + ‖ξ‖ ^ (2 * m)) := by field_simp
    _ ≤ ‖ellipticResDenom m c μ ξ‖ := hre.trans (Complex.re_le_norm _)

private lemma hasBracketOrder_ellipticResDenom (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ) :
    HasBracketOrder ((2 * m : ℕ) : ℝ) (ellipticResDenom m c μ) :=
  hasBracketOrder_add
    (hasBracketOrder_const_smul _ (hasBracketOrder_sum (multiIndicesEq N (2 * m)) _ fun α hα ↦ by
      simpa [mem_multiIndicesEq.1 hα] using
        hasBracketOrder_const_smul (c α) (hasBracketOrder_monomialSymbol α)))
    (hasBracketOrder_mono (by positivity) (hasBracketOrder_const _))

private lemma hasBracketOrder_resDerivMultiplier_one {m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) (α : MultiIndex N) (j : ℕ) :
    HasBracketOrder (((MultiIndex.degree α + j : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ))
      (resDerivMultiplier m c 1 α j) := by
  obtain ⟨c₀, hc₀, hlo⟩ := ellipticResDenom_lower_bound hc one_pos
  have hprod := hasBracketOrder_mul
    (hasBracketOrder_mul (hasBracketOrder_coordFourierMonomial α) (hasBracketOrder_bracket_rpow j))
    (hasBracketOrder_inv (hasBracketOrder_ellipticResDenom m c 1) hc₀ hlo)
  rw [show resDerivMultiplier m c 1 α j = fun ξ ↦
      (coordFourierMonomial α ξ * (((1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ) : ℂ)) *
        (ellipticResDenom m c 1 ξ)⁻¹ from
    funext fun ξ ↦ by simp [resDerivMultiplier_def, div_eq_mul_inv]]
  rwa [show ((MultiIndex.degree α : ℝ) + (j : ℝ)) + -((2 * m : ℕ) : ℝ) =
      ((MultiIndex.degree α + j : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) by push_cast; ring] at hprod

private lemma hasBracketOrder_besselDerivMultiplier_one (α : MultiIndex N) (j : ℕ) :
    HasBracketOrder ((MultiIndex.degree α : ℝ) - (j : ℝ)) (besselDerivMultiplier 1 α j) := by
  have hprod := hasBracketOrder_mul (hasBracketOrder_coordFourierMonomial α)
    (hasBracketOrder_bracket_rpow (N := N) (-(j : ℝ)))
  rw [show besselDerivMultiplier 1 α j = fun ξ ↦
      coordFourierMonomial α ξ * (((1 + ‖ξ‖ ^ 2) ^ ((-(j : ℝ)) / 2) : ℝ) : ℂ) from
    funext fun ξ ↦ by
      rw [besselDerivMultiplier_def, one_pow, div_eq_mul_inv, ← Complex.ofReal_inv,
        ← Real.rpow_neg (by positivity)]; congr 3; ring]
  rwa [show (MultiIndex.degree α : ℝ) + -(j : ℝ) = (MultiIndex.degree α : ℝ) - (j : ℝ) by ring]
    at hprod

/-- Temperate growth of `coordFourierMonomial α`. -/
theorem hasTemperateGrowth_coordFourierMonomial (α : MultiIndex N) :
    (coordFourierMonomial α).HasTemperateGrowth :=
  hasTemperateGrowth_of_hasBracketOrder (hasBracketOrder_coordFourierMonomial α)

/-- Temperate growth of `ellipticResDenom m c μ`. -/
theorem hasTemperateGrowth_ellipticResDenom (m : ℕ) (c : MultiIndex N → ℂ) (μ : ℝ) :
    (ellipticResDenom m c μ).HasTemperateGrowth :=
  hasTemperateGrowth_of_hasBracketOrder (hasBracketOrder_ellipticResDenom m c μ)

/-- Temperate growth of `resDerivMultiplier m c μ α j` for strongly elliptic `c` and `μ > 0`. -/
theorem hasTemperateGrowth_resDerivMultiplier {m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ) :
    (resDerivMultiplier m c μ α j).HasTemperateGrowth :=
  hasTemperateGrowth_of_scaling
    (hasTemperateGrowth_of_hasBracketOrder (hasBracketOrder_resDerivMultiplier_one hc α j))
    (μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ))) μ⁻¹
    (resDerivMultiplier_scaling m c hμ α j)

/-- Scale-invariant Mihlin derivative bounds for `resDerivMultiplier m c μ α j` when
`|α| + j ≤ 2m`, with constant `A : ℝ≥0` independent of `μ > 0`. -/
theorem exists_const_norm_iteratedFDeriv_resDerivMultiplier_le {m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {α : MultiIndex N} {j : ℕ}
    (hαj : MultiIndex.degree α + j ≤ 2 * m) (K : ℕ) :
    ∃ A : ℝ≥0, ∀ {μ : ℝ}, 0 < μ → ∀ k ≤ K, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ α j) ξ‖ ≤
        (A : ℝ) * μ ^ ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ)) / ‖ξ‖ ^ k :=
  mihlin_bound_of_scaling (sub_nonpos.2 (by exact_mod_cast hαj))
    (hasBracketOrder_resDerivMultiplier_one hc α j) K ((MultiIndex.degree α + j : ℤ) - (2 * m : ℤ))
    (fun μ ↦ resDerivMultiplier m c μ α j) (fun hμ ↦ resDerivMultiplier_scaling m c hμ α j)

/-- Temperate growth of `besselDerivMultiplier μ α j` for `μ > 0`. -/
theorem hasTemperateGrowth_besselDerivMultiplier {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (j : ℕ) :
    (besselDerivMultiplier μ α j).HasTemperateGrowth :=
  hasTemperateGrowth_of_scaling
    (hasTemperateGrowth_of_hasBracketOrder (hasBracketOrder_besselDerivMultiplier_one α j))
    (μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ))) μ⁻¹ (besselDerivMultiplier_scaling hμ α j)

/-- Scale-invariant Mihlin derivative bounds for `besselDerivMultiplier μ α j` when `|α| ≤ j`,
with constant `A : ℝ≥0` independent of `μ > 0`. -/
theorem exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le {α : MultiIndex N} {j : ℕ}
    (hαj : MultiIndex.degree α ≤ j) (K : ℕ) :
    ∃ A : ℝ≥0, ∀ {μ : ℝ}, 0 < μ → ∀ k ≤ K, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (besselDerivMultiplier μ α j) ξ‖ ≤
        (A : ℝ) * μ ^ ((MultiIndex.degree α : ℤ) - (j : ℤ)) / ‖ξ‖ ^ k :=
  mihlin_bound_of_scaling (sub_nonpos.2 (by exact_mod_cast hαj))
    (hasBracketOrder_besselDerivMultiplier_one α j) K ((MultiIndex.degree α : ℤ) - (j : ℤ))
    (fun μ ↦ besselDerivMultiplier μ α j) (fun hμ ↦ besselDerivMultiplier_scaling hμ α j)

end ConstSymbols

/-! ### 2. Bounded `L^r` Mihlin–Hörmander Fourier Multiplier CLM -/

section MihlinCLM

private lemma toTemperedDistribution_injective {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    Function.Injective (Lp.toTemperedDistribution (E := EuclideanSpace ℝ (Fin N)) (F := ℂ)
      (μ := volume) (p := r)) := fun _ _ hfg ↦
  LinearMap.ker_eq_bot.1 (Lp.ker_toTemperedDistributionCLM_eq_bot
    (E := EuclideanSpace ℝ (Fin N)) (F := ℂ) (μ := volume) (p := r))
    (by simpa [Lp.toTemperedDistributionCLM_apply] using hfg)

private lemma exists_mihlin_lp_image {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin N) → ℂ}, m.HasTemperateGrowth → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k) →
      ∀ f : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))),
        ∃ g : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))),
          TemperedDistribution.fourierMultiplierCLM ℂ m (f : 𝓢'(_, ℂ)) = (g : 𝓢'(_, ℂ)) ∧
            ‖g‖ ≤ (C : ℝ) * (A : ℝ) * ‖f‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  exact TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le
    (V := EuclideanSpace ℝ (Fin N)) (F := ℂ)
    (by rw [finrank_euclideanSpace_fin]; omega) hr1 hr_top

/-- Bounded `L^r` Fourier multiplier continuous `ℂ`-linear operator associated to a temperate
symbol `m : ℝ^N → ℂ` satisfying Mihlin's condition of order `N` with constant `A : ℝ≥0`. -/
def mihlinLpCLM {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    {m : EuclideanSpace ℝ (Fin N) → ℂ} (hm_tg : m.HasTemperateGrowth) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k) :
    Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))) →L[ℂ]
      Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  have hex := exists_mihlin_lp_image hN hr1 hr_top
  let C : ℝ≥0 := Classical.choose hex
  let toFun : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))) →
      Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    fun f ↦ Classical.choose (Classical.choose_spec hex hm_tg hmA f)
  have hspec : ∀ f : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))),
      TemperedDistribution.fourierMultiplierCLM ℂ m (f : 𝓢'(_, ℂ)) = (toFun f : 𝓢'(_, ℂ)) ∧
        ‖toFun f‖ ≤ (C : ℝ) * (A : ℝ) * ‖f‖ :=
    fun f ↦ Classical.choose_spec (Classical.choose_spec hex hm_tg hmA f)
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun f g ↦ toTemperedDistribution_injective <| by
        rw [Lp.toTemperedDistribution_add, ← (hspec (f + g)).1, ← (hspec f).1, ← (hspec g).1,
          Lp.toTemperedDistribution_add, map_add]
      map_smul' := fun c f ↦ toTemperedDistribution_injective <| by
        rw [RingHom.id_apply, Lp.toTemperedDistribution_smul, ← (hspec (c • f)).1, ← (hspec f).1,
          Lp.toTemperedDistribution_smul, map_smul] }
    ((C : ℝ) * (A : ℝ)) (fun f ↦ (hspec f).2)

/-- Distributional characterization of `mihlinLpCLM`. -/
theorem toTemperedDistribution_mihlinLpCLM {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {m : EuclideanSpace ℝ (Fin N) → ℂ}
    (hm_tg : m.HasTemperateGrowth) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k)
    (f : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    ((mihlinLpCLM hN hr1 hr_top hm_tg hmA f :
        Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
        𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ m (f : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) :=
  (Classical.choose_spec (Classical.choose_spec (exists_mihlin_lp_image hN hr1 hr_top)
    hm_tg hmA f)).1.symm

/-- Uniform operator-norm bound `‖mihlinLpCLM ...‖ ≤ C * A` with `C : ℝ≥0` independent of `m, A`. -/
theorem exists_const_opNorm_mihlinLpCLM_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (m : EuclideanSpace ℝ (Fin N) → ℂ) (hm_tg : m.HasTemperateGrowth) (A : ℝ≥0)
      (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k),
      ‖mihlinLpCLM hN hr1 hr_top hm_tg hmA‖ ≤ (C : ℝ) * (A : ℝ) := by
  obtain ⟨C, hC⟩ := exists_mihlin_lp_image hN hr1 hr_top
  refine ⟨C, fun m hm_tg A hmA ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_⟩
  obtain ⟨g, hg, hgnorm⟩ := hC hm_tg hmA f
  rwa [toTemperedDistribution_injective
    ((toTemperedDistribution_mihlinLpCLM hN hr1 hr_top hm_tg hmA f).trans hg)]

/-- Composition of two `mihlinLpCLM` operators equals the `mihlinLpCLM` of the product symbol. -/
theorem mihlinLpCLM_comp {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r)
    (hr_top : r ≠ ⊤) {m₁ m₂ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hm₁_tg : m₁.HasTemperateGrowth) (hm₂_tg : m₂.HasTemperateGrowth)
    (hm₁₂_tg : (m₁ * m₂).HasTemperateGrowth) {A₁ A₂ A₁₂ : ℝ≥0}
    (hm₁A : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m₁ ξ‖ ≤ (A₁ : ℝ) / ‖ξ‖ ^ k)
    (hm₂A : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m₂ ξ‖ ≤ (A₂ : ℝ) / ‖ξ‖ ^ k)
    (hm₁₂A : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (m₁ * m₂) ξ‖ ≤ (A₁₂ : ℝ) / ‖ξ‖ ^ k) :
    (mihlinLpCLM hN hr1 hr_top hm₂_tg hm₂A).comp (mihlinLpCLM hN hr1 hr_top hm₁_tg hm₁A) =
      mihlinLpCLM hN hr1 hr_top hm₁₂_tg hm₁₂A := by
  ext1 f; refine toTemperedDistribution_injective ?_
  rw [ContinuousLinearMap.comp_apply, toTemperedDistribution_mihlinLpCLM,
    toTemperedDistribution_mihlinLpCLM, toTemperedDistribution_mihlinLpCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hm₁_tg hm₂_tg]

/-- The Mihlin multiplier with constant symbol `1` is the identity operator on `L^r`. -/
theorem mihlinLpCLM_one {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r)
    (hr_top : r ≠ ⊤) (hm_tg : (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℂ)).HasTemperateGrowth)
    {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℂ)) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k) :
    mihlinLpCLM hN hr1 hr_top hm_tg hmA = ContinuousLinearMap.id ℂ _ := by
  ext1 f; refine toTemperedDistribution_injective ?_
  rw [toTemperedDistribution_mihlinLpCLM, TemperedDistribution.fourierMultiplierCLM_const,
    one_smul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- On embedded Schwartz functions, `mihlinLpCLM` agrees with `SchwartzMap.fourierMultiplierCLM`. -/
theorem mihlinLpCLM_toLp_schwartz {N : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r)
    (hr_top : r ≠ ⊤) {m : EuclideanSpace ℝ (Fin N) → ℂ} (hm_tg : m.HasTemperateGrowth) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k)
    (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    mihlinLpCLM hN hr1 hr_top hm_tg hmA (φ.toLp r) =
      (SchwartzMap.fourierMultiplierCLM ℂ m φ).toLp r := by
  refine toTemperedDistribution_injective ?_
  rw [toTemperedDistribution_mihlinLpCLM, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm_tg]

private def coordListFourierMonomial {N : ℕ} : List (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ
  | [], _ => 1
  | j :: js, ξ => (2 * Real.pi * Complex.I) * (ξ j : ℂ) * coordListFourierMonomial js ξ

private lemma hasTemperateGrowth_coordListFourierMonomial {N : ℕ} (l : List (Fin N)) :
    (coordListFourierMonomial l).HasTemperateGrowth := by
  induction l with
  | nil => exact Function.HasTemperateGrowth.const 1
  | cons j js ih =>
    exact ((Function.HasTemperateGrowth.const _).mul
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth).mul ih

private lemma coordListFourierMonomial_multiIndexCoordList {N : ℕ} (α : MultiIndex N)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    coordListFourierMonomial (multiIndexCoordList α) ξ = coordFourierMonomial α ξ := by
  have happ : ∀ l₁ l₂ : List (Fin N), coordListFourierMonomial (l₁ ++ l₂) ξ =
      coordListFourierMonomial l₁ ξ * coordListFourierMonomial l₂ ξ := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil => simp [coordListFourierMonomial]
    | cons j js ih => simp only [List.cons_append, coordListFourierMonomial, ih]; ring
  have hrep : ∀ (n : ℕ) (i : Fin N), coordListFourierMonomial (List.replicate n i) ξ =
      (2 * Real.pi * Complex.I) ^ n * ((ξ i : ℂ) ^ n) := fun n i ↦ by
    induction n with
    | zero => simp [coordListFourierMonomial]
    | succ n ih => simp only [List.replicate_succ, coordListFourierMonomial, ih, pow_succ]; ring
  have hflat : ∀ l : List (Fin N),
      coordListFourierMonomial (l.flatMap fun i ↦ List.replicate (α i) i) ξ =
        (2 * Real.pi * Complex.I) ^ (l.map α).sum * (l.map fun i ↦ (ξ i : ℂ) ^ (α i)).prod := by
    intro l; induction l with
    | nil => simp [coordListFourierMonomial]
    | cons a l ih =>
      rw [List.flatMap_cons, happ, hrep, ih, List.map_cons, List.sum_cons, List.map_cons,
        List.prod_cons, pow_add]; ring
  rw [multiIndexCoordList_def, hflat, coordFourierMonomial_def, monomialSymbol_def,
    MultiIndex.degree_def, ← Fin.sum_univ_def, ← Fin.prod_univ_def]
  simp [Complex.ofReal_prod, Complex.ofReal_pow]

private lemma hasCompactSupport_coordinateDeriv {N : ℕ} (l : List (Fin N))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    HasCompactSupport (TauCeti.coordinateDeriv l (φ : _ → ℂ)) := by
  have hsub : tsupport (TauCeti.coordinateDeriv l (φ : _ → ℂ)) ⊆ tsupport (φ : _ → ℂ) := by
    induction l with
    | nil => simp [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      rw [show TauCeti.coordinateDeriv (j :: js) (φ : _ → ℂ) =
          fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv js (φ : _ → ℂ)) x
            (EuclideanSpace.single j (1 : ℝ)) from funext (TauCeti.coordinateDeriv_cons j js _)]
      exact (tsupport_fderiv_apply_subset ℝ _).trans ih
  exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
    ((subset_tsupport _).trans hsub)

private lemma fourierMultiplierCLM_coordListFourierMonomial_apply {N : ℕ} (l : List (Fin N))
    (u : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (coordListFourierMonomial l) u
        (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
      (-1 : ℂ) ^ l.length * u ((hasCompactSupport_coordinateDeriv l φ).toSchwartzMap
        (φ.contDiff.coordinateDeriv l)) := by
  induction l generalizing φ with
  | nil =>
    rw [show coordListFourierMonomial ([] : List (Fin N)) = fun _ ↦ (1 : ℂ) from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, one_smul, List.length_nil, pow_zero, one_mul]
    congr 1; ext x; simp [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
    have hmul : coordListFourierMonomial (j :: js) = coordListFourierMonomial js *
        (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (2 * Real.pi * Complex.I) * (ξ j : ℂ)) :=
      funext fun ξ ↦ by simp [coordListFourierMonomial]; ring
    have hlin_tg : (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        (2 * Real.pi * Complex.I) * (ξ j : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth
    have hline : ∀ v : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ), TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (2 * Real.pi * Complex.I) * (ξ j : ℂ)) v = ∂_{e} v :=
      fun v ↦ by
        rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
          show (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ((inner ℝ ξ e : ℝ) : ℂ)) = fun ξ ↦ (ξ j : ℂ)
            from funext fun ξ ↦ by simp [e, EuclideanSpace.inner_single_right]]
        exact congrArg (fun T ↦ T v) (TemperedDistribution.fourierMultiplierCLM_smul (F := ℂ)
          (g := fun ξ : EuclideanSpace ℝ (Fin N) ↦ (ξ j : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth
          (2 * Real.pi * Complex.I))
    rw [hmul, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_coordListFourierMonomial js) hlin_tg, hline,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg]
    let dφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ) := ∂_{e} φ
    rw [show ∂_{e} (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
        dφ.hasCompactSupport.toSchwartzMap dφ.contDiff by
      ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, HasCompactSupport.toSchwartzMap_toFun,
        TestFunction.lineDerivOp_apply_eq_fderiv]; rfl, ih dφ, List.length_cons, pow_succ]
    have heq_fn : TauCeti.coordinateDeriv js (dφ : _ → ℂ) =
        TauCeti.coordinateDeriv (j :: js) (φ : _ → ℂ) := funext fun x ↦ by
      have hd : (dφ : _ → ℂ) = TauCeti.coordinateDeriv [j] (φ : _ → ℂ) := funext fun y ↦ by
        simp only [dφ, e, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        exact TestFunction.lineDerivOp_apply_eq_fderiv φ _ y
      rw [hd, ← TauCeti.coordinateDeriv_append]
      exact coordinateDeriv_perm_eq (by simp) (φ.contDiff.contDiffAt.of_le (by simp))
    rw [show (hasCompactSupport_coordinateDeriv js dφ).toSchwartzMap
          (dφ.contDiff.coordinateDeriv js) =
        (hasCompactSupport_coordinateDeriv (j :: js) φ).toSchwartzMap
          (φ.contDiff.coordinateDeriv (j :: js)) by ext x; simp [heq_fn]]; ring

/-- Distributional integration by parts relating `coordFourierMonomial α * m` to `coordMultiDeriv α`
under `mihlinLpCLM`. -/
theorem integral_mihlinLpCLM_mul_coordFourierMonomial_mul_testFunction {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    {m : EuclideanSpace ℝ (Fin N) → ℂ} (hm_tg : m.HasTemperateGrowth) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k)
    (α : MultiIndex N)
    (hm'_tg : (fun ξ ↦ coordFourierMonomial α ξ * m ξ).HasTemperateGrowth) {A' : ℝ≥0}
    (hm'A : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ coordFourierMonomial α ξ * m ξ) ξ‖ ≤ (A' : ℝ) / ‖ξ‖ ^ k)
    (f : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ)) :
    ∫ x, (mihlinLpCLM hN hr1 hr_top hm'_tg hm'A f : EuclideanSpace ℝ (Fin N) → ℂ) x * φ x =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x, (mihlinLpCLM hN hr1 hr_top hm_tg hmA f : EuclideanSpace ℝ (Fin N) → ℂ) x *
          coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  let Sφ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hdist : ((mihlinLpCLM hN hr1 hr_top hm'_tg hm'A f : Lp ℂ r volume) :
        𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) Sφ =
      TemperedDistribution.fourierMultiplierCLM ℂ (coordListFourierMonomial (multiIndexCoordList α))
        ((mihlinLpCLM hN hr1 hr_top hm_tg hmA f : Lp ℂ r volume) :
          𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) Sφ := by
    rw [toTemperedDistribution_mihlinLpCLM, toTemperedDistribution_mihlinLpCLM,
      show (fun ξ ↦ coordFourierMonomial α ξ * m ξ) =
        m * coordListFourierMonomial (multiIndexCoordList α) from
        funext fun ξ ↦ by simp [coordListFourierMonomial_multiIndexCoordList, mul_comm],
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        hm_tg (hasTemperateGrowth_coordListFourierMonomial (multiIndexCoordList α))]
  rw [fourierMultiplierCLM_coordListFourierMonomial_apply, length_multiIndexCoordList,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at hdist
  calc ∫ x, (mihlinLpCLM hN hr1 hr_top hm'_tg hm'A f : _ → ℂ) x * φ x
      = ∫ x, Sφ x • (mihlinLpCLM hN hr1 hr_top hm'_tg hm'A f : _ → ℂ) x :=
        integral_congr_ae (.of_forall fun x ↦ by simp [Sφ, smul_eq_mul, mul_comm])
    _ = (-1 : ℂ) ^ MultiIndex.degree α *
          ∫ x, (mihlinLpCLM hN hr1 hr_top hm_tg hmA f : _ → ℂ) x *
            coordMultiDeriv α (φ : _ → ℂ) x := by
        rw [hdist]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp [coordMultiDeriv_def, smul_eq_mul, mul_comm])

end MihlinCLM

/-! ### 3. Complex Sobolev–Bessel Bridge and Whole-Space Constant-Coefficient Resolvent -/

section SobolevBridgeAndResolvent

private abbrev TopSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)))

private lemma vol_eq_restrict_top (N : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) = volume.restrict (TopSet N) := by simp [TopSet]

private lemma castLp_symm_vol {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (h₁ : volume.restrict (TopSet N) = (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (h₂ : (volume : Measure (EuclideanSpace ℝ (Fin N))) = volume.restrict (TopSet N))
    (g : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    castLpₗᵢ (𝕜 := ℂ) h₁ (castLpₗᵢ (𝕜 := ℂ) h₂ g) = g := by
  have h : h₁ = h₂.symm := Subsingleton.elim _ _
  subst h; rw [← castLpₗᵢ_symm]; exact (castLpₗᵢ (𝕜 := ℂ) h₂).symm_apply_apply g

private lemma memSobolev_re_and_im_of_memSobolev {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (k : ℕ)
    (u : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hu : TemperedDistribution.MemSobolev k r (u : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ))) :
    TemperedDistribution.MemSobolev k r
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u))) ∧
      TemperedDistribution.MemSobolev k r
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (Complex.imCLM.compLp u))) := by
  induction k generalizing u with
  | zero =>
    simp only [CharP.cast_eq_zero]
    exact ⟨TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩,
      TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩⟩
  | succ k ih =>
    rw [Nat.cast_succ, TemperedDistribution.memSobolev_natCast_add_one_iff hr1 hr_top] at hu
    have hpart : ∀ (L : ℂ →L[ℝ] ℝ)
        (_ : ∀ u' : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))),
          TemperedDistribution.MemSobolev k r (u' : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) →
          TemperedDistribution.MemSobolev k r
            (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (L.compLp u')))),
        TemperedDistribution.MemSobolev ((k : ℝ) + 1) r
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (L.compLp u))) := fun L hih ↦ by
      rw [TemperedDistribution.memSobolev_natCast_add_one_iff hr1 hr_top]
      refine ⟨TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩, fun v ↦ ?_⟩
      obtain ⟨u', hu'⟩ := TemperedDistribution.memSobolev_zero_iff.1
        ((hu.2 v).mono_of_one_lt hr1 hr_top (Nat.cast_nonneg k))
      have hL_weak : HasWeakLineDerivOn volume ⊤ (L.compLp u) (L.compLp u') v := by
        refine ((((TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq u u' v).2
          hu').clm_comp L).congr_ae ?_).congr_ae_deriv ?_ <;>
            simp only [Opens.coe_top, Measure.restrict_univ]
        · exact Filter.EventuallyEq.symm (L.coeFn_compLp u)
        · exact Filter.EventuallyEq.symm (L.coeFn_compLp u')
      rw [(TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
        (L.compLp u) (L.compLp u') v).1 hL_weak]
      exact hih u' (hu' ▸ hu.2 v)
    rw [Nat.cast_succ]
    exact ⟨hpart Complex.reCLM fun u' h ↦ (ih u' h).1, hpart Complex.imCLM fun u' h ↦ (ih u' h).2⟩

/-- **Complex Calderón Sobolev–Bessel Equivalence on `ℝ^N`.** For `1 < r < ∞` and `k : ℕ`,
`u ∈ H^{k, r}(ℝ^N; ℂ)` iff `u` agrees almost everywhere with an element of
`ComplexWkp volume ⊤ r k`. -/
theorem memSobolev_natCast_iff_exists_complexWkp {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (k : ℕ)
    (u : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    TemperedDistribution.MemSobolev k r (u : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) ↔
      ∃ w : ComplexWkp volume ⊤ r k,
        (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] u := by
  constructor
  · intro hu
    obtain ⟨hre, him⟩ := memSobolev_re_and_im_of_memSobolev hr1 hr_top k u hu
    obtain ⟨wre, hwre⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq
      hr1 hr_top k (Complex.reCLM.compLp u)).1 hre
    obtain ⟨wim, hwim⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq
      hr1 hr_top k (Complex.imCLM.compLp u)).1 him
    refine ⟨⟨wre, wim⟩, ?_⟩
    have hto : (ComplexWkp.toLp (⟨wre, wim⟩ : ComplexWkp volume ⊤ r k) : _ → ℂ) =ᵐ[volume]
        fun x ↦ (Wkp.value k wre x : ℂ) + Complex.I * (Wkp.value k wim x : ℂ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp volume ⊤ r k)
    filter_upwards [hto, hwre, hwim, Complex.reCLM.coeFn_compLp u,
      Complex.imCLM.coeFn_compLp u] with x hx h1 h2 h3 h4
    rw [hx, h1, h2, h3, h4]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I _]
    exact Complex.re_add_im (u x)
  · rintro ⟨w, hw⟩
    let ure : Lp ℝ r volume := castLpₗᵢ (𝕜 := ℝ) (vol_eq_restrict_top N).symm (Wkp.value k w.re)
    let uim : Lp ℝ r volume := castLpₗᵢ (𝕜 := ℝ) (vol_eq_restrict_top N).symm (Wkp.value k w.im)
    have hre := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq hr1 hr_top k ure).2
      ⟨w.re, .of_forall fun x ↦ (coeFn_castLpₗᵢ (vol_eq_restrict_top N).symm _ x).symm⟩
    have him := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq hr1 hr_top k uim).2
      ⟨w.im, .of_forall fun x ↦ (coeFn_castLpₗᵢ (vol_eq_restrict_top N).symm _ x).symm⟩
    have hu_eq : u = Complex.ofRealCLM.compLp ure + Complex.I • Complex.ofRealCLM.compLp uim := by
      refine Lp.ext ?_
      have hto : (ComplexWkp.toLp w : _ → ℂ) =ᵐ[volume]
          fun x ↦ (Wkp.value k w.re x : ℂ) + Complex.I * (Wkp.value k w.im x : ℂ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using ComplexWkp.toLp_ae_eq w
      filter_upwards [hw.symm, hto, Lp.coeFn_add (Complex.ofRealCLM.compLp ure) _,
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp uim),
        Complex.ofRealCLM.coeFn_compLp ure, Complex.ofRealCLM.coeFn_compLp uim]
        with x hx1 hx2 hadd hsmul hof1 hof2
      rw [hx1, hx2, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hof1, hof2]
      simp [ure, uim, smul_eq_mul]
    rw [hu_eq, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
    exact hre.add (him.smul Complex.I)

private lemma exists_mihlin_res0 {N m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) :
    ∃ A₀ : ℝ≥0, ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ 0 0) ξ‖ ≤ (A₀ : ℝ) / ‖ξ‖ ^ k := by
  obtain ⟨Ab, hAb⟩ := exists_const_norm_iteratedFDeriv_resDerivMultiplier_le hc
    (show MultiIndex.degree (0 : MultiIndex N) + 0 ≤ 2 * m by simp) N
  refine ⟨Ab * Real.toNNReal (μ ^ ((MultiIndex.degree (0 : MultiIndex N) + 0 : ℤ) - (2 * m : ℤ))),
    fun k hk ξ hξ ↦ ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; exact hAb hμ k hk ξ hξ

private lemma exists_complexWkp_toLp_eq_res0 {N m : ℕ} (hN : 1 ≤ N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) {c : MultiIndex N → ℂ} (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (A₀ : ℝ≥0)
    (hA₀ : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ 0 0) ξ‖ ≤ (A₀ : ℝ) / ‖ξ‖ ^ k)
    (f : Lp ℂ r (volume.restrict (TopSet N))) :
    ∃ w : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m),
      ComplexWkp.toLp w = castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N)
        (mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) hA₀
          (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f)) := by
  set f₀ := castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f
  set u₀ := mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) hA₀ f₀
  have hmem : TemperedDistribution.MemSobolev (2 * m : ℕ) r
      (u₀ : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) := by
    obtain ⟨c₀, hc₀, hlo⟩ := ellipticResDenom_lower_bound hc hμ
    have hbo : HasBracketOrder 0 (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        (((1 + ‖ξ‖ ^ 2) ^ (((2 * m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          resDerivMultiplier m c μ 0 0 ξ) := by
      have hprod := hasBracketOrder_mul (hasBracketOrder_bracket_rpow (N := N) ((2 * m : ℕ) : ℝ))
        (hasBracketOrder_inv (hasBracketOrder_ellipticResDenom m c μ) hc₀ hlo)
      rw [show (fun ξ : EuclideanSpace ℝ (Fin N) ↦
            (((1 + ‖ξ‖ ^ 2) ^ (((2 * m : ℕ) : ℝ) / 2) : ℝ) : ℂ) * resDerivMultiplier m c μ 0 0 ξ) =
          fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (((2 * m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (ellipticResDenom m c μ ξ)⁻¹ from
        funext fun ξ ↦ by simp [resDerivMultiplier_def, div_eq_mul_inv]]
      simpa using hprod
    obtain ⟨Ab, hAb⟩ := hasBracketOrder_mihlin_of_nonpos le_rfl hbo N
    refine ⟨mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_of_hasBracketOrder hbo) hAb f₀, ?_⟩
    rw [TemperedDistribution.besselPotential, toTemperedDistribution_mihlinLpCLM,
      toTemperedDistribution_mihlinLpCLM,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0)
        (hasTemperateGrowth_of_hasBracketOrder
          (hasBracketOrder_bracket_rpow (N := N) ((2 * m : ℕ) : ℝ)))]
    congr 2; funext ξ; simp [mul_comm]
  obtain ⟨w, hw⟩ := (memSobolev_natCast_iff_exists_complexWkp hr1 hr_top (2 * m) u₀).1 hmem
  refine ⟨w, Lp.ext ?_⟩
  have hw' : (ComplexWkp.toLp w : _ → ℂ) =ᵐ[volume.restrict (TopSet N)] u₀ := by
    simpa only [TopSet, Opens.coe_top, Measure.restrict_univ] using hw
  filter_upwards [hw'] with x hx; rw [hx, coeFn_castLpₗᵢ]

/-- Whole-space constant-coefficient strongly elliptic resolvent
`(L_0 + μ^{2m} I)^{-1} : L^r(ℝ^N; ℂ) →L[ℂ] W^{2m, r}(ℝ^N; ℂ)`. -/
def wholeSpaceConstResolvent {N m : ℕ} (hN : 1 ≤ N) (_hm : 1 ≤ m) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) :
    Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ]
      ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m) :=
  have hbound := exists_mihlin_res0 hc hμ
  let T₀ : Lp ℂ r (volume.restrict (TopSet N)) →L[ℂ] Lp ℂ r (volume.restrict (TopSet N)) :=
    (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N)).toLinearIsometry.toContinuousLinearMap.comp
      ((mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0)
        (Classical.choose_spec hbound)).comp
        (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm).toLinearIsometry.toContinuousLinearMap)
  have hex : ∀ f, ∃ w : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m),
      ComplexWkp.toLp w = T₀ f := fun f ↦
    exists_complexWkp_toLp_eq_res0 hN hr1 hr_top hc hμ (Classical.choose hbound)
      (Classical.choose_spec hbound) f
  let lin : Lp ℂ r (volume.restrict (TopSet N)) →ₗ[ℂ]
      ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m) :=
    { toFun := fun f ↦ Classical.choose (hex f)
      map_add' := fun f g ↦ ComplexWkp.toLp_injective <| by
        rw [Classical.choose_spec (hex (f + g)), map_add, map_add, Classical.choose_spec (hex f),
          Classical.choose_spec (hex g)]
      map_smul' := fun a f ↦ ComplexWkp.toLp_injective <| by
        rw [RingHom.id_apply, Classical.choose_spec (hex (a • f)), map_smul, map_smul,
          Classical.choose_spec (hex f)] }
  ContinuousLinearMap.ofSeqClosedGraph fun u x y hux huy ↦ by
    have h1 := (ComplexWkp.toLp.continuous.tendsto y).comp huy
    have h2 : Tendsto (fun n ↦ ComplexWkp.toLp (lin (u n))) atTop
        (𝓝 (ComplexWkp.toLp (lin x))) := by
      have hlin : ∀ z, ComplexWkp.toLp (lin z) = T₀ z := fun z ↦ Classical.choose_spec (hex z)
      simp only [hlin]; exact (T₀.continuous.tendsto x).comp hux
    exact ComplexWkp.toLp_injective (tendsto_nhds_unique h1 h2)

/-- Action of `ComplexWkp.toLp` on `wholeSpaceConstResolvent`. -/
theorem toLp_wholeSpaceConstResolvent {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) {A₀ : ℝ≥0}
    (hA₀ : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ 0 0) ξ‖ ≤ (A₀ : ℝ) / ‖ξ‖ ^ k)
    (f : Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N))))) :
    ComplexWkp.toLp (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) =
      castLpₗᵢ (𝕜 := ℂ) (by simp : (volume : Measure (EuclideanSpace ℝ (Fin N))) =
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))
        (mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) hA₀
          (castLpₗᵢ (𝕜 := ℂ) (by simp) f)) := by
  have hbase : ComplexWkp.toLp (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) =
      castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N)
        (mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0)
          (Classical.choose_spec (exists_mihlin_res0 hc hμ))
          (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f)) := by
    simp only [wholeSpaceConstResolvent, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
    exact Classical.choose_spec (exists_complexWkp_toLp_eq_res0 hN hr1 hr_top hc hμ _ _ f)
  rw [hbase]; congr 1
  exact toTemperedDistribution_injective <| by
    rw [toTemperedDistribution_mihlinLpCLM, toTemperedDistribution_mihlinLpCLM]

private lemma ae_eq_of_integral_mul_complex_testFunction {N : ℕ}
    {f g : EuclideanSpace ℝ (Fin N) → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ), ∫ x, f x * φ x = ∫ x, g x * φ x) :
    f =ᵐ[volume] g := by
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.sub hg).locallyIntegrableOn univ) fun φ hφ hφc _ ↦ by
      let Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ) :=
        ⟨fun x ↦ (φ x : ℂ), Complex.ofRealCLM.contDiff.comp hφ,
          hφc.comp_left Complex.ofReal_zero, subset_univ _⟩
      have h1 : Integrable (fun x ↦ Φ x * f x) volume :=
        Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hf.locallyIntegrableOn _)
      have h2 : Integrable (fun x ↦ Φ x * g x) volume :=
        Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hg.locallyIntegrableOn _)
      rw [show (fun x ↦ φ x • (f - g) x) = fun x ↦ (Φ x * f x) - (Φ x * g x) from
          funext fun x ↦ by
            change (φ x : ℂ) * (f x - g x) = (φ x : ℂ) * f x - (φ x : ℂ) * g x; ring,
        integral_sub h1 h2, integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (f x)),
        integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (g x)), h Φ, sub_self]
  filter_upwards [hzero] with x hx; simpa [sub_eq_zero] using hx (mem_univ x)

private lemma lp_top_locallyIntegrable {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (g : Lp ℂ r (volume.restrict (TopSet N))) : LocallyIntegrable (g : _ → ℂ) volume :=
  locallyIntegrableOn_univ.1 (by
    simpa only [TopSet, Opens.coe_top,
      Measure.restrict_univ] using Lp.locallyIntegrableOn g Fact.out)

/-- Every weak multi-index derivative of order `|α| ≤ 2m` of `wholeSpaceConstResolvent` equals
the corresponding `mihlinLpCLM` with symbol `resDerivMultiplier m c μ α 0`. -/
theorem weakMultiDeriv_wholeSpaceConstResolvent {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) {Aα : ℝ≥0}
    (hAα : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ α 0) ξ‖ ≤ (Aα : ℝ) / ‖ξ‖ ^ k)
    (f : Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N))))) :
    weakMultiDeriv α hα (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) =
      castLpₗᵢ (𝕜 := ℂ) (by simp : (volume : Measure (EuclideanSpace ℝ (Fin N))) =
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))
        (mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ α 0) hAα
          (castLpₗᵢ (𝕜 := ℂ) (by simp) f)) := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_res0 hc hμ
  have hsym : (fun ξ ↦ coordFourierMonomial α ξ * resDerivMultiplier m c μ 0 0 ξ) =
      resDerivMultiplier m c μ α 0 :=
    funext fun ξ ↦ by simp [resDerivMultiplier_def, div_eq_mul_inv]
  have hAα' : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ coordFourierMonomial α ξ * resDerivMultiplier m c μ 0 0 ξ) ξ‖ ≤
        (Aα : ℝ) / ‖ξ‖ ^ k := by simpa [hsym] using hAα
  have htg' :
      (fun ξ ↦ coordFourierMonomial α ξ * resDerivMultiplier m c μ 0 0 ξ).HasTemperateGrowth := by
    simpa [hsym] using hasTemperateGrowth_resDerivMultiplier hc hμ α 0
  set f₀ := castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f
  have hto := toLp_wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ hA₀ f
  refine Lp.ext ?_
  suffices h : (weakMultiDeriv α hα (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) : _ → ℂ)
      =ᵐ[volume] (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) (mihlinLpCLM hN hr1 hr_top
        (hasTemperateGrowth_resDerivMultiplier hc hμ α 0) hAα f₀) : _ → ℂ) by
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  refine ae_eq_of_integral_mul_complex_testFunction (lp_top_locallyIntegrable _)
    (lp_top_locallyIntegrable _) fun φ ↦ ?_
  have hT_eq : mihlinLpCLM hN hr1 hr_top htg' hAα' f₀ =
      mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ α 0) hAα f₀ :=
    toTemperedDistribution_injective <| by
      rw [toTemperedDistribution_mihlinLpCLM, toTemperedDistribution_mihlinLpCLM, hsym]
  have hint_eq : ∫ x, (ComplexWkp.toLp (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) :
        _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x =
      ∫ x, (mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) hA₀ f₀ :
        _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hto, coeFn_castLpₗᵢ])
  rw [show ∫ x, (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) (mihlinLpCLM hN hr1 hr_top
        (hasTemperateGrowth_resDerivMultiplier hc hμ α 0) hAα f₀) : _ → ℂ) x * φ x =
      ∫ x, (mihlinLpCLM hN hr1 hr_top htg' hAα' f₀ : _ → ℂ) x * φ x by
        rw [hT_eq]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [coeFn_castLpₗᵢ]),
    integral_mihlinLpCLM_mul_coordFourierMonomial_mul_testFunction hN hr1 hr_top
      (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) hA₀ α htg' hAα' f₀ φ,
    ← hint_eq, weakMultiDeriv_ibp α hα (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) φ,
    ← mul_assoc, show (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree α = 1 by
      rw [← mul_pow]; norm_num, one_mul]

private lemma weakMultiDeriv_toTemperedDistribution_eq {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {k : ℕ} (u : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r k)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (weakMultiDeriv α hα u) :
        Lp ℂ r volume) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (coordFourierMonomial α)
        ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp u) :
          Lp ℂ r volume) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) := by
  refine TemperedDistribution.ext_real fun ψ hψc ↦ ?_
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ) :=
    ⟨fun x ↦ (ψ x : ℂ), Complex.ofRealCLM.contDiff.comp ψ.smooth',
      hψc.comp_left Complex.ofReal_zero, subset_univ _⟩
  rw [show ψ.postcompCLM Complex.ofRealCLM = φ.hasCompactSupport.toSchwartzMap φ.contDiff by
      ext x; rfl,
    show coordFourierMonomial α = coordListFourierMonomial (multiIndexCoordList α) from
      funext fun ξ ↦ (coordListFourierMonomial_multiIndexCoordList α ξ).symm,
    fourierMultiplierCLM_coordListFourierMonomial_apply, length_multiIndexCoordList,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  calc ∫ x, (φ.hasCompactSupport.toSchwartzMap φ.contDiff) x •
          (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (weakMultiDeriv α hα u) : _ → ℂ) x
      = ∫ x, (weakMultiDeriv α hα u : _ → ℂ) x * φ x :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [HasCompactSupport.toSchwartzMap_toFun, coeFn_castLpₗᵢ, smul_eq_mul,
            mul_comm])
    _ = (-1 : ℂ) ^ MultiIndex.degree α *
          ∫ x, (ComplexWkp.toLp u : _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x := by
        rw [weakMultiDeriv_ibp α hα u φ, ← mul_assoc,
          show (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree α = 1 by
            rw [← mul_pow]; norm_num, one_mul]
    _ = (-1 : ℂ) ^ MultiIndex.degree α *
          ∫ x, ((hasCompactSupport_coordinateDeriv (multiIndexCoordList α) φ).toSchwartzMap
            (φ.contDiff.coordinateDeriv (multiIndexCoordList α))) x •
            (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp u) : _ → ℂ) x := by
        congr 1; exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [HasCompactSupport.toSchwartzMap_toFun, coordMultiDeriv_def,
            coeFn_castLpₗᵢ, smul_eq_mul, mul_comm])

private lemma coeFn_sum_lp_vol {N : ℕ} {ι : Type*} {r : ℝ≥0∞} (s : Finset ι)
    (F : ι → Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (∑ i ∈ s, F i : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, (F i : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ r volume
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma castLp_ellipticOpLpL_add_smul_toTemperedDistribution {N m : ℕ} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (c : MultiIndex N → ℂ) (μ : ℝ)
    (a_const : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_eq : ∀ α, a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (a_const α) ⊤ (volume.restrict (TopSet N)))
    (u : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m)) :
    ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ellipticOpLpL ⊤ r m a_const ha_const u +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) : Lp ℂ r volume) :
        𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (ellipticResDenom m c μ)
        ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp u) : Lp ℂ r volume) :
          𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) := by
  let u₀ : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ) :=
    ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp u) : Lp ℂ r volume) :
      𝓢'(_, ℂ))
  let term : {α // α ∈ multiIndicesLe N (2 * m)} →
      Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun α ↦
    (if MultiIndex.degree α.val = 2 * m then c α.val else 0) •
      castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm
        (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u)
  have hcast : castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm
      (ellipticOpLpL ⊤ r m a_const ha_const u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) =
      (-1 : ℂ) ^ m • ∑ α ∈ (multiIndicesLe N (2 * m)).attach, term α +
        ((μ : ℂ) ^ (2 * m)) •
          castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm (ComplexWkp.toLp u) := by
    rw [map_add, map_smul]; congr 1; refine Lp.ext ?_
    have hop : (ellipticOpLpL ⊤ r m a_const ha_const u : _ → ℂ) =ᵐ[volume]
        fun x ↦ (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a_const α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        coeFn_ellipticOpLpL_ae ⊤ r m a_const ha_const u
    have hterms : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        ∀ α : {α // α ∈ multiIndicesLe N (2 * m)}, (term α : _ → ℂ) x =
            a_const α.val x * (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u : _ →
                ℂ) x :=
      ae_all_iff.2 fun α ↦ by
        filter_upwards [Lp.coeFn_smul (if MultiIndex.degree α.val = 2 * m then c α.val else 0)
          (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm
            (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u))] with x hsmul
        rw [show (term α : _ → ℂ) x = _ from hsmul, Pi.smul_apply, smul_eq_mul, coeFn_castLpₗᵢ,
          ha_eq α.val]
    filter_upwards [hop, Lp.coeFn_smul ((-1 : ℂ) ^ m)
        (∑ α ∈ (multiIndicesLe N (2 * m)).attach, term α),
      coeFn_sum_lp_vol (multiIndicesLe N (2 * m)).attach term, hterms] with x h1 h2 h3 h4
    rw [coeFn_castLpₗᵢ, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ (h4 α).symm
  rw [hcast, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
    Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_sum]
  let g_term : {α // α ∈ multiIndicesLe N (2 * m)} → EuclideanSpace ℝ (Fin N) → ℂ := fun α ξ ↦
    (if MultiIndex.degree α.val = 2 * m then c α.val else 0) * coordFourierMonomial α.val ξ
  have hg_term_tg : ∀ α ∈ (multiIndicesLe N (2 * m)).attach, (g_term α).HasTemperateGrowth :=
    fun α _ ↦
      (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coordFourierMonomial α.val)
  let g_sum : EuclideanSpace ℝ (Fin N) → ℂ :=
    fun ξ ↦ ∑ α ∈ (multiIndicesLe N (2 * m)).attach, g_term α ξ
  have hsum_td : ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        ((term α : Lp ℂ r volume) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ g_sum u₀ := by
    rw [show g_sum = fun ξ ↦ ∑ α ∈ (multiIndicesLe N (2 * m)).attach, g_term α ξ from rfl,
      TemperedDistribution.fourierMultiplierCLM_sum (F := ℂ) hg_term_tg, sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; dsimp only [term]
    rw [Lp.toTemperedDistribution_smul,
      weakMultiDeriv_toTemperedDistribution_eq u α.val
          (mem_multiIndicesLe.1 α.property), ← smul_apply,
      ← TemperedDistribution.fourierMultiplierCLM_smul
        (hasTemperateGrowth_coordFourierMonomial α.val)]; rfl
  have hsym_tg : g_sum.HasTemperateGrowth := Function.HasTemperateGrowth.sum hg_term_tg
  have hsym_eq : ((-1 : ℂ) ^ m • g_sum + fun _ ↦ (μ : ℂ) ^ (2 * m)) = ellipticResDenom m c μ :=
    funext fun ξ ↦ by
      have hI : (-1 : ℂ) ^ m * (2 * Real.pi * Complex.I) ^ (2 * m) =
          (2 * Real.pi : ℂ) ^ (2 * m) := by
        rw [mul_pow, pow_mul Complex.I 2 m, Complex.I_sq, mul_left_comm, ← mul_pow]; norm_num
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g_sum, g_term, ellipticResDenom_def,
        constPrincipalSymbol_def]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_attach (multiIndicesLe N (2 * m))
        (fun α ↦ (-1 : ℂ) ^ m * ((if MultiIndex.degree α = 2 * m then c α else 0) *
          coordFourierMonomial α ξ)),
        ← Finset.sum_subset (multiIndicesEq_subset_le N (2 * m)) fun α _ hne ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne (mem_multiIndicesEq.2 h))]; simp]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg : MultiIndex.degree α = 2 * m := mem_multiIndicesEq.1 hα
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hdeg), coordFourierMonomial_def, hdeg]
      calc (-1 : ℂ) ^ m * (c α * ((2 * Real.pi * Complex.I) ^ (2 * m) * (monomialSymbol α ξ : ℂ)))
          = c α * (((-1 : ℂ) ^ m * (2 * Real.pi * Complex.I) ^ (2 * m)) *
              (monomialSymbol α ξ : ℂ)) := by ring
        _ = (2 * Real.pi : ℂ) ^ (2 * m) * (c α * (monomialSymbol α ξ : ℂ)) := by rw [hI]; ring
  have hsmul_tg : ((-1 : ℂ) ^ m • g_sum).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const ((-1 : ℂ) ^ m)).mul hsym_tg
  rw [hsum_td,
    show (-1 : ℂ) ^ m • TemperedDistribution.fourierMultiplierCLM ℂ g_sum u₀ =
      TemperedDistribution.fourierMultiplierCLM ℂ ((-1 : ℂ) ^ m • g_sum) u₀ by
      rw [TemperedDistribution.fourierMultiplierCLM_smul hsym_tg, smul_apply],
    show ((μ : ℂ) ^ (2 * m)) • u₀ =
      TemperedDistribution.fourierMultiplierCLM ℂ (fun _ ↦ (μ : ℂ) ^ (2 * m)) u₀ by
      rw [TemperedDistribution.fourierMultiplierCLM_const, smul_apply,
        ContinuousLinearMap.id_apply],
    ← add_apply,
    ← TemperedDistribution.fourierMultiplierCLM_add hsmul_tg (Function.HasTemperateGrowth.const _),
    hsym_eq]

private lemma res0_mul_ellipticResDenom {N m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) :
    resDerivMultiplier m c μ 0 0 * ellipticResDenom m c μ = fun _ ↦ (1 : ℂ) :=
  funext fun ξ ↦ by
    simp only [Pi.mul_apply, resDerivMultiplier_def, coordFourierMonomial_zero, Nat.cast_zero,
      zero_div, Real.rpow_zero, Complex.ofReal_one, mul_one]
    exact div_mul_cancel₀ 1 (ellipticResDenom_ne_zero hc hμ ξ)

/-- Right-inverse identity: `(L_0 + μ^{2m} I) (wholeSpaceConstResolvent ... f) = f`. -/
theorem ellipticOpLpL_wholeSpaceConstResolvent_add_smul {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_eq : ∀ α : MultiIndex N,
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N)))))
    (f : Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N))))) :
    ellipticOpLpL ⊤ r m a_const ha_const
        (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) +
      ((μ : ℂ) ^ (2 * m)) •
        ComplexWkp.toLp (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f) = f := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_res0 hc hμ
  refine (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm).injective
    (toTemperedDistribution_injective (r := r) ?_)
  rw [castLp_ellipticOpLpL_add_smul_toTemperedDistribution c μ a_const ha_eq ha_const,
    toLp_wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ hA₀ f, castLp_symm_vol,
    toTemperedDistribution_mihlinLpCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0) (hasTemperateGrowth_ellipticResDenom m c μ),
    res0_mul_ellipticResDenom hc hμ, TemperedDistribution.fourierMultiplierCLM_const, one_smul,
    ContinuousLinearMap.id_apply]

/-- Left-inverse identity: `wholeSpaceConstResolvent ... ((L_0 + μ^{2m} I) u) = u`. -/
theorem wholeSpaceConstResolvent_ellipticOpLpL_add_smul {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_eq : ∀ α : MultiIndex N,
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N)))))
    (u : ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m)) :
    wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ
        (ellipticOpLpL ⊤ r m a_const ha_const u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) = u := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_res0 hc hμ
  refine ComplexWkp.toLp_injective
    ((castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm).injective
      (toTemperedDistribution_injective (r := r) ?_))
  rw [toLp_wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ hA₀, castLp_symm_vol,
    toTemperedDistribution_mihlinLpCLM,
    castLp_ellipticOpLpL_add_smul_toTemperedDistribution c μ a_const ha_eq ha_const,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_ellipticResDenom m c μ) (hasTemperateGrowth_resDerivMultiplier hc hμ 0 0),
    mul_comm, res0_mul_ellipticResDenom hc hμ, TemperedDistribution.fourierMultiplierCLM_const,
    one_smul, ContinuousLinearMap.id_apply]

/-- Scale-invariant derivative bounds for `wholeSpaceConstResolvent`:
`μ^{2m - |α|} ‖D^α R_μ f‖_{L^r} ≤ C ‖f‖_{L^r}` with `C > 0` independent of `μ, α, f`. -/
theorem exists_const_norm_weakMultiDeriv_wholeSpaceConstResolvent_le {N m : ℕ} (hN : 1 ≤ N)
    (hm : 1 ≤ m) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (c : MultiIndex N → ℂ) (hc : IsStronglyEllipticConst m c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m)
      (f : Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
        Set (EuclideanSpace ℝ (Fin N))))),
      μ ^ (2 * m - MultiIndex.degree α) *
          ‖weakMultiDeriv α hα (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f)‖ ≤
        C * ‖f‖ := by
  obtain ⟨C_M, hC_M⟩ := exists_const_opNorm_mihlinLpCLM_le hN hr1 hr_top
  choose! Aα hAα using fun (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) ↦
    exists_const_norm_iteratedFDeriv_resDerivMultiplier_le hc (j := 0) (by omega) N
  let A_max : ℝ≥0 := ∑ α ∈ multiIndicesLe N (2 * m), Aα α
  refine ⟨(C_M : ℝ) * (A_max : ℝ) + 1, by positivity, fun {μ} hμ α hα f ↦ ?_⟩
  let A_μ : ℝ≥0 := Aα α * Real.toNNReal (μ ^ ((MultiIndex.degree α + 0 : ℤ) - (2 * m : ℤ)))
  have hA_μ_coe : (A_μ : ℝ) = (Aα α : ℝ) * μ ^ ((MultiIndex.degree α + 0 : ℤ) - (2 * m : ℤ)) := by
    dsimp only [A_μ]; rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  have hA_μ : ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resDerivMultiplier m c μ α 0) ξ‖ ≤ (A_μ : ℝ) / ‖ξ‖ ^ k :=
    fun k hk ξ hξ ↦ by rw [hA_μ_coe]; exact hAα α hα hμ k hk ξ hξ
  rw [weakMultiDeriv_wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ α hα hA_μ f,
    LinearIsometryEquiv.norm_map]
  have hnorm_le : ‖mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ α 0)
      hA_μ (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f)‖ ≤ (C_M : ℝ) * (A_μ : ℝ) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right
        (hC_M _ (hasTemperateGrowth_resDerivMultiplier hc hμ α 0) A_μ hA_μ) (norm_nonneg f)
  have hA_le : (Aα α : ℝ) ≤ (A_max : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := Aα) (fun _ _ ↦ bot_le) (mem_multiIndicesLe.2 hα)
  have hpow_cancel : μ ^ (2 * m - MultiIndex.degree α) *
      μ ^ ((MultiIndex.degree α + 0 : ℤ) - (2 * m : ℤ)) = 1 := by
    rw [← zpow_natCast μ (2 * m - MultiIndex.degree α), ← zpow_add₀ hμ.ne',
      show ((2 * m - MultiIndex.degree α : ℕ) : ℤ) +
        ((MultiIndex.degree α + 0 : ℤ) - (2 * m : ℤ)) = 0 by omega, zpow_zero]
  calc μ ^ (2 * m - MultiIndex.degree α) *
          ‖mihlinLpCLM hN hr1 hr_top (hasTemperateGrowth_resDerivMultiplier hc hμ α 0)
            hA_μ (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N).symm f)‖
      ≤ μ ^ (2 * m - MultiIndex.degree α) * ((C_M : ℝ) * (A_μ : ℝ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (C_M : ℝ) * (Aα α : ℝ) * (μ ^ (2 * m - MultiIndex.degree α) *
          μ ^ ((MultiIndex.degree α + 0 : ℤ) - (2 * m : ℤ))) * ‖f‖ := by rw [hA_μ_coe]; ring
    _ = (C_M : ℝ) * (Aα α : ℝ) * ‖f‖ := by rw [hpow_cancel, mul_one]
    _ ≤ ((C_M : ℝ) * (A_max : ℝ) + 1) * ‖f‖ := by gcongr; nlinarith [C_M.coe_nonneg]

/-- Compatibility of `wholeSpaceConstResolvent` with `SchwartzMap.fourierMultiplierCLM`. -/
theorem toLp_wholeSpaceConstResolvent_schwartz_ae {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    (ComplexWkp.toLp
      (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ
        (castLpₗᵢ (𝕜 := ℂ) (by simp : (volume : Measure (EuclideanSpace ℝ (Fin N))) =
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N)))) (φ.toLp r))) :
        EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)))]
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹) φ := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_res0 hc hμ
  rw [toLp_wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ hA₀, castLp_symm_vol,
    mihlinLpCLM_toLp_schwartz,
    show resDerivMultiplier m c μ 0 0 = fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹ from
      funext fun ξ ↦ by simp [resDerivMultiplier_def]]
  have hcoe : ((SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹) φ).toLp r : _ → ℂ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)))]
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹) φ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using SchwartzMap.coeFn_toLp
      (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹) φ)
      (zero_lt_one.trans hr1).ne' volume
  filter_upwards [hcoe] with x hx; rw [coeFn_castLpₗᵢ, hx]

end SobolevBridgeAndResolvent

end HigherOrderElliptic
