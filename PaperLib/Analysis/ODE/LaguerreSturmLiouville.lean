/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nikiforov–Uvarov Method and Half-Line Laguerre Sturm–Liouville Functions

This module develops the Nikiforov–Uvarov (NU) gauge-reduction method for generalized
hypergeometric-type second-order ordinary differential equations together with the analytic
Rodrigues formula, the orthonormal radial Laguerre Sturm–Liouville eigenfunctions on `(0, ∞)`,
and the one-dimensional half-line Hardy inequality:

1. **Generalized hypergeometric-type ODEs and NU gauge reduction**:
   `ODE.IsHypergeometricTypeSolOn` and `ODE.IsHypergeometricReducedSolOn`, closure properties,
   open-domain `deriv` characterizations, the bidirectional gauge-reduction theorem
   `ODE.isHypergeometricTypeSolOn_iff_reduced`, the zero-discriminant square completion
   `Polynomial.quadratic_eq_sq_of_discriminant_eq_zero`, and exact parameter classification
   (`ODE.nu_linear_gauge_iff`, `ODE.nu_radial_params_of_sq`, `ODE.nu_radial_params`,
   `ODE.nu_radial_discriminant_eq_zero`) for the radial harmonic–centrifugal operator.
2. **Analytic Rodrigues formula and Pearson weight**:
   `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul`, the Pearson weight identity
   `ODE.hasDerivAt_pearsonWeight`, the reduced Laguerre ODE solution
   `ODE.isHypergeometricReducedSolOn_genLaguerre`, and the NU hypergeometric-type gauge solution
   `ODE.isHypergeometricTypeSolOn_laguerreGauge`.
3. **Half-line Laguerre Sturm–Liouville functions and `L²((0, ∞))` orthonormality**:
   `ODE.laguerreSturmFunction`, smoothness and first derivative on `(0, ∞)`, the radial
   Sturm–Liouville eigenvalue equation `ODE.laguerreSturmFunction_ode`, integrability and
   `L²((0, ∞))` orthonormality `ODE.integral_laguerreSturmFunction_mul` (`β > 0`, `ξ > -1`),
   boundary decay at `0⁺` and `∞`, and non-normalizability `ξ ≤ -1` near the origin.
4. **One-dimensional half-line Hardy inequality and active/sharpness witnesses**:
   `ODE.hardy_ineq_halfline` for `C¹` compactly supported functions in `(0, ∞)`, together with
   explicit active and sharpness witnesses.

## Main declarations

* `ODE.IsHypergeometricTypeSolOn`, `ODE.isHypergeometricTypeSolOn_def`,
  `ODE.isHypergeometricTypeSolOn_iff`, `ODE.IsHypergeometricTypeSolOn.mono`,
  `ODE.isHypergeometricTypeSolOn_zero`, `ODE.IsHypergeometricTypeSolOn.smul`,
  `ODE.IsHypergeometricTypeSolOn.neg`, `ODE.IsHypergeometricTypeSolOn.add`,
  `ODE.IsHypergeometricTypeSolOn.sub`, `ODE.isHypergeometricTypeSolOn_of_open`.
* `ODE.IsHypergeometricReducedSolOn`, `ODE.isHypergeometricReducedSolOn_def`,
  `ODE.isHypergeometricReducedSolOn_iff`, `ODE.IsHypergeometricReducedSolOn.mono`,
  `ODE.isHypergeometricReducedSolOn_zero`, `ODE.IsHypergeometricReducedSolOn.smul`,
  `ODE.IsHypergeometricReducedSolOn.neg`, `ODE.IsHypergeometricReducedSolOn.add`,
  `ODE.IsHypergeometricReducedSolOn.sub`, `ODE.isHypergeometricReducedSolOn_of_open`.
* `ODE.isHypergeometricTypeSolOn_iff_reduced`, `Polynomial.quadratic_eq_sq_of_discriminant_eq_zero`,
  `Polynomial.eval_quadratic_eq_sq_of_discriminant_eq_zero`, `ODE.nu_linear_gauge_iff`,
  `ODE.nu_radial_params_of_sq`, `ODE.nu_radial_params`, `ODE.nu_radial_discriminant_eq_zero`.
* `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul`, `ODE.hasDerivAt_pearsonWeight`,
  `ODE.isHypergeometricReducedSolOn_genLaguerre`, `ODE.isHypergeometricTypeSolOn_laguerreGauge`.
* `ODE.laguerreSturmFunction`, `ODE.laguerreSturmFunction_def`,
  `ODE.hasDerivAt_laguerreSturmFunction`, `ODE.contDiffOn_laguerreSturmFunction`,
  `ODE.laguerreSturmFunction_ode`, `ODE.integrableOn_laguerreSturmFunction_mul`,
  `ODE.integral_laguerreSturmFunction_mul`, `ODE.integral_laguerreSturmFunction_sq`,
  `ODE.tendsto_laguerreSturmFunction_zero_right`, `ODE.tendsto_laguerreSturmFunction_atTop`,
  `ODE.not_integrableOn_rpow_half_add_sq_Ioo_of_le_neg_one`.
* `ODE.hardy_ineq_halfline`, `ODE.laguerreSturmFunction_witness_zero`,
  `ODE.isHypergeometricTypeSolOn_witness`, `ODE.not_isHypergeometricTypeSolOn_const_one`,
  `ODE.not_isHypergeometricTypeSolOn_zero_at_root`,
  `ODE.not_integrableOn_rpow_half_add_sq_Ioo_neg_one`, `ODE.hardy_ineq_halfline_witness`.

## References

* Sameer M. Ikhdair, Ramazan Sever, *Relativistic and nonrelativistic bound states of the
  isotonic oscillator by Nikiforov-Uvarov method*, arXiv:1203.1736 (2012) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Generalized Hypergeometric-Type ODEs and Nikiforov–Uvarov Reduction -/

namespace Polynomial

/-- **Zero-discriminant square completion**: for `0 < A` and `B² - 4 A C₀ = 0`,
`C A * X² + C B * X + C C₀ = (C √A * X + C (B / (2 * √A)))²`. -/
theorem quadratic_eq_sq_of_discriminant_eq_zero {A B C₀ : ℝ} (hA : 0 < A)
    (hdisc : B ^ 2 - 4 * A * C₀ = 0) :
    C A * X ^ 2 + C B * X + C C₀ =
      (C (Real.sqrt A) * X + C (B / (2 * Real.sqrt A))) ^ 2 := by
  have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsqrt_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  apply Polynomial.funext; intro s
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hC0 : C₀ = B ^ 2 / (4 * A) := by
    field_simp [hA.ne']; linarith
  rw [hC0]
  field_simp [hsqrt_ne, hA.ne']
  rw [hsq]
  ring

/-- Pointwise evaluation form of `Polynomial.quadratic_eq_sq_of_discriminant_eq_zero`. -/
theorem eval_quadratic_eq_sq_of_discriminant_eq_zero {A B C₀ : ℝ} (hA : 0 < A)
    (hdisc : B ^ 2 - 4 * A * C₀ = 0) (s : ℝ) :
    A * s ^ 2 + B * s + C₀ = (Real.sqrt A * s + B / (2 * Real.sqrt A)) ^ 2 := by
  have h := congrArg (eval s) (quadratic_eq_sq_of_discriminant_eq_zero hA hdisc)
  simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X] using h

end Polynomial

namespace ODE

section Helpers

private lemma hasDerivAt_const_mul_id (c s : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
  simpa only [mul_one] using (hasDerivAt_id' s).const_mul c

private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s :=
  ((hasDerivAt_const_mul_id c s).exp).congr_deriv (by ring)

private lemma rpow_eq_mul_rpow_sub_one {s : ℝ} (hs : 0 < s) (p : ℝ) :
    s ^ p = s * s ^ (p - 1) := by
  have h := Real.rpow_add hs 1 (p - 1)
  rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at h
  exact h

private lemma hasDerivAt_comp_sq {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' (x ^ 2)) :
    HasDerivAt (fun u : ℝ ↦ g (u ^ 2)) (g' * (2 * x)) x := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 x
  exact HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) (h₂ := g) x hg hsq

end Helpers

section HypergeometricDefs

/-- Generalized hypergeometric-type ODE solution on `S : Set ℝ`: there exists `ψ'` such that
at every `s ∈ S`, `σ(s) ≠ 0`, `ψ` has derivative `ψ'(s)` within `S`, and `ψ'` has derivative
`-(τTilde(s) / σ(s)) ψ'(s) - (σTilde(s) / σ(s)²) ψ(s)` within `S`. -/
def IsHypergeometricTypeSolOn (σ τTilde σTilde : ℝ[X]) (S : Set ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ ψ' : ℝ → ℝ, ∀ s ∈ S, σ.eval s ≠ 0 ∧ HasDerivWithinAt ψ (ψ' s) S s ∧
    HasDerivWithinAt ψ' (-(τTilde.eval s / σ.eval s) * ψ' s -
      (σTilde.eval s / (σ.eval s) ^ 2) * ψ s) S s

/-- Definitional unfolding of `ODE.IsHypergeometricTypeSolOn`. -/
theorem isHypergeometricTypeSolOn_def (σ τTilde σTilde : ℝ[X]) (S : Set ℝ) (ψ : ℝ → ℝ) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S ψ =
      (∃ ψ' : ℝ → ℝ, ∀ s ∈ S, σ.eval s ≠ 0 ∧ HasDerivWithinAt ψ (ψ' s) S s ∧
        HasDerivWithinAt ψ' (-(τTilde.eval s / σ.eval s) * ψ' s -
          (σTilde.eval s / (σ.eval s) ^ 2) * ψ s) S s) := by rfl

/-- Characterization of `ODE.IsHypergeometricTypeSolOn`. -/
@[simp, grind =]
theorem isHypergeometricTypeSolOn_iff {σ τTilde σTilde : ℝ[X]} {S : Set ℝ} {ψ : ℝ → ℝ} :
    IsHypergeometricTypeSolOn σ τTilde σTilde S ψ ↔
      ∃ ψ' : ℝ → ℝ, ∀ s ∈ S, σ.eval s ≠ 0 ∧ HasDerivWithinAt ψ (ψ' s) S s ∧
        HasDerivWithinAt ψ' (-(τTilde.eval s / σ.eval s) * ψ' s -
          (σTilde.eval s / (σ.eval s) ^ 2) * ψ s) S s := by rfl

section HypergeometricTypeProps

variable {σ τTilde σTilde : ℝ[X]} {S T : Set ℝ} {ψ ψ₁ ψ₂ : ℝ → ℝ}

/-- Restriction of a hypergeometric-type solution from `S` to `T ⊆ S`. -/
theorem IsHypergeometricTypeSolOn.mono (h : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ)
    (hTS : T ⊆ S) : IsHypergeometricTypeSolOn σ τTilde σTilde T ψ :=
  let ⟨ψ', hψ'⟩ := h
  ⟨ψ', fun s hs ↦ let ⟨hσ, h1, h2⟩ := hψ' s (hTS hs); ⟨hσ, h1.mono hTS, h2.mono hTS⟩⟩

/-- The zero function solves any hypergeometric-type equation on `S` where `σ` does not vanish. -/
theorem isHypergeometricTypeSolOn_zero (hσ : ∀ s ∈ S, σ.eval s ≠ 0) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun s hs ↦ ⟨hσ s hs, hasDerivWithinAt_const s S (0 : ℝ), by
    simpa only [mul_zero, neg_zero, sub_zero] using hasDerivWithinAt_const s S (0 : ℝ)⟩⟩

/-- Scalar multiplication of a hypergeometric-type solution on `S`. -/
theorem IsHypergeometricTypeSolOn.smul (h : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ)
    (c : ℝ) : IsHypergeometricTypeSolOn σ τTilde σTilde S (c • ψ) := by
  obtain ⟨ψ', hψ'⟩ := h
  refine ⟨c • ψ', fun s hs ↦ ?_⟩
  obtain ⟨hσ, h1, h2⟩ := hψ' s hs
  refine ⟨hσ, h1.const_smul c, (h2.const_smul c).congr_deriv ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation of a hypergeometric-type solution on `S`. -/
theorem IsHypergeometricTypeSolOn.neg (h : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S (-ψ) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Sum of two hypergeometric-type solutions on `S`. -/
theorem IsHypergeometricTypeSolOn.add (h₁ : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ₁)
    (h₂ : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ₂) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S (ψ₁ + ψ₂) := by
  obtain ⟨ψ₁', hψ₁'⟩ := h₁; obtain ⟨ψ₂', hψ₂'⟩ := h₂
  refine ⟨ψ₁' + ψ₂', fun s hs ↦ ?_⟩
  obtain ⟨hσ, h1a, h1b⟩ := hψ₁' s hs; obtain ⟨_, h2a, h2b⟩ := hψ₂' s hs
  refine ⟨hσ, h1a.add h2a, (h1b.add h2b).congr_deriv ?_⟩
  simp only [Pi.add_apply]; ring

/-- Difference of two hypergeometric-type solutions on `S`. -/
theorem IsHypergeometricTypeSolOn.sub (h₁ : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ₁)
    (h₂ : IsHypergeometricTypeSolOn σ τTilde σTilde S ψ₂) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S (ψ₁ - ψ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Open-domain `deriv` characterization of `ODE.IsHypergeometricTypeSolOn`. -/
theorem isHypergeometricTypeSolOn_of_open (hS : IsOpen S) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S ψ ↔
      ∀ s ∈ S, σ.eval s ≠ 0 ∧ DifferentiableAt ℝ ψ s ∧ DifferentiableAt ℝ (deriv ψ) s ∧
        deriv (deriv ψ) s + (τTilde.eval s / σ.eval s) * deriv ψ s +
          (σTilde.eval s / (σ.eval s) ^ 2) * ψ s = 0 := by
  constructor
  · rintro ⟨ψ', hψ'⟩ s hs
    have hmem : S ∈ 𝓝 s := hS.mem_nhds hs
    have h1 : HasDerivAt ψ (ψ' s) s := (hψ' s hs).2.1.hasDerivAt hmem
    have hev : deriv ψ =ᶠ[𝓝 s] ψ' := Filter.eventually_of_mem hmem fun t ht ↦
      ((hψ' t ht).2.1.hasDerivAt (hS.mem_nhds ht)).deriv
    have h2 : HasDerivAt (deriv ψ)
        (-(τTilde.eval s / σ.eval s) * ψ' s - (σTilde.eval s / (σ.eval s) ^ 2) * ψ s) s :=
      ((hψ' s hs).2.2.hasDerivAt hmem).congr_of_eventuallyEq hev
    refine ⟨(hψ' s hs).1, h1.differentiableAt, h2.differentiableAt, ?_⟩
    rw [h1.deriv, h2.deriv]; ring
  · intro h
    refine ⟨deriv ψ, fun s hs ↦ ?_⟩
    obtain ⟨hσ, hd1, hd2, heq⟩ := h s hs
    refine ⟨hσ, hd1.hasDerivAt.hasDerivWithinAt, hd2.hasDerivAt.hasDerivWithinAt.congr_deriv ?_⟩
    linear_combination heq

end HypergeometricTypeProps

/-- Cleared-denominator reduced hypergeometric-type ODE solution `σ y'' + τ y' + λ y = 0` on
`S : Set ℝ`. -/
def IsHypergeometricReducedSolOn (σ τ : ℝ[X]) (lam : ℝ → ℝ) (S : Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' y'' : ℝ → ℝ, ∀ s ∈ S, HasDerivWithinAt y (y' s) S s ∧
    HasDerivWithinAt y' (y'' s) S s ∧
    σ.eval s * y'' s + τ.eval s * y' s + lam s * y s = 0

/-- Definitional unfolding of `ODE.IsHypergeometricReducedSolOn`. -/
theorem isHypergeometricReducedSolOn_def (σ τ : ℝ[X]) (lam : ℝ → ℝ) (S : Set ℝ) (y : ℝ → ℝ) :
    IsHypergeometricReducedSolOn σ τ lam S y =
      (∃ y' y'' : ℝ → ℝ, ∀ s ∈ S, HasDerivWithinAt y (y' s) S s ∧
        HasDerivWithinAt y' (y'' s) S s ∧
        σ.eval s * y'' s + τ.eval s * y' s + lam s * y s = 0) := by rfl

/-- Characterization of `ODE.IsHypergeometricReducedSolOn`. -/
@[simp, grind =]
theorem isHypergeometricReducedSolOn_iff {σ τ : ℝ[X]} {lam : ℝ → ℝ} {S : Set ℝ} {y : ℝ → ℝ} :
    IsHypergeometricReducedSolOn σ τ lam S y ↔
      ∃ y' y'' : ℝ → ℝ, ∀ s ∈ S, HasDerivWithinAt y (y' s) S s ∧
        HasDerivWithinAt y' (y'' s) S s ∧
        σ.eval s * y'' s + τ.eval s * y' s + lam s * y s = 0 := by rfl

section HypergeometricReducedProps

variable {σ τ : ℝ[X]} {lam : ℝ → ℝ} {S T : Set ℝ} {y y₁ y₂ : ℝ → ℝ}

/-- Restriction of a reduced hypergeometric-type solution from `S` to `T ⊆ S`. -/
theorem IsHypergeometricReducedSolOn.mono (h : IsHypergeometricReducedSolOn σ τ lam S y)
    (hTS : T ⊆ S) : IsHypergeometricReducedSolOn σ τ lam T y :=
  let ⟨y', y'', hy⟩ := h
  ⟨y', y'', fun s hs ↦ let ⟨h1, h2, heq⟩ := hy s (hTS hs); ⟨h1.mono hTS, h2.mono hTS, heq⟩⟩

/-- The zero function solves every reduced hypergeometric-type equation on `S`. -/
theorem isHypergeometricReducedSolOn_zero (σ τ : ℝ[X]) (lam : ℝ → ℝ) (S : Set ℝ) :
    IsHypergeometricReducedSolOn σ τ lam S (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun s _ ↦ ⟨hasDerivWithinAt_const s S (0 : ℝ),
    hasDerivWithinAt_const s S (0 : ℝ), by ring⟩⟩

/-- Scalar multiplication of a reduced hypergeometric-type solution on `S`. -/
theorem IsHypergeometricReducedSolOn.smul (h : IsHypergeometricReducedSolOn σ τ lam S y)
    (c : ℝ) : IsHypergeometricReducedSolOn σ τ lam S (c • y) := by
  obtain ⟨y', y'', hy⟩ := h
  refine ⟨c • y', c • y'', fun s hs ↦ ?_⟩
  obtain ⟨h1, h2, heq⟩ := hy s hs
  refine ⟨h1.const_smul c, h2.const_smul c, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * heq

/-- Negation of a reduced hypergeometric-type solution on `S`. -/
theorem IsHypergeometricReducedSolOn.neg (h : IsHypergeometricReducedSolOn σ τ lam S y) :
    IsHypergeometricReducedSolOn σ τ lam S (-y) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Sum of two reduced hypergeometric-type solutions on `S`. -/
theorem IsHypergeometricReducedSolOn.add (h₁ : IsHypergeometricReducedSolOn σ τ lam S y₁)
    (h₂ : IsHypergeometricReducedSolOn σ τ lam S y₂) :
    IsHypergeometricReducedSolOn σ τ lam S (y₁ + y₂) := by
  obtain ⟨y₁', y₁'', hy₁⟩ := h₁; obtain ⟨y₂', y₂'', hy₂⟩ := h₂
  refine ⟨y₁' + y₂', y₁'' + y₂'', fun s hs ↦ ?_⟩
  obtain ⟨h1a, h1b, heq1⟩ := hy₁ s hs; obtain ⟨h2a, h2b, heq2⟩ := hy₂ s hs
  refine ⟨h1a.add h2a, h1b.add h2b, ?_⟩
  simp only [Pi.add_apply]; linear_combination heq1 + heq2

/-- Difference of two reduced hypergeometric-type solutions on `S`. -/
theorem IsHypergeometricReducedSolOn.sub (h₁ : IsHypergeometricReducedSolOn σ τ lam S y₁)
    (h₂ : IsHypergeometricReducedSolOn σ τ lam S y₂) :
    IsHypergeometricReducedSolOn σ τ lam S (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Open-domain `deriv` characterization of `ODE.IsHypergeometricReducedSolOn`. -/
theorem isHypergeometricReducedSolOn_of_open (hS : IsOpen S) :
    IsHypergeometricReducedSolOn σ τ lam S y ↔
      ∀ s ∈ S, DifferentiableAt ℝ y s ∧ DifferentiableAt ℝ (deriv y) s ∧
        σ.eval s * deriv (deriv y) s + τ.eval s * deriv y s + lam s * y s = 0 := by
  constructor
  · rintro ⟨y', y'', hy⟩ s hs
    have hmem : S ∈ 𝓝 s := hS.mem_nhds hs
    have h1 : HasDerivAt y (y' s) s := (hy s hs).1.hasDerivAt hmem
    have hev : deriv y =ᶠ[𝓝 s] y' := Filter.eventually_of_mem hmem fun t ht ↦
      ((hy t ht).1.hasDerivAt (hS.mem_nhds ht)).deriv
    have h2 : HasDerivAt (deriv y) (y'' s) s :=
      ((hy s hs).2.1.hasDerivAt hmem).congr_of_eventuallyEq hev
    refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
    rw [h1.deriv, h2.deriv]; exact (hy s hs).2.2
  · intro h
    refine ⟨deriv y, deriv (deriv y), fun s hs ↦ ?_⟩
    obtain ⟨hd1, hd2, heq⟩ := h s hs
    exact ⟨hd1.hasDerivAt.hasDerivWithinAt, hd2.hasDerivAt.hasDerivWithinAt, heq⟩

end HypergeometricReducedProps

end HypergeometricDefs

section NUReduction

/-- **Nikiforov–Uvarov gauge-reduction theorem.** On open `S : Set ℝ`, if `ψ s = Ω s * y s` on `S`,
`Ω s ≠ 0`, `σ.eval s ≠ 0`, `HasDerivWithinAt Ω (π.eval s / σ.eval s * Ω s) S s` on `S`, and
`π² + (τTilde - σ') π + σTilde = C k * σ`, then `ψ` solves the hypergeometric-type equation for
`(σ, τTilde, σTilde)` on `S` iff `y` solves the reduced equation for
`(σ, τTilde + 2 * π, fun s ↦ k + π.derivative.eval s)` on `S`. -/
theorem isHypergeometricTypeSolOn_iff_reduced {σ τTilde σTilde π : ℝ[X]} {k : ℝ}
    {S : Set ℝ} (hS : IsOpen S) {Ω ψ y : ℝ → ℝ}
    (hψ : ∀ s ∈ S, ψ s = Ω s * y s)
    (hΩ : ∀ s ∈ S, Ω s ≠ 0 ∧ σ.eval s ≠ 0 ∧
      HasDerivWithinAt Ω (π.eval s / σ.eval s * Ω s) S s)
    (hNU : π ^ 2 + (τTilde - σ.derivative) * π + σTilde = C k * σ) :
    IsHypergeometricTypeSolOn σ τTilde σTilde S ψ ↔
      IsHypergeometricReducedSolOn σ (τTilde + 2 * π) (fun s ↦ k + π.derivative.eval s) S y := by
  have hΩ_deriv : ∀ s ∈ S, HasDerivAt Ω (π.eval s / σ.eval s * Ω s) s :=
    fun s hs ↦ (hΩ s hs).2.2.hasDerivAt (hS.mem_nhds hs)
  have hpi_sig : ∀ s ∈ S, HasDerivAt (fun t ↦ π.eval t / σ.eval t)
      ((π.derivative.eval s * σ.eval s - π.eval s * σ.derivative.eval s) / (σ.eval s) ^ 2) s :=
    fun s hs ↦ (π.hasDerivAt s).div (σ.hasDerivAt s) (hΩ s hs).2.1
  rw [isHypergeometricTypeSolOn_of_open hS, isHypergeometricReducedSolOn_of_open hS]
  constructor
  · intro h s hs
    obtain ⟨hΩ_ne, hσ_ne, _⟩ := hΩ s hs
    obtain ⟨_, hdψ, hdψ', heqψ⟩ := h s hs
    have hy_ev : y =ᶠ[𝓝 s] fun t ↦ ψ t / Ω t :=
      Filter.eventually_of_mem (hS.mem_nhds hs) fun t ht ↦ by
        dsimp only; rw [hψ t ht, mul_div_cancel_left₀ _ (hΩ t ht).1]
    have hdy_ev : deriv y =ᶠ[𝓝 s]
        fun t ↦ (deriv ψ t - (π.eval t / σ.eval t) * ψ t) / Ω t :=
      Filter.eventually_of_mem (hS.mem_nhds hs) fun t ht ↦ by
        obtain ⟨hΩt, _, _⟩ := hΩ t ht; obtain ⟨_, hdψt, _, _⟩ := h t ht
        have hyt : y =ᶠ[𝓝 t] fun u ↦ ψ u / Ω u :=
          Filter.eventually_of_mem (hS.mem_nhds ht) fun u hu ↦ by
            dsimp only; rw [hψ u hu, mul_div_cancel_left₀ _ (hΩ u hu).1]
        rw [((hdψt.hasDerivAt.div (hΩ_deriv t ht) hΩt).congr_of_eventuallyEq hyt).deriv]
        dsimp only; rw [hψ t ht]; field_simp [hΩt]
    have hdy_at : HasDerivAt y ((deriv ψ s - (π.eval s / σ.eval s) * ψ s) / Ω s) s := by
      refine ((hdψ.hasDerivAt.div (hΩ_deriv s hs) hΩ_ne).congr_of_eventuallyEq hy_ev).congr_deriv ?_
      field_simp [hΩ_ne]
    have hd_num : HasDerivAt (fun t ↦ deriv ψ t - (π.eval t / σ.eval t) * ψ t)
        (deriv (deriv ψ) s -
          (((π.derivative.eval s * σ.eval s - π.eval s * σ.derivative.eval s) / (σ.eval s) ^ 2) *
            ψ s + (π.eval s / σ.eval s) * deriv ψ s)) s :=
      hdψ'.hasDerivAt.sub ((hpi_sig s hs).mul hdψ.hasDerivAt)
    have hd2_quot := (hd_num.div (hΩ_deriv s hs) hΩ_ne).congr_of_eventuallyEq hdy_ev
    refine ⟨hdy_at.differentiableAt, hd2_quot.differentiableAt, ?_⟩
    have hNU_s := congrArg (eval s) hNU
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_ofNat] at hNU_s ⊢
    have hσT : σTilde.eval s = k * σ.eval s -
        (π.eval s ^ 2 + (τTilde.eval s - σ.derivative.eval s) * π.eval s) := by linarith
    have hddψ : deriv (deriv ψ) s = -((τTilde.eval s / σ.eval s) * deriv ψ s +
        (σTilde.eval s / (σ.eval s) ^ 2) * (Ω s * y s)) := by
      rw [hψ s hs] at heqψ; linarith
    rw [hdy_at.deriv, hd2_quot.deriv, hψ s hs, hddψ, hσT]
    field_simp [hΩ_ne, hσ_ne]; ring
  · intro h s hs
    obtain ⟨hΩ_ne, hσ_ne, _⟩ := hΩ s hs
    obtain ⟨hdy, hdy', heqy⟩ := h s hs
    have hψ_ev : ψ =ᶠ[𝓝 s] fun t ↦ Ω t * y t :=
      Filter.eventually_of_mem (hS.mem_nhds hs) fun t ht ↦ hψ t ht
    have hdψ_ev : deriv ψ =ᶠ[𝓝 s]
        fun t ↦ (π.eval t / σ.eval t * Ω t) * y t + Ω t * deriv y t :=
      Filter.eventually_of_mem (hS.mem_nhds hs) fun t ht ↦ by
        obtain ⟨hdyt, _, _⟩ := h t ht
        have hψt : ψ =ᶠ[𝓝 t] fun u ↦ Ω u * y u :=
          Filter.eventually_of_mem (hS.mem_nhds ht) fun u hu ↦ hψ u hu
        exact (((hΩ_deriv t ht).mul hdyt.hasDerivAt).congr_of_eventuallyEq hψt).deriv
    have hdψ_at : HasDerivAt ψ ((π.eval s / σ.eval s * Ω s) * y s + Ω s * deriv y s) s :=
      ((hΩ_deriv s hs).mul hdy.hasDerivAt).congr_of_eventuallyEq hψ_ev
    have hd_Omega_prime : HasDerivAt (fun t ↦ π.eval t / σ.eval t * Ω t)
        (((π.derivative.eval s * σ.eval s - π.eval s * σ.derivative.eval s) / (σ.eval s) ^ 2) *
          Ω s + (π.eval s / σ.eval s) * (π.eval s / σ.eval s * Ω s)) s :=
      (hpi_sig s hs).mul (hΩ_deriv s hs)
    have hd2_sum := ((hd_Omega_prime.mul hdy.hasDerivAt).add
      ((hΩ_deriv s hs).mul hdy'.hasDerivAt)).congr_of_eventuallyEq hdψ_ev
    refine ⟨hσ_ne, hdψ_at.differentiableAt, hd2_sum.differentiableAt, ?_⟩
    have hNU_s := congrArg (eval s) hNU
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_ofNat] at hNU_s heqy ⊢
    have hσT : σTilde.eval s = k * σ.eval s -
        (π.eval s ^ 2 + (τTilde.eval s - σ.derivative.eval s) * π.eval s) := by linarith
    rw [hdψ_at.deriv, hd2_sum.deriv, hψ s hs, hσT]
    field_simp [hσ_ne]
    linear_combination Ω s * σ.eval s * heqy

/-- Exact classification of linear Nikiforov–Uvarov gauges `π = C a * X + C b` for
`σ = 2 * X`, `τTilde = C 1`, and `σTilde = C (-β²) * X² + C ε * X - C α`. -/
theorem nu_linear_gauge_iff (β ε α a b k : ℝ) :
    (C a * X + C b) ^ 2 + (C 1 - (2 * X).derivative) * (C a * X + C b) +
        (C (-β ^ 2) * X ^ 2 + C ε * X - C α) = C k * (2 * X) ↔
      a ^ 2 = β ^ 2 ∧ (b - 1 / 2) ^ 2 = α + 1 / 4 ∧ 2 * k - ε = 2 * a * (b - 1 / 2) := by
  have hderiv : (2 * X : ℝ[X]).derivative = C 2 := by
    rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm, derivative_C_mul_X]
  rw [hderiv]
  constructor
  · intro h
    have hexp : C (a ^ 2 - β ^ 2) * X ^ 2 + C (2 * a * (b - 1 / 2) - (2 * k - ε)) * X +
        C ((b - 1 / 2) ^ 2 - (α + 1 / 4)) = 0 := by
      apply Polynomial.funext; intro s
      have hs := congrArg (eval s) h
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hs ⊢
      rw [eval_zero]
      linear_combination hs
    have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hexp
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hexp
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero] at hc0 hc1 hc2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hk⟩
    apply Polynomial.funext; intro s
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    linear_combination s ^ 2 * ha + hb - s * hk

/-- Explicit Nikiforov–Uvarov parameter identities for `σ = 2 * X`, `τTilde = C 1`,
`σTilde = C (-β²) * X² + C ε * X - C α`, and any `ξ : ℝ` with `ξ² = α + 1 / 4`, taking
`π = C (1 / 2 + ξ) - C β * X` and `k = ε / 2 - β * ξ`. -/
theorem nu_radial_params_of_sq (β ε α ξ : ℝ) (hξ : ξ ^ 2 = α + 1 / 4) :
    let π : ℝ[X] := C (1 / 2 + ξ) - C β * X
    let k : ℝ := ε / 2 - β * ξ
    π ^ 2 + (C 1 - (2 * X).derivative) * π + (C (-β ^ 2) * X ^ 2 + C ε * X - C α) =
        C k * (2 * X) ∧
      C 1 + 2 * π = C (2 * (ξ + 1)) - C (2 * β) * X ∧
      ∀ s : ℝ, k + π.derivative.eval s = ε / 2 - β * (ξ + 1) := by
  dsimp only
  have hpi : C (1 / 2 + ξ) - C β * X = C (-β) * X + C (1 / 2 + ξ) := by
    apply Polynomial.funext; intro s; simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]; ring
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · rw [hpi, nu_linear_gauge_iff]; refine ⟨by ring, ?_, by ring⟩; linear_combination hξ
  · apply Polynomial.funext; intro s
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_ofNat]; ring
  · have hd : (C (1 / 2 + ξ) - C β * X).derivative = C (-β) := by
      rw [derivative_sub, derivative_C, zero_sub, derivative_C_mul_X, map_neg]
    rw [hd, eval_C]; ring

/-- Explicit Nikiforov–Uvarov parameter selection for `0 < β` and `-1 / 4 ≤ α`, taking the
nonnegative root `ξ = √(α + 1 / 4)`. -/
theorem nu_radial_params {β α : ℝ} (hβ : 0 < β) (hα : -1 / 4 ≤ α) (ε : ℝ) :
    let ξ : ℝ := Real.sqrt (α + 1 / 4)
    let π : ℝ[X] := C (1 / 2 + ξ) - C β * X
    let k : ℝ := ε / 2 - β * ξ
    0 ≤ ξ ∧ ξ ^ 2 = α + 1 / 4 ∧
      π ^ 2 + (C 1 - (2 * X).derivative) * π + (C (-β ^ 2) * X ^ 2 + C ε * X - C α) =
        C k * (2 * X) ∧
      C 1 + 2 * π = C (2 * (ξ + 1)) - C (2 * β) * X ∧
      (C 1 + 2 * π).derivative = C (-2 * β) ∧
      (∀ s : ℝ, (C 1 + 2 * π).derivative.eval s < 0) ∧
      ∀ s : ℝ, k + π.derivative.eval s = ε / 2 - β * (ξ + 1) := by
  dsimp only
  have hsq : Real.sqrt (α + 1 / 4) ^ 2 = α + 1 / 4 := Real.sq_sqrt (by linarith)
  obtain ⟨h1, h2, h3⟩ := nu_radial_params_of_sq β ε α (Real.sqrt (α + 1 / 4)) hsq
  have hder : (C (1 : ℝ) + 2 * (C (1 / 2 + Real.sqrt (α + 1 / 4)) - C β * X)).derivative =
      C (-2 * β) := by
    rw [h2, derivative_sub, derivative_C, zero_sub, derivative_C_mul_X, ← map_neg, neg_mul]
  refine ⟨Real.sqrt_nonneg _, hsq, h1, h2, hder, fun s ↦ ?_, h3⟩
  rw [hder, eval_C]; linarith

/-- Discriminant characterization for the radial harmonic–centrifugal gauge: if
`π = C a * X + C b` satisfies the NU polynomial identity with `0 < β` and `a < 0`, then `a = -β`,
`(2 * k - ε)² - 4 * β² * (α + 1 / 4) = 0`, and
`(π - C (1 / 2))² = (C β * X + C ((2 * k - ε) / (2 * β)))²`. -/
theorem nu_radial_discriminant_eq_zero {β : ℝ} (hβ : 0 < β) {α ε a b k : ℝ} (ha : a < 0)
    (hNU : (C a * X + C b) ^ 2 + (C 1 - (2 * X).derivative) * (C a * X + C b) +
      (C (-β ^ 2) * X ^ 2 + C ε * X - C α) = C k * (2 * X)) :
    a = -β ∧ (2 * k - ε) ^ 2 - 4 * β ^ 2 * (α + 1 / 4) = 0 ∧
      ((C a * X + C b) - C (1 / 2)) ^ 2 =
        (C β * X + C ((2 * k - ε) / (2 * β))) ^ 2 := by
  obtain ⟨ha_sq, hb_sq, hk⟩ := (nu_linear_gauge_iff β ε α a b k).mp hNU
  have ha_eq : a = -β := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with rfl | rfl
    · exact absurd ha (not_lt.mpr hβ.le)
    · rfl
  have hdisc : (2 * k - ε) ^ 2 - 4 * β ^ 2 * (α + 1 / 4) = 0 := by
    rw [hk, ha_eq]; linear_combination 4 * β ^ 2 * hb_sq
  have hcomp : ((C a * X + C b) - C (1 / 2)) ^ 2 =
      C (β ^ 2) * X ^ 2 + C (2 * k - ε) * X + C (α + 1 / 4) := by
    apply Polynomial.funext; intro s
    simp only [eval_pow, eval_sub, eval_add, eval_mul, eval_C, eval_X]
    rw [ha_eq] at hk ⊢; linear_combination -s * hk + hb_sq
  have hsq := Polynomial.quadratic_eq_sq_of_discriminant_eq_zero (sq_pos_of_pos hβ) hdisc
  rw [Real.sqrt_sq hβ.le] at hsq
  exact ⟨ha_eq, hdisc, by rw [hcomp, hsq]⟩

end NUReduction

end ODE

/-! ### 2. Analytic Rodrigues Formula and Pearson Weight -/

namespace Polynomial

section Rodrigues

open scoped Nat

/-- **Analytic Rodrigues formula** for generalized Laguerre polynomials: for all `α β : ℝ`,
`n : ℕ`, and `0 < s`,
`iteratedDeriv n (fun t ↦ t ^ (α + n) * exp (-β * t)) s =`
`(n ! : ℝ) * s ^ α * exp (-β * s) * L_n^(α)(β s)`. -/
theorem iteratedDeriv_rpow_mul_exp_neg_mul (α β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ (α + n) * Real.exp (-β * t)) s =
      (n ! : ℝ) * s ^ α * Real.exp (-β * s) * (genLaguerre ℝ α n).eval (β * s) := by
  induction n generalizing α s with
  | zero => simp
  | succ n ih =>
    have hfun : (fun t : ℝ ↦ t ^ (α + ((n + 1 : ℕ) : ℝ)) * Real.exp (-β * t)) =
        fun t : ℝ ↦ t ^ ((α + 1) + (n : ℝ)) * Real.exp (-β * t) := by
      ext t; rw [show α + ((n + 1 : ℕ) : ℝ) = (α + 1) + (n : ℝ) by push_cast; ring]
    rw [hfun, iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ ↦ t ^ ((α + 1) + (n : ℝ)) * Real.exp (-β * t)) =ᶠ[𝓝 s]
        fun t : ℝ ↦ (n ! : ℝ) * t ^ (α + 1) * Real.exp (-β * t) *
          (genLaguerre ℝ (α + 1) n).eval (β * t) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun _ ht ↦ ih (α + 1) ht
    rw [hev.deriv_eq]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * s ^ α) s := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hs.ne')
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * s)) s :=
      ((hasDerivAt_id' s).const_mul (-β)).exp.congr_deriv (by ring)
    have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ (α + 1) n).eval (β * t))
        ((genLaguerre ℝ (α + 1) n).derivative.eval (β * s) * β) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul β
      refine (((genLaguerre ℝ (α + 1) n).hasDerivAt (β * s)).comp s hlin).congr_deriv ?_; ring
    have hprod : HasDerivAt
        (fun t : ℝ ↦ (n ! : ℝ) * t ^ (α + 1) * Real.exp (-β * t) *
          (genLaguerre ℝ (α + 1) n).eval (β * t))
        (((n ! : ℝ) * ((α + 1) * s ^ α) * Real.exp (-β * s) +
          (n ! : ℝ) * s ^ (α + 1) * (-β * Real.exp (-β * s))) *
          (genLaguerre ℝ (α + 1) n).eval (β * s) +
          ((n ! : ℝ) * s ^ (α + 1) * Real.exp (-β * s)) *
          ((genLaguerre ℝ (α + 1) n).derivative.eval (β * s) * β)) s :=
      ((hd_pow.const_mul (n ! : ℝ)).mul hd_exp).mul hd_poly
    rw [hprod.deriv]
    have hpow : s ^ (α + 1) = s * s ^ α := by rw [Real.rpow_add hs, Real.rpow_one, mul_comm]
    have hlad := congrArg (eval (β * s)) (X_mul_derivative_genLaguerre_add_mul ℝ α n)
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad
    rw [hpow, Nat.factorial_succ]; push_cast
    linear_combination (n ! : ℝ) * s ^ α * Real.exp (-β * s) * hlad

end Rodrigues

end Polynomial

namespace ODE

section PearsonAndLaguerre

/-- **Pearson weight differential equation** for `σ = 2 * X`, `τ = C (2 * (ξ + 1)) - C (2 * β) * X`,
and `ρ(t) = t ^ ξ * exp (-β * t)`: `((2 * t) * ρ(t))' = (2 * (ξ + 1) - 2 * β * s) * ρ(s)`. -/
theorem hasDerivAt_pearsonWeight (β ξ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ (2 * t) * (t ^ ξ * Real.exp (-β * t)))
      ((2 * (ξ + 1) - 2 * β * s) * (s ^ ξ * Real.exp (-β * s))) s := by
  have hd_lin := hasDerivAt_const_mul_id 2 s
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ ξ) (ξ * s ^ (ξ - 1)) s :=
    Real.hasDerivAt_rpow_const (p := ξ) (Or.inl hs.ne')
  have hd_exp := hasDerivAt_exp_const_mul (-β) s
  refine (hd_lin.mul (hd_pow.mul hd_exp)).congr_deriv ?_
  have hpow := (rpow_eq_mul_rpow_sub_one hs ξ).symm
  dsimp only [Pi.mul_apply]
  linear_combination 2 * ξ * Real.exp (-β * s) * hpow

/-- The rescaled Laguerre polynomial `s ↦ L_n^(ξ)(β s)` satisfies the reduced hypergeometric-type
equation with `σ = 2 * X`, `τ = C (2 * (ξ + 1)) - C (2 * β) * X`, and `λ = 2 * n * β` on `S`. -/
theorem isHypergeometricReducedSolOn_genLaguerre (β ξ : ℝ) (n : ℕ) (S : Set ℝ) :
    IsHypergeometricReducedSolOn (2 * X) (C (2 * (ξ + 1)) - C (2 * β) * X)
      (fun _ ↦ 2 * (n : ℝ) * β) S (fun s ↦ (Polynomial.genLaguerre ℝ ξ n).eval (β * s)) := by
  let P := Polynomial.genLaguerre ℝ ξ n
  refine ⟨fun s ↦ β * P.derivative.eval (β * s),
    fun s ↦ β ^ 2 * P.derivative.derivative.eval (β * s), fun s _ ↦ ?_⟩
  have hlin := hasDerivAt_const_mul_id β s
  have h1 : HasDerivAt (fun t : ℝ ↦ P.eval (β * t)) (β * P.derivative.eval (β * s)) s := by
    refine ((P.hasDerivAt (β * s)).comp s hlin).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ β * P.derivative.eval (β * t))
      (β ^ 2 * P.derivative.derivative.eval (β * s)) s := by
    refine (((P.derivative.hasDerivAt (β * s)).comp s hlin).const_mul β).congr_deriv ?_; ring
  refine ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt, ?_⟩
  have hode := congrArg (eval (β * s)) (Polynomial.genLaguerre_ode ℝ ξ n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  simp only [eval_mul, eval_ofNat, eval_X, eval_sub, eval_C]
  linear_combination 2 * β * hode

/-- Combining `ODE.isHypergeometricTypeSolOn_iff_reduced` and
`ODE.isHypergeometricReducedSolOn_genLaguerre`,
`ψ s = s ^ (1 / 4 + ξ / 2) * exp (-(1 / 2) * β * s) * L_n^(ξ)(β s)` solves the
hypergeometric-type ODE on `(0, ∞)` with `σ = 2 * X`, `τTilde = C 1`, and
`σTilde = C (-β²) * X² + C (2 * β * (2 * n + 1 + ξ)) * X - C (ξ² - 1 / 4)`. -/
theorem isHypergeometricTypeSolOn_laguerreGauge (β ξ : ℝ) (n : ℕ) :
    IsHypergeometricTypeSolOn (2 * X) (C 1)
      (C (-β ^ 2) * X ^ 2 + C (2 * β * (2 * (n : ℝ) + 1 + ξ)) * X - C (ξ ^ 2 - 1 / 4))
      (Set.Ioi 0)
      (fun s ↦ s ^ (1 / 4 + ξ / 2) * Real.exp (-(1 / 2) * β * s) *
        (Polynomial.genLaguerre ℝ ξ n).eval (β * s)) := by
  let Ω : ℝ → ℝ := fun s ↦ s ^ (1 / 4 + ξ / 2) * Real.exp (-(1 / 2) * β * s)
  let y : ℝ → ℝ := fun s ↦ (Polynomial.genLaguerre ℝ ξ n).eval (β * s)
  let ε : ℝ := 2 * β * (2 * (n : ℝ) + 1 + ξ)
  let α : ℝ := ξ ^ 2 - 1 / 4
  let π : ℝ[X] := C (1 / 2 + ξ) - C β * X
  let k : ℝ := ε / 2 - β * ξ
  obtain ⟨hNU, hτ, hlam⟩ := nu_radial_params_of_sq β ε α ξ (by ring : ξ ^ 2 = α + 1 / 4)
  have hΩ : ∀ s ∈ Set.Ioi (0 : ℝ), Ω s ≠ 0 ∧ (2 * X).eval s ≠ 0 ∧
      HasDerivWithinAt Ω (π.eval s / (2 * X).eval s * Ω s) (Set.Ioi 0) s := by
    intro s hs
    have hs_pos : (0 : ℝ) < s := hs
    refine ⟨mul_ne_zero (Real.rpow_pos_of_pos hs_pos _).ne' (Real.exp_pos _).ne', ?_, ?_⟩
    · simp only [eval_mul, eval_ofNat, eval_X]; linarith
    · have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 4 + ξ / 2))
          ((1 / 4 + ξ / 2) * s ^ (1 / 4 + ξ / 2 - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 / 2) * β * t))
          (-(1 / 2) * β * Real.exp (-(1 / 2) * β * s)) s := by
        simpa only [mul_assoc] using hasDerivAt_exp_const_mul (-(1 / 2) * β) s
      refine ((hd_pow.mul hd_exp).hasDerivWithinAt).congr_deriv ?_
      have hpow := rpow_eq_mul_rpow_sub_one hs_pos (1 / 4 + ξ / 2)
      dsimp only [Ω, π]
      simp only [eval_sub, eval_C, eval_mul, eval_X, eval_ofNat]
      rw [hpow]; field_simp [hs_pos.ne']; ring
  have hred : IsHypergeometricReducedSolOn (2 * X) (C 1 + 2 * π)
      (fun s ↦ k + π.derivative.eval s) (Set.Ioi 0) y := by
    rw [hτ]
    have hlam_eq : (fun s : ℝ ↦ k + π.derivative.eval s) = fun _ ↦ 2 * (n : ℝ) * β := by
      ext s; rw [hlam s]; simp only [ε]; ring
    rw [hlam_eq]
    exact isHypergeometricReducedSolOn_genLaguerre β ξ n (Set.Ioi 0)
  exact (isHypergeometricTypeSolOn_iff_reduced isOpen_Ioi (fun _ _ ↦ rfl) hΩ hNU).mpr hred

end PearsonAndLaguerre

/-! ### 3. Half-Line Radial Laguerre Sturm–Liouville Functions and `L²((0, ∞))` Orthonormality -/

section LaguerreSturm

open scoped Nat

/-- The `n`-th normalized half-line radial Laguerre Sturm–Liouville eigenfunction on `(0, ∞)`:
`φ_{β,ξ,n}(x) = √(2 β^(1 + ξ) n! / Γ(n + ξ + 1)) * x^(1/2 + ξ) * exp(-(1/2) β x²) *`
`L_n^(ξ)(β x²)`. -/
noncomputable def laguerreSturmFunction (β ξ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1)) *
    x ^ (1 / 2 + ξ) * Real.exp (-(1 / 2) * β * x ^ 2) *
    (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2)

/-- Definitional expansion of `ODE.laguerreSturmFunction`. -/
theorem laguerreSturmFunction_def (β ξ : ℝ) (n : ℕ) (x : ℝ) :
    laguerreSturmFunction β ξ n x =
      Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1)) *
        x ^ (1 / 2 + ξ) * Real.exp (-(1 / 2) * β * x ^ 2) *
        (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2) := rfl

private lemma hasDerivAt_eval_beta_sq (P : ℝ[X]) (β x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (β * t ^ 2))
      (2 * β * x * P.derivative.eval (β * x ^ 2)) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ β * t ^ 2) (2 * β * x) x :=
    ((hasDerivAt_pow 2 x).const_mul β).congr_deriv (by ring)
  refine ((P.hasDerivAt (β * x ^ 2)).comp x hq).congr_deriv ?_; ring

/-- Exact first derivative of `ODE.laguerreSturmFunction β ξ n` at any `x > 0`. -/
theorem hasDerivAt_laguerreSturmFunction (β ξ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreSturmFunction β ξ n)
      (Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1)) *
        x ^ (ξ - 1 / 2) * Real.exp (-(1 / 2) * β * x ^ 2) *
        ((1 / 2 + ξ - β * x ^ 2) * (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2) +
          2 * β * x ^ 2 * (Polynomial.genLaguerre ℝ ξ n).derivative.eval (β * x ^ 2))) x := by
  let c : ℝ := Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1))
  let P := Polynomial.genLaguerre ℝ ξ n
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 + ξ)) ((1 / 2 + ξ) * x ^ (ξ - 1 / 2)) x := by
    simpa only [show 1 / 2 + ξ - 1 = ξ - 1 / 2 by ring] using
      Real.hasDerivAt_rpow_const (p := 1 / 2 + ξ) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 / 2) * β * t ^ 2))
      (-β * x * Real.exp (-(1 / 2) * β * x ^ 2)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * β * t ^ 2) (-β * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (-(1 / 2) * β)).congr_deriv (by ring)
    refine (hq.exp).congr_deriv ?_; ring
  have hprod : HasDerivAt (laguerreSturmFunction β ξ n)
      ((c * ((1 / 2 + ξ) * x ^ (ξ - 1 / 2)) * Real.exp (-(1 / 2) * β * x ^ 2) +
        c * x ^ (1 / 2 + ξ) * (-β * x * Real.exp (-(1 / 2) * β * x ^ 2))) * P.eval (β * x ^ 2) +
        c * x ^ (1 / 2 + ξ) * Real.exp (-(1 / 2) * β * x ^ 2) *
        (2 * β * x * P.derivative.eval (β * x ^ 2))) x :=
    ((hd_pow.const_mul c).mul hd_exp).mul (hasDerivAt_eval_beta_sq P β x)
  refine hprod.congr_deriv ?_
  have hpow : x ^ (1 / 2 + ξ) = x * x ^ (ξ - 1 / 2) := by
    simpa only [show 1 / 2 + ξ - 1 = ξ - 1 / 2 by ring] using
      rpow_eq_mul_rpow_sub_one hx (1 / 2 + ξ)
  dsimp only [c, P]; rw [hpow]; ring

/-- Smoothness (`C^∞`) of `ODE.laguerreSturmFunction β ξ n` on `(0, ∞)`. -/
theorem contDiffOn_laguerreSturmFunction (β ξ : ℝ) (n : ℕ) :
    ContDiffOn ℝ ⊤ (laguerreSturmFunction β ξ n) (Set.Ioi (0 : ℝ)) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ (1 / 2 + ξ)) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ hx.out.ne'
  have h2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ Real.exp (-(1 / 2) * β * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (ContDiff.exp (by fun_prop)).contDiffOn
  let P := Polynomial.genLaguerre ℝ ξ n
  have hP : ContDiff ℝ ⊤ (fun t : ℝ ↦ P.eval t) := by
    have hsum : (fun t : ℝ ↦ P.eval t) =
        fun t : ℝ ↦ ∑ i ∈ range (P.natDegree + 1), P.coeff i * t ^ i := by
      ext t; exact P.eval_eq_sum_range t
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have h3 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ P.eval (β * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (hP.comp (by fun_prop)).contDiffOn
  exact ((contDiffOn_const.mul h1).mul h2).mul h3

private noncomputable def laguerreGaugeAux (β ξ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  s ^ (1 / 4 + ξ / 2) * Real.exp (-(1 / 2) * β * s) *
    (Polynomial.genLaguerre ℝ ξ n).eval (β * s)

/-- **Exact half-line radial Sturm–Liouville eigenvalue equation** for
`ODE.laguerreSturmFunction β ξ n`: for `β ξ : ℝ`, `n : ℕ`, and `0 < x`,
`-u''(x) + (β² x² + (ξ² - 1 / 4) / x²) u(x) = 2 β (2 n + 1 + ξ) u(x)`. -/
theorem laguerreSturmFunction_ode (β ξ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    -deriv (deriv (laguerreSturmFunction β ξ n)) x +
        (β ^ 2 * x ^ 2 + (ξ ^ 2 - 1 / 4) / x ^ 2) * laguerreSturmFunction β ξ n x =
      2 * β * (2 * (n : ℝ) + 1 + ξ) * laguerreSturmFunction β ξ n x := by
  let c : ℝ := Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1))
  have hψ_sol := (isHypergeometricTypeSolOn_of_open isOpen_Ioi).mp
    (isHypergeometricTypeSolOn_laguerreGauge β ξ n)
  have hu_pos : ∀ t : ℝ, 0 < t →
      laguerreSturmFunction β ξ n t = c * laguerreGaugeAux β ξ n (t ^ 2) := by
    intro t ht
    have hpow : (t ^ 2) ^ (1 / 4 + ξ / 2) = t ^ (1 / 2 + ξ) := by
      rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht.le]; congr 1; ring
    dsimp only [laguerreSturmFunction, laguerreGaugeAux, c]; rw [hpow]; ring
  have hderiv_ev : deriv (laguerreSturmFunction β ξ n) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (2 * c) * (t * deriv (laguerreGaugeAux β ξ n) (t ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hev_t := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ hu_pos u hu
    obtain ⟨_, hdψt, _, _⟩ := hψ_sol (t ^ 2) (sq_pos_of_pos ht)
    have hdψt' : DifferentiableAt ℝ (laguerreGaugeAux β ξ n) (t ^ 2) := hdψt
    have hcomp := (hasDerivAt_comp_sq hdψt'.hasDerivAt).const_mul c
    rw [(hcomp.congr_of_eventuallyEq hev_t).deriv]; ring
  obtain ⟨_, hdψ, hdψ', heqψ⟩ := hψ_sol (x ^ 2) (sq_pos_of_pos hx)
  have hdψ'' : DifferentiableAt ℝ (deriv (laguerreGaugeAux β ξ n)) (x ^ 2) := hdψ'
  have hd_comp : HasDerivAt
      (fun t : ℝ ↦ (2 * c) * (t * deriv (laguerreGaugeAux β ξ n) (t ^ 2)))
      ((2 * c) * (1 * deriv (laguerreGaugeAux β ξ n) (x ^ 2) +
        x * (deriv (deriv (laguerreGaugeAux β ξ n)) (x ^ 2) * (2 * x)))) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_comp_sq hdψ''.hasDerivAt)).const_mul (2 * c)
  rw [hderiv_ev.deriv_eq, hd_comp.deriv, hu_pos x hx]
  set v0 : ℝ := laguerreGaugeAux β ξ n (x ^ 2)
  set v1 : ℝ := deriv (laguerreGaugeAux β ξ n) (x ^ 2)
  set v2 : ℝ := deriv (deriv (laguerreGaugeAux β ξ n)) (x ^ 2)
  have heqψ' : v2 + (1 / (2 * x ^ 2)) * v1 +
      ((-β ^ 2 * (x ^ 2) ^ 2 + 2 * β * (2 * (n : ℝ) + 1 + ξ) * x ^ 2 - (ξ ^ 2 - 1 / 4)) /
        (2 * x ^ 2) ^ 2) * v0 = 0 := by
    have hfun : (fun s : ℝ ↦ s ^ (1 / 4 + ξ / 2) * Real.exp (-(1 / 2) * β * s) *
        (Polynomial.genLaguerre ℝ ξ n).eval (β * s)) = laguerreGaugeAux β ξ n := rfl
    rw [hfun] at heqψ
    have hv0 : (x ^ 2) ^ (1 / 4 + ξ / 2) * Real.exp (-(1 / 2) * β * x ^ 2) *
        (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2) = v0 := rfl
    rw [hv0] at heqψ
    simpa only [v1, v2, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
      eval_X, eval_ofNat] using heqψ
  have hx2_ne : x ^ 2 ≠ 0 := (sq_pos_of_pos hx).ne'
  have h2x2_ne : 2 * x ^ 2 ≠ 0 := by positivity
  have heqψ_clr : 4 * x ^ 2 * v2 + 2 * v1 +
      (-β ^ 2 * x ^ 2 + 2 * β * (2 * (n : ℝ) + 1 + ξ) - (ξ ^ 2 - 1 / 4) / x ^ 2) * v0 = 0 := by
    field_simp [hx2_ne, h2x2_ne] at heqψ' ⊢
    linear_combination heqψ'
  linear_combination -c * heqψ_clr

private lemma radialQuad_image_Ioi {β : ℝ} (hβ : 0 < β) :
    (fun x : ℝ ↦ β * x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hβ (sq_pos_of_pos hx), fun hy ↦
    ⟨Real.sqrt (y / β), Real.sqrt_pos.mpr (div_pos hy hβ), ?_⟩⟩
  dsimp only; rw [Real.sq_sqrt (div_pos hy hβ).le, mul_div_cancel₀ _ hβ.ne']

private lemma radialQuad_injOn_Ioi {β : ℝ} (hβ : 0 < β) :
    Set.InjOn (fun x : ℝ ↦ β * x ^ 2) (Set.Ioi (0 : ℝ)) := fun _ hx _ hy hxy ↦
  (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp (mul_left_cancel₀ hβ.ne' hxy)

private lemma laguerreSturmFunction_mul_eq_jacobian {β ξ : ℝ} (hβ : 0 < β) (j k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x =
      (Real.sqrt (2 * β ^ (1 + ξ) * (j ! : ℝ) / Real.Gamma (j + ξ + 1)) *
        Real.sqrt (2 * β ^ (1 + ξ) * (k ! : ℝ) / Real.Gamma (k + ξ + 1)) /
        (2 * β ^ (1 + ξ))) *
        (|2 * β * x| •
          ((Polynomial.genLaguerre ℝ ξ j).eval (β * x ^ 2) *
            (Polynomial.genLaguerre ℝ ξ k).eval (β * x ^ 2) *
            ((β * x ^ 2) ^ ξ * Real.exp (-(β * x ^ 2))))) := by
  have hβξ_ne : β ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hβ ξ).ne'
  have hβ1ξ : β ^ (1 + ξ) = β * β ^ ξ := by rw [Real.rpow_add hβ, Real.rpow_one]
  have hrpow_arg : (β * x ^ 2) ^ ξ = β ^ ξ * x ^ (2 * ξ) := by
    rw [Real.mul_rpow hβ.le (sq_nonneg x), show x ^ 2 = x ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hx.le]
  have hx_pow : x * x ^ (2 * ξ) = (x ^ (1 / 2 + ξ)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  have hexp : Real.exp (-(β * x ^ 2)) =
      Real.exp (-(1 / 2) * β * x ^ 2) * Real.exp (-(1 / 2) * β * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [laguerreSturmFunction_def, laguerreSturmFunction_def, smul_eq_mul,
    abs_of_pos (by positivity : 0 < 2 * β * x), hβ1ξ, hrpow_arg, hexp]
  calc _ = (Real.sqrt (2 * (β * β ^ ξ) * (j ! : ℝ) / Real.Gamma (j + ξ + 1)) *
        Real.sqrt (2 * (β * β ^ ξ) * (k ! : ℝ) / Real.Gamma (k + ξ + 1))) *
        ((x ^ (1 / 2 + ξ)) ^ 2 *
          (Real.exp (-(1 / 2) * β * x ^ 2) * Real.exp (-(1 / 2) * β * x ^ 2)) *
          ((Polynomial.genLaguerre ℝ ξ j).eval (β * x ^ 2) *
            (Polynomial.genLaguerre ℝ ξ k).eval (β * x ^ 2))) := by ring
    _ = _ := by rw [← hx_pow]; field_simp [hβ.ne', hβξ_ne]

/-- Integrability of products of half-line Laguerre Sturm–Liouville eigenfunctions on `(0, ∞)`
for `0 < β` and `-1 < ξ`. -/
theorem integrableOn_laguerreSturmFunction_mul {β ξ : ℝ} (hβ : 0 < β) (hξ : -1 < ξ)
    (j k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x)
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ β * x ^ 2
  let g : ℝ → ℝ := fun s ↦ (Polynomial.genLaguerre ℝ ξ j).eval s *
    (Polynomial.genLaguerre ℝ ξ k).eval s * (s ^ ξ * Real.exp (-s))
  have hg : IntegrableOn g (Set.Ioi 0) :=
    (Polynomial.integrableOn_poly_mul_laguerreWeight hξ
      (Polynomial.genLaguerre ℝ ξ j * Polynomial.genLaguerre ℝ ξ k)).congr_fun
      (fun s _ ↦ by simp [g, Polynomial.eval_mul]) measurableSet_Ioi
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (2 * β * x) (Set.Ioi 0) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul β).congr_deriv (by ring)).hasDerivWithinAt
  have hcomp : IntegrableOn (fun x : ℝ ↦ |2 * β * x| • g (f x)) (Set.Ioi 0) := by
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv (radialQuad_injOn_Ioi hβ) g).mp ?_
    rwa [radialQuad_image_Ioi hβ]
  exact IntegrableOn.congr_fun (hcomp.const_mul _)
    (fun x hx ↦ (laguerreSturmFunction_mul_eq_jacobian hβ j k hx).symm) measurableSet_Ioi

/-- **`L²((0, ∞))` orthonormality** of `ODE.laguerreSturmFunction β ξ` for `0 < β` and `-1 < ξ`:
`∫ x in Ioi 0, laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x =`
`if j = k then 1 else 0`. -/
theorem integral_laguerreSturmFunction_mul {β ξ : ℝ} (hβ : 0 < β) (hξ : -1 < ξ) (j k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x =
      if j = k then 1 else 0 := by
  let f : ℝ → ℝ := fun x ↦ β * x ^ 2
  let g : ℝ → ℝ := fun s ↦ (Polynomial.genLaguerre ℝ ξ j).eval s *
    (Polynomial.genLaguerre ℝ ξ k).eval s * (s ^ ξ * Real.exp (-s))
  let c : ℝ := Real.sqrt (2 * β ^ (1 + ξ) * (j ! : ℝ) / Real.Gamma (j + ξ + 1)) *
    Real.sqrt (2 * β ^ (1 + ξ) * (k ! : ℝ) / Real.Gamma (k + ξ + 1)) / (2 * β ^ (1 + ξ))
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (2 * β * x) (Set.Ioi 0) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul β).congr_deriv (by ring)).hasDerivWithinAt
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ),
      laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x =
      c * ∫ s in Set.Ioi (0 : ℝ), g s := by
    calc ∫ x in Set.Ioi (0 : ℝ),
          laguerreSturmFunction β ξ j x * laguerreSturmFunction β ξ k x
        = ∫ x in Set.Ioi (0 : ℝ), c * (|2 * β * x| • g (f x)) :=
          setIntegral_congr_fun measurableSet_Ioi
            fun x hx ↦ laguerreSturmFunction_mul_eq_jacobian hβ j k hx
      _ = c * ∫ x in Set.Ioi (0 : ℝ), |2 * β * x| • g (f x) := integral_const_mul _ _
      _ = c * ∫ s in f '' Set.Ioi (0 : ℝ), g s := by
          rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
            hderiv (radialQuad_injOn_Ioi hβ) g]
      _ = c * ∫ s in Set.Ioi (0 : ℝ), g s := by rw [radialQuad_image_Ioi hβ]
  rw [hint_eq, Polynomial.integral_genLaguerre_mul hξ j k]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hΓ : 0 < Real.Gamma ((j : ℝ) + ξ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have harg_nn : 0 ≤ 2 * β ^ (1 + ξ) * (j ! : ℝ) / Real.Gamma ((j : ℝ) + ξ + 1) := by positivity
    have hc_eq : c = (2 * β ^ (1 + ξ) * (j ! : ℝ) / Real.Gamma ((j : ℝ) + ξ + 1)) /
        (2 * β ^ (1 + ξ)) := by dsimp only [c]; rw [← sq, Real.sq_sqrt harg_nn]
    have hβ1ξ : β ^ (1 + ξ) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [hc_eq, show ξ + (j : ℝ) + 1 = (j : ℝ) + ξ + 1 by ring]
    field_simp [hβ1ξ, hjf, hΓ.ne']
  · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]

/-- Unit `L²((0, ∞))` norm of `ODE.laguerreSturmFunction β ξ n` for `0 < β` and `-1 < ξ`. -/
theorem integral_laguerreSturmFunction_sq {β ξ : ℝ} (hβ : 0 < β) (hξ : -1 < ξ) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerreSturmFunction β ξ n x ^ 2 = 1 := by
  simpa only [sq, ↓reduceIte] using integral_laguerreSturmFunction_mul hβ hξ n n

/-- Right-hand limit `0` at the origin for `ODE.laguerreSturmFunction β ξ n` when `-1 / 2 < ξ`. -/
theorem tendsto_laguerreSturmFunction_zero_right (β : ℝ) {ξ : ℝ} (hξ : -1 / 2 < ξ) (n : ℕ) :
    Tendsto (laguerreSturmFunction β ξ n) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1))
  have hfun : laguerreSturmFunction β ξ n = fun x : ℝ ↦
      c * x ^ (1 / 2 + ξ) * Real.exp (-(1 / 2) * β * x ^ 2) *
        (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2) := rfl
  have h1 : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 + ξ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 + ξ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith))
    simpa only [Real.zero_rpow (by linarith : 1 / 2 + ξ ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * β * x ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-(1 / 2) * β * x ^ 2)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2))
      (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ ξ n).eval 0)) := by
    have hc : Continuous (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ ξ n).eval (β * x ^ 2)) :=
      (Polynomial.genLaguerre ℝ ξ n).continuous.comp (by fun_prop)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [hfun]
  simpa only [mul_zero, zero_mul] using ((h1.mul h2).mul h3).mul h4

/-- Decay to `0` at `∞` of `ODE.laguerreSturmFunction β ξ n` when `0 < β`. -/
theorem tendsto_laguerreSturmFunction_atTop {β : ℝ} (hβ : 0 < β) (ξ : ℝ) (n : ℕ) :
    Tendsto (laguerreSturmFunction β ξ n) atTop (𝓝 0) := by
  let c : ℝ := Real.sqrt (2 * β ^ (1 + ξ) * (n ! : ℝ) / Real.Gamma (n + ξ + 1))
  let P := Polynomial.genLaguerre ℝ ξ n
  have heq : laguerreSturmFunction β ξ n =ᶠ[atTop]
      fun x : ℝ ↦ ∑ k ∈ range (n + 1),
        (c * P.coeff k * β ^ k) *
          ((x ^ 2) ^ ((1 / 2 + ξ + 2 * (k : ℝ)) / 2) * Real.exp (-((1 / 2) * β) * (x ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [laguerreSturmFunction_def, P.eval_eq_sum_range, Polynomial.natDegree_genLaguerre, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hpow : (x ^ 2) ^ ((1 / 2 + ξ + 2 * (k : ℝ)) / 2) = x ^ (1 / 2 + ξ) * (x ^ 2) ^ k := by
      have h1 : (x ^ 2) ^ ((1 / 2 + ξ + 2 * (k : ℝ)) / 2) =
          x ^ ((1 / 2 + ξ) + ((2 * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_two x, ← Real.rpow_mul hx.le]
        congr 1; push_cast; ring
      rw [h1, Real.rpow_add hx, Real.rpow_natCast, pow_mul]
    have hexp_eq : -((1 / 2) * β) * x ^ 2 = -(1 / 2) * β * x ^ 2 := by ring
    rw [hpow, hexp_eq, mul_pow]; dsimp only [c, P]; ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _k ∈ range (n + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have hterm := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((1 / 2 + ξ + 2 * (k : ℝ)) / 2) ((1 / 2) * β) (by positivity)).comp
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  simpa using hterm.const_mul (c * P.coeff k * β ^ k)

/-- Failure of `L²((0, 1))` integrability for `x ^ (1 / 2 + ξ)` when `ξ ≤ -1`, selecting
`-1 < ξ` for `L²((0, ∞))` normalizability. -/
theorem not_integrableOn_rpow_half_add_sq_Ioo_of_le_neg_one {ξ : ℝ} (hξ : ξ ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ ↦ (x ^ (1 / 2 + ξ)) ^ 2) (Set.Ioo 0 1) := by
  intro hint
  have hint' : IntegrableOn (fun x : ℝ ↦ x ^ (1 + 2 * ξ)) (Set.Ioo 0 1) :=
    hint.congr_fun (fun x hx ↦ by
      dsimp only; rw [← Real.rpow_two, ← Real.rpow_mul hx.1.le]; congr 1; ring) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint'
  linarith

end LaguerreSturm

/-! ### 4. One-Dimensional Half-Line Hardy Inequality and Active/Sharpness Witnesses -/

section HardyAndWitnesses

/-- **One-dimensional half-line Hardy inequality** on `(0, ∞)`: for every `C¹` function
`φ : ℝ → ℝ` with compact support contained in `Set.Ioi 0`,
`∫ x in Set.Ioi 0, (φ x) ^ 2 / x ^ 2 ≤ 4 * ∫ x in Set.Ioi 0, (deriv φ x) ^ 2`. -/
theorem hardy_ineq_halfline {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Set.Ioi (0 : ℝ)) :
    ∫ x in Set.Ioi (0 : ℝ), (φ x) ^ 2 / x ^ 2 ≤
      4 * ∫ x in Set.Ioi (0 : ℝ), (deriv φ x) ^ 2 := by
  have hφ_c : Continuous φ := hφ_diff.continuous
  have hφ'_c : Continuous (deriv φ) := hφ_diff.continuous_deriv_one
  obtain ⟨a, b, ha0, hab, hsub_Ioo⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Set.Ioo a b := by
    rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hemp]⟩
    · obtain ⟨x_min, hxmin_mem, hxmin⟩ := hφ_cpt.exists_isMinOn hne continuousOn_id
      obtain ⟨x_max, hxmax_mem, hxmax⟩ := hφ_cpt.exists_isMaxOn hne continuousOn_id
      have hx_min_pos : 0 < x_min := hφ_supp hxmin_mem
      have hle : x_min ≤ x_max := hxmin hxmax_mem
      refine ⟨x_min / 2, x_max + 1, half_pos hx_min_pos, by linarith, fun x hx ↦ ?_⟩
      have h1 : x_min ≤ x := hxmin hx
      have h2 : x ≤ x_max := hxmax hx
      exact ⟨by linarith, by linarith⟩
  have hIcc_Ioi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le ha0 hx.1
  have hφ_zero : ∀ x, x ∉ Set.Ioo a b → φ x = 0 := fun _ hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub_Ioo h))
  have hφ'_zero : ∀ x, x ∉ Set.Ioo a b → deriv φ x = 0 := fun _ hx ↦ by
    by_contra hne
    exact hx (hsub_Ioo (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr hne))))
  have hset_eq : ∀ F : ℝ → ℝ, (∀ x ∉ Set.Ioo a b, F x = 0) →
      ∫ x in Set.Ioi (0 : ℝ), F x = ∫ x in a..b, F x := fun F hF ↦ by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x (hx : x ∈ Set.Ioo a b) ↦ lt_trans ha0 hx.1) (fun x hx ↦ hF x hx.2)
  rw [hset_eq _ (fun x hx ↦ by simp [hφ_zero x hx]),
    hset_eq _ (fun x hx ↦ by simp [hφ'_zero x hx])]
  let dF : ℝ → ℝ := fun x ↦ 2 * φ x * deriv φ x / x - (φ x) ^ 2 / x ^ 2
  have hd_F : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ (φ t) ^ 2 / t) (dF x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hx_pos : 0 < x := hIcc_Ioi hx
    have hφ_at : HasDerivAt φ (deriv φ x) x := (hφ_diff.differentiable one_ne_zero x).hasDerivAt
    refine ((hφ_at.pow 2).div (hasDerivAt_id' x) hx_pos.ne').congr_deriv ?_
    dsimp only [dF]; simp only [Pi.pow_apply]; field_simp [hx_pos.ne']; ring
  have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ (φ x) ^ 2 / x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab.le]
      exact (hφ_c.pow 2).continuousOn.div (by fun_prop) fun x hx ↦
        pow_ne_zero 2 (hIcc_Ioi hx).ne')
  have hint_deriv : IntervalIntegrable (fun x : ℝ ↦ 4 * (deriv φ x) ^ 2) volume a b :=
    ((hφ'_c.pow 2).const_mul 4).intervalIntegrable a b
  have hint_dF : IntervalIntegrable (fun x : ℝ ↦ 2 * dF x) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab.le]
      have h1 : ContinuousOn (fun x : ℝ ↦ 2 * φ x * deriv φ x / x) (Set.Icc a b) :=
        ((continuous_const.mul hφ_c).mul hφ'_c).continuousOn.div continuousOn_id
          fun x hx ↦ (hIcc_Ioi hx).ne'
      have h2 : ContinuousOn (fun x : ℝ ↦ (φ x) ^ 2 / x ^ 2) (Set.Icc a b) :=
        (hφ_c.pow 2).continuousOn.div (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hIcc_Ioi hx).ne'
      exact continuousOn_const.mul (h1.sub h2))
  have hftc : ∫ x in a..b, dF x = 0 := by
    have hint_dF1 : IntervalIntegrable dF volume a b := by simpa using hint_dF.const_mul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_F hint_dF1,
      hφ_zero a (fun h ↦ lt_irrefl a h.1), hφ_zero b (fun h ↦ lt_irrefl b h.2)]
    simp
  have hmono : ∫ x in a..b, (φ x) ^ 2 / x ^ 2 ≤
      ∫ x in a..b, (4 * (deriv φ x) ^ 2 - 2 * dF x) := by
    refine intervalIntegral.integral_mono_on hab.le hint_lhs (hint_deriv.sub hint_dF) fun x hx ↦ ?_
    have hx_pos : 0 < x := hIcc_Ioi hx
    have hsq : 0 ≤ 4 * (deriv φ x - φ x / (2 * x)) ^ 2 := by positivity
    dsimp only [dF]; field_simp [hx_pos.ne'] at hsq ⊢; linarith
  rw [intervalIntegral.integral_sub hint_deriv hint_dF, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hftc, mul_zero, sub_zero] at hmono
  exact hmono

/-- Active ground-state Laguerre Sturm–Liouville witness (`β = 1`, `ξ = 0`, `n = 0`). -/
theorem laguerreSturmFunction_witness_zero :
    (∀ x : ℝ, laguerreSturmFunction 1 0 0 x =
        Real.sqrt 2 * x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) ∧
      (∀ x > 0, -deriv (deriv (laguerreSturmFunction 1 0 0)) x +
        (x ^ 2 - 1 / (4 * x ^ 2)) * laguerreSturmFunction 1 0 0 x =
        2 * laguerreSturmFunction 1 0 0 x) ∧
      (∫ x in Set.Ioi (0 : ℝ), laguerreSturmFunction 1 0 0 x ^ 2 = 1) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        laguerreSturmFunction 1 0 0 x * laguerreSturmFunction 1 0 1 x = 0) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · simp [laguerreSturmFunction_def]
  · have h := laguerreSturmFunction_ode 1 0 0 hx
    rw [one_pow, one_mul, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_sub, Nat.cast_zero, mul_zero,
      zero_add, add_zero, mul_one] at h
    linear_combination h
  · exact integral_laguerreSturmFunction_sq zero_lt_one (by norm_num) 0
  · simpa using integral_laguerreSturmFunction_mul zero_lt_one (by norm_num) 0 1

/-- Active witness for `ODE.IsHypergeometricTypeSolOn`: `s ↦ s^(1/4) * exp(-s/2)` on `(0, ∞)`. -/
theorem isHypergeometricTypeSolOn_witness :
    IsHypergeometricTypeSolOn (2 * X) (C 1) (-X ^ 2 + C 2 * X + C (1 / 4)) (Set.Ioi 0)
      (fun s : ℝ ↦ s ^ (1 / 4 : ℝ) * Real.exp (-(1 / 2) * s)) := by
  have h := isHypergeometricTypeSolOn_laguerreGauge 1 0 0
  have hσT : C (-(1 : ℝ) ^ 2) * X ^ 2 + C (2 * 1 * (2 * ((0 : ℕ) : ℝ) + 1 + 0)) * X -
      C ((0 : ℝ) ^ 2 - 1 / 4) = -X ^ 2 + C 2 * X + C (1 / 4) := by
    apply Polynomial.funext; intro s; simp
  rw [hσT] at h; simpa using h

/-- Negative witness: constant `1` is not a hypergeometric-type solution on `(0, ∞)` for
`σ = 2 * X`, `τTilde = C 1`, `σTilde = -X² + 2 X + 1 / 4`. -/
theorem not_isHypergeometricTypeSolOn_const_one :
    ¬ IsHypergeometricTypeSolOn (2 * X) (C 1) (-X ^ 2 + C 2 * X + C (1 / 4)) (Set.Ioi 0)
        (fun _ ↦ 1) := by
  intro h
  obtain ⟨_, _, _, heq⟩ := ((isHypergeometricTypeSolOn_of_open isOpen_Ioi).mp h) 1 one_pos
  simp only [deriv_const', deriv_const, eval_mul, eval_ofNat, eval_X, eval_C, eval_add, eval_neg,
    eval_pow, one_pow, mul_one, mul_zero, add_zero, zero_add] at heq
  norm_num at heq

/-- Boundary-root sharpness witness: `0` fails `IsHypergeometricTypeSolOn` on `[0, ∞)` when
`σ = 2 * X` since `σ.eval 0 = 0`. -/
theorem not_isHypergeometricTypeSolOn_zero_at_root :
    ¬ IsHypergeometricTypeSolOn (2 * X) (C 1) 0 (Set.Ici 0) (fun _ ↦ 0) := by
  intro ⟨_, hψ'⟩
  have h0 := (hψ' 0 (by simp : (0 : ℝ) ∈ Set.Ici 0)).1
  simp at h0

/-- Sharpness witness for the `L²` normalizability threshold `-1 < ξ` at `ξ = -1`. -/
theorem not_integrableOn_rpow_half_add_sq_Ioo_neg_one :
    ¬ IntegrableOn (fun x : ℝ ↦ (x ^ (1 / 2 + (-1 : ℝ))) ^ 2) (Set.Ioo 0 1) :=
  not_integrableOn_rpow_half_add_sq_Ioo_of_le_neg_one le_rfl

private lemma hardyBump_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if t ∈ Set.Icc (1 : ℝ) 2 then (t - 1) ^ 2 * (2 - t) ^ 2 else 0)
      (if x ∈ Set.Icc (1 : ℝ) 2 then 2 * (x - 1) * (2 - x) * (3 - 2 * x) else 0) x := by
  let P : ℝ[X] := (X - C 1) ^ 2 * (C 2 - X) ^ 2
  let p : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 * (2 - t) ^ 2
  let p' : ℝ → ℝ := fun t ↦ 2 * (t - 1) * (2 - t) * (3 - 2 * t)
  have hp_eq : (fun t : ℝ ↦ P.eval t) = p := by ext t; simp [P, p]
  have hp'_eq : ∀ t : ℝ, P.derivative.eval t = p' t := fun t ↦ by
    simp [P, p', derivative_mul, derivative_pow, derivative_sub, derivative_C, derivative_X]; ring
  have hp : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    rw [← hp_eq, ← hp'_eq t]; exact P.hasDerivAt t
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [ite_eq_right (fun h ↦ not_le_of_gt hx1 h.1)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx1) fun t ht ↦
        ite_eq_right fun h ↦ not_le_of_gt ht.out h.1)
  · rw [ite_eq_left ⟨le_rfl, one_le_two⟩,
      show 2 * ((1 : ℝ) - 1) * (2 - 1) * (3 - 2 * 1) = 0 by ring]
    have hL : HasDerivWithinAt
        (fun t : ℝ ↦ if t ∈ Set.Icc (1 : ℝ) 2 then (t - 1) ^ 2 * (2 - t) ^ 2 else 0)
        0 (Set.Iic 1) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr (fun t ht ↦ ?_) (by simp)
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · rw [ite_eq_right (fun h ↦ not_le_of_gt hlt h.1)]
    have hR : HasDerivWithinAt
        (fun t : ℝ ↦ if t ∈ Set.Icc (1 : ℝ) 2 then (t - 1) ^ 2 * (2 - t) ^ 2 else 0)
        0 (Set.Ici 1) 1 := by
      have hpR : HasDerivWithinAt p 0 (Set.Icc (1 : ℝ) 2) 1 := by
        simpa [p'] using (hp 1).hasDerivWithinAt
      have hev : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Ici (1 : ℝ)] 1 := Icc_mem_nhdsGE one_lt_two
      exact (hpR.mono_of_mem_nhdsWithin hev).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun t ht ↦ ite_eq_left ht) (by simp [p])
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (1 : ℝ)) ▸ hL.union hR)
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · rw [ite_eq_left ⟨hx1.le, hx2.le⟩]
      exact (hp x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx1 hx2) fun t ht ↦ ite_eq_left ⟨ht.1.le, ht.2.le⟩)
    · rw [ite_eq_left ⟨one_le_two, le_rfl⟩,
        show 2 * ((2 : ℝ) - 1) * (2 - 2) * (3 - 2 * 2) = 0 by ring]
      have hL : HasDerivWithinAt
          (fun t : ℝ ↦ if t ∈ Set.Icc (1 : ℝ) 2 then (t - 1) ^ 2 * (2 - t) ^ 2 else 0)
          0 (Set.Iic 2) 2 := by
        have hpL : HasDerivWithinAt p 0 (Set.Icc (1 : ℝ) 2) 2 := by
          simpa [p'] using (hp 2).hasDerivWithinAt
        have hev : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Iic (2 : ℝ)] 2 := Icc_mem_nhdsLE one_lt_two
        exact (hpL.mono_of_mem_nhdsWithin hev).congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun t ht ↦ ite_eq_left ht) (by simp [p])
      have hR : HasDerivWithinAt
          (fun t : ℝ ↦ if t ∈ Set.Icc (1 : ℝ) 2 then (t - 1) ^ 2 * (2 - t) ^ 2 else 0)
          0 (Set.Ici 2) 2 := by
        refine (hasDerivWithinAt_const (2 : ℝ) (Set.Ici 2) (0 : ℝ)).congr (fun t ht ↦ ?_) (by simp)
        rcases eq_or_lt_of_le ht with rfl | hgt
        · simp
        · rw [ite_eq_right (fun h ↦ not_le_of_gt hgt h.2)]
      exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (2 : ℝ)) ▸ hL.union hR)
    · rw [ite_eq_right (fun h ↦ not_le_of_gt hx2 h.2)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx2) fun t ht ↦
          ite_eq_right fun h ↦ not_le_of_gt ht.out h.2)

/-- Active non-vacuity witness for `ODE.hardy_ineq_halfline` via the explicit `C¹` compactly
supported polynomial bump `(x - 1)² (2 - x)² 1_[1,2](x)` on `(0, ∞)`. -/
theorem hardy_ineq_halfline_witness :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi (0 : ℝ) ∧
      0 < ∫ x in Set.Ioi (0 : ℝ), (φ x) ^ 2 / x ^ 2 ∧
      ∫ x in Set.Ioi (0 : ℝ), (φ x) ^ 2 / x ^ 2 ≤ 4 * ∫ x in Set.Ioi (0 : ℝ), (deriv φ x) ^ 2 := by
  let p' : ℝ → ℝ := fun t ↦ 2 * (t - 1) * (2 - t) * (3 - 2 * t)
  have hp'_cont : Continuous p' := by fun_prop
  let φ : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (1 : ℝ) 2 then (x - 1) ^ 2 * (2 - x) ^ 2 else 0
  let φ' : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (1 : ℝ) 2 then p' x else 0
  have hderiv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := hardyBump_hasDerivAt
  have hφ_deriv_eq : deriv φ = φ' := funext fun x ↦ (hderiv x).deriv
  have hφ'_cont : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    have hL : ContinuousWithinAt φ' (Set.Iic 1) 1 := by
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht ↦ ?_) (by simp [φ', p'])
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp [φ', p']
      · dsimp only [φ']; rw [ite_eq_right (fun h ↦ not_le_of_gt hlt h.1)]
    have hR2 : ContinuousWithinAt φ' (Set.Ici 2) 2 := by
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht ↦ ?_) (by simp [φ', p'])
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp [φ', p']
      · dsimp only [φ']; rw [ite_eq_right (fun h ↦ not_le_of_gt hgt h.2)]
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds hx1) fun t ht ↦
        (ite_eq_right fun h ↦ not_le_of_gt ht.out h.1).symm)
    · have hR : ContinuousWithinAt φ' (Set.Ici 1) 1 := by
        have hev : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Ici (1 : ℝ)] 1 := Icc_mem_nhdsGE one_lt_two
        refine (hp'_cont.continuousWithinAt.mono_of_mem_nhdsWithin hev).congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun t ht ↦ ?_) (by simp [φ', p'])
        dsimp only [φ']; exact ite_eq_left ht
      exact (Set.Iic_union_Ici (a := (1 : ℝ)) ▸ hL.union hR).continuousAt Filter.univ_mem
    · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
      · exact hp'_cont.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds hx1 hx2)
          fun t ht ↦ (ite_eq_left ⟨ht.1.le, ht.2.le⟩).symm)
      · have hL2 : ContinuousWithinAt φ' (Set.Iic 2) 2 := by
          have hev : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Iic (2 : ℝ)] 2 := Icc_mem_nhdsLE one_lt_two
          refine (hp'_cont.continuousWithinAt.mono_of_mem_nhdsWithin hev).congr_of_eventuallyEq
            (Filter.eventually_of_mem hev fun t ht ↦ ?_) (by simp [φ', p'])
          dsimp only [φ']; exact ite_eq_left ht
        exact (Set.Iic_union_Ici (a := (2 : ℝ)) ▸ hL2.union hR2).continuousAt Filter.univ_mem
      · exact continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds hx2) fun t ht ↦
          (ite_eq_right fun h ↦ not_le_of_gt ht.out h.2).symm)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hderiv x).differentiableAt, hφ_deriv_eq ▸ hφ'_cont⟩
  have hsupp_sub : tsupport φ ⊆ Set.Icc (1 : ℝ) 2 :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (by dsimp only [φ]; rw [ite_eq_right hnot])) isClosed_Icc
  have hφ_cpt : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset isClosed_closure hsupp_sub
  have hφ_supp : tsupport φ ⊆ Set.Ioi (0 : ℝ) :=
    hsupp_sub.trans fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  let F : ℝ → ℝ := fun x ↦ (φ x) ^ 2 / x ^ 2
  have hF_int_Icc : IntegrableOn F (Set.Icc (1 : ℝ) 2) :=
    ((hφ_c1.continuous.pow 2).continuousOn.div (by fun_prop) fun x (hx : x ∈ Set.Icc (1 : ℝ) 2) ↦
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hx.1).ne').integrableOn_compact isCompact_Icc
  have hF_int_diff : IntegrableOn F (Set.Ioi (0 : ℝ) \ Set.Icc (1 : ℝ) 2) :=
    (integrableOn_zero (μ := volume)).congr_fun
      (fun x hx ↦ by dsimp only [F, φ]; rw [ite_eq_right hx.2, zero_pow two_ne_zero, zero_div])
      (measurableSet_Ioi.diff measurableSet_Icc)
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (hF_int_Icc.union hF_int_diff).mono_set fun x hx ↦ by
      by_cases h : x ∈ Set.Icc (1 : ℝ) 2 <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have hIoo_sub : Set.Ioo (5 / 4 : ℝ) (7 / 4) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx ↦ lt_trans (by norm_num) hx.1
  have hF_low : ∫ x in Set.Ioo (5 / 4 : ℝ) (7 / 4), (1 / 250000 : ℝ) ≤
      ∫ x in Set.Ioo (5 / 4 : ℝ) (7 / 4), F x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hF_int.mono_set hIoo_sub) measurableSet_Ioo fun x hx ↦ ?_
    have hmem : x ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_pos : 0 < x := lt_trans (by norm_num) hx.1
    have h1 : (1 / 4 : ℝ) ≤ x - 1 := by linarith [hx.1]
    have h2 : (1 / 4 : ℝ) ≤ 2 - x := by linarith [hx.2]
    have hnum : (1 / 65536 : ℝ) ≤ ((x - 1) ^ 2 * (2 - x) ^ 2) ^ 2 := by
      have hmul := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 2)
        (pow_le_pow_left₀ (by norm_num) h2 2) (by positivity) (by positivity)
      have hsq := pow_le_pow_left₀ (by norm_num) hmul 2
      norm_num at hsq ⊢; exact hsq
    have hden : x ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
    have hdiv := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hx_pos) hden
    have hbound : (1 / 250000 : ℝ) ≤ (1 / 65536 : ℝ) / (7 / 4 : ℝ) ^ 2 := by norm_num
    dsimp only [F, φ]; rw [ite_eq_left hmem]; exact hbound.trans hdiv
  have hconst_pos : 0 < ∫ _ in Set.Ioo (5 / 4 : ℝ) (7 / 4), (1 / 250000 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  have hF_mono : ∫ x in Set.Ioo (5 / 4 : ℝ) (7 / 4), F x ≤ ∫ x in Set.Ioi (0 : ℝ), F x :=
    setIntegral_mono_set hF_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall hIoo_sub)
  exact ⟨φ, hφ_c1, hφ_cpt, hφ_supp, hconst_pos.trans_le (hF_low.trans hF_mono),
    hardy_ineq_halfline hφ_c1 hφ_cpt hφ_supp⟩

end HardyAndWitnesses

end ODE
