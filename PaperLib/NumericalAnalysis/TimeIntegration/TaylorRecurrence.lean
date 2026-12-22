/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Univariate Taylor Coefficient Recurrences and Differential Convolutions

Factorial-normalized univariate Taylor coefficients
`NumericalAnalysis.taylorCoeff k u t₀ = (k!)⁻¹ • iteratedDeriv k u t₀` for maps `u : 𝕜 → E`
into a normed space or algebra, Moore's differential convolution
(`NumericalAnalysis.taylorDdotStep`, `NumericalAnalysis.taylorDdot`), and quadratic-cost
recurrences for arithmetic operations and classical transcendental compositions. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `NumericalAnalysis.taylorCoeff`: `k`-th factorial-normalized univariate Taylor coefficient
  `((k.factorial : 𝕜)⁻¹) • iteratedDeriv k u t₀`.
* `NumericalAnalysis.taylorDdotStep`: step differential convolution
  `(k + 1)⁻¹ • ∑ j ∈ Finset.range (k + 1), ((j + 1) * U (j + 1)) • H (k - j)`.
* `NumericalAnalysis.taylorDdot`: indexed differential convolution
  `k⁻¹ • ∑ j ∈ Finset.Icc 1 k, (j * U j) • H (k - j)`.

## Main results

* **Core API, locality, and derivative shift**: `NumericalAnalysis.taylorCoeff_def`,
  `NumericalAnalysis.taylorCoeff_eq_div`, `NumericalAnalysis.factorial_smul_taylorCoeff`,
  `NumericalAnalysis.factorial_nsmul_taylorCoeff`, `NumericalAnalysis.factorial_mul_taylorCoeff`,
  `NumericalAnalysis.taylorCoeff_zero`, `NumericalAnalysis.taylorCoeff_one`,
  `NumericalAnalysis.taylorCoeff_const`, `NumericalAnalysis.taylorCoeff_zero_fun`,
  `NumericalAnalysis.taylorCoeff_id`, `NumericalAnalysis.taylorCoeff_pow_sub_smul`,
  `NumericalAnalysis.taylorCoeff_congr_nhds`,
  `NumericalAnalysis.taylorCoeff_eq_iff_iteratedDeriv_eq`,
  `NumericalAnalysis.eq_iff_iteratedDeriv_eq`, `NumericalAnalysis.taylorCoeff_deriv`,
  `NumericalAnalysis.taylorCoeff_deriv_field`,
  `NumericalAnalysis.taylorCoeff_succ_eq_inv_smul_deriv`,
  `NumericalAnalysis.taylorCoeff_succ_eq_inv_mul_deriv`.
* **Linear, Cauchy product, and triangular quotient/reciprocal recurrences**:
  `NumericalAnalysis.taylorCoeff_neg`, `NumericalAnalysis.taylorCoeff_const_smul`,
  `NumericalAnalysis.taylorCoeff_const_mul`, `NumericalAnalysis.taylorCoeff_mul_const`,
  `NumericalAnalysis.taylorCoeff_div_const`, `NumericalAnalysis.taylorCoeff_add`,
  `NumericalAnalysis.taylorCoeff_sub`, `NumericalAnalysis.taylorCoeff_sum`,
  `NumericalAnalysis.taylorCoeff_smul`, `NumericalAnalysis.taylorCoeff_smul_antidiagonal`,
  `NumericalAnalysis.taylorCoeff_mul`, `NumericalAnalysis.taylorCoeff_mul_antidiagonal`,
  `NumericalAnalysis.taylorCoeff_sq`, `NumericalAnalysis.taylorCoeff_mul_self`,
  `NumericalAnalysis.taylorCoeff_div`, `NumericalAnalysis.taylorCoeff_inv`,
  `NumericalAnalysis.taylorCoeff_inv_succ`.
* **Differential convolution and Moore's recurrence**: `NumericalAnalysis.taylorDdotStep_def`,
  `NumericalAnalysis.taylorDdot_def`, `NumericalAnalysis.taylorDdotStep_zero`,
  `NumericalAnalysis.taylorDdot_zero`, `NumericalAnalysis.taylorDdot_succ`,
  `NumericalAnalysis.taylorDdotStep_field`, `NumericalAnalysis.taylorDdot_field`,
  `NumericalAnalysis.taylorDdotStep_zero_left`, `NumericalAnalysis.taylorDdotStep_zero_right`,
  `NumericalAnalysis.taylorDdot_zero_left`, `NumericalAnalysis.taylorDdot_zero_right`,
  `NumericalAnalysis.taylorDdotStep_neg_right`, `NumericalAnalysis.taylorDdot_neg_right`,
  `NumericalAnalysis.taylorCoeff_succ_of_deriv_eq_smul`,
  `NumericalAnalysis.taylorCoeff_succ_of_deriv_eq_smul'`,
  `NumericalAnalysis.taylorCoeff_succ_of_deriv_eq_mul`,
  `NumericalAnalysis.taylorCoeff_succ_of_deriv_eq_mul'`,
  `NumericalAnalysis.taylorCoeff_eq_taylorDdot_of_deriv_eq_smul`,
  `NumericalAnalysis.taylorCoeff_of_deriv_eq_smul_Icc`,
  `NumericalAnalysis.taylorCoeff_of_deriv_eq_smul_Icc'`,
  `NumericalAnalysis.taylorCoeff_of_deriv_eq_mul_Icc`,
  `NumericalAnalysis.taylorCoeff_of_deriv_eq_mul_Icc'`.
* **Elementary nonlinear recurrences and evaluations**:
  `NumericalAnalysis.taylorCoeff_exp_comp_succ`, `NumericalAnalysis.taylorCoeff_log_comp_succ`,
  `NumericalAnalysis.taylorCoeff_log_comp_succ_self`,
  `NumericalAnalysis.taylorCoeff_rpow_const_comp_succ_ddot`,
  `NumericalAnalysis.taylorCoeff_rpow_const_comp_succ_self_ddot`,
  `NumericalAnalysis.taylorCoeff_rpow_const_comp_succ`,
  `NumericalAnalysis.taylorCoeff_cos_comp_succ`, `NumericalAnalysis.taylorCoeff_sin_comp_succ`,
  `NumericalAnalysis.taylorCoeff_exp`, `NumericalAnalysis.taylorCoeff_exp_zero`,
  `NumericalAnalysis.taylorDdot_id_exp_zero`,
  `NumericalAnalysis.exists_taylorCoeff_and_taylorDdot_ne_zero`.

## References

* R. E. Moore, *Methods and Applications of Interval Analysis*, Society for Industrial and
  Applied Mathematics, Philadelphia, PA, 1979, ISBN `978-0-89871-161-5`,
  `doi:10.1137/1.9781611970906`.
* E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd rev. ed., Springer Series in Computational Mathematics **8**, Springer-Verlag,
  Berlin, 1993, `doi:10.1007/978-3-540-78862-1`.
* Nedialko S. Nedialkov, John D. Pryce, *Sub-ODEs Simplify Taylor Series Algorithms for Ordinary
  Differential Equations*, arXiv:2503.21078 (2025) (source licensed under CC BY 4.0).

## Tags

Taylor series, Taylor recurrence, differential convolution, automatic differentiation,
Moore recurrence
-/

public section

open scoped Topology ContDiff

namespace NumericalAnalysis

/-! ### Core definition, locality, and linear operations -/

section Core

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `k`-th factorial-normalized univariate Taylor coefficient
`((k.factorial : 𝕜)⁻¹) • iteratedDeriv k u t₀` of `u : 𝕜 → E` at `t₀ : 𝕜`. -/
@[expose]
noncomputable def taylorCoeff (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) : E :=
  ((k.factorial : 𝕜)⁻¹) • iteratedDeriv k u t₀

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff k u t₀ = ((k.factorial : 𝕜)⁻¹) • iteratedDeriv k u t₀ := rfl

/-- Over a scalar field, `taylorCoeff k u t₀` equals `iteratedDeriv k u t₀ / k!`. -/
theorem taylorCoeff_eq_div (k : ℕ) (u : 𝕜 → 𝕜) (t₀ : 𝕜) :
    taylorCoeff k u t₀ = iteratedDeriv k u t₀ / (k.factorial : 𝕜) := by
  rw [taylorCoeff_def, smul_eq_mul, div_eq_inv_mul]

/-- The zeroth normalized Taylor coefficient at `t₀` is the value `u t₀`. -/
@[simp, grind =] theorem taylorCoeff_zero (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff 0 u t₀ = u t₀ := by simp [taylorCoeff_def]

/-- The first normalized Taylor coefficient at `t₀` is the derivative `deriv u t₀`. -/
theorem taylorCoeff_one (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff 1 u t₀ = deriv u t₀ := by simp [taylorCoeff_def]

/-- Normalized Taylor coefficients of a constant map `fun _ ↦ c`. -/
@[simp] theorem taylorCoeff_const (k : ℕ) (c : E) (t₀ : 𝕜) :
    taylorCoeff k (fun _ ↦ c) t₀ = if k = 0 then c else 0 := by
  rcases eq_or_ne k 0 with rfl | hk <;> simp [taylorCoeff_def, iteratedDeriv_const, *]

/-- Every normalized Taylor coefficient of the zero map `0 : 𝕜 → E` vanishes. -/
@[simp, grind =] theorem taylorCoeff_zero_fun (k : ℕ) (t₀ : 𝕜) :
    taylorCoeff k (0 : 𝕜 → E) t₀ = 0 := by simp [taylorCoeff_def]

/-- Normalized Taylor coefficients of `id : 𝕜 → 𝕜` at `t₀`. -/
@[to_fun taylorCoeff_fun_id]
theorem taylorCoeff_id (k : ℕ) (t₀ : 𝕜) :
    taylorCoeff k (id : 𝕜 → 𝕜) t₀ = if k = 0 then t₀ else if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k <;> simp [taylorCoeff_def, iteratedDeriv_id]

/-- Neighborhood locality: if `u` and `v` agree near `t₀`, their Taylor coefficients agree. -/
theorem taylorCoeff_congr_nhds {k : ℕ} {u v : 𝕜 → E} {t₀ : 𝕜} (h : u =ᶠ[𝓝 t₀] v) :
    taylorCoeff k u t₀ = taylorCoeff k v t₀ := by
  rw [taylorCoeff_def, taylorCoeff_def, h.iteratedDeriv_eq k]

/-- Negation commutes unconditionally with `taylorCoeff`. -/
@[to_fun (attr := simp) taylorCoeff_fun_neg, simp, grind =]
theorem taylorCoeff_neg (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff k (-u) t₀ = -taylorCoeff k u t₀ := by
  rw [taylorCoeff_def, taylorCoeff_def, iteratedDeriv_neg, smul_neg]

/-- Scalar multiplication commutes unconditionally with `taylorCoeff`. -/
@[to_fun (attr := simp) taylorCoeff_fun_const_smul, simp, grind =]
theorem taylorCoeff_const_smul (k : ℕ) (c : 𝕜) (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff k (c • u) t₀ = c • taylorCoeff k u t₀ := by
  rw [taylorCoeff_def, taylorCoeff_def, iteratedDeriv_const_smul_field, smul_comm]

/-- Left multiplication by a constant scalar commutes unconditionally with `taylorCoeff`. -/
@[simp] theorem taylorCoeff_const_mul (k : ℕ) (c : 𝕜) (u : 𝕜 → 𝕜) (t₀ : 𝕜) :
    taylorCoeff k (fun t ↦ c * u t) t₀ = c * taylorCoeff k u t₀ := by
  simpa only [smul_eq_mul] using taylorCoeff_fun_const_smul k c u t₀

/-- Right multiplication by a constant scalar commutes unconditionally with `taylorCoeff`. -/
@[simp] theorem taylorCoeff_mul_const (k : ℕ) (u : 𝕜 → 𝕜) (c : 𝕜) (t₀ : 𝕜) :
    taylorCoeff k (fun t ↦ u t * c) t₀ = taylorCoeff k u t₀ * c := by
  simp_rw [mul_comm _ c]; exact taylorCoeff_const_mul k c u t₀

/-- Division by a constant scalar commutes unconditionally with `taylorCoeff`. -/
@[simp] theorem taylorCoeff_div_const (k : ℕ) (u : 𝕜 → 𝕜) (c : 𝕜) (t₀ : 𝕜) :
    taylorCoeff k (fun t ↦ u t / c) t₀ = taylorCoeff k u t₀ / c := by
  simp_rw [div_eq_mul_inv]; exact taylorCoeff_mul_const k u c⁻¹ t₀

/-- Additivity of `taylorCoeff` for maps that are `C^k` at `t₀`. -/
@[to_fun taylorCoeff_fun_add]
theorem taylorCoeff_add {k : ℕ} {u v : 𝕜 → E} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hv : ContDiffAt 𝕜 k v t₀) :
    taylorCoeff k (u + v) t₀ = taylorCoeff k u t₀ + taylorCoeff k v t₀ := by
  rw [taylorCoeff_def, taylorCoeff_def, taylorCoeff_def, iteratedDeriv_add hu hv, smul_add]

/-- Compatibility of `taylorCoeff` with subtraction for maps that are `C^k` at `t₀`. -/
@[to_fun taylorCoeff_fun_sub]
theorem taylorCoeff_sub {k : ℕ} {u v : 𝕜 → E} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hv : ContDiffAt 𝕜 k v t₀) :
    taylorCoeff k (u - v) t₀ = taylorCoeff k u t₀ - taylorCoeff k v t₀ := by
  rw [taylorCoeff_def, taylorCoeff_def, taylorCoeff_def, iteratedDeriv_sub hu hv, smul_sub]

/-- Linearity of `taylorCoeff` across finite `Finset` sums of maps that are `C^k` at `t₀`. -/
@[to_fun taylorCoeff_fun_sum]
theorem taylorCoeff_sum {ι : Type*} {s : Finset ι} {k : ℕ} {u : ι → 𝕜 → E} {t₀ : 𝕜}
    (hu : ∀ i ∈ s, ContDiffAt 𝕜 k (u i) t₀) :
    taylorCoeff k (∑ i ∈ s, u i) t₀ = ∑ i ∈ s, taylorCoeff k (u i) t₀ := by
  rw [taylorCoeff_def, iteratedDeriv_sum hu, Finset.smul_sum]; rfl

end Core

/-! ### Characteristic-zero scaling, jet equivalence, and derivative shifts -/

section CharZeroCore

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scaling `taylorCoeff k u t₀` by `(k.factorial : 𝕜)` recovers `iteratedDeriv k u t₀`. -/
theorem factorial_smul_taylorCoeff (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    (k.factorial : 𝕜) • taylorCoeff k u t₀ = iteratedDeriv k u t₀ := by
  have hk : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [taylorCoeff_def, smul_smul, mul_inv_cancel₀ hk, one_smul]

/-- Natural-number scalar multiple `k! • taylorCoeff k u t₀ = iteratedDeriv k u t₀`. -/
theorem factorial_nsmul_taylorCoeff (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    k.factorial • taylorCoeff k u t₀ = iteratedDeriv k u t₀ := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜, factorial_smul_taylorCoeff]

/-- Scalar-field factorial identity `(k! : 𝕜) * taylorCoeff k u t₀ = iteratedDeriv k u t₀`. -/
theorem factorial_mul_taylorCoeff (k : ℕ) (u : 𝕜 → 𝕜) (t₀ : 𝕜) :
    (k.factorial : 𝕜) * taylorCoeff k u t₀ = iteratedDeriv k u t₀ := by
  simpa only [smul_eq_mul] using factorial_smul_taylorCoeff k u t₀

/-- Single-order equivalence between equality of `taylorCoeff` and equality of `iteratedDeriv`. -/
theorem taylorCoeff_eq_iff_iteratedDeriv_eq {k : ℕ} {u v : 𝕜 → E} {t₀ : 𝕜} :
    taylorCoeff k u t₀ = taylorCoeff k v t₀ ↔ iteratedDeriv k u t₀ = iteratedDeriv k v t₀ :=
  ⟨fun h ↦ by rw [← factorial_smul_taylorCoeff k u t₀, ← factorial_smul_taylorCoeff k v t₀, h],
    fun h ↦ by rw [taylorCoeff_def, taylorCoeff_def, h]⟩

/-- Equality of normalized Taylor coefficients up to order `k` is equivalent to equality of
iterated derivatives up to order `k`. -/
theorem eq_iff_iteratedDeriv_eq {k : ℕ} {u v : 𝕜 → E} {t₀ : 𝕜} :
    (∀ j ≤ k, taylorCoeff j u t₀ = taylorCoeff j v t₀) ↔
      ∀ j ≤ k, iteratedDeriv j u t₀ = iteratedDeriv j v t₀ :=
  forall₂_congr fun _ _ ↦ taylorCoeff_eq_iff_iteratedDeriv_eq

/-- Monomial shift invariance: multiplying by `(t - t₀) ^ p` shifts normalized Taylor
coefficients at `t₀` up by `p` (`TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul`). -/
theorem taylorCoeff_pow_sub_smul (p i : ℕ) {h : 𝕜 → E} {t₀ : 𝕜}
    (hh : ContDiffAt 𝕜 (p + i) h t₀) :
    taylorCoeff (p + i) (fun t ↦ (t - t₀) ^ p • h t) t₀ = taylorCoeff i h t₀ :=
  TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul p i hh

/-- Derivative shift: `(deriv u)_k = (k + 1) • (u)_{k + 1}`. -/
theorem taylorCoeff_deriv (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff k (deriv u) t₀ = (k + 1 : 𝕜) • taylorCoeff (k + 1) u t₀ := by
  have hk1 : (k + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [taylorCoeff_def, taylorCoeff_def, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul]

/-- Scalar-field derivative shift: `(deriv u)_k = (k + 1) * (u)_{k + 1}`. -/
theorem taylorCoeff_deriv_field (k : ℕ) (u : 𝕜 → 𝕜) (t₀ : 𝕜) :
    taylorCoeff k (deriv u) t₀ = (k + 1 : 𝕜) * taylorCoeff (k + 1) u t₀ := by
  simpa only [smul_eq_mul] using taylorCoeff_deriv k u t₀

/-- Inverse derivative shift: `(u)_{k + 1} = (k + 1)⁻¹ • (deriv u)_k`. -/
theorem taylorCoeff_succ_eq_inv_smul_deriv (k : ℕ) (u : 𝕜 → E) (t₀ : 𝕜) :
    taylorCoeff (k + 1) u t₀ = ((k + 1 : 𝕜)⁻¹) • taylorCoeff k (deriv u) t₀ := by
  have hk1 : (k + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [taylorCoeff_deriv, smul_smul, inv_mul_cancel₀ hk1, one_smul]

/-- Scalar-field inverse derivative shift: `(u)_{k + 1} = (k + 1)⁻¹ * (deriv u)_k`. -/
theorem taylorCoeff_succ_eq_inv_mul_deriv (k : ℕ) (u : 𝕜 → 𝕜) (t₀ : 𝕜) :
    taylorCoeff (k + 1) u t₀ = (k + 1 : 𝕜)⁻¹ * taylorCoeff k (deriv u) t₀ := by
  simpa only [smul_eq_mul] using taylorCoeff_succ_eq_inv_smul_deriv k u t₀

end CharZeroCore

/-! ### Bilinear scalar action, Cauchy product, and recursive division -/

section BilinearAndRing

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedRing A] [NormedAlgebra 𝕜 A]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E]

/-- Cauchy convolution formula for the `k`-th Taylor coefficient of a pointwise algebra-module
action `u • h` when `u` and `h` are `C^k` at `t₀`. -/
@[to_fun taylorCoeff_fun_smul]
theorem taylorCoeff_smul {k : ℕ} {u : 𝕜 → A} {h : 𝕜 → E} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hh : ContDiffAt 𝕜 k h t₀) :
    taylorCoeff k (u • h) t₀ =
      ∑ j ∈ Finset.range (k + 1), taylorCoeff j u t₀ • taylorCoeff (k - j) h t₀ := by
  have hleib := iteratedDerivWithin_smul (Set.mem_univ t₀) uniqueDiffOn_univ
    hu.contDiffWithinAt hh.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hleib
  rw [taylorCoeff_def, hleib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hjk
  have hcf : (k.choose j : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
  have hjf : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkjf : ((k - j).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
  have hscalar : ((k.factorial : 𝕜)⁻¹) * (k.choose j : 𝕜) =
      ((j.factorial : 𝕜)⁻¹) * (((k - j).factorial : 𝕜)⁻¹) := by
    rw [← hchoose]; push_cast; field_simp
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, hscalar]
  set c₁ : 𝕜 := (j.factorial : 𝕜)⁻¹
  set c₂ : 𝕜 := ((k - j).factorial : 𝕜)⁻¹
  calc (c₁ * c₂) • (iteratedDeriv j u t₀ • iteratedDeriv (k - j) h t₀)
      = c₁ • ((algebraMap 𝕜 A c₂ * iteratedDeriv j u t₀) • iteratedDeriv (k - j) h t₀) := by
          rw [mul_smul, algebra_compatible_smul A c₂, mul_smul]
    _ = (c₁ • iteratedDeriv j u t₀) • (c₂ • iteratedDeriv (k - j) h t₀) := by
          rw [Algebra.commutes, mul_smul, ← algebra_compatible_smul A c₂, smul_assoc]

/-- Antidiagonal Cauchy convolution formula for `taylorCoeff k (u • h) t₀`. -/
theorem taylorCoeff_smul_antidiagonal {k : ℕ} {u : 𝕜 → A} {h : 𝕜 → E} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hh : ContDiffAt 𝕜 k h t₀) :
    taylorCoeff k (u • h) t₀ =
      ∑ ij ∈ Finset.antidiagonal k, taylorCoeff ij.1 u t₀ • taylorCoeff ij.2 h t₀ := by
  rw [taylorCoeff_smul hu hh, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ taylorCoeff i u t₀ • taylorCoeff j h t₀) k]

/-- Cauchy product formula for normalized Taylor coefficients in a normed `𝕜`-algebra over
`Finset.range (k + 1)`. -/
@[to_fun taylorCoeff_fun_mul]
theorem taylorCoeff_mul {k : ℕ} {u v : 𝕜 → A} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hv : ContDiffAt 𝕜 k v t₀) :
    taylorCoeff k (u * v) t₀ =
      ∑ j ∈ Finset.range (k + 1), taylorCoeff j u t₀ * taylorCoeff (k - j) v t₀ := by
  simpa only [smul_eq_mul] using taylorCoeff_smul (E := A) hu hv

/-- Cauchy product formula for normalized Taylor coefficients in a normed `𝕜`-algebra over
`Finset.antidiagonal k`. -/
@[to_fun taylorCoeff_fun_mul_antidiagonal]
theorem taylorCoeff_mul_antidiagonal {k : ℕ} {u v : 𝕜 → A} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hv : ContDiffAt 𝕜 k v t₀) :
    taylorCoeff k (u * v) t₀ =
      ∑ ij ∈ Finset.antidiagonal k, taylorCoeff ij.1 u t₀ * taylorCoeff ij.2 v t₀ := by
  simpa only [smul_eq_mul] using taylorCoeff_smul_antidiagonal (E := A) hu hv

/-- Cauchy convolution formula for the square `u ^ 2` (`u * u`) in a normed `𝕜`-algebra. -/
@[to_fun taylorCoeff_fun_sq]
theorem taylorCoeff_sq {k : ℕ} {u : 𝕜 → A} {t₀ : 𝕜} (hu : ContDiffAt 𝕜 k u t₀) :
    taylorCoeff k (u ^ 2) t₀ =
      ∑ j ∈ Finset.range (k + 1), taylorCoeff j u t₀ * taylorCoeff (k - j) u t₀ := by
  rw [sq, taylorCoeff_mul hu hu]

/-- Cauchy convolution formula for the product `u * u` in a normed `𝕜`-algebra. -/
@[to_fun taylorCoeff_fun_mul_self]
theorem taylorCoeff_mul_self {k : ℕ} {u : 𝕜 → A} {t₀ : 𝕜} (hu : ContDiffAt 𝕜 k u t₀) :
    taylorCoeff k (u * u) t₀ =
      ∑ j ∈ Finset.range (k + 1), taylorCoeff j u t₀ * taylorCoeff (k - j) u t₀ :=
  taylorCoeff_mul hu hu

end BilinearAndRing

section Division

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Triangular recurrence for the `k`-th Taylor coefficient of a quotient `u / v` when `u` and `v`
are `C^k` at `t₀` and `v t₀ ≠ 0`. -/
theorem taylorCoeff_div {k : ℕ} {u v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 k u t₀) (hv : ContDiffAt 𝕜 k v t₀) (hv₀ : v t₀ ≠ 0) :
    taylorCoeff k (fun t ↦ u t / v t) t₀ =
      (v t₀)⁻¹ * (taylorCoeff k u t₀ -
        ∑ j ∈ Finset.range k,
          taylorCoeff j (fun t ↦ u t / v t) t₀ * taylorCoeff (k - j) v t₀) := by
  have hq : ContDiffAt 𝕜 k (fun t ↦ u t / v t) t₀ := hu.fun_div hv hv₀
  have hmul : (fun t ↦ (u t / v t) * v t) =ᶠ[𝓝 t₀] u := by
    filter_upwards [hv.continuousAt.eventually_ne hv₀] with t hvt
    exact div_mul_cancel₀ (u t) hvt
  have hprod := taylorCoeff_congr_nhds (k := k) hmul.symm
  rw [taylorCoeff_fun_mul hq hv, Finset.sum_range_succ, Nat.sub_self, taylorCoeff_zero] at hprod
  rw [eq_inv_mul_iff_mul_eq₀ hv₀, mul_comm, eq_sub_iff_add_eq]
  simpa only [add_comm] using hprod.symm

/-- Triangular recurrence for the `k`-th Taylor coefficient of the reciprocal `t ↦ (v t)⁻¹` when
`v` is `C^k` at `t₀` and `v t₀ ≠ 0`. -/
theorem taylorCoeff_inv {k : ℕ} {v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hv : ContDiffAt 𝕜 k v t₀) (hv₀ : v t₀ ≠ 0) :
    taylorCoeff k (fun t ↦ (v t)⁻¹) t₀ =
      (v t₀)⁻¹ * ((if k = 0 then 1 else 0) -
        ∑ j ∈ Finset.range k,
          taylorCoeff j (fun t ↦ (v t)⁻¹) t₀ * taylorCoeff (k - j) v t₀) := by
  simpa only [one_div, taylorCoeff_const] using
    taylorCoeff_div (k := k) (u := fun _ : 𝕜 ↦ (1 : 𝕜)) contDiffAt_const hv hv₀

/-- Positive-order recurrence `(1 / v)_{k + 1} = -(v t₀)⁻¹ * ∑_{j = 0}^k (1 / v)_j (v)_{k + 1 - j}`
for `v` of class `C^{k + 1}` at `t₀` with `v t₀ ≠ 0`. -/
theorem taylorCoeff_inv_succ {k : ℕ} {v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hv : ContDiffAt 𝕜 (k + 1) v t₀) (hv₀ : v t₀ ≠ 0) :
    taylorCoeff (k + 1) (fun t ↦ (v t)⁻¹) t₀ =
      -(v t₀)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        taylorCoeff j (fun t ↦ (v t)⁻¹) t₀ * taylorCoeff (k + 1 - j) v t₀ := by
  rw [taylorCoeff_inv hv hv₀]; simp

end Division

/-! ### Differential convolution (`ddot`) operators and Moore's recurrence theorem -/

section DdotAlgebraic

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Step differential convolution `(k + 1)⁻¹ • ∑_{j = 0}^k ((j + 1) * U (j + 1)) • H (k - j)`
computing the `(k + 1)`-st Taylor coefficient from a differential relation `v' = u' • h`. -/
@[expose]
def taylorDdotStep (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) : E :=
  ((k + 1 : 𝕜)⁻¹) • ∑ j ∈ Finset.range (k + 1), ((j + 1 : 𝕜) * U (j + 1)) • H (k - j)

/-- Indexed differential convolution `k⁻¹ • ∑_{j = 1}^k (j * U j) • H (k - j)` on coefficient
sequences `U : ℕ → 𝕜` and `H : ℕ → E`. -/
@[expose]
def taylorDdot (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) : E :=
  ((k : 𝕜)⁻¹) • ∑ j ∈ Finset.Icc 1 k, ((j : 𝕜) * U j) • H (k - j)

/-- Definitional unfolding of `taylorDdotStep`. -/
theorem taylorDdotStep_def (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) :
    taylorDdotStep U H k =
      ((k + 1 : 𝕜)⁻¹) • ∑ j ∈ Finset.range (k + 1), ((j + 1 : 𝕜) * U (j + 1)) • H (k - j) := rfl

/-- Definitional unfolding of `taylorDdot`. -/
theorem taylorDdot_def (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) :
    taylorDdot U H k = ((k : 𝕜)⁻¹) • ∑ j ∈ Finset.Icc 1 k, ((j : 𝕜) * U j) • H (k - j) := rfl

/-- Evaluation of `taylorDdotStep` at index `0`: `taylorDdotStep U H 0 = U 1 • H 0`. -/
theorem taylorDdotStep_zero (U : ℕ → 𝕜) (H : ℕ → E) :
    taylorDdotStep U H 0 = U 1 • H 0 := by simp [taylorDdotStep_def]

/-- At index `0`, `taylorDdot U H 0` vanishes because `Finset.Icc 1 0` is empty. -/
@[simp, grind =]
theorem taylorDdot_zero (U : ℕ → 𝕜) (H : ℕ → E) : taylorDdot U H 0 = 0 := by simp [taylorDdot_def]

/-- Index-shift bridge equating `taylorDdot U H (k + 1)` with `taylorDdotStep U H k`. -/
theorem taylorDdot_succ (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) :
    taylorDdot U H (k + 1) = taylorDdotStep U H k := by
  rw [taylorDdot_def, taylorDdotStep_def, Nat.cast_add_one]
  congr 1; symm
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hj; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hm.1⟩
  · intro j _; rw [Nat.cast_add_one, Nat.succ_sub_succ_eq_sub]

/-- Scalar-sequence presentation of `taylorDdotStep` with multiplication in place of `•`. -/
theorem taylorDdotStep_field (U H : ℕ → 𝕜) (k : ℕ) :
    taylorDdotStep U H k =
      (k + 1 : 𝕜)⁻¹ * ∑ j ∈ Finset.range (k + 1), (j + 1 : 𝕜) * U (j + 1) * H (k - j) := by
  simp [taylorDdotStep_def, mul_assoc]

/-- Scalar-sequence presentation of `taylorDdot` with multiplication in place of `•`. -/
theorem taylorDdot_field (U H : ℕ → 𝕜) (k : ℕ) :
    taylorDdot U H k = (k : 𝕜)⁻¹ * ∑ j ∈ Finset.Icc 1 k, (j : 𝕜) * U j * H (k - j) := by
  simp [taylorDdot_def, mul_assoc]

/-- Vanishing of `taylorDdotStep` when the left sequence is identically zero. -/
@[simp, grind =] theorem taylorDdotStep_zero_left (H : ℕ → E) (k : ℕ) :
    taylorDdotStep (0 : ℕ → 𝕜) H k = 0 := by simp [taylorDdotStep_def]

/-- Vanishing of `taylorDdotStep` when the right sequence is identically zero. -/
@[simp, grind =] theorem taylorDdotStep_zero_right (U : ℕ → 𝕜) (k : ℕ) :
    taylorDdotStep U (0 : ℕ → E) k = 0 := by simp [taylorDdotStep_def]

/-- Vanishing of `taylorDdot` when the left sequence is identically zero. -/
@[simp, grind =] theorem taylorDdot_zero_left (H : ℕ → E) (k : ℕ) :
    taylorDdot (0 : ℕ → 𝕜) H k = 0 := by simp [taylorDdot_def]

/-- Vanishing of `taylorDdot` when the right sequence is identically zero. -/
@[simp, grind =] theorem taylorDdot_zero_right (U : ℕ → 𝕜) (k : ℕ) :
    taylorDdot U (0 : ℕ → E) k = 0 := by simp [taylorDdot_def]

end DdotAlgebraic

section DdotNeg

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Right negation commutes with `taylorDdotStep`. -/
@[to_fun taylorDdotStep_fun_neg_right, simp, grind =]
theorem taylorDdotStep_neg_right (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) :
    taylorDdotStep U (-H) k = -taylorDdotStep U H k := by
  simp [taylorDdotStep_def, Finset.sum_neg_distrib]

/-- Right negation commutes with `taylorDdot`. -/
@[to_fun taylorDdot_fun_neg_right, simp, grind =]
theorem taylorDdot_neg_right (U : ℕ → 𝕜) (H : ℕ → E) (k : ℕ) :
    taylorDdot U (-H) k = -taylorDdot U H k := by
  simp [taylorDdot_def, Finset.sum_neg_distrib]

end DdotNeg

section MooreRecurrence

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Moore's differential convolution recurrence (step form).** If `deriv v =ᶠ[𝓝 t₀] deriv u • h`
where `deriv u` and `h` are `C^k` at `t₀`, then `taylorCoeff (k + 1) v t₀` is given by
`taylorDdotStep` of the Taylor coefficient sequences of `u` and `h`. -/
theorem taylorCoeff_succ_of_deriv_eq_smul {k : ℕ} {u : 𝕜 → 𝕜} {h v : 𝕜 → E} {t₀ : 𝕜}
    (hu' : ContDiffAt 𝕜 k (deriv u) t₀) (hh : ContDiffAt 𝕜 k h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h t) :
    taylorCoeff (k + 1) v t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) k := by
  rw [taylorCoeff_succ_eq_inv_smul_deriv, taylorCoeff_congr_nhds hv,
    taylorCoeff_fun_smul hu' hh, taylorDdotStep_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [taylorCoeff_deriv_field]

/-- Convenience form of `taylorCoeff_succ_of_deriv_eq_smul` assuming `ContDiffAt 𝕜 (k + 1) u t₀`
directly rather than `ContDiffAt 𝕜 k (deriv u) t₀`. -/
theorem taylorCoeff_succ_of_deriv_eq_smul' {k : ℕ} {u : 𝕜 → 𝕜} {h v : 𝕜 → E} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 (k + 1) u t₀) (hh : ContDiffAt 𝕜 k h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h t) :
    taylorCoeff (k + 1) v t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) k :=
  taylorCoeff_succ_of_deriv_eq_smul (hu.derivWithin (m := k) (by norm_cast)) hh hv

/-- Scalar-field specialization of `taylorCoeff_succ_of_deriv_eq_smul` for
`deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t`. -/
theorem taylorCoeff_succ_of_deriv_eq_mul {k : ℕ} {u h v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hu' : ContDiffAt 𝕜 k (deriv u) t₀) (hh : ContDiffAt 𝕜 k h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t) :
    taylorCoeff (k + 1) v t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) k :=
  taylorCoeff_succ_of_deriv_eq_smul (E := 𝕜) hu' hh hv

/-- Convenience scalar-field specialization of `taylorCoeff_succ_of_deriv_eq_smul'` assuming
`ContDiffAt 𝕜 (k + 1) u t₀`. -/
theorem taylorCoeff_succ_of_deriv_eq_mul' {k : ℕ} {u h v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hu : ContDiffAt 𝕜 (k + 1) u t₀) (hh : ContDiffAt 𝕜 k h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t) :
    taylorCoeff (k + 1) v t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) k :=
  taylorCoeff_succ_of_deriv_eq_smul' (E := 𝕜) hu hh hv

/-- Positive-order `taylorDdot` form of Moore's recurrence for `1 ≤ k`. -/
theorem taylorCoeff_eq_taylorDdot_of_deriv_eq_smul {k : ℕ} {u : 𝕜 → 𝕜} {h v : 𝕜 → E} {t₀ : 𝕜}
    (hk : 1 ≤ k) (hu' : ContDiffAt 𝕜 (k - 1 : ℕ) (deriv u) t₀)
    (hh : ContDiffAt 𝕜 (k - 1 : ℕ) h t₀) (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h t) :
    taylorCoeff k v t₀ =
      taylorDdot (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [taylorDdot_succ]
  exact taylorCoeff_succ_of_deriv_eq_smul hu' hh hv

/-- **Moore's differential convolution recurrence (`Finset.Icc 1 k` form).** For `1 ≤ k`, if
`deriv v =ᶠ[𝓝 t₀] deriv u • h` with `deriv u` and `h` of class `C^{k - 1}` at `t₀`, then
`taylorCoeff k v t₀ = k⁻¹ • ∑ j ∈ Finset.Icc 1 k, (j * (u)_j) • (h)_{k - j}`. -/
theorem taylorCoeff_of_deriv_eq_smul_Icc {k : ℕ} {u : 𝕜 → 𝕜} {h v : 𝕜 → E} {t₀ : 𝕜}
    (hk : 1 ≤ k) (hu' : ContDiffAt 𝕜 (k - 1 : ℕ) (deriv u) t₀)
    (hh : ContDiffAt 𝕜 (k - 1 : ℕ) h t₀) (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h t) :
    taylorCoeff k v t₀ =
      ((k : 𝕜)⁻¹) • ∑ j ∈ Finset.Icc 1 k,
        ((j : 𝕜) * taylorCoeff j u t₀) • taylorCoeff (k - j) h t₀ := by
  rw [taylorCoeff_eq_taylorDdot_of_deriv_eq_smul hk hu' hh hv, taylorDdot_def]

/-- Convenience `Finset.Icc 1 k` form of Moore's recurrence taking `ContDiffAt 𝕜 k u t₀` and
`ContDiffAt 𝕜 (k - 1 : ℕ) h t₀`. -/
theorem taylorCoeff_of_deriv_eq_smul_Icc' {k : ℕ} {u : 𝕜 → 𝕜} {h v : 𝕜 → E} {t₀ : 𝕜}
    (hk : 1 ≤ k) (hu : ContDiffAt 𝕜 k u t₀) (hh : ContDiffAt 𝕜 (k - 1 : ℕ) h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h t) :
    taylorCoeff k v t₀ =
      ((k : 𝕜)⁻¹) • ∑ j ∈ Finset.Icc 1 k,
        ((j : 𝕜) * taylorCoeff j u t₀) • taylorCoeff (k - j) h t₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← taylorDdot_def (fun j ↦ taylorCoeff j u t₀) (fun j ↦ taylorCoeff j h t₀) (m + 1),
    taylorDdot_succ]
  exact taylorCoeff_succ_of_deriv_eq_smul' (by simpa only [Nat.cast_add, Nat.cast_one] using hu)
    hh hv

/-- Scalar-field `Finset.Icc 1 k` form of Moore's recurrence for
`deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t` when `1 ≤ k`. -/
theorem taylorCoeff_of_deriv_eq_mul_Icc {k : ℕ} {u h v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hk : 1 ≤ k) (hu' : ContDiffAt 𝕜 (k - 1 : ℕ) (deriv u) t₀)
    (hh : ContDiffAt 𝕜 (k - 1 : ℕ) h t₀) (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t) :
    taylorCoeff k v t₀ =
      (k : 𝕜)⁻¹ * ∑ j ∈ Finset.Icc 1 k,
        (j : 𝕜) * taylorCoeff j u t₀ * taylorCoeff (k - j) h t₀ := by
  rw [taylorCoeff_eq_taylorDdot_of_deriv_eq_smul (E := 𝕜) hk hu' hh hv, taylorDdot_field]

/-- Convenience scalar-field `Finset.Icc 1 k` form of Moore's recurrence taking
`ContDiffAt 𝕜 k u t₀` and `ContDiffAt 𝕜 (k - 1 : ℕ) h t₀`. -/
theorem taylorCoeff_of_deriv_eq_mul_Icc' {k : ℕ} {u h v : 𝕜 → 𝕜} {t₀ : 𝕜}
    (hk : 1 ≤ k) (hu : ContDiffAt 𝕜 k u t₀) (hh : ContDiffAt 𝕜 (k - 1 : ℕ) h t₀)
    (hv : deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t * h t) :
    taylorCoeff k v t₀ =
      (k : 𝕜)⁻¹ * ∑ j ∈ Finset.Icc 1 k,
        (j : 𝕜) * taylorCoeff j u t₀ * taylorCoeff (k - j) h t₀ := by
  simpa only [smul_eq_mul, mul_assoc] using taylorCoeff_of_deriv_eq_smul_Icc' (E := 𝕜) hk hu hh hv

end MooreRecurrence

/-! ### Elementary nonlinear recurrences over `ℝ` -/

section ElementaryReal

/-- Exponential differential-convolution recurrence `(exp ∘ u)_{k + 1} = taylorDdotStep u v k`. -/
theorem taylorCoeff_exp_comp_succ {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContDiffAt ℝ (k + 1) u t₀) :
    taylorCoeff (k + 1) (fun t ↦ Real.exp (u t)) t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ Real.exp (u s)) t₀) k := by
  refine taylorCoeff_succ_of_deriv_eq_mul' hu ((hu.of_le (by norm_cast; omega)).exp) ?_
  filter_upwards [hu.eventually (by simp)] with t ht
  rw [deriv_exp (ht.differentiableAt (by norm_num)), mul_comm]

/-- Logarithmic differential-convolution recurrence `(log ∘ u)_{k + 1} = taylorDdotStep u u⁻¹ k`. -/
theorem taylorCoeff_log_comp_succ {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ (k + 1) u t₀) (hu₀ : u t₀ ≠ 0) :
    taylorCoeff (k + 1) (fun t ↦ Real.log (u t)) t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ (u s)⁻¹) t₀) k := by
  refine taylorCoeff_succ_of_deriv_eq_mul' hu ((hu.of_le (by norm_cast; omega)).fun_inv hu₀) ?_
  filter_upwards [hu.eventually (by simp), hu.continuousAt.eventually_ne hu₀] with t ht htu
  rw [deriv.log (ht.differentiableAt (by norm_num)) htu, div_eq_mul_inv]

private lemma taylorCoeff_succ_of_deriv_mul_eq {k : ℕ} {u v g : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ k u t₀) (hu₀ : u t₀ ≠ 0) (hv' : ContDiffAt ℝ k (deriv v) t₀)
    (hrel : (fun t ↦ deriv v t * u t) =ᶠ[𝓝 t₀] g) :
    taylorCoeff (k + 1) v t₀ =
      (u t₀)⁻¹ * ((k + 1 : ℝ)⁻¹ * taylorCoeff k g t₀ -
        (k + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
          (j + 1 : ℝ) * taylorCoeff (j + 1) v t₀ * taylorCoeff (k - j) u t₀) := by
  have hcoeff := taylorCoeff_congr_nhds (k := k) hrel
  rw [taylorCoeff_fun_mul hv' hu, Finset.sum_range_succ, Nat.sub_self, taylorCoeff_zero,
    taylorCoeff_deriv_field] at hcoeff
  have hsum : ∑ j ∈ Finset.range k, taylorCoeff j (deriv v) t₀ * taylorCoeff (k - j) u t₀ =
      ∑ j ∈ Finset.range k, (j + 1 : ℝ) * taylorCoeff (j + 1) v t₀ * taylorCoeff (k - j) u t₀ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [taylorCoeff_deriv_field]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [hsum] at hcoeff; rw [eq_inv_mul_iff_mul_eq₀ hu₀]
  apply mul_left_cancel₀ hk1
  rw [mul_sub, mul_inv_cancel_left₀ hk1, mul_inv_cancel_left₀ hk1]; linarith

/-- Direct self-recurrence for `(log ∘ u)_{k + 1}` avoiding an auxiliary reciprocal series when
`u : ℝ → ℝ` is `C^{k + 1}` at `t₀` and `u t₀ ≠ 0`. -/
theorem taylorCoeff_log_comp_succ_self {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ (k + 1) u t₀) (hu₀ : u t₀ ≠ 0) :
    taylorCoeff (k + 1) (fun t ↦ Real.log (u t)) t₀ =
      (u t₀)⁻¹ * (taylorCoeff (k + 1) u t₀ -
        (k + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
          (j + 1 : ℝ) * taylorCoeff (j + 1) (fun s ↦ Real.log (u s)) t₀ *
            taylorCoeff (k - j) u t₀) := by
  have h := taylorCoeff_succ_of_deriv_mul_eq (g := deriv u) (hu.of_le (by norm_cast; omega)) hu₀
    ((hu.log hu₀).derivWithin (m := k) (by norm_cast)) ?_
  · rwa [← taylorCoeff_succ_eq_inv_mul_deriv] at h
  · filter_upwards [hu.eventually (by simp), hu.continuousAt.eventually_ne hu₀] with t ht htu
    rw [deriv.log (ht.differentiableAt (by norm_num)) htu, div_mul_cancel₀ _ htu]

/-- Companion differential-convolution recurrence for `t ↦ u t ^ c` (`c : ℝ`) in terms of
`h(t) = c * u(t) ^ (c - 1)` when `u : ℝ → ℝ` is `C^{k + 1}` at `t₀` and `0 < u t₀`. -/
theorem taylorCoeff_rpow_const_comp_succ_ddot {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ (k + 1) u t₀) (hu₀ : 0 < u t₀) :
    taylorCoeff (k + 1) (fun t ↦ u t ^ c) t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ c * u s ^ (c - 1)) t₀) k := by
  have hh : ContDiffAt ℝ k (fun s ↦ c * u s ^ (c - 1)) t₀ :=
    contDiffAt_const.mul ((hu.of_le (by norm_cast; omega)).rpow_const_of_ne hu₀.ne')
  refine taylorCoeff_succ_of_deriv_eq_mul' hu hh ?_
  filter_upwards [hu.eventually (by simp), hu.continuousAt.eventually (lt_mem_nhds hu₀)]
    with t ht htu
  rw [deriv_rpow_const (ht.differentiableAt (by norm_num)) (Or.inl htu.ne')]; ring

/-- Split-sum `taylorDdotStep` self-recurrence for `t ↦ u t ^ c` derived from the linear
differential identity `(u ^ c)' * u = c * u' * u ^ c` when `0 < u t₀`. -/
theorem taylorCoeff_rpow_const_comp_succ_self_ddot {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ (k + 1) u t₀) (hu₀ : 0 < u t₀) :
    taylorCoeff (k + 1) (fun t ↦ u t ^ c) t₀ =
      (u t₀)⁻¹ * (c * taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
          (fun j ↦ taylorCoeff j (fun s ↦ u s ^ c) t₀) k -
        (k + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
          (j + 1 : ℝ) * taylorCoeff (j + 1) (fun s ↦ u s ^ c) t₀ *
            taylorCoeff (k - j) u t₀) := by
  -- Step 1: Set up `C^k` regularity for `v = u ^ c` and apply `taylorCoeff_succ_of_deriv_mul_eq`.
  set v : ℝ → ℝ := fun s ↦ u s ^ c
  have hv : ContDiffAt ℝ (k + 1) v t₀ := hu.rpow_const_of_ne hu₀.ne'
  have hu' : ContDiffAt ℝ k (deriv u) t₀ := hu.derivWithin (m := k) (by norm_cast)
  have hvk : ContDiffAt ℝ k v t₀ := hv.of_le (by norm_cast; omega)
  have h := taylorCoeff_succ_of_deriv_mul_eq (g := fun t ↦ c * (deriv u t * v t))
    (hu.of_le (by norm_cast; omega)) hu₀.ne' (hv.derivWithin (m := k) (by norm_cast)) ?_
  · -- Step 2: Expand `(c * (u' * v))_k` into `c * taylorDdotStep`.
    rw [taylorCoeff_const_mul, taylorCoeff_fun_mul hu' hvk, ← mul_assoc, mul_comm _ c,
      mul_assoc] at h
    rw [h, taylorDdotStep_field]
    congr 4
    exact Finset.sum_congr rfl fun j _ ↦ by rw [taylorCoeff_deriv_field]
  · -- Step 3: Verify the local differential identity `v' * u =ᶠ c * (u' * v)`.
    filter_upwards [hu.eventually (by simp), hu.continuousAt.eventually (lt_mem_nhds hu₀)]
      with t ht htu
    change deriv (fun s ↦ u s ^ c) t * u t = c * (deriv u t * u t ^ c)
    rw [deriv_rpow_const (ht.differentiableAt (by norm_num)) (Or.inl htu.ne'),
      show c * (deriv u t * u t ^ c) = deriv u t * c * (u t ^ (c - 1) * u t) by
        rw [← Real.rpow_add_one htu.ne' (c - 1), sub_add_cancel]; ring]
    ring

/-- **Euler's real-power Taylor recurrence.** For `u : ℝ → ℝ` of class `C^{k + 1}` at `t₀` with
`0 < u t₀` and any exponent `c : ℝ`, `(u ^ c)_{k + 1}` is determined purely from `(u)_•` and
lower-order coefficients of `u ^ c`. -/
theorem taylorCoeff_rpow_const_comp_succ {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ (k + 1) u t₀) (hu₀ : 0 < u t₀) :
    taylorCoeff (k + 1) (fun t ↦ u t ^ c) t₀ =
      (u t₀ * (k + 1 : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          (c * (j + 1 : ℝ) - ((k - j : ℕ) : ℝ)) *
            taylorCoeff (j + 1) u t₀ *
            taylorCoeff (k - j) (fun s ↦ u s ^ c) t₀ := by
  -- Step 1: Unfold the split-sum self-recurrence and reflect the trailing sum `0 ≤ j < k`.
  set U : ℕ → ℝ := fun j ↦ taylorCoeff j u t₀
  set V : ℕ → ℝ := fun j ↦ taylorCoeff j (fun s ↦ u s ^ c) t₀
  rw [taylorCoeff_rpow_const_comp_succ_self_ddot c hu hu₀, taylorDdotStep_field]
  have hrefl : ∑ j ∈ Finset.range k, (j + 1 : ℝ) * V (j + 1) * U (k - j) =
      ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * U (j + 1) * V (k - j) := by
    rw [← Finset.sum_range_reflect (fun j ↦ (j + 1 : ℝ) * V (j + 1) * U (k - j)) k,
      Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have h1 : k - 1 - j + 1 = k - j := by omega
    have h2 : k - (k - 1 - j) = j + 1 := by omega
    have hcast : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hcast, h1, h2]; ring
  -- Step 2: Combine both `Finset.range (k + 1)` sums and factor out `(u t₀ * (k + 1))⁻¹`.
  rw [hrefl, mul_comm (u t₀) (k + 1 : ℝ), mul_inv_rev, mul_assoc]
  congr 1
  rw [← mul_assoc, mul_comm c (k + 1 : ℝ)⁻¹, mul_assoc, ← mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [U, V]; ring

/-- Coupled oscillator recurrence `(cos ∘ u)_{k + 1} = -taylorDdotStep (u)_• (sin ∘ u)_• k`. -/
theorem taylorCoeff_cos_comp_succ {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContDiffAt ℝ (k + 1) u t₀) :
    taylorCoeff (k + 1) (fun t ↦ Real.cos (u t)) t₀ =
      -taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ Real.sin (u s)) t₀) k := by
  have hstep : taylorCoeff (k + 1) (fun t ↦ Real.cos (u t)) t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ -Real.sin (u s)) t₀) k := by
    refine taylorCoeff_succ_of_deriv_eq_mul' hu ((hu.of_le (by norm_cast; omega)).sin.neg) ?_
    filter_upwards [hu.eventually (by simp)] with t ht
    rw [deriv_cos (ht.differentiableAt (by norm_num))]; ring
  rw [hstep]; simp_rw [taylorCoeff_fun_neg]; exact taylorDdotStep_fun_neg_right _ _ k

/-- Coupled oscillator recurrence `(sin ∘ u)_{k + 1} = taylorDdotStep (u)_• (cos ∘ u)_• k`. -/
theorem taylorCoeff_sin_comp_succ {k : ℕ} {u : ℝ → ℝ} {t₀ : ℝ} (hu : ContDiffAt ℝ (k + 1) u t₀) :
    taylorCoeff (k + 1) (fun t ↦ Real.sin (u t)) t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ Real.cos (u s)) t₀) k := by
  refine taylorCoeff_succ_of_deriv_eq_mul' hu ((hu.of_le (by norm_cast; omega)).cos) ?_
  filter_upwards [hu.eventually (by simp)] with t ht
  rw [deriv_sin (ht.differentiableAt (by norm_num)), mul_comm]

/-! ### Concrete evaluations and non-vacuity checks -/

/-- Normalized Taylor coefficients of `Real.exp` at `t₀`: `(exp)_k(t₀) = (k!)⁻¹ * exp(t₀)`. -/
theorem taylorCoeff_exp (k : ℕ) (t₀ : ℝ) :
    taylorCoeff k Real.exp t₀ = (k.factorial : ℝ)⁻¹ * Real.exp t₀ := by
  rw [taylorCoeff_def, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, smul_eq_mul]

/-- Normalized Taylor coefficients of `Real.exp` at the origin: `(exp)_k(0) = (k!)⁻¹`. -/
@[simp, grind =] theorem taylorCoeff_exp_zero (k : ℕ) :
    taylorCoeff k Real.exp 0 = (k.factorial : ℝ)⁻¹ := by
  rw [taylorCoeff_exp, Real.exp_zero, mul_one]

/-- Explicit verification of `taylorDdot` on `(id)_•` and `(exp)_•` at `0` for `1 ≤ k`. -/
theorem taylorDdot_id_exp_zero {k : ℕ} (hk : 1 ≤ k) :
    taylorDdot (fun j ↦ taylorCoeff j (id : ℝ → ℝ) 0)
      (fun j ↦ taylorCoeff j Real.exp 0) k = (k.factorial : ℝ)⁻¹ := by
  rw [taylorDdot_field, ← taylorCoeff_of_deriv_eq_mul_Icc' (v := Real.exp) hk contDiffAt_id
    Real.contDiff_exp.contDiffAt, taylorCoeff_exp_zero]
  filter_upwards with t; simp [Real.deriv_exp]

/-- Non-vacuity witness: `taylorCoeff k Real.exp 0 > 0` and `taylorDdot` attains nonzero values. -/
theorem exists_taylorCoeff_and_taylorDdot_ne_zero :
    (∀ k : ℕ, 0 < taylorCoeff k Real.exp 0) ∧
      ∃ (U H : ℕ → ℝ) (k : ℕ), taylorDdot U H k ≠ 0 := by
  refine ⟨fun k ↦ ?_, ⟨fun j ↦ taylorCoeff j (id : ℝ → ℝ) 0,
    fun j ↦ taylorCoeff j Real.exp 0, 1, ?_⟩⟩
  · rw [taylorCoeff_exp_zero]; positivity
  · rw [taylorDdot_id_exp_zero le_rfl]; norm_num

end ElementaryReal

end NumericalAnalysis
