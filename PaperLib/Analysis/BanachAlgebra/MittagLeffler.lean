/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Mittag-Leffler Functions in Banach and Matrix Algebras

This module extends the two-parameter Mittag-Leffler function $E_{\alpha, \beta}$ and the
one-parameter Mittag-Leffler function $E_\alpha = E_{\alpha, 1}$ from $\mathbb{R}$ and
$\mathbb{C}$ to topological and Banach $\mathbb{R}$-algebras (`NormedSpace.mittagLeffler`,
`NormedSpace.mittagLefflerOne`) and to finite-dimensional real matrix algebras `Matrix m m ℝ`
without fixing any auxiliary matrix norm:

1. **Topological `ℝ`-algebra foundations**: power-series definitions, origin evaluations
   $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1} \cdot 1$ and $E_\alpha(0) = 1$, unconditional
   consistency with `Real.mittagLeffler` and `Complex.mittagLeffler`, classical exponential
   reduction $E_1(x) = \exp(x)$, and equivariance under conjugation by units $u \in
   \mathbb{A}^\times$ in any Hausdorff topological `ℝ`-algebra.
2. **Real Banach-algebra convergence and functoriality**: absolute norm-summability and
   unconditional `HasSum` convergence for $\alpha > 0$ (without assuming `‖1‖ = 1`), preservation
   under continuous `ℝ`-algebra homomorphisms, and scalar embedding via `algebraMap ℝ 𝔸`.
3. **Norm-free real matrix theory**: entrywise power bounds and unconditional convergence for
   $\alpha > 0$, scalar and diagonal matrix evaluations, transpose commutation and symmetry
   preservation, unit and invertible similarity equivariance, and diagonalizable spectral
   representations.
4. **Concrete `2 × 2` witnesses**: closed-form evaluation and non-diagonalizability on the
   nilpotent `2 × 2` Jordan block, and failure of $E_2(A + B) = E_2(A) E_2(B)$ for commuting
   scalar matrices in `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `NormedSpace.mittagLeffler`, `NormedSpace.mittagLefflerOne`, `NormedSpace.mittagLeffler_zero`,
  `NormedSpace.mittagLefflerOne_zero`: two- and one-parameter Mittag-Leffler series and origin
  values.
* `NormedSpace.mittagLeffler_real`, `NormedSpace.mittagLefflerOne_real`,
  `NormedSpace.mittagLeffler_complex`, `NormedSpace.mittagLefflerOne_complex`,
  `NormedSpace.mittagLeffler_one_one`, `NormedSpace.mittagLefflerOne_one`: scalar consistency and
  exponential reduction.
* `NormedSpace.summable_norm_mittagLeffler_term`, `NormedSpace.summable_mittagLeffler_term`,
  `NormedSpace.hasSum_mittagLeffler`, `NormedSpace.hasSum_mittagLefflerOne`,
  `NormedSpace.map_mittagLeffler`, `NormedSpace.map_mittagLefflerOne`,
  `NormedSpace.mittagLeffler_algebraMap`, `NormedSpace.mittagLefflerOne_algebraMap`,
  `NormedSpace.mittagLeffler_units_conj`, `NormedSpace.mittagLeffler_units_conj'`,
  `NormedSpace.mittagLefflerOne_units_conj`, `NormedSpace.mittagLefflerOne_units_conj'`:
  Banach-algebra convergence, continuous homomorphism functoriality, and unit conjugation.
* `Matrix.hasSum_mittagLeffler`, `Matrix.hasSum_mittagLefflerOne`,
  `Matrix.mittagLeffler_smul_one`, `Matrix.mittagLefflerOne_smul_one`,
  `Matrix.mittagLeffler_diagonal`, `Matrix.mittagLefflerOne_diagonal`,
  `Matrix.mittagLeffler_transpose`, `Matrix.mittagLefflerOne_transpose`,
  `Matrix.IsSymm.mittagLeffler`, `Matrix.IsSymm.mittagLefflerOne`,
  `Matrix.mittagLeffler_units_conj`, `Matrix.mittagLeffler_conj`,
  `Matrix.mittagLefflerOne_smul_of_conj_eq_diagonal`,
  `Matrix.mittagLefflerOne_smul_eq_conj_diagonal`, `Matrix.IsDiagonalizable.mittagLeffler`,
  `Matrix.IsDiagonalizable.mittagLefflerOne`: norm-free matrix Mittag-Leffler calculus and
  diagonalizable spectral formulas.
* `Matrix.mittagLefflerOne_jordanTwo_real`,
  `Matrix.not_isDiagonalizable_mittagLefflerOne_jordanTwo_real`,
  `Matrix.mittagLefflerOne_two_add_ne_mul_fin_two`: concrete `Fin 2` witnesses.

## References

* Paulo M. Carvalho-Neto, Cesar E. T. Ledesma, *There and Back Again: Revisiting the Failure of
  Concatenation in Mittag-Leffler Functions*, arXiv:2508.05788 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators Matrix Nat Topology

namespace NormedSpace

/-! ### Definitions and origin values in topological `ℝ`-modules over rings -/

section Defs

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [Module ℝ 𝔸]

/-- Two-parameter Mittag-Leffler series $E_{\alpha, \beta}(x) = \sum_{n=0}^\infty
\Gamma(\alpha n + \beta)^{-1} \cdot x^n$ in a unital ring `𝔸` equipped with a topology and an
`ℝ`-module structure. -/
noncomputable def mittagLeffler (α β : ℝ) (x : 𝔸) : 𝔸 :=
  ∑' n : ℕ, (Real.Gamma (α * n + β))⁻¹ • x ^ n

/-- Definitional unfolding of `NormedSpace.mittagLeffler`. -/
theorem mittagLeffler_def (α β : ℝ) (x : 𝔸) :
    mittagLeffler α β x = ∑' n : ℕ, (Real.Gamma (α * n + β))⁻¹ • x ^ n := by
  rfl

/-- One-parameter Mittag-Leffler series $E_\alpha(x) = E_{\alpha, 1}(x)$ in a unital ring `𝔸`
equipped with a topology and an `ℝ`-module structure. -/
noncomputable def mittagLefflerOne (α : ℝ) (x : 𝔸) : 𝔸 :=
  mittagLeffler α 1 x

/-- Definitional unfolding of `NormedSpace.mittagLefflerOne`. -/
theorem mittagLefflerOne_def (α : ℝ) (x : 𝔸) :
    mittagLefflerOne α x = mittagLeffler α 1 x := by
  rfl

/-- Origin value $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1} \cdot 1$ in `𝔸`. -/
@[simp, grind =]
theorem mittagLeffler_zero (α β : ℝ) :
    mittagLeffler α β (0 : 𝔸) = (Real.Gamma β)⁻¹ • (1 : 𝔸) := by
  rw [mittagLeffler_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, smul_zero]

/-- Origin value $E_\alpha(0) = 1$ in `𝔸`. -/
@[simp, grind =]
theorem mittagLefflerOne_zero (α : ℝ) : mittagLefflerOne α (0 : 𝔸) = 1 := by
  rw [mittagLefflerOne_def, mittagLeffler_zero, Real.Gamma_one, inv_one, one_smul]

end Defs

/-! ### Scalar identifications on `ℂ` and `ℝ` -/

/-- On `ℂ`, `NormedSpace.mittagLeffler` agrees unconditionally with `Complex.mittagLeffler`. -/
@[simp]
theorem mittagLeffler_complex (α β : ℝ) (z : ℂ) :
    NormedSpace.mittagLeffler α β z = Complex.mittagLeffler α β z := by
  rw [mittagLeffler_def, Complex.mittagLeffler_def]
  refine tsum_congr fun n ↦ ?_
  have hG : (Real.Gamma (α * n + β) : ℂ) = Complex.Gamma ((α : ℂ) * n + (β : ℂ)) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [Complex.real_smul, Complex.ofReal_inv, hG, inv_mul_eq_div]

/-- On `ℂ`, `NormedSpace.mittagLefflerOne` agrees unconditionally with
`Complex.mittagLefflerOne`. -/
@[simp]
theorem mittagLefflerOne_complex (α : ℝ) (z : ℂ) :
    NormedSpace.mittagLefflerOne α z = Complex.mittagLefflerOne α z := by
  rw [mittagLefflerOne_def, Complex.mittagLefflerOne_def, mittagLeffler_complex, Complex.ofReal_one]

/-- On `ℝ`, `NormedSpace.mittagLeffler` agrees unconditionally with `Real.mittagLeffler`. -/
@[simp]
theorem mittagLeffler_real (α β x : ℝ) :
    NormedSpace.mittagLeffler α β x = Real.mittagLeffler α β x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mittagLeffler, ← mittagLeffler_complex, mittagLeffler_def, mittagLeffler_def,
    Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.real_smul]

/-- On `ℝ`, `NormedSpace.mittagLefflerOne` agrees unconditionally with `Real.mittagLefflerOne`. -/
@[simp]
theorem mittagLefflerOne_real (α x : ℝ) :
    NormedSpace.mittagLefflerOne α x = Real.mittagLefflerOne α x := by
  rw [mittagLefflerOne_def, Real.mittagLefflerOne_def, mittagLeffler_real]

/-! ### Classical exponential reduction and topological unit conjugation -/

private lemma units_conj_pow {R : Type*} [Ring R] (u : Rˣ) (x : R) (n : ℕ) :
    ((u : R) * x * (↑u⁻¹ : R)) ^ n = (u : R) * x ^ n * (↑u⁻¹ : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (u : R) * x ^ n * (↑u⁻¹ : R) * ((u : R) * x * (↑u⁻¹ : R)) =
          (u : R) * x ^ n * ((↑u⁻¹ : R) * (u : R)) * x * (↑u⁻¹ : R) := by
        simp only [mul_assoc]
      _ = (u : R) * (x ^ n * x) * (↑u⁻¹ : R) := by simp [mul_assoc]

section TopologicalAlgebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- Classical exponential reduction $E_{1, 1}(x) = \exp(x)$ in any topological `ℝ`-algebra. -/
@[simp]
theorem mittagLeffler_one_one (x : 𝔸) :
    NormedSpace.mittagLeffler 1 1 x = NormedSpace.exp x := by
  rw [mittagLeffler_def, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n ↦ ?_
  rw [one_mul, Real.Gamma_nat_eq_factorial]

/-- Classical exponential reduction $E_1(x) = \exp(x)$ in any topological `ℝ`-algebra. -/
@[simp]
theorem mittagLefflerOne_one (x : 𝔸) :
    NormedSpace.mittagLefflerOne 1 x = NormedSpace.exp x :=
  mittagLeffler_one_one x

section UnitsConj

variable [T2Space 𝔸]

private noncomputable def unitsConjCLE (u : 𝔸ˣ) : 𝔸 ≃L[ℝ] 𝔸 where
  toFun x := (u : 𝔸) * x * (↑u⁻¹ : 𝔸)
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]
  invFun x := (↑u⁻¹ : 𝔸) * x * (u : 𝔸)
  left_inv x := by
    calc
      (↑u⁻¹ : 𝔸) * ((u : 𝔸) * x * (↑u⁻¹ : 𝔸)) * (u : 𝔸) =
          ((↑u⁻¹ : 𝔸) * (u : 𝔸)) * x * ((↑u⁻¹ : 𝔸) * (u : 𝔸)) := by
        simp only [mul_assoc]
      _ = x := by simp
  right_inv x := by
    calc
      (u : 𝔸) * ((↑u⁻¹ : 𝔸) * x * (u : 𝔸)) * (↑u⁻¹ : 𝔸) =
          ((u : 𝔸) * (↑u⁻¹ : 𝔸)) * x * ((u : 𝔸) * (↑u⁻¹ : 𝔸)) := by
        simp only [mul_assoc]
      _ = x := by simp
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- In any Hausdorff topological `ℝ`-algebra, `NormedSpace.mittagLeffler` is equivariant under
conjugation by units `x ↦ u * x * u⁻¹`. -/
theorem mittagLeffler_units_conj (u : 𝔸ˣ) (α β : ℝ) (x : 𝔸) :
    mittagLeffler α β ((u : 𝔸) * x * (↑u⁻¹ : 𝔸)) =
      (u : 𝔸) * mittagLeffler α β x * (↑u⁻¹ : 𝔸) := by
  change mittagLeffler α β ((u : 𝔸) * x * (↑u⁻¹ : 𝔸)) = unitsConjCLE u (mittagLeffler α β x)
  rw [mittagLeffler_def, mittagLeffler_def, (unitsConjCLE u).map_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearEquiv.map_smul, units_conj_pow]
  rfl

/-- In any Hausdorff topological `ℝ`-algebra, `NormedSpace.mittagLeffler` is equivariant under
inverse conjugation by units `x ↦ u⁻¹ * x * u`. -/
theorem mittagLeffler_units_conj' (u : 𝔸ˣ) (α β : ℝ) (x : 𝔸) :
    mittagLeffler α β ((↑u⁻¹ : 𝔸) * x * (u : 𝔸)) =
      (↑u⁻¹ : 𝔸) * mittagLeffler α β x * (u : 𝔸) :=
  mittagLeffler_units_conj u⁻¹ α β x

/-- In any Hausdorff topological `ℝ`-algebra, `NormedSpace.mittagLefflerOne` is equivariant under
conjugation by units `x ↦ u * x * u⁻¹`. -/
theorem mittagLefflerOne_units_conj (u : 𝔸ˣ) (α : ℝ) (x : 𝔸) :
    mittagLefflerOne α ((u : 𝔸) * x * (↑u⁻¹ : 𝔸)) =
      (u : 𝔸) * mittagLefflerOne α x * (↑u⁻¹ : 𝔸) :=
  mittagLeffler_units_conj u α 1 x

/-- In any Hausdorff topological `ℝ`-algebra, `NormedSpace.mittagLefflerOne` is equivariant under
inverse conjugation by units `x ↦ u⁻¹ * x * u`. -/
theorem mittagLefflerOne_units_conj' (u : 𝔸ˣ) (α : ℝ) (x : 𝔸) :
    mittagLefflerOne α ((↑u⁻¹ : 𝔸) * x * (u : 𝔸)) =
      (↑u⁻¹ : 𝔸) * mittagLefflerOne α x * (u : 𝔸) :=
  mittagLeffler_units_conj' u α 1 x

end UnitsConj

end TopologicalAlgebra

/-! ### Absolute convergence and homomorphism functoriality in real Banach algebras -/

private lemma norm_pow_le_norm_one_add_one_mul {R : Type*} [NormedRing R] (x : R) (n : ℕ) :
    ‖x ^ n‖ ≤ (‖(1 : R)‖ + 1) * ‖x‖ ^ n := by
  rcases n with _ | k
  · simp
  · have hpow : ∀ m : ℕ, ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          ‖x ^ (m + 2)‖ = ‖x ^ (m + 1) * x‖ := by rw [pow_succ]
          _ ≤ ‖x ^ (m + 1)‖ * ‖x‖ := norm_mul_le _ _
          _ ≤ ‖x‖ ^ (m + 1) * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg x)
          _ = ‖x‖ ^ (m + 2) := by rw [← pow_succ]
    calc
      ‖x ^ (k + 1)‖ ≤ ‖x‖ ^ (k + 1) := hpow k
      _ = 1 * ‖x‖ ^ (k + 1) := (one_mul _).symm
      _ ≤ (‖(1 : R)‖ + 1) * ‖x‖ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (1 : R)])
          (pow_nonneg (norm_nonneg x) _)

section NormedAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- In any normed `ℝ`-algebra `𝔸` (without assuming `‖1‖ = 1`), the general term of
`NormedSpace.mittagLeffler α β x` is absolutely norm-summable whenever `0 < α`. -/
theorem summable_norm_mittagLeffler_term {α : ℝ} (hα : 0 < α) (β : ℝ) (x : 𝔸) :
    Summable fun n : ℕ ↦ ‖(Real.Gamma (α * n + β))⁻¹ • x ^ n‖ := by
  have hmaj : Summable fun n : ℕ ↦
      (‖(1 : 𝔸)‖ + 1) * (‖x‖ ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖) :=
    (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ)
      (norm_nonneg x)).mul_left (‖(1 : 𝔸)‖ + 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  have hG : ‖Real.Gamma (α * n + β)‖ = ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ := by
    rw [← Complex.norm_real, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  calc
    ‖(Real.Gamma (α * n + β))⁻¹ • x ^ n‖ =
        ‖Real.Gamma (α * n + β)‖⁻¹ * ‖x ^ n‖ := by rw [norm_smul, norm_inv]
    _ ≤ ‖Real.Gamma (α * n + β)‖⁻¹ * ((‖(1 : 𝔸)‖ + 1) * ‖x‖ ^ n) :=
      mul_le_mul_of_nonneg_left (norm_pow_le_norm_one_add_one_mul x n) (by positivity)
    _ = (‖(1 : 𝔸)‖ + 1) * (‖x‖ ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖) := by
      rw [hG, div_eq_mul_inv]
      ring

section Complete

variable [CompleteSpace 𝔸]

/-- In any real Banach algebra `𝔸`, the series defining `NormedSpace.mittagLeffler α β x` is
unconditionally summable for `0 < α`. -/
theorem summable_mittagLeffler_term {α : ℝ} (hα : 0 < α) (β : ℝ) (x : 𝔸) :
    Summable fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • x ^ n :=
  (summable_norm_mittagLeffler_term hα β x).of_norm

/-- In any real Banach algebra `𝔸`, the Mittag-Leffler power series converges unconditionally to
`NormedSpace.mittagLeffler α β x` whenever `0 < α`. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (x : 𝔸) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • x ^ n) (mittagLeffler α β x) :=
  (summable_mittagLeffler_term hα β x).hasSum

/-- In any real Banach algebra `𝔸`, the one-parameter Mittag-Leffler power series converges
unconditionally to `NormedSpace.mittagLefflerOne α x` whenever `0 < α`. -/
theorem hasSum_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : 𝔸) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + 1))⁻¹ • x ^ n) (mittagLefflerOne α x) :=
  hasSum_mittagLeffler hα 1 x

/-- Any continuous `ℝ`-algebra homomorphism from a real Banach algebra `𝔸` into a Hausdorff
topological `ℝ`-algebra `𝔹` preserves `NormedSpace.mittagLeffler` for `0 < α`. -/
theorem map_mittagLeffler {𝔹 F : Type*} [Ring 𝔹] [TopologicalSpace 𝔹] [T2Space 𝔹] [Algebra ℝ 𝔹]
    [FunLike F 𝔸 𝔹] [AlgHomClass F ℝ 𝔸 𝔹] (f : F) (hf : Continuous f) {α : ℝ} (hα : 0 < α)
    (β : ℝ) (x : 𝔸) :
    f (mittagLeffler α β x) = mittagLeffler α β (f x) := by
  have hsum : HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • (f x) ^ n)
      (f (mittagLeffler α β x)) :=
    ((hasSum_mittagLeffler hα β x).map f hf).congr_fun fun n ↦ by
      simp only [Function.comp_apply, map_smul, map_pow]
  exact hsum.tsum_eq.symm

/-- Any continuous `ℝ`-algebra homomorphism from a real Banach algebra `𝔸` into a Hausdorff
topological `ℝ`-algebra `𝔹` preserves `NormedSpace.mittagLefflerOne` for `0 < α`. -/
theorem map_mittagLefflerOne {𝔹 F : Type*} [Ring 𝔹] [TopologicalSpace 𝔹] [T2Space 𝔹]
    [Algebra ℝ 𝔹] [FunLike F 𝔸 𝔹] [AlgHomClass F ℝ 𝔸 𝔹] (f : F) (hf : Continuous f) {α : ℝ}
    (hα : 0 < α) (x : 𝔸) :
    f (mittagLefflerOne α x) = mittagLefflerOne α (f x) :=
  map_mittagLeffler f hf hα 1 x

end Complete

/-- Scalar embedding compatibility for `NormedSpace.mittagLeffler` in any normed `ℝ`-algebra when
`0 < α`. -/
theorem mittagLeffler_algebraMap {α : ℝ} (hα : 0 < α) (β r : ℝ) :
    mittagLeffler α β (algebraMap ℝ 𝔸 r) = algebraMap ℝ 𝔸 (Real.mittagLeffler α β r) := by
  simpa [mittagLeffler_real] using
    (map_mittagLeffler (Algebra.ofId ℝ 𝔸) (continuous_algebraMap ℝ 𝔸) hα β r).symm

/-- Scalar embedding compatibility for `NormedSpace.mittagLefflerOne` in any normed `ℝ`-algebra
when `0 < α`. -/
theorem mittagLefflerOne_algebraMap {α : ℝ} (hα : 0 < α) (r : ℝ) :
    mittagLefflerOne α (algebraMap ℝ 𝔸 r) = algebraMap ℝ 𝔸 (Real.mittagLefflerOne α r) :=
  mittagLeffler_algebraMap hα 1 r

end NormedAlgebra

end NormedSpace

namespace Matrix

open PaperLib.Matrix (IsDiagonalizable isDiagonalizable_iff isDiagonalizable_sub_smul_one_iff)

/-! ### Norm-free real matrix Mittag-Leffler theory -/

section SquareReal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Elementary entrywise power bound `|(A ^ k) i j| ≤ (1 + ∑ p, ∑ q, |A p q|) ^ k` on
`Matrix m m ℝ`, independent of any matrix norm instance. -/
theorem mittagLeffler_entry_pow_le (A : Matrix m m ℝ) (k : ℕ) (i j : m) :
    |(A ^ k) i j| ≤ (1 + ∑ p : m, ∑ q : m, |A p q|) ^ k := by
  let C : ℝ := 1 + ∑ p : m, ∑ q : m, |A p q|
  change |(A ^ k) i j| ≤ C ^ k
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    have hcol : ∑ r : m, |A r j| ≤ C := by
      have hsum : ∑ r : m, |A r j| ≤ ∑ p : m, ∑ q : m, |A p q| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (A r q)) (Finset.mem_univ j)
      dsimp only [C]
      linarith
    rw [pow_succ, Matrix.mul_apply]
    calc
      |∑ r : m, (A ^ k) i r * A r j| ≤ ∑ r : m, |(A ^ k) i r * A r j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : m, |(A ^ k) i r| * |A r j| := by
        refine Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
      _ ≤ ∑ r : m, C ^ k * |A r j| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (ih i r) (abs_nonneg _)
      _ = C ^ k * ∑ r : m, |A r j| := (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ k * C := mul_le_mul_of_nonneg_left hcol (pow_nonneg hC_nonneg k)
      _ = C ^ (k + 1) := (pow_succ C k).symm

/-- For `0 < α`, the Mittag-Leffler matrix power series is unconditionally summable in
`Matrix m m ℝ` under the entrywise product topology. -/
theorem summable_mittagLeffler_term {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix m m ℝ) :
    Summable fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • A ^ n := by
  let C : ℝ := 1 + ∑ p : m, ∑ q : m, |A p q|
  have hC : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmaj : Summable fun n : ℕ ↦ C ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ :=
    Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ) hC
  have hentry : ∀ i j : m,
      Summable fun n : ℕ ↦ ((Real.Gamma (α * n + β))⁻¹ • A ^ n) i j := by
    intro i j
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj)
    have hG : ‖Real.Gamma (α * n + β)‖ = ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ := by
      rw [← Complex.norm_real, ← Complex.Gamma_ofReal]
      push_cast
      rfl
    calc
      ‖((Real.Gamma (α * n + β))⁻¹ • A ^ n) i j‖ =
          ‖Real.Gamma (α * n + β)‖⁻¹ * |(A ^ n) i j| := by
        simp [Real.norm_eq_abs]
      _ ≤ ‖Real.Gamma (α * n + β)‖⁻¹ * C ^ n :=
        mul_le_mul_of_nonneg_left (mittagLeffler_entry_pow_le A n i j) (by positivity)
      _ = C ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ := by
        rw [hG, div_eq_mul_inv, mul_comm]
  have hpi : Summable fun n : ℕ ↦ fun i j : m ↦ ((Real.Gamma (α * n + β))⁻¹ • A ^ n) i j :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hentry i j
  obtain ⟨S, hS⟩ := hpi
  exact (hS.map Matrix.ofAddEquiv
    (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))).summable

/-- For `0 < α`, the matrix power series $\sum_{n=0}^\infty \Gamma(\alpha n + \beta)^{-1} A^n$
converges unconditionally in `Matrix m m ℝ` to `NormedSpace.mittagLeffler α β A`. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix m m ℝ) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • A ^ n) (NormedSpace.mittagLeffler α β A) :=
  (summable_mittagLeffler_term hα β A).hasSum

/-- For `0 < α`, the one-parameter matrix Mittag-Leffler series converges unconditionally in
`Matrix m m ℝ` to `NormedSpace.mittagLefflerOne α A`. -/
theorem hasSum_mittagLefflerOne {α : ℝ} (hα : 0 < α) (A : Matrix m m ℝ) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + 1))⁻¹ • A ^ n) (NormedSpace.mittagLefflerOne α A) :=
  hasSum_mittagLeffler hα 1 A

/-- Unconditional compatibility of `NormedSpace.mittagLeffler` with `Matrix.diagonal` and the
product `ℝ`-algebra structure on `m → ℝ`. -/
theorem mittagLeffler_diagonal_pi (α β : ℝ) (v : m → ℝ) :
    NormedSpace.mittagLeffler α β (Matrix.diagonal v) =
      Matrix.diagonal (NormedSpace.mittagLeffler α β v) := by
  simp_rw [NormedSpace.mittagLeffler_def, Matrix.diagonal_pow, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_tsum]

/-- Evaluation of `NormedSpace.mittagLeffler` on scalar matrices `c • 1`. -/
@[simp]
theorem mittagLeffler_smul_one (α β c : ℝ) :
    NormedSpace.mittagLeffler α β (c • (1 : Matrix m m ℝ)) =
      Real.mittagLeffler α β c • (1 : Matrix m m ℝ) := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  · have h1 : (c • (1 : Matrix m m ℝ)) = Matrix.diagonal (fun _ : m ↦ c) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    have h2 : Real.mittagLeffler α β c • (1 : Matrix m m ℝ) =
        Matrix.diagonal (fun _ : m ↦ Real.mittagLeffler α β c) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [h1, h2, mittagLeffler_diagonal_pi]
    congr 1
    rw [← NormedSpace.mittagLeffler_real, NormedSpace.mittagLeffler_def,
      NormedSpace.mittagLeffler_def]
    let f : ℕ → ℝ := fun n ↦ (Real.Gamma (α * n + β))⁻¹ • c ^ n
    by_cases hf : Summable f
    · have hpi : HasSum (fun n : ℕ ↦ (fun _ : m ↦ f n)) (fun _ : m ↦ ∑' n : ℕ, f n) :=
        Pi.hasSum.mpr fun _ ↦ hf.hasSum
      exact hpi.tsum_eq
    · have hpi : ¬Summable (fun n : ℕ ↦ (fun _ : m ↦ f n)) := fun h ↦ hf (Pi.summable.mp h i₀)
      change (∑' n : ℕ, fun _ : m ↦ f n) = fun _ : m ↦ ∑' n : ℕ, f n
      rw [tsum_eq_zero_of_not_summable hpi, tsum_eq_zero_of_not_summable hf]
      rfl

/-- Evaluation of `NormedSpace.mittagLefflerOne` on scalar matrices `c • 1`. -/
@[simp]
theorem mittagLefflerOne_smul_one (α c : ℝ) :
    NormedSpace.mittagLefflerOne α (c • (1 : Matrix m m ℝ)) =
      Real.mittagLefflerOne α c • (1 : Matrix m m ℝ) := by
  rw [NormedSpace.mittagLefflerOne_def, Real.mittagLefflerOne_def, mittagLeffler_smul_one]

/-- For `0 < α`, `NormedSpace.mittagLeffler` acts coordinatewise on diagonal matrices
`Matrix.diagonal v`. -/
@[simp]
theorem mittagLeffler_diagonal {α : ℝ} (hα : 0 < α) (β : ℝ) (v : m → ℝ) :
    NormedSpace.mittagLeffler α β (Matrix.diagonal v) =
      Matrix.diagonal fun i ↦ Real.mittagLeffler α β (v i) := by
  rw [mittagLeffler_diagonal_pi]
  congr 1
  have hpi : HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • v ^ n)
      (fun i ↦ Real.mittagLeffler α β (v i)) := by
    rw [Pi.hasSum]
    intro i
    rw [← NormedSpace.mittagLeffler_real]
    simpa using NormedSpace.hasSum_mittagLeffler hα β (v i)
  rw [NormedSpace.mittagLeffler_def, hpi.tsum_eq]

/-- For `0 < α`, `NormedSpace.mittagLefflerOne` acts coordinatewise on diagonal matrices
`Matrix.diagonal v`. -/
@[simp]
theorem mittagLefflerOne_diagonal {α : ℝ} (hα : 0 < α) (v : m → ℝ) :
    NormedSpace.mittagLefflerOne α (Matrix.diagonal v) =
      Matrix.diagonal fun i ↦ Real.mittagLefflerOne α (v i) := by
  rw [NormedSpace.mittagLefflerOne_def, mittagLeffler_diagonal hα]
  rfl

/-- Matrix transposition commutes unconditionally with `NormedSpace.mittagLeffler`. -/
theorem mittagLeffler_transpose (α β : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLeffler α β Aᵀ = (NormedSpace.mittagLeffler α β A)ᵀ := by
  simp_rw [NormedSpace.mittagLeffler_def, Matrix.transpose_tsum, Matrix.transpose_smul,
    Matrix.transpose_pow]

/-- Matrix transposition commutes unconditionally with `NormedSpace.mittagLefflerOne`. -/
theorem mittagLefflerOne_transpose (α : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLefflerOne α Aᵀ = (NormedSpace.mittagLefflerOne α A)ᵀ :=
  mittagLeffler_transpose α 1 A

/-- If `A : Matrix m m ℝ` is symmetric, then `NormedSpace.mittagLeffler α β A` is symmetric. -/
theorem IsSymm.mittagLeffler {A : Matrix m m ℝ} (hA : A.IsSymm) (α β : ℝ) :
    (NormedSpace.mittagLeffler α β A).IsSymm :=
  (mittagLeffler_transpose α β A).symm.trans (congrArg (NormedSpace.mittagLeffler α β) hA)

/-- If `A : Matrix m m ℝ` is symmetric, then `NormedSpace.mittagLefflerOne α A` is symmetric. -/
theorem IsSymm.mittagLefflerOne {A : Matrix m m ℝ} (hA : A.IsSymm) (α : ℝ) :
    (NormedSpace.mittagLefflerOne α A).IsSymm :=
  hA.mittagLeffler α 1

/-- Similarity equivariance of `NormedSpace.mittagLeffler` on `Matrix m m ℝ` under conjugation by a
matrix unit `U : (Matrix m m ℝ)ˣ`, without any matrix norm instance. -/
theorem mittagLeffler_units_conj (U : (Matrix m m ℝ)ˣ) (α β : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLeffler α β ((U : Matrix m m ℝ) * A * (↑U⁻¹ : Matrix m m ℝ)) =
      (U : Matrix m m ℝ) * NormedSpace.mittagLeffler α β A * (↑U⁻¹ : Matrix m m ℝ) :=
  NormedSpace.mittagLeffler_units_conj U α β A

/-- Inverse-unit similarity equivariance of `NormedSpace.mittagLeffler` on `Matrix m m ℝ`. -/
theorem mittagLeffler_units_conj' (U : (Matrix m m ℝ)ˣ) (α β : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLeffler α β ((↑U⁻¹ : Matrix m m ℝ) * A * (U : Matrix m m ℝ)) =
      (↑U⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLeffler α β A * (U : Matrix m m ℝ) :=
  NormedSpace.mittagLeffler_units_conj' U α β A

/-- Similarity equivariance of `NormedSpace.mittagLefflerOne` on `Matrix m m ℝ` under conjugation
by a matrix unit `U : (Matrix m m ℝ)ˣ`. -/
theorem mittagLefflerOne_units_conj (U : (Matrix m m ℝ)ˣ) (α : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLefflerOne α ((U : Matrix m m ℝ) * A * (↑U⁻¹ : Matrix m m ℝ)) =
      (U : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α A * (↑U⁻¹ : Matrix m m ℝ) :=
  NormedSpace.mittagLefflerOne_units_conj U α A

/-- Inverse-unit similarity equivariance of `NormedSpace.mittagLefflerOne` on `Matrix m m ℝ`. -/
theorem mittagLefflerOne_units_conj' (U : (Matrix m m ℝ)ˣ) (α : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLefflerOne α ((↑U⁻¹ : Matrix m m ℝ) * A * (U : Matrix m m ℝ)) =
      (↑U⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α A * (U : Matrix m m ℝ) :=
  NormedSpace.mittagLefflerOne_units_conj' U α A

/-- Similarity equivariance of `NormedSpace.mittagLeffler` under conjugation by an invertible
matrix `U : Matrix m m ℝ` (`IsUnit U`) using nonsingular matrix inversion `U⁻¹`. -/
theorem mittagLeffler_conj {U : Matrix m m ℝ} (hU : IsUnit U) (α β : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLeffler α β (U * A * U⁻¹) =
      U * NormedSpace.mittagLeffler α β A * U⁻¹ := by
  obtain ⟨u, rfl⟩ := hU
  simpa only [Matrix.coe_units_inv] using mittagLeffler_units_conj u α β A

/-- Inverse similarity equivariance of `NormedSpace.mittagLeffler` under conjugation by an
invertible matrix `U : Matrix m m ℝ` (`IsUnit U`). -/
theorem mittagLeffler_conj' {U : Matrix m m ℝ} (hU : IsUnit U) (α β : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLeffler α β (U⁻¹ * A * U) =
      U⁻¹ * NormedSpace.mittagLeffler α β A * U := by
  obtain ⟨u, rfl⟩ := hU
  simpa only [Matrix.coe_units_inv] using mittagLeffler_units_conj' u α β A

/-- Similarity equivariance of `NormedSpace.mittagLefflerOne` under conjugation by an invertible
matrix `U : Matrix m m ℝ` (`IsUnit U`). -/
theorem mittagLefflerOne_conj {U : Matrix m m ℝ} (hU : IsUnit U) (α : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLefflerOne α (U * A * U⁻¹) =
      U * NormedSpace.mittagLefflerOne α A * U⁻¹ :=
  mittagLeffler_conj hU α 1 A

/-- Inverse similarity equivariance of `NormedSpace.mittagLefflerOne` under conjugation by an
invertible matrix `U : Matrix m m ℝ` (`IsUnit U`). -/
theorem mittagLefflerOne_conj' {U : Matrix m m ℝ} (hU : IsUnit U) (α : ℝ) (A : Matrix m m ℝ) :
    NormedSpace.mittagLefflerOne α (U⁻¹ * A * U) =
      U⁻¹ * NormedSpace.mittagLefflerOne α A * U :=
  mittagLeffler_conj' hU α 1 A

/-- Spectral diagonalization formula for `NormedSpace.mittagLeffler α β (c • A)` when
`P⁻¹ * A * P = Matrix.diagonal d` and `0 < α`. -/
theorem mittagLeffler_smul_of_conj_eq_diagonal {P : (Matrix m m ℝ)ˣ} {A : Matrix m m ℝ}
    {d : m → ℝ} (hP : (↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d)
    {α : ℝ} (hα : 0 < α) (β c : ℝ) :
    (↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLeffler α β (c • A) * (P : Matrix m m ℝ) =
      Matrix.diagonal fun i ↦ Real.mittagLeffler α β (d i * c) := by
  have hconj : (↑P⁻¹ : Matrix m m ℝ) * (c • A) * (P : Matrix m m ℝ) =
      Matrix.diagonal fun i ↦ d i * c := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hP, ← Matrix.diagonal_smul]
    congr 1
    funext i
    exact mul_comm c (d i)
  rw [← mittagLeffler_units_conj' P α β (c • A), hconj, mittagLeffler_diagonal hα]

/-- Explicit similarity representation `E_{α,β}(c • A) = P * diagonal(E_{α,β}(d_i * c)) * P⁻¹`
when `P⁻¹ * A * P = Matrix.diagonal d` and `0 < α`. -/
theorem mittagLeffler_smul_eq_conj_diagonal {P : (Matrix m m ℝ)ˣ} {A : Matrix m m ℝ}
    {d : m → ℝ} (hP : (↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d)
    {α : ℝ} (hα : 0 < α) (β c : ℝ) :
    NormedSpace.mittagLeffler α β (c • A) =
      (P : Matrix m m ℝ) * (Matrix.diagonal fun i ↦ Real.mittagLeffler α β (d i * c)) *
        (↑P⁻¹ : Matrix m m ℝ) := by
  rw [← mittagLeffler_smul_of_conj_eq_diagonal hP hα β c]
  simp [Matrix.mul_assoc]

/-- Spectral diagonalization formula for `NormedSpace.mittagLefflerOne α (c • A)` when
`P⁻¹ * A * P = Matrix.diagonal d` and `0 < α`. -/
theorem mittagLefflerOne_smul_of_conj_eq_diagonal {P : (Matrix m m ℝ)ˣ} {A : Matrix m m ℝ}
    {d : m → ℝ} (hP : (↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d)
    {α : ℝ} (hα : 0 < α) (c : ℝ) :
    (↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α (c • A) * (P : Matrix m m ℝ) =
      Matrix.diagonal fun i ↦ Real.mittagLefflerOne α (d i * c) :=
  mittagLeffler_smul_of_conj_eq_diagonal hP hα 1 c

/-- Explicit similarity representation `E_α(c • A) = P * diagonal(E_α(d_i * c)) * P⁻¹` when
`P⁻¹ * A * P = Matrix.diagonal d` and `0 < α`. -/
theorem mittagLefflerOne_smul_eq_conj_diagonal {P : (Matrix m m ℝ)ˣ} {A : Matrix m m ℝ}
    {d : m → ℝ} (hP : (↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d)
    {α : ℝ} (hα : 0 < α) (c : ℝ) :
    NormedSpace.mittagLefflerOne α (c • A) =
      (P : Matrix m m ℝ) * (Matrix.diagonal fun i ↦ Real.mittagLefflerOne α (d i * c)) *
        (↑P⁻¹ : Matrix m m ℝ) :=
  mittagLeffler_smul_eq_conj_diagonal hP hα 1 c

/-- If `A : Matrix m m ℝ` is similarity diagonalizable and `0 < α`, then
`NormedSpace.mittagLeffler α β A` is similarity diagonalizable. -/
theorem IsDiagonalizable.mittagLeffler {A : Matrix m m ℝ} (hA : IsDiagonalizable A) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    IsDiagonalizable (NormedSpace.mittagLeffler α β A) := by
  rw [isDiagonalizable_iff] at hA ⊢
  obtain ⟨P, d, hP⟩ := hA
  refine ⟨P, fun i ↦ Real.mittagLeffler α β (d i), ?_⟩
  simpa using mittagLeffler_smul_of_conj_eq_diagonal hP hα β 1

/-- If `A : Matrix m m ℝ` is similarity diagonalizable and `0 < α`, then
`NormedSpace.mittagLefflerOne α A` is similarity diagonalizable. -/
theorem IsDiagonalizable.mittagLefflerOne {A : Matrix m m ℝ} (hA : IsDiagonalizable A) {α : ℝ}
    (hα : 0 < α) :
    IsDiagonalizable (NormedSpace.mittagLefflerOne α A) :=
  IsDiagonalizable.mittagLeffler hA hα 1

end SquareReal

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

private lemma jordanTwo_real_sq_eq_zero :
    (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) ^ 2 = 0 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma jordanTwo_real_pow_add_two (k : ℕ) :
    (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) ^ (k + 2) = 0 := by
  rw [pow_add, jordanTwo_real_sq_eq_zero, mul_zero]

/-- Closed-form evaluation of `NormedSpace.mittagLefflerOne α` on the `2 × 2` nilpotent real
Jordan block `Matrix.of ![![0, 1], ![0, 0]]` for every `α : ℝ`. -/
theorem mittagLefflerOne_jordanTwo_real (α : ℝ) :
    NormedSpace.mittagLefflerOne α (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) =
      Matrix.of ![![1, (Real.Gamma (α + 1))⁻¹], ![0, 1]] := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  change NormedSpace.mittagLefflerOne α J = _
  rw [NormedSpace.mittagLefflerOne_def, NormedSpace.mittagLeffler_def,
    tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, inv_one, pow_zero, one_smul,
      Nat.cast_one, mul_one, pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  · intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [show J ^ (k + 2) = 0 from jordanTwo_real_pow_add_two k, smul_zero]

/-- Whenever `Real.Gamma (α + 1) ≠ 0` (in particular for every `α > 0`), the matrix Mittag-Leffler
image of the `2 × 2` nilpotent Jordan block is not similarity diagonalizable over `ℝ`. -/
theorem not_isDiagonalizable_mittagLefflerOne_jordanTwo_real {α : ℝ}
    (hG : Real.Gamma (α + 1) ≠ 0) :
    ¬IsDiagonalizable (NormedSpace.mittagLefflerOne α (Matrix.of ![![(0 : ℝ), 1], ![0, 0]])) := by
  rw [mittagLefflerOne_jordanTwo_real]
  intro hdiag
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hsub : Matrix.of ![![1, (Real.Gamma (α + 1))⁻¹], ![0, 1]] -
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (Real.Gamma (α + 1))⁻¹ • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  have hnil_diag : IsDiagonalizable ((Real.Gamma (α + 1))⁻¹ • J) := by
    rw [← hsub]
    exact (isDiagonalizable_sub_smul_one_iff _ 1).mpr hdiag
  have hsq : ((Real.Gamma (α + 1))⁻¹ • J) ^ 2 = 0 := by
    rw [smul_pow, jordanTwo_real_sq_eq_zero, smul_zero]
  have hzero := hnil_diag.eq_zero_of_isNilpotent ⟨2, hsq⟩
  have h01 : ((Real.Gamma (α + 1))⁻¹ • J) 0 1 = 0 := by rw [hzero]; rfl
  simp only [J, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, inv_eq_zero] at h01
  exact hG h01

/-- Failure of exponential-type multiplicativity `E_2(A + B) = E_2(A) * E_2(B)` on commuting
`2 × 2` real scalar matrices `A = -(π / 2) ^ 2 • 1` and `B = (π / 2) ^ 2 • 1`. -/
theorem mittagLefflerOne_two_add_ne_mul_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      -((Real.pi / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      ((Real.pi / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Commute A B ∧
      NormedSpace.mittagLefflerOne 2 (A + B) ≠
        NormedSpace.mittagLefflerOne 2 A * NormedSpace.mittagLefflerOne 2 B := by
  dsimp only
  set c : ℝ := (Real.pi / 2) ^ 2
  refine ⟨((Commute.one_right _).smul_left (-c)).smul_right c, ?_⟩
  have hadd : (-c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  have hEA : Real.mittagLefflerOne 2 (-c) = 0 := by
    rw [Real.mittagLefflerOne_def]
    simpa [c] using Real.mittagLeffler_two_one_neg_sq (Real.pi / 2)
  rw [hadd, NormedSpace.mittagLefflerOne_zero, mittagLefflerOne_smul_one, hEA, zero_smul, zero_mul]
  intro h10
  have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rw [h10]; rfl
  norm_num at h00

end Witnesses

end Matrix
