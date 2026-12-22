/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.NumericalAnalysis.Collocation.IndefiniteIntegration

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Gauss–Legendre Indefinite Integration Spectral Theory and Rank-Five Sharpness

Establishes the all-order Gauss–Legendre skew-decomposition identity, closed right half-plane
spectral localization (`0 ≤ z.re`), all-order nonsingularity of both forward and backward
Gauss–Legendre indefinite integration matrices, unconditional strict spectral positivity in ranks
`1`, `2`, and `3`, and an explicit rank-five equidistant-node sharpness counterexample showing that
Stenger's spectral positivity fails without the orthogonal polynomial node distribution.

## Main declarations

* **Gauss–Legendre spectral theory**:
  `Collocation.gaussLegendreWeight_mul_indefIntMatrixPos_add`,
  `Collocation.re_nonneg_mem_spectrum_legendre_indefIntMatrixPos`,
  `Collocation.isUnit_legendre_indefIntMatrixPos`, `Collocation.isUnit_legendre_indefIntMatrixNeg`,
  `Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_one`,
  `Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_two`,
  `Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_three`,
  `Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixNeg_three`.
* **Sharpness counterexample**:
  `Collocation.exists_nodes_not_hasPositiveRealSpectrum`.

## References

* Frank Stenger, *Indefinite Integration Operators Identities and their Approximations*,
  arXiv:1809.05607 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Matrix Polynomial
open scoped BigOperators ComplexConjugate

namespace Collocation

section LegendreTheory

private noncomputable def polyAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)

private lemma polyAntideriv_derivative (p : ℝ[X]) :
    (polyAntideriv p).derivative = p := by
  rw [polyAntideriv, Polynomial.derivative_sum]
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
      (C (p.coeff i / (i + 1 : ℝ)) * X ^ (i + 1)).derivative =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hcoeff : p.coeff i / (↑i + 1) * (↑i + 1) = p.coeff i := div_mul_cancel₀ _ hi
    rw [hcoeff]
  rw [hsum]
  simpa [Polynomial.C_mul_X_pow_eq_monomial] using
    (Polynomial.as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)).symm

private lemma polyAntideriv_natDegree_le (p : ℝ[X]) :
    (polyAntideriv p).natDegree ≤ p.natDegree + 1 := by
  rw [polyAntideriv]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  simpa using Nat.succ_le_succ hle

private noncomputable def legendreAntideriv (n : ℕ) (k : Fin n) : ℝ[X] :=
  let F := polyAntideriv (Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k)
  F - C (F.eval (-1))

private lemma legendreAntideriv_derivative (n : ℕ) (k : Fin n) :
    (legendreAntideriv n k).derivative =
      Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k := by
  simp [legendreAntideriv, polyAntideriv_derivative]

private lemma legendreAntideriv_eval_m1 (n : ℕ) (k : Fin n) :
    (legendreAntideriv n k).eval (-1) = 0 := by
  simp [legendreAntideriv]

private lemma legendreAntideriv_eval_eq (n : ℕ) (k : Fin n) (x : ℝ) :
    (legendreAntideriv n k).eval x =
      ∫ t in (-1 : ℝ)..x,
        (Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k).eval t := by
  let L := Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k
  let F := legendreAntideriv n k
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) x, HasDerivAt (fun s ↦ F.eval s) (L.eval t) t := by
    intro t _
    have h := F.hasDerivAt t
    rwa [legendreAntideriv_derivative] at h
  have hint : IntervalIntegrable (fun t ↦ L.eval t) volume (-1) x :=
    L.continuous.intervalIntegrable (-1) x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [legendreAntideriv_eval_m1, sub_zero] at hftc
  exact hftc.symm

private lemma legendreAntideriv_natDegree_le (n : ℕ) (k : Fin n) :
    (legendreAntideriv n k).natDegree ≤ n := by
  let L := Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k
  have hinj : Set.InjOn (Polynomial.jacobiZero 0 0 n) (Finset.univ : Finset (Fin n)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) n).injective.injOn
  have hLdeg : L.natDegree = n - 1 := by
    simpa [L] using Lagrange.natDegree_basis hinj (Finset.mem_univ k)
  have hn : 1 ≤ n := Fin.pos k
  have hprim : (polyAntideriv L).natDegree ≤ n :=
    (polyAntideriv_natDegree_le L).trans (by rw [hLdeg]; omega)
  have hdeg : (legendreAntideriv n k).natDegree ≤ (polyAntideriv L).natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl ?_)
    simp
  exact hdeg.trans hprim

/-- **Gauss–Legendre skew-decomposition identity**: for all `n : ℕ` and `j, k : Fin n`,
`W_j * A⁺_{j, k} + W_k * A⁺_{k, j} = W_j * W_k`, where `W` are the Gauss–Legendre weights and
`A⁺ = indefIntMatrixPos (-1) (jacobiZero 0 0 n) (fun _ ↦ 1)`. -/
theorem gaussLegendreWeight_mul_indefIntMatrixPos_add (n : ℕ) (j k : Fin n) :
    Polynomial.gaussJacobiWeight 0 0 n j *
        indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1) j k +
      Polynomial.gaussJacobiWeight 0 0 n k *
        indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1) k j =
      Polynomial.gaussJacobiWeight 0 0 n j * Polynomial.gaussJacobiWeight 0 0 n k := by
  let x := Polynomial.jacobiZero 0 0 n
  let W := Polynomial.gaussJacobiWeight 0 0 n
  let Fj := legendreAntideriv n j
  let Fk := legendreAntideriv n k
  let lj := Lagrange.basis Finset.univ x j
  let lk := Lagrange.basis Finset.univ x k
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin n)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) n).injective.injOn
  have hprod_deriv : (Fj * Fk).derivative = lj * Fk + Fj * lk := by
    rw [Polynomial.derivative_mul, legendreAntideriv_derivative, legendreAntideriv_derivative]
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ (Fj * Fk).eval s) ((lj * Fk + Fj * lk).eval t) t := by
    intro t _
    have h := (Fj * Fk).hasDerivAt t
    rwa [hprod_deriv] at h
  have hint : IntervalIntegrable (fun t ↦ (lj * Fk + Fj * lk).eval t) volume (-1) 1 :=
    (lj * Fk + Fj * lk).continuous.intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hFj_m1 : Fj.eval (-1) = 0 := legendreAntideriv_eval_m1 n j
  have hFk_m1 : Fk.eval (-1) = 0 := legendreAntideriv_eval_m1 n k
  have hFj_1 : Fj.eval 1 = W j := by
    rw [legendreAntideriv_eval_eq]
    simp [W, Polynomial.gaussJacobiWeight_def, Polynomial.jacobiWeight_def]
  have hFk_1 : Fk.eval 1 = W k := by
    rw [legendreAntideriv_eval_eq]
    simp [W, Polynomial.gaussJacobiWeight_def, Polynomial.jacobiWeight_def]
  have hLHS : (Fj * Fk).eval 1 - (Fj * Fk).eval (-1) = W j * W k := by
    simp [Polynomial.eval_mul, hFj_1, hFk_1, hFj_m1, hFk_m1]
  have hdeg_lj : lj.natDegree ≤ n - 1 := by
    simpa [lj] using (Lagrange.natDegree_basis hinj (Finset.mem_univ j)).le
  have hdeg_lk : lk.natDegree ≤ n - 1 := by
    simpa [lk] using (Lagrange.natDegree_basis hinj (Finset.mem_univ k)).le
  have hdeg_Fj : Fj.natDegree ≤ n := legendreAntideriv_natDegree_le n j
  have hdeg_Fk : Fk.natDegree ≤ n := legendreAntideriv_natDegree_le n k
  have hn : 1 ≤ n := Fin.pos j
  have hdeg1 : (lj * Fk).natDegree < 2 * n := by
    refine (Polynomial.natDegree_mul_le).trans_lt ?_
    omega
  have hdeg2 : (Fj * lk).natDegree < 2 * n := by
    refine (Polynomial.natDegree_mul_le).trans_lt ?_
    omega
  have hdeg : (lj * Fk + Fj * lk).natDegree < 2 * n :=
    (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hdeg1 hdeg2)
  have hquad := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num) hdeg
  have hw1 : (fun t : ℝ ↦ Polynomial.jacobiWeight 0 0 t * (lj * Fk + Fj * lk).eval t) =
      fun t ↦ (lj * Fk + Fj * lk).eval t := by
    ext t
    simp [Polynomial.jacobiWeight_def]
  rw [hw1, hftc, hLHS] at hquad
  have hsum : ∑ r : Fin n, W r * (lj * Fk + Fj * lk).eval (x r) =
      W j * indefIntMatrixPos (-1) x (fun _ ↦ 1) j k +
        W k * indefIntMatrixPos (-1) x (fun _ ↦ 1) k j := by
    have hsplit : ∀ r : Fin n,
        W r * (lj * Fk + Fj * lk).eval (x r) =
          W r * lj.eval (x r) * Fk.eval (x r) + W r * lk.eval (x r) * Fj.eval (x r) := by
      intro r
      simp [Polynomial.eval_add, Polynomial.eval_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, W r * lj.eval (x r) * Fk.eval (x r) =
        W j * indefIntMatrixPos (-1) x (fun _ ↦ 1) j k := by
      rw [Finset.sum_eq_single j]
      · simp [lj, Lagrange.eval_basis_self hinj (Finset.mem_univ j), Fk, legendreAntideriv_eval_eq,
          indefIntMatrixPos_apply, x]
      · intro r _ hrj
        simp [lj, Lagrange.eval_basis_of_ne hrj.symm (Finset.mem_univ r)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ r : Fin n, W r * lk.eval (x r) * Fj.eval (x r) =
        W k * indefIntMatrixPos (-1) x (fun _ ↦ 1) k j := by
      rw [Finset.sum_eq_single k]
      · simp [lk, Lagrange.eval_basis_self hinj (Finset.mem_univ k), Fj, legendreAntideriv_eval_eq,
          indefIntMatrixPos_apply, x]
      · intro r _ hrk
        simp [lk, Lagrange.eval_basis_of_ne hrk.symm (Finset.mem_univ r)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
  rw [hsum] at hquad
  exact hquad.symm

/-- **Closed right half-plane localization for Legendre indefinite integration matrices (all `n`)**:
every `z ∈ spectrum ℂ ((indefIntMatrixPos (-1) (jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)`
satisfies `0 ≤ z.re`; moreover, if `A⁺ *ᵥ v = z • v` with `v ≠ 0` and `z.re = 0`, then
`∑ k : Fin n, (gaussJacobiWeight 0 0 n k : ℂ) * v k = 0`. -/
theorem re_nonneg_mem_spectrum_legendre_indefIntMatrixPos (n : ℕ) :
    (∀ z ∈ spectrum ℂ ((indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n)
        (fun _ ↦ 1)).map Complex.ofReal), 0 ≤ z.re) ∧
    (∀ (z : ℂ) (v : Fin n → ℂ),
      (indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n)
        (fun _ ↦ 1)).map Complex.ofReal *ᵥ v = z • v →
      z.re = 0 → ∑ k : Fin n, (Polynomial.gaussJacobiWeight 0 0 n k : ℂ) * v k = 0) := by
  let A := indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)
  let W := Polynomial.gaussJacobiWeight 0 0 n
  have hkey : ∀ (z : ℂ) (v : Fin n → ℂ),
      A.map Complex.ofReal *ᵥ v = z • v →
      2 * z.re * ∑ j : Fin n, W j * ‖v j‖ ^ 2 =
        ‖∑ k : Fin n, (W k : ℂ) * v k‖ ^ 2 := by
    intro z v hzv
    let S : ℂ := ∑ j : Fin n, (W j : ℂ) * conj (v j) * (A.map Complex.ofReal *ᵥ v) j
    have hS1 : S = z * ((∑ j : Fin n, W j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [S]
      rw [hzv]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvnorm : conj (v j) * v j = (‖v j‖ ^ 2 : ℝ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        (W j : ℂ) * conj (v j) * (z * v j) = z * ((W j : ℂ) * (conj (v j) * v j)) := by ring
        _ = z * ((W j : ℂ) * (‖v j‖ ^ 2 : ℝ)) := by rw [hvnorm]
    have hre1 : 2 * S.re = 2 * z.re * ∑ j : Fin n, W j * ‖v j‖ ^ 2 := by
      rw [hS1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hS_add : S + conj S = ∑ j : Fin n, ∑ k : Fin n,
        (W j : ℂ) * (W k : ℂ) * conj (v j) * v k := by
      have hS_expand : S = ∑ j : Fin n, ∑ k : Fin n,
          conj (v j) * v k * ((W j * A j k : ℝ) : ℂ) := by
        dsimp [S]
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.map_apply, Complex.ofReal_mul]
        ring
      have hconj_expand : conj S = ∑ j : Fin n, ∑ k : Fin n,
          conj (v j) * v k * ((W k * A k j : ℝ) : ℂ) := by
        rw [hS_expand, map_sum]
        simp_rw [map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
        ring
      have hsum_add : S + conj S =
          (∑ j : Fin n, ∑ k : Fin n, conj (v j) * v k * ((W j * A j k : ℝ) : ℂ)) +
          ∑ j : Fin n, ∑ k : Fin n, conj (v j) * v k * ((W k * A k j : ℝ) : ℂ) :=
        congrArg₂ (· + ·) hS_expand hconj_expand
      rw [hsum_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hskew : W j * A j k + W k * A k j = W j * W k :=
        gaussLegendreWeight_mul_indefIntMatrixPos_add n j k
      have hskewC : ((W j * A j k : ℝ) : ℂ) + ((W k * A k j : ℝ) : ℂ) =
          (W j : ℂ) * (W k : ℂ) := by
        exact_mod_cast hskew
      rw [← mul_add, hskewC]
      ring
    have hnormSq : ∑ j : Fin n, ∑ k : Fin n, (W j : ℂ) * (W k : ℂ) * conj (v j) * v k =
        (‖∑ k : Fin n, (W k : ℂ) * v k‖ ^ 2 : ℝ) := by
      have hsum_conj : conj (∑ j : Fin n, (W j : ℂ) * v j) =
          ∑ j : Fin n, (W j : ℂ) * conj (v j) := by
        simp [map_sum, map_mul]
      have hmul : conj (∑ j : Fin n, (W j : ℂ) * v j) * (∑ k : Fin n, (W k : ℂ) * v k) =
          (‖∑ k : Fin n, (W k : ℂ) * v k‖ ^ 2 : ℝ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hmul, hsum_conj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hre2 : 2 * S.re = ‖∑ k : Fin n, (W k : ℂ) * v k‖ ^ 2 := by
      have hadd := congrArg Complex.re hS_add
      rw [Complex.add_re, Complex.conj_re, hnormSq, Complex.ofReal_re] at hadd
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
    obtain ⟨v, hv, hzv⟩ := hz
    have hE := hkey z v hzv
    have hW_pos : 0 < ∑ j : Fin n, W j * ‖v j‖ ^ 2 := by
      have hv_ne : ∃ j : Fin n, v j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hv (funext h0)
      obtain ⟨j₀, hj₀⟩ := hv_ne
      have hj₀_pos : 0 < W j₀ * ‖v j₀‖ ^ 2 :=
        mul_pos (Polynomial.gaussJacobiWeight_pos (by norm_num) (by norm_num) n j₀)
          (pow_pos (norm_pos_iff.mpr hj₀) 2)
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg
        (Polynomial.gaussJacobiWeight_pos (by norm_num) (by norm_num) n j).le (sq_nonneg _))
        ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
    have hnn : 0 ≤ 2 * z.re * ∑ j : Fin n, W j * ‖v j‖ ^ 2 := by
      rw [hE]; positivity
    nlinarith
  · intro z v hzv hz0
    have hE := hkey z v hzv
    rw [hz0, mul_zero, zero_mul] at hE
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hE.symm)

private lemma eval_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (Complex.ofReal r) = Complex.ofReal (p.eval r) := by
  change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) r) = (algebraMap ℝ ℂ) (p.eval r)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- **All-order nonsingularity of Gauss–Legendre forward indefinite integration matrices**:
`indefIntMatrixPos (-1) (jacobiZero 0 0 n) (fun _ ↦ 1)` is invertible over both `ℂ` and `ℝ`
for every `n : ℕ`. -/
theorem isUnit_legendre_indefIntMatrixPos (n : ℕ) :
    IsUnit ((indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n)
      (fun _ ↦ 1)).map Complex.ofReal) ∧
    IsUnit (indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) := by
  let A := indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)
  have h0_not : (0 : ℂ) ∉ spectrum ℂ (A.map Complex.ofReal) := by
    intro h0
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at h0
    obtain ⟨v, hv_ne, hAv⟩ := h0
    have hsum_zero : ∑ k : Fin n, (Polynomial.gaussJacobiWeight 0 0 n k : ℂ) * v k = 0 :=
      (re_nonneg_mem_spectrum_legendre_indefIntMatrixPos n).2 0 v hAv rfl
    let Q : ℂ[X] := ∑ k : Fin n, Polynomial.C (v k) *
      (legendreAntideriv n k).map (algebraMap ℝ ℂ)
    have hQ_deg : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
      refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
      exact (Polynomial.natDegree_map_le).trans (legendreAntideriv_natDegree_le n k)
    have hQ_m1 : Q.eval (-1 : ℂ) = 0 := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hm1 : ((legendreAntideriv n k).map (algebraMap ℝ ℂ)).eval (-1 : ℂ) = 0 := by
        rw [show (-1 : ℂ) = Complex.ofReal (-1 : ℝ) by simp, eval_map_ofReal,
          legendreAntideriv_eval_m1, Complex.ofReal_zero]
      rw [hm1, mul_zero]
    have hQ_1 : Q.eval (1 : ℂ) = 0 := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      have hev1 : ∀ k : Fin n,
          ((legendreAntideriv n k).map (algebraMap ℝ ℂ)).eval 1 =
            (Polynomial.gaussJacobiWeight 0 0 n k : ℂ) := by
        intro k
        have h1 : (legendreAntideriv n k).eval 1 = Polynomial.gaussJacobiWeight 0 0 n k := by
          rw [legendreAntideriv_eval_eq]
          simp [Polynomial.gaussJacobiWeight_def, Polynomial.jacobiWeight_def]
        rw [show (1 : ℂ) = Complex.ofReal (1 : ℝ) by simp, eval_map_ofReal, h1]
      simp_rw [hev1, mul_comm (v _)]
      exact hsum_zero
    have hQ_nodes : ∀ j : Fin n, Q.eval ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) = 0 := by
      intro j
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      have hevj : ∀ k : Fin n,
          ((legendreAntideriv n k).map (algebraMap ℝ ℂ)).eval
              ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) =
            ((A j k : ℝ) : ℂ) := by
        intro k
        have hj : (legendreAntideriv n k).eval (Polynomial.jacobiZero 0 0 n j) = A j k := by
          rw [legendreAntideriv_eval_eq]
          simp [A, indefIntMatrixPos_apply]
        rw [show ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) =
          Complex.ofReal (Polynomial.jacobiZero 0 0 n j) from rfl, eval_map_ofReal, hj]
      simp_rw [hevj]
      have hj0 := congrFun hAv j
      simpa [A, Matrix.mulVec, dotProduct, mul_comm (v _)] using hj0
    let rootsSet : Finset ℂ :=
      {-1, 1} ∪ Finset.univ.image (fun j : Fin n ↦ ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ))
    have hmem_Ioo : ∀ j : Fin n, Polynomial.jacobiZero 0 0 n j ∈ Set.Ioo (-1 : ℝ) 1 :=
      fun j ↦ Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) n j
    have hcard_img : (Finset.univ.image
        (fun j : Fin n ↦ ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ))).card = n := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin n
      · intro i j hij
        exact (Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (-1 : ℝ) < 0) n).injective (Complex.ofReal_injective hij)
    have hdisj : Disjoint ({-1, 1} : Finset ℂ)
        (Finset.univ.image (fun j : Fin n ↦ ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨j, _, rfl⟩
      have hj := hmem_Ioo j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h
      · have h' : (Polynomial.jacobiZero 0 0 n j : ℂ) = ((-1 : ℝ) : ℂ) := by
          simpa using h
        have : Polynomial.jacobiZero 0 0 n j = -1 := Complex.ofReal_injective h'
        linarith [hj.1]
      · have h' : (Polynomial.jacobiZero 0 0 n j : ℂ) = ((1 : ℝ) : ℂ) := by
          simpa using h
        have : Polynomial.jacobiZero 0 0 n j = 1 := Complex.ofReal_injective h'
        linarith [hj.2]
    have hcard_roots : rootsSet.card = n + 2 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (by norm_num : (-1 : ℂ) ≠ 1),
        hcard_img]
      ring
    have hQ0 : Q = 0 := by
      by_contra hne
      have hcard_le : rootsSet.card ≤ Q.roots.card := by
        have hsub : rootsSet ⊆ Q.roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          simp only [rootsSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hz
          rcases hz with (rfl | rfl) | ⟨j, rfl⟩
          · exact hQ_m1
          · exact hQ_1
          · exact hQ_nodes j
        exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots)
      have hdeg_le := Polynomial.card_roots' Q
      omega
    have hQ'_zero : Q.derivative = 0 := by rw [hQ0, Polynomial.derivative_zero]
    have hQ'_eval : ∀ j : Fin n, v j = 0 := by
      intro j
      have hinj : Set.InjOn (Polynomial.jacobiZero 0 0 n) (Finset.univ : Finset (Fin n)) :=
        (Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (-1 : ℝ) < 0) n).injective.injOn
      have hd : Q.derivative = ∑ k : Fin n, Polynomial.C (v k) *
          (Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k).map
            (algebraMap ℝ ℂ) := by
        simp only [Q, Polynomial.derivative_sum, Polynomial.derivative_C_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.derivative_map, legendreAntideriv_derivative]
      have hev := congrArg (Polynomial.eval ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ)) hd
      rw [hQ'_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum, Finset.sum_eq_single j] at hev
      · simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
        have hself : ((Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) j).map
            (algebraMap ℝ ℂ)).eval ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) = 1 := by
          rw [show ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) =
            Complex.ofReal (Polynomial.jacobiZero 0 0 n j) from rfl, eval_map_ofReal,
            Lagrange.eval_basis_self hinj (Finset.mem_univ j), Complex.ofReal_one]
        rw [hself, mul_one] at hev
        exact hev.symm
      · intro k _ hkj
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        have hne_k : ((Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 n) k).map
            (algebraMap ℝ ℂ)).eval ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) = 0 := by
          rw [show ((Polynomial.jacobiZero 0 0 n j : ℝ) : ℂ) =
            Complex.ofReal (Polynomial.jacobiZero 0 0 n j) from rfl, eval_map_ofReal,
            Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), Complex.ofReal_zero]
        rw [hne_k, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hv_ne (funext hQ'_eval)
  have hunitC : IsUnit (A.map Complex.ofReal) :=
    (spectrum.zero_notMem_iff (R := ℂ) (a := A.map Complex.ofReal)).mp h0_not
  have hdetC : (A.map Complex.ofReal).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitC |>.ne_zero
  have hdetR : A.det ≠ 0 := by
    intro h0
    apply hdetC
    have hmap : (A.map Complex.ofReal).det = Complex.ofReal A.det := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ) A).symm
    rw [hmap, h0, Complex.ofReal_zero]
  exact ⟨hunitC, (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdetR)⟩

/-- **All-order nonsingularity of Gauss–Legendre backward indefinite integration matrices**. -/
theorem isUnit_legendre_indefIntMatrixNeg (n : ℕ) :
    IsUnit ((indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n)
      (fun _ ↦ 1)).map Complex.ofReal) ∧
    IsUnit (indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) := by
  have hx : ∀ k : Fin n,
      Polynomial.jacobiZero 0 0 n (Fin.rev k) = (-1 : ℝ) + 1 - Polynomial.jacobiZero 0 0 n k := by
    intro k
    have h := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) n (Fin.rev k)
    simpa [Fin.rev_rev] using h
  have hw : ∀ j : Fin n, Set.EqOn (fun t ↦ (fun _ : ℝ ↦ (1 : ℝ)) (-1 + 1 - t))
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (Polynomial.jacobiZero 0 0 n j) 1) :=
    fun _ _ _ ↦ rfl
  have hconj := revPermMatrix_mul_indefIntMatrixPos_mul_revPermMatrix
    (w := fun _ : ℝ ↦ (1 : ℝ)) hx hw
  have hPunit : IsUnit (revPermMatrix n) :=
    ⟨⟨revPermMatrix n, revPermMatrix n, revPermMatrix_mul_revPermMatrix n,
      revPermMatrix_mul_revPermMatrix n⟩, rfl⟩
  have hpos := (isUnit_legendre_indefIntMatrixPos n).2
  have hnegR : IsUnit (indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) := by
    rw [← hconj]
    exact (hPunit.mul hpos).mul hPunit
  have hnegC : IsUnit ((indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n)
      (fun _ ↦ 1)).map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmap : ((indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map
        Complex.ofReal).det = Complex.ofReal
          (indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).det := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ)
        (indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1))).symm
    rw [hmap, isUnit_iff_ne_zero, ne_eq, Complex.ofReal_eq_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hnegR).ne_zero
  exact ⟨hnegC, hnegR⟩

private lemma intervalIntegrable_const_one (a b : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo a b) volume :=
  continuous_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma ae_pos_const_one (a b : ℝ) :
    ∀ᵐ _ ∂(volume.restrict (Set.Ioo a b)), (0 : ℝ) < 1 :=
  Filter.Eventually.of_forall fun _ ↦ zero_lt_one

/-- Unconditional strict spectral positivity for rank-`1` Gauss–Legendre forward integration. -/
theorem hasPositiveRealSpectrum_legendre_indefIntMatrixPos_one :
    HasPositiveRealSpectrum
      (indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 1) (fun _ ↦ 1)) :=
  hasPositiveRealSpectrum_indefIntMatrixPos_one (ae_pos_const_one (-1) 1)
    (intervalIntegrable_const_one (-1) 1)
    (Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) 1 0)

/-- Unconditional strict spectral positivity for rank-`2` Gauss–Legendre forward integration. -/
theorem hasPositiveRealSpectrum_legendre_indefIntMatrixPos_two :
    HasPositiveRealSpectrum
      (indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 2) (fun _ ↦ 1)) :=
  hasPositiveRealSpectrum_indefIntMatrixPos_two (ae_pos_const_one (-1) 1)
    (intervalIntegrable_const_one (-1) 1)
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) 2)
    (Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) 2)

private lemma jacobiPoly_legendre_three :
    Polynomial.jacobiPoly ℝ 0 0 3 = C (5 / 2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X := by
  rw [Polynomial.jacobiPoly_def]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp only [zero_add, Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, pow_zero, mul_one, pow_one,
    Ring.choose_zero_right, Ring.choose_one_right, one_mul]
  have hc2 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  have hc3 : Ring.choose (3 : ℝ) 3 = 1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  rw [hc2, hc3]
  have h1 : (C (1 / 2 : ℝ) : ℝ[X]) ^ 3 = C (1 / 8 : ℝ) := by
    rw [← map_pow]; congr 1; norm_num
  ring_nf
  rw [show (2 : ℝ[X]) = C 2 from rfl, show (6 : ℝ[X]) = C 6 from rfl, C_1]
  rw [show 1 * C (1 / 2 : ℝ) ^ 3 * X * C 6 + 1 * C (1 / 2 : ℝ) ^ 3 * X ^ 3 * C 2 -
      C (1 / 2 : ℝ) ^ 3 * X * C 9 * C 2 + C (1 / 2 : ℝ) ^ 3 * X ^ 3 * C 9 * C 2 =
      (C (1 / 2 : ℝ) ^ 3 * (C 6 - C 2 * C 9)) * X +
      (C (1 / 2 : ℝ) ^ 3 * (C 2 + C 2 * C 9)) * X ^ 3 by ring]
  rw [h1]
  simp only [← map_mul, ← map_sub, ← map_add]
  norm_num

private lemma jacobiZero_legendre_three_symm :
    Polynomial.jacobiZero 0 0 3 1 = 0 ∧
      Polynomial.jacobiZero 0 0 3 2 = -Polynomial.jacobiZero 0 0 3 0 ∧
      (Polynomial.jacobiZero 0 0 3 0) ^ 2 = 3 / 5 := by
  let x := Polynomial.jacobiZero 0 0 3
  have hrev0 := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0) 3 0
  have hrev1 := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0) 3 1
  have hr0 : (0 : Fin 3).rev = 2 := by decide
  have hr1 : (1 : Fin 3).rev = 1 := by decide
  rw [hr0] at hrev0
  rw [hr1] at hrev1
  have hx1 : x 1 = 0 := by dsimp [x]; linarith
  have hx2 : x 2 = -x 0 := by dsimp [x]; linarith
  have hx0_lt : x 0 < 0 := by
    have hlt := Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) 3 (by decide : (0 : Fin 3) < 1)
    dsimp [x] at hx1 ⊢
    linarith
  have hev0 := Polynomial.eval_jacobiZero (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0) 3 0
  change (Polynomial.jacobiPoly ℝ 0 0 3).eval (x 0) = 0 at hev0
  rw [jacobiPoly_legendre_three] at hev0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hev0
  have hfac : (5 / 2 : ℝ) * (x 0) ^ 3 - (3 / 2 : ℝ) * x 0 =
      x 0 * ((5 / 2 : ℝ) * (x 0) ^ 2 - (3 / 2 : ℝ)) := by ring
  rw [hfac, mul_eq_zero] at hev0
  rcases hev0 with hx00 | hsq
  · linarith
  · refine ⟨hx1, hx2, by linarith⟩

private lemma integral_quad_basis_of_fin_three (x : Fin 3 → ℝ) (k j : Fin 3)
    (hk_diff : ∀ m ≠ k, x k ≠ x m) :
    indefIntMatrixPos (-1) x (fun _ ↦ 1) j k =
      ((x j ^ 3 / 3 - (∑ m ∈ Finset.univ.erase k, x m) * (x j ^ 2 / 2) +
          (∏ m ∈ Finset.univ.erase k, x m) * x j) -
        ((-1 : ℝ) ^ 3 / 3 - (∑ m ∈ Finset.univ.erase k, x m) * ((-1 : ℝ) ^ 2 / 2) +
          (∏ m ∈ Finset.univ.erase k, x m) * (-1))) /
        ∏ m ∈ Finset.univ.erase k, (x k - x m) := by
  let s : Finset (Fin 3) := Finset.univ.erase k
  have hs_card : s.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  obtain ⟨m₁, m₂, hm₁₂, hs_eq⟩ := Finset.card_eq_two.mp hs_card
  have hsum_eq : ∑ m ∈ s, x m = x m₁ + x m₂ := by rw [hs_eq, Finset.sum_pair hm₁₂]
  have hprod_eq : ∏ m ∈ s, x m = x m₁ * x m₂ := by rw [hs_eq, Finset.prod_pair hm₁₂]
  have hden_eq : ∏ m ∈ s, (x k - x m) = (x k - x m₁) * (x k - x m₂) := by
    rw [hs_eq, Finset.prod_pair hm₁₂]
  have hden_ne : (x k - x m₁) * (x k - x m₂) ≠ 0 := by
    have hm₁_mem : m₁ ∈ s := by rw [hs_eq]; simp
    have hm₂_mem : m₂ ∈ s := by rw [hs_eq]; simp
    have hm₁_ne : m₁ ≠ k := (Finset.mem_erase.mp hm₁_mem).1
    have hm₂_ne : m₂ ≠ k := (Finset.mem_erase.mp hm₂_mem).1
    exact mul_ne_zero (sub_ne_zero.mpr (hk_diff m₁ hm₁_ne))
      (sub_ne_zero.mpr (hk_diff m₂ hm₂_ne))
  have hL_eval : ∀ t : ℝ, (Lagrange.basis Finset.univ x k).eval t =
      (t ^ 2 - (x m₁ + x m₂) * t + x m₁ * x m₂) / ((x k - x m₁) * (x k - x m₂)) := by
    intro t
    rw [Lagrange.basis, Polynomial.eval_prod]
    change (∏ m ∈ s, (Lagrange.basisDivisor (x k) (x m)).eval t) = _
    rw [hs_eq, Finset.prod_pair hm₁₂]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    field_simp [hden_ne]
    ring
  rw [indefIntMatrixPos_apply]
  have hfun : (fun t ↦ (Lagrange.basis Finset.univ x k).eval t * 1) =
      fun t ↦ (t ^ 2 - (x m₁ + x m₂) * t + x m₁ * x m₂) / ((x k - x m₁) * (x k - x m₂)) := by
    ext t; rw [mul_one, hL_eval]
  rw [hfun]
  let P : ℝ → ℝ := fun t ↦
    (t ^ 3 / 3 - (x m₁ + x m₂) * (t ^ 2 / 2) + x m₁ * x m₂ * t) /
      ((x k - x m₁) * (x k - x m₂))
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) (x j),
      HasDerivAt P ((t ^ 2 - (x m₁ + x m₂) * t + x m₁ * x m₂) /
        ((x k - x m₁) * (x k - x m₂))) t := by
    intro t _
    have hp := ((((hasDerivAt_pow 3 t).div_const 3).sub
      (((hasDerivAt_pow 2 t).div_const 2).const_mul (x m₁ + x m₂))).add
      ((hasDerivAt_id t).const_mul (x m₁ * x m₂))).div_const ((x k - x m₁) * (x k - x m₂))
    refine hp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t ↦
      (t ^ 2 - (x m₁ + x m₂) * t + x m₁ * x m₂) / ((x k - x m₁) * (x k - x m₂)))
      volume (-1) (x j) :=
    ((((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const).div_const
      _).intervalIntegrable (-1) (x j)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [hsum_eq, hprod_eq, hden_eq]
  dsimp [P]
  ring

/-- Unconditional strict spectral positivity for rank-`3` Gauss–Legendre forward integration:
`tr = 1`, order-`2` principal minor sum `= 2 / 5`, `det = 1 / 15`, satisfying the cubic
Routh–Hurwitz inequality `1 / 15 < 1 * (2 / 5)`. -/
theorem hasPositiveRealSpectrum_legendre_indefIntMatrixPos_three :
    HasPositiveRealSpectrum
      (indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 3) (fun _ ↦ 1)) := by
  let x := Polynomial.jacobiZero 0 0 3
  let M := indefIntMatrixPos (-1) x (fun _ ↦ 1)
  have hx_inj : Function.Injective x :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) 3).injective
  have hk_diff : ∀ k m : Fin 3, m ≠ k → x k ≠ x m := fun k m hmk h ↦ hmk (hx_inj h).symm
  obtain ⟨hx1_base, hx2_base, hx0_sq_base⟩ := jacobiZero_legendre_three_symm
  let s : ℝ := x 0
  have hx1 : x 1 = 0 := hx1_base
  have hx2 : x 2 = -s := hx2_base
  have hx0_sq : s ^ 2 = 3 / 5 := hx0_sq_base
  have hint : ∀ j k : Fin 3, M j k =
      ((x j ^ 3 / 3 - (∑ m ∈ Finset.univ.erase k, x m) * (x j ^ 2 / 2) +
          (∏ m ∈ Finset.univ.erase k, x m) * x j) -
        ((-1 : ℝ) ^ 3 / 3 - (∑ m ∈ Finset.univ.erase k, x m) * ((-1 : ℝ) ^ 2 / 2) +
          (∏ m ∈ Finset.univ.erase k, x m) * (-1))) /
        ∏ m ∈ Finset.univ.erase k, (x k - x m) :=
    fun j k ↦ integral_quad_basis_of_fin_three x k j (hk_diff k)
  have hsum0 : ∑ m ∈ Finset.univ.erase (0 : Fin 3), x m = -s := by
    have hset : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by decide), hx1, hx2]; ring
  have hprod0 : ∏ m ∈ Finset.univ.erase (0 : Fin 3), x m = 0 := by
    have hset : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hset, Finset.prod_pair (by decide), hx1, zero_mul]
  have hden0 : ∏ m ∈ Finset.univ.erase (0 : Fin 3), (x 0 - x m) = 2 * s ^ 2 := by
    have hset : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hset, Finset.prod_pair (by decide), hx1, hx2]
    change (s - 0) * (s - -s) = 2 * s ^ 2; ring
  have hsum1 : ∑ m ∈ Finset.univ.erase (1 : Fin 3), x m = 0 := by
    have hset : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [hset, Finset.sum_pair (by decide), hx2]; change s + -s = 0; ring
  have hprod1 : ∏ m ∈ Finset.univ.erase (1 : Fin 3), x m = -s ^ 2 := by
    have hset : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [hset, Finset.prod_pair (by decide), hx2]; change s * -s = -s ^ 2; ring
  have hden1 : ∏ m ∈ Finset.univ.erase (1 : Fin 3), (x 1 - x m) = -s ^ 2 := by
    have hset : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [hset, Finset.prod_pair (by decide), hx1, hx2]
    change (0 - s) * (0 - -s) = -s ^ 2; ring
  have hsum2 : ∑ m ∈ Finset.univ.erase (2 : Fin 3), x m = s := by
    have hset : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [hset, Finset.sum_pair (by decide), hx1]; change s + 0 = s; ring
  have hprod2 : ∏ m ∈ Finset.univ.erase (2 : Fin 3), x m = 0 := by
    have hset : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [hset, Finset.prod_pair (by decide), hx1, mul_zero]
  have hden2 : ∏ m ∈ Finset.univ.erase (2 : Fin 3), (x 2 - x m) = 2 * s ^ 2 := by
    have hset : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [hset, Finset.prod_pair (by decide), hx1, hx2]
    change (-s - s) * (-s - 0) = 2 * s ^ 2; ring
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hx0_sq; norm_num at hx0_sq
  have hs3 : s ^ 3 = (3 / 5 : ℝ) * s := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ = (3 / 5 : ℝ) * s := by rw [hx0_sq]
  have hM00 : M 0 0 = 5 / 18 := by
    rw [hint 0 0, hsum0, hprod0, hden0]
    change (((s ^ 3 / 3 - (-s) * (s ^ 2 / 2) + 0 * s) -
      ((-1 : ℝ) ^ 3 / 3 - (-s) * ((-1 : ℝ) ^ 2 / 2) + 0 * (-1))) / (2 * s ^ 2)) = 5 / 18
    rw [hs3, hx0_sq]; field_simp [hs_ne]; ring
  have hM01 : M 0 1 = 4 / 9 + 2 / 3 * s := by
    rw [hint 0 1, hsum1, hprod1, hden1]
    change (((s ^ 3 / 3 - 0 * (s ^ 2 / 2) + (-s ^ 2) * s) -
      ((-1 : ℝ) ^ 3 / 3 - 0 * ((-1 : ℝ) ^ 2 / 2) + (-s ^ 2) * (-1))) / (-s ^ 2)) = _
    rw [hs3, hx0_sq]; field_simp [hs_ne]; ring
  have hM02 : M 0 2 = 5 / 18 + 1 / 3 * s := by
    rw [hint 0 2, hsum2, hprod2, hden2]
    change (((s ^ 3 / 3 - s * (s ^ 2 / 2) + 0 * s) -
      ((-1 : ℝ) ^ 3 / 3 - s * ((-1 : ℝ) ^ 2 / 2) + 0 * (-1))) / (2 * s ^ 2)) = _
    rw [hs3, hx0_sq]; field_simp [hs_ne]; ring
  have hM10 : M 1 0 = 5 / 18 - 5 / 12 * s := by
    rw [hint 1 0, hsum0, hprod0, hden0, hx1, hx0_sq]; field_simp [hs_ne]; ring
  have hM11 : M 1 1 = 4 / 9 := by
    rw [hint 1 1, hsum1, hprod1, hden1, hx1, hx0_sq]; field_simp [hs_ne]; ring
  have hM12 : M 1 2 = 5 / 18 + 5 / 12 * s := by
    rw [hint 1 2, hsum2, hprod2, hden2, hx1, hx0_sq]; field_simp [hs_ne]; ring
  have hM20 : M 2 0 = 5 / 18 - 1 / 3 * s := by
    rw [hint 2 0, hsum0, hprod0, hden0, hx2]
    rw [show (-s) ^ 3 = -s ^ 3 by ring, show (-s) ^ 2 = s ^ 2 by ring, hs3, hx0_sq]
    field_simp [hs_ne]; ring
  have hM21 : M 2 1 = 4 / 9 - 2 / 3 * s := by
    rw [hint 2 1, hsum1, hprod1, hden1, hx2]
    rw [show (-s) ^ 3 = -s ^ 3 by ring, show (-s) ^ 2 = s ^ 2 by ring, hs3, hx0_sq]
    field_simp [hs_ne]; ring
  have hM22 : M 2 2 = 5 / 18 := by
    rw [hint 2 2, hsum2, hprod2, hden2, hx2]
    rw [show (-s) ^ 3 = -s ^ 3 by ring, show (-s) ^ 2 = s ^ 2 by ring, hs3, hx0_sq]
    field_simp [hs_ne]; ring
  have htr : M.trace = 1 := by
    rw [Matrix.trace_fin_three, hM00, hM11, hM22]
    norm_num
  have hmin : M.principalMinorSum 2 = 2 / 5 := by
    rw [Matrix.principalMinorSum_two_fin_three, hM00, hM01, hM02, hM10, hM11, hM12,
      hM20, hM21, hM22]
    linear_combination (2 / 3 : ℝ) * hx0_sq
  have hdet : M.det = 1 / 15 := by
    rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
    linear_combination (1 / 9 : ℝ) * hx0_sq
  exact hasPositiveRealSpectrum_fin_three_of_routhHurwitz M (by linarith) (by linarith)
    (by rw [htr, hmin, hdet]; norm_num)

/-- Unconditional strict spectral positivity for rank-`3` Gauss–Legendre backward integration. -/
theorem hasPositiveRealSpectrum_legendre_indefIntMatrixNeg_three :
    HasPositiveRealSpectrum
      (indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 3) (fun _ ↦ 1)) := by
  have hx : ∀ k : Fin 3,
      Polynomial.jacobiZero 0 0 3 (Fin.rev k) = (-1 : ℝ) + 1 - Polynomial.jacobiZero 0 0 3 k := by
    intro k
    have h := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) 3 (Fin.rev k)
    simpa [Fin.rev_rev] using h
  have hw : ∀ j : Fin 3, Set.EqOn (fun t ↦ (fun _ : ℝ ↦ (1 : ℝ)) (-1 + 1 - t))
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (Polynomial.jacobiZero 0 0 3 j) 1) :=
    fun _ _ _ ↦ rfl
  have hspec := spectrum_indefIntMatrixNeg_eq (w := fun _ : ℝ ↦ (1 : ℝ)) hx hw
  rw [hasPositiveRealSpectrum_iff]
  change ∀ z ∈ spectrum ℂ ((indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 3)
    (fun _ ↦ 1)).map Complex.ofReal), 0 < z.re
  rw [hspec]
  exact hasPositiveRealSpectrum_legendre_indefIntMatrixPos_three

end LegendreTheory

section SharpnessCounterexample

private lemma monic_quadratic (b c : ℝ) : (X ^ 2 - C b * X + C c : ℝ[X]).Monic := by
  have hdeg : (-C b * X + C c : ℝ[X]).degree < (2 : ℕ) := by compute_degree!
  simpa [sub_eq_add_neg, add_assoc] using Polynomial.monic_X_pow_add (n := 2) hdeg

private lemma aeval_ofReal_eq (p : ℝ[X]) (r : ℝ) :
    Polynomial.aeval (Complex.ofReal r) p = Complex.ofReal (p.eval r) := by
  change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) r) p = (algebraMap ℝ ℂ) (p.eval r)
  rw [Polynomial.eval₂_at_apply]

private lemma factor_deg2 (u : ℝ[X]) (hu_mon : u.Monic) (hu_deg : u.natDegree = 2)
    (hu_roots : ∀ z : ℂ, Polynomial.aeval z u = 0 → 0 < z.re) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ u = X ^ 2 - C b * X + C c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ u
    (by rw [Polynomial.degree_eq_natDegree hu_mon.ne_zero, hu_deg]; norm_num)
  have hz_re : 0 < z.re := hu_roots z hz
  by_cases him : z.im = 0
  · have hzR : u.eval z.re = 0 := by
      have hz_eq : z = Complex.ofReal z.re := Complex.ext rfl him
      rw [hz_eq, aeval_ofReal_eq] at hz
      exact Complex.ofReal_injective (by simpa using hz)
    obtain ⟨v, huv⟩ := Polynomial.dvd_iff_isRoot.mpr hzR
    have hu2 : ((X - C z.re) * v).Monic := by rw [← huv]; exact hu_mon
    have hv_mon : v.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
        (Polynomial.monic_X_sub_C z.re).leadingCoeff, one_mul] at hu2
      exact hu2
    have hv_deg : v.natDegree = 1 := by
      have hdeg := hu_deg
      rw [huv, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z.re) hv_mon.ne_zero,
        Polynomial.natDegree_X_sub_C] at hdeg
      omega
    have hv_eq : v = X - C (-v.coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hv_deg.le
      have hlc : v.coeff 1 = 1 := by simpa [hv_deg] using hv_mon.coeff_natDegree
      rw [hlc] at hlin
      simpa [sub_neg_eq_add] using hlin
    set r₂ : ℝ := -v.coeff 0
    have hr₂ : 0 < r₂ := by
      have hev : Polynomial.aeval (r₂ : ℂ) u = 0 := by
        rw [huv, hv_eq, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        simp
      simpa using hu_roots (r₂ : ℂ) hev
    refine ⟨z.re + r₂, z.re * r₂, add_pos hz_re hr₂, mul_pos hz_re hr₂, ?_⟩
    rw [huv, hv_eq, map_add, map_mul]
    ring
  · obtain ⟨v, huv⟩ := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero u hz him
    have hq_mon : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic := monic_quadratic _ _
    have hq_deg : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by
      compute_degree!
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0, mul_zero] at huv; exact hu_mon.ne_zero huv
    have hv_deg0 : v.natDegree = 0 := by
      have hdeg := hu_deg
      rw [huv, Polynomial.natDegree_mul hq_mon.ne_zero hv_ne, hq_deg] at hdeg
      omega
    have hv_mon : v.Monic := by
      have hu2 : ((X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) * v).Monic := by
        rw [← huv]; exact hu_mon
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at hu2
      exact hu2
    have hv1 : v = 1 := Polynomial.eq_one_of_monic_natDegree_zero hv_mon hv_deg0
    rw [hv1, mul_one] at huv
    exact ⟨2 * z.re, ‖z‖ ^ 2, by linarith, sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re), huv⟩

private lemma quadratic_pair_or_real_factorization (p : ℝ[X]) (hp_monic : p.Monic)
    (hp_deg : p.natDegree = 5)
    (hroots : ∀ z : ℂ, Polynomial.aeval z p = 0 → 0 < z.re) :
    ∃ r b₁ c₁ b₂ c₂ : ℝ, 0 < r ∧ 0 < b₁ ∧ 0 < c₁ ∧ 0 < b₂ ∧ 0 < c₂ ∧
      p = (X - C r) * (X ^ 2 - C b₁ * X + C c₁) * (X ^ 2 - C b₂ * X + C c₂) := by
  have extract_quad : ∀ s : ℝ[X], s.Monic → s.natDegree = 4 →
      (∀ w : ℂ, Polynomial.aeval w s = 0 → 0 < w.re) →
      ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ (X ^ 2 - C b * X + C c) ∣ s := by
    intro s hs_mon hs_deg hs_roots
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ s
      (by rw [Polynomial.degree_eq_natDegree hs_mon.ne_zero, hs_deg]; norm_num)
    have hw_re : 0 < w.re := hs_roots w hw
    by_cases hw_im : w.im = 0
    · have hwR : s.eval w.re = 0 := by
        have hw_eq : w = Complex.ofReal w.re := Complex.ext rfl hw_im
        rw [hw_eq, aeval_ofReal_eq] at hw
        exact Complex.ofReal_injective (by simpa using hw)
      obtain ⟨t, hst⟩ := Polynomial.dvd_iff_isRoot.mpr hwR
      have hs2 : ((X - C w.re) * t).Monic := by rw [← hst]; exact hs_mon
      have ht_mon : t.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C w.re).leadingCoeff, one_mul] at hs2
        exact hs2
      have ht_deg : t.natDegree = 3 := by
        have hdeg := hs_deg
        rw [hst, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w.re) ht_mon.ne_zero,
          Polynomial.natDegree_X_sub_C] at hdeg
        omega
      obtain ⟨r₂, hr₂⟩ :=
        IsRealClosed.exists_isRoot_of_odd_natDegree (f := t) (by rw [ht_deg]; exact ⟨1, rfl⟩)
      have hr₂_pos : 0 < r₂ := by
        have hev : Polynomial.aeval (r₂ : ℂ) s = 0 := by
          rw [hst, map_mul]
          have htr : Polynomial.aeval (r₂ : ℂ) t = 0 := by
            rw [show (r₂ : ℂ) = Complex.ofReal r₂ from rfl, aeval_ofReal_eq, hr₂.eq_zero,
              Complex.ofReal_zero]
          rw [htr, mul_zero]
        simpa using hs_roots (r₂ : ℂ) hev
      obtain ⟨t₂, ht₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
      refine ⟨w.re + r₂, w.re * r₂, add_pos hw_re hr₂_pos, mul_pos hw_re hr₂_pos, t₂, ?_⟩
      rw [hst, ht₂, map_add, map_mul]
      ring
    · exact ⟨2 * w.re, ‖w‖ ^ 2, by linarith, sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re),
        Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero s hw hw_im⟩
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p)
    (by rw [hp_deg]; exact ⟨2, rfl⟩)
  have hr_pos : 0 < r := by
    have hrC : Polynomial.aeval (r : ℂ) p = 0 := by
      rw [show (r : ℂ) = Complex.ofReal r from rfl, aeval_ofReal_eq, hr.eq_zero,
        Complex.ofReal_zero]
    simpa using hroots (r : ℂ) hrC
  obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hp2 : ((X - C r) * q).Monic := by rw [← hpq]; exact hp_monic
  have hq_mon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hp2
    exact hp2
  have hq_deg : q.natDegree = 4 := by
    have hdeg := hp_deg
    rw [hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hq_roots : ∀ z : ℂ, Polynomial.aeval z q = 0 → 0 < z.re := fun z hz ↦
    hroots z (by rw [hpq, map_mul, hz, mul_zero])
  obtain ⟨b₁, c₁, hb₁, hc₁, ⟨q₂, hqq₂⟩⟩ := extract_quad q hq_mon hq_deg hq_roots
  have hq₁_mon : (X ^ 2 - C b₁ * X + C c₁ : ℝ[X]).Monic := monic_quadratic b₁ c₁
  have hq₁_deg : (X ^ 2 - C b₁ * X + C c₁ : ℝ[X]).natDegree = 2 := by compute_degree!
  have hq2' : ((X ^ 2 - C b₁ * X + C c₁) * q₂).Monic := by rw [← hqq₂]; exact hq_mon
  have hq₂_mon : q₂.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hq₁_mon.leadingCoeff, one_mul] at hq2'
    exact hq2'
  have hq₂_deg : q₂.natDegree = 2 := by
    have hdeg := hq_deg
    rw [hqq₂, Polynomial.natDegree_mul hq₁_mon.ne_zero hq₂_mon.ne_zero, hq₁_deg] at hdeg
    omega
  have hq₂_roots : ∀ w : ℂ, Polynomial.aeval w q₂ = 0 → 0 < w.re := fun w hw ↦
    hq_roots w (by rw [hqq₂, map_mul, hw, mul_zero])
  obtain ⟨b₂, c₂, hb₂, hc₂, hq₂_eq⟩ := factor_deg2 q₂ hq₂_mon hq₂_deg hq₂_roots
  exact ⟨r, b₁, c₁, b₂, c₂, hr_pos, hb₁, hc₁, hb₂, hc₂, by rw [hpq, hqq₂, hq₂_eq]; ring⟩

private lemma not_hasPositiveRealSpectrum_of_charpoly_fin_five {M : Matrix (Fin 5) (Fin 5) ℝ}
    {e₁ e₂ e₃ e₄ e₅ : ℝ}
    (hchar : M.charpoly = X ^ 5 - C e₁ * X ^ 4 + C e₂ * X ^ 3 - C e₃ * X ^ 2 + C e₄ * X - C e₅)
    (hH4 : (e₁ * e₂ - e₃) * (e₃ * e₄ - e₂ * e₅) - (e₁ * e₄ - e₅) ^ 2 < 0) :
    ¬ HasPositiveRealSpectrum M := by
  intro hpos
  rw [hasPositiveRealSpectrum_iff_charpoly] at hpos
  have hdeg : M.charpoly.natDegree = 5 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨r, b₁, c₁, b₂, c₂, hr, hb₁, hc₁, hb₂, hc₂, hfac⟩ :=
    quadratic_pair_or_real_factorization M.charpoly M.charpoly_monic hdeg hpos
  have hexp : (X - C r) * (X ^ 2 - C b₁ * X + C c₁) * (X ^ 2 - C b₂ * X + C c₂) =
      X ^ 5 - C (r + b₁ + b₂) * X ^ 4 +
        C (c₁ + c₂ + b₁ * b₂ + r * (b₁ + b₂)) * X ^ 3 -
        C (b₁ * c₂ + b₂ * c₁ + r * (c₁ + c₂ + b₁ * b₂)) * X ^ 2 +
        C (c₁ * c₂ + r * (b₁ * c₂ + b₂ * c₁)) * X -
        C (r * c₁ * c₂) := by
    simp only [map_add, map_mul]; ring
  have hpoly : X ^ 5 - C e₁ * X ^ 4 + C e₂ * X ^ 3 - C e₃ * X ^ 2 + C e₄ * X - C e₅ =
      X ^ 5 - C (r + b₁ + b₂) * X ^ 4 +
        C (c₁ + c₂ + b₁ * b₂ + r * (b₁ + b₂)) * X ^ 3 -
        C (b₁ * c₂ + b₂ * c₁ + r * (c₁ + c₂ + b₁ * b₂)) * X ^ 2 +
        C (c₁ * c₂ + r * (b₁ * c₂ + b₂ * c₁)) * X -
        C (r * c₁ * c₂) := hchar.symm.trans (hfac.trans hexp)
  have coeff_eq (k : ℕ) := congrArg (fun q : ℝ[X] ↦ q.coeff k) hpoly
  have he1 : e₁ = r + b₁ + b₂ := by
    have h := coeff_eq 4
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linarith
  have he2 : e₂ = c₁ + c₂ + b₁ * b₂ + r * (b₁ + b₂) := by
    have h := coeff_eq 3
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; exact h
  have he3 : e₃ = b₁ * c₂ + b₂ * c₁ + r * (c₁ + c₂ + b₁ * b₂) := by
    have h := coeff_eq 2
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linarith
  have he4 : e₄ = c₁ * c₂ + r * (b₁ * c₂ + b₂ * c₁) := by
    have h := coeff_eq 1
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; exact h
  have he5 : e₅ = r * c₁ * c₂ := by
    have h := coeff_eq 0
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linarith
  have horlando : (e₁ * e₂ - e₃) * (e₃ * e₄ - e₂ * e₅) - (e₁ * e₄ - e₅) ^ 2 =
      b₁ * b₂ * (r ^ 2 + b₁ * r + c₁) * (r ^ 2 + b₂ * r + c₂) *
        ((c₂ - c₁) ^ 2 + (b₁ + b₂) * (b₁ * c₂ + b₂ * c₁)) := by
    rw [he1, he2, he3, he4, he5]; ring
  have hpos_H4 : 0 < (e₁ * e₂ - e₃) * (e₃ * e₄ - e₂ * e₅) - (e₁ * e₄ - e₅) ^ 2 := by
    rw [horlando]
    have h1 : 0 < r ^ 2 + b₁ * r + c₁ := by positivity
    have h2 : 0 < r ^ 2 + b₂ * r + c₂ := by positivity
    have h3 : 0 < (c₂ - c₁) ^ 2 + (b₁ + b₂) * (b₁ * c₂ + b₂ * c₁) := by
      have hsq : 0 ≤ (c₂ - c₁) ^ 2 := sq_nonneg _
      have hpos' : 0 < (b₁ + b₂) * (b₁ * c₂ + b₂ * c₁) := by positivity
      linarith
    positivity
  linarith

private noncomputable def fiveNodes : Fin 5 → ℝ :=
  ![(-1 / 2 : ℝ), -1 / 4, 0, 1 / 4, 1 / 2]

private lemma fiveNodes_eval_integral_eq (k : Fin 5) (b : ℝ) :
    ∫ t in (-1 : ℝ)..b, (Lagrange.basis Finset.univ fiveNodes k).eval t =
      ∑ i ∈ Finset.range 5,
        (Lagrange.basis Finset.univ fiveNodes k).coeff i *
          ((b ^ (i + 1) - (-1 : ℝ) ^ (i + 1)) / (i + 1 : ℝ)) := by
  let L := Lagrange.basis Finset.univ fiveNodes k
  have hinj : Set.InjOn fiveNodes (Finset.univ : Finset (Fin 5)) := by
    intro a _ c _ hac
    fin_cases a <;> fin_cases c <;> simp [fiveNodes] at hac ⊢ <;> norm_num at hac
  have hdeg : L.natDegree ≤ 4 := by
    have hd := Lagrange.natDegree_basis hinj (Finset.mem_univ k)
    simp only [Finset.card_univ, Fintype.card_fin] at hd
    rw [hd]
  have hL : L = ∑ i ∈ Finset.range 5, C (L.coeff i) * X ^ i := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' L 5 (Nat.lt_succ_of_le hdeg)
  have hfun : (fun t ↦ L.eval t) =
      fun t ↦ ∑ i ∈ Finset.range 5, L.coeff i * t ^ i := by
    ext t
    conv_lhs => rw [hL]
    simp [Polynomial.eval_finsetSum]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
  · intro i _
    exact (continuous_const.mul (continuous_pow i)).intervalIntegrable (-1) b

private lemma lagrange_fiveNodes_explicit :
    Lagrange.basis Finset.univ fiveNodes 0 =
        C (1 / 3 : ℝ) * X - C (2 / 3 : ℝ) * X ^ 2 - C (16 / 3 : ℝ) * X ^ 3 +
          C (32 / 3 : ℝ) * X ^ 4 ∧
    Lagrange.basis Finset.univ fiveNodes 1 =
        C (-8 / 3 : ℝ) * X + C (32 / 3 : ℝ) * X ^ 2 + C (32 / 3 : ℝ) * X ^ 3 -
          C (128 / 3 : ℝ) * X ^ 4 ∧
    Lagrange.basis Finset.univ fiveNodes 2 =
        1 - C (20 : ℝ) * X ^ 2 + C (64 : ℝ) * X ^ 4 ∧
    Lagrange.basis Finset.univ fiveNodes 3 =
        C (8 / 3 : ℝ) * X + C (32 / 3 : ℝ) * X ^ 2 - C (32 / 3 : ℝ) * X ^ 3 -
          C (128 / 3 : ℝ) * X ^ 4 ∧
    Lagrange.basis Finset.univ fiveNodes 4 =
        C (-1 / 3 : ℝ) * X - C (2 / 3 : ℝ) * X ^ 2 + C (16 / 3 : ℝ) * X ^ 3 +
          C (32 / 3 : ℝ) * X ^ 4 := by
  have hinj : Set.InjOn fiveNodes (Finset.univ : Finset (Fin 5)) := by
    intro a _ c _ hac
    fin_cases a <;> fin_cases c <;> simp [fiveNodes] at hac ⊢ <;> norm_num at hac
  have huniq : ∀ (k : Fin 5) (q : ℝ[X]), q.natDegree ≤ 4 →
      (∀ j : Fin 5, q.eval (fiveNodes j) = if j = k then 1 else 0) →
      Lagrange.basis Finset.univ fiveNodes k = q := by
    intro k q hq_deg hq_ev
    have hdeg_L : (Lagrange.basis Finset.univ fiveNodes k).natDegree ≤ 4 := by
      have hd := Lagrange.natDegree_basis hinj (Finset.mem_univ k)
      simp only [Finset.card_univ, Fintype.card_fin] at hd
      omega
    have hdiff_deg : (Lagrange.basis Finset.univ fiveNodes k - q).natDegree < 5 :=
      (Polynomial.natDegree_sub_le _ _).trans_lt
        ((max_le hdeg_L hq_deg).trans_lt (by norm_num))
    by_contra hne
    have hsub : Finset.univ.image fiveNodes ⊆
        (Lagrange.basis Finset.univ fiveNodes k - q).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
        Polynomial.eval_sub, hq_ev j]
      by_cases hjk : j = k
      · subst hjk
        rw [Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
        simp
      · have hevb := Lagrange.eval_basis_of_ne (v := fiveNodes) (s := Finset.univ)
          (i := k) (j := j) (Ne.symm hjk) (Finset.mem_univ j)
        rw [hevb]
        simp [hjk]
    have hcard : 5 ≤ (Lagrange.basis Finset.univ fiveNodes k - q).roots.card := by
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ = (Finset.univ.image fiveNodes).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Lagrange.basis Finset.univ fiveNodes k - q).roots.toFinset.card :=
          Finset.card_le_card hsub
        _ ≤ (Lagrange.basis Finset.univ fiveNodes k - q).roots.card :=
          Multiset.toFinset_card_le _
    have hle := Polynomial.card_roots' (Lagrange.basis Finset.univ fiveNodes k - q)
    omega
  refine ⟨huniq 0 _ (by compute_degree!) (fun j ↦ ?_),
    huniq 1 _ (by compute_degree!) (fun j ↦ ?_),
    huniq 2 _ (by compute_degree!) (fun j ↦ ?_),
    huniq 3 _ (by compute_degree!) (fun j ↦ ?_),
    huniq 4 _ (by compute_degree!) (fun j ↦ ?_)⟩ <;>
  · fin_cases j <;> simp [fiveNodes] <;> norm_num

private def row5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : Fin 5 → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄

private def companion5 {α : Type*} [Zero α] [One α] [Neg α] (e₁ e₂ e₃ e₄ e₅ : α) :
    Matrix (Fin 5) (Fin 5) α :=
  Matrix.of (row5
    (row5 0 0 0 0 e₅)
    (row5 1 0 0 0 (-e₄))
    (row5 0 1 0 0 e₃)
    (row5 0 0 1 0 (-e₂))
    (row5 0 0 0 1 e₁))

private lemma charpoly_companion_fin_five (e₁ e₂ e₃ e₄ e₅ : ℚ) :
    (companion5 e₁ e₂ e₃ e₄ e₅).charpoly =
      X ^ 5 - C e₁ * X ^ 4 + C e₂ * X ^ 3 - C e₃ * X ^ 2 + C e₄ * X - C e₅ := by
  let M : Matrix (Fin 5) (Fin 5) ℚ[X] := Matrix.charmatrix (companion5 e₁ e₂ e₃ e₄ e₅)
  rw [Matrix.charpoly]
  change M.det = _
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.isValue]
  have hm0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      X ^ 4 - C e₁ * X ^ 3 + C e₂ * X ^ 2 - C e₃ * X + C e₄ := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succAbove_zero, Fin.succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = 3 from rfl,
      show Fin.succ (2 : Fin 4) = 3 from rfl,
      show Fin.succ (3 : Fin 4) = 4 from rfl,
      Fin.isValue, M, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, companion5]
    norm_num [row5]
    ring
  have hm4 : (M.submatrix Fin.succ (Fin.succAbove 4)).det = 1 := by
    have htri : (M.submatrix Fin.succ (Fin.succAbove 4)).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [M, Matrix.charmatrix, Fin.succAbove, companion5, row5]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    simp [M, Matrix.charmatrix, Fin.succAbove, companion5, row5]
  have hM00 : M 0 0 = X := by simp [M, Matrix.charmatrix, companion5, row5]
  have hM01 : M 0 1 = 0 := by simp [M, Matrix.charmatrix, companion5, row5]
  have hM02 : M 0 2 = 0 := by simp [M, Matrix.charmatrix, companion5, row5]
  have hM03 : M 0 3 = 0 := by simp [M, Matrix.charmatrix, companion5, row5]
  have hM04 : M 0 4 = C (-e₅) := by simp [M, Matrix.charmatrix, companion5, row5]
  rw [hM00, hM01, hM02, hM03, hM04, hm0, hm4]
  norm_num
  ring

private def Aℚ : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of (row5
    (row5 (1079 / 360) (-599 / 90) (106 / 15) (-329 / 90) (269 / 360))
    (row5 (987 / 320) (-1029 / 160) (279 / 40) (-579 / 160) (237 / 320))
    (row5 (277 / 90) (-284 / 45) (107 / 15) (-164 / 45) (67 / 90))
    (row5 (1775 / 576) (-1825 / 288) (175 / 24) (-1015 / 288) (425 / 576))
    (row5 (123 / 40) (-63 / 10) (36 / 5) (-33 / 10) (33 / 40)))

private def Pℚ : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of (row5
    (row5 1 (1079 / 360) (99 / 80) (2921 / 11520) (4943 / 138240))
    (row5 0 (987 / 320) (1281 / 640) (13479 / 20480) (5969 / 40960))
    (row5 0 (277 / 90) (499 / 180) (1807 / 1440) (6581 / 17280))
    (row5 0 (1775 / 576) (85 / 24) (75355 / 36864) (5455 / 6912))
    (row5 0 (123 / 40) (69 / 16) (3873 / 1280) (1453 / 1024)))

private def Cℚ : Matrix (Fin 5) (Fin 5) ℚ :=
  companion5 1 (31 / 64) (29 / 192) (87 / 2560) (3 / 512)

private lemma fiveNodes_col_entry (k : Fin 5) (j : Fin 5) :
    indefIntMatrixPos (-1) fiveNodes (fun _ ↦ 1) j k = (Aℚ.map (algebraMap ℚ ℝ)) j k := by
  obtain ⟨hL0, hL1, hL2, hL3, hL4⟩ := lagrange_fiveNodes_explicit
  have hc0 : ∀ i < 5, (Lagrange.basis Finset.univ fiveNodes 0).coeff i =
      if i = 0 then 0 else if i = 1 then 1 / 3 else if i = 2 then -2 / 3
      else if i = 3 then -16 / 3 else 32 / 3 := by
    intro i hi
    interval_cases i <;> (rw [hL0]; simp [coeff_X_pow]) <;> norm_num
  have hc1 : ∀ i < 5, (Lagrange.basis Finset.univ fiveNodes 1).coeff i =
      if i = 0 then 0 else if i = 1 then -8 / 3 else if i = 2 then 32 / 3
      else if i = 3 then 32 / 3 else -128 / 3 := by
    intro i hi
    interval_cases i <;> (rw [hL1]; simp [coeff_X_pow]); norm_num
  have hc2 : ∀ i < 5, (Lagrange.basis Finset.univ fiveNodes 2).coeff i =
      if i = 0 then 1 else if i = 1 then 0 else if i = 2 then -20
      else if i = 3 then 0 else 64 := by
    intro i hi
    interval_cases i <;> (rw [hL2]; simp [coeff_X_pow, coeff_one])
  have hc3 : ∀ i < 5, (Lagrange.basis Finset.univ fiveNodes 3).coeff i =
      if i = 0 then 0 else if i = 1 then 8 / 3 else if i = 2 then 32 / 3
      else if i = 3 then -32 / 3 else -128 / 3 := by
    intro i hi
    interval_cases i <;> (rw [hL3]; simp [coeff_X_pow]) <;> norm_num
  have hc4 : ∀ i < 5, (Lagrange.basis Finset.univ fiveNodes 4).coeff i =
      if i = 0 then 0 else if i = 1 then -1 / 3 else if i = 2 then -2 / 3
      else if i = 3 then 16 / 3 else 32 / 3 := by
    intro i hi
    interval_cases i <;> (rw [hL4]; simp [coeff_X_pow]); norm_num
  rw [indefIntMatrixPos_apply]
  simp_rw [mul_one, fiveNodes_eval_integral_eq, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Matrix.map_apply]
  rcases k with ⟨k, hk⟩
  interval_cases k
  · simp only [Fin.mk_zero]
    rw [hc0 0 (by norm_num), hc0 1 (by norm_num), hc0 2 (by norm_num),
      hc0 3 (by norm_num), hc0 4 (by norm_num)]
    fin_cases j <;> norm_num [fiveNodes, Aℚ, row5]
  · rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl]
    rw [hc1 0 (by norm_num), hc1 1 (by norm_num), hc1 2 (by norm_num),
      hc1 3 (by norm_num), hc1 4 (by norm_num)]
    fin_cases j <;> norm_num [fiveNodes, Aℚ, row5]
  · rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl]
    rw [hc2 0 (by norm_num), hc2 1 (by norm_num), hc2 2 (by norm_num),
      hc2 3 (by norm_num), hc2 4 (by norm_num)]
    fin_cases j <;> norm_num [fiveNodes, Aℚ, row5]
  · rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl]
    rw [hc3 0 (by norm_num), hc3 1 (by norm_num), hc3 2 (by norm_num),
      hc3 3 (by norm_num), hc3 4 (by norm_num)]
    fin_cases j <;> norm_num [fiveNodes, Aℚ, row5]
  · rw [show (⟨4, hk⟩ : Fin 5) = 4 from rfl]
    rw [hc4 0 (by norm_num), hc4 1 (by norm_num), hc4 2 (by norm_num),
      hc4 3 (by norm_num), hc4 4 (by norm_num)]
    fin_cases j <;> norm_num [fiveNodes, Aℚ, row5]

private lemma Pℚ_det_ne_zero : Pℚ.det ≠ 0 := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, Fin.isValue]
  have hcol0 : Pℚ 0 0 = 1 ∧ Pℚ 1 0 = 0 ∧ Pℚ 2 0 = 0 ∧ Pℚ 3 0 = 0 ∧ Pℚ 4 0 = 0 := by
    simp [Pℚ, row5]
  rw [hcol0.1, hcol0.2.1, hcol0.2.2.1, hcol0.2.2.2.1, hcol0.2.2.2.2]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.succ (2 : Fin 4) = 3 from rfl, show Fin.succ (3 : Fin 4) = 4 from rfl,
    Fin.isValue, Pℚ]
  norm_num [row5]

private lemma Aℚ_mul_Pℚ : Aℚ * Pℚ = Pℚ * Cℚ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
  · simp only [Aℚ, Pℚ, Cℚ, companion5, Matrix.of_apply, row5, Fin.isValue]
    norm_num

private lemma charpoly_fiveNodes_exact :
    (indefIntMatrixPos (-1) fiveNodes (fun _ ↦ 1)).charpoly =
      X ^ 5 - C (1 : ℝ) * X ^ 4 + C (31 / 64 : ℝ) * X ^ 3 - C (29 / 192 : ℝ) * X ^ 2 +
        C (87 / 2560 : ℝ) * X - C (3 / 512 : ℝ) := by
  have hAmap : indefIntMatrixPos (-1) fiveNodes (fun _ ↦ 1) = Aℚ.map (algebraMap ℚ ℝ) := by
    ext j k
    exact fiveNodes_col_entry k j
  have hcharℚ : Aℚ.charpoly =
      X ^ 5 - C (1 : ℚ) * X ^ 4 + C (31 / 64 : ℚ) * X ^ 3 - C (29 / 192 : ℚ) * X ^ 2 +
        C (87 / 2560 : ℚ) * X - C (3 / 512 : ℚ) := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul Pℚ_det_ne_zero Aℚ_mul_Pℚ, Cℚ]
    exact charpoly_companion_fin_five 1 (31 / 64) (29 / 192) (87 / 2560) (3 / 512)
  rw [hAmap, Matrix.charpoly_map, hcharℚ]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  norm_num [← map_div₀, ← map_ofNat, ← map_one]

/-- **Sharpness counterexample**: for the non-orthogonal equidistant interior nodes
`x = ![-1 / 2, -1 / 4, 0, 1 / 4, 1 / 2]` in `(-1, 1)` and constant weight `w = 1`, both
`indefIntMatrixPos (-1) x (fun _ ↦ 1)` and `indefIntMatrixNeg 1 x (fun _ ↦ 1)` fail
`HasPositiveRealSpectrum` (their fourth Hurwitz determinant is `-1 / 38400 < 0`). -/
theorem exists_nodes_not_hasPositiveRealSpectrum :
    ∃ x : Fin 5 → ℝ,
      StrictMono x ∧ (∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
        ¬ HasPositiveRealSpectrum (indefIntMatrixPos (-1) x (fun _ ↦ 1)) ∧
        ¬ HasPositiveRealSpectrum (indefIntMatrixNeg 1 x (fun _ ↦ 1)) := by
  refine ⟨fiveNodes, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [fiveNodes]
  · intro j
    fin_cases j <;> norm_num [fiveNodes]
  · refine not_hasPositiveRealSpectrum_of_charpoly_fin_five charpoly_fiveNodes_exact (by norm_num)
  · have hx : ∀ k : Fin 5, fiveNodes (Fin.rev k) = (-1 : ℝ) + 1 - fiveNodes k := by
      intro k
      fin_cases k <;> norm_num [fiveNodes, Fin.rev]
    have hw : ∀ j : Fin 5, Set.EqOn (fun t ↦ (fun _ : ℝ ↦ (1 : ℝ)) (-1 + 1 - t))
        (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (fiveNodes j) 1) := fun _ _ _ ↦ rfl
    have hchar : (indefIntMatrixNeg 1 fiveNodes (fun _ ↦ 1)).charpoly =
        (indefIntMatrixPos (-1) fiveNodes (fun _ ↦ 1)).charpoly :=
      charpoly_indefIntMatrixNeg_eq (w := fun _ : ℝ ↦ (1 : ℝ)) hx hw
    exact not_hasPositiveRealSpectrum_of_charpoly_fin_five (hchar.trans charpoly_fiveNodes_exact)
      (by norm_num)

end SharpnessCounterexample

end Collocation
