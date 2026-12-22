/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complexified Half-Space Elliptic Symbol Polynomial and Contour Root Count

This module defines the complexified half-space symbol polynomial `P(η, τ) + μ^{2m}` for a
constant-coefficient strongly elliptic operator of even order `2m` on
`EuclideanSpace ℝ (Fin (d + 1))`,
establishes uniform radial and imaginary-part bounds for its roots on the closed unit hemisphere,
constructs a fixed upper-half-plane circle enclosing all upper-half-plane roots, and proves via
homotopy to the iterated Laplacian that there are exactly `m` roots (counting multiplicity) in the
upper half-plane. Everything is proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.appendCoord`, `HigherOrderElliptic.halfSpaceSymbolPoly`,
  `HigherOrderElliptic.exists_halfSpaceSymbolPoly_root_bounds`:
  complexified symbol polynomial, degree `2m`, positivity on `ℝ`, and uniform root bounds.
* `HigherOrderElliptic.upperHalfPlaneCircleCenter`,
  `HigherOrderElliptic.upperHalfPlaneCircleRadius`,
  `HigherOrderElliptic.exists_lower_bound_halfSpaceSymbolPoly_on_circle`,
  `HigherOrderElliptic.card_upperRoots_halfSpaceSymbolPoly`:
  fixed upper-half-plane circle contour and exact root count `m` in the upper half-plane.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal Real

/-! ### 1. Complexified Half-Space Symbol Polynomial and Uniform Root Bounds -/

section HalfSpaceSymbol

/-- Append a vertical coordinate `τ : ℝ` to a tangential vector `η : EuclideanSpace ℝ (Fin d)`. -/
def appendCoord {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i ↦ η i) τ)

@[simp]
theorem appendCoord_castSucc {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (i : Fin d) :
    appendCoord η τ i.castSucc = η i := by simp [appendCoord, Fin.snoc_castSucc]

@[simp]
theorem appendCoord_last {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    appendCoord η τ (Fin.last d) = τ := by simp [appendCoord, Fin.snoc_last]

theorem norm_sq_appendCoord {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ‖appendCoord η τ‖ ^ 2 = ‖η‖ ^ 2 + τ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [appendCoord_castSucc, appendCoord_last, Real.norm_eq_abs, sq_abs]

/-- Complexified half-space symbol polynomial
`τ ↦ ∑_{|α| = 2m} c_α η^{α'} τ^{α_{d+1}} + μ^{2m}` of a constant-coefficient operator of order
`2m`. -/
def halfSpaceSymbolPoly {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : Polynomial ℂ :=
  ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
    Polynomial.C (c α * ∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
      Polynomial.X ^ (α (Fin.last d)) +
    Polynomial.C ((μ : ℂ) ^ (2 * m))

theorem halfSpaceSymbolPoly_def {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    halfSpaceSymbolPoly m c η μ =
      ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        Polynomial.C (c α * ∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
          Polynomial.X ^ (α (Fin.last d)) +
        Polynomial.C ((μ : ℂ) ^ (2 * m)) := by rfl

theorem halfSpaceSymbolPoly_eval {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (z : ℂ) :
    (halfSpaceSymbolPoly m c η μ).eval z =
      ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d)) +
      (μ : ℂ) ^ (2 * m) := by
  rw [halfSpaceSymbolPoly_def, Polynomial.eval_add, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

/-- Derivative of `halfSpaceSymbolPoly` evaluated at `τ : ℂ`. -/
theorem halfSpaceSymbolPoly_derivative_eval {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (z : ℂ) :
    (halfSpaceSymbolPoly m c η μ).derivative.eval z =
      ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
          ((α (Fin.last d) : ℂ) * z ^ (α (Fin.last d) - 1)) := by
  rw [halfSpaceSymbolPoly_def, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    Polynomial.derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

theorem halfSpaceSymbolPoly_eval_real {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ τ : ℝ) :
    (halfSpaceSymbolPoly m c η μ).eval (τ : ℂ) =
      principalSymbol m (fun α _ ↦ c α) 0 (appendCoord η τ) + (μ : ℂ) ^ (2 * m) := by
  rw [halfSpaceSymbolPoly_eval, principalSymbol_def]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [monomialSymbol_def, Fin.prod_univ_castSucc]; push_cast
  simp [appendCoord_castSucc, appendCoord_last, mul_assoc]

private lemma single_last_mem_multiIndicesEq (d k : ℕ) :
    (Pi.single (Fin.last d) k : MultiIndex (d + 1)) ∈ multiIndicesEq (d + 1) k := by
  rw [mem_multiIndicesEq, MultiIndex.degree_def]; simp

private lemma eq_single_last_of_mem_multiIndicesEq {d k : ℕ} {α : MultiIndex (d + 1)}
    (hα : α ∈ multiIndicesEq (d + 1) k) (hlast : α (Fin.last d) = k) :
    α = Pi.single (Fin.last d) k := by
  have hsum : ∑ i : Fin d, α i.castSucc + α (Fin.last d) = k := by
    rw [← Fin.sum_univ_castSucc, ← MultiIndex.degree_def, mem_multiIndicesEq.1 hα]
  have hzero : ∑ i : Fin d, α i.castSucc = 0 := by omega
  ext j
  refine Fin.lastCases (by simp [hlast]) (fun i ↦ ?_) j
  simp [(Finset.sum_eq_zero_iff.1 hzero) i (Finset.mem_univ i)]

private lemma le_of_mem_multiIndicesEq_last {d k : ℕ} {α : MultiIndex (d + 1)}
    (hα : α ∈ multiIndicesEq (d + 1) k) : α (Fin.last d) ≤ k := by
  have hsum : ∑ i : Fin d, α i.castSucc + α (Fin.last d) = k := by
    rw [← Fin.sum_univ_castSucc, ← MultiIndex.degree_def, mem_multiIndicesEq.1 hα]
  omega

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by simp

theorem halfSpaceSymbolPoly_coeff_of_gt {d m : ℕ} (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) {k : ℕ} (hk : 2 * m < k) :
    (halfSpaceSymbolPoly m c η μ).coeff k = 0 := by
  rw [halfSpaceSymbolPoly_def, Polynomial.coeff_add, coeff_finset_sum_poly, Polynomial.coeff_C,
    ite_eq_right_iff.2 (by omega), add_zero]
  exact Finset.sum_eq_zero fun α hα ↦ by
    have := le_of_mem_multiIndicesEq_last hα
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (by omega)]

theorem halfSpaceSymbolPoly_coeff_two_mul {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (halfSpaceSymbolPoly m c η μ).coeff (2 * m) = c (Pi.single (Fin.last d) (2 * m)) := by
  rw [halfSpaceSymbolPoly_def, Polynomial.coeff_add, coeff_finset_sum_poly, Polynomial.coeff_C,
    ite_eq_right_iff.2 (by omega), add_zero, Finset.sum_eq_single (Pi.single (Fin.last d) (2 * m))]
  · simp
  · intro α hα hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 fun heq ↦
      absurd (eq_single_last_of_mem_multiIndicesEq hα heq.symm) hne]
  · exact fun hnot ↦ absurd (single_last_mem_multiIndicesEq d (2 * m)) hnot

private lemma re_coeff_single_last_ge {d m : ℕ} {c : MultiIndex (d + 1) → ℂ} {lam : ℝ}
    (hbound : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      lam * ‖ξ‖ ^ (2 * m) ≤ (principalSymbol m (fun α _ ↦ c α) 0 ξ).re) :
    lam ≤ (c (Pi.single (Fin.last d) (2 * m))).re := by
  have h := hbound (appendCoord 0 1)
  have hnorm : ‖appendCoord (0 : EuclideanSpace ℝ (Fin d)) 1‖ = 1 := by
    have hsq := norm_sq_appendCoord (0 : EuclideanSpace ℝ (Fin d)) 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
      zero_add] at hsq
    nlinarith [norm_nonneg (appendCoord (0 : EuclideanSpace ℝ (Fin d)) 1)]
  have hps : principalSymbol m (fun α _ ↦ c α) 0 (appendCoord 0 1) =
      c (Pi.single (Fin.last d) (2 * m)) := by
    rw [principalSymbol_def, Finset.sum_eq_single (Pi.single (Fin.last d) (2 * m))]
    · simp [monomialSymbol_def, Fin.prod_univ_castSucc]
    · intro α hα hne
      have hne_last : α (Fin.last d) ≠ 2 * m := fun hlast ↦
        hne (eq_single_last_of_mem_multiIndicesEq hα hlast)
      have hsum : ∑ i : Fin d, α i.castSucc + α (Fin.last d) = 2 * m := by
        rw [← Fin.sum_univ_castSucc, ← MultiIndex.degree_def, mem_multiIndicesEq.1 hα]
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin d, α i.castSucc ≠ 0)
      have hm0 : monomialSymbol α (appendCoord 0 1) = 0 := by
        rw [monomialSymbol_def]; exact Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
          (by simp [hi])
      simp [hm0]
    · exact fun hnot ↦ absurd (single_last_mem_multiIndicesEq d (2 * m)) hnot
  simpa [hnorm, hps] using h

theorem halfSpaceSymbolPoly_natDegree {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (halfSpaceSymbolPoly m c η μ).natDegree = 2 * m := by
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hc
  have hre := re_coeff_single_last_ge fun ξ ↦ hbound 0 (Set.mem_univ 0) ξ
  have hne : (halfSpaceSymbolPoly m c η μ).coeff (2 * m) ≠ 0 := by
    rw [halfSpaceSymbolPoly_coeff_two_mul hm]; intro h0; rw [h0, Complex.zero_re] at hre; linarith
  exact le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦
    halfSpaceSymbolPoly_coeff_of_gt c η μ hk) (Polynomial.le_natDegree_of_ne_zero hne)

theorem halfSpaceSymbolPoly_ne_zero {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    halfSpaceSymbolPoly m c η μ ≠ 0 := fun h0 ↦ by
  have hdeg := halfSpaceSymbolPoly_natDegree hm hc η μ; rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

theorem halfSpaceSymbolPoly_leadingCoeff {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (halfSpaceSymbolPoly m c η μ).leadingCoeff = c (Pi.single (Fin.last d) (2 * m)) := by
  rw [Polynomial.leadingCoeff, halfSpaceSymbolPoly_natDegree hm hc η μ,
    halfSpaceSymbolPoly_coeff_two_mul hm]

theorem halfSpaceSymbolPoly_eval_real_ne_zero {d m : ℕ} {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hpos : 0 < ‖η‖ ^ 2 + μ ^ 2) (τ : ℝ) :
    (halfSpaceSymbolPoly m c η μ).eval (τ : ℂ) ≠ 0 := by
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hc
  have hre : lam * (‖η‖ ^ 2 + τ ^ 2) ^ m + μ ^ (2 * m) ≤
      ((halfSpaceSymbolPoly m c η μ).eval (τ : ℂ)).re := by
    rw [halfSpaceSymbolPoly_eval_real, Complex.add_re]
    have h1 := hbound 0 (Set.mem_univ 0) (appendCoord η τ)
    rw [pow_mul, norm_sq_appendCoord] at h1
    have hre_mu : ((μ : ℂ) ^ (2 * m)).re = μ ^ (2 * m) := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre_mu]; linarith
  have hgt : 0 < lam * (‖η‖ ^ 2 + τ ^ 2) ^ m + μ ^ (2 * m) := by
    by_cases hη : 0 < ‖η‖ ^ 2
    · linarith [mul_pos hlam (pow_pos (by positivity : 0 < ‖η‖ ^ 2 + τ ^ 2) m),
        show (0 : ℝ) ≤ μ ^ (2 * m) by rw [pow_mul]; positivity]
    · have hμ2 : 0 < μ ^ 2 := by linarith [sq_nonneg ‖η‖]
      linarith [mul_nonneg hlam.le (pow_nonneg (by positivity : 0 ≤ ‖η‖ ^ 2 + τ ^ 2) m),
        show (0 : ℝ) < μ ^ (2 * m) by rw [pow_mul]; exact pow_pos hμ2 m]
  intro h0; rw [h0, Complex.zero_re] at hre; linarith

/-- Cauchy root bound for roots of `halfSpaceSymbolPoly` on bounded tangential frequency. -/
theorem norm_root_halfSpaceSymbolPoly_le {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    {lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      lam * ‖ξ‖ ^ (2 * m) ≤ (principalSymbol m (fun α _ ↦ c α) 0 ξ).re)
    {B : ℝ} (hB : 1 ≤ B) {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hη : ‖η‖ ≤ B) (hμ : |μ| ≤ B) {τ : ℂ} (hτ : (halfSpaceSymbolPoly m c η μ).eval τ = 0) :
    ‖τ‖ ≤ 1 + ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c α‖) * B ^ (2 * m) + B ^ (2 * m)) /
      lam := by
  by_cases h1 : ‖τ‖ ≤ 1
  · linarith [show (0 : ℝ) ≤ ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c α‖) * B ^ (2 * m) +
      B ^ (2 * m)) / lam by positivity]
  · push Not at h1
    set α₀ : MultiIndex (d + 1) := Pi.single (Fin.last d) (2 * m)
    have hα₀ := single_last_mem_multiIndicesEq d (2 * m)
    have hlc : lam ≤ ‖c α₀‖ := (re_coeff_single_last_ge hbound).trans (Complex.re_le_norm _)
    rw [halfSpaceSymbolPoly_eval, ← Finset.add_sum_erase _ _ hα₀] at hτ
    have hlead : c α₀ * τ ^ (2 * m) =
        -(∑ α ∈ (multiIndicesEq (d + 1) (2 * m)).erase α₀,
            c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * τ ^ (α (Fin.last d)) +
          (μ : ℂ) ^ (2 * m)) := by
      have hp1 : (∏ i : Fin d,
          (η i : ℂ) ^ ((Pi.single (Fin.last d) (2 * m) : MultiIndex (d + 1)) i.castSucc)) = 1 := by
        simp
      have hl1 : (Pi.single (Fin.last d) (2 * m) : MultiIndex (d + 1)) (Fin.last d) = 2 * m := by
        simp
      rw [hp1, mul_one, hl1, add_assoc] at hτ; exact eq_neg_of_add_eq_zero_left hτ
    have hle : lam * ‖τ‖ ^ (2 * m) ≤
        ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c α‖) * B ^ (2 * m) + B ^ (2 * m)) *
          ‖τ‖ ^ (2 * m - 1) := by
      refine (mul_le_mul_of_nonneg_right hlc (by positivity)).trans ?_
      rw [← norm_pow, ← norm_mul, hlead, norm_neg, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine (Finset.sum_le_sum fun α hα ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ by positivity)
        have hαm := Finset.mem_of_mem_erase hα
        have hlt : α (Fin.last d) ≤ 2 * m - 1 := by
          have := le_of_mem_multiIndicesEq_last hαm
          have hne1 : α (Fin.last d) ≠ 2 * m := fun heq ↦
            Finset.ne_of_mem_erase hα (eq_single_last_of_mem_multiIndicesEq hαm heq)
          omega
        rw [norm_mul, norm_mul, norm_prod, norm_pow]
        have hprod_le : ∏ i : Fin d, ‖(η i : ℂ) ^ (α i.castSucc)‖ ≤ B ^ (2 * m) := by
          calc ∏ i : Fin d, ‖(η i : ℂ) ^ (α i.castSucc)‖
              ≤ ∏ i : Fin d, B ^ (α i.castSucc) := by
                gcongr with i
                rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
                have hi : |η i| ≤ B :=
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η i| ≤ ‖η‖).trans hη
                exact pow_le_pow_left₀ (abs_nonneg _) hi _
            _ = B ^ (∑ i : Fin d, α i.castSucc) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ B ^ (2 * m) := pow_le_pow_right₀ hB (by
                have hs := mem_multiIndicesEq.1 hαm
                rw [MultiIndex.degree_def, Fin.sum_univ_castSucc] at hs; omega)
        have hpow_le : ‖τ‖ ^ (α (Fin.last d)) ≤ ‖τ‖ ^ (2 * m - 1) := pow_le_pow_right₀ h1.le hlt
        gcongr
      · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h1pow : (1 : ℝ) ≤ ‖τ‖ ^ (2 * m - 1) := one_le_pow₀ h1.le
        have hμp : |μ| ^ (2 * m) ≤ B ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hμ _
        nlinarith [show (0 : ℝ) ≤ B ^ (2 * m) by positivity]
    have hpow : ‖τ‖ ^ (2 * m) = ‖τ‖ * ‖τ‖ ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    rw [hpow, ← mul_assoc] at hle
    linarith [(le_div_iff₀' hlam).2 (le_of_mul_le_mul_right hle (pow_pos (by linarith) _))]

/-- Joint continuity of `(η, μ, τ) ↦ (halfSpaceSymbolPoly m c η μ).eval τ`. -/
theorem continuous_halfSpaceSymbolPoly_eval {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ) :
    Continuous (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (halfSpaceSymbolPoly m c p.1.1 p.1.2).eval p.2) := by
  have heq : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (halfSpaceSymbolPoly m c p.1.1 p.1.2).eval p.2) =
      fun p ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (∏ i : Fin d, (p.1.1 i : ℂ) ^ (α i.castSucc)) * p.2 ^ (α (Fin.last d)) +
        (p.1.2 : ℂ) ^ (2 * m) := funext fun p ↦ halfSpaceSymbolPoly_eval m c p.1.1 p.1.2 p.2
  rw [heq]; fun_prop

/-- The closed unit hemisphere `{(η, μ) : ‖η‖² + μ² = 1 ∧ 0 ≤ μ}` is compact. -/
theorem isCompact_unitHemisphere (d : ℕ) :
    IsCompact {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2} := by
  have hcl : IsClosed {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2} :=
    (isClosed_eq ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2))
      continuous_const).inter (isClosed_le continuous_const continuous_snd)
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hcl fun p ⟨h1, h2⟩ ↦ ⟨?_, ⟨h2, ?_⟩⟩
  · simp only [Metric.mem_closedBall, dist_zero_right]; nlinarith [sq_nonneg p.2, norm_nonneg p.1]
  · nlinarith [sq_nonneg ‖p.1‖]

/-- Uniform root bounds for `halfSpaceSymbolPoly` on the closed unit hemisphere
`{(η, μ) | ‖η‖ ^ 2 + μ ^ 2 = 1 ∧ 0 ≤ μ}`: all complex roots satisfy `‖τ‖ ≤ R₀` and
`c₀ ≤ |τ.im|`. -/
theorem exists_halfSpaceSymbolPoly_root_bounds {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    ∃ R₀ c₀ : ℝ, 0 < c₀ ∧ c₀ < R₀ ∧
      ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
        ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
        ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 →
          ‖τ‖ ≤ R₀ ∧ c₀ ≤ |τ.im| := by
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hc
  let R₀ : ℝ := 1 + ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c α‖) * 1 ^ (2 * m) +
    1 ^ (2 * m)) / lam
  have hR₀_pos : 0 < R₀ := by positivity
  have hnorm_le : ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      ‖η‖ ^ 2 + μ ^ 2 = 1 → ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 → ‖τ‖ ≤ R₀ :=
    fun η μ hS τ hτ ↦ norm_root_halfSpaceSymbolPoly_le hm hlam (fun ξ ↦ hbound 0 (Set.mem_univ 0) ξ)
      le_rfl (by nlinarith [sq_nonneg μ, norm_nonneg η])
      (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖η‖]) hτ
  let Z : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℂ) :=
    {p | (‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1 ∧ 0 ≤ p.1.2) ∧ ‖p.2‖ ≤ R₀ ∧
      (halfSpaceSymbolPoly m c p.1.1 p.1.2).eval p.2 = 0}
  have hZ_compact : IsCompact Z :=
    ((isCompact_unitHemisphere d).prod (isCompact_closedBall (0 : ℂ) R₀)).of_isClosed_subset
      ((((isClosed_eq ((continuous_norm.comp (continuous_fst.comp continuous_fst)).pow 2 |>.add
          ((continuous_snd.comp continuous_fst).pow 2)) continuous_const).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_fst))).inter
        ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
          (isClosed_eq (continuous_halfSpaceSymbolPoly_eval m c) continuous_const))))
      fun p ⟨h1, h2, _⟩ ↦ ⟨h1, by simpa [Metric.mem_closedBall] using h2⟩
  by_cases hne : Z.Nonempty
  · obtain ⟨p₀, hp₀Z, hp₀min⟩ := hZ_compact.exists_isMinOn hne
      (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)).continuousOn
    have hp₀_im_pos : 0 < |p₀.2.im| := by
      rw [abs_pos]; intro him0
      have h0 := hp₀Z.2.2
      rw [show p₀.2 = (p₀.2.re : ℂ) from Complex.ext rfl (by simp [him0])] at h0
      exact halfSpaceSymbolPoly_eval_real_ne_zero hc (by linarith [hp₀Z.1.1]) p₀.2.re h0
    let c₀ : ℝ := min |p₀.2.im| (R₀ / 2)
    refine ⟨R₀, c₀, lt_min hp₀_im_pos (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
    intro η μ hS hμ τ hτ
    have hτR := hnorm_le η μ hS τ hτ
    have hmin : |p₀.2.im| ≤ |τ.im| := hp₀min (show ((η, μ), τ) ∈ Z from ⟨⟨hS, hμ⟩, hτR, hτ⟩)
    exact ⟨hτR, (min_le_left _ _).trans hmin⟩
  · exact ⟨R₀, R₀ / 2, by linarith, by linarith, fun η μ hS hμ τ hτ ↦
      False.elim (hne ⟨((η, μ), τ), ⟨hS, hμ⟩, hnorm_le η μ hS τ hτ, hτ⟩)⟩

end HalfSpaceSymbol

/-! ### 2. Fixed Upper-Half-Plane Contour and Root Count `= m` -/

section ContourRootCount

/-- Center `i (R₀² + c₀²) / c₀` of the fixed upper-half-plane circle enclosing all upper-half-plane
roots with `‖τ‖ ≤ R₀` and `c₀ ≤ τ.im`. -/
def upperHalfPlaneCircleCenter (R₀ c₀ : ℝ) : ℂ :=
  (((R₀ ^ 2 + c₀ ^ 2) / c₀ : ℝ) : ℂ) * Complex.I

/-- Radius `(R₀² + c₀²) / c₀ - c₀ / 2` of the fixed upper-half-plane circle. -/
def upperHalfPlaneCircleRadius (R₀ c₀ : ℝ) : ℝ :=
  (R₀ ^ 2 + c₀ ^ 2) / c₀ - c₀ / 2

theorem upperHalfPlaneCircleCenter_def (R₀ c₀ : ℝ) :
    upperHalfPlaneCircleCenter R₀ c₀ = (((R₀ ^ 2 + c₀ ^ 2) / c₀ : ℝ) : ℂ) * Complex.I := by rfl

theorem upperHalfPlaneCircleRadius_def (R₀ c₀ : ℝ) :
    upperHalfPlaneCircleRadius R₀ c₀ = (R₀ ^ 2 + c₀ ^ 2) / c₀ - c₀ / 2 := by rfl

theorem upperHalfPlaneCircleRadius_pos {R₀ c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 < upperHalfPlaneCircleRadius R₀ c₀ := by
  rw [upperHalfPlaneCircleRadius_def]
  linarith [(le_div_iff₀ hc₀).2 (by nlinarith [sq_nonneg R₀] : c₀ * c₀ ≤ R₀ ^ 2 + c₀ ^ 2)]

theorem im_ge_of_mem_upperHalfPlaneClosedBall {R₀ c₀ : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (upperHalfPlaneCircleCenter R₀ c₀)
      (upperHalfPlaneCircleRadius R₀ c₀)) :
    c₀ / 2 ≤ z.im := by
  set Y : ℝ := (R₀ ^ 2 + c₀ ^ 2) / c₀
  rw [Metric.mem_closedBall, Complex.dist_eq, upperHalfPlaneCircleCenter_def,
    upperHalfPlaneCircleRadius_def] at hz
  have him : |z.im - Y| ≤ ‖z - (Y : ℂ) * Complex.I‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - (Y : ℂ) * Complex.I)
  linarith [(abs_le.1 (him.trans hz)).1]

theorem norm_le_of_mem_upperHalfPlaneSphere {R₀ c₀ : ℝ} (hc₀ : 0 < c₀) {z : ℂ}
    (hz : z ∈ Metric.sphere (upperHalfPlaneCircleCenter R₀ c₀)
      (upperHalfPlaneCircleRadius R₀ c₀)) :
    ‖z‖ ≤ 2 * ((R₀ ^ 2 + c₀ ^ 2) / c₀) := by
  set Y : ℝ := (R₀ ^ 2 + c₀ ^ 2) / c₀
  rw [Metric.mem_sphere, Complex.dist_eq, upperHalfPlaneCircleCenter_def,
    upperHalfPlaneCircleRadius_def] at hz
  have hY : 0 ≤ Y := div_nonneg (by positivity) hc₀.le
  calc ‖z‖ = ‖(z - (Y : ℂ) * Complex.I) + (Y : ℂ) * Complex.I‖ := by ring_nf
    _ ≤ ‖z - (Y : ℂ) * Complex.I‖ + ‖(Y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = (Y - c₀ / 2) + Y := by
        rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hY]
    _ ≤ 2 * Y := by linarith

theorem mem_upperHalfPlaneBall_of_bounds {R₀ c₀ : ℝ} (hc₀ : 0 < c₀) {τ : ℂ}
    (hnorm : ‖τ‖ ≤ R₀) (him : c₀ ≤ τ.im) :
    τ ∈ Metric.ball (upperHalfPlaneCircleCenter R₀ c₀) (upperHalfPlaneCircleRadius R₀ c₀) := by
  set Y : ℝ := (R₀ ^ 2 + c₀ ^ 2) / c₀
  rw [Metric.mem_ball, Complex.dist_eq, upperHalfPlaneCircleCenter_def,
    upperHalfPlaneCircleRadius_def]
  have hY : Y * c₀ = R₀ ^ 2 + c₀ ^ 2 := div_mul_cancel₀ _ hc₀.ne'
  have hY_pos : 0 < Y := div_pos (by positivity) hc₀
  have hR_pos : 0 < Y - c₀ / 2 := upperHalfPlaneCircleRadius_pos hc₀
  have h1 : ‖τ - (Y : ℂ) * Complex.I‖ ^ 2 = ‖τ‖ ^ 2 - 2 * Y * τ.im + Y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]; ring
  have h2 : ‖τ‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [norm_nonneg (τ - (Y : ℂ) * Complex.I)]

theorem notMem_upperHalfPlaneClosedBall_of_im_le_zero {R₀ c₀ : ℝ} (hc₀ : 0 < c₀) {τ : ℂ}
    (him : τ.im ≤ 0) :
    τ ∉ Metric.closedBall (upperHalfPlaneCircleCenter R₀ c₀)
      (upperHalfPlaneCircleRadius R₀ c₀) := fun hmem ↦ by
  linarith [im_ge_of_mem_upperHalfPlaneClosedBall hmem]

theorem exists_lower_bound_halfSpaceSymbolPoly_on_circle {d m : ℕ}
    {c : MultiIndex (d + 1) → ℂ} {R₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbounds : ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
      ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 → ‖τ‖ ≤ R₀ ∧ c₀ ≤ |τ.im|) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
        ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
        ∀ z ∈ Metric.sphere (upperHalfPlaneCircleCenter R₀ c₀)
          (upperHalfPlaneCircleRadius R₀ c₀),
          δ ≤ ‖(halfSpaceSymbolPoly m c η μ).eval z‖ := by
  let K : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℂ) :=
    {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2} ×ˢ
      Metric.sphere (upperHalfPlaneCircleCenter R₀ c₀) (upperHalfPlaneCircleRadius R₀ c₀)
  have hK_ne : K.Nonempty :=
    ⟨((0, 1), upperHalfPlaneCircleCenter R₀ c₀ + (upperHalfPlaneCircleRadius R₀ c₀ : ℂ)),
      ⟨by simp, zero_le_one⟩, by simp [abs_of_pos (upperHalfPlaneCircleRadius_pos hc₀)]⟩
  obtain ⟨p₀, hp₀K, hp₀min⟩ :=
    ((isCompact_unitHemisphere d).prod (isCompact_sphere _ _)).exists_isMinOn
    hK_ne (continuous_norm.comp (continuous_halfSpaceSymbolPoly_eval m c)).continuousOn
  have hpos : 0 < ‖(halfSpaceSymbolPoly m c p₀.1.1 p₀.1.2).eval p₀.2‖ := by
    rw [norm_pos_iff]; intro h0
    have ⟨hnorm, him_abs⟩ := hbounds p₀.1.1 p₀.1.2 hp₀K.1.1 hp₀K.1.2 p₀.2 h0
    have him_ge := im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hp₀K.2)
    have hball := mem_upperHalfPlaneBall_of_bounds hc₀ hnorm
      (by rwa [abs_of_pos (by linarith)] at him_abs)
    linarith [Metric.mem_ball.1 hball, Metric.mem_sphere.1 hp₀K.2]
  exact ⟨_, hpos, fun η μ hS hμ z hz ↦ hp₀min (show ((η, μ), z) ∈ K from ⟨⟨hS, hμ⟩, hz⟩)⟩

private lemma poly_deriv_div_eq_sum_inv_of_prod {a : ℂ} (s : Multiset ℂ)
    {z : ℂ} (hz : (Polynomial.C a * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval z ≠
      0) :
    (Polynomial.C a * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).derivative.eval z /
      (Polynomial.C a * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval z =
      (s.map fun r ↦ (z - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    set q := Polynomial.C a * (s.map fun w ↦ Polynomial.X - Polynomial.C w).prod
    have hprod : Polynomial.C a * ((r ::ₘ s).map fun w ↦ Polynomial.X - Polynomial.C w).prod =
        (Polynomial.X - Polynomial.C r) * q := by
          simp only [q, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hprod] at hz ⊢
    have hzr : z - r ≠ 0 := fun h0 ↦ hz (by simp [Polynomial.eval_mul, h0])
    have hqz : q.eval z ≠ 0 := fun h0 ↦ hz (by simp [Polynomial.eval_mul, h0])
    have hd : ((Polynomial.X - Polynomial.C r) * q).derivative.eval z =
        q.eval z + (z - r) * q.derivative.eval z := by
      simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
    have hev : ((Polynomial.X - Polynomial.C r) * q).eval z = (z - r) * q.eval z := by
      simp [Polynomial.eval_mul]
    rw [hd, hev, Multiset.map_cons, Multiset.sum_cons, ← ih hqz]; field_simp [hzr, hqz]

private lemma circleIntegral_multiset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Multiset ι) (f : ι → ℂ → E) {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), (s.map fun i ↦ f i z).sum) = (s.map fun i ↦ ∮ z in C(c, R), f i z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hs : ∀ i ∈ s, CircleIntegrable (f i) c R := fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi)
    have hsum_int : CircleIntegrable (fun z ↦ (s.map fun i ↦ f i z).sum) c R := by
      clear ih hf
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons b t iht =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (hs b (Multiset.mem_cons_self b t)).add
          (iht fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi))
    rw [circleIntegral.integral_add (hf a (Multiset.mem_cons_self a s)) hsum_int, ih hs]

/-- Contour integral of `z^k p'(z) / p(z)` over a root-free circle equals the sum of `k`-th
powers of roots of `p` inside the open disk. -/
theorem circleIntegral_pow_mul_deriv_div_eq_sum_roots {p : Polynomial ℂ} (hp : p ≠ 0)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hno : ∀ z ∈ Metric.sphere c R, p.eval z ≠ 0) (k : ℕ)
    [DecidablePred (· ∈ Metric.ball c R)] :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(c, R), z ^ k * (p.derivative.eval z / p.eval z) =
      ((p.roots.filter (· ∈ Metric.ball c R)).map (· ^ k)).sum := by
  classical
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hmul_sum : ∀ (z : ℂ) (s : Multiset ℂ),
      z ^ k * (s.map fun r ↦ (z - r)⁻¹).sum = (s.map fun r ↦ (z - r)⁻¹ * z ^ k).sum := fun z s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons r s ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]; ring
  have hcongr : ∮ z in C(c, R), z ^ k * (p.derivative.eval z / p.eval z) =
      ∮ z in C(c, R), (p.roots.map fun r ↦ (z - r)⁻¹ * z ^ k).sum := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hz' : (Polynomial.C p.leadingCoeff *
        (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval z ≠ 0 := by
      rw [hfac]; exact hno z hz
    have hdiv : p.derivative.eval z / p.eval z = (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
      conv_lhs => rw [← hfac]; exact poly_deriv_div_eq_sum_inv_of_prod p.roots hz'
    rw [hdiv, hmul_sum]
  rw [hcongr]
  have hint : ∀ r ∈ p.roots, CircleIntegrable (fun z ↦ (z - r)⁻¹ * z ^ k) c R := fun r hr ↦
    ContinuousOn.circleIntegrable hR.le <|
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz hzr ↦ by
        have hzeq : z = r := sub_eq_zero.1 hzr
        exact hno z hz (hzeq ▸ (Polynomial.mem_roots hp).1 hr)).mul (continuous_pow k).continuousOn
  rw [circleIntegral_multiset_sum p.roots (fun r z ↦ (z - r)⁻¹ * z ^ k) hint]
  have hterm : ∀ r ∈ p.roots,
      ∮ z in C(c, R), (z - r)⁻¹ * z ^ k =
        if r ∈ Metric.ball c R then (2 * Real.pi * Complex.I : ℂ) * r ^ k else 0 := by
    intro r hr
    by_cases hball : r ∈ Metric.ball c R
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hball h)]
      simpa [smul_eq_mul] using
        ((differentiable_pow k).differentiableOn (s :=
          Metric.closedBall c R)).circleIntegral_sub_inv_smul hball
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hball)]
      have hnotcl : r ∉ Metric.closedBall c R := fun hcl ↦ hno r (by
        rw [Metric.mem_sphere]
        linarith [Metric.mem_closedBall.1 hcl, not_lt.1 (Metric.mem_ball.not.1 hball)])
        ((Polynomial.mem_roots hp).1 hr)
      refine (DifferentiableOn.diffContOnCl ?_).circleIntegral_eq_zero hR.le
      rw [closure_ball c hR.ne']
      exact ((differentiableOn_id.sub (differentiableOn_const r)).inv fun z hz hzr ↦ by
        have hzeq : z = r := sub_eq_zero.1 hzr; exact hnotcl (hzeq ▸ hz)).mul
        (differentiable_pow k).differentiableOn
  have hsum_eq : (p.roots.map fun r ↦ ∮ z in C(c, R), (z - r)⁻¹ * z ^ k).sum =
      (2 * Real.pi * Complex.I : ℂ) * ((p.roots.filter (· ∈ Metric.ball c R)).map (· ^ k)).sum := by
    rw [Multiset.map_congr rfl hterm]; generalize p.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons r s ih =>
      by_cases hr : r ∈ Metric.ball c R
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos _ hr,
          ite_eq_left_iff.2 (fun h ↦ absurd hr h), ih, mul_add]
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg _ hr,
          ite_eq_right_iff.2 (fun h ↦ absurd h hr), ih, zero_add]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Homotopy invariance of the number of polynomial roots inside an open disk. -/
theorem card_roots_ball_eq_of_homotopy {P : ℝ → Polynomial ℂ} {cc : ℂ} {R : ℝ} (hR : 0 < R)
    (hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ 0)
    (hno : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere cc R, (P t).eval z ≠ 0)
    (hcont : ContinuousOn (fun p : ℝ × ℂ ↦ (P p.1).eval p.2) (Set.Icc 0 1 ×ˢ Metric.sphere cc R))
    (hcont' : ContinuousOn (fun p : ℝ × ℂ ↦ (P p.1).derivative.eval p.2)
      (Set.Icc 0 1 ×ˢ Metric.sphere cc R)) [DecidablePred (· ∈ Metric.ball cc R)] :
    ((P 1).roots.filter (· ∈ Metric.ball cc R)).card =
      ((P 0).roots.filter (· ∈ Metric.ball cc R)).card := by
  classical
  let N : ℝ → ℂ := fun t ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(cc, R), (P t).derivative.eval z / (P t).eval z
  have hN_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      N t = (((P t).roots.filter (· ∈ Metric.ball cc R)).card : ℂ) := fun t ht ↦ by
    have h := circleIntegral_pow_mul_deriv_div_eq_sum_roots (hP_ne t ht) hR (hno t ht) 0
    simpa only [pow_zero, one_mul, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one] using h
  let G : ℝ → ℝ → ℂ := fun t θ ↦ (circleMap 0 R θ * Complex.I) *
    ((P t).derivative.eval (circleMap cc R θ) / (P t).eval (circleMap cc R θ))
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    ContinuousOn.mul (by fun_prop) <| ContinuousOn.div
      (hcont'.comp
        (continuous_fst.prodMk ((continuous_circleMap cc R).comp continuous_snd)).continuousOn
        fun p ⟨ht, _⟩ ↦ ⟨ht, circleMap_mem_sphere cc hR.le p.2⟩)
      (hcont.comp
        (continuous_fst.prodMk ((continuous_circleMap cc R).comp continuous_snd)).continuousOn
        fun p ⟨ht, _⟩ ↦ ⟨ht, circleMap_mem_sphere cc hR.le p.2⟩)
      fun p ⟨ht, _⟩ ↦ hno p.1 ht (circleMap cc R p.2) (circleMap_mem_sphere cc hR.le p.2)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hre_cont : ContinuousOn (fun t ↦ (N t).re) (Set.Icc (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul ?_)
    have heq : (fun t ↦ ∮ z in C(cc, R), (P t).derivative.eval z / (P t).eval z) =
        fun t ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G t θ := funext fun t ↦ by
      rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by simp [G, deriv_circleMap]
    rw [heq]
    refine continuousOn_of_dominated (bound := fun _ ↦ B)
      (fun t ht ↦ ((hG.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
        ⟨ht, hθ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
                     exact hB (t, θ) ⟨ht, Set.Ioc_subset_Icc_self hθ⟩)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hθ⟩)
  have hnat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℕ, (N t).re = n := fun t ht ↦
    ⟨((P t).roots.filter (· ∈ Metric.ball cc R)).card, by rw [hN_eq t ht]; simp⟩
  have hconst : (N 1).re = (N 0).re := by
    obtain ⟨n0, hn0⟩ := hnat 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨n1, hn1⟩ := hnat 1 ⟨zero_le_one, le_rfl⟩
    by_contra hne
    have hno_half : ∀ k : ℕ, ¬ ∃ t ∈ Set.Icc (0 : ℝ) 1, (N t).re = (k : ℝ) + 1 / 2 := by
      rintro k ⟨t, ht, htk⟩; obtain ⟨n, hn⟩ := hnat t ht
      rcases le_or_gt n k with hle | hgt
      · have : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hle; linarith
      · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
    · have hle' : (n0 : ℝ) + 1 ≤ (n1 : ℝ) := by
        exact_mod_cast Nat.cast_lt.1 (by rw [← hn0, ← hn1]; exact hlt)
      exact hno_half n0 (intermediate_value_Icc zero_le_one hre_cont ⟨by linarith, by linarith⟩)
    · have hle' : (n1 : ℝ) + 1 ≤ (n0 : ℝ) := by
        exact_mod_cast Nat.cast_lt.1 (by rw [← hn0, ← hn1]; exact hgt)
      exact hno_half n1 (intermediate_value_Icc' zero_le_one hre_cont ⟨by linarith, by linarith⟩)
  rw [hN_eq 1 ⟨zero_le_one, le_rfl⟩, hN_eq 0 ⟨le_rfl, zero_le_one⟩] at hconst
  exact Nat.cast_injective (by simpa only [Complex.natCast_re] using hconst)

private lemma card_upperRoots_of_symbol_norm_pow {d m : ℕ} (hm : 1 ≤ m)
    {c₀ : MultiIndex (d + 1) → ℂ}
    (hsym : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      principalSymbol m (fun α _ ↦ c₀ α) 0 ξ = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ))
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hS : ‖η‖ ^ 2 + μ ^ 2 = 1) :
    ((halfSpaceSymbolPoly m c₀ η μ).roots.filter fun r : ℂ ↦ 0 < r.im).card = m := by
  have hc0 : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c₀ α) :=
    (isStronglyEllipticOn_def _ _ _).2 ⟨1, one_pos, fun x _ ξ ↦ by
      rw [show principalSymbol m (fun α _ ↦ c₀ α) x ξ = principalSymbol m (fun α _ ↦ c₀ α) 0 ξ by
        simp only [principalSymbol_def], hsym ξ, Complex.ofReal_re, one_mul]⟩
  set p := halfSpaceSymbolPoly m c₀ η μ
  set q : Polynomial ℂ :=
    (Polynomial.C ((‖η‖ ^ 2 : ℝ) : ℂ) + Polynomial.X ^ 2) ^ m + Polynomial.C ((μ : ℂ) ^ (2 * m))
  have hpq : p = q := sub_eq_zero.1 <| by_contra fun hne ↦ by
    have hreal : ∀ τ : ℝ, (p - q).eval (τ : ℂ) = 0 := fun τ ↦ by
      rw [Polynomial.eval_sub, sub_eq_zero, halfSpaceSymbolPoly_eval_real, hsym, pow_mul,
        norm_sq_appendCoord]; simp [q]
    have hinf : ({z : ℂ | (p - q).eval z = 0}).Infinite :=
      Set.Infinite.mono (s := Set.range (Complex.ofReal : ℝ → ℂ))
        (fun z ⟨τ, hτ⟩ ↦ hτ ▸ hreal τ)
        (Set.infinite_range_of_injective Complex.ofReal_injective)
    have hset : {z : ℂ | (p - q).eval z = 0} = ((p - q).roots.toFinset : Set ℂ) := by
      ext z; simp [Polynomial.mem_roots hne]
    rw [hset] at hinf
    exact hinf (Finset.finite_toSet _)
  have hp_ne : p ≠ 0 := halfSpaceSymbolPoly_ne_zero hm hc0 η μ
  have hp_deg : p.natDegree = 2 * m := halfSpaceSymbolPoly_natDegree hm hc0 η μ
  have hcards : p.roots.card = 2 * m := by
    rw [← hp_deg]; exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hlc : p.leadingCoeff = 1 := by
    have hmon0 : (Polynomial.C ((‖η‖ ^ 2 : ℝ) : ℂ) + Polynomial.X ^ 2).Monic := by
      rw [add_comm]
      exact (Polynomial.monic_X_pow 2).add_of_left
        (Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; norm_num))
    have hmon1 : ((Polynomial.C ((‖η‖ ^ 2 : ℝ) : ℂ) + Polynomial.X ^ 2) ^ m).Monic :=
      hmon0.pow m
    have hmon : p.Monic := by
      rw [hpq]; refine hmon1.add_of_left (Polynomial.degree_C_le.trans_lt ?_)
      rw [Polynomial.degree_eq_natDegree hmon1.ne_zero, Polynomial.natDegree_pow,
        Polynomial.natDegree_add_eq_right_of_natDegree_lt]
      · rw [Polynomial.natDegree_X_pow]; norm_cast; omega
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num
    exact hmon.leadingCoeff
  have hneg_roots : p.roots.map Neg.neg = p.roots := by
    have hfac : (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod = p := by
      simpa [hlc] using
        Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcards.trans hp_deg.symm)
    have heven : p.comp (-Polynomial.X) = p := by
      rw [hpq]; simp [q, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.C_comp,
        Polynomial.X_comp]
    have hcomp : ((p.roots.map Neg.neg).map fun r ↦ Polynomial.X - Polynomial.C r).prod = p := by
      have h1 := congrArg (fun r ↦ r.comp (-Polynomial.X)) hfac
      rw [heven, Polynomial.multiset_prod_comp] at h1
      have h2 : ((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).map
          fun q ↦ q.comp (-Polynomial.X)) =
          (p.roots.map fun r ↦ (-1 : Polynomial ℂ) * (Polynomial.X - Polynomial.C (-r))) := by
        rw [Multiset.map_map]; refine Multiset.map_congr rfl fun r _ ↦ ?_
        simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          map_neg]; ring
      rw [h2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcards,
        pow_mul, neg_one_sq, one_pow, one_mul] at h1
      simpa [Multiset.map_map] using h1
    have hroots := congrArg Polynomial.roots hcomp
    rwa [Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hno_real : ∀ r ∈ p.roots, r.im ≠ 0 := fun r hr him0 ↦ by
    have hreal : r = (r.re : ℂ) := Complex.ext rfl (by simp [him0])
    exact halfSpaceSymbolPoly_eval_real_ne_zero hc0 (η := η) (μ := μ) (by linarith) r.re
      (by rw [← hreal]; exact (Polynomial.mem_roots hp_ne).1 hr)
  set U := p.roots.filter (fun r : ℂ ↦ 0 < r.im)
  set L := p.roots.filter (fun r : ℂ ↦ r.im < 0)
  have hUL : U.card = L.card := by
    have hL : L = U.map Neg.neg := by
      calc L = (p.roots.map Neg.neg).filter (fun r : ℂ ↦ r.im < 0) := by rw [hneg_roots]
        _ = (p.roots.filter (fun r : ℂ ↦ (-r).im < 0)).map Neg.neg := by
          rw [Multiset.filter_map]; rfl
        _ = U.map Neg.neg := congrArg (Multiset.map Neg.neg)
              (Multiset.filter_congr fun r _ ↦ by simp [Complex.neg_im])
    rw [hL, Multiset.card_map]
  have hpart : p.roots.card = U.card + L.card := by
    have h1 := congrArg Multiset.card (Multiset.filter_add_not (fun r : ℂ ↦ 0 < r.im) p.roots).symm
    rw [Multiset.card_add] at h1; rw [h1]; congr 1
    exact congrArg Multiset.card (Multiset.filter_congr fun r hr ↦
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.1 h) (hno_real r hr), fun h ↦ not_lt.2 h.le⟩)
  omega

/-- Every strongly elliptic half-space symbol polynomial on the unit sphere has exactly `m` roots
(counting multiplicity) in the open upper half-plane. -/
theorem card_upperRoots_halfSpaceSymbolPoly {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hS : ‖η‖ ^ 2 + μ ^ 2 = 1) :
    ((halfSpaceSymbolPoly m c η μ).roots.filter fun r : ℂ ↦ 0 < r.im).card = m := by
  classical
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hc
  obtain ⟨a₀, _, ha₀_sym⟩ := exists_isStronglyEllipticOn_univ (d + 1) m
  let c₀ : MultiIndex (d + 1) → ℂ := fun α ↦ a₀ α 0
  have hc₀_sym : ∀ ξ, principalSymbol m (fun α _ ↦ c₀ α) 0 ξ = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) :=
    fun ξ ↦ by simpa only [principalSymbol_def, c₀] using ha₀_sym 0 ξ
  let lam0 : ℝ := min 1 lam
  have hlam0 : 0 < lam0 := lt_min one_pos hlam
  let c_hom : ℝ → MultiIndex (d + 1) → ℂ := fun t α ↦
    ((1 - t : ℝ) : ℂ) * c₀ α + (t : ℂ) * c α
  have hhom_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x ξ : EuclideanSpace ℝ (Fin (d + 1))),
      lam0 * ‖ξ‖ ^ (2 * m) ≤ (principalSymbol m (fun α _ ↦ c_hom t α) x ξ).re := by
    intro t ⟨ht0, ht1⟩ x ξ
    have hps : principalSymbol m (fun α _ ↦ c_hom t α) x ξ =
        ((1 - t : ℝ) : ℂ) * ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) +
          (t : ℂ) * principalSymbol m (fun α _ ↦ c α) 0 ξ := by
      rw [← hc₀_sym ξ, principalSymbol_def, principalSymbol_def, principalSymbol_def,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [c_hom]; ring
    rw [hps, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have h1 := hbound 0 (Set.mem_univ 0) ξ
    have hnn : 0 ≤ ‖ξ‖ ^ (2 * m) := by positivity
    have h2 := mul_le_mul_of_nonneg_right (min_le_left 1 lam) hnn
    have h3 := mul_le_mul_of_nonneg_right (min_le_right 1 lam) hnn
    nlinarith
  have hhom_ell : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsStronglyEllipticOn Set.univ m (fun α _ ↦ c_hom t α) := fun t ht ↦
    (isStronglyEllipticOn_def _ _ _).2 ⟨lam0, hlam0, fun x _ ↦ hhom_bound t ht x⟩
  let M0 : ℝ := ∑ α ∈ multiIndicesEq (d + 1) (2 * m), (‖c₀ α‖ + ‖c α‖)
  let R₀ : ℝ := 1 + (M0 * 1 ^ (2 * m) + 1 ^ (2 * m)) / lam0
  have hR₀_pos : 0 < R₀ := by positivity
  have hroot_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ τ : ℂ,
      (halfSpaceSymbolPoly m (c_hom t) η μ).eval τ = 0 → ‖τ‖ ≤ R₀ := fun t ht τ hτ ↦ by
    have hnorm := norm_root_halfSpaceSymbolPoly_le hm hlam0 (hhom_bound t ht 0) le_rfl
      (by nlinarith [sq_nonneg μ, norm_nonneg η])
      (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖η‖]) hτ
    have hM : ∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c_hom t α‖ ≤ M0 :=
      Finset.sum_le_sum fun α _ ↦ by
        have ha1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        have ha2 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        calc ‖c_hom t α‖ ≤ ‖((1 - t : ℝ) : ℂ) * c₀ α‖ + ‖(t : ℂ) * c α‖ := norm_add_le _ _
          _ = |1 - t| * ‖c₀ α‖ + |t| * ‖c α‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
          _ ≤ 1 * ‖c₀ α‖ + 1 * ‖c α‖ := by gcongr
          _ = ‖c₀ α‖ + ‖c α‖ := by ring
    have hdiv : ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c_hom t α‖) * 1 ^ (2 * m) +
        1 ^ (2 * m)) / lam0 ≤ (M0 * 1 ^ (2 * m) + 1 ^ (2 * m)) / lam0 := by gcongr
    linarith
  have hcont_hom : Continuous (fun p : ℝ × ℂ ↦ (halfSpaceSymbolPoly m (c_hom p.1) η μ).eval p.2)
    := by
    have heq : (fun p : ℝ × ℂ ↦ (halfSpaceSymbolPoly m (c_hom p.1) η μ).eval p.2) =
        fun p ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          (((1 - p.1 : ℝ) : ℂ) * c₀ α + (p.1 : ℂ) * c α) *
            (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * p.2 ^ (α (Fin.last d)) +
          (μ : ℂ) ^ (2 * m) := funext fun p ↦ halfSpaceSymbolPoly_eval m (c_hom p.1) η μ p.2
    rw [heq]; fun_prop
  have hcont_deriv : Continuous (fun p : ℝ × ℂ ↦
      (halfSpaceSymbolPoly m (c_hom p.1) η μ).derivative.eval p.2) := by
    have heq : (fun p : ℝ × ℂ ↦ (halfSpaceSymbolPoly m (c_hom p.1) η μ).derivative.eval p.2) =
        fun p ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          (((1 - p.1 : ℝ) : ℂ) * c₀ α + (p.1 : ℂ) * c α) *
            (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
            ((α (Fin.last d) : ℂ) * p.2 ^ (α (Fin.last d) - 1)) :=
      funext fun p ↦ halfSpaceSymbolPoly_derivative_eval m (c_hom p.1) η μ p.2
    rw [heq]; fun_prop
  let Z : Set (ℝ × ℂ) := {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ R₀ ∧
    (halfSpaceSymbolPoly m (c_hom p.1) η μ).eval p.2 = 0}
  have hZ_compact : IsCompact Z :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R₀)).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter <|
        (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
          (isClosed_eq hcont_hom continuous_const))
      fun p ⟨h1, h2, _⟩ ↦ ⟨h1, by simpa [Metric.mem_closedBall] using h2⟩
  have hZ_ne : Z.Nonempty := by
    have h0ell := hhom_ell 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (halfSpaceSymbolPoly m (c_hom 0) η μ) (by
      rw [Polynomial.degree_eq_natDegree (halfSpaceSymbolPoly_ne_zero hm h0ell η μ),
        halfSpaceSymbolPoly_natDegree hm h0ell η μ]; norm_cast; omega)
    exact ⟨(0, τ), ⟨le_rfl, zero_le_one⟩, hroot_norm 0 ⟨le_rfl, zero_le_one⟩ τ hτ, hτ⟩
  obtain ⟨p₀, hp₀Z, hp₀min⟩ := hZ_compact.exists_isMinOn hZ_ne
    (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)).continuousOn
  have hp₀_pos : 0 < |p₀.2.im| := by
    rw [abs_pos]; intro him0
    have h0 := hp₀Z.2.2
    rw [show p₀.2 = (p₀.2.re : ℂ) from Complex.ext rfl (by simp [him0])] at h0
    exact halfSpaceSymbolPoly_eval_real_ne_zero (hhom_ell p₀.1 hp₀Z.1) (by linarith) p₀.2.re h0
  let r₀ : ℝ := min |p₀.2.im| (R₀ / 2)
  have hr₀ : 0 < r₀ := lt_min hp₀_pos (by linarith)
  set cc := upperHalfPlaneCircleCenter R₀ r₀
  set R := upperHalfPlaneCircleRadius R₀ r₀
  have hno_circle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere cc R,
      (halfSpaceSymbolPoly m (c_hom t) η μ).eval z ≠ 0 := fun t ht z hz h0 ↦ by
    have hnr := hroot_norm t ht z h0
    have him_ge := im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hz)
    have hmin : |p₀.2.im| ≤ |z.im| := hp₀min (show (t, z) ∈ Z from ⟨ht, hnr, h0⟩)
    have him_abs : r₀ ≤ |z.im| := (min_le_left _ _).trans hmin
    have hball := mem_upperHalfPlaneBall_of_bounds hr₀ hnr
      (by rwa [abs_of_pos (by linarith)] at him_abs)
    linarith [Metric.mem_ball.1 hball, Metric.mem_sphere.1 hz]
  have hfilter_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (halfSpaceSymbolPoly m (c_hom t) η μ).roots.filter (fun r : ℂ ↦ 0 < r.im) =
        (halfSpaceSymbolPoly m (c_hom t) η μ).roots.filter (· ∈ Metric.ball cc R) := fun t ht ↦ by
    refine Multiset.filter_congr fun r hr ↦ ?_
    have h0 : (halfSpaceSymbolPoly m (c_hom t) η μ).eval r = 0 :=
      (Polynomial.mem_roots (halfSpaceSymbolPoly_ne_zero hm (hhom_ell t ht) η μ)).1 hr
    have hnr := hroot_norm t ht r h0
    have hmin : |p₀.2.im| ≤ |r.im| := hp₀min (show (t, r) ∈ Z from ⟨ht, hnr, h0⟩)
    have him_abs : r₀ ≤ |r.im| := (min_le_left _ _).trans hmin
    exact ⟨fun hpos ↦ mem_upperHalfPlaneBall_of_bounds hr₀ hnr
        (by rwa [abs_of_pos hpos] at him_abs),
      fun hball ↦ by
        linarith [im_ge_of_mem_upperHalfPlaneClosedBall (Metric.ball_subset_closedBall hball)]⟩
  have hcard := card_roots_ball_eq_of_homotopy (P := fun t ↦ halfSpaceSymbolPoly m (c_hom t) η μ)
    (upperHalfPlaneCircleRadius_pos hr₀)
    (fun t ht ↦ halfSpaceSymbolPoly_ne_zero hm (hhom_ell t ht) η μ)
    hno_circle hcont_hom.continuousOn hcont_deriv.continuousOn
  have hc1 : c_hom 1 = c := funext fun α ↦ by simp [c_hom]
  have hc0 : c_hom 0 = c₀ := funext fun α ↦ by simp [c_hom]
  rw [← hfilter_eq 1 ⟨zero_le_one, le_rfl⟩, ← hfilter_eq 0 ⟨le_rfl, zero_le_one⟩, hc1, hc0] at hcard
  exact hcard.trans (card_upperRoots_of_symbol_norm_pow hm hc₀_sym hS)

end ContourRootCount


end HigherOrderElliptic

end
