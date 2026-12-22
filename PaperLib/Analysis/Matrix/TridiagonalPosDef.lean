/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Positive Definiteness of Real Symmetric Tridiagonal Matrices

This module establishes the Anđelić–da Fonseca positive definiteness criterion for real symmetric
tridiagonal matrices `Matrix.symTridiag`, via an exact telescoping trigonometric decomposition of
the quadratic form, together with cosine-free and low-dimensional exact criteria and a sharpness
witness at equality.

## Main declarations

- **Tridiagonal quadratic form**: `Matrix.symTridiag_quadraticForm_eq_sum`.
- **Telescoping trigonometric weights**: `Matrix.adfWeight`, `Matrix.adfWeight_def`,
  `Matrix.adfWeight_zero`, `Matrix.adfWeight_last`, `Matrix.adfWeight_pos`,
  `Matrix.one_sub_adfWeight_eq`, `Matrix.one_sub_adfWeight_pos`,
  `Matrix.adfWeight_mul_one_sub_adfWeight`, `Matrix.symTridiag_quadraticForm_eq_weighted_sum`.
- **Anđelić–da Fonseca criterion and specializations**:
  `Matrix.posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt`,
  `Matrix.posDef_symTridiag_of_sq_lt_quarter_div_cos_sq`,
  `Matrix.posDef_symTridiag_of_four_mul_sq_lt`,
  `Matrix.posDef_symTridiag_fin_one_iff`,
  `Matrix.posDef_symTridiag_fin_two_iff`.
- **Sharpness witness**: `Matrix.sharpness_symTridiag_fin_two_cos_eq`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Quadratic Form Expansion of Symmetric Tridiagonal Matrices -/

section QuadraticForm

private lemma sum_succ_indicator_eq (N : ℕ) (f : Fin (N - 1) → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      if h : i.val + 1 = j.val then f ⟨i.val, by omega⟩ else 0) =
      ∑ k : Fin (N - 1), f k := by
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, if h : i.val + 1 = j.val then f ⟨i.val, by omega⟩ else 0) =
        if hi : i.val + 1 < N then f ⟨i.val, by omega⟩ else 0 := fun i ↦ by
    by_cases hi : i.val + 1 < N
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · simp
      · intro j _ hne
        have hval : i.val + 1 ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hval]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : i.val + 1 ≠ j.val := by omega
      simp [hval]
  simp_rw [hrow]
  cases N with
  | zero => simp
  | succ n => rw [Fin.sum_univ_castSucc]; simp

/-- Quadratic form of a real symmetric tridiagonal matrix `symTridiag N a b` evaluated on
`x : Fin N → ℝ`. -/
theorem symTridiag_quadraticForm_eq_sum {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (x : Fin N → ℝ) :
    x ⬝ᵥ (symTridiag N a b) *ᵥ x =
      (∑ k : Fin N, a k * x k ^ 2) +
        ∑ k : Fin (N - 1), 2 * b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ := by
  have hterm : ∀ i j : Fin N,
      x i * (symTridiag N a b i j * x j) =
        (if j = i then a i * x i ^ 2 else 0) +
          (if h1 : j.val + 1 = i.val then
            b ⟨j.val, by omega⟩ * x ⟨j.val, by omega⟩ * x ⟨j.val + 1, by omega⟩ else 0) +
          (if h2 : i.val + 1 = j.val then
            b ⟨i.val, by omega⟩ * x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ else 0) := by
    intro i j
    by_cases hij : j = i
    · subst hij
      simp [symTridiag_apply_self]
      ring
    · by_cases h1 : j.val + 1 = i.val
      · have h2 : i.val + 1 ≠ j.val := by omega
        have hpred := symTridiag_pred a b ⟨j.val, by omega⟩
        have hi_eq : (⟨j.val + 1, by omega⟩ : Fin N) = i := Fin.ext h1
        rw [hi_eq] at hpred
        have hj_eq : (⟨j.val, by omega⟩ : Fin N) = j := rfl
        simp only [hij, ↓reduceIte, h1, ↓reduceDIte, h2, hpred, hj_eq]
        ring
      · by_cases h2 : i.val + 1 = j.val
        · have hsucc := symTridiag_succ a b ⟨i.val, by omega⟩
          have hj_eq : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext h2
          rw [hj_eq] at hsucc
          have hi_eq : (⟨i.val, by omega⟩ : Fin N) = i := rfl
          simp only [hij, ↓reduceIte, h1, ↓reduceDIte, h2, hsucc, hi_eq]
          ring
        · have hz := symTridiag_eq_zero_of_dist_gt_one a b (Ne.symm hij) h2 h1
          simp [hij, h1, h2, hz]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, if j = i then a i * x i ^ 2 else 0) =
      ∑ k : Fin N, a k * x k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite_eq']
  have hsub : (∑ i : Fin N, ∑ j : Fin N,
      if h1 : j.val + 1 = i.val then
        b ⟨j.val, by omega⟩ * x ⟨j.val, by omega⟩ * x ⟨j.val + 1, by omega⟩ else 0) =
      ∑ k : Fin (N - 1), b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ := by
    rw [Finset.sum_comm]
    exact sum_succ_indicator_eq N fun k ↦ b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩
  have hsup : (∑ i : Fin N, ∑ j : Fin N,
      if h2 : i.val + 1 = j.val then
        b ⟨i.val, by omega⟩ * x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ else 0) =
      ∑ k : Fin (N - 1), b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ :=
    sum_succ_indicator_eq N fun k ↦ b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩
  rw [hdiag, hsub, hsup, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end QuadraticForm

/-! ### 2. Telescoping Trigonometric Weights -/

section TrigWeights

/-- Telescoping trigonometric weights `α_k` for the Anđelić–da Fonseca criterion:
for `2 ≤ N` and `θ = π / (N + 1)`,
`adfWeight N k = sin ((k + 2) * θ) / (2 * cos θ * sin ((k + 1) * θ))`. -/
noncomputable def adfWeight (N k : ℕ) : ℝ :=
  let θ : ℝ := Real.pi / ((N : ℝ) + 1)
  Real.sin (((k : ℝ) + 2) * θ) / (2 * Real.cos θ * Real.sin (((k : ℝ) + 1) * θ))

/-- Definitional expansion of `Matrix.adfWeight`. -/
theorem adfWeight_def (N k : ℕ) :
    adfWeight N k =
      Real.sin (((k : ℝ) + 2) * (Real.pi / ((N : ℝ) + 1))) /
        (2 * Real.cos (Real.pi / ((N : ℝ) + 1)) *
          Real.sin (((k : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)))) := rfl

private lemma adfAngle_pos (N : ℕ) : 0 < Real.pi / ((N : ℝ) + 1) := by positivity

private lemma adfAngle_lt_pi_div_two {N : ℕ} (hN : 2 ≤ N) :
    Real.pi / ((N : ℝ) + 1) < Real.pi / 2 := by
  have h2 : (2 : ℝ) < (N : ℝ) + 1 := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two h2

private lemma cos_adfAngle_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.cos (Real.pi / ((N : ℝ) + 1)) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [adfAngle_pos N, Real.pi_pos], adfAngle_lt_pi_div_two hN⟩

private lemma sin_mul_adfAngle_pos {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    0 < Real.sin ((m : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_lt : (m : ℝ) < (N : ℝ) + 1 := by
    have hmn : (m : ℝ) ≤ N := by exact_mod_cast hmN
    linarith
  have hpos : 0 < (m : ℝ) * (Real.pi / ((N : ℝ) + 1)) := mul_pos hm_pos (adfAngle_pos N)
  have hlt : (m : ℝ) * (Real.pi / ((N : ℝ) + 1)) < Real.pi := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- Initial telescoping trigonometric weight `adfWeight N 0 = 1` for `2 ≤ N`. -/
@[simp] theorem adfWeight_zero {N : ℕ} (hN : 2 ≤ N) : adfWeight N 0 = 1 := by
  rw [adfWeight_def]
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hcos : Real.cos θ ≠ 0 := (cos_adfAngle_pos hN).ne'
  have hsin : Real.sin θ ≠ 0 := by
    simpa using (sin_mul_adfAngle_pos (N := N) (m := 1) le_rfl (by omega)).ne'
  simp only [Nat.cast_zero, zero_add, one_mul, Real.sin_two_mul]
  field_simp

/-- Terminal telescoping trigonometric weight `adfWeight N (N - 1) = 0` for `2 ≤ N`. -/
@[simp] theorem adfWeight_last {N : ℕ} (hN : 2 ≤ N) : adfWeight N (N - 1) = 0 := by
  rw [adfWeight_def]
  have h1 : 1 ≤ N := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [hcast, mul_div_cancel₀ _ (by positivity : ((N : ℝ) + 1) ≠ 0), Real.sin_pi, zero_div]

/-- Positivity of `adfWeight N k` for `2 ≤ N` and `k + 1 < N`. -/
theorem adfWeight_pos {N k : ℕ} (hN : 2 ≤ N) (hk : k + 1 < N) : 0 < adfWeight N k := by
  rw [adfWeight_def]
  have hsin1 : 0 < Real.sin (((k : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      sin_mul_adfAngle_pos (N := N) (m := k + 1) (by omega) (by omega)
  have hsin2 : 0 < Real.sin (((k : ℝ) + 2) * (Real.pi / ((N : ℝ) + 1))) := by
    simpa [Nat.cast_add] using
      sin_mul_adfAngle_pos (N := N) (m := k + 2) (by omega) (by omega)
  exact div_pos hsin2 (mul_pos (mul_pos two_pos (cos_adfAngle_pos hN)) hsin1)

/-- Closed-form identity for `1 - adfWeight N (k + 1)` when `2 ≤ N` and `k + 1 < N`. -/
theorem one_sub_adfWeight_eq {N k : ℕ} (hN : 2 ≤ N) (hk : k + 1 < N) :
    1 - adfWeight N (k + 1) =
      Real.sin (((k : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1))) /
        (2 * Real.cos (Real.pi / ((N : ℝ) + 1)) *
          Real.sin (((k : ℝ) + 2) * (Real.pi / ((N : ℝ) + 1)))) := by
  rw [adfWeight_def]
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hcos : Real.cos θ ≠ 0 := (cos_adfAngle_pos hN).ne'
  have hsin2 : Real.sin (((k : ℝ) + 2) * θ) ≠ 0 := by
    simpa [Nat.cast_add] using
      (sin_mul_adfAngle_pos (N := N) (m := k + 2) (by omega) (by omega)).ne'
  have hadd :
      Real.sin (((k : ℝ) + 3) * θ) + Real.sin (((k : ℝ) + 1) * θ) =
        2 * Real.cos θ * Real.sin (((k : ℝ) + 2) * θ) := by
    have h1 : ((k : ℝ) + 3) * θ = ((k : ℝ) + 2) * θ + θ := by ring
    have h2 : ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hcast1 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hden : 2 * Real.cos θ * Real.sin (((k : ℝ) + 2) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hcos) hsin2
  rw [hcast1, hcast2, one_sub_div hden]
  congr 1
  linarith

/-- Positivity of `1 - adfWeight N (k + 1)` for `2 ≤ N` and `k + 1 < N`. -/
theorem one_sub_adfWeight_pos {N k : ℕ} (hN : 2 ≤ N) (hk : k + 1 < N) :
    0 < 1 - adfWeight N (k + 1) := by
  rw [one_sub_adfWeight_eq hN hk]
  have hsin1 : 0 < Real.sin (((k : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      sin_mul_adfAngle_pos (N := N) (m := k + 1) (by omega) (by omega)
  have hsin2 : 0 < Real.sin (((k : ℝ) + 2) * (Real.pi / ((N : ℝ) + 1))) := by
    simpa [Nat.cast_add] using
      sin_mul_adfAngle_pos (N := N) (m := k + 2) (by omega) (by omega)
  exact div_pos hsin1 (mul_pos (mul_pos two_pos (cos_adfAngle_pos hN)) hsin2)

/-- Product identity `adfWeight N k * (1 - adfWeight N (k + 1)) = (4 * cos^2 (π / (N + 1)))⁻¹`
for `2 ≤ N` and `k + 1 < N`. -/
theorem adfWeight_mul_one_sub_adfWeight {N k : ℕ} (hN : 2 ≤ N) (hk : k + 1 < N) :
    adfWeight N k * (1 - adfWeight N (k + 1)) =
      (4 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2)⁻¹ := by
  rw [adfWeight_def, one_sub_adfWeight_eq hN hk]
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hcos : Real.cos θ ≠ 0 := (cos_adfAngle_pos hN).ne'
  have hsin1 : Real.sin (((k : ℝ) + 1) * θ) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (sin_mul_adfAngle_pos (N := N) (m := k + 1) (by omega) (by omega)).ne'
  have hsin2 : Real.sin (((k : ℝ) + 2) * θ) ≠ 0 := by
    simpa [Nat.cast_add] using
      (sin_mul_adfAngle_pos (N := N) (m := k + 2) (by omega) (by omega)).ne'
  have hden1 : 2 * Real.cos θ * Real.sin (((k : ℝ) + 1) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hcos) hsin1
  have hden2 : 2 * Real.cos θ * Real.sin (((k : ℝ) + 2) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hcos) hsin2
  have hden3 : 4 * Real.cos θ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos)
  rw [inv_eq_one_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
  ring

/-- Telescoping weighted quadratic form identity for `2 ≤ N`:
`⟨x, symTridiag N a b x⟩` equals the sum of `2 × 2` blocks weighted by `adfWeight`. -/
theorem symTridiag_quadraticForm_eq_weighted_sum {N : ℕ} (hN : 2 ≤ N)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (symTridiag N a b) *ᵥ x =
      ∑ k : Fin (N - 1),
        (adfWeight N k * a ⟨k.val, by omega⟩ * x ⟨k.val, by omega⟩ ^ 2 +
          2 * b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ +
          (1 - adfWeight N (k.val + 1)) * a ⟨k.val + 1, by omega⟩ * x ⟨k.val +
              1, by omega⟩ ^ 2) := by
  rw [symTridiag_quadraticForm_eq_sum]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let f : Fin (n + 2) → ℝ := fun i ↦ a i * x i ^ 2
  have hdiag :
      (∑ k : Fin (n + 2), f k) =
        ∑ k : Fin (n + 1),
          (adfWeight (n + 2) k * f ⟨k.val, by omega⟩ +
            (1 - adfWeight (n + 2) (k.val + 1)) * f ⟨k.val + 1, by omega⟩) := by
    rw [Finset.sum_add_distrib]
    have hL :
        (∑ k : Fin (n + 1), adfWeight (n + 2) k * f ⟨k.val, by omega⟩) =
          f 0 + ∑ k : Fin n, adfWeight (n + 2) (k.val + 1) * f ⟨k.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, adfWeight_zero hN, one_mul, Fin.val_succ]
      rfl
    have hR :
        (∑ k : Fin (n + 1), (1 - adfWeight (n + 2) (k.val + 1)) * f ⟨k.val + 1, by omega⟩) =
          (∑ k : Fin (n + 1), f ⟨k.val + 1, by omega⟩) -
            ∑ k : Fin n, adfWeight (n + 2) (k.val + 1) * f ⟨k.val + 1, by omega⟩ := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast : adfWeight (n + 2) (n + 1) = 0 := by
        simpa using adfWeight_last (N := n + 2) hN
      rw [hlast, zero_mul, add_zero]
    rw [hL, hR]
    have hfull : (∑ k : Fin (n + 2), f k) = f 0 + ∑ k : Fin (n + 1), f ⟨k.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]; rfl
    rw [hfull]
    ring
  have hdiag' :
      (∑ k : Fin (n + 2), a k * x k ^ 2) =
        ∑ k : Fin (n + 2 - 1),
          (adfWeight (n + 2) k * a ⟨k.val, by omega⟩ * x ⟨k.val, by omega⟩ ^ 2 +
            (1 - adfWeight (n + 2) (k.val + 1)) * a ⟨k.val + 1, by omega⟩ *
              x ⟨k.val + 1, by omega⟩ ^ 2) := by
    rw [show (∑ k : Fin (n + 2), a k * x k ^ 2) = ∑ k : Fin (n + 2), f k from rfl, hdiag]
    refine (Fintype.sum_equiv (finCongr (by omega : n + 2 - 1 = n + 1)) _ _ fun k ↦ ?_).symm
    simp only [finCongr_apply, Fin.val_cast, f]
    ring
  rw [hdiag', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end TrigWeights

/-! ### 3. The Anđelić–da Fonseca Criterion and Specializations -/

section PosDefCriteria

/-- **Anđelić–da Fonseca positive definiteness criterion**: if `1 ≤ N`, `a_i > 0` for all `i`, and
(when `2 ≤ N`) `4 * b_k ^ 2 * cos^2 (π / (N + 1)) < a_k * a_{k+1}` for all `0 ≤ k < N - 1`, then
`symTridiag N a b` is positive definite. -/
theorem posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ} (ha : ∀ i, 0 < a i)
    (hb : 2 ≤ N → ∀ k : Fin (N - 1),
      4 * b k ^ 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2 <
        a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩) :
    (symTridiag N a b).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_symTridiag N a b) fun x hx ↦ ?_
  rw [star_trivial]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [symTridiag_quadraticForm_eq_sum]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hsum1 : (∑ k : Fin 1, a k * x k ^ 2) = a 0 * x 0 ^ 2 := Fin.sum_univ_one _
    have hsum2 : (∑ k : Fin (1 - 1),
        2 * b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩) = 0 := by simp
    rw [hsum1, hsum2, add_zero]
    exact mul_pos (ha 0) (sq_pos_of_ne_zero hx0)
  · have hN2' : 2 ≤ N := hN2
    rw [symTridiag_quadraticForm_eq_weighted_sum hN2' a b x]
    let Q : Fin (N - 1) → ℝ := fun k ↦
      adfWeight N k * a ⟨k.val, by omega⟩ * x ⟨k.val, by omega⟩ ^ 2 +
        2 * b k * x ⟨k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ +
        (1 - adfWeight N (k.val + 1)) * a ⟨k.val + 1, by omega⟩ * x ⟨k.val + 1, by omega⟩ ^ 2
    have hblock : ∀ k : Fin (N - 1),
        0 ≤ Q k ∧ (x ⟨k.val, by omega⟩ ≠ 0 ∨ x ⟨k.val + 1, by omega⟩ ≠ 0 → 0 < Q k) := by
      intro k
      set α : ℝ := adfWeight N k
      set β : ℝ := 1 - adfWeight N (k.val + 1)
      set a₀ : ℝ := a ⟨k.val, by omega⟩
      set a₁ : ℝ := a ⟨k.val + 1, by omega⟩
      set u : ℝ := x ⟨k.val, by omega⟩
      set v : ℝ := x ⟨k.val + 1, by omega⟩
      set c : ℝ := β * a₁
      have hβ : 0 < β := one_sub_adfWeight_pos hN2' (by omega)
      have ha₀ : 0 < a₀ := ha _
      have ha₁ : 0 < a₁ := ha _
      have hc : 0 < c := mul_pos hβ ha₁
      have hcos_sq : 0 < 4 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (cos_adfAngle_pos hN2'))
      have hprod : α * β = (4 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2)⁻¹ :=
        adfWeight_mul_one_sub_adfWeight hN2' (by omega)
      have hgap : 0 < α * a₀ * c - b k ^ 2 := by
        have hlt := hb hN2' k
        have hdiv : b k ^ 2 < a₀ * a₁ / (4 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2) := by
          rw [lt_div_iff₀ hcos_sq]
          linarith
        have heq : a₀ * a₁ / (4 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2) = α * a₀ * c := by
          rw [div_eq_mul_inv, ← hprod]
          dsimp only [c]
          ring
        linarith
      have hsq : c * Q k = (c * v + b k * u) ^ 2 + (α * a₀ * c - b k ^ 2) * u ^ 2 := by
        dsimp only [Q]
        ring
      have hcq_nonneg : 0 ≤ c * Q k := by
        rw [hsq]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hgap.le (sq_nonneg _))
      refine ⟨nonneg_of_mul_nonneg_right hcq_nonneg hc, fun huv ↦ ?_⟩
      have hcq_pos : 0 < c * Q k := by
        rw [hsq]
        rcases huv with hu | hv
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hgap (sq_pos_of_ne_zero hu))
        · by_cases hu0 : u = 0
          · have h1 : 0 < (c * v) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc.ne' hv)
            simpa [hu0] using h1
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hgap (sq_pos_of_ne_zero hu0))
      exact pos_of_mul_pos_right hcq_pos hc.le
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    let k₀ : Fin (N - 1) := ⟨min j.val (N - 2), by omega⟩
    have hk₀ : 0 < Q k₀ := by
      refine (hblock k₀).2 ?_
      by_cases hjm : j.val ≤ N - 2
      · left
        have hj_eq : (⟨k₀.val, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [k₀]; omega)
        rwa [hj_eq]
      · right
        have hj_eq : (⟨k₀.val + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [k₀]; omega)
        rwa [hj_eq]
    exact Finset.sum_pos' (fun k _ ↦ (hblock k).1) ⟨k₀, Finset.mem_univ k₀, hk₀⟩

/-- Equivalent form of the Anđelić–da Fonseca criterion using the bound
`b_k ^ 2 < (1 / 4) * a_k * a_{k+1} / cos^2 (π / (N + 1))`. -/
theorem posDef_symTridiag_of_sq_lt_quarter_div_cos_sq {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ} (ha : ∀ i, 0 < a i)
    (hb : 2 ≤ N → ∀ k : Fin (N - 1),
      b k ^ 2 <
        (1 / 4 : ℝ) * a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩ /
          Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2) :
    (symTridiag N a b).PosDef := by
  refine posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt hN ha fun hN2 k ↦ ?_
  have hcos_sq : 0 < Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2 :=
    sq_pos_of_pos (cos_adfAngle_pos hN2)
  have hlt := (lt_div_iff₀ hcos_sq).mp (hb hN2 k)
  linarith

/-- Cosine-free sufficient condition for positive definiteness: if `1 ≤ N`, `a_i > 0` for all `i`,
and `4 * b_k ^ 2 < a_k * a_{k+1}` for all `0 ≤ k < N - 1`, then `symTridiag N a b` is positive
definite. -/
theorem posDef_symTridiag_of_four_mul_sq_lt {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ k : Fin (N - 1), 4 * b k ^ 2 < a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩) :
    (symTridiag N a b).PosDef := by
  refine posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt hN ha fun _ k ↦ ?_
  have hle : 4 * b k ^ 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) ^ 2 ≤ 4 * b k ^ 2 :=
    mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)
  exact hle.trans_lt (hb k)

/-- A `1 × 1` real symmetric tridiagonal matrix `symTridiag 1 a b` is positive definite if and only
if `0 < a 0`. -/
theorem posDef_symTridiag_fin_one_iff (a : Fin 1 → ℝ) (b : Fin 0 → ℝ) :
    (symTridiag 1 a b).PosDef ↔ 0 < a 0 := by
  refine ⟨fun h ↦ by simpa [symTridiag_apply_self] using h.diag_pos (i := 0), fun ha0 ↦ ?_⟩
  exact posDef_symTridiag_of_four_mul_sq_lt (N := 1) le_rfl
    (fun i ↦ by fin_cases i; exact ha0) (fun k ↦ Fin.elim0 k)

/-- A `2 × 2` real symmetric tridiagonal matrix `symTridiag 2 a b` is positive definite if and only
if `0 < a 0` and `b 0 ^ 2 < a 0 * a 1`. -/
theorem posDef_symTridiag_fin_two_iff (a : Fin 2 → ℝ) (b : Fin 1 → ℝ) :
    (symTridiag 2 a b).PosDef ↔ 0 < a 0 ∧ b 0 ^ 2 < a 0 * a 1 := by
  constructor
  · intro h
    have ha0 : 0 < a 0 := by simpa [symTridiag_apply_self] using h.diag_pos (i := 0)
    have hdet : 0 < (symTridiag 2 a b).det := h.det_pos
    have h01 : symTridiag 2 a b 0 1 = b 0 := by simpa using symTridiag_succ a b 0
    have h10 : symTridiag 2 a b 1 0 = b 0 := by simpa using symTridiag_pred a b 0
    rw [Matrix.det_fin_two, symTridiag_apply_self, symTridiag_apply_self, h01, h10] at hdet
    exact ⟨ha0, by nlinarith⟩
  · rintro ⟨ha0, hb0⟩
    have ha1 : 0 < a 1 := by nlinarith [sq_nonneg (b 0)]
    refine posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt (N := 2) (by decide)
      (fun i ↦ by fin_cases i <;> assumption) fun _ k ↦ ?_
    have hk0 : k = 0 := Fin.ext (by omega)
    rw [hk0]
    have hpi : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
    rw [hpi, Real.cos_pi_div_three]
    change 4 * b 0 ^ 2 * (1 / 2 : ℝ) ^ 2 < a 0 * a 1
    linarith

end PosDefCriteria

/-! ### 4. Sharpness Witness -/

section Sharpness

/-- **Sharpness at equality** (`N = 2`): for `a = (1, 1)` and `b = (1)`, every diagonal entry is
strictly positive and equality `4 * b 0 ^ 2 * cos^2 (π / 3) = a 0 * a 1` holds, yet
`symTridiag 2 a b` is not positive definite. -/
theorem sharpness_symTridiag_fin_two_cos_eq :
    ¬ (symTridiag 2 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).PosDef := by
  rw [posDef_symTridiag_fin_two_iff]
  norm_num

end Sharpness

end Matrix
