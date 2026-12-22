module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
public import PaperLib.Analysis.Toeplitz.WienerSzego

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Type-I Discrete Sine Transform and the Bini–Capovani τ-Matrix Algebra

Theory of the Type-I discrete sine transform (`Matrix.sineTransform`) and the Bini–Capovani
`τ`-matrix algebra (`Matrix.tauMatrix`) over `ℝ`: orthogonal involutivity of `sineTransform`,
symmetric Toeplitz and Hankel boundary-correction algebra (reusing `Matrix.symmToeplitz` from
`PaperLib.Analysis.Toeplitz.WienerSzego`, plus `tauHankel`, `tauMatrix`, `tauEigenvalues`), the
spectral diagonalization
`tauMatrix m w = sineTransform m * diagonal (tauEigenvalues m w) * sineTransform m`, positivity,
invertibility, extremal eigenvalue, and diagonal-dominance theorems, and `Fin 3`/`Fin 4` witnesses.

## Main declarations

- `Matrix.sineTransform`, `Matrix.isSymm_sineTransform`, `Matrix.isHermitian_sineTransform`,
  `Matrix.sineTransform_mul_self`, `Matrix.isUnit_sineTransform`, `Matrix.sineTransform_inv`,
  `Matrix.sineTransform_mem_orthogonalGroup`.
- `Matrix.symmToeplitz_eq_toeplitzMatrix`, `Matrix.isSymm_symmToeplitz`,
  `Matrix.symmToeplitz_neg`, `Matrix.tauHankel`,
  `Matrix.tauHankel_eq_zero_of_tridiag`, `Matrix.tauMatrix`,
  `Matrix.tauMatrix_eq_symmToeplitz_of_tridiag`, `Matrix.tauEigenvalues`.
- `Matrix.tauMatrix_mul_sineTransform`, `Matrix.tauMatrix_eq_sineTransform_mul_diagonal`,
  `Matrix.sineTransform_mul_tauMatrix_mul_sineTransform`, `Matrix.tauMatrix_mul_comm`,
  `Matrix.isSymm_tauMatrix_mul`, `Matrix.tauMatrix_pow`, `Matrix.trace_tauMatrix_eq_sum`,
  `Matrix.det_tauMatrix_eq_prod`, `Matrix.tauMatrix_inv`.
- `Matrix.posSemidef_tauMatrix_iff`, `Matrix.posDef_tauMatrix_iff`,
  `Matrix.tauMatrix_posDef_of_tauEigenvalues_pos`, `Matrix.isUnit_tauMatrix_iff`,
  `Matrix.tauMatrix_isUnit_of_tauEigenvalues_ne_zero`, `Matrix.minEigenvalue_tauMatrix_eq`,
  `Matrix.maxEigenvalue_tauMatrix_eq`, `Matrix.abs_tauEigenvalues_sub_le`,
  `Matrix.tauEigenvalues_ge_of_nonpos`, `Matrix.posSemidef_tauMatrix_of_diag_dom`,
  `Matrix.posDef_tauMatrix_of_diag_dom`, `Matrix.minEigenvalue_tauMatrix_ge_of_diag_dom`.
- `Matrix.tauMatrix_laplacian_fin_three_witness`, `Matrix.tauMatrix_diagDom_fin_four_witness`,
  `Matrix.tauMatrix_indefinite_fin_three_witness`, `Matrix.tauMatrix_indefinite_fin_four_witness`.

## Formalization notes

None.

## References

* Xuelei Lin, Jiamei Dong, Sean Hon, *A single-sided all-at-once preconditioning for linear
  system from a non-local evolutionary equation with weakly singular kernels*, arXiv:2404.13974
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Type-I Discrete Sine Transform (`sineTransform`) -/

section SineTransform

/-- The `m × m` Type-I discrete sine transform (DST-I) matrix with `(j, k)`-entry
`√(2 / (m + 1)) * sin (π (j + 1) (k + 1) / (m + 1))`. -/
noncomputable def sineTransform (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k ↦
  Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ))

theorem sineTransform_def (m : ℕ) : sineTransform m = Matrix.of fun j k ↦
  Real.sqrt (2 / (m + 1 : ℝ)) *
    Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ)) := rfl

@[simp, grind =] theorem sineTransform_apply (m : ℕ) (j k : Fin m) :
    sineTransform m j k = Real.sqrt (2 / (m + 1 : ℝ)) *
      Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ)) := rfl

/-- `Matrix.sineTransform m` is symmetric. -/
theorem isSymm_sineTransform (m : ℕ) : (sineTransform m).IsSymm := by
  ext j k; simp only [transpose_apply, sineTransform_apply]; ring_nf

/-- `Matrix.sineTransform m` is Hermitian over `ℝ`. -/
theorem isHermitian_sineTransform (m : ℕ) : (sineTransform m).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_sineTransform m)

private lemma sin_half_angle_ne_zero_of_not_dvd {m : ℕ} {r : ℤ}
    (hr : ¬ (2 * ((m : ℤ) + 1)) ∣ r) :
    Real.sin ((r : ℝ) * Real.pi / (m + 1 : ℝ) / 2) ≠ 0 := by
  intro hsin; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul := congrArg (· * (2 * (m + 1 : ℝ)) / Real.pi) hk; field_simp at hmul
  have hcast : ((2 * ((m : ℤ) + 1) * k : ℤ) : ℝ) = (r : ℝ) := by push_cast; linarith
  exact hr ⟨k, (Int.cast_inj.mp hcast).symm⟩

private lemma sum_cos_succ_mul_pi_div (m : ℕ) {r : ℤ} (hr : ¬ (2 * ((m : ℤ) + 1)) ∣ r) :
    ∑ k ∈ Finset.range m, Real.cos ((r : ℝ) * Real.pi / (m + 1 : ℝ) * ((k : ℝ) + 1)) =
      if Even r then -1 else 0 := by
  set θ : ℝ := (r : ℝ) * Real.pi / (m + 1 : ℝ)
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := sin_half_angle_ne_zero_of_not_dvd hr
  have hsum := Real.sin_mul_sum_cos (m + 1) θ 0
  rw [show ((m + 1 : ℕ) : ℝ) * θ / 2 = (r : ℝ) * Real.pi / 2 by
      simp only [θ]; push_cast; field_simp,
    show (((m + 1 : ℕ) : ℝ) - 1) * θ / 2 + 0 = (r : ℝ) * Real.pi / 2 - θ / 2 by
      simp only [θ]; push_cast; field_simp; ring, Real.cos_sub] at hsum
  have hfull :
      ∑ k ∈ Finset.range (m + 1), Real.cos (θ * (k : ℝ) + 0) = if Even r then 0 else 1 := by
    split_ifs with heven
    · obtain ⟨t, ht⟩ := heven
      have hsinA : Real.sin ((r : ℝ) * Real.pi / 2) = 0 := by
        rw [show (r : ℝ) * Real.pi / 2 = (t : ℝ) * Real.pi by rw [ht]; push_cast; ring]
        exact Real.sin_int_mul_pi t
      rw [hsinA, zero_mul] at hsum; exact (mul_eq_zero.mp hsum).resolve_left hsin_ne
    · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp heven
      have hcosA : Real.cos ((r : ℝ) * Real.pi / 2) = 0 := by
        rw [show (r : ℝ) * Real.pi / 2 = (t : ℝ) * Real.pi + Real.pi / 2 by
          rw [ht]; push_cast; ring, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.sin_int_mul_pi]; ring
      have hsinA2 : Real.sin ((r : ℝ) * Real.pi / 2) ^ 2 = 1 := by
        have hsq := Real.sin_sq_add_cos_sq ((r : ℝ) * Real.pi / 2); rw [hcosA] at hsq; linarith
      refine mul_left_cancel₀ hsin_ne ?_
      calc Real.sin (θ / 2) * ∑ i ∈ Finset.range (m + 1), Real.cos (θ * (i : ℝ) + 0)
          = Real.sin ((r : ℝ) * Real.pi / 2) ^ 2 * Real.sin (θ / 2) := by rw [hsum, hcosA]; ring
        _ = Real.sin (θ / 2) * 1 := by rw [hsinA2]; ring
  rw [Finset.sum_range_succ'] at hfull
  simp only [Nat.cast_zero, mul_zero, add_zero, Real.cos_zero] at hfull
  push_cast at hfull; split_ifs at hfull ⊢ <;> linarith

/-- **Orthogonal involutivity of `Matrix.sineTransform`**:
`sineTransform m * sineTransform m = 1` for all `m : ℕ`. -/
theorem sineTransform_mul_self (m : ℕ) : sineTransform m * sineTransform m = 1 := by
  ext j l; rw [Matrix.mul_apply, Matrix.one_apply]
  have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (2 / (m + 1 : ℝ)) * Real.sqrt (2 / (m + 1 : ℝ)) = 2 / (m + 1 : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hprod : ∑ k : Fin m, sineTransform m j k * sineTransform m k l =
      (m + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
        (Real.cos ((((j.val + 1 : ℤ) - (l.val + 1 : ℤ) : ℤ) : ℝ) * Real.pi / (m + 1 : ℝ) * (k +
            1)) -
          Real.cos ((((j.val + 1 : ℤ) + (l.val + 1 : ℤ) : ℤ) : ℝ) * Real.pi /
            (m + 1 : ℝ) * (k + 1))) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sineTransform_apply]
    have htrig := Real.two_mul_sin_mul_sin
      (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ))
      (Real.pi * (k.val + 1 : ℝ) * (l.val + 1 : ℝ) / (m + 1 : ℝ))
    have hmul : Real.sqrt (2 / (m + 1 : ℝ)) *
        Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ)) *
        (Real.sqrt (2 / (m + 1 : ℝ)) *
          Real.sin (Real.pi * (k.val + 1 : ℝ) * (l.val + 1 : ℝ) / (m + 1 : ℝ))) =
        (m + 1 : ℝ)⁻¹ * (2 * Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ)) *
          Real.sin (Real.pi * (k.val + 1 : ℝ) * (l.val + 1 : ℝ) / (m + 1 : ℝ))) := by
      linear_combination (norm := ring)
        Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + 1 : ℝ)) *
        Real.sin (Real.pi * (k.val + 1 : ℝ) * (l.val + 1 : ℝ) / (m + 1 : ℝ)) * hsqrt
    rw [hmul, htrig]; push_cast; congr 1; congr 1 <;> congr 1 <;> ring
  rw [hprod, Finset.sum_sub_distrib]
  have hadd_ndvd : ¬ (2 * ((m : ℤ) + 1)) ∣ ((j.val + 1 : ℤ) + (l.val + 1 : ℤ)) := by
    intro ⟨q, hq⟩; have hj : (j.val : ℤ) < m := by exact_mod_cast j.isLt
    have hl : (l.val : ℤ) < m := by exact_mod_cast l.isLt
    have : 0 < q := by nlinarith
    have : q < 1 := by nlinarith
    omega
  have hsum_add := sum_cos_succ_mul_pi_div m hadd_ndvd
  split_ifs with hjl
  · subst hjl
    have hsub_zero : ∑ k ∈ Finset.range m,
        Real.cos ((((j.val + 1 : ℤ) - (j.val + 1 : ℤ) : ℤ) : ℝ) * Real.pi /
          (m + 1 : ℝ) * ((k : ℝ) + 1)) = (m : ℝ) := by simp
    rw [ite_eq_left ⟨(j.val + 1 : ℤ), by ring⟩] at hsum_add
    rw [hsub_zero, hsum_add]; field_simp; ring
  · have hsub_ndvd : ¬ (2 * ((m : ℤ) + 1)) ∣ ((j.val + 1 : ℤ) - (l.val + 1 : ℤ)) := by
      intro ⟨q, hq⟩
      have hne : (j.val : ℤ) ≠ (l.val : ℤ) := fun h ↦ hjl (Fin.ext (by exact_mod_cast h))
      have hj : (j.val : ℤ) < m := by exact_mod_cast j.isLt
      have hl : (l.val : ℤ) < m := by exact_mod_cast l.isLt
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      rcases lt_or_gt_of_ne hq0 with _ | _ <;> nlinarith
    have hsum_sub := sum_cos_succ_mul_pi_div m hsub_ndvd
    have heven_iff :
        Even ((j.val + 1 : ℤ) - (l.val + 1 : ℤ)) ↔ Even ((j.val + 1 : ℤ) + (l.val + 1 : ℤ)) := by
      simp only [Int.even_sub, Int.even_add]
    simp only [hsum_sub, hsum_add, heven_iff, sub_self, mul_zero]

/-- `Matrix.sineTransform m` is invertible in `Matrix (Fin m) (Fin m) ℝ`. -/
theorem isUnit_sineTransform (m : ℕ) : IsUnit (sineTransform m) :=
  ⟨⟨sineTransform m, sineTransform m, sineTransform_mul_self m, sineTransform_mul_self m⟩, rfl⟩

/-- `Matrix.sineTransform m` is its own inverse. -/
theorem sineTransform_inv (m : ℕ) : (sineTransform m)⁻¹ = sineTransform m :=
  inv_eq_right_inv (sineTransform_mul_self m)

/-- `Matrix.sineTransform m` belongs to the real orthogonal group `O(m, ℝ)`. -/
theorem sineTransform_mem_orthogonalGroup (m : ℕ) :
    sineTransform m ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, (isSymm_sineTransform m).eq, sineTransform_mul_self m]
end SineTransform

/-! ### 2. Symmetric Toeplitz and Bini–Capovani τ-Matrix Algebra -/

section TauDefsAndAlgebra

/-- `Matrix.symmToeplitz m w` equals `TauCeti.toeplitzMatrix m (fun k : ℤ ↦ w k.natAbs)`. -/
theorem symmToeplitz_eq_toeplitzMatrix (m : ℕ) (w : ℕ → ℝ) :
    symmToeplitz m w = TauCeti.toeplitzMatrix m (fun k : ℤ ↦ w k.natAbs) := by
  ext i j; simp [TauCeti.toeplitzMatrix_apply]

/-- `Matrix.symmToeplitz m w` is symmetric. -/
theorem isSymm_symmToeplitz (m : ℕ) (w : ℕ → ℝ) : (symmToeplitz m w).IsSymm :=
  symmToeplitz_transpose m w

theorem symmToeplitz_neg (m : ℕ) (w : ℕ → ℝ) : symmToeplitz m (-w) = -symmToeplitz m w := by
  ext i j; simp

/-- The `m × m` Bini–Capovani Hankel boundary-correction matrix associated with `w : ℕ → ℝ`. -/
def tauHankel (m : ℕ) (w : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
  if i.val + j.val + 3 ≤ m then w (i.val + j.val + 2)
  else if m + 1 ≤ i.val + j.val then w (2 * m - (i.val + j.val)) else 0

theorem tauHankel_def (m : ℕ) (w : ℕ → ℝ) : tauHankel m w = Matrix.of fun i j ↦
    if i.val + j.val + 3 ≤ m then w (i.val + j.val + 2)
    else if m + 1 ≤ i.val + j.val then w (2 * m - (i.val + j.val)) else 0 := rfl

@[simp, grind =] theorem tauHankel_apply (m : ℕ) (w : ℕ → ℝ) (i j : Fin m) :
    tauHankel m w i j = if i.val + j.val + 3 ≤ m then w (i.val + j.val + 2)
      else if m + 1 ≤ i.val + j.val then w (2 * m - (i.val + j.val)) else 0 := rfl

/-- `Matrix.tauHankel m w` is symmetric. -/
theorem isSymm_tauHankel (m : ℕ) (w : ℕ → ℝ) : (tauHankel m w).IsSymm := by
  ext i j; simp only [transpose_apply, tauHankel_apply, add_comm j.val i.val]

theorem isHermitian_tauHankel (m : ℕ) (w : ℕ → ℝ) : (tauHankel m w).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_tauHankel m w)

@[simp] theorem tauHankel_zero (m : ℕ) : tauHankel m 0 = 0 := by
  ext i j; simp only [Matrix.zero_apply, tauHankel_apply, Pi.zero_apply]; split_ifs <;> rfl

theorem tauHankel_add (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauHankel m (w₁ + w₂) = tauHankel m w₁ + tauHankel m w₂ := by
  ext i j; simp only [Matrix.add_apply, tauHankel_apply, Pi.add_apply]; split_ifs <;> ring

theorem tauHankel_sub (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauHankel m (w₁ - w₂) = tauHankel m w₁ - tauHankel m w₂ := by
  ext i j; simp only [Matrix.sub_apply, tauHankel_apply, Pi.sub_apply]; split_ifs <;> ring

theorem tauHankel_neg (m : ℕ) (w : ℕ → ℝ) : tauHankel m (-w) = -tauHankel m w := by
  ext i j; simp only [Matrix.neg_apply, tauHankel_apply, Pi.neg_apply]; split_ifs <;> ring

theorem tauHankel_smul (m : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    tauHankel m (c • w) = c • tauHankel m w := by
  ext i j; simp only [Matrix.smul_apply, tauHankel_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- If `w k = 0` for all `2 ≤ k < m` (tridiagonal stencil), then `tauHankel m w = 0`. -/
theorem tauHankel_eq_zero_of_tridiag {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 2 m, w k = 0) : tauHankel m w = 0 := by
  ext i j; simp only [Matrix.zero_apply, tauHankel_apply]; split_ifs
  · exact hw _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · exact hw _ (Finset.mem_Ico.mpr ⟨by have := i.isLt; have := j.isLt; omega, by omega⟩)
  · rfl

/-- The `m × m` Bini–Capovani `τ`-matrix `symmToeplitz m w - tauHankel m w`. -/
def tauMatrix (m : ℕ) (w : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ := symmToeplitz m w - tauHankel m w

theorem tauMatrix_def (m : ℕ) (w : ℕ → ℝ) : tauMatrix m w = symmToeplitz m w - tauHankel m w := rfl

@[simp, grind =] theorem tauMatrix_apply (m : ℕ) (w : ℕ → ℝ) (i j : Fin m) :
    tauMatrix m w i j = w (Int.natAbs ((i.val : ℤ) - j.val)) -
      (if i.val + j.val + 3 ≤ m then w (i.val + j.val + 2)
      else if m + 1 ≤ i.val + j.val then w (2 * m - (i.val + j.val)) else 0) := rfl

/-- `Matrix.tauMatrix m w` is symmetric. -/
theorem isSymm_tauMatrix (m : ℕ) (w : ℕ → ℝ) : (tauMatrix m w).IsSymm :=
  (isSymm_symmToeplitz m w).sub (isSymm_tauHankel m w)

theorem isHermitian_tauMatrix (m : ℕ) (w : ℕ → ℝ) : (tauMatrix m w).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_tauMatrix m w)

@[simp] theorem tauMatrix_zero (m : ℕ) : tauMatrix m 0 = 0 := by
  rw [tauMatrix_def, symmToeplitz_zero, tauHankel_zero, sub_zero]

theorem tauMatrix_add (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauMatrix m (w₁ + w₂) = tauMatrix m w₁ + tauMatrix m w₂ := by
  rw [tauMatrix_def, symmToeplitz_add, tauHankel_add, tauMatrix_def, tauMatrix_def]; abel

theorem tauMatrix_sub (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauMatrix m (w₁ - w₂) = tauMatrix m w₁ - tauMatrix m w₂ := by
  rw [tauMatrix_def, symmToeplitz_sub, tauHankel_sub, tauMatrix_def, tauMatrix_def]; abel

theorem tauMatrix_neg (m : ℕ) (w : ℕ → ℝ) : tauMatrix m (-w) = -tauMatrix m w := by
  rw [tauMatrix_def, symmToeplitz_neg, tauHankel_neg, tauMatrix_def]; abel

theorem tauMatrix_smul (m : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    tauMatrix m (c • w) = c • tauMatrix m w := by
  rw [tauMatrix_def, symmToeplitz_smul, tauHankel_smul, tauMatrix_def, smul_sub]

/-- For a tridiagonal stencil (`w k = 0` for `2 ≤ k < m`), `tauMatrix m w = symmToeplitz m w`. -/
theorem tauMatrix_eq_symmToeplitz_of_tridiag {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 2 m, w k = 0) : tauMatrix m w = symmToeplitz m w := by
  rw [tauMatrix_def, tauHankel_eq_zero_of_tridiag hw, sub_zero]

/-- The spectral symbol eigenvalues of `Matrix.tauMatrix m w`, indexed by `i : Fin m`. -/
noncomputable def tauEigenvalues (m : ℕ) (w : ℕ → ℝ) (i : Fin m) : ℝ :=
  w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k * Real.cos (Real.pi * (i.val + 1 : ℝ) * k / (m + 1 : ℝ))

theorem tauEigenvalues_def (m : ℕ) (w : ℕ → ℝ) : tauEigenvalues m w = fun i : Fin m ↦
    w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k * Real.cos (Real.pi * (i.val + 1 : ℝ) * k / (m + 1 : ℝ)) :=
  rfl

@[simp, grind =] theorem tauEigenvalues_apply (m : ℕ) (w : ℕ → ℝ) (i : Fin m) :
    tauEigenvalues m w i =
      w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k * Real.cos (Real.pi * (i.val + 1 : ℝ) * k / (m +
          1 : ℝ)) :=
  rfl

@[simp] theorem tauEigenvalues_zero (m : ℕ) : tauEigenvalues m 0 = 0 := by ext i; simp

theorem tauEigenvalues_add (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauEigenvalues m (w₁ + w₂) = tauEigenvalues m w₁ + tauEigenvalues m w₂ := by
  ext i; simp only [tauEigenvalues_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem tauEigenvalues_sub (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauEigenvalues m (w₁ - w₂) = tauEigenvalues m w₁ - tauEigenvalues m w₂ := by
  ext i; simp only [tauEigenvalues_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

theorem tauEigenvalues_neg (m : ℕ) (w : ℕ → ℝ) : tauEigenvalues m (-w) = -tauEigenvalues m w := by
  ext i; simp only [tauEigenvalues_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

theorem tauEigenvalues_smul (m : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    tauEigenvalues m (c • w) = c • tauEigenvalues m w := by
  ext i; simp only [tauEigenvalues_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring
end TauDefsAndAlgebra

/-! ### 3. Fundamental Spectral Diagonalization and Commutative τ-Algebra -/

section Diagonalization

private lemma sum_Ico_ite_eq {m : ℕ} (w : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (k₀ : ℕ) (hk₀ : k₀ ∈ Finset.Ico 1 m) (huniq : ∀ k ∈ Finset.Ico 1 m, P k ↔ k = k₀) :
    (∑ k ∈ Finset.Ico 1 m, if P k then w k else 0) = w k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp [(huniq k₀ hk₀).mpr rfl]
  · intro k hk hne; simp [(huniq k hk).not.mpr hne]
  · intro h; exact absurd hk₀ h

private lemma sum_Ico_ite_zero {m : ℕ} (w : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hnone : ∀ k ∈ Finset.Ico 1 m, ¬ P k) :
    (∑ k ∈ Finset.Ico 1 m, if P k then w k else 0) = 0 :=
  Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hnone k hk)

private lemma ite_signed_eq_sub {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P then (1 : ℝ) else if Q then -1 else 0) = (if P then 1 else 0) - (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

private lemma tauEntry_eq_indicator_sum {m : ℕ} (w : ℕ → ℝ) (j l : Fin m) :
    (if l = j then w 0 else 0) + ∑ k ∈ Finset.Ico 1 m, w k *
        ((if (j.val + 1 : ℤ) - k = l.val + 1 then (1 : ℝ)
          else if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then -1 else 0) +
        (if (j.val + 1 : ℤ) + k = l.val + 1 then (1 : ℝ)
          else if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ) then -1 else 0)) =
      tauMatrix m w j l := by
  have hj_lt : j.val < m := j.isLt; have hl_lt : l.val < m := l.isLt
  have hsplit : ∀ k ∈ Finset.Ico 1 m,
      w k * ((if (j.val + 1 : ℤ) - k = l.val + 1 then (1 : ℝ)
          else if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then -1 else 0) +
        (if (j.val + 1 : ℤ) + k = l.val + 1 then (1 : ℝ)
          else if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ) then -1 else 0)) =
      ((if (j.val + 1 : ℤ) - k = l.val + 1 then w k else 0) +
        (if (j.val + 1 : ℤ) + k = l.val + 1 then w k else 0)) -
      ((if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then w k else 0) +
        (if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ) then w k else 0)) :=
            fun k _ ↦ by
    rw [ite_signed_eq_sub (fun ⟨_, _⟩ ↦ by omega), ite_signed_eq_sub (fun ⟨_, _⟩ ↦ by omega)]
    simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, tauMatrix_apply]
  have htoep : (if l = j then w 0 else 0) +
        ((∑ k ∈ Finset.Ico 1 m, if (j.val + 1 : ℤ) - k = l.val + 1 then w k else 0) +
          (∑ k ∈ Finset.Ico 1 m, if (j.val + 1 : ℤ) + k = l.val + 1 then w k else 0)) =
      w (Int.natAbs ((j.val : ℤ) - l.val)) := by
    rcases lt_trichotomy l.val j.val with hlj | hlj | hjl
    · rw [ite_eq_right (fun h ↦ hlj.ne (congrArg Fin.val h)), sum_Ico_ite_eq w _ (j.val - l.val)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun k _ ↦ by omega),
        sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega),
        zero_add, add_zero, show Int.natAbs ((j.val : ℤ) - l.val) = j.val - l.val by omega]
    · rw [ite_eq_left (Fin.ext hlj),
        sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega),
        sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega),
        add_zero, add_zero, show Int.natAbs ((j.val : ℤ) - l.val) = 0 by omega]
    · rw [ite_eq_right (fun h ↦ hjl.ne' (congrArg Fin.val h)),
        sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega),
        sum_Ico_ite_eq w _ (l.val - j.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun k _ ↦ by omega),
        zero_add, zero_add, show Int.natAbs ((j.val : ℤ) - l.val) = l.val - j.val by omega]
  have hhank : (∑ k ∈ Finset.Ico 1 m, if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then w k else 0) +
        (∑ k ∈ Finset.Ico 1 m,
          if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ) then w k else 0) =
      if j.val + l.val + 3 ≤ m then w (j.val + l.val + 2)
      else if m + 1 ≤ j.val + l.val then w (2 * m - (j.val + l.val)) else 0 := by
    by_cases hlow : j.val + l.val + 3 ≤ m
    · rw [ite_eq_left hlow, sum_Ico_ite_eq w _ (j.val + l.val + 2)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun k _ ↦ by omega),
        sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega), add_zero]
    · by_cases hhigh : m + 1 ≤ j.val + l.val
      · rw [ite_eq_right hlow, ite_eq_left hhigh,
          sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega),
          sum_Ico_ite_eq w _ (2 * m - (j.val + l.val)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun k _ ↦ by omega), zero_add]
      · rw [ite_eq_right hlow, ite_eq_right hhigh,
          sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega),
          sum_Ico_ite_zero w _ (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega), add_zero]
  linarith

private lemma sum_fin_ite_signed {m : ℕ} (s : ℤ → ℝ) (a : ℤ) (c : Fin m → ℤ)
    (hs_neg : ∀ l : Fin m, s (c l) = -s (l.val + 1))
    (hc_disj : ∀ l : Fin m, c l ≤ 0 ∨ (m : ℤ) + 1 ≤ c l) :
    (∀ l₀ : Fin m, a = (l₀.val + 1 : ℤ) → ∑ l : Fin m,
        (if a = (l.val + 1 : ℤ) then (1 : ℝ) else if a = c l then -1 else 0) * s (l.val + 1) =
            s a) ∧
    (∀ l₀ : Fin m, a = c l₀ → (∀ l : Fin m, c l = c l₀ → l = l₀) → ∑ l : Fin m,
        (if a = (l.val + 1 : ℤ) then (1 : ℝ) else if a = c l then -1 else 0) * s (l.val + 1) =
            s a) ∧
    (s a = 0 → (∀ l : Fin m, a ≠ (l.val + 1 : ℤ)) → (∀ l : Fin m, a ≠ c l) → ∑ l : Fin m,
      (if a = (l.val + 1 : ℤ) then (1 : ℝ) else if a = c l then -1 else 0) * s (l.val + 1) =
          s a) := by
  refine ⟨fun l₀ ha ↦ ?_, fun l₀ ha hinj ↦ ?_, fun hsa h1 h2 ↦ ?_⟩
  · rw [Finset.sum_eq_single l₀]
    · simp [ha]
    · intro l _ hl; have := fun h ↦ hl (Fin.ext (by exact_mod_cast h))
      have := l.isLt; have := l₀.isLt; rcases hc_disj l with _ | _ <;>
        rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · rw [Finset.sum_eq_single l₀]
    · have := l₀.isLt; have hneq : a ≠ (l₀.val + 1 : ℤ) := by rcases hc_disj l₀ with _ | _ <;> omega
      rw [ite_eq_right hneq, ite_eq_left ha, neg_one_mul, ← hs_neg l₀, ← ha]
    · intro l _ hl; have := l.isLt; have hne_c : a ≠ c l := fun h ↦ hl (hinj l (ha ▸ h.symm))
      have hneq : a ≠ (l.val + 1 : ℤ) := by rcases hc_disj l₀ with _ | _ <;> omega
      rw [ite_eq_right hneq, ite_eq_right hne_c, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · rw [hsa]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [ite_eq_right (h1 l), ite_eq_right (h2 l), zero_mul]

/-- **Eigenvector-column identity**: each column of `Matrix.sineTransform m` is an eigenvector of
`Matrix.tauMatrix m w` with eigenvalue `Matrix.tauEigenvalues m w i`. -/
theorem tauMatrix_mul_sineTransform (m : ℕ) (w : ℕ → ℝ) :
    tauMatrix m w * sineTransform m = sineTransform m * diagonal (tauEigenvalues m w) := by
  ext j i; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  set θ : ℝ := Real.pi * (i.val + 1 : ℝ) / (m + 1 : ℝ)
  let s : ℤ → ℝ := fun r ↦ Real.sin ((r : ℝ) * θ)
  have hs0 : s 0 = 0 := by simp [s]
  have hsneg : ∀ r : ℤ, s (-r) = -s r := fun r ↦ by simp [s, Real.sin_neg]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hsm1 : s ((m : ℤ) + 1) = 0 := by
    have hang : (((m : ℤ) + 1 : ℤ) : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [θ]; push_cast; field_simp
    simp only [s, hang, Real.sin_nat_mul_pi]
  have hsrefl : ∀ r : ℤ, s (2 * ((m : ℤ) + 1) - r) = -s r := fun r ↦ by
    have hang : ((2 * ((m : ℤ) + 1) - r : ℤ) : ℝ) * θ =
        ((2 * (i.val + 1) : ℕ) : ℝ) * Real.pi - (r : ℝ) * θ := by
      simp only [θ]; push_cast; field_simp
    simp only [s, hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    rw [pow_mul, neg_one_sq, one_pow]; ring
  have hs_sub : ∀ k ∈ Finset.Ico 1 m, s ((j.val + 1 : ℤ) - k) =
      ∑ l : Fin m, (if (j.val + 1 : ℤ) - k = l.val + 1 then (1 : ℝ)
        else if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then -1 else 0) * s (l.val + 1) := by
    intro k hk; have := (Finset.mem_Ico.mp hk).1; have := (Finset.mem_Ico.mp hk).2; have := j.isLt
    have hS := sum_fin_ite_signed s ((j.val + 1 : ℤ) - k) (fun l : Fin m ↦ -(l.val + 1 : ℤ))
      (fun _ ↦ hsneg _) (fun _ ↦ Or.inl (by omega))
    rcases lt_trichotomy ((j.val + 1 : ℤ) - k) 0 with hneg | hzero | hpos
    · exact (hS.2.1 ⟨k - (j.val + 1) - 1, by omega⟩ (by simp; omega)
        (fun l hl ↦ Fin.ext (by omega))).symm
    · exact (hS.2.2 (hzero ▸ hs0) (fun _ ↦ by omega) (fun _ ↦ by omega)).symm
    · exact (hS.1 ⟨j.val + 1 - k - 1, by omega⟩ (by simp; omega)).symm
  have hs_add : ∀ k ∈ Finset.Ico 1 m, s ((j.val + 1 : ℤ) + k) =
      ∑ l : Fin m, (if (j.val + 1 : ℤ) + k = l.val + 1 then (1 : ℝ)
        else if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ) then -1 else 0) *
          s (l.val + 1) := by
    intro k hk; have := (Finset.mem_Ico.mp hk).1; have := (Finset.mem_Ico.mp hk).2; have := j.isLt
    have hS := sum_fin_ite_signed s ((j.val + 1 : ℤ) + k)
      (fun l : Fin m ↦ 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ))
      (fun _ ↦ hsrefl _) (fun l ↦ Or.inr (by have := l.isLt; omega))
    rcases lt_trichotomy ((j.val + 1 : ℤ) + k) ((m : ℤ) + 1) with hlt | heq | hgt
    · exact (hS.1 ⟨j.val + k, by omega⟩ (by push_cast; ring)).symm
    · exact (hS.2.2 (heq ▸ hsm1) (fun l ↦ by have := l.isLt; omega)
        (fun l ↦ by have := l.isLt; omega)).symm
    · exact (hS.2.1 ⟨2 * m + 1 - (j.val + 1 + k), by omega⟩ (by simp; omega)
        (fun l hl ↦ Fin.ext (by omega))).symm
  have htrig : ∀ k : ℕ,
      2 * s (j.val + 1 : ℤ) * Real.cos (Real.pi * (i.val + 1 : ℝ) * k / (m + 1 : ℝ)) =
        s ((j.val + 1 : ℤ) - k) + s ((j.val + 1 : ℤ) + k) := fun k ↦ by
    simp only [s, show (((j.val + 1 : ℤ) - k : ℤ) : ℝ) * θ =
        ((j.val + 1 : ℤ) : ℝ) * θ - (k : ℝ) * θ by
        push_cast; ring,
      show (((j.val + 1 : ℤ) + k : ℤ) : ℝ) * θ = ((j.val + 1 : ℤ) : ℝ) * θ + (k : ℝ) * θ by
        push_cast; ring,
      show Real.pi * (i.val + 1 : ℝ) * k / (m + 1 : ℝ) = (k : ℝ) * θ by simp only [θ]; ring,
      Real.sin_sub, Real.sin_add]; ring
  have hsum_eq : s (j.val + 1 : ℤ) * tauEigenvalues m w i =
      ∑ l : Fin m, tauMatrix m w j l * s (l.val + 1 : ℤ) := by
    calc s (j.val + 1 : ℤ) * tauEigenvalues m w i
        = w 0 * s (j.val + 1 : ℤ) + ∑ k ∈ Finset.Ico 1 m,
            w k * (s ((j.val + 1 : ℤ) - k) + s ((j.val + 1 : ℤ) + k)) := by
          rw [tauEigenvalues_apply, mul_add, ← mul_assoc, Finset.mul_sum]
          refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ ?_)
          linear_combination w k * htrig k
      _ = (∑ l : Fin m, (if l = j then w 0 else 0) * s (l.val + 1 : ℤ)) +
            ∑ k ∈ Finset.Ico 1 m, ∑ l : Fin m, w k *
              ((if (j.val + 1 : ℤ) - k = l.val + 1 then (1 : ℝ)
                else if (j.val + 1 : ℤ) - k = -(l.val + 1 : ℤ) then -1 else 0) +
              (if (j.val + 1 : ℤ) + k = l.val + 1 then (1 : ℝ)
                else if (j.val + 1 : ℤ) + k = 2 * ((m : ℤ) + 1) - (l.val + 1 : ℤ)
                  then -1 else 0)) * s (l.val + 1 : ℤ) := by
          refine congrArg₂ (· + ·) (by simp [Finset.sum_ite_eq'])
            (Finset.sum_congr rfl fun k hk ↦ ?_)
          rw [hs_sub k hk, hs_add k hk, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ l : Fin m, tauMatrix m w j l * s (l.val + 1 : ℤ) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_mul, ← add_mul, tauEntry_eq_indicator_sum]
  have hsine_apply : ∀ l : Fin m,
      sineTransform m l i = Real.sqrt (2 / (m + 1 : ℝ)) * s (l.val + 1 : ℤ) := fun l ↦ by
    simp only [sineTransform_apply, s, θ]; congr 2; push_cast; ring
  calc ∑ l : Fin m, tauMatrix m w j l * sineTransform m l i
      = Real.sqrt (2 / (m + 1 : ℝ)) * ∑ l : Fin m, tauMatrix m w j l * s (l.val + 1 : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hsine_apply l]; ring
    _ = sineTransform m j i * tauEigenvalues m w i := by rw [← hsum_eq, hsine_apply j]; ring

/-- **Fundamental theorem of the Bini–Capovani `τ`-matrix algebra**: for every `m : ℕ` and
`w : ℕ → ℝ`, `tauMatrix m w` is orthogonally diagonalized by `sineTransform m` with diagonal
eigenvalues `tauEigenvalues m w`. -/
theorem tauMatrix_eq_sineTransform_mul_diagonal (m : ℕ) (w : ℕ → ℝ) :
    tauMatrix m w = sineTransform m * diagonal (tauEigenvalues m w) * sineTransform m := by
  rw [← Matrix.mul_one (tauMatrix m w), ← sineTransform_mul_self m, ← Matrix.mul_assoc,
    tauMatrix_mul_sineTransform]

/-- Conjugating `tauMatrix m w` by `sineTransform m` yields `diagonal (tauEigenvalues m w)`. -/
theorem sineTransform_mul_tauMatrix_mul_sineTransform (m : ℕ) (w : ℕ → ℝ) :
    sineTransform m * tauMatrix m w * sineTransform m = diagonal (tauEigenvalues m w) := by
  rw [tauMatrix_eq_sineTransform_mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc,
    sineTransform_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, sineTransform_mul_self,
    Matrix.one_mul]

private lemma sineTransform_conj_mul {m : ℕ} (d₁ d₂ : Fin m → ℝ) :
    (sineTransform m * diagonal d₁ * sineTransform m) *
        (sineTransform m * diagonal d₂ * sineTransform m) =
      sineTransform m * diagonal (fun i ↦ d₁ i * d₂ i) * sineTransform m := by
  calc (sineTransform m * diagonal d₁ * sineTransform m) *
        (sineTransform m * diagonal d₂ * sineTransform m)
      = sineTransform m * (diagonal d₁ * ((sineTransform m * sineTransform m) * diagonal d₂)) *
          sineTransform m := by simp only [Matrix.mul_assoc]
    _ = sineTransform m * diagonal (fun i ↦ d₁ i * d₂ i) * sineTransform m := by
        rw [sineTransform_mul_self, Matrix.one_mul, diagonal_mul_diagonal]

/-- Any two `τ`-matrices of the same dimension commute. -/
theorem tauMatrix_mul_comm (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    tauMatrix m w₁ * tauMatrix m w₂ = tauMatrix m w₂ * tauMatrix m w₁ := by
  rw [tauMatrix_eq_sineTransform_mul_diagonal m w₁, tauMatrix_eq_sineTransform_mul_diagonal m w₂,
    sineTransform_conj_mul, sineTransform_conj_mul]
  congr 2; exact congrArg diagonal (funext fun _ ↦ mul_comm _ _)

/-- The product of two `τ`-matrices of the same order is symmetric. -/
theorem isSymm_tauMatrix_mul (m : ℕ) (w₁ w₂ : ℕ → ℝ) :
    (tauMatrix m w₁ * tauMatrix m w₂).IsSymm := by
  rw [IsSymm, transpose_mul, (isSymm_tauMatrix m w₁).eq, (isSymm_tauMatrix m w₂).eq,
    tauMatrix_mul_comm]

/-- Spectral diagonalization of integer powers `(tauMatrix m w) ^ k`. -/
theorem tauMatrix_pow (m : ℕ) (w : ℕ → ℝ) (k : ℕ) : tauMatrix m w ^ k =
    sineTransform m * diagonal (fun i ↦ tauEigenvalues m w i ^ k) * sineTransform m := by
  induction k with
  | zero => simp only [pow_zero, diagonal_one, Matrix.mul_one, sineTransform_mul_self]
  | succ k ih =>
    rw [pow_succ, ih, tauMatrix_eq_sineTransform_mul_diagonal m w, sineTransform_conj_mul]
    simp_rw [pow_succ]

/-- The trace of `tauMatrix m w` equals the sum of `tauEigenvalues m w`. -/
theorem trace_tauMatrix_eq_sum (m : ℕ) (w : ℕ → ℝ) :
    (tauMatrix m w).trace = ∑ i : Fin m, tauEigenvalues m w i := by
  rw [tauMatrix_eq_sineTransform_mul_diagonal, trace_mul_cycle, sineTransform_mul_self,
    Matrix.one_mul, trace_diagonal]

/-- The determinant of `tauMatrix m w` equals the product of `tauEigenvalues m w`. -/
theorem det_tauMatrix_eq_prod (m : ℕ) (w : ℕ → ℝ) :
    (tauMatrix m w).det = ∏ i : Fin m, tauEigenvalues m w i := by
  rw [tauMatrix_eq_sineTransform_mul_diagonal, det_mul, det_mul, det_diagonal,
    mul_right_comm, ← det_mul, sineTransform_mul_self, det_one, one_mul]

/-- Spectral diagonalization of the inverse `(tauMatrix m w)⁻¹` when every eigenvalue is nonzero. -/
theorem tauMatrix_inv {m : ℕ} {w : ℕ → ℝ} (hw : ∀ i : Fin m, tauEigenvalues m w i ≠ 0) :
    (tauMatrix m w)⁻¹ =
      sineTransform m * diagonal (fun i ↦ (tauEigenvalues m w i)⁻¹) * sineTransform m := by
  refine inv_eq_left_inv ?_
  rw [tauMatrix_eq_sineTransform_mul_diagonal m w, sineTransform_conj_mul]
  rw [show diagonal (fun i ↦ (tauEigenvalues m w i)⁻¹ * tauEigenvalues m w i) = 1 by
    rw [← diagonal_one]; exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hw i)),
    Matrix.mul_one, sineTransform_mul_self]
end Diagonalization

/-! ### 4. Spectral Positivity, Extremal Eigenvalues, and Diagonal Dominance -/

section SpectralPositivity

private lemma tauMatrix_eq_star_sineTransform_conj (m : ℕ) (w : ℕ → ℝ) :
    tauMatrix m w = star (sineTransform m) * diagonal (tauEigenvalues m w) * sineTransform m := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    (isSymm_sineTransform m).eq, tauMatrix_eq_sineTransform_mul_diagonal]

/-- `tauMatrix m w` is positive semidefinite iff all `tauEigenvalues m w` are nonnegative. -/
theorem posSemidef_tauMatrix_iff (m : ℕ) (w : ℕ → ℝ) :
    (tauMatrix m w).PosSemidef ↔ ∀ i : Fin m, 0 ≤ tauEigenvalues m w i := by
  rw [tauMatrix_eq_star_sineTransform_conj,
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (isUnit_sineTransform m),
    posSemidef_diagonal_iff]

/-- `tauMatrix m w` is positive definite iff all `tauEigenvalues m w` are strictly positive. -/
theorem posDef_tauMatrix_iff (m : ℕ) (w : ℕ → ℝ) :
    (tauMatrix m w).PosDef ↔ ∀ i : Fin m, 0 < tauEigenvalues m w i := by
  rw [tauMatrix_eq_star_sineTransform_conj,
    Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_sineTransform m), posDef_diagonal_iff]

theorem tauMatrix_posDef_of_tauEigenvalues_pos {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i : Fin m, 0 < tauEigenvalues m w i) : (tauMatrix m w).PosDef :=
  (posDef_tauMatrix_iff m w).mpr hw

/-- `tauMatrix m w` is invertible iff all `tauEigenvalues m w` are nonzero. -/
theorem isUnit_tauMatrix_iff (m : ℕ) (w : ℕ → ℝ) :
    IsUnit (tauMatrix m w) ↔ ∀ i : Fin m, tauEigenvalues m w i ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_tauMatrix_eq_prod, Finset.prod_ne_zero_iff]
  simp

theorem tauMatrix_isUnit_of_tauEigenvalues_ne_zero {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i : Fin m, tauEigenvalues m w i ≠ 0) : IsUnit (tauMatrix m w) :=
  (isUnit_tauMatrix_iff m w).mpr hw

/-- For `m ≠ 0`, `(isHermitian_tauMatrix m w).minEigenvalue` equals the minimum of
`tauEigenvalues m w`. -/
theorem minEigenvalue_tauMatrix_eq (m : ℕ) [NeZero m] (w : ℕ → ℝ) :
    (isHermitian_tauMatrix m w).minEigenvalue =
      Finset.univ.inf' Finset.univ_nonempty (tauEigenvalues m w) := by
  set hT := isHermitian_tauMatrix m w
  set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (tauEigenvalues m w)
  have hQ_dot : ∀ x : Fin m → ℝ, (sineTransform m *ᵥ x) ⬝ᵥ (sineTransform m *ᵥ x) = x ⬝ᵥ x := by
    intro x; rw [dotProduct_mulVec]
    conv_lhs => left; right; rw [← (isSymm_sineTransform m).eq]
    rw [vecMul_transpose, mulVec_mulVec, sineTransform_mul_self, one_mulVec]
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · let v : Fin m → ℝ := sineTransform m *ᵥ Pi.single i 1
    have hv_norm : v ⬝ᵥ v = 1 := by rw [hQ_dot]; simp
    have hsingle : Pi.single i (tauEigenvalues m w i * 1) =
        tauEigenvalues m w i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hv_eig : tauMatrix m w *ᵥ v = tauEigenvalues m w i • v := by
      calc tauMatrix m w *ᵥ v
          = sineTransform m *ᵥ (diagonal (tauEigenvalues m w) *ᵥ Pi.single i 1) := by
            simp only [v, mulVec_mulVec, tauMatrix_mul_sineTransform]
        _ = tauEigenvalues m w i • v := by rw [diagonal_mulVec_single, hsingle, mulVec_smul]
    have hray := hT.minEigenvalue_mul_dotProduct_le v
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm] at hray; linarith
  · have hquad_ge : ∀ x : Fin m → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (tauMatrix m w *ᵥ x) := fun x ↦ by
      let y : Fin m → ℝ := sineTransform m *ᵥ x
      have hy_eq : x ⬝ᵥ (tauMatrix m w *ᵥ x) = y ⬝ᵥ (diagonal (tauEigenvalues m w) *ᵥ y) := by
        rw [tauMatrix_eq_sineTransform_mul_diagonal, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec]
        conv_lhs => left; right; rw [← (isSymm_sineTransform m).eq]
        rw [vecMul_transpose]
      rw [hy_eq, ← hQ_dot x]; simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [Finset.inf'_le (tauEigenvalues m w) (Finset.mem_univ i), mul_self_nonneg (y i)]
    obtain ⟨k, hk⟩ := hT.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin m → ℝ := (hT.eigenvectorBasis k).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hsq : v ⬝ᵥ v = ‖(hT.eigenvectorBasis k : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [hsq, hT.eigenvectorBasis.norm_eq_one k, one_pow]
    have hv_eig : tauMatrix m w *ᵥ v = hT.minEigenvalue • v := hk ▸ hT.mulVec_eigenvectorBasis k
    have hq := hquad_ge v; rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm] at hq; linarith

/-- For `m ≠ 0`, `(isHermitian_tauMatrix m w).maxEigenvalue` equals the maximum of
`tauEigenvalues m w`. -/
theorem maxEigenvalue_tauMatrix_eq (m : ℕ) [NeZero m] (w : ℕ → ℝ) :
    (isHermitian_tauMatrix m w).maxEigenvalue =
      Finset.univ.sup' Finset.univ_nonempty (tauEigenvalues m w) := by
  have hneg := IsHermitian.minEigenvalue_congr (tauMatrix_neg m w).symm
    (isHermitian_tauMatrix m w).neg (isHermitian_tauMatrix m (-w))
  have hmax : (isHermitian_tauMatrix m w).maxEigenvalue =
      -(isHermitian_tauMatrix m (-w)).minEigenvalue := by
    linarith [(isHermitian_tauMatrix m w).minEigenvalue_neg, hneg]
  rw [hmax, minEigenvalue_tauMatrix_eq m (-w), tauEigenvalues_neg]
  refine le_antisymm (neg_le.mpr <| Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rw [Pi.neg_apply, neg_le_neg_iff]; exact Finset.le_sup' (tauEigenvalues m w) (Finset.mem_univ i)
  · have hle := Finset.inf'_le (s := Finset.univ) (-tauEigenvalues m w) (Finset.mem_univ i)
    rw [Pi.neg_apply] at hle; linarith

/-- Uniform Gershgorin-type bound `|tauEigenvalues m w i - w 0| ≤ 2 * ∑ k ∈ Ico 1 m, |w k|`. -/
theorem abs_tauEigenvalues_sub_le (m : ℕ) (w : ℕ → ℝ) (i : Fin m) :
    |tauEigenvalues m w i - w 0| ≤ 2 * ∑ k ∈ Finset.Ico 1 m, |w k| := by
  rw [tauEigenvalues_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **Diagonal-dominance eigenvalue lower bound**: if `w k ≤ 0` for all `1 ≤ k < m`, then
`w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k ≤ tauEigenvalues m w i`. -/
theorem tauEigenvalues_ge_of_nonpos {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 1 m, w k ≤ 0) (i : Fin m) :
    w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k ≤ tauEigenvalues m w i := by
  rw [tauEigenvalues_apply]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.sum_le_sum fun k hk ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.cos_le_one _) (hw k hk)

/-- Diagonal-dominance positive semidefiniteness of `tauMatrix m w`. -/
theorem posSemidef_tauMatrix_of_diag_dom {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 1 m, w k ≤ 0) (hdom : 0 ≤ w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k) :
    (tauMatrix m w).PosSemidef :=
  (posSemidef_tauMatrix_iff m w).mpr fun i ↦ hdom.trans (tauEigenvalues_ge_of_nonpos hw i)

/-- **Diagonal-dominance positive-definiteness theorem**: if `w k ≤ 0` for `1 ≤ k < m` and
`0 < w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k`, then `tauMatrix m w` is positive definite. -/
theorem posDef_tauMatrix_of_diag_dom {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 1 m, w k ≤ 0) (hdom : 0 < w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k) :
    (tauMatrix m w).PosDef :=
  tauMatrix_posDef_of_tauEigenvalues_pos fun i ↦ hdom.trans_le (tauEigenvalues_ge_of_nonpos hw i)

/-- Diagonal-dominance lower bound on `(isHermitian_tauMatrix m w).minEigenvalue`. -/
theorem minEigenvalue_tauMatrix_ge_of_diag_dom {m : ℕ} [NeZero m] {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Ico 1 m, w k ≤ 0) :
    w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k ≤ (isHermitian_tauMatrix m w).minEigenvalue := by
  rw [minEigenvalue_tauMatrix_eq m w]
  exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ tauEigenvalues_ge_of_nonpos hw i
end SpectralPositivity

/-! ### 5. Concrete `Fin 3` and `Fin 4` Positive and Indefinite Witnesses -/

section Witnesses

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma tauEigenvalues_fin_three (w : ℕ → ℝ) :
    tauEigenvalues 3 w 0 = w 0 + Real.sqrt 2 * w 1 ∧
      tauEigenvalues 3 w 1 = w 0 - 2 * w 2 ∧ tauEigenvalues 3 w 2 = w 0 - Real.sqrt 2 * w 1 := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [tauEigenvalues_apply, hIco, Finset.sum_pair (by decide)]
  · simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.pi / (3 + 1 : ℝ) = Real.pi / 4 by ring,
      show Real.pi * 2 / (3 + 1 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_four, Real.cos_pi_div_two]; ring
  · simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.pi * (1 + 1 : ℝ) * 1 / (3 + 1 : ℝ) = Real.pi / 2 by ring,
      show Real.pi * (1 + 1 : ℝ) * 2 / (3 + 1 : ℝ) = Real.pi by ring,
      Real.cos_pi_div_two, Real.cos_pi]; ring
  · simp only [Fin.val_two, Nat.cast_ofNat, Nat.cast_one]
    rw [show Real.pi * (2 + 1 : ℝ) * 1 / (3 + 1 : ℝ) = 3 * Real.pi / 4 by ring,
      show Real.pi * (2 + 1 : ℝ) * 2 / (3 + 1 : ℝ) = Real.pi + Real.pi / 2 by ring,
      cos_three_pi_div_four, Real.cos_add_pi_div_two, Real.sin_pi]; ring

private lemma minEigenvalue_fin_three_of_le (w : ℕ → ℝ) {μ : ℝ} {i₀ : Fin 3}
    (hi₀ : tauEigenvalues 3 w i₀ = μ) (h0 : μ ≤ tauEigenvalues 3 w 0)
    (h1 : μ ≤ tauEigenvalues 3 w 1) (h2 : μ ≤ tauEigenvalues 3 w 2) :
    (isHermitian_tauMatrix 3 w).minEigenvalue = μ := by
  rw [minEigenvalue_tauMatrix_eq 3 w]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq hi₀)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i <;> assumption

/-- **Concrete `Fin 3` positive witness (1D Dirichlet Laplacian at the diagonal-dominance
boundary)**: for `w = (2, -1, 0, ...)`, `tauHankel 3 w = 0`, `tauMatrix 3 w = symmToeplitz 3 w`,
and `w 0 + 2 * ∑_{k=1}^2 w k = 0`, yet `tauMatrix 3 w` is diagonalized by `sineTransform 3` with
eigenvalues `2 - √2, 2, 2 + √2`, hence is positive definite with `minEigenvalue = 2 - √2 > 0`. -/
theorem tauMatrix_laplacian_fin_three_witness :
    let w : ℕ → ℝ := fun k ↦ if k = 0 then 2 else if k = 1 then -1 else 0
    tauHankel 3 w = 0 ∧ tauMatrix 3 w = symmToeplitz 3 w ∧ w 0 + 2 * ∑ k ∈ Finset.Ico 1 3, w k = 0 ∧
      tauMatrix 3 w = sineTransform 3 * diagonal (tauEigenvalues 3 w) * sineTransform 3 ∧
      tauEigenvalues 3 w 0 = 2 - Real.sqrt 2 ∧ tauEigenvalues 3 w 1 = 2 ∧
      tauEigenvalues 3 w 2 = 2 + Real.sqrt 2 ∧ (tauMatrix 3 w).PosDef ∧
      (isHermitian_tauMatrix 3 w).minEigenvalue = 2 - Real.sqrt 2 ∧
      0 < (isHermitian_tauMatrix 3 w).minEigenvalue := by
  dsimp only; let w : ℕ → ℝ := fun k ↦ if k = 0 then 2 else if k = 1 then -1 else 0
  have htridiag : ∀ k ∈ Finset.Ico 2 3, w k = 0 := fun k hk ↦ by
    obtain rfl : k = 2 := by have := Finset.mem_Ico.mp hk; omega
    simp [w]
  have hsum : w 0 + 2 * ∑ k ∈ Finset.Ico 1 3, w k = 0 := by
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]; norm_num [w]
  obtain ⟨e0, e1, e2⟩ := tauEigenvalues_fin_three w
  have h0 : tauEigenvalues 3 w 0 = 2 - Real.sqrt 2 := by rw [e0]; norm_num [w]; ring
  have h1 : tauEigenvalues 3 w 1 = 2 := by rw [e1]; norm_num [w]
  have h2 : tauEigenvalues 3 w 2 = 2 + Real.sqrt 2 := by rw [e2]; norm_num [w]
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_eigs : ∀ i : Fin 3, 0 < tauEigenvalues 3 w i := fun i ↦ by
    fin_cases i
    · change 0 < tauEigenvalues 3 w 0; rw [h0]; linarith
    · change 0 < tauEigenvalues 3 w 1; rw [h1]; norm_num
    · change 0 < tauEigenvalues 3 w 2; rw [h2]; linarith [Real.sqrt_nonneg 2]
  have hmin := minEigenvalue_fin_three_of_le w h0 h0.symm.le
    (by rw [h1]; linarith [Real.sqrt_nonneg 2]) (by rw [h2]; linarith [Real.sqrt_nonneg 2])
  exact ⟨tauHankel_eq_zero_of_tridiag htridiag, tauMatrix_eq_symmToeplitz_of_tridiag htridiag,
    hsum, tauMatrix_eq_sineTransform_mul_diagonal 3 w, h0, h1, h2,
    tauMatrix_posDef_of_tauEigenvalues_pos hpos_eigs, hmin, by rw [hmin]; linarith⟩

/-- **Concrete `Fin 4` strictly diagonally dominant positive witness with nonzero Hankel part**:
for `w = (5, -1, -1/2, -1/4, 0, ...)`, `tauHankel 4 w ≠ 0`, `w k ≤ 0` for `1 ≤ k < 4`, and
`w 0 + 2 * ∑_{k=1}^3 w k = 3 / 2 > 0`, so `tauMatrix 4 w` is positive definite with
`3 / 2 ≤ minEigenvalue`. -/
theorem tauMatrix_diagDom_fin_four_witness :
    let w : ℕ → ℝ := fun k ↦ if k = 0 then 5 else if k = 1 then -1
      else if k = 2 then -(1 / 2) else if k = 3 then -(1 / 4) else 0
    tauHankel 4 w ≠ 0 ∧ tauHankel 4 w 0 0 = -(1 / 2) ∧ tauHankel 4 w 0 1 = -(1 / 4) ∧
      (∀ k ∈ Finset.Ico 1 4, w k ≤ 0) ∧ w 0 + 2 * ∑ k ∈ Finset.Ico 1 4, w k = 3 / 2 ∧
      tauMatrix 4 w = sineTransform 4 * diagonal (tauEigenvalues 4 w) * sineTransform 4 ∧
      (tauMatrix 4 w).PosDef ∧ 3 / 2 ≤ (isHermitian_tauMatrix 4 w).minEigenvalue := by
  dsimp only; let w : ℕ → ℝ := fun k ↦ if k = 0 then 5 else if k = 1 then -1
    else if k = 2 then -(1 / 2) else if k = 3 then -(1 / 4) else 0
  have hh00 : tauHankel 4 w 0 0 = -(1 / 2) := by simp [w]
  have hh01 : tauHankel 4 w 0 1 = -(1 / 4) := by simp [w]
  have hh_ne : tauHankel 4 w ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
    rw [hh00, Matrix.zero_apply] at h00; norm_num at h00
  have hnonpos : ∀ k ∈ Finset.Ico 1 4, w k ≤ 0 := fun k hk ↦ by
    have hmem : k = 1 ∨ k = 2 ∨ k = 3 := by have := Finset.mem_Ico.mp hk; omega
    rcases hmem with rfl | rfl | rfl <;> norm_num [w]
  have hdom : w 0 + 2 * ∑ k ∈ Finset.Ico 1 4, w k = 3 / 2 := by
    rw [show Finset.Ico 1 4 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [w]
  exact ⟨hh_ne, hh00, hh01, hnonpos, hdom, tauMatrix_eq_sineTransform_mul_diagonal 4 w,
    posDef_tauMatrix_of_diag_dom hnonpos (by rw [hdom]; norm_num),
    hdom ▸ minEigenvalue_tauMatrix_ge_of_diag_dom hnonpos⟩

/-- **Concrete `Fin 3` Toeplitz-vs-`τ` separation and indefiniteness witness**: for
`w = (2, 0, 3/2, 0, ...)`, `symmToeplitz 3 w` is positive definite, whereas `tauMatrix 3 w` has
eigenvalues `2, -1, 2`, is indefinite, and has `minEigenvalue = -1`. -/
theorem tauMatrix_indefinite_fin_three_witness :
    let w : ℕ → ℝ := fun k ↦ if k = 0 then 2 else if k = 2 then 3 / 2 else 0
    (symmToeplitz 3 w).PosDef ∧
      tauMatrix 3 w = sineTransform 3 * diagonal (tauEigenvalues 3 w) * sineTransform 3 ∧
      tauEigenvalues 3 w 0 = 2 ∧ tauEigenvalues 3 w 1 = -1 ∧ tauEigenvalues 3 w 2 = 2 ∧
      ¬ (tauMatrix 3 w).PosSemidef ∧ ¬ (tauMatrix 3 w).PosDef ∧
      ¬ (-tauMatrix 3 w).PosSemidef ∧ (isHermitian_tauMatrix 3 w).minEigenvalue = -1 := by
  dsimp only; let w : ℕ → ℝ := fun k ↦ if k = 0 then 2 else if k = 2 then 3 / 2 else 0
  have htoe_pd : (symmToeplitz 3 w).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_symmToeplitz 3 w) fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    rw [show star x ⬝ᵥ (symmToeplitz 3 w *ᵥ x) =
        3 / 2 * (x 0 + x 2) ^ 2 + 1 / 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 1 / 2 * x 2 ^ 2 by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, symmToeplitz_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num [w]; ring]
    rcases hx_ne with h0 | h1 | h2
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0), sq_nonneg (x 2)]
    · have := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0), sq_nonneg (x 1)]
  obtain ⟨e0, e1, e2⟩ := tauEigenvalues_fin_three w
  have h0 : tauEigenvalues 3 w 0 = 2 := by rw [e0]; norm_num [w]
  have h1 : tauEigenvalues 3 w 1 = -1 := by rw [e1]; norm_num [w]
  have h2 : tauEigenvalues 3 w 2 = 2 := by rw [e2]; norm_num [w]
  have hnot_psd : ¬ (tauMatrix 3 w).PosSemidef := fun h ↦ by
    have := (posSemidef_tauMatrix_iff 3 w).mp h 1; linarith
  have hnot_neg_psd : ¬ (-tauMatrix 3 w).PosSemidef := fun h ↦ by
    rw [← tauMatrix_neg] at h; have := (posSemidef_tauMatrix_iff 3 (-w)).mp h 0
    rw [tauEigenvalues_neg, Pi.neg_apply, h0] at this; linarith
  have hmin := minEigenvalue_fin_three_of_le w h1 (by rw [h0]; norm_num) h1.symm.le
    (by rw [h2]; norm_num)
  exact ⟨htoe_pd, tauMatrix_eq_sineTransform_mul_diagonal 3 w, h0, h1, h2, hnot_psd,
    fun h ↦ hnot_psd h.posSemidef, hnot_neg_psd, hmin⟩

/-- **Concrete `Fin 4` indefinite witness with nonzero Hankel part**: for
`w = (1, -2, -1/4, 0, ...)`, `tauHankel 4 w ≠ 0`, `tauEigenvalues 4 w 0 < 0`, and
`0 < tauEigenvalues 4 w 3`, so `tauMatrix 4 w` is indefinite. -/
theorem tauMatrix_indefinite_fin_four_witness :
    let w : ℕ → ℝ :=
      fun k ↦ if k = 0 then 1 else if k = 1 then -2 else if k = 2 then -(1 / 4) else 0
    tauHankel 4 w ≠ 0 ∧
      tauMatrix 4 w = sineTransform 4 * diagonal (tauEigenvalues 4 w) * sineTransform 4 ∧
      tauEigenvalues 4 w 0 < 0 ∧ 0 < tauEigenvalues 4 w 3 ∧
      ¬ (tauMatrix 4 w).PosSemidef ∧ ¬ (tauMatrix 4 w).PosDef ∧ ¬ (-tauMatrix 4 w).PosSemidef := by
  dsimp only
  let w : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -2 else if k = 2 then -(1 / 4) else 0
  have hh_ne : tauHankel 4 w ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
    simp only [tauHankel_apply, Fin.val_zero, zero_add, Nat.reduceLeDiff, ↓reduceIte, w] at h00
    rw [Matrix.zero_apply] at h00; norm_num at h00
  have hcos_gt : 1 / 2 < Real.cos (Real.pi / 5) := Real.cos_pi_div_three ▸
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hcos4 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have hIco4 : Finset.Ico 1 4 = {1, 2, 3} := by decide
  have h0 : tauEigenvalues 4 w 0 < 0 := by
    rw [tauEigenvalues_apply, hIco4, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show w 0 = 1 from rfl, show w 1 = -2 from rfl, show w 2 = -(1 / 4) from rfl,
      show w 3 = 0 from rfl, show ((0 : Fin 4).val : ℝ) = 0 by simp]; push_cast
    rw [show Real.pi * (0 + 1 : ℝ) * 1 / (4 + 1 : ℝ) = Real.pi / 5 by ring,
      show Real.pi * (0 + 1 : ℝ) * 2 / (4 + 1 : ℝ) = 2 * Real.pi / 5 by ring]
    linarith [(abs_le.mp (Real.abs_cos_le_one (2 * Real.pi / 5))).1]
  have h3 : 0 < tauEigenvalues 4 w 3 := by
    rw [tauEigenvalues_apply, hIco4, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show w 0 = 1 from rfl, show w 1 = -2 from rfl, show w 2 = -(1 / 4) from rfl,
      show w 3 = 0 from rfl, show ((3 : Fin 4).val : ℝ) = 3 by simp]; push_cast
    rw [show Real.pi * (3 + 1 : ℝ) * 1 / (4 + 1 : ℝ) = 4 * Real.pi / 5 by ring,
      show Real.pi * (3 + 1 : ℝ) * 2 / (4 + 1 : ℝ) = 8 * Real.pi / 5 by ring, hcos4]
    linarith [(abs_le.mp (Real.abs_cos_le_one (8 * Real.pi / 5))).2]
  have hnot_psd : ¬ (tauMatrix 4 w).PosSemidef := fun h ↦ by
    have := (posSemidef_tauMatrix_iff 4 w).mp h 0; linarith
  have hnot_neg_psd : ¬ (-tauMatrix 4 w).PosSemidef := fun h ↦ by
    rw [← tauMatrix_neg] at h; have := (posSemidef_tauMatrix_iff 4 (-w)).mp h 3
    rw [tauEigenvalues_neg, Pi.neg_apply] at this; linarith
  exact ⟨hh_ne, tauMatrix_eq_sineTransform_mul_diagonal 4 w, h0, h3, hnot_psd,
    fun h ↦ hnot_psd h.posSemidef, hnot_neg_psd⟩
end Witnesses

end Matrix
