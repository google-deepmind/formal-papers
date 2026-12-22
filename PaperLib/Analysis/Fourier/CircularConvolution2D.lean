module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Rectangular 2D Unitary DFT, Circular Convolution, and BCCB Diagonalization

Matrix-level 1D and rectangular 2D unitary discrete Fourier transforms on `Fin n`,
`Fin nr × Fin nc`, and flattened grids `Fin (nr * nc)` via `finProdFinEquiv`, with 2D circular
shift, reflection, convolution, real and Hermitian auto-correlation, Wiener–Khinchin and
fourth-moment Parseval identities, and spectral diagonalization of BCCB matrices.

## Main declarations

* `Matrix.unitaryDFT1D`, `Matrix.unitaryDFT2D`, `Matrix.unitaryDFT2DFlat`: 1D, Kronecker 2D, and
  flattened unitary DFT matrices, unitarity, Plancherel/Parseval, and conjugate symmetry.
* `Matrix.circShift2D`, `Matrix.reflect2D`, `Matrix.circConv2D`,
  `Matrix.unitaryDFT2D_mulVec_circConv2D`: 2D circular shift, reflection, convolution, and the
  2D circular convolution theorem.
* `Matrix.circCorr2D`, `Matrix.circCorr2DComplex`, `Matrix.unitaryDFT2D_mulVec_circCorr2DComplex`,
  `Matrix.unitaryDFT2D_mulVec_circCorr2D`, `Matrix.sum_norm_sq_circCorr2DComplex`,
  `Matrix.sum_sq_circCorr2D`, `Matrix.sum_sq_circCorr2D_flat`: real/complex auto-correlation,
  Wiener–Khinchin theorem, and fourth-moment Parseval identities.
* `Matrix.IsBCCB2D`, `Matrix.bccb2D`, `Matrix.isBCCB2D_iff_exists_diagonal_unitaryDFT2D`,
  `Matrix.IsBCCB2D.eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat`,
  `Matrix.IsBCCB2D.exists_hermitian_diagonal_of_real`, `Matrix.exists_nontrivial_isBCCB2D`,
  `Matrix.exists_not_isBCCB2D`: BCCB diagonalization and `Fin 2 × Fin 2` witnesses.
-/

public section

open scoped BigOperators Kronecker Matrix Real

namespace Matrix

section PhaseHelpers

private noncomputable def dftPhase (n : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)))

private lemma dftPhase_zero (n : ℕ) : dftPhase n 0 = 1 := by simp [dftPhase]

private lemma dftPhase_add (n : ℕ) (a b : ℤ) :
    dftPhase n (a + b) = dftPhase n a * dftPhase n b := by
  rw [dftPhase, dftPhase, dftPhase, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma dftPhase_neg (n : ℕ) (a : ℤ) : dftPhase n (-a) = star (dftPhase n a) := by
  rw [dftPhase, dftPhase, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]; ring

private lemma dftPhase_sub (n : ℕ) (a b : ℤ) :
    dftPhase n (a - b) = dftPhase n a * star (dftPhase n b) := by
  rw [sub_eq_add_neg, dftPhase_add, dftPhase_neg]

private lemma dftPhase_mul_nat (n : ℕ) (a : ℤ) (m : ℕ) :
    dftPhase n (a * m) = (dftPhase n a) ^ m := by
  rw [dftPhase, dftPhase, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

private lemma dftPhase_star_mul_self (n : ℕ) (a : ℤ) : star (dftPhase n a) * dftPhase n a = 1 := by
  rw [← dftPhase_neg, ← dftPhase_add, neg_add_cancel, dftPhase_zero]

private lemma dftPhase_add_mul_period (n : ℕ) [NeZero n] (a q : ℤ) :
    dftPhase n (a + q * n) = dftPhase n a := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have harg : -(2 * ↑Real.pi * Complex.I * ((q * n : ℤ) : ℂ) / (n : ℂ)) =
      ((-q : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hn]
  rw [dftPhase_add, show dftPhase n (q * n) = 1 by
    rw [dftPhase, harg, Complex.exp_int_mul_two_pi_mul_I], mul_one]

private lemma dftPhase_mod_add (n : ℕ) [NeZero n] (k a b : Fin n) :
    dftPhase n ((k.val : ℤ) * ((a + b).val : ℤ)) =
      dftPhase n ((k.val : ℤ) * (a.val : ℤ)) * dftPhase n ((k.val : ℤ) * (b.val : ℤ)) := by
  set q : ℕ := (a.val + b.val) / n
  have hdiv : a.val + b.val = (a + b).val + q * n := by
    rw [Fin.val_add, mul_comm q n]; exact (Nat.mod_add_div (a.val + b.val) n).symm
  have hmul : (k.val : ℤ) * (a.val : ℤ) + (k.val : ℤ) * (b.val : ℤ) =
      (k.val : ℤ) * ((a + b).val : ℤ) + ((k.val : ℤ) * (q : ℤ)) * n := by
    exact_mod_cast (show k.val * a.val + k.val * b.val = k.val * (a + b).val + k.val * q * n by
      have := congrArg (k.val * ·) hdiv; linarith)
  rw [← dftPhase_add, hmul, dftPhase_add_mul_period]

private lemma dftPhase_mod_neg (n : ℕ) [NeZero n] (k a : Fin n) :
    dftPhase n ((k.val : ℤ) * ((-a).val : ℤ)) =
      star (dftPhase n ((k.val : ℤ) * (a.val : ℤ))) := by
  have h1 := dftPhase_mod_add n k a (-a)
  rw [add_neg_cancel, Fin.val_zero, Nat.cast_zero, mul_zero, dftPhase_zero] at h1
  linear_combination -dftPhase n ((k.val : ℤ) * ((-a).val : ℤ)) *
    dftPhase_star_mul_self n ((k.val : ℤ) * (a.val : ℤ)) -
    star (dftPhase n ((k.val : ℤ) * (a.val : ℤ))) * h1

private lemma dftPhase_shift_cancel (n : ℕ) [NeZero n] (ξ p₁ p₂ s : Fin n) :
    star (dftPhase n ((ξ.val : ℤ) * ((p₁ + s).val : ℤ))) *
      dftPhase n ((ξ.val : ℤ) * ((p₂ + s).val : ℤ)) =
    star (dftPhase n ((ξ.val : ℤ) * (p₁.val : ℤ))) *
      dftPhase n ((ξ.val : ℤ) * (p₂.val : ℤ)) := by
  rw [dftPhase_mod_add n ξ p₁ s, dftPhase_mod_add n ξ p₂ s, star_mul']
  linear_combination (star (dftPhase n ((ξ.val : ℤ) * (p₁.val : ℤ))) *
    dftPhase n ((ξ.val : ℤ) * (p₂.val : ℤ))) *
    dftPhase_star_mul_self n ((ξ.val : ℤ) * (s.val : ℤ))

private lemma dftPhase_ne_one_of_abs_lt {n : ℕ} [NeZero n] {d : ℤ}
    (hd0 : d ≠ 0) (hdn : |d| < n) : dftPhase n d ≠ 1 := by
  intro heq; set θ : ℝ := -(2 * Real.pi * (d : ℝ) / (n : ℝ))
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hθ_lt : |θ| < 2 * Real.pi := by
    rw [show |θ| = (2 * Real.pi) * (|(d : ℝ)| / (n : ℝ)) by
      simp only [θ, abs_neg, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hn, mul_div_assoc]]
    have : |(d : ℝ)| / (n : ℝ) < 1 := (div_lt_one hn).mpr (by exact_mod_cast hdn); nlinarith
  have hre : Real.cos θ = 1 := by
    have hexp : dftPhase n d = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [dftPhase]; congr 1; simp only [θ]; push_cast; ring
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (hexp.symm.trans heq)
  have hθ0 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hθ_lt).1 (abs_lt.mp hθ_lt).2).mp hre
  simp only [θ, neg_eq_zero, div_eq_zero_iff, mul_eq_zero, hn.ne', or_false, hpi.ne',
    false_or] at hθ0
  exact Int.cast_ne_zero.mpr hd0 hθ0

private lemma sum_dftPhase_fin (n : ℕ) [NeZero n] (k l : Fin n) :
    ∑ j : Fin n, dftPhase n (((k.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ)) =
      if k = l then (n : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp [dftPhase_zero]
  · simp only [hkl, ↓reduceIte]; set d : ℤ := (k.val : ℤ) - (l.val : ℤ)
    have hd0 : d ≠ 0 := fun h0 ↦ hkl (Fin.ext (by omega))
    have hdn : |d| < (n : ℤ) := by have := k.isLt; have := l.isLt; rw [abs_lt]; omega
    have hpow : (dftPhase n d) ^ n = 1 := by
      rw [← dftPhase_mul_nat, show d * (n : ℤ) = 0 + d * (n : ℤ) by ring,
        dftPhase_add_mul_period, dftPhase_zero]
    have hsum : (∑ j : Fin n, dftPhase n (d * (j.val : ℤ))) =
        ∑ j ∈ Finset.range n, (dftPhase n d) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ dftPhase_mul_nat n d j.val
    rw [hsum, geom_sum_eq (dftPhase_ne_one_of_abs_lt hd0 hdn), hpow, sub_self, zero_div]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private lemma sqrt_mul_nat (nr nc : ℕ) :
    (Real.sqrt nr : ℂ)⁻¹ * (Real.sqrt nc : ℂ)⁻¹ = (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg nr), Complex.ofReal_mul, mul_inv, mul_comm]

private lemma sum_norm_sq_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (x : ι → ℂ) :
    ∑ k : ι, ‖(U *ᵥ x) k‖ ^ 2 = ∑ j : ι, ‖x j‖ ^ 2 := by
  have hdot : dotProduct (star (U *ᵥ x)) (U *ᵥ x) = dotProduct (star x) x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have hre : ∀ v : ι → ℂ, (dotProduct (star v) v).re = ∑ i : ι, ‖v i‖ ^ 2 := fun v ↦ by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_re]
  simpa only [hre] using congrArg Complex.re hdot

end PhaseHelpers

/-! ### 1D Unitary Discrete Fourier Transform -/

section UnitaryDFT1D

/-- The 1D unitary DFT matrix $F_n \in \mathbb{C}^{n \times n}$ with entry
$(F_n)_{k, j} = n^{-1/2} \exp(-2\pi i k j / n)$. -/
noncomputable def unitaryDFT1D (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun k j ↦ (Real.sqrt n : ℂ)⁻¹ *
    Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)))

theorem unitaryDFT1D_def (n : ℕ) :
    unitaryDFT1D n = of fun k j ↦ (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))) := by rfl

@[simp, grind =] theorem unitaryDFT1D_apply (n : ℕ) (k j : Fin n) :
    unitaryDFT1D n k j = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))) := by rfl

private lemma unitaryDFT1D_eq_phase (n : ℕ) (k j : Fin n) :
    unitaryDFT1D n k j = (Real.sqrt n : ℂ)⁻¹ * dftPhase n ((k.val : ℤ) * (j.val : ℤ)) := by
  rw [unitaryDFT1D_apply, dftPhase]; congr 2; push_cast; ring

/-- Symmetry of the 1D unitary DFT matrix: $F_n^\top = F_n$. -/
@[simp] theorem unitaryDFT1D_transpose (n : ℕ) :
    (unitaryDFT1D n)ᵀ = unitaryDFT1D n := by
  ext k j; simp only [transpose_apply, unitaryDFT1D_apply]; congr 2; ring

/-- Right unitarity of the 1D unitary DFT matrix: $F_n F_n^{\mathrm{H}} = I_n$. -/
@[simp] theorem unitaryDFT1D_mul_conjTranspose (n : ℕ) [NeZero n] :
    unitaryDFT1D n * (unitaryDFT1D n)ᴴ = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsq : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  ext k l; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ j : Fin n, unitaryDFT1D n k j * (unitaryDFT1D n)ᴴ j l =
      (n : ℂ)⁻¹ * dftPhase n (((k.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ)) := fun j ↦ by
    rw [conjTranspose_apply, unitaryDFT1D_eq_phase, unitaryDFT1D_eq_phase, star_mul',
      star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hsub : dftPhase n ((k.val : ℤ) * (j.val : ℤ)) *
        star (dftPhase n ((l.val : ℤ) * (j.val : ℤ))) =
        dftPhase n (((k.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ)) := by
      rw [← dftPhase_sub]; congr 1; ring
    linear_combination dftPhase n (((k.val : ℤ) - (l.val : ℤ)) * (j.val : ℤ)) * hsq +
      ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) * hsub
  simp_rw [hterm, ← Finset.mul_sum, sum_dftPhase_fin]
  by_cases hkl : k = l <;> simp [hkl, inv_mul_cancel₀ hn]

/-- Left unitarity of the 1D unitary DFT matrix: $F_n^{\mathrm{H}} F_n = I_n$. -/
@[simp] theorem conjTranspose_mul_unitaryDFT1D (n : ℕ) [NeZero n] :
    (unitaryDFT1D n)ᴴ * unitaryDFT1D n = 1 := by
  have htr : ((unitaryDFT1D n)ᴴ)ᵀ = (unitaryDFT1D n)ᴴ := by
    ext j k; simp only [transpose_apply, conjTranspose_apply, unitaryDFT1D_apply]; congr 3; ring
  simpa only [transpose_mul, transpose_one, unitaryDFT1D_transpose, htr] using
    congrArg Matrix.transpose (unitaryDFT1D_mul_conjTranspose n)

/-- Parseval/Plancherel norm-square identity for the 1D unitary DFT. -/
theorem sum_norm_sq_unitaryDFT1D_mulVec (n : ℕ) [NeZero n] (x : Fin n → ℂ) :
    ∑ k : Fin n, ‖(unitaryDFT1D n *ᵥ x) k‖ ^ 2 = ∑ j : Fin n, ‖x j‖ ^ 2 :=
  sum_norm_sq_of_unitary (conjTranspose_mul_unitaryDFT1D n) x

/-- Conjugate symmetry identity for the 1D unitary DFT of a complex vector. -/
theorem star_unitaryDFT1D_mulVec (n : ℕ) [NeZero n] (x : Fin n → ℂ) (k : Fin n) :
    star ((unitaryDFT1D n *ᵥ x) k) = (unitaryDFT1D n *ᵥ (fun j ↦ star (x j))) (-k) := by
  simp only [mulVec, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitaryDFT1D_eq_phase, unitaryDFT1D_eq_phase, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def,
    show dftPhase n (((-k).val : ℤ) * (j.val : ℤ)) =
      star (dftPhase n ((k.val : ℤ) * (j.val : ℤ))) by
      simpa [mul_comm] using dftPhase_mod_neg n j k]

/-- Hermitian (conjugate) symmetry of the 1D unitary DFT of a real signal. -/
theorem star_unitaryDFT1D_mulVec_real (n : ℕ) [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    star ((unitaryDFT1D n *ᵥ (fun j ↦ (x j : ℂ))) k) =
      (unitaryDFT1D n *ᵥ (fun j ↦ (x j : ℂ))) (-k) := by
  simpa [Complex.star_def] using star_unitaryDFT1D_mulVec n (fun j ↦ (x j : ℂ)) k

end UnitaryDFT1D

/-! ### Rectangular 2D Unitary DFT and Row-Major Flattening -/

section UnitaryDFT2D

variable (nr nc : ℕ)

/-- Rectangular 2D unitary DFT matrix $F_{n_r, n_c} = F_{n_r} \otimes F_{n_c}$. -/
noncomputable def unitaryDFT2D : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℂ :=
  unitaryDFT1D nr ⊗ₖ unitaryDFT1D nc

theorem unitaryDFT2D_def : unitaryDFT2D nr nc = unitaryDFT1D nr ⊗ₖ unitaryDFT1D nc := by rfl

@[simp, grind =] theorem unitaryDFT2D_apply (k j : Fin nr × Fin nc) :
    unitaryDFT2D nr nc k j = unitaryDFT1D nr k.1 j.1 * unitaryDFT1D nc k.2 j.2 := by rfl

private lemma unitaryDFT2D_eq_phase (k j : Fin nr × Fin nc) :
    unitaryDFT2D nr nc k j = (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ)⁻¹ *
      (dftPhase nr ((k.1.val : ℤ) * (j.1.val : ℤ)) *
        dftPhase nc ((k.2.val : ℤ) * (j.2.val : ℤ))) := by
  rw [unitaryDFT2D_apply, unitaryDFT1D_eq_phase, unitaryDFT1D_eq_phase, ← sqrt_mul_nat]; ring

/-- Symmetry of the 2D unitary DFT matrix: $F_{n_r, n_c}^\top = F_{n_r, n_c}$. -/
@[simp] theorem unitaryDFT2D_transpose : (unitaryDFT2D nr nc)ᵀ = unitaryDFT2D nr nc := by
  rw [unitaryDFT2D_def, ← kroneckerMap_transpose, unitaryDFT1D_transpose, unitaryDFT1D_transpose]

/-- Right unitarity of the 2D unitary DFT: $F_{n_r, n_c} F_{n_r, n_c}^{\mathrm{H}} = I$. -/
@[simp] theorem unitaryDFT2D_mul_conjTranspose [NeZero nr] [NeZero nc] :
    unitaryDFT2D nr nc * (unitaryDFT2D nr nc)ᴴ = 1 := by
  rw [unitaryDFT2D_def, conjTranspose_kronecker, ← mul_kronecker_mul,
    unitaryDFT1D_mul_conjTranspose, unitaryDFT1D_mul_conjTranspose, one_kronecker_one]

/-- Left unitarity of the 2D unitary DFT: $F_{n_r, n_c}^{\mathrm{H}} F_{n_r, n_c} = I$. -/
@[simp] theorem conjTranspose_mul_unitaryDFT2D [NeZero nr] [NeZero nc] :
    (unitaryDFT2D nr nc)ᴴ * unitaryDFT2D nr nc = 1 := by
  rw [unitaryDFT2D_def, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_mul_unitaryDFT1D, conjTranspose_mul_unitaryDFT1D, one_kronecker_one]

theorem unitaryDFT2D_conjTranspose_mulVec_self [NeZero nr] [NeZero nc]
    (x : Fin nr × Fin nc → ℂ) :
    (unitaryDFT2D nr nc)ᴴ *ᵥ (unitaryDFT2D nr nc *ᵥ x) = x := by
  rw [mulVec_mulVec, conjTranspose_mul_unitaryDFT2D, one_mulVec]

theorem unitaryDFT2D_mulVec_conjTranspose_self [NeZero nr] [NeZero nc]
    (x : Fin nr × Fin nc → ℂ) :
    unitaryDFT2D nr nc *ᵥ ((unitaryDFT2D nr nc)ᴴ *ᵥ x) = x := by
  rw [mulVec_mulVec, unitaryDFT2D_mul_conjTranspose, one_mulVec]

/-- Parseval/Plancherel norm-square identity for `Matrix.unitaryDFT2D`. -/
theorem sum_norm_sq_unitaryDFT2D_mulVec [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℂ) :
    ∑ p : Fin nr × Fin nc, ‖(unitaryDFT2D nr nc *ᵥ x) p‖ ^ 2 = ∑ p : Fin nr × Fin nc, ‖x p‖ ^ 2 :=
  sum_norm_sq_of_unitary (conjTranspose_mul_unitaryDFT2D nr nc) x

/-- Parseval/Plancherel identity for `Matrix.unitaryDFT2D` applied to a real 2D signal. -/
theorem sum_norm_sq_unitaryDFT2D_mulVec_real [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℝ) :
    ∑ p : Fin nr × Fin nc, ‖(unitaryDFT2D nr nc *ᵥ (fun q ↦ (x q : ℂ))) p‖ ^ 2 =
      ∑ p : Fin nr × Fin nc, (x p) ^ 2 := by
  rw [sum_norm_sq_unitaryDFT2D_mulVec]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Conjugate symmetry identity for the 2D unitary DFT of a complex signal. -/
theorem star_unitaryDFT2D_mulVec [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℂ)
    (k : Fin nr × Fin nc) :
    star ((unitaryDFT2D nr nc *ᵥ x) k) =
      (unitaryDFT2D nr nc *ᵥ (fun q ↦ star (x q))) (-k.1, -k.2) := by
  simp only [mulVec, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase, star_mul', star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    show dftPhase nr (((-k.1).val : ℤ) * (q.1.val : ℤ)) =
      star (dftPhase nr ((k.1.val : ℤ) * (q.1.val : ℤ))) by
      simpa [mul_comm] using dftPhase_mod_neg nr q.1 k.1,
    show dftPhase nc (((-k.2).val : ℤ) * (q.2.val : ℤ)) =
      star (dftPhase nc ((k.2.val : ℤ) * (q.2.val : ℤ))) by
      simpa [mul_comm] using dftPhase_mod_neg nc q.2 k.2]

/-- Hermitian (conjugate) symmetry of the 2D unitary DFT of a real signal. -/
theorem star_unitaryDFT2D_mulVec_real [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℝ)
    (k : Fin nr × Fin nc) :
    star ((unitaryDFT2D nr nc *ᵥ (fun q ↦ (x q : ℂ))) k) =
      (unitaryDFT2D nr nc *ᵥ (fun q ↦ (x q : ℂ))) (-k.1, -k.2) := by
  simpa [Complex.star_def] using star_unitaryDFT2D_mulVec nr nc (fun q ↦ (x q : ℂ)) k

/-- Row-major flattened 2D unitary DFT matrix on `Fin (nr * nc)`. -/
noncomputable def unitaryDFT2DFlat : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ :=
  reindex finProdFinEquiv finProdFinEquiv (unitaryDFT2D nr nc)

theorem unitaryDFT2DFlat_def :
    unitaryDFT2DFlat nr nc = reindex finProdFinEquiv finProdFinEquiv (unitaryDFT2D nr nc) := by rfl

@[simp, grind =] theorem unitaryDFT2DFlat_apply (i j : Fin (nr * nc)) :
    unitaryDFT2DFlat nr nc i j =
      unitaryDFT2D nr nc (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by rfl

@[simp] theorem unitaryDFT2DFlat_transpose :
    (unitaryDFT2DFlat nr nc)ᵀ = unitaryDFT2DFlat nr nc := by
  rw [unitaryDFT2DFlat_def, transpose_reindex, unitaryDFT2D_transpose]

/-- Right unitarity of `Matrix.unitaryDFT2DFlat`. -/
@[simp] theorem unitaryDFT2DFlat_mul_conjTranspose [NeZero nr] [NeZero nc] :
    unitaryDFT2DFlat nr nc * (unitaryDFT2DFlat nr nc)ᴴ = 1 := by
  rw [unitaryDFT2DFlat_def, conjTranspose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv, unitaryDFT2D_mul_conjTranspose, submatrix_one_equiv]

/-- Left unitarity of `Matrix.unitaryDFT2DFlat`. -/
@[simp] theorem conjTranspose_mul_unitaryDFT2DFlat [NeZero nr] [NeZero nc] :
    (unitaryDFT2DFlat nr nc)ᴴ * unitaryDFT2DFlat nr nc = 1 := by
  rw [unitaryDFT2DFlat_def, conjTranspose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv, conjTranspose_mul_unitaryDFT2D, submatrix_one_equiv]

/-- Intertwining between `Matrix.unitaryDFT2DFlat` and `Matrix.unitaryDFT2D`. -/
theorem unitaryDFT2DFlat_mulVec (x : Fin (nr * nc) → ℂ) :
    unitaryDFT2DFlat nr nc *ᵥ x =
      (unitaryDFT2D nr nc *ᵥ (x ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm := by
  ext i; simp only [mulVec, dotProduct, unitaryDFT2DFlat_apply, Function.comp_apply]
  exact (finProdFinEquiv.sum_comp fun j ↦
    unitaryDFT2D nr nc (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) * x j).symm.trans
    (Finset.sum_congr rfl fun p _ ↦ by simp)

/-- Parseval/Plancherel identity for `Matrix.unitaryDFT2DFlat`. -/
theorem sum_norm_sq_unitaryDFT2DFlat_mulVec [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℂ) :
    ∑ k : Fin (nr * nc), ‖(unitaryDFT2DFlat nr nc *ᵥ x) k‖ ^ 2 = ∑ k : Fin (nr * nc), ‖x k‖ ^ 2 :=
  sum_norm_sq_of_unitary (conjTranspose_mul_unitaryDFT2DFlat nr nc) x

/-- Parseval/Plancherel identity for `Matrix.unitaryDFT2DFlat` applied to a real vector. -/
theorem sum_norm_sq_unitaryDFT2DFlat_mulVec_real [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℝ) :
    ∑ k : Fin (nr * nc), ‖(unitaryDFT2DFlat nr nc *ᵥ (fun j ↦ (x j : ℂ))) k‖ ^ 2 =
      ∑ k : Fin (nr * nc), (x k) ^ 2 := by
  rw [sum_norm_sq_unitaryDFT2DFlat_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Hermitian (conjugate) symmetry of the flattened 2D unitary DFT of a real vector. -/
theorem star_unitaryDFT2DFlat_mulVec_real [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℝ)
    (k : Fin (nr * nc)) :
    star ((unitaryDFT2DFlat nr nc *ᵥ (fun j ↦ (x j : ℂ))) k) =
      (unitaryDFT2DFlat nr nc *ᵥ (fun j ↦ (x j : ℂ)))
        (finProdFinEquiv (-(finProdFinEquiv.symm k).1, -(finProdFinEquiv.symm k).2)) := by
  rw [unitaryDFT2DFlat_mulVec]; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact star_unitaryDFT2D_mulVec_real nr nc (x ∘ finProdFinEquiv) (finProdFinEquiv.symm k)

end UnitaryDFT2D

/-! ### 2D Circular Shift, Reflection, and Convolution -/

section CircShiftReflectConv

variable {R : Type*} {nr nc : ℕ}

/-- 2D circular shift: `(circShift2D s x) (p₁, p₂) = x (p₁ - s₁, p₂ - s₂)`. -/
def circShift2D (s : Fin nr × Fin nc) (x : Fin nr × Fin nc → R) : Fin nr × Fin nc → R :=
  fun p ↦ x (p.1 - s.1, p.2 - s.2)

theorem circShift2D_def (s : Fin nr × Fin nc) (x : Fin nr × Fin nc → R) :
    circShift2D s x = fun p ↦ x (p.1 - s.1, p.2 - s.2) := by rfl

@[simp, grind =] theorem circShift2D_apply (s : Fin nr × Fin nc) (x : Fin nr × Fin nc → R)
    (p : Fin nr × Fin nc) : circShift2D s x p = x (p.1 - s.1, p.2 - s.2) := by rfl

@[simp] theorem circShift2D_zero [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → R) :
    circShift2D (0, 0) x = x := by ext ⟨p1, p2⟩; simp

theorem circShift2D_add [NeZero nr] [NeZero nc] (s t : Fin nr × Fin nc) (x : Fin nr × Fin nc → R) :
    circShift2D (s.1 + t.1, s.2 + t.2) x = circShift2D s (circShift2D t x) := by
  ext ⟨p1, p2⟩; simp [sub_sub]

/-- Fourier shift-modulation identity for `Matrix.circShift2D`. -/
theorem unitaryDFT2D_mulVec_circShift2D [NeZero nr] [NeZero nc]
    (s : Fin nr × Fin nc) (x : Fin nr × Fin nc → ℂ) (k : Fin nr × Fin nc) :
    (unitaryDFT2D nr nc *ᵥ circShift2D s x) k =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.1.val : ℂ) * (s.1.val : ℂ) / (nr : ℂ)) -
        2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) * (s.2.val : ℂ) / (nc : ℂ)) *
        (unitaryDFT2D nr nc *ᵥ x) k := by
  have hshift : ∑ p : Fin nr × Fin nc, unitaryDFT2D nr nc k p * circShift2D s x p =
      ∑ q : Fin nr × Fin nc, unitaryDFT2D nr nc k (q.1 + s.1, q.2 + s.2) * x q :=
    (Fintype.sum_equiv (Equiv.addRight s) _ _ fun ⟨q1, q2⟩ ↦ by rcases s with ⟨s1, s2⟩; simp).symm
  rw [mulVec, dotProduct, hshift, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase, dftPhase_mod_add, dftPhase_mod_add,
    show Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k.1.val * ↑s.1.val / ↑nr) -
          2 * ↑Real.pi * Complex.I * ↑k.2.val * ↑s.2.val / ↑nc) =
        dftPhase nr ((k.1.val : ℤ) * (s.1.val : ℤ)) * dftPhase nc ((k.2.val : ℤ) * (s.2.val : ℤ))
      by rw [dftPhase, dftPhase, ← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- 2D periodic reflection: `(reflect2D x) (p₁, p₂) = x (-p₁, -p₂)`. -/
def reflect2D (x : Fin nr × Fin nc → R) : Fin nr × Fin nc → R := fun p ↦ x (-p.1, -p.2)

theorem reflect2D_def (x : Fin nr × Fin nc → R) :
    reflect2D x = fun p ↦ x (-p.1, -p.2) := by rfl

@[simp, grind =] theorem reflect2D_apply (x : Fin nr × Fin nc → R) (p : Fin nr × Fin nc) :
    reflect2D x p = x (-p.1, -p.2) := by rfl

@[simp] theorem reflect2D_reflect2D (x : Fin nr × Fin nc → R) : reflect2D (reflect2D x) = x := by
  ext ⟨p1, p2⟩; simp

/-- The 2D unitary DFT of a reflected signal is the reflected DFT. -/
theorem unitaryDFT2D_mulVec_reflect2D [NeZero nr] [NeZero nc]
    (x : Fin nr × Fin nc → ℂ) (k : Fin nr × Fin nc) :
    (unitaryDFT2D nr nc *ᵥ reflect2D x) k = (unitaryDFT2D nr nc *ᵥ x) (-k.1, -k.2) := by
  simp only [mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.neg (Fin nr × Fin nc)) _ _ fun ⟨p1, p2⟩ ↦ ?_
  simp only [Equiv.neg_apply, reflect2D_apply, Prod.neg_mk]; congr 1
  rw [unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase]; dsimp only
  rw [show dftPhase nr (((-k.1).val : ℤ) * ((-p1).val : ℤ)) =
      dftPhase nr ((k.1.val : ℤ) * (p1.val : ℤ)) by
      rw [dftPhase_mod_neg nr (-k.1) p1, mul_comm ((-k.1).val : ℤ),
        dftPhase_mod_neg nr p1 k.1, mul_comm (p1.val : ℤ), star_star],
    show dftPhase nc (((-k.2).val : ℤ) * ((-p2).val : ℤ)) =
      dftPhase nc ((k.2.val : ℤ) * (p2.val : ℤ)) by
      rw [dftPhase_mod_neg nc (-k.2) p2, mul_comm ((-k.2).val : ℤ),
        dftPhase_mod_neg nc p2 k.2, mul_comm (p2.val : ℤ), star_star]]

/-- The 2D unitary DFT of $p \mapsto \overline{x(-p)}$ equals $\overline{(F_{n_r, n_c} x)_k}$. -/
theorem unitaryDFT2D_mulVec_star_reflect2D [NeZero nr] [NeZero nc]
    (x : Fin nr × Fin nc → ℂ) (k : Fin nr × Fin nc) :
    (unitaryDFT2D nr nc *ᵥ (fun p ↦ star (reflect2D x p))) k =
      star ((unitaryDFT2D nr nc *ᵥ x) k) := by
  have hfun : (fun p ↦ star (reflect2D x p)) = reflect2D (fun p ↦ star (x p)) := rfl
  rw [hfun, unitaryDFT2D_mulVec_reflect2D, ← star_unitaryDFT2D_mulVec nr nc x k]

/-- 2D circular convolution: `(circConv2D x y) p = ∑ q, x q * y (p.1 - q.1, p.2 - q.2)`. -/
def circConv2D [AddCommMonoid R] [Mul R] (x y : Fin nr × Fin nc → R) : Fin nr × Fin nc → R :=
  fun p ↦ ∑ q : Fin nr × Fin nc, x q * y (p.1 - q.1, p.2 - q.2)

theorem circConv2D_def [AddCommMonoid R] [Mul R] (x y : Fin nr × Fin nc → R) :
    circConv2D x y = fun p ↦ ∑ q : Fin nr × Fin nc, x q * y (p.1 - q.1, p.2 - q.2) := by rfl

@[simp, grind =] theorem circConv2D_apply [AddCommMonoid R] [Mul R] (x y : Fin nr × Fin nc → R)
    (p : Fin nr × Fin nc) :
    circConv2D x y p = ∑ q : Fin nr × Fin nc, x q * y (p.1 - q.1, p.2 - q.2) := by rfl

@[simp] theorem circConv2D_zero_left [NonUnitalNonAssocSemiring R] (y : Fin nr × Fin nc → R) :
    circConv2D (0 : Fin nr × Fin nc → R) y = 0 := by ext p; simp

@[simp] theorem circConv2D_zero_right [NonUnitalNonAssocSemiring R] (x : Fin nr × Fin nc → R) :
    circConv2D x (0 : Fin nr × Fin nc → R) = 0 := by ext p; simp

/-- Commutativity of 2D circular convolution. -/
theorem circConv2D_comm [AddCommMonoid R] [CommMagma R] (x y : Fin nr × Fin nc → R) :
    circConv2D x y = circConv2D y x := by
  ext ⟨p1, p2⟩; have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  simp only [circConv2D_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (p1, p2)) _ _ fun ⟨q1, q2⟩ ↦ ?_
  rw [mul_comm]; simp [Equiv.subLeft_apply]

/-- Associativity of 2D circular convolution. -/
theorem circConv2D_assoc [NonUnitalSemiring R] (x y z : Fin nr × Fin nc → R) :
    circConv2D (circConv2D x y) z = circConv2D x (circConv2D y z) := by
  ext ⟨p1, p2⟩; have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  simp only [circConv2D_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨u1, u2⟩ _ ↦
    (Fintype.sum_equiv (Equiv.addLeft (u1, u2)) _ _ fun ⟨r1, r2⟩ ↦ ?_).symm
  simp only [Equiv.coe_addLeft, Prod.mk_add_mk, mul_assoc, add_sub_cancel_left]
  rw [sub_add_eq_sub_sub p1 u1 r1, sub_add_eq_sub_sub p2 u2 r2]

/-- Left shift-equivariance of 2D circular convolution. -/
theorem circConv2D_circShift2D_left [AddCommMonoid R] [Mul R]
    (s : Fin nr × Fin nc) (x y : Fin nr × Fin nc → R) :
    circConv2D (circShift2D s x) y = circShift2D s (circConv2D x y) := by
  ext ⟨p1, p2⟩; rcases s with ⟨s1, s2⟩
  have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  simp only [circConv2D_apply, circShift2D_apply]
  refine (Fintype.sum_equiv (Equiv.addRight (s1, s2)) _ _ fun ⟨r1, r2⟩ ↦ ?_).symm
  simp only [Equiv.coe_addRight, Prod.mk_add_mk, add_sub_cancel_right]
  rw [sub_add_eq_sub_sub p1 r1 s1, sub_right_comm p1 r1 s1,
    sub_add_eq_sub_sub p2 r2 s2, sub_right_comm p2 r2 s2]

/-- Right shift-equivariance of 2D circular convolution. -/
theorem circConv2D_circShift2D_right [AddCommMonoid R] [Mul R]
    (s : Fin nr × Fin nc) (x y : Fin nr × Fin nc → R) :
    circConv2D x (circShift2D s y) = circShift2D s (circConv2D x y) := by
  ext ⟨p1, p2⟩; rcases s with ⟨s1, s2⟩
  have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  simp only [circConv2D_apply, circShift2D_apply]
  refine Finset.sum_congr rfl fun ⟨q1, q2⟩ _ ↦ ?_
  rw [sub_right_comm p1 q1 s1, sub_right_comm p2 q2 s2]

/-- **2D Circular Convolution Theorem**:
$F_{n_r, n_c}(x * y) = \sqrt{n_r n_c} \cdot ((F_{n_r, n_c} x) \odot (F_{n_r, n_c} y))$. -/
theorem unitaryDFT2D_mulVec_circConv2D [NeZero nr] [NeZero nc] (x y : Fin nr × Fin nc → ℂ) :
    unitaryDFT2D nr nc *ᵥ circConv2D x y =
      fun k ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
        ((unitaryDFT2D nr nc *ᵥ x) k * (unitaryDFT2D nr nc *ᵥ y) k) := by
  have hsqrt : (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos nr) (NeZero.pos nc)))).ne'
  ext k; simp only [mulVec, dotProduct, circConv2D_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ q : Fin nr × Fin nc,
      ∑ p : Fin nr × Fin nc, unitaryDFT2D nr nc k p * (x q * y (p.1 - q.1, p.2 - q.2)) =
        (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ) * (unitaryDFT2D nr nc k q * x q) *
          ∑ r : Fin nr × Fin nc, unitaryDFT2D nr nc k r * y r := fun q ↦ by
    have hbij := (Fintype.sum_equiv (Equiv.addRight q)
      (fun r ↦ unitaryDFT2D nr nc k (r.1 + q.1, r.2 + q.2) * (x q * y r))
      (fun p ↦ unitaryDFT2D nr nc k p * (x q * y (p.1 - q.1, p.2 - q.2)))
      fun ⟨r1, r2⟩ ↦ by rcases q with ⟨q1, q2⟩; simp).symm
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase,
      dftPhase_mod_add, dftPhase_mod_add]; field_simp [hsqrt]
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, Complex.real_smul]; ring

end CircShiftReflectConv

/-! ### 2D Circular Auto-Correlation, Wiener–Khinchin, and Fourth-Moment Parseval Identity -/

section CircCorrWienerKhinchin

variable {nr nc : ℕ}

/-- Real 2D circular auto-correlation: `(circCorr2D x) l = ∑ p, x p * x (p.1 + l.1, p.2 + l.2)`. -/
def circCorr2D (x : Fin nr × Fin nc → ℝ) : Fin nr × Fin nc → ℝ :=
  fun l ↦ ∑ p : Fin nr × Fin nc, x p * x (p.1 + l.1, p.2 + l.2)

theorem circCorr2D_def (x : Fin nr × Fin nc → ℝ) :
    circCorr2D x = fun l ↦ ∑ p : Fin nr × Fin nc, x p * x (p.1 + l.1, p.2 + l.2) := by rfl

@[simp, grind =] theorem circCorr2D_apply (x : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    circCorr2D x l = ∑ p : Fin nr × Fin nc, x p * x (p.1 + l.1, p.2 + l.2) := by rfl

/-- Complex Hermitian 2D circular auto-correlation:
`(circCorr2DComplex x) l = ∑ p, star (x p) * x (p.1 + l.1, p.2 + l.2)`. -/
def circCorr2DComplex (x : Fin nr × Fin nc → ℂ) : Fin nr × Fin nc → ℂ :=
  fun l ↦ ∑ p : Fin nr × Fin nc, star (x p) * x (p.1 + l.1, p.2 + l.2)

theorem circCorr2DComplex_def (x : Fin nr × Fin nc → ℂ) :
    circCorr2DComplex x =
      fun l ↦ ∑ p : Fin nr × Fin nc, star (x p) * x (p.1 + l.1, p.2 + l.2) := by rfl

@[simp, grind =] theorem circCorr2DComplex_apply (x : Fin nr × Fin nc → ℂ) (l : Fin nr × Fin nc) :
    circCorr2DComplex x l = ∑ p : Fin nr × Fin nc, star (x p) * x (p.1 + l.1, p.2 + l.2) := by rfl

theorem circCorr2DComplex_ofReal (x : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    circCorr2DComplex (fun p ↦ (x p : ℂ)) l = (circCorr2D x l : ℂ) := by
  simp [circCorr2DComplex_apply, circCorr2D_apply]

/-- Zero-lag value of `Matrix.circCorr2D`: $(x \star x)_{(0, 0)} = \sum_p x(p)^2$. -/
theorem circCorr2D_zero [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℝ) :
    circCorr2D x (0, 0) = ∑ p : Fin nr × Fin nc, x p ^ 2 := by simp [circCorr2D_apply, sq]

theorem circCorr2DComplex_zero [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℂ) :
    circCorr2DComplex x (0, 0) = ((∑ p : Fin nr × Fin nc, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [circCorr2DComplex_apply, add_zero, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun ⟨p1, p2⟩ _ ↦ star_mul_self_eq_norm_sq (x (p1, p2))

/-- Quadratic scaling of `Matrix.circCorr2D`. -/
theorem circCorr2D_smul (c : ℝ) (x : Fin nr × Fin nc → ℝ) :
    circCorr2D (c • x) = (c ^ 2) • circCorr2D x := by
  ext l; simp only [circCorr2D_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Quadratic modulus scaling of `Matrix.circCorr2DComplex`. -/
theorem circCorr2DComplex_smul (c : ℂ) (x : Fin nr × Fin nc → ℂ) :
    circCorr2DComplex (c • x) = ((‖c‖ ^ 2 : ℝ) : ℂ) • circCorr2DComplex x := by
  ext l; simp only [circCorr2DComplex_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, star_mul']
  exact Finset.sum_congr rfl fun p _ ↦ by
    linear_combination (star (x p) * x (p.1 + l.1, p.2 + l.2)) * star_mul_self_eq_norm_sq c

/-- Even lag symmetry of real 2D circular auto-correlation. -/
theorem circCorr2D_neg_lag (x : Fin nr × Fin nc → ℝ) (l : Fin nr × Fin nc) :
    circCorr2D x (-l.1, -l.2) = circCorr2D x l := by
  rcases l with ⟨l1, l2⟩; have : NeZero nr := ⟨l1.pos.ne'⟩; have : NeZero nc := ⟨l2.pos.ne'⟩
  simp only [circCorr2D_apply]
  refine (Fintype.sum_equiv (Equiv.addRight (l1, l2)) _ _ fun ⟨p1, p2⟩ ↦ ?_).symm
  simp only [Equiv.coe_addRight, Prod.mk_add_mk, add_neg_cancel_right, mul_comm]

/-- Hermitian lag symmetry of complex 2D circular auto-correlation. -/
theorem circCorr2DComplex_neg_lag (x : Fin nr × Fin nc → ℂ) (l : Fin nr × Fin nc) :
    circCorr2DComplex x (-l.1, -l.2) = star (circCorr2DComplex x l) := by
  rcases l with ⟨l1, l2⟩; have : NeZero nr := ⟨l1.pos.ne'⟩; have : NeZero nc := ⟨l2.pos.ne'⟩
  simp only [circCorr2DComplex_apply, star_sum, star_mul', star_star]
  refine (Fintype.sum_equiv (Equiv.addRight (l1, l2)) _ _ fun ⟨p1, p2⟩ ↦ ?_).symm
  simp only [Equiv.coe_addRight, Prod.mk_add_mk, add_neg_cancel_right]; ring

/-- Complex Hermitian auto-correlation equals reflected circular convolution. -/
theorem circCorr2DComplex_eq_circConv2D (x : Fin nr × Fin nc → ℂ) :
    circCorr2DComplex x = circConv2D (fun q ↦ star (reflect2D x q)) x := by
  ext ⟨l1, l2⟩; have : NeZero nr := ⟨l1.pos.ne'⟩; have : NeZero nc := ⟨l2.pos.ne'⟩
  simp only [circCorr2DComplex_apply, circConv2D_apply, reflect2D_apply]
  refine Fintype.sum_equiv (Equiv.neg (Fin nr × Fin nc)) _ _ fun ⟨p1, p2⟩ ↦ ?_
  simp only [Equiv.neg_apply, Prod.neg_mk, neg_neg, sub_neg_eq_add, add_comm]

/-- Real auto-correlation equals reflected circular convolution: `circConv2D (reflect2D x) x`. -/
theorem circCorr2D_eq_circConv2D_reflect2D (x : Fin nr × Fin nc → ℝ) :
    circCorr2D x = circConv2D (reflect2D x) x := by
  ext ⟨l1, l2⟩; have : NeZero nr := ⟨l1.pos.ne'⟩; have : NeZero nc := ⟨l2.pos.ne'⟩
  simp only [circCorr2D_apply, circConv2D_apply, reflect2D_apply]
  refine Fintype.sum_equiv (Equiv.neg (Fin nr × Fin nc)) _ _ fun ⟨p1, p2⟩ ↦ ?_
  simp only [Equiv.neg_apply, Prod.neg_mk, neg_neg, sub_neg_eq_add, add_comm]

/-- **2D Wiener–Khinchin Theorem (complex)**:
$F_{n_r, n_c} (x \star x) = \sqrt{n_r n_c} \, |F_{n_r, n_c} x|^2$. -/
theorem unitaryDFT2D_mulVec_circCorr2DComplex [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℂ) :
    unitaryDFT2D nr nc *ᵥ circCorr2DComplex x =
      fun k ↦ (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ) *
        ((‖(unitaryDFT2D nr nc *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [circCorr2DComplex_eq_circConv2D, unitaryDFT2D_mulVec_circConv2D]
  ext k; rw [unitaryDFT2D_mulVec_star_reflect2D, Complex.real_smul, star_mul_self_eq_norm_sq]

/-- **2D Wiener–Khinchin Theorem (real)**:
$F_{n_r, n_c} (x \star x) = \sqrt{n_r n_c} \, |F_{n_r, n_c} x|^2$. -/
theorem unitaryDFT2D_mulVec_circCorr2D [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℝ) :
    unitaryDFT2D nr nc *ᵥ (fun p ↦ (circCorr2D x p : ℂ)) =
      fun k ↦ (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ) *
        ((‖(unitaryDFT2D nr nc *ᵥ (fun p ↦ (x p : ℂ))) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [show (fun p ↦ (circCorr2D x p : ℂ)) = circCorr2DComplex (fun p ↦ (x p : ℂ)) from
    funext fun p ↦ (circCorr2DComplex_ofReal x p).symm]
  exact unitaryDFT2D_mulVec_circCorr2DComplex (fun p ↦ (x p : ℂ))

/-- **Fourth-Moment Parseval Identity (complex, 2D grid)**:
$\sum_l |(x \star x)_l|^2 = n_r n_c \sum_k |(F_{n_r, n_c} x)_k|^4$. -/
theorem sum_norm_sq_circCorr2DComplex [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℂ) :
    ∑ l : Fin nr × Fin nc, ‖circCorr2DComplex x l‖ ^ 2 =
      ((nr * nc : ℕ) : ℝ) * ∑ k : Fin nr × Fin nc, ‖(unitaryDFT2D nr nc *ᵥ x) k‖ ^ 4 := by
  rw [← sum_norm_sq_unitaryDFT2D_mulVec nr nc (circCorr2DComplex x),
    unitaryDFT2D_mulVec_circCorr2DComplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- **Fourth-Moment Parseval Identity (real, 2D grid)**:
$\sum_l (x \star x)_l^2 = n_r n_c \sum_k |(F_{n_r, n_c} x)_k|^4$. -/
theorem sum_sq_circCorr2D [NeZero nr] [NeZero nc] (x : Fin nr × Fin nc → ℝ) :
    ∑ l : Fin nr × Fin nc, (circCorr2D x l) ^ 2 =
      ((nr * nc : ℕ) : ℝ) *
        ∑ k : Fin nr × Fin nc, ‖(unitaryDFT2D nr nc *ᵥ (fun p ↦ (x p : ℂ))) k‖ ^ 4 := by
  have h := sum_norm_sq_circCorr2DComplex (fun p ↦ (x p : ℂ))
  rwa [show ∑ l : Fin nr × Fin nc, ‖circCorr2DComplex (fun p ↦ (x p : ℂ)) l‖ ^ 2 =
      ∑ l : Fin nr × Fin nc, (circCorr2D x l) ^ 2 from Finset.sum_congr rfl fun l _ ↦ by
    rw [circCorr2DComplex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]] at h

/-- **Fourth-Moment Parseval Identity (complex, flattened `Fin (nr * nc)`)**. -/
theorem sum_norm_sq_circCorr2DComplex_flat [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℂ) :
    ∑ l : Fin nr × Fin nc, ‖circCorr2DComplex (x ∘ finProdFinEquiv) l‖ ^ 2 =
      ((nr * nc : ℕ) : ℝ) * ∑ k : Fin (nr * nc), ‖(unitaryDFT2DFlat nr nc *ᵥ x) k‖ ^ 4 := by
  rw [sum_norm_sq_circCorr2DComplex, unitaryDFT2DFlat_mulVec]
  congr 1; exact (finProdFinEquiv.symm.sum_comp fun k ↦
    ‖(unitaryDFT2D nr nc *ᵥ (x ∘ finProdFinEquiv)) k‖ ^ 4).symm

/-- **Fourth-Moment Parseval Identity (real, flattened `Fin (nr * nc)`)**. -/
theorem sum_sq_circCorr2D_flat [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℝ) :
    ∑ l : Fin nr × Fin nc, (circCorr2D (x ∘ finProdFinEquiv) l) ^ 2 =
      ((nr * nc : ℕ) : ℝ) *
        ∑ k : Fin (nr * nc), ‖(unitaryDFT2DFlat nr nc *ᵥ (fun j ↦ (x j : ℂ))) k‖ ^ 4 := by
  rw [sum_sq_circCorr2D, unitaryDFT2DFlat_mulVec]
  congr 1; exact (finProdFinEquiv.symm.sum_comp fun k ↦
    ‖(unitaryDFT2D nr nc *ᵥ (fun p ↦ (x (finProdFinEquiv p) : ℂ))) k‖ ^ 4).symm

/-- **Fourth-Moment Parseval Identity (real, both sides indexed over `Fin (nr * nc)`)**. -/
theorem sum_sq_circCorr2D_flat_idx [NeZero nr] [NeZero nc] (x : Fin (nr * nc) → ℝ) :
    ∑ l : Fin (nr * nc), (circCorr2D (x ∘ finProdFinEquiv) (finProdFinEquiv.symm l)) ^ 2 =
      ((nr * nc : ℕ) : ℝ) *
        ∑ k : Fin (nr * nc), ‖(unitaryDFT2DFlat nr nc *ᵥ (fun j ↦ (x j : ℂ))) k‖ ^ 4 := by
  rw [← sum_sq_circCorr2D_flat]
  exact finProdFinEquiv.symm.sum_comp fun l ↦ (circCorr2D (x ∘ finProdFinEquiv) l) ^ 2

end CircCorrWienerKhinchin

/-! ### 2D BCCB Matrices and Unitary Fourier Diagonalization -/

section BCCBMatrices

variable {R : Type*} {nr nc : ℕ}

/-- A matrix $M$ on `Fin nr × Fin nc` is *block-circulant with circulant blocks* (BCCB)
if it is invariant under simultaneous periodic 2D shifts of row and column indices. -/
def IsBCCB2D (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) : Prop :=
  ∀ p₁ p₂ s : Fin nr × Fin nc,
    M (p₁.1 + s.1, p₁.2 + s.2) (p₂.1 + s.1, p₂.2 + s.2) = M p₁ p₂

theorem isBCCB2D_def (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) :
    IsBCCB2D M = ∀ p₁ p₂ s : Fin nr × Fin nc,
      M (p₁.1 + s.1, p₁.2 + s.2) (p₂.1 + s.1, p₂.2 + s.2) = M p₁ p₂ := by rfl

@[simp, grind =] theorem isBCCB2D_iff (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) :
    IsBCCB2D M ↔ ∀ p₁ p₂ s : Fin nr × Fin nc,
      M (p₁.1 + s.1, p₁.2 + s.2) (p₂.1 + s.1, p₂.2 + s.2) = M p₁ p₂ := by rfl

/-- Construct the 2D BCCB matrix generated by its first column $k$: `(p, q) ↦ k (p - q)`. -/
def bccb2D (k : Fin nr × Fin nc → R) : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R :=
  of fun p q ↦ k (p.1 - q.1, p.2 - q.2)

theorem bccb2D_def (k : Fin nr × Fin nc → R) :
    bccb2D k = of fun p q ↦ k (p.1 - q.1, p.2 - q.2) := by rfl

@[simp, grind =] theorem bccb2D_apply (k : Fin nr × Fin nc → R) (p q : Fin nr × Fin nc) :
    bccb2D k p q = k (p.1 - q.1, p.2 - q.2) := by rfl

/-- `Matrix.bccb2D` coincides with `Matrix.circulant` on `Fin nr × Fin nc`. -/
theorem bccb2D_eq_circulant (k : Fin nr × Fin nc → R) : bccb2D k = circulant k := by ext p q; rfl

theorem bccb2D_col_zero [NeZero nr] [NeZero nc] (k : Fin nr × Fin nc → R)
    (p : Fin nr × Fin nc) : bccb2D k p (0, 0) = k p := by simp [bccb2D_apply]

/-- Matrix-vector multiplication by `Matrix.bccb2D k` is 2D circular convolution with `k`. -/
theorem bccb2D_mulVec [NonUnitalNonAssocSemiring R] (k x : Fin nr × Fin nc → R) :
    bccb2D k *ᵥ x = circConv2D k x := by
  ext ⟨p1, p2⟩; have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  simp only [mulVec, dotProduct, bccb2D_apply, circConv2D_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (p1, p2)) _ _ fun ⟨q1, q2⟩ ↦ by simp [Equiv.subLeft_apply]

/-- Product of two BCCB matrices is the BCCB matrix of their circular convolution. -/
theorem bccb2D_mul [NonUnitalNonAssocSemiring R] (k₁ k₂ : Fin nr × Fin nc → R) :
    bccb2D k₁ * bccb2D k₂ = bccb2D (circConv2D k₁ k₂) := by
  ext ⟨p1, p2⟩ q; have : NeZero nr := ⟨p1.pos.ne'⟩; have : NeZero nc := ⟨p2.pos.ne'⟩
  rw [bccb2D_eq_circulant, bccb2D_eq_circulant, circulant_mul, ← bccb2D_eq_circulant,
    ← bccb2D_eq_circulant, bccb2D_mulVec]

/-- Every matrix generated by `Matrix.bccb2D` satisfies `Matrix.IsBCCB2D`. -/
theorem isBCCB2D_bccb2D (k : Fin nr × Fin nc → R) : IsBCCB2D (bccb2D k) := fun p₁ p₂ s ↦ by
  have : NeZero nr := ⟨p₁.1.pos.ne'⟩; have : NeZero nc := ⟨p₁.2.pos.ne'⟩
  simp only [bccb2D_apply, add_sub_add_right_eq_sub]

/-- A BCCB matrix is uniquely determined by its column `(0, 0)`. -/
theorem IsBCCB2D.eq_bccb2D_firstCol [NeZero nr] [NeZero nc]
    {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R} (hM : IsBCCB2D M) :
    M = bccb2D (fun p ↦ M p (0, 0)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; rw [bccb2D_apply]
  simpa only [sub_add_cancel, zero_add] using hM (p1 - q1, p2 - q2) (0, 0) (q1, q2)

/-- A matrix is BCCB if and only if it equals `Matrix.bccb2D k` for some kernel `k`. -/
theorem isBCCB2D_iff_exists_bccb2D [NeZero nr] [NeZero nc]
    (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) :
    IsBCCB2D M ↔ ∃ k : Fin nr × Fin nc → R, M = bccb2D k :=
  ⟨fun hM ↦ ⟨fun p ↦ M p (0, 0), hM.eq_bccb2D_firstCol⟩, fun ⟨k, h⟩ ↦ h ▸ isBCCB2D_bccb2D k⟩

theorem isBCCB2D_zero [Zero R] :
    IsBCCB2D (0 : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) := fun _ _ _ ↦ rfl

theorem isBCCB2D_one [Zero R] [One R] :
    IsBCCB2D (1 : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) := fun p₁ p₂ s ↦ by
  have : NeZero nr := ⟨p₁.1.pos.ne'⟩; have : NeZero nc := ⟨p₁.2.pos.ne'⟩
  have hiff : (p₁.1 + s.1, p₁.2 + s.2) = (p₂.1 + s.1, p₂.2 + s.2) ↔ p₁ = p₂ :=
    ⟨fun h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact Prod.ext (add_right_cancel h1) (add_right_cancel h2), fun h ↦ h ▸ rfl⟩
  rw [Matrix.one_apply, Matrix.one_apply, if_congr hiff rfl rfl]

theorem IsBCCB2D.add [Add R] {M₁ M₂ : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R}
    (h₁ : IsBCCB2D M₁) (h₂ : IsBCCB2D M₂) : IsBCCB2D (M₁ + M₂) :=
  fun p₁ p₂ s ↦ by rw [Matrix.add_apply, Matrix.add_apply, h₁ p₁ p₂ s, h₂ p₁ p₂ s]

theorem IsBCCB2D.smul {S : Type*} [SMul S R] (c : S)
    {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R} (h : IsBCCB2D M) : IsBCCB2D (c • M) :=
  fun p₁ p₂ s ↦ by rw [Matrix.smul_apply, Matrix.smul_apply, h p₁ p₂ s]

theorem IsBCCB2D.map {S : Type*} (f : R → S) {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R}
    (h : IsBCCB2D M) : IsBCCB2D (M.map f) :=
  fun p₁ p₂ s ↦ by rw [Matrix.map_apply, Matrix.map_apply, h p₁ p₂ s]

theorem IsBCCB2D.transpose {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R} (h : IsBCCB2D M) :
    IsBCCB2D Mᵀ := fun p₁ p₂ s ↦ h p₂ p₁ s

theorem IsBCCB2D.conjTranspose [Star R] {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R}
    (h : IsBCCB2D M) : IsBCCB2D Mᴴ := fun p₁ p₂ s ↦ congrArg star (h p₂ p₁ s)

theorem IsBCCB2D.mul [NonUnitalNonAssocSemiring R]
    {M₁ M₂ : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R}
    (h₁ : IsBCCB2D M₁) (h₂ : IsBCCB2D M₂) : IsBCCB2D (M₁ * M₂) := fun p₁ p₂ s ↦ by
  have : NeZero nr := ⟨p₁.1.pos.ne'⟩; have : NeZero nc := ⟨p₁.2.pos.ne'⟩
  rw [h₁.eq_bccb2D_firstCol, h₂.eq_bccb2D_firstCol, bccb2D_mul]; exact isBCCB2D_bccb2D _ p₁ p₂ s

/-- Intertwining $F_{n_r, n_c}\,\mathrm{bccb2D}(k) = \mathrm{diag}(\lambda)\,F_{n_r, n_c}$. -/
theorem unitaryDFT2D_mul_bccb2D [NeZero nr] [NeZero nc] (k : Fin nr × Fin nc → ℂ) :
    unitaryDFT2D nr nc * bccb2D k =
      diagonal (fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) • (unitaryDFT2D nr nc *ᵥ k) ξ) *
        unitaryDFT2D nr nc := by
  apply ext_iff_mulVec.mpr; intro v
  rw [← mulVec_mulVec, bccb2D_mulVec, unitaryDFT2D_mulVec_circConv2D, ← mulVec_mulVec]
  ext ξ; simp only [mulVec_diagonal, Complex.real_smul]; ring

/-- Similarity diagonalization:
$F_{n_r, n_c}\,\mathrm{bccb2D}(k)\,F_{n_r, n_c}^{\mathrm{H}} = \mathrm{diag}(\lambda)$. -/
theorem unitaryDFT2D_mul_bccb2D_mul_conjTranspose [NeZero nr] [NeZero nc]
    (k : Fin nr × Fin nc → ℂ) :
    unitaryDFT2D nr nc * bccb2D k * (unitaryDFT2D nr nc)ᴴ =
      diagonal (fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) • (unitaryDFT2D nr nc *ᵥ k) ξ) := by
  rw [unitaryDFT2D_mul_bccb2D, Matrix.mul_assoc, unitaryDFT2D_mul_conjTranspose, Matrix.mul_one]

/-- Spectral decomposition of `Matrix.bccb2D k`:
$\mathrm{bccb2D}(k) = F_{n_r, n_c}^{\mathrm{H}}\,\mathrm{diag}(\lambda)\,F_{n_r, n_c}$. -/
theorem bccb2D_eq_conjTranspose_mul_diagonal_mul_unitaryDFT2D [NeZero nr] [NeZero nc]
    (k : Fin nr × Fin nc → ℂ) :
    bccb2D k = (unitaryDFT2D nr nc)ᴴ *
      diagonal (fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) • (unitaryDFT2D nr nc *ᵥ k) ξ) *
      unitaryDFT2D nr nc := by
  rw [Matrix.mul_assoc, ← unitaryDFT2D_mul_bccb2D, ← Matrix.mul_assoc,
    conjTranspose_mul_unitaryDFT2D, Matrix.one_mul]

/-- Every matrix unitarily diagonalized by `Matrix.unitaryDFT2D` is BCCB. -/
theorem isBCCB2D_conjTranspose_mul_diagonal_mul_unitaryDFT2D [NeZero nr] [NeZero nc]
    (lam : Fin nr × Fin nc → ℂ) :
    IsBCCB2D ((unitaryDFT2D nr nc)ᴴ * diagonal lam * unitaryDFT2D nr nc) := by
  intro p₁ p₂ s
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [conjTranspose_apply]
  rw [unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase, unitaryDFT2D_eq_phase]
  simp only [star_mul']
  linear_combination (star (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ)⁻¹ *
      (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ)⁻¹ * lam ξ) *
    (star (dftPhase nc ((ξ.2.val : ℤ) * ((p₁.2 + s.2).val : ℤ))) *
      dftPhase nc ((ξ.2.val : ℤ) * ((p₂.2 + s.2).val : ℤ)) *
      dftPhase_shift_cancel nr ξ.1 p₁.1 p₂.1 s.1 +
    star (dftPhase nr ((ξ.1.val : ℤ) * (p₁.1.val : ℤ))) *
      dftPhase nr ((ξ.1.val : ℤ) * (p₂.1.val : ℤ)) *
      dftPhase_shift_cancel nc ξ.2 p₁.2 p₂.2 s.2)

/-- Explicit Fourier spectral decomposition of any BCCB matrix $M$ via its first column. -/
theorem IsBCCB2D.eq_conjTranspose_mul_diagonal_unitaryDFT2D [NeZero nr] [NeZero nc]
    {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℂ} (hM : IsBCCB2D M) :
    M = (unitaryDFT2D nr nc)ᴴ *
      diagonal (fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
        (unitaryDFT2D nr nc *ᵥ (fun p ↦ M p (0, 0))) ξ) * unitaryDFT2D nr nc := by
  conv_lhs => rw [hM.eq_bccb2D_firstCol]
  exact bccb2D_eq_conjTranspose_mul_diagonal_mul_unitaryDFT2D _

/-- **BCCB Fourier Diagonalization Theorem**: a complex matrix $M$ on `Fin nr × Fin nc` is BCCB
if and only if it is diagonalized by `Matrix.unitaryDFT2D nr nc`. -/
theorem isBCCB2D_iff_exists_diagonal_unitaryDFT2D [NeZero nr] [NeZero nc]
    (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℂ) :
    IsBCCB2D M ↔ ∃ lam : Fin nr × Fin nc → ℂ,
      M = (unitaryDFT2D nr nc)ᴴ * diagonal lam * unitaryDFT2D nr nc :=
  ⟨fun hM ↦ ⟨_, hM.eq_conjTranspose_mul_diagonal_unitaryDFT2D⟩,
    fun ⟨lam, h⟩ ↦ h ▸ isBCCB2D_conjTranspose_mul_diagonal_mul_unitaryDFT2D lam⟩

/-- Conjugate-similarity form of the **BCCB Fourier Diagonalization Theorem**. -/
theorem isBCCB2D_iff_exists_diagonal_conj_unitaryDFT2D [NeZero nr] [NeZero nc]
    (M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℂ) :
    IsBCCB2D M ↔ ∃ lam : Fin nr × Fin nc → ℂ,
      unitaryDFT2D nr nc * M * (unitaryDFT2D nr nc)ᴴ = diagonal lam := by
  rw [isBCCB2D_iff_exists_diagonal_unitaryDFT2D]
  refine exists_congr fun lam ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]; simp only [Matrix.mul_assoc, unitaryDFT2D_mul_conjTranspose, Matrix.mul_one]
    rw [← Matrix.mul_assoc, unitaryDFT2D_mul_conjTranspose, Matrix.one_mul]
  · rw [← h]; simp only [Matrix.mul_assoc, conjTranspose_mul_unitaryDFT2D, Matrix.mul_one]
    rw [← Matrix.mul_assoc, conjTranspose_mul_unitaryDFT2D, Matrix.one_mul]

/-- Row-major flattened Fourier diagonalization for any BCCB matrix reindexed to `Fin (nr * nc)`. -/
theorem IsBCCB2D.eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat [NeZero nr] [NeZero nc]
    {M : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ}
    (hM : IsBCCB2D (reindex finProdFinEquiv.symm finProdFinEquiv.symm M)) :
    M = (unitaryDFT2DFlat nr nc)ᴴ *
      diagonal (fun k ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
        (unitaryDFT2D nr nc *ᵥ (fun p ↦ M (finProdFinEquiv p) (finProdFinEquiv (0, 0))))
          (finProdFinEquiv.symm k)) * unitaryDFT2DFlat nr nc := by
  set lam : Fin nr × Fin nc → ℂ := fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
    (unitaryDFT2D nr nc *ᵥ (fun p ↦ M (finProdFinEquiv p) (finProdFinEquiv (0, 0)))) ξ
  have h2D : reindex finProdFinEquiv.symm finProdFinEquiv.symm M =
      (unitaryDFT2D nr nc)ᴴ * diagonal lam * unitaryDFT2D nr nc := by
    have hcol : (fun p ↦ reindex finProdFinEquiv.symm finProdFinEquiv.symm M p (0, 0)) =
        (fun p ↦ M (finProdFinEquiv p) (finProdFinEquiv (0, 0))) := by
      ext p; simp only [reindex_apply, submatrix_apply, Equiv.symm_symm]
    simpa only [lam, hcol] using hM.eq_conjTranspose_mul_diagonal_unitaryDFT2D
  have hL : reindex finProdFinEquiv finProdFinEquiv
      (reindex finProdFinEquiv.symm finProdFinEquiv.symm M) = M := by
    ext i j; simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hdiag : reindex finProdFinEquiv finProdFinEquiv (diagonal lam) =
      diagonal (lam ∘ finProdFinEquiv.symm) := by
    ext i j; simp only [reindex_apply, submatrix_apply, diagonal_apply, Function.comp_apply,
      finProdFinEquiv.symm.injective.eq_iff]
  calc M = reindex finProdFinEquiv finProdFinEquiv
          ((unitaryDFT2D nr nc)ᴴ * diagonal lam * unitaryDFT2D nr nc) := by rw [← h2D, hL]
    _ = (unitaryDFT2DFlat nr nc)ᴴ * diagonal (lam ∘ finProdFinEquiv.symm) *
          unitaryDFT2DFlat nr nc := by
      rw [unitaryDFT2DFlat_def, conjTranspose_reindex, ← hdiag]
      simp only [reindex_apply, submatrix_mul_equiv]

/-- Every real BCCB matrix has complexification diagonalized by `Matrix.unitaryDFT2D` with
Hermitian-symmetric eigenvalues $\overline{\lambda(\xi)} = \lambda(-\xi)$. -/
theorem IsBCCB2D.exists_hermitian_diagonal_of_real [NeZero nr] [NeZero nc]
    {M : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ} (hM : IsBCCB2D M) :
    ∃ lam : Fin nr × Fin nc → ℂ,
      M.map Complex.ofReal = (unitaryDFT2D nr nc)ᴴ * diagonal lam * unitaryDFT2D nr nc ∧
      ∀ ξ : Fin nr × Fin nc, star (lam ξ) = lam (-ξ.1, -ξ.2) := by
  refine ⟨fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (unitaryDFT2D nr nc *ᵥ (fun p ↦ (M p (0, 0) : ℂ))) ξ, ?_, fun ξ ↦ ?_⟩
  · simpa [Matrix.map_apply] using
      (hM.map Complex.ofReal).eq_conjTranspose_mul_diagonal_unitaryDFT2D
  · dsimp only; rw [Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, star_unitaryDFT2D_mulVec_real, mul_comm]

/-! ### Positive and Negative Witnesses on `Fin 2 × Fin 2` -/

/-- Positive nontrivial witness for `Matrix.IsBCCB2D` on `Fin 2 × Fin 2`. -/
theorem exists_nontrivial_isBCCB2D :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M ≠ 0 ∧ (∀ c : ℂ, M ≠ c • 1) ∧ IsBCCB2D M := by
  let k : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then -1 else if p = (0, 1) then 1 else 0
  refine ⟨bccb2D k, ?_, ?_, isBCCB2D_bccb2D k⟩
  · intro h0; have h := congrFun (congrFun h0 (0, 0)) (0, 0); simp [k] at h
  · intro c hc; have h := congrFun (congrFun hc (0, 1)) (0, 0)
    have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by decide
    simp [k, hne] at h

/-- Negative witness for `Matrix.IsBCCB2D` on `Fin 2 × Fin 2`. -/
theorem exists_not_isBCCB2D :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, M ≠ 0 ∧ ¬ IsBCCB2D M := by
  refine ⟨single (0, 0) (0, 0) (1 : ℂ), ?_, ?_⟩
  · intro h0; have h := congrFun (congrFun h0 (0, 0)) (0, 0); simp at h
  · intro hbccb; have h := hbccb (0, 0) (0, 0) (1, 0); simp [single] at h

end BCCBMatrices

end Matrix
