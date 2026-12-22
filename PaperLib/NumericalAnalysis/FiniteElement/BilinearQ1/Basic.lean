module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson

/-!
# Normalized DST-I Diagonalization, 2D `Q_1` Bilinear FEM Matrices, Conditioning, and Sparsity

One- and two-dimensional normalized orthogonal Discrete Sine Transform of Type I (DST-I) matrices,
uniform-grid `Q_1` bilinear finite element mass and stiffness matrices, the 2D five-point
finite-difference Laplacian, exact simultaneous real and complex-pencil diagonalizations,
uniform `ℓ₂` condition number bounds (`κ₂(M_h^{1D}) ≤ 3`, `κ₂(M_h^{2D}) ≤ 9`), 9-point and 5-point
stencil sparsity bounds via `Matrix.entryZeroNorm`, and concrete `m = 2` / `h = 0` witnesses.

## Main declarations

* `Matrix.dstMatrix`, `Matrix.dstMatrixComplex`, `Matrix.dstMatrix_mul_self`,
  `Matrix.dstMatrix_mem_orthogonalGroup`, `Matrix.dstMatrixComplex_mem_unitaryGroup`,
  `Matrix.poissonTridiagEigenvalue`, `Matrix.massTridiagEigenvalue`,
  `Matrix.dstMatrix_mul_poissonTridiag_mul_dstMatrix`,
  `Matrix.dstMatrix_mul_massTridiag_mul_dstMatrix`.
* `Matrix.dstMatrix2D`, `Matrix.dstMatrix2DComplex`, `Matrix.dstMatrix2D_mul_self`,
  `Matrix.dstMatrix2D_mem_orthogonalGroup`, `Matrix.dstMatrix2DComplex_mem_unitaryGroup`.
* `Matrix.p1Mass1D`, `Matrix.p1Stiffness1D`, `Matrix.q1Mass2D`, `Matrix.q1Stiffness2D`,
  `Matrix.laplacian2D`, `Matrix.q1Mass2DEigenvalue`, `Matrix.q1Stiffness2DEigenvalue`,
  `Matrix.laplacian2DEigenvalue`, `Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D`,
  `Matrix.dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D`,
  `Matrix.dstMatrix2DComplex_mul_pencil_mul_dstMatrix2DComplex`, `Matrix.posDef_q1Mass2D`,
  `Matrix.posDef_q1Stiffness2D`, `Matrix.posDef_laplacian2D`.
* `Matrix.l2CondNumber_kronecker_of_isUnit`, `Matrix.l2CondNumber_reindex`,
  `Matrix.l2CondNumber_p1Mass1D_le_three`, `Matrix.l2CondNumber_q1Mass2D_le_nine`,
  `Matrix.sqrt_l2CondNumber_q1Mass2D_le_three`, `Matrix.l2CondNumber_reindex_q1Mass2D_le_nine`.
* `Matrix.entryZeroNorm_poissonTridiag_le`, `Matrix.entryZeroNorm_massTridiag_le`,
  `Matrix.entryZeroNorm_q1Mass2D_le`, `Matrix.entryZeroNorm_q1Stiffness2D_le`,
  `Matrix.entryZeroNorm_laplacian2D_le`, `Matrix.bilinearQ1_twoByTwo_witness`.
-/

public section

open scoped Kronecker Matrix

namespace Matrix

/-! ### 1D Normalized Orthogonal DST-I Matrix -/

section DST1D

private lemma map_ofReal_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma transpose_map_ofReal_of_symm {α : Type*} {A : Matrix α α ℝ} (hA : Aᵀ = A) :
    (A.map Complex.ofReal)ᵀ = A.map Complex.ofReal := by
  ext i j; simp only [transpose_apply, map_apply]; exact congrArg Complex.ofReal (congr_fun₂ hA i j)

private lemma conjTranspose_map_ofReal_of_symm {α : Type*} {A : Matrix α α ℝ} (hA : Aᵀ = A) :
    (A.map Complex.ofReal)ᴴ = A.map Complex.ofReal := by
  ext i j
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congr_fun₂ hA i j)

private lemma sum_cos_nat_mul_pi_div {m d : ℕ} (hd0 : 0 < d) (hdm : d < 2 * (m + 1)) :
    (∑ k ∈ Finset.range m, Real.cos ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))) =
      -((1 + (-1 : ℝ) ^ d) / 2) := by
  let β : ℝ := (d : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hβ_pos : 0 < β := by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd0; dsimp [β]; positivity
  have hβ_lt : β < Real.pi := by
    dsimp [β]; rw [div_lt_iff₀ (by positivity)]
    have hdm' : (d : ℝ) < 2 * ((m : ℝ) + 1) := by exact_mod_cast hdm
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt).ne'
  have htel : ∀ k : ℕ, 2 * Real.sin β *
      Real.cos ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * β) -
        Real.sin (((2 * k + 1 : ℕ) : ℝ) * β) := fun k ↦ by
    have h1 : (((2 * (k + 1) + 1 : ℕ) : ℝ) * β) =
        ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) + β := by
      dsimp [β]; push_cast; field_simp
    have h2 : (((2 * k + 1 : ℕ) : ℝ) * β) =
        ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) - β := by
      dsimp [β]; push_cast; field_simp; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hsum : 2 * Real.sin β * (∑ k ∈ Finset.range m,
      Real.cos ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * β) - Real.sin β := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ htel k]
    simpa only [mul_zero, zero_add, Nat.cast_one, one_mul] using
      Finset.sum_range_sub (fun k ↦ Real.sin (((2 * k + 1 : ℕ) : ℝ) * β)) m
  have hend : ((2 * m + 1 : ℕ) : ℝ) * β = (d : ℝ) * Real.pi - β := by
    dsimp [β]; push_cast; field_simp; ring
  rw [hend, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at hsum
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) (by linarith)

private lemma discreteSineMode_comm (m : ℕ) (i j : Fin m) :
    discreteSineMode m i j = discreteSineMode m j i := by
  simp only [discreteSineMode_apply, mul_comm (j.val + 1)]

private lemma sum_discreteSineMode_mul (m : ℕ) (i j : Fin m) :
    ∑ k : Fin m, discreteSineMode m i k * discreteSineMode m k j =
      if i = j then ((m : ℝ) + 1) / 2 else 0 := by
  wlog hle : j.val ≤ i.val generalizing i j
  · have hne : i ≠ j := fun h ↦ hle (by simp [h])
    have hne' : j ≠ i := hne.symm
    have hsym := this j i (Nat.le_of_not_ge hle)
    simp only [hne, hne', ite_false] at hsym ⊢
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsym
    rw [discreteSineMode_comm m i k, discreteSineMode_comm m k j, mul_comm]
  let a : ℕ := i.val + 1; let b : ℕ := j.val + 1; let d : ℕ := a - b
  have hba : b ≤ a := Nat.succ_le_succ hle
  let f₁ : ℕ → ℝ := fun k ↦ Real.cos ((((k + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))
  let f₂ : ℕ → ℝ := fun k ↦ Real.cos ((((k + 1) * (a + b) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))
  have hterm : ∀ k : Fin m,
      2 * (discreteSineMode m i k * discreteSineMode m k j) = f₁ k.val - f₂ k.val := fun k ↦ by
    simp only [discreteSineMode_apply, f₁, f₂]
    let x : ℝ := (((k.val + 1) * a : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)
    let y : ℝ := (((k.val + 1) * b : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)
    have hy : ((((j.val + 1) * (k.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) = y := by
      dsimp [y, b]; rw [mul_comm (j.val + 1)]
    have hs : x - y = ((((k.val + 1) * d : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
      have hd : (d : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
      dsimp [x, y]; push_cast; rw [hd]; ring
    have ha : x + y = ((((k.val + 1) * (a + b) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
      dsimp [x, y]; push_cast; ring
    change 2 * (Real.sin x * Real.sin _) = _; rw [hy, ← hs, ← ha, Real.cos_sub, Real.cos_add]; ring
  have hsum2 : 2 * (∑ k : Fin m, discreteSineMode m i k * discreteSineMode m k j) =
      (∑ k ∈ Finset.range m, f₁ k) - (∑ k ∈ Finset.range m, f₂ k) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range f₁, Fin.sum_univ_eq_sum_range f₂]
  have hsum_add : (∑ k ∈ Finset.range m, f₂ k) = -((1 + (-1 : ℝ) ^ (a + b)) / 2) :=
    sum_cos_nat_mul_pi_div (by dsimp [a, b]; omega) (by dsimp [a, b]; omega)
  by_cases hij : i = j
  · subst hij
    have hf1 : (∑ k ∈ Finset.range m, f₁ k) = (m : ℝ) := by simp [f₁, d, a, b]
    have hpow : (-1 : ℝ) ^ (a + b) = 1 := by
      rw [show a + b = 2 * a by dsimp [a, b]; omega, pow_mul]; norm_num
    rw [hf1, hsum_add, hpow] at hsum2; simp only [ite_true]; linarith
  · simp only [hij, ite_false]
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hsum_sub : (∑ k ∈ Finset.range m, f₁ k) = -((1 + (-1 : ℝ) ^ d) / 2) :=
      sum_cos_nat_mul_pi_div (by dsimp [d, a, b]; omega) (by dsimp [d, a, b]; omega)
    have hpow : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ d := by
      rw [show a + b = d + 2 * b by dsimp [d, a, b]; omega, pow_add, pow_mul]; norm_num
    rw [hsum_sub, hsum_add, hpow] at hsum2; linarith

/-- Normalized `m × m` orthogonal Discrete Sine Transform of Type I (DST-I) matrix `S_m`,
with `(i, j)` entry `√(2 / (m + 1)) * sin(((i + 1)(j + 1) π) / (m + 1))`. -/
noncomputable def dstMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m i j

theorem dstMatrix_def (m : ℕ) : dstMatrix m = Matrix.of fun i j ↦
    Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m i j := by rfl

@[simp, grind =] theorem dstMatrix_apply (m : ℕ) (i j : Fin m) :
    dstMatrix m i j = Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m i j := by rfl

/-- `Matrix.dstMatrix m` is symmetric: `(S_m)ᵀ = S_m`. -/
theorem isSymm_dstMatrix (m : ℕ) : (dstMatrix m).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [dstMatrix_apply, discreteSineMode_comm m i j]

@[simp] theorem transpose_dstMatrix (m : ℕ) : (dstMatrix m)ᵀ = dstMatrix m :=
  (isSymm_dstMatrix m).eq

theorem conjTranspose_dstMatrix (m : ℕ) : (dstMatrix m)ᴴ = dstMatrix m := by
  simp [conjTranspose_eq_transpose_of_trivial]

/-- **Exact orthogonality and involutivity of `Matrix.dstMatrix`**: `S_m * S_m = 1`. -/
@[simp] theorem dstMatrix_mul_self (m : ℕ) : dstMatrix m * dstMatrix m = 1 := by
  ext i j; rw [Matrix.mul_apply]
  have hsq : Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1)) =
      2 / ((m : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
  have hmul : ∀ k : Fin m, dstMatrix m i k * dstMatrix m k j =
      (2 / ((m : ℝ) + 1)) * (discreteSineMode m i k * discreteSineMode m k j) := fun k ↦ by
    simp only [dstMatrix_apply]
    linear_combination discreteSineMode m i k * discreteSineMode m k j * hsq
  rw [Finset.sum_congr rfl fun k _ ↦ hmul k, ← Finset.mul_sum, sum_discreteSineMode_mul]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  by_cases hij : i = j
  · subst hij; simp only [ite_true, Matrix.one_apply_eq]; field_simp
  · simp [hij, Matrix.one_apply_ne hij]

/-- `Matrix.dstMatrix m` belongs to the real orthogonal group `orthogonalGroup (Fin m) ℝ`. -/
theorem dstMatrix_mem_orthogonalGroup (m : ℕ) : dstMatrix m ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_dstMatrix] using dstMatrix_mul_self m

/-- `Matrix.dstMatrix m` is invertible (`IsUnit`). -/
theorem isUnit_dstMatrix (m : ℕ) : IsUnit (dstMatrix m) :=
  ⟨⟨dstMatrix m, dstMatrix m, dstMatrix_mul_self m, dstMatrix_mul_self m⟩, rfl⟩

/-- `Matrix.dstMatrix m` is its own inverse: `(S_m)⁻¹ = S_m`. -/
@[simp] theorem inv_dstMatrix (m : ℕ) : (dstMatrix m)⁻¹ = dstMatrix m :=
  Matrix.inv_eq_right_inv (dstMatrix_mul_self m)

/-- Complex unitary lift `dstMatrixComplex m = (dstMatrix m).map Complex.ofReal`. -/
noncomputable def dstMatrixComplex (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (dstMatrix m).map Complex.ofReal

theorem dstMatrixComplex_def (m : ℕ) :
    dstMatrixComplex m = (dstMatrix m).map Complex.ofReal := by rfl

@[simp, grind =] theorem dstMatrixComplex_apply (m : ℕ) (i j : Fin m) :
    dstMatrixComplex m i j = (dstMatrix m i j : ℂ) := by rfl

@[simp] theorem transpose_dstMatrixComplex (m : ℕ) : (dstMatrixComplex m)ᵀ = dstMatrixComplex m :=
  transpose_map_ofReal_of_symm (transpose_dstMatrix m)

@[simp] theorem conjTranspose_dstMatrixComplex (m : ℕ) :
    (dstMatrixComplex m)ᴴ = dstMatrixComplex m :=
  conjTranspose_map_ofReal_of_symm (transpose_dstMatrix m)

@[simp] theorem dstMatrixComplex_mul_self (m : ℕ) :
    dstMatrixComplex m * dstMatrixComplex m = 1 := by
  rw [dstMatrixComplex_def, ← map_ofReal_mul, dstMatrix_mul_self]
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Unitarity of `Matrix.dstMatrixComplex m`: `(S_m^{\mathbb{C}})ᴴ * S_m^{\mathbb{C}} = 1`. -/
theorem conjTranspose_dstMatrixComplex_mul_self (m : ℕ) :
    (dstMatrixComplex m)ᴴ * dstMatrixComplex m = 1 := by
  rw [conjTranspose_dstMatrixComplex, dstMatrixComplex_mul_self]

/-- `Matrix.dstMatrixComplex m` belongs to `unitaryGroup (Fin m) ℂ`. -/
theorem dstMatrixComplex_mem_unitaryGroup (m : ℕ) :
    dstMatrixComplex m ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_dstMatrixComplex] using
    dstMatrixComplex_mul_self m

/-- `Matrix.dstMatrixComplex m` is invertible (`IsUnit`). -/
theorem isUnit_dstMatrixComplex (m : ℕ) : IsUnit (dstMatrixComplex m) :=
  ⟨⟨dstMatrixComplex m, dstMatrixComplex m, dstMatrixComplex_mul_self m,
    dstMatrixComplex_mul_self m⟩, rfl⟩

@[simp] theorem inv_dstMatrixComplex (m : ℕ) : (dstMatrixComplex m)⁻¹ = dstMatrixComplex m :=
  Matrix.inv_eq_right_inv (dstMatrixComplex_mul_self m)

end DST1D

/-! ### 1D Eigenvalues and Simultaneous DST-I Diagonalization -/

section SimultaneousDiag1D

private lemma two_mul_halfAngle (m : ℕ) (k : Fin m) :
    Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1) =
      2 * (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Exact `k`-th eigenvalue `λ_k(T_m) = 2 - 2 cos(π (k + 1) / (m + 1))` of `poissonTridiag m`. -/
noncomputable def poissonTridiagEigenvalue (m : ℕ) : Fin m → ℝ :=
  fun k ↦ 2 - 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1))

theorem poissonTridiagEigenvalue_def (m : ℕ) : poissonTridiagEigenvalue m =
    fun k : Fin m ↦ 2 - 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1)) := by rfl

@[simp, grind =] theorem poissonTridiagEigenvalue_apply (m : ℕ) (k : Fin m) :
    poissonTridiagEigenvalue m k =
      2 - 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1)) := by rfl

/-- Half-angle sine identity `poissonTridiagEigenvalue m k = 4 sin²((k+1)π / (2(m+1)))`. -/
theorem poissonTridiagEigenvalue_eq_four_mul_sin_sq (m : ℕ) (k : Fin m) :
    poissonTridiagEigenvalue m k =
      4 * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 := by
  rw [poissonTridiagEigenvalue_apply, two_mul_halfAngle, Real.cos_two_mul, Real.cos_sq']; ring

/-- Every eigenvalue of `Matrix.poissonTridiag m` is strictly positive. -/
theorem poissonTridiagEigenvalue_pos (m : ℕ) (k : Fin m) : 0 < poissonTridiagEigenvalue m k := by
  rw [poissonTridiagEigenvalue_eq_four_mul_sin_sq]
  have hpos : 0 < ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) := by positivity
  have hlt : ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.val : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt; positivity

/-- Every eigenvalue of `Matrix.poissonTridiag m` is at most `4`. -/
theorem poissonTridiagEigenvalue_le_four (m : ℕ) (k : Fin m) :
    poissonTridiagEigenvalue m k ≤ 4 := by
  rw [poissonTridiagEigenvalue_eq_four_mul_sin_sq]
  nlinarith [Real.sin_sq_le_one (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))]

/-- Exact `k`-th eigenvalue `μ_k(G_m) = 4 + 2 cos(π (k + 1) / (m + 1))` of `massTridiag m`. -/
noncomputable def massTridiagEigenvalue (m : ℕ) : Fin m → ℝ :=
  fun k ↦ 4 + 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1))

theorem massTridiagEigenvalue_def (m : ℕ) : massTridiagEigenvalue m =
    fun k : Fin m ↦ 4 + 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1)) := by rfl

@[simp, grind =] theorem massTridiagEigenvalue_apply (m : ℕ) (k : Fin m) :
    massTridiagEigenvalue m k =
      4 + 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((m : ℝ) + 1)) := by rfl

/-- Half-angle cosine identity `massTridiagEigenvalue m k = 2 + 4 cos²((k+1)π / (2(m+1)))`. -/
theorem massTridiagEigenvalue_eq_two_add_four_mul_cos_sq (m : ℕ) (k : Fin m) :
    massTridiagEigenvalue m k =
      2 + 4 * Real.cos (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 := by
  rw [massTridiagEigenvalue_apply, two_mul_halfAngle, Real.cos_two_mul]; ring

/-- Lower eigenvalue bound `2 ≤ massTridiagEigenvalue m k`. -/
theorem two_le_massTridiagEigenvalue (m : ℕ) (k : Fin m) : 2 ≤ massTridiagEigenvalue m k := by
  rw [massTridiagEigenvalue_eq_two_add_four_mul_cos_sq]
  linarith [sq_nonneg (Real.cos (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))))]

/-- Upper eigenvalue bound `massTridiagEigenvalue m k ≤ 6`. -/
theorem massTridiagEigenvalue_le_six (m : ℕ) (k : Fin m) : massTridiagEigenvalue m k ≤ 6 := by
  rw [massTridiagEigenvalue_eq_two_add_four_mul_cos_sq]
  nlinarith [Real.cos_sq_le_one (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))]

/-- Every eigenvalue of `Matrix.massTridiag m` is strictly positive. -/
theorem massTridiagEigenvalue_pos (m : ℕ) (k : Fin m) : 0 < massTridiagEigenvalue m k := by
  linarith [two_le_massTridiagEigenvalue m k]

private lemma mul_dstMatrix_eq_dstMatrix_mul_diagonal {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (heig : ∀ k : Fin m, A *ᵥ discreteSineMode m k = d k • discreteSineMode m k) :
    A * dstMatrix m = dstMatrix m * diagonal d := by
  ext i k; rw [Matrix.mul_apply, Matrix.mul_diagonal]; simp only [dstMatrix_apply]
  have hcol : (∑ j : Fin m, A i j * (Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m j k)) =
      Real.sqrt (2 / ((m : ℝ) + 1)) * (A *ᵥ discreteSineMode m k) i := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteSineMode_comm m j k]; ring
  rw [hcol, heig k, Pi.smul_apply, smul_eq_mul, discreteSineMode_comm m k i]; ring

/-- Eigenvector matrix equation `T_m * S_m = S_m * diag(λ(T_m))`. -/
theorem poissonTridiag_mul_dstMatrix (m : ℕ) :
    poissonTridiag m * dstMatrix m = dstMatrix m * diagonal (poissonTridiagEigenvalue m) := by
  refine mul_dstMatrix_eq_dstMatrix_mul_diagonal _ _ fun k ↦ ?_
  rw [poissonTridiagEigenvalue_eq_four_mul_sin_sq]; exact mulVec_poissonTridiag_discreteSineMode m k

/-- **Exact DST-I diagonalization of `Matrix.poissonTridiag`**:
`S_m * T_m * S_m = diagonal (poissonTridiagEigenvalue m)`. -/
theorem dstMatrix_mul_poissonTridiag_mul_dstMatrix (m : ℕ) :
    dstMatrix m * poissonTridiag m * dstMatrix m = diagonal (poissonTridiagEigenvalue m) := by
  rw [Matrix.mul_assoc, poissonTridiag_mul_dstMatrix, ← Matrix.mul_assoc, dstMatrix_mul_self,
    Matrix.one_mul]

/-- Eigenvector matrix equation `G_m * S_m = S_m * diag(μ(G_m))`. -/
theorem massTridiag_mul_dstMatrix (m : ℕ) :
    massTridiag m * dstMatrix m = dstMatrix m * diagonal (massTridiagEigenvalue m) := by
  refine mul_dstMatrix_eq_dstMatrix_mul_diagonal _ _ fun k ↦ ?_
  rw [massTridiagEigenvalue_eq_two_add_four_mul_cos_sq]
  exact mulVec_massTridiag_discreteSineMode m k

/-- **Exact DST-I diagonalization of `Matrix.massTridiag`**:
`S_m * G_m * S_m = diagonal (massTridiagEigenvalue m)`. -/
theorem dstMatrix_mul_massTridiag_mul_dstMatrix (m : ℕ) :
    dstMatrix m * massTridiag m * dstMatrix m = diagonal (massTridiagEigenvalue m) := by
  rw [Matrix.mul_assoc, massTridiag_mul_dstMatrix, ← Matrix.mul_assoc, dstMatrix_mul_self,
    Matrix.one_mul]

end SimultaneousDiag1D

/-! ### 2D Normalized Orthogonal DST-I Matrix -/

section DST2D

/-- Normalized `m² × m²` 2D orthogonal DST-I matrix `S_m^{(2D)} = S_m ⊗ₖ S_m`. -/
noncomputable def dstMatrix2D (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  dstMatrix m ⊗ₖ dstMatrix m

theorem dstMatrix2D_def (m : ℕ) : dstMatrix2D m = dstMatrix m ⊗ₖ dstMatrix m := by rfl

@[simp, grind =] theorem dstMatrix2D_apply (m : ℕ) (i j : Fin m × Fin m) :
    dstMatrix2D m i j = dstMatrix m i.1 j.1 * dstMatrix m i.2 j.2 := by rfl

/-- `Matrix.dstMatrix2D m` is symmetric. -/
theorem isSymm_dstMatrix2D (m : ℕ) : (dstMatrix2D m).IsSymm := by
  rw [IsSymm, dstMatrix2D_def, ← kroneckerMap_transpose, transpose_dstMatrix]

@[simp] theorem transpose_dstMatrix2D (m : ℕ) : (dstMatrix2D m)ᵀ = dstMatrix2D m :=
  (isSymm_dstMatrix2D m).eq

theorem conjTranspose_dstMatrix2D (m : ℕ) : (dstMatrix2D m)ᴴ = dstMatrix2D m := by
  simp [conjTranspose_eq_transpose_of_trivial]

/-- **Exact orthogonality and involutivity of `Matrix.dstMatrix2D`**:
`S_m^{(2D)} * S_m^{(2D)} = 1`. -/
@[simp] theorem dstMatrix2D_mul_self (m : ℕ) : dstMatrix2D m * dstMatrix2D m = 1 := by
  rw [dstMatrix2D_def, ← mul_kronecker_mul, dstMatrix_mul_self, one_kronecker_one]

/-- `Matrix.dstMatrix2D m` belongs to `orthogonalGroup (Fin m × Fin m) ℝ`. -/
theorem dstMatrix2D_mem_orthogonalGroup (m : ℕ) :
    dstMatrix2D m ∈ orthogonalGroup (Fin m × Fin m) ℝ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_dstMatrix2D] using dstMatrix2D_mul_self m

/-- `Matrix.dstMatrix2D m` is invertible (`IsUnit`). -/
theorem isUnit_dstMatrix2D (m : ℕ) : IsUnit (dstMatrix2D m) :=
  ⟨⟨dstMatrix2D m, dstMatrix2D m, dstMatrix2D_mul_self m, dstMatrix2D_mul_self m⟩, rfl⟩

@[simp] theorem inv_dstMatrix2D (m : ℕ) : (dstMatrix2D m)⁻¹ = dstMatrix2D m :=
  Matrix.inv_eq_right_inv (dstMatrix2D_mul_self m)

/-- Complex unitary lift `dstMatrix2DComplex m = (dstMatrix2D m).map Complex.ofReal`. -/
noncomputable def dstMatrix2DComplex (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  (dstMatrix2D m).map Complex.ofReal

theorem dstMatrix2DComplex_def (m : ℕ) :
    dstMatrix2DComplex m = (dstMatrix2D m).map Complex.ofReal := by rfl

@[simp, grind =] theorem dstMatrix2DComplex_apply (m : ℕ) (i j : Fin m × Fin m) :
    dstMatrix2DComplex m i j = (dstMatrix2D m i j : ℂ) := by rfl

/-- Kronecker factorization of the complex 2D DST-I matrix. -/
theorem dstMatrix2DComplex_eq_kronecker (m : ℕ) :
    dstMatrix2DComplex m = dstMatrixComplex m ⊗ₖ dstMatrixComplex m := by
  ext i j; simp [dstMatrix2DComplex_apply, dstMatrix2D_apply, dstMatrixComplex_apply]

@[simp] theorem transpose_dstMatrix2DComplex (m : ℕ) :
    (dstMatrix2DComplex m)ᵀ = dstMatrix2DComplex m :=
  transpose_map_ofReal_of_symm (transpose_dstMatrix2D m)

@[simp] theorem conjTranspose_dstMatrix2DComplex (m : ℕ) :
    (dstMatrix2DComplex m)ᴴ = dstMatrix2DComplex m :=
  conjTranspose_map_ofReal_of_symm (transpose_dstMatrix2D m)

@[simp] theorem dstMatrix2DComplex_mul_self (m : ℕ) :
    dstMatrix2DComplex m * dstMatrix2DComplex m = 1 := by
  rw [dstMatrix2DComplex_eq_kronecker, ← mul_kronecker_mul, dstMatrixComplex_mul_self,
    one_kronecker_one]

/-- Unitarity of `Matrix.dstMatrix2DComplex m`: `(S_m^{(2D)})ᴴ * S_m^{(2D)} = 1`. -/
theorem conjTranspose_dstMatrix2DComplex_mul_self (m : ℕ) :
    (dstMatrix2DComplex m)ᴴ * dstMatrix2DComplex m = 1 := by
  rw [conjTranspose_dstMatrix2DComplex, dstMatrix2DComplex_mul_self]

/-- `Matrix.dstMatrix2DComplex m` belongs to `unitaryGroup (Fin m × Fin m) ℂ`. -/
theorem dstMatrix2DComplex_mem_unitaryGroup (m : ℕ) :
    dstMatrix2DComplex m ∈ unitaryGroup (Fin m × Fin m) ℂ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_dstMatrix2DComplex] using
    dstMatrix2DComplex_mul_self m

/-- `Matrix.dstMatrix2DComplex m` is invertible (`IsUnit`). -/
theorem isUnit_dstMatrix2DComplex (m : ℕ) : IsUnit (dstMatrix2DComplex m) :=
  ⟨⟨dstMatrix2DComplex m, dstMatrix2DComplex m, dstMatrix2DComplex_mul_self m,
    dstMatrix2DComplex_mul_self m⟩, rfl⟩

@[simp] theorem inv_dstMatrix2DComplex (m : ℕ) :
    (dstMatrix2DComplex m)⁻¹ = dstMatrix2DComplex m :=
  Matrix.inv_eq_right_inv (dstMatrix2DComplex_mul_self m)

end DST2D

/-! ### 1D `P_1` and 2D `Q_1` Uniform-Grid FEM Matrices -/

section UniformGridMatrices

/-- 1D uniform-grid `P_1` mass matrix `M_{m,h}^{1D} = (h / 6) • G_m` for mesh width `h`. -/
noncomputable def p1Mass1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ := (h / 6) • massTridiag m

theorem p1Mass1D_def (m : ℕ) (h : ℝ) : p1Mass1D m h = (h / 6) • massTridiag m := by rfl

@[simp, grind =] theorem p1Mass1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    p1Mass1D m h i j = (h / 6) * massTridiag m i j := by rfl

/-- Bridge to `Matrix.poissonP1Mass` at `h = 1 / (m + 1)`. -/
theorem p1Mass1D_unitMesh (m : ℕ) : p1Mass1D m (1 / ((m : ℝ) + 1)) = poissonP1Mass m := by
  rw [p1Mass1D_def, poissonP1Mass_def]; congr 1; rw [div_div, mul_comm]

theorem isSymm_p1Mass1D (m : ℕ) (h : ℝ) : (p1Mass1D m h).IsSymm := (isSymm_massTridiag m).smul _

/-- `Matrix.p1Mass1D m h` is positive definite for `0 < h`. -/
theorem posDef_p1Mass1D (m : ℕ) {h : ℝ} (hh : 0 < h) : (p1Mass1D m h).PosDef :=
  (posDef_massTridiag m).smul (by positivity)

/-- `Matrix.p1Mass1D m h` is invertible whenever `h ≠ 0`. -/
theorem isUnit_p1Mass1D (m : ℕ) {h : ℝ} (hh : h ≠ 0) : IsUnit (p1Mass1D m h) := by
  rw [p1Mass1D_def, isUnit_iff_isUnit_det, det_smul]
  exact IsUnit.mul (Ne.isUnit (pow_ne_zero _ (div_ne_zero hh (by norm_num))))
    ((isUnit_iff_isUnit_det _).mp (posDef_massTridiag m).isUnit)

/-- Exact 1D DST-I diagonalization of `Matrix.p1Mass1D m h`. -/
theorem dstMatrix_mul_p1Mass1D_mul_dstMatrix (m : ℕ) (h : ℝ) :
    dstMatrix m * p1Mass1D m h * dstMatrix m =
      diagonal (fun k ↦ (h / 6) * massTridiagEigenvalue m k) := by
  rw [p1Mass1D_def, Matrix.mul_smul, Matrix.smul_mul, dstMatrix_mul_massTridiag_mul_dstMatrix]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- 1D uniform-grid `P_1` stiffness matrix `K_{m,h}^{1D} = h⁻¹ • T_m` for mesh width `h`. -/
noncomputable def p1Stiffness1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ := h⁻¹ • poissonTridiag m

theorem p1Stiffness1D_def (m : ℕ) (h : ℝ) : p1Stiffness1D m h = h⁻¹ • poissonTridiag m := by rfl

@[simp, grind =] theorem p1Stiffness1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    p1Stiffness1D m h i j = h⁻¹ * poissonTridiag m i j := by rfl

/-- Bridge to `Matrix.poissonP1Stiffness` at `h = 1 / (m + 1)`. -/
theorem p1Stiffness1D_unitMesh (m : ℕ) :
    p1Stiffness1D m (1 / ((m : ℝ) + 1)) = poissonP1Stiffness m := by
  rw [p1Stiffness1D_def, poissonP1Stiffness_def, one_div, inv_inv]

theorem isSymm_p1Stiffness1D (m : ℕ) (h : ℝ) : (p1Stiffness1D m h).IsSymm :=
  (isSymm_poissonTridiag m).smul _

/-- `Matrix.p1Stiffness1D m h` is positive definite for `0 < h`. -/
theorem posDef_p1Stiffness1D (m : ℕ) {h : ℝ} (hh : 0 < h) : (p1Stiffness1D m h).PosDef :=
  (posDef_poissonTridiag m).smul (inv_pos.mpr hh)

/-- Exact 1D DST-I diagonalization of `Matrix.p1Stiffness1D m h`. -/
theorem dstMatrix_mul_p1Stiffness1D_mul_dstMatrix (m : ℕ) (h : ℝ) :
    dstMatrix m * p1Stiffness1D m h * dstMatrix m =
      diagonal (fun k ↦ h⁻¹ * poissonTridiagEigenvalue m k) := by
  rw [p1Stiffness1D_def, Matrix.mul_smul, Matrix.smul_mul,
    dstMatrix_mul_poissonTridiag_mul_dstMatrix]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- 2D uniform-grid `Q_1` bilinear finite element mass matrix `M_{m,h}^{1D} ⊗ₖ M_{m,h}^{1D}`. -/
noncomputable def q1Mass2D (m : ℕ) (h : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  p1Mass1D m h ⊗ₖ p1Mass1D m h

theorem q1Mass2D_def (m : ℕ) (h : ℝ) : q1Mass2D m h = p1Mass1D m h ⊗ₖ p1Mass1D m h := by rfl

@[simp, grind =] theorem q1Mass2D_apply (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    q1Mass2D m h i j = p1Mass1D m h i.1 j.1 * p1Mass1D m h i.2 j.2 := by rfl

/-- `Matrix.q1Mass2D m h` is symmetric. -/
theorem isSymm_q1Mass2D (m : ℕ) (h : ℝ) : (q1Mass2D m h).IsSymm := by
  rw [IsSymm, q1Mass2D_def, ← kroneckerMap_transpose, (isSymm_p1Mass1D m h).eq]

/-- 2D uniform-grid `Q_1` bilinear finite element stiffness matrix
`(K_{m,h}^{1D} ⊗ₖ M_{m,h}^{1D}) + (M_{m,h}^{1D} ⊗ₖ K_{m,h}^{1D})`. -/
noncomputable def q1Stiffness2D (m : ℕ) (h : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (p1Stiffness1D m h ⊗ₖ p1Mass1D m h) + (p1Mass1D m h ⊗ₖ p1Stiffness1D m h)

theorem q1Stiffness2D_def (m : ℕ) (h : ℝ) : q1Stiffness2D m h =
    (p1Stiffness1D m h ⊗ₖ p1Mass1D m h) + (p1Mass1D m h ⊗ₖ p1Stiffness1D m h) := by rfl

@[simp, grind =] theorem q1Stiffness2D_apply (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    q1Stiffness2D m h i j = p1Stiffness1D m h i.1 j.1 * p1Mass1D m h i.2 j.2 +
      p1Mass1D m h i.1 j.1 * p1Stiffness1D m h i.2 j.2 := by rfl

/-- `Matrix.q1Stiffness2D m h` is symmetric. -/
theorem isSymm_q1Stiffness2D (m : ℕ) (h : ℝ) : (q1Stiffness2D m h).IsSymm := by
  rw [IsSymm, q1Stiffness2D_def, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
    (isSymm_p1Stiffness1D m h).eq, (isSymm_p1Mass1D m h).eq]

/-- 2D five-point finite-difference Dirichlet Laplacian `h⁻² • ((T_m ⊗ₖ 1) + (1 ⊗ₖ T_m))`. -/
noncomputable def laplacian2D (m : ℕ) (h : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (h ^ 2)⁻¹ • ((poissonTridiag m ⊗ₖ 1) + (1 ⊗ₖ poissonTridiag m))

theorem laplacian2D_def (m : ℕ) (h : ℝ) :
    laplacian2D m h = (h ^ 2)⁻¹ • ((poissonTridiag m ⊗ₖ 1) + (1 ⊗ₖ poissonTridiag m)) := by rfl

@[simp, grind =] theorem laplacian2D_apply (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    laplacian2D m h i j =
      (h ^ 2)⁻¹ * (poissonTridiag m i.1 j.1 * (1 : Matrix (Fin m) (Fin m) ℝ) i.2 j.2 +
        (1 : Matrix (Fin m) (Fin m) ℝ) i.1 j.1 * poissonTridiag m i.2 j.2) := by rfl

/-- `Matrix.laplacian2D m h` is symmetric. -/
theorem isSymm_laplacian2D (m : ℕ) (h : ℝ) : (laplacian2D m h).IsSymm := by
  rw [IsSymm, laplacian2D_def, transpose_smul, transpose_add, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, transpose_one, (isSymm_poissonTridiag m).eq]

/-- Exact eigenvalue of `Matrix.q1Mass2D m h` at 2D frequency mode `k = (k₁, k₂)`. -/
noncomputable def q1Mass2DEigenvalue (m : ℕ) (h : ℝ) : Fin m × Fin m → ℝ :=
  fun k ↦ (h / 6 * massTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2)

theorem q1Mass2DEigenvalue_def (m : ℕ) (h : ℝ) : q1Mass2DEigenvalue m h = fun k : Fin m × Fin m ↦
    (h / 6 * massTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2) := by rfl

@[simp, grind =] theorem q1Mass2DEigenvalue_apply (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    q1Mass2DEigenvalue m h k =
      (h / 6 * massTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2) := by rfl

/-- Strict positivity of every eigenvalue of `Matrix.q1Mass2D m h` for `h ≠ 0`. -/
theorem q1Mass2DEigenvalue_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) (k : Fin m × Fin m) :
    0 < q1Mass2DEigenvalue m h k := by
  rw [q1Mass2DEigenvalue_apply, show (h / 6 * massTridiagEigenvalue m k.1) *
    (h / 6 * massTridiagEigenvalue m k.2) =
    (h / 6) ^ 2 * (massTridiagEigenvalue m k.1 * massTridiagEigenvalue m k.2) by ring]
  have h1 := massTridiagEigenvalue_pos m k.1; have h2 := massTridiagEigenvalue_pos m k.2
  have hsq : 0 < (h / 6) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hh (by norm_num))
  positivity

/-- Exact eigenvalue of `Matrix.q1Stiffness2D m h` at 2D frequency mode `k = (k₁, k₂)`. -/
noncomputable def q1Stiffness2DEigenvalue (m : ℕ) (h : ℝ) : Fin m × Fin m → ℝ := fun k ↦
  (h⁻¹ * poissonTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2) +
    (h / 6 * massTridiagEigenvalue m k.1) * (h⁻¹ * poissonTridiagEigenvalue m k.2)

theorem q1Stiffness2DEigenvalue_def (m : ℕ) (h : ℝ) :
    q1Stiffness2DEigenvalue m h = fun k : Fin m × Fin m ↦
      (h⁻¹ * poissonTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2) +
        (h / 6 * massTridiagEigenvalue m k.1) * (h⁻¹ * poissonTridiagEigenvalue m k.2) := by rfl

@[simp, grind =] theorem q1Stiffness2DEigenvalue_apply (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    q1Stiffness2DEigenvalue m h k =
      (h⁻¹ * poissonTridiagEigenvalue m k.1) * (h / 6 * massTridiagEigenvalue m k.2) +
        (h / 6 * massTridiagEigenvalue m k.1) * (h⁻¹ * poissonTridiagEigenvalue m k.2) := by rfl

/-- Scale-invariant simplification of `q1Stiffness2DEigenvalue` when `h ≠ 0`. -/
theorem q1Stiffness2DEigenvalue_eq_of_ne_zero (m : ℕ) {h : ℝ} (hh : h ≠ 0) (k : Fin m × Fin m) :
    q1Stiffness2DEigenvalue m h k =
      (poissonTridiagEigenvalue m k.1 * massTridiagEigenvalue m k.2 +
        massTridiagEigenvalue m k.1 * poissonTridiagEigenvalue m k.2) / 6 := by
  rw [q1Stiffness2DEigenvalue_apply]; field_simp [hh]

/-- Strict positivity of every eigenvalue of `Matrix.q1Stiffness2D m h` for `h ≠ 0`. -/
theorem q1Stiffness2DEigenvalue_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) (k : Fin m × Fin m) :
    0 < q1Stiffness2DEigenvalue m h k := by
  rw [q1Stiffness2DEigenvalue_eq_of_ne_zero m hh k]
  have hp1 := poissonTridiagEigenvalue_pos m k.1; have hp2 := poissonTridiagEigenvalue_pos m k.2
  have hm1 := massTridiagEigenvalue_pos m k.1; have hm2 := massTridiagEigenvalue_pos m k.2
  positivity

/-- Exact eigenvalue of `Matrix.laplacian2D m h` at 2D frequency mode `k = (k₁, k₂)`. -/
noncomputable def laplacian2DEigenvalue (m : ℕ) (h : ℝ) : Fin m × Fin m → ℝ :=
  fun k ↦ (h ^ 2)⁻¹ * (poissonTridiagEigenvalue m k.1 + poissonTridiagEigenvalue m k.2)

theorem laplacian2DEigenvalue_def (m : ℕ) (h : ℝ) : laplacian2DEigenvalue m h =
    fun k : Fin m × Fin m ↦
      (h ^ 2)⁻¹ * (poissonTridiagEigenvalue m k.1 + poissonTridiagEigenvalue m k.2) := by rfl

@[simp, grind =] theorem laplacian2DEigenvalue_apply (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    laplacian2DEigenvalue m h k =
      (h ^ 2)⁻¹ * (poissonTridiagEigenvalue m k.1 + poissonTridiagEigenvalue m k.2) := by rfl

/-- Strict positivity of every eigenvalue of `Matrix.laplacian2D m h` for `h ≠ 0`. -/
theorem laplacian2DEigenvalue_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) (k : Fin m × Fin m) :
    0 < laplacian2DEigenvalue m h k := by
  rw [laplacian2DEigenvalue_apply]; have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hp1 := poissonTridiagEigenvalue_pos m k.1; have hp2 := poissonTridiagEigenvalue_pos m k.2
  positivity

/-- **Simultaneous 2D DST-I diagonalization of `Matrix.q1Mass2D`**:
`S_m^{(2D)} * M_{m,h}^{2D} * S_m^{(2D)} = diagonal (q1Mass2DEigenvalue m h)`. -/
theorem dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D (m : ℕ) (h : ℝ) :
    dstMatrix2D m * q1Mass2D m h * dstMatrix2D m = diagonal (q1Mass2DEigenvalue m h) := by
  rw [dstMatrix2D_def, q1Mass2D_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    dstMatrix_mul_p1Mass1D_mul_dstMatrix, diagonal_kronecker_diagonal]; rfl

/-- **Simultaneous 2D DST-I diagonalization of `Matrix.q1Stiffness2D`**:
`S_m^{(2D)} * K_{m,h}^{2D} * S_m^{(2D)} = diagonal (q1Stiffness2DEigenvalue m h)`. -/
theorem dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D (m : ℕ) (h : ℝ) :
    dstMatrix2D m * q1Stiffness2D m h * dstMatrix2D m =
      diagonal (q1Stiffness2DEigenvalue m h) := by
  rw [q1Stiffness2D_def, Matrix.mul_add, Matrix.add_mul, dstMatrix2D_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    dstMatrix_mul_p1Stiffness1D_mul_dstMatrix, dstMatrix_mul_p1Mass1D_mul_dstMatrix,
    diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Simultaneous 2D DST-I diagonalization of `Matrix.laplacian2D`**:
`S_m^{(2D)} * Δ_{m,h}^{2D} * S_m^{(2D)} = diagonal (laplacian2DEigenvalue m h)`. -/
theorem dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D (m : ℕ) (h : ℝ) :
    dstMatrix2D m * laplacian2D m h * dstMatrix2D m = diagonal (laplacian2DEigenvalue m h) := by
  rw [laplacian2D_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    dstMatrix2D_def, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, dstMatrix_mul_self,
    dstMatrix_mul_poissonTridiag_mul_dstMatrix, ← diagonal_one,
    diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Complex pencil simultaneous diagonalization**: for any `μ, τ : ℂ`, the complex pencil
`μ M_{m,h}^{2D} + τ K_{m,h}^{2D}` is unitarily diagonalized by `Matrix.dstMatrix2DComplex m`. -/
theorem dstMatrix2DComplex_mul_pencil_mul_dstMatrix2DComplex (m : ℕ) (h : ℝ) (μ τ : ℂ) :
    dstMatrix2DComplex m *
        (μ • (q1Mass2D m h).map Complex.ofReal + τ • (q1Stiffness2D m h).map Complex.ofReal) *
        dstMatrix2DComplex m =
      diagonal (fun k ↦ μ * (q1Mass2DEigenvalue m h k : ℂ) +
        τ * (q1Stiffness2DEigenvalue m h k : ℂ)) := by
  have hmap_diag : ∀ d : Fin m × Fin m → ℝ,
      (diagonal d).map Complex.ofReal = diagonal (fun k ↦ (d k : ℂ)) := fun d ↦ by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hM : dstMatrix2DComplex m * (q1Mass2D m h).map Complex.ofReal * dstMatrix2DComplex m =
      diagonal (fun k ↦ (q1Mass2DEigenvalue m h k : ℂ)) := by
    rw [dstMatrix2DComplex_def, ← map_ofReal_mul, ← map_ofReal_mul,
      dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D, hmap_diag]
  have hK : dstMatrix2DComplex m * (q1Stiffness2D m h).map Complex.ofReal *
      dstMatrix2DComplex m = diagonal (fun k ↦ (q1Stiffness2DEigenvalue m h k : ℂ)) := by
    rw [dstMatrix2DComplex_def, ← map_ofReal_mul, ← map_ofReal_mul,
      dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D, hmap_diag]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hM, hK]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma posDef_of_dstMatrix2D_mul_mul_eq_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hdiag : dstMatrix2D m * A * dstMatrix2D m = diagonal d) (hpos : ∀ k, 0 < d k) : A.PosDef := by
  have hA : A = (dstMatrix2D m)ᴴ * diagonal d * dstMatrix2D m := by
    rw [conjTranspose_dstMatrix2D, ← hdiag]
    calc A = 1 * A * 1 := by simp
      _ = (dstMatrix2D m * dstMatrix2D m) * A * (dstMatrix2D m * dstMatrix2D m) := by
          rw [dstMatrix2D_mul_self]
      _ = dstMatrix2D m * (dstMatrix2D m * A * dstMatrix2D m) * dstMatrix2D m := by
          simp only [Matrix.mul_assoc]
  rw [hA]
  exact (PosDef.diagonal hpos).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (isUnit_dstMatrix2D m))

/-- Symmetric positive definiteness of `Matrix.q1Mass2D m h` for any nonzero `h`. -/
theorem posDef_q1Mass2D_of_ne_zero (m : ℕ) {h : ℝ} (hh : h ≠ 0) : (q1Mass2D m h).PosDef :=
  posDef_of_dstMatrix2D_mul_mul_eq_diagonal
    (dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D m h) (q1Mass2DEigenvalue_pos m hh)

/-- Symmetric positive definiteness of `Matrix.q1Mass2D m h` for `0 < h`. -/
theorem posDef_q1Mass2D (m : ℕ) {h : ℝ} (hh : 0 < h) : (q1Mass2D m h).PosDef :=
  posDef_q1Mass2D_of_ne_zero m hh.ne'

/-- Symmetric positive definiteness of `Matrix.q1Stiffness2D m h` for any nonzero `h`. -/
theorem posDef_q1Stiffness2D_of_ne_zero (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (q1Stiffness2D m h).PosDef :=
  posDef_of_dstMatrix2D_mul_mul_eq_diagonal
    (dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D m h) (q1Stiffness2DEigenvalue_pos m hh)

/-- Symmetric positive definiteness of `Matrix.q1Stiffness2D m h` for `0 < h`. -/
theorem posDef_q1Stiffness2D (m : ℕ) {h : ℝ} (hh : 0 < h) : (q1Stiffness2D m h).PosDef :=
  posDef_q1Stiffness2D_of_ne_zero m hh.ne'

/-- Symmetric positive definiteness of `Matrix.laplacian2D m h` for any nonzero `h`. -/
theorem posDef_laplacian2D (m : ℕ) {h : ℝ} (hh : h ≠ 0) : (laplacian2D m h).PosDef :=
  posDef_of_dstMatrix2D_mul_mul_eq_diagonal
    (dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D m h) (laplacian2DEigenvalue_pos m hh)

end UniformGridMatrices

/-! ### Condition Number Calculus and Uniform Conditioning Bounds -/

section ConditioningBounds

open scoped Matrix.Norms.L2Operator

/-- Multiplicativity of the Euclidean condition number under Kronecker products of nonsingular
matrices: `κ₂(A ⊗ₖ B) = κ₂(A) * κ₂(B)`. -/
theorem l2CondNumber_kronecker_of_isUnit {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B).l2CondNumber = A.l2CondNumber * B.l2CondNumber := by
  have hinv : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← mul_kronecker_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB), one_kronecker_one]
  rw [l2CondNumber_def, l2CondNumber_def, l2CondNumber_def, hinv, l2_opNorm_kronecker,
    l2_opNorm_kronecker]; ring

private lemma l2_opNorm_reindex_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m 𝕜) : ‖A.reindex e e‖ ≤ ‖A‖ := by
  let U : EuclideanSpace 𝕜 m ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have heq : Matrix.toEuclideanCLM (𝕜 := 𝕜) (A.reindex e e) x =
      U (Matrix.toEuclideanCLM (𝕜 := 𝕜) A (U.symm x)) := by
    apply PiLp.ext; intro j
    simp only [Matrix.ofLp_toEuclideanCLM, U, LinearIsometryEquiv.piLpCongrLeft_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.piCongrLeft'_apply,
      mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa using (Equiv.sum_comp e.symm fun k ↦ A (e.symm j) k * x.ofLp (e k))
  rw [heq, U.norm_map, ← U.symm.norm_map x]
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm (U.symm x)

private lemma l2_opNorm_reindex {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m 𝕜) : ‖A.reindex e e‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e A) ?_
  have hback : (A.reindex e e).reindex e.symm e.symm = A := by ext i j; simp
  simpa only [hback] using l2_opNorm_reindex_le e.symm (A.reindex e e)

/-- Index relabeling preserves the Euclidean spectral condition number:
`κ₂(A.reindex e e) = κ₂(A)`. -/
theorem l2CondNumber_reindex {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m 𝕜) :
    (A.reindex e e).l2CondNumber = A.l2CondNumber := by
  have hinv : (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
    by_cases hA : IsUnit A
    · refine Matrix.inv_eq_right_inv ?_
      have hmul : (A.reindex e e) * (A⁻¹.reindex e e) = (A * A⁻¹).reindex e e := by
        ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * A⁻¹ k (e.symm j)
      rw [hmul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
      have hnotR : ¬ IsUnit (A.reindex e e).det := by rwa [Matrix.det_reindex_self]
      rw [nonsing_inv_apply_not_isUnit _ hnotR, nonsing_inv_apply_not_isUnit _ hnotA]
      ext i j; simp
  rw [l2CondNumber_def, l2CondNumber_def, hinv, l2_opNorm_reindex, l2_opNorm_reindex]

/-- Uniform `ℓ₂` condition number bound `κ₂(G_m) ≤ 3` for `Matrix.massTridiag`. -/
theorem l2CondNumber_massTridiag_le_three (m : ℕ) : (massTridiag m).l2CondNumber ≤ 3 := by
  have hinv_diag : (diagonal (massTridiagEigenvalue m))⁻¹ =
      diagonal (fun k ↦ (massTridiagEigenvalue m k)⁻¹) := Matrix.inv_eq_right_inv <| by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (massTridiagEigenvalue_pos m i).ne'
    · simp [hij]
  have hU : dstMatrix m ∈ unitaryGroup (Fin m) ℝ := dstMatrix_mem_orthogonalGroup m
  rw [← l2CondNumber_unitary_mul_mul (massTridiag m) hU hU,
    dstMatrix_mul_massTridiag_mul_dstMatrix, l2CondNumber_def, hinv_diag,
    l2_opNorm_diagonal, l2_opNorm_diagonal]
  have hnorm_le : ‖massTridiagEigenvalue m‖ ≤ 6 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    fun k ↦ by
      rw [Real.norm_of_nonneg (massTridiagEigenvalue_pos m k).le]
      exact massTridiagEigenvalue_le_six m k
  have hinv_le : ‖fun k ↦ (massTridiagEigenvalue m k)⁻¹‖ ≤ (1 / 2 : ℝ) :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (massTridiagEigenvalue_pos m k).le), one_div]
      exact inv_anti₀ two_pos (two_le_massTridiagEigenvalue m k)
  calc ‖massTridiagEigenvalue m‖ * ‖fun k ↦ (massTridiagEigenvalue m k)⁻¹‖
      ≤ 6 * (1 / 2 : ℝ) := mul_le_mul hnorm_le hinv_le (norm_nonneg _) (by norm_num)
    _ = 3 := by norm_num

/-- **Uniform conditioning of the 1D `P_1` mass matrix**: `κ₂(M_{m,h}^{1D}) ≤ 3` for `h ≠ 0`. -/
theorem l2CondNumber_p1Mass1D_le_three (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (p1Mass1D m h).l2CondNumber ≤ 3 := by
  rw [p1Mass1D_def, l2CondNumber_smul_of_ne_zero _ (div_ne_zero hh (by norm_num))]
  exact l2CondNumber_massTridiag_le_three m

/-- **Uniform conditioning of the 2D `Q_1` bilinear mass matrix**: `κ₂(M_{m,h}^{2D}) ≤ 9`. -/
theorem l2CondNumber_q1Mass2D_le_nine (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (q1Mass2D m h).l2CondNumber ≤ 9 := by
  rw [q1Mass2D_def, l2CondNumber_kronecker_of_isUnit (isUnit_p1Mass1D m hh) (isUnit_p1Mass1D m hh)]
  nlinarith [l2CondNumber_p1Mass1D_le_three m hh, l2CondNumber_nonneg (p1Mass1D m h)]

/-- Square-root conditioning bound `√κ₂(M_{m,h}^{2D}) ≤ 3` for every `m : ℕ` and `h ≠ 0`. -/
theorem sqrt_l2CondNumber_q1Mass2D_le_three (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    Real.sqrt (q1Mass2D m h).l2CondNumber ≤ 3 := by
  calc Real.sqrt (q1Mass2D m h).l2CondNumber ≤ Real.sqrt 9 :=
      Real.sqrt_le_sqrt (l2CondNumber_q1Mass2D_le_nine m hh)
    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Flattened-index conditioning bound via `finProdFinEquiv`: `κ₂ ≤ 9`. -/
theorem l2CondNumber_reindex_q1Mass2D_le_nine (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ((q1Mass2D m h).reindex finProdFinEquiv finProdFinEquiv).l2CondNumber ≤ 9 := by
  rw [l2CondNumber_reindex]; exact l2CondNumber_q1Mass2D_le_nine m hh

end ConditioningBounds

/-! ### 9-Point Stencil Sparsity Bounds (`Matrix.entryZeroNorm`) -/

section SparsityBounds

private def tridiagFinset (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦
    p.1.val = p.2.val ∨ p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val

private lemma card_filter_prod_le {m c : ℕ} {P : Fin m → Fin m → Prop} [DecidableRel P]
    (hrow : ∀ i : Fin m, (Finset.univ.filter fun j : Fin m ↦ P i j).card ≤ c) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ P p.1 p.2).card ≤ c * m := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc (∑ i : Fin m, ∑ j : Fin m, if P i j then 1 else 0)
      = ∑ i : Fin m, (Finset.univ.filter fun j : Fin m ↦ P i j).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ _i : Fin m, c := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = c * m := by simp [mul_comm]

private lemma card_tridiagFinset_le (m : ℕ) : (tridiagFinset m).card ≤ 3 * m :=
  card_filter_prod_le (m := m) (c := 3)
    (P := fun i j ↦ i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) fun i ↦ by
    have hcard : (Finset.univ.filter fun j : Fin m ↦
        i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val).card ≤
        ({i.val, i.val + 1, i.val - 1} : Finset ℕ).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; omega
    exact hcard.trans <| (Finset.card_insert_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by norm_num)) 1

private lemma card_offdiagFinset_le (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦
      p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val).card ≤ 2 * m :=
  card_filter_prod_le (m := m) (c := 2)
    (P := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val) fun i ↦ by
    have hcard : (Finset.univ.filter fun j : Fin m ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val).card ≤
        ({i.val + 1, i.val - 1} : Finset ℕ).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ e ↦ Fin.ext e)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; omega
    exact hcard.trans ((Finset.card_insert_le _ _).trans (by norm_num))

private lemma support_poissonTridiag {m : ℕ} {i j : Fin m} (h : poissonTridiag m i j ≠ 0) :
    i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_contra hc; push Not at hc; simp [poissonTridiag_apply, hc.1, hc.2.1, hc.2.2] at h

private lemma support_massTridiag {m : ℕ} {i j : Fin m} (h : massTridiag m i j ≠ 0) :
    i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_contra hc; push Not at hc; simp [massTridiag_apply, hc.1, hc.2.1, hc.2.2] at h

private lemma entryZeroNorm_le_of_tridiag {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j : Fin m, A i j ≠ 0 → i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    A.entryZeroNorm ≤ 3 * m := by
  classical
  rw [entryZeroNorm_eq_card_filter]
  refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_tridiagFinset_le m)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simpa only [tridiagFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hA p.1 p.2 hp

/-- Tridiagonal sparsity bound `‖T_m‖₀ ≤ 3 m` for `Matrix.poissonTridiag`. -/
theorem entryZeroNorm_poissonTridiag_le (m : ℕ) : (poissonTridiag m).entryZeroNorm ≤ 3 * m :=
  entryZeroNorm_le_of_tridiag fun _ _ h ↦ support_poissonTridiag h

/-- Tridiagonal sparsity bound `‖G_m‖₀ ≤ 3 m` for `Matrix.massTridiag`. -/
theorem entryZeroNorm_massTridiag_le (m : ℕ) : (massTridiag m).entryZeroNorm ≤ 3 * m :=
  entryZeroNorm_le_of_tridiag fun _ _ h ↦ support_massTridiag h

private lemma entryZeroNorm_le_of_ninePoint {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ}
    (hA : ∀ i j : Fin m × Fin m, A i j ≠ 0 →
      (i.1.val = j.1.val ∨ i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val) ∧
      (i.2.val = j.2.val ∨ i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) :
    A.entryZeroNorm ≤ 9 * (m * m) := by
  classical
  rw [entryZeroNorm_eq_card_filter]
  have hcard : (Finset.univ.filter fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦
      A p.1 p.2 ≠ 0).card ≤ (tridiagFinset m ×ˢ tridiagFinset m).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (fun p hp ↦ ?_) fun p₁ _ p₂ _ heq ↦ ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa only [Finset.mem_coe, Finset.mem_product, tridiagFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] using hA p.1 p.2 hp
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := by simpa [Prod.mk.injEq] using heq
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  calc _ ≤ (tridiagFinset m).card * (tridiagFinset m).card := by
        simpa only [Finset.card_product] using hcard
    _ ≤ (3 * m) * (3 * m) := Nat.mul_le_mul (card_tridiagFinset_le m) (card_tridiagFinset_le m)
    _ = 9 * (m * m) := by ring

/-- **9-point stencil sparsity bound for `Matrix.q1Mass2D`**: `‖M_{m,h}^{2D}‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1Mass2D_le (m : ℕ) (h : ℝ) :
    (q1Mass2D m h).entryZeroNorm ≤ 9 * (m * m) := by
  refine entryZeroNorm_le_of_ninePoint fun i j hne ↦ ?_
  rw [q1Mass2D_apply, p1Mass1D_apply, p1Mass1D_apply] at hne
  exact ⟨support_massTridiag (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    support_massTridiag (right_ne_zero_of_mul (right_ne_zero_of_mul hne))⟩

/-- **9-point stencil sparsity bound for `Matrix.q1Stiffness2D`**: `‖K_{m,h}^{2D}‖₀ ≤ 9 m²`. -/
theorem entryZeroNorm_q1Stiffness2D_le (m : ℕ) (h : ℝ) :
    (q1Stiffness2D m h).entryZeroNorm ≤ 9 * (m * m) := by
  refine entryZeroNorm_le_of_ninePoint fun i j hne ↦ ?_
  rw [q1Stiffness2D_apply] at hne
  by_cases h1 : p1Stiffness1D m h i.1 j.1 * p1Mass1D m h i.2 j.2 ≠ 0
  · rw [p1Stiffness1D_apply, p1Mass1D_apply] at h1
    exact ⟨support_poissonTridiag (right_ne_zero_of_mul (left_ne_zero_of_mul h1)),
      support_massTridiag (right_ne_zero_of_mul (right_ne_zero_of_mul h1))⟩
  · push Not at h1; rw [h1, zero_add, p1Mass1D_apply, p1Stiffness1D_apply] at hne
    exact ⟨support_massTridiag (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
      support_poissonTridiag (right_ne_zero_of_mul (right_ne_zero_of_mul hne))⟩

/-- **5-point stencil sparsity bound for `Matrix.laplacian2D`**: `‖Δ_{m,h}^{2D}‖₀ ≤ 5 m²`. -/
theorem entryZeroNorm_laplacian2D_le (m : ℕ) (h : ℝ) :
    (laplacian2D m h).entryZeroNorm ≤ 5 * (m * m) := by
  classical
  rw [entryZeroNorm_eq_card_filter]
  let sA : Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
    (Finset.univ ×ˢ tridiagFinset m).map ⟨fun q ↦ ((q.1, q.2.1), (q.1, q.2.2)),
      fun _ _ e ↦ by simp only [Prod.mk.injEq] at e; exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.2)⟩
  let sB : Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
    ((Finset.univ.filter fun p : Fin m × Fin m ↦
      p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val) ×ˢ Finset.univ).map
      ⟨fun q ↦ ((q.1.1, q.2), (q.1.2, q.2)),
        fun _ _ e ↦ by simp only [Prod.mk.injEq] at e; exact Prod.ext (Prod.ext e.1.1 e.2.1) e.1.2⟩
  have hsub : (Finset.univ.filter fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦
      laplacian2D m h p.1 p.2 ≠ 0) ⊆ sA ∪ sB := by
    intro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, laplacian2D_apply] at hp
    have hsum := right_ne_zero_of_mul hp
    by_cases h1 : i₁ = j₁
    · subst h1; refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(i₁, (i₂, j₂)), ?_, rfl⟩)
      simp only [Finset.mem_product, Finset.mem_univ, true_and, tridiagFinset, Finset.mem_filter]
      by_cases h2 : i₂ = j₂
      · left; exact congrArg Fin.val h2
      · simp only [Matrix.one_apply_ne h2, mul_zero, Matrix.one_apply_eq, one_mul, zero_add] at hsum
        exact support_poissonTridiag hsum
    · by_cases h2 : i₂ = j₂
      · subst h2
        simp only [Matrix.one_apply_eq, mul_one, Matrix.one_apply_ne h1, zero_mul, add_zero] at hsum
        refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨((i₁, j₁), i₂), ?_, rfl⟩)
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact (support_poissonTridiag hsum).resolve_left fun e ↦ h1 (Fin.ext e)
      · simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2] at hsum
  calc _ ≤ (sA ∪ sB).card := Finset.card_le_card hsub
    _ ≤ sA.card + sB.card := Finset.card_union_le _ _
    _ ≤ m * (3 * m) + (2 * m) * m := by
        simp only [sA, sB, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.add_le_add (Nat.mul_le_mul_left m (card_tridiagFinset_le m))
          (Nat.mul_le_mul_right m (card_offdiagFinset_le m))
    _ = 5 * (m * m) := by ring

end SparsityBounds

/-! ### Concrete `m = 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma not_posDef_of_eq_zero {α : Type*} [Nonempty α]
    {A : Matrix α α ℝ} (hA : A = 0) : ¬ A.PosDef := by
  intro hpd; rw [hA] at hpd
  have hpos := hpd.2 (x := Finsupp.single (Classical.arbitrary α) (1 : ℝ))
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp at hpos

/-- Concrete non-vacuity witness at `m = 2, h = 1 / 3` demonstrating DST-I involutivity,
positive definiteness, uniform mass conditioning `κ₂ ≤ 9`, exact stiffness diagonalization,
and 9-point sparsity bounds simultaneously on the nontrivial grid `Fin 2 × Fin 2`. -/
theorem bilinearQ1_twoByTwo_witness :
    dstMatrix 2 * dstMatrix 2 = 1 ∧
    (q1Mass2D 2 (1 / 3)).PosDef ∧
    (q1Mass2D 2 (1 / 3)).l2CondNumber ≤ 9 ∧
    (q1Stiffness2D 2 (1 / 3)).PosDef ∧
    dstMatrix2D 2 * q1Stiffness2D 2 (1 / 3) * dstMatrix2D 2 =
      diagonal (q1Stiffness2DEigenvalue 2 (1 / 3)) ∧
    (q1Mass2D 2 (1 / 3)).entryZeroNorm ≤ 36 ∧
    (q1Stiffness2D 2 (1 / 3)).entryZeroNorm ≤ 36 := by
  have hh_pos : (0 : ℝ) < 1 / 3 := by norm_num
  exact ⟨dstMatrix_mul_self 2, posDef_q1Mass2D 2 hh_pos,
    l2CondNumber_q1Mass2D_le_nine 2 hh_pos.ne', posDef_q1Stiffness2D 2 hh_pos,
    dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D 2 (1 / 3),
    (entryZeroNorm_q1Mass2D_le 2 (1 / 3)).trans (by norm_num),
    (entryZeroNorm_q1Stiffness2D_le 2 (1 / 3)).trans (by norm_num)⟩

/-- Sharpness witness at `m = 1, h = 0`: `q1Mass2D 1 0 = 0` is not positive definite. -/
theorem q1Mass2D_zero_not_posDef_one : q1Mass2D 1 0 = 0 ∧ ¬ (q1Mass2D 1 0).PosDef := by
  have hzero : q1Mass2D 1 0 = 0 := by ext i j; simp [q1Mass2D_apply, p1Mass1D_apply]
  exact ⟨hzero, not_posDef_of_eq_zero hzero⟩

/-- Sharpness witness on the nontrivial carrier `Fin 2 × Fin 2` at `h = 0`: `q1Mass2D 2 0 = 0`
is not positive definite. -/
theorem q1Mass2D_zero_not_posDef_two : q1Mass2D 2 0 = 0 ∧ ¬ (q1Mass2D 2 0).PosDef := by
  have hzero : q1Mass2D 2 0 = 0 := by ext i j; simp [q1Mass2D_apply, p1Mass1D_apply]
  exact ⟨hzero, not_posDef_of_eq_zero hzero⟩

/-- Sharpness witness on the nontrivial carrier `Fin 2 × Fin 2` at `h = 0`: `q1Stiffness2D 2 0 = 0`
is not positive definite. -/
theorem q1Stiffness2D_zero_not_posDef_two :
    q1Stiffness2D 2 0 = 0 ∧ ¬ (q1Stiffness2D 2 0).PosDef := by
  have hzero : q1Stiffness2D 2 0 = 0 := by
    ext i j; simp [q1Stiffness2D_apply, p1Stiffness1D_apply, p1Mass1D_apply]
  exact ⟨hzero, not_posDef_of_eq_zero hzero⟩

end Witnesses

end Matrix
