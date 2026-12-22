module

public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Quaternionic Matrix Norms, Frobenius Inner Product, and Smallest Singular Value

For rectangular quaternionic matrices $A \in M_{m \times n}(\mathbb{H})$, this module develops the
quaternionic Frobenius inner product
$\langle A, B \rangle_{\mathrm{F}} = \sum_{i,j} \overline{A_{ij}}\,B_{ij} \in \mathbb{H}$,
the collision-free real-valued Frobenius norm $\|A\|_{\mathrm{F}} = \sqrt{\sum_{i,j} \|A_{ij}\|^2}$,
the intrinsic quaternionic Euclidean spectral norm
$\|A\|_2 = \sup_{\|x\|_2 \le 1} \|A x\|_2$,
and, for square matrices $W \in M_{k \times k}(\mathbb{H})$, the smallest singular value
$\sigma_{\min}(W)$ together with its variational characterization and the inverse-norm identity
$\|W^{-1}\|_2 = \sigma_{\min}(W)^{-1}$.

Through the isometric coordinate identification
$\Phi_n : (\mathbb{H}^n, \ell^2) \xrightarrow{\sim} (\mathbb{C}^{n \sqcup n}, \ell^2)$
(`Quaternion.norm_vecToComplex_eq`) and the complex adjoint embedding $\chi_{m,n}$
(`Matrix.quatToComplex`), the quaternionic spectral norm coincides identically with the complex
$\ell^2$ operator norm $\|\chi_{m,n}(A)\|_2$, while the Frobenius norms satisfy
$\|\chi_{m,n}(A)\|_{\mathrm{F}} = \sqrt{2}\,\|A\|_{\mathrm{F}}$.

## Main declarations

* `Quaternion.norm_sq_eq_norm_sq_cFst_add_norm_sq_cSnd`, `Quaternion.norm_vecToComplex_eq`,
  `Quaternion.norm_vecToComplex_symm_eq`: exact $\ell^2$ isometry of `Quaternion.vecToComplex`.
* `Matrix.quatFrobInner`: quaternionic Frobenius inner product with linearity, conjugate symmetry,
  trace representation `Matrix.quatFrobInner_eq_trace_conjTranspose_mul`, and bridge to Mathlib's
  `Matrix.Norms.Frobenius`.
* `Matrix.quatFrobNorm`: collision-free Frobenius norm on `Matrix m n ℍ[ℝ]`, bridged to
  `Matrix.Norms.Frobenius` (`Matrix.quatFrobNorm_eq_frobenius_norm`) and `Matrix.quatToComplex`
  (`Matrix.frobenius_norm_quatToComplex_sq`, `Matrix.frobenius_norm_quatToComplex`), with left/right
  quaternion scaling, permutation invariance, block-sum identities, and vector/diagonal/scalar
  specializations.
* `Matrix.quatSpectralNorm`: intrinsic quaternionic spectral norm with operator-norm bound
  `Matrix.norm_mulVec_le_quatSpectralNorm`, unit-sphere characterization
  `Matrix.quatSpectralNorm_eq_sSup`, least-upper-bound characterization
  `Matrix.quatSpectralNorm_le_iff`, exact bridge
  `Matrix.quatSpectralNorm_eq_l2OpNorm_quatToComplex`, algebra and block-zero identities,
  `Matrix.quatSpectralNorm_le_quatFrobNorm`, and mixed Frobenius–spectral submultiplicativity
  (`Matrix.quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm`,
  `Matrix.quatFrobNorm_mul_le_quatFrobNorm_mul_quatSpectralNorm`, `Matrix.quatFrobNorm_mul_mul_le`,
  `Matrix.quatFrobNorm_mul_mul_le_left`, `Matrix.quatFrobNorm_mul_le`).
* `Matrix.isUnit_quatToComplex_iff`, `Matrix.quatMinSingularValue`,
  `Matrix.quatMinSingularValue_eq_sInf`, `Matrix.quatMinSingularValue_pos_iff_isUnit`,
  `Matrix.quatMinSingularValue_eq_zero_iff_not_isUnit`,
  `Matrix.quatSpectralNorm_inv_eq_inv_quatMinSingularValue_of_mul_eq_one`,
  `Matrix.quatSpectralNorm_inv_eq_inv_quatMinSingularValue`: smallest singular value, variational
  infimum, invertibility characterization, and $\|W^{-1}\|_2 = \sigma_{\min}(W)^{-1}$.
* `Matrix.quatDiagTwoWitness`, `Matrix.quatDiagSingularWitness`: nontrivial `Fin 2 × Fin 2`
  non-real quaternionic witnesses for invertible and singular behavior.

## References

* Salman Ahmadi-Asl, Yang Zhang, *Efficient Low-Rank Approximation of Quaternion Matrices via
  Adaptive Cross Approximation*, arXiv:2610.39901 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Quaternion

/-! ### Euclidean norm isometry of `Quaternion.vecToComplex` -/

/-- The squared norm of a real quaternion equals the sum of the squared norms of its two right
complex components. -/
theorem norm_sq_eq_norm_sq_cFst_add_norm_sq_cSnd (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = ‖cFst q‖ ^ 2 + ‖cSnd q‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, normSq_eq_normSq_cFst_add_normSq_cSnd,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- `Quaternion.vecToComplex` is an exact $\ell^2$ isometry from `WithLp 2 (n → ℍ[ℝ])` to
`EuclideanSpace ℂ (n ⊕ n)`. -/
@[simp, grind =]
theorem norm_vecToComplex_eq {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (vecToComplex n x)‖ = ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [norm_sq_eq_norm_sq_cFst_add_norm_sq_cSnd]

/-- The inverse equivalence `(Quaternion.vecToComplex n).symm` preserves the $\ell^2$ norm. -/
@[simp, grind =]
theorem norm_vecToComplex_symm_eq {n : Type*} [Fintype n] (w : n ⊕ n → ℂ) :
    ‖WithLp.toLp 2 ((vecToComplex n).symm w)‖ = ‖WithLp.toLp 2 w‖ := by
  rw [← norm_vecToComplex_eq, LinearEquiv.apply_symm_apply]

end Quaternion

namespace Matrix

private theorem norm_toLp_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (v ∘ e)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp e (fun b ↦ ‖v b‖ ^ 2)

private theorem norm_toLp_sum_elim_zero {α β : Type*} [Fintype α] [Fintype β] (v : β → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (Sum.elim (0 : α → ℍ[ℝ]) v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp

private theorem norm_toLp_single_quat {α : Type*} [Fintype α] [DecidableEq α]
    (j : α) (q : ℍ[ℝ]) :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℍ[ℝ]) j q)‖ = ‖q‖ := by
  have hsum : ∑ x : α, ‖Pi.single (M := fun _ ↦ ℍ[ℝ]) j q x‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  rw [PiLp.norm_eq_of_L2]
  simpa only [WithLp.ofLp_toLp, hsum] using Real.sqrt_sq (norm_nonneg q)

private theorem mulVec_submatrix_equiv {m n m' n' : Type*} [Fintype n] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℍ[ℝ]) (x : n' → ℍ[ℝ]) :
    A.submatrix e₁ e₂ *ᵥ x = (A *ᵥ (x ∘ e₂.symm)) ∘ e₁ := by
  funext i'
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact ((Equiv.sum_comp e₂ (fun j ↦ A (e₁ i') j * x (e₂.symm j))).symm.trans
    (Finset.sum_congr rfl fun j' _ ↦ by simp)).symm

private theorem smul_mulVec_real {m n : Type*} [Fintype n]
    (r : ℝ) (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    (r • A) *ᵥ x = r • (A *ᵥ x) := by
  funext i; simp [mulVec, dotProduct, Finset.smul_sum]

private theorem mulVec_smul_real {m n : Type*} [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (r : ℝ) (x : n → ℍ[ℝ]) :
    A *ᵥ (r • x) = r • (A *ᵥ x) := by
  funext i; simp [mulVec, dotProduct, Finset.smul_sum]

/-! ### Quaternionic Frobenius inner product -/

section QuatFrobInner

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The quaternionic Frobenius inner product
$\langle A, B \rangle_{\mathrm{F}} = \sum_{i,j} \overline{A_{ij}}\,B_{ij} \in \mathbb{H}$. -/
def quatFrobInner (A B : Matrix m n ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i, ∑ j, star (A i j) * B i j

/-- Defining sum formula for `Matrix.quatFrobInner`. -/
theorem quatFrobInner_def (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner A B = ∑ i, ∑ j, star (A i j) * B i j := (rfl)

@[simp, grind =]
theorem quatFrobInner_zero_left (B : Matrix m n ℍ[ℝ]) : quatFrobInner 0 B = 0 := by
  simp [quatFrobInner_def]

@[simp, grind =]
theorem quatFrobInner_zero_right (A : Matrix m n ℍ[ℝ]) : quatFrobInner A 0 = 0 := by
  simp [quatFrobInner_def]

/-- Left additivity of `Matrix.quatFrobInner`. -/
theorem quatFrobInner_add_left (A₁ A₂ B : Matrix m n ℍ[ℝ]) :
    quatFrobInner (A₁ + A₂) B = quatFrobInner A₁ B + quatFrobInner A₂ B := by
  simp only [quatFrobInner_def, Matrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.quatFrobInner`. -/
theorem quatFrobInner_add_right (A B₁ B₂ : Matrix m n ℍ[ℝ]) :
    quatFrobInner A (B₁ + B₂) = quatFrobInner A B₁ + quatFrobInner A B₂ := by
  simp only [quatFrobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatFrobInner_neg_left (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner (-A) B = -quatFrobInner A B := by simp [quatFrobInner_def]

@[simp, grind =]
theorem quatFrobInner_neg_right (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner A (-B) = -quatFrobInner A B := by simp [quatFrobInner_def]

/-- Left real scalar homogeneity of `Matrix.quatFrobInner`. -/
theorem quatFrobInner_smul_left (r : ℝ) (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner (r • A) B = r • quatFrobInner A B := by
  simp only [quatFrobInner_def, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ext <;> simp

/-- Right real scalar homogeneity of `Matrix.quatFrobInner`. -/
theorem quatFrobInner_smul_right (r : ℝ) (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner A (r • B) = r • quatFrobInner A B := by
  simp only [quatFrobInner_def, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- Conjugate symmetry of `Matrix.quatFrobInner`:
$\overline{\langle A, B \rangle_{\mathrm{F}}} = \langle B, A \rangle_{\mathrm{F}}$. -/
theorem quatFrobInner_conj_symm (A B : Matrix m n ℍ[ℝ]) :
    star (quatFrobInner A B) = quatFrobInner B A := by
  simp [quatFrobInner_def, star_sum, star_mul]

/-- The self Frobenius inner product of a quaternionic matrix equals the sum of its squared entry
norms embedded into $\mathbb{H}$. -/
theorem quatFrobInner_self_eq_sum_normSq (A : Matrix m n ℍ[ℝ]) :
    quatFrobInner A A = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [quatFrobInner_def]
  change ∑ i, ∑ j, star (A i j) * A i j = algebraMap ℝ ℍ[ℝ] (∑ i, ∑ j, ‖A i j‖ ^ 2)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  exact Quaternion.star_mul_self (A i j)

open scoped Matrix.Norms.Frobenius in
/-- The real part of $\langle A, A \rangle_{\mathrm{F}}$ equals the squared Mathlib Frobenius norm
of $A$. -/
theorem re_quatFrobInner_self_eq_frobenius_norm_sq (A : Matrix m n ℍ[ℝ]) :
    (quatFrobInner A A).re = ‖A‖ ^ 2 := by
  rw [quatFrobInner_self_eq_sum_normSq, Quaternion.re_coe, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
/-- The square root of $\mathrm{Re}(\langle A, A \rangle_{\mathrm{F}})$ equals the Mathlib
Frobenius norm of $A$. -/
theorem sqrt_re_quatFrobInner_self_eq_frobenius_norm (A : Matrix m n ℍ[ℝ]) :
    Real.sqrt (quatFrobInner A A).re = ‖A‖ := by
  rw [re_quatFrobInner_self_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

/-- Trace formula for the quaternionic Frobenius inner product:
$\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A^{\mathrm{H}} B)$. -/
theorem quatFrobInner_eq_trace_conjTranspose_mul (A B : Matrix m n ℍ[ℝ]) :
    quatFrobInner A B = (Aᴴ * B).trace := by
  rw [quatFrobInner_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

end QuatFrobInner

/-! ### Quaternionic Frobenius norm -/

section QuatFrobNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Collision-free Frobenius norm $\|A\|_{\mathrm{F}} = \sqrt{\sum_{i,j} \|A_{ij}\|^2}$ of a
quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$. -/
noncomputable def quatFrobNorm (A : Matrix m n ℍ[ℝ]) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

/-- Defining formula for `Matrix.quatFrobNorm`. -/
theorem quatFrobNorm_def (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := (rfl)

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.quatFrobNorm` coincides with Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem quatFrobNorm_eq_frobenius_norm (A : Matrix m n ℍ[ℝ]) : quatFrobNorm A = ‖A‖ := by
  rw [quatFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- `Matrix.quatFrobNorm` is nonnegative. -/
theorem quatFrobNorm_nonneg (A : Matrix m n ℍ[ℝ]) : 0 ≤ quatFrobNorm A := Real.sqrt_nonneg _

/-- The squared quaternionic Frobenius norm equals the sum of squared entry norms. -/
theorem quatFrobNorm_sq (A : Matrix m n ℍ[ℝ]) : quatFrobNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared quaternionic Frobenius norm equals the sum of squared $\ell^2$ column norms. -/
theorem quatFrobNorm_sq_eq_sum_col (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm A ^ 2 = ∑ j, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  rw [quatFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

/-- The squared quaternionic Frobenius norm equals the sum of squared $\ell^2$ row norms. -/
theorem quatFrobNorm_sq_eq_sum_row (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm A ^ 2 = ∑ i, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  rw [quatFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

@[simp, grind =]
theorem quatFrobNorm_zero : quatFrobNorm (0 : Matrix m n ℍ[ℝ]) = 0 := by simp [quatFrobNorm_def]

@[simp, grind =]
theorem quatFrobNorm_eq_zero_iff (A : Matrix m n ℍ[ℝ]) : quatFrobNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in rw [quatFrobNorm_eq_frobenius_norm, norm_eq_zero]

theorem quatFrobNorm_pos_iff (A : Matrix m n ℍ[ℝ]) : 0 < quatFrobNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (quatFrobNorm_nonneg A), ne_comm, not_iff_not,
    quatFrobNorm_eq_zero_iff]

/-- Triangle inequality for `Matrix.quatFrobNorm`. -/
theorem quatFrobNorm_add_le (A B : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (A + B) ≤ quatFrobNorm A + quatFrobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [quatFrobNorm_eq_frobenius_norm] using norm_add_le A B

@[simp, grind =]
theorem quatFrobNorm_neg (A : Matrix m n ℍ[ℝ]) : quatFrobNorm (-A) = quatFrobNorm A := by
  simp [quatFrobNorm_def]

/-- Subtractive triangle inequality for `Matrix.quatFrobNorm`. -/
theorem quatFrobNorm_sub_le (A B : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (A - B) ≤ quatFrobNorm A + quatFrobNorm B := by
  simpa [sub_eq_add_neg] using quatFrobNorm_add_le A (-B)

@[simp, grind =]
theorem quatFrobNorm_smul (r : ℝ) (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (r • A) = |r| * quatFrobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [quatFrobNorm_eq_frobenius_norm, quatFrobNorm_eq_frobenius_norm, norm_smul, Real.norm_eq_abs]

/-- Left quaternion scalar homogeneity of `Matrix.quatFrobNorm`:
$\|q A\|_{\mathrm{F}} = \|q\|\,\|A\|_{\mathrm{F}}$ for all $q \in \mathbb{H}$. -/
@[simp, grind =]
theorem quatFrobNorm_mul_scalar_left (q : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (q • A) = ‖q‖ * quatFrobNorm A := by
  refine (sq_eq_sq₀ (quatFrobNorm_nonneg _)
    (mul_nonneg (norm_nonneg q) (quatFrobNorm_nonneg A))).mp ?_
  rw [quatFrobNorm_sq, mul_pow, quatFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]

/-- Right quaternion scalar homogeneity of `Matrix.quatFrobNorm`:
$\|A q\|_{\mathrm{F}} = \|A\|_{\mathrm{F}}\,\|q\|$ for all $q \in \mathbb{H}$. -/
@[simp]
theorem quatFrobNorm_mul_scalar_right (A : Matrix m n ℍ[ℝ]) (q : ℍ[ℝ]) :
    quatFrobNorm (A.map (· * q)) = quatFrobNorm A * ‖q‖ := by
  refine (sq_eq_sq₀ (quatFrobNorm_nonneg _)
    (mul_nonneg (quatFrobNorm_nonneg A) (norm_nonneg q))).mp ?_
  rw [quatFrobNorm_sq, mul_pow, quatFrobNorm_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]

@[simp, grind =]
theorem quatFrobNorm_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm Aᴴ = quatFrobNorm A := by
  rw [quatFrobNorm_def, quatFrobNorm_def, Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

@[simp, grind =]
theorem quatFrobNorm_transpose (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm Aᵀ = quatFrobNorm A := by
  rw [quatFrobNorm_def, quatFrobNorm_def, Finset.sum_comm]; rfl

/-- Every entry of a quaternionic matrix is bounded in norm by its Frobenius norm. -/
theorem norm_apply_le_quatFrobNorm (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    ‖A i j‖ ≤ quatFrobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [quatFrobNorm_eq_frobenius_norm] using Matrix.norm_apply_le_frobenius_norm A i j

/-- Permuting rows and columns along equivalences preserves `Matrix.quatFrobNorm`. -/
@[simp, grind =]
theorem quatFrobNorm_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (A.submatrix e₁ e₂) = quatFrobNorm A := by
  rw [quatFrobNorm_def, quatFrobNorm_def]
  congr 1
  exact (Finset.sum_congr rfl fun i' _ ↦ Equiv.sum_comp e₂ (fun j ↦ ‖A (e₁ i') j‖ ^ 2)).trans
    (Equiv.sum_comp e₁ (fun i ↦ ∑ j : n, ‖A i j‖ ^ 2))

/-- Reindexing rows and columns preserves `Matrix.quatFrobNorm`. -/
@[grind =]
theorem quatFrobNorm_reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm (Matrix.reindex e₁ e₂ A) = quatFrobNorm A :=
  quatFrobNorm_submatrix_equiv e₁.symm e₂.symm A

/-- Block Pythagorean identity for `Matrix.quatFrobNorm`: the squared Frobenius norm of a
$2 \times 2$ block matrix equals the sum of the squared Frobenius norms of its four blocks. -/
theorem quatFrobNorm_fromBlocks_sq {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℍ[ℝ]) (B : Matrix m₁ n₂ ℍ[ℝ])
    (C : Matrix m₂ n₁ ℍ[ℝ]) (D : Matrix m₂ n₂ ℍ[ℝ]) :
    quatFrobNorm (Matrix.fromBlocks A B C D) ^ 2 =
      quatFrobNorm A ^ 2 + quatFrobNorm B ^ 2 + quatFrobNorm C ^ 2 + quatFrobNorm D ^ 2 := by
  rw [quatFrobNorm_sq, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib, quatFrobNorm_sq]
  ring

/-- Padding a quaternionic matrix with zero blocks on the top and left preserves
`Matrix.quatFrobNorm`. -/
@[simp, grind =]
theorem quatFrobNorm_fromBlocks_zero_left_top {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (D : Matrix m₂ n₂ ℍ[ℝ]) :
    quatFrobNorm (Matrix.fromBlocks (0 : Matrix m₁ n₁ ℍ[ℝ]) 0 0 D) = quatFrobNorm D := by
  refine (sq_eq_sq₀ (quatFrobNorm_nonneg _) (quatFrobNorm_nonneg _)).mp ?_
  simp [quatFrobNorm_fromBlocks_sq]

/-- Block triangle bound: the Frobenius norm of a $2 \times 2$ block matrix is at most the sum of
the Frobenius norms of its four blocks. -/
theorem quatFrobNorm_fromBlocks_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℍ[ℝ]) (B : Matrix m₁ n₂ ℍ[ℝ])
    (C : Matrix m₂ n₁ ℍ[ℝ]) (D : Matrix m₂ n₂ ℍ[ℝ]) :
    quatFrobNorm (Matrix.fromBlocks A B C D) ≤
      quatFrobNorm A + quatFrobNorm B + quatFrobNorm C + quatFrobNorm D := by
  have hA := quatFrobNorm_nonneg A; have hB := quatFrobNorm_nonneg B
  have hC := quatFrobNorm_nonneg C; have hD := quatFrobNorm_nonneg D
  refine (sq_le_sq₀ (quatFrobNorm_nonneg _) (by linarith)).mp ?_
  rw [quatFrobNorm_fromBlocks_sq]; nlinarith

@[simp, grind =]
theorem quatFrobNorm_replicateCol {ι : Type*} [Fintype ι] [Unique ι] (v : m → ℍ[ℝ]) :
    quatFrobNorm (Matrix.replicateCol ι v) = ‖WithLp.toLp 2 v‖ := by
  rw [quatFrobNorm_def, PiLp.norm_eq_of_L2]; simp

@[simp, grind =]
theorem quatFrobNorm_replicateRow {ι : Type*} [Fintype ι] [Unique ι] (v : n → ℍ[ℝ]) :
    quatFrobNorm (Matrix.replicateRow ι v) = ‖WithLp.toLp 2 v‖ := by
  rw [quatFrobNorm_def, PiLp.norm_eq_of_L2, Fintype.sum_unique]; simp

/-- For a $1 \times 1$ quaternionic matrix on `[Unique m] [Unique n]`, the Frobenius norm equals
the norm of its unique entry. -/
theorem quatFrobNorm_unique [Unique m] [Unique n] (A : Matrix m n ℍ[ℝ]) :
    quatFrobNorm A = ‖A default default‖ := by
  rw [quatFrobNorm_def, Fintype.sum_unique, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]

@[simp, grind =]
theorem quatFrobNorm_fin_one (A : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) : quatFrobNorm A = ‖A 0 0‖ :=
  quatFrobNorm_unique A

@[simp, grind =]
theorem quatFrobNorm_diagonal [DecidableEq n] (d : n → ℍ[ℝ]) :
    quatFrobNorm (Matrix.diagonal d) = ‖WithLp.toLp 2 d‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [quatFrobNorm_eq_frobenius_norm, Matrix.frobenius_norm_diagonal]

open scoped Matrix.Norms.Frobenius in
/-- Exact squared Frobenius-norm bridge to `Matrix.quatToComplex`:
$\|\chi_{m,n}(Q)\|_{\mathrm{F}}^2 = 2\,\|Q\|_{\mathrm{F}}^2$. -/
theorem frobenius_norm_quatToComplex_sq (Q : Matrix m n ℍ[ℝ]) :
    ‖Q.quatToComplex‖ ^ 2 = 2 * Q.quatFrobNorm ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    quatFrobNorm_sq, Fintype.sum_sum_type]
  simp only [Real.rpow_two, Fintype.sum_sum_type, quatToComplex_inl_inl, quatToComplex_inl_inr,
    quatToComplex_inr_inl, quatToComplex_inr_inr, norm_neg, norm_star]
  have hrow : ∀ i : m,
      ∑ j : n, ‖Quaternion.cFst (Q i j)‖ ^ 2 + ∑ j : n, ‖Quaternion.cSnd (Q i j)‖ ^ 2 =
      ∑ j : n, ‖Q i j‖ ^ 2 := fun i ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Quaternion.norm_sq_eq_norm_sq_cFst_add_norm_sq_cSnd (Q i j)).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i,
    Finset.sum_congr rfl fun i _ ↦ (add_comm _ _).trans (hrow i), two_mul]

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius-norm bridge to `Matrix.quatToComplex`:
$\|\chi_{m,n}(Q)\|_{\mathrm{F}} = \sqrt{2}\,\|Q\|_{\mathrm{F}}$. -/
theorem frobenius_norm_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    ‖Q.quatToComplex‖ = Real.sqrt 2 * Q.quatFrobNorm := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (quatFrobNorm_nonneg Q))).mp ?_
  rw [frobenius_norm_quatToComplex_sq, mul_pow, Real.sq_sqrt (by norm_num)]

end QuatFrobNorm

/-! ### Quaternionic spectral norm and mixed Frobenius–spectral submultiplicativity -/

section QuatSpectralNorm

variable {m n p : Type*} [Fintype m] [Fintype n]

/-- Intrinsic quaternionic spectral norm
$\|A\|_2 = \sup \{\|A x\|_2 \mid x \in \mathbb{H}^n,\; \|x\|_2 \le 1\}$
of a rectangular quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$. -/
noncomputable def quatSpectralNorm (A : Matrix m n ℍ[ℝ]) : ℝ :=
  sSup {r : ℝ | ∃ x : n → ℍ[ℝ], ‖WithLp.toLp 2 x‖ ≤ 1 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖}

/-- Defining supremum formula for `Matrix.quatSpectralNorm`. -/
theorem quatSpectralNorm_def (A : Matrix m n ℍ[ℝ]) :
    quatSpectralNorm A =
      sSup {r : ℝ | ∃ x : n → ℍ[ℝ], ‖WithLp.toLp 2 x‖ ≤ 1 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖} := (rfl)

private theorem norm_mulVec_le_quatFrobNorm_mul (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.quatFrobNorm * ‖WithLp.toLp 2 x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (quatFrobNorm_nonneg A) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, quatFrobNorm_sq, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))

private theorem quatSpectralNorm_set_bddAbove (A : Matrix m n ℍ[ℝ]) :
    BddAbove {r : ℝ | ∃ x : n → ℍ[ℝ], ‖WithLp.toLp 2 x‖ ≤ 1 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖} := by
  refine ⟨A.quatFrobNorm, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact (norm_mulVec_le_quatFrobNorm_mul A x).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (quatFrobNorm_nonneg A))

/-- `Matrix.quatSpectralNorm` is nonnegative. -/
theorem quatSpectralNorm_nonneg (A : Matrix m n ℍ[ℝ]) : 0 ≤ A.quatSpectralNorm :=
  le_csSup (quatSpectralNorm_set_bddAbove A) ⟨0, by simp, by simp⟩

/-- Quaternionic Euclidean operator-norm inequality:
$\|A x\|_2 \le \|A\|_2 \|x\|_2$ for every $x \in \mathbb{H}^n$. -/
theorem norm_mulVec_le_quatSpectralNorm (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.quatSpectralNorm * ‖WithLp.toLp 2 x‖ := by
  by_cases hx : WithLp.toLp 2 x = 0
  · have hx0 : x = 0 := funext fun j ↦ congr_fun (congrArg WithLp.ofLp hx) j
    simp [hx0]
  · have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hx
    set c : ℝ := ‖WithLp.toLp 2 x‖⁻¹
    have hu : ‖WithLp.toLp 2 (c • x)‖ ≤ 1 := by
      change ‖c • WithLp.toLp 2 x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem : ‖WithLp.toLp 2 (A *ᵥ (c • x))‖ ≤ A.quatSpectralNorm :=
      le_csSup (quatSpectralNorm_set_bddAbove A) ⟨c • x, hu, rfl⟩
    rw [mulVec_smul_real] at hmem
    change ‖c • WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.quatSpectralNorm at hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hmem
    have hle := mul_le_mul_of_nonneg_left hmem hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hle

/-- Least-upper-bound characterization of `Matrix.quatSpectralNorm`: for $C \ge 0$,
$\|A\|_2 \le C$ if and only if $\|A x\|_2 \le C \|x\|_2$ for all $x \in \mathbb{H}^n$. -/
theorem quatSpectralNorm_le_iff (A : Matrix m n ℍ[ℝ]) {C : ℝ} (hC : 0 ≤ C) :
    A.quatSpectralNorm ≤ C ↔
      ∀ x : n → ℍ[ℝ], ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ C * ‖WithLp.toLp 2 x‖ := by
  refine ⟨fun h x ↦ (norm_mulVec_le_quatSpectralNorm A x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h ↦ ?_⟩
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  exact (h x).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hC)

/-- Unit-sphere supremum characterization of `Matrix.quatSpectralNorm`: on a nonempty column index
type `n`, $\|A\|_2 = \sup \{\|A x\|_2 \mid x \in \mathbb{H}^n,\; \|x\|_2 = 1\}$. -/
theorem quatSpectralNorm_eq_sSup [Nonempty n] (A : Matrix m n ℍ[ℝ]) :
    A.quatSpectralNorm =
      sSup {r : ℝ | ∃ x : n → ℍ[ℝ], ‖WithLp.toLp 2 x‖ = 1 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖} := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let S : Set ℝ := {r | ∃ x : n → ℍ[ℝ], ‖WithLp.toLp 2 x‖ = 1 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖}
  have hne : S.Nonempty := by
    refine ⟨‖WithLp.toLp 2 (A *ᵥ Pi.single (M := fun _ ↦ ℍ[ℝ]) j₀ 1)‖,
      Pi.single (M := fun _ ↦ ℍ[ℝ]) j₀ 1, ?_, rfl⟩
    simp
  have hbdd : BddAbove S := by
    refine ⟨A.quatSpectralNorm, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    simpa [hx] using norm_mulVec_le_quatSpectralNorm A x
  have hnonneg : 0 ≤ sSup S := by
    obtain ⟨r, ⟨x, _, rfl⟩⟩ := hne
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨x, ‹_›, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne fun r ⟨x, hx, hr⟩ ↦ by
    simpa [hr, hx] using norm_mulVec_le_quatSpectralNorm A x)
  rw [quatSpectralNorm_le_iff A hnonneg]
  intro x
  by_cases hx : WithLp.toLp 2 x = 0
  · have hx0 : x = 0 := funext fun j ↦ congr_fun (congrArg WithLp.ofLp hx) j
    simp [hx0]
  · have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hx
    set c : ℝ := ‖WithLp.toLp 2 x‖⁻¹
    have hu : ‖WithLp.toLp 2 (c • x)‖ = 1 := by
      change ‖c • WithLp.toLp 2 x‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem : ‖WithLp.toLp 2 (A *ᵥ (c • x))‖ ≤ sSup S := le_csSup hbdd ⟨c • x, hu, rfl⟩
    rw [mulVec_smul_real] at hmem
    change ‖c • WithLp.toLp 2 (A *ᵥ x)‖ ≤ sSup S at hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hmem
    have hle := mul_le_mul_of_nonneg_left hmem hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hle

open scoped Matrix.Norms.L2Operator in
/-- Exact bridge between `Matrix.quatSpectralNorm` and the complex $\ell^2$ operator norm of
`Matrix.quatToComplex`: $\|A\|_2 = \|\chi_{m,n}(A)\|_2$. -/
theorem quatSpectralNorm_eq_l2OpNorm_quatToComplex [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    A.quatSpectralNorm = ‖A.quatToComplex‖ := by
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff A (norm_nonneg _)]
    intro x
    have h := Matrix.l2_opNorm_mulVec A.quatToComplex (WithLp.toLp 2 (Quaternion.vecToComplex n x))
    rwa [← Quaternion.norm_vecToComplex_eq (A *ᵥ x), vecToComplex_mulVec,
      ← Quaternion.norm_vecToComplex_eq x]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (quatSpectralNorm_nonneg A) fun z ↦ ?_
    let x : n → ℍ[ℝ] := (Quaternion.vecToComplex n).symm z.ofLp
    have hx : WithLp.toLp 2 (Quaternion.vecToComplex n x) = z := by ext s; simp [x]
    have hmap :
        ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m ⊕ m) (n := n ⊕ n)).trans
          LinearMap.toContinuousLinearMap A.quatToComplex) z =
        WithLp.toLp 2 (Quaternion.vecToComplex m (A *ᵥ x)) := by
      rw [vecToComplex_mulVec]
      change WithLp.toLp 2 (A.quatToComplex *ᵥ z.ofLp) = _
      congr 1; rw [← hx]
    rw [hmap, Quaternion.norm_vecToComplex_eq, ← hx, Quaternion.norm_vecToComplex_eq]
    exact norm_mulVec_le_quatSpectralNorm A x

/-- The quaternionic spectral norm equals the largest singular value of
`A.quatToComplex.toEuclideanLin`. -/
theorem quatSpectralNorm_eq_singularValues_zero [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    A.quatSpectralNorm = A.quatToComplex.toEuclideanLin.singularValues 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [quatSpectralNorm_eq_l2OpNorm_quatToComplex, Matrix.l2_opNorm_def]
  exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.quatToComplex.toEuclideanLin

/-- Spectral-to-Frobenius bound: $\|A\|_2 \le \|A\|_{\mathrm{F}}$. -/
theorem quatSpectralNorm_le_quatFrobNorm (A : Matrix m n ℍ[ℝ]) :
    A.quatSpectralNorm ≤ A.quatFrobNorm :=
  (quatSpectralNorm_le_iff A (quatFrobNorm_nonneg A)).mpr (norm_mulVec_le_quatFrobNorm_mul A)

@[simp, grind =]
theorem quatSpectralNorm_zero : (0 : Matrix m n ℍ[ℝ]).quatSpectralNorm = 0 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [quatSpectralNorm_eq_l2OpNorm_quatToComplex, quatToComplex_zero, norm_zero]

@[simp, grind =]
theorem quatSpectralNorm_eq_zero_iff (A : Matrix m n ℍ[ℝ]) :
    A.quatSpectralNorm = 0 ↔ A = 0 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [quatSpectralNorm_eq_l2OpNorm_quatToComplex, norm_eq_zero, quatToComplex_eq_zero]

theorem quatSpectralNorm_pos_iff (A : Matrix m n ℍ[ℝ]) :
    0 < A.quatSpectralNorm ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (quatSpectralNorm_nonneg A), ne_comm, not_iff_not,
    quatSpectralNorm_eq_zero_iff]

@[simp, grind =]
theorem quatSpectralNorm_one [DecidableEq n] [Nonempty n] :
    (1 : Matrix n n ℍ[ℝ]).quatSpectralNorm = 1 := by
  refine le_antisymm ((quatSpectralNorm_le_iff _ zero_le_one).mpr fun x ↦ by simp) ?_
  obtain ⟨j⟩ := ‹Nonempty n›
  let e : n → ℍ[ℝ] := Pi.single (M := fun _ ↦ ℍ[ℝ]) j 1
  have h := norm_mulVec_le_quatSpectralNorm (1 : Matrix n n ℍ[ℝ]) e
  rw [Matrix.one_mulVec, norm_toLp_single_quat] at h
  simpa using h

/-- Triangle inequality for `Matrix.quatSpectralNorm`. -/
theorem quatSpectralNorm_add_le (A B : Matrix m n ℍ[ℝ]) :
    (A + B).quatSpectralNorm ≤ A.quatSpectralNorm + B.quatSpectralNorm := by
  classical
  open scoped Matrix.Norms.L2Operator in
  simpa only [quatSpectralNorm_eq_l2OpNorm_quatToComplex, quatToComplex_add] using
    norm_add_le A.quatToComplex B.quatToComplex

@[simp, grind =]
theorem quatSpectralNorm_neg (A : Matrix m n ℍ[ℝ]) :
    (-A).quatSpectralNorm = A.quatSpectralNorm := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [quatSpectralNorm_eq_l2OpNorm_quatToComplex, quatSpectralNorm_eq_l2OpNorm_quatToComplex,
    quatToComplex_neg, norm_neg]

/-- Subtractive triangle inequality for `Matrix.quatSpectralNorm`. -/
theorem quatSpectralNorm_sub_le (A B : Matrix m n ℍ[ℝ]) :
    (A - B).quatSpectralNorm ≤ A.quatSpectralNorm + B.quatSpectralNorm := by
  simpa [sub_eq_add_neg] using quatSpectralNorm_add_le A (-B)

@[simp, grind =]
theorem quatSpectralNorm_smul (r : ℝ) (A : Matrix m n ℍ[ℝ]) :
    (r • A).quatSpectralNorm = |r| * A.quatSpectralNorm := by
  by_cases hr : r = 0
  · simp [hr]
  · refine le_antisymm ?_ ?_
    · rw [quatSpectralNorm_le_iff _ (mul_nonneg (abs_nonneg r) (quatSpectralNorm_nonneg A))]
      intro x
      rw [smul_mulVec_real]
      change ‖r • WithLp.toLp 2 (A *ᵥ x)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mulVec_le_quatSpectralNorm A x) (abs_nonneg r)
    · have hpos : 0 < |r| := abs_pos.mpr hr
      rw [← le_div_iff₀' hpos, quatSpectralNorm_le_iff A
        (div_nonneg (quatSpectralNorm_nonneg _) hpos.le)]
      intro x
      have h := norm_mulVec_le_quatSpectralNorm (r • A) x
      rw [smul_mulVec_real] at h
      change ‖r • WithLp.toLp 2 (A *ᵥ x)‖ ≤ _ at h
      rw [norm_smul, Real.norm_eq_abs] at h
      rwa [div_mul_eq_mul_div, le_div_iff₀' hpos]

@[simp, grind =]
theorem quatSpectralNorm_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    Aᴴ.quatSpectralNorm = A.quatSpectralNorm := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [quatSpectralNorm_eq_l2OpNorm_quatToComplex, quatSpectralNorm_eq_l2OpNorm_quatToComplex,
    quatToComplex_conjTranspose, Matrix.l2_opNorm_conjTranspose]

/-- Spectral submultiplicativity: $\|A B\|_2 \le \|A\|_2 \|B\|_2$. -/
theorem quatSpectralNorm_mul_le [Fintype p] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B).quatSpectralNorm ≤ A.quatSpectralNorm * B.quatSpectralNorm := by
  classical
  open scoped Matrix.Norms.L2Operator in
  simpa only [quatSpectralNorm_eq_l2OpNorm_quatToComplex, quatToComplex_mul] using
    Matrix.l2_opNorm_mul A.quatToComplex B.quatToComplex

/-- Every entry of a quaternionic matrix is bounded in norm by its spectral norm. -/
theorem norm_apply_le_quatSpectralNorm (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    ‖A i j‖ ≤ A.quatSpectralNorm := by
  classical
  let e : n → ℍ[ℝ] := Pi.single (M := fun _ ↦ ℍ[ℝ]) j 1
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ e)‖ := by
    have hi : (A *ᵥ e) i = A i j := by simp [e, Matrix.mulVec_single]
    simpa [hi] using PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ e)) i
  exact h1.trans (by simpa [e, norm_toLp_single_quat] using norm_mulVec_le_quatSpectralNorm A e)

/-- Permuting rows and columns along equivalences preserves `Matrix.quatSpectralNorm`. -/
@[simp, grind =]
theorem quatSpectralNorm_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℍ[ℝ]) :
    (A.submatrix e₁ e₂).quatSpectralNorm = A.quatSpectralNorm := by
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff _ (quatSpectralNorm_nonneg A)]
    intro x
    rw [mulVec_submatrix_equiv, norm_toLp_comp_equiv e₁, ← norm_toLp_comp_equiv e₂.symm x]
    exact norm_mulVec_le_quatSpectralNorm A (x ∘ e₂.symm)
  · rw [quatSpectralNorm_le_iff _ (quatSpectralNorm_nonneg _)]
    intro y
    have h := norm_mulVec_le_quatSpectralNorm (A.submatrix e₁ e₂) (y ∘ e₂)
    rw [mulVec_submatrix_equiv, norm_toLp_comp_equiv e₁, norm_toLp_comp_equiv e₂] at h
    have hy : (y ∘ e₂) ∘ e₂.symm = y := funext fun j ↦ by simp
    rwa [hy] at h

/-- Reindexing rows and columns preserves `Matrix.quatSpectralNorm`. -/
@[grind =]
theorem quatSpectralNorm_reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℍ[ℝ]) :
    (Matrix.reindex e₁ e₂ A).quatSpectralNorm = A.quatSpectralNorm :=
  quatSpectralNorm_submatrix_equiv e₁.symm e₂.symm A

/-- Padding a quaternionic matrix with zero blocks on the top and left preserves
`Matrix.quatSpectralNorm`. -/
@[simp, grind =]
theorem quatSpectralNorm_fromBlocks_zero_left_top {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (D : Matrix m₂ n₂ ℍ[ℝ]) :
    (Matrix.fromBlocks (0 : Matrix m₁ n₁ ℍ[ℝ]) 0 0 D).quatSpectralNorm = D.quatSpectralNorm := by
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff _ (quatSpectralNorm_nonneg D)]
    intro x
    have hmv : Matrix.fromBlocks (0 : Matrix m₁ n₁ ℍ[ℝ]) 0 0 D *ᵥ x =
        Sum.elim (0 : m₁ → ℍ[ℝ]) (D *ᵥ (x ∘ Sum.inr)) := by
      funext s; rcases s with i | i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
    have hrhs : ‖WithLp.toLp 2 (x ∘ Sum.inr)‖ ≤ ‖WithLp.toLp 2 x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hmv, norm_toLp_sum_elim_zero]
    exact (norm_mulVec_le_quatSpectralNorm D (x ∘ Sum.inr)).trans
      (mul_le_mul_of_nonneg_left hrhs (quatSpectralNorm_nonneg D))
  · rw [quatSpectralNorm_le_iff _ (quatSpectralNorm_nonneg _)]
    intro y
    let x : n₁ ⊕ n₂ → ℍ[ℝ] := Sum.elim (0 : n₁ → ℍ[ℝ]) y
    have hmv : Matrix.fromBlocks (0 : Matrix m₁ n₁ ℍ[ℝ]) 0 0 D *ᵥ x =
        Sum.elim (0 : m₁ → ℍ[ℝ]) (D *ᵥ y) := by
      funext s; rcases s with i | i <;> simp [x, mulVec, dotProduct, Fintype.sum_sum_type]
    have h := norm_mulVec_le_quatSpectralNorm (Matrix.fromBlocks (0 : Matrix m₁ n₁ ℍ[ℝ]) 0 0 D) x
    rwa [hmv, norm_toLp_sum_elim_zero, norm_toLp_sum_elim_zero] at h

/-- The spectral norm of a diagonal quaternionic matrix equals the supremum norm `‖d‖` of its
diagonal entries. -/
@[simp, grind =]
theorem quatSpectralNorm_diagonal [DecidableEq n] (d : n → ℍ[ℝ]) :
    (Matrix.diagonal d).quatSpectralNorm = ‖d‖ := by
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff _ (norm_nonneg d)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg d) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d i) 2) (sq_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg (quatSpectralNorm_nonneg _)).mpr fun i ↦ ?_
    simpa [Matrix.diagonal_apply_eq] using norm_apply_le_quatSpectralNorm (Matrix.diagonal d) i i

@[simp, grind =]
theorem quatSpectralNorm_replicateCol {ι : Type*} [Fintype ι] [Unique ι] (v : m → ℍ[ℝ]) :
    (Matrix.replicateCol ι v).quatSpectralNorm = ‖WithLp.toLp 2 v‖ := by
  have hmv : ∀ (x : ι → ℍ[ℝ]),
      ‖WithLp.toLp 2 (Matrix.replicateCol ι v *ᵥ x)‖ = ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct, mul_pow]
  refine le_antisymm ((quatSpectralNorm_le_iff _ (norm_nonneg _)).mpr fun x ↦ (hmv x).le) ?_
  have h := norm_mulVec_le_quatSpectralNorm (Matrix.replicateCol ι v) (fun _ ↦ 1)
  have h1 : ‖WithLp.toLp 2 (fun _ : ι ↦ (1 : ℍ[ℝ]))‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique]; simp
  simpa [hmv, h1] using h

@[simp, grind =]
theorem quatSpectralNorm_replicateRow {ι : Type*} [Fintype ι] [Unique ι] (v : n → ℍ[ℝ]) :
    (Matrix.replicateRow ι v).quatSpectralNorm = ‖WithLp.toLp 2 v‖ := by
  have hconj : (Matrix.replicateRow ι v)ᴴ = Matrix.replicateCol ι (star v) :=
    Matrix.ext fun i j ↦ by simp [Matrix.conjTranspose_apply]
  rw [← quatSpectralNorm_conjTranspose, hconj, quatSpectralNorm_replicateCol]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp

/-- Left spectral–Frobenius submultiplicativity:
$\|A B\|_{\mathrm{F}} \le \|A\|_2\,\|B\|_{\mathrm{F}}$. -/
theorem quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm [Fintype p]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B).quatFrobNorm ≤ A.quatSpectralNorm * B.quatFrobNorm := by
  refine (sq_le_sq₀ (quatFrobNorm_nonneg _)
      (mul_nonneg (quatSpectralNorm_nonneg A) (quatFrobNorm_nonneg B))).mp ?_
  rw [quatFrobNorm_sq_eq_sum_col, mul_pow, quatFrobNorm_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (fun i ↦ (A * B) i j) = A *ᵥ (fun k ↦ B k j) := rfl
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le_quatSpectralNorm A fun k ↦ B k j) 2

/-- Right spectral–Frobenius submultiplicativity:
$\|A B\|_{\mathrm{F}} \le \|A\|_{\mathrm{F}}\,\|B\|_2$. -/
theorem quatFrobNorm_mul_le_quatFrobNorm_mul_quatSpectralNorm [Fintype p]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B).quatFrobNorm ≤ A.quatFrobNorm * B.quatSpectralNorm := by
  rw [← quatFrobNorm_conjTranspose (A * B), Matrix.conjTranspose_mul, mul_comm]
  simpa only [quatSpectralNorm_conjTranspose, quatFrobNorm_conjTranspose] using
    quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm Bᴴ Aᴴ

/-- Triple mixed Frobenius–spectral submultiplicativity (Frobenius factor on the left):
$\|X Y Z\|_{\mathrm{F}} \le \|X\|_{\mathrm{F}}\,\|Y\|_2\,\|Z\|_2$. -/
theorem quatFrobNorm_mul_mul_le {q : Type*} [Fintype p] [Fintype q]
    (X : Matrix m n ℍ[ℝ]) (Y : Matrix n p ℍ[ℝ]) (Z : Matrix p q ℍ[ℝ]) :
    (X * Y * Z).quatFrobNorm ≤ X.quatFrobNorm * Y.quatSpectralNorm * Z.quatSpectralNorm :=
  (quatFrobNorm_mul_le_quatFrobNorm_mul_quatSpectralNorm (X * Y) Z).trans
    (mul_le_mul_of_nonneg_right
      (quatFrobNorm_mul_le_quatFrobNorm_mul_quatSpectralNorm X Y) (quatSpectralNorm_nonneg Z))

/-- Triple mixed Frobenius–spectral submultiplicativity (Frobenius factor on the right):
$\|X Y Z\|_{\mathrm{F}} \le \|X\|_2\,\|Y\|_2\,\|Z\|_{\mathrm{F}}$. -/
theorem quatFrobNorm_mul_mul_le_left {q : Type*} [Fintype p] [Fintype q]
    (X : Matrix m n ℍ[ℝ]) (Y : Matrix n p ℍ[ℝ]) (Z : Matrix p q ℍ[ℝ]) :
    (X * Y * Z).quatFrobNorm ≤ X.quatSpectralNorm * Y.quatSpectralNorm * Z.quatFrobNorm := by
  rw [Matrix.mul_assoc, mul_assoc]
  exact (quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm X (Y * Z)).trans
    (mul_le_mul_of_nonneg_left
      (quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm Y Z) (quatSpectralNorm_nonneg X))

/-- Frobenius submultiplicativity:
$\|A B\|_{\mathrm{F}} \le \|A\|_{\mathrm{F}}\,\|B\|_{\mathrm{F}}$. -/
theorem quatFrobNorm_mul_le [Fintype p] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B).quatFrobNorm ≤ A.quatFrobNorm * B.quatFrobNorm :=
  (quatFrobNorm_mul_le_quatSpectralNorm_mul_quatFrobNorm A B).trans
    (mul_le_mul_of_nonneg_right (quatSpectralNorm_le_quatFrobNorm A) (quatFrobNorm_nonneg B))

end QuatSpectralNorm

/-! ### Smallest singular value and inverse spectral norm -/

section QuatMinSingularValue

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- A square quaternionic matrix $W \in M_{k \times k}(\mathbb{H})$ is invertible in
`Matrix k k ℍ[ℝ]` if and only if its complex adjoint matrix $\chi_k(W)$ is invertible in
`Matrix (k ⊕ k) (k ⊕ k) ℂ`. -/
theorem isUnit_quatToComplex_iff {W : Matrix k k ℍ[ℝ]} :
    IsUnit W.quatToComplex ↔ IsUnit W := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h
    let N : Matrix (k ⊕ k) (k ⊕ k) ℂ := ↑u⁻¹
    have hWN : W.quatToComplex * N = 1 := by simpa [N, hu] using u.mul_inv
    have hNW : N * W.quatToComplex = 1 := by simpa [N, hu] using u.inv_mul
    have hmap : W.quatToComplex.map star * N.map star = 1 := by
      have hmul : W.quatToComplex.map star * N.map star = (W.quatToComplex * N).map star := by
        ext r s; simp [Matrix.mul_apply]
      rw [hmul, hWN]
      ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have hrange : N ∈ Set.range (quatToComplex (m := k) (n := k)) := by
      rw [mem_range_quatToComplex_iff]
      calc
        N * Matrix.J k ℂ = N * Matrix.J k ℂ * (W.quatToComplex.map star * N.map star) := by
          rw [hmap, Matrix.mul_one]
        _ = N * (Matrix.J k ℂ * W.quatToComplex.map star) * N.map star := by
          simp only [Matrix.mul_assoc]
        _ = N * (W.quatToComplex * Matrix.J k ℂ) * N.map star := by rw [← quatToComplex_mul_J W]
        _ = (N * W.quatToComplex) * Matrix.J k ℂ * N.map star := by simp only [Matrix.mul_assoc]
        _ = Matrix.J k ℂ * N.map star := by rw [hNW, Matrix.one_mul]
    obtain ⟨V, hV⟩ := hrange
    refine ⟨⟨W, V, ?_, ?_⟩, rfl⟩
    · exact quatToComplex_injective (by rw [quatToComplex_mul, hV, hWN, quatToComplex_one])
    · exact quatToComplex_injective (by rw [quatToComplex_mul, hV, hNW, quatToComplex_one])
  · obtain ⟨u, rfl⟩ := h
    exact ⟨Units.map (quatToComplexStarAlgHom k).toMonoidHom u, by simp⟩

/-- The smallest singular value $\sigma_{\min}(W)$ of a square quaternionic matrix
$W \in M_{k \times k}(\mathbb{H})$, defined as the $(2|k| - 1)$-st singular value of the complex
adjoint operator $\chi_k(W)$. -/
noncomputable def quatMinSingularValue (W : Matrix k k ℍ[ℝ]) : ℝ :=
  W.quatToComplex.toEuclideanLin.singularValues (2 * Fintype.card k - 1)

/-- Defining formula for `Matrix.quatMinSingularValue`. -/
theorem quatMinSingularValue_def (W : Matrix k k ℍ[ℝ]) :
    W.quatMinSingularValue =
      W.quatToComplex.toEuclideanLin.singularValues (2 * Fintype.card k - 1) := (rfl)

/-- `Matrix.quatMinSingularValue` is nonnegative. -/
theorem quatMinSingularValue_nonneg (W : Matrix k k ℍ[ℝ]) : 0 ≤ W.quatMinSingularValue :=
  W.quatToComplex.toEuclideanLin.singularValues_nonneg _

@[simp, grind =]
theorem quatMinSingularValue_zero : (0 : Matrix k k ℍ[ℝ]).quatMinSingularValue = 0 := by
  simp [quatMinSingularValue_def]

/-- Lower stretching bound for `Matrix.quatMinSingularValue`:
$\sigma_{\min}(W)\,\|x\|_2 \le \|W x\|_2$ for every $x \in \mathbb{H}^k$. -/
theorem quatMinSingularValue_mul_norm_le_norm_mulVec (W : Matrix k k ℍ[ℝ]) (x : k → ℍ[ℝ]) :
    W.quatMinSingularValue * ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (W *ᵥ x)‖ := by
  by_cases hk : Nonempty k
  · let T := W.quatToComplex.toEuclideanLin
    let z : EuclideanSpace ℂ (k ⊕ k) := WithLp.toLp 2 (Quaternion.vecToComplex k x)
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (k ⊕ k)) = 2 * Fintype.card k := by
      rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
    have hcard : 0 < Fintype.card k := Fintype.card_pos_iff.mpr hk
    have hmem : z ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ 2 * Fintype.card k - 1} :=
      (OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦
        (hi (show (i : ℕ) ≤ 2 * Fintype.card k - 1 by
          have hiLt : (i : ℕ) < 2 * Fintype.card k := hfin ▸ i.isLt; omega)).elim
    have h := T.singularValues_mul_norm_le_norm_apply hmem
    have hTz : T z = WithLp.toLp 2 (Quaternion.vecToComplex k (W *ᵥ x)) := by
      rw [vecToComplex_mulVec]; rfl
    rwa [hTz, Quaternion.norm_vecToComplex_eq, Quaternion.norm_vecToComplex_eq] at h
  · have : IsEmpty k := not_nonempty_iff.mp hk
    have hx : WithLp.toLp 2 x = 0 := Subsingleton.elim _ _
    have hWx : WithLp.toLp 2 (W *ᵥ x) = 0 := Subsingleton.elim _ _
    simp [hx, hWx]

/-- Attainment of `Matrix.quatMinSingularValue`: on a nonempty index type `k`, there exists a unit
vector $x \in \mathbb{H}^k$ with $\|W x\|_2 = \sigma_{\min}(W)$. -/
theorem exists_norm_mulVec_eq_quatMinSingularValue [Nonempty k] (W : Matrix k k ℍ[ℝ]) :
    ∃ x : k → ℍ[ℝ], ‖WithLp.toLp 2 x‖ = 1 ∧ ‖WithLp.toLp 2 (W *ᵥ x)‖ = W.quatMinSingularValue := by
  let T := W.quatToComplex.toEuclideanLin
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (k ⊕ k)) = 2 * Fintype.card k := by
    rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  have hlt : 2 * Fintype.card k - 1 < Module.finrank ℂ (EuclideanSpace ℂ (k ⊕ k)) := by
    have hpos : 0 < Fintype.card k := Fintype.card_pos; omega
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (k ⊕ k))) := ⟨2 * Fintype.card k - 1, hlt⟩
  let z : EuclideanSpace ℂ (k ⊕ k) := T.rightSingularBasis idx
  refine ⟨(Quaternion.vecToComplex k).symm z.ofLp, ?_, ?_⟩
  · rw [Quaternion.norm_vecToComplex_symm_eq]; exact T.rightSingularBasis.norm_eq_one idx
  · rw [← Quaternion.norm_vecToComplex_eq, vecToComplex_mulVec, LinearEquiv.apply_symm_apply]
    exact T.norm_apply_rightSingularBasis idx

/-- Variational infimum characterization of `Matrix.quatMinSingularValue`:
$\sigma_{\min}(W) = \inf \{\|W x\|_2 \mid x \in \mathbb{H}^k,\; \|x\|_2 = 1\}$. -/
theorem quatMinSingularValue_eq_sInf [Nonempty k] (W : Matrix k k ℍ[ℝ]) :
    W.quatMinSingularValue =
      sInf {r : ℝ | ∃ x : k → ℍ[ℝ], ‖WithLp.toLp 2 x‖ = 1 ∧ r = ‖WithLp.toLp 2 (W *ᵥ x)‖} := by
  obtain ⟨x₀, hx₀, hWx₀⟩ := exists_norm_mulVec_eq_quatMinSingularValue W
  have hlow : ∀ r ∈ {r : ℝ | ∃ x : k → ℍ[ℝ], ‖WithLp.toLp 2 x‖ = 1 ∧
      r = ‖WithLp.toLp 2 (W *ᵥ x)‖}, W.quatMinSingularValue ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    simpa [hx] using quatMinSingularValue_mul_norm_le_norm_mulVec W x
  exact le_antisymm (le_csInf ⟨W.quatMinSingularValue, x₀, hx₀, hWx₀.symm⟩ hlow)
    (csInf_le ⟨W.quatMinSingularValue, hlow⟩ ⟨x₀, hx₀, hWx₀.symm⟩)

/-- Greatest-lower-bound characterization of `Matrix.quatMinSingularValue`: on a nonempty index
type `k`, $c \le \sigma_{\min}(W)$ if and only if $c\,\|x\|_2 \le \|W x\|_2$ for all
$x \in \mathbb{H}^k$. -/
theorem le_quatMinSingularValue_iff [Nonempty k] (W : Matrix k k ℍ[ℝ]) (c : ℝ) :
    c ≤ W.quatMinSingularValue ↔
      ∀ x : k → ℍ[ℝ], c * ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (W *ᵥ x)‖ := by
  refine ⟨fun h x ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      (quatMinSingularValue_mul_norm_le_norm_mulVec W x), fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀, hWx₀⟩ := exists_norm_mulVec_eq_quatMinSingularValue W
  simpa [hx₀, hWx₀] using h x₀

/-- The smallest singular value never exceeds the spectral norm. -/
theorem quatMinSingularValue_le_quatSpectralNorm (W : Matrix k k ℍ[ℝ]) :
    W.quatMinSingularValue ≤ W.quatSpectralNorm := by
  rw [quatMinSingularValue_def, quatSpectralNorm_eq_singularValues_zero]
  exact W.quatToComplex.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

@[simp, grind =]
theorem quatMinSingularValue_one [Nonempty k] :
    (1 : Matrix k k ℍ[ℝ]).quatMinSingularValue = 1 :=
  le_antisymm
    (by simpa [quatSpectralNorm_one] using
      quatMinSingularValue_le_quatSpectralNorm (1 : Matrix k k ℍ[ℝ]))
    ((le_quatMinSingularValue_iff _ _).mpr fun x ↦ by simp)

@[simp, grind =]
theorem quatMinSingularValue_conjTranspose (W : Matrix k k ℍ[ℝ]) :
    Wᴴ.quatMinSingularValue = W.quatMinSingularValue := by
  rw [quatMinSingularValue_def, quatMinSingularValue_def, quatToComplex_conjTranspose,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

@[simp, grind =]
theorem quatMinSingularValue_smul (r : ℝ) (W : Matrix k k ℍ[ℝ]) :
    (r • W).quatMinSingularValue = |r| * W.quatMinSingularValue := by
  by_cases hk : Nonempty k
  · have hnorm : ∀ x : k → ℍ[ℝ],
        ‖WithLp.toLp 2 ((r • W) *ᵥ x)‖ = |r| * ‖WithLp.toLp 2 (W *ᵥ x)‖ := fun x ↦ by
      rw [smul_mulVec_real]
      change ‖r • WithLp.toLp 2 (W *ᵥ x)‖ = _
      rw [norm_smul, Real.norm_eq_abs]
    refine le_antisymm ?_ ((le_quatMinSingularValue_iff _ _).mpr fun x ↦ ?_)
    · obtain ⟨x₀, hx₀, hWx₀⟩ := exists_norm_mulVec_eq_quatMinSingularValue W
      simpa [hx₀, hnorm, hWx₀] using quatMinSingularValue_mul_norm_le_norm_mulVec (r • W) x₀
    · rw [hnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (quatMinSingularValue_mul_norm_le_norm_mulVec W x)
        (abs_nonneg r)
  · have : IsEmpty k := not_nonempty_iff.mp hk
    have hW : W = 0 := Subsingleton.elim _ _
    simp [hW]

/-- Permuting rows and columns along equivalences preserves `Matrix.quatMinSingularValue`. -/
@[simp, grind =]
theorem quatMinSingularValue_submatrix_equiv {k' : Type*} [Fintype k'] [DecidableEq k']
    (e₁ e₂ : k' ≃ k) (W : Matrix k k ℍ[ℝ]) :
    (W.submatrix e₁ e₂).quatMinSingularValue = W.quatMinSingularValue := by
  by_cases hk : Nonempty k
  · have : Nonempty k' := ⟨e₁.symm (Classical.arbitrary k)⟩
    refine le_antisymm ((le_quatMinSingularValue_iff _ _).mpr fun y ↦ ?_)
      ((le_quatMinSingularValue_iff _ _).mpr fun x ↦ ?_)
    · have h := quatMinSingularValue_mul_norm_le_norm_mulVec (W.submatrix e₁ e₂) (y ∘ e₂)
      rw [mulVec_submatrix_equiv, norm_toLp_comp_equiv e₁, norm_toLp_comp_equiv e₂] at h
      have hy : (y ∘ e₂) ∘ e₂.symm = y := funext fun j ↦ by simp
      rwa [hy] at h
    · rw [mulVec_submatrix_equiv, norm_toLp_comp_equiv e₁, ← norm_toLp_comp_equiv e₂.symm x]
      exact quatMinSingularValue_mul_norm_le_norm_mulVec W (x ∘ e₂.symm)
  · have : IsEmpty k := not_nonempty_iff.mp hk
    have : IsEmpty k' := e₁.isEmpty
    have hW : W = 0 := Subsingleton.elim _ _
    simp [hW]

/-- The smallest singular value of a diagonal quaternionic matrix on a nonempty index type equals
the minimum of the norms of its diagonal entries. -/
theorem quatMinSingularValue_diagonal [Nonempty k] (d : k → ℍ[ℝ]) :
    (Matrix.diagonal d).quatMinSingularValue =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖d i‖) := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖d i‖)
  have hm_nonneg : 0 ≤ m := (Finset.le_inf'_iff _ _).mpr fun i _ ↦ norm_nonneg (d i)
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
    ((le_quatMinSingularValue_iff _ _).mpr fun x ↦ ?_)
  · let e : k → ℍ[ℝ] := Pi.single (M := fun _ ↦ ℍ[ℝ]) i 1
    have h := quatMinSingularValue_mul_norm_le_norm_mulVec (Matrix.diagonal d) e
    have hmul : Matrix.diagonal d *ᵥ e = Pi.single (M := fun _ ↦ ℍ[ℝ]) i (d i) := by
      funext j; by_cases hij : j = i <;> simp [e, hij]
    simpa [e, hmul, norm_toLp_single_quat] using h
  · refine (sq_le_sq₀ (mul_nonneg hm_nonneg (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [mulVec_diagonal, norm_mul, mul_pow]
    have hi : m ≤ ‖d i‖ := Finset.inf'_le (fun j ↦ ‖d j‖) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_nonneg hi 2) (sq_nonneg _)

/-- On a nonempty index type `k`, $\sigma_{\min}(W) > 0$ if and only if $W$ is invertible in
`Matrix k k ℍ[ℝ]`. -/
theorem quatMinSingularValue_pos_iff_isUnit [Nonempty k] (W : Matrix k k ℍ[ℝ]) :
    0 < W.quatMinSingularValue ↔ IsUnit W := by
  rw [← isUnit_quatToComplex_iff]
  let T := W.quatToComplex.toEuclideanLin
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (k ⊕ k)) = 2 * Fintype.card k := by
    rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  have hcard : 0 < Fintype.card k := Fintype.card_pos
  have h1 : 0 < W.quatMinSingularValue ↔ Function.Injective T := by
    rw [quatMinSingularValue_def,
      LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, hfin]
    exact ⟨fun h i hi ↦ h.trans_le (T.singularValues_antitone (by omega)), fun h ↦ h _ (by omega)⟩
  have h2 : Function.Injective T ↔ IsUnit W.quatToComplex := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · let e := LinearEquiv.ofBijective T ⟨h, LinearMap.injective_iff_surjective.mp h⟩
      let M : Matrix (k ⊕ k) (k ⊕ k) ℂ := Matrix.toEuclideanLin.symm e.symm.toLinearMap
      have hM : Matrix.toEuclideanLin M = e.symm.toLinearMap :=
        Matrix.toEuclideanLin.apply_symm_apply _
      refine ⟨⟨W.quatToComplex, M, ?_, ?_⟩, rfl⟩
      · apply Matrix.toEuclideanLin.injective
        ext x i
        change ((W.quatToComplex * M) *ᵥ x.ofLp) i = ((1 : Matrix _ _ ℂ) *ᵥ x.ofLp) i
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        have hMx : M *ᵥ x.ofLp = (e.symm x).ofLp := congrArg WithLp.ofLp (LinearMap.congr_fun hM x)
        rw [hMx]
        exact congr_fun (congrArg WithLp.ofLp (e.apply_symm_apply x)) i
      · apply Matrix.toEuclideanLin.injective
        ext x i
        change ((M * W.quatToComplex) *ᵥ x.ofLp) i = ((1 : Matrix _ _ ℂ) *ᵥ x.ofLp) i
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        have hMTx : M *ᵥ (T x).ofLp = (e.symm (T x)).ofLp :=
          congrArg WithLp.ofLp (LinearMap.congr_fun hM (T x))
        change (M *ᵥ (T x).ofLp) i = x.ofLp i
        rw [hMTx]
        exact congr_fun (congrArg WithLp.ofLp (e.symm_apply_apply x)) i
    · obtain ⟨u, hu⟩ := h
      intro x y hxy
      have hcomp : ∀ v : EuclideanSpace ℂ (k ⊕ k),
          Matrix.toEuclideanLin (↑u⁻¹ : Matrix (k ⊕ k) (k ⊕ k) ℂ) (T v) = v := fun v ↦ by
        ext s
        change ((↑u⁻¹ : Matrix _ _ ℂ) *ᵥ (W.quatToComplex *ᵥ v.ofLp)) s = v.ofLp s
        rw [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      rw [← hcomp x, ← hcomp y, hxy]
  exact h1.trans h2

/-- On a nonempty index type `k`, $\sigma_{\min}(W) = 0$ if and only if $W$ is not invertible in
`Matrix k k ℍ[ℝ]`. -/
theorem quatMinSingularValue_eq_zero_iff_not_isUnit [Nonempty k] (W : Matrix k k ℍ[ℝ]) :
    W.quatMinSingularValue = 0 ↔ ¬ IsUnit W := by
  rw [← quatMinSingularValue_pos_iff_isUnit, not_lt,
    le_iff_eq_or_lt, or_iff_left (not_lt.mpr (quatMinSingularValue_nonneg W)), eq_comm]

/-- Inverse spectral norm identity (explicit two-sided inverse form): if $W W^{-1} = 1$ and
$W^{-1} W = 1$ on a nonempty index type `k`, then $\|W^{-1}\|_2 = \sigma_{\min}(W)^{-1}$. -/
theorem quatSpectralNorm_inv_eq_inv_quatMinSingularValue_of_mul_eq_one [Nonempty k]
    {W WInv : Matrix k k ℍ[ℝ]} (hR : W * WInv = 1) (hL : WInv * W = 1) :
    WInv.quatSpectralNorm = W.quatMinSingularValue⁻¹ := by
  have hpos : 0 < W.quatMinSingularValue :=
    (quatMinSingularValue_pos_iff_isUnit W).mpr ⟨⟨W, WInv, hR, hL⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff _ (inv_nonneg.mpr hpos.le)]
    intro y
    have h := quatMinSingularValue_mul_norm_le_norm_mulVec W (WInv *ᵥ y)
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] at h
    exact (le_inv_mul_iff₀ hpos).mpr h
  · obtain ⟨x₀, hx₀, hWx₀⟩ := exists_norm_mulVec_eq_quatMinSingularValue W
    have h := norm_mulVec_le_quatSpectralNorm WInv (W *ᵥ x₀)
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, hx₀, hWx₀] at h
    exact (inv_le_iff_one_le_mul₀ hpos).mpr h

/-- Inverse spectral norm identity (`IsUnit` form): for any invertible square quaternionic matrix
$W \in M_{k \times k}(\mathbb{H})$ on a nonempty index type `k`,
$\|W^{-1}\|_2 = \sigma_{\min}(W)^{-1}$. -/
theorem quatSpectralNorm_inv_eq_inv_quatMinSingularValue [Nonempty k]
    {W : Matrix k k ℍ[ℝ]} (hW : IsUnit W) :
    (↑hW.unit⁻¹ : Matrix k k ℍ[ℝ]).quatSpectralNorm = W.quatMinSingularValue⁻¹ :=
  quatSpectralNorm_inv_eq_inv_quatMinSingularValue_of_mul_eq_one (by simp) (by simp)

end QuatMinSingularValue

/-! ### Nontrivial `Fin 2 × Fin 2` witnesses -/

section Witnesses

/-- Nontrivial invertible non-real quaternionic diagonal matrix
$\mathrm{diag}(2\mathbf{i}, 3\mathbf{j}) \in M_{2 \times 2}(\mathbb{H})$. -/
def quatDiagTwoWitness : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then ⟨0, 2, 0, 0⟩ else ⟨0, 0, 3, 0⟩

/-- Defining formula for `Matrix.quatDiagTwoWitness`. -/
theorem quatDiagTwoWitness_def :
    quatDiagTwoWitness =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ⟨0, 2, 0, 0⟩ else ⟨0, 0, 3, 0⟩) := (rfl)

private theorem norm_two_i : ‖(⟨0, 2, 0, 0⟩ : ℍ[ℝ])‖ = 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num

private theorem norm_three_j : ‖(⟨0, 0, 3, 0⟩ : ℍ[ℝ])‖ = 3 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num

/-- The Frobenius norm of `Matrix.quatDiagTwoWitness` is $\sqrt{13}$. -/
theorem quatFrobNorm_quatDiagTwoWitness : quatDiagTwoWitness.quatFrobNorm = Real.sqrt 13 := by
  rw [quatDiagTwoWitness_def, quatFrobNorm_diagonal, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [norm_two_i, norm_three_j]; norm_num

/-- The spectral norm of `Matrix.quatDiagTwoWitness` is $3$. -/
theorem quatSpectralNorm_quatDiagTwoWitness : quatDiagTwoWitness.quatSpectralNorm = 3 := by
  rw [quatDiagTwoWitness_def, quatSpectralNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · simp [norm_two_i]; norm_num
    · simp [norm_three_j]
  · have h := norm_le_pi_norm
      (fun i : Fin 2 ↦ if i = 0 then (⟨0, 2, 0, 0⟩ : ℍ[ℝ]) else ⟨0, 0, 3, 0⟩) 1
    simpa [norm_three_j] using h

/-- The smallest singular value of `Matrix.quatDiagTwoWitness` is $2$. -/
theorem quatMinSingularValue_quatDiagTwoWitness :
    quatDiagTwoWitness.quatMinSingularValue = 2 := by
  rw [quatDiagTwoWitness_def, quatMinSingularValue_diagonal]
  refine le_antisymm (by simp [norm_two_i]) ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
  fin_cases i
  · simp [norm_two_i]
  · simp [norm_three_j]; norm_num

/-- `Matrix.quatDiagTwoWitness` is invertible in `Matrix (Fin 2) (Fin 2) ℍ[ℝ]`. -/
theorem isUnit_quatDiagTwoWitness : IsUnit quatDiagTwoWitness := by
  rw [← quatMinSingularValue_pos_iff_isUnit, quatMinSingularValue_quatDiagTwoWitness]; norm_num

/-- The inverse of `Matrix.quatDiagTwoWitness` has spectral norm $1/2$. -/
theorem quatSpectralNorm_inv_quatDiagTwoWitness :
    (↑isUnit_quatDiagTwoWitness.unit⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]).quatSpectralNorm =
      (2 : ℝ)⁻¹ := by
  rw [quatSpectralNorm_inv_eq_inv_quatMinSingularValue isUnit_quatDiagTwoWitness,
    quatMinSingularValue_quatDiagTwoWitness]

/-- Nontrivial nonzero singular quaternionic matrix
$\mathrm{diag}(2\mathbf{i}, 0) \in M_{2 \times 2}(\mathbb{H})$. -/
def quatDiagSingularWitness : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then ⟨0, 2, 0, 0⟩ else 0

/-- Defining formula for `Matrix.quatDiagSingularWitness`. -/
theorem quatDiagSingularWitness_def :
    quatDiagSingularWitness =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ⟨0, 2, 0, 0⟩ else 0) := (rfl)

/-- `Matrix.quatDiagSingularWitness` has smallest singular value $0$ and is not invertible, while
its spectral norm is $2$. -/
theorem quatMinSingularValue_quatDiagSingularWitness :
    quatDiagSingularWitness.quatMinSingularValue = 0 ∧
      ¬ IsUnit quatDiagSingularWitness ∧
      quatDiagSingularWitness.quatSpectralNorm = 2 := by
  have hmin : quatDiagSingularWitness.quatMinSingularValue = 0 := by
    rw [quatDiagSingularWitness_def, quatMinSingularValue_diagonal]
    exact le_antisymm (by simp) ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ norm_nonneg _)
  have hspec : quatDiagSingularWitness.quatSpectralNorm = 2 := by
    rw [quatDiagSingularWitness_def, quatSpectralNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [norm_two_i]
      · simp
    · have h := norm_le_pi_norm
        (fun i : Fin 2 ↦ if i = 0 then (⟨0, 2, 0, 0⟩ : ℍ[ℝ]) else 0) 0
      simpa [norm_two_i] using h
  exact ⟨hmin, (quatMinSingularValue_eq_zero_iff_not_isUnit _).mp hmin, hspec⟩

end Witnesses

end Matrix

end
