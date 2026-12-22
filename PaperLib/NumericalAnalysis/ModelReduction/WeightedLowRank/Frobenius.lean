module

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Weighted Frobenius Inner Product, Norm, and Reaction-Diffusion Dissipativity

Finite-dimensional real weighted Frobenius geometry on `Matrix m n ℝ` with symmetric
positive-(semi)definite row and column weights `Mx : Matrix m m ℝ` and `My : Matrix n n ℝ`:
bilinear pairing, squared norm and norm, trace and symmetry representations, Gram-factor
positivity, positive definiteness and polarization, non-degeneracy, reduction under
`Matrix.IsQOrthonormal` factors, and the reaction-diffusion bilinear dissipation identity.

## Main declarations

- `Matrix.weightedFrobeniusInner`, `Matrix.weightedFrobeniusNormSq`, `Matrix.weightedFrobeniusNorm`:
  weighted Frobenius pairing, squared norm, and norm on `Matrix m n ℝ`.
- `Matrix.weightedFrobeniusInner_eq_trace`, `Matrix.weightedFrobeniusInner_eq_trace_symm`,
  `Matrix.weightedFrobeniusInner_comm`: trace representations and symmetry.
- `Matrix.weightedFrobeniusInner_self_nonneg`, `Matrix.weightedFrobeniusInner_self_pos`,
  `Matrix.weightedFrobeniusInner_polarization`, `Matrix.forall_weightedFrobeniusInner_eq_zero_iff`:
  positive (semi)definiteness, polarization, and non-degeneracy.
- `Matrix.weightedFrobeniusInner_mul_transpose_of_isQOrthonormal`,
  `Matrix.weightedFrobeniusInner_reaction_diffusion`,
  `Matrix.weightedFrobeniusInner_reaction_diffusion_nonpos`: reduction under `Q`-orthonormal
  factors and reaction-diffusion dissipation.

## References

* Joy Saha, Jun Yang, Peimeng Yin, *Low-cost non-iterative Sylvester solvers for dynamical
  low-rank approximation of reaction-diffusion equations*, arXiv:2610.18419 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### 1. Weighted Frobenius Inner Product and Norm -/

section WeightedFrobeniusDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The weighted Frobenius bilinear pairing
$\langle Z, W \rangle_{M_x, M_y} = \sum_{i, j} (M_x Z M_y)_{i, j} W_{i, j}$ on `Matrix m n ℝ`. -/
def weightedFrobeniusInner (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z W : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (Mx * Z * My) i j * W i j

/-- Unfolded definition of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_def (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W = ∑ i : m, ∑ j : n, (Mx * Z * My) i j * W i j := rfl

/-- The squared weighted Frobenius norm $\|Z\|_{M_x, M_y}^2 = \langle Z, Z \rangle_{M_x, M_y}$. -/
def weightedFrobeniusNormSq (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z : Matrix m n ℝ) : ℝ :=
  weightedFrobeniusInner Mx My Z Z

/-- Unfolded definition of `Matrix.weightedFrobeniusNormSq`. -/
theorem weightedFrobeniusNormSq_def (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z : Matrix m n ℝ) :
    weightedFrobeniusNormSq Mx My Z = weightedFrobeniusInner Mx My Z Z := rfl

/-- The weighted Frobenius norm $\|Z\|_{M_x, M_y} = \sqrt{\langle Z, Z \rangle_{M_x, M_y}}$. -/
noncomputable def weightedFrobeniusNorm (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z : Matrix m n ℝ) : ℝ :=
  Real.sqrt (weightedFrobeniusNormSq Mx My Z)

/-- Unfolded definition of `Matrix.weightedFrobeniusNorm`. -/
theorem weightedFrobeniusNorm_def (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z : Matrix m n ℝ) :
    weightedFrobeniusNorm Mx My Z = Real.sqrt (weightedFrobeniusNormSq Mx My Z) := rfl

@[simp, grind =] theorem weightedFrobeniusInner_zero_left (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (W : Matrix m n ℝ) : weightedFrobeniusInner Mx My 0 W = 0 := by
  simp [weightedFrobeniusInner_def]

@[simp, grind =] theorem weightedFrobeniusInner_zero_right (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z : Matrix m n ℝ) : weightedFrobeniusInner Mx My Z 0 = 0 := by
  simp [weightedFrobeniusInner_def]

/-- Left additivity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_add_left (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z₁ Z₂ W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My (Z₁ + Z₂) W =
      weightedFrobeniusInner Mx My Z₁ W + weightedFrobeniusInner Mx My Z₂ W := by
  simp only [weightedFrobeniusInner_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Right additivity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_add_right (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z W₁ W₂ : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z (W₁ + W₂) =
      weightedFrobeniusInner Mx My Z W₁ + weightedFrobeniusInner Mx My Z W₂ := by
  simp only [weightedFrobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_smul_left (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (c : ℝ)
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My (c • Z) W = c * weightedFrobeniusInner Mx My Z W := by
  simp only [weightedFrobeniusInner_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_smul_right (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (c : ℝ)
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z (c • W) = c * weightedFrobeniusInner Mx My Z W := by
  simp only [weightedFrobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
    Finset.mul_sum]

@[simp, grind =] theorem weightedFrobeniusInner_neg_left (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My (-Z) W = -weightedFrobeniusInner Mx My Z W := by
  simpa using weightedFrobeniusInner_smul_left Mx My (-1) Z W

@[simp, grind =] theorem weightedFrobeniusInner_neg_right (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z (-W) = -weightedFrobeniusInner Mx My Z W := by
  simpa using weightedFrobeniusInner_smul_right Mx My (-1) Z W

/-- Left subtraction linearity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_sub_left (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z₁ Z₂ W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My (Z₁ - Z₂) W =
      weightedFrobeniusInner Mx My Z₁ W - weightedFrobeniusInner Mx My Z₂ W := by
  rw [sub_eq_add_neg, weightedFrobeniusInner_add_left, weightedFrobeniusInner_neg_left,
    ← sub_eq_add_neg]

/-- Right subtraction linearity of `Matrix.weightedFrobeniusInner`. -/
theorem weightedFrobeniusInner_sub_right (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z W₁ W₂ : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z (W₁ - W₂) =
      weightedFrobeniusInner Mx My Z W₁ - weightedFrobeniusInner Mx My Z W₂ := by
  rw [sub_eq_add_neg, weightedFrobeniusInner_add_right, weightedFrobeniusInner_neg_right,
    ← sub_eq_add_neg]

/-- Trace representation
$\langle Z, W \rangle_{M_x, M_y} = \mathrm{tr}((M_x Z M_y)^{\mathsf{T}} W)$. -/
theorem weightedFrobeniusInner_eq_trace (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W = ((Mx * Z * My)ᵀ * W).trace := by
  rw [weightedFrobeniusInner_def, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]

/-- Symmetric trace representation
$\langle Z, W \rangle_{M_x, M_y} = \mathrm{tr}(Z^{\mathsf{T}} M_x W M_y)$ when `Mx.IsSymm` and
`My.IsSymm`. -/
theorem weightedFrobeniusInner_eq_trace_symm {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.IsSymm) (hMy : My.IsSymm) (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W = (Zᵀ * Mx * W * My).trace := by
  rw [weightedFrobeniusInner_eq_trace, transpose_mul, transpose_mul, hMy.eq, hMx.eq]
  calc (My * (Zᵀ * Mx) * W).trace
      = (My * (Zᵀ * Mx * W)).trace := by simp only [Matrix.mul_assoc]
    _ = (Zᵀ * Mx * W * My).trace := trace_mul_comm _ _

/-- Symmetry of `Matrix.weightedFrobeniusInner` when `Mx` and `My` are symmetric. -/
theorem weightedFrobeniusInner_comm {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.IsSymm) (hMy : My.IsSymm) (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W = weightedFrobeniusInner Mx My W Z := by
  rw [weightedFrobeniusInner_eq_trace_symm hMx hMy, weightedFrobeniusInner_eq_trace_symm hMx hMy,
    ← trace_transpose (Zᵀ * Mx * W * My)]
  simp only [transpose_mul, transpose_transpose, hMx.eq, hMy.eq, Matrix.mul_assoc]
  rw [trace_mul_comm My (Wᵀ * (Mx * Z))]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- Specialization to identity weights: `weightedFrobeniusInner 1 1 Z W = ⟪Z, W⟫_ℝ`. -/
@[simp, grind =] theorem weightedFrobeniusInner_one_one [DecidableEq m] [DecidableEq n]
    (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner (1 : Matrix m m ℝ) (1 : Matrix n n ℝ) Z W = ⟪Z, W⟫_ℝ := by
  rw [weightedFrobeniusInner_def, frobenius_real_inner_eq_sum_mul, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =] theorem weightedFrobeniusNormSq_zero (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) :
    weightedFrobeniusNormSq Mx My 0 = 0 := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_zero_left]

@[simp, grind =] theorem weightedFrobeniusNormSq_neg (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z : Matrix m n ℝ) : weightedFrobeniusNormSq Mx My (-Z) = weightedFrobeniusNormSq Mx My Z := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_neg_left,
    weightedFrobeniusInner_neg_right, neg_neg, weightedFrobeniusNormSq_def]

@[simp, grind =] theorem weightedFrobeniusNormSq_smul (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (c : ℝ) (Z : Matrix m n ℝ) :
    weightedFrobeniusNormSq Mx My (c • Z) = c ^ 2 * weightedFrobeniusNormSq Mx My Z := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_smul_left,
    weightedFrobeniusInner_smul_right, weightedFrobeniusNormSq_def]; ring

/-- Nonnegativity of `Matrix.weightedFrobeniusNorm`. -/
theorem weightedFrobeniusNorm_nonneg (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) (Z : Matrix m n ℝ) :
    0 ≤ weightedFrobeniusNorm Mx My Z := Real.sqrt_nonneg _

@[simp, grind =] theorem weightedFrobeniusNorm_zero (Mx : Matrix m m ℝ) (My : Matrix n n ℝ) :
    weightedFrobeniusNorm Mx My 0 = 0 := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_zero, Real.sqrt_zero]

@[simp, grind =] theorem weightedFrobeniusNorm_neg (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (Z : Matrix m n ℝ) : weightedFrobeniusNorm Mx My (-Z) = weightedFrobeniusNorm Mx My Z := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_neg, weightedFrobeniusNorm_def]

@[simp, grind =] theorem weightedFrobeniusNorm_smul (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (c : ℝ) (Z : Matrix m n ℝ) :
    weightedFrobeniusNorm Mx My (c • Z) = |c| * weightedFrobeniusNorm Mx My Z := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, weightedFrobeniusNorm_def]

private lemma isSymm_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  change Mᵀ = M
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1

/-- Gram-factor representation: if `Axᵀ * Ax = Mx` and `Ayᵀ * Ay = My`, then
`weightedFrobeniusInner Mx My Z W = ∑ i, ∑ j, (Ax * Z * Ayᵀ) i j * (Ax * W * Ayᵀ) i j`. -/
theorem weightedFrobeniusInner_eq_sum_of_transpose_mul_self {mx ny : Type*} [Fintype mx]
    [Fintype ny] {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} {Ax : Matrix mx m ℝ} {Ay : Matrix ny n ℝ}
    (hMx : Axᵀ * Ax = Mx) (hMy : Ayᵀ * Ay = My) (Z W : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My Z W =
      ∑ i : mx, ∑ j : ny, (Ax * Z * Ayᵀ) i j * (Ax * W * Ayᵀ) i j := by
  have hMxS : Mx.IsSymm := by rw [← hMx, IsSymm, transpose_mul, transpose_transpose]
  have hMyS : My.IsSymm := by rw [← hMy, IsSymm, transpose_mul, transpose_transpose]
  rw [weightedFrobeniusInner_eq_trace_symm hMxS hMyS, ← hMx, ← hMy]
  have htr : ((Ax * Z * Ayᵀ)ᵀ * (Ax * W * Ayᵀ)).trace =
      (Zᵀ * (Axᵀ * Ax) * W * (Ayᵀ * Ay)).trace := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc (Ay * (Zᵀ * Axᵀ) * (Ax * W * Ayᵀ)).trace
        = (Ay * (Zᵀ * (Axᵀ * Ax) * W * Ayᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Zᵀ * (Axᵀ * Ax) * W * Ayᵀ * Ay).trace := by
          rw [trace_mul_comm]
      _ = (Zᵀ * (Axᵀ * Ax) * W * (Ayᵀ * Ay)).trace := by simp only [Matrix.mul_assoc]
  rw [← htr, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]

/-- Positive semidefiniteness of `weightedFrobeniusInner Mx My Z Z` when `Mx.PosSemidef` and
`My.PosSemidef`. -/
theorem weightedFrobeniusInner_self_nonneg {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosSemidef) (hMy : My.PosSemidef) (Z : Matrix m n ℝ) :
    0 ≤ weightedFrobeniusInner Mx My Z Z := by
  obtain ⟨Ax, hAx⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hMx
  obtain ⟨Ay, hAy⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hMy
  have hAxT : Axᵀ * Ax = Mx := by simpa only [conjTranspose_eq_transpose_of_trivial] using hAx.symm
  have hAyT : Ayᵀ * Ay = My := by simpa only [conjTranspose_eq_transpose_of_trivial] using hAy.symm
  rw [weightedFrobeniusInner_eq_sum_of_transpose_mul_self hAxT hAyT]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positive definiteness of `weightedFrobeniusInner Mx My Z Z` when `Mx.PosDef`, `My.PosDef`,
and `Z ≠ 0`. -/
theorem weightedFrobeniusInner_self_pos {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosDef) (hMy : My.PosDef) {Z : Matrix m n ℝ} (hZ : Z ≠ 0) :
    0 < weightedFrobeniusInner Mx My Z Z := by
  classical
  obtain ⟨Ax, hAx⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hMx.posSemidef
  obtain ⟨Ay, hAy⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hMy.posSemidef
  have hAxT : Axᵀ * Ax = Mx := by simpa only [conjTranspose_eq_transpose_of_trivial] using hAx.symm
  have hAyT : Ayᵀ * Ay = My := by simpa only [conjTranspose_eq_transpose_of_trivial] using hAy.symm
  have hAxU : IsUnit Ax := (isUnit_iff_posDef_of_transpose_mul_self hAxT).mpr hMx
  have hAyU : IsUnit Ay := (isUnit_iff_posDef_of_transpose_mul_self hAyT).mpr hMy
  have hAxDet : IsUnit Ax.det := (isUnit_iff_isUnit_det Ax).mp hAxU
  have hAyDet : IsUnit Ay.det := (isUnit_iff_isUnit_det Ay).mp hAyU
  rw [weightedFrobeniusInner_eq_sum_of_transpose_mul_self hAxT hAyT]
  have hne : Ax * Z * Ayᵀ ≠ 0 := by
    intro h0
    apply hZ
    calc Z = (Ax⁻¹ * Ax) * Z * (Ayᵀ * (Ayᵀ)⁻¹) := by
          rw [nonsing_inv_mul Ax hAxDet, Matrix.one_mul,
            mul_nonsing_inv Ayᵀ (by simpa only [det_transpose] using hAyDet), Matrix.mul_one]
      _ = Ax⁻¹ * (Ax * Z * Ayᵀ) * (Ayᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j, (Ax * Z * Ayᵀ) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  have hpos : 0 < (Ax * Z * Ayᵀ) i j * (Ax * Z * Ayᵀ) i j := mul_self_pos.mpr hij
  have hinner : (Ax * Z * Ayᵀ) i j * (Ax * Z * Ayᵀ) i j ≤
      ∑ j' : n, (Ax * Z * Ayᵀ) i j' * (Ax * Z * Ayᵀ) i j' :=
    Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
  have houter : (∑ j' : n, (Ax * Z * Ayᵀ) i j' * (Ax * Z * Ayᵀ) i j') ≤
      ∑ i' : m, ∑ j' : n, (Ax * Z * Ayᵀ) i' j' * (Ax * Z * Ayᵀ) i' j' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos (hinner.trans houter)

/-- Definiteness of `weightedFrobeniusInner Mx My Z Z` when `Mx.PosDef` and `My.PosDef`. -/
theorem weightedFrobeniusInner_self_eq_zero_iff {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosDef) (hMy : My.PosDef) {Z : Matrix m n ℝ} :
    weightedFrobeniusInner Mx My Z Z = 0 ↔ Z = 0 :=
  ⟨fun h ↦ by_contra fun hZ ↦ (weightedFrobeniusInner_self_pos hMx hMy hZ).ne' h,
    fun h ↦ h ▸ weightedFrobeniusInner_zero_left Mx My 0⟩

/-- Squared-norm identity `(weightedFrobeniusNorm Mx My Z) ^ 2 = weightedFrobeniusNormSq Mx My Z`
when `Mx.PosSemidef` and `My.PosSemidef`. -/
theorem weightedFrobeniusNorm_sq {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosSemidef) (hMy : My.PosSemidef) (Z : Matrix m n ℝ) :
    weightedFrobeniusNorm Mx My Z ^ 2 = weightedFrobeniusNormSq Mx My Z :=
  Real.sq_sqrt (weightedFrobeniusInner_self_nonneg hMx hMy Z)

/-- Definiteness of `weightedFrobeniusNorm Mx My Z` when `Mx.PosDef` and `My.PosDef`. -/
theorem weightedFrobeniusNorm_eq_zero_iff {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosDef) (hMy : My.PosDef) {Z : Matrix m n ℝ} :
    weightedFrobeniusNorm Mx My Z = 0 ↔ Z = 0 := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_def,
    Real.sqrt_eq_zero (weightedFrobeniusInner_self_nonneg hMx.posSemidef hMy.posSemidef Z),
    weightedFrobeniusInner_self_eq_zero_iff hMx hMy]

/-- Quadratic expansion of `weightedFrobeniusNormSq Mx My (A + B)` for symmetric `Mx, My`. -/
theorem weightedFrobeniusNormSq_add {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.IsSymm) (hMy : My.IsSymm) (A B : Matrix m n ℝ) :
    weightedFrobeniusNormSq Mx My (A + B) =
      weightedFrobeniusNormSq Mx My A + 2 * weightedFrobeniusInner Mx My A B +
        weightedFrobeniusNormSq Mx My B := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_add_left,
    weightedFrobeniusInner_add_right, weightedFrobeniusInner_add_right,
    weightedFrobeniusInner_comm hMx hMy B A, ← weightedFrobeniusNormSq_def,
    ← weightedFrobeniusNormSq_def]; ring

/-- Quadratic expansion of `weightedFrobeniusNormSq Mx My (A - B)` for symmetric `Mx, My`. -/
theorem weightedFrobeniusNormSq_sub {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.IsSymm) (hMy : My.IsSymm) (A B : Matrix m n ℝ) :
    weightedFrobeniusNormSq Mx My (A - B) =
      weightedFrobeniusNormSq Mx My A - 2 * weightedFrobeniusInner Mx My A B +
        weightedFrobeniusNormSq Mx My B := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_sub_left,
    weightedFrobeniusInner_sub_right, weightedFrobeniusInner_sub_right,
    weightedFrobeniusInner_comm hMx hMy B A, ← weightedFrobeniusNormSq_def,
    ← weightedFrobeniusNormSq_def]; ring

/-- **Polarization identity**: for `Mx.PosSemidef` and `My.PosSemidef`,
$\langle A - B, A \rangle_{M_x, M_y} = \tfrac{1}{2}(\|A\|_{M_x, M_y}^2 - \|B\|_{M_x, M_y}^2 +
\|A - B\|_{M_x, M_y}^2)$. -/
theorem weightedFrobeniusInner_polarization {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosSemidef) (hMy : My.PosSemidef) (A B : Matrix m n ℝ) :
    weightedFrobeniusInner Mx My (A - B) A =
      (1 / 2 : ℝ) * (weightedFrobeniusNorm Mx My A ^ 2 - weightedFrobeniusNorm Mx My B ^ 2 +
        weightedFrobeniusNorm Mx My (A - B) ^ 2) := by
  rw [weightedFrobeniusNorm_sq hMx hMy, weightedFrobeniusNorm_sq hMx hMy,
    weightedFrobeniusNorm_sq hMx hMy,
    weightedFrobeniusNormSq_sub (isSymm_of_posSemidef hMx) (isSymm_of_posSemidef hMy),
    weightedFrobeniusInner_sub_left, ← weightedFrobeniusNormSq_def,
    weightedFrobeniusInner_comm (isSymm_of_posSemidef hMx) (isSymm_of_posSemidef hMy) B A]
  ring

/-- **Non-degeneracy**: when `Mx.PosDef` and `My.PosDef`, `Z` is orthogonal to every `W` in the
weighted Frobenius inner product if and only if `Z = 0`. -/
theorem forall_weightedFrobeniusInner_eq_zero_iff {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    (hMx : Mx.PosDef) (hMy : My.PosDef) {Z : Matrix m n ℝ} :
    (∀ W : Matrix m n ℝ, weightedFrobeniusInner Mx My Z W = 0) ↔ Z = 0 :=
  ⟨fun h ↦ (weightedFrobeniusInner_self_eq_zero_iff hMx hMy).mp (h Z),
    fun h W ↦ h ▸ weightedFrobeniusInner_zero_left Mx My W⟩

/-- Reduction of `weightedFrobeniusInner` on factored matrices `U * S₁ * Vᵀ` and `U * S₂ * Vᵀ`
when `IsQOrthonormal Mx U` and `IsQOrthonormal My V`. -/
theorem weightedFrobeniusInner_mul_transpose_of_isQOrthonormal {r : Type*} [Fintype r]
    [DecidableEq r] {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMx : Mx.IsSymm) (hMy : My.IsSymm)
    {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : IsQOrthonormal Mx U) (hV : IsQOrthonormal My V) (S₁ S₂ : Matrix r r ℝ) :
    weightedFrobeniusInner Mx My (U * S₁ * Vᵀ) (U * S₂ * Vᵀ) = (S₁ᵀ * S₂).trace := by
  rw [weightedFrobeniusInner_eq_trace_symm hMx hMy, transpose_mul, transpose_mul,
    transpose_transpose]
  calc (V * (S₁ᵀ * Uᵀ) * Mx * (U * S₂ * Vᵀ) * My).trace
      = (V * (S₁ᵀ * (Uᵀ * Mx * U) * S₂ * Vᵀ * My)).trace := by simp only [Matrix.mul_assoc]
    _ = (S₁ᵀ * (Uᵀ * Mx * U) * S₂ * Vᵀ * My * V).trace := by rw [trace_mul_comm]
    _ = (S₁ᵀ * (Uᵀ * Mx * U) * S₂ * (Vᵀ * My * V)).trace := by simp only [Matrix.mul_assoc]
    _ = (S₁ᵀ * S₂).trace := by
        rw [(isQOrthonormal_def Mx U).mp hU, (isQOrthonormal_def My V).mp hV,
          Matrix.mul_one, Matrix.mul_one]

/-- Reduction of `weightedFrobeniusInner` on right-factored matrices `K₁ * Vᵀ` and `K₂ * Vᵀ`
when `IsQOrthonormal My V` and `My.IsSymm`. -/
theorem weightedFrobeniusInner_mul_transpose_right {r : Type*} [Fintype r] [DecidableEq r]
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMy : My.IsSymm) {V : Matrix n r ℝ}
    (hV : IsQOrthonormal My V) (K₁ K₂ : Matrix m r ℝ) :
    weightedFrobeniusInner Mx My (K₁ * Vᵀ) (K₂ * Vᵀ) = weightedFrobeniusInner Mx 1 K₁ K₂ := by
  rw [weightedFrobeniusInner_eq_trace, weightedFrobeniusInner_eq_trace, Matrix.mul_one,
    transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hMy.eq]
  calc (My * (V * K₁ᵀ * Mxᵀ) * (K₂ * Vᵀ)).trace
      = (My * V * (K₁ᵀ * Mxᵀ * K₂) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (My * V * (K₁ᵀ * Mxᵀ * K₂))).trace := by rw [trace_mul_comm]
    _ = ((Vᵀ * My * V) * (K₁ᵀ * Mxᵀ * K₂)).trace := by simp only [Matrix.mul_assoc]
    _ = (K₁ᵀ * Mxᵀ * K₂).trace := by
        rw [(isQOrthonormal_def My V).mp hV, Matrix.one_mul]
    _ = ((Mx * K₁)ᵀ * K₂).trace := by rw [transpose_mul]

/-- Reduction of `weightedFrobeniusInner` on left-factored matrices `U * L₁ᵀ` and `U * L₂ᵀ`
when `IsQOrthonormal Mx U`, `Mx.IsSymm`, and `My.IsSymm`. -/
theorem weightedFrobeniusInner_mul_transpose_left {r : Type*} [Fintype r] [DecidableEq r]
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMx : Mx.IsSymm) (hMy : My.IsSymm)
    {U : Matrix m r ℝ} (hU : IsQOrthonormal Mx U) (L₁ L₂ : Matrix n r ℝ) :
    weightedFrobeniusInner Mx My (U * L₁ᵀ) (U * L₂ᵀ) = weightedFrobeniusInner My 1 L₁ L₂ := by
  rw [weightedFrobeniusInner_eq_trace_symm hMx hMy, transpose_mul, transpose_transpose]
  calc (L₁ * Uᵀ * Mx * (U * L₂ᵀ) * My).trace
      = (L₁ * ((Uᵀ * Mx * U) * L₂ᵀ * My)).trace := by simp only [Matrix.mul_assoc]
    _ = (L₁ * (L₂ᵀ * My)).trace := by rw [(isQOrthonormal_def Mx U).mp hU, Matrix.one_mul]
    _ = (L₂ᵀ * My * L₁).trace := by rw [trace_mul_comm]
    _ = ((My * L₂)ᵀ * L₁).trace := by rw [transpose_mul, hMy.eq]
    _ = weightedFrobeniusInner My 1 L₂ L₁ := by
        rw [weightedFrobeniusInner_eq_trace, Matrix.mul_one]
    _ = weightedFrobeniusInner My 1 L₁ L₂ :=
        weightedFrobeniusInner_comm hMy isSymm_one L₂ L₁

/-- **Weighted reaction-diffusion bilinear identity**: for invertible `Mx`, symmetric invertible
`My`, and symmetric `Ay`, setting `Lx = -(Mx⁻¹ * Ax)` and `Ly = -(My⁻¹ * Ay)`,
$\langle L_x Z + Z L_y^{\mathsf{T}}, W \rangle_{M_x, M_y} =
-(\langle Z, W \rangle_{A_x, M_y} + \langle Z, W \rangle_{M_x, A_y})$. -/
theorem weightedFrobeniusInner_reaction_diffusion [DecidableEq m] [DecidableEq n]
    {Mx Ax : Matrix m m ℝ} {My Ay : Matrix n n ℝ}
    (hMyS : My.IsSymm) (hMxU : IsUnit Mx) (hMyU : IsUnit My) (hAyS : Ay.IsSymm)
    (Z W : Matrix m n ℝ) :
    let Lx : Matrix m m ℝ := -(Mx⁻¹ * Ax)
    let Ly : Matrix n n ℝ := -(My⁻¹ * Ay)
    weightedFrobeniusInner Mx My (Lx * Z + Z * Lyᵀ) W =
      -(weightedFrobeniusInner Ax My Z W + weightedFrobeniusInner Mx Ay Z W) := by
  dsimp only
  have hMxDet : IsUnit Mx.det := (isUnit_iff_isUnit_det Mx).mp hMxU
  have hMyDet : IsUnit My.det := (isUnit_iff_isUnit_det My).mp hMyU
  have hLx : Mx * (-(Mx⁻¹ * Ax) * Z) * My = -(Ax * Z * My) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    calc Mx * (Mx⁻¹ * Ax * Z) * My
        = (Mx * Mx⁻¹) * Ax * Z * My := by simp only [Matrix.mul_assoc]
      _ = Ax * Z * My := by rw [mul_nonsing_inv Mx hMxDet, Matrix.one_mul]
  have hMyInvSymm : (My⁻¹)ᵀ = My⁻¹ := by
    calc (My⁻¹)ᵀ = (Myᵀ)⁻¹ := transpose_nonsing_inv My
      _ = My⁻¹ := by rw [hMyS.eq]
  have hLy : Mx * (Z * (-(My⁻¹ * Ay))ᵀ) * My = -(Mx * Z * Ay) := by
    rw [transpose_neg, transpose_mul, hAyS.eq, hMyInvSymm, Matrix.mul_neg, Matrix.mul_neg,
      Matrix.neg_mul]
    congr 1
    calc Mx * (Z * (Ay * My⁻¹)) * My
        = Mx * Z * Ay * (My⁻¹ * My) := by simp only [Matrix.mul_assoc]
      _ = Mx * Z * Ay := by rw [nonsing_inv_mul My hMyDet, Matrix.mul_one]
  rw [weightedFrobeniusInner_add_left, weightedFrobeniusInner_def, weightedFrobeniusInner_def,
    weightedFrobeniusInner_def, weightedFrobeniusInner_def, hLx, hLy]
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_add]

/-- **Dissipativity of the weighted reaction-diffusion operator**: when `Mx, My` are positive
definite and `Ax, Ay` are positive semidefinite,
$\langle L_x Z + Z L_y^{\mathsf{T}}, Z \rangle_{M_x, M_y} \le 0$. -/
theorem weightedFrobeniusInner_reaction_diffusion_nonpos [DecidableEq m] [DecidableEq n]
    {Mx Ax : Matrix m m ℝ} {My Ay : Matrix n n ℝ}
    (hMx : Mx.PosDef) (hMy : My.PosDef) (hAx : Ax.PosSemidef) (hAy : Ay.PosSemidef)
    (Z : Matrix m n ℝ) :
    let Lx : Matrix m m ℝ := -(Mx⁻¹ * Ax)
    let Ly : Matrix n n ℝ := -(My⁻¹ * Ay)
    weightedFrobeniusInner Mx My (Lx * Z + Z * Lyᵀ) Z ≤ 0 := by
  dsimp only
  rw [weightedFrobeniusInner_reaction_diffusion (isSymm_of_posSemidef hMy.posSemidef)
    hMx.isUnit hMy.isUnit (isSymm_of_posSemidef hAy)]
  have h1 := weightedFrobeniusInner_self_nonneg hAx hMy.posSemidef Z
  have h2 := weightedFrobeniusInner_self_nonneg hMx.posSemidef hAy Z
  linarith

end WeightedFrobeniusDefs

end Matrix
