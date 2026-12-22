module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Restricted Isometry Property

Linear matrix sensing operators $\mathcal{A}(M)_i = \langle A_i, M \rangle_{\mathrm{F}}$, formal
adjoints $\mathcal{A}^*(y) = \sum_i y_i A_i$, the rank-$r$ Restricted Isometry Property (RIP),
low-rank polarization near-orthogonality, and spectral-Frobenius perturbation bounds for
$(\mathcal{A}^*\mathcal{A} - \mathcal{I})(M_1) B$.

## Main declarations

- `Matrix.matrixRIPOp`, `Matrix.matrixRIPAdjoint`, `Matrix.inner_matrixRIPOp_eq_frobenius_inner`:
  matrix sensing operator, formal adjoint, and Euclidean-Frobenius adjoint identity.
- `Matrix.IsMatrixRIP`, `Matrix.IsMatrixRIP.mono`: rank-$r$ Restricted Isometry Property and
  monotonicity in rank and distortion constant.
- `Matrix.IsMatrixRIP.abs_inner_sub_le`, `Matrix.IsMatrixRIP.abs_trace_sub_le`,
  `Matrix.IsMatrixRIP.frobenius_norm_sub_mul_le`: low-rank polarization near-orthogonality and
  Frobenius bound on `(matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * B`.

## References

* Cong Ma, Yuanxin Li, Yuejie Chi, *Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing*, arXiv:2101.05113 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

section SensingOperator

variable {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Linear matrix sensing operator mapping `M : Matrix n₁ n₂ ℝ` to
`i ↦ ⟪A i, M⟫_ℝ` under the Frobenius inner product. -/
noncomputable def matrixRIPOp (A : ι → Matrix n₁ n₂ ℝ) (M : Matrix n₁ n₂ ℝ) : ι → ℝ :=
  fun i ↦ ⟪A i, M⟫_ℝ

/-- Definitional expansion of `Matrix.matrixRIPOp`. -/
theorem matrixRIPOp_def (A : ι → Matrix n₁ n₂ ℝ) (M : Matrix n₁ n₂ ℝ) :
    matrixRIPOp A M = fun i ↦ ⟪A i, M⟫_ℝ := rfl

/-- Entrywise evaluation of `Matrix.matrixRIPOp`. -/
@[simp, grind =]
theorem matrixRIPOp_apply (A : ι → Matrix n₁ n₂ ℝ) (M : Matrix n₁ n₂ ℝ) (i : ι) :
    matrixRIPOp A M i = ⟪A i, M⟫_ℝ := rfl

/-- Zero property of `Matrix.matrixRIPOp`. -/
@[simp, grind =]
theorem matrixRIPOp_zero (A : ι → Matrix n₁ n₂ ℝ) : matrixRIPOp A 0 = 0 := by
  ext i; simp [matrixRIPOp_apply]

/-- Additivity of `Matrix.matrixRIPOp`. -/
theorem matrixRIPOp_add (A : ι → Matrix n₁ n₂ ℝ) (M₁ M₂ : Matrix n₁ n₂ ℝ) :
    matrixRIPOp A (M₁ + M₂) = matrixRIPOp A M₁ + matrixRIPOp A M₂ := by
  ext i; simp [matrixRIPOp_apply, inner_add_right]

/-- Subtraction of `Matrix.matrixRIPOp`. -/
theorem matrixRIPOp_sub (A : ι → Matrix n₁ n₂ ℝ) (M₁ M₂ : Matrix n₁ n₂ ℝ) :
    matrixRIPOp A (M₁ - M₂) = matrixRIPOp A M₁ - matrixRIPOp A M₂ := by
  ext i; simp [matrixRIPOp_apply, inner_sub_right]

/-- Scalar homogeneity of `Matrix.matrixRIPOp`. -/
theorem matrixRIPOp_smul (A : ι → Matrix n₁ n₂ ℝ) (c : ℝ) (M : Matrix n₁ n₂ ℝ) :
    matrixRIPOp A (c • M) = c • matrixRIPOp A M := by
  ext i
  rw [matrixRIPOp_apply, Pi.smul_apply, smul_eq_mul, matrixRIPOp_apply,
    real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm]
  simp

end SensingOperator

section SensingAdjoint

variable {ι n₁ n₂ : Type*} [Fintype ι]

/-- Formal adjoint `y ↦ ∑ i, y i • A i` of the matrix sensing operator `matrixRIPOp A`. -/
def matrixRIPAdjoint (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) : Matrix n₁ n₂ ℝ :=
  ∑ i : ι, y i • A i

/-- Definitional expansion of `Matrix.matrixRIPAdjoint`. -/
theorem matrixRIPAdjoint_def (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) :
    matrixRIPAdjoint A y = ∑ i : ι, y i • A i := rfl

/-- Zero property of `Matrix.matrixRIPAdjoint`. -/
@[simp, grind =]
theorem matrixRIPAdjoint_zero (A : ι → Matrix n₁ n₂ ℝ) : matrixRIPAdjoint A 0 = 0 := by
  simp [matrixRIPAdjoint_def]

/-- Additivity of `Matrix.matrixRIPAdjoint`. -/
theorem matrixRIPAdjoint_add (A : ι → Matrix n₁ n₂ ℝ) (y₁ y₂ : ι → ℝ) :
    matrixRIPAdjoint A (y₁ + y₂) = matrixRIPAdjoint A y₁ + matrixRIPAdjoint A y₂ := by
  simp [matrixRIPAdjoint_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.matrixRIPAdjoint`. -/
theorem matrixRIPAdjoint_smul (A : ι → Matrix n₁ n₂ ℝ) (c : ℝ) (y : ι → ℝ) :
    matrixRIPAdjoint A (c • y) = c • matrixRIPAdjoint A y := by
  simp [matrixRIPAdjoint_def, mul_smul, Finset.smul_sum]

/-- Euclidean-Frobenius adjoint identity `y ⬝ᵥ matrixRIPOp A M = ⟪matrixRIPAdjoint A y, M⟫_ℝ`. -/
theorem inner_matrixRIPOp_eq_frobenius_inner [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) (M : Matrix n₁ n₂ ℝ) :
    y ⬝ᵥ matrixRIPOp A M = ⟪matrixRIPAdjoint A y, M⟫_ℝ := by
  simp only [dotProduct, matrixRIPOp_apply, matrixRIPAdjoint_def, sum_inner,
    Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]

/-- Trace form of the adjoint identity for `matrixRIPOp` and `matrixRIPAdjoint`. -/
theorem inner_matrixRIPOp_eq_trace [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) (M : Matrix n₁ n₂ ℝ) :
    y ⬝ᵥ matrixRIPOp A M = ((matrixRIPAdjoint A y)ᵀ * M).trace := by
  rw [inner_matrixRIPOp_eq_frobenius_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp

end SensingAdjoint

section MatrixRIP

variable {ι n₁ n₂ : Type*} [Fintype ι] [Fintype n₁] [Fintype n₂]

/-- Rank-`r` Restricted Isometry Property (RIP) with distortion constant `δ ≥ 0` for a sensing
family `A : ι → Matrix n₁ n₂ ℝ`: for all `M` with `M.rank ≤ r`,
`(1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2`. -/
def IsMatrixRIP (A : ι → Matrix n₁ n₂ ℝ) (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ M : Matrix n₁ n₂ ℝ, M.rank ≤ r →
    (1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2

/-- Definitional expansion of `Matrix.IsMatrixRIP`. -/
theorem isMatrixRIP_def (A : ι → Matrix n₁ n₂ ℝ) (r : ℕ) (δ : ℝ) :
    IsMatrixRIP A r δ =
      (0 ≤ δ ∧ ∀ M : Matrix n₁ n₂ ℝ, M.rank ≤ r →
        (1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2) := rfl

/-- Characterization of `Matrix.IsMatrixRIP`. -/
@[simp, grind =]
theorem isMatrixRIP_iff {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ} :
    IsMatrixRIP A r δ ↔
      0 ≤ δ ∧ ∀ M : Matrix n₁ n₂ ℝ, M.rank ≤ r →
        (1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2 := Iff.rfl

/-- Distortion constant nonnegativity from `Matrix.IsMatrixRIP`. -/
theorem IsMatrixRIP.delta_nonneg {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A r δ) : 0 ≤ δ := h.1

/-- Lower RIP inequality on matrices of rank at most `r`. -/
theorem IsMatrixRIP.lower_bound {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A r δ) {M : Matrix n₁ n₂ ℝ} (hM : M.rank ≤ r) :
    (1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 := (h.2 M hM).1

/-- Upper RIP inequality on matrices of rank at most `r`. -/
theorem IsMatrixRIP.upper_bound {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A r δ) {M : Matrix n₁ n₂ ℝ} (hM : M.rank ≤ r) :
    ‖WithLp.toLp 2 (matrixRIPOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2 := (h.2 M hM).2

/-- Monotonicity of `Matrix.IsMatrixRIP` in rank bound `r₁ ≤ r₂` and distortion `δ₁ ≤ δ₂`. -/
theorem IsMatrixRIP.mono {A : ι → Matrix n₁ n₂ ℝ} {r₁ r₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (h : IsMatrixRIP A r₂ δ₁) :
    IsMatrixRIP A r₁ δ₂ := by
  refine ⟨h.delta_nonneg.trans hδ, fun M hM ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2 M (hM.trans hr)
  have hm0 : 0 ≤ ‖M‖ ^ 2 := sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hm0).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) hm0)⟩

private lemma eucl_norm_sq_eq_dotProduct (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, dotProduct, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sq, sq_abs, sq]

private lemma frobenius_parallelogram (U V : Matrix n₁ n₂ ℝ) :
    ‖U + V‖ ^ 2 + ‖U - V‖ ^ 2 = 2 * (‖U‖ ^ 2 + ‖V‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ U V
  linarith

private lemma eucl_polarization_sub_frobenius (A : ι → Matrix n₁ n₂ ℝ) (U V : Matrix n₁ n₂ ℝ) :
    4 * (matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ) =
      (‖WithLp.toLp 2 (matrixRIPOp A (U + V))‖ ^ 2 - ‖U + V‖ ^ 2) -
        (‖WithLp.toLp 2 (matrixRIPOp A (U - V))‖ ^ 2 - ‖U - V‖ ^ 2) := by
  rw [eucl_norm_sq_eq_dotProduct, eucl_norm_sq_eq_dotProduct,
    matrixRIPOp_add, matrixRIPOp_sub,
    ← real_inner_self_eq_norm_sq (U + V), ← real_inner_self_eq_norm_sq (U - V)]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  have hd : matrixRIPOp A V ⬝ᵥ matrixRIPOp A U = matrixRIPOp A U ⬝ᵥ matrixRIPOp A V :=
    dotProduct_comm _ _
  have hi : ⟪V, U⟫_ℝ = ⟪U, V⟫_ℝ := real_inner_comm _ _
  linarith

private lemma abs_inner_sub_le_unit {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A (2 * r) δ) {U V : Matrix n₁ n₂ ℝ}
    (hUr : U.rank ≤ r) (hVr : V.rank ≤ r) (hUn : ‖U‖ = 1) (hVn : ‖V‖ = 1) :
    |matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ| ≤ δ := by
  have hr_add : (U + V).rank ≤ 2 * r :=
    (Matrix.rank_add_le U V).trans (by omega)
  have hr_sub : (U - V).rank ≤ 2 * r := by
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le U (-V)).trans (by rw [Matrix.rank_neg]; omega)
  have h1 := h.upper_bound hr_add
  have h2 := h.lower_bound hr_add
  have h3 := h.upper_bound hr_sub
  have h4 := h.lower_bound hr_sub
  have hpol := eucl_polarization_sub_frobenius A U V
  have hpar := frobenius_parallelogram U V
  rw [hUn, hVn] at hpar
  have hadd_bound : ‖WithLp.toLp 2 (matrixRIPOp A (U + V))‖ ^ 2 - ‖U + V‖ ^ 2 ≤
      δ * ‖U + V‖ ^ 2 := by linarith
  have hadd_low : -δ * ‖U + V‖ ^ 2 ≤
      ‖WithLp.toLp 2 (matrixRIPOp A (U + V))‖ ^ 2 - ‖U + V‖ ^ 2 := by linarith
  have hsub_bound : ‖WithLp.toLp 2 (matrixRIPOp A (U - V))‖ ^ 2 - ‖U - V‖ ^ 2 ≤
      δ * ‖U - V‖ ^ 2 := by linarith
  have hsub_low : -δ * ‖U - V‖ ^ 2 ≤
      ‖WithLp.toLp 2 (matrixRIPOp A (U - V))‖ ^ 2 - ‖U - V‖ ^ 2 := by linarith
  rw [abs_le]
  constructor
  · have hstep : -δ * (‖U + V‖ ^ 2 + ‖U - V‖ ^ 2) ≤
        4 * (matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ) := by linarith
    rw [hpar] at hstep; linarith
  · have hstep : 4 * (matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ) ≤
        δ * (‖U + V‖ ^ 2 + ‖U - V‖ ^ 2) := by linarith
    rw [hpar] at hstep; linarith

/-- **Low-rank RIP near-orthogonality (inner product form)**: if `A` satisfies rank-`2r` RIP with
constant `δ`, then for any `M₁, M₂` of rank at most `r`,
`|matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ| ≤ δ * ‖M₁‖ * ‖M₂‖`. -/
theorem IsMatrixRIP.abs_inner_sub_le {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A (2 * r) δ) {M₁ M₂ : Matrix n₁ n₂ ℝ}
    (hM₁ : M₁.rank ≤ r) (hM₂ : M₂.rank ≤ r) :
    |matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ| ≤ δ * ‖M₁‖ * ‖M₂‖ := by
  by_cases h1 : M₁ = 0
  · subst h1; simp [dotProduct]
  by_cases h2 : M₂ = 0
  · subst h2; simp [dotProduct]
  have hn1 : 0 < ‖M₁‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖M₂‖ := norm_pos_iff.mpr h2
  let U : Matrix n₁ n₂ ℝ := ‖M₁‖⁻¹ • M₁
  let V : Matrix n₁ n₂ ℝ := ‖M₂‖⁻¹ • M₂
  have hUn : ‖U‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  have hVn : ‖V‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']
  have hUr : U.rank ≤ r := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (inv_ne_zero hn1.ne').isUnit.mem_nonZeroDivisors]
    exact hM₁
  have hVr : V.rank ≤ r := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (inv_ne_zero hn2.ne').isUnit.mem_nonZeroDivisors]
    exact hM₂
  have hunit := abs_inner_sub_le_unit h hUr hVr hUn hVn
  have hscale :
      matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ =
        (‖M₁‖ * ‖M₂‖) * (matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ) := by
    have h1 : matrixRIPOp A U ⬝ᵥ matrixRIPOp A V =
        (‖M₁‖⁻¹ * ‖M₂‖⁻¹) * (matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂) := by
      simp only [U, V, matrixRIPOp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have h2 : ⟪U, V⟫_ℝ = (‖M₁‖⁻¹ * ‖M₂‖⁻¹) * ⟪M₁, M₂⟫_ℝ := by
      dsimp only [U, V]
      rw [Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
        real_inner_comm]
      simp [mul_assoc]
    rw [h1, h2]
    field_simp [hn1.ne', hn2.ne']
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hn1.le hn2.le)]
  calc
    (‖M₁‖ * ‖M₂‖) * |matrixRIPOp A U ⬝ᵥ matrixRIPOp A V - ⟪U, V⟫_ℝ|
        ≤ (‖M₁‖ * ‖M₂‖) * δ :=
          mul_le_mul_of_nonneg_left hunit (mul_nonneg hn1.le hn2.le)
    _ = δ * ‖M₁‖ * ‖M₂‖ := by ring

/-- **Low-rank RIP near-orthogonality (trace form)**: if `A` satisfies rank-`2r` RIP with
constant `δ`, then for any `M₁, M₂` of rank at most `r`,
`|(matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * M₂ᵀ| ≤ δ * ‖M₁‖ * ‖M₂‖` in trace. -/
theorem IsMatrixRIP.abs_trace_sub_le {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A (2 * r) δ) {M₁ M₂ : Matrix n₁ n₂ ℝ}
    (hM₁ : M₁.rank ≤ r) (hM₂ : M₂.rank ≤ r) :
    |((matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * M₂ᵀ).trace| ≤ δ * ‖M₁‖ * ‖M₂‖ := by
  have htr : ((matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * M₂ᵀ).trace =
      matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ := by
    rw [Matrix.sub_mul, Matrix.trace_sub,
      Matrix.trace_mul_comm (matrixRIPAdjoint A (matrixRIPOp A M₁)) M₂ᵀ,
      Matrix.trace_mul_comm M₁ M₂ᵀ,
      ← Matrix.trace_transpose (M₂ᵀ * matrixRIPAdjoint A (matrixRIPOp A M₁)),
      Matrix.transpose_mul, Matrix.transpose_transpose, ← inner_matrixRIPOp_eq_trace]
    have hinner : ⟪M₁, M₂⟫_ℝ = (M₂ᵀ * M₁).trace := by
      rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      simp
    rw [hinner]
  rw [htr]
  exact h.abs_inner_sub_le hM₁ hM₂

/-- **Spectral-Frobenius RIP perturbation bound**: if `A` satisfies rank-`2r` RIP with
constant `δ`, `M₁.rank ≤ r`, and `B : Matrix n₂ k ℝ` with `Fintype.card k ≤ r`, then
`‖(matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * B‖ ≤ δ * ‖M₁‖ * spectralNorm B`. -/
theorem IsMatrixRIP.frobenius_norm_sub_mul_le {k : Type*} [Fintype k] [DecidableEq k]
    {A : ι → Matrix n₁ n₂ ℝ} {r : ℕ} {δ : ℝ}
    (h : IsMatrixRIP A (2 * r) δ) (hk : Fintype.card k ≤ r)
    {M₁ : Matrix n₁ n₂ ℝ} (hM₁ : M₁.rank ≤ r) (B : Matrix n₂ k ℝ) :
    ‖(matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * B‖ ≤
      δ * ‖M₁‖ * Matrix.spectralNorm B := by
  classical
  set E : Matrix n₁ n₂ ℝ := matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁
  by_cases hEB : E * B = 0
  · rw [hEB, norm_zero]
    exact mul_nonneg (mul_nonneg h.delta_nonneg (norm_nonneg _)) (Matrix.spectralNorm_nonneg _)
  have hEB_pos : 0 < ‖E * B‖ := norm_pos_iff.mpr hEB
  set M₂ : Matrix n₁ n₂ ℝ := (E * B) * Bᵀ
  have hM₂_rank : M₂.rank ≤ r :=
    (Matrix.rank_mul_le_right (E * B) Bᵀ).trans
      ((Matrix.rank_transpose B).symm ▸ (Matrix.rank_le_card_width B).trans hk)
  have hsq : ‖E * B‖ ^ 2 = (E * M₂ᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.trace_mul_comm]
    simp [M₂, Matrix.transpose_mul, Matrix.mul_assoc]
  have htr_le : (E * M₂ᵀ).trace ≤ δ * ‖M₁‖ * ‖M₂‖ :=
    (le_abs_self _).trans (h.abs_trace_sub_le hM₁ hM₂_rank)
  have hM₂_norm : ‖M₂‖ ≤ ‖E * B‖ * Matrix.spectralNorm B := by
    simpa [M₂, Matrix.spectralNorm_transpose] using
      Matrix.frobenius_norm_mul_le_mul_spectralNorm (E * B) Bᵀ
  have hchain : ‖E * B‖ ^ 2 ≤ (δ * ‖M₁‖ * Matrix.spectralNorm B) * ‖E * B‖ := by
    calc
      ‖E * B‖ ^ 2 = (E * M₂ᵀ).trace := hsq
      _ ≤ δ * ‖M₁‖ * ‖M₂‖ := htr_le
      _ ≤ δ * ‖M₁‖ * (‖E * B‖ * Matrix.spectralNorm B) :=
          mul_le_mul_of_nonneg_left hM₂_norm (mul_nonneg h.delta_nonneg (norm_nonneg _))
      _ = (δ * ‖M₁‖ * Matrix.spectralNorm B) * ‖E * B‖ := by ring
  nlinarith

end MatrixRIP

end Matrix
