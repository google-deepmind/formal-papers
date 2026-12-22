module

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Tensor Invariants, Acoustic Tensors, and Isotropic Frame Invariance

Reusable continuum-mechanics algebra built directly on
`PaperLib.Analysis.Elasticity.WalpoleProjector`, `Mathlib.LinearAlgebra.UnitaryGroup`, and
`Mathlib.LinearAlgebra.Matrix.PosDef`:

1. **Principal and deviatoric tensor invariants (`Elasticity.tensorInvariant1`,
   `Elasticity.tensorInvariant2`, `Elasticity.deviatoricInvariant2`)**:
   - $I_1(A) = \mathrm{tr}(A)$,
   - $I_2(A) = \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2))$,
   - $J_2(A) = \frac{1}{2}\mathrm{tr}(\mathrm{dev}(A)^2)$.
   We establish orthogonal similarity invariance $I_1(Q A Q^\top) = I_1(A)$,
   $I_2(Q A Q^\top) = I_2(A)$, $J_2(Q A Q^\top) = J_2(A)$ for every $Q \in O(d)$, the exact
   symmetric-matrix Frobenius norm identity
   $J_2(A) = \frac{1}{2}\|\mathrm{dev}(A)\|_{\mathrm{F}}^2$, nonnegativity and characterization of
   $J_2(A) = 0$ (spherical matrices), and the exact dimension-$d$ algebraic relation
   $J_2(A) = \frac{d-1}{2d} I_1(A)^2 - I_2(A)$ (specializing in $d = 3$ to
   $J_2(A) = \frac{1}{3} I_1(A)^2 - I_2(A)$).
2. **Isotropic frame invariance**:
   conjugating a matrix by $Q \in O(d)$ commutes with `Elasticity.deviatoric` and with the action
   of every isotropic fourth-order tensor `Elasticity.isotropicTensor a b` and
   `Elasticity.isotropicElasticity κ μ` on symmetric matrices, and the isotropic elastic tensor
   `Elasticity.isotropicElasticity K G` on `Fin 3` coincides entrywise with
   $D_{ijkl} = G(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk}) +
   (K - \frac{2}{3}G)\delta_{ij}\delta_{kl}$ (and is strictly positive definite on symmetric
   tensors when $K > 0$ and $G > 0$).
3. **Acoustic tensor and ellipticity / Legendre–Hadamard stability (`Elasticity.acousticTensor`)**:
   for any fourth-order tensor $D$ and direction vector $n \in \mathbb{R}^d$, the acoustic tensor
   $Q(D, n)_{ik} = \sum_{j,l} n_j D_{ijkl} n_l$, its bilinearity and rank-one quadratic form
   $v^\top Q(D, n) v = \langle v \otimes n, D : (v \otimes n) \rangle_{\mathrm{F}}$, symmetry under
   major symmetry of $D$, strict positive definiteness and positive determinant for isotropic
   elasticity $D = \mathcal{L}(K, G)$ with $G > 0$ and $K + \frac{d-1}{d}\cdot 2 G > 0$
   (specifically $K + \frac{4}{3} G > 0$ in $d = 3$), and explicit closed-form eigenvalues on
   `Fin 3`.

## Main declarations

- `Elasticity.tensorInvariant1`, `Elasticity.tensorInvariant2`, `Elasticity.deviatoricInvariant2`,
  `Elasticity.isSymm_conj_orthogonal`, `Elasticity.deviatoric_conj_orthogonal`,
  `Elasticity.tensorInvariant1_conj_orthogonal`, `Elasticity.tensorInvariant2_conj_orthogonal`,
  `Elasticity.deviatoricInvariant2_conj_orthogonal`,
  `Elasticity.deviatoricInvariant2_eq_half_frobenius_norm_sq`,
  `Elasticity.deviatoricInvariant2_nonneg`,
  `Elasticity.deviatoricInvariant2_eq_zero_iff`,
  `Elasticity.deviatoricInvariant2_eq_invariants`,
  `Elasticity.deviatoricInvariant2_fin_three_eq`,
  `Elasticity.deviatoricInvariant2_add_smul_one`.
- `Elasticity.applyMatrix_isotropicTensor_conj_orthogonal`,
  `Elasticity.applyMatrix_isotropicElasticity_conj_orthogonal`,
  `Elasticity.isotropicElasticity_fin_three_apply`,
  `Elasticity.isotropicElasticity_apply_symm_eq`,
  `Elasticity.frobenius_inner_isotropicElasticity_pos`.
- `Elasticity.acousticTensor`, `Elasticity.acousticTensor_apply`,
  `Elasticity.acousticTensor_add_left`, `Elasticity.acousticTensor_smul_left`,
  `Elasticity.acousticTensor_smul_right`, `Elasticity.isSymm_acousticTensor`,
  `Elasticity.dotProduct_mulVec_acousticTensor`,
  `Elasticity.acousticTensor_isotropicElasticity_apply`,
  `Elasticity.dotProduct_mulVec_acousticTensor_isotropicElasticity`,
  `Elasticity.posDef_acousticTensor_isotropicElasticity`,
  `Elasticity.det_acousticTensor_isotropicElasticity_pos`,
  `Elasticity.exists_posDef_acousticTensor_fin_three`,
  `Elasticity.exists_not_posDef_acousticTensor_fin_three`.

## References

* I. B. C. M. Rocha, P. Kerfriden, F. P. van der Meer, *Machine learning of evolving
  physics-based material models for multiscale solid mechanics*, arXiv:2301.13547 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Principal and Deviatoric Tensor Invariants -/

section PrincipalInvariants

variable {ι : Type*} [Fintype ι]

/-- First principal invariant $I_1(A) = \mathrm{tr}(A)$ of a square real matrix `A`. -/
def tensorInvariant1 (A : Matrix ι ι ℝ) : ℝ := A.trace

theorem tensorInvariant1_def (A : Matrix ι ι ℝ) : tensorInvariant1 A = A.trace := rfl

@[simp, grind =]
theorem tensorInvariant1_zero : tensorInvariant1 (0 : Matrix ι ι ℝ) = 0 := by
  simp [tensorInvariant1_def]

@[simp, grind =]
theorem tensorInvariant1_one [DecidableEq ι] :
    tensorInvariant1 (1 : Matrix ι ι ℝ) = (Fintype.card ι : ℝ) := by
  simp [tensorInvariant1_def]

@[simp, grind =]
theorem tensorInvariant1_add (A B : Matrix ι ι ℝ) :
    tensorInvariant1 (A + B) = tensorInvariant1 A + tensorInvariant1 B := by
  simp [tensorInvariant1_def]

@[simp, grind =]
theorem tensorInvariant1_sub (A B : Matrix ι ι ℝ) :
    tensorInvariant1 (A - B) = tensorInvariant1 A - tensorInvariant1 B := by
  simp [tensorInvariant1_def]

@[simp, grind =]
theorem tensorInvariant1_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    tensorInvariant1 (c • A) = c * tensorInvariant1 A := by
  simp [tensorInvariant1_def]

@[simp, grind =]
theorem tensorInvariant1_transpose (A : Matrix ι ι ℝ) :
    tensorInvariant1 Aᵀ = tensorInvariant1 A := by
  simp [tensorInvariant1_def]

/-- Second principal invariant $I_2(A) = \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2))$. -/
noncomputable def tensorInvariant2 (A : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (A.trace ^ 2 - (A * A).trace)

theorem tensorInvariant2_def (A : Matrix ι ι ℝ) :
    tensorInvariant2 A = (1 / 2 : ℝ) * (A.trace ^ 2 - (A * A).trace) := rfl

@[simp, grind =]
theorem tensorInvariant2_zero : tensorInvariant2 (0 : Matrix ι ι ℝ) = 0 := by
  simp [tensorInvariant2_def]

@[simp, grind =]
theorem tensorInvariant2_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    tensorInvariant2 (c • A) = c ^ 2 * tensorInvariant2 A := by
  simp only [tensorInvariant2_def, trace_smul, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
  ring

@[simp, grind =]
theorem tensorInvariant2_transpose (A : Matrix ι ι ℝ) :
    tensorInvariant2 Aᵀ = tensorInvariant2 A := by
  rw [tensorInvariant2_def, tensorInvariant2_def, trace_transpose, ← transpose_mul,
    trace_transpose]

/-- Orthogonal similarity preserves symmetry. -/
theorem isSymm_conj_orthogonal {Q A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (Q * A * Qᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

end PrincipalInvariants

section TensorInvariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second deviatoric invariant $J_2(A) = \frac{1}{2} \mathrm{tr}(\mathrm{dev}(A)^2)$. -/
noncomputable def deviatoricInvariant2 (A : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deviatoric A * deviatoric A).trace

theorem deviatoricInvariant2_def (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 A = (1 / 2 : ℝ) * (deviatoric A * deviatoric A).trace := rfl

@[simp, grind =]
theorem deviatoricInvariant2_zero : deviatoricInvariant2 (0 : Matrix ι ι ℝ) = 0 := by
  simp [deviatoricInvariant2_def]

@[simp, grind =]
theorem deviatoricInvariant2_one [Nonempty ι] :
    deviatoricInvariant2 (1 : Matrix ι ι ℝ) = 0 := by
  simp [deviatoricInvariant2_def]

@[simp, grind =]
theorem deviatoricInvariant2_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 (c • A) = c ^ 2 * deviatoricInvariant2 A := by
  simp only [deviatoricInvariant2_def, deviatoric_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  ring

@[simp, grind =]
theorem deviatoricInvariant2_neg (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 (-A) = deviatoricInvariant2 A := by
  simpa only [neg_one_smul, neg_one_sq, one_mul] using deviatoricInvariant2_smul (-1) A

@[simp, grind =]
theorem deviatoricInvariant2_transpose (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 Aᵀ = deviatoricInvariant2 A := by
  rw [deviatoricInvariant2_def, deviatoricInvariant2_def, deviatoric_transpose, ← transpose_mul,
    trace_transpose]

/-- Adding a scalar multiple of the identity matrix leaves `deviatoric` unchanged. -/
theorem deviatoric_add_smul_one [Nonempty ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    deviatoric (A + c • (1 : Matrix ι ι ℝ)) = deviatoric A := by
  rw [deviatoric_add, deviatoric_smul, deviatoric_one, smul_zero, add_zero]

/-- Adding a scalar multiple of the identity matrix leaves $J_2$ unchanged. -/
theorem deviatoricInvariant2_add_smul_one [Nonempty ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    deviatoricInvariant2 (A + c • (1 : Matrix ι ι ℝ)) = deviatoricInvariant2 A := by
  rw [deviatoricInvariant2_def, deviatoric_add_smul_one, deviatoricInvariant2_def]

/-- For a symmetric matrix `A`, `tr(A * A) = ‖A‖_F ^ 2`. -/
theorem trace_mul_self_eq_frobenius_norm_sq {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (A * A).trace = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- For a symmetric matrix `A`, $J_2(A) = \frac{1}{2} \|\mathrm{dev}(A)\|_{\mathrm{F}}^2$. -/
theorem deviatoricInvariant2_eq_half_frobenius_norm_sq {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    deviatoricInvariant2 A = (1 / 2 : ℝ) * ‖deviatoric A‖ ^ 2 := by
  rw [deviatoricInvariant2_def, trace_mul_self_eq_frobenius_norm_sq (isSymm_deviatoric hA)]

/-- Nonnegativity of $J_2(A)$ for every symmetric matrix `A`. -/
theorem deviatoricInvariant2_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    0 ≤ deviatoricInvariant2 A := by
  rw [deviatoricInvariant2_eq_half_frobenius_norm_sq hA]
  positivity

/-- For a symmetric matrix `A`, $J_2(A) = 0$ iff `deviatoric A = 0`. -/
theorem deviatoricInvariant2_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    deviatoricInvariant2 A = 0 ↔ deviatoric A = 0 := by
  rw [deviatoricInvariant2_eq_half_frobenius_norm_sq hA]
  simp

/-- On a nonempty index type, a symmetric matrix has $J_2(A) = 0$ iff it is a scalar multiple of the
identity matrix. -/
theorem deviatoricInvariant2_eq_zero_iff_exists_smul_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    deviatoricInvariant2 A = 0 ↔ ∃ c : ℝ, A = c • (1 : Matrix ι ι ℝ) := by
  rw [deviatoricInvariant2_eq_zero_iff hA]
  constructor
  · intro h
    refine ⟨(Fintype.card ι : ℝ)⁻¹ * A.trace, ?_⟩
    have hsub : A - ((Fintype.card ι : ℝ)⁻¹ * A.trace) • (1 : Matrix ι ι ℝ) = 0 := by
      simpa only [deviatoric_def, smul_smul] using h
    exact sub_eq_zero.mp hsub
  · rintro ⟨c, rfl⟩
    rw [deviatoric_smul, deviatoric_one, smul_zero]

/-- Exact dimension-$d$ identity expressing $J_2(A)$ in terms of $I_1(A)$ and $I_2(A)$:
$J_2(A) = \frac{d - 1}{2 d} I_1(A)^2 - I_2(A)$. -/
theorem deviatoricInvariant2_eq_invariants [Nonempty ι] (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 A =
      (((Fintype.card ι : ℝ) - 1) / (2 * (Fintype.card ι : ℝ))) * tensorInvariant1 A ^ 2 -
        tensorInvariant2 A := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deviatoricInvariant2_def, deviatoric_def, tensorInvariant1_def, tensorInvariant2_def]
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹ * A.trace
  have hmul :
      (A - (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ)) *
        (A - (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ)) =
      A * A - (2 * c) • A + (c ^ 2) • (1 : Matrix ι ι ℝ) := by
    have hsm : (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ) = c • (1 : Matrix ι ι ℝ) := by
      rw [smul_smul]
    rw [hsm, sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, trace_add, trace_sub, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  dsimp only [c]
  field_simp [hd]
  ring

/-- In three dimensions (`Fin 3`), $J_2(A) = \frac{1}{3} I_1(A)^2 - I_2(A)$. -/
theorem deviatoricInvariant2_fin_three_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoricInvariant2 A = (1 / 3 : ℝ) * tensorInvariant1 A ^ 2 - tensorInvariant2 A := by
  rw [deviatoricInvariant2_eq_invariants]
  norm_num

/-- In three dimensions (`Fin 3`), the von Mises equivalent stress $\sqrt{3 J_2(A)}$ equals
$\sqrt{3 / 2} \, \|\mathrm{dev}(A)\|_{\mathrm{F}}$ for symmetric `A`. -/
theorem sqrt_three_mul_deviatoricInvariant2_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Real.sqrt (3 * deviatoricInvariant2 A) = Real.sqrt (3 / 2) * ‖deviatoric A‖ := by
  rw [deviatoricInvariant2_eq_half_frobenius_norm_sq hA]
  have hmul : (3 : ℝ) * ((1 / 2 : ℝ) * ‖deviatoric A‖ ^ 2) = (3 / 2 : ℝ) * ‖deviatoric A‖ ^ 2 := by
    ring
  rw [hmul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

private lemma orthogonal_transpose_mul_self {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hQ)

private lemma orthogonal_mul_transpose_self {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp hQ)

/-- Orthogonal similarity commutes with taking the deviatoric part. -/
theorem deviatoric_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) :
    deviatoric (Q * A * Qᵀ) = Q * deviatoric A * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose_self hQ
  have hQQt : Qᵀ * Q = 1 := orthogonal_transpose_mul_self hQ
  have htr : (Q * A * Qᵀ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]
  rw [deviatoric_def, deviatoric_def, htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Orthogonal frame invariance of $I_1$: $I_1(Q A Q^\top) = I_1(A)$. -/
theorem tensorInvariant1_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) :
    tensorInvariant1 (Q * A * Qᵀ) = tensorInvariant1 A := by
  rw [tensorInvariant1_def, tensorInvariant1_def, Matrix.trace_mul_cycle,
    orthogonal_transpose_mul_self hQ, Matrix.one_mul]

/-- Orthogonal frame invariance of $I_2$: $I_2(Q A Q^\top) = I_2(A)$. -/
theorem tensorInvariant2_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) :
    tensorInvariant2 (Q * A * Qᵀ) = tensorInvariant2 A := by
  have hQQt : Qᵀ * Q = 1 := orthogonal_transpose_mul_self hQ
  have htr1 : (Q * A * Qᵀ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]
  have hsq : (Q * A * Qᵀ) * (Q * A * Qᵀ) = Q * (A * A) * Qᵀ := by
    calc (Q * A * Qᵀ) * (Q * A * Qᵀ)
        = Q * A * (Qᵀ * Q) * A * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * A * 1 * A * Qᵀ := by rw [hQQt]
      _ = Q * (A * A) * Qᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr2 : ((Q * A * Qᵀ) * (Q * A * Qᵀ)).trace = (A * A).trace := by
    rw [hsq, Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]
  rw [tensorInvariant2_def, tensorInvariant2_def, htr1, htr2]

/-- Orthogonal frame invariance of $J_2$: $J_2(Q A Q^\top) = J_2(A)$. -/
theorem deviatoricInvariant2_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    deviatoricInvariant2 (Q * A * Qᵀ) = deviatoricInvariant2 A := by
  have hQQt : Qᵀ * Q = 1 := orthogonal_transpose_mul_self hQ
  rw [deviatoricInvariant2_def, deviatoricInvariant2_def, deviatoric_conj_orthogonal hQ]
  have hsq :
      (Q * deviatoric A * Qᵀ) * (Q * deviatoric A * Qᵀ) =
        Q * (deviatoric A * deviatoric A) * Qᵀ := by
    calc (Q * deviatoric A * Qᵀ) * (Q * deviatoric A * Qᵀ)
        = Q * deviatoric A * (Qᵀ * Q) * deviatoric A * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * deviatoric A * 1 * deviatoric A * Qᵀ := by rw [hQQt]
      _ = Q * (deviatoric A * deviatoric A) * Qᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]

/-- Orthogonal conjugation preserves the Frobenius norm of any real square matrix. -/
theorem frobenius_norm_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) :
    ‖Q * A * Qᵀ‖ = ‖A‖ := by
  have hQQt : Qᵀ * Q = 1 := orthogonal_transpose_mul_self hQ
  have hsq : ‖Q * A * Qᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
    have hmul : (Q * A * Qᵀ)ᵀ * (Q * A * Qᵀ) = Q * (Aᵀ * A) * Qᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc Q * (Aᵀ * Qᵀ) * (Q * A * Qᵀ)
          = Q * Aᵀ * (Qᵀ * Q) * A * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * Aᵀ * 1 * A * Qᵀ := by rw [hQQt]
        _ = Q * (Aᵀ * A) * Qᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end TensorInvariants

/-! ### 2. Isotropic Frame Equivariance and 3D Elasticity Tensor Formula -/

section IsotropicFrameInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal frame equivariance of any isotropic fourth-order tensor on symmetric matrices:
$(a \mathcal{J} + b \mathcal{K}) : (Q A Q^\top) =
Q ((a \mathcal{J} + b \mathcal{K}) : A) Q^\top$. -/
theorem applyMatrix_isotropicTensor_conj_orthogonal (a b : ℝ) {Q A : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hA : A.IsSymm) :
    applyMatrix (isotropicTensor a b) (Q * A * Qᵀ) =
      Q * applyMatrix (isotropicTensor a b) A * Qᵀ := by
  have hsym : (Q * A * Qᵀ).IsSymm := isSymm_conj_orthogonal hA
  have htr : (Q * A * Qᵀ).trace = A.trace := tensorInvariant1_conj_orthogonal hQ A
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose_self hQ
  rw [applyMatrix_isotropicTensor_of_isSymm a b hsym,
    applyMatrix_isotropicTensor_of_isSymm a b hA, htr, deviatoric_conj_orthogonal hQ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Orthogonal frame equivariance of isotropic linear elasticity on symmetric matrices. -/
theorem applyMatrix_isotropicElasticity_conj_orthogonal (K G : ℝ) {Q A : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hA : A.IsSymm) :
    applyMatrix (isotropicElasticity K G) (Q * A * Qᵀ) =
      Q * applyMatrix (isotropicElasticity K G) A * Qᵀ := by
  rw [isotropicElasticity_def]
  exact applyMatrix_isotropicTensor_conj_orthogonal ((Fintype.card ι : ℝ) * K) (2 * G) hQ hA

/-- Explicit component formula for `isotropicElasticity K G` in dimension `d`:
$D_{ijkl} = G(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk}) +
(K - \frac{2}{d} G)\delta_{ij}\delta_{kl}$. -/
theorem isotropicElasticity_apply [Nonempty ι] (K G : ℝ) (i j k l : ι) :
    (isotropicElasticity K G : FourthOrderTensor ι) i j k l =
      G * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
          (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k) +
        (K - (2 : ℝ) / (Fintype.card ι : ℝ) * G) *
          ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [isotropicElasticity_def, isotropicTensor_apply, deviatoricProjector_apply,
    symmIdentity_apply, sphericalProjector_apply]
  field_simp [hd]
  ring

/-- Three-dimensional component formula for `isotropicElasticity K G`:
$D_{ijkl} = G(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk}) +
(K - \frac{2}{3} G)\delta_{ij}\delta_{kl}$. -/
theorem isotropicElasticity_fin_three_apply (K G : ℝ) (i j k l : Fin 3) :
    (isotropicElasticity K G : FourthOrderTensor (Fin 3)) i j k l =
      G * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
        (K - (2 / 3 : ℝ) * G) *
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using isotropicElasticity_apply K G i j k l

/-- Action of `isotropicElasticity K G` on a symmetric strain tensor `ε`:
$\mathcal{L}(K, G) : \varepsilon = K (\mathrm{tr}\,\varepsilon) I +
2 G \,\mathrm{dev}(\varepsilon)$. -/
theorem isotropicElasticity_apply_symm_eq [Nonempty ι] (K G : ℝ) {ε : Matrix ι ι ℝ}
    (hε : ε.IsSymm) :
    applyMatrix (isotropicElasticity K G) ε =
      (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * G) • deviatoric ε := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isotropicElasticity_def, applyMatrix_isotropicTensor_of_isSymm _ _ hε]
  congr 2
  field_simp [hd]

/-- Quadratic elastic strain energy pairing for isotropic linear elasticity:
$\langle \varepsilon, \mathcal{L}(K, G) : \varepsilon \rangle_{\mathrm{F}}
  = K (\mathrm{tr}\,\varepsilon)^2 + 2 G \|\mathrm{dev}(\varepsilon)\|_{\mathrm{F}}^2$. -/
theorem frobenius_inner_isotropicElasticity_symm [Nonempty ι] (K G : ℝ) {ε : Matrix ι ι ℝ}
    (hε : ε.IsSymm) :
    ⟪ε, applyMatrix (isotropicElasticity K G) ε⟫_ℝ =
      K * ε.trace ^ 2 + 2 * G * ‖deviatoric ε‖ ^ 2 := by
  rw [isotropicElasticity_apply_symm_eq K G hε, inner_add_right]
  have h1 : ⟪ε, (K * ε.trace) • (1 : Matrix ι ι ℝ)⟫_ℝ = K * ε.trace ^ 2 := by
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]
    ring
  have h2 : ⟪ε, (2 * G) • deviatoric ε⟫_ℝ = 2 * G * ‖deviatoric ε‖ ^ 2 := by
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      frobenius_inner_deviatoric_right, real_inner_self_eq_norm_sq]
  rw [h1, h2]

/-- Strict positive definiteness of `isotropicElasticity K G` on nonzero symmetric matrices whenever
`0 < K` and `0 < G`. -/
theorem frobenius_inner_isotropicElasticity_pos [Nonempty ι] {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {ε : Matrix ι ι ℝ} (hε : ε.IsSymm) (hne : ε ≠ 0) :
    0 < ⟪ε, applyMatrix (isotropicElasticity K G) ε⟫_ℝ := by
  rw [frobenius_inner_isotropicElasticity_symm K G hε]
  have hnorm_pos : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [frobenius_norm_sq_eq_trace_add_deviatoric] at hnorm_pos
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr_nn : 0 ≤ ε.trace ^ 2 := sq_nonneg _
  have hdev_nn : 0 ≤ ‖deviatoric ε‖ ^ 2 := sq_nonneg _
  by_cases htr : ε.trace = 0
  · rw [htr, sq, mul_zero, mul_zero, zero_add] at hnorm_pos
    rw [htr, sq, mul_zero, mul_zero, zero_add]
    exact mul_pos (by linarith) hnorm_pos
  · have htr_pos : 0 < ε.trace ^ 2 := sq_pos_of_ne_zero htr
    have h1 : 0 < K * ε.trace ^ 2 := mul_pos hK htr_pos
    have h2 : 0 ≤ 2 * G * ‖deviatoric ε‖ ^ 2 := mul_nonneg (by linarith) hdev_nn
    linarith

/-- Bulk modulus $K = E / (3 (1 - 2 \nu))$ in three-dimensional isotropic elasticity. -/
noncomputable def bulkModulus (E ν : ℝ) : ℝ := E / (3 * (1 - 2 * ν))

theorem bulkModulus_def (E ν : ℝ) : bulkModulus E ν = E / (3 * (1 - 2 * ν)) := rfl

/-- Positivity of `bulkModulus E ν` for $E > 0$ and $\nu < 1/2$. -/
theorem bulkModulus_pos {E ν : ℝ} (hE : 0 < E) (hν : ν < 1 / 2) : 0 < bulkModulus E ν := by
  rw [bulkModulus_def]
  exact div_pos hE (by linarith)

/-- Exact Lamé-modulus relation $K - \frac{2}{3} G = \frac{E \nu}{(1 + \nu)(1 - 2 \nu)}$ for
3D isotropic linear elasticity. -/
theorem bulkModulus_sub_two_thirds_shear (E ν : ℝ) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    bulkModulus E ν - (2 / 3 : ℝ) * (E / (2 * (1 + ν))) =
      E * ν / ((1 + ν) * (1 - 2 * ν)) := by
  rw [bulkModulus_def]
  field_simp [hν1, hν2]
  ring

end IsotropicFrameInvariance

/-! ### 3. Acoustic Tensor and Legendre–Hadamard Ellipticity -/

section AcousticTensor

variable {ι : Type*} [Fintype ι]

/-- The acoustic tensor $Q(D, n)_{ik} = \sum_{j,l} n_j D_{ijkl} n_l$ associated to a fourth-order
stiffness/tangent tensor $D$ and unit or arbitrary wave-normal vector $n : \iota \to \mathbb{R}$. -/
def acousticTensor (D : FourthOrderTensor ι) (n : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ ∑ j : ι, ∑ l : ι, n j * D i j k l * n l

theorem acousticTensor_def (D : FourthOrderTensor ι) (n : ι → ℝ) :
    acousticTensor D n = Matrix.of fun i k ↦ ∑ j : ι, ∑ l : ι, n j * D i j k l * n l := rfl

@[simp, grind =]
theorem acousticTensor_apply (D : FourthOrderTensor ι) (n : ι → ℝ) (i k : ι) :
    acousticTensor D n i k = ∑ j : ι, ∑ l : ι, n j * D i j k l * n l := rfl

@[simp, grind =]
theorem acousticTensor_zero_left (n : ι → ℝ) :
    acousticTensor (0 : FourthOrderTensor ι) n = 0 := by
  ext i k; simp

@[simp, grind =]
theorem acousticTensor_zero_right (D : FourthOrderTensor ι) :
    acousticTensor D (0 : ι → ℝ) = 0 := by
  ext i k; simp

theorem acousticTensor_add_left (D₁ D₂ : FourthOrderTensor ι) (n : ι → ℝ) :
    acousticTensor (D₁ + D₂) n = acousticTensor D₁ n + acousticTensor D₂ n := by
  ext i k
  simp only [acousticTensor_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem acousticTensor_sub_left (D₁ D₂ : FourthOrderTensor ι) (n : ι → ℝ) :
    acousticTensor (D₁ - D₂) n = acousticTensor D₁ n - acousticTensor D₂ n := by
  ext i k
  simp only [acousticTensor_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

theorem acousticTensor_smul_left (c : ℝ) (D : FourthOrderTensor ι) (n : ι → ℝ) :
    acousticTensor (c • D) n = c • acousticTensor D n := by
  ext i k
  simp only [acousticTensor_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem acousticTensor_smul_right (D : FourthOrderTensor ι) (c : ℝ) (n : ι → ℝ) :
    acousticTensor D (c • n) = (c ^ 2) • acousticTensor D n := by
  ext i k
  simp only [acousticTensor_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- If `D` has major symmetry, then the acoustic tensor `acousticTensor D n` is symmetric. -/
theorem isSymm_acousticTensor {D : FourthOrderTensor ι} (hD : HasMajorSymm D) (n : ι → ℝ) :
    (acousticTensor D n).IsSymm := by
  ext i k
  simp only [transpose_apply, acousticTensor_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hasMajorSymm_iff.mp hD i j k l]
  ring

/-- Rank-one quadratic form identity (Legendre–Hadamard form):
$v^\top Q(D, n) v = \langle v \otimes n, D : (v \otimes n) \rangle_{\mathrm{F}}$. -/
theorem dotProduct_mulVec_acousticTensor (D : FourthOrderTensor ι) (n v : ι → ℝ) :
    dotProduct v ((acousticTensor D n).mulVec v) =
      ⟪Matrix.of fun i j ↦ v i * n j, applyMatrix D (Matrix.of fun k l ↦ v k * n l)⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, acousticTensor_apply, frobenius_real_inner_eq_sum_mul,
    applyMatrix_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι, v i * (n j * D i j k l * n l * v k)
      = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, v i * (n j * D i j k l * n l * v k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, v i * n j * (D i j k l * (v k * n l)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Closed-form acoustic tensor of isotropic linear elasticity `isotropicElasticity K G`:
$Q(\mathcal{L}(K, G), n)_{ik} = G \|n\|_2^2 \delta_{ik} + (K + (1 - \frac{2}{d}) G) n_i n_k$. -/
theorem acousticTensor_isotropicElasticity_apply [DecidableEq ι] [Nonempty ι] (K G : ℝ)
    (n : ι → ℝ) (i k : ι) :
    acousticTensor (isotropicElasticity K G) n i k =
      G * dotProduct n n * (1 : Matrix ι ι ℝ) i k +
        (K + (1 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G) * (n i * n k) := by
  simp only [acousticTensor_apply, isotropicElasticity_apply]
  have hsplit :
      ∑ j : ι, ∑ l : ι, n j *
          (G * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
              (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k) +
            (K - 2 / (Fintype.card ι : ℝ) * G) *
              ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l)) * n l =
        G * (1 : Matrix ι ι ℝ) i k *
            (∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) j l * (n j * n l)) +
          G * (∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k * (n j * n l)) +
          (K - 2 / (Fintype.card ι : ℝ) * G) *
            (∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l * (n j * n l)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : ∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) j l * (n j * n l) = dotProduct n n := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Matrix.one_apply_ne (Ne.symm hlj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 :
      ∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k * (n j * n l) =
        n i * n k := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro l _ hli; simp [Matrix.one_apply_ne (Ne.symm hli)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hjk
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.one_apply_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h3 :
      ∑ j : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l * (n j * n l) =
        n i * n k := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Matrix.one_apply_ne (Ne.symm hlk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hji
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsplit, h1, h2, h3]
  ring

/-- Quadratic form of the isotropic elastic acoustic tensor:
$v^\top Q(\mathcal{L}(K, G), n) v = G \|n\|_2^2 \|v\|_2^2 +
(K + (1 - \frac{2}{d}) G) (n \cdot v)^2$. -/
theorem dotProduct_mulVec_acousticTensor_isotropicElasticity [DecidableEq ι] [Nonempty ι]
    (K G : ℝ) (n v : ι → ℝ) :
    dotProduct v ((acousticTensor (isotropicElasticity K G) n).mulVec v) =
      G * dotProduct n n * dotProduct v v +
        (K + (1 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G) * dotProduct n v ^ 2 := by
  set c : ℝ := K + (1 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G
  set nn : ℝ := dotProduct n n
  have hterm :
      dotProduct v ((acousticTensor (isotropicElasticity K G) n).mulVec v) =
        (∑ i : ι, ∑ k : ι, v i * (G * nn * (1 : Matrix ι ι ℝ) i k * v k)) +
          ∑ i : ι, ∑ k : ι, v i * (c * (n i * n k) * v k) := by
    rw [← Finset.sum_add_distrib]
    change ∑ i : ι, v i * (∑ k : ι, acousticTensor (isotropicElasticity K G) n i k * v k) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [acousticTensor_isotropicElasticity_apply]
    change v i * ((G * nn * (1 : Matrix ι ι ℝ) i k + c * (n i * n k)) * v k) = _
    ring
  have h1 :
      ∑ i : ι, ∑ k : ι, v i * (G * nn * (1 : Matrix ι ι ℝ) i k * v k) =
        G * nn * dotProduct v v := by
    change ∑ i : ι, ∑ k : ι, v i * (G * nn * (1 : Matrix ι ι ℝ) i k * v k) =
      G * nn * ∑ i : ι, v i * v i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, mul_one]; ring
    · intro k _ hki; simp [Matrix.one_apply_ne (Ne.symm hki)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 :
      ∑ i : ι, ∑ k : ι, v i * (c * (n i * n k) * v k) = c * dotProduct n v ^ 2 := by
    change ∑ i : ι, ∑ k : ι, v i * (c * (n i * n k) * v k) = c * (∑ x : ι, n x * v x) ^ 2
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hterm, h1, h2]

private lemma dotProduct_self_pos_aux {v : ι → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

private lemma sq_dotProduct_le_mul_self (n v : ι → ℝ) :
    dotProduct n v ^ 2 ≤ dotProduct n n * dotProduct v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n v
  simpa only [dotProduct, sq] using h

/-- Strong ellipticity (positive definiteness of the acoustic tensor) of isotropic linear
elasticity for any nonzero normal `n`, whenever `G > 0` and the P-wave modulus
$K + (2 - \frac{2}{d}) G > 0$ (which holds in particular for $K > 0, G > 0$). -/
theorem posDef_acousticTensor_isotropicElasticity [DecidableEq ι] [Nonempty ι] {K G : ℝ}
    (hG : 0 < G) (hP : 0 < K + (2 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G)
    {n : ι → ℝ} (hn : n ≠ 0) :
    (acousticTensor (isotropicElasticity K G) n).PosDef := by
  have hmaj : HasMajorSymm (isotropicElasticity K G : FourthOrderTensor ι) := by
    rw [isotropicElasticity_def]
    exact hasMajorSymm_isotropicTensor _ _
  have hsymm : (acousticTensor (isotropicElasticity K G) n).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_acousticTensor hmaj n).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_acousticTensor_isotropicElasticity]
  have hnn : 0 < dotProduct n n := dotProduct_self_pos_aux hn
  have hvv : 0 < dotProduct v v := dotProduct_self_pos_aux hv
  set c : ℝ := K + (1 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G
  by_cases hc : 0 ≤ c
  · have h1 : 0 < G * dotProduct n n * dotProduct v v := mul_pos (mul_pos hG hnn) hvv
    have h2 : 0 ≤ c * dotProduct n v ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  · push Not at hc
    have hcs : dotProduct n v ^ 2 ≤ dotProduct n n * dotProduct v v :=
      sq_dotProduct_le_mul_self n v
    have hmul : c * (dotProduct n n * dotProduct v v) ≤ c * dotProduct n v ^ 2 :=
      mul_le_mul_of_nonpos_left hcs hc.le
    have hGc : 0 < G + c := by dsimp only [c]; linarith
    have hpos : 0 < (G + c) * (dotProduct n n * dotProduct v v) :=
      mul_pos hGc (mul_pos hnn hvv)
    linarith

/-- Positive determinant of the isotropic elastic acoustic tensor whenever `G > 0` and
$K + (2 - \frac{2}{d}) G > 0$. -/
theorem det_acousticTensor_isotropicElasticity_pos [DecidableEq ι] [Nonempty ι] {K G : ℝ}
    (hG : 0 < G) (hP : 0 < K + (2 - (2 : ℝ) / (Fintype.card ι : ℝ)) * G)
    {n : ι → ℝ} (hn : n ≠ 0) :
    0 < (acousticTensor (isotropicElasticity K G) n).det :=
  (posDef_acousticTensor_isotropicElasticity hG hP hn).det_pos

/-- Three-dimensional specialization: for $K > 0$, $G > 0$, and $n \ne 0$, the acoustic tensor of
3D isotropic linear elasticity is positive definite and has strictly positive determinant. -/
theorem det_acousticTensor_isotropicElasticity_fin_three_pos {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    0 < (acousticTensor (isotropicElasticity K G) n).det := by
  refine det_acousticTensor_isotropicElasticity_pos hG ?_ hn
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

/-! #### Positive and Negative Witnesses on `Fin 3` -/

/-- Non-vacuity witness: on `Fin 3`, the standard elastic stiffness `isotropicElasticity 2 1` has
a positive-definite acoustic tensor with strictly positive determinant along `![1, 0, 0]`. -/
theorem exists_posDef_acousticTensor_fin_three :
    ∃ (D : FourthOrderTensor (Fin 3)) (n : Fin 3 → ℝ),
      n ≠ 0 ∧ (acousticTensor D n).PosDef ∧ 0 < (acousticTensor D n).det := by
  let n : Fin 3 → ℝ := ![1, 0, 0]
  have hn : n ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [n] at h0
  have hP : 0 < (2 : ℝ) + (2 - (2 : ℝ) / (Fintype.card (Fin 3) : ℝ)) * 1 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hpd := posDef_acousticTensor_isotropicElasticity (ι := Fin 3) (K := 2) (G := 1)
    (by norm_num) hP hn
  exact ⟨isotropicElasticity 2 1, n, hn, hpd, hpd.det_pos⟩

/-- Non-tautology witness: a non-elliptic tensor (`-isotropicElasticity 2 1`) has a strictly
negative acoustic tensor determinant along `![1, 0, 0]` in `Fin 3` (hence is not positive
definite). -/
theorem exists_not_posDef_acousticTensor_fin_three :
    ∃ (D : FourthOrderTensor (Fin 3)) (n : Fin 3 → ℝ),
      n ≠ 0 ∧ (acousticTensor D n).det < 0 ∧ ¬ (acousticTensor D n).PosDef := by
  let n : Fin 3 → ℝ := ![1, 0, 0]
  have hn : n ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [n] at h0
  let D : FourthOrderTensor (Fin 3) := (-1 : ℝ) • isotropicElasticity 2 1
  have hpos := det_acousticTensor_isotropicElasticity_fin_three_pos (K := 2) (G := 1)
    (by norm_num) (by norm_num) hn
  have hdet : (acousticTensor D n).det < 0 := by
    change (acousticTensor ((-1 : ℝ) • isotropicElasticity 2 1) n).det < 0
    rw [acousticTensor_smul_left, Matrix.det_smul, Fintype.card_fin]
    linarith
  exact ⟨D, n, hn, hdet, fun hpd ↦ by linarith [hpd.det_pos]⟩

end AcousticTensor

end Elasticity
