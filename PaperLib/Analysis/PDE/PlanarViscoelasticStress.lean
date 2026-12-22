module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Planar Viscoelastic Stress Algebra and Interface Jump Relations

Domain-agnostic infrastructure on `EuclideanSpace ℝ (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℝ`:
1. **Planar symmetric strain & isotropic stress**: `symmStrainMat`, `matDiv2`, `matCurl2`
   ($A_{10} - A_{01}$), `isotropicStressMat`, `effectiveViscousFlux`, and Frobenius/trace APIs.
2. **Interface Rankine–Hugoniot normal-stress continuity**: `jumpPair`, `avgPair`, orthonormal
   decomposition with `EuclideanSpace.rotQuarterFinTwoₗᵢ`, rank-one jump identities, exact jump
   formulas for `effectiveViscousFlux` and `μ * matCurl2 A`, isolated divergence/curl jumps, and
   the pointwise Frobenius norm bound `norm_sub_le_of_normalStress_eq`.
3. **Witnesses (under standard Lean axioms)**: continuous-viscosity continuity and viscosity-jump
   witnesses.

(2D whole-space Ladyzhenskaya and Gagliardo–Nirenberg $W^{1,2} \to L^p$ bounds live upstream in
`TauCeti.Analysis.Sobolev.Ladyzhenskaya` and `TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar`.)

## Main declarations
* `TauCeti.PDE.symmStrainMat`, `TauCeti.PDE.matDiv2`, `TauCeti.PDE.matCurl2`,
  `TauCeti.PDE.isotropicStressMat`, `TauCeti.PDE.effectiveViscousFlux`,
  `TauCeti.PDE.trace_symmStrainMat`, `TauCeti.PDE.frobeniusSq_symmStrainMat`.
* `TauCeti.PDE.jumpPair`, `TauCeti.PDE.avgPair`, `TauCeti.PDE.jumpPair_mul`,
  `TauCeti.PDE.euclideanFinTwo_eq_inner_rotQuarter_add_inner_self`,
  `TauCeti.PDE.effectiveViscousFlux_jump_of_normalStress_eq`,
  `TauCeti.PDE.mul_matCurl2_jump_of_normalStress_eq`,
  `TauCeti.PDE.matDiv2_jump_eq_of_normalStress_eq`,
  `TauCeti.PDE.matCurl2_jump_eq_of_normalStress_eq`, `TauCeti.PDE.norm_sub_le_of_normalStress_eq`.
* `TauCeti.PDE.effectiveViscousFlux_eq_and_matCurl2_eq_of_eq_viscosity`,
  `TauCeti.PDE.exists_effectiveViscousFlux_jump_ne_zero_of_eq_pressure`,
  `TauCeti.PDE.exists_matCurl2_jump_ne_zero_of_eq_pressure`.

## References

* Sagbo Marcel Zodji, *Discontinuous solutions for the Navier-Stokes equations with
  density-dependent viscosity*, arXiv:2312.07578 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Planar Symmetric Strain and Isotropic Stress Matrix Algebra -/
section PlanarStressAlgebra

/-- Symmetric strain tensor $D(A) = \frac{1}{2}(A + A^{\mathsf{T}})$ of $A \in M_2(\mathbb{R})$. -/
def symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem symmStrainMat_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat A = (1 / 2 : ℝ) • (A + Aᵀ) := rfl

@[simp, grind =] theorem symmStrainMat_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    symmStrainMat A i j = (1 / 2 : ℝ) * (A i j + A j i) := rfl

@[simp, grind =] theorem symmStrainMat_zero : symmStrainMat 0 = 0 := by ext i j; simp

@[simp, grind =] theorem symmStrainMat_one : symmStrainMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

@[simp, grind =] theorem symmStrainMat_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (symmStrainMat A)ᵀ = symmStrainMat A := by ext i j; simp [add_comm]

/-- The symmetric strain matrix `symmStrainMat A` is symmetric. -/
theorem isSymm_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) : (symmStrainMat A).IsSymm :=
  symmStrainMat_transpose A

@[simp, grind =] theorem symmStrainMat_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (A + B) = symmStrainMat A + symmStrainMat B := by ext i j; simp; ring

@[simp, grind =] theorem symmStrainMat_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (A - B) = symmStrainMat A - symmStrainMat B := by ext i j; simp; ring

@[simp, grind =] theorem symmStrainMat_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (c • A) = c • symmStrainMat A := by ext i j; simp; ring

@[simp, grind =] theorem symmStrainMat_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (-A) = -symmStrainMat A := by ext i j; simp; ring

/-- Any symmetric $2 \times 2$ matrix is fixed by `symmStrainMat`. -/
theorem symmStrainMat_eq_self_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    symmStrainMat A = A := by rw [symmStrainMat_def, hA.eq]; ext i j; simp; ring

@[simp, grind =] theorem symmStrainMat_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (symmStrainMat A) = symmStrainMat A :=
  symmStrainMat_eq_self_of_isSymm (isSymm_symmStrainMat A)

/-- Symmetric strain preserves the trace: $\mathrm{tr}(D(A)) = \mathrm{tr}(A)$. -/
@[simp, grind =] theorem trace_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (symmStrainMat A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, symmStrainMat_apply]; ring

/-- Matrix divergence $\mathrm{div}_2(A) = \mathrm{tr}(A) = A_{00} + A_{11}$. -/
def matDiv2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Matrix.trace A

theorem matDiv2_def (A : Matrix (Fin 2) (Fin 2) ℝ) : matDiv2 A = Matrix.trace A := rfl

theorem matDiv2_eq_add (A : Matrix (Fin 2) (Fin 2) ℝ) : matDiv2 A = A 0 0 + A 1 1 := by
  simp [matDiv2_def, Matrix.trace, Fin.sum_univ_two]

@[simp, grind =] theorem matDiv2_zero : matDiv2 0 = 0 := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_one : matDiv2 1 = 2 := by simp [matDiv2_eq_add]; norm_num

@[simp, grind =] theorem matDiv2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (A + B) = matDiv2 A + matDiv2 B := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (A - B) = matDiv2 A - matDiv2 B := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (c • A) = c * matDiv2 A := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (-A) = -matDiv2 A := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 Aᵀ = matDiv2 A := by simp [matDiv2_def]

@[simp, grind =] theorem matDiv2_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (symmStrainMat A) = matDiv2 A := trace_symmStrainMat A

/-- Scalar planar matrix curl $\mathrm{curl}_2(A) = A_{10} - A_{01}$ (matching planar vorticity
$\partial_0 u_1 - \partial_1 u_0$ when $A_{ij} = \partial_j u_i$). -/
def matCurl2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 1 0 - A 0 1

theorem matCurl2_def (A : Matrix (Fin 2) (Fin 2) ℝ) : matCurl2 A = A 1 0 - A 0 1 := rfl

@[simp, grind =] theorem matCurl2_zero : matCurl2 0 = 0 := by simp [matCurl2_def]

@[simp, grind =] theorem matCurl2_one : matCurl2 1 = 0 := by simp [matCurl2_def]

@[simp, grind =] theorem matCurl2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (A + B) = matCurl2 A + matCurl2 B := by
  simp only [matCurl2_def, Matrix.add_apply]; ring

@[simp, grind =] theorem matCurl2_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (A - B) = matCurl2 A - matCurl2 B := by
  simp only [matCurl2_def, Matrix.sub_apply]; ring

@[simp, grind =] theorem matCurl2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (c • A) = c * matCurl2 A := by
  simp only [matCurl2_def, Matrix.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem matCurl2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (-A) = -matCurl2 A := by simp only [matCurl2_def, Matrix.neg_apply]; ring

@[simp, grind =] theorem matCurl2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 Aᵀ = -matCurl2 A := by simp only [matCurl2_def, Matrix.transpose_apply]; ring

@[simp, grind =] theorem matCurl2_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (symmStrainMat A) = 0 := by simp only [matCurl2_def, symmStrainMat_apply]; ring

/-- A $2 \times 2$ real matrix is symmetric iff its scalar matrix curl vanishes. -/
theorem matCurl2_eq_zero_iff_isSymm (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 A = 0 ↔ A.IsSymm :=
  (sub_eq_zero).trans ⟨fun h ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [h],
    fun h ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq⟩

/-- Exact Frobenius identity for `symmStrainMat` and `matCurl2`. -/
theorem frobeniusSq_symmStrainMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖symmStrainMat A‖ ^ 2 = ‖A‖ ^ 2 - (1 / 2 : ℝ) * matCurl2 A ^ 2 := by
  rw [← Matrix.frobInner_self_eq_norm_sq, ← Matrix.frobInner_self_eq_norm_sq,
    Matrix.frobInner_self_fin_two, Matrix.frobInner_self_fin_two]
  simp only [symmStrainMat_apply, matCurl2_def]; ring

/-- Contraction bound for symmetric strain: $\|D(A)\|_{\mathrm{F}} \le \|A\|_{\mathrm{F}}$. -/
theorem norm_symmStrainMat_le (A : Matrix (Fin 2) (Fin 2) ℝ) : ‖symmStrainMat A‖ ≤ ‖A‖ :=
  le_of_sq_le_sq (by rw [frobeniusSq_symmStrainMat]; nlinarith [sq_nonneg (matCurl2 A)])
    (norm_nonneg A)

/-- Isotropic stress $\sigma(\mu, \lambda, p, D) = 2\mu D + (\lambda\,\mathrm{tr}(D) - p) I_2$. -/
def isotropicStressMat (μ lam pDev : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * μ) • D + (lam * Matrix.trace D - pDev) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem isotropicStressMat_def (μ lam pDev : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    isotropicStressMat μ lam pDev D =
      (2 * μ) • D + (lam * Matrix.trace D - pDev) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp, grind =] theorem isotropicStressMat_apply (μ lam pDev : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    isotropicStressMat μ lam pDev D i j =
      2 * μ * D i j + (lam * D.trace - pDev) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

@[simp, grind =] theorem isotropicStressMat_zero_mat (μ lam pDev : ℝ) :
    isotropicStressMat μ lam pDev 0 = (-pDev) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; simp

/-- The isotropic stress tensor is symmetric whenever the strain matrix $D$ is symmetric. -/
theorem isSymm_isotropicStressMat {μ lam pDev : ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsSymm) : (isotropicStressMat μ lam pDev D).IsSymm := by
  ext i j; have hij : D j i = D i j := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hD.eq
  simp only [Matrix.transpose_apply, isotropicStressMat_apply, hij, Matrix.one_apply, eq_comm]

/-- Trace of isotropic planar stress: $2((\mu + \lambda)\,\mathrm{tr}(D) - p)$. -/
theorem trace_isotropicStressMat (μ lam pDev : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (isotropicStressMat μ lam pDev D).trace = 2 * ((μ + lam) * D.trace - pDev) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, isotropicStressMat_apply,
    Matrix.one_apply_eq]; ring

/-- Effective viscous flux $F(\mu, \lambda, p, A) = (2\mu + \lambda)\,\mathrm{div}_2(A) - p$. -/
def effectiveViscousFlux (μ lam pDev : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (2 * μ + lam) * matDiv2 A - pDev

theorem effectiveViscousFlux_def (μ lam pDev : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    effectiveViscousFlux μ lam pDev A = (2 * μ + lam) * matDiv2 A - pDev := rfl
end PlanarStressAlgebra

/-! ### Section 2: Jump–Average Algebra and 2D Interface Rankine–Hugoniot Relations -/
section InterfaceJumpAlgebra

/-- Jump operator $\llbracket a \rrbracket = a_+ - a_-$ across an interface. -/
def jumpPair {α : Type*} [Sub α] (a_pos a_neg : α) : α := a_pos - a_neg

theorem jumpPair_def {α : Type*} [Sub α] (a_pos a_neg : α) :
    jumpPair a_pos a_neg = a_pos - a_neg := rfl

/-- Arithmetic average operator $\{\!\{a\}\!\} = \frac{1}{2}(a_+ + a_-)$ across an interface. -/
def avgPair {α : Type*} [Add α] [SMul ℝ α] (a_pos a_neg : α) : α := (1 / 2 : ℝ) • (a_pos + a_neg)

theorem avgPair_def {α : Type*} [Add α] [SMul ℝ α] (a_pos a_neg : α) :
    avgPair a_pos a_neg = (1 / 2 : ℝ) • (a_pos + a_neg) := rfl

@[simp, grind =] theorem jumpPair_self {α : Type*} [AddGroup α] (a : α) :
    jumpPair a a = 0 := sub_self a

@[simp, grind =] theorem avgPair_self {M : Type*} [AddCommGroup M] [Module ℝ M] (a : M) :
    avgPair a a = a := by rw [avgPair_def, ← two_smul ℝ a, smul_smul]; norm_num

@[simp, grind =] theorem jumpPair_add {α : Type*} [AddCommGroup α] (a_pos a_neg b_pos b_neg : α) :
    jumpPair (a_pos + b_pos) (a_neg + b_neg) = jumpPair a_pos a_neg + jumpPair b_pos b_neg := by
  simp only [jumpPair_def]; abel

@[simp, grind =] theorem jumpPair_sub {α : Type*} [AddCommGroup α] (a_pos a_neg b_pos b_neg : α) :
    jumpPair (a_pos - b_pos) (a_neg - b_neg) = jumpPair a_pos a_neg - jumpPair b_pos b_neg := by
  simp only [jumpPair_def]; abel

@[simp, grind =] theorem avgPair_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a_pos a_neg b_pos b_neg : M) :
    avgPair (a_pos + b_pos) (a_neg + b_neg) = avgPair a_pos a_neg + avgPair b_pos b_neg := by
  simp only [avgPair_def, ← smul_add]; congr 1; abel

@[simp, grind =] theorem avgPair_const_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : ℝ) (a_pos a_neg : M) : avgPair (c • a_pos) (c • a_neg) = c • avgPair a_pos a_neg := by
  rw [avgPair_def, avgPair_def, ← smul_add, smul_comm]

/-- Scalar jump product rule $\llbracket a b \rrbracket =
\{\!\{a\}\!\}\llbracket b \rrbracket + \llbracket a \rrbracket \{\!\{b\}\!\}$. -/
theorem jumpPair_mul (a_pos a_neg b_pos b_neg : ℝ) :
    jumpPair (a_pos * b_pos) (a_neg * b_neg) =
      avgPair a_pos a_neg * jumpPair b_pos b_neg + jumpPair a_pos a_neg * avgPair b_pos b_neg := by
  simp only [jumpPair_def, avgPair_def, smul_eq_mul]; ring

/-- Scalar-module jump product rule $\llbracket c \cdot v \rrbracket =
\{\!\{c\}\!\}\cdot \llbracket v \rrbracket + \llbracket c \rrbracket \cdot \{\!\{v\}\!\}$. -/
theorem jumpPair_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c_pos c_neg : ℝ) (v_pos v_neg : M) :
    jumpPair (c_pos • v_pos) (c_neg • v_neg) =
      avgPair c_pos c_neg • jumpPair v_pos v_neg + jumpPair c_pos c_neg • avgPair v_pos v_neg := by
  have h1 : (1 / 2 : ℝ) * (c_pos + c_neg) + (c_pos - c_neg) * (1 / 2 : ℝ) = c_pos := by ring
  have h2 : (1 / 2 : ℝ) * (c_pos + c_neg) - (c_pos - c_neg) * (1 / 2 : ℝ) = c_neg := by ring
  simp only [jumpPair_def, avgPair_def, smul_eq_mul]
  calc c_pos • v_pos - c_neg • v_neg
      = ((1 / 2 : ℝ) * (c_pos + c_neg) + (c_pos - c_neg) * (1 / 2 : ℝ)) • v_pos -
          ((1 / 2 : ℝ) * (c_pos + c_neg) - (c_pos - c_neg) * (1 / 2 : ℝ)) • v_neg := by rw [h1, h2]
    _ = ((1 / 2 : ℝ) * (c_pos + c_neg)) • (v_pos - v_neg) +
          (c_pos - c_neg) • ((1 / 2 : ℝ) • (v_pos + v_neg)) := by
          simp only [add_smul, sub_smul, smul_add, smul_sub, smul_smul]; abel

@[simp, grind =] theorem symmStrainMat_avgPair (A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (avgPair A_pos A_neg) =
      avgPair (symmStrainMat A_pos) (symmStrainMat A_neg) := by simp [avgPair_def]

@[simp, grind =] theorem matDiv2_avgPair (A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ) :
    matDiv2 (avgPair A_pos A_neg) = avgPair (matDiv2 A_pos) (matDiv2 A_neg) := by
  simp [avgPair_def, smul_eq_mul, mul_add]

@[simp, grind =] theorem matCurl2_avgPair (A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ) :
    matCurl2 (avgPair A_pos A_neg) = avgPair (matCurl2 A_pos) (matCurl2 A_neg) := by
  simp [avgPair_def, smul_eq_mul, mul_add]

private lemma norm_sq_eq_one_coords {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) hn
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h

/-- Orthonormal tangent–normal decomposition in $\mathbb{R}^2$ for unit $n$ and $\tau = J n$:
$a = \langle a, \tau \rangle \tau + \langle a, n \rangle n$. -/
theorem euclideanFinTwo_eq_inner_rotQuarter_add_inner_self
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (a : EuclideanSpace ℝ (Fin 2)) :
    a = ⟪a, EuclideanSpace.rotQuarterFinTwoₗᵢ n⟫_ℝ • EuclideanSpace.rotQuarterFinTwoₗᵢ n +
      ⟪a, n⟫_ℝ • n := by
  have hn2 := norm_sq_eq_one_coords hn; ext i; fin_cases i <;> dsimp <;>
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
      Fin.isValue]
  · linear_combination -a 0 * hn2
  · linear_combination -a 1 * hn2

/-- Divergence of a rank-one planar matrix $a \otimes n$ equals $\langle a, n \rangle$. -/
theorem matDiv2_rankOne_eq_inner (a n : EuclideanSpace ℝ (Fin 2)) :
    matDiv2 (Matrix.of fun i j ↦ a i * n j) = ⟪a, n⟫_ℝ := by
  rw [matDiv2_eq_add, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Scalar planar curl of $a \otimes n$ equals $\langle a, J n \rangle$. -/
theorem matCurl2_rankOne_eq_inner_rotQuarter (a n : EuclideanSpace ℝ (Fin 2)) :
    matCurl2 (Matrix.of fun i j ↦ a i * n j) = ⟪a, EuclideanSpace.rotQuarterFinTwoₗᵢ n⟫_ℝ := by
  rw [matCurl2_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]; ring

/-- Rank-one Frobenius identity $\|a \otimes n\|_{\mathrm{F}}^2 =
\mathrm{div}_2(a \otimes n)^2 + \mathrm{curl}_2(a \otimes n)^2$ for $n, a \in \mathbb{R}^2$. -/
theorem norm_sq_rankOne_eq_matDiv2_sq_add_matCurl2_sq (n a : EuclideanSpace ℝ (Fin 2)) :
    ‖(Matrix.of fun i j ↦ a i * n j : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 =
      matDiv2 (Matrix.of fun i j ↦ a i * n j) ^ 2 +
        matCurl2 (Matrix.of fun i j ↦ a i * n j) ^ 2 := by
  rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_fin_two, matDiv2_eq_add,
    matCurl2_def]; simp only [Matrix.of_apply]; ring

/-- For arbitrary $n, a \in \mathbb{R}^2$ and $\tau = J n$,
$D(a \otimes n) n = \langle a, n \rangle n + \frac{1}{2}\langle a, \tau \rangle \tau$. -/
theorem symmStrainMat_rankOne_mulVec (n a : EuclideanSpace ℝ (Fin 2)) :
    symmStrainMat (Matrix.of fun i j ↦ a i * n j) *ᵥ n.ofLp =
      ⟪a, n⟫_ℝ • n.ofLp + ((1 / 2 : ℝ) * ⟪a, EuclideanSpace.rotQuarterFinTwoₗᵢ n⟫_ℝ) •
        (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp := by
  ext i; fin_cases i <;> dsimp <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symmStrainMat_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
      Fin.isValue] <;> ring

/-- Normal traction identity at unit $n$:
$n \cdot (\sigma n) = F - 2\mu\bigl(\mathrm{div}_2(A) - n \cdot (D(A) n)\bigr)$. -/
theorem dotProduct_normal_isotropicStressMat_mulVec
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (μ lam pDev : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct n.ofLp (isotropicStressMat μ lam pDev (symmStrainMat A) *ᵥ n.ofLp) =
      effectiveViscousFlux μ lam pDev A -
        2 * μ * (matDiv2 A - dotProduct n.ofLp (symmStrainMat A *ᵥ n.ofLp)) := by
  have hn2 := norm_sq_eq_one_coords hn; rw [effectiveViscousFlux_def, matDiv2_eq_add]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, isotropicStressMat_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.one_apply, symmStrainMat_apply, Fin.isValue]
  norm_num; linear_combination (lam * (A 0 0 + A 1 1) - pDev) * hn2

/-- Tangential traction along $\tau = J n$: $\tau \cdot (\sigma n) = 2\mu\,\tau \cdot (D(A) n)$. -/
theorem dotProduct_rotQuarter_isotropicStressMat_mulVec
    (n : EuclideanSpace ℝ (Fin 2)) (μ lam pDev : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp
        (isotropicStressMat μ lam pDev (symmStrainMat A) *ᵥ n.ofLp) =
      2 * μ * dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp
        (symmStrainMat A *ᵥ n.ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, isotropicStressMat_apply,
    symmStrainMat_apply, Matrix.one_apply, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one, Fin.isValue]; norm_num; ring

/-- Shear–curl identity at unit $n$ with $\tau = J n$:
$2\,\tau \cdot (D(A) n) = \mathrm{curl}_2(A) + 2\,n \cdot (A \tau)$. -/
theorem two_mul_dotProduct_rotQuarter_symmStrainMat_mulVec
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp (symmStrainMat A *ᵥ n.ofLp) =
      matCurl2 A + 2 * dotProduct n.ofLp (A *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp) := by
  have hn2 := norm_sq_eq_one_coords hn; rw [matCurl2_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symmStrainMat_apply,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
    Fin.isValue]
  linear_combination (A 1 0 - A 0 1) * hn2

private lemma rankOne_tangential_invariants
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j) :
    (matDiv2 A_pos - dotProduct n.ofLp (symmStrainMat A_pos *ᵥ n.ofLp) =
      matDiv2 A_neg - dotProduct n.ofLp (symmStrainMat A_neg *ᵥ n.ofLp)) ∧
    (dotProduct n.ofLp (A_pos *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp) =
      dotProduct n.ofLp (A_neg *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp)) := by
  have hn2 := norm_sq_eq_one_coords hn
  have hij : ∀ i j : Fin 2, A_pos i j - A_neg i j = a i * n j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hjump
  have h00 := hij 0 0; have h01 := hij 0 1; have h10 := hij 1 0; have h11 := hij 1 1
  refine ⟨?_, ?_⟩
  · rw [matDiv2_eq_add, matDiv2_eq_add]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symmStrainMat_apply, Fin.isValue]
    linear_combination (1 - n 0 ^ 2) * h00 - n 0 * n 1 * h01 - n 0 * n 1 * h10 +
      (1 - n 1 ^ 2) * h11 - (a 0 * n 0 + a 1 * n 1) * hn2
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
      Fin.isValue]
    linear_combination (-n 0 * n 1) * h00 + n 0 ^ 2 * h01 + (-n 1 ^ 2) * h10 + n 0 * n 1 * h11

/-- **Rankine–Hugoniot jump formula for the effective viscous flux** under tangential continuity
($A_+ - A_- = a \otimes n$) and normal-stress continuity ($\sigma_+ n = \sigma_- n$). -/
theorem effectiveViscousFlux_jump_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp) :
    effectiveViscousFlux μ_pos lam_pos p_pos A_pos -
      effectiveViscousFlux μ_neg lam_neg p_neg A_neg =
      2 * (μ_pos - μ_neg) * (avgPair (matDiv2 A_pos) (matDiv2 A_neg) -
        dotProduct n.ofLp (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp)) := by
  have hnorm := congrArg (dotProduct n.ofLp) hstress
  rw [dotProduct_normal_isotropicStressMat_mulVec hn,
    dotProduct_normal_isotropicStressMat_mulVec hn] at hnorm
  have htan := (rankOne_tangential_invariants hn hjump).1
  rw [symmStrainMat_avgPair, avgPair_def, avgPair_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul, smul_eq_mul]
  set t := matDiv2 A_pos - dotProduct n.ofLp (symmStrainMat A_pos *ᵥ n.ofLp)
  rw [← htan] at hnorm
  rw [show 1 / 2 * (matDiv2 A_pos + matDiv2 A_neg) - 1 / 2 *
      (dotProduct n.ofLp (symmStrainMat A_pos *ᵥ n.ofLp) +
        dotProduct n.ofLp (symmStrainMat A_neg *ᵥ n.ofLp)) = t by linarith]; linarith

/-- **Rankine–Hugoniot jump formula for the viscosity-weighted planar curl** under tangential
continuity ($A_+ - A_- = a \otimes n$) and normal-stress continuity ($\sigma_+ n = \sigma_- n$). -/
theorem mul_matCurl2_jump_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp) :
    μ_pos * matCurl2 A_pos - μ_neg * matCurl2 A_neg =
      -2 * (μ_pos - μ_neg) *
        dotProduct n.ofLp (avgPair A_pos A_neg *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp) := by
  have htang := congrArg (dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp) hstress
  rw [dotProduct_rotQuarter_isotropicStressMat_mulVec,
    dotProduct_rotQuarter_isotropicStressMat_mulVec] at htang
  have hp := two_mul_dotProduct_rotQuarter_symmStrainMat_mulVec hn A_pos
  have hm := two_mul_dotProduct_rotQuarter_symmStrainMat_mulVec hn A_neg
  have hinv := (rankOne_tangential_invariants hn hjump).2
  rw [avgPair_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, ← hinv]; rw [← hinv] at hm
  set s := dotProduct n.ofLp (A_pos *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp)
  set c_pos := dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp (symmStrainMat A_pos *ᵥ n.ofLp)
  set c_neg := dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp (symmStrainMat A_neg *ᵥ n.ofLp)
  change 2 * μ_pos * c_pos = 2 * μ_neg * c_neg at htang
  rw [show matCurl2 A_pos = 2 * c_pos - 2 * s by linarith,
    show matCurl2 A_neg = 2 * c_neg - 2 * s by linarith]; linear_combination htang

/-- Linear relation for the divergence jump across a 2D interface under normal-stress continuity. -/
theorem avg_mul_matDiv2_jump_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp) :
    avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg) * (matDiv2 A_pos - matDiv2 A_neg) =
      (p_pos - p_neg) - (lam_pos - lam_neg) * avgPair (matDiv2 A_pos) (matDiv2 A_neg) -
        2 * (μ_pos - μ_neg) *
          dotProduct n.ofLp (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp) := by
  have hF := effectiveViscousFlux_jump_of_normalStress_eq hn hjump hstress
  have hmul := jumpPair_mul (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg)
    (matDiv2 A_pos) (matDiv2 A_neg)
  simp only [effectiveViscousFlux_def, jumpPair_def, avgPair_def, smul_eq_mul] at hF hmul ⊢
  linarith

/-- Isolated divergence jump across a 2D interface when $\{\!\{2\mu + \lambda\}\!\} \ne 0$. -/
theorem matDiv2_jump_eq_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp)
    (havg : avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg) ≠ 0) :
    matDiv2 A_pos - matDiv2 A_neg =
      ((p_pos - p_neg) - (lam_pos - lam_neg) * avgPair (matDiv2 A_pos) (matDiv2 A_neg) -
        2 * (μ_pos - μ_neg) * dotProduct n.ofLp (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp)) /
      avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg) :=
  eq_div_of_mul_eq havg (by
    rw [mul_comm]; exact avg_mul_matDiv2_jump_of_normalStress_eq hn hjump hstress)

/-- Linear relation for the scalar planar curl jump across a 2D interface. -/
theorem avg_mul_matCurl2_jump_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp) :
    avgPair μ_pos μ_neg * (matCurl2 A_pos - matCurl2 A_neg) =
      -2 * (μ_pos - μ_neg) * dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp
        (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp) := by
  have hC := mul_matCurl2_jump_of_normalStress_eq hn hjump hstress
  have hmul := jumpPair_mul μ_pos μ_neg (matCurl2 A_pos) (matCurl2 A_neg)
  have havg_curl := two_mul_dotProduct_rotQuarter_symmStrainMat_mulVec hn (avgPair A_pos A_neg)
  rw [matCurl2_avgPair] at havg_curl; simp only [jumpPair_def] at hmul
  set x := dotProduct n.ofLp (avgPair A_pos A_neg *ᵥ (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp)
  set y := dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp
    (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp)
  set u := avgPair μ_pos μ_neg; set v := avgPair (matCurl2 A_pos) (matCurl2 A_neg)
  change μ_pos * matCurl2 A_pos - μ_neg * matCurl2 A_neg = -2 * (μ_pos - μ_neg) * x at hC
  change μ_pos * matCurl2 A_pos - μ_neg * matCurl2 A_neg = u * (matCurl2 A_pos - matCurl2 A_neg) +
    (μ_pos - μ_neg) * v at hmul
  change 2 * y = v + 2 * x at havg_curl
  change u * (matCurl2 A_pos - matCurl2 A_neg) = -2 * (μ_pos - μ_neg) * y
  linear_combination -hmul + hC + (μ_pos - μ_neg) * havg_curl

/-- Isolated scalar planar curl jump across a 2D interface when $\{\!\{\mu\}\!\} \ne 0$. -/
theorem matCurl2_jump_eq_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp)
    (havg : avgPair μ_pos μ_neg ≠ 0) :
    matCurl2 A_pos - matCurl2 A_neg =
      (-2 * (μ_pos - μ_neg) * dotProduct (EuclideanSpace.rotQuarterFinTwoₗᵢ n).ofLp
        (symmStrainMat (avgPair A_pos A_neg) *ᵥ n.ofLp)) / avgPair μ_pos μ_neg :=
  eq_div_of_mul_eq havg (by
    rw [mul_comm]; exact avg_mul_matCurl2_jump_of_normalStress_eq hn hjump hstress)

private lemma abs_dotProduct_mulVec_le_norm
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : |dotProduct u.ofLp (M *ᵥ v.ofLp)| ≤ ‖M‖ := by
  rw [← Matrix.frobInner_vecMulVec_left]
  refine (Matrix.abs_frobInner_le_norm_mul_norm _ _).trans_eq ?_
  have huv : ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_fin_two, one_pow]
      simp only [Matrix.vecMulVec_apply]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * norm_sq_eq_one_coords hu + norm_sq_eq_one_coords hv)
  rw [huv, one_mul]

private lemma abs_matDiv2_le_sqrt_two_mul_norm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    |matDiv2 M| ≤ Real.sqrt 2 * ‖M‖ := by
  rw [matDiv2_def, ← Matrix.frobInner_one_left]
  refine (Matrix.abs_frobInner_le_norm_mul_norm _ _).trans_eq ?_
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
      rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_fin_two,
        Real.sq_sqrt (by norm_num)]; simp; norm_num)
  rw [h1]

/-- **Pointwise Frobenius norm bound on a planar gradient jump across an interface** under
$A_+ - A_- = a \otimes n$, $\sigma_+ n = \sigma_- n$, $\{\!\{2\mu + \lambda\}\!\} \ne 0$, and
$\{\!\{\mu\}\!\} \ne 0$. -/
theorem norm_sub_le_of_normalStress_eq
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp)
    (havg_eff : avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg) ≠ 0)
    (havg_μ : avgPair μ_pos μ_neg ≠ 0) :
    ‖A_pos - A_neg‖ ≤
      (|p_pos - p_neg| + (Real.sqrt 2 * |lam_pos - lam_neg| + 2 * |μ_pos - μ_neg|) *
        ‖symmStrainMat (avgPair A_pos A_neg)‖) /
        |avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg)| +
      2 * |μ_pos - μ_neg| * ‖symmStrainMat (avgPair A_pos A_neg)‖ / |avgPair μ_pos μ_neg| := by
  set Dbar := symmStrainMat (avgPair A_pos A_neg)
  have hnorm_le : ‖A_pos - A_neg‖ ≤ |matDiv2 A_pos - matDiv2 A_neg| +
      |matCurl2 A_pos - matCurl2 A_neg| :=
    le_of_sq_le_sq (by
      rw [hjump, norm_sq_rankOne_eq_matDiv2_sq_add_matCurl2_sq n a, ← hjump,
        matDiv2_sub, matCurl2_sub]
      nlinarith [sq_abs (matDiv2 A_pos - matDiv2 A_neg), sq_abs (matCurl2 A_pos - matCurl2 A_neg),
        abs_nonneg (matDiv2 A_pos - matDiv2 A_neg), abs_nonneg (matCurl2 A_pos - matCurl2 A_neg)])
      (by positivity)
  have hdiv_le : |matDiv2 A_pos - matDiv2 A_neg| ≤
      (|p_pos - p_neg| + (Real.sqrt 2 * |lam_pos - lam_neg| + 2 * |μ_pos - μ_neg|) * ‖Dbar‖) /
        |avgPair (2 * μ_pos + lam_pos) (2 * μ_neg + lam_neg)| := by
    rw [matDiv2_jump_eq_of_normalStress_eq hn hjump hstress havg_eff, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have htr : |avgPair (matDiv2 A_pos) (matDiv2 A_neg)| ≤ Real.sqrt 2 * ‖Dbar‖ := by
      rw [← matDiv2_avgPair, ← matDiv2_symmStrainMat]; exact abs_matDiv2_le_sqrt_two_mul_norm Dbar
    have hnn := abs_dotProduct_mulVec_le_norm hn hn Dbar
    calc |(p_pos - p_neg) - (lam_pos - lam_neg) * avgPair (matDiv2 A_pos) (matDiv2 A_neg) -
            2 * (μ_pos - μ_neg) * dotProduct n.ofLp (Dbar *ᵥ n.ofLp)|
        ≤ |p_pos - p_neg| + |(lam_pos - lam_neg) * avgPair (matDiv2 A_pos) (matDiv2 A_neg)| +
            |2 * (μ_pos - μ_neg) * dotProduct n.ofLp (Dbar *ᵥ n.ofLp)| := by
          grw [abs_sub ((p_pos - p_neg) - _), abs_sub (p_pos - p_neg)]
      _ ≤ |p_pos - p_neg| +
            (Real.sqrt 2 * |lam_pos - lam_neg| + 2 * |μ_pos - μ_neg|) * ‖Dbar‖ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [abs_nonneg (lam_pos - lam_neg), abs_nonneg (μ_pos - μ_neg)]
  have hcurl_le : |matCurl2 A_pos - matCurl2 A_neg| ≤
      2 * |μ_pos - μ_neg| * ‖Dbar‖ / |avgPair μ_pos μ_neg| := by
    rw [matCurl2_jump_eq_of_normalStress_eq hn hjump hstress havg_μ, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hτ : ‖EuclideanSpace.rotQuarterFinTwoₗᵢ n‖ = 1 := by
      simpa using (EuclideanSpace.rotQuarterFinTwoₗᵢ.norm_map n).trans hn
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_norm hτ hn Dbar) (by positivity)
  linarith
end InterfaceJumpAlgebra

/-! ### Section 3: Witnesses and Sharpness (under standard Lean axioms) -/
section Witnesses

/-- **Continuous viscosity forces continuity of effective flux and scalar curl**: if
$\mu_+ = \mu_- > 0$, tangential and normal-stress continuity imply $F_+ = F_-$ and
$\mathrm{curl}_2(A_+) = \mathrm{curl}_2(A_-)$. -/
theorem effectiveViscousFlux_eq_and_matCurl2_eq_of_eq_viscosity
    {n a : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {μ_pos μ_neg lam_pos lam_neg p_pos p_neg : ℝ}
    {A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ}
    (hjump : A_pos - A_neg = Matrix.of fun i j ↦ a i * n j)
    (hstress : isotropicStressMat μ_pos lam_pos p_pos (symmStrainMat A_pos) *ᵥ n.ofLp =
      isotropicStressMat μ_neg lam_neg p_neg (symmStrainMat A_neg) *ᵥ n.ofLp)
    (hμ_eq : μ_pos = μ_neg) (hμ_pos : 0 < μ_pos) :
    effectiveViscousFlux μ_pos lam_pos p_pos A_pos =
        effectiveViscousFlux μ_neg lam_neg p_neg A_neg ∧ matCurl2 A_pos = matCurl2 A_neg := by
  have hF := effectiveViscousFlux_jump_of_normalStress_eq hn hjump hstress
  have hC := mul_matCurl2_jump_of_normalStress_eq hn hjump hstress
  rw [hμ_eq, sub_self, mul_zero, zero_mul, sub_eq_zero] at hF
  rw [hμ_eq, sub_self, mul_zero, zero_mul, ← mul_sub, mul_eq_zero] at hC
  exact ⟨by simpa [hμ_eq] using hF, sub_eq_zero.mp (hC.resolve_left (by linarith))⟩

/-- **Sharpness witness for the effective viscous flux jump**: distinct positive viscosities
$\mu_+ \ne \mu_-$ and equal pressures $p_+ = p_-$ admit $\sigma_+ n = \sigma_- n$ yet
$F_+ \ne F_-$. -/
theorem exists_effectiveViscousFlux_jump_ne_zero_of_eq_pressure :
    ∃ (n a : EuclideanSpace ℝ (Fin 2)) (μ_pos μ_neg lam p : ℝ)
      (A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ),
      ‖n‖ = 1 ∧ 0 < μ_pos ∧ 0 < μ_neg ∧ μ_pos ≠ μ_neg ∧
      A_pos - A_neg = Matrix.of (fun i j ↦ a i * n j) ∧
      isotropicStressMat μ_pos lam p (symmStrainMat A_pos) *ᵥ n.ofLp =
        isotropicStressMat μ_neg lam p (symmStrainMat A_neg) *ᵥ n.ofLp ∧
      effectiveViscousFlux μ_pos lam p A_pos ≠ effectiveViscousFlux μ_neg lam p A_neg := by
  refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 1 (-1), 2, 1, 0, 0,
    Matrix.of ![![1, 0], ![0, 1]], Matrix.of ![![1, 0], ![0, 2]],
    by simp, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num
  · simp [effectiveViscousFlux_def, matDiv2_eq_add]; norm_num

/-- **Sharpness witness for the planar curl jump**: distinct positive viscosities $\mu_+ \ne \mu_-$
and equal pressures $p_+ = p_-$ admit $\sigma_+ n = \sigma_- n$ yet
$\mathrm{curl}_2(A_+) \ne \mathrm{curl}_2(A_-)$. -/
theorem exists_matCurl2_jump_ne_zero_of_eq_pressure :
    ∃ (n a : EuclideanSpace ℝ (Fin 2)) (μ_pos μ_neg lam p : ℝ)
      (A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ),
      ‖n‖ = 1 ∧ 0 < μ_pos ∧ 0 < μ_neg ∧ μ_pos ≠ μ_neg ∧
      A_pos - A_neg = Matrix.of (fun i j ↦ a i * n j) ∧
      isotropicStressMat μ_pos lam p (symmStrainMat A_pos) *ᵥ n.ofLp =
        isotropicStressMat μ_neg lam p (symmStrainMat A_neg) *ᵥ n.ofLp ∧
      matCurl2 A_pos ≠ matCurl2 A_neg := by
  refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 0 (-1), 2, 1, 0, 0,
    Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 2], ![0, 0]],
    by simp, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · simp [matCurl2_def]
end Witnesses

end TauCeti.PDE
