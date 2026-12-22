module

public import PaperLib.Analysis.Matrix.TwoStepFloquet
public import PaperLib.LinearAlgebra.QuantumInformation.PauliExponential

/-!
# Closed-Form Pauli-Vector Floquet Monodromy

This module specializes piecewise-constant two-step Floquet monodromy matrices to $2 \times 2$
complex Pauli-vector generators $P(\mathbf{d}_1), P(\mathbf{d}_2)$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$ under standard Lean axioms.

## Main declarations

- `QuantumInformation.pauliCos`, `QuantumInformation.pauliSinc`,
  `QuantumInformation.exp_neg_I_smul_pauliVecMat_eq`,
  `QuantumInformation.twoStepFloquetMonodromy_pauliVecMat`,
  `QuantumInformation.det_twoStepFloquetMonodromy_pauliVecMat`,
  `QuantumInformation.trace_twoStepFloquetMonodromy_pauliVecMat`: regularized complex cosine/sinc
  kernels and exact closed-form $2 \times 2$ Pauli monodromy matrix, unit determinant, and trace
  formula valid uniformly across non-degenerate ($\omega \ne 0$) and exceptional-point
  ($\omega = 0$) regimes.

## References

* Mengjie Yang, Ching Hua Lee, *Beyond symmetry protection: Robust feedback-enforced edge states
  in non-Hermitian stacked quantum spin Hall systems*, arXiv:2507.17295 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix

namespace QuantumInformation

section TwoByTwoPauliMonodromy

/-- Regularized cosine factor $c(\omega, \tau)$ equal to $\cos(\omega \tau)$ for $\omega \ne 0$
and $1$ for $\omega = 0$. -/
noncomputable def pauliCos (ω τ : ℂ) : ℂ :=
  if ω = 0 then 1 else Complex.cos (ω * τ)

/-- Definitional expansion of `QuantumInformation.pauliCos`. -/
lemma pauliCos_def (ω τ : ℂ) :
    pauliCos ω τ = if ω = 0 then 1 else Complex.cos (ω * τ) := by
  rfl

/-- Evaluation of `QuantumInformation.pauliCos` at $\omega = 0$. -/
lemma pauliCos_zero (τ : ℂ) : pauliCos 0 τ = 1 := by
  simp [pauliCos_def]

/-- Evaluation of `QuantumInformation.pauliCos` for $\omega \ne 0$. -/
lemma pauliCos_of_ne_zero {ω : ℂ} (hω : ω ≠ 0) (τ : ℂ) :
    pauliCos ω τ = Complex.cos (ω * τ) := by
  simp [pauliCos_def, hω]

/-- Unconditional identity $\mathrm{pauliCos}(\omega, \tau) = \cos(\omega \tau)$ over
$\mathbb{C}$. -/
@[simp, grind =]
lemma pauliCos_eq_cos (ω τ : ℂ) : pauliCos ω τ = Complex.cos (ω * τ) := by
  by_cases hω : ω = 0
  · subst hω
    rw [pauliCos_zero, zero_mul, Complex.cos_zero]
  · exact pauliCos_of_ne_zero hω τ

/-- Regularized sinc factor $s(\omega, \tau)$ equal to $\frac{\sin(\omega \tau)}{\omega}$ for
$\omega \ne 0$ and $\tau$ for $\omega = 0$. -/
noncomputable def pauliSinc (ω τ : ℂ) : ℂ :=
  if ω = 0 then τ else Complex.sin (ω * τ) / ω

/-- Definitional expansion of `QuantumInformation.pauliSinc`. -/
lemma pauliSinc_def (ω τ : ℂ) :
    pauliSinc ω τ = if ω = 0 then τ else Complex.sin (ω * τ) / ω := by
  rfl

/-- Evaluation of `QuantumInformation.pauliSinc` at $\omega = 0$. -/
@[simp, grind =]
lemma pauliSinc_zero (τ : ℂ) : pauliSinc 0 τ = τ := by
  simp [pauliSinc_def]

/-- Evaluation of `QuantumInformation.pauliSinc` for $\omega \ne 0$. -/
@[simp]
lemma pauliSinc_of_ne_zero {ω : ℂ} (hω : ω ≠ 0) (τ : ℂ) :
    pauliSinc ω τ = Complex.sin (ω * τ) / ω := by
  simp [pauliSinc_def, hω]

/-- Unified $2 \times 2$ Pauli-vector exponential formula across both oscillatory/hyperbolic
($\omega \ne 0$) and nilpotent ($\omega = 0$) regimes:
$\exp(-i \tau P(\mathbf{d})) = \mathrm{pauliCos}(\omega, \tau) I_2 -
i\,\mathrm{pauliSinc}(\omega, \tau) P(\mathbf{d})$. -/
theorem exp_neg_I_smul_pauliVecMat_eq (τ dx dy dz ω : ℂ)
    (hω : ω ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2) :
    NormedSpace.exp ((-Complex.I * τ) • pauliVecMat dx dy dz) =
      pauliCos ω τ • 1 - (Complex.I * pauliSinc ω τ) • pauliVecMat dx dy dz := by
  by_cases h0 : ω = 0
  · subst h0
    have hnil : dx ^ 2 + dy ^ 2 + dz ^ 2 = 0 := by simpa using hω.symm
    rw [pauliCos_zero, pauliSinc_zero, one_smul,
      exp_neg_I_smul_pauliVecMat_nilpotent τ dx dy dz hnil]
  · rw [pauliCos_of_ne_zero h0, pauliSinc_of_ne_zero h0,
      exp_neg_I_smul_pauliVecMat τ dx dy dz ω hω h0]

/-- **Closed-form $2 \times 2$ Pauli monodromy matrix**:
for $\tau = T / 2$ and $\omega_k^2 = \mathbf{d}_k \cdot \mathbf{d}_k$ ($k = 1, 2$),
$$
  U(T) = \bigl(c_1 c_2 - s_1 s_2 (\mathbf{d}_1 \cdot \mathbf{d}_2)\bigr) I_2
         - i\,P\bigl(c_2 s_1 \mathbf{d}_1 + c_1 s_2 \mathbf{d}_2
           - s_1 s_2 (\mathbf{d}_1 \times \mathbf{d}_2)\bigr).
$$ -/
theorem twoStepFloquetMonodromy_pauliVecMat (T : ℝ)
    (d₁x d₁y d₁z d₂x d₂y d₂z ω₁ ω₂ : ℂ)
    (hω₁ : ω₁ ^ 2 = d₁x ^ 2 + d₁y ^ 2 + d₁z ^ 2)
    (hω₂ : ω₂ ^ 2 = d₂x ^ 2 + d₂y ^ 2 + d₂z ^ 2) :
    Matrix.twoStepFloquetMonodromy (pauliVecMat d₁x d₁y d₁z) (pauliVecMat d₂x d₂y d₂z) T =
      (pauliCos ω₁ (T / 2) * pauliCos ω₂ (T / 2) -
        pauliSinc ω₁ (T / 2) * pauliSinc ω₂ (T / 2) *
          (d₁x * d₂x + d₁y * d₂y + d₁z * d₂z)) • 1 -
      Complex.I • pauliVecMat
        (pauliCos ω₂ (T / 2) * pauliSinc ω₁ (T / 2) * d₁x +
          pauliCos ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * d₂x -
          pauliSinc ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * (d₁y * d₂z - d₁z * d₂y))
        (pauliCos ω₂ (T / 2) * pauliSinc ω₁ (T / 2) * d₁y +
          pauliCos ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * d₂y -
          pauliSinc ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * (d₁z * d₂x - d₁x * d₂z))
        (pauliCos ω₂ (T / 2) * pauliSinc ω₁ (T / 2) * d₁z +
          pauliCos ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * d₂z -
          pauliSinc ω₁ (T / 2) * pauliSinc ω₂ (T / 2) * (d₁x * d₂y - d₁y * d₂x)) := by
  let τ : ℂ := (T : ℂ) / 2
  let c₁ : ℂ := pauliCos ω₁ τ
  let s₁ : ℂ := pauliSinc ω₁ τ
  let c₂ : ℂ := pauliCos ω₂ τ
  let s₂ : ℂ := pauliSinc ω₂ τ
  have h1 :
      NormedSpace.exp ((-Complex.I * τ) • pauliVecMat d₁x d₁y d₁z) =
        c₁ • 1 - (Complex.I * s₁) • pauliVecMat d₁x d₁y d₁z :=
    exp_neg_I_smul_pauliVecMat_eq τ d₁x d₁y d₁z ω₁ hω₁
  have h2 :
      NormedSpace.exp ((-Complex.I * τ) • pauliVecMat d₂x d₂y d₂z) =
        c₂ • 1 - (Complex.I * s₂) • pauliVecMat d₂x d₂y d₂z :=
    exp_neg_I_smul_pauliVecMat_eq τ d₂x d₂y d₂z ω₂ hω₂
  rw [Matrix.twoStepFloquetMonodromy_def]
  change NormedSpace.exp ((-Complex.I * τ) • pauliVecMat d₂x d₂y d₂z) *
      NormedSpace.exp ((-Complex.I * τ) • pauliVecMat d₁x d₁y d₁z) = _
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, τ, c₁, s₁, c₂, s₂] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Determinant of any $2 \times 2$ Pauli-vector Floquet monodromy matrix equals $1$. -/
@[simp]
theorem det_twoStepFloquetMonodromy_pauliVecMat (T : ℝ)
    (d₁x d₁y d₁z d₂x d₂y d₂z : ℂ) :
    (Matrix.twoStepFloquetMonodromy (pauliVecMat d₁x d₁y d₁z)
      (pauliVecMat d₂x d₂y d₂z) T).det = 1 :=
  Matrix.det_twoStepFloquetMonodromy_eq_one (by simp) T

/-- Trace of a $2 \times 2$ Pauli-vector Floquet monodromy matrix:
$\mathrm{tr}(U(T)) = 2\bigl(c_1 c_2 - s_1 s_2 (\mathbf{d}_1 \cdot \mathbf{d}_2)\bigr)$. -/
theorem trace_twoStepFloquetMonodromy_pauliVecMat (T : ℝ)
    (d₁x d₁y d₁z d₂x d₂y d₂z ω₁ ω₂ : ℂ)
    (hω₁ : ω₁ ^ 2 = d₁x ^ 2 + d₁y ^ 2 + d₁z ^ 2)
    (hω₂ : ω₂ ^ 2 = d₂x ^ 2 + d₂y ^ 2 + d₂z ^ 2) :
    (Matrix.twoStepFloquetMonodromy (pauliVecMat d₁x d₁y d₁z)
      (pauliVecMat d₂x d₂y d₂z) T).trace =
      2 * (pauliCos ω₁ (T / 2) * pauliCos ω₂ (T / 2) -
        pauliSinc ω₁ (T / 2) * pauliSinc ω₂ (T / 2) *
          (d₁x * d₂x + d₁y * d₂y + d₁z * d₂z)) := by
  rw [twoStepFloquetMonodromy_pauliVecMat T d₁x d₁y d₁z d₂x d₂y d₂z ω₁ ω₂ hω₁ hω₂]
  simp [Matrix.trace_sub, Matrix.trace_smul, pauliVecMat_trace, Fintype.card_fin, mul_comm]

end TwoByTwoPauliMonodromy

end QuantumInformation
