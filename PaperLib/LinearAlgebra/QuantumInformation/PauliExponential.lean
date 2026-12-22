module

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Complex Pauli-Vector Algebra and Matrix Exponentials

This module develops the algebra of complex Pauli vectors
$P(\mathbf{d}) = d_x X + d_y Y + d_z Z \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$ and closed-form
matrix exponential identities for quadratic generators over $\mathbb{C}$ under standard Lean
axioms, including the non-Hermitian / complex-parameter regime
($\omega^2 = d_x^2 + d_y^2 + d_z^2 \ne 0$), the exceptional-point nilpotent regime
($d_x^2 + d_y^2 + d_z^2 = 0$), scalar-shifted Hamiltonians $d_0 I_2 + P(\mathbf{d})$, determinant
identities, and unitarity for real Bloch vectors.

## Main declarations

- `Matrix.exp_smul_of_sq_eq_neg_sq`, `Matrix.exp_smul_of_sq_eq_zero`,
  `Matrix.exp_neg_I_smul_add_scalar`: general matrix exponential formulas over $\mathbb{C}$ for
  generators satisfying $M^2 = -\omega^2 I$ ($\omega \ne 0$) or $M^2 = 0$, and scalar-shifted
  generators $d_0 I + H$.
- `QuantumInformation.pauliVecMat`, `QuantumInformation.pauliVecMat_mul_pauliVecMat`,
  `QuantumInformation.pauliVecMat_mul_self`, `QuantumInformation.pauliVecMat_sq`,
  `QuantumInformation.pauliVecMat_det`, `QuantumInformation.pauliVecMat_charpoly`,
  `QuantumInformation.eq_smul_one_add_pauliVecMat`: complex Pauli-vector algebra, trace/determinant/
  characteristic polynomial formulas, and decomposition of arbitrary $2 \times 2$ complex matrices.
- `QuantumInformation.exp_neg_I_smul_pauliVecMat`,
  `QuantumInformation.exp_neg_I_smul_add_pauliVecMat`,
  `QuantumInformation.exp_neg_I_smul_pauliVecMat_nilpotent`,
  `QuantumInformation.det_exp_add_pauliVecMat`, `QuantumInformation.det_exp_pauliVecMat`,
  `QuantumInformation.exp_neg_I_smul_pauliVecMat_mem_unitaryGroup`: exact $2 \times 2$ Pauli-vector
  exponential formulas across oscillatory/hyperbolic ($\omega \ne 0$) and nilpotent ($\omega = 0$)
  regimes, determinant laws, and $\mathrm{U}(2)$ membership for real vectors.

## References

* Mengjie Yang, Ching Hua Lee, *Beyond symmetry protection: Robust feedback-enforced edge states
  in non-Hermitian stacked quantum spin Hall systems*, arXiv:2507.17295 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

section QuadraticExponential

private lemma exp_smul_mul_eq_of_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (M : 𝔸) (Φ : ℂ → 𝔸) (hΦ : ∀ s : ℂ, HasDerivAt Φ (M * Φ s) s)
    (t : ℂ) :
    NormedSpace.exp (t • M) * Φ 0 = Φ t := by
  let Ψ : ℂ → 𝔸 := fun s ↦ NormedSpace.exp ((t - s) • M) * Φ s
  have hΨ : ∀ s : ℂ, HasDerivAt Ψ 0 s := by
    intro s
    have hexp : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp ((t - u) • M))
        (-(NormedSpace.exp ((t - s) • M) * M)) s := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) M (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      simpa [Function.comp_def] using h1
    have hmul := hexp.mul (hΦ s)
    convert hmul using 1
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hΨ s).differentiableAt)
    (fun s ↦ (hΨ s).deriv) 0 t
  simpa [Ψ] using hconst

private lemma exp_smul_of_sq_eq_neg_sq_aux {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (M : 𝔸) (t ω : ℂ) (hM : M * M = (-(ω ^ 2)) • (1 : 𝔸)) (hω : ω ≠ 0) :
    NormedSpace.exp (t • M) =
      Complex.cos (ω * t) • (1 : 𝔸) + (Complex.sin (ω * t) / ω) • M := by
  let Φ : ℂ → 𝔸 := fun s ↦ Complex.cos (ω * s) • (1 : 𝔸) + (Complex.sin (ω * s) / ω) • M
  have hΦ : ∀ s : ℂ, HasDerivAt Φ (M * Φ s) s := by
    intro s
    have hcos : HasDerivAt (fun u : ℂ ↦ Complex.cos (ω * u) • (1 : 𝔸))
        ((-Complex.sin (ω * s) * ω) • (1 : 𝔸)) s := by
      have h1 := (Complex.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
      simpa [Function.comp_def, smul_eq_mul] using h1.smul_const (1 : 𝔸)
    have hsin : HasDerivAt (fun u : ℂ ↦ (Complex.sin (ω * u) / ω) • M)
        ((Complex.cos (ω * s) * ω / ω) • M) s := by
      have h1 := ((Complex.hasDerivAt_sin (ω * s)).comp s
        ((hasDerivAt_id s).const_mul ω)).div_const ω
      simpa [Function.comp_def, smul_eq_mul] using h1.smul_const M
    convert hcos.add hsin using 1
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, hM, smul_smul,
      mul_div_cancel_right₀ _ hω, add_comm]
    congr 2
    field_simp
  have hres := exp_smul_mul_eq_of_hasDerivAt M Φ hΦ t
  have h0 : Φ 0 = (1 : 𝔸) := by simp [Φ]
  rwa [h0, mul_one] at hres

private lemma exp_smul_of_sq_eq_zero_aux {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (M : 𝔸) (t : ℂ) (hM : M * M = 0) :
    NormedSpace.exp (t • M) = (1 : 𝔸) + t • M := by
  let Φ : ℂ → 𝔸 := fun s ↦ (1 : 𝔸) + s • M
  have hΦ : ∀ s : ℂ, HasDerivAt Φ (M * Φ s) s := by
    intro s
    have hlin : HasDerivAt Φ M s := by
      have h1 := (hasDerivAt_id s).smul_const M
      rw [one_smul] at h1
      exact h1.const_add (1 : 𝔸)
    convert hlin using 1
    rw [mul_add, mul_one, mul_smul_comm, hM, smul_zero, add_zero]
  have hres := exp_smul_mul_eq_of_hasDerivAt M Φ hΦ t
  have h0 : Φ 0 = (1 : 𝔸) := by simp [Φ]
  rwa [h0, mul_one] at hres

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_one_eq (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix n n ℂ)) = Complex.exp c • (1 : Matrix n n ℂ) := by
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]

/-- Closed-form matrix exponential for a complex square matrix $M$ satisfying $M^2 = -\omega^2 I$
with $\omega \ne 0$:
$\exp(t M) = \cos(\omega t) I + \frac{\sin(\omega t)}{\omega} M$. -/
theorem exp_smul_of_sq_eq_neg_sq (M : Matrix n n ℂ) (t ω : ℂ)
    (hM : M * M = (-(ω ^ 2)) • (1 : Matrix n n ℂ)) (hω : ω ≠ 0) :
    NormedSpace.exp (t • M) =
      Complex.cos (ω * t) • (1 : Matrix n n ℂ) + (Complex.sin (ω * t) / ω) • M := by
  open scoped Matrix.Norms.Operator in
  exact exp_smul_of_sq_eq_neg_sq_aux M t ω hM hω

/-- Closed-form matrix exponential for a square-zero matrix $M$ ($M^2 = 0$):
$\exp(t M) = I + t M$. -/
theorem exp_smul_of_sq_eq_zero (M : Matrix n n ℂ) (t : ℂ) (hM : M * M = 0) :
    NormedSpace.exp (t • M) = (1 : Matrix n n ℂ) + t • M := by
  open scoped Matrix.Norms.Operator in
  exact exp_smul_of_sq_eq_zero_aux M t hM

/-- Factoring out a scalar diagonal shift from a matrix exponential:
$\exp((-i t)(d_0 I + H)) = e^{-i t d_0} \exp(-i t H)$. -/
theorem exp_neg_I_smul_add_scalar (d₀ : ℂ) (H : Matrix n n ℂ) (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • (d₀ • (1 : Matrix n n ℂ) + H)) =
      Complex.exp (-Complex.I * t * d₀) • NormedSpace.exp ((-Complex.I * t) • H) := by
  have hcomm : Commute ((-Complex.I * t * d₀) • (1 : Matrix n n ℂ)) ((-Complex.I * t) • H) :=
    ((Commute.one_left H).smul_left _).smul_right _
  rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq,
    smul_mul_assoc, one_mul]

end QuadraticExponential

end Matrix

namespace QuantumInformation

/-- Complex Pauli-vector matrix $P(\mathbf{d}) = d_x X + d_y Y + d_z Z$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliVecMat (dx dy dz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dx • pauliXMat.map Complex.ofReal + dy • pauliYMat + dz • pauliZMat.map Complex.ofReal

/-- Definitional expansion of `pauliVecMat`:
$P(d_x, d_y, d_z) = d_x X + d_y Y + d_z Z$. -/
lemma pauliVecMat_def (dx dy dz : ℂ) :
    pauliVecMat dx dy dz =
      dx • pauliXMat.map Complex.ofReal + dy • pauliYMat + dz • pauliZMat.map Complex.ofReal := by
  rfl

/-- The $(0, 0)$ entry of `pauliVecMat dx dy dz` equals $d_z$. -/
@[simp, grind =]
lemma pauliVecMat_apply_zero_zero (dx dy dz : ℂ) : pauliVecMat dx dy dz 0 0 = dz := by
  simp [pauliVecMat_def]

/-- The $(0, 1)$ entry of `pauliVecMat dx dy dz` equals $d_x - i d_y$. -/
@[simp, grind =]
lemma pauliVecMat_apply_zero_one (dx dy dz : ℂ) :
    pauliVecMat dx dy dz 0 1 = dx - Complex.I * dy := by
  simp [pauliVecMat_def, sub_eq_add_neg, mul_comm]

/-- The $(1, 0)$ entry of `pauliVecMat dx dy dz` equals $d_x + i d_y$. -/
@[simp, grind =]
lemma pauliVecMat_apply_one_zero (dx dy dz : ℂ) :
    pauliVecMat dx dy dz 1 0 = dx + Complex.I * dy := by
  simp [pauliVecMat_def, mul_comm]

/-- The $(1, 1)$ entry of `pauliVecMat dx dy dz` equals $-d_z$. -/
@[simp, grind =]
lemma pauliVecMat_apply_one_one (dx dy dz : ℂ) : pauliVecMat dx dy dz 1 1 = -dz := by
  simp [pauliVecMat_def]

/-- Evaluating `pauliVecMat` at $(1, 0, 0)$ recovers the complexified Pauli-$X$ matrix. -/
lemma pauliVecMat_one_zero_zero : pauliVecMat 1 0 0 = pauliXMat.map Complex.ofReal := by
  simp [pauliVecMat_def]

/-- Evaluating `pauliVecMat` at $(0, 1, 0)$ recovers the Pauli-$Y$ matrix. -/
lemma pauliVecMat_zero_one_zero : pauliVecMat 0 1 0 = pauliYMat := by
  simp [pauliVecMat_def]

/-- Evaluating `pauliVecMat` at $(0, 0, 1)$ recovers the complexified Pauli-$Z$ matrix. -/
lemma pauliVecMat_zero_zero_one : pauliVecMat 0 0 1 = pauliZMat.map Complex.ofReal := by
  simp [pauliVecMat_def]

/-- Evaluating `pauliVecMat` at $(0, 0, 0)$ gives the zero matrix. -/
@[simp]
lemma pauliVecMat_zero : pauliVecMat 0 0 0 = 0 := by
  simp [pauliVecMat_def]

/-- Additivity of `pauliVecMat` in its three complex components. -/
lemma pauliVecMat_add (dx dy dz ex ey ez : ℂ) :
    pauliVecMat (dx + ex) (dy + ey) (dz + ez) =
      pauliVecMat dx dy dz + pauliVecMat ex ey ez := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Subtractivity of `pauliVecMat` in its three complex components. -/
lemma pauliVecMat_sub (dx dy dz ex ey ez : ℂ) :
    pauliVecMat (dx - ex) (dy - ey) (dz - ez) =
      pauliVecMat dx dy dz - pauliVecMat ex ey ez := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Negation of `pauliVecMat` negates all three components. -/
@[simp]
lemma pauliVecMat_neg (dx dy dz : ℂ) :
    pauliVecMat (-dx) (-dy) (-dz) = -pauliVecMat dx dy dz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Scalar multiplication of `pauliVecMat` scales all three components. -/
@[simp]
lemma pauliVecMat_smul (c dx dy dz : ℂ) :
    pauliVecMat (c * dx) (c * dy) (c * dz) = c • pauliVecMat dx dy dz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Componentwise injectivity of `pauliVecMat`. -/
lemma pauliVecMat_injective {dx dy dz ex ey ez : ℂ}
    (h : pauliVecMat dx dy dz = pauliVecMat ex ey ez) :
    dx = ex ∧ dy = ey ∧ dz = ez := by
  have h00 := congr_fun (congr_fun h 0) 0
  have h01 := congr_fun (congr_fun h 0) 1
  have h10 := congr_fun (congr_fun h 1) 0
  simp only [pauliVecMat_apply_zero_zero, pauliVecMat_apply_zero_one,
    pauliVecMat_apply_one_zero] at h00 h01 h10
  refine ⟨?_, ?_, h00⟩
  · linear_combination (h01 + h10) / 2
  · have hdy : Complex.I * (dy - ey) = 0 := by linear_combination (h10 - h01) / 2
    exact sub_eq_zero.mp (mul_left_cancel₀ Complex.I_ne_zero (by simpa using hdy))

/-- Every complex Pauli-vector matrix is traceless: $\mathrm{tr}(P(\mathbf{d})) = 0$. -/
@[simp]
lemma pauliVecMat_trace (dx dy dz : ℂ) : (pauliVecMat dx dy dz).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Conjugate transpose of a complex Pauli-vector matrix conjugates each component:
$P(d_x, d_y, d_z)^{\dagger} = P(\overline{d_x}, \overline{d_y}, \overline{d_z})$. -/
@[simp]
lemma pauliVecMat_conjTranspose (dx dy dz : ℂ) :
    (pauliVecMat dx dy dz).conjTranspose = pauliVecMat (star dx) (star dy) (star dz) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

/-- A complex Pauli-vector matrix $P(d_x, d_y, d_z)$ is Hermitian if and only if
all three components $d_x, d_y, d_z$ are fixed by complex conjugation. -/
lemma pauliVecMat_isHermitian_iff (dx dy dz : ℂ) :
    (pauliVecMat dx dy dz).IsHermitian ↔ star dx = dx ∧ star dy = dy ∧ star dz = dz := by
  rw [Matrix.IsHermitian, pauliVecMat_conjTranspose]
  exact ⟨fun h ↦ pauliVecMat_injective h, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

/-- Every real Pauli-vector matrix $P(x, y, z)$ with $x, y, z \in \mathbb{R}$ is Hermitian. -/
lemma pauliVecMat_ofReal_isHermitian (x y z : ℝ) : (pauliVecMat x y z).IsHermitian := by
  rw [pauliVecMat_isHermitian_iff]
  simp

/-- Transpose of a complex Pauli-vector matrix negates the $y$-component:
$P(d_x, d_y, d_z)^{\mathsf{T}} = P(d_x, -d_y, d_z)$. -/
@[simp]
lemma pauliVecMat_transpose (dx dy dz : ℂ) :
    (pauliVecMat dx dy dz).transpose = pauliVecMat dx (-dy) dz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

/-- **Pauli-Vector Multiplication Identity**: for any $\mathbf{d}, \mathbf{e} \in \mathbb{C}^3$,
$P(\mathbf{d}) P(\mathbf{e}) = (\mathbf{d} \cdot \mathbf{e}) I_2 +
i P(\mathbf{d} \times \mathbf{e})$. -/
theorem pauliVecMat_mul_pauliVecMat (dx dy dz ex ey ez : ℂ) :
    pauliVecMat dx dy dz * pauliVecMat ex ey ez =
      (dx * ex + dy * ey + dz * ez) • 1 +
        Complex.I • pauliVecMat (dy * ez - dz * ey) (dz * ex - dx * ez)
          (dx * ey - dy * ex) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Self-multiplication of a complex Pauli-vector matrix yields a scalar multiple of $I_2$:
$P(\mathbf{d}) P(\mathbf{d}) = (d_x^2 + d_y^2 + d_z^2) I_2$. -/
@[simp]
theorem pauliVecMat_mul_self (dx dy dz : ℂ) :
    pauliVecMat dx dy dz * pauliVecMat dx dy dz = (dx ^ 2 + dy ^ 2 + dz ^ 2) • 1 := by
  rw [pauliVecMat_mul_pauliVecMat]
  have hcross :
      pauliVecMat (dy * dz - dz * dy) (dz * dx - dx * dz) (dx * dy - dy * dx) = 0 := by
    rw [mul_comm dz dy, mul_comm dx dz, mul_comm dy dx, sub_self, sub_self, sub_self,
      pauliVecMat_zero]
  rw [hcross, smul_zero, add_zero]
  congr 1
  ring

/-- Square of a complex Pauli-vector matrix:
$P(\mathbf{d})^2 = (d_x^2 + d_y^2 + d_z^2) I_2$. -/
theorem pauliVecMat_sq (dx dy dz : ℂ) :
    pauliVecMat dx dy dz ^ 2 = (dx ^ 2 + dy ^ 2 + dz ^ 2) • 1 := by
  rw [sq, pauliVecMat_mul_self]

/-- Determinant of a complex Pauli-vector matrix:
$\det P(\mathbf{d}) = -(d_x^2 + d_y^2 + d_z^2)$. -/
@[simp]
theorem pauliVecMat_det (dx dy dz : ℂ) :
    (pauliVecMat dx dy dz).det = -(dx ^ 2 + dy ^ 2 + dz ^ 2) := by
  simp [Matrix.det_fin_two]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Characteristic polynomial of a complex Pauli-vector matrix:
$\chi_{P(\mathbf{d})}(X) = X^2 - (d_x^2 + d_y^2 + d_z^2)$. -/
theorem pauliVecMat_charpoly (dx dy dz : ℂ) :
    (pauliVecMat dx dy dz).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (dx ^ 2 + dy ^ 2 + dz ^ 2) := by
  rw [Matrix.charpoly_fin_two, pauliVecMat_trace, pauliVecMat_det, map_zero, zero_mul, sub_zero,
    map_neg, ← sub_eq_add_neg]

/-- **Pauli-Basis Decomposition**: every $2 \times 2$ complex matrix $A$ decomposes into a
scalar trace part and a traceless Pauli vector:
$A = \frac{\mathrm{tr}(A)}{2} I_2 + P\!\left(\frac{A_{01} + A_{10}}{2},
\frac{i(A_{01} - A_{10})}{2}, \frac{A_{00} - A_{11}}{2}\right)$. -/
theorem eq_smul_one_add_pauliVecMat (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ((1 / 2 : ℂ) * A.trace) • 1 +
      pauliVecMat ((1 / 2 : ℂ) * (A 0 1 + A 1 0)) ((Complex.I / 2) * (A 0 1 - A 1 0))
        ((1 / 2 : ℂ) * (A 0 0 - A 1 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- **Exact Pauli-Vector Matrix Exponential (Non-Degenerate Regime)**: for complex parameters
$t, d_x, d_y, d_z, \omega \in \mathbb{C}$ with $\omega^2 = d_x^2 + d_y^2 + d_z^2$ and
$\omega \ne 0$,
$\exp(-i t P(\mathbf{d})) = \cos(\omega t) I_2 - i \frac{\sin(\omega t)}{\omega} P(\mathbf{d})$. -/
theorem exp_neg_I_smul_pauliVecMat (t dx dy dz ω : ℂ)
    (hω : ω ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2) (hω0 : ω ≠ 0) :
    NormedSpace.exp ((-Complex.I * t) • pauliVecMat dx dy dz) =
      Complex.cos (ω * t) • 1 -
        (Complex.I * (Complex.sin (ω * t) / ω)) • pauliVecMat dx dy dz := by
  have hsq : ((-Complex.I) • pauliVecMat dx dy dz) * ((-Complex.I) • pauliVecMat dx dy dz) =
      (-(ω ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [smul_mul_smul_comm, pauliVecMat_mul_self, smul_smul, hω]
    simp
  have hexp :=
    Matrix.exp_smul_of_sq_eq_neg_sq ((-Complex.I) • pauliVecMat dx dy dz) t ω hsq hω0
  rw [smul_smul, mul_comm t (-Complex.I)] at hexp
  rw [hexp, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, mul_comm (Complex.sin (ω * t) / ω)]

/-- **Exact Shifted Pauli-Vector Matrix Exponential**: for complex parameters
$t, d_0, d_x, d_y, d_z, \omega \in \mathbb{C}$ with $\omega^2 = d_x^2 + d_y^2 + d_z^2$ and
$\omega \ne 0$,
$\exp(-i t (d_0 I_2 + P(\mathbf{d}))) =
e^{-i t d_0}\left(\cos(\omega t) I_2 - i \frac{\sin(\omega t)}{\omega} P(\mathbf{d})\right)$. -/
theorem exp_neg_I_smul_add_pauliVecMat (t d₀ dx dy dz ω : ℂ)
    (hω : ω ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2) (hω0 : ω ≠ 0) :
    NormedSpace.exp ((-Complex.I * t) • (d₀ • 1 + pauliVecMat dx dy dz)) =
      Complex.exp (-Complex.I * t * d₀) •
        (Complex.cos (ω * t) • 1 -
          (Complex.I * (Complex.sin (ω * t) / ω)) • pauliVecMat dx dy dz) := by
  rw [Matrix.exp_neg_I_smul_add_scalar, exp_neg_I_smul_pauliVecMat t dx dy dz ω hω hω0]

/-- **Exceptional-Point Nilpotent Pauli-Vector Exponential**: when $d_x^2 + d_y^2 + d_z^2 = 0$,
$P(\mathbf{d})^2 = 0$ and
$\exp(-i t P(\mathbf{d})) = I_2 - i t P(\mathbf{d})$. -/
theorem exp_neg_I_smul_pauliVecMat_nilpotent (t dx dy dz : ℂ)
    (h0 : dx ^ 2 + dy ^ 2 + dz ^ 2 = 0) :
    NormedSpace.exp ((-Complex.I * t) • pauliVecMat dx dy dz) =
      1 - (Complex.I * t) • pauliVecMat dx dy dz := by
  have hsq : pauliVecMat dx dy dz * pauliVecMat dx dy dz = 0 := by
    rw [pauliVecMat_mul_self, h0, zero_smul]
  rw [Matrix.exp_smul_of_sq_eq_zero (pauliVecMat dx dy dz) (-Complex.I * t) hsq, neg_mul, neg_smul,
    ← sub_eq_add_neg]

/-- Single-qubit Pauli-$X$ exponential identity:
$\exp(-i t X) = \cos(t) I_2 - i \sin(t) X$. -/
theorem exp_neg_I_smul_pauliXMat (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • pauliXMat.map Complex.ofReal) =
      Complex.cos t • 1 - (Complex.I * Complex.sin t) • pauliXMat.map Complex.ofReal := by
  rw [← pauliVecMat_one_zero_zero,
    exp_neg_I_smul_pauliVecMat t 1 0 0 1 (by norm_num) one_ne_zero]
  simp

/-- Single-qubit Pauli-$Y$ exponential identity:
$\exp(-i t Y) = \cos(t) I_2 - i \sin(t) Y$. -/
theorem exp_neg_I_smul_pauliYMat (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • pauliYMat) =
      Complex.cos t • 1 - (Complex.I * Complex.sin t) • pauliYMat := by
  rw [← pauliVecMat_zero_one_zero,
    exp_neg_I_smul_pauliVecMat t 0 1 0 1 (by norm_num) one_ne_zero]
  simp

/-- Single-qubit Pauli-$Z$ exponential identity:
$\exp(-i t Z) = \cos(t) I_2 - i \sin(t) Z$. -/
theorem exp_neg_I_smul_pauliZMat (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • pauliZMat.map Complex.ofReal) =
      Complex.cos t • 1 - (Complex.I * Complex.sin t) • pauliZMat.map Complex.ofReal := by
  rw [← pauliVecMat_zero_zero_one,
    exp_neg_I_smul_pauliVecMat t 0 0 1 1 (by norm_num) one_ne_zero]
  simp

/-- Concrete exceptional-point nilpotent witness on the raising generator $X + i Y$:
$\exp(-i t (X + i Y)) = I_2 - i t (X + i Y)$. -/
theorem exp_neg_I_smul_pauliVecMat_one_I_zero (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • pauliVecMat 1 Complex.I 0) =
      1 - (Complex.I * t) • pauliVecMat 1 Complex.I 0 := by
  refine exp_neg_I_smul_pauliVecMat_nilpotent t 1 Complex.I 0 ?_
  norm_num [Complex.I_sq]

/-- Determinant of the exponential of a shifted complex Pauli-vector matrix:
$\det \exp(d_0 I_2 + P(\mathbf{d})) = e^{2 d_0}$. -/
theorem det_exp_add_pauliVecMat (d₀ dx dy dz : ℂ) :
    (NormedSpace.exp (d₀ • 1 + pauliVecMat dx dy dz)).det = Complex.exp (2 * d₀) := by
  rw [Matrix.det_exp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    pauliVecMat_trace, add_zero, smul_eq_mul, mul_comm, Complex.exp_eq_exp_ℂ]
  norm_num

/-- Determinant of the exponential of any traceless complex Pauli-vector matrix equals $1$:
$\det \exp(P(\mathbf{d})) = 1$. -/
@[simp]
theorem det_exp_pauliVecMat (dx dy dz : ℂ) :
    (NormedSpace.exp (pauliVecMat dx dy dz)).det = 1 := by
  rw [Matrix.det_exp, pauliVecMat_trace, NormedSpace.exp_zero]

/-- Unitarity of real-axis Pauli-vector time evolution: for any $t, x, y, z \in \mathbb{R}$,
$\exp(-i t P(x, y, z)) \in \mathrm{U}(2)$. -/
theorem exp_neg_I_smul_pauliVecMat_mem_unitaryGroup (t x y z : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • pauliVecMat x y z) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
  have hskew : ((-Complex.I * (t : ℂ)) • pauliVecMat x y z).conjTranspose =
      -((-Complex.I * (t : ℂ)) • pauliVecMat x y z) := by
    rw [Matrix.conjTranspose_smul, (pauliVecMat_ofReal_isHermitian x y z).eq]
    simp [← neg_smul]
  rw [hskew, Matrix.exp_mul_exp_neg]

end QuantumInformation
