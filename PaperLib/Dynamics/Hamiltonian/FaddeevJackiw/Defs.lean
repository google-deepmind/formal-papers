module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Faddeev–Jackiw Symplectic Dynamics and Constraint Reduction

Core definitions and evaluation APIs under standard Lean axioms for finite-dimensional singular
second-order Lagrangians, first-order Faddeev–Jackiw variational systems, symplectic two-form
matrices and generalized brackets, Liao–Huang consistency matrices, Barcelos-Neto–Wotzasek
Lagrange-multiplier extensions, anti-diagonal skew block matrices, and Montani–Wotzasek gauge
zero modes on `Fin n → ℝ`.

## Main declarations

- **Second-order velocity Hessians**: `Dynamics.lagrangianMomentum`,
  `Dynamics.velocityHessianMatrix`, `Dynamics.IsSingularLagrangian`.
- **First-order Faddeev–Jackiw systems**: `Dynamics.faddeevJackiwLagrangian`,
  `Dynamics.faddeevJackiwMatrix`, `Dynamics.faddeevJackiwBracketMatrix`.
- **Constraint consistency & symplectic extension**: `Dynamics.zeroModeConstraint`,
  `Dynamics.liaoHuangMatrix`, `Dynamics.liaoHuangVec`, `Dynamics.bnwPhys`, `Dynamics.bnwMult`,
  `Dynamics.bnwLift`, `Dynamics.bnwExtendedOneForm`, `Dynamics.antiDiagSkewMatrix`,
  `Dynamics.IsGaugeZeroMode`.

## References

* Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, Jaime Manuel Cabrera, *Singular
  Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*, arXiv:2311.09407 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open scoped Matrix

/-! ### 1. Second-order coordinate momentum, velocity Hessian, and singular Lagrangians -/

section SecondOrder

variable {d : ℕ}

/-- Coordinate conjugate momentum $p_L(q, v)_j = \partial_{v_j} L(q, v)$ of a second-order
Lagrangian `L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ`. -/
noncomputable def lagrangianMomentum (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (q v : Fin d → ℝ) : Fin d → ℝ :=
  grad (fun u ↦ L (q, u)) v

theorem lagrangianMomentum_def (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q v : Fin d → ℝ) :
    lagrangianMomentum L q v = grad (fun u ↦ L (q, u)) v := (rfl)

@[simp, grind =]
theorem lagrangianMomentum_apply (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (q v : Fin d → ℝ) (j : Fin d) :
    lagrangianMomentum L q v j = partialDeriv j (fun u ↦ L (q, u)) v := (rfl)

/-- Coordinate velocity Hessian matrix $W_L(q, v)_{ij} = \partial_{v_i}(p_L(q, \cdot)_j)(v)$ of a
second-order Lagrangian `L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ`. -/
noncomputable def velocityHessianMatrix (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (q v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ partialDeriv i (fun u ↦ lagrangianMomentum L q u j) v

theorem velocityHessianMatrix_def (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q v : Fin d → ℝ) :
    velocityHessianMatrix L q v =
      Matrix.of fun i j ↦ partialDeriv i (fun u ↦ lagrangianMomentum L q u j) v := (rfl)

@[simp, grind =]
theorem velocityHessianMatrix_apply (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (q v : Fin d → ℝ) (i j : Fin d) :
    velocityHessianMatrix L q v i j =
      partialDeriv i (fun u ↦ partialDeriv j (fun w ↦ L (q, w)) u) v := (rfl)

/-- Predicate stating that a second-order Lagrangian `L` is singular everywhere on tangent space:
its velocity Hessian matrix has non-invertible determinant at all `(q, v)`. -/
def IsSingularLagrangian (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ q v : Fin d → ℝ, ¬IsUnit (velocityHessianMatrix L q v).det

theorem isSingularLagrangian_def (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) :
    IsSingularLagrangian L = (∀ q v : Fin d → ℝ, ¬IsUnit (velocityHessianMatrix L q v).det) :=
  (rfl)

@[simp, grind =]
theorem isSingularLagrangian_iff {L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} :
    IsSingularLagrangian L ↔ ∀ q v : Fin d → ℝ, (velocityHessianMatrix L q v).det = 0 := by
  simp [IsSingularLagrangian]

end SecondOrder

/-! ### 2. First-order Faddeev–Jackiw Lagrangians, symplectic matrices, and brackets -/

section FirstOrder

variable {n : ℕ}

/-- First-order Faddeev–Jackiw Lagrangian $\mathcal{L}_{a, V}(\xi, v) = a(\xi) \cdot v - V(\xi)$
on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def faddeevJackiwLagrangian (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  dotProduct (a x.1) x.2 - V x.1

theorem faddeevJackiwLagrangian_def (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    faddeevJackiwLagrangian a V x = dotProduct (a x.1) x.2 - V x.1 := (rfl)

@[simp, grind =]
theorem faddeevJackiwLagrangian_mk (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (ξ v : Fin n → ℝ) :
    faddeevJackiwLagrangian a V (ξ, v) = dotProduct (a ξ) v - V ξ := (rfl)

/-- Faddeev–Jackiw symplectic two-form matrix
$f_a(\xi)_{ij} = \partial_i a_j(\xi) - \partial_j a_i(\xi)$. -/
noncomputable def faddeevJackiwMatrix (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ

theorem faddeevJackiwMatrix_def (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwMatrix a ξ = Matrix.of fun i j ↦
      partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ := (rfl)

@[simp, grind =]
theorem faddeevJackiwMatrix_apply (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) (i j : Fin n) :
    faddeevJackiwMatrix a ξ i j =
      partialDeriv i (fun y ↦ a y j) ξ - partialDeriv j (fun y ↦ a y i) ξ := (rfl)

/-- Generalized Faddeev–Jackiw bracket matrix field $J_a(\xi) = (f_a(\xi))^{-1}$. -/
noncomputable def faddeevJackiwBracketMatrix (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (faddeevJackiwMatrix a ξ)⁻¹

theorem faddeevJackiwBracketMatrix_def (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwBracketMatrix a ξ = (faddeevJackiwMatrix a ξ)⁻¹ := (rfl)

@[simp, grind =]
theorem faddeevJackiwBracketMatrix_apply (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ)
    (i j : Fin n) :
    faddeevJackiwBracketMatrix a ξ i j = (faddeevJackiwMatrix a ξ)⁻¹ i j := (rfl)

end FirstOrder

/-! ### 3. Zero-mode constraints, Liao–Huang consistency, BNW extension, and gauge modes -/

section ReductionDefs

variable {n m : ℕ}

/-- Algebraic constraint function $\Omega_{v, V}(\xi) = v \cdot \nabla V(\xi)$ extracted by pairing
a vector `v` with the gradient of `V`. -/
noncomputable def zeroModeConstraint (v : Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  dotProduct v (grad V ξ)

theorem zeroModeConstraint_def (v : Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    zeroModeConstraint v V ξ = dotProduct v (grad V ξ) := (rfl)

@[simp, grind =]
theorem zeroModeConstraint_apply (v : Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    zeroModeConstraint v V ξ = dotProduct v (grad V ξ) := (rfl)

/-- Liao–Huang stacked `(n + m) × n` consistency matrix stacking `faddeevJackiwMatrix a ξ` over
`coordJacobianMatrix Ω ξ` (whose rows are the gradients of the constraints `Ω_α`). -/
noncomputable def liaoHuangMatrix (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) : Matrix (Fin (n + m)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases
    (fun i j ↦ faddeevJackiwMatrix a ξ i j)
    (fun α j ↦ partialDeriv j (fun y ↦ Ω y α) ξ))

theorem liaoHuangMatrix_def (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) :
    liaoHuangMatrix a Ω ξ = Matrix.of (Fin.addCases
      (fun i j ↦ faddeevJackiwMatrix a ξ i j)
      (fun α j ↦ partialDeriv j (fun y ↦ Ω y α) ξ)) := (rfl)

@[simp, grind =]
theorem liaoHuangMatrix_castAdd (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) (i j : Fin n) :
    liaoHuangMatrix a Ω ξ (Fin.castAdd m i) j = faddeevJackiwMatrix a ξ i j := by
  simp [liaoHuangMatrix]

@[simp, grind =]
theorem liaoHuangMatrix_natAdd (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (ξ : Fin n → ℝ) (α : Fin m) (j : Fin n) :
    liaoHuangMatrix a Ω ξ (Fin.natAdd n α) j = partialDeriv j (fun y ↦ Ω y α) ξ := by
  simp [liaoHuangMatrix]

/-- Liao–Huang stacked force vector `Z_{V, m}(ξ) = (∇V(ξ), 0) ∈ ℝ^{n + m}`. -/
noncomputable def liaoHuangVec (m : ℕ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : Fin (n + m) → ℝ :=
  Fin.addCases (grad V ξ) 0

theorem liaoHuangVec_def (m : ℕ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    liaoHuangVec m V ξ = Fin.addCases (grad V ξ) 0 := (rfl)

@[simp, grind =]
theorem liaoHuangVec_castAdd (m : ℕ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    liaoHuangVec m V ξ (Fin.castAdd m i) = partialDeriv i V ξ := by
  simp [liaoHuangVec]

@[simp, grind =]
theorem liaoHuangVec_natAdd (m : ℕ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) (α : Fin m) :
    liaoHuangVec m V ξ (Fin.natAdd n α) = 0 := by
  simp [liaoHuangVec]

/-- Physical coordinate projection `π_phys : ℝ^{n + m} → ℝ^n` onto the first `n` coordinates. -/
def bnwPhys (z : Fin (n + m) → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Fin.castAdd m i)

theorem bnwPhys_def (z : Fin (n + m) → ℝ) : bnwPhys z = fun i ↦ z (Fin.castAdd m i) := (rfl)

@[simp, grind =]
theorem bnwPhys_apply (z : Fin (n + m) → ℝ) (i : Fin n) :
    bnwPhys z i = z (Fin.castAdd m i) := (rfl)

/-- Lagrange-multiplier coordinate projection `π_mult : ℝ^{n + m} → ℝ^m` onto the last `m`
coordinates. -/
def bnwMult (z : Fin (n + m) → ℝ) : Fin m → ℝ :=
  fun α ↦ z (Fin.natAdd n α)

theorem bnwMult_def (z : Fin (n + m) → ℝ) : bnwMult z = fun α ↦ z (Fin.natAdd n α) := (rfl)

@[simp, grind =]
theorem bnwMult_apply (z : Fin (n + m) → ℝ) (α : Fin m) :
    bnwMult z α = z (Fin.natAdd n α) := (rfl)

/-- Lift `Ĥ(z) = H(π_phys z)` of a physical observable `H : (Fin n → ℝ) → ℝ` to the extended
Barcelos-Neto–Wotzasek phase space `Fin (n + m) → ℝ`. -/
def bnwLift (m : ℕ) (H : (Fin n → ℝ) → ℝ) (z : Fin (n + m) → ℝ) : ℝ :=
  H (bnwPhys z)

theorem bnwLift_def (m : ℕ) (H : (Fin n → ℝ) → ℝ) (z : Fin (n + m) → ℝ) :
    bnwLift m H z = H (bnwPhys z) := (rfl)

@[simp, grind =]
theorem bnwLift_apply (m : ℕ) (H : (Fin n → ℝ) → ℝ) (z : Fin (n + m) → ℝ) :
    bnwLift m H z = H (bnwPhys z) := (rfl)

/-- Barcelos-Neto–Wotzasek extended canonical one-form `a^(1)(z) = (a(π_phys z), Ω(π_phys z))` on
`Fin (n + m) → ℝ`. -/
def bnwExtendedOneForm (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) : Fin (n + m) → ℝ :=
  Fin.addCases (a (bnwPhys z)) (Ω (bnwPhys z))

theorem bnwExtendedOneForm_def (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) :
    bnwExtendedOneForm a Ω z = Fin.addCases (a (bnwPhys z)) (Ω (bnwPhys z)) := (rfl)

@[simp, grind =]
theorem bnwExtendedOneForm_castAdd (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (i : Fin n) :
    bnwExtendedOneForm a Ω z (Fin.castAdd m i) = a (bnwPhys z) i := by
  simp [bnwExtendedOneForm]

@[simp, grind =]
theorem bnwExtendedOneForm_natAdd (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (α : Fin m) :
    bnwExtendedOneForm a Ω z (Fin.natAdd n α) = Ω (bnwPhys z) α := by
  simp [bnwExtendedOneForm]

/-- Anti-diagonal $2k \times 2k$ skew-symmetric block matrix $\begin{pmatrix} 0 & A \\ -A^\top & 0
\end{pmatrix}$ indexed by `Fin (k + k)`. -/
def antiDiagSkewMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + k)) (Fin (k + k)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A (-A.transpose) 0)

theorem antiDiagSkewMatrix_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    antiDiagSkewMatrix A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A (-A.transpose) 0) :=
  (rfl)

@[simp, grind =]
theorem antiDiagSkewMatrix_castAdd_castAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    antiDiagSkewMatrix A (Fin.castAdd k i) (Fin.castAdd k j) = 0 := by
  have hi : finSumFinEquiv.symm (Fin.castAdd k i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  have hj : finSumFinEquiv.symm (Fin.castAdd k j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  rw [antiDiagSkewMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
  rfl

@[simp, grind =]
theorem antiDiagSkewMatrix_castAdd_addNat {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    antiDiagSkewMatrix A (Fin.castAdd k i) (j.addNat k) = A i j := by
  rw [← Fin.natAdd_eq_addNat]
  have hi : finSumFinEquiv.symm (Fin.castAdd k i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  rw [antiDiagSkewMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
  rfl

@[simp, grind =]
theorem antiDiagSkewMatrix_addNat_castAdd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    antiDiagSkewMatrix A (i.addNat k) (Fin.castAdd k j) = -A j i := by
  rw [← Fin.natAdd_eq_addNat]
  have hi : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  have hj : finSumFinEquiv.symm (Fin.castAdd k j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  rw [antiDiagSkewMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
  rfl

@[simp, grind =]
theorem antiDiagSkewMatrix_addNat_addNat {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    antiDiagSkewMatrix A (i.addNat k) (j.addNat k) = 0 := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat]
  have hi : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  have hj : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply (Sum.inr j)
  rw [antiDiagSkewMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
  rfl

/-- Predicate stating that `v : (Fin n → ℝ) → Fin n → ℝ` is a Montani–Wotzasek gauge zero mode of
`(a, V)`: `v` lies pointwise in the kernel of `faddeevJackiwMatrix a` and is orthogonal to `∇V`. -/
def IsGaugeZeroMode (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (v : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  IsKernelField (faddeevJackiwMatrix a) v ∧ ∀ ξ : Fin n → ℝ, dotProduct (v ξ) (grad V ξ) = 0

theorem isGaugeZeroMode_def (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (v : (Fin n → ℝ) → Fin n → ℝ) :
    IsGaugeZeroMode a V v =
      (IsKernelField (faddeevJackiwMatrix a) v ∧
        ∀ ξ : Fin n → ℝ, dotProduct (v ξ) (grad V ξ) = 0) := (rfl)

@[simp, grind =]
theorem isGaugeZeroMode_iff {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → Fin n → ℝ} :
    IsGaugeZeroMode a V v ↔
      (∀ ξ : Fin n → ℝ, (faddeevJackiwMatrix a ξ).mulVec (v ξ) = 0) ∧
        ∀ ξ : Fin n → ℝ, dotProduct (v ξ) (grad V ξ) = 0 := by
  simp [IsGaugeZeroMode, isKernelField_iff]

end ReductionDefs

end Dynamics
