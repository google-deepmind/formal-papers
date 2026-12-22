module

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quasilinear Systems, Picard Iteration, and Mixed Picard–Newton Solvers

Operator-theoretic and finite-dimensional matrix theory for iterative solvers of quasilinear and
nonlinear equations $F(x) = A(x)x - b(x) = 0$ on real normed vector spaces:

- **Quasilinear operators and Picard step equivalence**: normed-space residual
  `quasilinearResidual` and finite-dimensional matrix residual `matrixQuasilinearResidual`,
  frozen-coefficient (`IsPicardNext`, `IsMatrixPicardNext`) versus incremental residual
  (`IsPicardStep`, `IsMatrixPicardStep`) formulations and their exact equivalences, explicit
  `picardMap`, `picardDir`, `relaxedPicardStep`, `picardIter`, `relaxedPicardIter`, fixed-point
  root characterizations, and 1-step exactness for state-independent linear operators.
- **Banach contraction Q-linear convergence**: uniqueness of roots on invariant sets, geometric
  error decay, topological convergence, and `Optimization.ConvergesQLinearlyTo` for `picardIter`
  under `LipschitzOnWith K (picardMap A b) s` with `(K : ℝ) < 1`, together with convex-set
  invariance and strict contraction `1 - ω + ω * K < 1` for `relaxedPicardStep` (`ω ∈ (0, 1]`).
- **Newton–Raphson iteration and local Q-quadratic convergence**: normed-space and matrix
  linearized Newton equations (`IsNewtonStep`, `IsMatrixNewtonStep`), `newtonDir`, `newtonStep`,
  `newtonIter`, 1-step exactness on affine operators, sharp convex-set Banach-space quadratic
  Taylor remainder bound `norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`, single-step
  quadratic error bound `‖newtonStep J F x - xStar‖ ≤ (M * L / 2) * ‖x - xStar‖ ^ 2`, closed-ball
  invariance, and Q-superlinear trajectory convergence.
- **Two-stage Mixed Picard–Newton solver**: `mixedPicardNewtonStep`, `mixedPicardNewtonIter`,
  phase-splitting identities, and global-to-quadratic (and Q-superlinear) convergence from
  arbitrary initial guesses in a Picard contraction domain into Newton's quadratic basin.
- **Planar witnesses on `EuclideanSpace ℝ (Fin 2)`**: joint nonlinear quasilinear witness
  instantiating Picard contraction, Newton quadratic convergence, and Mixed Picard–Newton
  global-to-quadratic convergence, alongside a planar rotation sharpness counterexample for `K = 1`.

## Main declarations

- Quasilinear residuals & Picard steps: `quasilinearResidual`, `matrixQuasilinearResidual`,
  `IsPicardNext`, `IsPicardStep`, `isPicardNext_add_iff_isPicardStep`, `IsMatrixPicardNext`,
  `IsMatrixPicardStep`, `isMatrixPicardNext_add_iff_isMatrixPicardStep`, `picardMap`, `picardDir`,
  `relaxedPicardStep`, `picardIter`, `relaxedPicardIter`, `relaxedPicardStep_one`,
  `relaxedPicardStep_eq_affine`, `picardMap_eq_self_iff_quasilinearResidual_eq_zero`,
  `quasilinearResidual_picardMap_const`, `picardIter_const_of_pos`.
- Picard & relaxed Picard contraction: `eq_of_quasilinearResidual_eq_zero_of_lipschitzOnWith`,
  `norm_picardIter_sub_le`, `tendsto_picardIter_of_lipschitzOnWith`,
  `convergesQLinearlyTo_picardIter`, `mapsTo_relaxedPicardStep`,
  `norm_relaxedPicardStep_sub_le`, `relaxedPicardRate_lt_one`,
  `norm_relaxedPicardIter_sub_le`, `tendsto_relaxedPicardIter_of_lipschitzOnWith`,
  `convergesQLinearlyTo_relaxedPicardIter`.
- Newton–Raphson & local quadratic convergence: `IsNewtonStep`, `IsMatrixNewtonStep`,
  `newtonDir`, `newtonStep`, `newtonIter`, `newtonStep_affine`, `newtonIter_affine_of_pos`,
  `norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`, `norm_newtonStep_sub_le`,
  `newtonIter_mem_closedBall`, `norm_newtonIter_succ_sub_le`, `norm_newtonIter_sub_le_pow_mul`,
  `tendsto_newtonIter`, `convergesQSuperlinearlyTo_newtonIter`.
- Mixed Picard–Newton solver: `mixedPicardNewtonStep`, `mixedPicardNewtonIter`,
  `mixedPicardNewtonIter_eq_picardIter_of_le`, `mixedPicardNewtonIter_add`,
  `exists_mixedPicardNewton_global_to_quadratic`,
  `exists_mixedPicardNewton_quasilinear_global_to_quadratic`.
- Planar witnesses: `planarDiagEquiv`, `planarCubicOp`, `planarCubicRhs`, `planarCubicJac`,
  `exists_planar_picard_newton_mixed_witness`, `exists_planar_noncontractive_picard_counterexample`.

## References

* Denis Anuprienko, *Comparison of nonlinear solvers within continuation method for steady-state
  variably saturated groundwater flow modeling*, arXiv:2105.12511 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Quasilinear Operators, Picard Equations, and Relaxed Picard Iteration -/

section MatrixPicard

variable {I : Type*} [Fintype I]

/-- Finite-dimensional matrix quasilinear residual `F(x) = A(x) *ᵥ x - b(x)` on `I → ℝ`. -/
def matrixQuasilinearResidual (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x : I → ℝ) : I → ℝ :=
  A x *ᵥ x - b x

lemma matrixQuasilinearResidual_def (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ)) :
    matrixQuasilinearResidual A b = fun x ↦ A x *ᵥ x - b x := rfl

@[simp, grind =]
lemma matrixQuasilinearResidual_apply (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x : I → ℝ) : matrixQuasilinearResidual A b x = A x *ᵥ x - b x := rfl

@[grind =]
lemma matrixQuasilinearResidual_eq_zero_iff {A : (I → ℝ) → Matrix I I ℝ}
    {b : (I → ℝ) → (I → ℝ)} {x : I → ℝ} :
    matrixQuasilinearResidual A b x = 0 ↔ A x *ᵥ x = b x :=
  sub_eq_zero

/-- Frozen-coefficient matrix Picard equation `A(x) *ᵥ y = b(x)` for the next iterate `y`. -/
def IsMatrixPicardNext (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x y : I → ℝ) : Prop :=
  A x *ᵥ y = b x

lemma isMatrixPicardNext_def (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x y : I → ℝ) : IsMatrixPicardNext A b x y = (A x *ᵥ y = b x) := rfl

@[simp, grind =]
lemma isMatrixPicardNext_iff {A : (I → ℝ) → Matrix I I ℝ} {b : (I → ℝ) → (I → ℝ)}
    {x y : I → ℝ} : IsMatrixPicardNext A b x y ↔ A x *ᵥ y = b x := Iff.rfl

/-- Incremental residual form `A(x) *ᵥ d = -matrixQuasilinearResidual A b x` of the matrix Picard
step `d`. -/
def IsMatrixPicardStep (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x d : I → ℝ) : Prop :=
  A x *ᵥ d = -matrixQuasilinearResidual A b x

lemma isMatrixPicardStep_def (A : (I → ℝ) → Matrix I I ℝ) (b : (I → ℝ) → (I → ℝ))
    (x d : I → ℝ) :
    IsMatrixPicardStep A b x d = (A x *ᵥ d = -matrixQuasilinearResidual A b x) := rfl

@[simp, grind =]
lemma isMatrixPicardStep_iff {A : (I → ℝ) → Matrix I I ℝ} {b : (I → ℝ) → (I → ℝ)}
    {x d : I → ℝ} :
    IsMatrixPicardStep A b x d ↔ A x *ᵥ d = -matrixQuasilinearResidual A b x := Iff.rfl

/-- Exact equivalence between the frozen-coefficient matrix Picard equation `A(x) *ᵥ (x + d) = b(x)`
and the incremental residual equation `A(x) *ᵥ d = -matrixQuasilinearResidual A b x`. -/
theorem mulVec_add_eq_iff_eq_neg_matrixQuasilinearResidual {A : (I → ℝ) → Matrix I I ℝ}
    {b : (I → ℝ) → (I → ℝ)} {x d : I → ℝ} :
    A x *ᵥ (x + d) = b x ↔ A x *ᵥ d = -matrixQuasilinearResidual A b x := by
  rw [Matrix.mulVec_add, matrixQuasilinearResidual_apply, neg_sub]
  constructor <;> intro h
  · exact eq_sub_of_add_eq' h
  · rw [h, add_sub_cancel]

/-- Predicate form of the equivalence between frozen-coefficient and incremental matrix Picard
steps. -/
theorem isMatrixPicardNext_add_iff_isMatrixPicardStep {A : (I → ℝ) → Matrix I I ℝ}
    {b : (I → ℝ) → (I → ℝ)} {x d : I → ℝ} :
    IsMatrixPicardNext A b x (x + d) ↔ IsMatrixPicardStep A b x d :=
  mulVec_add_eq_iff_eq_neg_matrixQuasilinearResidual

/-- Finite-dimensional matrix Newton equation `J(x) *ᵥ d = -F(x)` on `I → ℝ`. -/
def IsMatrixNewtonStep (J : (I → ℝ) → Matrix I I ℝ) (F : (I → ℝ) → (I → ℝ))
    (x d : I → ℝ) : Prop :=
  J x *ᵥ d = -F x

lemma isMatrixNewtonStep_def (J : (I → ℝ) → Matrix I I ℝ) (F : (I → ℝ) → (I → ℝ))
    (x d : I → ℝ) : IsMatrixNewtonStep J F x d = (J x *ᵥ d = -F x) := rfl

@[simp, grind =]
lemma isMatrixNewtonStep_iff {J : (I → ℝ) → Matrix I I ℝ} {F : (I → ℝ) → (I → ℝ)}
    {x d : I → ℝ} : IsMatrixNewtonStep J F x d ↔ J x *ᵥ d = -F x := Iff.rfl

end MatrixPicard

section NormedPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed-space quasilinear residual operator `F(x) = A(x)x - b(x)`. -/
def quasilinearResidual (A : E → E →L[ℝ] E) (b : E → E) (x : E) : E :=
  A x x - b x

lemma quasilinearResidual_def (A : E → E →L[ℝ] E) (b : E → E) :
    quasilinearResidual A b = fun x ↦ A x x - b x := rfl

@[simp, grind =]
lemma quasilinearResidual_apply (A : E → E →L[ℝ] E) (b : E → E) (x : E) :
    quasilinearResidual A b x = A x x - b x := rfl

@[grind =]
lemma quasilinearResidual_eq_zero_iff {A : E → E →L[ℝ] E} {b : E → E} {x : E} :
    quasilinearResidual A b x = 0 ↔ A x x = b x :=
  sub_eq_zero

/-- Frozen-coefficient Picard equation `A(x)y = b(x)` for the next iterate `y` at state `x`. -/
def IsPicardNext (A : E → E →L[ℝ] E) (b : E → E) (x y : E) : Prop :=
  A x y = b x

lemma isPicardNext_def (A : E → E →L[ℝ] E) (b : E → E) (x y : E) :
    IsPicardNext A b x y = (A x y = b x) := rfl

@[simp, grind =]
lemma isPicardNext_iff {A : E → E →L[ℝ] E} {b : E → E} {x y : E} :
    IsPicardNext A b x y ↔ A x y = b x := Iff.rfl

/-- Incremental residual form `A(x)d = -quasilinearResidual A b x` of the Picard step `d`. -/
def IsPicardStep (A : E → E →L[ℝ] E) (b : E → E) (x d : E) : Prop :=
  A x d = -quasilinearResidual A b x

lemma isPicardStep_def (A : E → E →L[ℝ] E) (b : E → E) (x d : E) :
    IsPicardStep A b x d = (A x d = -quasilinearResidual A b x) := rfl

@[simp, grind =]
lemma isPicardStep_iff {A : E → E →L[ℝ] E} {b : E → E} {x d : E} :
    IsPicardStep A b x d ↔ A x d = -quasilinearResidual A b x := Iff.rfl

/-- Exact equivalence between the frozen-coefficient Picard equation `A(x)(x + d) = b(x)` and the
incremental residual equation `A(x)d = -quasilinearResidual A b x`. -/
theorem apply_add_eq_iff_eq_neg_quasilinearResidual {A : E → E →L[ℝ] E} {b : E → E} {x d : E} :
    A x (x + d) = b x ↔ A x d = -quasilinearResidual A b x := by
  rw [map_add, quasilinearResidual_apply, neg_sub]
  constructor <;> intro h
  · exact eq_sub_of_add_eq' h
  · rw [h, add_sub_cancel]

/-- Predicate equivalence between `IsPicardNext A b x (x + d)` and `IsPicardStep A b x d`. -/
theorem isPicardNext_add_iff_isPicardStep {A : E → E →L[ℝ] E} {b : E → E} {x d : E} :
    IsPicardNext A b x (x + d) ↔ IsPicardStep A b x d :=
  apply_add_eq_iff_eq_neg_quasilinearResidual

/-- Explicit Picard fixed-point map `G(x) = (A x)⁻¹ (b x)` when each `A x` is a continuous linear
automorphism. -/
def picardMap (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) : E :=
  (A x).symm (b x)

lemma picardMap_def (A : E → E ≃L[ℝ] E) (b : E → E) :
    picardMap A b = fun x ↦ (A x).symm (b x) := rfl

@[simp, grind =]
lemma picardMap_apply (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) :
    picardMap A b x = (A x).symm (b x) := rfl

/-- Explicit Picard step increment `d_P(x) = picardMap A b x - x`. -/
def picardDir (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) : E :=
  picardMap A b x - x

lemma picardDir_def (A : E → E ≃L[ℝ] E) (b : E → E) :
    picardDir A b = fun x ↦ picardMap A b x - x := rfl

@[simp, grind =]
lemma picardDir_apply (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) :
    picardDir A b x = (A x).symm (b x) - x := rfl

/-- The Picard direction equals `-(A x)⁻¹ F(x)` where `F` is the quasilinear residual. -/
theorem picardDir_eq_neg_symm_quasilinearResidual (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) :
    picardDir A b x = -(A x).symm (quasilinearResidual (fun y ↦ (A y : E →L[ℝ] E)) b x) := by
  simp [map_sub]

/-- Relaxed (damped) Picard step `G_ω(x) = x + ω • (G(x) - x)`. -/
def relaxedPicardStep (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x : E) : E :=
  x + ω • picardDir A b x

lemma relaxedPicardStep_def (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) :
    relaxedPicardStep A b ω = fun x ↦ x + ω • picardDir A b x := rfl

lemma relaxedPicardStep_apply (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x : E) :
    relaxedPicardStep A b ω x = x + ω • picardDir A b x := rfl

@[simp, grind =]
lemma relaxedPicardStep_zero (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) :
    relaxedPicardStep A b 0 x = x := by
  simp [relaxedPicardStep_def]

/-- At unit relaxation `ω = 1`, `relaxedPicardStep` coincides with `picardMap`. -/
@[simp, grind =]
theorem relaxedPicardStep_one (A : E → E ≃L[ℝ] E) (b : E → E) (x : E) :
    relaxedPicardStep A b 1 x = picardMap A b x := by
  simp [relaxedPicardStep_def]

/-- Convex-combination identity `relaxedPicardStep A b ω x = (1 - ω) • x + ω • picardMap A b x`. -/
@[grind =]
theorem relaxedPicardStep_eq_affine (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x : E) :
    relaxedPicardStep A b ω x = (1 - ω) • x + ω • picardMap A b x := by
  rw [relaxedPicardStep_apply, picardDir_def, smul_sub, sub_smul, one_smul]
  abel

/-- Picard iterate sequence `x^k = G^k(x₀)` starting from `x₀`. -/
def picardIter (A : E → E ≃L[ℝ] E) (b : E → E) (x₀ : E) (k : ℕ) : E :=
  (picardMap A b)^[k] x₀

lemma picardIter_def (A : E → E ≃L[ℝ] E) (b : E → E) (x₀ : E) (k : ℕ) :
    picardIter A b x₀ k = (picardMap A b)^[k] x₀ := rfl

@[simp, grind =]
lemma picardIter_zero (A : E → E ≃L[ℝ] E) (b : E → E) (x₀ : E) :
    picardIter A b x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma picardIter_succ (A : E → E ≃L[ℝ] E) (b : E → E) (x₀ : E) (k : ℕ) :
    picardIter A b x₀ (k + 1) = picardMap A b (picardIter A b x₀ k) :=
  Function.iterate_succ_apply' (picardMap A b) k x₀

/-- Relaxed Picard iterate sequence `x_ω^k = G_ω^k(x₀)` starting from `x₀`. -/
def relaxedPicardIter (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x₀ : E) (k : ℕ) : E :=
  (relaxedPicardStep A b ω)^[k] x₀

lemma relaxedPicardIter_def (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x₀ : E) (k : ℕ) :
    relaxedPicardIter A b ω x₀ k = (relaxedPicardStep A b ω)^[k] x₀ := rfl

@[simp, grind =]
lemma relaxedPicardIter_zero (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x₀ : E) :
    relaxedPicardIter A b ω x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma relaxedPicardIter_succ (A : E → E ≃L[ℝ] E) (b : E → E) (ω : ℝ) (x₀ : E) (k : ℕ) :
    relaxedPicardIter A b ω x₀ (k + 1) =
      relaxedPicardStep A b ω (relaxedPicardIter A b ω x₀ k) :=
  Function.iterate_succ_apply' (relaxedPicardStep A b ω) k x₀

/-- Fixed-point characterization: `picardMap A b x = x` holds iff `x` is a root of the quasilinear
residual `A(x)x - b(x) = 0`. -/
theorem picardMap_eq_self_iff_quasilinearResidual_eq_zero {A : E → E ≃L[ℝ] E} {b : E → E}
    {x : E} :
    picardMap A b x = x ↔ quasilinearResidual (fun y ↦ (A y : E →L[ℝ] E)) b x = 0 := by
  rw [picardMap_apply, quasilinearResidual_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [← h]⟩
  have h1 := (A x).apply_symm_apply (b x)
  rwa [h] at h1

/-- Fixed-point characterization for `relaxedPicardStep` at any nonzero relaxation `ω ≠ 0`. -/
theorem relaxedPicardStep_eq_self_iff_quasilinearResidual_eq_zero {A : E → E ≃L[ℝ] E} {b : E → E}
    {ω : ℝ} (hω : ω ≠ 0) {x : E} :
    relaxedPicardStep A b ω x = x ↔
      quasilinearResidual (fun y ↦ (A y : E →L[ℝ] E)) b x = 0 := by
  rw [relaxedPicardStep_apply, add_eq_left, smul_eq_zero_iff_right hω, picardDir_def]
  dsimp only
  rw [sub_eq_zero, picardMap_eq_self_iff_quasilinearResidual_eq_zero]

/-- One-step exactness for state-independent linear equations: when `A` and `b` are constant, a
single Picard step produces an exact root of `quasilinearResidual` from any initial guess `x`. -/
theorem quasilinearResidual_picardMap_const (A₀ : E ≃L[ℝ] E) (b₀ x : E) :
    quasilinearResidual (fun _ ↦ (A₀ : E →L[ℝ] E)) (fun _ ↦ b₀)
      (picardMap (fun _ ↦ A₀) (fun _ ↦ b₀) x) = 0 := by
  simp

/-- For state-independent `A₀` and `b₀`, every positive Picard iterate equals the exact linear
solution `A₀.symm b₀`. -/
theorem picardIter_const_of_pos (A₀ : E ≃L[ℝ] E) (b₀ x₀ : E) {k : ℕ} (hk : 0 < k) :
    picardIter (fun _ ↦ A₀) (fun _ ↦ b₀) x₀ k = A₀.symm b₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp

/-! ### 2. Picard Banach Contraction and Damped Picard Q-Linear Convergence -/

/-- Invariance of `s` under `picardMap A b` keeps all Picard iterates inside `s`. -/
theorem picardIter_mem_of_mapsTo {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E}
    (hs : MapsTo (picardMap A b) s s) {x₀ : E} (hx₀ : x₀ ∈ s) (k : ℕ) :
    picardIter A b x₀ k ∈ s := by
  induction k with
  | zero => exact hx₀
  | succ k ih => simpa only [picardIter_succ] using hs ih

/-- Uniqueness of the quasilinear root inside any set `s` on which `picardMap A b` is
`K`-Lipschitz with `(K : ℝ) < 1`. -/
theorem eq_of_quasilinearResidual_eq_zero_of_lipschitzOnWith {A : E → E ≃L[ℝ] E} {b : E → E}
    {s : Set E} {K : ℝ≥0} (hlip : LipschitzOnWith K (picardMap A b) s) (hK : (K : ℝ) < 1)
    {xStar yStar : E} (hx : xStar ∈ s) (hy : yStar ∈ s)
    (hfx : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    (hfy : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b yStar = 0) :
    yStar = xStar := by
  have hgx : picardMap A b xStar = xStar :=
    picardMap_eq_self_iff_quasilinearResidual_eq_zero.mpr hfx
  have hgy : picardMap A b yStar = yStar :=
    picardMap_eq_self_iff_quasilinearResidual_eq_zero.mpr hfy
  have hle : ‖yStar - xStar‖ ≤ (K : ℝ) * ‖yStar - xStar‖ := by
    calc
      ‖yStar - xStar‖ = ‖picardMap A b yStar - picardMap A b xStar‖ := by rw [hgx, hgy]
      _ ≤ (K : ℝ) * ‖yStar - xStar‖ := hlip.norm_sub_le hy hx
  have h0 : ‖yStar - xStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (yStar - xStar)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- One-step Lipschitz error contraction for `picardIter` on an invariant set `s`. -/
theorem norm_picardIter_succ_sub_le {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E} {K : ℝ≥0}
    (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) (k : ℕ) :
    ‖picardIter A b x₀ (k + 1) - xStar‖ ≤ (K : ℝ) * ‖picardIter A b x₀ k - xStar‖ := by
  have hfix : picardMap A b xStar = xStar :=
    picardMap_eq_self_iff_quasilinearResidual_eq_zero.mpr hroot
  have hmem : picardIter A b x₀ k ∈ s := picardIter_mem_of_mapsTo hs hx₀ k
  calc
    ‖picardIter A b x₀ (k + 1) - xStar‖
        = ‖picardMap A b (picardIter A b x₀ k) - picardMap A b xStar‖ := by
          rw [picardIter_succ, hfix]
    _ ≤ (K : ℝ) * ‖picardIter A b x₀ k - xStar‖ := hlip.norm_sub_le hmem hxStar

/-- A priori geometric error bound `‖picardIter A b x₀ k - xStar‖ ≤ K ^ k * ‖x₀ - xStar‖` on a
`picardMap`-invariant set `s`. -/
theorem norm_picardIter_sub_le {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E} {K : ℝ≥0}
    (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) (k : ℕ) :
    ‖picardIter A b x₀ k - xStar‖ ≤ (K : ℝ) ^ k * ‖x₀ - xStar‖ := by
  have hd := Optimization.dist_le_pow_mul_of_forall_ge (x := picardIter A b x₀) (xStar := xStar)
    (N := 0) K.coe_nonneg
    (fun l _ ↦ by simpa only [dist_eq_norm] using
      norm_picardIter_succ_sub_le hs hlip hxStar hroot hx₀ l) k
  simpa only [dist_eq_norm, zero_add, picardIter_zero] using hd

/-- Topological convergence of `picardIter A b x₀` to `xStar` when `picardMap A b` is a
`K`-contraction (`(K : ℝ) < 1`) on an invariant set `s`. -/
theorem tendsto_picardIter_of_lipschitzOnWith {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E}
    {K : ℝ≥0} (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    (hK : (K : ℝ) < 1) {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    Tendsto (picardIter A b x₀) atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ k * ‖x₀ - xStar‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hK).mul_const ‖x₀ - xStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_picardIter_sub_le hs hlip hxStar hroot hx₀) hpow

/-- Q-linear convergence of `picardIter A b x₀` to `xStar` with contraction factor `(K : ℝ)` when
`0 < (K : ℝ) < 1`. -/
theorem convergesQLinearlyTo_picardIter {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E} {K : ℝ≥0}
    (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    (hK0 : 0 < (K : ℝ)) (hK1 : (K : ℝ) < 1) {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    Optimization.ConvergesQLinearlyTo (picardIter A b x₀) xStar (K : ℝ) :=
  ⟨hK0, hK1, Eventually.of_forall fun k ↦ by
    simpa only [dist_eq_norm] using norm_picardIter_succ_sub_le hs hlip hxStar hroot hx₀ k⟩

/-- Convexity and `picardMap`-invariance of `s` imply invariance under `relaxedPicardStep A b ω`
for every `ω ∈ [0, 1]`. -/
theorem mapsTo_relaxedPicardStep {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E}
    (hconv : Convex ℝ s) (hs : MapsTo (picardMap A b) s s) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
    MapsTo (relaxedPicardStep A b ω) s s := fun x hx ↦ by
  rw [relaxedPicardStep_eq_affine]
  exact hconv hx (hs hx) (sub_nonneg.mpr hω.2) hω.1 (sub_add_cancel 1 ω)

/-- Lipschitz bound `‖G_ω(x) - G_ω(y)‖ ≤ (1 - ω + ω * K) * ‖x - y‖` for `relaxedPicardStep` on `s`
when `ω ∈ [0, 1]`. -/
theorem norm_relaxedPicardStep_sub_le {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E} {K : ℝ≥0}
    (hlip : LipschitzOnWith K (picardMap A b) s) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖relaxedPicardStep A b ω x - relaxedPicardStep A b ω y‖ ≤
      (1 - ω + ω * (K : ℝ)) * ‖x - y‖ := by
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have hsub : relaxedPicardStep A b ω x - relaxedPicardStep A b ω y =
      (1 - ω) • (x - y) + ω • (picardMap A b x - picardMap A b y) := by
    rw [relaxedPicardStep_eq_affine, relaxedPicardStep_eq_affine, smul_sub, smul_sub]
    abel
  calc
    ‖relaxedPicardStep A b ω x - relaxedPicardStep A b ω y‖
        ≤ ‖(1 - ω) • (x - y)‖ + ‖ω • (picardMap A b x - picardMap A b y)‖ := by
          rw [hsub]; exact norm_add_le _ _
    _ = (1 - ω) * ‖x - y‖ + ω * ‖picardMap A b x - picardMap A b y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ω, Real.norm_of_nonneg hω.1]
    _ ≤ (1 - ω) * ‖x - y‖ + ω * ((K : ℝ) * ‖x - y‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlip.norm_sub_le hx hy) hω.1)
    _ = (1 - ω + ω * (K : ℝ)) * ‖x - y‖ := by ring

/-- Strict contraction inequality `1 - ω + ω * K < 1` for damped Picard with `ω ∈ (0, 1]` and
`(K : ℝ) < 1`. -/
theorem relaxedPicardRate_lt_one {K : ℝ≥0} (hK : (K : ℝ) < 1) {ω : ℝ} (hω : ω ∈ Ioc (0 : ℝ) 1) :
    1 - ω + ω * (K : ℝ) < 1 := by
  nlinarith [hω.1]

/-- Geometric error bound for `relaxedPicardIter` on a convex `picardMap`-invariant set `s`. -/
theorem norm_relaxedPicardIter_sub_le {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E} {K : ℝ≥0}
    (hconv : Convex ℝ s) (hs : MapsTo (picardMap A b) s s)
    (hlip : LipschitzOnWith K (picardMap A b) s) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1)
    {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) (k : ℕ) :
    ‖relaxedPicardIter A b ω x₀ k - xStar‖ ≤
      (1 - ω + ω * (K : ℝ)) ^ k * ‖x₀ - xStar‖ := by
  have hfixG : picardMap A b xStar = xStar :=
    picardMap_eq_self_iff_quasilinearResidual_eq_zero.mpr hroot
  have hfix : relaxedPicardStep A b ω xStar = xStar := by
    rw [relaxedPicardStep_eq_affine, hfixG, ← add_smul, sub_add_cancel, one_smul]
  have hmap : MapsTo (relaxedPicardStep A b ω) s s := mapsTo_relaxedPicardStep hconv hs hω
  have hrate_nn : 0 ≤ 1 - ω + ω * (K : ℝ) := by
    nlinarith [hω.1, hω.2, K.coe_nonneg]
  have hmem : ∀ j : ℕ, relaxedPicardIter A b ω x₀ j ∈ s := fun j ↦ by
    induction j with
    | zero => exact hx₀
    | succ j ih => simpa only [relaxedPicardIter_succ] using hmap ih
  have hd := Optimization.dist_le_pow_mul_of_forall_ge
    (x := relaxedPicardIter A b ω x₀) (xStar := xStar) (N := 0) hrate_nn
    (fun l _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖relaxedPicardIter A b ω x₀ (l + 1) - xStar‖
            = ‖relaxedPicardStep A b ω (relaxedPicardIter A b ω x₀ l) -
                relaxedPicardStep A b ω xStar‖ := by rw [relaxedPicardIter_succ, hfix]
        _ ≤ (1 - ω + ω * (K : ℝ)) * ‖relaxedPicardIter A b ω x₀ l - xStar‖ :=
            norm_relaxedPicardStep_sub_le hlip hω (hmem l) hxStar) k
  simpa only [dist_eq_norm, zero_add, relaxedPicardIter_zero] using hd

/-- Topological convergence of `relaxedPicardIter` on a convex invariant set `s` for every
relaxation parameter `ω ∈ (0, 1]` when `(K : ℝ) < 1`. -/
theorem tendsto_relaxedPicardIter_of_lipschitzOnWith {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E}
    {K : ℝ≥0} (hconv : Convex ℝ s) (hs : MapsTo (picardMap A b) s s)
    (hlip : LipschitzOnWith K (picardMap A b) s) (hK : (K : ℝ) < 1)
    {ω : ℝ} (hω : ω ∈ Ioc (0 : ℝ) 1) {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    Tendsto (relaxedPicardIter A b ω x₀) atTop (𝓝 xStar) := by
  have hIcc : ω ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hω
  have hrate_nn : 0 ≤ 1 - ω + ω * (K : ℝ) := by nlinarith [hω.1, hω.2, K.coe_nonneg]
  have hrate_lt : 1 - ω + ω * (K : ℝ) < 1 := relaxedPicardRate_lt_one hK hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ (1 - ω + ω * (K : ℝ)) ^ k * ‖x₀ - xStar‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nn hrate_lt).mul_const ‖x₀ - xStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_relaxedPicardIter_sub_le hconv hs hlip hIcc hxStar hroot hx₀) hpow

/-- Q-linear convergence of `relaxedPicardIter` with contraction factor `1 - ω + ω * K` when
`ω ∈ (0, 1]`, `(K : ℝ) < 1`, and `0 < 1 - ω + ω * (K : ℝ)`. -/
theorem convergesQLinearlyTo_relaxedPicardIter {A : E → E ≃L[ℝ] E} {b : E → E} {s : Set E}
    {K : ℝ≥0} (hconv : Convex ℝ s) (hs : MapsTo (picardMap A b) s s)
    (hlip : LipschitzOnWith K (picardMap A b) s) (hK : (K : ℝ) < 1)
    {ω : ℝ} (hω : ω ∈ Ioc (0 : ℝ) 1) (hpos : 0 < 1 - ω + ω * (K : ℝ))
    {xStar : E} (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    Optimization.ConvergesQLinearlyTo (relaxedPicardIter A b ω x₀) xStar
      (1 - ω + ω * (K : ℝ)) := by
  have hIcc : ω ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hω
  have hfix : relaxedPicardStep A b ω xStar = xStar :=
    (relaxedPicardStep_eq_self_iff_quasilinearResidual_eq_zero hω.1.ne').mpr hroot
  have hmap : MapsTo (relaxedPicardStep A b ω) s s := mapsTo_relaxedPicardStep hconv hs hIcc
  have hmem : ∀ k : ℕ, relaxedPicardIter A b ω x₀ k ∈ s := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih => simpa only [relaxedPicardIter_succ] using hmap ih
  refine ⟨hpos, relaxedPicardRate_lt_one hK hω, Eventually.of_forall fun k ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖relaxedPicardIter A b ω x₀ (k + 1) - xStar‖
        = ‖relaxedPicardStep A b ω (relaxedPicardIter A b ω x₀ k) -
            relaxedPicardStep A b ω xStar‖ := by rw [relaxedPicardIter_succ, hfix]
    _ ≤ (1 - ω + ω * (K : ℝ)) * ‖relaxedPicardIter A b ω x₀ k - xStar‖ :=
        norm_relaxedPicardStep_sub_le hlip hIcc (hmem k) hxStar

end NormedPicard

/-! ### 3. Newton–Raphson Iteration and Local Q-Quadratic Convergence -/

section QuadraticTaylor

/-- Sharp Banach-space quadratic Taylor remainder bound on a convex set `s`: if `F : E → Y` has
Fréchet derivative `J z` at every `z ∈ s` and `J` is `L`-Lipschitz on `s`, then
`‖F y - F x - J x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ s`. -/
theorem norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {J : E → E →L[ℝ] Y} {s : Set E} {L : ℝ≥0}
    (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasFDerivAt F (J z) z) (hJ : LipschitzOnWith L J s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖F y - F x - J x (y - x)‖ ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let φ : ℝ → Y := fun t ↦ F (x + t • d) - F x - t • J x d
  let φ' : ℝ → Y := fun t ↦ (J (x + t • d) - J x) d
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ s := fun t ht ↦ by
    have haff : x + t • d = (1 - t) • x + t • y := by simp [d, sub_smul, smul_sub]; abel
    rw [haff]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h1 : HasDerivAt (fun τ : ℝ ↦ F (x + τ • d)) (J (x + t • d) d) t :=
      (hF (x + t • d) (hseg t ht)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • J x d) (J x d) t := by
      simpa using (hasDerivAt_id t).smul_const (J x d)
    simpa [φ, φ', sub_apply] using (h1.sub_const (F x)).fun_sub h2
  let B : ℝ → ℝ := fun t ↦ ((L : ℝ) / 2) * ‖d‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ (L : ℝ) * ‖d‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    convert hp.const_mul (((L : ℝ) / 2) * ‖d‖ ^ 2) using 1
    simp only [B']
    ring
  have h0 : ‖φ 0‖ ≤ B 0 := by simp [φ, B]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    calc
      ‖(J (x + t • d) - J x) d‖
          ≤ ‖J (x + t • d) - J x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L : ℝ) * ‖(x + t • d) - x‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hJ.norm_sub_le (hseg t htIcc) hx) (norm_nonneg d)
      _ = B' t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          simp only [B']
          ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB hbound (right_mem_Icc.mpr zero_le_one)
  simpa [φ, B, d] using h1

end QuadraticTaylor

section NormedNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearized Newton–Raphson step equation `J(x)d = -F(x)` on a real normed space. -/
def IsNewtonStep (J : E → E →L[ℝ] E) (F : E → E) (x d : E) : Prop :=
  J x d = -F x

lemma isNewtonStep_def (J : E → E →L[ℝ] E) (F : E → E) (x d : E) :
    IsNewtonStep J F x d = (J x d = -F x) := rfl

@[simp, grind =]
lemma isNewtonStep_iff {J : E → E →L[ℝ] E} {F : E → E} {x d : E} :
    IsNewtonStep J F x d ↔ J x d = -F x := Iff.rfl

/-- Explicit Newton step direction `d_N(x) = -(J x)⁻¹ (F x)`. -/
def newtonDir (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) : E :=
  -(J x).symm (F x)

lemma newtonDir_def (J : E → E ≃L[ℝ] E) (F : E → E) :
    newtonDir J F = fun x ↦ -(J x).symm (F x) := rfl

@[simp, grind =]
lemma newtonDir_apply (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) :
    newtonDir J F x = -(J x).symm (F x) := rfl

/-- Unique characterization of `newtonDir` as the solution of `IsNewtonStep`. -/
theorem isNewtonStep_iff_eq_newtonDir {J : E → E ≃L[ℝ] E} {F : E → E} {x d : E} :
    IsNewtonStep (fun y ↦ (J y : E →L[ℝ] E)) F x d ↔ d = newtonDir J F x := by
  rw [isNewtonStep_iff, newtonDir_apply]
  exact ⟨fun h ↦ by simpa [map_neg] using congrArg (J x).symm h,
    fun h ↦ by simp [h]⟩

/-- Explicit Newton–Raphson step `N(x) = x + newtonDir J F x`. -/
def newtonStep (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) : E :=
  x + newtonDir J F x

lemma newtonStep_def (J : E → E ≃L[ℝ] E) (F : E → E) :
    newtonStep J F = fun x ↦ x + newtonDir J F x := rfl

/-- Subtraction form `newtonStep J F x = x - (J x)⁻¹ (F x)`. -/
@[grind =]
theorem newtonStep_eq_sub (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) :
    newtonStep J F x = x - (J x).symm (F x) :=
  sub_eq_add_neg x ((J x).symm (F x)) |>.symm

/-- Fixed-point characterization of `newtonStep`: `newtonStep J F x = x ↔ F x = 0`. -/
theorem newtonStep_eq_self_iff {J : E → E ≃L[ℝ] E} {F : E → E} {x : E} :
    newtonStep J F x = x ↔ F x = 0 := by
  rw [newtonStep_eq_sub, sub_eq_self, ContinuousLinearEquiv.map_eq_zero_iff]

/-- Newton iterate sequence `x^k = N^k(x₀)` starting from `x₀`. -/
def newtonIter (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) (k : ℕ) : E :=
  (newtonStep J F)^[k] x₀

lemma newtonIter_def (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) (k : ℕ) :
    newtonIter J F x₀ k = (newtonStep J F)^[k] x₀ := rfl

@[simp, grind =]
lemma newtonIter_zero (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) :
    newtonIter J F x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma newtonIter_succ (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) (k : ℕ) :
    newtonIter J F x₀ (k + 1) = newtonStep J F (newtonIter J F x₀ k) :=
  Function.iterate_succ_apply' (newtonStep J F) k x₀

/-- One-step exactness of Newton's method on any invertible affine operator
`F(x) = J₀ (x - xStar)`. -/
theorem newtonStep_affine (J₀ : E ≃L[ℝ] E) (xStar x : E) :
    newtonStep (fun _ ↦ J₀) (fun y ↦ J₀ (y - xStar)) x = xStar := by
  rw [newtonStep_eq_sub, ContinuousLinearEquiv.symm_apply_apply, sub_sub_cancel]

/-- For an invertible affine operator `F(x) = J₀ (x - xStar)`, every positive Newton iterate
equals `xStar`. -/
theorem newtonIter_affine_of_pos (J₀ : E ≃L[ℝ] E) (xStar x₀ : E) {k : ℕ} (hk : 0 < k) :
    newtonIter (fun _ ↦ J₀) (fun y ↦ J₀ (y - xStar)) x₀ k = xStar := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [newtonIter_succ, newtonStep_affine]

/-- Single-step quadratic error bound for Newton's method on `closedBall xStar r`: if `F xStar = 0`,
`F` has `L`-Lipschitz Fréchet derivative `J` on `closedBall xStar r`, and `‖(J x)⁻¹‖ ≤ M` at
`x ∈ closedBall xStar r`, then `‖newtonStep J F x - xStar‖ ≤ (M * L / 2) * ‖x - xStar‖ ^ 2`. -/
theorem norm_newtonStep_sub_le {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ} {L : ℝ≥0}
    (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    {x : E} (hx : x ∈ closedBall xStar r)
    (hM : ‖((J x).symm : E →L[ℝ] E)‖ ≤ M) :
    ‖newtonStep J F x - xStar‖ ≤ (M * (L : ℝ) / 2) * ‖x - xStar‖ ^ 2 := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hx)
  have hxStar : xStar ∈ closedBall xStar r := mem_closedBall_self hr
  have herr : newtonStep J F x - xStar =
      ((J x).symm : E →L[ℝ] E) (F xStar - F x - (J x : E →L[ℝ] E) (xStar - x)) := by
    rw [newtonStep_eq_sub, hroot, zero_sub, map_sub, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, map_neg, (J x).symm_apply_apply]
    abel
  have htaylor : ‖F xStar - F x - (J x : E →L[ℝ] E) (xStar - x)‖ ≤
      ((L : ℝ) / 2) * ‖x - xStar‖ ^ 2 := by
    simpa only [norm_sub_rev xStar x] using
      norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith (convex_closedBall xStar r) hF hJ hx hxStar
  calc
    ‖newtonStep J F x - xStar‖
        = ‖((J x).symm : E →L[ℝ] E) (F xStar - F x - (J x : E →L[ℝ] E) (xStar - x))‖ := by
          rw [herr]
    _ ≤ ‖((J x).symm : E →L[ℝ] E)‖ * ‖F xStar - F x - (J x : E →L[ℝ] E) (xStar - x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (((L : ℝ) / 2) * ‖x - xStar‖ ^ 2) :=
          mul_le_mul hM htaylor (norm_nonneg _) ((norm_nonneg _).trans hM)
    _ = (M * (L : ℝ) / 2) * ‖x - xStar‖ ^ 2 := by ring

private lemma newtonIter_ball_and_geom {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ}
    {L : ℝ≥0} (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1)
    (k : ℕ) :
    newtonIter J F x₀ k ∈ closedBall xStar r ∧
      ‖newtonIter J F x₀ k - xStar‖ ≤
        ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ k * ‖x₀ - xStar‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  have hML : 0 ≤ M * (L : ℝ) / 2 := by positivity
  have hq0 : 0 ≤ (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ := mul_nonneg hML (norm_nonneg _)
  have hr₀ : ‖x₀ - xStar‖ ≤ r := mem_closedBall_iff_norm.mp hx₀
  induction k with
  | zero => exact ⟨hx₀, by simp⟩
  | succ k ih =>
    have hpow_le : ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ k ≤ 1 := pow_le_one₀ hq0 hq.le
    have hnorm_k : ‖newtonIter J F x₀ k - xStar‖ ≤ ‖x₀ - xStar‖ :=
      ih.2.trans (mul_le_of_le_one_left (norm_nonneg _) hpow_le)
    have hstep : ‖newtonIter J F x₀ (k + 1) - xStar‖ ≤
        (M * (L : ℝ) / 2) * ‖newtonIter J F x₀ k - xStar‖ ^ 2 := by
      rw [newtonIter_succ]
      exact norm_newtonStep_sub_le hroot hF hJ ih.1 (hM _ ih.1)
    have hnext : ‖newtonIter J F x₀ (k + 1) - xStar‖ ≤
        ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ (k + 1) * ‖x₀ - xStar‖ := by
      calc
        ‖newtonIter J F x₀ (k + 1) - xStar‖
            ≤ ((M * (L : ℝ) / 2) * ‖newtonIter J F x₀ k - xStar‖) *
                ‖newtonIter J F x₀ k - xStar‖ := by
              simpa only [sq, mul_assoc] using hstep
        _ ≤ ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) *
              (((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ k * ‖x₀ - xStar‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnorm_k hML) ih.2
                (norm_nonneg _) hq0
        _ = ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ (k + 1) * ‖x₀ - xStar‖ := by ring
    have hpow_succ : ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ (k + 1) ≤ 1 := pow_le_one₀ hq0 hq.le
    refine ⟨mem_closedBall_iff_norm.mpr ?_, hnext⟩
    exact (hnext.trans (mul_le_of_le_one_left (norm_nonneg _) hpow_succ)).trans hr₀

/-- Closed-ball invariance of Newton iterates inside Newton's quadratic basin. -/
theorem newtonIter_mem_closedBall {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ}
    {L : ℝ≥0} (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1)
    (k : ℕ) :
    newtonIter J F x₀ k ∈ closedBall xStar r :=
  (newtonIter_ball_and_geom hroot hF hJ hM hx₀ hq k).1

/-- Inductive Q-quadratic error bound `‖x^{k+1} - xStar‖ ≤ (M * L / 2) * ‖x^k - xStar‖ ^ 2` along
the entire Newton trajectory starting in the quadratic basin. -/
theorem norm_newtonIter_succ_sub_le {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ}
    {L : ℝ≥0} (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1)
    (k : ℕ) :
    ‖newtonIter J F x₀ (k + 1) - xStar‖ ≤
      (M * (L : ℝ) / 2) * ‖newtonIter J F x₀ k - xStar‖ ^ 2 := by
  have hmem := newtonIter_mem_closedBall hroot hF hJ hM hx₀ hq k
  rw [newtonIter_succ]
  exact norm_newtonStep_sub_le hroot hF hJ hmem (hM _ hmem)

/-- Geometric upper bound `‖newtonIter J F x₀ k - xStar‖ ≤ q ^ k * ‖x₀ - xStar‖` inside Newton's
quadratic basin, where `q = (M * L / 2) * ‖x₀ - xStar‖ < 1`. -/
theorem norm_newtonIter_sub_le_pow_mul {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ}
    {L : ℝ≥0} (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1)
    (k : ℕ) :
    ‖newtonIter J F x₀ k - xStar‖ ≤
      ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ k * ‖x₀ - xStar‖ :=
  (newtonIter_ball_and_geom hroot hF hJ hM hx₀ hq k).2

/-- Topological convergence `Tendsto (newtonIter J F x₀) atTop (𝓝 xStar)` inside Newton's
quadratic basin. -/
theorem tendsto_newtonIter {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E} {r M : ℝ} {L : ℝ≥0}
    (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) :
    Tendsto (newtonIter J F x₀) atTop (𝓝 xStar) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  have hq0 : 0 ≤ (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ ((M * (L : ℝ) / 2) * ‖x₀ - xStar‖) ^ k * ‖x₀ - xStar‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖x₀ - xStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_newtonIter_sub_le_pow_mul hroot hF hJ hM hx₀ hq) hpow

/-- Local Q-superlinear convergence `Optimization.ConvergesQSuperlinearlyTo (newtonIter J F x₀)
xStar` deduced from Newton's local Q-quadratic convergence. -/
theorem convergesQSuperlinearlyTo_newtonIter {J : E → E ≃L[ℝ] E} {F : E → E} {xStar : E}
    {r M : ℝ} {L : ℝ≥0} (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ closedBall xStar r) (hq : (M * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) :
    Optimization.ConvergesQSuperlinearlyTo (newtonIter J F x₀) xStar :=
  Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq
    (tendsto_newtonIter hroot hF hJ hM hx₀ hq)
    (Eventually.of_forall fun k ↦ by
      simpa only [dist_eq_norm] using norm_newtonIter_succ_sub_le hroot hF hJ hM hx₀ hq k)

/-! ### 4. Mixed Picard–Newton Solver and Global-to-Quadratic Convergence -/

/-- Two-stage Mixed Picard–Newton step operator: performs `picardMap A b` for `k < nPicard` and
`newtonStep J F` for `k ≥ nPicard`. -/
def mixedPicardNewtonStep (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (k : ℕ) (x : E) : E :=
  if k < nPicard then picardMap A b x else newtonStep J F x

lemma mixedPicardNewtonStep_def (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (k : ℕ) (x : E) :
    mixedPicardNewtonStep nPicard A b J F k x =
      if k < nPicard then picardMap A b x else newtonStep J F x := rfl

@[simp, grind =]
lemma mixedPicardNewtonStep_of_lt {nPicard k : ℕ} (hk : k < nPicard) (A : E → E ≃L[ℝ] E)
    (b : E → E) (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) :
    mixedPicardNewtonStep nPicard A b J F k x = picardMap A b x := by
  simp [mixedPicardNewtonStep_def, hk]

@[simp, grind =]
lemma mixedPicardNewtonStep_of_ge {nPicard k : ℕ} (hk : nPicard ≤ k) (A : E → E ≃L[ℝ] E)
    (b : E → E) (J : E → E ≃L[ℝ] E) (F : E → E) (x : E) :
    mixedPicardNewtonStep nPicard A b J F k x = newtonStep J F x := by
  simp [mixedPicardNewtonStep_def, not_lt.mpr hk]

/-- Trajectory of the two-stage Mixed Picard–Newton solver starting from `x₀`. -/
def mixedPicardNewtonIter (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => mixedPicardNewtonStep nPicard A b J F k
      (mixedPicardNewtonIter nPicard A b J F x₀ k)

@[simp, grind =]
lemma mixedPicardNewtonIter_zero (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) :
    mixedPicardNewtonIter nPicard A b J F x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma mixedPicardNewtonIter_succ (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) (k : ℕ) :
    mixedPicardNewtonIter nPicard A b J F x₀ (k + 1) =
      mixedPicardNewtonStep nPicard A b J F k (mixedPicardNewtonIter nPicard A b J F x₀ k) := rfl

lemma mixedPicardNewtonIter_def (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) :
    mixedPicardNewtonIter nPicard A b J F x₀ 0 = x₀ ∧
      ∀ k : ℕ, mixedPicardNewtonIter nPicard A b J F x₀ (k + 1) =
        mixedPicardNewtonStep nPicard A b J F k (mixedPicardNewtonIter nPicard A b J F x₀ k) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- During the first `nPicard` steps (`k ≤ nPicard`), `mixedPicardNewtonIter` coincides identically
with `picardIter`. -/
@[simp, grind =]
theorem mixedPicardNewtonIter_eq_picardIter_of_le {nPicard k : ℕ} (hk : k ≤ nPicard)
    (A : E → E ≃L[ℝ] E) (b : E → E) (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) :
    mixedPicardNewtonIter nPicard A b J F x₀ k = picardIter A b x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < nPicard := Nat.lt_of_succ_le hk
    rw [mixedPicardNewtonIter_succ, mixedPicardNewtonStep_of_lt hlt, ih hlt.le, picardIter_succ]

/-- Beyond step `nPicard`, `mixedPicardNewtonIter` evolves as pure `newtonIter` initialized at
`picardIter A b x₀ nPicard`. -/
@[grind =]
theorem mixedPicardNewtonIter_add (nPicard : ℕ) (A : E → E ≃L[ℝ] E) (b : E → E)
    (J : E → E ≃L[ℝ] E) (F : E → E) (x₀ : E) (j : ℕ) :
    mixedPicardNewtonIter nPicard A b J F x₀ (nPicard + j) =
      newtonIter J F (picardIter A b x₀ nPicard) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, mixedPicardNewtonIter_succ,
      mixedPicardNewtonStep_of_ge (Nat.le_add_right nPicard j), ih, newtonIter_succ]

/-- Quantitative global-to-quadratic convergence of `mixedPicardNewtonIter` for any switching
index `nPicard` at which `picardIter A b x₀ nPicard` has entered Newton's quadratic basin. -/
theorem mixedPicardNewton_converges_of_basin_entry {nPicard : ℕ} {A : E → E ≃L[ℝ] E} {b : E → E}
    {J : E → E ≃L[ℝ] E} {F : E → E} {xStar x₀ : E} {r M : ℝ} {L : ℝ≥0}
    (hrootF : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    (hball : picardIter A b x₀ nPicard ∈ closedBall xStar r)
    (hq : (M * (L : ℝ) / 2) * ‖picardIter A b x₀ nPicard - xStar‖ < 1) :
    (∀ k ≥ nPicard,
      mixedPicardNewtonIter nPicard A b J F x₀ k ∈ closedBall xStar r ∧
      ‖mixedPicardNewtonIter nPicard A b J F x₀ (k + 1) - xStar‖ ≤
        (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J F x₀ k - xStar‖ ^ 2) ∧
    Tendsto (mixedPicardNewtonIter nPicard A b J F x₀) atTop (𝓝 xStar) ∧
    Optimization.ConvergesQSuperlinearlyTo
      (mixedPicardNewtonIter nPicard A b J F x₀) xStar := by
  have hrec : ∀ k ≥ nPicard,
      mixedPicardNewtonIter nPicard A b J F x₀ k ∈ closedBall xStar r ∧
      ‖mixedPicardNewtonIter nPicard A b J F x₀ (k + 1) - xStar‖ ≤
        (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J F x₀ k - xStar‖ ^ 2 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [mixedPicardNewtonIter_add, show nPicard + j + 1 = nPicard + (j + 1) by omega,
      mixedPicardNewtonIter_add]
    exact ⟨newtonIter_mem_closedBall hrootF hF hJ hM hball hq j,
      norm_newtonIter_succ_sub_le hrootF hF hJ hM hball hq j⟩
  have hlim_shift : Tendsto
      (fun j : ℕ ↦ mixedPicardNewtonIter nPicard A b J F x₀ (j + nPicard)) atTop (𝓝 xStar) := by
    have hlimN := tendsto_newtonIter hrootF hF hJ hM hball hq
    refine hlimN.congr fun j ↦ ?_
    rw [Nat.add_comm, mixedPicardNewtonIter_add]
  have hlim : Tendsto (mixedPicardNewtonIter nPicard A b J F x₀) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat nPicard).mp hlim_shift
  have hsup : Optimization.ConvergesQSuperlinearlyTo
      (mixedPicardNewtonIter nPicard A b J F x₀) xStar :=
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlim
      (eventually_atTop.mpr ⟨nPicard, fun k hk ↦ by
        simpa only [dist_eq_norm] using (hrec k hk).2⟩)
  exact ⟨hrec, hlim, hsup⟩

/-- **Global-to-quadratic convergence of the Mixed Picard–Newton solver**: if `picardMap A b` is a
`K`-contraction (`(K : ℝ) < 1`) on an invariant set `s` containing `xStar` and `F` satisfies the
local Newton hypotheses on `closedBall xStar r` (`0 < r`), then for every initial guess `x₀ ∈ s`
there exists a threshold `N₀ : ℕ` such that for all `nPicard ≥ N₀`, the mixed trajectory enters
Newton's quadratic basin at step `nPicard`, obeys the quadratic error bound for all `k ≥ nPicard`,
converges to `xStar`, and converges Q-superlinearly to `xStar`. -/
theorem exists_mixedPicardNewton_global_to_quadratic {A : E → E ≃L[ℝ] E} {b : E → E}
    {J : E → E ≃L[ℝ] E} {F : E → E} {s : Set E} {K L : ℝ≥0} {xStar : E} {r M : ℝ}
    (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    (hK : (K : ℝ) < 1) (hxStar : xStar ∈ s)
    (hrootP : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0)
    (hrootF : F xStar = 0) (hr : 0 < r)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    ∃ N₀ : ℕ, ∀ nPicard ≥ N₀,
      mixedPicardNewtonIter nPicard A b J F x₀ nPicard ∈ closedBall xStar r ∧
      (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J F x₀ nPicard - xStar‖ < 1 ∧
      (∀ k ≥ nPicard,
        mixedPicardNewtonIter nPicard A b J F x₀ k ∈ closedBall xStar r ∧
        ‖mixedPicardNewtonIter nPicard A b J F x₀ (k + 1) - xStar‖ ≤
          (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J F x₀ k - xStar‖ ^ 2) ∧
      Tendsto (mixedPicardNewtonIter nPicard A b J F x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (mixedPicardNewtonIter nPicard A b J F x₀) xStar := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM xStar (mem_closedBall_self hr.le))
  have hML1 : 0 < M * (L : ℝ) + 1 := by positivity
  let δ : ℝ := min r (1 / (M * (L : ℝ) + 1))
  have hδ : 0 < δ := lt_min hr (div_pos one_pos hML1)
  have hlimP := tendsto_picardIter_of_lipschitzOnWith hs hlip hK hxStar hrootP hx₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlimP (closedBall_mem_nhds xStar hδ))
  refine ⟨N₀, fun nPicard hn ↦ ?_⟩
  have hmemδ : picardIter A b x₀ nPicard ∈ closedBall xStar δ := hN₀ nPicard hn
  have hnormδ : ‖picardIter A b x₀ nPicard - xStar‖ ≤ δ := mem_closedBall_iff_norm.mp hmemδ
  have hball : picardIter A b x₀ nPicard ∈ closedBall xStar r :=
    mem_closedBall_iff_norm.mpr (hnormδ.trans (min_le_left _ _))
  have hq : (M * (L : ℝ) / 2) * ‖picardIter A b x₀ nPicard - xStar‖ < 1 := by
    have hle : ‖picardIter A b x₀ nPicard - xStar‖ ≤ 1 / (M * (L : ℝ) + 1) :=
      hnormδ.trans (min_le_right _ _)
    calc
      (M * (L : ℝ) / 2) * ‖picardIter A b x₀ nPicard - xStar‖
          ≤ (M * (L : ℝ) / 2) * (1 / (M * (L : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (M * (L : ℝ)) / (2 * (M * (L : ℝ) + 1)) := by field_simp
      _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [L.coe_nonneg]
  have heq : mixedPicardNewtonIter nPicard A b J F x₀ nPicard = picardIter A b x₀ nPicard :=
    mixedPicardNewtonIter_eq_picardIter_of_le le_rfl A b J F x₀
  rw [heq]
  exact ⟨hball, hq, mixedPicardNewton_converges_of_basin_entry hrootF hF hJ hM hball hq⟩

/-- Specialization of `exists_mixedPicardNewton_global_to_quadratic` directly to the quasilinear
residual `F(x) = quasilinearResidual A b x`. -/
theorem exists_mixedPicardNewton_quasilinear_global_to_quadratic
    {A : E → E ≃L[ℝ] E} {b : E → E} {J : E → E ≃L[ℝ] E} {s : Set E} {K L : ℝ≥0}
    {xStar : E} {r M : ℝ}
    (hs : MapsTo (picardMap A b) s s) (hlip : LipschitzOnWith K (picardMap A b) s)
    (hK : (K : ℝ) < 1) (hxStar : xStar ∈ s)
    (hroot : quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b xStar = 0) (hr : 0 < r)
    (hF : ∀ y ∈ closedBall xStar r,
      HasFDerivAt (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) (J y : E →L[ℝ] E) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hM : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    ∃ N₀ : ℕ, ∀ nPicard ≥ N₀,
      mixedPicardNewtonIter nPicard A b J
        (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀ nPicard ∈ closedBall xStar r ∧
      (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J
        (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀ nPicard - xStar‖ < 1 ∧
      (∀ k ≥ nPicard,
        mixedPicardNewtonIter nPicard A b J
          (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀ k ∈ closedBall xStar r ∧
        ‖mixedPicardNewtonIter nPicard A b J
            (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀ (k + 1) - xStar‖ ≤
          (M * (L : ℝ) / 2) * ‖mixedPicardNewtonIter nPicard A b J
            (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀ k - xStar‖ ^ 2) ∧
      Tendsto (mixedPicardNewtonIter nPicard A b J
        (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (mixedPicardNewtonIter nPicard A b J
        (quasilinearResidual (fun z ↦ (A z : E →L[ℝ] E)) b) x₀) xStar :=
  exists_mixedPicardNewton_global_to_quadratic hs hlip hK hxStar hroot hroot hr hF hJ hM hx₀

end NormedNewton

/-! ### 5. Domain-Authentic `EuclideanSpace ℝ (Fin 2)` Witnesses and Sharpness -/

section PlanarWitnesses

private lemma euclideanFin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclideanFin2_coord_abs_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, euclideanFin2_norm_sq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Diagonal continuous linear automorphism on `EuclideanSpace ℝ (Fin 2)` with nonzero diagonal
entries `w`. -/
noncomputable def planarDiagEquiv (w : Fin 2 → ℝ) (hw : ∀ i : Fin 2, w i ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ w i * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm]
      invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (w i)⁻¹ * v i)
      left_inv := fun v ↦ by ext i; simp [hw i]
      right_inv := fun v ↦ by ext i; simp [hw i] }

@[simp, grind =]
lemma planarDiagEquiv_apply (w : Fin 2 → ℝ) (hw : ∀ i : Fin 2, w i ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarDiagEquiv w hw v i = w i * v i := rfl

@[simp, grind =]
lemma planarDiagEquiv_symm_apply (w : Fin 2 → ℝ) (hw : ∀ i : Fin 2, w i ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (planarDiagEquiv w hw).symm v i = (w i)⁻¹ * v i := rfl

/-- Nonlinear state-dependent operator `A(x) = diag(4 + x₀², 4 + x₁²)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCubicOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarDiagEquiv (fun i ↦ 4 + (x i) ^ 2) (fun i ↦ by positivity)

/-- Right-hand side `b(x) = x` for the planar cubic quasilinear system
`F(x) = (3 x₀ + x₀³, 3 x₁ + x₁³)`. -/
def planarCubicRhs (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

/-- Exact Fréchet derivative `J(x) = diag(3 + 3 x₀², 3 + 3 x₁²)` of the planar cubic quasilinear
residual `F(x) = A(x)x - b(x)`. -/
noncomputable def planarCubicJac (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarDiagEquiv (fun i ↦ 3 + 3 * (x i) ^ 2) (fun i ↦ by positivity)

private lemma scalar_picard_lip (t s : ℝ) :
    (t / (4 + t ^ 2) - s / (4 + s ^ 2)) ^ 2 ≤ (1 / 16 : ℝ) * (t - s) ^ 2 := by
  have ht : 0 < 4 + t ^ 2 := by positivity
  have hs : 0 < 4 + s ^ 2 := by positivity
  have hdiff : t / (4 + t ^ 2) - s / (4 + s ^ 2) =
      (4 - t * s) * (t - s) / ((4 + t ^ 2) * (4 + s ^ 2)) := by
    field_simp
    ring
  rw [hdiff, div_pow, mul_pow, div_le_iff₀ (pow_pos (mul_pos ht hs) 2)]
  have h1 : 4 * (4 - t * s) ≤ (4 + t ^ 2) * (4 + s ^ 2) := by
    nlinarith [sq_nonneg (2 * t + s), sq_nonneg s, sq_nonneg (t * s)]
  have h2 : -((4 + t ^ 2) * (4 + s ^ 2)) ≤ 4 * (4 - t * s) := by
    nlinarith [sq_nonneg (2 * t - s), sq_nonneg s, sq_nonneg (t * s)]
  have hsq : (4 * (4 - t * s)) ^ 2 ≤ ((4 + t ^ 2) * (4 + s ^ 2)) ^ 2 := by
    have habs : |4 * (4 - t * s)| ≤ (4 + t ^ 2) * (4 + s ^ 2) := abs_le.mpr ⟨h2, h1⟩
    have hsq0 := (sq_le_sq₀ (abs_nonneg _) (mul_pos ht hs).le).mpr habs
    rwa [sq_abs] at hsq0
  nlinarith [sq_nonneg (t - s)]

private lemma planarCubic_picard_lipschitz :
    LipschitzOnWith (1 / 4 : ℝ≥0) (picardMap planarCubicOp planarCubicRhs) univ := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  have hcoef : (((1 / 4 : ℝ≥0) : ℝ)) = 1 / 4 := by norm_num
  rw [hcoef, dist_eq_norm, dist_eq_norm]
  have hnn : 0 ≤ (1 / 4 : ℝ) * ‖x - y‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, euclideanFin2_norm_sq, mul_pow, euclideanFin2_norm_sq]
  have hcoord : ∀ i : Fin 2,
      (picardMap planarCubicOp planarCubicRhs x i -
        picardMap planarCubicOp planarCubicRhs y i) =
        x i / (4 + (x i) ^ 2) - y i / (4 + (y i) ^ 2) := fun i ↦ by
    simp [planarCubicOp, planarCubicRhs, div_eq_inv_mul]
  rw [PiLp.sub_apply, PiLp.sub_apply, hcoord 0, hcoord 1, PiLp.sub_apply, PiLp.sub_apply]
  linarith [scalar_picard_lip (x 0) (y 0), scalar_picard_lip (x 1) (y 1)]

private lemma planarCubic_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (quasilinearResidual
        (fun z ↦ (planarCubicOp z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        planarCubicRhs)
      (planarCubicJac y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  let g : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun z i ↦ 3 * proj i z + (proj i z) ^ 3
  have hFeq : quasilinearResidual
      (fun z ↦ (planarCubicOp z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      planarCubicRhs = fun z ↦ e.symm (g z) := by
    funext z
    ext i
    change planarCubicOp z z i - planarCubicRhs z i = 3 * z i + (z i) ^ 3
    simp only [planarCubicOp, planarDiagEquiv_apply, planarCubicRhs]
    ring
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ (3 + 3 * (proj i y) ^ 2) • proj i) y := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hp : HasFDerivAt (proj i) (proj i) y := (proj i).hasFDerivAt
    have h1 : HasFDerivAt (fun z ↦ 3 * proj i z) ((3 : ℝ) • proj i) y := hp.const_mul 3
    have h2 := hp.pow 3
    refine (h1.fun_add h2).congr_fderiv ?_
    ext v
    simp [add_mul]
  rw [hFeq]
  have hcomp : HasFDerivAt (fun z ↦ e.symm (g z))
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ (3 + 3 * (proj i y) ^ 2) • proj i)) y :=
    e.symm.hasFDerivAt.comp y hg
  refine hcomp.congr_fderiv ?_
  ext v i
  change (3 + 3 * (y i) ^ 2) * v i = planarCubicJac y v i
  simp [planarCubicJac]

private lemma planarCubic_jac_lipschitz :
    LipschitzOnWith 6
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (planarCubicJac y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (closedBall 0 1) := by
  let Jc : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun y ↦ (planarCubicJac y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hx1 : ‖x‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp hx
  have hy1 : ‖y‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp hy
  refine ContinuousLinearMap.opNorm_le_bound (Jc x - Jc y) (by positivity) fun v ↦ ?_
  have hnn : 0 ≤ 6 * ‖x - y‖ * ‖v‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, euclideanFin2_norm_sq ((Jc x - Jc y) v),
    mul_pow, mul_pow, euclideanFin2_norm_sq v]
  have hcoord : ∀ i : Fin 2, (((Jc x - Jc y) v) i) ^ 2 ≤
      36 * ‖x - y‖ ^ 2 * (v i) ^ 2 := fun i ↦ by
    have hval : ((Jc x - Jc y) v) i = 3 * (x i + y i) * (x i - y i) * v i := by
      change planarCubicJac x v i - planarCubicJac y v i = _
      simp only [planarCubicJac, planarDiagEquiv_apply]
      ring
    have hsum : |x i + y i| ≤ 2 := by
      have hxi := (euclideanFin2_coord_abs_le_norm x i).trans hx1
      have hyi := (euclideanFin2_coord_abs_le_norm y i).trans hy1
      linarith [abs_add_le (x i) (y i)]
    have hdiff : |x i - y i| ≤ ‖x - y‖ := euclideanFin2_coord_abs_le_norm (x - y) i
    have hsum_sq : (x i + y i) ^ 2 ≤ 4 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr hsum
      rwa [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    have hdiff_sq : (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hdiff
      rwa [sq_abs] at h
    rw [hval]
    have hrew : (3 * (x i + y i) * (x i - y i) * v i) ^ 2 =
        9 * ((x i + y i) ^ 2 * (x i - y i) ^ 2) * (v i) ^ 2 := by ring
    rw [hrew]
    have hprod : (x i + y i) ^ 2 * (x i - y i) ^ 2 ≤ 4 * ‖x - y‖ ^ 2 :=
      mul_le_mul hsum_sq hdiff_sq (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (v i)]
  nlinarith [hcoord 0, hcoord 1]

private lemma planarCubic_jac_inv_le (y : EuclideanSpace ℝ (Fin 2)) :
    ‖((planarCubicJac y).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤
      (1 / 3 : ℝ) := by
  let Jinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (planarCubicJac y).symm
  refine ContinuousLinearMap.opNorm_le_bound Jinv (by norm_num) fun w ↦ ?_
  have hnn : 0 ≤ (1 / 3 : ℝ) * ‖w‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, euclideanFin2_norm_sq, mul_pow, euclideanFin2_norm_sq]
  have hcoord : ∀ i : Fin 2, (Jinv w i) ^ 2 ≤ (1 / 9 : ℝ) * (w i) ^ 2 := fun i ↦ by
    have hval : Jinv w i = (3 + 3 * (y i) ^ 2)⁻¹ * w i := by
      change (planarCubicJac y).symm w i = _
      simp [planarCubicJac]
    have hden : (3 : ℝ) ≤ 3 + 3 * (y i) ^ 2 := by nlinarith [sq_nonneg (y i)]
    have hinv : (3 + 3 * (y i) ^ 2)⁻¹ ≤ (1 / 3 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hden
    have hinv_nn : 0 ≤ (3 + 3 * (y i) ^ 2)⁻¹ := by positivity
    have hsq : ((3 + 3 * (y i) ^ 2)⁻¹) ^ 2 ≤ (1 / 9 : ℝ) := by
      have := mul_le_mul hinv hinv hinv_nn (by norm_num)
      nlinarith
    rw [hval, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (w i))
  linarith [hcoord 0, hcoord 1]

/-- **Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)`**: the genuinely nonlinear
quasilinear system `F(x) = planarCubicOp(x)x - planarCubicRhs(x) = (3 x₀ + x₀³, 3 x₁ + x₁³)`
simultaneously instantiates global Picard `1/4`-contraction Q-linear convergence, local Newton
quadratic convergence on `closedBall 0 1`, and Mixed Picard–Newton global-to-quadratic (and
Q-superlinear) convergence starting from `x₀ = (10, 0) ∉ closedBall 0 1` at `nPicard = 2`. -/
theorem exists_planar_picard_newton_mixed_witness :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)),
      x₀ ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Optimization.ConvergesQLinearlyTo
        (picardIter planarCubicOp planarCubicRhs x₀) 0 (1 / 4) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖newtonStep planarCubicJac
          (quasilinearResidual (fun z ↦ (planarCubicOp z : _ →L[ℝ] _)) planarCubicRhs) x‖ ≤
          ‖x‖ ^ 2) ∧
      mixedPicardNewtonIter 2 planarCubicOp planarCubicRhs planarCubicJac
        (quasilinearResidual (fun z ↦ (planarCubicOp z : _ →L[ℝ] _)) planarCubicRhs) x₀ 2 ∈
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Optimization.ConvergesQSuperlinearlyTo
        (mixedPicardNewtonIter 2 planarCubicOp planarCubicRhs planarCubicJac
          (quasilinearResidual (fun z ↦ (planarCubicOp z : _ →L[ℝ] _)) planarCubicRhs) x₀) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  have hx₀_norm : ‖x₀‖ = 10 := by
    have hsq : ‖x₀‖ ^ 2 = (10 : ℝ) ^ 2 := by
      rw [euclideanFin2_norm_sq]; simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hx₀_not_ball : x₀ ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, hx₀_norm]; norm_num
  have hroot : quasilinearResidual (fun z ↦ (planarCubicOp z : _ →L[ℝ] _))
      planarCubicRhs 0 = 0 := by
    ext i
    simp [quasilinearResidual_apply, planarCubicOp, planarCubicRhs]
  have hqlin : Optimization.ConvergesQLinearlyTo
      (picardIter planarCubicOp planarCubicRhs x₀) 0 (1 / 4) := by
    simpa using convergesQLinearlyTo_picardIter (s := univ) (mapsTo_univ _ _)
      planarCubic_picard_lipschitz (by norm_num) (by norm_num) (mem_univ 0) hroot (mem_univ x₀)
  have hnewt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖newtonStep planarCubicJac
        (quasilinearResidual (fun z ↦ (planarCubicOp z : _ →L[ℝ] _)) planarCubicRhs) x‖ ≤
        ‖x‖ ^ 2 := by
    intro x hx
    have hstep := norm_newtonStep_sub_le (M := 1 / 3) hroot
      (fun y _ ↦ planarCubic_hasFDerivAt y) planarCubic_jac_lipschitz hx (planarCubic_jac_inv_le x)
    simpa [sub_zero] using hstep.trans_eq (by norm_num)
  have hp2_le : ‖picardIter planarCubicOp planarCubicRhs x₀ 2 - 0‖ ≤ (5 / 8 : ℝ) := by
    have hb := norm_picardIter_sub_le (s := univ) (mapsTo_univ _ _) planarCubic_picard_lipschitz
      (mem_univ 0) hroot (mem_univ x₀) 2
    simp only [sub_zero, hx₀_norm] at hb ⊢
    exact hb.trans (by norm_num)
  have hp2_ball : picardIter planarCubicOp planarCubicRhs x₀ 2 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_iff_norm.mpr (hp2_le.trans (by norm_num))
  have hp2_q : ((1 / 3 : ℝ) * (6 : ℝ≥0) / 2) *
      ‖picardIter planarCubicOp planarCubicRhs x₀ 2 - 0‖ < 1 := by
    calc
      ((1 / 3 : ℝ) * (6 : ℝ≥0) / 2) * ‖picardIter planarCubicOp planarCubicRhs x₀ 2 - 0‖
          = ‖picardIter planarCubicOp planarCubicRhs x₀ 2 - 0‖ := by norm_num
      _ ≤ 5 / 8 := hp2_le
      _ < 1 := by norm_num
  have hmixed := mixedPicardNewton_converges_of_basin_entry (nPicard := 2)
    (A := planarCubicOp) (b := planarCubicRhs) hroot
    (fun y _ ↦ planarCubic_hasFDerivAt y) planarCubic_jac_lipschitz
    (fun y _ ↦ planarCubic_jac_inv_le y) hp2_ball hp2_q
  refine ⟨x₀, hx₀_not_ball, hqlin, hnewt, ?_, hmixed.2.2⟩
  simpa using hp2_ball

/-- **Sharpness counterexample for `K < 1` on `EuclideanSpace ℝ (Fin 2)`**: there exist `A`, `b`,
and `x₀ ∈ closedBall 0 1` such that `0` is the unique root of `quasilinearResidual`,
`closedBall 0 1` is invariant under `picardMap A b`, and `picardMap A b` is `1`-Lipschitz (`K = 1`),
yet `picardIter A b x₀` maintains unit error norm `‖picardIter A b x₀ k‖ = 1` for all `k` and fails
to converge to `0`. -/
theorem exists_planar_noncontractive_picard_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        quasilinearResidual (fun z ↦ (A z : _ →L[ℝ] _)) b x = 0 ↔ x = 0) ∧
      MapsTo (picardMap A b) (closedBall 0 1) (closedBall 0 1) ∧
      LipschitzOnWith 1 (picardMap A b) (closedBall 0 1) ∧
      (∀ k : ℕ, ‖picardIter A b x₀ k‖ = 1) ∧
      ¬ Tendsto (picardIter A b x₀) atTop (𝓝 0) := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![-(x 1), x 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hb_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖b x‖ = ‖x‖ := fun x ↦ by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [euclideanFin2_norm_sq, euclideanFin2_norm_sq]
    simp [b]
    ring
  have hroot_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      quasilinearResidual (fun z ↦ (A z : _ →L[ℝ] _)) b x = 0 ↔ x = 0 := fun x ↦ by
    constructor
    · intro h
      have h0 : (quasilinearResidual (fun z ↦ (A z : _ →L[ℝ] _)) b x) 0 = 0 := by rw [h]; rfl
      have h1 : (quasilinearResidual (fun z ↦ (A z : _ →L[ℝ] _)) b x) 1 = 0 := by rw [h]; rfl
      simp [quasilinearResidual_apply, A, b] at h0 h1
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      ext i
      fin_cases i <;> simp [quasilinearResidual_apply, A, b]
  have hmaps : MapsTo (picardMap A b) (closedBall 0 1) (closedBall 0 1) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    simpa [picardMap_apply, A, hb_norm] using hx
  have hlip : LipschitzOnWith 1 (picardMap A b) (closedBall 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : picardMap A b x - picardMap A b y = b (x - y) := by
      ext i; fin_cases i <;> simp [picardMap_apply, A, b]; ring
    rw [hsub, hb_norm]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by rw [euclideanFin2_norm_sq]; simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hiter_norm : ∀ k : ℕ, ‖picardIter A b x₀ k‖ = 1 := fun k ↦ by
    induction k with
    | zero => exact hx₀_norm
    | succ k ih => simpa [picardIter_succ, picardMap_apply, A, hb_norm] using ih
  have hnot_lim : ¬ Tendsto (picardIter A b x₀) atTop (𝓝 0) := by
    intro hlim
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖picardIter A b x₀ k‖) atTop
        (𝓝 ‖(0 : EuclideanSpace ℝ (Fin 2))‖) :=
      hlim.norm
    simp only [hiter_norm, norm_zero] at hnorm_lim
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_lim
    norm_num at h10
  exact ⟨A, b, x₀, mem_closedBall_zero_iff.mpr hx₀_norm.le, hroot_iff, hmaps, hlip,
    hiter_norm, hnot_lim⟩

end PlanarWitnesses

end NumericalAnalysis.NonlinearEquations
