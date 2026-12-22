module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Horizon Two-Player Zero-Sum Linear-Quadratic Differential Games

Continuous-time finite-horizon two-player zero-sum linear-quadratic (LQ) differential games on
canonical `Matrix` carriers over $\mathbb{R}$, where player 1 maximizes and player 2 minimizes a
quadratic cost functional along linear time-varying state dynamics:

- **Riccati vector field, feedback gains, cost, and solution predicates**: the game-theoretic
  matrix differential Riccati operator (`Matrix.lqGameRiccatiRHS`), symmetry preservation
  (`Matrix.isSymm_lqGameRiccatiRHS`) and zero-drift reduction
  (`Matrix.lqGameRiccatiRHS_zero_drift`), maximizing and minimizing state-feedback laws
  (`Matrix.lqGameMaxFeedback`, `Matrix.lqGameMinFeedback`), finite-horizon LQ game cost
  (`Matrix.lqGameCost`), open-loop state trajectory predicate (`Matrix.IsLQGameTrajectoryOn`), and
  symmetric Riccati ODE solution predicate (`Matrix.IsLQGameRiccatiSolOn`).
- **Pointwise and integral completion of squares**: exact single-time algebraic completion of
  squares (`Matrix.lqGame_pointwise_completion_of_squares`) and Fundamental Theorem of Calculus
  integral completion of squares (`Matrix.lqGameCost_eq_completion_of_squares`).
- **Value identity, one-sided saddle inequalities, and feedback equilibrium**: exact equilibrium
  value `x₀ ⬝ᵥ (P t₀ *ᵥ x₀)` (`Matrix.lqGameCost_eq_saddleValue_of_feedback`), one-sided
  minimax inequalities (`Matrix.lqGameCost_le_saddleValue_of_minFeedback`,
  `Matrix.saddleValue_le_lqGameCost_of_maxFeedback`), closed-loop feedback saddle-point theorem
  (`Matrix.lqGame_feedback_saddle_point`), and characterizations via Mathlib's `IsSaddlePointOn`
  (`Matrix.isSaddlePointOn_lqGameFeedbackPayoff`) and `GameTheory.IsNashEquilibriumOn`
  (`Matrix.isNashEquilibriumOn_lqGameFeedbackPayoff`).
- **Nontrivial witnesses on `Fin 2`**: positive and negative witnesses for
  `Matrix.IsLQGameTrajectoryOn` and `Matrix.IsLQGameRiccatiSolOn`, plus a concrete solved
  `Fin 2` zero-sum LQ differential game exhibiting strict deviation separation and feedback
  saddle-point / Nash equilibrium attainment.

## Main declarations

- `Matrix.lqGameRiccatiRHS`, `Matrix.isSymm_lqGameRiccatiRHS`,
  `Matrix.lqGameRiccatiRHS_zero_drift`, `Matrix.lqGameMaxFeedback`, `Matrix.lqGameMinFeedback`,
  `Matrix.lqGameCost`, `Matrix.IsLQGameTrajectoryOn`, `Matrix.IsLQGameRiccatiSolOn`.
- `Matrix.lqGame_pointwise_completion_of_squares`, `Matrix.lqGameCost_eq_completion_of_squares`.
- `Matrix.lqGameCost_eq_saddleValue_of_feedback`,
  `Matrix.lqGameCost_le_saddleValue_of_minFeedback`,
  `Matrix.saddleValue_le_lqGameCost_of_maxFeedback`, `Matrix.lqGame_feedback_saddle_point`,
  `Matrix.isSaddlePointOn_lqGameFeedbackPayoff`,
  `Matrix.isNashEquilibriumOn_lqGameFeedbackPayoff`.
- `Matrix.isLQGameTrajectoryOn_fin2_witnesses`, `Matrix.isLQGameRiccatiSolOn_fin2_witnesses`,
  `Matrix.lqGame_fin2_solved_witness`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Matrix

section PrivateHelpers

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_quadForm {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (hPsymm : (P t).IsSymm)
    (hz : HasDerivAt z dz t) (hP : HasDerivAt P dP t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) t := by
  have hPz : HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j).mul (hasDerivAt_pi.mp hz j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]
  ring

private lemma feedback_quad_expand {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {P : Matrix n n ℝ} (B : Matrix n m ℝ) {R RInv : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hRInv : R * RInv = 1) (x : n → ℝ) (u : m → ℝ) :
    let uStar := (RInv * Bᵀ * P) *ᵥ x
    (u - uStar) ⬝ᵥ (R *ᵥ (u - uStar)) =
      u ⬝ᵥ (R *ᵥ u) - 2 * ((B *ᵥ u) ⬝ᵥ (P *ᵥ x)) +
        x ⬝ᵥ ((P * B * RInv * Bᵀ * P) *ᵥ x) := by
  intro uStar
  have hRu : R *ᵥ uStar = Bᵀ *ᵥ (P *ᵥ x) := by
    simp only [uStar, mulVec_mulVec, ← Matrix.mul_assoc, hRInv, Matrix.one_mul]
  have hcross : u ⬝ᵥ (R *ᵥ uStar) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := by
    rw [hRu, dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
  have hquad : uStar ⬝ᵥ (R *ᵥ uStar) = x ⬝ᵥ ((P * B * RInv * Bᵀ * P) *ᵥ x) := by
    rw [hRu]
    dsimp only [uStar]
    rw [dotProduct_comm _ (Bᵀ *ᵥ (P *ᵥ x)), transpose_mulVec_dotProduct, dotProduct_comm,
      dotProduct_mulVec_symm hP]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hR uStar u, hcross, hquad]
  ring

end PrivateHelpers

/-! ### Riccati vector field, feedback laws, LQ game cost, and solution predicates -/

section CoreDefs

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

section RiccatiOp

variable (A : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (B₂ : Matrix n m₂ ℝ)
  (Q : Matrix n n ℝ) (R₁Inv : Matrix m₁ m₁ ℝ) (R₂Inv : Matrix m₂ m₂ ℝ) (P : Matrix n n ℝ)

/-- Continuous-time matrix differential Riccati vector field
`-(Aᵀ * P) - P * A + P * B₂ * R₂⁻¹ * B₂ᵀ * P - P * B₁ * R₁⁻¹ * B₁ᵀ * P - Q` for a two-player
zero-sum LQ differential game where player 1 (`B₁`, `R₁⁻¹`) maximizes and player 2 (`B₂`, `R₂⁻¹`)
minimizes. -/
def lqGameRiccatiRHS : Matrix n n ℝ :=
  -(Aᵀ * P) - P * A + P * B₂ * R₂Inv * B₂ᵀ * P - P * B₁ * R₁Inv * B₁ᵀ * P - Q

/-- Definitional equality for `Matrix.lqGameRiccatiRHS`. -/
theorem lqGameRiccatiRHS_def :
    lqGameRiccatiRHS A B₁ B₂ Q R₁Inv R₂Inv P =
      -(Aᵀ * P) - P * A + P * B₂ * R₂Inv * B₂ᵀ * P - P * B₁ * R₁Inv * B₁ᵀ * P - Q :=
  rfl

/-- Entrywise evaluation of `Matrix.lqGameRiccatiRHS`. -/
@[simp, grind =]
theorem lqGameRiccatiRHS_apply (i j : n) :
    lqGameRiccatiRHS A B₁ B₂ Q R₁Inv R₂Inv P i j =
      (-(Aᵀ * P) - P * A + P * B₂ * R₂Inv * B₂ᵀ * P - P * B₁ * R₁Inv * B₁ᵀ * P - Q) i j :=
  rfl

end RiccatiOp

/-- Symmetry preservation of `Matrix.lqGameRiccatiRHS` when `P`, `Q`, `R₁Inv`, and `R₂Inv` are
symmetric. -/
theorem isSymm_lqGameRiccatiRHS {A : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ} {B₂ : Matrix n m₂ ℝ}
    {Q : Matrix n n ℝ} {R₁Inv : Matrix m₁ m₁ ℝ} {R₂Inv : Matrix m₂ m₂ ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR₁ : R₁Inv.IsSymm) (hR₂ : R₂Inv.IsSymm) :
    (lqGameRiccatiRHS A B₁ B₂ Q R₁Inv R₂Inv P).IsSymm := by
  rw [lqGameRiccatiRHS_def, IsSymm, transpose_sub, transpose_sub, transpose_add, transpose_sub,
    transpose_neg]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR₁.eq, hR₂.eq, Matrix.mul_assoc]
  abel

/-- Under zero state drift (`A = 0`), `Matrix.lqGameRiccatiRHS` reduces to
`P * B₂ * R₂⁻¹ * B₂ᵀ * P - P * B₁ * R₁⁻¹ * B₁ᵀ * P - Q`. -/
@[simp, grind =]
theorem lqGameRiccatiRHS_zero_drift (B₁ : Matrix n m₁ ℝ) (B₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (R₁Inv : Matrix m₁ m₁ ℝ) (R₂Inv : Matrix m₂ m₂ ℝ) (P : Matrix n n ℝ) :
    lqGameRiccatiRHS (0 : Matrix n n ℝ) B₁ B₂ Q R₁Inv R₂Inv P =
      P * B₂ * R₂Inv * B₂ᵀ * P - P * B₁ * R₁Inv * B₁ᵀ * P - Q := by
  simp [lqGameRiccatiRHS_def]

section FeedbackLaws

/-- Maximizing Riccati state-feedback control law `(R₁⁻¹ * B₁ᵀ * P) *ᵥ x` for player 1. -/
def lqGameMaxFeedback (R₁Inv : Matrix m₁ m₁ ℝ) (B₁ : Matrix n m₁ ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) : m₁ → ℝ :=
  (R₁Inv * B₁ᵀ * P) *ᵥ x

/-- Definitional equality for `Matrix.lqGameMaxFeedback`. -/
theorem lqGameMaxFeedback_def (R₁Inv : Matrix m₁ m₁ ℝ) (B₁ : Matrix n m₁ ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) :
    lqGameMaxFeedback R₁Inv B₁ P x = (R₁Inv * B₁ᵀ * P) *ᵥ x :=
  rfl

/-- Coordinatewise evaluation of `Matrix.lqGameMaxFeedback`. -/
@[simp, grind =]
theorem lqGameMaxFeedback_apply (R₁Inv : Matrix m₁ m₁ ℝ) (B₁ : Matrix n m₁ ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) (j : m₁) :
    lqGameMaxFeedback R₁Inv B₁ P x j = ((R₁Inv * B₁ᵀ * P) *ᵥ x) j :=
  rfl

/-- Evaluating `Matrix.lqGameMaxFeedback` at the zero state yields `0`. -/
@[simp]
theorem lqGameMaxFeedback_zero (R₁Inv : Matrix m₁ m₁ ℝ) (B₁ : Matrix n m₁ ℝ)
    (P : Matrix n n ℝ) : lqGameMaxFeedback R₁Inv B₁ P 0 = 0 := by
  simp [lqGameMaxFeedback_def]

/-- Minimizing Riccati state-feedback control law `-((R₂⁻¹ * B₂ᵀ * P) *ᵥ x)` for player 2. -/
def lqGameMinFeedback (R₂Inv : Matrix m₂ m₂ ℝ) (B₂ : Matrix n m₂ ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) : m₂ → ℝ :=
  -((R₂Inv * B₂ᵀ * P) *ᵥ x)

/-- Definitional equality for `Matrix.lqGameMinFeedback`. -/
theorem lqGameMinFeedback_def (R₂Inv : Matrix m₂ m₂ ℝ) (B₂ : Matrix n m₂ ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) :
    lqGameMinFeedback R₂Inv B₂ P x = -((R₂Inv * B₂ᵀ * P) *ᵥ x) :=
  rfl

/-- Coordinatewise evaluation of `Matrix.lqGameMinFeedback`. -/
@[simp, grind =]
theorem lqGameMinFeedback_apply (R₂Inv : Matrix m₂ m₂ ℝ) (B₂ : Matrix n m₂ ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) (j : m₂) :
    lqGameMinFeedback R₂Inv B₂ P x j = -(((R₂Inv * B₂ᵀ * P) *ᵥ x) j) :=
  rfl

/-- Evaluating `Matrix.lqGameMinFeedback` at the zero state yields `0`. -/
@[simp]
theorem lqGameMinFeedback_zero (R₂Inv : Matrix m₂ m₂ ℝ) (B₂ : Matrix n m₂ ℝ)
    (P : Matrix n n ℝ) : lqGameMinFeedback R₂Inv B₂ P 0 = 0 := by
  simp [lqGameMinFeedback_def]

end FeedbackLaws

section CostAndPredicates

/-- Finite-horizon two-player zero-sum LQ game cost functional
`x(t_f)ᵀ F x(t_f) + ∫_{t₀}^{t_f} (x(τ)ᵀ Q(τ) x(τ) + u₂(τ)ᵀ R₂(τ) u₂(τ) - u₁(τ)ᵀ R₁(τ) u₁(τ)) dτ`,
which player 1 (`u₁`) maximizes and player 2 (`u₂`) minimizes. -/
noncomputable def lqGameCost (F : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ)
    (R₁ : ℝ → Matrix m₁ m₁ ℝ) (R₂ : ℝ → Matrix m₂ m₂ ℝ) (t₀ t_f : ℝ)
    (x : ℝ → n → ℝ) (u₁ : ℝ → m₁ → ℝ) (u₂ : ℝ → m₂ → ℝ) : ℝ :=
  x t_f ⬝ᵥ (F *ᵥ x t_f) +
    ∫ τ in t₀..t_f, (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u₂ τ ⬝ᵥ (R₂ τ *ᵥ u₂ τ) - u₁ τ ⬝ᵥ (R₁ τ *ᵥ u₁ τ))

/-- Definitional equality for `Matrix.lqGameCost`. -/
theorem lqGameCost_def (F : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ)
    (R₁ : ℝ → Matrix m₁ m₁ ℝ) (R₂ : ℝ → Matrix m₂ m₂ ℝ) (t₀ t_f : ℝ)
    (x : ℝ → n → ℝ) (u₁ : ℝ → m₁ → ℝ) (u₂ : ℝ → m₂ → ℝ) :
    lqGameCost F Q R₁ R₂ t₀ t_f x u₁ u₂ =
      x t_f ⬝ᵥ (F *ᵥ x t_f) +
        ∫ τ in t₀..t_f,
          (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u₂ τ ⬝ᵥ (R₂ τ *ᵥ u₂ τ) - u₁ τ ⬝ᵥ (R₁ τ *ᵥ u₁ τ)) :=
  rfl

/-- Zero-horizon evaluation of `Matrix.lqGameCost` at `t_f = t₀`. -/
@[simp, grind =]
theorem lqGameCost_same (F : Matrix n n ℝ) (Q : ℝ → Matrix n n ℝ)
    (R₁ : ℝ → Matrix m₁ m₁ ℝ) (R₂ : ℝ → Matrix m₂ m₂ ℝ) (t₀ : ℝ)
    (x : ℝ → n → ℝ) (u₁ : ℝ → m₁ → ℝ) (u₂ : ℝ → m₂ → ℝ) :
    lqGameCost F Q R₁ R₂ t₀ t₀ x u₁ u₂ = x t₀ ⬝ᵥ (F *ᵥ x t₀) := by
  simp [lqGameCost_def]

/-- Predicate asserting that `x` solves the controlled linear state ODE
`x'(t) = A(t) x(t) + B₁(t) u₁(t) + B₂(t) u₂(t)` on `Set.uIcc t₀ t_f` with initial state
`x(t₀) = x₀`. -/
def IsLQGameTrajectoryOn (A : ℝ → Matrix n n ℝ) (B₁ : ℝ → Matrix n m₁ ℝ)
    (B₂ : ℝ → Matrix n m₂ ℝ) (t₀ t_f : ℝ) (x₀ : n → ℝ) (x : ℝ → n → ℝ)
    (u₁ : ℝ → m₁ → ℝ) (u₂ : ℝ → m₂ → ℝ) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ uIcc t₀ t_f, HasDerivAt x (A t *ᵥ x t + B₁ t *ᵥ u₁ t + B₂ t *ᵥ u₂ t) t

/-- Definitional equality for `Matrix.IsLQGameTrajectoryOn`. -/
theorem isLQGameTrajectoryOn_def (A : ℝ → Matrix n n ℝ) (B₁ : ℝ → Matrix n m₁ ℝ)
    (B₂ : ℝ → Matrix n m₂ ℝ) (t₀ t_f : ℝ) (x₀ : n → ℝ) (x : ℝ → n → ℝ)
    (u₁ : ℝ → m₁ → ℝ) (u₂ : ℝ → m₂ → ℝ) :
    IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁ u₂ =
      (x t₀ = x₀ ∧
        ∀ t ∈ uIcc t₀ t_f, HasDerivAt x (A t *ᵥ x t + B₁ t *ᵥ u₁ t + B₂ t *ᵥ u₂ t) t) :=
  rfl

/-- Logical characterization of `Matrix.IsLQGameTrajectoryOn`. -/
@[simp, grind =]
theorem isLQGameTrajectoryOn_iff {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u₁ : ℝ → m₁ → ℝ} {u₂ : ℝ → m₂ → ℝ} :
    IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁ u₂ ↔
      x t₀ = x₀ ∧
        ∀ t ∈ uIcc t₀ t_f, HasDerivAt x (A t *ᵥ x t + B₁ t *ᵥ u₁ t + B₂ t *ᵥ u₂ t) t :=
  Iff.rfl

/-- Initial state extracted from `Matrix.IsLQGameTrajectoryOn`. -/
theorem IsLQGameTrajectoryOn.init {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u₁ : ℝ → m₁ → ℝ} {u₂ : ℝ → m₂ → ℝ}
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁ u₂) : x t₀ = x₀ :=
  hx.1

/-- Pointwise derivative extracted from `Matrix.IsLQGameTrajectoryOn`. -/
theorem IsLQGameTrajectoryOn.hasDerivAt {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u₁ : ℝ → m₁ → ℝ} {u₂ : ℝ → m₂ → ℝ}
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁ u₂) {t : ℝ} (ht : t ∈ uIcc t₀ t_f) :
    HasDerivAt x (A t *ᵥ x t + B₁ t *ᵥ u₁ t + B₂ t *ᵥ u₂ t) t :=
  hx.2 t ht

/-- Predicate asserting that `P` is a symmetric solution on `Set.uIcc t₀ t_f` to the backward
game-theoretic matrix differential Riccati equation `P'(t) = lqGameRiccatiRHS ... (P t)` with
terminal condition `P(t_f) = F`. -/
def IsLQGameRiccatiSolOn (A : ℝ → Matrix n n ℝ) (B₁ : ℝ → Matrix n m₁ ℝ)
    (B₂ : ℝ → Matrix n m₂ ℝ) (Q : ℝ → Matrix n n ℝ) (R₁Inv : ℝ → Matrix m₁ m₁ ℝ)
    (R₂Inv : ℝ → Matrix m₂ m₂ ℝ) (F : Matrix n n ℝ) (t₀ t_f : ℝ)
    (P : ℝ → Matrix n n ℝ) : Prop :=
  P t_f = F ∧ (∀ t ∈ uIcc t₀ t_f, (P t).IsSymm) ∧
    ∀ t ∈ uIcc t₀ t_f,
      HasDerivAt P (lqGameRiccatiRHS (A t) (B₁ t) (B₂ t) (Q t) (R₁Inv t) (R₂Inv t) (P t)) t

/-- Definitional equality for `Matrix.IsLQGameRiccatiSolOn`. -/
theorem isLQGameRiccatiSolOn_def (A : ℝ → Matrix n n ℝ) (B₁ : ℝ → Matrix n m₁ ℝ)
    (B₂ : ℝ → Matrix n m₂ ℝ) (Q : ℝ → Matrix n n ℝ) (R₁Inv : ℝ → Matrix m₁ m₁ ℝ)
    (R₂Inv : ℝ → Matrix m₂ m₂ ℝ) (F : Matrix n n ℝ) (t₀ t_f : ℝ)
    (P : ℝ → Matrix n n ℝ) :
    IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P =
      (P t_f = F ∧ (∀ t ∈ uIcc t₀ t_f, (P t).IsSymm) ∧
        ∀ t ∈ uIcc t₀ t_f,
          HasDerivAt P (lqGameRiccatiRHS (A t) (B₁ t) (B₂ t) (Q t) (R₁Inv t) (R₂Inv t) (P t)) t) :=
  rfl

/-- Logical characterization of `Matrix.IsLQGameRiccatiSolOn`. -/
@[simp, grind =]
theorem isLQGameRiccatiSolOn_iff {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {Q : ℝ → Matrix n n ℝ} {R₁Inv : ℝ → Matrix m₁ m₁ ℝ}
    {R₂Inv : ℝ → Matrix m₂ m₂ ℝ} {F : Matrix n n ℝ} {t₀ t_f : ℝ}
    {P : ℝ → Matrix n n ℝ} :
    IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P ↔
      P t_f = F ∧ (∀ t ∈ uIcc t₀ t_f, (P t).IsSymm) ∧
        ∀ t ∈ uIcc t₀ t_f,
          HasDerivAt P (lqGameRiccatiRHS (A t) (B₁ t) (B₂ t) (Q t) (R₁Inv t) (R₂Inv t) (P t)) t :=
  Iff.rfl

/-- Terminal condition extracted from `Matrix.IsLQGameRiccatiSolOn`. -/
theorem IsLQGameRiccatiSolOn.terminal {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {Q : ℝ → Matrix n n ℝ} {R₁Inv : ℝ → Matrix m₁ m₁ ℝ}
    {R₂Inv : ℝ → Matrix m₂ m₂ ℝ} {F : Matrix n n ℝ} {t₀ t_f : ℝ} {P : ℝ → Matrix n n ℝ}
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P) : P t_f = F :=
  hP.1

/-- Pointwise symmetry extracted from `Matrix.IsLQGameRiccatiSolOn`. -/
theorem IsLQGameRiccatiSolOn.isSymm {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {Q : ℝ → Matrix n n ℝ} {R₁Inv : ℝ → Matrix m₁ m₁ ℝ}
    {R₂Inv : ℝ → Matrix m₂ m₂ ℝ} {F : Matrix n n ℝ} {t₀ t_f : ℝ} {P : ℝ → Matrix n n ℝ}
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P) {t : ℝ}
    (ht : t ∈ uIcc t₀ t_f) : (P t).IsSymm :=
  hP.2.1 t ht

/-- Pointwise Riccati ODE derivative extracted from `Matrix.IsLQGameRiccatiSolOn`. -/
theorem IsLQGameRiccatiSolOn.hasDerivAt {A : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ}
    {B₂ : ℝ → Matrix n m₂ ℝ} {Q : ℝ → Matrix n n ℝ} {R₁Inv : ℝ → Matrix m₁ m₁ ℝ}
    {R₂Inv : ℝ → Matrix m₂ m₂ ℝ} {F : Matrix n n ℝ} {t₀ t_f : ℝ} {P : ℝ → Matrix n n ℝ}
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P) {t : ℝ}
    (ht : t ∈ uIcc t₀ t_f) :
    HasDerivAt P (lqGameRiccatiRHS (A t) (B₁ t) (B₂ t) (Q t) (R₁Inv t) (R₂Inv t) (P t)) t :=
  hP.2.2 t ht

end CostAndPredicates

end CoreDefs

/-! ### Pointwise and integral completion of squares -/

section CompletionOfSquares

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]

/-- **Pointwise LQ differential game completion of squares.** When `P`, `R₁`, and `R₂` are
symmetric with `R₁ * R₁Inv = 1` and `R₂ * R₂Inv = 1`, adding the quadratic-form derivative
`2 * ((A x + B₁ u₁ + B₂ u₂) ⬝ᵥ P x) + x ⬝ᵥ (lqGameRiccatiRHS ... P *ᵥ x)` to the stage
integrand `x ⬝ᵥ Q x + u₂ ⬝ᵥ R₂ u₂ - u₁ ⬝ᵥ R₁ u₁` cancels all state and cross terms and yields
the saddle-point difference of squared control residuals. -/
theorem lqGame_pointwise_completion_of_squares (A : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (B₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (R₁ R₁Inv : Matrix m₁ m₁ ℝ)
    (R₂ R₂Inv : Matrix m₂ m₂ ℝ) (P : Matrix n n ℝ) (hP : P.IsSymm) (hR₁ : R₁.IsSymm)
    (hR₂ : R₂.IsSymm) (hR₁Inv : R₁ * R₁Inv = 1) (hR₂Inv : R₂ * R₂Inv = 1)
    (x : n → ℝ) (u₁ : m₁ → ℝ) (u₂ : m₂ → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u₂ ⬝ᵥ (R₂ *ᵥ u₂) - u₁ ⬝ᵥ (R₁ *ᵥ u₁) +
        (2 * ((A *ᵥ x + B₁ *ᵥ u₁ + B₂ *ᵥ u₂) ⬝ᵥ (P *ᵥ x)) +
          x ⬝ᵥ (lqGameRiccatiRHS A B₁ B₂ Q R₁Inv R₂Inv P *ᵥ x)) =
      (u₂ - lqGameMinFeedback R₂Inv B₂ P x) ⬝ᵥ (R₂ *ᵥ (u₂ - lqGameMinFeedback R₂Inv B₂ P x)) -
        (u₁ - lqGameMaxFeedback R₁Inv B₁ P x) ⬝ᵥ (R₁ *ᵥ (u₁ - lqGameMaxFeedback R₁Inv B₁ P x)) := by
  have h1 := feedback_quad_expand B₁ hP hR₁ hR₁Inv x u₁
  have h2 := feedback_quad_expand B₂ hP hR₂ hR₂Inv x (-u₂)
  have hres₂ : (u₂ - lqGameMinFeedback R₂Inv B₂ P x) ⬝ᵥ
      (R₂ *ᵥ (u₂ - lqGameMinFeedback R₂Inv B₂ P x)) =
      u₂ ⬝ᵥ (R₂ *ᵥ u₂) + 2 * ((B₂ *ᵥ u₂) ⬝ᵥ (P *ᵥ x)) +
        x ⬝ᵥ ((P * B₂ * R₂Inv * B₂ᵀ * P) *ᵥ x) := by
    have hsign : u₂ - lqGameMinFeedback R₂Inv B₂ P x = -((-u₂) - (R₂Inv * B₂ᵀ * P) *ᵥ x) := by
      rw [lqGameMinFeedback_def]
      abel
    rw [hsign, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    simpa [mulVec_neg, neg_dotProduct, dotProduct_neg] using h2
  have hres₁ : (u₁ - lqGameMaxFeedback R₁Inv B₁ P x) ⬝ᵥ
      (R₁ *ᵥ (u₁ - lqGameMaxFeedback R₁Inv B₁ P x)) =
      u₁ ⬝ᵥ (R₁ *ᵥ u₁) - 2 * ((B₁ *ᵥ u₁) ⬝ᵥ (P *ᵥ x)) +
        x ⬝ᵥ ((P * B₁ * R₁Inv * B₁ᵀ * P) *ᵥ x) := by
    simpa [lqGameMaxFeedback_def] using h1
  have hAx1 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm x _, transpose_mulVec_dotProduct, dotProduct_comm]
  have hAx2 : x ⬝ᵥ ((P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_symm hP]
  rw [hres₂, hres₁, lqGameRiccatiRHS_def, sub_mulVec, sub_mulVec, add_mulVec, sub_mulVec,
    neg_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_neg,
    add_dotProduct, add_dotProduct, hAx1, hAx2]
  ring

variable {A P : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ} {B₂ : ℝ → Matrix n m₂ ℝ}
  {Q : ℝ → Matrix n n ℝ} {R₁ R₁Inv : ℝ → Matrix m₁ m₁ ℝ} {R₂ R₂Inv : ℝ → Matrix m₂ m₂ ℝ}
  {F : Matrix n n ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
  {u₁ : ℝ → m₁ → ℝ} {u₂ : ℝ → m₂ → ℝ}

/-- **Integral completion-of-squares identity for finite-horizon zero-sum LQ differential games.**
Along any state trajectory `x` starting at `x₀` and any symmetric terminal-value Riccati solution
`P` with `R₁ * R₁Inv = 1` and `R₂ * R₂Inv = 1` on `Set.uIcc t₀ t_f`, the LQ game cost splits into
`x₀ ⬝ᵥ (P t₀ *ᵥ x₀)` plus the integral difference of the player-2 and player-1 quadratic
feedback residuals. -/
theorem lqGameCost_eq_completion_of_squares
    (hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm) (hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁ u₂)
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) + u₂ τ ⬝ᵥ (R₂ τ *ᵥ u₂ τ) - u₁ τ ⬝ᵥ (R₁ τ *ᵥ u₁ τ))
      volume t₀ t_f)
    (hint_res : IntervalIntegrable
      (fun τ ↦
        (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) -
        (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))))
      volume t₀ t_f) :
    lqGameCost F Q R₁ R₂ t₀ t_f x u₁ u₂ = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) +
      ∫ τ in t₀..t_f,
        ((u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) -
        (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)))) := by
  have hderiv : ∀ τ ∈ uIcc t₀ t_f, HasDerivAt (fun t ↦ x t ⬝ᵥ (P t *ᵥ x t))
      (((u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) -
        (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)))) -
        (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u₂ τ ⬝ᵥ (R₂ τ *ᵥ u₂ τ) - u₁ τ ⬝ᵥ (R₁ τ *ᵥ u₁ τ))) τ :=
    fun τ hτ ↦ by
      convert hasDerivAt_quadForm (hP.isSymm hτ) (hx.hasDerivAt hτ)
        (hP.hasDerivAt hτ) using 1
      have hid := lqGame_pointwise_completion_of_squares (A τ) (B₁ τ) (B₂ τ) (Q τ) (R₁ τ)
        (R₁Inv τ) (R₂ τ) (R₂Inv τ) (P τ) (hP.isSymm hτ) (hR₁Symm τ hτ) (hR₂Symm τ hτ)
        (hR₁Inv τ hτ) (hR₂Inv τ hτ) (x τ) (u₁ τ) (u₂ τ)
      linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_cost)
  rw [hP.terminal, hx.init, intervalIntegral.integral_sub hint_res hint_cost] at hftc
  rw [lqGameCost_def]
  linarith

end CompletionOfSquares

/-! ### Equilibrium value, one-sided bounds, and feedback saddle points -/

section SaddlePointTheory

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
variable {A P : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ} {B₂ : ℝ → Matrix n m₂ ℝ}
variable {Q : ℝ → Matrix n n ℝ} {R₁ R₁Inv : ℝ → Matrix m₁ m₁ ℝ} {R₂ R₂Inv : ℝ → Matrix m₂ m₂ ℝ}
variable {F : Matrix n n ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
variable {u₁ : ℝ → m₁ → ℝ} {u₂ : ℝ → m₂ → ℝ}

/-- **Exact equilibrium value at Riccati feedback laws.** When player 1 plays
`lqGameMaxFeedback` and player 2 plays `lqGameMinFeedback` along a state trajectory `x` and
symmetric Riccati solution `P`, the finite-horizon LQ game cost equals `x₀ ⬝ᵥ (P t₀ *ᵥ x₀)`. -/
theorem lqGameCost_eq_saddleValue_of_feedback
    (hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm) (hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
      (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))
      (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)))
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hint_cost : IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
      lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
        (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
      lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
        (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f) :
    lqGameCost F Q R₁ R₂ t₀ t_f x
      (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))
      (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
  simpa using lqGameCost_eq_completion_of_squares hR₁Symm hR₂Symm hR₁Inv hR₂Inv hx hP hint_cost
    (by simp)

/-- **Upper saddle inequality for player 2's minimizing feedback.** When `t₀ ≤ t_f`, `R₁ τ` is
positive semidefinite on `Set.uIcc t₀ t_f`, and player 2 plays `lqGameMinFeedback`, any admissible
control `u₁` of player 1 achieves LQ cost at most `x₀ ⬝ᵥ (P t₀ *ᵥ x₀)`. -/
theorem lqGameCost_le_saddleValue_of_minFeedback (ht : t₀ ≤ t_f)
    (hR₁PSD : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).PosSemidef)
    (hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x u₁
      (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)))
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hint_cost : IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
      lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
        (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
      u₁ τ ⬝ᵥ (R₁ τ *ᵥ u₁ τ)) volume t₀ t_f)
    (hint_res₁ : IntervalIntegrable
      (fun τ ↦ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
        (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)))) volume t₀ t_f) :
    lqGameCost F Q R₁ R₂ t₀ t_f x u₁
      (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ≤ x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
  have hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₁PSD τ hτ).isHermitian
  have hint_res : IntervalIntegrable (fun τ ↦
      (lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) -
          lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
        (R₂ τ *ᵥ (lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) -
          lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) -
      (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
        (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)))) volume t₀ t_f := by
    have hneg : IntervalIntegrable (fun τ ↦
        -((u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))))) volume t₀ t_f :=
      hint_res₁.neg
    simpa only [sub_self, zero_dotProduct, zero_sub] using hneg
  rw [lqGameCost_eq_completion_of_squares hR₁Symm hR₂Symm hR₁Inv hR₂Inv hx hP hint_cost hint_res]
  simp only [sub_self, zero_dotProduct, zero_sub, intervalIntegral.integral_neg]
  have hnn : 0 ≤ ∫ τ in t₀..t_f,
      (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
        (R₁ τ *ᵥ (u₁ τ - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      posSemidef_quad_nonneg (hR₁PSD τ (uIcc_of_le ht ▸ hτ)) _
  linarith

/-- **Lower saddle inequality for player 1's maximizing feedback.** When `t₀ ≤ t_f`, `R₂ τ` is
positive semidefinite on `Set.uIcc t₀ t_f`, and player 1 plays `lqGameMaxFeedback`, any admissible
control `u₂` of player 2 incurs LQ cost at least `x₀ ⬝ᵥ (P t₀ *ᵥ x₀)`. -/
theorem saddleValue_le_lqGameCost_of_maxFeedback (ht : t₀ ≤ t_f)
    (hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm)
    (hR₂PSD : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).PosSemidef)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (hx : IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
      (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) u₂)
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hint_cost : IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
      u₂ τ ⬝ᵥ (R₂ τ *ᵥ u₂ τ) -
      lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
        (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f)
    (hint_res₂ : IntervalIntegrable
      (fun τ ↦ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
        (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)))) volume t₀ t_f) :
    x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤ lqGameCost F Q R₁ R₂ t₀ t_f x
      (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) u₂ := by
  have hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₂PSD τ hτ).isHermitian
  have hint_res : IntervalIntegrable (fun τ ↦
      (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
        (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) -
      (lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) -
          lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
        (R₁ τ *ᵥ (lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) -
          lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)))) volume t₀ t_f := by
    simpa only [sub_self, zero_dotProduct, sub_zero] using hint_res₂
  rw [lqGameCost_eq_completion_of_squares hR₁Symm hR₂Symm hR₁Inv hR₂Inv hx hP hint_cost hint_res]
  simp only [sub_self, zero_dotProduct, sub_zero]
  have hnn : 0 ≤ ∫ τ in t₀..t_f,
      (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
        (R₂ τ *ᵥ (u₂ τ - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      posSemidef_quad_nonneg (hR₂PSD τ (uIcc_of_le ht ▸ hτ)) _
  linarith

section ClosedLoopSaddle

variable {Γ₁ : Set (ℝ → (n → ℝ) → m₁ → ℝ)} {Γ₂ : Set (ℝ → (n → ℝ) → m₂ → ℝ)}
variable {J : (ℝ → (n → ℝ) → m₁ → ℝ) → (ℝ → (n → ℝ) → m₂ → ℝ) → ℝ}

/-- **Feedback saddle-point theorem for continuous-time zero-sum LQ differential games.** For any
payoff functional `J` evaluated along closed-loop trajectories of feedback laws `(γ₁, γ₂)`, the
Riccati feedback pair `(γ₁*, γ₂*) = (lqGameMaxFeedback, lqGameMinFeedback)` achieves value
`x₀ ⬝ᵥ (P t₀ *ᵥ x₀)` and satisfies `J γ₁ γ₂* ≤ J γ₁* γ₂* ≤ J γ₁* γ₂` for all `γ₁ ∈ Γ₁` and
`γ₂ ∈ Γ₂`. -/
theorem lqGame_feedback_saddle_point (ht : t₀ ≤ t_f)
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hR₁PSD : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).PosSemidef)
    (hR₂PSD : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).PosSemidef)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (h_star : ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
        (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)
        (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) =
        lqGameCost F Q R₁ R₂ t₀ t_f x
          (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))
          (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
          (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
        lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
          (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f)
    (h_dev₁ : ∀ γ₁ ∈ Γ₁, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x (fun τ ↦ γ₁ τ (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      J γ₁ (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) =
        lqGameCost F Q R₁ R₂ t₀ t_f x (fun τ ↦ γ₁ τ (x τ))
          (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
          (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
        γ₁ τ (x τ) ⬝ᵥ (R₁ τ *ᵥ γ₁ τ (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))))
        volume t₀ t_f)
    (h_dev₂ : ∀ γ₂ ∈ Γ₂, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
        (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) γ₂ =
        lqGameCost F Q R₁ R₂ t₀ t_f x
          (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        γ₂ τ (x τ) ⬝ᵥ (R₂ τ *ᵥ γ₂ τ (x τ)) -
        lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
          (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))))
        volume t₀ t_f) :
    J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)
        (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ∧
      (∀ γ₁ ∈ Γ₁,
        J γ₁ (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) ≤
          J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)
            (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y)) ∧
      (∀ γ₂ ∈ Γ₂,
        J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)
          (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) ≤
          J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) γ₂) := by
  have hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₁PSD τ hτ).isHermitian
  have hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₂PSD τ hτ).isHermitian
  obtain ⟨xStar, hxStar, hJStar, hintStar⟩ := h_star
  have hval : J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)
      (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) :=
    hJStar.trans (lqGameCost_eq_saddleValue_of_feedback hR₁Symm hR₂Symm hR₁Inv hR₂Inv
      hxStar hP hintStar)
  refine ⟨hval, fun γ₁ hγ₁ ↦ ?_, fun γ₂ hγ₂ ↦ ?_⟩
  · obtain ⟨x₁, hx₁, hJ₁, hint₁, hint_res₁⟩ := h_dev₁ γ₁ hγ₁
    rw [hval, hJ₁]
    exact lqGameCost_le_saddleValue_of_minFeedback ht hR₁PSD hR₂Symm hR₁Inv hR₂Inv hx₁ hP
      hint₁ hint_res₁
  · obtain ⟨x₂, hx₂, hJ₂, hint₂, hint_res₂⟩ := h_dev₂ γ₂ hγ₂
    rw [hval, hJ₂]
    exact saddleValue_le_lqGameCost_of_maxFeedback ht hR₁Symm hR₂PSD hR₁Inv hR₂Inv hx₂ hP
      hint₂ hint_res₂

/-- **Saddle-point characterization (`IsSaddlePointOn`) of the Riccati feedback laws.**
With player 2 minimizing `J` over `Γ₂` and player 1 maximizing `J` over `Γ₁`, the pair
`(lqGameMinFeedback, lqGameMaxFeedback)` is a saddle point of `fun γ₂ γ₁ ↦ J γ₁ γ₂` on
`Γ₂ × Γ₁`. -/
theorem isSaddlePointOn_lqGameFeedbackPayoff (ht : t₀ ≤ t_f)
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hR₁PSD : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).PosSemidef)
    (hR₂PSD : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).PosSemidef)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (h_dev₁ : ∀ γ₁ ∈ Γ₁, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x (fun τ ↦ γ₁ τ (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      J γ₁ (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) =
        lqGameCost F Q R₁ R₂ t₀ t_f x (fun τ ↦ γ₁ τ (x τ))
          (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
          (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
        γ₁ τ (x τ) ⬝ᵥ (R₁ τ *ᵥ γ₁ τ (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))))
        volume t₀ t_f)
    (h_dev₂ : ∀ γ₂ ∈ Γ₂, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
        (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) γ₂ =
        lqGameCost F Q R₁ R₂ t₀ t_f x
          (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        γ₂ τ (x τ) ⬝ᵥ (R₂ τ *ᵥ γ₂ τ (x τ)) -
        lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
          (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))))
        volume t₀ t_f) :
    IsSaddlePointOn Γ₂ Γ₁ (fun γ₂ γ₁ ↦ J γ₁ γ₂)
      (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y)
      (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) := by
  intro γ₂ hγ₂ γ₁ hγ₁
  have hR₁Symm : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₁PSD τ hτ).isHermitian
  have hR₂Symm : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR₂PSD τ hτ).isHermitian
  obtain ⟨x₁, hx₁, hJ₁, hint₁, hint_res₁⟩ := h_dev₁ γ₁ hγ₁
  obtain ⟨x₂, hx₂, hJ₂, hint₂, hint_res₂⟩ := h_dev₂ γ₂ hγ₂
  have hle : J γ₁ (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) ≤
      x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
    rw [hJ₁]
    exact lqGameCost_le_saddleValue_of_minFeedback ht hR₁PSD hR₂Symm hR₁Inv hR₂Inv hx₁ hP
      hint₁ hint_res₁
  have hge : x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤
      J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) γ₂ := by
    rw [hJ₂]
    exact saddleValue_le_lqGameCost_of_maxFeedback ht hR₁Symm hR₂PSD hR₁Inv hR₂Inv hx₂ hP
      hint₂ hint_res₂
  exact hle.trans hge

end ClosedLoopSaddle

end SaddlePointTheory

section NashEquilibrium

universe u
variable {n : Type u} {m₁ : Type u} {m₂ : Type u}
  [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
variable {A P : ℝ → Matrix n n ℝ} {B₁ : ℝ → Matrix n m₁ ℝ} {B₂ : ℝ → Matrix n m₂ ℝ}
variable {Q : ℝ → Matrix n n ℝ} {R₁ R₁Inv : ℝ → Matrix m₁ m₁ ℝ} {R₂ R₂Inv : ℝ → Matrix m₂ m₂ ℝ}
variable {F : Matrix n n ℝ} {t₀ t_f : ℝ} {x₀ : n → ℝ}
variable {Γ₁ : Set (ℝ → (n → ℝ) → m₁ → ℝ)} {Γ₂ : Set (ℝ → (n → ℝ) → m₂ → ℝ)}
variable {J : (ℝ → (n → ℝ) → m₁ → ℝ) → (ℝ → (n → ℝ) → m₂ → ℝ) → ℝ}

/-- **Feedback Nash equilibrium theorem (`GameTheory.IsNashEquilibriumOn`) for zero-sum LQ
differential games.** Under `GameTheory.zeroSumPayoff (fun γ₂ γ₁ ↦ J γ₁ γ₂)`, player 0 in
`twoPlayerSet Γ₂ Γ₁` (the minimizing player 2) and player 1 (the maximizing player 1) form a
constrained pure feedback Nash equilibrium at `(lqGameMinFeedback, lqGameMaxFeedback)`. -/
theorem isNashEquilibriumOn_lqGameFeedbackPayoff (ht : t₀ ≤ t_f)
    (hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁Inv R₂Inv F t₀ t_f P)
    (hR₁PSD : ∀ τ ∈ uIcc t₀ t_f, (R₁ τ).PosSemidef)
    (hR₂PSD : ∀ τ ∈ uIcc t₀ t_f, (R₂ τ).PosSemidef)
    (hR₁Inv : ∀ τ ∈ uIcc t₀ t_f, R₁ τ * R₁Inv τ = 1)
    (hR₂Inv : ∀ τ ∈ uIcc t₀ t_f, R₂ τ * R₂Inv τ = 1)
    (hγ₁_mem : (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) ∈ Γ₁)
    (hγ₂_mem : (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) ∈ Γ₂)
    (h_dev₁ : ∀ γ₁ ∈ Γ₁, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x (fun τ ↦ γ₁ τ (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      J γ₁ (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y) =
        lqGameCost F Q R₁ R₂ t₀ t_f x (fun τ ↦ γ₁ τ (x τ))
          (fun τ ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
          (R₂ τ *ᵥ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) -
        γ₁ τ (x τ) ⬝ᵥ (R₁ τ *ᵥ γ₁ τ (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))))
        volume t₀ t_f)
    (h_dev₂ : ∀ γ₂ ∈ Γ₂, ∃ x : ℝ → n → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ t₀ t_f x₀ x
        (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      J (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y) γ₂ =
        lqGameCost F Q R₁ R₂ t₀ t_f x
          (fun τ ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        γ₂ τ (x τ) ⬝ᵥ (R₂ τ *ᵥ γ₂ τ (x τ)) -
        lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
          (R₁ τ *ᵥ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) (x τ))) volume t₀ t_f ∧
      IntervalIntegrable
        (fun τ ↦ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (γ₂ τ (x τ) - lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) (x τ))))
        volume t₀ t_f) :
    GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet Γ₂ Γ₁)
      (GameTheory.zeroSumPayoff (fun γ₂ γ₁ ↦ J γ₁ γ₂))
      (GameTheory.twoPlayerProfile
        (fun τ y ↦ lqGameMinFeedback (R₂Inv τ) (B₂ τ) (P τ) y)
        (fun τ y ↦ lqGameMaxFeedback (R₁Inv τ) (B₁ τ) (P τ) y)) :=
  GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn.mpr
    ⟨hγ₂_mem, hγ₁_mem, isSaddlePointOn_lqGameFeedbackPayoff ht hP hR₁PSD hR₂PSD hR₁Inv hR₂Inv
      h_dev₁ h_dev₂⟩

end NashEquilibrium

/-! ### Nontrivial `Fin 2` witnesses and concrete solved LQ differential game -/

section Witnesses

/-- Nontrivial positive and negative witnesses for `Matrix.IsLQGameTrajectoryOn` on `Fin 2`. -/
theorem isLQGameTrajectoryOn_fin2_witnesses :
    (∃ (x : ℝ → Fin 2 → ℝ), Nontrivial (Fin 2) ∧
      IsLQGameTrajectoryOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        0 1 (fun _ ↦ 1) x (fun _ _ ↦ 1) (fun _ _ ↦ 0)) ∧
    (∃ (x : ℝ → Fin 2 → ℝ), Nontrivial (Fin 2) ∧
      ¬ IsLQGameTrajectoryOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        0 1 (fun _ ↦ 1) x (fun _ _ ↦ 1) (fun _ _ ↦ 0)) := by
  refine ⟨⟨fun t _ ↦ 1 + t, inferInstance, ?_, fun t _ ↦ ?_⟩,
    ⟨fun _ _ ↦ 1, inferInstance, fun h ↦ ?_⟩⟩
  · ext i
    simp
  · refine hasDerivAt_pi.mpr fun i ↦ ?_
    simpa [one_mulVec] using (hasDerivAt_id t).const_add (1 : ℝ)
  · have h0 := h.hasDerivAt (left_mem_uIcc)
    have h1 := congrFun (h0.unique (hasDerivAt_const 0 (fun _ : Fin 2 ↦ (1 : ℝ)))) 0
    simp at h1

/-- Nontrivial positive and negative witnesses for `Matrix.IsLQGameRiccatiSolOn` on `Fin 2`. -/
theorem isLQGameRiccatiSolOn_fin2_witnesses :
    (∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ), Nontrivial (Fin 2) ∧
      IsLQGameRiccatiSolOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ 0) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 1 P) ∧
    (∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ), Nontrivial (Fin 2) ∧
      ¬ IsLQGameRiccatiSolOn (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ 0) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 1 P) := by
  refine ⟨⟨fun _ ↦ 1, inferInstance, rfl, fun _ _ ↦ isSymm_one, fun t _ ↦ ?_⟩,
    ⟨fun t ↦ t • 1, inferInstance, fun h ↦ ?_⟩⟩
  · rw [lqGameRiccatiRHS_zero_drift]
    simp only [Matrix.mul_one, transpose_one, sub_self]
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  · have hd := h.hasDerivAt right_mem_uIcc
    rw [lqGameRiccatiRHS_zero_drift] at hd
    simp only [one_smul, Matrix.mul_one, transpose_one, sub_self] at hd
    have hconst : HasDerivAt (fun t : ℝ ↦ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
        simpa [Matrix.one_apply] using
          (hasDerivAt_id (1 : ℝ)).smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    have heq := congrFun (congrFun (hd.unique hconst) 0) 0
    simp at heq

private lemma lqGame_fin2_witness_traj
    (γ₁ γ₂ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) (c₁ c₂ : ℝ)
    (h₁ : γ₁ = fun _ y ↦ c₁ • y) (h₂ : γ₂ = fun _ y ↦ c₂ • y) :
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let traj : ℝ → Fin 2 → ℝ :=
      fun t ↦ Real.exp ((γ₁ 0 (fun _ ↦ 1) 0 + γ₂ 0 (fun _ ↦ 1) 0) * t) • x₀
    IsLQGameTrajectoryOn (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 x₀ traj
      (fun τ ↦ γ₁ τ (traj τ)) (fun τ ↦ γ₂ τ (traj τ)) := by
  subst h₁; subst h₂
  intro x₀ traj
  have hc₁ : (fun _ y : Fin 2 → ℝ ↦ c₁ • y) 0 (fun _ ↦ 1) 0 = c₁ := by simp
  have hc₂ : (fun _ y : Fin 2 → ℝ ↦ c₂ • y) 0 (fun _ ↦ 1) 0 = c₂ := by simp
  refine ⟨by ext i; simp [traj], fun t _ ↦ ?_⟩
  have hderiv_s : HasDerivAt (fun τ : ℝ ↦ Real.exp ((c₁ + c₂) * τ))
      ((c₁ + c₂) * Real.exp ((c₁ + c₂) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (c₁ + c₂)).exp
  have hderiv : HasDerivAt (fun τ ↦ Real.exp ((c₁ + c₂) * τ) • x₀)
      (((c₁ + c₂) * Real.exp ((c₁ + c₂) * t)) • x₀) t :=
    hasDerivAt_pi.mpr fun i ↦ by simpa using hderiv_s.mul_const (x₀ i)
  convert hderiv using 1
  · simp [traj, hc₁, hc₂]
  · ext i; simp [traj, hc₁, hc₂]; ring

private lemma lqGame_fin2_witness_strict_deviations :
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let traj : (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → ℝ → Fin 2 → ℝ :=
      fun γ₁ γ₂ t ↦ Real.exp ((γ₁ 0 (fun _ ↦ 1) 0 + γ₂ 0 (fun _ ↦ 1) 0) * t) • x₀
    let J : (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → ℝ :=
      fun γ₁ γ₂ ↦ lqGameCost 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 (traj γ₁ γ₂)
        (fun τ ↦ γ₁ τ (traj γ₁ γ₂ τ)) (fun τ ↦ γ₂ τ (traj γ₁ γ₂ τ))
    J (fun _ _ ↦ 0) (fun _ y ↦ (-1 : ℝ) • y) < 2 ∧
      2 < J (fun _ y ↦ (1 : ℝ) • y) (fun _ _ ↦ 0) := by
  intro x₀ traj J
  constructor
  · have h0 : traj (fun _ _ ↦ 0) (fun _ y ↦ (-1 : ℝ) • y) = fun t ↦ Real.exp (-t) • x₀ := by
      ext τ i; simp [traj]
    have hint_exp : ∫ τ in (0 : ℝ)..1, (2 * (Real.exp (-τ)) ^ 2) = 1 - Real.exp (-2) := by
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ -(Real.exp (-2 * t))) (2 * (Real.exp (-τ)) ^ 2) τ := fun τ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.exp (-2 * t))) (2 * Real.exp (-2 * τ)) τ := by
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-2 : ℝ)).exp
          convert h2.neg using 1; ring
        convert h1 using 1; rw [← Real.exp_natCast_mul]; ring_nf
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun τ : ℝ ↦ 2 * (Real.exp (-τ)) ^ 2)).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hJ0 : J (fun _ _ ↦ 0) (fun _ y ↦ (-1 : ℝ) • y) =
        2 * (Real.exp (-1)) ^ 2 + ∫ τ in (0 : ℝ)..1, (2 * (Real.exp (-τ)) ^ 2) := by
      simp only [J, lqGameCost_def, one_mulVec, zero_mulVec, dotProduct_zero,
        zero_add, sub_zero, h0]
      congr 1
      · simp [dotProduct, x₀]; ring
      · refine intervalIntegral.integral_congr fun τ _ ↦ ?_; simp [dotProduct, x₀]; ring
    have hexp_eq : (Real.exp (-1 : ℝ)) ^ 2 = Real.exp (-2) := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [hJ0, hint_exp, hexp_eq]; linarith
  · have h0 : traj (fun _ y ↦ (1 : ℝ) • y) (fun _ _ ↦ 0) = fun t ↦ Real.exp t • x₀ := by
      ext τ i; simp [traj]
    have hint_exp : ∫ τ in (0 : ℝ)..1, -(2 * (Real.exp τ) ^ 2) = 1 - Real.exp 2 := by
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ -(Real.exp (2 * t))) (-(2 * (Real.exp τ) ^ 2)) τ := fun τ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.exp (2 * t))) (-(2 * Real.exp (2 * τ))) τ := by
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (2 : ℝ)).exp
          convert h2.neg using 1
        convert h1 using 1; rw [← Real.exp_natCast_mul]; ring_nf
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop :
          Continuous (fun τ : ℝ ↦ -(2 * (Real.exp τ) ^ 2))).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hexp_eq : (Real.exp (1 : ℝ)) ^ 2 = Real.exp 2 := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one]
    have hJ0 : J (fun _ y ↦ (1 : ℝ) • y) (fun _ _ ↦ 0) =
        2 * (Real.exp 1) ^ 2 + ∫ τ in (0 : ℝ)..1, -(2 * (Real.exp τ) ^ 2) := by
      simp only [J, lqGameCost_def, one_mulVec, zero_mulVec, dotProduct_zero,
        zero_add, zero_sub, h0]
      congr 1
      · simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, x₀, mul_one]; ring
      · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, x₀, mul_one]; ring
    have hexp_gt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [hJ0, hint_exp, hexp_eq]; linarith

/-- Concrete solved `Fin 2` zero-sum LQ differential game witness with `A = 0`, `B₁ = B₂ = 1`,
`R₁ = R₂ = 1`, `Q = 0`, `F = 1`, `t₀ = 0`, `t_f = 1`, and constant Riccati solution `P(t) = 1`.
Over proportional linear feedback laws `γ(t, x) = c • x`, the Riccati feedback pair `(id, -id)`
achieves exact value `x₀ ⬝ᵥ x₀ = 2` at `x₀ = (1, 1)`, satisfies both `IsSaddlePointOn` and
`GameTheory.IsNashEquilibriumOn`, and exhibits strict deviation separation against the zero
feedback law. -/
theorem lqGame_fin2_solved_witness :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let R₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let γ₁Star : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun τ y ↦ lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) y
    let γ₂Star : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun τ y ↦ lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) y
    ∃ (Γ₁ : Set (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ)) (Γ₂ : Set (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ))
      (J : (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → ℝ),
      Nontrivial (Fin 2) ∧ IsLQGameRiccatiSolOn A B₁ B₂ Q R₁ R₂ F 0 1 P ∧
      γ₁Star ∈ Γ₁ ∧ γ₂Star ∈ Γ₂ ∧
      IsSaddlePointOn Γ₂ Γ₁ (fun γ₂ γ₁ ↦ J γ₁ γ₂) γ₂Star γ₁Star ∧
      GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet Γ₂ Γ₁)
        (GameTheory.zeroSumPayoff (fun γ₂ γ₁ ↦ J γ₁ γ₂))
        (GameTheory.twoPlayerProfile γ₂Star γ₁Star) ∧
      J γ₁Star γ₂Star = 2 ∧
      (∃ γ₁ ∈ Γ₁, J γ₁ γ₂Star < J γ₁Star γ₂Star) ∧
      (∃ γ₂ ∈ Γ₂, J γ₁Star γ₂Star < J γ₁Star γ₂) := by
  intro A B₁ B₂ Q R₁ R₂ F P γ₁Star γ₂Star
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let Γ : Set (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) := {γ | ∃ c : ℝ, γ = fun _ y ↦ c • y}
  let traj : (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → ℝ → Fin 2 → ℝ :=
    fun γ₁ γ₂ t ↦ Real.exp ((γ₁ 0 (fun _ ↦ 1) 0 + γ₂ 0 (fun _ ↦ 1) 0) * t) • x₀
  let J : (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → (ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) → ℝ :=
    fun γ₁ γ₂ ↦ lqGameCost F Q R₁ R₂ 0 1 (traj γ₁ γ₂)
      (fun τ ↦ γ₁ τ (traj γ₁ γ₂ τ)) (fun τ ↦ γ₂ τ (traj γ₁ γ₂ τ))
  have hP : IsLQGameRiccatiSolOn A B₁ B₂ Q R₁ R₂ F 0 1 P :=
    ⟨rfl, fun _ _ ↦ isSymm_one, fun t _ ↦ by
      rw [lqGameRiccatiRHS_zero_drift]
      simp only [P, B₁, B₂, R₁, R₂, Q, Matrix.mul_one, transpose_one, sub_self]
      exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
        hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)⟩
  have hγ₁_eq : γ₁Star = fun _ y ↦ (1 : ℝ) • y := by ext τ y i; simp [γ₁Star, B₁, R₁, P]
  have hγ₂_eq : γ₂Star = fun _ y ↦ (-1 : ℝ) • y := by ext τ y i; simp [γ₂Star, B₂, R₂, P]
  have hγ₁_mem : γ₁Star ∈ Γ := ⟨1, hγ₁_eq⟩
  have hγ₂_mem : γ₂Star ∈ Γ := ⟨-1, hγ₂_eq⟩
  have hcont_traj : ∀ γ₁ γ₂ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ, Continuous (traj γ₁ γ₂) :=
    fun γ₁ γ₂ ↦ continuous_pi fun _ ↦ by dsimp only [traj]; fun_prop
  have h_dev₁ : ∀ γ₁ ∈ Γ, ∃ x : ℝ → Fin 2 → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ 0 1 x₀ x (fun τ ↦ γ₁ τ (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ)) ∧
      J γ₁ γ₂Star = lqGameCost F Q R₁ R₂ 0 1 x (fun τ ↦ γ₁ τ (x τ))
        (fun τ ↦ lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ) ⬝ᵥ
          (R₂ τ *ᵥ lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ)) -
        γ₁ τ (x τ) ⬝ᵥ (R₁ τ *ᵥ γ₁ τ (x τ))) volume 0 1 ∧
      IntervalIntegrable
        (fun τ ↦ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ)) ⬝ᵥ
          (R₁ τ *ᵥ (γ₁ τ (x τ) - lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ))))
        volume 0 1 := by
    rintro γ₁ ⟨c₁, rfl⟩
    have hct : Continuous (traj (fun _ y ↦ c₁ • y) γ₂Star) :=
      hcont_traj (fun _ y ↦ c₁ • y) γ₂Star
    refine ⟨traj (fun _ y ↦ c₁ • y) γ₂Star,
      lqGame_fin2_witness_traj _ γ₂Star c₁ (-1) rfl hγ₂_eq, rfl,
      Continuous.intervalIntegrable (by
        change Continuous (fun τ ↦
          _ ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ _) + _ ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ _) -
          (c₁ • _) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (c₁ • _)))
        simp only [zero_mulVec, one_mulVec, dotProduct, lqGameMinFeedback_apply, R₂, B₂, P,
          transpose_one, Matrix.one_mul, Pi.smul_apply, smul_eq_mul]; fun_prop) 0 1,
      Continuous.intervalIntegrable (by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lqGameMaxFeedback_apply,
          R₁, B₁, P, transpose_one, Matrix.one_mul, one_mulVec]; fun_prop) 0 1⟩
  have h_dev₂ : ∀ γ₂ ∈ Γ, ∃ x : ℝ → Fin 2 → ℝ,
      IsLQGameTrajectoryOn A B₁ B₂ 0 1 x₀ x
        (fun τ ↦ lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      J γ₁Star γ₂ = lqGameCost F Q R₁ R₂ 0 1 x
        (fun τ ↦ lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ)) (fun τ ↦ γ₂ τ (x τ)) ∧
      IntervalIntegrable (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        γ₂ τ (x τ) ⬝ᵥ (R₂ τ *ᵥ γ₂ τ (x τ)) -
        lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ) ⬝ᵥ
          (R₁ τ *ᵥ lqGameMaxFeedback (R₁ τ) (B₁ τ) (P τ) (x τ))) volume 0 1 ∧
      IntervalIntegrable
        (fun τ ↦ (γ₂ τ (x τ) - lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ)) ⬝ᵥ
          (R₂ τ *ᵥ (γ₂ τ (x τ) - lqGameMinFeedback (R₂ τ) (B₂ τ) (P τ) (x τ))))
        volume 0 1 := by
    rintro γ₂ ⟨c₂, rfl⟩
    have hct : Continuous (traj γ₁Star (fun _ y ↦ c₂ • y)) :=
      hcont_traj γ₁Star (fun _ y ↦ c₂ • y)
    refine ⟨traj γ₁Star (fun _ y ↦ c₂ • y),
      lqGame_fin2_witness_traj γ₁Star _ 1 c₂ hγ₁_eq rfl, rfl,
      Continuous.intervalIntegrable (by
        change Continuous (fun τ ↦
          _ ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ _) +
          (c₂ • _) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (c₂ • _)) - _ ⬝ᵥ _)
        simp only [zero_mulVec, one_mulVec, dotProduct, lqGameMaxFeedback_apply, R₁, B₁, P,
          transpose_one, Matrix.one_mul, Pi.smul_apply, smul_eq_mul]; fun_prop) 0 1,
      Continuous.intervalIntegrable (by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lqGameMinFeedback_apply,
          R₂, B₂, P, transpose_one, Matrix.one_mul, one_mulVec]; fun_prop) 0 1⟩
  have hRPSD : ∀ τ ∈ uIcc (0 : ℝ) 1, (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    fun _ _ ↦ Matrix.PosSemidef.one
  have hRInv : ∀ τ ∈ uIcc (0 : ℝ) 1, (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = 1 :=
    fun _ _ ↦ Matrix.one_mul 1
  have hval : J γ₁Star γ₂Star = 2 := by
    have htr_const : traj γ₁Star γ₂Star = fun _ ↦ x₀ := by
      ext τ i; simp [traj, γ₁Star, γ₂Star, R₁, R₂, B₁, B₂, P]
    simp [J, htr_const, lqGameCost_def, F, Q, R₁, R₂, γ₁Star, γ₂Star, B₁, B₂, P, x₀, dotProduct]
    norm_num
  have hdev_strict := lqGame_fin2_witness_strict_deviations
  refine ⟨Γ, Γ, J, inferInstance, hP, hγ₁_mem, hγ₂_mem,
    isSaddlePointOn_lqGameFeedbackPayoff (by norm_num) hP hRPSD hRPSD hRInv hRInv h_dev₁ h_dev₂,
    isNashEquilibriumOn_lqGameFeedbackPayoff (by norm_num) hP hRPSD hRPSD hRInv hRInv
      hγ₁_mem hγ₂_mem h_dev₁ h_dev₂, hval,
    ⟨fun _ _ ↦ 0, ⟨0, by ext; simp⟩, by rw [hval, hγ₂_eq]; exact hdev_strict.1⟩,
    ⟨fun _ _ ↦ 0, ⟨0, by ext; simp⟩, by rw [hval, hγ₁_eq]; exact hdev_strict.2⟩⟩

end Witnesses

end Matrix
