module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Standard-Form Primal–Dual Convex Quadratic Programming Interior-Point Foundations

Reusable foundations for primal–dual interior-point methods on standard-form convex quadratic
programs $\min \{c^\top x + \tfrac{1}{2} x^\top Q x : A x = b,\; x \ge 0\}$ over finite index
types `m` and `n`:

1. **Primal–dual convex QP formulation & weak duality**: primal objective `qpStdPrimalObj`,
   Wolfe/Dorn dual objective `qpStdDualObj`, primal feasibility `IsQPStdPrimalFeasible`, dual
   feasibility `IsQPStdDualFeasible`, the exact duality-gap identity
   `qpStdPrimalObj_sub_qpStdDualObj_eq`, and weak duality `qpStdDualObj_le_qpStdPrimalObj` when
   `Q.PosSemidef`.
2. **Complementarity, residuals, scaling, and Newton system reductions**: guarded complementarity
   measure `compMeasure`, primal/dual/complementarity residuals (`primalResidual`, `dualResidual`,
   `compResidual`), diagonal scaling matrices (`ipmScalingDiag`, `ipmScalingInvDiag`), the three
   equivalent Newton systems (`IsUnreducedNewtonStep`, `augmentedMatrix` /
   `IsAugmentedNewtonStep`, `normalMatrix` / `IsNormalNewtonStep`), positive-definiteness of
   `Q + ipmScalingInvDiag x s` and `normalMatrix Q A x s`, exact reduction equivalences, the linear
   programming specialization `lp_deltaX_eq`, invertibility `isUnit_augmentedMatrix`, and unique
   solvability `existsUnique_isUnreducedNewtonStep`.
3. **Symmetric central-path neighbourhood and boundary stepsizes**: Euclidean vector norm
   `vecNorm`, symmetric $\mathcal{N}_\infty(\gamma, \beta)$ neighbourhood `InCentralPathNbhd`,
   maximum boundary stepsize `stepToBoundary`, strict positivity and coordinatewise preservation
   lemmas, and concrete `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- Primal–dual formulation & weak duality: `Optimization.InteriorPoint.qpStdPrimalObj`,
  `Optimization.InteriorPoint.qpStdDualObj`,
  `Optimization.InteriorPoint.IsQPStdPrimalFeasible`,
  `Optimization.InteriorPoint.IsQPStdDualFeasible`,
  `Optimization.InteriorPoint.qpStdPrimalObj_sub_qpStdDualObj_eq`,
  `Optimization.InteriorPoint.qpStdDualObj_le_qpStdPrimalObj`.
- Residuals, scaling & Newton systems: `Optimization.InteriorPoint.compMeasure`,
  `Optimization.InteriorPoint.compMeasure_eq_div`, `Optimization.InteriorPoint.compMeasure_pos`,
  `Optimization.InteriorPoint.primalResidual`, `Optimization.InteriorPoint.dualResidual`,
  `Optimization.InteriorPoint.compResidual`, `Optimization.InteriorPoint.ipmScalingDiag`,
  `Optimization.InteriorPoint.ipmScalingInvDiag`,
  `Optimization.InteriorPoint.ipmScalingDiag_mul_ipmScalingInvDiag`,
  `Optimization.InteriorPoint.ipmScalingInvDiag_mul_ipmScalingDiag`,
  `Optimization.InteriorPoint.ipmScalingDiag_posDef`,
  `Optimization.InteriorPoint.ipmScalingInvDiag_posDef`,
  `Optimization.InteriorPoint.IsUnreducedNewtonStep`,
  `Optimization.InteriorPoint.augmentedMatrix`,
  `Optimization.InteriorPoint.IsAugmentedNewtonStep`,
  `Optimization.InteriorPoint.normalMatrix`,
  `Optimization.InteriorPoint.IsNormalNewtonStep`,
  `Optimization.InteriorPoint.posDef_add_ipmScalingInvDiag`,
  `Optimization.InteriorPoint.posDef_normalMatrix`,
  `Optimization.InteriorPoint.isUnreducedNewtonStep_iff_isAugmentedNewtonStep`,
  `Optimization.InteriorPoint.isAugmentedNewtonStep_iff_isNormalNewtonStep`,
  `Optimization.InteriorPoint.lp_deltaX_eq`,
  `Optimization.InteriorPoint.isUnit_augmentedMatrix`,
  `Optimization.InteriorPoint.existsUnique_isUnreducedNewtonStep`.
- Neighbourhood, boundary stepsize & witnesses: `Optimization.InteriorPoint.vecNorm`,
  `Optimization.InteriorPoint.vecNorm_nonneg`, `Optimization.InteriorPoint.vecNorm_smul`,
  `Optimization.InteriorPoint.vecNorm_add_le`, `Optimization.InteriorPoint.vecNorm_eq_zero_iff`,
  `Optimization.InteriorPoint.InCentralPathNbhd`,
  `Optimization.InteriorPoint.stepToBoundary`, `Optimization.InteriorPoint.stepToBoundary_pos`,
  `Optimization.InteriorPoint.stepToBoundary_le_neg_div`,
  `Optimization.InteriorPoint.add_smul_pos_of_lt_stepToBoundary`,
  `Optimization.InteriorPoint.add_smul_pos_fraction`,
  `Optimization.InteriorPoint.exists_isQPStdPrimalFeasible_fin_two`,
  `Optimization.InteriorPoint.exists_not_isQPStdPrimalFeasible_fin_two`,
  `Optimization.InteriorPoint.exists_isQPStdDualFeasible_fin_two`,
  `Optimization.InteriorPoint.exists_not_isQPStdDualFeasible_fin_two`,
  `Optimization.InteriorPoint.exists_inCentralPathNbhd_fin_two`,
  `Optimization.InteriorPoint.exists_not_inCentralPathNbhd_fin_two`,
  `Optimization.InteriorPoint.exists_posDef_normalMatrix_fin_two`,
  `Optimization.InteriorPoint.exists_not_posDef_add_ipmScalingInvDiag_fin_two`,
  `Optimization.InteriorPoint.exists_not_posDef_normalMatrix_fin_two`.

## References

* Filippo Zanetti, Jacek Gondzio, *A new stopping criterion for Krylov solvers applied in
  Interior Point Methods*, arXiv:2106.16090 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Primal–Dual Convex QP Formulation & Weak Duality -/

section QPFormulation

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal objective `c ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ (Q *ᵥ x))` for a standard-form QP. -/
noncomputable def qpStdPrimalObj (Q : Matrix n n ℝ) (c x : n → ℝ) : ℝ :=
  c ⬝ᵥ x + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x))

/-- Definitional unfolding of `qpStdPrimalObj`. -/
theorem qpStdPrimalObj_def (Q : Matrix n n ℝ) (c x : n → ℝ) :
    qpStdPrimalObj Q c x = c ⬝ᵥ x + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) := rfl

@[simp, grind =] theorem qpStdPrimalObj_zero (Q : Matrix n n ℝ) (c : n → ℝ) :
    qpStdPrimalObj Q c 0 = 0 := by
  simp [qpStdPrimalObj_def]

@[simp, grind =] theorem qpStdPrimalObj_zero_matrix (c x : n → ℝ) :
    qpStdPrimalObj 0 c x = c ⬝ᵥ x := by
  simp [qpStdPrimalObj_def]

/-- Dual objective `b ⬝ᵥ y - (1 / 2) * (x' ⬝ᵥ (Q *ᵥ x'))` for a standard-form QP. -/
noncomputable def qpStdDualObj (Q : Matrix n n ℝ) (b : m → ℝ) (x' : n → ℝ) (y : m → ℝ) : ℝ :=
  b ⬝ᵥ y - (1 / 2 : ℝ) * (x' ⬝ᵥ (Q *ᵥ x'))

/-- Definitional unfolding of `qpStdDualObj`. -/
theorem qpStdDualObj_def (Q : Matrix n n ℝ) (b : m → ℝ) (x' : n → ℝ) (y : m → ℝ) :
    qpStdDualObj Q b x' y = b ⬝ᵥ y - (1 / 2 : ℝ) * (x' ⬝ᵥ (Q *ᵥ x')) := rfl

@[simp, grind =] theorem qpStdDualObj_zero (Q : Matrix n n ℝ) (b : m → ℝ) :
    qpStdDualObj Q b 0 0 = 0 := by
  simp [qpStdDualObj_def]

@[simp, grind =] theorem qpStdDualObj_zero_matrix (b : m → ℝ) (x' : n → ℝ) (y : m → ℝ) :
    qpStdDualObj 0 b x' y = b ⬝ᵥ y := by
  simp [qpStdDualObj_def]

omit [Fintype m] in
/-- Primal feasibility for a standard-form QP: `A *ᵥ x = b` and `0 ≤ x j` for all `j`. -/
def IsQPStdPrimalFeasible (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 ≤ x j

omit [Fintype m] in
/-- Definitional unfolding of `IsQPStdPrimalFeasible`. -/
theorem isQPStdPrimalFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsQPStdPrimalFeasible A b x = (A *ᵥ x = b ∧ ∀ j, 0 ≤ x j) := rfl

omit [Fintype m] in
@[simp, grind =] theorem isQPStdPrimalFeasible_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsQPStdPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := Iff.rfl

omit [Fintype m] in
/-- A primal feasible vector satisfies `A *ᵥ x = b`. -/
theorem IsQPStdPrimalFeasible.mulVec_eq {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : IsQPStdPrimalFeasible A b x) : A *ᵥ x = b := hx.1

omit [Fintype m] in
/-- Every coordinate of a primal feasible vector is nonnegative. -/
theorem IsQPStdPrimalFeasible.nonneg {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : IsQPStdPrimalFeasible A b x) (j : n) : 0 ≤ x j := hx.2 j

/-- Dual feasibility for a standard-form QP: `Aᵀ *ᵥ y + s - Q *ᵥ x' = c` and `0 ≤ s j` for all
`j`. -/
def IsQPStdDualFeasible (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c : n → ℝ) (x' : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + s - Q *ᵥ x' = c ∧ ∀ j, 0 ≤ s j

/-- Definitional unfolding of `IsQPStdDualFeasible`. -/
theorem isQPStdDualFeasible_def (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c : n → ℝ) (x' : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) :
    IsQPStdDualFeasible Q A c x' y s = (Aᵀ *ᵥ y + s - Q *ᵥ x' = c ∧ ∀ j, 0 ≤ s j) := rfl

@[simp, grind =] theorem isQPStdDualFeasible_iff {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {c : n → ℝ} {x' : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsQPStdDualFeasible Q A c x' y s ↔ Aᵀ *ᵥ y + s - Q *ᵥ x' = c ∧ ∀ j, 0 ≤ s j := Iff.rfl

/-- A dual feasible triple satisfies `Aᵀ *ᵥ y + s - Q *ᵥ x' = c`. -/
theorem IsQPStdDualFeasible.eq_c {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {c : n → ℝ}
    {x' : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hdual : IsQPStdDualFeasible Q A c x' y s) :
    Aᵀ *ᵥ y + s - Q *ᵥ x' = c := hdual.1

/-- Every coordinate of the dual slack vector in a dual feasible triple is nonnegative. -/
theorem IsQPStdDualFeasible.nonneg {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {c : n → ℝ}
    {x' : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hdual : IsQPStdDualFeasible Q A c x' y s) (j : n) :
    0 ≤ s j := hdual.2 j

/-- Exact duality-gap identity for a symmetric QP matrix `Q` whenever `A *ᵥ x = b` and
`Aᵀ *ᵥ y + s - Q *ᵥ x' = c`. -/
theorem qpStdPrimalObj_sub_qpStdDualObj_eq {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {c x x' : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hQ : Q.IsSymm) (hx : A *ᵥ x = b) (hdual : Aᵀ *ᵥ y + s - Q *ᵥ x' = c) :
    qpStdPrimalObj Q c x - qpStdDualObj Q b x' y =
      x ⬝ᵥ s + (1 / 2 : ℝ) * ((x - x') ⬝ᵥ (Q *ᵥ (x - x'))) := by
  have hc : c = Aᵀ *ᵥ y + s - Q *ᵥ x' := hdual.symm
  have hAy : (Aᵀ *ᵥ y) ⬝ᵥ x = b ⬝ᵥ y := by
    calc
      (Aᵀ *ᵥ y) ⬝ᵥ x = (y ᵥ* A) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
      _ = b ⬝ᵥ y := by rw [hx, dotProduct_comm]
  have hsym : x' ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ x') := by
    calc
      x' ⬝ᵥ (Q *ᵥ x) = (x' ᵥ* Q) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (Qᵀ *ᵥ x') ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (Q *ᵥ x') ⬝ᵥ x := by rw [hQ.eq]
      _ = x ⬝ᵥ (Q *ᵥ x') := by rw [dotProduct_comm]
  have hlin : c ⬝ᵥ x = b ⬝ᵥ y + x ⬝ᵥ s - (Q *ᵥ x') ⬝ᵥ x := by
    rw [hc, sub_dotProduct, add_dotProduct, hAy, dotProduct_comm s x]
  have hquad : (x - x') ⬝ᵥ (Q *ᵥ (x - x')) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * ((Q *ᵥ x') ⬝ᵥ x) + x' ⬝ᵥ (Q *ᵥ x') := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym,
      dotProduct_comm (Q *ᵥ x') x]
    ring
  rw [qpStdPrimalObj_def, qpStdDualObj_def, hlin, hquad]
  ring

/-- Weak duality for standard-form convex QP: if `Q` is positive semidefinite, `x` is primal
feasible, and `(x', y, s)` is dual feasible, then the dual objective is bounded above by the
primal objective. -/
theorem qpStdDualObj_le_qpStdPrimalObj {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {c x x' : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hQ : Q.PosSemidef) (hx : IsQPStdPrimalFeasible A b x)
    (hdual : IsQPStdDualFeasible Q A c x' y s) :
    qpStdDualObj Q b x' y ≤ qpStdPrimalObj Q c x := by
  have hsym : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hgap := qpStdPrimalObj_sub_qpStdDualObj_eq hsym hx.mulVec_eq hdual.eq_c
  have hxs : 0 ≤ x ⬝ᵥ s := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx.nonneg j) (hdual.nonneg j)
  have hquad : 0 ≤ (x - x') ⬝ᵥ (Q *ᵥ (x - x')) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - x')
  linarith

end QPFormulation

/-! ### 2. Complementarity, Residuals, Scaling, and Newton System Reductions -/

section Residuals

variable {m n : Type*}

/-- Perturbed complementarity residual `fun j ↦ σ * μ - x j * s j`. -/
def compResidual (x s : n → ℝ) (σ μ : ℝ) : n → ℝ :=
  fun j ↦ σ * μ - x j * s j

/-- Definitional unfolding of `compResidual`. -/
theorem compResidual_def (x s : n → ℝ) (σ μ : ℝ) :
    compResidual x s σ μ = fun j ↦ σ * μ - x j * s j := rfl

@[simp, grind =] theorem compResidual_apply (x s : n → ℝ) (σ μ : ℝ) (j : n) :
    compResidual x s σ μ j = σ * μ - x j * s j := rfl

/-- `compResidual x s σ μ = 0` if and only if `x j * s j = σ * μ` for all `j`. -/
theorem compResidual_eq_zero_iff {x s : n → ℝ} {σ μ : ℝ} :
    compResidual x s σ μ = 0 ↔ ∀ j, x j * s j = σ * μ := by
  simp only [compResidual_def, funext_iff, Pi.zero_apply, sub_eq_zero, eq_comm]

section FintypeResiduals

variable [Fintype n]

/-- Complementarity measure `(x ⬝ᵥ s) / card n`, explicitly guarded to `0` when `n` is empty. -/
noncomputable def compMeasure (x s : n → ℝ) : ℝ :=
  if Fintype.card n = 0 then 0 else (x ⬝ᵥ s) / (Fintype.card n : ℝ)

/-- Definitional unfolding of `compMeasure`. -/
theorem compMeasure_def (x s : n → ℝ) :
    compMeasure x s = if Fintype.card n = 0 then 0 else (x ⬝ᵥ s) / (Fintype.card n : ℝ) := rfl

/-- On nonempty index types, `compMeasure x s` equals `(x ⬝ᵥ s) / Fintype.card n`. -/
theorem compMeasure_eq_div [Nonempty n] (x s : n → ℝ) :
    compMeasure x s = (x ⬝ᵥ s) / (Fintype.card n : ℝ) := by
  simp [compMeasure_def, Fintype.card_ne_zero]

@[simp, grind =] theorem compMeasure_zero_left (s : n → ℝ) : compMeasure 0 s = 0 := by
  simp [compMeasure_def]

@[simp, grind =] theorem compMeasure_zero_right (x : n → ℝ) : compMeasure x 0 = 0 := by
  simp [compMeasure_def]

/-- `compMeasure` is symmetric in `x` and `s`. -/
theorem compMeasure_comm (x s : n → ℝ) : compMeasure x s = compMeasure s x := by
  simp only [compMeasure_def, dotProduct_comm]

/-- `compMeasure x s` is nonnegative whenever `x` and `s` are coordinatewise nonnegative. -/
theorem compMeasure_nonneg {x s : n → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : ∀ j, 0 ≤ s j) :
    0 ≤ compMeasure x s := by
  by_cases hcard : Fintype.card n = 0
  · simp [compMeasure_def, hcard]
  · simp only [compMeasure_def, hcard, ↓reduceIte]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (hs j)) (Nat.cast_nonneg _)

/-- On nonempty index types, `compMeasure x s` is strictly positive whenever `x` and `s` are
coordinatewise strictly positive. -/
theorem compMeasure_pos [Nonempty n] {x s : n → ℝ} (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) :
    0 < compMeasure x s := by
  rw [compMeasure_eq_div]
  have hsum : 0 < x ⬝ᵥ s :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hx j) (hs j)) Finset.univ_nonempty
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos hsum hcard

/-- Primal residual `b - A *ᵥ x`. -/
def primalResidual (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : m → ℝ :=
  b - A *ᵥ x

/-- Definitional unfolding of `primalResidual`. -/
theorem primalResidual_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    primalResidual A b x = b - A *ᵥ x := rfl

@[simp, grind =] theorem primalResidual_apply (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    primalResidual A b x i = b i - (A *ᵥ x) i := rfl

/-- `primalResidual A b x = 0` if and only if `A *ᵥ x = b`. -/
theorem primalResidual_eq_zero_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    primalResidual A b x = 0 ↔ A *ᵥ x = b := by
  rw [primalResidual_def, sub_eq_zero, eq_comm]

/-- Dual residual `c + Q *ᵥ x - Aᵀ *ᵥ y - s`. -/
def dualResidual [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c : n → ℝ) (x : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) : n → ℝ :=
  c + Q *ᵥ x - Aᵀ *ᵥ y - s

/-- Definitional unfolding of `dualResidual`. -/
theorem dualResidual_def [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c : n → ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    dualResidual Q A c x y s = c + Q *ᵥ x - Aᵀ *ᵥ y - s := rfl

@[simp, grind =] theorem dualResidual_apply [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (c : n → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (j : n) :
    dualResidual Q A c x y s j = c j + (Q *ᵥ x) j - (Aᵀ *ᵥ y) j - s j := rfl

/-- `dualResidual Q A c x y s = 0` if and only if `Aᵀ *ᵥ y + s - Q *ᵥ x = c`. -/
theorem dualResidual_eq_zero_iff [Fintype m] {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {c : n → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    dualResidual Q A c x y s = 0 ↔ Aᵀ *ᵥ y + s - Q *ᵥ x = c := by
  rw [dualResidual_def]
  constructor <;> intro h
  · ext j; have := congrFun h j; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith
  · ext j; have := congrFun h j; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith

end FintypeResiduals

section Scaling

variable [DecidableEq n]

/-- Primal–dual diagonal scaling matrix `Θ = X S⁻¹ = diagonal (fun j ↦ x j / s j)`. -/
noncomputable def ipmScalingDiag (x s : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun j ↦ x j / s j)

/-- Definitional unfolding of `ipmScalingDiag`. -/
theorem ipmScalingDiag_def (x s : n → ℝ) :
    ipmScalingDiag x s = Matrix.diagonal (fun j ↦ x j / s j) := rfl

@[simp, grind =] theorem ipmScalingDiag_apply_same (x s : n → ℝ) (j : n) :
    ipmScalingDiag x s j j = x j / s j := by
  simp [ipmScalingDiag_def]

@[simp, grind =] theorem ipmScalingDiag_apply_ne (x s : n → ℝ) {i j : n} (hij : i ≠ j) :
    ipmScalingDiag x s i j = 0 := by
  simp [ipmScalingDiag_def, hij]

/-- `ipmScalingDiag x s` is symmetric. -/
theorem isSymm_ipmScalingDiag (x s : n → ℝ) : (ipmScalingDiag x s).IsSymm := by
  rw [ipmScalingDiag_def]
  exact Matrix.isSymm_diagonal _

/-- Inverse primal–dual diagonal scaling matrix `Θ⁻¹ = S X⁻¹ = diagonal (fun j ↦ s j / x j)`. -/
noncomputable def ipmScalingInvDiag (x s : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun j ↦ s j / x j)

/-- Definitional unfolding of `ipmScalingInvDiag`. -/
theorem ipmScalingInvDiag_def (x s : n → ℝ) :
    ipmScalingInvDiag x s = Matrix.diagonal (fun j ↦ s j / x j) := rfl

@[simp, grind =] theorem ipmScalingInvDiag_apply_same (x s : n → ℝ) (j : n) :
    ipmScalingInvDiag x s j j = s j / x j := by
  simp [ipmScalingInvDiag_def]

@[simp, grind =] theorem ipmScalingInvDiag_apply_ne (x s : n → ℝ) {i j : n} (hij : i ≠ j) :
    ipmScalingInvDiag x s i j = 0 := by
  simp [ipmScalingInvDiag_def, hij]

/-- `ipmScalingInvDiag x s` is symmetric. -/
theorem isSymm_ipmScalingInvDiag (x s : n → ℝ) : (ipmScalingInvDiag x s).IsSymm := by
  rw [ipmScalingInvDiag_def]
  exact Matrix.isSymm_diagonal _

/-- Product identity `ipmScalingDiag x s * ipmScalingInvDiag x s = 1` when `x` and `s` have no
zero coordinates. -/
theorem ipmScalingDiag_mul_ipmScalingInvDiag [Fintype n] {x s : n → ℝ}
    (hxs : ∀ j, x j ≠ 0 ∧ s j ≠ 0) :
    ipmScalingDiag x s * ipmScalingInvDiag x s = 1 := by
  rw [ipmScalingDiag_def, ipmScalingInvDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with j
  have ⟨hx, hs⟩ := hxs j
  field_simp

/-- Product identity `ipmScalingInvDiag x s * ipmScalingDiag x s = 1` when `x` and `s` have no
zero coordinates. -/
theorem ipmScalingInvDiag_mul_ipmScalingDiag [Fintype n] {x s : n → ℝ}
    (hxs : ∀ j, x j ≠ 0 ∧ s j ≠ 0) :
    ipmScalingInvDiag x s * ipmScalingDiag x s = 1 := by
  rw [ipmScalingInvDiag_def, ipmScalingDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with j
  have ⟨hx, hs⟩ := hxs j
  field_simp

/-- Nonsingular inverse of `ipmScalingInvDiag x s` equals `ipmScalingDiag x s` when `x` and `s`
have no zero coordinates. -/
theorem inv_ipmScalingInvDiag [Fintype n] {x s : n → ℝ} (hxs : ∀ j, x j ≠ 0 ∧ s j ≠ 0) :
    (ipmScalingInvDiag x s)⁻¹ = ipmScalingDiag x s :=
  Matrix.inv_eq_right_inv (ipmScalingInvDiag_mul_ipmScalingDiag hxs)

/-- `ipmScalingDiag x s` is positive definite when `x` and `s` are strictly positive. -/
theorem ipmScalingDiag_posDef {x s : n → ℝ} (hxs : ∀ j, 0 < x j ∧ 0 < s j) :
    (ipmScalingDiag x s).PosDef := by
  rw [ipmScalingDiag_def, Matrix.posDef_diagonal_iff]
  intro j
  exact div_pos (hxs j).1 (hxs j).2

/-- `ipmScalingInvDiag x s` is positive definite when `x` and `s` are strictly positive. -/
theorem ipmScalingInvDiag_posDef {x s : n → ℝ} (hxs : ∀ j, 0 < x j ∧ 0 < s j) :
    (ipmScalingInvDiag x s).PosDef := by
  rw [ipmScalingInvDiag_def, Matrix.posDef_diagonal_iff]
  intro j
  exact div_pos (hxs j).2 (hxs j).1

end Scaling

end Residuals

section NewtonSystems

variable {m n : Type*}

/-- Unreduced primal–dual Newton system for a standard-form QP step `(dx, dy, ds)`. -/
def IsUnreducedNewtonStep [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) : Prop :=
  A *ᵥ dx = rP ∧ (-Q) *ᵥ dx + Aᵀ *ᵥ dy + ds = rD ∧ (fun j ↦ s j * dx j + x j * ds j) = rMu

/-- Definitional unfolding of `IsUnreducedNewtonStep`. -/
theorem isUnreducedNewtonStep_def [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) :
    IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds =
      (A *ᵥ dx = rP ∧ (-Q) *ᵥ dx + Aᵀ *ᵥ dy + ds = rD ∧
        (fun j ↦ s j * dx j + x j * ds j) = rMu) := rfl

@[simp, grind =] theorem isUnreducedNewtonStep_iff [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu dx : n → ℝ}
    {dy : m → ℝ} {ds : n → ℝ} :
    IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds ↔
      A *ᵥ dx = rP ∧ (-Q) *ᵥ dx + Aᵀ *ᵥ dy + ds = rD ∧
        (fun j ↦ s j * dx j + x j * ds j) = rMu := Iff.rfl

/-- Primal block equation of an unreduced Newton step. -/
theorem IsUnreducedNewtonStep.primal_eq [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds) : A *ᵥ dx = rP := h.1

/-- Dual block equation of an unreduced Newton step. -/
theorem IsUnreducedNewtonStep.dual_eq [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds) :
    (-Q) *ᵥ dx + Aᵀ *ᵥ dy + ds = rD := h.2.1

/-- Complementarity block equation of an unreduced Newton step. -/
theorem IsUnreducedNewtonStep.comp_eq [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds) :
    (fun j ↦ s j * dx j + x j * ds j) = rMu := h.2.2

section MatrixSystems

variable [DecidableEq n]

/-- Augmented (indefinite KKT) matrix `fromBlocks (-Q - ipmScalingInvDiag x s) Aᵀ A 0`. -/
noncomputable def augmentedMatrix (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (x s : n → ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (-Q - ipmScalingInvDiag x s) Aᵀ A 0

/-- Definitional unfolding of `augmentedMatrix`. -/
theorem augmentedMatrix_def (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (x s : n → ℝ) :
    augmentedMatrix Q A x s = Matrix.fromBlocks (-Q - ipmScalingInvDiag x s) Aᵀ A 0 := rfl

/-- `augmentedMatrix Q A x s` is symmetric whenever `Q` is symmetric. -/
theorem isSymm_augmentedMatrix {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (A : Matrix m n ℝ)
    (x s : n → ℝ) : (augmentedMatrix Q A x s).IsSymm := by
  rw [augmentedMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_sub,
    Matrix.transpose_neg, hQ.eq, (isSymm_ipmScalingInvDiag x s).eq, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- Action of `augmentedMatrix Q A x s` on a partitioned vector `Sum.elim dx dy`. -/
theorem augmentedMatrix_mulVec_sumElim [Fintype m] [Fintype n] (Q : Matrix n n ℝ)
    (A : Matrix m n ℝ) (x s : n → ℝ) (dx : n → ℝ) (dy : m → ℝ) :
    augmentedMatrix Q A x s *ᵥ Sum.elim dx dy =
      Sum.elim ((-Q - ipmScalingInvDiag x s) *ᵥ dx + Aᵀ *ᵥ dy) (A *ᵥ dx) := by
  rw [augmentedMatrix_def, Matrix.fromBlocks_mulVec]
  have h1 : Sum.elim dx dy ∘ Sum.inl = dx := by ext i; rfl
  have h2 : Sum.elim dx dy ∘ Sum.inr = dy := by ext j; rfl
  rw [h1, h2, Matrix.zero_mulVec, add_zero]

/-- Augmented Newton system for `(dx, dy)`. -/
def IsAugmentedNewtonStep [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu dx : n → ℝ) (dy : m → ℝ) : Prop :=
  augmentedMatrix Q A x s *ᵥ Sum.elim dx dy = Sum.elim (rD - fun j ↦ rMu j / x j) rP

/-- Definitional unfolding of `IsAugmentedNewtonStep`. -/
theorem isAugmentedNewtonStep_def [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu dx : n → ℝ) (dy : m → ℝ) :
    IsAugmentedNewtonStep Q A x s rP rD rMu dx dy =
      (augmentedMatrix Q A x s *ᵥ Sum.elim dx dy = Sum.elim (rD - fun j ↦ rMu j / x j) rP) := rfl

private theorem sum_elim_eq_iff {α₁ α₂ β : Type*} {f₁ g₁ : α₁ → β} {f₂ g₂ : α₂ → β} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

@[simp, grind =] theorem isAugmentedNewtonStep_iff [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu dx : n → ℝ}
    {dy : m → ℝ} :
    IsAugmentedNewtonStep Q A x s rP rD rMu dx dy ↔
      (-Q - ipmScalingInvDiag x s) *ᵥ dx + Aᵀ *ᵥ dy = rD - (fun j ↦ rMu j / x j) ∧
        A *ᵥ dx = rP := by
  rw [isAugmentedNewtonStep_def, augmentedMatrix_mulVec_sumElim, sum_elim_eq_iff]

/-- Normal-equations matrix `A * (Q + ipmScalingInvDiag x s)⁻¹ * Aᵀ`. -/
noncomputable def normalMatrix [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) : Matrix m m ℝ :=
  A * (Q + ipmScalingInvDiag x s)⁻¹ * Aᵀ

/-- Definitional unfolding of `normalMatrix`. -/
theorem normalMatrix_def [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (x s : n → ℝ) :
    normalMatrix Q A x s = A * (Q + ipmScalingInvDiag x s)⁻¹ * Aᵀ := rfl

/-- `normalMatrix Q A x s` is symmetric whenever `Q` is symmetric. -/
theorem isSymm_normalMatrix [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (A : Matrix m n ℝ)
    (x s : n → ℝ) : (normalMatrix Q A x s).IsSymm := by
  have hM : (Q + ipmScalingInvDiag x s).IsSymm := hQ.add (isSymm_ipmScalingInvDiag x s)
  rw [normalMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq, Matrix.mul_assoc]

/-- Normal-equations Newton system for `dy`. -/
def IsNormalNewtonStep [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu : n → ℝ) (dy : m → ℝ) : Prop :=
  normalMatrix Q A x s *ᵥ dy =
    rP + A *ᵥ ((Q + ipmScalingInvDiag x s)⁻¹ *ᵥ (rD - fun j ↦ rMu j / x j))

/-- Definitional unfolding of `IsNormalNewtonStep`. -/
theorem isNormalNewtonStep_def [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (x s : n → ℝ) (rP : m → ℝ) (rD rMu : n → ℝ) (dy : m → ℝ) :
    IsNormalNewtonStep Q A x s rP rD rMu dy =
      (normalMatrix Q A x s *ᵥ dy =
        rP + A *ᵥ ((Q + ipmScalingInvDiag x s)⁻¹ *ᵥ (rD - fun j ↦ rMu j / x j))) := rfl

@[simp, grind =] theorem isNormalNewtonStep_iff [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ} {rP : m → ℝ} {rD rMu : n → ℝ}
    {dy : m → ℝ} :
    IsNormalNewtonStep Q A x s rP rD rMu dy ↔
      normalMatrix Q A x s *ᵥ dy =
        rP + A *ᵥ ((Q + ipmScalingInvDiag x s)⁻¹ *ᵥ (rD - fun j ↦ rMu j / x j)) := Iff.rfl

/-- `Q + ipmScalingInvDiag x s` is positive definite whenever `Q` is positive semidefinite and
`x`, `s` are strictly positive. -/
theorem posDef_add_ipmScalingInvDiag {Q : Matrix n n ℝ} {x s : n → ℝ}
    (hQ : Q.PosSemidef) (hxs : ∀ j, 0 < x j ∧ 0 < s j) :
    (Q + ipmScalingInvDiag x s).PosDef :=
  (ipmScalingInvDiag_posDef hxs).posSemidef_add hQ

/-- `normalMatrix Q A x s` is positive definite whenever `Q` is positive semidefinite, `A` has
full row rank, and `x`, `s` are strictly positive. -/
theorem posDef_normalMatrix [Finite m] [Fintype n] {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {x s : n → ℝ} (hQ : Q.PosSemidef) (hA : A.HasFullRowRank) (hxs : ∀ j, 0 < x j ∧ 0 < s j) :
    (normalMatrix Q A x s).PosDef := by
  rw [normalMatrix_def]
  exact hA.posDef_mul_inv_mul_transpose (posDef_add_ipmScalingInvDiag hQ hxs)

/-- Equivalence between the unreduced Newton system and the augmented Newton system together with
the explicit slack step recovery `ds j = rMu j / x j - (s j / x j) * dx j`. -/
theorem isUnreducedNewtonStep_iff_isAugmentedNewtonStep [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ} (hx : ∀ j, x j ≠ 0) {rP : m → ℝ}
    {rD rMu dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsUnreducedNewtonStep Q A x s rP rD rMu dx dy ds ↔
      IsAugmentedNewtonStep Q A x s rP rD rMu dx dy ∧
        ds = fun j ↦ rMu j / x j - (s j / x j) * dx j := by
  rw [isUnreducedNewtonStep_iff, isAugmentedNewtonStep_iff]
  have hcomp : ((fun j ↦ s j * dx j + x j * ds j) = rMu) ↔
      ds = fun j ↦ rMu j / x j - (s j / x j) * dx j := by
    simp only [funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hxj : x j ≠ 0 := hx j
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith
  have hdiag : ∀ j, ((ipmScalingInvDiag x s) *ᵥ dx) j = (s j / x j) * dx j := by
    intro j
    rw [ipmScalingInvDiag_def, Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨hp, hd, hc⟩
    have hds := hcomp.mp hc
    refine ⟨⟨?_, hp⟩, hds⟩
    ext j
    have hdj := congrFun hd j
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply] at hdj ⊢
    rw [hdiag j]
    rw [hds] at hdj
    linarith
  · rintro ⟨⟨ha, hp⟩, hds⟩
    refine ⟨hp, ?_, hcomp.mpr hds⟩
    ext j
    have haj := congrFun ha j
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply] at haj ⊢
    rw [hdiag j] at haj
    rw [hds]
    linarith

private theorem isUnit_mulVec_eq_iff [Fintype n] {M : Matrix n n ℝ} (hM : IsUnit M)
    {u v : n → ℝ} : M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Equivalence between the augmented Newton system and the normal-equations Newton system together
with the explicit primal step recovery when `Q + ipmScalingInvDiag x s` is invertible. -/
theorem isAugmentedNewtonStep_iff_isNormalNewtonStep [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    (hM : IsUnit (Q + ipmScalingInvDiag x s)) {rP : m → ℝ} {rD rMu dx : n → ℝ} {dy : m → ℝ} :
    IsAugmentedNewtonStep Q A x s rP rD rMu dx dy ↔
      IsNormalNewtonStep Q A x s rP rD rMu dy ∧
        dx = (Q + ipmScalingInvDiag x s)⁻¹ *ᵥ (Aᵀ *ᵥ dy - (rD - fun j ↦ rMu j / x j)) := by
  set M := Q + ipmScalingInvDiag x s
  set rtilde := rD - fun j ↦ rMu j / x j
  rw [isAugmentedNewtonStep_iff, isNormalNewtonStep_iff]
  have hrow1 : (-Q - ipmScalingInvDiag x s) *ᵥ dx + Aᵀ *ᵥ dy = rtilde ↔
      dx = M⁻¹ *ᵥ (Aᵀ *ᵥ dy - rtilde) := by
    have hneg : -Q - ipmScalingInvDiag x s = -M := by
      simp only [M, sub_eq_add_neg, neg_add]
    rw [hneg, Matrix.neg_mulVec]
    have h1 : -(M *ᵥ dx) + Aᵀ *ᵥ dy = rtilde ↔ M *ᵥ dx = Aᵀ *ᵥ dy - rtilde := by
      constructor <;> intro h
      · ext j; have := congrFun h j; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at *
        linarith
      · ext j; have := congrFun h j; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at *
        linarith
    exact h1.trans (isUnit_mulVec_eq_iff hM)
  have hcalc : A *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ dy - rtilde)) =
      normalMatrix Q A x s *ᵥ dy - A *ᵥ (M⁻¹ *ᵥ rtilde) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, normalMatrix_def]
    rfl
  constructor
  · rintro ⟨h1, hp⟩
    have hdx := hrow1.mp h1
    refine ⟨?_, hdx⟩
    rw [← hp, hdx, hcalc, sub_add_cancel]
  · rintro ⟨hn, hdx⟩
    refine ⟨hrow1.mpr hdx, ?_⟩
    rw [hdx, hcalc, hn, add_sub_cancel_right]

/-- Linear programming specialization (`Q = 0`): explicit primal step formula in terms of
`ipmScalingDiag x s`. -/
theorem lp_deltaX_eq [Fintype m] [Fintype n] {A : Matrix m n ℝ} {x s : n → ℝ}
    (hxs : ∀ j, x j ≠ 0 ∧ s j ≠ 0) {rP : m → ℝ} {rD rMu dx : n → ℝ} {dy : m → ℝ}
    (hstep : IsAugmentedNewtonStep 0 A x s rP rD rMu dx dy) :
    dx = (fun j ↦ rMu j / s j - (x j / s j) * rD j) + ipmScalingDiag x s *ᵥ (Aᵀ *ᵥ dy) := by
  have hunit : IsUnit ((0 : Matrix n n ℝ) + ipmScalingInvDiag x s) := by
    rw [zero_add, ipmScalingInvDiag_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro j
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (hxs j).2 (hxs j).1)
  have hdx := ((isAugmentedNewtonStep_iff_isNormalNewtonStep hunit).mp hstep).2
  rw [zero_add, inv_ipmScalingInvDiag hxs, Matrix.mulVec_sub, sub_eq_add_neg, add_comm,
    ← Matrix.mulVec_neg] at hdx
  rw [hdx]
  congr 1
  ext j
  rw [ipmScalingDiag_def, Matrix.mulVec_diagonal]
  have ⟨hx, hs⟩ := hxs j
  simp only [Pi.neg_apply, Pi.sub_apply]
  field_simp
  ring

/-- The augmented KKT matrix `augmentedMatrix Q A x s` is invertible whenever `Q` is positive
semidefinite, `A` has full row rank, and `x`, `s` are strictly positive. -/
theorem isUnit_augmentedMatrix [Fintype m] [Fintype n] [DecidableEq m]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    (hQ : Q.PosSemidef) (hA : A.HasFullRowRank) (hxs : ∀ j, 0 < x j ∧ 0 < s j) :
    IsUnit (augmentedMatrix Q A x s) := by
  have hM : IsUnit (Q + ipmScalingInvDiag x s) := (posDef_add_ipmScalingInvDiag hQ hxs).isUnit
  have hnegM : IsUnit (-(Q + ipmScalingInvDiag x s)) := hM.neg
  let _ := hnegM.invertible
  have hneg : -Q - ipmScalingInvDiag x s = -(Q + ipmScalingInvDiag x s) := by
    simp only [sub_eq_add_neg, neg_add]
  rw [augmentedMatrix_def, hneg, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hinv_neg : (-(Q + ipmScalingInvDiag x s))⁻¹ = -(Q + ipmScalingInvDiag x s)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)]
  have hschur : (0 : Matrix m m ℝ) - A * ⅟(-(Q + ipmScalingInvDiag x s)) * Aᵀ =
      normalMatrix Q A x s := by
    rw [Matrix.invOf_eq_nonsing_inv, hinv_neg, Matrix.mul_neg, Matrix.neg_mul,
      zero_sub, neg_neg, normalMatrix_def]
  rw [hschur]
  exact (posDef_normalMatrix hQ hA hxs).isUnit

end MatrixSystems

/-- Existence and uniqueness of the unreduced primal–dual Newton step when `Q` is positive
semidefinite, `A` has full row rank, and `x`, `s` are strictly positive. -/
theorem existsUnique_isUnreducedNewtonStep [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x s : n → ℝ}
    (hQ : Q.PosSemidef) (hA : A.HasFullRowRank) (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (rP : m → ℝ) (rD rMu : n → ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsUnreducedNewtonStep Q A x s rP rD rMu sol.1 sol.2.1 sol.2.2 := by
  classical
  have hxne : ∀ j, x j ≠ 0 := fun j ↦ (hxs j).1.ne'
  have hK : IsUnit (augmentedMatrix Q A x s) := isUnit_augmentedMatrix hQ hA hxs
  have hKdet : IsUnit (augmentedMatrix Q A x s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hK
  set rhs : n ⊕ m → ℝ := Sum.elim (rD - fun j ↦ rMu j / x j) rP
  set z : n ⊕ m → ℝ := (augmentedMatrix Q A x s)⁻¹ *ᵥ rhs
  set dx : n → ℝ := z ∘ Sum.inl
  set dy : m → ℝ := z ∘ Sum.inr
  set ds : n → ℝ := fun j ↦ rMu j / x j - (s j / x j) * dx j
  have hz_elim : Sum.elim dx dy = z := by ext (i | j) <;> rfl
  have haug : IsAugmentedNewtonStep Q A x s rP rD rMu dx dy := by
    rw [isAugmentedNewtonStep_def, hz_elim, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hKdet, Matrix.one_mulVec]
  refine ⟨(dx, dy, ds), (isUnreducedNewtonStep_iff_isAugmentedNewtonStep hxne).mpr ⟨haug, rfl⟩,
    ?_⟩
  rintro ⟨dx', dy', ds'⟩ h'
  obtain ⟨haug', hds'⟩ := (isUnreducedNewtonStep_iff_isAugmentedNewtonStep hxne).mp h'
  dsimp only at haug' hds'
  rw [isAugmentedNewtonStep_def] at haug'
  have hz' : Sum.elim dx' dy' = z := by
    calc
      Sum.elim dx' dy' = (augmentedMatrix Q A x s)⁻¹ *ᵥ (augmentedMatrix Q A x s *ᵥ
          Sum.elim dx' dy') := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mulVec]
      _ = z := by rw [haug']
  have hdx' : dx' = dx := by
    ext j
    exact (congrFun hz' (Sum.inl j))
  have hdy' : dy' = dy := by
    ext i
    exact (congrFun hz' (Sum.inr i))
  have hds'' : ds' = ds := by rw [hds', hdx']
  simp only [Prod.mk.injEq]
  exact ⟨hdx', hdy', hds''⟩

end NewtonSystems

/-! ### 3. Symmetric Central-Path Neighbourhood and Step to the Boundary -/

section NeighbourhoodAndStep

variable {ι m n : Type*}

/-- Euclidean norm `Real.sqrt (v ⬝ᵥ v)` of a vector `v : ι → ℝ`. -/
noncomputable def vecNorm [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Definitional unfolding of `vecNorm`. -/
theorem vecNorm_def [Fintype ι] (v : ι → ℝ) :
    vecNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

@[simp, grind =] theorem vecNorm_zero [Fintype ι] : vecNorm (0 : ι → ℝ) = 0 := by
  simp [vecNorm_def]

/-- `vecNorm v` is always nonnegative. -/
theorem vecNorm_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- Square of `vecNorm v` equals `v ⬝ᵥ v`. -/
theorem vecNorm_sq [Fintype ι] (v : ι → ℝ) : vecNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Positive homogeneity of `vecNorm`. -/
theorem vecNorm_smul [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm_def, vecNorm_def]
  have hdot : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem vecNorm_neg [Fintype ι] (v : ι → ℝ) : vecNorm (-v) = vecNorm v := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using vecNorm_smul (-1 : ℝ) v

/-- Triangle inequality for `vecNorm`. -/
theorem vecNorm_add_le [Fintype ι] (u v : ι → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hcs : u ⬝ᵥ v ≤ vecNorm u * vecNorm v := by
    simpa only [dotProduct, vecNorm_def, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u,
      ← vecNorm_sq u, ← vecNorm_sq v]
    nlinarith
  exact le_of_sq_le_sq hsq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

/-- `vecNorm v = 0` if and only if `v = 0`. -/
@[simp, grind =] theorem vecNorm_eq_zero_iff [Fintype ι] {v : ι → ℝ} :
    vecNorm v = 0 ↔ v = 0 := by
  have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [vecNorm_def, Real.sqrt_eq_zero hnonneg, dotProduct_self_eq_zero]

/-- `0 < vecNorm v` if and only if `v ≠ 0`. -/
theorem vecNorm_pos_iff [Fintype ι] {v : ι → ℝ} : 0 < vecNorm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ vecNorm_eq_zero_iff.not.mp h.2.symm,
    fun h ↦ ⟨vecNorm_nonneg v, Ne.symm (vecNorm_eq_zero_iff.not.mpr h)⟩⟩

/-- Symmetric central-path neighbourhood $\mathcal{N}_\infty(\gamma, \beta)$ for standard-form
convex QP interior-point iterates `(x, y, s)`. -/
def InCentralPathNbhd [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (γ β rP0Norm rD0Norm mu0 : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : Prop :=
  (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
    (∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ) ∧
    vecNorm (primalResidual A b x) ≤ rP0Norm * β * (compMeasure x s / mu0) ∧
    vecNorm (dualResidual Q A c x y s) ≤ rD0Norm * β * (compMeasure x s / mu0)

/-- Definitional unfolding of `InCentralPathNbhd`. -/
theorem inCentralPathNbhd_def [Fintype m] [Fintype n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (γ β rP0Norm rD0Norm mu0 : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s =
      ((∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
        (∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ) ∧
        vecNorm (primalResidual A b x) ≤ rP0Norm * β * (compMeasure x s / mu0) ∧
        vecNorm (dualResidual Q A c x y s) ≤ rD0Norm * β * (compMeasure x s / mu0)) := rfl

@[simp, grind =] theorem inCentralPathNbhd_iff [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s ↔
      (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
        (∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ) ∧
        vecNorm (primalResidual A b x) ≤ rP0Norm * β * (compMeasure x s / mu0) ∧
        vecNorm (dualResidual Q A c x y s) ≤ rD0Norm * β * (compMeasure x s / mu0) := Iff.rfl

/-- Primal coordinates are strictly positive in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.x_pos [Fintype m] [Fintype n] {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) (j : n) : 0 < x j := h.1 j

/-- Dual slack coordinates are strictly positive in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.s_pos [Fintype m] [Fintype n] {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) (j : n) : 0 < s j := h.2.1 j

/-- Lower complementarity bound in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.comp_lower [Fintype m] [Fintype n] {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) (j : n) :
    γ * compMeasure x s ≤ x j * s j := (h.2.2.1 j).1

/-- Upper complementarity bound in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.comp_upper [Fintype m] [Fintype n] {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) (j : n) :
    x j * s j ≤ compMeasure x s / γ := (h.2.2.1 j).2

/-- Primal residual norm bound in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.primalResidual_le [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) :
    vecNorm (primalResidual A b x) ≤ rP0Norm * β * (compMeasure x s / mu0) := h.2.2.2.1

/-- Dual residual norm bound in `InCentralPathNbhd`. -/
theorem InCentralPathNbhd.dualResidual_le [Fintype m] [Fintype n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ β rP0Norm rD0Norm mu0 : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s) :
    vecNorm (dualResidual Q A c x y s) ≤ rD0Norm * β * (compMeasure x s / mu0) := h.2.2.2.2

/-- Maximum stepsize to the boundary of the nonnegative orthant from `x` along direction `dx`,
defaulting to `1` when `dx ≥ 0` everywhere. -/
noncomputable def stepToBoundary [Fintype n] (x dx : n → ℝ) : ℝ :=
  if h : ∃ j, dx j < 0 then
    (Finset.univ.filter (fun j ↦ dx j < 0)).inf'
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      (fun j ↦ -x j / dx j)
  else 1

/-- Definitional unfolding of `stepToBoundary`. -/
theorem stepToBoundary_def [Fintype n] (x dx : n → ℝ) :
    stepToBoundary x dx =
      if h : ∃ j, dx j < 0 then
        (Finset.univ.filter (fun j ↦ dx j < 0)).inf'
          (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          (fun j ↦ -x j / dx j)
      else 1 := rfl

/-- When all coordinates of `dx` are nonnegative, `stepToBoundary x dx = 1`. -/
theorem stepToBoundary_of_nonneg [Fintype n] {x dx : n → ℝ} (hdx : ∀ j, 0 ≤ dx j) :
    stepToBoundary x dx = 1 := by
  have hno : ¬ ∃ j, dx j < 0 := fun ⟨j, hj⟩ ↦ not_lt_of_ge (hdx j) hj
  simp [stepToBoundary_def, hno]

private theorem stepToBoundary_pos_aux {a b : ℝ} (ha : 0 < a) (hb : b < 0) : 0 < -a / b :=
  div_pos_of_neg_of_neg (neg_lt_zero.mpr ha) hb

/-- If `x` is coordinatewise strictly positive, then `stepToBoundary x dx` is strictly
positive. -/
theorem stepToBoundary_pos [Fintype n] {x dx : n → ℝ} (hx : ∀ j, 0 < x j) :
    0 < stepToBoundary x dx := by
  by_cases h : ∃ j, dx j < 0
  · simp only [stepToBoundary_def, h, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    intro j hj
    exact stepToBoundary_pos_aux (hx j) hj
  · simp [stepToBoundary_def, h]

/-- Every negative direction coordinate `dx j < 0` upper-bounds `stepToBoundary x dx` by
`-x j / dx j`. -/
theorem stepToBoundary_le_neg_div [Fintype n] {x dx : n → ℝ} {j : n} (hj : dx j < 0) :
    stepToBoundary x dx ≤ -x j / dx j := by
  have h : ∃ k, dx k < 0 := ⟨j, hj⟩
  simp only [stepToBoundary_def, h, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Any nonnegative stepsize `α < stepToBoundary x dx` preserves strict coordinatewise positivity
`0 < x j + α * dx j`. -/
theorem add_smul_pos_of_lt_stepToBoundary [Fintype n] {x dx : n → ℝ} (hx : ∀ j, 0 < x j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < stepToBoundary x dx) (j : n) :
    0 < x j + α * dx j := by
  by_cases hj : dx j < 0
  · have hbound : α < -x j / dx j := lt_of_lt_of_le hα (stepToBoundary_le_neg_div hj)
    have hmul : α * (-dx j) < (-x j / dx j) * (-dx j) :=
      mul_lt_mul_of_pos_right hbound (neg_pos.mpr hj)
    have hsimp : (-x j / dx j) * (-dx j) = x j := by
      have hne : dx j ≠ 0 := hj.ne
      field_simp
    linarith
  · have hj0 : 0 ≤ dx j := le_of_not_gt hj
    linarith [hx j, mul_nonneg hα0 hj0]

/-- Any fraction `c * stepToBoundary x dx` with `0 ≤ c < 1` preserves strict coordinatewise
positivity `0 < x j + (c * stepToBoundary x dx) * dx j`. -/
theorem add_smul_pos_fraction [Fintype n] {x dx : n → ℝ} (hx : ∀ j, 0 < x j)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (j : n) :
    0 < x j + (c * stepToBoundary x dx) * dx j := by
  have hstep : 0 < stepToBoundary x dx := stepToBoundary_pos hx
  have hα0 : 0 ≤ c * stepToBoundary x dx := mul_nonneg hc0 hstep.le
  have hα1 : c * stepToBoundary x dx < stepToBoundary x dx := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc1 hstep
  exact add_smul_pos_of_lt_stepToBoundary hx hα0 hα1 j

end NeighbourhoodAndStep

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: existence of a primal feasible point for a standard-form QP. -/
theorem exists_isQPStdPrimalFeasible_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : Fin 2 → ℝ), IsQPStdPrimalFeasible A b x := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  rw [isQPStdPrimalFeasible_iff, Matrix.one_mulVec]
  exact ⟨rfl, fun _ ↦ zero_le_one⟩

/-- Non-tautology witness on `Fin 2`: existence of a primal infeasible point for a standard-form
QP. -/
theorem exists_not_isQPStdPrimalFeasible_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : Fin 2 → ℝ), ¬ IsQPStdPrimalFeasible A b x := by
  refine ⟨1, fun _ ↦ 1, 0, fun h ↦ ?_⟩
  have heq := congrFun h.mulVec_eq 0
  simp only [Matrix.one_mulVec, Pi.zero_apply, zero_ne_one] at heq

/-- Non-vacuity witness on `Fin 2`: existence of a dual feasible triple for a standard-form QP. -/
theorem exists_isQPStdDualFeasible_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c x' y s : Fin 2 → ℝ),
      IsQPStdDualFeasible Q A c x' y s := by
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  simp only [isQPStdDualFeasible_iff, Matrix.transpose_one, Matrix.one_mulVec]
  refine ⟨?_, fun _ ↦ zero_le_one⟩
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_right]

/-- Non-tautology witness on `Fin 2`: existence of a dual infeasible triple for a standard-form
QP. -/
theorem exists_not_isQPStdDualFeasible_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c x' y s : Fin 2 → ℝ),
      ¬ IsQPStdDualFeasible Q A c x' y s := by
  refine ⟨1, 1, 0, 0, 0, fun _ ↦ (-1 : ℝ), fun h ↦ ?_⟩
  have h0 := h.nonneg 0
  norm_num at h0

/-- Non-vacuity witness on `Fin 2`: existence of an iterate in `InCentralPathNbhd`. -/
theorem exists_inCentralPathNbhd_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (γ β rP0Norm rD0Norm mu0 : ℝ)
      (x y s : Fin 2 → ℝ), InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s := by
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1, 1, 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  have hcomp : compMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
    rw [compMeasure_eq_div]
    simp [dotProduct]
  have hrP : primalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    rw [primalResidual_eq_zero_iff, Matrix.one_mulVec]
  have hrD : dualResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    rw [dualResidual_eq_zero_iff, Matrix.transpose_one, Matrix.one_mulVec]
    ext j; simp
  rw [inCentralPathNbhd_iff, hcomp, hrP, hrD, vecNorm_zero]
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ ?_, ?_, ?_⟩ <;> norm_num

/-- Non-tautology witness on `Fin 2`: existence of an iterate outside `InCentralPathNbhd`. -/
theorem exists_not_inCentralPathNbhd_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (γ β rP0Norm rD0Norm mu0 : ℝ)
      (x y s : Fin 2 → ℝ), ¬ InCentralPathNbhd Q A b c γ β rP0Norm rD0Norm mu0 x y s := by
  refine ⟨1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, fun _ ↦ 1, fun h ↦ ?_⟩
  exact lt_irrefl (0 : ℝ) (h.x_pos 0)

/-- Non-vacuity witness on `Fin 2`: existence of `(Q, A, x, s)` with `normalMatrix Q A x s`
positive definite. -/
theorem exists_posDef_normalMatrix_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (x s : Fin 2 → ℝ),
      Q.PosSemidef ∧ A.HasFullRowRank ∧ (∀ j, 0 < x j ∧ 0 < s j) ∧
        (normalMatrix Q A x s).PosDef := by
  have hrank : (1 : Matrix (Fin 2) (Fin 2) ℝ).HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, Matrix.one_mulVec y⟩
  exact ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, Matrix.PosSemidef.one, hrank,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩,
    posDef_normalMatrix Matrix.PosSemidef.one hrank (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)⟩

/-- Sharpness witness on `Fin 2`: dropping `Q.PosSemidef` can make `Q + ipmScalingInvDiag x s`
fail to be positive definite. -/
theorem exists_not_posDef_add_ipmScalingInvDiag_fin_two :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (x s : Fin 2 → ℝ),
      ¬ Q.PosSemidef ∧ (∀ j, 0 < x j ∧ 0 < s j) ∧ ¬ (Q + ipmScalingInvDiag x s).PosDef := by
  refine ⟨(-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1, fun _ ↦ 1, ?_,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, ?_⟩
  · intro hQ
    have hdiag := hQ.diag_nonneg (i := 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    norm_num at hdiag
  · intro hP
    have hdiag := hP.diag_pos (i := 0)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ipmScalingInvDiag_apply_same, div_one] at hdiag
    norm_num at hdiag

/-- Sharpness witness on `Fin 2`: dropping `A.HasFullRowRank` can make `normalMatrix Q A x s`
fail to be positive definite. -/
theorem exists_not_posDef_normalMatrix_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (x s : Fin 2 → ℝ),
      Q.PosSemidef ∧ ¬ A.HasFullRowRank ∧ (∀ j, 0 < x j ∧ 0 < s j) ∧
        ¬ (normalMatrix Q A x s).PosDef := by
  refine ⟨1, 0, fun _ ↦ 1, fun _ ↦ 1, Matrix.PosSemidef.one, ?_,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, ?_⟩
  · intro hA
    obtain ⟨u, hu⟩ := hA.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h0 := congrFun hu 0
    simp at h0
  · intro hP
    have hdiag := hP.diag_pos (i := 0)
    simp [normalMatrix_def] at hdiag

end Witnesses

end Optimization.InteriorPoint
