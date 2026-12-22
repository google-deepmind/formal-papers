module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Matrix Exponential Propagators, Polynomial Cauchy Evolution, and Canonical Stencils

This module develops the exponential propagator theory built on Fornberg finite-difference
differentiation matrices (`PaperLib.NumericalAnalysis.FiniteDifference.Stencil`), establishing
the advective matrix-exponential / Lagrange-weight isomorphism, polynomial exactness and exact
operator-splitting factorization for arbitrary constant-coefficient linear differential operators,
and closed-form nilpotent propagators on canonical uniform three-node and five-node stencils.

## Main declarations

* `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_eq_sum`: finite Taylor-polynomial expansion
  of `NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` on an injective stencil over an `RCLike` field.
* `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_mulVec_eval`: exact polynomial shift property
  of the advective matrix exponential on polynomials of degree `< Fintype.card ι`.
* `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_apply`: entrywise isomorphism identifying the
  `(i, j)` entry of `NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` with the shifted Lagrange basis
  weight `(Lagrange.basis Finset.univ x j).eval (x i + Δ)`.
* `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_mulVec`: semi-Lagrangian evaluation of the
  advective propagator on arbitrary nodal data via `lagrangeInterpLinearMap`.
* `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_row_sum` and
  `NumericalAnalysis.exp_smul_fornbergDiffMatrix_one_apply_shift`: partition-of-unity and
  Kronecker-delta node-shift laws for the advective propagator.
* `NumericalAnalysis.pureConstCoeffDiffOp`, `NumericalAnalysis.constCoeffDiffOp`,
  `NumericalAnalysis.constCoeffDiffLinearMap`, and `NumericalAnalysis.discreteConstCoeffMatrix`:
  constant-coefficient differential operators on polynomials and their discrete Fornberg matrices,
  together with polynomial intertwining (`discreteConstCoeffMatrix_mulVec_eval`,
  `discreteConstCoeffMatrix_mulVec_polyEval`), pairwise commutativity
  (`discreteConstCoeffMatrix_commute`), and nilpotency without zeroth-order reaction
  (`isNilpotent_discreteConstCoeffMatrix_of_zero`).
* `NumericalAnalysis.monomialDerivMatrix`, `NumericalAnalysis.constCoeffPolyMatrix`,
  `NumericalAnalysis.polyOfCoeffVec`, `NumericalAnalysis.coeffVecOfPoly`, and
  `NumericalAnalysis.polyCauchyEvolution`: stencil-independent canonical polynomial Cauchy flow
  satisfying the semigroup law (`polyCauchyEvolution_zero`, `polyCauchyEvolution_add`), pointwise
  PDE evolution (`hasDerivAt_polyCauchyEvolution_eval`), and uniqueness among bounded-degree
  polynomial trajectories (`eq_polyCauchyEvolution_of_hasDerivAt`).
* `NumericalAnalysis.exp_discreteConstCoeffMatrix_mulVec_eval`,
  `NumericalAnalysis.exp_discreteConstCoeffMatrix_mulVec_polyCauchyEvolution`, and
  `NumericalAnalysis.exp_discreteConstCoeffMatrix_add`: general polynomial exactness at arbitrary
  initial time and exact splitting factorization for sums of constant-coefficient operators.
* `NumericalAnalysis.uniform3Nodes`, `NumericalAnalysis.uniform3Diff1Matrix`,
  `NumericalAnalysis.uniform3Diff2Matrix`, `NumericalAnalysis.fornbergDiffMatrix_uniform3_one`,
  `NumericalAnalysis.fornbergDiffMatrix_uniform3_two`,
  `NumericalAnalysis.exp_advection_uniform3_row1`, `NumericalAnalysis.exp_advection_uniform3_row2`,
  `NumericalAnalysis.exp_advection_uniform3_row0`, and
  `NumericalAnalysis.exp_diffusion_uniform3`: closed-form 3-node Fornberg matrices recovering the
  Lax–Wendroff, Beam–Warming, downwind, and FTCS schemes.
* `NumericalAnalysis.uniform5Nodes`, `NumericalAnalysis.uniform5Diff2Matrix`,
  `NumericalAnalysis.fornbergDiffMatrix_uniform5_two`, and
  `NumericalAnalysis.exp_diffusion_uniform5_row2`: closed-form 5-node second-derivative Fornberg
  matrix and its nilpotent diffusive propagator weights on the centered row.

## References

* Víctor Bayona, *Unifying Finite Differences and Semi-Lagrangian Schemes via Localized Matrix
  Exponentials*, arXiv:2603.15964 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace NumericalAnalysis

/-! ### Advective Matrix Exponential Isomorphism -/

section AdvectivePropagator

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finite series expansion of the advective matrix exponential**: on an injective stencil
`x : ι → 𝕜`, the nilpotency of `fornbergDiffMatrix x 1` truncates
`NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` to a polynomial of degree `< Fintype.card ι` in
the Fornberg differentiation matrices. -/
theorem exp_smul_fornbergDiffMatrix_one_eq_sum {x : ι → 𝕜} (hx : Function.Injective x) (Δ : 𝕜) :
    NormedSpace.exp (Δ • fornbergDiffMatrix x 1) =
      ∑ k ∈ Finset.range (Fintype.card ι),
        ((k.factorial : 𝕜)⁻¹ * Δ ^ k) • fornbergDiffMatrix x k := by
  have hpow : (Δ • fornbergDiffMatrix x 1) ^ Fintype.card ι = 0 := by
    rw [smul_pow, fornbergDiffMatrix_one_pow hx, fornbergDiffMatrix_eq_zero_of_card_le hx le_rfl,
      smul_zero]
  rw [IsNilpotent.normedSpace_exp_eq_exp ⟨Fintype.card ι, hpow⟩, IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, fornbergDiffMatrix_one_pow hx, ← smul_assoc, Rat.smul_def, Rat.cast_inv,
    Rat.cast_natCast]

/-- **Polynomial shift exactness of the advective propagator**: for every polynomial `p` of degree
strictly less than `Fintype.card ι`, applying `NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` to
its nodal sample vector shifts evaluation to `x i + Δ`. -/
theorem exp_smul_fornbergDiffMatrix_one_mulVec_eval {x : ι → 𝕜} (hx : Function.Injective x)
    (Δ : 𝕜) (p : Polynomial 𝕜) (hp : p.degree < Fintype.card ι) (i : ι) :
    (NormedSpace.exp (Δ • fornbergDiffMatrix x 1) *ᵥ fun j ↦ p.eval (x j)) i =
      p.eval (x i + Δ) := by
  rw [exp_smul_fornbergDiffMatrix_one_eq_sum hx Δ, Matrix.sum_mulVec, Finset.sum_apply,
    polynomial_eval_add_eq_sum_derivative p hp (x i) Δ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, fornbergDiffMatrix_mulVec_eval hx k p hp i]

/-- **Entrywise Lagrange weight isomorphism**: on an injective stencil `x : ι → 𝕜`, the `(i, j)`
entry of `NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` equals the `j`-th Lagrange basis
polynomial evaluated at the shifted point `x i + Δ`. -/
theorem exp_smul_fornbergDiffMatrix_one_apply {x : ι → 𝕜} (hx : Function.Injective x)
    (Δ : 𝕜) (i j : ι) :
    NormedSpace.exp (Δ • fornbergDiffMatrix x 1) i j =
      (Lagrange.basis Finset.univ x j).eval (x i + Δ) := by
  let q := lagrangeInterpLinearMap x (Pi.single j (1 : 𝕜))
  have hq_val : q.val = Lagrange.basis Finset.univ x j := lagrangeInterpLinearMap_single x j
  have hdeg : (Lagrange.basis Finset.univ x j).degree < Fintype.card ι := by
    rw [← hq_val]
    exact Polynomial.mem_degreeLT.mp q.property
  have hvec : (fun l ↦ (Lagrange.basis Finset.univ x j).eval (x l)) = Pi.single j (1 : 𝕜) := by
    ext l
    rw [← hq_val]
    exact lagrangeInterpLinearMap_eval_node hx (Pi.single j (1 : 𝕜)) l
  have heval := exp_smul_fornbergDiffMatrix_one_mulVec_eval hx Δ
    (Lagrange.basis Finset.univ x j) hdeg i
  rw [hvec, Matrix.mulVec_single_one] at heval
  exact heval

/-- **Semi-Lagrangian evaluation on arbitrary nodal data**: on an injective stencil `x`, applying
`NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` to any nodal vector `u : ι → 𝕜` evaluates the
unique Lagrange interpolant `lagrangeInterpLinearMap x u` at the shifted nodes `x i + Δ`. -/
theorem exp_smul_fornbergDiffMatrix_one_mulVec {x : ι → 𝕜} (hx : Function.Injective x)
    (Δ : 𝕜) (u : ι → 𝕜) (i : ι) :
    (NormedSpace.exp (Δ • fornbergDiffMatrix x 1) *ᵥ u) i =
      (lagrangeInterpLinearMap x u).val.eval (x i + Δ) := by
  have hu : u = fun j ↦ (lagrangeInterpLinearMap x u).val.eval (x j) := by
    ext j
    exact (lagrangeInterpLinearMap_eval_node hx u j).symm
  conv_lhs => rw [hu]
  exact exp_smul_fornbergDiffMatrix_one_mulVec_eval hx Δ (lagrangeInterpLinearMap x u).val
    (Polynomial.mem_degreeLT.mp (lagrangeInterpLinearMap x u).property) i

/-- **Partition of unity**: every row of `NormedSpace.exp (Δ • fornbergDiffMatrix x 1)` sums to
`1`. -/
theorem exp_smul_fornbergDiffMatrix_one_row_sum {x : ι → 𝕜} (hx : Function.Injective x)
    (Δ : 𝕜) (i : ι) :
    ∑ j : ι, NormedSpace.exp (Δ • fornbergDiffMatrix x 1) i j = 1 := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hdeg : (1 : 𝕜[X]).degree < Fintype.card ι := by
    simpa [Polynomial.degree_one] using WithBot.coe_lt_coe.mpr hpos
  have heval := exp_smul_fornbergDiffMatrix_one_mulVec_eval hx Δ 1 hdeg i
  simpa [Matrix.mulVec, dotProduct] using heval

/-- **Kronecker-delta shift identity**: shifting row `i` by `x l - x i` selects node `l` exactly,
yielding the Kronecker delta `if j = l then 1 else 0`. -/
theorem exp_smul_fornbergDiffMatrix_one_apply_shift {x : ι → 𝕜} (hx : Function.Injective x)
    (i j l : ι) :
    NormedSpace.exp ((x l - x i) • fornbergDiffMatrix x 1) i j = if j = l then 1 else 0 := by
  rw [exp_smul_fornbergDiffMatrix_one_apply hx, add_sub_cancel]
  by_cases hjl : j = l
  · subst hjl
    simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)]
  · simp [hjl, Lagrange.eval_basis_of_ne hjl (Finset.mem_univ l)]

end AdvectivePropagator

/-! ### General Constant-Coefficient Differential Operators and Discrete Matrices -/

section ConstCoeffDiffOps

variable {K : Type*} [CommSemiring K]

/-- A pure `m`-th order constant-coefficient differential operator `p ↦ α • (derivative^[m] p)`
acting on polynomials over `K`. -/
noncomputable def pureConstCoeffDiffOp (α : K) (m : ℕ) (p : Polynomial K) : Polynomial K :=
  α • (Polynomial.derivative^[m] p)

/-- Definitional characterization of `NumericalAnalysis.pureConstCoeffDiffOp`. -/
theorem pureConstCoeffDiffOp_def (α : K) (m : ℕ) (p : Polynomial K) :
    pureConstCoeffDiffOp α m p = α • (Polynomial.derivative^[m] p) :=
  rfl

private theorem derivative_iterate_zero (m : ℕ) :
    Polynomial.derivative^[m] (0 : K[X]) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

private theorem derivative_iterate_add (m : ℕ) (p q : K[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem derivative_iterate_smul (m : ℕ) (c : K) (p : K[X]) :
    Polynomial.derivative^[m] (c • p) = c • (Polynomial.derivative^[m] p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
      Function.iterate_succ_apply']

private theorem degree_derivative_iterate_le (m : ℕ) (p : K[X]) :
    (Polynomial.derivative^[m] p).degree ≤ p.degree := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Polynomial.degree_derivative_le.trans ih

@[simp, grind =]
theorem pureConstCoeffDiffOp_zero (α : K) (m : ℕ) :
    pureConstCoeffDiffOp α m (0 : Polynomial K) = 0 := by
  rw [pureConstCoeffDiffOp_def, derivative_iterate_zero, smul_zero]

@[simp, grind =]
theorem pureConstCoeffDiffOp_add (α : K) (m : ℕ) (p q : Polynomial K) :
    pureConstCoeffDiffOp α m (p + q) =
      pureConstCoeffDiffOp α m p + pureConstCoeffDiffOp α m q := by
  rw [pureConstCoeffDiffOp_def, derivative_iterate_add, smul_add]
  rfl

@[simp, grind =]
theorem pureConstCoeffDiffOp_smul (α : K) (m : ℕ) (c : K) (p : Polynomial K) :
    pureConstCoeffDiffOp α m (c • p) = c • pureConstCoeffDiffOp α m p := by
  rw [pureConstCoeffDiffOp_def, derivative_iterate_smul, smul_comm]
  rfl

/-- A general constant-coefficient linear differential operator
`L p = ∑ m : Fin s, coeffs m • (derivative^[m.1] p)` acting on polynomials over `K`. -/
noncomputable def constCoeffDiffOp {s : ℕ} (coeffs : Fin s → K) (p : Polynomial K) :
    Polynomial K :=
  ∑ m : Fin s, coeffs m • (Polynomial.derivative^[m.val] p)

/-- Definitional characterization of `NumericalAnalysis.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_def {s : ℕ} (coeffs : Fin s → K) (p : Polynomial K) :
    constCoeffDiffOp coeffs p = ∑ m : Fin s, coeffs m • (Polynomial.derivative^[m.val] p) :=
  rfl

@[simp, grind =]
theorem constCoeffDiffOp_zero {s : ℕ} (coeffs : Fin s → K) :
    constCoeffDiffOp coeffs (0 : Polynomial K) = 0 := by
  rw [constCoeffDiffOp_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [derivative_iterate_zero, smul_zero]

@[simp, grind =]
theorem constCoeffDiffOp_add {s : ℕ} (coeffs : Fin s → K) (p q : Polynomial K) :
    constCoeffDiffOp coeffs (p + q) =
      constCoeffDiffOp coeffs p + constCoeffDiffOp coeffs q := by
  simp only [constCoeffDiffOp_def, derivative_iterate_add, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem constCoeffDiffOp_smul {s : ℕ} (coeffs : Fin s → K) (c : K) (p : Polynomial K) :
    constCoeffDiffOp coeffs (c • p) = c • constCoeffDiffOp coeffs p := by
  simp only [constCoeffDiffOp_def, derivative_iterate_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _

/-- Every constant-coefficient differential operator preserves the bounded-degree subspace
`p.degree < n`. -/
theorem constCoeffDiffOp_degree_lt {s n : ℕ} (coeffs : Fin s → K) {p : Polynomial K}
    (hp : p.degree < n) :
    (constCoeffDiffOp coeffs p).degree < n := by
  rw [constCoeffDiffOp_def]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe n)]
  intro m _
  exact lt_of_le_of_lt
    ((Polynomial.degree_smul_le _ _).trans (degree_derivative_iterate_le m.val p)) hp

/-- The `K`-linear endomorphism induced by `constCoeffDiffOp coeffs` on the bounded-degree
polynomial subspace `Polynomial.degreeLT K n`. -/
noncomputable def constCoeffDiffLinearMap {s : ℕ} (coeffs : Fin s → K) (n : ℕ) :
    Polynomial.degreeLT K n →ₗ[K] Polynomial.degreeLT K n where
  toFun p :=
    ⟨constCoeffDiffOp coeffs p.val,
      Polynomial.mem_degreeLT.mpr
        (constCoeffDiffOp_degree_lt coeffs (Polynomial.mem_degreeLT.mp p.property))⟩
  map_add' p q := by
    ext : 1
    exact constCoeffDiffOp_add coeffs p.val q.val
  map_smul' c p := by
    ext : 1
    exact constCoeffDiffOp_smul coeffs c p.val

/-- Definitional characterization of `NumericalAnalysis.constCoeffDiffLinearMap`. -/
theorem constCoeffDiffLinearMap_def {s : ℕ} (coeffs : Fin s → K) (n : ℕ)
    (p : Polynomial.degreeLT K n) :
    constCoeffDiffLinearMap coeffs n p =
      ⟨constCoeffDiffOp coeffs p.val,
        Polynomial.mem_degreeLT.mpr
          (constCoeffDiffOp_degree_lt coeffs (Polynomial.mem_degreeLT.mp p.property))⟩ :=
  rfl

@[simp, grind =]
theorem constCoeffDiffLinearMap_apply {s : ℕ} (coeffs : Fin s → K) (n : ℕ)
    (p : Polynomial.degreeLT K n) :
    (constCoeffDiffLinearMap coeffs n p).val = constCoeffDiffOp coeffs p.val :=
  rfl

/-- Expansion of `constCoeffDiffLinearMap coeffs n` as a polynomial in `polyDerivLinearMap K n`. -/
theorem constCoeffDiffLinearMap_eq_sum {s : ℕ} (coeffs : Fin s → K) (n : ℕ) :
    constCoeffDiffLinearMap coeffs n =
      ∑ m : Fin s, coeffs m • (polyDerivLinearMap K n ^ m.val) := by
  ext p : 2
  rw [constCoeffDiffLinearMap_apply, constCoeffDiffOp_def, LinearMap.sum_apply,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.smul_apply, SetLike.val_smul, polyDerivLinearMap_pow_apply]

end ConstCoeffDiffOps

section DiscreteConstCoeffMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The discrete finite-difference matrix `∑ m : Fin s, coeffs m • fornbergDiffMatrix x m.1`
approximating `constCoeffDiffOp coeffs` on the stencil `x : ι → K`. -/
noncomputable def discreteConstCoeffMatrix {s : ℕ} (x : ι → K) (coeffs : Fin s → K) :
    Matrix ι ι K :=
  ∑ m : Fin s, coeffs m • fornbergDiffMatrix x m.val

/-- Definitional characterization of `NumericalAnalysis.discreteConstCoeffMatrix`. -/
theorem discreteConstCoeffMatrix_def {s : ℕ} (x : ι → K) (coeffs : Fin s → K) :
    discreteConstCoeffMatrix x coeffs = ∑ m : Fin s, coeffs m • fornbergDiffMatrix x m.val :=
  rfl

@[simp, grind =]
theorem discreteConstCoeffMatrix_apply {s : ℕ} (x : ι → K) (coeffs : Fin s → K) (i j : ι) :
    discreteConstCoeffMatrix x coeffs i j =
      ∑ m : Fin s, coeffs m * fornbergDiffMatrix x m.val i j := by
  rw [discreteConstCoeffMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- Additivity of `discreteConstCoeffMatrix` in the coefficient vector. -/
theorem discreteConstCoeffMatrix_add {s : ℕ} (x : ι → K) (c₁ c₂ : Fin s → K) :
    discreteConstCoeffMatrix x (c₁ + c₂) =
      discreteConstCoeffMatrix x c₁ + discreteConstCoeffMatrix x c₂ := by
  simp only [discreteConstCoeffMatrix_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- **Polynomial exactness of `discreteConstCoeffMatrix`**: on an injective stencil `x`,
`discreteConstCoeffMatrix x coeffs` acts identically to `constCoeffDiffOp coeffs` on every
polynomial of degree strictly less than `Fintype.card ι`. -/
theorem discreteConstCoeffMatrix_mulVec_eval {x : ι → K} (hx : Function.Injective x) {s : ℕ}
    (coeffs : Fin s → K) (p : Polynomial K) (hp : p.degree < Fintype.card ι) (i : ι) :
    (discreteConstCoeffMatrix x coeffs *ᵥ fun j ↦ p.eval (x j)) i =
      (constCoeffDiffOp coeffs p).eval (x i) := by
  rw [discreteConstCoeffMatrix_def, Matrix.sum_mulVec, Finset.sum_apply, constCoeffDiffOp_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, fornbergDiffMatrix_mulVec_eval hx m.val p hp
      i,
    Polynomial.eval_smul, smul_eq_mul]

/-- Intertwining of `discreteConstCoeffMatrix x coeffs` with `constCoeffDiffLinearMap` through
`polyEvalLinearMap x`. -/
theorem discreteConstCoeffMatrix_mulVec_polyEval {x : ι → K} (hx : Function.Injective x) {s : ℕ}
    (coeffs : Fin s → K) (p : Polynomial.degreeLT K (Fintype.card ι)) :
    discreteConstCoeffMatrix x coeffs *ᵥ polyEvalLinearMap x p =
      polyEvalLinearMap x (constCoeffDiffLinearMap coeffs (Fintype.card ι) p) := by
  ext i
  rw [polyEvalLinearMap_apply, constCoeffDiffLinearMap_apply]
  exact discreteConstCoeffMatrix_mulVec_eval hx coeffs p.val
      (Polynomial.mem_degreeLT.mp p.property) i

/-- **Commutativity of discrete constant-coefficient operators**: any two
`discreteConstCoeffMatrix` operators on the same injective stencil `x` commute, even with
different maximum derivative orders `s₁` and `s₂`. -/
theorem discreteConstCoeffMatrix_commute {x : ι → K} (hx : Function.Injective x) {s₁ s₂ : ℕ}
    (c₁ : Fin s₁ → K) (c₂ : Fin s₂ → K) :
    Commute (discreteConstCoeffMatrix x c₁) (discreteConstCoeffMatrix x c₂) := by
  rw [discreteConstCoeffMatrix_def, discreteConstCoeffMatrix_def]
  refine Commute.sum_left _ _ _ fun m₁ _ ↦ Commute.sum_right _ _ _ fun m₂ _ ↦ ?_
  exact ((fornbergDiffMatrix_commute hx m₁.val m₂.val).smul_left (c₁ m₁)).smul_right (c₂ m₂)

/-- **Nilpotency without zeroth-order reaction**: if `coeffs 0 = 0` (when `0 < s`), then
`discreteConstCoeffMatrix x coeffs` is nilpotent on any injective stencil `x`. -/
theorem isNilpotent_discreteConstCoeffMatrix_of_zero {x : ι → K} (hx : Function.Injective x)
    {s : ℕ} {coeffs : Fin s → K} (h0 : ∀ h : 0 < s, coeffs ⟨0, h⟩ = 0) :
    IsNilpotent (discreteConstCoeffMatrix x coeffs) := by
  let B : Matrix ι ι K := ∑ m : Fin s, coeffs m • fornbergDiffMatrix x (m.val - 1)
  have hfac : discreteConstCoeffMatrix x coeffs = fornbergDiffMatrix x 1 * B := by
    rw [discreteConstCoeffMatrix_def, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases hm : m.val with
    | zero =>
        have hpos : 0 < s := hm ▸ m.isLt
        have hmeq : m = ⟨0, hpos⟩ := Fin.ext hm
        rw [hmeq, h0 hpos, zero_smul, Matrix.mul_zero]
    | succ k =>
        rw [Nat.succ_sub_one, Matrix.mul_smul, fornbergDiffMatrix_mul hx 1 k, add_comm]
  have hcomm : Commute (fornbergDiffMatrix x 1) B :=
    Commute.sum_right _ _ _ fun m _ ↦ (fornbergDiffMatrix_commute hx 1 (m.val - 1)).smul_right _
  refine ⟨Fintype.card ι, ?_⟩
  rw [hfac, hcomm.mul_pow, fornbergDiffMatrix_one_pow hx,
    fornbergDiffMatrix_eq_zero_of_card_le hx le_rfl, zero_mul]

end DiscreteConstCoeffMatrix

/-! ### Monomial-Basis Representation and Canonical Polynomial Cauchy Evolution -/

section MonomialBasis

variable (K : Type*) [Semiring K]

/-- The superdiagonal differentiation matrix of `Polynomial.derivative` on the monomial basis
`1, X, ..., X ^ (n - 1)` of `Polynomial.degreeLT K n`. -/
def monomialDerivMatrix (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = j then (j.val : K) else 0

/-- Definitional characterization of `NumericalAnalysis.monomialDerivMatrix`. -/
theorem monomialDerivMatrix_def (n : ℕ) :
    monomialDerivMatrix K n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = j then (j.val : K) else 0 :=
  rfl

@[simp, grind =]
theorem monomialDerivMatrix_apply (n : ℕ) (i j : Fin n) :
    monomialDerivMatrix K n i j = if (i : ℕ) + 1 = j then (j.val : K) else 0 :=
  rfl

variable {K}

/-- Reconstruct a polynomial of degree `< n` from its monomial coefficient vector `v : Fin n → K`.
-/
noncomputable def polyOfCoeffVec (n : ℕ) (v : Fin n → K) : Polynomial K :=
  ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

/-- Definitional characterization of `NumericalAnalysis.polyOfCoeffVec`. -/
theorem polyOfCoeffVec_def (n : ℕ) (v : Fin n → K) :
    polyOfCoeffVec n v = ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) :=
  rfl

@[simp, grind =]
theorem polyOfCoeffVec_coeff (n : ℕ) (v : Fin n → K) (k : ℕ) :
    (polyOfCoeffVec n v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  rw [polyOfCoeffVec_def, Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hik
      have hne : k ≠ i.val := fun h ↦ hik (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.val := fun h ↦ hk (h ▸ i.isLt)
    simp [hne]

@[simp, grind =]
theorem polyOfCoeffVec_eval (n : ℕ) (v : Fin n → K) (y : K) :
    (polyOfCoeffVec n v).eval y = ∑ i : Fin n, v i * y ^ (i : ℕ) := by
  rw [polyOfCoeffVec_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Every polynomial constructed by `polyOfCoeffVec n` has degree strictly less than `n`. -/
theorem polyOfCoeffVec_degree_lt (n : ℕ) (v : Fin n → K) :
    (polyOfCoeffVec n v).degree < n := by
  rw [polyOfCoeffVec_def]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe n)]
  intro i _
  have hdeg : (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree ≤ (i.val : WithBot ℕ) := by
    have h1 : (Polynomial.C (v i)).degree + (Polynomial.X ^ (i : ℕ) : K[X]).degree ≤
        (0 : WithBot ℕ) + (i.val : WithBot ℕ) :=
      add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
    rw [zero_add] at h1
    exact (Polynomial.degree_mul_le _ _).trans h1
  exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr i.isLt)

/-- Extract the monomial coefficient vector `i ↦ p.coeff i` of length `n` from a polynomial `p`. -/
def coeffVecOfPoly (n : ℕ) (p : Polynomial K) : Fin n → K :=
  fun (i : Fin n) ↦ p.coeff i

/-- Definitional characterization of `NumericalAnalysis.coeffVecOfPoly`. -/
theorem coeffVecOfPoly_def (n : ℕ) (p : Polynomial K) :
    coeffVecOfPoly n p = fun (i : Fin n) ↦ p.coeff i :=
  rfl

@[simp, grind =]
theorem coeffVecOfPoly_apply (n : ℕ) (p : Polynomial K) (i : Fin n) :
    coeffVecOfPoly n p i = p.coeff i :=
  rfl

@[simp, grind =]
theorem coeffVecOfPoly_polyOfCoeffVec (n : ℕ) (v : Fin n → K) :
    coeffVecOfPoly n (polyOfCoeffVec n v) = v := by
  ext i
  simp [i.isLt]

/-- On polynomials of degree `< n`, `polyOfCoeffVec n` is a left inverse to `coeffVecOfPoly n`. -/
theorem polyOfCoeffVec_coeffVecOfPoly (n : ℕ) {p : Polynomial K} (hp : p.degree < n) :
    polyOfCoeffVec n (coeffVecOfPoly n p) = p := by
  ext k
  rw [polyOfCoeffVec_coeff]
  by_cases hk : k < n
  · simp [hk]
  · rw [dite_eq_right hk]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)))).symm

/-- Intertwining of `monomialDerivMatrix K n` with `Polynomial.derivative` on polynomials of degree
strictly less than `n`. -/
theorem monomialDerivMatrix_mulVec_coeffVecOfPoly (n : ℕ) {p : Polynomial K} (hp : p.degree < n) :
    monomialDerivMatrix K n *ᵥ coeffVecOfPoly n p = coeffVecOfPoly n (Polynomial.derivative p) := by
  ext i
  rw [Matrix.mulVec, dotProduct, coeffVecOfPoly_apply, Polynomial.coeff_derivative]
  by_cases hi : i.val + 1 < n
  · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp only [monomialDerivMatrix_apply, coeffVecOfPoly_apply, ite_true]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_comm (i.val + 1) (p.coeff (i.val + 1))
    · intro j _ hji
      have hne : i.val + 1 ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hsum :
        ∑ j : Fin n, monomialDerivMatrix K n i j * coeffVecOfPoly n p j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.val + 1 ≠ j.val := fun h ↦ hi (h ▸ j.isLt)
      simp [hne]
    have hcoeff : p.coeff (i.val + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hi)))
    rw [hsum, hcoeff, zero_mul]

end MonomialBasis

section ConstCoeffPolyMatrix

variable {K : Type*} [CommSemiring K]

/-- The matrix representation `∑ m : Fin s, coeffs m • (monomialDerivMatrix K n) ^ m.1` of
`constCoeffDiffOp coeffs` in the monomial basis of `Polynomial.degreeLT K n`. -/
def constCoeffPolyMatrix {s : ℕ} (coeffs : Fin s → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  ∑ m : Fin s, coeffs m • (monomialDerivMatrix K n) ^ m.val

/-- Definitional characterization of `NumericalAnalysis.constCoeffPolyMatrix`. -/
theorem constCoeffPolyMatrix_def {s : ℕ} (coeffs : Fin s → K) (n : ℕ) :
    constCoeffPolyMatrix coeffs n =
      ∑ m : Fin s, coeffs m • (monomialDerivMatrix K n) ^ m.val :=
  rfl

@[simp, grind =]
theorem constCoeffPolyMatrix_apply {s : ℕ} (coeffs : Fin s → K) (n : ℕ) (i j : Fin n) :
    constCoeffPolyMatrix coeffs n i j =
      ∑ m : Fin s, coeffs m * ((monomialDerivMatrix K n) ^ m.val) i j := by
  rw [constCoeffPolyMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private theorem monomialDerivMatrix_pow_mulVec_coeffVecOfPoly (n m : ℕ) {p : Polynomial K}
    (hp : p.degree < n) :
    (monomialDerivMatrix K n ^ m) *ᵥ coeffVecOfPoly n p =
      coeffVecOfPoly n (Polynomial.derivative^[m] p) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
      exact monomialDerivMatrix_mulVec_coeffVecOfPoly n
        (lt_of_le_of_lt (degree_derivative_iterate_le m p) hp)

/-- Intertwining of `constCoeffPolyMatrix coeffs n` with `constCoeffDiffOp coeffs` via
`coeffVecOfPoly n` on polynomials of degree strictly less than `n`. -/
theorem constCoeffPolyMatrix_mulVec_coeffVecOfPoly {s : ℕ} (coeffs : Fin s → K) (n : ℕ)
    {p : Polynomial K} (hp : p.degree < n) :
    constCoeffPolyMatrix coeffs n *ᵥ coeffVecOfPoly n p =
      coeffVecOfPoly n (constCoeffDiffOp coeffs p) := by
  ext i
  rw [constCoeffPolyMatrix_def, Matrix.sum_mulVec, Finset.sum_apply, coeffVecOfPoly_apply,
    constCoeffDiffOp_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    monomialDerivMatrix_pow_mulVec_coeffVecOfPoly n m.val hp, coeffVecOfPoly_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- Action of `constCoeffPolyMatrix coeffs n` on any coefficient vector `v : Fin n → K` matches
`constCoeffDiffOp coeffs (polyOfCoeffVec n v)`. -/
theorem polyOfCoeffVec_constCoeffPolyMatrix_mulVec {s : ℕ} (coeffs : Fin s → K) (n : ℕ)
    (v : Fin n → K) :
    polyOfCoeffVec n (constCoeffPolyMatrix coeffs n *ᵥ v) =
      constCoeffDiffOp coeffs (polyOfCoeffVec n v) := by
  have hdeg := polyOfCoeffVec_degree_lt n v
  have hmul := constCoeffPolyMatrix_mulVec_coeffVecOfPoly coeffs n hdeg
  rw [coeffVecOfPoly_polyOfCoeffVec] at hmul
  rw [hmul, polyOfCoeffVec_coeffVecOfPoly n (constCoeffDiffOp_degree_lt coeffs hdeg)]

end ConstCoeffPolyMatrix

section PolyCauchyEvolution

/-- The stencil-independent exact polynomial Cauchy evolution
`t ↦ polyCauchyEvolution coeffs n t p` solving `∂_t u = L u` on `Polynomial.degreeLT ℝ n`,
defined via the matrix exponential of `constCoeffPolyMatrix coeffs n` in the monomial basis. -/
noncomputable def polyCauchyEvolution {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t : ℝ)
    (p : Polynomial ℝ) : Polynomial ℝ :=
  polyOfCoeffVec n (NormedSpace.exp (t • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p)

/-- Definitional characterization of `NumericalAnalysis.polyCauchyEvolution`. -/
theorem polyCauchyEvolution_def {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t : ℝ) (p : Polynomial ℝ) :
    polyCauchyEvolution coeffs n t p =
      polyOfCoeffVec n
        (NormedSpace.exp (t • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p) :=
  rfl

@[simp, grind =]
theorem polyCauchyEvolution_coeff {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t : ℝ) (p : Polynomial ℝ)
    (i : Fin n) :
    (polyCauchyEvolution coeffs n t p).coeff i =
      (NormedSpace.exp (t • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p) i := by
  rw [polyCauchyEvolution_def, polyOfCoeffVec_coeff, dite_eq_left i.isLt]

/-- The polynomial Cauchy evolution preserves the degree bound `< n`. -/
theorem polyCauchyEvolution_degree_lt {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t : ℝ)
    (p : Polynomial ℝ) :
    (polyCauchyEvolution coeffs n t p).degree < n :=
  polyOfCoeffVec_degree_lt n _

/-- Initial-value identity: at `t = 0`, `polyCauchyEvolution coeffs n 0 p = p` whenever
`p.degree < n`. -/
theorem polyCauchyEvolution_zero {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) {p : Polynomial ℝ}
    (hp : p.degree < n) :
    polyCauchyEvolution coeffs n 0 p = p := by
  rw [polyCauchyEvolution_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    polyOfCoeffVec_coeffVecOfPoly n hp]

/-- Semigroup law for the canonical polynomial Cauchy evolution:
`polyCauchyEvolution coeffs n (t₁ + t₂) p =
  polyCauchyEvolution coeffs n t₁ (polyCauchyEvolution coeffs n t₂ p)`. -/
theorem polyCauchyEvolution_add {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t₁ t₂ : ℝ)
    (p : Polynomial ℝ) :
    polyCauchyEvolution coeffs n (t₁ + t₂) p =
      polyCauchyEvolution coeffs n t₁ (polyCauchyEvolution coeffs n t₂ p) := by
  rw [polyCauchyEvolution_def, polyCauchyEvolution_def, polyCauchyEvolution_def,
    coeffVecOfPoly_polyOfCoeffVec, Matrix.mulVec_mulVec, add_smul,
    Matrix.exp_add_of_commute _ _
      (((Commute.refl (constCoeffPolyMatrix coeffs n)).smul_left t₁).smul_right t₂)]

private theorem hasDerivAt_exp_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) i j) ((M * NormedSpace.exp (t • M)) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M)) (M * NormedSpace.exp (t • M)) t :=
    hasDerivAt_exp_smul_const' M t
  let evalIJ : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact open scoped Matrix.Norms.Operator in
    evalIJ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp

private theorem hasDerivAt_exp_smul_entry_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) i j) ((NormedSpace.exp (t • M) * M) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M)) (NormedSpace.exp (t • M) * M) t :=
    hasDerivAt_exp_smul_const M t
  let evalIJ : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact open scoped Matrix.Norms.Operator in
    evalIJ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp

private theorem hasDerivAt_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • M) *ᵥ v) i)
      ((M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) i) t := by
  have hsum :
      HasDerivAt (fun τ : ℝ ↦ ∑ j : ι, NormedSpace.exp (τ • M) i j * v j)
        (∑ j : ι, (M * NormedSpace.exp (t • M)) i j * v j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_exp_smul_entry M i j t).mul_const (v j)
  have hder :
      (∑ j : ι, (M * NormedSpace.exp (t • M)) i j * v j) =
        (M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) i :=
    congrFun (Matrix.mulVec_mulVec v M (NormedSpace.exp (t • M))).symm i
  rw [hder] at hsum
  exact hsum

/-- **PDE evolution law**: for every spatial point `x₀ : ℝ` and time `t : ℝ`, the evaluation
`τ ↦ (polyCauchyEvolution coeffs n τ p).eval x₀` has time derivative
`(constCoeffDiffOp coeffs (polyCauchyEvolution coeffs n t p)).eval x₀`. -/
theorem hasDerivAt_polyCauchyEvolution_eval {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ)
    (p : Polynomial ℝ) (x₀ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (polyCauchyEvolution coeffs n τ p).eval x₀)
      ((constCoeffDiffOp coeffs (polyCauchyEvolution coeffs n t p)).eval x₀) t := by
  have hfun :
      (fun τ : ℝ ↦ (polyCauchyEvolution coeffs n τ p).eval x₀) =
        fun τ : ℝ ↦ ∑ i : Fin n,
          (NormedSpace.exp (τ • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p) i *
            x₀ ^ (i : ℕ) := by
    ext τ
    rw [polyCauchyEvolution_def, polyOfCoeffVec_eval]
  rw [hfun]
  have hderiv :
      HasDerivAt
        (fun τ : ℝ ↦ ∑ i : Fin n,
          (NormedSpace.exp (τ • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p) i *
            x₀ ^ (i : ℕ))
        (∑ i : Fin n,
          (constCoeffPolyMatrix coeffs n *ᵥ
            (NormedSpace.exp (t • constCoeffPolyMatrix coeffs n) *ᵥ coeffVecOfPoly n p)) i *
            x₀ ^ (i : ℕ)) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_exp_smul_mulVec
        (constCoeffPolyMatrix coeffs n) (coeffVecOfPoly n p) i t).mul_const (x₀ ^ (i : ℕ))
  convert hderiv using 1
  rw [polyCauchyEvolution_def, ← polyOfCoeffVec_constCoeffPolyMatrix_mulVec, polyOfCoeffVec_eval]

private theorem coeff_eq_sum_eval_natCast (n : ℕ) {p : Polynomial ℝ} (hp : p.degree < n) (k : ℕ) :
    p.coeff k =
      ∑ j : Fin n,
        p.eval (j : ℝ) * (Lagrange.basis Finset.univ (fun i : Fin n ↦ (i : ℝ)) j).coeff k := by
  let x : Fin n → ℝ := fun i ↦ (i : ℝ)
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hp' : p.degree < Fintype.card (Fin n) := by simpa using hp
  let q : Polynomial.degreeLT ℝ (Fintype.card (Fin n)) := ⟨p, Polynomial.mem_degreeLT.mpr hp'⟩
  have hinterp : (lagrangeInterpLinearMap x (polyEvalLinearMap x q)).val = p :=
    congrArg Subtype.val (lagrangeInterpLinearMap_polyEval hx q)
  conv_lhs => rw [← hinterp]
  rw [lagrangeInterpLinearMap_eq_sum_basis, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [q, x, Polynomial.coeff_C_mul]

/-- **Uniqueness among bounded-degree polynomial trajectories**: any polynomial-valued trajectory
`q : ℝ → Polynomial ℝ` of degree `< n` satisfying `q t₀ = p` and the pointwise PDE
`∂_t (q t)(x₀) = (constCoeffDiffOp coeffs (q t))(x₀)` coincides identically with
`polyCauchyEvolution coeffs n (t - t₀) p`. -/
theorem eq_polyCauchyEvolution_of_hasDerivAt {s : ℕ} (coeffs : Fin s → ℝ) (n : ℕ) (t₀ : ℝ)
    {p : Polynomial ℝ} {q : ℝ → Polynomial ℝ} (hdeg : ∀ t, (q t).degree < n) (hinit : q t₀ = p)
    (hderiv : ∀ t x₀,
      HasDerivAt (fun τ ↦ (q τ).eval x₀) ((constCoeffDiffOp coeffs (q t)).eval x₀) t)
    (t : ℝ) :
    q t = polyCauchyEvolution coeffs n (t - t₀) p := by
  let M : Matrix (Fin n) (Fin n) ℝ := constCoeffPolyMatrix coeffs n
  have hcoeff_deriv : ∀ (τ : ℝ) (j : Fin n),
      HasDerivAt (fun u ↦ coeffVecOfPoly n (q u) j) ((M *ᵥ coeffVecOfPoly n (q τ)) j) τ := by
    intro τ j
    have heq_fn :
        (fun u ↦ coeffVecOfPoly n (q u) j) =
          fun u ↦ ∑ l : Fin n,
            (q u).eval (l : ℝ) *
              (Lagrange.basis Finset.univ (fun i : Fin n ↦ (i : ℝ)) l).coeff j.val := by
      ext u
      exact coeff_eq_sum_eval_natCast n (hdeg u) j.val
    rw [heq_fn]
    have hsum :
        HasDerivAt
          (fun u ↦ ∑ l : Fin n,
            (q u).eval (l : ℝ) *
              (Lagrange.basis Finset.univ (fun i : Fin n ↦ (i : ℝ)) l).coeff j.val)
          (∑ l : Fin n,
            (constCoeffDiffOp coeffs (q τ)).eval (l : ℝ) *
              (Lagrange.basis Finset.univ (fun i : Fin n ↦ (i : ℝ)) l).coeff j.val) τ :=
      HasDerivAt.fun_sum fun l _ ↦ (hderiv τ (l : ℝ)).mul_const _
    have hrhs :
        (∑ l : Fin n,
          (constCoeffDiffOp coeffs (q τ)).eval (l : ℝ) *
            (Lagrange.basis Finset.univ (fun i : Fin n ↦ (i : ℝ)) l).coeff j.val) =
          (M *ᵥ coeffVecOfPoly n (q τ)) j := by
      rw [← coeff_eq_sum_eval_natCast n (constCoeffDiffOp_degree_lt coeffs (hdeg τ)) j.val,
        constCoeffPolyMatrix_mulVec_coeffVecOfPoly coeffs n (hdeg τ), coeffVecOfPoly_apply]
    rwa [hrhs] at hsum
  let w : ℝ → Fin n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • M) *ᵥ coeffVecOfPoly n (q τ)
  have hw_deriv : ∀ (τ : ℝ) (i : Fin n), HasDerivAt (fun u ↦ w u i) 0 τ := by
    intro τ i
    have hneg_exp : ∀ j : Fin n,
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • M) i j)
          (-((NormedSpace.exp ((-τ) • M) * M) i j)) τ := by
      intro j
      have hcomp :=
        HasDerivAt.comp τ (hasDerivAt_exp_smul_entry_right M i j (-τ)) (hasDerivAt_neg τ)
      simpa [Function.comp_def] using hcomp
    have hsum :
        HasDerivAt (fun u : ℝ ↦ ∑ j : Fin n, NormedSpace.exp ((-u) • M) i j *
            coeffVecOfPoly n (q u) j)
          (∑ j : Fin n,
            (-((NormedSpace.exp ((-τ) • M) * M) i j) * coeffVecOfPoly n (q τ) j +
              NormedSpace.exp ((-τ) • M) i j * (M *ᵥ coeffVecOfPoly n (q τ)) j)) τ :=
      HasDerivAt.fun_sum fun j _ ↦ (hneg_exp j).mul (hcoeff_deriv τ j)
    have hzero :
        (∑ j : Fin n,
          (-((NormedSpace.exp ((-τ) • M) * M) i j) * coeffVecOfPoly n (q τ) j +
            NormedSpace.exp ((-τ) • M) i j * (M *ᵥ coeffVecOfPoly n (q τ)) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 :
          (∑ j : Fin n, -((NormedSpace.exp ((-τ) • M) * M) i j) * coeffVecOfPoly n (q τ) j) =
            -(((NormedSpace.exp ((-τ) • M) * M) *ᵥ coeffVecOfPoly n (q τ)) i) := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      have h2 :
          (∑ j : Fin n, NormedSpace.exp ((-τ) • M) i j * (M *ᵥ coeffVecOfPoly n (q τ)) j) =
            ((NormedSpace.exp ((-τ) • M) * M) *ᵥ coeffVecOfPoly n (q τ)) i :=
        congrFun (Matrix.mulVec_mulVec (coeffVecOfPoly n (q τ)) (NormedSpace.exp ((-τ) • M)) M) i
      rw [h1, h2, neg_add_cancel]
    rw [hzero] at hsum
    exact hsum
  have hw_const : w t = w t₀ := by
    ext i
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hw_deriv τ i).differentiableAt)
      (fun τ ↦ (hw_deriv τ i).deriv) t t₀
  have hvec :
      coeffVecOfPoly n (q t) =
        NormedSpace.exp ((t - t₀) • M) *ᵥ coeffVecOfPoly n p := by
    have hmul := congrArg (fun v ↦ NormedSpace.exp (t • M) *ᵥ v) hw_const
    dsimp only [w] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left t).smul_right (-t₀)),
      ← add_smul, ← sub_eq_add_neg, hinit] at hmul
    exact hmul
  rw [← polyOfCoeffVec_coeffVecOfPoly n (hdeg t), hvec, polyCauchyEvolution_def]

/-- **General polynomial exactness theorem**: on an injective real stencil `x : ι → ℝ`, the
matrix exponential `NormedSpace.exp (dt • discreteConstCoeffMatrix x coeffs)` advances the nodal
values of every polynomial `p` of degree `< Fintype.card ι` to the exact values of
`polyCauchyEvolution coeffs (Fintype.card ι) dt p` at every node `x i`. -/
theorem exp_discreteConstCoeffMatrix_mulVec_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx : Function.Injective x) {s : ℕ} (coeffs : Fin s → ℝ) (p : Polynomial ℝ)
    (hp : p.degree < Fintype.card ι) (dt : ℝ) (i : ι) :
    (NormedSpace.exp (dt • discreteConstCoeffMatrix x coeffs) *ᵥ fun j ↦ p.eval (x j)) i =
      (polyCauchyEvolution coeffs (Fintype.card ι) dt p).eval (x i) := by
  let L : Matrix ι ι ℝ := discreteConstCoeffMatrix x coeffs
  let u₀ : ι → ℝ := fun j ↦ p.eval (x j)
  let u : ℝ → ι → ℝ := fun τ ↦ NormedSpace.exp (τ • L) *ᵥ u₀
  let q : ℝ → Polynomial ℝ := fun τ ↦ (lagrangeInterpLinearMap x (u τ)).val
  have hdeg : ∀ τ, (q τ).degree < Fintype.card ι := fun τ ↦
    Polynomial.mem_degreeLT.mp (lagrangeInterpLinearMap x (u τ)).property
  have hinit : q 0 = p := by
    have hu0 : u 0 = polyEvalLinearMap x ⟨p, Polynomial.mem_degreeLT.mpr hp⟩ := by
      ext j
      simp [u, u₀]
    dsimp only [q]
    rw [hu0]
    exact congrArg Subtype.val
      (lagrangeInterpLinearMap_polyEval hx ⟨p, Polynomial.mem_degreeLT.mpr hp⟩)
  have hderiv : ∀ τ x₀,
      HasDerivAt (fun t ↦ (q t).eval x₀) ((constCoeffDiffOp coeffs (q τ)).eval x₀) τ := by
    intro τ x₀
    have hq_eval :
        (fun t ↦ (q t).eval x₀) =
          fun t ↦ ∑ j : ι, u t j * (Lagrange.basis Finset.univ x j).eval x₀ := by
      ext t
      simp [q, Polynomial.eval_finsetSum]
    rw [hq_eval]
    have hsum :
        HasDerivAt (fun t ↦ ∑ j : ι, u t j * (Lagrange.basis Finset.univ x j).eval x₀)
          (∑ j : ι, (L *ᵥ u τ) j * (Lagrange.basis Finset.univ x j).eval x₀) τ :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_exp_smul_mulVec L u₀ j τ).mul_const _
    have hLu : L *ᵥ u τ = fun j ↦ (constCoeffDiffOp coeffs (q τ)).eval (x j) := by
      ext j
      have hu_eq : u τ = fun l ↦ (q τ).eval (x l) := by
        ext l
        exact (lagrangeInterpLinearMap_eval_node hx (u τ) l).symm
      rw [hu_eq]
      exact discreteConstCoeffMatrix_mulVec_eval hx coeffs (q τ) (hdeg τ) j
    have hrhs :
        (∑ j : ι, (L *ᵥ u τ) j * (Lagrange.basis Finset.univ x j).eval x₀) =
          (constCoeffDiffOp coeffs (q τ)).eval x₀ := by
      let r : Polynomial.degreeLT ℝ (Fintype.card ι) :=
        ⟨constCoeffDiffOp coeffs (q τ),
          Polynomial.mem_degreeLT.mpr (constCoeffDiffOp_degree_lt coeffs (hdeg τ))⟩
      have hre : L *ᵥ u τ = polyEvalLinearMap x r := hLu
      have hinterp := congrArg (fun f : Polynomial.degreeLT ℝ (Fintype.card ι) ↦ f.val.eval x₀)
        (lagrangeInterpLinearMap_polyEval hx r)
      rw [← hre, lagrangeInterpLinearMap_eq_sum_basis, Polynomial.eval_finsetSum] at hinterp
      simpa [r] using hinterp
    rwa [hrhs] at hsum
  have hq_eq : q dt = polyCauchyEvolution coeffs (Fintype.card ι) dt p := by
    simpa using eq_polyCauchyEvolution_of_hasDerivAt coeffs (Fintype.card ι) 0 hdeg hinit hderiv dt
  calc
    (NormedSpace.exp (dt • L) *ᵥ u₀) i = u dt i := rfl
    _ = (q dt).eval (x i) := (lagrangeInterpLinearMap_eval_node hx (u dt) i).symm
    _ = (polyCauchyEvolution coeffs (Fintype.card ι) dt p).eval (x i) := by rw [hq_eq]

/-- **Arbitrary-initial-time polynomial exactness**: advancing nodal samples of
`polyCauchyEvolution coeffs (Fintype.card ι) t₀ p` by step `dt` reproduces the exact Cauchy
evolution at time `t₀ + dt`. -/
theorem exp_discreteConstCoeffMatrix_mulVec_polyCauchyEvolution {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → ℝ} (hx : Function.Injective x) {s : ℕ} (coeffs : Fin s → ℝ)
    (p : Polynomial ℝ) (t₀ dt : ℝ) (i : ι) :
    (NormedSpace.exp (dt • discreteConstCoeffMatrix x coeffs) *ᵥ
        fun j ↦ (polyCauchyEvolution coeffs (Fintype.card ι) t₀ p).eval (x j)) i =
      (polyCauchyEvolution coeffs (Fintype.card ι) (t₀ + dt) p).eval (x i) := by
  rw [exp_discreteConstCoeffMatrix_mulVec_eval hx coeffs
    (polyCauchyEvolution coeffs (Fintype.card ι) t₀ p)
    (polyCauchyEvolution_degree_lt coeffs (Fintype.card ι) t₀ p) dt i,
    ← polyCauchyEvolution_add, add_comm]

/-- **Exact splitting factorization**: on any injective stencil `x : ι → 𝕜` over an `RCLike` field,
the exponential of a sum of constant-coefficient discrete operators factors identically into the
product of the individual exponentials with zero splitting error. -/
theorem exp_discreteConstCoeffMatrix_add {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → 𝕜} (hx : Function.Injective x) {s : ℕ} (c₁ c₂ : Fin s → 𝕜) (dt : 𝕜) :
    NormedSpace.exp (dt • discreteConstCoeffMatrix x (c₁ + c₂)) =
      NormedSpace.exp (dt • discreteConstCoeffMatrix x c₁) *
        NormedSpace.exp (dt • discreteConstCoeffMatrix x c₂) := by
  rw [discreteConstCoeffMatrix_add, smul_add]
  exact Matrix.exp_add_of_commute _ _
    (((discreteConstCoeffMatrix_commute hx c₁ c₂).smul_left dt).smul_right dt)

end PolyCauchyEvolution

/-! ### Canonical Uniform Three-Node and Five-Node Stencils and Propagators -/

section UniformStencils

/-- The canonical uniform three-node stencil `x₀ - h, x₀, x₀ + h` indexed by `Fin 3`. -/
def uniform3Nodes {K : Type*} [Ring K] (x₀ h : K) : Fin 3 → K :=
  fun (i : Fin 3) ↦ x₀ + ((i.val : K) - 1) * h

/-- Definitional characterization of `NumericalAnalysis.uniform3Nodes`. -/
theorem uniform3Nodes_def {K : Type*} [Ring K] (x₀ h : K) :
    uniform3Nodes x₀ h = fun (i : Fin 3) ↦ x₀ + ((i.val : K) - 1) * h :=
  rfl

@[simp, grind =]
theorem uniform3Nodes_apply {K : Type*} [Ring K] (x₀ h : K) (i : Fin 3) :
    uniform3Nodes x₀ h i = x₀ + ((i.val : K) - 1) * h :=
  rfl

/-- For nonzero grid spacing `h ≠ 0` in a characteristic-zero field `K`, the uniform three-node
stencil `uniform3Nodes x₀ h` is injective. -/
theorem injective_uniform3Nodes {K : Type*} [Field K] [CharZero K] (x₀ : K) {h : K} (hh : h ≠ 0) :
    Function.Injective (uniform3Nodes x₀ h) := by
  intro i j hij
  have h1 : ((i.val : K) - 1) * h = ((j.val : K) - 1) * h := add_left_cancel hij
  have h2 : (i.val : K) - 1 = (j.val : K) - 1 := mul_right_cancel₀ hh h1
  exact Fin.ext (Nat.cast_injective (sub_left_inj.mp h2))

/-- Closed-form first-order Fornberg differentiation matrix on the uniform three-node stencil of
spacing `h`. -/
def uniform3Diff1Matrix {K : Type*} [Field K] (h : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun (i j : Fin 3) ↦
    (match i with
      | 0 => ![-(3 / 2 : K), 2, -(1 / 2)]
      | 1 => ![-(1 / 2 : K), 0, 1 / 2]
      | 2 => ![(1 / 2 : K), -2, 3 / 2]) j / h

/-- Definitional characterization of `NumericalAnalysis.uniform3Diff1Matrix`. -/
theorem uniform3Diff1Matrix_def {K : Type*} [Field K] (h : K) :
    uniform3Diff1Matrix h =
      Matrix.of fun (i j : Fin 3) ↦
        (match i with
          | 0 => ![-(3 / 2 : K), 2, -(1 / 2)]
          | 1 => ![-(1 / 2 : K), 0, 1 / 2]
          | 2 => ![(1 / 2 : K), -2, 3 / 2]) j / h :=
  rfl

@[simp, grind =]
theorem uniform3Diff1Matrix_apply {K : Type*} [Field K] (h : K) (i j : Fin 3) :
    uniform3Diff1Matrix h i j =
      (match i with
        | 0 => ![-(3 / 2 : K), 2, -(1 / 2)]
        | 1 => ![-(1 / 2 : K), 0, 1 / 2]
        | 2 => ![(1 / 2 : K), -2, 3 / 2]) j / h :=
  rfl

/-- Closed-form second-order Fornberg differentiation matrix on the uniform three-node stencil of
spacing `h`. -/
def uniform3Diff2Matrix {K : Type*} [Field K] (h : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun (_ j : Fin 3) ↦ ![(1 : K), -2, 1] j / h ^ 2

/-- Definitional characterization of `NumericalAnalysis.uniform3Diff2Matrix`. -/
theorem uniform3Diff2Matrix_def {K : Type*} [Field K] (h : K) :
    uniform3Diff2Matrix h = Matrix.of fun (_ j : Fin 3) ↦ ![(1 : K), -2, 1] j / h ^ 2 :=
  rfl

@[simp, grind =]
theorem uniform3Diff2Matrix_apply {K : Type*} [Field K] (h : K) (i j : Fin 3) :
    uniform3Diff2Matrix h i j = ![(1 : K), -2, 1] j / h ^ 2 :=
  rfl

/-- The square of `uniform3Diff1Matrix h` equals `uniform3Diff2Matrix h` in characteristic zero. -/
theorem uniform3Diff1Matrix_sq {K : Type*} [Field K] [CharZero K] (h : K) :
    uniform3Diff1Matrix h ^ 2 = uniform3Diff2Matrix h := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [uniform3Diff1Matrix_apply, uniform3Diff2Matrix_apply] <;>
    ring

/-- Sharp nilpotency of the three-node second-derivative matrix: `(uniform3Diff2Matrix h) ^ 2 = 0`.
-/
theorem uniform3Diff2Matrix_sq {K : Type*} [Field K] (h : K) :
    uniform3Diff2Matrix h ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [uniform3Diff2Matrix_apply] <;> ring

private theorem fornbergDiffMatrix_uniform3_one_unit {K : Type*} [Field K] [CharZero K] :
    fornbergDiffMatrix (uniform3Nodes (0 : K) 1) 1 = uniform3Diff1Matrix (1 : K) := by
  refine (eq_fornbergDiffMatrix_of_mulVec_pow
    (injective_uniform3Nodes (0 : K) one_ne_zero) 1 ?_).symm
  intro m hm i
  rw [Fintype.card_fin] at hm
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.iterate_one,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  interval_cases m <;> fin_cases i <;>
    simp [uniform3Nodes_apply, uniform3Diff1Matrix_apply] <;> ring

/-- **Closed-form 3-node first-derivative Fornberg matrix**: on `uniform3Nodes x₀ h` (`h ≠ 0`),
`fornbergDiffMatrix (uniform3Nodes x₀ h) 1 = uniform3Diff1Matrix h`. -/
theorem fornbergDiffMatrix_uniform3_one {K : Type*} [Field K] [CharZero K] (x₀ : K) {h : K}
    (hh : h ≠ 0) :
    fornbergDiffMatrix (uniform3Nodes x₀ h) 1 = uniform3Diff1Matrix h := by
  have hnodes : uniform3Nodes x₀ h = fun i ↦ (h • uniform3Nodes (0 : K) 1) i + x₀ := by
    ext i
    simp [uniform3Nodes_apply, Pi.smul_apply, smul_eq_mul, add_comm, mul_comm]
  have hx_smul : Function.Injective (h • uniform3Nodes (0 : K) 1) := fun i j hij ↦
    injective_uniform3Nodes (0 : K) one_ne_zero (mul_left_cancel₀ hh hij)
  rw [hnodes, fornbergDiffMatrix_add_const hx_smul x₀ 1,
    fornbergDiffMatrix_smul (injective_uniform3Nodes (0 : K) one_ne_zero) hh 1,
    fornbergDiffMatrix_uniform3_one_unit, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, uniform3Diff1Matrix_apply, div_eq_mul_inv, mul_comm]

/-- **Closed-form 3-node second-derivative Fornberg matrix**: on `uniform3Nodes x₀ h` (`h ≠ 0`),
`fornbergDiffMatrix (uniform3Nodes x₀ h) 2 = uniform3Diff2Matrix h`. -/
theorem fornbergDiffMatrix_uniform3_two {K : Type*} [Field K] [CharZero K] (x₀ : K) {h : K}
    (hh : h ≠ 0) :
    fornbergDiffMatrix (uniform3Nodes x₀ h) 2 = uniform3Diff2Matrix h := by
  rw [← fornbergDiffMatrix_one_pow (injective_uniform3Nodes x₀ hh) 2,
    fornbergDiffMatrix_uniform3_one x₀ hh, uniform3Diff1Matrix_sq]

private theorem exp_advection_uniform3_eq {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (c dt : 𝕜) :
    NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1) =
      (1 : Matrix (Fin 3) (Fin 3) 𝕜) + (-c * dt) • uniform3Diff1Matrix h +
        ((2 : 𝕜)⁻¹ * (-c * dt) ^ 2) • uniform3Diff2Matrix h := by
  have hx := injective_uniform3Nodes x₀ hh
  rw [exp_smul_fornbergDiffMatrix_one_eq_sum hx (-c * dt), Fintype.card_fin,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul, pow_one,
    fornbergDiffMatrix_zero hx, fornbergDiffMatrix_uniform3_one x₀ hh,
    fornbergDiffMatrix_uniform3_two x₀ hh]
  norm_num

private theorem exp_advection_uniform3_apply {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (c dt : 𝕜) (i j : Fin 3) :
    NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1) i j =
      match i with
      | 0 =>
          match j with
          | 0 => 1 + 3 * (c * dt / h) / 2 + (c * dt / h) ^ 2 / 2
          | 1 => -(2 * (c * dt / h)) - (c * dt / h) ^ 2
          | 2 => ((c * dt / h) ^ 2 + c * dt / h) / 2
      | 1 =>
          match j with
          | 0 => ((c * dt / h) ^ 2 + c * dt / h) / 2
          | 1 => 1 - (c * dt / h) ^ 2
          | 2 => ((c * dt / h) ^ 2 - c * dt / h) / 2
      | 2 =>
          match j with
          | 0 => ((c * dt / h) ^ 2 - c * dt / h) / 2
          | 1 => 2 * (c * dt / h) - (c * dt / h) ^ 2
          | 2 => 1 - 3 * (c * dt / h) / 2 + (c * dt / h) ^ 2 / 2 := by
  rw [exp_advection_uniform3_eq x₀ hh c dt]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      uniform3Diff1Matrix_apply, uniform3Diff2Matrix_apply] <;>
    field_simp [hh] <;> ring

/-- **Lax–Wendroff recovery on the centered row (`i = 1`)**: with Courant number `ν = c * dt / h`,
the centered row of `NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1)`
recovers the exact Lax–Wendroff weights `((ν^2 + ν)/2, 1 - ν^2, (ν^2 - ν)/2)`. -/
theorem exp_advection_uniform3_row1 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (c dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1) 1 j =
      match j with
      | 0 => ((c * dt / h) ^ 2 + c * dt / h) / 2
      | 1 => 1 - (c * dt / h) ^ 2
      | 2 => ((c * dt / h) ^ 2 - c * dt / h) / 2 :=
  exp_advection_uniform3_apply x₀ hh c dt 1 j

/-- **Beam–Warming recovery on the right-biased row (`i = 2`)**: with Courant number
`ν = c * dt / h`, row `2` of
`NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1)` recovers the exact
Beam–Warming weights `((ν^2 - ν)/2, 2ν - ν^2, 1 - 3ν/2 + ν^2/2)`. -/
theorem exp_advection_uniform3_row2 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (c dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1) 2 j =
      match j with
      | 0 => ((c * dt / h) ^ 2 - c * dt / h) / 2
      | 1 => 2 * (c * dt / h) - (c * dt / h) ^ 2
      | 2 => 1 - 3 * (c * dt / h) / 2 + (c * dt / h) ^ 2 / 2 :=
  exp_advection_uniform3_apply x₀ hh c dt 2 j

/-- **Downwind recovery on the left-biased row (`i = 0`)**: with Courant number `ν = c * dt / h`,
row `0` of `NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1)` recovers the
exact right-biased weights `(1 + 3ν/2 + ν^2/2, -2ν - ν^2, (ν^2 + ν)/2)`. -/
theorem exp_advection_uniform3_row0 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (c dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((-c * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 1) 0 j =
      match j with
      | 0 => 1 + 3 * (c * dt / h) / 2 + (c * dt / h) ^ 2 / 2
      | 1 => -(2 * (c * dt / h)) - (c * dt / h) ^ 2
      | 2 => ((c * dt / h) ^ 2 + c * dt / h) / 2 :=
  exp_advection_uniform3_apply x₀ hh c dt 0 j

/-- **Exact 3-node diffusive propagator**: because `(uniform3Diff2Matrix h) ^ 2 = 0`, the diffusive
matrix exponential truncates linearly to `1 + (D * dt) • uniform3Diff2Matrix h`. -/
theorem exp_diffusion_uniform3 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0) (D dt : 𝕜) :
    NormedSpace.exp ((D * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 2) =
      1 + (D * dt) • uniform3Diff2Matrix h := by
  rw [fornbergDiffMatrix_uniform3_two x₀ hh]
  have hpow : ((D * dt) • uniform3Diff2Matrix h) ^ 2 = 0 := by
    rw [smul_pow, uniform3Diff2Matrix_sq, smul_zero]
  rw [IsNilpotent.normedSpace_exp_eq_exp ⟨2, hpow⟩, IsNilpotent.exp_eq_sum hpow,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- **FTCS recovery on the centered row (`i = 1`)**: with diffusion number `μ = D * dt / h^2`, the
centered row of the 3-node diffusive propagator recovers `(μ, 1 - 2μ, μ)`. -/
theorem exp_diffusion_uniform3_row1 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (D dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((D * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 2) 1 j =
      match j with
      | 0 => D * dt / h ^ 2
      | 1 => 1 - 2 * (D * dt / h ^ 2)
      | 2 => D * dt / h ^ 2 := by
  rw [exp_diffusion_uniform3 x₀ hh D dt]
  fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, uniform3Diff2Matrix_apply] <;>
    field_simp [hh]
  ring

/-- Boundary row `0` of the 3-node diffusive propagator equals `(1 + μ, -2μ, μ)` where
`μ = D * dt / h^2`. -/
theorem exp_diffusion_uniform3_row0 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (D dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((D * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 2) 0 j =
      match j with
      | 0 => 1 + D * dt / h ^ 2
      | 1 => -(2 * (D * dt / h ^ 2))
      | 2 => D * dt / h ^ 2 := by
  rw [exp_diffusion_uniform3 x₀ hh D dt]
  fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, uniform3Diff2Matrix_apply] <;>
    field_simp [hh]

/-- Boundary row `2` of the 3-node diffusive propagator equals `(μ, -2μ, 1 + μ)` where
`μ = D * dt / h^2`. -/
theorem exp_diffusion_uniform3_row2 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (D dt : 𝕜) (j : Fin 3) :
    NormedSpace.exp ((D * dt) • fornbergDiffMatrix (uniform3Nodes x₀ h) 2) 2 j =
      match j with
      | 0 => D * dt / h ^ 2
      | 1 => -(2 * (D * dt / h ^ 2))
      | 2 => 1 + D * dt / h ^ 2 := by
  rw [exp_diffusion_uniform3 x₀ hh D dt]
  fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, uniform3Diff2Matrix_apply] <;>
    field_simp [hh]

/-- The canonical uniform five-node stencil `x₀ - 2h, x₀ - h, x₀, x₀ + h, x₀ + 2h` indexed by
`Fin 5`. -/
def uniform5Nodes {K : Type*} [Ring K] (x₀ h : K) : Fin 5 → K :=
  fun (i : Fin 5) ↦ x₀ + ((i.val : K) - 2) * h

/-- Definitional characterization of `NumericalAnalysis.uniform5Nodes`. -/
theorem uniform5Nodes_def {K : Type*} [Ring K] (x₀ h : K) :
    uniform5Nodes x₀ h = fun (i : Fin 5) ↦ x₀ + ((i.val : K) - 2) * h :=
  rfl

@[simp, grind =]
theorem uniform5Nodes_apply {K : Type*} [Ring K] (x₀ h : K) (i : Fin 5) :
    uniform5Nodes x₀ h i = x₀ + ((i.val : K) - 2) * h :=
  rfl

/-- For nonzero grid spacing `h ≠ 0` in a characteristic-zero field `K`, the uniform five-node
stencil `uniform5Nodes x₀ h` is injective. -/
theorem injective_uniform5Nodes {K : Type*} [Field K] [CharZero K] (x₀ : K) {h : K} (hh : h ≠ 0) :
    Function.Injective (uniform5Nodes x₀ h) := by
  intro i j hij
  have h1 : ((i.val : K) - 2) * h = ((j.val : K) - 2) * h := add_left_cancel hij
  have h2 : (i.val : K) - 2 = (j.val : K) - 2 := mul_right_cancel₀ hh h1
  exact Fin.ext (Nat.cast_injective (sub_left_inj.mp h2))

/-- Closed-form second-order Fornberg differentiation matrix on the uniform five-node stencil of
spacing `h`. -/
def uniform5Diff2Matrix {K : Type*} [Field K] (h : K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun (i j : Fin 5) ↦
    (match i with
      | 0 => ![(35 / 12 : K), -(26 / 3), 19 / 2, -(14 / 3), 11 / 12]
      | 1 => ![(11 / 12 : K), -(5 / 3), 1 / 2, 1 / 3, -(1 / 12)]
      | 2 => ![-(1 / 12 : K), 4 / 3, -(5 / 2), 4 / 3, -(1 / 12)]
      | 3 => ![-(1 / 12 : K), 1 / 3, 1 / 2, -(5 / 3), 11 / 12]
      | 4 => ![(11 / 12 : K), -(14 / 3), 19 / 2, -(26 / 3), 35 / 12]) j / h ^ 2

/-- Definitional characterization of `NumericalAnalysis.uniform5Diff2Matrix`. -/
theorem uniform5Diff2Matrix_def {K : Type*} [Field K] (h : K) :
    uniform5Diff2Matrix h =
      Matrix.of fun (i j : Fin 5) ↦
        (match i with
          | 0 => ![(35 / 12 : K), -(26 / 3), 19 / 2, -(14 / 3), 11 / 12]
          | 1 => ![(11 / 12 : K), -(5 / 3), 1 / 2, 1 / 3, -(1 / 12)]
          | 2 => ![-(1 / 12 : K), 4 / 3, -(5 / 2), 4 / 3, -(1 / 12)]
          | 3 => ![-(1 / 12 : K), 1 / 3, 1 / 2, -(5 / 3), 11 / 12]
          | 4 => ![(11 / 12 : K), -(14 / 3), 19 / 2, -(26 / 3), 35 / 12]) j / h ^ 2 :=
  rfl

@[simp, grind =]
theorem uniform5Diff2Matrix_apply {K : Type*} [Field K] (h : K) (i j : Fin 5) :
    uniform5Diff2Matrix h i j =
      (match i with
        | 0 => ![(35 / 12 : K), -(26 / 3), 19 / 2, -(14 / 3), 11 / 12]
        | 1 => ![(11 / 12 : K), -(5 / 3), 1 / 2, 1 / 3, -(1 / 12)]
        | 2 => ![-(1 / 12 : K), 4 / 3, -(5 / 2), 4 / 3, -(1 / 12)]
        | 3 => ![-(1 / 12 : K), 1 / 3, 1 / 2, -(5 / 3), 11 / 12]
        | 4 => ![(11 / 12 : K), -(14 / 3), 19 / 2, -(26 / 3), 35 / 12]) j / h ^ 2 :=
  rfl

private theorem derivative_two_X_pow {K : Type*} [CommSemiring K] (m : ℕ) (y : K) :
    (Polynomial.derivative^[2] (Polynomial.X ^ m : K[X])).eval y =
      ((m : K) * ((m - 1 : ℕ) : K)) * y ^ (m - 2) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.derivative_X_pow,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  simp [mul_assoc, Nat.sub_sub]

private theorem fornbergDiffMatrix_uniform5_two_unit {K : Type*} [Field K] [CharZero K] :
    fornbergDiffMatrix (uniform5Nodes (0 : K) 1) 2 = uniform5Diff2Matrix (1 : K) := by
  refine (eq_fornbergDiffMatrix_of_mulVec_pow
    (injective_uniform5Nodes (0 : K) one_ne_zero) 2 ?_).symm
  intro m hm i
  rw [Fintype.card_fin] at hm
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five, derivative_two_X_pow]
  interval_cases m <;> fin_cases i <;>
    simp [uniform5Nodes_apply, uniform5Diff2Matrix_apply] <;> ring

/-- **Closed-form 5-node second-derivative Fornberg matrix**: on `uniform5Nodes x₀ h` (`h ≠ 0`),
`fornbergDiffMatrix (uniform5Nodes x₀ h) 2 = uniform5Diff2Matrix h`. -/
theorem fornbergDiffMatrix_uniform5_two {K : Type*} [Field K] [CharZero K] (x₀ : K) {h : K}
    (hh : h ≠ 0) :
    fornbergDiffMatrix (uniform5Nodes x₀ h) 2 = uniform5Diff2Matrix h := by
  have hnodes : uniform5Nodes x₀ h = fun i ↦ (h • uniform5Nodes (0 : K) 1) i + x₀ := by
    ext i
    simp [uniform5Nodes_apply, Pi.smul_apply, smul_eq_mul, add_comm, mul_comm]
  have hx_smul : Function.Injective (h • uniform5Nodes (0 : K) 1) := fun i j hij ↦
    injective_uniform5Nodes (0 : K) one_ne_zero (mul_left_cancel₀ hh hij)
  rw [hnodes, fornbergDiffMatrix_add_const hx_smul x₀ 2,
    fornbergDiffMatrix_smul (injective_uniform5Nodes (0 : K) one_ne_zero) hh 2,
    fornbergDiffMatrix_uniform5_two_unit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, uniform5Diff2Matrix_apply, div_eq_mul_inv, inv_pow,
      mul_comm]

/-- Sharp nilpotency of the five-node second-derivative matrix: `(uniform5Diff2Matrix h) ^ 3 = 0`.
-/
theorem uniform5Diff2Matrix_cube {K : Type*} [Field K] [CharZero K] (h : K) :
    uniform5Diff2Matrix h ^ 3 = 0 := by
  by_cases hh : h = 0
  · subst hh
    have hzero : uniform5Diff2Matrix (0 : K) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uniform5Diff2Matrix_apply]
    simp [hzero]
  · rw [← fornbergDiffMatrix_uniform5_two (0 : K) hh,
      ← fornbergDiffMatrix_one_pow (injective_uniform5Nodes (0 : K) hh) 2, ← pow_mul,
      fornbergDiffMatrix_one_pow (injective_uniform5Nodes (0 : K) hh),
      fornbergDiffMatrix_eq_zero_of_card_le (injective_uniform5Nodes (0 : K) hh) (by simp)]

/-- **Exact 5-node diffusive propagator on the centered row (`i = 2`)**: for `h ≠ 0` and diffusion
number `μ`, the centered row of
`NormedSpace.exp ((μ * h ^ 2) • fornbergDiffMatrix (uniform5Nodes x₀ h) 2)` equals
`(-μ/12 + μ^2/2, 4μ/3 - 2μ^2, 1 - 5μ/2 + 3μ^2, 4μ/3 - 2μ^2, -μ/12 + μ^2/2)`. -/
theorem exp_diffusion_uniform5_row2 {𝕜 : Type*} [RCLike 𝕜] (x₀ : 𝕜) {h : 𝕜} (hh : h ≠ 0)
    (μ : 𝕜) (j : Fin 5) :
    NormedSpace.exp ((μ * h ^ 2) • fornbergDiffMatrix (uniform5Nodes x₀ h) 2) 2 j =
      match j with
      | 0 => -(μ / 12) + μ ^ 2 / 2
      | 1 => 4 * μ / 3 - 2 * μ ^ 2
      | 2 => 1 - 5 * μ / 2 + 3 * μ ^ 2
      | 3 => 4 * μ / 3 - 2 * μ ^ 2
      | 4 => -(μ / 12) + μ ^ 2 / 2 := by
  rw [fornbergDiffMatrix_uniform5_two x₀ hh]
  have hpow : ((μ * h ^ 2) • uniform5Diff2Matrix h) ^ 3 = 0 := by
    rw [smul_pow, uniform5Diff2Matrix_cube, smul_zero]
  rw [IsNilpotent.normedSpace_exp_eq_exp ⟨3, hpow⟩, IsNilpotent.exp_eq_sum hpow,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_smul, pow_one, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
    smul_eq_mul, sq, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases j <;> simp [uniform5Diff2Matrix_apply] <;> field_simp [hh] <;> ring

end UniformStencils

end NumericalAnalysis
