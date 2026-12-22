module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Finite-Support Markov Contraction, Subset Row Submatrices, and Row-Block Gram Operators

For real linear systems `A x ≈ b` (`A : Matrix m n ℝ`) over finite-dimensional Euclidean spaces,
this module develops two foundational components under standard Lean axioms:

1. **Finite-support `PMF` Markov iteration and Lyapunov contraction** (`PMF.iterBind`,
   `PMF.integral_bind_of_support_finite`, `PMF.integral_iterBind_le_pow`,
   `PMF.integral_iterBind_le_pow_add_div`): `k`-step monadic Markov transition laws, support
   finiteness, Bochner expectation chain rules, geometric contraction `ρ ^ k * V x₀`, and affine
   contraction with asymptotic horizon `ρ ^ k * V x₀ + c / (1 - ρ)`.
2. **Row vectors, unit-norm rows, subset row submatrices, and row-block Gram operators**
   (`Matrix.rowLp`, `Matrix.frobLp`, `Matrix.HasUnitNormRows`, `Matrix.finsetRowSubmatrix`,
   `Matrix.rowBlockGramLin`): Euclidean action formulas, Courant–Fischer singular-value
   monotonicity, equivalence with `Matrix.rowSubmatrix` along `Finset.orderEmbOfFin`, row-coherence
   and dual row-combination bounds, and quadratic and spectral norm contractions of `I - γ G_τ`.

## Main declarations

- `PMF.iterBind`, `PMF.support_finite_iterBind`, `PMF.integral_bind_of_support_finite`,
  `PMF.integral_map_of_support_finite`, `PMF.integral_iterBind_le_pow`,
  `PMF.integral_iterBind_le_pow_add_geom`, `PMF.integral_iterBind_le_pow_add_div`.
- `Matrix.rowLp`, `Matrix.frobLp`, `Matrix.toEuclideanLin_apply_eq_inner_rowLp`,
  `Matrix.toEuclideanLin_transpose_apply_eq_sum_smul_rowLp`, `Matrix.HasUnitNormRows`,
  `Matrix.finsetRowSubmatrix`, `Matrix.opNorm_finsetRowSubmatrix_mono`,
  `Matrix.opNorm_finsetRowSubmatrix_le`, `Matrix.minSingularValue_finsetRowSubmatrix_mono`,
  `Matrix.opNorm_rowSubmatrix_orderEmbOfFin_eq`,
  `Matrix.minSingularValue_rowSubmatrix_orderEmbOfFin_eq`, `Matrix.sum_abs_inner_rowLp_le`,
  `Matrix.sum_abs_inner_rowLp_le_opNorm`, `Matrix.norm_sum_smul_rowLp_sq_le`,
  `Matrix.norm_sum_smul_rowLp_sq_le_opNorm`, `Matrix.norm_sum_rowLp_sq_le`,
  `Matrix.rowBlockGramLin`, `Matrix.norm_sub_smul_rowBlockGramLin_sq_le`,
  `Matrix.norm_sub_smul_rowBlockGramLin_le`.

## References

* Lu Cheng, Benjamin Jarman, Deanna Needell, Elizaveta Rebrova, *On Block Accelerations of
  Quantile Randomized Kaczmarz for Corrupted Systems of Linear Equations*, arXiv:2206.12554
  (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Finite-support `PMF` Markov iteration and Lyapunov contraction -/

namespace PMF

open MeasureTheory
open scoped ENNReal

/-- The `k`-step iterated discrete Markov transition law starting from `x₀ : α` under `K`. -/
noncomputable def iterBind {α : Type*} (K : α → PMF α) (x₀ : α) : ℕ → PMF α
  | 0 => PMF.pure x₀
  | k + 1 => (iterBind K x₀ k).bind K

/-- At `k = 0`, `PMF.iterBind` is the Dirac mass `PMF.pure x₀`. -/
@[simp, grind =] theorem iterBind_zero {α : Type*} (K : α → PMF α) (x₀ : α) :
    iterBind K x₀ 0 = PMF.pure x₀ := by rfl

/-- One-step recursion `iterBind K x₀ (k + 1) = (iterBind K x₀ k).bind K`. -/
@[simp, grind =] theorem iterBind_succ {α : Type*} (K : α → PMF α) (x₀ : α) (k : ℕ) :
    iterBind K x₀ (k + 1) = (iterBind K x₀ k).bind K := by rfl

/-- If `p : PMF α` and every `K x` have finite support, then `p.bind K` has finite support. -/
theorem support_finite_bind_of_support_finite {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    {K : α → PMF β} (hK : ∀ x, (K x).support.Finite) : (p.bind K).support.Finite := by
  rw [PMF.support_bind]; exact hp.biUnion fun x _ ↦ hK x

/-- If every `K x` has finite support, then `iterBind K x₀ k` has finite support for all `k`. -/
theorem support_finite_iterBind {α : Type*} {K : α → PMF α} (hK : ∀ x, (K x).support.Finite)
    (x₀ : α) : ∀ k : ℕ, (iterBind K x₀ k).support.Finite
  | 0 => by simp
  | k + 1 => support_finite_bind_of_support_finite (support_finite_iterBind hK x₀ k) hK

/-- **Bochner expectation chain rule for finitely supported `PMF.bind`**. -/
theorem integral_bind_of_support_finite {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : PMF α} (hp : p.support.Finite)
    {K : α → PMF β} (hK : ∀ x, (K x).support.Finite) (f : β → E) :
    ∫ y, f y ∂(p.bind K).toMeasure = ∫ x, (∫ y, f y ∂(K x).toMeasure) ∂p.toMeasure := by
  classical
  have hbind : (p.bind K).support.Finite := support_finite_bind_of_support_finite hp hK
  rw [integral_toMeasure_eq_sum_of_support_finite hbind,
    integral_toMeasure_eq_sum_of_support_finite hp]
  have hy_eq (y : β) : ((p.bind K) y).toReal • f y =
      ∑ x ∈ hp.toFinset, (p x).toReal • ((K x y).toReal • f y) := by
    have htsum : (p.bind K) y = ∑ x ∈ hp.toFinset, p x * K x y := by
      rw [PMF.bind_apply]; refine tsum_eq_sum fun x hx ↦ ?_
      simp [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)]
    rw [htsum, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
      ((K x).apply_ne_top y)), Finset.sum_smul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, mul_smul]
  simp_rw [hy_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_toMeasure_eq_sum_of_support_finite (hK x), ← Finset.smul_sum]; congr 1
  refine (Finset.sum_subset (fun y hy ↦ hbind.mem_toFinset.mpr ((PMF.mem_support_bind_iff p K y).mpr
    ⟨x, hp.mem_toFinset.mp hx, (hK x).mem_toFinset.mp hy⟩)) fun y _ hy ↦ ?_).symm
  simp [((K x).apply_eq_zero_iff y).mpr fun hm ↦ hy ((hK x).mem_toFinset.mpr hm)]

/-- **Bochner expectation pushforward rule for finitely supported `PMF.map`**. -/
theorem integral_map_of_support_finite {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : PMF α} (hp : p.support.Finite)
    (g : α → β) (f : β → E) :
    ∫ y, f y ∂(p.map g).toMeasure = ∫ x, f (g x) ∂p.toMeasure := by
  have hmap : p.map g = p.bind (fun x ↦ PMF.pure (g x)) := rfl
  rw [hmap, integral_bind_of_support_finite hp (fun _ ↦ by simp)]; simp [PMF.toMeasure_pure]

private lemma integral_mono_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : PMF α} (hp : p.support.Finite) {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : ∫ x, f x ∂p.toMeasure ≤ ∫ x, g x ∂p.toMeasure := by
  classical
  rw [integral_toMeasure_eq_sum_of_support_finite hp,
    integral_toMeasure_eq_sum_of_support_finite hp]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) ENNReal.toReal_nonneg

/-- **Geometric Lyapunov contraction for `PMF.iterBind`**. -/
theorem integral_iterBind_le_pow {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {K : α → PMF α} (hK : ∀ x, (K x).support.Finite) {V : α → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ x, ∫ y, V y ∂(K x).toMeasure ≤ ρ * V x) (x₀ : α) (k : ℕ) :
    ∫ y, V y ∂(iterBind K x₀ k).toMeasure ≤ ρ ^ k * V x₀ := by
  induction k with
  | zero => simp [PMF.toMeasure_pure]
  | succ k ih =>
    have hfin := support_finite_iterBind hK x₀ k
    rw [iterBind_succ, integral_bind_of_support_finite hfin hK]
    calc ∫ x, (∫ y, V y ∂(K x).toMeasure) ∂(iterBind K x₀ k).toMeasure
        ≤ ∫ x, (ρ * V x) ∂(iterBind K x₀ k).toMeasure := integral_mono_of_support_finite hfin hstep
      _ = ρ * ∫ x, V x ∂(iterBind K x₀ k).toMeasure := integral_const_mul ρ V
      _ ≤ ρ * (ρ ^ k * V x₀) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * V x₀ := by rw [pow_succ', mul_assoc]

/-- **Exact finite-step affine Lyapunov bound for `PMF.iterBind`**. -/
theorem integral_iterBind_le_pow_add_geom {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : α → PMF α} (hK : ∀ x, (K x).support.Finite) {V : α → ℝ}
    {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ x, ∫ y, V y ∂(K x).toMeasure ≤ ρ * V x + c) (x₀ : α) (k : ℕ) :
    ∫ y, V y ∂(iterBind K x₀ k).toMeasure ≤ ρ ^ k * V x₀ + c * (1 - ρ ^ k) / (1 - ρ) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  induction k with
  | zero => simp [PMF.toMeasure_pure]
  | succ k ih =>
    have hfin := support_finite_iterBind hK x₀ k
    have hintV := (iterBind K x₀ k).integrable_toMeasure_of_support_finite hfin V
    rw [iterBind_succ, integral_bind_of_support_finite hfin hK]
    calc ∫ x, (∫ y, V y ∂(K x).toMeasure) ∂(iterBind K x₀ k).toMeasure
        ≤ ∫ x, (ρ * V x + c) ∂(iterBind K x₀ k).toMeasure :=
          integral_mono_of_support_finite hfin hstep
      _ = ρ * (∫ x, V x ∂(iterBind K x₀ k).toMeasure) + c := by
          rw [integral_add (hintV.const_mul ρ) (integrable_const c), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ ρ * (ρ ^ k * V x₀ + c * (1 - ρ ^ k) / (1 - ρ)) + c :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hρ) c
      _ = ρ ^ (k + 1) * V x₀ + c * (1 - ρ ^ (k + 1)) / (1 - ρ) := by field_simp [h1ρ]; ring

/-- **Affine Lyapunov contraction with convergence horizon `ρ ^ k * V x₀ + c / (1 - ρ)`**. -/
theorem integral_iterBind_le_pow_add_div {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : α → PMF α} (hK : ∀ x, (K x).support.Finite) {V : α → ℝ}
    {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c)
    (hstep : ∀ x, ∫ y, V y ∂(K x).toMeasure ≤ ρ * V x + c) (x₀ : α) (k : ℕ) :
    ∫ y, V y ∂(iterBind K x₀ k).toMeasure ≤ ρ ^ k * V x₀ + c / (1 - ρ) :=
  (integral_iterBind_le_pow_add_geom hK hρ hρ1 hstep x₀ k).trans <| add_le_add_right
    (div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hρ k]) (sub_pos.mpr hρ1).le) _

end PMF

/-! ### Row vectors, unit-norm rows, row submatrices, coherence, and row-block Gram operators -/

namespace Matrix

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

variable {m n : Type*}

section RowVectorsAndUnitRows

/-- The `i`-th row of `A : Matrix m n ℝ` viewed in `EuclideanSpace ℝ n`. -/
def rowLp (A : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n := WithLp.toLp 2 (A i)

/-- Definitional expansion of `Matrix.rowLp`. -/
theorem rowLp_def (A : Matrix m n ℝ) (i : m) :
    A.rowLp i = WithLp.toLp 2 (A i) := by rfl

/-- Coordinate evaluation of `A.rowLp i`. -/
@[simp, grind =] theorem rowLp_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    A.rowLp i j = A i j := by rfl

/-- Squared Euclidean norm of `A.rowLp i` as `∑ j, (A i j) ^ 2`. -/
theorem norm_rowLp_sq [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ‖A.rowLp i‖ ^ 2 = ∑ j : n, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [rowLp, Real.norm_eq_abs]

/-- Frobenius norm `√(∑ i, ∑ j, (A i j) ^ 2)` of `A : Matrix m n ℝ`, collision-free alongside
`Matrix.Norms.L2Operator`. -/
noncomputable def frobLp [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

/-- Definitional expansion of `Matrix.frobLp`. -/
theorem frobLp_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobLp = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by rfl

/-- `Matrix.frobLp` is nonnegative. -/
theorem frobLp_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.frobLp := Real.sqrt_nonneg _

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobLp_sq_eq_sum_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobLp ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm as the sum of squared row Euclidean norms. -/
theorem frobLp_sq_eq_sum_row_norm_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobLp ^ 2 = ∑ i : m, ‖A.rowLp i‖ ^ 2 :=
  (A.frobLp_sq_eq_sum_sq).trans
    (Finset.sum_congr rfl fun i _ ↦ (A.norm_rowLp_sq i).symm)

/-- Strict positivity characterization of `Matrix.frobLp`. -/
theorem frobLp_pos_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 < A.frobLp ↔ A ≠ 0 := by
  rw [frobLp_def, Real.sqrt_pos]
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ ?_⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ (i : m) (j : n), A i j ≠ 0 := by
    by_contra! hall; exact hne (Matrix.ext hall)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij⟩⟩

/-- Spectral norm is bounded above by `Matrix.frobLp`. -/
theorem opNorm_le_frobLp [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ≤ A.frobLp := by
  have h := (A.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).1
  simpa only [frobLp_def, Real.norm_eq_abs, sq_abs] using h

private lemma norm_toEuclideanLin_le_l2OpNorm_mul {m' : Type*} [Fintype m'] [Fintype n]
    [DecidableEq n] (B : Matrix m' n ℝ) (v : EuclideanSpace ℝ n) :
    ‖B.toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖ := B.l2_opNorm_mulVec v

/-- Entrywise evaluation of `A.toEuclideanLin x` as `⟪A.rowLp i, x⟫_ℝ`. -/
theorem toEuclideanLin_apply_eq_inner_rowLp [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x) i = ⟪A.rowLp i, x⟫_ℝ := by
  change (A *ᵥ x.ofLp) i = ⟪A.rowLp i, x⟫_ℝ
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- Action of `Aᵀ.toEuclideanLin` as a linear combination of the row vectors `A.rowLp i`. -/
theorem toEuclideanLin_transpose_apply_eq_sum_smul_rowLp [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    Aᵀ.toEuclideanLin y = ∑ i : m, y i • A.rowLp i := by
  apply WithLp.ofLp_injective 2; ext j
  change (Aᵀ *ᵥ y.ofLp) j = (∑ i : m, y.ofLp i • A.rowLp i).ofLp j
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Predicate asserting that every row vector `A.rowLp i` has unit Euclidean norm. -/
def HasUnitNormRows [Fintype n] (A : Matrix m n ℝ) : Prop := ∀ i : m, ‖A.rowLp i‖ = 1

/-- Definitional expansion of `Matrix.HasUnitNormRows`. -/
theorem hasUnitNormRows_def [Fintype n] (A : Matrix m n ℝ) :
    A.HasUnitNormRows ↔ ∀ i : m, ‖A.rowLp i‖ = 1 := by rfl

/-- Characterization of `Matrix.HasUnitNormRows`. -/
@[simp, grind =] theorem hasUnitNormRows_iff [Fintype n] {A : Matrix m n ℝ} :
    A.HasUnitNormRows ↔ ∀ i : m, ‖A.rowLp i‖ = 1 := by rfl

/-- Every row of a matrix satisfying `Matrix.HasUnitNormRows` is nonzero. -/
theorem HasUnitNormRows.rowLp_ne_zero [Fintype n] {A : Matrix m n ℝ} (h : A.HasUnitNormRows)
    (i : m) : A.rowLp i ≠ 0 := by intro h0; have h1 : ‖A.rowLp i‖ = 1 := h i; simp [h0] at h1

/-- If `A : Matrix m n ℝ` has unit-norm rows, then `A.frobLp ^ 2 = Fintype.card m`. -/
theorem HasUnitNormRows.frobLp_sq [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (h : A.HasUnitNormRows) : A.frobLp ^ 2 = Fintype.card m := by
  have h1 := hasUnitNormRows_iff.mp h; rw [frobLp_sq_eq_sum_row_norm_sq]; simp [h1]

/-- On a nonempty row index set `m`, any matrix satisfying `Matrix.HasUnitNormRows` is nonzero. -/
theorem HasUnitNormRows.ne_zero [Nonempty m] [Fintype n] {A : Matrix m n ℝ}
    (h : A.HasUnitNormRows) : A ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact fun hA0 ↦ h.rowLp_ne_zero i₀ (WithLp.ofLp_injective 2 <| funext fun j ↦ by simp [hA0])

end RowVectorsAndUnitRows

section FinsetRowSubmatrix

/-- Row submatrix $A_{\tau, :} \in M_{\tau \times n}(\mathbb{R})$ restricted to `τ : Finset m`. -/
def finsetRowSubmatrix (A : Matrix m n ℝ) (τ : Finset m) : Matrix τ n ℝ :=
  A.submatrix Subtype.val id

/-- Definitional expansion of `Matrix.finsetRowSubmatrix`. -/
theorem finsetRowSubmatrix_def (A : Matrix m n ℝ) (τ : Finset m) :
    A.finsetRowSubmatrix τ = A.submatrix Subtype.val id := by rfl

/-- Entrywise evaluation of `Matrix.finsetRowSubmatrix`. -/
@[simp, grind =] theorem finsetRowSubmatrix_apply (A : Matrix m n ℝ) (τ : Finset m) (i : τ)
    (j : n) : A.finsetRowSubmatrix τ i j = A i.val j := by rfl

/-- Row vector of `A.finsetRowSubmatrix τ` at `i : τ` equals `A.rowLp i.1`. -/
@[simp, grind =] theorem rowLp_finsetRowSubmatrix (A : Matrix m n ℝ) (τ : Finset m) (i : τ) :
    (A.finsetRowSubmatrix τ).rowLp i = A.rowLp i.val :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp

/-- Squared Euclidean norm of `(A.finsetRowSubmatrix τ).toEuclideanLin x`. -/
theorem norm_finsetRowSubmatrix_toEuclideanLin_sq [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    ‖(A.finsetRowSubmatrix τ).toEuclideanLin x‖ ^ 2 = ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : τ) : ‖((A.finsetRowSubmatrix τ).toEuclideanLin x) i‖ ^ 2 =
      ⟪A.rowLp i.val, x⟫_ℝ ^ 2 := by
    rw [toEuclideanLin_apply_eq_inner_rowLp, rowLp_finsetRowSubmatrix, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]; exact Finset.sum_coe_sort τ fun i ↦ ⟪A.rowLp i, x⟫_ℝ ^ 2

private lemma norm_finsetRowSubmatrix_toEuclideanLin_mono [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {τ₁ τ₂ : Finset m} (hτ : τ₁ ⊆ τ₂) (x : EuclideanSpace ℝ n) :
    ‖(A.finsetRowSubmatrix τ₁).toEuclideanLin x‖ ≤
      ‖(A.finsetRowSubmatrix τ₂).toEuclideanLin x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_finsetRowSubmatrix_toEuclideanLin_sq, norm_finsetRowSubmatrix_toEuclideanLin_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hτ fun _ _ _ ↦ sq_nonneg _

private lemma norm_finsetRowSubmatrix_toEuclideanLin_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) :
    ‖(A.finsetRowSubmatrix τ).toEuclideanLin x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_finsetRowSubmatrix_toEuclideanLin_sq, EuclideanSpace.norm_sq_eq]
  have hall : ∑ i : m, ‖(A.toEuclideanLin x) i‖ ^ 2 = ∑ i ∈ Finset.univ, ⟪A.rowLp i, x⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
  rw [hall]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ τ) fun _ _ _ ↦
    sq_nonneg _

/-- Monotonicity of every singular value of `A.finsetRowSubmatrix τ` under subset inclusion. -/
theorem singularValues_finsetRowSubmatrix_mono [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {τ₁ τ₂ : Finset m} (hτ : τ₁ ⊆ τ₂) (q : ℕ) :
    (A.finsetRowSubmatrix τ₁).toEuclideanLin.singularValues q ≤
      (A.finsetRowSubmatrix τ₂).toEuclideanLin.singularValues q := by
  simpa only [one_mul] using LinearMap.singularValues_le_mul_of_norm_apply_le (c := 1)
    (fun x ↦ by simpa only [one_mul] using A.norm_finsetRowSubmatrix_toEuclideanLin_mono hτ x) q

/-- Monotonicity of the Euclidean spectral norm `‖A.finsetRowSubmatrix τ‖` under `τ₁ ⊆ τ₂`. -/
theorem opNorm_finsetRowSubmatrix_mono [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {τ₁ τ₂ : Finset m} (hτ : τ₁ ⊆ τ₂) :
    ‖A.finsetRowSubmatrix τ₁‖ ≤ ‖A.finsetRowSubmatrix τ₂‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  exact A.singularValues_finsetRowSubmatrix_mono hτ 0

/-- Every subset row submatrix has Euclidean spectral norm at most `‖A‖`. -/
theorem opNorm_finsetRowSubmatrix_le [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) : ‖A.finsetRowSubmatrix τ‖ ≤ ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  simpa only [one_mul] using LinearMap.singularValues_le_mul_of_norm_apply_le (c := 1)
    (fun x ↦ by simpa only [one_mul] using A.norm_finsetRowSubmatrix_toEuclideanLin_le τ x) 0

/-- Monotonicity of `Matrix.minSingularValue` on `A.finsetRowSubmatrix τ` under `τ₁ ⊆ τ₂`. -/
theorem minSingularValue_finsetRowSubmatrix_mono [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {τ₁ τ₂ : Finset m} (hτ : τ₁ ⊆ τ₂) :
    (A.finsetRowSubmatrix τ₁).minSingularValue ≤ (A.finsetRowSubmatrix τ₂).minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def]
  exact A.singularValues_finsetRowSubmatrix_mono hτ (Fintype.card n - 1)

private lemma singularValues_rowSubmatrix_orderEmbOfFin_eq [LinearOrder m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (τ : Finset m) {s : ℕ} (hs : τ.card = s) :
    (A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding).toEuclideanLin.singularValues =
      (A.finsetRowSubmatrix τ).toEuclideanLin.singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, norm_finsetRowSubmatrix_toEuclideanLin_sq,
    ← Finset.sum_coe_sort τ]
  let e : Fin s ≃ τ := (τ.orderIsoOfFin hs).toEquiv
  refine Fintype.sum_equiv e _ (fun i : τ ↦ ⟪A.rowLp i.val, x⟫_ℝ ^ 2) fun j ↦ ?_
  have hrow : (A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding).rowLp j = A.rowLp (e j).val :=
    WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [e]
  rw [toEuclideanLin_apply_eq_inner_rowLp, hrow, Real.norm_eq_abs, sq_abs]

/-- Under `[LinearOrder m]`, `A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding` has the same
Euclidean spectral norm as `A.finsetRowSubmatrix τ`. -/
theorem opNorm_rowSubmatrix_orderEmbOfFin_eq [LinearOrder m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : Finset m) {s : ℕ} (hs : τ.card = s) :
    ‖A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding‖ = ‖A.finsetRowSubmatrix τ‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
    A.singularValues_rowSubmatrix_orderEmbOfFin_eq τ hs]

/-- Under `[LinearOrder m]`, `A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding` has the same
`Matrix.minSingularValue` as `A.finsetRowSubmatrix τ`. -/
theorem minSingularValue_rowSubmatrix_orderEmbOfFin_eq [LinearOrder m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : Finset m) {s : ℕ} (hs : τ.card = s) :
    (A.rowSubmatrix (τ.orderEmbOfFin hs).toEmbedding).minSingularValue =
      (A.finsetRowSubmatrix τ).minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def,
    A.singularValues_rowSubmatrix_orderEmbOfFin_eq τ hs]

end FinsetRowSubmatrix

section RowCoherenceAndGram

/-- **Row-block coherence bound**:
`∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤ ‖A.finsetRowSubmatrix τ‖ * Real.sqrt (τ.card : ℝ) * ‖x‖`. -/
theorem sum_abs_inner_rowLp_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) :
    ∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤
      ‖A.finsetRowSubmatrix τ‖ * Real.sqrt (τ.card : ℝ) * ‖x‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp ?_
  calc (∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ|) ^ 2
      = (∑ i ∈ τ, |⟪A.rowLp i, x⟫_ℝ| * 1) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_one]
    _ ≤ (∑ i ∈ τ, |⟪A.rowLp i, x⟫_ℝ| ^ 2) * ∑ _i ∈ τ, (1 : ℝ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq τ _ _
    _ = ‖(A.finsetRowSubmatrix τ).toEuclideanLin x‖ ^ 2 * (τ.card : ℝ) := by
          simp_rw [sq_abs]; rw [← norm_finsetRowSubmatrix_toEuclideanLin_sq]; simp
    _ ≤ (‖A.finsetRowSubmatrix τ‖ * ‖x‖) ^ 2 * (τ.card : ℝ) := by
          gcongr
          exact norm_toEuclideanLin_le_l2OpNorm_mul (A.finsetRowSubmatrix τ) x
    _ = (‖A.finsetRowSubmatrix τ‖ * Real.sqrt (τ.card : ℝ) * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Global spectral-norm row-coherence bound:
`∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤ ‖A‖ * Real.sqrt (τ.card : ℝ) * ‖x‖`. -/
theorem sum_abs_inner_rowLp_le_opNorm [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    ∑ i ∈ τ, |⟪x, A.rowLp i⟫_ℝ| ≤ ‖A‖ * Real.sqrt (τ.card : ℝ) * ‖x‖ :=
  (A.sum_abs_inner_rowLp_le τ x).trans <| by gcongr; exact A.opNorm_finsetRowSubmatrix_le τ

/-- **Dual row-combination norm bound**:
`‖∑ i ∈ τ, c i • A.rowLp i‖ ^ 2 ≤ ‖A.finsetRowSubmatrix τ‖ ^ 2 * ∑ i ∈ τ, (c i) ^ 2`. -/
theorem norm_sum_smul_rowLp_sq_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (τ : Finset m)
    (c : m → ℝ) :
    ‖∑ i ∈ τ, c i • A.rowLp i‖ ^ 2 ≤ ‖A.finsetRowSubmatrix τ‖ ^ 2 * ∑ i ∈ τ, (c i) ^ 2 := by
  set v : EuclideanSpace ℝ n := ∑ i ∈ τ, c i • A.rowLp i
  rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
  · rw [hv0, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hinner : ‖v‖ ^ 2 = ∑ i ∈ τ, c i * ⟪A.rowLp i, v⟫_ℝ := by
      calc ‖v‖ ^ 2 = ⟪∑ i ∈ τ, c i • A.rowLp i, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
        _ = ∑ i ∈ τ, c i * ⟪A.rowLp i, v⟫_ℝ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    have hfour : (‖v‖ ^ 2) ^ 2 ≤ (‖A.finsetRowSubmatrix τ‖ ^ 2 * ∑ i ∈ τ, (c i) ^ 2) * ‖v‖ ^ 2 :=
      calc (‖v‖ ^ 2) ^ 2 = (∑ i ∈ τ, c i * ⟪A.rowLp i, v⟫_ℝ) ^ 2 := by rw [hinner]
        _ ≤ (∑ i ∈ τ, (c i) ^ 2) * ∑ i ∈ τ, ⟪A.rowLp i, v⟫_ℝ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq τ _ _
        _ = (∑ i ∈ τ, (c i) ^ 2) * ‖(A.finsetRowSubmatrix τ).toEuclideanLin v‖ ^ 2 := by
              rw [norm_finsetRowSubmatrix_toEuclideanLin_sq]
        _ ≤ (∑ i ∈ τ, (c i) ^ 2) * (‖A.finsetRowSubmatrix τ‖ * ‖v‖) ^ 2 := by
              gcongr
              exact norm_toEuclideanLin_le_l2OpNorm_mul (A.finsetRowSubmatrix τ) v
        _ = (‖A.finsetRowSubmatrix τ‖ ^ 2 * ∑ i ∈ τ, (c i) ^ 2) * ‖v‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right (by simpa only [sq] using hfour) (sq_pos_of_ne_zero hv_ne)

/-- Global spectral-norm bound on linear combinations of rows in `τ`. -/
theorem norm_sum_smul_rowLp_sq_le_opNorm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (τ : Finset m) (c : m → ℝ) :
    ‖∑ i ∈ τ, c i • A.rowLp i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i ∈ τ, (c i) ^ 2 :=
  (A.norm_sum_smul_rowLp_sq_le τ c).trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_finsetRowSubmatrix_le τ) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Euclidean norm bound `‖∑ i ∈ τ, A.rowLp i‖ ^ 2 ≤ ‖A‖ ^ 2 * (τ.card : ℝ)`. -/
theorem norm_sum_rowLp_sq_le [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) : ‖∑ i ∈ τ, A.rowLp i‖ ^ 2 ≤ ‖A‖ ^ 2 * (τ.card : ℝ) := by
  simpa using A.norm_sum_smul_rowLp_sq_le_opNorm τ (fun _ ↦ 1)

/-- Symmetric *row-block Gram linear operator* $G_{\tau}(x) = \sum_{i \in \tau} \langle a_i, x
\rangle a_i$ on `EuclideanSpace ℝ n`. -/
noncomputable def rowBlockGramLin [Fintype n] (A : Matrix m n ℝ) (τ : Finset m) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun x := ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ • A.rowLp i
  map_add' x y := by simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [inner_smul_right, mul_smul, Finset.smul_sum]

/-- Definitional expansion of `Matrix.rowBlockGramLin`. -/
theorem rowBlockGramLin_def [Fintype n] (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : A.rowBlockGramLin τ x = ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ • A.rowLp i :=
  by rfl

/-- Evaluation of `Matrix.rowBlockGramLin` at `x : EuclideanSpace ℝ n`. -/
@[simp, grind =] theorem rowBlockGramLin_apply [Fintype n] (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : A.rowBlockGramLin τ x = ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ • A.rowLp i :=
  by rfl

/-- `Matrix.rowBlockGramLin A τ` is symmetric with respect to the Euclidean inner product. -/
theorem isSymmetric_rowBlockGramLin [Fintype n] (A : Matrix m n ℝ) (τ : Finset m) :
    (A.rowBlockGramLin τ).IsSymmetric := fun x y ↦ by
  rw [rowBlockGramLin_apply, rowBlockGramLin_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm y (A.rowLp i),
      real_inner_comm x (A.rowLp i), mul_comm]

/-- Quadratic form identity `⟪A.rowBlockGramLin τ x, x⟫_ℝ = ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ ^ 2`. -/
theorem inner_rowBlockGramLin_self [Fintype n] (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : ⟪A.rowBlockGramLin τ x, x⟫_ℝ = ∑ i ∈ τ, ⟪A.rowLp i, x⟫_ℝ ^ 2 := by
  rw [rowBlockGramLin_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, sq]

/-- Quadratic form bridge `⟪A.rowBlockGramLin τ x, x⟫_ℝ = ‖(A.finsetRowSubmatrix τ) x‖ ^ 2`. -/
theorem inner_rowBlockGramLin_self_eq_norm_sq [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    ⟪A.rowBlockGramLin τ x, x⟫_ℝ = ‖(A.finsetRowSubmatrix τ).toEuclideanLin x‖ ^ 2 := by
  rw [inner_rowBlockGramLin_self, norm_finsetRowSubmatrix_toEuclideanLin_sq]

/-- Co-coercivity bound `‖A.rowBlockGramLin τ x‖ ^ 2 ≤ ‖A.finsetRowSubmatrix τ‖ ^ 2 * ⟪G_τ x, x⟫`.
-/
theorem norm_rowBlockGramLin_sq_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) :
    ‖A.rowBlockGramLin τ x‖ ^ 2 ≤ ‖A.finsetRowSubmatrix τ‖ ^ 2 * ⟪A.rowBlockGramLin τ x, x⟫_ℝ := by
  rw [inner_rowBlockGramLin_self, rowBlockGramLin_apply]
  exact A.norm_sum_smul_rowLp_sq_le τ (fun i ↦ ⟪A.rowLp i, x⟫_ℝ)

/-- **Quadratic contraction of `I - γ G_τ`**: if `0 ≤ γ`, `γ * M ≤ 2`,
`‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ M`, and `s ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2`, then
`‖e - γ • A.rowBlockGramLin τ e‖ ^ 2 ≤ (1 - (2 * γ - γ ^ 2 * M) * s) * ‖e‖ ^ 2`. -/
theorem norm_sub_smul_rowBlockGramLin_sq_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) {γ M s : ℝ} (hγ : 0 ≤ γ) (hγM : γ * M ≤ 2)
    (hM : ‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ M)
    (hs : s ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2) (e : EuclideanSpace ℝ n) :
    ‖e - γ • A.rowBlockGramLin τ e‖ ^ 2 ≤ (1 - (2 * γ - γ ^ 2 * M) * s) * ‖e‖ ^ 2 := by
  have hG_nn : 0 ≤ ⟪A.rowBlockGramLin τ e, e⟫_ℝ := by
    rw [inner_rowBlockGramLin_self_eq_norm_sq]; exact sq_nonneg _
  have hG_sq : ‖A.rowBlockGramLin τ e‖ ^ 2 ≤ M * ⟪A.rowBlockGramLin τ e, e⟫_ℝ :=
    (A.norm_rowBlockGramLin_sq_le τ e).trans (mul_le_mul_of_nonneg_right hM hG_nn)
  have hG_lb : s * ‖e‖ ^ 2 ≤ ⟪A.rowBlockGramLin τ e, e⟫_ℝ := by
    rw [inner_rowBlockGramLin_self_eq_norm_sq]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖e‖)).trans
      ((A.finsetRowSubmatrix τ).sq_minSingularValue_mul_norm_sq_le e)
  have hcoeff : 0 ≤ 2 * γ - γ ^ 2 * M := by
    rw [show 2 * γ - γ ^ 2 * M = γ * (2 - γ * M) by ring]; exact mul_nonneg hγ (sub_nonneg.mpr hγM)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_comm (A.rowBlockGramLin τ e) e]
  nlinarith

/-- **Spectral norm contraction of `I - γ G_τ`**: if `0 ≤ γ`, `‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ M`,
`s ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2`, and `γ * (M + s) ≤ 2`, then
`‖e - γ • A.rowBlockGramLin τ e‖ ≤ (1 - γ * s) * ‖e‖`. -/
theorem norm_sub_smul_rowBlockGramLin_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (τ : Finset m) {γ M s : ℝ} (hγ : 0 ≤ γ) (hM : ‖A.finsetRowSubmatrix τ‖ ^ 2 ≤ M)
    (hs : s ≤ (A.finsetRowSubmatrix τ).minSingularValue ^ 2) (hγMs : γ * (M + s) ≤ 2)
    (e : EuclideanSpace ℝ n) :
    ‖e - γ • A.rowBlockGramLin τ e‖ ≤ (1 - γ * s) * ‖e‖ := by
  by_cases hn : Nonempty n
  · set G := A.rowBlockGramLin τ
    have hsymm : G.IsSymmetric := A.isSymmetric_rowBlockGramLin τ
    let d := Module.finrank ℝ (EuclideanSpace ℝ n)
    have hd_pos : 0 < d := by
      change 0 < Module.finrank ℝ (EuclideanSpace ℝ n)
      rw [finrank_euclideanSpace]; exact Fintype.card_pos
    let v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ n) := hsymm.eigenvectorBasis rfl
    let lam : Fin d → ℝ := hsymm.eigenvalues rfl
    have hlam_bounds (j : Fin d) : |1 - γ * lam j| ≤ 1 - γ * s := by
      have hv_norm : ‖v j‖ = 1 := v.norm_eq_one j
      have heig : G (v j) = lam j • v j := hsymm.apply_eigenvectorBasis rfl j
      have hlam_eq : lam j = ‖(A.finsetRowSubmatrix τ).toEuclideanLin (v j)‖ ^ 2 := by
        have h1 : ⟪G (v j), v j⟫_ℝ = lam j := by
          rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
        rw [← h1, inner_rowBlockGramLin_self_eq_norm_sq]
      have hlam_lo : s ≤ lam j := by
        rw [hlam_eq]; have hlo := (A.finsetRowSubmatrix τ).sq_minSingularValue_mul_norm_sq_le (v j)
        rw [hv_norm, one_pow, mul_one] at hlo; exact hs.trans hlo
      have hlam_hi : lam j ≤ M := by
        rw [hlam_eq]
        have hhi : ‖(A.finsetRowSubmatrix τ).toEuclideanLin (v j)‖ ≤
            ‖A.finsetRowSubmatrix τ‖ * ‖v j‖ :=
          norm_toEuclideanLin_le_l2OpNorm_mul (A.finsetRowSubmatrix τ) (v j)
        rw [hv_norm, mul_one] at hhi; exact (pow_le_pow_left₀ (norm_nonneg _) hhi 2).trans hM
      rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
    have h1γs_nn : 0 ≤ 1 - γ * s := (abs_nonneg _).trans (hlam_bounds ⟨0, hd_pos⟩)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1γs_nn (norm_nonneg e))).mp ?_
    have hrepr_sub (j : Fin d) : v.repr (e - γ • G e) j = (1 - γ * lam j) * v.repr e j := by
      simp only [OrthonormalBasis.repr_apply_apply]
      rw [inner_sub_right, real_inner_smul_right, ← hsymm (v j) e,
        hsymm.apply_eigenvectorBasis rfl j, real_inner_smul_left]
      simp only [RCLike.ofReal_real_eq_id, id_eq, v, lam]; ring
    have hnorm_sub : ‖e - γ • G e‖ ^ 2 = ∑ j : Fin d, ((1 - γ * lam j) * v.repr e j) ^ 2 := by
      rw [← v.repr.norm_map (e - γ • G e), EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hrepr_sub j, Real.norm_eq_abs, sq_abs]
    have hnorm_e : ‖e‖ ^ 2 = ∑ j : Fin d, (v.repr e j) ^ 2 := by
      rw [← v.repr.norm_map e, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sub, mul_pow, hnorm_e, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      ((sq_abs (1 - γ * lam j)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hlam_bounds j) 2))
      (sq_nonneg _)
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp [Subsingleton.elim e 0]

end RowCoherenceAndGram

end Matrix
