module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.Basic

/-!
# Rectangular Stein Equations: Smith Iteration, Squared Smith Doubling, and Cayley / ADI

This module develops iterative solvers and rational Cayley / ADI transformations for rectangular
Stein matrix equations `X - A * X * B = C` and continuous-time Sylvester equations
`A * X + X * B = C`:

1. **Smith iteration, squared Smith doubling, and rectangular Stein series convergence**:
   `Matrix.smithIter`, `Matrix.smithPowSeq`, `Matrix.squaredSmithIter`, `Matrix.rectSteinSeries`,
   closed-form partial sums and residuals, quadratic doubling
   `squaredSmithIter A B C k = smithIter A B C (2 ^ k - 1)`, convergence and unique solvability
   under `A.IsSchurStable` and `B.IsSchurStable`, and explicit Frobenius error bounds when
   `‖A‖ * ‖B‖ < 1`.
2. **Cayley / ADI equivalence between Sylvester and Stein equations**:
   `Matrix.cayley_sylvester_identity`, `Matrix.cayleyLeft`, `Matrix.cayleyRight`,
   `Matrix.sylvester_iff_steinSubMap_cayley`, `Matrix.PosDef.isUnit_smul_one_add`,
   `Matrix.PosDef.isSchurStable_cayleyLeft`, `Matrix.PosDef.isSchurStable_cayleyRight`, and
   `Matrix.PosDef.existsUnique_sylvester_via_cayley`.

## Main declarations

* `Matrix.smithIter`, `Matrix.smithIter_eq_sum`, `Matrix.steinSubMap_smithIter`,
  `Matrix.smithPowSeq`, `Matrix.smithPowSeq_eq_pow`, `Matrix.squaredSmithIter`,
  `Matrix.squaredSmithIter_succ_smithPowSeq`, `Matrix.squaredSmithIter_eq_sum`,
  `Matrix.squaredSmithIter_eq_smithIter`, `Matrix.steinSubMap_squaredSmithIter`,
  `Matrix.rectSteinSeries`, `Matrix.IsSchurStable.summable_rectSteinSeries`,
  `Matrix.IsSchurStable.hasSum_rectSteinSeries`,
  `Matrix.IsSchurStable.steinSubMap_rectSteinSeries`,
  `Matrix.IsSchurStable.eq_rectSteinSeries_of_steinSubMap_eq`,
  `Matrix.IsSchurStable.existsUnique_steinSubMap`, `Matrix.IsSchurStable.tendsto_smithIter`,
  `Matrix.IsSchurStable.tendsto_squaredSmithIter`,
  `Matrix.summable_rectSteinSeries_of_norm_mul_lt`,
  `Matrix.steinSubMap_rectSteinSeries_of_norm_mul_lt`,
  `Matrix.existsUnique_steinSubMap_of_norm_mul_lt`, `Matrix.tendsto_smithIter_of_norm_mul_lt`,
  `Matrix.tendsto_squaredSmithIter_of_norm_mul_lt`,
  `Matrix.frobenius_norm_smithIter_sub_rectSteinSeries_le`,
  `Matrix.frobenius_norm_squaredSmithIter_sub_rectSteinSeries_le`.
* `Matrix.cayley_sylvester_identity`, `Matrix.cayleyLeft`, `Matrix.cayleyRight`,
  `Matrix.sylvester_iff_steinSubMap_cayley`, `Matrix.PosDef.isUnit_smul_one_add`,
  `Matrix.PosDef.isSchurStable_cayleyLeft`, `Matrix.PosDef.isSchurStable_cayleyRight`,
  `Matrix.PosDef.existsUnique_sylvester_via_cayley`.

## References

* Sebastian Esche, Martin Stoll, *Low-rank computation of the posterior mean in Multi-Output
  Gaussian Processes*, arXiv:2504.21527 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Kronecker MatrixOrder Topology

namespace Matrix

/-! ### 1. Smith iteration, squared Smith doubling, and rectangular Stein series -/

section SmithAlgebraic

variable {m n R : Type*} [Fintype m] [Fintype n]

section Semiring

variable [Semiring R]

/-- The **Smith iteration** `X_0 = C`, `X_{k+1} = A * X_k * B + C` for `X - A * X * B = C`. -/
def smithIter (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) : ℕ → Matrix m n R
  | 0 => C
  | k + 1 => A * smithIter A B C k * B + C

/-- Definitional recursion formula for `Matrix.smithIter`. -/
theorem smithIter_def (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    smithIter A B C k = match k with | 0 => C | k + 1 => A * smithIter A B C k * B + C := by
  cases k <;> rfl

@[simp, grind =]
theorem smithIter_zero (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) :
    smithIter A B C 0 = C := rfl

@[simp, grind =]
theorem smithIter_succ (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    smithIter A B C (k + 1) = A * smithIter A B C k * B + C := rfl

/-- Closed-form partial-sum formula for `Matrix.smithIter`. -/
theorem smithIter_eq_sum [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    smithIter A B C k = ∑ j ∈ Finset.range (k + 1), (A ^ j) * C * (B ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [smithIter_succ, ih, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_range_succ' _ (k + 1),
      pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (· + C) (Finset.sum_congr rfl fun j _ ↦ by
      rw [pow_succ' A j, pow_succ B j]; simp only [Matrix.mul_assoc])

/-- The **repeated matrix squaring sequence** `M_0 = M`, `M_{k+1} = M_k ^ 2`. -/
def smithPowSeq [DecidableEq m] (M : Matrix m m R) : ℕ → Matrix m m R
  | 0 => M
  | k + 1 => (smithPowSeq M k) ^ 2

/-- Definitional recursion formula for `Matrix.smithPowSeq`. -/
theorem smithPowSeq_def [DecidableEq m] (M : Matrix m m R) (k : ℕ) :
    smithPowSeq M k = match k with | 0 => M | k + 1 => (smithPowSeq M k) ^ 2 := by
  cases k <;> rfl

@[simp, grind =]
theorem smithPowSeq_zero [DecidableEq m] (M : Matrix m m R) : smithPowSeq M 0 = M := rfl

@[simp, grind =]
theorem smithPowSeq_succ [DecidableEq m] (M : Matrix m m R) (k : ℕ) :
    smithPowSeq M (k + 1) = (smithPowSeq M k) ^ 2 := rfl

/-- Closed-form dyadic power identity `smithPowSeq M k = M ^ (2 ^ k)`. -/
theorem smithPowSeq_eq_pow [DecidableEq m] (M : Matrix m m R) (k : ℕ) :
    smithPowSeq M k = M ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [smithPowSeq_succ, ih, ← pow_mul, pow_succ]

/-- The **squared Smith iteration** `Y_0 = C`, `Y_{k+1} = A ^ (2 ^ k) * Y_k * B ^ (2 ^ k) + Y_k`. -/
def squaredSmithIter [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) : ℕ → Matrix m n R
  | 0 => C
  | k + 1 => (A ^ (2 ^ k)) * squaredSmithIter A B C k * (B ^ (2 ^ k)) + squaredSmithIter A B C k

/-- Definitional recursion formula for `Matrix.squaredSmithIter`. -/
theorem squaredSmithIter_def [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    squaredSmithIter A B C k = match k with
      | 0 => C
      | k + 1 => (A ^ (2 ^ k)) * squaredSmithIter A B C k * (B ^ (2 ^ k)) +
          squaredSmithIter A B C k := by cases k <;> rfl

@[simp, grind =]
theorem squaredSmithIter_zero [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) :
    squaredSmithIter A B C 0 = C := rfl

@[simp, grind =]
theorem squaredSmithIter_succ [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    squaredSmithIter A B C (k + 1) =
      (A ^ (2 ^ k)) * squaredSmithIter A B C k * (B ^ (2 ^ k)) + squaredSmithIter A B C k := rfl

/-- Formulation of `Matrix.squaredSmithIter` via `smithPowSeq A k` and `smithPowSeq B k`. -/
theorem squaredSmithIter_succ_smithPowSeq [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    squaredSmithIter A B C (k + 1) =
      smithPowSeq A k * squaredSmithIter A B C k * smithPowSeq B k + squaredSmithIter A B C k := by
  rw [squaredSmithIter_succ, smithPowSeq_eq_pow, smithPowSeq_eq_pow]

/-- **Quadratic doubling partial-sum theorem**: `squaredSmithIter A B C k` sums the first `2 ^ k`
terms of the Neumann–Stein series. -/
theorem squaredSmithIter_eq_sum [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    squaredSmithIter A B C k = ∑ j ∈ Finset.range (2 ^ k), (A ^ j) * C * (B ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [squaredSmithIter_succ, ih, Matrix.mul_sum, Matrix.sum_mul, pow_succ,
      show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, Finset.sum_range_add, add_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pow_add A (2 ^ k) j, show B ^ (2 ^ k + j) = B ^ j * B ^ (2 ^ k) by
      rw [Nat.add_comm, pow_add]]
    simp only [Matrix.mul_assoc]

/-- **Quadratic doubling identity**: `squaredSmithIter A B C k = smithIter A B C (2 ^ k - 1)`. -/
theorem squaredSmithIter_eq_smithIter [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    squaredSmithIter A B C k = smithIter A B C (2 ^ k - 1) := by
  rw [squaredSmithIter_eq_sum, smithIter_eq_sum,
    Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide))]

end Semiring

section CommRing

variable [CommRing R] [DecidableEq m] [DecidableEq n]

/-- Telescoping rectangular Stein identity for positive-length partial sums. -/
theorem steinSubMap_sum_range_succ (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R)
    (k : ℕ) :
    steinSubMap A B (∑ j ∈ Finset.range (k + 1), (A ^ j) * C * (B ^ j)) =
      C - (A ^ (k + 1)) * C * (B ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), map_add, ih, steinSubMap_apply, pow_succ' A (k + 1),
      pow_succ B (k + 1)]
    simp only [Matrix.mul_assoc]; abel

/-- Telescoping identity reconstructing `X` from `steinSubMap A B X`. -/
theorem sum_range_mul_steinSubMap_mul (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R)
    (N : ℕ) :
    (∑ j ∈ Finset.range N, (A ^ j) * steinSubMap A B X * (B ^ j)) =
      X - (A ^ N) * X * (B ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, steinSubMap_apply, Matrix.mul_sub, Matrix.sub_mul,
      pow_succ A N, pow_succ' B N]
    simp only [Matrix.mul_assoc]; abel

/-- Exact rectangular Stein residual of the `k`-th Smith iterate. -/
theorem steinSubMap_smithIter (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R) (k : ℕ) :
    steinSubMap A B (smithIter A B C k) = C - (A ^ (k + 1)) * C * (B ^ (k + 1)) := by
  rw [smithIter_eq_sum, steinSubMap_sum_range_succ]

/-- Exact rectangular Stein residual of the `k`-th squared Smith iterate. -/
theorem steinSubMap_squaredSmithIter (A : Matrix m m R) (B : Matrix n n R) (C : Matrix m n R)
    (k : ℕ) :
    steinSubMap A B (squaredSmithIter A B C k) = C - (A ^ (2 ^ k)) * C * (B ^ (2 ^ k)) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [squaredSmithIter_eq_smithIter, steinSubMap_smithIter, Nat.sub_add_cancel hpos]

end CommRing

end SmithAlgebraic

section SmithConvergence

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Infinite **rectangular Stein series** `∑' j : ℕ, (A ^ j) * C * (B ^ j)` over `ℝ`. -/
noncomputable def rectSteinSeries (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix m n ℝ) :
    Matrix m n ℝ := ∑' j : ℕ, (A ^ j) * C * (B ^ j)

/-- Definitional expansion of `Matrix.rectSteinSeries`. -/
theorem rectSteinSeries_def (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix m n ℝ) :
    rectSteinSeries A B C = ∑' j : ℕ, (A ^ j) * C * (B ^ j) := rfl

private lemma frobenius_norm_pow_mul_pow_le (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (C : Matrix m n ℝ) (j : ℕ) :
    ‖(A ^ j) * C * (B ^ j)‖ ≤ (‖A‖ * ‖B‖) ^ j * ‖C‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (A ^ (j + 1)) * C * (B ^ (j + 1)) = A * ((A ^ j) * C * (B ^ j)) * B := by
      rw [pow_succ' A j, pow_succ B j]; simp only [Matrix.mul_assoc]
    rw [hstep, pow_succ']
    calc ‖A * ((A ^ j) * C * (B ^ j)) * B‖
        ≤ ‖A * ((A ^ j) * C * (B ^ j))‖ * ‖B‖ := frobenius_norm_mul _ _
      _ ≤ ‖A‖ * ‖(A ^ j) * C * (B ^ j)‖ * ‖B‖ := by gcongr; exact frobenius_norm_mul _ _
      _ = (‖A‖ * ‖B‖) * ‖(A ^ j) * C * (B ^ j)‖ := by ring
      _ ≤ (‖A‖ * ‖B‖) * ((‖A‖ * ‖B‖) ^ j * ‖C‖) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖A‖ * ‖B‖) * (‖A‖ * ‖B‖) ^ j * ‖C‖ := by ring

private lemma IsSchurStable.exists_frobenius_pow_bound_rect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSchurStable) :
    ∃ K > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ, ‖M ^ j‖ ≤ K * γ ^ j := by
  obtain ⟨L, hL, γ, hγ, hvec⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hM
  refine ⟨(Fintype.card ι + 1 : ℝ) * L, by positivity, γ, hγ, fun j ↦ ?_⟩
  have hentry : ∀ a b : ι, ‖(M ^ j) a b‖ ≤ L * γ ^ j := fun a b ↦ by
    let eb : ι → ℝ := Pi.single b 1
    have heb : ‖WithLp.toLp 2 eb‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [eb, Pi.single_apply]
    have hcol : (M ^ j) *ᵥ eb = fun x ↦ (M ^ j) x b := by ext x; simp [eb]
    have hab : ‖(M ^ j) a b‖ ≤ ‖WithLp.toLp 2 ((M ^ j) *ᵥ eb)‖ := by
      simpa [hcol] using PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ j) *ᵥ eb)) a
    exact hab.trans ((hvec j eb).trans_eq (by rw [heb, mul_one]))
  have hγ_nn : 0 ≤ L * γ ^ j := by have := hγ.1; positivity
  have hsq : ‖M ^ j‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * (L * γ ^ j)) ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
    calc (∑ a : ι, ∑ b : ι, ‖(M ^ j) a b‖ ^ 2)
        ≤ ∑ _a : ι, ∑ _b : ι, (L * γ ^ j) ^ 2 := by gcongr with a _ b _; exact hentry a b
      _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * (L * γ ^ j) ^ 2 := by simp [mul_assoc]
      _ ≤ ((Fintype.card ι : ℝ) * (L * γ ^ j)) ^ 2 := by nlinarith [sq_nonneg (L * γ ^ j)]
  calc ‖M ^ j‖
      ≤ (Fintype.card ι : ℝ) * (L * γ ^ j) := le_of_sq_le_sq hsq (by positivity)
    _ ≤ ((Fintype.card ι + 1 : ℝ) * L) * γ ^ j := by nlinarith

private lemma steinSubMap_eq_and_unique_of_summable {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (C : Matrix m n ℝ) (hsum : Summable (fun j : ℕ ↦ (A ^ j) * C * (B ^ j)))
    (htend : ∀ X : Matrix m n ℝ, Tendsto (fun N : ℕ ↦ (A ^ N) * X * (B ^ N)) atTop (𝓝 0)) :
    steinSubMap A B (rectSteinSeries A B C) = C ∧
      ∀ X : Matrix m n ℝ, steinSubMap A B X = C → X = rectSteinSeries A B C := by
  have hpartial := hsum.hasSum.tendsto_sum_nat
  have hcont : Continuous (steinSubMap A B) := LinearMap.continuous_of_finiteDimensional _
  have hL := (hcont.tendsto _).comp (hpartial.comp (tendsto_add_atTop_nat 1))
  have hrhsC : Tendsto (fun k : ℕ ↦ C - (A ^ (k + 1)) * C * (B ^ (k + 1))) atTop (𝓝 C) := by
    simpa using tendsto_const_nhds.sub ((htend C).comp (tendsto_add_atTop_nat 1))
  refine ⟨tendsto_nhds_unique (hL.congr fun k ↦ steinSubMap_sum_range_succ A B C k) hrhsC,
    fun X hX ↦ ?_⟩
  have htele : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (A ^ j) * C * (B ^ j)) = X - (A ^ N) * X * (B ^ N) :=
    fun N ↦ by simpa [hX] using sum_range_mul_steinSubMap_mul A B X N
  have hrhsX : Tendsto (fun N : ℕ ↦ X - (A ^ N) * X * (B ^ N)) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.sub (htend X)
  exact tendsto_nhds_unique hrhsX (hpartial.congr htele)

/-- Summability of `(A ^ j) * C * (B ^ j)` when `A` and `B` are Schur stable. -/
theorem IsSchurStable.summable_rectSteinSeries {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    Summable (fun j : ℕ ↦ (A ^ j) * C * (B ^ j)) := by
  obtain ⟨KA, hKA, γA, hγA, hpowA⟩ := hA.exists_frobenius_pow_bound_rect
  obtain ⟨KB, _, γB, hγB, hpowB⟩ := hB.exists_frobenius_pow_bound_rect
  have hg : Summable (fun j : ℕ ↦ (KA * KB * ‖C‖) * (γA * γB) ^ j) :=
    (summable_geometric_of_lt_one (mul_nonneg hγA.1.le hγB.1.le)
      (by nlinarith [hγA.1, hγA.2, hγB.1, hγB.2])).mul_left _
  refine Summable.of_norm_bounded hg fun j ↦ ?_
  calc ‖(A ^ j) * C * (B ^ j)‖
      ≤ ‖A ^ j‖ * ‖C‖ * ‖B ^ j‖ :=
        (frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))
    _ ≤ (KA * γA ^ j) * ‖C‖ * (KB * γB ^ j) := by
        have hKAj : 0 ≤ KA * γA ^ j := by have := hγA.1; positivity
        gcongr; · exact hpowA j
        · exact hpowB j
    _ = (KA * KB * ‖C‖) * (γA * γB) ^ j := by ring

/-- `HasSum` convergence to `rectSteinSeries A B C` when `A` and `B` are Schur stable. -/
theorem IsSchurStable.hasSum_rectSteinSeries {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    HasSum (fun j : ℕ ↦ (A ^ j) * C * (B ^ j)) (rectSteinSeries A B C) :=
  (hA.summable_rectSteinSeries hB C).hasSum

private lemma IsSchurStable.tendsto_pow_mul_pow_zero {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (X : Matrix m n ℝ) :
    Tendsto (fun N : ℕ ↦ (A ^ N) * X * (B ^ N)) atTop (𝓝 0) := by
  obtain ⟨KA, hKA, γA, hγA, hpowA⟩ := hA.exists_frobenius_pow_bound_rect
  obtain ⟨KB, _, γB, hγB, hpowB⟩ := hB.exists_frobenius_pow_bound_rect
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hγA.1.le hγB.1.le)
      (by nlinarith [hγA.1, hγA.2, hγB.1, hγB.2])).const_mul (KA * KB * ‖X‖)))
  calc ‖(A ^ N) * X * (B ^ N)‖
      ≤ ‖A ^ N‖ * ‖X‖ * ‖B ^ N‖ :=
        (frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))
    _ ≤ (KA * γA ^ N) * ‖X‖ * (KB * γB ^ N) := by
        have hKAN : 0 ≤ KA * γA ^ N := by have := hγA.1; positivity
        gcongr; · exact hpowA N
        · exact hpowB N
    _ = (KA * KB * ‖X‖) * (γA * γB) ^ N := by ring

/-- When `A` and `B` are Schur stable, `rectSteinSeries A B C` solves `steinSubMap A B X = C`. -/
theorem IsSchurStable.steinSubMap_rectSteinSeries {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    steinSubMap A B (rectSteinSeries A B C) = C :=
  (steinSubMap_eq_and_unique_of_summable C (hA.summable_rectSteinSeries hB C)
    (hA.tendsto_pow_mul_pow_zero hB)).1

/-- Uniqueness of rectangular Stein solutions under Schur stability. -/
theorem IsSchurStable.eq_rectSteinSeries_of_steinSubMap_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {X C : Matrix m n ℝ} (hA : A.IsSchurStable) (hB : B.IsSchurStable)
    (hXC : steinSubMap A B X = C) : X = rectSteinSeries A B C :=
  (steinSubMap_eq_and_unique_of_summable C (hA.summable_rectSteinSeries hB C)
    (hA.tendsto_pow_mul_pow_zero hB)).2 X hXC

/-- When `A` and `B` are Schur stable, `rectSteinSeries A B C` is the unique solution to
`steinSubMap A B X = C`. -/
theorem IsSchurStable.existsUnique_steinSubMap {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, steinSubMap A B X = C :=
  ⟨rectSteinSeries A B C, hA.steinSubMap_rectSteinSeries hB C,
    fun _ hX ↦ hA.eq_rectSteinSeries_of_steinSubMap_eq hB hX⟩

/-- Convergence of `smithIter A B C` to `rectSteinSeries A B C` under Schur stability. -/
theorem IsSchurStable.tendsto_smithIter {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    Tendsto (smithIter A B C) atTop (𝓝 (rectSteinSeries A B C)) :=
  ((hA.hasSum_rectSteinSeries hB C).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun k ↦ (smithIter_eq_sum A B C k).symm

/-- Convergence of `squaredSmithIter A B C` to `rectSteinSeries A B C` under Schur stability. -/
theorem IsSchurStable.tendsto_squaredSmithIter {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hB : B.IsSchurStable) (C : Matrix m n ℝ) :
    Tendsto (squaredSmithIter A B C) atTop (𝓝 (rectSteinSeries A B C)) :=
  ((hA.hasSum_rectSteinSeries hB C).tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)).congr
    fun k ↦ (squaredSmithIter_eq_sum A B C k).symm

/-- Summability of `(A ^ j) * C * (B ^ j)` under `‖A‖ * ‖B‖ < 1`. -/
theorem summable_rectSteinSeries_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) :
    Summable (fun j : ℕ ↦ (A ^ j) * C * (B ^ j)) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hAB).mul_right ‖C‖)
    (frobenius_norm_pow_mul_pow_le A B C)

private lemma tendsto_pow_mul_pow_zero_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (X : Matrix m n ℝ) :
    Tendsto (fun N : ℕ ↦ (A ^ N) * X * (B ^ N)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (frobenius_norm_pow_mul_pow_le A B X)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hAB).mul_const ‖X‖))

/-- Under `‖A‖ * ‖B‖ < 1`, `rectSteinSeries A B C` solves `steinSubMap A B X = C`. -/
theorem steinSubMap_rectSteinSeries_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) :
    steinSubMap A B (rectSteinSeries A B C) = C :=
  (steinSubMap_eq_and_unique_of_summable C (summable_rectSteinSeries_of_norm_mul_lt hAB C)
    (tendsto_pow_mul_pow_zero_of_norm_mul_lt hAB)).1

/-- Under `‖A‖ * ‖B‖ < 1`, `rectSteinSeries A B C` is the unique solution to
`steinSubMap A B X = C`. -/
theorem existsUnique_steinSubMap_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, steinSubMap A B X = C :=
  ⟨rectSteinSeries A B C, steinSubMap_rectSteinSeries_of_norm_mul_lt hAB C,
    (steinSubMap_eq_and_unique_of_summable C (summable_rectSteinSeries_of_norm_mul_lt hAB C)
      (tendsto_pow_mul_pow_zero_of_norm_mul_lt hAB)).2⟩

/-- Convergence of `smithIter A B C` to `rectSteinSeries A B C` under `‖A‖ * ‖B‖ < 1`. -/
theorem tendsto_smithIter_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) :
    Tendsto (smithIter A B C) atTop (𝓝 (rectSteinSeries A B C)) :=
  ((summable_rectSteinSeries_of_norm_mul_lt hAB C).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun k ↦ (smithIter_eq_sum A B C k).symm

/-- Convergence of `squaredSmithIter A B C` to `rectSteinSeries A B C` under `‖A‖ * ‖B‖ < 1`. -/
theorem tendsto_squaredSmithIter_of_norm_mul_lt {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) :
    Tendsto (squaredSmithIter A B C) atTop (𝓝 (rectSteinSeries A B C)) :=
  ((summable_rectSteinSeries_of_norm_mul_lt hAB C).hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)).congr
    fun k ↦ (squaredSmithIter_eq_sum A B C k).symm

private lemma frobenius_norm_sum_range_sub_rectSteinSeries_le {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, (A ^ j) * C * (B ^ j)) - rectSteinSeries A B C‖ ≤
      (‖A‖ * ‖B‖) ^ N / (1 - ‖A‖ * ‖B‖) * ‖C‖ := by
  have _ : CompleteSpace (Matrix m n ℝ) := inferInstanceAs (CompleteSpace (m → n → ℝ))
  set r := ‖A‖ * ‖B‖
  have hr_nn : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let f : ℕ → Matrix m n ℝ := fun j ↦ (A ^ j) * C * (B ^ j)
  have hf : Summable f := summable_rectSteinSeries_of_norm_mul_lt hAB C
  have hdiff : (∑ j ∈ Finset.range N, f j) - rectSteinSeries A B C = -(∑' i : ℕ, f (i + N)) := by
    rw [show rectSteinSeries A B C = (∑ j ∈ Finset.range N, f j) + ∑' i : ℕ, f (i + N) from
      (hf.sum_add_tsum_nat_add N).symm]; abel
  have hg_tail : Summable (fun i : ℕ ↦ r ^ N * ‖C‖ * r ^ i) :=
    (summable_geometric_of_lt_one hr_nn hAB).mul_left (r ^ N * ‖C‖)
  have hbound_tail : ∀ i : ℕ, ‖f (i + N)‖ ≤ r ^ N * ‖C‖ * r ^ i := fun i ↦
    (frobenius_norm_pow_mul_pow_le A B C (i + N)).trans_eq (by rw [pow_add]; ring)
  have hfn_tail : Summable (fun i : ℕ ↦ ‖f (i + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_tail hg_tail
  rw [hdiff, norm_neg]
  calc ‖∑' i : ℕ, f (i + N)‖
      ≤ ∑' i : ℕ, ‖f (i + N)‖ := norm_tsum_le_tsum_norm hfn_tail
    _ ≤ ∑' i : ℕ, r ^ N * ‖C‖ * r ^ i := hfn_tail.tsum_le_tsum hbound_tail hg_tail
    _ = r ^ N / (1 - r) * ‖C‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hAB]; ring

/-- Explicit Frobenius error bound for `smithIter` under `‖A‖ * ‖B‖ < 1`. -/
theorem frobenius_norm_smithIter_sub_rectSteinSeries_le {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) (k : ℕ) :
    ‖smithIter A B C k - rectSteinSeries A B C‖ ≤
      (‖A‖ * ‖B‖) ^ (k + 1) / (1 - ‖A‖ * ‖B‖) * ‖C‖ := by
  rw [smithIter_eq_sum]; exact frobenius_norm_sum_range_sub_rectSteinSeries_le hAB C (k + 1)

/-- Explicit quadratic Frobenius error bound for `squaredSmithIter` under `‖A‖ * ‖B‖ < 1`. -/
theorem frobenius_norm_squaredSmithIter_sub_rectSteinSeries_le {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hAB : ‖A‖ * ‖B‖ < 1) (C : Matrix m n ℝ) (k : ℕ) :
    ‖squaredSmithIter A B C k - rectSteinSeries A B C‖ ≤
      (‖A‖ * ‖B‖) ^ (2 ^ k) / (1 - ‖A‖ * ‖B‖) * ‖C‖ := by
  rw [squaredSmithIter_eq_sum]; exact frobenius_norm_sum_range_sub_rectSteinSeries_le hAB C (2 ^ k)

end SmithConvergence

/-! ### 2. Cayley / ADI equivalence between Sylvester and Stein equations -/

section CayleyADI

/-- **Ring-level Cayley bilinear identity**:
`(q • 1 + A) * X * (q • 1 + B) - (q • 1 - A) * X * (q • 1 - B) = (2 * q) • (A * X + X * B)`. -/
theorem cayley_sylvester_identity {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (q : R) (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    (q • (1 : Matrix m m R) + A) * X * (q • (1 : Matrix n n R) + B) -
      (q • (1 : Matrix m m R) - A) * X * (q • (1 : Matrix n n R) - B) =
        (2 * q) • (A * X + X * B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The **left Cayley transform** `(q • 1 + A)⁻¹ * (q • 1 - A)` with scalar shift `q`. -/
noncomputable def cayleyLeft {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (q : R) (A : Matrix m m R) : Matrix m m R :=
  (q • (1 : Matrix m m R) + A)⁻¹ * (q • (1 : Matrix m m R) - A)

/-- Definitional expansion of `Matrix.cayleyLeft`. -/
theorem cayleyLeft_def {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (q : R) (A : Matrix m m R) :
    cayleyLeft q A = (q • (1 : Matrix m m R) + A)⁻¹ * (q • (1 : Matrix m m R) - A) := rfl

/-- The **right Cayley transform** `(q • 1 - B) * (q • 1 + B)⁻¹` with scalar shift `q`. -/
noncomputable def cayleyRight {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (q : R) (B : Matrix n n R) : Matrix n n R :=
  (q • (1 : Matrix n n R) - B) * (q • (1 : Matrix n n R) + B)⁻¹

/-- Definitional expansion of `Matrix.cayleyRight`. -/
theorem cayleyRight_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (q : R) (B : Matrix n n R) :
    cayleyRight q B = (q • (1 : Matrix n n R) - B) * (q • (1 : Matrix n n R) + B)⁻¹ := rfl

@[simp, grind =]
theorem transpose_cayleyLeft {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (q : R) (A : Matrix m m R) : (cayleyLeft q A)ᵀ = cayleyRight q Aᵀ := by
  rw [cayleyLeft_def, cayleyRight_def, transpose_mul, transpose_nonsing_inv, transpose_add,
    transpose_sub, transpose_smul, transpose_one]

@[simp, grind =]
theorem transpose_cayleyRight {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (q : R) (B : Matrix n n R) : (cayleyRight q B)ᵀ = cayleyLeft q Bᵀ := by
  rw [← transpose_transpose (cayleyLeft q Bᵀ), transpose_cayleyLeft, transpose_transpose]

/-- **Cayley / ADI Sylvester–Stein equivalence**: over a field `K` with `(2 : K) ≠ 0`, `q ≠ 0`,
`IsUnit (q • 1 + A)`, and `IsUnit (q • 1 + B)`, `A * X + X * B = C` is equivalent to
`steinSubMap (cayleyLeft q A) (cayleyRight q B) X = (2 * q) • ((q • 1 + A)⁻¹ * C * (q • 1 + B)⁻¹)`.
-/
theorem sylvester_iff_steinSubMap_cayley {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K] {q : K} {A : Matrix m m K} {B : Matrix n n K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hA : IsUnit (q • (1 : Matrix m m K) + A)) (hB : IsUnit (q • (1 : Matrix n n K) + B))
    (X C : Matrix m n K) :
    A * X + X * B = C ↔
      steinSubMap (cayleyLeft q A) (cayleyRight q B) X =
        (2 * q) • ((q • (1 : Matrix m m K) + A)⁻¹ * C * (q • (1 : Matrix n n K) + B)⁻¹) := by
  set P := q • (1 : Matrix m m K) + A
  set Q := q • (1 : Matrix n n K) + B
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hA
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hB
  have h2q : (2 * q : K) ≠ 0 := mul_ne_zero h2 hq
  have hstein_eq : steinSubMap (cayleyLeft q A) (cayleyRight q B) X =
      P⁻¹ * ((2 * q) • (A * X + X * B)) * Q⁻¹ := by
    rw [← cayley_sylvester_identity q A B X, Matrix.mul_sub, Matrix.sub_mul, steinSubMap_apply,
      cayleyLeft_def, cayleyRight_def]
    congr 1
    · calc X = (1 : Matrix m m K) * X * (1 : Matrix n n K) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = (P⁻¹ * P) * X * (Q * Q⁻¹) := by
            rw [nonsing_inv_mul P hP_det, mul_nonsing_inv Q hQ_det]
        _ = P⁻¹ * (P * X * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc, P, Q]
  rw [hstein_eq, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun h ↦ by rw [h], fun heq ↦ ?_⟩
  have hsmul : P⁻¹ * (A * X + X * B) * Q⁻¹ = P⁻¹ * C * Q⁻¹ :=
    smul_right_injective (Matrix m n K) h2q heq
  calc A * X + X * B
      = (P * P⁻¹) * (A * X + X * B) * (Q⁻¹ * Q) := by
        rw [mul_nonsing_inv P hP_det, nonsing_inv_mul Q hQ_det, Matrix.one_mul, Matrix.mul_one]
    _ = P * (P⁻¹ * (A * X + X * B) * Q⁻¹) * Q := by simp only [Matrix.mul_assoc]
    _ = P * (P⁻¹ * C * Q⁻¹) * Q := by rw [hsmul]
    _ = (P * P⁻¹) * C * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
    _ = C := by
        rw [mul_nonsing_inv P hP_det, nonsing_inv_mul Q hQ_det, Matrix.one_mul, Matrix.mul_one]

/-- If `A : Matrix m m ℝ` is positive definite and `0 < q`, then `q • 1 + A` is invertible. -/
theorem PosDef.isUnit_smul_one_add {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) {q : ℝ} (hq : 0 < q) :
    IsUnit (q • (1 : Matrix m m ℝ) + A) :=
  ((PosDef.one.smul hq).add hA).isUnit

/-- If `A : Matrix m m ℝ` is positive definite and `0 < q`, then `(cayleyLeft q A).IsSchurStable`.
-/
theorem PosDef.isSchurStable_cayleyLeft {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) {q : ℝ} (hq : 0 < q) :
    (cayleyLeft q A).IsSchurStable := by
  let P_shift := q • (1 : Matrix m m ℝ) + A
  let M_diff := q • (1 : Matrix m m ℝ) - A
  have hP_pos : P_shift.PosDef := (PosDef.one.smul hq).add hA
  have hP_det : IsUnit P_shift.det := (isUnit_iff_isUnit_det _).mp hP_pos.isUnit
  have hM_symm : M_diff.IsSymm := (isSymm_one.smul q).sub hA.isHermitian.isSymm
  have hP_inv_symm : P_shift⁻¹.IsSymm := hP_pos.inv.isHermitian.isSymm
  have hPM_comm : P_shift * M_diff = M_diff * P_shift := by
    simp only [P_shift, M_diff, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub,
      smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomm_inv : M_diff * P_shift⁻¹ = P_shift⁻¹ * M_diff := by
    calc M_diff * P_shift⁻¹
        = (P_shift⁻¹ * P_shift) * (M_diff * P_shift⁻¹) := by
          rw [nonsing_inv_mul P_shift hP_det, Matrix.one_mul]
      _ = P_shift⁻¹ * (P_shift * M_diff) * P_shift⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P_shift⁻¹ * M_diff * (P_shift * P_shift⁻¹) := by
          rw [hPM_comm]; simp only [Matrix.mul_assoc]
      _ = P_shift⁻¹ * M_diff := by rw [mul_nonsing_inv P_shift hP_det, Matrix.mul_one]
  let Q : Matrix m m ℝ := (4 * q) • (P_shift⁻¹ᵀ * A * P_shift⁻¹)
  have hQ_pos : Q.PosDef := by
    have hcong : (P_shift⁻¹ᵀ * A * P_shift⁻¹).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hA.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hP_pos.inv.isUnit)
    exact hcong.smul (by positivity : 0 < 4 * q)
  have hstein : steinLinearMap (cayleyLeft q A) 1 = Q := by
    have hdiff : P_shift * P_shift - M_diff * M_diff = (4 * q) • A := by
      simpa only [P_shift, M_diff, Matrix.mul_one, Matrix.one_mul, ← two_smul ℝ A, smul_smul,
        show (2 * q) * 2 = 4 * q by ring] using
        cayley_sylvester_identity q A A (1 : Matrix m m ℝ)
    have hCT_C : (cayleyLeft q A)ᵀ * cayleyLeft q A =
        P_shift⁻¹ᵀ * (M_diff * M_diff) * P_shift⁻¹ := by
      have hC_symm_mul : (cayleyLeft q A)ᵀ = M_diff * P_shift⁻¹ := by
        calc (cayleyLeft q A)ᵀ
            = M_diffᵀ * P_shift⁻¹ᵀ := by rw [cayleyLeft_def, transpose_mul]
          _ = M_diff * P_shift⁻¹ := by rw [hM_symm.eq, hP_inv_symm.eq]
      calc (cayleyLeft q A)ᵀ * cayleyLeft q A
          = (M_diff * P_shift⁻¹) * (P_shift⁻¹ * M_diff) := by rw [hC_symm_mul, cayleyLeft_def]
        _ = (P_shift⁻¹ * M_diff) * (M_diff * P_shift⁻¹) := by rw [← hcomm_inv]
        _ = P_shift⁻¹ * (M_diff * M_diff) * P_shift⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P_shift⁻¹ᵀ * (M_diff * M_diff) * P_shift⁻¹ := by rw [hP_inv_symm.eq]
    have h1_eq : (1 : Matrix m m ℝ) = P_shift⁻¹ᵀ * (P_shift * P_shift) * P_shift⁻¹ := by
      rw [hP_inv_symm.eq, ← Matrix.mul_assoc, nonsing_inv_mul P_shift hP_det, Matrix.one_mul,
        mul_nonsing_inv P_shift hP_det]
    rw [steinLinearMap_apply, Matrix.mul_one]
    calc (1 : Matrix m m ℝ) - (cayleyLeft q A)ᵀ * cayleyLeft q A
        = P_shift⁻¹ᵀ * (P_shift * P_shift) * P_shift⁻¹ -
            P_shift⁻¹ᵀ * (M_diff * M_diff) * P_shift⁻¹ := by
          conv_lhs => rw [h1_eq]; rw [hCT_C]
      _ = P_shift⁻¹ᵀ * (P_shift * P_shift - M_diff * M_diff) * P_shift⁻¹ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = Q := by rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]
  exact isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨1, Q, PosDef.one, hQ_pos, hstein⟩

/-- If `B : Matrix n n ℝ` is positive definite and `0 < q`, then `(cayleyRight q B).IsSchurStable`.
-/
theorem PosDef.isSchurStable_cayleyRight {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) {q : ℝ} (hq : 0 < q) :
    (cayleyRight q B).IsSchurStable := by
  rw [← isSchurStable_transpose_iff, transpose_cayleyRight, hB.isHermitian.isSymm.eq]
  exact hB.isSchurStable_cayleyLeft hq

/-- Unique solvability and Stein-series representation of `A * X + X * B = C` for positive definite
`A` and `B` via any Cayley shift `0 < q`. -/
theorem PosDef.existsUnique_sylvester_via_cayley {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {q : ℝ} (hq : 0 < q) (C : Matrix m n ℝ) :
    let C_cay := (2 * q) • ((q • (1 : Matrix m m ℝ) + A)⁻¹ * C * (q • (1 : Matrix n n ℝ) + B)⁻¹)
    (∃! X : Matrix m n ℝ, A * X + X * B = C) ∧
      A * rectSteinSeries (cayleyLeft q A) (cayleyRight q B) C_cay +
        rectSteinSeries (cayleyLeft q A) (cayleyRight q B) C_cay * B = C := by
  intro C_cay
  have hequiv : ∀ X : Matrix m n ℝ, A * X + X * B = C ↔
      steinSubMap (cayleyLeft q A) (cayleyRight q B) X = C_cay :=
    fun X ↦ sylvester_iff_steinSubMap_cayley two_ne_zero hq.ne'
      (hA.isUnit_smul_one_add hq) (hB.isUnit_smul_one_add hq) X C
  have hCA := hA.isSchurStable_cayleyLeft hq
  have hCB := hB.isSchurStable_cayleyRight hq
  obtain ⟨X_star, hX_sol, hX_uniq⟩ := hCA.existsUnique_steinSubMap hCB C_cay
  exact ⟨⟨X_star, (hequiv X_star).mpr hX_sol, fun Y hY ↦ hX_uniq Y ((hequiv Y).mp hY)⟩,
    (hequiv _).mpr (hCA.steinSubMap_rectSteinSeries hCB C_cay)⟩

end CayleyADI

end Matrix
