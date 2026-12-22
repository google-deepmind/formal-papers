module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Maximal Output Admissible Sets, Finite Determination, and Schur Stability Algebra

This module develops algebraic closure properties of discrete-time Schur-stable matrices, planar
Jury stability, polyhedral output constraint geometry, and the finite-determination theory of
maximal robust positive invariant (output admissible) sets for discrete-time linear systems subject
to persistent disturbances:

1. **Schur stability algebra, block compositions, and Jury criterion (`namespace Matrix`)**:
   invertibility of `1 - A` and unique steady-state equilibria $x = A x + B r$ with explicit
   formula $\bar{x} = (I - A)^{-1} B r$, explicit block upper-triangular power expansion and Schur
   stability equivalences for upper and lower block-triangular matrices, uniform and dependent
   block-diagonal matrices, augmented systems, Kronecker products `A ⊗ₖ B`, and Jury's planar
   Schur stability criterion `Matrix.isSchurStable_fin_two_abs_trace_iff`.
2. **Polyhedral output sets and linear output admissible sets (`namespace Matrix`,
   `namespace Dynamics`)**: polyhedral output sets `Matrix.polyOutputSet` (closedness, convexity,
   origin in interior, automatic observability from boundedness), the $t$-step output admissible
   horizon `Dynamics.linearOutputAdmissibleHorizon` and maximal output admissible set
   `Dynamics.linearOutputAdmissibleSet`, exact unwinding characterizations via
   `Matrix.disturbanceTrajectory`, closedness, convexity, compactness from bounded horizons, the
   Gilbert–Tan / Gilbert–Kolmanovsky finite determination theorem under uniform disturbance margins,
   its zero-disturbance specialization, and a compact polyhedral `Fin 3 → ℝ` counterexample showing
   sharpness of strict positive margin (`ε > 0`).

## Main declarations

- `Matrix.isUnit_one_sub_of_isSchurStable`, `Matrix.mulVec_add_eq_self_iff_eq_one_sub_inv_mulVec`,
  `Matrix.existsUnique_eq_mulVec_add_of_isSchurStable`, `Matrix.fromBlocks_upper_pow`,
  `Matrix.IsSchurStable.fromBlocks_upper`, `Matrix.IsSchurStable.fromBlocks_diag`,
  `Matrix.IsSchurStable.blockDiagonal'`, `Matrix.isSchurStable_fromBlocks_zero₂₁_iff`,
  `Matrix.isSchurStable_fromBlocks_zero₁₂_iff`, `Matrix.isSchurStable_blockDiagonal_iff`,
  `Matrix.isSchurStable_blockDiagonal'_iff`, `Matrix.isSchurStable_augSystem`,
  `Matrix.isSchurStable_fin_two_abs_trace_iff`, `Matrix.kronecker_pow`,
  `Matrix.IsSchurStable.kronecker`.
- `Matrix.polyOutputSet`, `Matrix.isClosed_polyOutputSet`, `Matrix.convex_polyOutputSet`,
  `Matrix.zero_mem_interior_polyOutputSet`, `Matrix.isObservable_of_isBounded_polyOutputSet`.
- `Dynamics.linearOutputAdmissibleHorizon`, `Dynamics.linearOutputAdmissibleSet`,
  `Dynamics.mem_linearOutputAdmissibleHorizon_iff`, `Dynamics.mem_linearOutputAdmissibleSet_iff`,
  `Dynamics.isRobustPositiveInvariantSet_linearOutputAdmissibleSet`,
  `Dynamics.isGreatest_linearOutputAdmissibleSet`,
  `Dynamics.isClosed_linearOutputAdmissibleHorizon`, `Dynamics.isClosed_linearOutputAdmissibleSet`,
  `Dynamics.convex_linearOutputAdmissibleHorizon`, `Dynamics.convex_linearOutputAdmissibleSet`,
  `Dynamics.isCompact_linearOutputAdmissibleHorizon`,
  `Dynamics.isCompact_linearOutputAdmissibleSet`,
  `Dynamics.exists_linearOutputAdmissibleHorizon_succ_eq`,
  `Dynamics.exists_linearOutputAdmissibleHorizon_succ_eq_of_isBounded`,
  `Dynamics.exists_linearOutputAdmissibleHorizon_succ_eq_zero_disturbance`,
  `Dynamics.exists_not_finitelyDetermined_linearOutputAdmissibleHorizon`.

## References

* Rick Schieni, Chengwei Zhao, Michael Malisoff, Laurent Burlion, *Reference Governor Design in
  the Presence of Uncertain Polynomial Constraints*, arXiv:2211.06310 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

/-! ## Part 1: Schur Stability Invertibility and Block / Kronecker Closure -/

namespace Matrix

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

section SteadyState

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- If `A : Matrix n n ℝ` is Schur stable, then `1 - A` is invertible (`IsUnit (1 - A)`). -/
theorem isUnit_one_sub_of_isSchurStable {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    IsUnit (1 - A) := by
  refine mulVec_injective_iff_isUnit.mp fun u₁ u₂ hu ↦ ?_
  rw [← sub_eq_zero]
  set v : n → ℝ := u₁ - u₂
  have hAv : A *ᵥ v = v := by
    have hsub : v - A *ᵥ v = 0 := by
      calc v - A *ᵥ v = (1 - A) *ᵥ (u₁ - u₂) := by rw [sub_mulVec, one_mulVec]
        _ = (1 - A) *ᵥ u₁ - (1 - A) *ᵥ u₂ := mulVec_sub _ _ _
        _ = 0 := sub_eq_zero.mpr hu
    exact (sub_eq_zero.mp hsub).symm
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hAv]
  ext i
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ (M *ᵥ v) i) := by fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) atTop (𝓝 ((0 *ᵥ v) i)) :=
    (hcont.tendsto 0).comp (isSchurStable_iff.mp hA)
  rw [zero_mulVec, Pi.zero_apply] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ by simp [hpow k]) hlim

/-- Steady-state characterization under Schur stability: `A *ᵥ x + B *ᵥ r = x` holds if and
only if `x = (1 - A)⁻¹ *ᵥ (B *ᵥ r)`. -/
theorem mulVec_add_eq_self_iff_eq_one_sub_inv_mulVec [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (r : m → ℝ) (x : n → ℝ) :
    A *ᵥ x + B *ᵥ r = x ↔ x = (1 - A)⁻¹ *ᵥ (B *ᵥ r) := by
  have hdet : IsUnit (1 - A).det :=
    (isUnit_iff_isUnit_det (1 - A)).mp (isUnit_one_sub_of_isSchurStable hA)
  constructor
  · intro hx
    have hlin : (1 - A) *ᵥ x = B *ᵥ r := by
      rw [sub_mulVec, one_mulVec]
      exact sub_eq_iff_eq_add'.mpr hx.symm
    calc x = (1 : Matrix n n ℝ) *ᵥ x := (one_mulVec x).symm
      _ = ((1 - A)⁻¹ * (1 - A)) *ᵥ x := by rw [nonsing_inv_mul _ hdet]
      _ = (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = (1 - A)⁻¹ *ᵥ (B *ᵥ r) := by rw [hlin]
  · intro hx
    have hlin : (1 - A) *ᵥ x = B *ᵥ r := by
      calc (1 - A) *ᵥ x = (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ (B *ᵥ r)) := by rw [hx]
        _ = ((1 - A) * (1 - A)⁻¹) *ᵥ (B *ᵥ r) := mulVec_mulVec _ _ _
        _ = (1 : Matrix n n ℝ) *ᵥ (B *ᵥ r) := by rw [mul_nonsing_inv _ hdet]
        _ = B *ᵥ r := one_mulVec _
    rw [sub_mulVec, one_mulVec] at hlin
    exact (sub_eq_iff_eq_add'.mp hlin).symm

/-- Unique existence of the forced equilibrium `A *ᵥ xbar + B *ᵥ r = xbar` when `A` is Schur
stable. -/
theorem existsUnique_eq_mulVec_add_of_isSchurStable [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (r : m → ℝ) :
    ∃! xbar : n → ℝ, A *ᵥ xbar + B *ᵥ r = xbar :=
  ⟨(1 - A)⁻¹ *ᵥ (B *ᵥ r),
    (mulVec_add_eq_self_iff_eq_one_sub_inv_mulVec hA B r _).mpr rfl,
    fun x hx ↦ (mulVec_add_eq_self_iff_eq_one_sub_inv_mulVec hA B r x).mp hx⟩

end SteadyState

section BlockAndKronecker

open scoped Kronecker

/-- Explicit power formula for block upper-triangular matrices over any semiring. -/
theorem fromBlocks_upper_pow {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Semiring R] (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R)
    (k : ℕ) :
    (Matrix.fromBlocks A B 0 D) ^ k =
      Matrix.fromBlocks (A ^ k) (∑ j ∈ Finset.range k, A ^ (k - 1 - j) * B * D ^ j) 0
        (D ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih =>
    rw [pow_succ', ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      Matrix.mul_sum, Finset.sum_const_zero]
    refine congrArg (Matrix.fromBlocks (A ^ (k + 1)) · 0 (D ^ (k + 1))) ?_
    refine congrArg (· + B * D ^ k) ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ', show k - j = k - 1 - j + 1 by omega]

private lemma exists_entry_pow_bound_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (i j : n), |(A ^ k) i j| ≤ M * γ ^ k := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  refine ⟨M, hM, γ, hγ, fun k i j ↦ ?_⟩
  let ej : n → ℝ := Pi.single j 1
  have hej : ‖WithLp.toLp 2 ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
  have hij : |(A ^ k) i j| ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ ej)‖ := by
    have hcol : (A ^ k) *ᵥ ej = fun a ↦ (A ^ k) a j := by ext a; simp [ej]
    simpa [hcol, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ((A ^ k) *ᵥ ej)) i
  exact hij.trans ((hbound k ej).trans_eq (by rw [hej, mul_one]))

/-- A block upper-triangular matrix `fromBlocks A B 0 D` is Schur stable whenever both diagonal
blocks `A` and `D` are Schur stable. -/
theorem IsSchurStable.fromBlocks_upper {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hD : D.IsSchurStable) :
    (Matrix.fromBlocks A B 0 D).IsSchurStable := by
  rw [isSchurStable_iff, tendsto_matrix_iff]; intro i j; simp_rw [fromBlocks_upper_pow]
  rcases i with i₀ | i₀ <;> rcases j with j₀ | j₀
  · simpa using tendsto_matrix_iff.mp (isSchurStable_iff.mp hA) i₀ j₀
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply]
    obtain ⟨M₁, hM₁, γ₁, hγ₁, hA_bd⟩ := exists_entry_pow_bound_of_isSchurStable hA
    obtain ⟨M₂, hM₂, γ₂, hγ₂, hD_bd⟩ := exists_entry_pow_bound_of_isSchurStable hD
    let γ : ℝ := max γ₁ γ₂
    have hγ0 : 0 ≤ γ := hγ₁.1.le.trans (le_max_left _ _)
    have hγ1 : γ < 1 := max_lt hγ₁.2 hγ₂.2
    let C : ℝ := M₁ * M₂ * ∑ a : m, ∑ b : n, |B a b|
    have hterm : ∀ p q : ℕ, |(A ^ p * B * D ^ q) i₀ j₀| ≤ C * γ ^ (p + q) := fun p q ↦ by
      have hmul : (A ^ p * B * D ^ q) i₀ j₀ =
          ∑ b : n, (∑ a : m, (A ^ p) i₀ a * B a b) * (D ^ q) b j₀ := by simp [Matrix.mul_apply]
      rw [hmul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b : n, |(∑ a : m, (A ^ p) i₀ a * B a b) * (D ^ q) b j₀|
          ≤ ∑ b : n, ((∑ a : m, M₁ * γ ^ p * |B a b|) * (M₂ * γ ^ q)) :=
            Finset.sum_le_sum fun b _ ↦ by
              rw [abs_mul]
              have ha_le : ∀ a : m, |(A ^ p) i₀ a * B a b| ≤ M₁ * γ ^ p * |B a b| := fun a ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  ((hA_bd p i₀ a).trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hγ₁.1.le (le_max_left _ _) p) hM₁.le)) (abs_nonneg _)
              exact mul_le_mul
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ha_le a))
                ((hD_bd q b j₀).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hγ₂.1.le (le_max_right _ _) q) hM₂.le))
                (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = C * γ ^ (p + q) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, C, pow_add]
            rw [Finset.sum_comm]; ring
    have hsum_bd : ∀ k : ℕ,
        ‖(∑ t ∈ Finset.range k, A ^ (k - 1 - t) * B * D ^ t) i₀ j₀‖ ≤
          (k : ℝ) * (C * γ ^ (k - 1)) := fun k ↦ by
      rw [Real.norm_eq_abs, Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range k, |(A ^ (k - 1 - t) * B * D ^ t) i₀ j₀|
          ≤ ∑ _t ∈ Finset.range k, C * γ ^ (k - 1) := Finset.sum_le_sum fun t ht ↦ by
            have htk : t < k := Finset.mem_range.mp ht
            simpa [show k - 1 - t + t = k - 1 by omega] using hterm (k - 1 - t) t
        _ = (k : ℝ) * (C * γ ^ (k - 1)) := by simp
    refine squeeze_zero_norm hsum_bd ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) * γ ^ k + γ ^ k)) atTop (𝓝 (C * (0 + 0))) :=
      tendsto_const_nhds.mul ((tendsto_self_mul_const_pow_of_lt_one hγ0 hγ1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1))
    rw [add_zero, mul_zero] at hlim
    exact hlim.congr fun k ↦ by simp only [Nat.add_sub_cancel]; push_cast; ring
  · simp
  · simpa using tendsto_matrix_iff.mp (isSchurStable_iff.mp hD) i₀ j₀

/-- A `2 × 2` block diagonal matrix `fromBlocks A 0 0 D` is Schur stable whenever both `A` and `D`
are Schur stable. -/
theorem IsSchurStable.fromBlocks_diag {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hD : D.IsSchurStable) :
    (Matrix.fromBlocks A 0 0 D).IsSchurStable :=
  hA.fromBlocks_upper hD

/-- A block diagonal matrix `Matrix.blockDiagonal' M` is Schur stable whenever every diagonal block
`M i` is Schur stable. -/
theorem IsSchurStable.blockDiagonal' {o : Type*} {n : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {M : ∀ i, Matrix (n i) (n i) ℝ}
    (hM : ∀ i, (M i).IsSchurStable) :
    (Matrix.blockDiagonal' M).IsSchurStable := by
  rw [isSchurStable_iff, tendsto_matrix_iff]; rintro ⟨i, a⟩ ⟨j, b⟩
  simp_rw [← Matrix.blockDiagonal'_pow]
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.blockDiagonal'_apply_eq] using
      tendsto_matrix_iff.mp (isSchurStable_iff.mp (hM i)) a b
  · simp [Matrix.blockDiagonal'_apply_ne _ a b hij]

/-- Power formula for Kronecker products over any commutative semiring:
`(A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k)`. -/
theorem kronecker_pow {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommSemiring R] (A : Matrix m m R) (B : Matrix n n R) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- The Kronecker product `A ⊗ₖ B` is Schur stable whenever `A` and `B` are Schur stable. -/
theorem IsSchurStable.kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hB : B.IsSchurStable) :
    (A ⊗ₖ B).IsSchurStable := by
  rw [isSchurStable_iff, tendsto_matrix_iff]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp_rw [kronecker_pow]
  have hAij := tendsto_matrix_iff.mp (isSchurStable_iff.mp hA) i₁ j₁
  have hBij := tendsto_matrix_iff.mp (isSchurStable_iff.mp hB) i₂ j₂
  simpa using hAij.mul hBij

end BlockAndKronecker

section BlockSchurEquivalencesAndJury

/-- An upper block-triangular real matrix `Matrix.fromBlocks A B 0 D` is Schur stable if and only
if both diagonal blocks `A` and `D` are Schur stable. -/
theorem isSchurStable_fromBlocks_zero₂₁_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    (Matrix.fromBlocks A B 0 D).IsSchurStable ↔ A.IsSchurStable ∧ D.IsSchurStable := by
  refine ⟨fun hM ↦ ?_, fun ⟨hA, hD⟩ ↦ hA.fromBlocks_upper hD⟩
  have hlim := tendsto_matrix_iff.mp (isSchurStable_iff.mp hM)
  simp_rw [fromBlocks_upper_pow] at hlim
  refine ⟨isSchurStable_iff.mpr (tendsto_matrix_iff.mpr fun i j ↦ ?_),
    isSchurStable_iff.mpr (tendsto_matrix_iff.mpr fun i j ↦ ?_)⟩
  · simpa using hlim (Sum.inl i) (Sum.inl j)
  · simpa using hlim (Sum.inr i) (Sum.inr j)

/-- A lower block-triangular real matrix `Matrix.fromBlocks A 0 C D` is Schur stable if and only
if both diagonal blocks `A` and `D` are Schur stable. -/
theorem isSchurStable_fromBlocks_zero₁₂_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    (Matrix.fromBlocks A 0 C D).IsSchurStable ↔ A.IsSchurStable ∧ D.IsSchurStable := by
  rw [← isSchurStable_transpose_iff, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    isSchurStable_fromBlocks_zero₂₁_iff, isSchurStable_transpose_iff, isSchurStable_transpose_iff]

/-- A uniformly sized block-diagonal real matrix `Matrix.blockDiagonal B` is Schur stable if and
only if every diagonal block `B i` is Schur stable. -/
theorem isSchurStable_blockDiagonal_iff {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] (B : o → Matrix m m ℝ) :
    (Matrix.blockDiagonal B).IsSchurStable ↔ ∀ i, (B i).IsSchurStable := by
  simp_rw [isSchurStable_iff, tendsto_matrix_iff]
  constructor
  · intro h l i j
    refine (h (i, l) (j, l)).congr fun k ↦ ?_
    rw [← Matrix.blockDiagonal_pow]
    change Matrix.blockDiagonal (fun x ↦ B x ^ k) (i, l) (j, l) = (B l ^ k) i j
    rw [Matrix.blockDiagonal_apply_eq]
  · rintro h ⟨i, o₁⟩ ⟨j, o₂⟩
    rcases eq_or_ne o₁ o₂ with rfl | hne
    · refine (h o₁ i j).congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal_pow]
      change (B o₁ ^ k) i j = Matrix.blockDiagonal (fun x ↦ B x ^ k) (i, o₁) (j, o₁)
      rw [Matrix.blockDiagonal_apply_eq]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal_pow, Matrix.blockDiagonal_apply_ne _ _ _ hne]
      rfl

/-- A dependently sized block-diagonal real matrix `Matrix.blockDiagonal' B` is Schur stable if
and only if every diagonal block `B i` is Schur stable. -/
theorem isSchurStable_blockDiagonal'_iff {o : Type*} {m : o → Type*} [Fintype o]
    [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i, Matrix (m i) (m i) ℝ) :
    (Matrix.blockDiagonal' B).IsSchurStable ↔ ∀ i, (B i).IsSchurStable := by
  refine ⟨fun h l ↦ ?_, IsSchurStable.blockDiagonal'⟩
  have hlim := tendsto_matrix_iff.mp (isSchurStable_iff.mp h)
  refine isSchurStable_iff.mpr (tendsto_matrix_iff.mpr fun i j ↦ ?_)
  refine (hlim ⟨l, i⟩ ⟨l, j⟩).congr fun k ↦ ?_
  rw [← Matrix.blockDiagonal'_pow]
  change Matrix.blockDiagonal' (fun x ↦ B x ^ k) ⟨l, i⟩ ⟨l, j⟩ = (B l ^ k) i j
  rw [Matrix.blockDiagonal'_apply_eq]

/-- An upper block-triangular reference-augmented system `Matrix.fromBlocks A B 0 (lam • 1)` is
Schur stable whenever `A` is Schur stable and `|lam| < 1`. -/
theorem isSchurStable_augSystem {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {lam : ℝ}
    (hA : A.IsSchurStable) (hlam : |lam| < 1) :
    (Matrix.fromBlocks A B 0 (lam • (1 : Matrix m m ℝ))).IsSchurStable :=
  hA.fromBlocks_upper (isSchurStable_smul_one hlam)

private lemma twoD_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  rw [Matrix.det_fin_two]
  ring

private lemma abs_lt_one_and_abs_lt_one_iff (r₁ r₂ : ℝ) :
    |r₁| < 1 ∧ |r₂| < 1 ↔ |r₁ + r₂| < 1 + r₁ * r₂ ∧ r₁ * r₂ < 1 := by
  rw [abs_lt, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · rintro ⟨⟨htl, htu⟩, hdet⟩
    have hpos_sub : 0 < (1 - r₁) * (1 - r₂) := by linarith
    have hpos_add : 0 < (1 + r₁) * (1 + r₂) := by linarith
    have hr1u : r₁ < 1 := by
      by_contra! hle
      have hr2gt : 1 < r₂ := by nlinarith
      nlinarith
    have hr2u : r₂ < 1 := by
      by_contra! hle
      have hr1gt : 1 < r₁ := by nlinarith
      nlinarith
    have hr1l : -1 < r₁ := by
      by_contra! hle
      have hr2lt : r₂ < -1 := by nlinarith
      nlinarith
    have hr2l : -1 < r₂ := by
      by_contra! hle
      have hr1lt : r₁ < -1 := by nlinarith
      nlinarith
    exact ⟨⟨hr1l, hr1u⟩, ⟨hr2l, hr2u⟩⟩

/-- **Jury's 2D Schur stability criterion**: a real $2 \times 2$ matrix `A` is Schur stable if
and only if $|\mathrm{tr}(A)| < 1 + \det(A)$ and $\det(A) < 1$. -/
theorem isSchurStable_fin_two_abs_trace_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsSchurStable ↔ |A.trace| < 1 + A.det ∧ A.det < 1 := by
  let w : ℂ := (A.trace : ℂ) ^ 2 - 4 * (A.det : ℂ)
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C w).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) w]
    norm_num
  obtain ⟨s, hs⟩ := Complex.exists_root hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hs
  let z₁ : ℂ := ((A.trace : ℂ) + s) / 2
  let z₂ : ℂ := ((A.trace : ℂ) - s) / 2
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔ z = z₁ ∨ z = z₂ := by
    intro z
    rw [← Matrix.spectrum_mulVecLin,
      Module.End.mem_spectrum_iff_isRoot_charpoly (A.map Complex.ofRealHom).mulVecLin z,
      Matrix.charpoly_mulVecLin, Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map]
    have haeval :
        Polynomial.eval₂ Complex.ofRealHom z A.charpoly = Polynomial.aeval z A.charpoly := rfl
    rw [haeval, twoD_charpoly_eq A]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    have hfact : z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = (z - z₁) * (z - z₂) := by
      dsimp only [z₁, z₂]
      linear_combination (1 / 4 : ℂ) * hs
    rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  have hnorm_iff :
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) ↔ ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 := by
    simp_rw [hspec]
    exact ⟨fun h ↦ ⟨h z₁ (Or.inl rfl), h z₂ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ _ hμ ↦ hμ.elim (fun heq ↦ heq ▸ h1) (fun heq ↦ heq ▸ h2)⟩
  rw [hnorm_iff]
  have hsum : z₁ + z₂ = (A.trace : ℂ) := by dsimp only [z₁, z₂]; ring
  have hprod : z₁ * z₂ = (A.det : ℂ) := by
    dsimp only [z₁, z₂]
    linear_combination -(1 / 4 : ℂ) * hs
  have him1 : z₁.im + z₂.im = 0 := by simpa using congrArg Complex.im hsum
  have him2 : z₁.re * z₂.im + z₁.im * z₂.re = 0 := by simpa using congrArg Complex.im hprod
  have hz2im : z₂.im = -z₁.im := eq_neg_of_add_eq_zero_right him1
  have him_mul : z₁.im * (z₂.re - z₁.re) = 0 := by rw [hz2im] at him2; linarith
  rcases mul_eq_zero.mp him_mul with hz1im | hzre
  · have hz2im0 : z₂.im = 0 := by linarith
    let r₁ : ℝ := z₁.re
    let r₂ : ℝ := z₂.re
    have hz1_eq : z₁ = (r₁ : ℂ) := Complex.ext rfl hz1im
    have hz2_eq : z₂ = (r₂ : ℂ) := Complex.ext rfl hz2im0
    have htr : A.trace = r₁ + r₂ := by
      have hre := congrArg Complex.re hsum
      simpa [r₁, r₂] using hre.symm
    have hdet : A.det = r₁ * r₂ := by
      have hre := congrArg Complex.re hprod
      simpa [r₁, r₂, hz1im, hz2im0] using hre.symm
    rw [hz1_eq, hz2_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      htr, hdet]
    exact abs_lt_one_and_abs_lt_one_iff r₁ r₂
  · have hz2_eq : z₂ = star z₁ := Complex.ext (sub_eq_zero.mp hzre) hz2im
    have htr : A.trace = 2 * z₁.re := by
      have hre := congrArg Complex.re hsum
      have hz2re : z₂.re = z₁.re := sub_eq_zero.mp hzre
      simp only [Complex.add_re, Complex.ofReal_re, hz2re] at hre
      linarith
    have hdet : A.det = ‖z₁‖ ^ 2 := by
      have hconj : z₁ * star z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
        change z₁ * starRingEnd ℂ z₁ = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hz2_eq, hconj] at hprod
      exact (Complex.ofReal_inj.mp hprod).symm
    rw [hz2_eq, norm_star, and_self, htr, hdet]
    constructor
    · intro hn
      have hre : |2 * z₁.re| ≤ 2 * ‖z₁‖ := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z₁) (by norm_num)
      have hsq : ‖z₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₁]
      have hquad : 2 * ‖z₁‖ < 1 + ‖z₁‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖z₁‖)]
      exact ⟨lt_of_le_of_lt hre hquad, hsq⟩
    · rintro ⟨_, hdet_lt⟩
      nlinarith [norm_nonneg z₁]

end BlockSchurEquivalencesAndJury

section PolyhedralOutputSets

/-- Polyhedral output constraint set $\{y \in \mathbb{R}^m : \forall i,\ y_i \le h_i\}$. -/
@[expose] def polyOutputSet {m : Type*} (h : m → ℝ) : Set (m → ℝ) :=
  {y : m → ℝ | ∀ i, y i ≤ h i}

/-- Definitional characterization of `Matrix.polyOutputSet`. -/
theorem polyOutputSet_def {m : Type*} (h : m → ℝ) :
    polyOutputSet h = {y : m → ℝ | ∀ i, y i ≤ h i} := by rfl

/-- Membership characterization of `Matrix.polyOutputSet`. -/
@[grind =]
lemma mem_polyOutputSet_iff {m : Type*} {h : m → ℝ} {y : m → ℝ} :
    y ∈ polyOutputSet h ↔ ∀ i, y i ≤ h i := by rfl

/-- Closedness of the polyhedral output set `Matrix.polyOutputSet h`. -/
theorem isClosed_polyOutputSet {m : Type*} (h : m → ℝ) : IsClosed (polyOutputSet h) := by
  have heq : polyOutputSet h = ⋂ i : m, (fun y : m → ℝ ↦ y i) ⁻¹' Set.Iic (h i) := by
    ext y
    simp only [mem_polyOutputSet_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i)

/-- Convexity of the polyhedral output set `Matrix.polyOutputSet h`. -/
theorem convex_polyOutputSet {m : Type*} (h : m → ℝ) : Convex ℝ (polyOutputSet h) := by
  refine convex_iff_forall_pos.mpr fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * y₁ i + b * y₂ i
      ≤ a * h i + b * h i :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha.le)
          (mul_le_mul_of_nonneg_left (hy₂ i) hb.le)
    _ = (a + b) * h i := (add_mul a b (h i)).symm
    _ = h i := by rw [hab, one_mul]

/-- When `∀ i, 0 < h i`, the origin `0 : m → ℝ` lies in the interior of
`Matrix.polyOutputSet h`. -/
theorem zero_mem_interior_polyOutputSet {m : Type*} [Finite m] {h : m → ℝ}
    (hh : ∀ i, 0 < h i) :
    (0 : m → ℝ) ∈ interior (polyOutputSet h) := by
  let U : Set (m → ℝ) := Set.pi Set.univ fun i ↦ Set.Iio (h i)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Iio
  have hU_sub : U ⊆ polyOutputSet h := fun y hy i ↦ (hy i (Set.mem_univ i)).le
  have h0U : (0 : m → ℝ) ∈ U := fun i _ ↦ hh i
  exact interior_maximal hU_sub hU_open h0U

/-- Automatic observability from bounded polyhedral constraints: if `∀ i, 0 ≤ h i` and the
polyhedral state constraint set $\{z \in \mathbb{R}^n : \forall i,\ (C z)_i \le h_i\}$ is
bounded, then `(A, C)` is observable for every `A : Matrix n n ℝ`. -/
theorem isObservable_of_isBounded_polyOutputSet {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {C : Matrix m n ℝ} {h : m → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hbdd : Bornology.IsBounded {z : n → ℝ | ∀ i, (C *ᵥ z) i ≤ h i}) :
    Matrix.IsObservable A C := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have hCx : C *ᵥ x = 0 := by simpa using hx 0
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  by_contra hx_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let t : ℝ := (|R| + 1) / ‖x‖
  have ht_pos : 0 < t := div_pos (by positivity) hx_pos
  have hmem : t • x ∈ {z : n → ℝ | ∀ i, (C *ᵥ z) i ≤ h i} := fun i ↦ by
    rw [mulVec_smul, Pi.smul_apply, hCx, Pi.zero_apply, smul_zero]
    exact hh i
  have hle : ‖t • x‖ ≤ R := hR (t • x) hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
  have hcalc : t * ‖x‖ = |R| + 1 := by
    dsimp only [t]
    field_simp [hx_pos.ne']
  linarith [le_abs_self R]

end PolyhedralOutputSets

end Matrix

/-! ## Part 2: Linear Output Admissible Sets and Finite Determination -/

namespace Dynamics

section OutputAdmissibleDefs

variable {n_x n_w : Type*} [Fintype n_x] [Fintype n_w]

/-- The `t`-step linear output admissible horizon $O_t$ for $x_{k+1} = A x_k + E w_k$ with state
constraint set `𝕏` and disturbance set `𝕎`, defined recursively via
`Dynamics.robustPrecursorAutIter`. -/
def linearOutputAdmissibleHorizon (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) (t : ℕ) : Set (n_x → ℝ) :=
  robustPrecursorAutIter (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕏 𝕎 t

/-- Function-level definitional unfolding of `Dynamics.linearOutputAdmissibleHorizon`. -/
theorem linearOutputAdmissibleHorizon_def (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    linearOutputAdmissibleHorizon A E 𝕏 𝕎 =
      robustPrecursorAutIter (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕏 𝕎 := by rfl

@[simp, grind =]
lemma linearOutputAdmissibleHorizon_zero (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    linearOutputAdmissibleHorizon A E 𝕏 𝕎 0 = 𝕏 := by
  rw [linearOutputAdmissibleHorizon_def, robustPrecursorAutIter_zero]

@[simp, grind =]
lemma linearOutputAdmissibleHorizon_succ (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    linearOutputAdmissibleHorizon A E 𝕏 𝕎 (t + 1) =
      robustPrecursorAut (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕎
        (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) ∩
        linearOutputAdmissibleHorizon A E 𝕏 𝕎 t := by
  rw [linearOutputAdmissibleHorizon_def, robustPrecursorAutIter_succ]

/-- The linear output admissible horizons form a decreasing sequence in the horizon `t`. -/
theorem linearOutputAdmissibleHorizon_antitone (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    Antitone (linearOutputAdmissibleHorizon A E 𝕏 𝕎) := by
  rw [linearOutputAdmissibleHorizon_def]
  exact robustPrecursorAutIter_antitone _ 𝕏 𝕎

/-- Every finite-horizon output admissible set is contained in `𝕏`. -/
theorem linearOutputAdmissibleHorizon_subset_init (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    linearOutputAdmissibleHorizon A E 𝕏 𝕎 t ⊆ 𝕏 := by
  rw [linearOutputAdmissibleHorizon_def]
  exact robustPrecursorAutIter_subset_init _ 𝕏 𝕎 t

/-- The **maximal output admissible set** $O_\infty = \bigcap_{t \in \mathbb{N}} O_t$ for
$x_{k+1} = A x_k + E w_k$ with state constraint set `𝕏` and disturbance set `𝕎`. -/
def linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) : Set (n_x → ℝ) :=
  ⋂ t : ℕ, linearOutputAdmissibleHorizon A E 𝕏 𝕎 t

/-- Definitional characterization of `Dynamics.linearOutputAdmissibleSet`. -/
theorem linearOutputAdmissibleSet_def (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    linearOutputAdmissibleSet A E 𝕏 𝕎 = ⋂ t : ℕ, linearOutputAdmissibleHorizon A E 𝕏 𝕎 t := by
  rfl

/-- Membership characterization of `Dynamics.linearOutputAdmissibleSet` as membership in every
finite horizon `Dynamics.linearOutputAdmissibleHorizon`. -/
lemma mem_linearOutputAdmissibleSet_iff_forall_horizon {A : Matrix n_x n_x ℝ}
    {E : Matrix n_x n_w ℝ} {𝕏 : Set (n_x → ℝ)} {𝕎 : Set (n_w → ℝ)} {x₀ : n_x → ℝ} :
    x₀ ∈ linearOutputAdmissibleSet A E 𝕏 𝕎 ↔
      ∀ t : ℕ, x₀ ∈ linearOutputAdmissibleHorizon A E 𝕏 𝕎 t := by
  rw [linearOutputAdmissibleSet_def, Set.mem_iInter]

/-- `linearOutputAdmissibleSet` is contained in every finite horizon
`linearOutputAdmissibleHorizon`. -/
theorem linearOutputAdmissibleSet_subset_horizon (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    linearOutputAdmissibleSet A E 𝕏 𝕎 ⊆ linearOutputAdmissibleHorizon A E 𝕏 𝕎 t := by
  rw [linearOutputAdmissibleSet_def]
  exact Set.iInter_subset _ t

/-- `linearOutputAdmissibleSet` is contained in `𝕏`. -/
theorem linearOutputAdmissibleSet_subset_init (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    linearOutputAdmissibleSet A E 𝕏 𝕎 ⊆ 𝕏 :=
  (linearOutputAdmissibleSet_subset_horizon A E 𝕏 𝕎 0).trans
    (by simp [linearOutputAdmissibleHorizon_zero])

/-- Exact trajectory characterization of `Dynamics.linearOutputAdmissibleHorizon` in terms of
`Matrix.disturbanceTrajectory`. -/
theorem mem_linearOutputAdmissibleHorizon_iff {A : Matrix n_x n_x ℝ} {E : Matrix n_x n_w ℝ}
    {𝕏 : Set (n_x → ℝ)} {𝕎 : Set (n_w → ℝ)} {t : ℕ} {x₀ : n_x → ℝ} :
    x₀ ∈ linearOutputAdmissibleHorizon A E 𝕏 𝕎 t ↔
      ∀ k ≤ t, ∀ w : ℕ → n_w → ℝ, (∀ j < k, w j ∈ 𝕎) →
        Matrix.disturbanceTrajectory A (0 : Matrix n_x Unit ℝ) E x₀ 0 w k ∈ 𝕏 := by
  induction t generalizing x₀ with
  | zero =>
    refine ⟨fun hx k hk w _ ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa using hx
    · simpa using h 0 le_rfl (fun _ _ ↦ 0) (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
  | succ t ih =>
    rw [linearOutputAdmissibleHorizon_succ, Set.mem_inter_iff, mem_robustPrecursorAut_iff, ih]
    constructor
    · rintro ⟨hstep, hprev⟩ k hk w hw
      rcases Nat.of_le_succ hk with hkt | rfl
      · exact hprev k hkt w hw
      · rw [Matrix.disturbanceTrajectory_add_one_eq_shift, Matrix.zero_mulVec, add_zero]
        have hw0 : w 0 ∈ 𝕎 := hw 0 (Nat.succ_pos t)
        exact (ih (x₀ := A *ᵥ x₀ + E *ᵥ w 0)).mp (hstep (w 0) hw0) t le_rfl
          (fun j ↦ w (j + 1)) fun j hj ↦ hw (j + 1) (Nat.add_lt_add_right hj 1)
    · intro h
      refine ⟨fun w₀ hw₀ ↦ (ih (x₀ := A *ᵥ x₀ + E *ᵥ w₀)).mpr fun k hk w' hw' ↦ ?_,
        fun k hk w hw ↦ h k (Nat.le_succ_of_le hk) w hw⟩
      let w : ℕ → n_w → ℝ := fun j ↦ match j with | 0 => w₀ | j + 1 => w' j
      have hw : ∀ j < k + 1, w j ∈ 𝕎 := fun j hj ↦ by
        cases j with
        | zero => exact hw₀
        | succ j => exact hw' j (Nat.lt_of_succ_lt_succ hj)
      have htraj := h (k + 1) (Nat.succ_le_succ hk) w hw
      rwa [Matrix.disturbanceTrajectory_add_one_eq_shift, Matrix.zero_mulVec, add_zero] at htraj

/-- Exact trajectory characterization of `Dynamics.linearOutputAdmissibleSet` in terms of
`Matrix.disturbanceTrajectory`. -/
theorem mem_linearOutputAdmissibleSet_iff {A : Matrix n_x n_x ℝ} {E : Matrix n_x n_w ℝ}
    {𝕏 : Set (n_x → ℝ)} {𝕎 : Set (n_w → ℝ)} {x₀ : n_x → ℝ} :
    x₀ ∈ linearOutputAdmissibleSet A E 𝕏 𝕎 ↔
      ∀ (k : ℕ) (w : ℕ → n_w → ℝ), (∀ j < k, w j ∈ 𝕎) →
        Matrix.disturbanceTrajectory A (0 : Matrix n_x Unit ℝ) E x₀ 0 w k ∈ 𝕏 := by
  rw [mem_linearOutputAdmissibleSet_iff_forall_horizon]
  simp_rw [mem_linearOutputAdmissibleHorizon_iff]
  exact ⟨fun h k w hw ↦ h k k le_rfl w hw, fun h t k _ w hw ↦ h k w hw⟩

/-- `Dynamics.linearOutputAdmissibleSet` is always a robust positive invariant set for
`fun x w ↦ A *ᵥ x + E *ᵥ w` inside `𝕏` under `𝕎`. -/
theorem isRobustPositiveInvariantSet_linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ)
    (E : Matrix n_x n_w ℝ) (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕏 𝕎
      (linearOutputAdmissibleSet A E 𝕏 𝕎) := by
  refine ⟨linearOutputAdmissibleSet_subset_init A E 𝕏 𝕎, fun x hx w hw ↦ ?_⟩
  rw [mem_linearOutputAdmissibleSet_iff_forall_horizon] at hx ⊢
  intro t
  have hsucc := hx (t + 1)
  rw [linearOutputAdmissibleHorizon_succ, Set.mem_inter_iff, mem_robustPrecursorAut_iff] at hsucc
  exact hsucc.1 w hw

/-- `Dynamics.linearOutputAdmissibleSet` is the greatest robust positive invariant set for
`fun x w ↦ A *ᵥ x + E *ᵥ w` inside `𝕏` under `𝕎`. -/
theorem isGreatest_linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    (𝕏 : Set (n_x → ℝ)) (𝕎 : Set (n_w → ℝ)) :
    IsGreatest
      {Ω : Set (n_x → ℝ) | IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕏 𝕎 Ω}
      (linearOutputAdmissibleSet A E 𝕏 𝕎) := by
  refine ⟨isRobustPositiveInvariantSet_linearOutputAdmissibleSet A E 𝕏 𝕎, fun Ω hΩ x hx ↦ ?_⟩
  rw [mem_linearOutputAdmissibleSet_iff_forall_horizon]
  intro t
  rw [linearOutputAdmissibleHorizon_def]
  exact subset_robustPrecursorAutIter_of_isRobustPositiveInvariantSet hΩ t hx

end OutputAdmissibleDefs

section TopologyAndConvexity

variable {n_x n_w : Type*} [Fintype n_x] [Fintype n_w]

private lemma continuous_mulVec_add (A : Matrix n_x n_x ℝ) (v : n_x → ℝ) :
    Continuous (fun x : n_x → ℝ ↦ A *ᵥ x + v) :=
  (Matrix.mulVecLin A).continuous_of_finiteDimensional.add continuous_const

/-- Closedness of `𝕏` implies closedness of every finite output admissible horizon. -/
theorem isClosed_linearOutputAdmissibleHorizon (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    IsClosed (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) := by
  induction t with
  | zero => simpa using h𝕏
  | succ t ih =>
    rw [linearOutputAdmissibleHorizon_succ]
    refine IsClosed.inter ?_ ih
    have hpre : robustPrecursorAut (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕎
          (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) =
        ⋂ w : 𝕎, (fun x ↦ A *ᵥ x + E *ᵥ w.val) ⁻¹'
          (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) := by
      ext x; simp [mem_robustPrecursorAut_iff]
    rw [hpre]
    exact isClosed_iInter fun w ↦ ih.preimage (continuous_mulVec_add A (E *ᵥ w.val))

/-- Closedness of `𝕏` implies closedness of the maximal output admissible set. -/
theorem isClosed_linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏) (𝕎 : Set (n_w → ℝ)) :
    IsClosed (linearOutputAdmissibleSet A E 𝕏 𝕎) := by
  rw [linearOutputAdmissibleSet_def]
  exact isClosed_iInter fun t ↦ isClosed_linearOutputAdmissibleHorizon A E h𝕏 𝕎 t

/-- Convexity of `𝕏` implies convexity of every finite output admissible horizon. -/
theorem convex_linearOutputAdmissibleHorizon (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    Convex ℝ (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) := by
  induction t with
  | zero => simpa using h𝕏
  | succ t ih =>
    rw [linearOutputAdmissibleHorizon_succ]
    refine Convex.inter ?_ ih
    have hpre : robustPrecursorAut (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕎
          (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) =
        ⋂ w : 𝕎, ((AffineMap.mk (fun x ↦ A *ᵥ x + E *ᵥ w.val) (Matrix.mulVecLin A)
          fun x y ↦ by simp only [vadd_eq_add, Matrix.mulVec_add, Matrix.mulVecLin_apply]; abel) ⁻¹'
          (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t)) := by
      ext x; simp [mem_robustPrecursorAut_iff]
    rw [hpre]
    exact convex_iInter fun _ ↦ ih.affine_preimage _

/-- Convexity of `𝕏` implies convexity of the maximal output admissible set. -/
theorem convex_linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) (𝕎 : Set (n_w → ℝ)) :
    Convex ℝ (linearOutputAdmissibleSet A E 𝕏 𝕎) := by
  rw [linearOutputAdmissibleSet_def]
  exact convex_iInter fun t ↦ convex_linearOutputAdmissibleHorizon A E h𝕏 𝕎 t

/-- If `𝕏` is closed and `linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν` is bounded, then every
subsequent horizon `t ≥ ν` is compact. -/
theorem isCompact_linearOutputAdmissibleHorizon (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏) (𝕎 : Set (n_w → ℝ)) {ν t : ℕ} (hνt : ν ≤ t)
    (hBdd : Bornology.IsBounded (linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν)) :
    IsCompact (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_linearOutputAdmissibleHorizon A E h𝕏 𝕎 t,
      hBdd.subset (linearOutputAdmissibleHorizon_antitone A E 𝕏 𝕎 hνt)⟩

/-- If `𝕏` is closed and bounded, then every finite output admissible horizon is compact. -/
theorem isCompact_linearOutputAdmissibleHorizon_of_isBounded (A : Matrix n_x n_x ℝ)
    (E : Matrix n_x n_w ℝ) {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏)
    (hBdd : Bornology.IsBounded 𝕏) (𝕎 : Set (n_w → ℝ)) (t : ℕ) :
    IsCompact (linearOutputAdmissibleHorizon A E 𝕏 𝕎 t) :=
  isCompact_linearOutputAdmissibleHorizon A E h𝕏 𝕎 (Nat.zero_le t)
    (by simpa [linearOutputAdmissibleHorizon_zero] using hBdd)

/-- If `𝕏` is closed and some horizon `linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν` is bounded, then
`linearOutputAdmissibleSet A E 𝕏 𝕎` is compact. -/
theorem isCompact_linearOutputAdmissibleSet (A : Matrix n_x n_x ℝ) (E : Matrix n_x n_w ℝ)
    {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏) (𝕎 : Set (n_w → ℝ)) {ν : ℕ}
    (hBdd : Bornology.IsBounded (linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν)) :
    IsCompact (linearOutputAdmissibleSet A E 𝕏 𝕎) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_linearOutputAdmissibleSet A E h𝕏 𝕎,
      hBdd.subset (linearOutputAdmissibleSet_subset_horizon A E 𝕏 𝕎 ν)⟩

/-- If `𝕏` is closed and bounded, then `linearOutputAdmissibleSet A E 𝕏 𝕎` is compact. -/
theorem isCompact_linearOutputAdmissibleSet_of_isBounded (A : Matrix n_x n_x ℝ)
    (E : Matrix n_x n_w ℝ) {𝕏 : Set (n_x → ℝ)} (h𝕏 : IsClosed 𝕏)
    (hBdd : Bornology.IsBounded 𝕏) (𝕎 : Set (n_w → ℝ)) :
    IsCompact (linearOutputAdmissibleSet A E 𝕏 𝕎) :=
  isCompact_linearOutputAdmissibleSet A E h𝕏 𝕎 (ν := 0)
    (by simpa [linearOutputAdmissibleHorizon_zero] using hBdd)

end TopologyAndConvexity

section FiniteDetermination

variable {n_x n_w n_y : Type*} [Fintype n_x] [DecidableEq n_x] [Fintype n_w] [Finite n_y]

private lemma disturbanceTrajectory_zero_control_eq_pow_add_sum (A : Matrix n_x n_x ℝ)
    (E : Matrix n_x n_w ℝ) (x₀ : n_x → ℝ) (w : ℕ → n_w → ℝ) (k : ℕ) :
    Matrix.disturbanceTrajectory A (0 : Matrix n_x Unit ℝ) E x₀ 0 w k =
      (A ^ k) *ᵥ x₀ + ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ (E *ᵥ w j) := by
  simpa using Matrix.disturbanceTrajectory_eq_pow_add_sum A (0 : Matrix n_x Unit ℝ) E x₀ 0 w k

private lemma exists_nat_mulVec_abs_le_of_isSchurStable {A : Matrix n_x n_x ℝ}
    (hA : A.IsSchurStable) (C : Matrix n_y n_x ℝ) {R ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ x : n_x → ℝ, ‖x‖ ≤ R → ∀ r : n_y, |(C *ᵥ ((A ^ t) *ᵥ x)) r| ≤ ε := by
  have := Fintype.ofFinite n_y
  have hlimA : Tendsto (fun t : ℕ ↦ A ^ t) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hA
  have hr_threshold : ∀ r : n_y, ∃ N : ℕ, ∀ t ≥ N, R * ∑ j : n_x, |(C * A ^ t) r j| ≤ ε :=
    fun r ↦ by
      have hcont : Continuous (fun M : Matrix n_x n_x ℝ ↦ R * ∑ j : n_x, |(C * M) r j|) := by
        fun_prop
      have h0 : R * ∑ j : n_x, |(C * (0 : Matrix n_x n_x ℝ)) r j| = 0 := by simp [Matrix.mul_zero]
      have hlim : Tendsto (fun t : ℕ ↦ R * ∑ j : n_x, |(C * A ^ t) r j|) atTop (𝓝 0) :=
        h0 ▸ (hcont.tendsto 0).comp hlimA
      exact eventually_atTop.mp (hlim.eventually (ge_mem_nhds hε))
  choose N_fn hN_fn using hr_threshold
  refine ⟨Finset.univ.sup N_fn, fun t ht x hx r ↦ ?_⟩
  rw [Matrix.mulVec_mulVec]
  calc |((C * A ^ t) *ᵥ x) r|
      = |∑ j : n_x, (C * A ^ t) r j * x j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : n_x, |(C * A ^ t) r j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : n_x, |(C * A ^ t) r j| * R := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x j).trans hx) (abs_nonneg _)
    _ = R * ∑ j : n_x, |(C * A ^ t) r j| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ε := hN_fn r t ((Finset.le_sup (Finset.mem_univ r)).trans ht)

/-- **Gilbert–Tan / Gilbert–Kolmanovsky finite determination theorem**: if `A` is Schur stable,
`𝕏 = {x | ∀ r, (C *ᵥ x) r ≤ h r}`, some horizon `ν` is bounded, and the disturbance convolution
satisfies a uniform margin `ε > 0` inside `h`, then the output admissible horizons stabilize at some
finite step `t_star ≥ ν`, equal `linearOutputAdmissibleSet`, and form the greatest robust positive
invariant set inside `𝕏` under `𝕎`. -/
theorem exists_linearOutputAdmissibleHorizon_succ_eq {A : Matrix n_x n_x ℝ} (hA : A.IsSchurStable)
    (E : Matrix n_x n_w ℝ) (C : Matrix n_y n_x ℝ) (h : n_y → ℝ) (𝕎 : Set (n_w → ℝ)) {ν : ℕ}
    (hBdd : Bornology.IsBounded
      (linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 ν))
    (hMargin : ∃ ε > 0, ∀ (t : ℕ) (w : ℕ → n_w → ℝ), (∀ j < t, w j ∈ 𝕎) →
      ∀ r : n_y, (C *ᵥ (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))) r ≤ h r - ε) :
    ∃ t_star : ℕ, ν ≤ t_star ∧
      (∀ t ≥ t_star,
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 t =
          linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎
            t_star) ∧
      linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 =
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 t_star ∧
      IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w)
        {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎) ∧
      IsGreatest
        {Ω : Set (n_x → ℝ) |
          IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w)
            {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 Ω}
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎) := by
  let 𝕏 : Set (n_x → ℝ) := {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r}
  obtain ⟨R₀, hR₀⟩ := hBdd.subset_closedBall 0
  have hball : ∀ x ∈ linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν, ‖x‖ ≤ R₀ := fun x hx ↦
    mem_closedBall_zero_iff.mp (hR₀ hx)
  obtain ⟨ε, hε_pos, hε⟩ := hMargin
  obtain ⟨N, hN⟩ := exists_nat_mulVec_abs_le_of_isSchurStable hA C (R := R₀) hε_pos
  let t_star : ℕ := max ν N
  have hν_le : ν ≤ t_star := le_max_left _ _
  have hN_le : N ≤ t_star + 1 := (le_max_right ν N).trans (Nat.le_succ _)
  have hfix :
      linearOutputAdmissibleHorizon A E 𝕏 𝕎 (t_star + 1) =
        linearOutputAdmissibleHorizon A E 𝕏 𝕎 t_star := by
    refine Set.Subset.antisymm (linearOutputAdmissibleHorizon_antitone A E 𝕏 𝕎 (Nat.le_succ _))
      fun x₀ hx₀ ↦ ?_
    rw [mem_linearOutputAdmissibleHorizon_iff]
    intro k hk w hw
    rcases Nat.of_le_succ hk with hkt | rfl
    · exact (mem_linearOutputAdmissibleHorizon_iff.mp hx₀) k hkt w hw
    · rw [disturbanceTrajectory_zero_control_eq_pow_add_sum]
      intro r
      rw [Matrix.mulVec_add, Pi.add_apply]
      have hx₀ν : x₀ ∈ linearOutputAdmissibleHorizon A E 𝕏 𝕎 ν :=
        linearOutputAdmissibleHorizon_antitone A E 𝕏 𝕎 hν_le hx₀
      have hterm1 : (C *ᵥ ((A ^ (t_star + 1)) *ᵥ x₀)) r ≤ ε :=
        (le_abs_self _).trans (hN (t_star + 1) hN_le x₀ (hball x₀ hx₀ν) r)
      linarith [hε (t_star + 1) w hw r]
  have hstab : ∀ t ≥ t_star,
      linearOutputAdmissibleHorizon A E 𝕏 𝕎 t = linearOutputAdmissibleHorizon A E 𝕏 𝕎 t_star := by
    intro t ht
    rw [linearOutputAdmissibleHorizon_def]
    exact robustPrecursorAutIter_eq_of_succ_eq
      (by simpa [← linearOutputAdmissibleHorizon_def] using hfix) ht
  have hset : linearOutputAdmissibleSet A E 𝕏 𝕎 = linearOutputAdmissibleHorizon A E 𝕏 𝕎 t_star := by
    refine Set.Subset.antisymm (linearOutputAdmissibleSet_subset_horizon A E 𝕏 𝕎 t_star)
      fun x hx ↦ mem_linearOutputAdmissibleSet_iff_forall_horizon.mpr fun t ↦ ?_
    rcases le_or_gt t t_star with hle | hlt
    · exact linearOutputAdmissibleHorizon_antitone A E 𝕏 𝕎 hle hx
    · rw [hstab t hlt.le]; exact hx
  exact ⟨t_star, hν_le, hstab, hset,
    isRobustPositiveInvariantSet_linearOutputAdmissibleSet A E 𝕏 𝕎,
    isGreatest_linearOutputAdmissibleSet A E 𝕏 𝕎⟩

/-- Convenience specialization of `Dynamics.exists_linearOutputAdmissibleHorizon_succ_eq` when the
initial polyhedral constraint set `𝕏 = {x | ∀ r, (C *ᵥ x) r ≤ h r}` itself is bounded (`ν = 0`). -/
theorem exists_linearOutputAdmissibleHorizon_succ_eq_of_isBounded {A : Matrix n_x n_x ℝ}
    (hA : A.IsSchurStable) (E : Matrix n_x n_w ℝ) (C : Matrix n_y n_x ℝ) (h : n_y → ℝ)
    (𝕎 : Set (n_w → ℝ))
    (h𝕏 : Bornology.IsBounded {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r})
    (hMargin : ∃ ε > 0, ∀ (t : ℕ) (w : ℕ → n_w → ℝ), (∀ j < t, w j ∈ 𝕎) →
      ∀ r : n_y, (C *ᵥ (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))) r ≤ h r - ε) :
    ∃ t_star : ℕ,
      (∀ t ≥ t_star,
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 t =
          linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎
            t_star) ∧
      linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 =
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 t_star ∧
      IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w)
        {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎) ∧
      IsGreatest
        {Ω : Set (n_x → ℝ) |
          IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w)
            {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎 Ω}
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} 𝕎) := by
  obtain ⟨t_star, -, hstab, hset, hinv, hgreat⟩ :=
    exists_linearOutputAdmissibleHorizon_succ_eq hA E C h 𝕎 (ν := 0)
      (by simpa [linearOutputAdmissibleHorizon_zero] using h𝕏) hMargin
  exact ⟨t_star, hstab, hset, hinv, hgreat⟩

/-- **Zero-disturbance Gilbert–Tan finite determination corollary**: for `𝕎 = {0}` and strictly
positive bounds `∀ r, 0 < h r`, finite determination holds and `linearOutputAdmissibleSet` is the
greatest positive invariant set for `x ↦ A *ᵥ x` inside `{x | ∀ r, (C *ᵥ x) r ≤ h r}`. -/
theorem exists_linearOutputAdmissibleHorizon_succ_eq_zero_disturbance {A : Matrix n_x n_x ℝ}
    (hA : A.IsSchurStable) (E : Matrix n_x n_w ℝ) (C : Matrix n_y n_x ℝ) {h : n_y → ℝ}
    (hh : ∀ r : n_y, 0 < h r) {ν : ℕ}
    (hBdd : Bornology.IsBounded
      (linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0} ν)) :
    ∃ t_star : ℕ, ν ≤ t_star ∧
      (∀ t ≥ t_star,
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0} t =
          linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0}
            t_star) ∧
      linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0} =
        linearOutputAdmissibleHorizon A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0} t_star ∧
      IsPositiveInvariantSet (fun x ↦ A *ᵥ x)
        {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r}
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0}) ∧
      IsGreatest
        {Ω : Set (n_x → ℝ) |
          IsPositiveInvariantSet (fun x ↦ A *ᵥ x) {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} Ω}
        (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0}) := by
  have := Fintype.ofFinite n_y
  have hMargin : ∃ ε > 0, ∀ (t : ℕ) (w : ℕ → n_w → ℝ), (∀ j < t, w j ∈ ({0} : Set (n_w → ℝ))) →
      ∀ r : n_y,
        (C *ᵥ (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))) r ≤ h r - ε := by
    by_cases hny : Nonempty n_y
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty h,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hh r, fun t w hw r ↦ ?_⟩
      have hzero : (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Set.mem_singleton_iff.mp (hw j (Finset.mem_range.mp hj)), Matrix.mulVec_zero,
            Matrix.mulVec_zero]
      rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
      exact sub_nonneg.mpr (Finset.inf'_le h (Finset.mem_univ r))
    · exact ⟨1, zero_lt_one, fun _ _ _ r ↦ IsEmpty.elim (not_nonempty_iff.mp hny) r⟩
  obtain ⟨t_star, hν_le, hstab, hset, hinv, hgreat⟩ :=
    exists_linearOutputAdmissibleHorizon_succ_eq hA E C h {0} hBdd hMargin
  have hinv' : IsPositiveInvariantSet (fun x ↦ A *ᵥ x)
      {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r}
      (linearOutputAdmissibleSet A E {x : n_x → ℝ | ∀ r : n_y, (C *ᵥ x) r ≤ h r} {0}) := by
    simpa [isRobustPositiveInvariantSet_singleton_zero_iff] using hinv
  refine ⟨t_star, hν_le, hstab, hset, hinv', ⟨hinv', fun Ω hΩ ↦ hgreat.2 ?_⟩⟩
  simpa [isRobustPositiveInvariantSet_singleton_zero_iff] using hΩ

end FiniteDetermination

section WitnessesAndSharpness

private noncomputable def witnessC : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0

private lemma witnessC_mulVec (x : Fin 2 → ℝ) :
    (∀ r : Fin 4, (witnessC *ᵥ x) r ≤ 1) ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  have hm : ∀ r : Fin 4, (witnessC *ᵥ x) r =
      if r = 0 then x 0 else if r = 1 then -x 0 else if r = 2 then x 1 else -x 1 := fun r ↦ by
    fin_cases r <;> simp [witnessC, Matrix.mulVec, dotProduct]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [hm] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
    exact ⟨abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩⟩
  · rintro ⟨hx0, hx1⟩ r
    rw [abs_le] at hx0 hx1
    fin_cases r <;> simp only [hm] <;> norm_num <;> linarith

/-- Explicit example on `Fin 2 → ℝ` satisfying every hypothesis of the Gilbert–Tan theorem
with nonzero disturbance set `𝕎 = [-1/4, 1/4]²` and uniform margin `ε = 1/2`. -/
private theorem exists_linearOutputAdmissibleSet_nontrivial_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 4) (Fin 2) ℝ) (h : Fin 4 → ℝ) (𝕎 : Set (Fin 2 → ℝ)),
      let 𝕏 := {x : Fin 2 → ℝ | ∀ r : Fin 4, (C *ᵥ x) r ≤ h r}
      A.IsSchurStable ∧ Bornology.IsBounded 𝕏 ∧ IsClosed 𝕏 ∧ Convex ℝ 𝕏 ∧
      (0 : Fin 2 → ℝ) ∈ 𝕏 ∧ (∃ x ∈ 𝕏, x ≠ 0) ∧
      (0 : Fin 2 → ℝ) ∈ 𝕎 ∧ (∃ w ∈ 𝕎, w ≠ 0) ∧
      (∃ ε > 0, ∀ (t : ℕ) (w : ℕ → Fin 2 → ℝ), (∀ j < t, w j ∈ 𝕎) →
        ∀ r, (C *ᵥ (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))) r ≤ h r - ε) ∧
      linearOutputAdmissibleSet A E 𝕏 𝕎 = 𝕏 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let E : Matrix (Fin 2) (Fin 2) ℝ := 1
  let h : Fin 4 → ℝ := fun _ ↦ 1
  let 𝕎 : Set (Fin 2 → ℝ) := {w | ∀ i, |w i| ≤ 1 / 4}
  let 𝕏 : Set (Fin 2 → ℝ) := {x | ∀ r, (witnessC *ᵥ x) r ≤ h r}
  have h𝕏_eq : 𝕏 = Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    ext x
    simp only [𝕏, h, Set.mem_ofPred_eq, witnessC_mulVec, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, Fin.forall_fin_two]
  have hne𝕏 : ∃ x ∈ 𝕏, x ≠ 0 := ⟨fun _ ↦ 1, by
    rw [h𝕏_eq, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp, fun h0 ↦ by simpa using congr_fun h0 0⟩
  have hne𝕎 : ∃ w ∈ 𝕎, w ≠ 0 :=
    ⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, fun h0 ↦ by have := congr_fun h0 0; norm_num at this⟩
  have hMargin : ∃ ε > 0, ∀ (t : ℕ) (w : ℕ → Fin 2 → ℝ), (∀ j < t, w j ∈ 𝕎) →
      ∀ r, (witnessC *ᵥ (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))) r ≤ h r - ε := by
    refine ⟨1 / 2, by norm_num, fun t w hw r ↦ ?_⟩
    have hsum_bd : ∀ i : Fin 2,
        |(∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j)) i| ≤ 1 / 2 := fun i ↦ by
      rw [Finset.sum_apply]
      calc |∑ j ∈ Finset.range t, ((A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j)) i|
          ≤ ∑ j ∈ Finset.range t, |((A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j)) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range t, ((1 / 2 : ℝ) ^ (t - 1 - j) * (1 / 4 : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              simp only [A, E, smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec,
                Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact mul_le_mul_of_nonneg_left (hw j (Finset.mem_range.mp hj) i) (by positivity)
        _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j := by
            rw [← Finset.sum_mul, mul_comm, Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) t]
        _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le t) (by norm_num)
        _ = 1 / 2 := by norm_num
    have h_abs : ∀ i : Fin 2,
        |(2 : ℝ) * (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j)) i| ≤ 1 := fun i ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hsum_bd i]
    have hr := ((witnessC_mulVec
      ((2 : ℝ) • ∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) *ᵥ (E *ᵥ w j))).mpr ⟨h_abs 0, h_abs 1⟩) r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hr
    change _ ≤ h r - 1 / 2; dsimp only [h]; linarith
  have hinv : IsRobustPositiveInvariantSet (fun x w ↦ A *ᵥ x + E *ᵥ w) 𝕏 𝕎 𝕏 := by
    refine ⟨Set.Subset.rfl, fun x hx w hw ↦ ?_⟩
    simp only [𝕏, h, Set.mem_ofPred_eq, witnessC_mulVec] at hx ⊢
    refine ⟨?_, ?_⟩ <;> {
      simp only [A, E, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      first | linarith [hx.1, hw 0] | linarith [hx.2, hw 1] }
  exact ⟨A, E, witnessC, h, 𝕎, Matrix.isSchurStable_smul_one (by norm_num),
    show Bornology.IsBounded 𝕏 from h𝕏_eq ▸ Metric.isBounded_closedBall,
    show IsClosed 𝕏 from h𝕏_eq ▸ Metric.isClosed_closedBall,
    show Convex ℝ 𝕏 from h𝕏_eq ▸ convex_closedBall 0 1,
    show (0 : Fin 2 → ℝ) ∈ 𝕏 from by
      rw [h𝕏_eq, Metric.mem_closedBall, dist_zero_right, norm_zero]; exact zero_le_one,
    hne𝕏, fun _ ↦ by norm_num, hne𝕎, hMargin,
    Set.Subset.antisymm (linearOutputAdmissibleSet_subset_init A E 𝕏 𝕎)
      ((isGreatest_linearOutputAdmissibleSet A E 𝕏 𝕎).2 hinv)⟩

private noncomputable def sharpA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 / 10 | 0, 1 => -(4 / 10) | 1, 0 => 4 / 10 | 1, 1 => 3 / 10
    | 2, 2 => 1 / 2 | _, _ => 0

private noncomputable def sharpC : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 2 => -1 | 1, 0 => 1 | 2, 0 => -1
    | 3, 1 => 1 | 4, 1 => -1 | 5, 2 => 1 | 6, 2 => -1 | _, _ => 0

private noncomputable def sharpH : Fin 7 → ℝ := fun r ↦ if r = 0 then 0 else 2

private noncomputable def sharpZ : ℂ := ⟨3 / 5, 4 / 5⟩

private lemma norm_sharpZ : ‖sharpZ‖ = 1 := by
  have hsq : ‖sharpZ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]; simp [Complex.normSq_apply, sharpZ]; norm_num
  nlinarith [norm_nonneg sharpZ]

private lemma sharpZ_pow_mul_star (k : ℕ) : sharpZ ^ k * star (sharpZ ^ k) = 1 := by
  change sharpZ ^ k * starRingEnd ℂ (sharpZ ^ k) = 1
  rw [Complex.mul_conj', norm_pow, norm_sharpZ]; norm_num

private lemma sharpA_isSchurStable : sharpA.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound]
  refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k x ↦ ?_⟩
  have hstep : ∀ y : Fin 3 → ℝ,
      (sharpA *ᵥ y) ⬝ᵥ (sharpA *ᵥ y) = (1 / 4 : ℝ) * (y ⬝ᵥ y) := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, sharpA, Matrix.of_apply]; ring
  have hpow : ∀ m : ℕ, ((sharpA ^ m) *ᵥ x) ⬝ᵥ ((sharpA ^ m) *ᵥ x) = (1 / 4 : ℝ) ^ m * (x ⬝ᵥ x) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, pow_succ']; ring
  rw [hpow k, show (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), one_mul]

private lemma sharpC_mulVec_iff (x : Fin 3 → ℝ) :
    (∀ r : Fin 7, (sharpC *ᵥ x) r ≤ sharpH r) ↔
      x 0 ≤ x 2 ∧ |x 0| ≤ 2 ∧ |x 1| ≤ 2 ∧ |x 2| ≤ 2 := by
  have hmul : ∀ r : Fin 7, (sharpC *ᵥ x) r =
      if r = 0 then x 0 - x 2 else if r = 1 then x 0 else if r = 2 then -x 0 else
      if r = 3 then x 1 else if r = 4 then -x 1 else if r = 5 then x 2 else -x 2 := fun r ↦ by
    fin_cases r <;> simp [sharpC, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp only [hmul, sharpH] at h0 h1 h2 h3 h4 h5 h6; norm_num at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, h3⟩,
      abs_le.mpr ⟨by linarith, h5⟩⟩
  · rintro ⟨h0, h1, h2, h3⟩ r
    rw [abs_le] at h1 h2 h3
    fin_cases r <;> simp only [hmul, sharpH] <;> norm_num <;> linarith

private def rotPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => (3 * (rotPair m).1 - 4 * (rotPair m).2, 4 * (rotPair m).1 + 3 * (rotPair m).2)

private lemma rotPair_mod_five : ∀ m : ℕ, 1 ≤ m → (rotPair m).1 % 5 = 3 ∧ (rotPair m).2 % 5 = 4
  | 0, hm => by omega
  | 1, _ => by simp [rotPair]
  | m + 2, _ => by
    have ih := rotPair_mod_five (m + 1) (by omega)
    change (3 * (rotPair (m + 1)).1 - 4 * (rotPair (m + 1)).2) % 5 = 3 ∧
      (4 * (rotPair (m + 1)).1 + 3 * (rotPair (m + 1)).2) % 5 = 4
    omega

private lemma sharpA_pow_mulVec_apply (k : ℕ) (x : Fin 3 → ℝ) :
    let c : ℂ := ((1 / 2 : ℝ) ^ k : ℂ) * (sharpZ ^ k * ⟨x 0, x 1⟩)
    ((sharpA ^ k) *ᵥ x) 0 = c.re ∧ ((sharpA ^ k) *ᵥ x) 1 = c.im ∧
      ((sharpA ^ k) *ᵥ x) 2 = (1 / 2 : ℝ) ^ k * x 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set y := (sharpA ^ k) *ᵥ x
    obtain ⟨hy0, hy1, hy2⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sharpA, Matrix.of_apply,
        hy0, hy1, hy2, pow_succ', sharpZ, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring

private lemma sharpZ_pow_re_lt_one {m : ℕ} (hm : 1 ≤ m) : (sharpZ ^ m).re < 1 := by
  have hpow_int : ∀ n : ℕ, (⟨3, 4⟩ : ℂ) ^ n = ⟨((rotPair n).1 : ℝ), ((rotPair n).2 : ℝ)⟩ :=
    fun n ↦ by
      induction n with
      | zero => apply Complex.ext <;> simp [rotPair]
      | succ n ih =>
        rw [pow_succ, ih]
        apply Complex.ext <;> simp [rotPair, Complex.mul_re, Complex.mul_im] <;> ring
  have hz₀_eq : sharpZ = ((1 / 5 : ℝ) : ℂ) * ⟨3, 4⟩ := by
    apply Complex.ext <;> simp [sharpZ] <;> norm_num
  have him_ne : (sharpZ ^ m).im ≠ 0 := by
    rw [hz₀_eq, mul_pow, hpow_int m]
    have hmod := (rotPair_mod_five m hm).2
    have hq : ((rotPair m).2 : ℝ) ≠ 0 := by exact_mod_cast (show (rotPair m).2 ≠ 0 by omega)
    have hpow_real : (((1 / 5 : ℝ) : ℂ) ^ m) = (((1 / 5 : ℝ) ^ m : ℝ) : ℂ) := by norm_cast
    rw [hpow_real, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hq
  have hsq : (sharpZ ^ m).re ^ 2 + (sharpZ ^ m).im ^ 2 = 1 := by
    have h1 : ‖sharpZ ^ m‖ ^ 2 = 1 := by rw [norm_pow, norm_sharpZ]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    linarith
  nlinarith [sq_pos_iff.mpr him_ne]

/-- **Sharpness of strict positive margin (`ε > 0`)**: there exist a Schur-stable `3 × 3` matrix
`A` and a compact polyhedral set `𝕏 = {x | ∀ r, (C *ᵥ x) r ≤ h r}` with `∀ r, 0 ≤ h r` (and zero
boundary `h 0 = 0`) such that under zero disturbance `𝕎 = {0}`, every step strictly shrinks
`O_{t+1} ≠ O_t` and finite determination fails. -/
theorem exists_not_finitelyDetermined_linearOutputAdmissibleHorizon :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (E : Matrix (Fin 3) (Fin 1) ℝ)
      (C : Matrix (Fin 7) (Fin 3) ℝ) (h : Fin 7 → ℝ),
      let 𝕏 := {x : Fin 3 → ℝ | ∀ r : Fin 7, (C *ᵥ x) r ≤ h r}
      A.IsSchurStable ∧ Bornology.IsBounded 𝕏 ∧ IsClosed 𝕏 ∧ (∀ r, 0 ≤ h r) ∧
      (∀ t : ℕ,
        linearOutputAdmissibleHorizon A E 𝕏 {0} (t + 1) ≠
          linearOutputAdmissibleHorizon A E 𝕏 {0} t) ∧
      (∀ t : ℕ,
        linearOutputAdmissibleSet A E 𝕏 {0} ≠
          linearOutputAdmissibleHorizon A E 𝕏 {0} t) := by
  let 𝕏 : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ r : Fin 7, (sharpC *ᵥ x) r ≤ sharpH r}
  have hBdd : Bornology.IsBounded 𝕏 := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 2)).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, sharpC_mulVec_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> rw [Real.norm_eq_abs]
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
  have hClosed : IsClosed 𝕏 := by
    have hpre : 𝕏 = ⋂ r : Fin 7, (fun x : Fin 3 → ℝ ↦ (sharpC *ᵥ x) r) ⁻¹' Set.Iic (sharpH r) := by
      ext x; simp [𝕏]
    rw [hpre]
    exact isClosed_iInter fun r ↦ isClosed_Iic.preimage
      ((continuous_apply r).comp (Matrix.mulVecLin sharpC).continuous_of_finiteDimensional)
  have hh0 : ∀ r, 0 ≤ sharpH r := fun r ↦ by fin_cases r <;> norm_num [sharpH]
  have hne : ∀ t : ℕ,
      linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} (t + 1) ≠
        linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} t := by
    intro t heq
    have hne_range : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
    let M : ℝ := (Finset.range (t + 1)).sup' hne_range fun k ↦ max 0 (sharpZ ^ (t + 1 - k)).re
    have hM0 : 0 ≤ M :=
      (le_max_left 0 _).trans (Finset.le_sup' (fun k ↦ max 0 (sharpZ ^ (t + 1 - k)).re)
        (Finset.mem_range.mpr (Nat.succ_pos t)))
    have hM1 : M < 1 := by
      obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hne_range
        (fun k ↦ max 0 (sharpZ ^ (t + 1 - k)).re)
      rw [show M = _ from hmax]
      exact max_lt zero_lt_one (sharpZ_pow_re_lt_one (by have := Finset.mem_range.mp hk; omega))
    let r : ℝ := 2 / (1 + M)
    have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
    have hr2 : r ≤ 2 := by dsimp [r]; rw [div_le_iff₀ (by linarith)]; linarith
    have hr_mul : ∀ k ≤ t, r * (sharpZ ^ (t + 1 - k)).re < 1 := fun k hk ↦ by
      have hkM : (sharpZ ^ (t + 1 - k)).re ≤ M :=
        (le_max_right 0 _).trans (Finset.le_sup' (fun j ↦ max 0 (sharpZ ^ (t + 1 - j)).re)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      calc r * (sharpZ ^ (t + 1 - k)).re ≤ r * M := mul_le_mul_of_nonneg_left hkM (by positivity)
        _ = (2 * M) / (1 + M) := by dsimp [r]; ring
        _ < 1 := by rw [div_lt_one (by linarith)]; linarith
    let w : ℂ := (r : ℂ) * star (sharpZ ^ (t + 1))
    let x₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then w.re else if i = 1 then w.im else 1
    have hx_eq : (⟨x₀ 0, x₀ 1⟩ : ℂ) = w := Complex.ext (by simp [x₀]) (by simp [x₀])
    have hnorm_w : ‖w‖ = r := by
      simp [w, Complex.norm_real, norm_pow, norm_sharpZ, abs_of_pos (zero_lt_one.trans hr1)]
    have htraj_eq : ∀ (k : ℕ) (wseq : ℕ → Fin 1 → ℝ),
        Matrix.disturbanceTrajectory sharpA (0 : Matrix (Fin 3) Unit ℝ)
          (0 : Matrix (Fin 3) (Fin 1) ℝ) x₀ 0 wseq k =
          (sharpA ^ k) *ᵥ x₀ := fun k wseq ↦ by
      simp [Matrix.disturbanceTrajectory_eq_pow_add_sum]
    have hx₀_in :
        x₀ ∈ linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} t := by
      rw [mem_linearOutputAdmissibleHorizon_iff (E := (0 : Matrix (Fin 3) (Fin 1) ℝ))]
      intro k hk wseq _
      rw [htraj_eq, Set.mem_ofPred_eq, sharpC_mulVec_iff]
      obtain ⟨h0, h1, h2⟩ := sharpA_pow_mulVec_apply k x₀
      have hrot : sharpZ ^ k * w = (r : ℂ) * star (sharpZ ^ (t + 1 - k)) := by
        have hsplit : sharpZ ^ (t + 1) = sharpZ ^ k * sharpZ ^ (t + 1 - k) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_succ_of_le hk)]
        calc sharpZ ^ k * w =
              (r : ℂ) * ((sharpZ ^ k * star (sharpZ ^ k)) * star (sharpZ ^ (t + 1 - k))) := by
                simp only [w, hsplit, star_mul]; ring
          _ = (r : ℂ) * star (sharpZ ^ (t + 1 - k)) := by rw [sharpZ_pow_mul_star k, one_mul]
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hpow_c : ∀ m : ℕ, (((1 / 2 : ℝ) : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) :=
        fun m ↦ by norm_cast
      have hnorm_c : ‖((1 / 2 : ℝ) ^ k : ℂ) * (sharpZ ^ k * w)‖ ≤ 2 := by
        rw [hpow_c k, norm_mul, Complex.norm_real, norm_mul, norm_pow, norm_pow, norm_sharpZ,
          one_pow, one_mul, hnorm_w]
        norm_num; nlinarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0, h2, hx_eq, show x₀ 2 = 1 by simp [x₀], mul_one, hpow_c k,
          Complex.re_ofReal_mul, hrot, Complex.re_ofReal_mul, Complex.star_def,
          Complex.conj_re]
        simpa using mul_le_mul_of_nonneg_left (hr_mul k hk).le hpow_pos.le
      · rw [h0, hx_eq]; exact (Complex.abs_re_le_norm _).trans hnorm_c
      · rw [h1, hx_eq]; exact (Complex.abs_im_le_norm _).trans hnorm_c
      · rw [h2, show x₀ 2 = 1 by simp [x₀], mul_one, abs_of_nonneg hpow_pos.le]; linarith
    have hx₀_out :
        x₀ ∉ linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} (t + 1) := by
      intro hmem
      have hstep :=
        (mem_linearOutputAdmissibleHorizon_iff (E := (0 : Matrix (Fin 3) (Fin 1) ℝ)).mp hmem)
          (t + 1) le_rfl (fun _ _ ↦ 0) (fun _ _ ↦ Set.mem_singleton 0)
      rw [htraj_eq, Set.mem_ofPred_eq, sharpC_mulVec_iff] at hstep
      obtain ⟨h0, -, h2⟩ := sharpA_pow_mulVec_apply (t + 1) x₀
      have hpow_c : (((1 / 2 : ℝ) : ℂ) ^ (t + 1)) = (((1 / 2 : ℝ) ^ (t + 1) : ℝ) : ℂ) := by
        norm_cast
      have hre : (((1 / 2 : ℝ) ^ (t + 1) : ℂ) * (sharpZ ^ (t + 1) * w)).re =
          (1 / 2 : ℝ) ^ (t + 1) * r := by
        calc (((1 / 2 : ℝ) ^ (t + 1) : ℂ) * (sharpZ ^ (t + 1) * w)).re
            = (((1 / 2 : ℝ) ^ (t + 1) : ℂ) * ((r : ℂ) *
                (sharpZ ^ (t + 1) * star (sharpZ ^ (t + 1))))).re := by simp only [w]; ring_nf
          _ = (1 / 2 : ℝ) ^ (t + 1) * r := by
                rw [sharpZ_pow_mul_star, mul_one, hpow_c, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := pow_pos (by norm_num) (t + 1)
      have hle := hstep.1
      rw [h0, h2, hx_eq, show x₀ 2 = 1 by simp [x₀], mul_one, hre] at hle
      nlinarith
    exact hx₀_out (heq.symm ▸ hx₀_in)
  refine ⟨sharpA, 0, sharpC, sharpH, sharpA_isSchurStable, hBdd, hClosed, hh0, hne, ?_⟩
  intro t hset
  have hsub : linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} t ⊆
      linearOutputAdmissibleHorizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} (t + 1) := by
    rw [← hset]
    exact linearOutputAdmissibleSet_subset_horizon sharpA (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0}
      (t + 1)
  exact hne t (Set.Subset.antisymm (linearOutputAdmissibleHorizon_antitone sharpA
    (0 : Matrix (Fin 3) (Fin 1) ℝ) 𝕏 {0} (Nat.le_succ _)) hsub)

end WitnessesAndSharpness

end Dynamics
