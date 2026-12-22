module

public import PaperLib.Optimization.Conic.Duality

/-!
# Standard-Form Linear Programming, Central Path, and Inexact Primal–Dual Bounds

This module develops the algebraic, conic, interior-point, and inexact primal–dual foundations of
standard-form linear programming $\min \{c^\top x : A x = b,\; x \ge 0\}$:

1. **Standard-form LP duality**: primal feasibility (`IsPrimalFeasible`), strict primal feasibility
   (`IsStrictPrimalFeasible`), dual slack (`dualSlack`), dual feasibility (`IsDualFeasible`),
   primal and dual optimality (`IsPrimalOptimal`, `IsDualOptimal`), exact duality gap
   (`primalObj_sub_dualObj_eq`), weak duality (`weak_duality`), and complementary slackness
   (`complementary_slackness_iff`, `isPrimalOptimal_of_complementary_slackness`,
   `isDualOptimal_of_complementary_slackness`).
2. **Conic orthant bridge**: exact equivalence between standard-form LP primal, strict primal, and
   dual feasibility over `ℝ` and conic LP membership over `ProperCone.nonnegOrthant`.
3. **Interior-point central path and quadratic residual convergence**: central-path points
   (`IsCentralPathPoint`), exact duality gap `n μ` (`IsCentralPathPoint.dualityGap_eq`),
   primal suboptimality (`IsCentralPathPoint.suboptimality_le`), and quadratic residual sequences
   (`IsQuadraticResidualSeq`, `IsQuadraticResidualSeq.mul_le_pow_two_pow`).
4. **Inexact primal–dual LP solutions and ergodic $O(1/N)$ splitting bounds**: primal/dual
   residuals (`primalResidual`, `dualResidual`), complementarity gap (`compSlackGap`), inexact
   primal–dual solutions (`IsInexactPrimalDualSol`), exact inexact duality-gap decomposition
   (`inexact_duality_gap_identity`), suboptimality bounds (`inexact_primal_dual_suboptimality_le`,
   `IsInexactPrimalDualSol.suboptimality_le`), and telescoping ergodic $O(1/N)$ rates
   (`sum_le_sub_of_step_bound`, `ergodic_gap_le_of_step_bound`,
   `ergodic_gap_le_tol_of_natCeil_le`).
5. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses on `Fin 2` for every predicate.

## Main declarations

- `LinearProgramming.IsPrimalFeasible`, `LinearProgramming.IsStrictPrimalFeasible`,
  `LinearProgramming.dualSlack`, `LinearProgramming.IsDualFeasible`,
  `LinearProgramming.IsPrimalOptimal`, `LinearProgramming.IsDualOptimal`.
- `LinearProgramming.primalObj_sub_dualObj_eq`, `LinearProgramming.weak_duality`,
  `LinearProgramming.complementary_slackness_iff`,
  `LinearProgramming.isPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isDualOptimal_of_complementary_slackness`.
- `LinearProgramming.isPrimalFeasible_iff_mem_nonnegOrthant_primalFeasible`,
  `LinearProgramming.isStrictPrimalFeasible_iff_mem_interior_nonnegOrthant`,
  `LinearProgramming.isDualFeasible_iff_mem_nonnegOrthant_dualFeasible`.
- `LinearProgramming.IsCentralPathPoint`, `LinearProgramming.IsCentralPathPoint.dualityGap_eq`,
  `LinearProgramming.IsCentralPathPoint.suboptimality_le`,
  `LinearProgramming.IsQuadraticResidualSeq`,
  `LinearProgramming.IsQuadraticResidualSeq.mul_le_pow_two_pow`.
- `LinearProgramming.primalResidual`, `LinearProgramming.dualResidual`,
  `LinearProgramming.compSlackGap`, `LinearProgramming.IsInexactPrimalDualSol`,
  `LinearProgramming.inexact_duality_gap_identity`,
  `LinearProgramming.inexact_primal_dual_suboptimality_le`,
  `LinearProgramming.IsInexactPrimalDualSol.suboptimality_le`,
  `LinearProgramming.sum_le_sub_of_step_bound`,
  `LinearProgramming.ergodic_gap_le_of_step_bound`,
  `LinearProgramming.ergodic_gap_le_tol_of_natCeil_le`.

## References

* Dongwei Zhao, Hao Wang, Jianwei Huang, Xiaojun Lin, *Virtual Energy Storage Sharing and
  Capacity Allocation*, arXiv:1907.02005 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Standard-form LP feasibility, optimality, and duality -/

section PrimalDefs
variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a standard-form LP: `A *ᵥ x = b` and `0 ≤ x j` for all `j`. -/
def IsPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 ≤ x j

lemma isPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsPrimalFeasible A b x = (A *ᵥ x = b ∧ ∀ j, 0 ≤ x j) := rfl

variable {A : Matrix m n R} {b : m → R} {c x x' : n → R}

@[simp, grind =] lemma isPrimalFeasible_iff :
    IsPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := .rfl

/-- A primal feasible vector satisfies the equality constraints `A *ᵥ x = b`. -/
theorem IsPrimalFeasible.mulVec_eq (hx : IsPrimalFeasible A b x) : A *ᵥ x = b := hx.1

/-- Every coordinate of a primal feasible vector is nonnegative. -/
theorem IsPrimalFeasible.nonneg (hx : IsPrimalFeasible A b x) (j : n) : 0 ≤ x j := hx.2 j

/-- Strict primal feasibility for a standard-form LP: `A *ᵥ x = b` and `0 < x j` for all `j`. -/
def IsStrictPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 < x j

lemma isStrictPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsStrictPrimalFeasible A b x = (A *ᵥ x = b ∧ ∀ j, 0 < x j) := rfl

@[simp, grind =] lemma isStrictPrimalFeasible_iff :
    IsStrictPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 < x j := .rfl

/-- A strictly primal feasible vector satisfies `A *ᵥ x = b`. -/
theorem IsStrictPrimalFeasible.mulVec_eq (hx : IsStrictPrimalFeasible A b x) : A *ᵥ x = b := hx.1

/-- Every coordinate of a strictly primal feasible vector is strictly positive. -/
theorem IsStrictPrimalFeasible.pos (hx : IsStrictPrimalFeasible A b x) (j : n) : 0 < x j := hx.2 j

/-- Strict primal feasibility implies primal feasibility. -/
theorem IsStrictPrimalFeasible.to_isPrimalFeasible (hx : IsStrictPrimalFeasible A b x) :
    IsPrimalFeasible A b x := ⟨hx.mulVec_eq, fun j ↦ (hx.pos j).le⟩

/-- Primal optimality for a standard-form LP: `x` is primal feasible and minimizes `c ⬝ᵥ x`. -/
def IsPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) : Prop :=
  IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isPrimalOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) :
    IsPrimalOptimal A b c x =
      (IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isPrimalOptimal_iff :
    IsPrimalOptimal A b c x ↔
      IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A primal optimal vector is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible (hx : IsPrimalOptimal A b c x) :
    IsPrimalFeasible A b x := hx.1

/-- A primal optimal vector minimizes `c ⬝ᵥ x` over all primal feasible vectors. -/
theorem IsPrimalOptimal.le_dotProduct (hx : IsPrimalOptimal A b c x)
    (hx' : IsPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

end PrimalDefs

section DualDefs
variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a standard-form LP: `(Aᵀ *ᵥ y) j ≤ c j` for all `j`. -/
def IsDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  ∀ j, (Aᵀ *ᵥ y) j ≤ c j

lemma isDualFeasible_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsDualFeasible A c y = (∀ j, (Aᵀ *ᵥ y) j ≤ c j) := rfl

variable {A : Matrix m n R} {b y y' : m → R} {c : n → R}

@[simp, grind =] lemma isDualFeasible_iff :
    IsDualFeasible A c y ↔ ∀ j, (Aᵀ *ᵥ y) j ≤ c j := .rfl

/-- Coordinatewise inequality for a dual feasible vector. -/
theorem IsDualFeasible.le (hy : IsDualFeasible A c y) (j : n) : (Aᵀ *ᵥ y) j ≤ c j := hy j

/-- Dual optimality for a standard-form LP: `y` is dual feasible and maximizes `b ⬝ᵥ y`. -/
def IsDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) : Prop :=
  IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isDualOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    IsDualOptimal A b c y =
      (IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

@[simp, grind =] lemma isDualOptimal_iff :
    IsDualOptimal A b c y ↔
      IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- A dual optimal vector is dual feasible. -/
theorem IsDualOptimal.isDualFeasible (hy : IsDualOptimal A b c y) : IsDualFeasible A c y := hy.1

/-- A dual optimal vector maximizes `b ⬝ᵥ y` over all dual feasible vectors. -/
theorem IsDualOptimal.dotProduct_le (hy : IsDualOptimal A b c y)
    (hy' : IsDualFeasible A c y') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hy.2 y' hy'

end DualDefs

section DualSlack
variable {m n R : Type*} [Fintype m] [CommRing R]

/-- Dual slack vector `c - Aᵀ *ᵥ y` associated with a dual multiplier `y`. -/
def dualSlack (A : Matrix m n R) (c : n → R) (y : m → R) : n → R := c - Aᵀ *ᵥ y

lemma dualSlack_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    dualSlack A c y = c - Aᵀ *ᵥ y := rfl

@[simp, grind =] lemma dualSlack_apply (A : Matrix m n R) (c : n → R) (y : m → R) (j : n) :
    dualSlack A c y j = c j - (Aᵀ *ᵥ y) j := rfl

/-- Splitting identity `Aᵀ *ᵥ y + dualSlack A c y = c`. -/
@[simp] theorem transpose_mulVec_add_dualSlack (A : Matrix m n R) (c : n → R) (y : m → R) :
    Aᵀ *ᵥ y + dualSlack A c y = c := add_sub_cancel _ _

variable [PartialOrder R] [IsOrderedRing R]

/-- Every coordinate of `dualSlack A c y` for a dual feasible `y` is nonnegative. -/
theorem IsDualFeasible.dualSlack_nonneg {A : Matrix m n R} {c : n → R} {y : m → R}
    (hy : IsDualFeasible A c y) (j : n) : 0 ≤ dualSlack A c y j := sub_nonneg.mpr (hy.le j)

/-- Dual feasibility is equivalent to coordinatewise nonnegativity of `dualSlack A c y`. -/
theorem isDualFeasible_iff_dualSlack_nonneg {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsDualFeasible A c y ↔ ∀ j, 0 ≤ dualSlack A c y j :=
  forall_congr' fun j ↦ by rw [dualSlack_apply, sub_nonneg]

end DualSlack

section WeakDualitySemiring
variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R]

/-- **Weak LP duality** over an ordered commutative semiring: for any primal feasible `x` and dual
feasible `y`, `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem weak_duality {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  rw [← hx.mulVec_eq, dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.le j) (hx.nonneg j)

end WeakDualitySemiring

section DualityRing
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
  {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- Exact standard-form LP duality gap identity: for any primal feasible `x` and any `y`,
`c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x`. -/
theorem primalObj_sub_dualObj_eq (y : m → R) (hx : IsPrimalFeasible A b x) :
    c ⬝ᵥ x - b ⬝ᵥ y = dualSlack A c y ⬝ᵥ x := by
  rw [← hx.mulVec_eq, dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← sub_dotProduct, ← dualSlack_def]

/-- Zero duality gap is equivalent to vanishing of `dualSlack A c y ⬝ᵥ x`. -/
theorem primalObj_eq_dualObj_iff_dualSlack_dotProduct_eq_zero (hx : IsPrimalFeasible A b x) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ dualSlack A c y ⬝ᵥ x = 0 := by
  rw [← sub_eq_zero, primalObj_sub_dualObj_eq y hx]

variable [IsOrderedRing R]

/-- **Complementary slackness characterization**: for primal feasible `x` and dual feasible `y`,
`c ⬝ᵥ x = b ⬝ᵥ y` holds if and only if `dualSlack A c y j * x j = 0` for every `j`. -/
theorem complementary_slackness_iff (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ j, dualSlack A c y j * x j = 0 := by
  rw [primalObj_eq_dualObj_iff_dualSlack_dotProduct_eq_zero hx, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy.dualSlack_nonneg j) (hx.nonneg j)]
  simp

/-- Complementary slackness certifies primal optimality. -/
theorem isPrimalOptimal_of_complementary_slackness (hx : IsPrimalFeasible A b x)
    (hy : IsDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0) :
    IsPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦ ((complementary_slackness_iff hx hy).mpr hcs).trans_le (weak_duality hx' hy)⟩

/-- Complementary slackness certifies dual optimality. -/
theorem isDualOptimal_of_complementary_slackness (hx : IsPrimalFeasible A b x)
    (hy : IsDualFeasible A c y) (hcs : ∀ j, dualSlack A c y j * x j = 0) :
    IsDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦ (weak_duality hx hy').trans_eq ((complementary_slackness_iff hx hy).mpr hcs)⟩

end DualityRing

/-! ### Conic bridge to `ProperCone.nonnegOrthant` -/

section ConicBridge
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Primal feasibility of a standard-form LP over `ℝ` coincides with conic primal feasibility over
`ProperCone.nonnegOrthant n` for `A.toEuclideanLin.toContinuousLinearMap`. -/
theorem isPrimalFeasible_iff_mem_nonnegOrthant_primalFeasible (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsPrimalFeasible A b x ↔
      WithLp.toLp 2 x ∈
        (ProperCone.nonnegOrthant n).primalFeasible
          A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 b) := by
  simp only [isPrimalFeasible_iff, ProperCone.mem_primalFeasible_iff,
    ProperCone.mem_nonnegOrthant_iff, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    and_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg (WithLp.toLp 2) h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg WithLp.ofLp h1, h2⟩⟩

/-- Strict primal feasibility of a standard-form LP over `ℝ` coincides with conic primal
feasibility together with membership in `interior (ProperCone.nonnegOrthant n)`. -/
theorem isStrictPrimalFeasible_iff_mem_interior_nonnegOrthant (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsStrictPrimalFeasible A b x ↔
      WithLp.toLp 2 x ∈
          (ProperCone.nonnegOrthant n).primalFeasible
            A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 b) ∧
        WithLp.toLp 2 x ∈ interior (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) := by
  rw [← isPrimalFeasible_iff_mem_nonnegOrthant_primalFeasible, isPrimalFeasible_iff,
    isStrictPrimalFeasible_iff, ProperCone.mem_interior_nonnegOrthant_iff]
  exact ⟨fun ⟨heq, hpos⟩ ↦ ⟨⟨heq, fun j ↦ (hpos j).le⟩, hpos⟩,
    fun ⟨⟨heq, _⟩, hpos⟩ ↦ ⟨heq, hpos⟩⟩

/-- Existence of a strictly primal feasible point for a standard-form LP over `ℝ` is equivalent to
the conic primal Slater condition for `ProperCone.nonnegOrthant n`. -/
theorem exists_isStrictPrimalFeasible_iff_hasPrimalSlater_nonnegOrthant (A : Matrix m n ℝ)
    (b : m → ℝ) :
    (∃ x, IsStrictPrimalFeasible A b x) ↔
      (ProperCone.nonnegOrthant n).HasPrimalSlater
        A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 b) := by
  rw [ProperCone.hasPrimalSlater_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hxInt, hxEq⟩ ↦ ?_⟩
  · have h := (isStrictPrimalFeasible_iff_mem_interior_nonnegOrthant A b x).mp hx
    exact ⟨WithLp.toLp 2 x, h.2, (ProperCone.mem_primalFeasible_iff.mp h.1).2⟩
  · refine ⟨x.ofLp, (isStrictPrimalFeasible_iff_mem_interior_nonnegOrthant A b x.ofLp).mpr ?_⟩
    simpa [ProperCone.mem_primalFeasible_iff] using ⟨⟨interior_subset hxInt, hxEq⟩, hxInt⟩

private lemma toEuclideanLin_adjoint_ofLp (A : Matrix m n ℝ) (y : m → ℝ) (j : n) :
    (A.toEuclideanLin.toContinuousLinearMap.adjoint (WithLp.toLp 2 y)).ofLp j = (Aᵀ *ᵥ y) j := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  have h1 : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (L.adjoint (WithLp.toLp 2 y)) =
      (L.adjoint (WithLp.toLp 2 y)).ofLp j := by simp [PiLp.inner_apply]
  have h2 : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (L.adjoint (WithLp.toLp 2 y)) =
      inner ℝ (L (EuclideanSpace.single j (1 : ℝ))) (WithLp.toLp 2 y) :=
    L.adjoint_inner_right _ _
  rw [← h1, h2]
  simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := rfl
  rw [hsingle, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Dual feasibility of a standard-form LP over `ℝ` coincides with conic dual feasibility over
`ProperCone.nonnegOrthant n` for `A.toEuclideanLin.toContinuousLinearMap`. -/
theorem isDualFeasible_iff_mem_nonnegOrthant_dualFeasible (A : Matrix m n ℝ) (c : n → ℝ)
    (y : m → ℝ) :
    IsDualFeasible A c y ↔
      WithLp.toLp 2 y ∈
        (ProperCone.nonnegOrthant n).dualFeasible
          A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 c) := by
  rw [ProperCone.mem_dualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant n).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff, isDualFeasible_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin_adjoint_ofLp, sub_nonneg]

end ConicBridge

/-! ### Interior-point central path and quadratic residual convergence -/

section CentralPath
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]

/-- A primal–dual triple `(x, y, s)` lies on the standard-form LP central path with barrier
parameter `μ` if `A *ᵥ x = b`, `Aᵀ *ᵥ y + s = c`, `x > 0`, `s > 0`, and `x j * s j = μ` for all
`j`. -/
def IsCentralPathPoint (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R)
    (x : n → R) (y : m → R) (s : n → R) : Prop :=
  A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧ ∀ j, x j * s j = μ

lemma isCentralPathPoint_def (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R)
    (x : n → R) (y : m → R) (s : n → R) :
    IsCentralPathPoint A b c μ x y s =
      (A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧ ∀ j, x j * s j = μ) :=
  rfl

variable {A : Matrix m n R} {b : m → R} {c : n → R} {μ : R} {x xStar s : n → R} {y : m → R}

@[simp, grind =] lemma isCentralPathPoint_iff :
    IsCentralPathPoint A b c μ x y s ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧ ∀ j, x j * s j = μ :=
  .rfl

/-- Primal equality constraint for a central-path point. -/
theorem IsCentralPathPoint.primal_eq (h : IsCentralPathPoint A b c μ x y s) : A *ᵥ x = b := h.1

/-- Dual equality constraint for a central-path point. -/
theorem IsCentralPathPoint.dual_eq (h : IsCentralPathPoint A b c μ x y s) : Aᵀ *ᵥ y + s = c :=
  h.2.1

/-- Coordinatewise strict positivity of the primal iterate on the central path. -/
theorem IsCentralPathPoint.primal_pos (h : IsCentralPathPoint A b c μ x y s) (j : n) : 0 < x j :=
  h.2.2.1 j

/-- Coordinatewise strict positivity of the dual slack iterate on the central path. -/
theorem IsCentralPathPoint.slack_pos (h : IsCentralPathPoint A b c μ x y s) (j : n) : 0 < s j :=
  h.2.2.2.1 j

/-- Perturbed complementarity condition `x j * s j = μ` on the central path. -/
theorem IsCentralPathPoint.compSlack (h : IsCentralPathPoint A b c μ x y s) (j : n) :
    x j * s j = μ := h.2.2.2.2 j

/-- The dual slack vector `dualSlack A c y` equals `s` on the central path. -/
theorem IsCentralPathPoint.dualSlack_eq (h : IsCentralPathPoint A b c μ x y s) :
    dualSlack A c y = s := by rw [dualSlack_def, ← h.dual_eq, add_sub_cancel_left]

/-- Every central-path point is strictly primal feasible. -/
theorem IsCentralPathPoint.to_isStrictPrimalFeasible (h : IsCentralPathPoint A b c μ x y s) :
    IsStrictPrimalFeasible A b x := ⟨h.primal_eq, h.primal_pos⟩

/-- Every central-path point is primal feasible. -/
theorem IsCentralPathPoint.to_isPrimalFeasible (h : IsCentralPathPoint A b c μ x y s) :
    IsPrimalFeasible A b x := h.to_isStrictPrimalFeasible.to_isPrimalFeasible

/-- Exact central-path duality gap: `c ⬝ᵥ x - b ⬝ᵥ y = (Fintype.card n : R) * μ`. -/
theorem IsCentralPathPoint.dualityGap_eq (h : IsCentralPathPoint A b c μ x y s) :
    c ⬝ᵥ x - b ⬝ᵥ y = (Fintype.card n : R) * μ := by
  rw [primalObj_sub_dualObj_eq y h.to_isPrimalFeasible, h.dualSlack_eq, dotProduct_comm]
  simp [dotProduct, h.compSlack]

/-- Every central-path point over an ordered commutative ring is dual feasible. -/
theorem IsCentralPathPoint.to_isDualFeasible [IsOrderedRing R]
    (h : IsCentralPathPoint A b c μ x y s) : IsDualFeasible A c y :=
  isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ by
    rw [h.dualSlack_eq]; exact (h.slack_pos j).le

/-- Central-path primal suboptimality bound: for any primal feasible `xStar`,
`c ⬝ᵥ x - c ⬝ᵥ xStar ≤ (Fintype.card n : R) * μ`. -/
theorem IsCentralPathPoint.suboptimality_le [IsOrderedRing R]
    (h : IsCentralPathPoint A b c μ x y s) (hxStar : IsPrimalFeasible A b xStar) :
    c ⬝ᵥ x - c ⬝ᵥ xStar ≤ (Fintype.card n : R) * μ := by
  rw [← h.dualityGap_eq]
  exact sub_le_sub_left (weak_duality hxStar h.to_isDualFeasible) (c ⬝ᵥ x)

/-- Whenever `n` is nonempty over a strictly ordered commutative ring, the central-path barrier
parameter `μ` is strictly positive. -/
theorem IsCentralPathPoint.mu_pos [IsStrictOrderedRing R] [Nonempty n]
    (h : IsCentralPathPoint A b c μ x y s) : 0 < μ := by
  obtain ⟨j⟩ := ‹Nonempty n›
  rw [← h.compSlack j]
  exact mul_pos (h.primal_pos j) (h.slack_pos j)

end CentralPath

section QuadraticResidual

/-- A real sequence `e : ℕ → ℝ` is a *quadratic residual sequence* with constant `C` if `0 ≤ e k`
and `e (k + 1) ≤ C * e k ^ 2` for every `k : ℕ`. -/
def IsQuadraticResidualSeq (C : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ k, 0 ≤ e k ∧ e (k + 1) ≤ C * e k ^ 2

lemma isQuadraticResidualSeq_def (C : ℝ) (e : ℕ → ℝ) :
    IsQuadraticResidualSeq C e = (∀ k, 0 ≤ e k ∧ e (k + 1) ≤ C * e k ^ 2) := rfl

@[simp, grind =] lemma isQuadraticResidualSeq_iff {C : ℝ} {e : ℕ → ℝ} :
    IsQuadraticResidualSeq C e ↔ ∀ k, 0 ≤ e k ∧ e (k + 1) ≤ C * e k ^ 2 := .rfl

/-- Nonnegativity of every term of a quadratic residual sequence. -/
theorem IsQuadraticResidualSeq.nonneg {C : ℝ} {e : ℕ → ℝ} (h : IsQuadraticResidualSeq C e)
    (k : ℕ) : 0 ≤ e k := (h k).1

/-- One-step quadratic decay inequality `e (k + 1) ≤ C * e k ^ 2`. -/
theorem IsQuadraticResidualSeq.step_le {C : ℝ} {e : ℕ → ℝ} (h : IsQuadraticResidualSeq C e)
    (k : ℕ) : e (k + 1) ≤ C * e k ^ 2 := (h k).2

/-- Doubly-exponential decay for quadratic residual sequences: for `0 ≤ C` and every `k : ℕ`,
`C * e k ≤ (C * e 0) ^ (2 ^ k)`. -/
theorem IsQuadraticResidualSeq.mul_le_pow_two_pow {C : ℝ} {e : ℕ → ℝ}
    (h : IsQuadraticResidualSeq C e) (hC : 0 ≤ C) (k : ℕ) :
    C * e k ≤ (C * e 0) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc C * e (k + 1)
        ≤ C * (C * e k ^ 2) := mul_le_mul_of_nonneg_left (h.step_le k) hC
      _ = (C * e k) ^ 2 := by ring
      _ ≤ ((C * e 0) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC (h.nonneg k)) ih 2
      _ = (C * e 0) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

end QuadraticResidual

/-! ### Inexact primal–dual LP solutions and ergodic $O(1/N)$ splitting bounds -/

section InexactResiduals
variable {m n R : Type*} [CommRing R]

/-- Primal equality residual `A *ᵥ x - b` for a standard-form linear program. -/
def primalResidual [Fintype n] (A : Matrix m n R) (b : m → R) (x : n → R) : m → R := A *ᵥ x - b

lemma primalResidual_def [Fintype n] (A : Matrix m n R) (b : m → R) (x : n → R) :
    primalResidual A b x = A *ᵥ x - b := rfl

@[simp, grind =] lemma primalResidual_apply [Fintype n] (A : Matrix m n R) (b : m → R) (x : n → R)
    (i : m) : primalResidual A b x i = (A *ᵥ x) i - b i := rfl

@[simp] lemma primalResidual_eq_zero_iff [Fintype n] {A : Matrix m n R} {b : m → R} {x : n → R} :
    primalResidual A b x = 0 ↔ A *ᵥ x = b := sub_eq_zero

/-- Dual equality residual `Aᵀ *ᵥ y + s - c` for a standard-form linear program. -/
def dualResidual [Fintype m] (A : Matrix m n R) (c : n → R) (y : m → R) (s : n → R) : n → R :=
  Aᵀ *ᵥ y + s - c

lemma dualResidual_def [Fintype m] (A : Matrix m n R) (c : n → R) (y : m → R) (s : n → R) :
    dualResidual A c y s = Aᵀ *ᵥ y + s - c := rfl

@[simp, grind =] lemma dualResidual_apply [Fintype m] (A : Matrix m n R) (c : n → R) (y : m → R)
    (s : n → R) (j : n) : dualResidual A c y s j = (Aᵀ *ᵥ y) j + s j - c j := rfl

@[simp] lemma dualResidual_eq_zero_iff [Fintype m] {A : Matrix m n R} {c : n → R} {y : m → R}
    {s : n → R} : dualResidual A c y s = 0 ↔ Aᵀ *ᵥ y + s = c := sub_eq_zero

end InexactResiduals

section CompSlackGap
variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- Primal–dual complementarity gap `x ⬝ᵥ s`. -/
def compSlackGap (x s : n → R) : R := x ⬝ᵥ s

lemma compSlackGap_def (x s : n → R) : compSlackGap x s = x ⬝ᵥ s := rfl

@[simp, grind =] lemma compSlackGap_eq_sum (x s : n → R) :
    compSlackGap x s = ∑ j, x j * s j := rfl

/-- Symmetry of the complementarity gap `compSlackGap x s = compSlackGap s x`. -/
theorem compSlackGap_comm (x s : n → R) : compSlackGap x s = compSlackGap s x :=
  dotProduct_comm x s

/-- Nonnegativity of `compSlackGap x s` when `x` and `s` are coordinatewise nonnegative. -/
theorem compSlackGap_nonneg [PartialOrder R] [IsOrderedRing R] {x s : n → R}
    (hx : ∀ j, 0 ≤ x j) (hs : ∀ j, 0 ≤ s j) : 0 ≤ compSlackGap x s :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (hs j)

end CompSlackGap

section InexactIdentity
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- Exact algebraic duality-gap decomposition for an arbitrary primal–dual triple `(x, y, s)`
against any vector `xStar` satisfying `A *ᵥ xStar = b`. -/
theorem inexact_duality_gap_identity {A : Matrix m n R} {b : m → R} {c x xStar s : n → R}
    {y : m → R} (hxStar : A *ᵥ xStar = b) :
    c ⬝ᵥ x - c ⬝ᵥ xStar =
      compSlackGap x s - xStar ⬝ᵥ s + y ⬝ᵥ primalResidual A b x -
        (x - xStar) ⬝ᵥ dualResidual A c y s := by
  have hpr : y ⬝ᵥ primalResidual A b x = (x - xStar) ⬝ᵥ (Aᵀ *ᵥ y) := by
    rw [primalResidual_def, ← hxStar, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [compSlackGap_def, hpr, dualResidual_def, dotProduct_sub, dotProduct_add,
    ← sub_dotProduct, dotProduct_comm c x, dotProduct_comm c xStar, ← sub_dotProduct]
  ring

end InexactIdentity

section InexactSolutions
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [LinearOrder R]

/-- An inexact primal–dual LP solution `(x, y, s)` with primal residual tolerance `εP`, dual
residual tolerance `εD`, and complementarity gap tolerance `εG`. -/
def IsInexactPrimalDualSol (A : Matrix m n R) (b : m → R) (c : n → R) (εP εD εG : R)
    (x : n → R) (y : m → R) (s : n → R) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ (∀ i, |primalResidual A b x i| ≤ εP) ∧
    (∀ j, |dualResidual A c y s j| ≤ εD) ∧ compSlackGap x s ≤ εG

lemma isInexactPrimalDualSol_def (A : Matrix m n R) (b : m → R) (c : n → R) (εP εD εG : R)
    (x : n → R) (y : m → R) (s : n → R) :
    IsInexactPrimalDualSol A b c εP εD εG x y s =
      ((∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ (∀ i, |primalResidual A b x i| ≤ εP) ∧
        (∀ j, |dualResidual A c y s j| ≤ εD) ∧ compSlackGap x s ≤ εG) := rfl

variable {A : Matrix m n R} {b : m → R} {c x xStar s : n → R} {y : m → R}
  {μ εP εD εG My Mx : R}

@[simp, grind =] lemma isInexactPrimalDualSol_iff :
    IsInexactPrimalDualSol A b c εP εD εG x y s ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ (∀ i, |primalResidual A b x i| ≤ εP) ∧
        (∀ j, |dualResidual A c y s j| ≤ εD) ∧ compSlackGap x s ≤ εG := .rfl

/-- Coordinatewise nonnegativity of the primal iterate of an inexact primal–dual solution. -/
theorem IsInexactPrimalDualSol.primal_nonneg
    (h : IsInexactPrimalDualSol A b c εP εD εG x y s) (j : n) : 0 ≤ x j := h.1 j

/-- Coordinatewise nonnegativity of the dual slack iterate of an inexact primal–dual solution. -/
theorem IsInexactPrimalDualSol.slack_nonneg
    (h : IsInexactPrimalDualSol A b c εP εD εG x y s) (j : n) : 0 ≤ s j := h.2.1 j

/-- Coordinatewise primal residual bound for an inexact primal–dual solution. -/
theorem IsInexactPrimalDualSol.abs_primalResidual_le
    (h : IsInexactPrimalDualSol A b c εP εD εG x y s) (i : m) :
    |primalResidual A b x i| ≤ εP := h.2.2.1 i

/-- Coordinatewise dual residual bound for an inexact primal–dual solution. -/
theorem IsInexactPrimalDualSol.abs_dualResidual_le
    (h : IsInexactPrimalDualSol A b c εP εD εG x y s) (j : n) :
    |dualResidual A c y s j| ≤ εD := h.2.2.2.1 j

/-- Complementarity gap bound for an inexact primal–dual solution. -/
theorem IsInexactPrimalDualSol.compSlackGap_le
    (h : IsInexactPrimalDualSol A b c εP εD εG x y s) : compSlackGap x s ≤ εG := h.2.2.2.2

variable [IsStrictOrderedRing R]

/-- Every central-path point is an inexact primal–dual solution with zero primal/dual residuals
and complementarity gap `(Fintype.card n : R) * μ`. -/
theorem IsCentralPathPoint.to_isInexactPrimalDualSol (h : IsCentralPathPoint A b c μ x y s) :
    IsInexactPrimalDualSol A b c 0 0 ((Fintype.card n : R) * μ) x y s := by
  refine ⟨fun j ↦ (h.primal_pos j).le, fun j ↦ (h.slack_pos j).le, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [primalResidual_apply, congrFun h.primal_eq i, sub_self, abs_zero]
  · rw [dualResidual_apply, ← Pi.add_apply, congrFun h.dual_eq j, sub_self, abs_zero]
  · simp [compSlackGap_eq_sum, h.compSlack]

/-- Suboptimality bound for an inexact primal–dual triple `(x, y, s)` against any primal feasible
`xStar`, requiring only nonnegativity of `s` and coordinatewise residual and iterate bounds. -/
theorem inexact_primal_dual_suboptimality_le
    (hs : ∀ j, 0 ≤ s j) (hP : ∀ i, |primalResidual A b x i| ≤ εP)
    (hD : ∀ j, |dualResidual A c y s j| ≤ εD) (hG : compSlackGap x s ≤ εG)
    (hxStar : IsPrimalFeasible A b xStar)
    (hy : ∀ i, |y i| ≤ My) (hx : ∀ j, |x j - xStar j| ≤ Mx) :
    c ⬝ᵥ x - c ⬝ᵥ xStar ≤
      εG + (Fintype.card m : R) * My * εP + (Fintype.card n : R) * Mx * εD := by
  rw [inexact_duality_gap_identity (y := y) (s := s) hxStar.mulVec_eq]
  have hxs : 0 ≤ xStar ⬝ᵥ s :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxStar.nonneg j) (hs j)
  have hprim : y ⬝ᵥ primalResidual A b x ≤ (Fintype.card m : R) * My * εP := by
    calc y ⬝ᵥ primalResidual A b x
        = ∑ i : m, y i * primalResidual A b x i := rfl
      _ ≤ ∑ _i : m, My * εP := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul (hy i) (hP i) (abs_nonneg _) ((abs_nonneg _).trans (hy i))
      _ = (Fintype.card m : R) * My * εP := by simp [mul_assoc]
  have hdual : -((x - xStar) ⬝ᵥ dualResidual A c y s) ≤ (Fintype.card n : R) * Mx * εD := by
    calc -((x - xStar) ⬝ᵥ dualResidual A c y s)
        = ∑ j : n, -((x j - xStar j) * dualResidual A c y s j) := by
          rw [dotProduct, ← Finset.sum_neg_distrib]; rfl
      _ ≤ ∑ _j : n, Mx * εD := Finset.sum_le_sum fun j _ ↦
          (neg_le_abs _).trans <| by
            rw [abs_mul]
            exact mul_le_mul (hx j) (hD j) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
      _ = (Fintype.card n : R) * Mx * εD := by simp [mul_assoc]
  have h1 : compSlackGap x s - xStar ⬝ᵥ s ≤ εG := (sub_le_self _ hxs).trans hG
  have h3 := add_le_add (add_le_add h1 hprim) hdual
  simpa only [sub_eq_add_neg, add_assoc] using h3

/-- Suboptimality bound for an `IsInexactPrimalDualSol` triple against any primal feasible
`xStar`. -/
theorem IsInexactPrimalDualSol.suboptimality_le
    (hsol : IsInexactPrimalDualSol A b c εP εD εG x y s)
    (hxStar : IsPrimalFeasible A b xStar)
    (hy : ∀ i, |y i| ≤ My) (hx : ∀ j, |x j - xStar j| ≤ Mx) :
    c ⬝ᵥ x - c ⬝ᵥ xStar ≤
      εG + (Fintype.card m : R) * My * εP + (Fintype.card n : R) * Mx * εD :=
  inexact_primal_dual_suboptimality_le hsol.slack_nonneg hsol.abs_primalResidual_le
    hsol.abs_dualResidual_le hsol.compSlackGap_le hxStar hy hx

end InexactSolutions

section ErgodicSplitting

/-- Telescoping partial-sum bound for a Lyapunov potential `V`: if `g k ≤ V k - V (k + 1)` for
every `k`, then `∑ k ∈ Finset.range N, g k ≤ V 0 - V N`. -/
theorem sum_le_sub_of_step_bound {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {g V : ℕ → R} (hstep : ∀ k, g k ≤ V k - V (k + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, g k ≤ V 0 - V N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    calc (∑ k ∈ Finset.range N, g k) + g N
        ≤ (V 0 - V N) + (V N - V (N + 1)) := add_le_add ih (hstep N)
      _ = V 0 - V (N + 1) := by abel

/-- Ergodic $O(1/N)$ gap bound from a telescoping Lyapunov step inequality: for `0 < N` and
`0 ≤ V N`, `(∑ k ∈ Finset.range N, g k) / N ≤ V 0 / N`. -/
theorem ergodic_gap_le_of_step_bound {g V : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k, g k ≤ V k - V (k + 1)) (hN : 0 < N) (hVN : 0 ≤ V N) :
    (∑ k ∈ Finset.range N, g k) / N ≤ V 0 / N :=
  (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)).mpr
    ((sum_le_sub_of_step_bound hstep N).trans (sub_le_self (V 0) hVN))

/-- Ergodic tolerance complexity bound: for `0 < ε`, `0 < N`, `0 ≤ V N`, and
`Nat.ceil (V 0 / ε) ≤ N`, the ergodic average `(∑ k ∈ Finset.range N, g k) / N` is at most `ε`. -/
theorem ergodic_gap_le_tol_of_natCeil_le {g V : ℕ → ℝ} {N : ℕ} {ε : ℝ}
    (hstep : ∀ k, g k ≤ V k - V (k + 1)) (hVN : 0 ≤ V N) (hε : 0 < ε)
    (hN : 0 < N) (hceil : Nat.ceil (V 0 / ε) ≤ N) :
    (∑ k ∈ Finset.range N, g k) / N ≤ ε := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : V 0 / ε ≤ N := (Nat.le_ceil (V 0 / ε)).trans (Nat.cast_le.mpr hceil)
  have hV0 : V 0 / N ≤ ε := (div_le_iff₀ hNpos).mpr <| by
    rw [mul_comm]; exact (div_le_iff₀ hε).mp hle
  exact (ergodic_gap_le_of_step_bound hstep hN hVN).trans hV0

end ErgodicSplitting

/-! ### Nontrivial `Fin 2` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `IsPrimalFeasible`. -/
theorem exists_isPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, IsPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 1, by simp [isPrimalFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsPrimalFeasible`. -/
theorem exists_not_isPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ IsPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := congrFun h.mulVec_eq 0; simp at h0⟩

/-- Positive `Fin 2` witness for `IsStrictPrimalFeasible`. -/
theorem exists_isStrictPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, IsStrictPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 1, by simp [isStrictPrimalFeasible_iff]⟩

/-- Negative `Fin 2` witness for `IsStrictPrimalFeasible`. -/
theorem exists_not_isStrictPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ IsStrictPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ (lt_irrefl (0 : ℝ)) (h.pos 0)⟩

/-- Positive `Fin 2` witness for `IsDualFeasible`. -/
theorem exists_isDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, IsDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 1, by rw [isDualFeasible_iff]; intro j; simp⟩

/-- Negative `Fin 2` witness for `IsDualFeasible`. -/
theorem exists_not_isDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ, ¬ IsDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 3, fun h ↦ by have h0 := h.le 0; simp at h0; norm_num at h0⟩

/-- Positive `Fin 2` witness for `IsPrimalOptimal`. -/
theorem exists_isPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 1, isPrimalOptimal_of_complementary_slackness (y := fun _ ↦ 2)
    (by simp [isPrimalFeasible_iff]) (by simp [isDualFeasible_iff])
    (fun j ↦ by simp [dualSlack_apply])⟩

/-- Negative `Fin 2` witness for `IsPrimalOptimal`. -/
theorem exists_not_isPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := congrFun h.isPrimalFeasible.mulVec_eq 0; simp at h0⟩

/-- Positive `Fin 2` witness for `IsDualOptimal`. -/
theorem exists_isDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 2, isDualOptimal_of_complementary_slackness (x := fun _ ↦ 1)
    (by simp [isPrimalFeasible_iff]) (by simp [isDualFeasible_iff])
    (fun j ↦ by simp [dualSlack_apply])⟩

/-- Negative `Fin 2` witness for `IsDualOptimal` (dual feasible yet strictly suboptimal). -/
theorem exists_not_isDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      ¬ IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) y := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hle := h.dotProduct_le (y' := fun _ ↦ 2) (by simp [isDualFeasible_iff])
  simp [dotProduct] at hle

/-- Positive `Fin 2` witness for `IsCentralPathPoint`. -/
theorem exists_isCentralPathPoint_fin2 :
    ∃ x y s : Fin 2 → ℝ,
      IsCentralPathPoint (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) 1 x y s :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, by
    rw [isCentralPathPoint_iff]
    refine ⟨by simp, ?_, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ mul_one 1⟩
    ext j; simp; norm_num⟩

/-- Negative `Fin 2` witness for `IsCentralPathPoint`. -/
theorem exists_not_isCentralPathPoint_fin2 :
    ∃ x y s : Fin 2 → ℝ,
      ¬ IsCentralPathPoint (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) 2 x y s :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun h ↦ by have h0 := h.compSlack 0; norm_num at h0⟩

/-- Positive `Fin 2` witness for `IsInexactPrimalDualSol`. -/
theorem exists_isInexactPrimalDualSol_fin2 :
    ∃ x y s : Fin 2 → ℝ,
      IsInexactPrimalDualSol (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
        0 0 2 x y s := by
  obtain ⟨x, y, s, h⟩ := exists_isCentralPathPoint_fin2
  exact ⟨x, y, s, by simpa using h.to_isInexactPrimalDualSol⟩

/-- Negative `Fin 2` witness for `IsInexactPrimalDualSol`. -/
theorem exists_not_isInexactPrimalDualSol_fin2 :
    ∃ x y s : Fin 2 → ℝ,
      ¬ IsInexactPrimalDualSol (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
        0 0 1 x y s :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun h ↦ by
    have hgap := h.compSlackGap_le
    simp [compSlackGap_eq_sum] at hgap⟩

/-- Positive witness for `IsQuadraticResidualSeq`. -/
theorem exists_isQuadraticResidualSeq :
    ∃ (C : ℝ) (e : ℕ → ℝ), IsQuadraticResidualSeq C e := by
  refine ⟨1, fun k ↦ (1 / 2 : ℝ) ^ (2 ^ k), fun k ↦ ⟨by positivity, ?_⟩⟩
  rw [one_mul, ← pow_mul, ← pow_succ]

/-- Negative witness for `IsQuadraticResidualSeq`. -/
theorem exists_not_isQuadraticResidualSeq :
    ∃ (C : ℝ) (e : ℕ → ℝ), ¬ IsQuadraticResidualSeq C e :=
  ⟨1, fun _ ↦ (1 / 2 : ℝ), fun h ↦ by have h0 := h.step_le 0; norm_num at h0⟩

end Witnesses

end LinearProgramming
