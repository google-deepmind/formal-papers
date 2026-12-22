module

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Logarithmic-Barrier Central Path for Inequality Linear Programs

Foundational definitions and theorems for the logarithmic-barrier central path of
sign-unrestricted inequality linear programs
$\min_{z \in \mathbb{R}^n} \{c^\top z \mid A z \le b\}$:

1. **Central path & KKT formulations (`IsIneqCentralPathPoint`, `IsIneqCentralPathKKT`)**:
   perturbed KKT conditions $c + A^\top \lambda = 0$, $\lambda > 0$, $A z < b$,
   $\lambda_i (b_i - (A z)_i) = \mu$, equivalence with nonnegative KKT equations for $\mu > 0$,
   bridge to `LinearProgramming.IsUnrestrictedIneqPrimalOptimal` / `DualOptimal` on `(-A, -b)`,
   exact duality-gap identity `c ⬝ᵥ z - (-b) ⬝ᵥ lam = m * μ`, and row-rescaling invariance.
2. **Logarithmic barrier calculus (`logBarrierObj`)**: openness and convexity of the strict
   interior `{z | A z < b}`, $C^k$ regularity, exact Fréchet derivative, strict convexity under
   full column rank (`Function.Injective (A *ᵥ ·)`), and first-order KKT optimality
   characterization.
3. **Existence, uniqueness, and convergence (`existsUnique_isIneqCentralPathPoint`)**: coercivity
   and compact sublevel sets from strict primal feasibility, dual strict feasibility, and full
   column rank; unique central-path primal and dual selectors (`centralPathPrimal`,
   `centralPathDual`); $O(\tau)$ primal value convergence as $\tau \to 0^+$; uniform dual
   boundedness under primal strict feasibility; and dual convergence to a unique dual optimal
   point.
4. **KKT Jacobian invertibility and parametric smoothness (`contDiffOn_centralPath`)**: Schur
   complement nonsingularity of the $(n \oplus m) \times (n \oplus m)$ KKT Jacobian
   `centralPathKKTMatrix` and global $C^k$ smoothness of `q ↦ (centralPathPrimal, centralPathDual)`
   under `ContDiffOn` parameter dependence via the implicit function theorem.

## Main declarations

- `LinearProgramming.IneqPrimalStrictSet`, `LinearProgramming.IsIneqCentralPathPoint`,
  `LinearProgramming.IsIneqCentralPathKKT`,
  `LinearProgramming.isIneqCentralPathKKT_iff_isIneqCentralPathPoint`,
  `LinearProgramming.isIneqCentralPathPoint_diagonal_mul_iff`.
- `LinearProgramming.logBarrierObj`, `LinearProgramming.contDiffOn_logBarrierObj`,
  `LinearProgramming.hasFDerivAt_logBarrierObj`, `LinearProgramming.strictConvexOn_logBarrierObj`,
  `LinearProgramming.isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint`.
- `LinearProgramming.existsUnique_isIneqCentralPathPoint`,
  `LinearProgramming.centralPathPrimal`, `LinearProgramming.centralPathDual`,
  `LinearProgramming.tendsto_dotProduct_centralPathPrimal`,
  `LinearProgramming.sum_centralPathDual_le`,
  `LinearProgramming.tendsto_centralPathDual_of_unique_dualOptimal`.
- `LinearProgramming.centralPathKKTMatrix`, `LinearProgramming.isUnit_centralPathKKTMatrix`,
  `LinearProgramming.centralPathKKTMap`, `LinearProgramming.contDiffOn_centralPath`.
- Non-vacuity and sharpness witnesses on `Fin 2 → ℝ`.

## References

* Christian Dietz, Sebastian Albrecht, Gianluca Frison, Moritz Diehl, Armin Nurkanović, *Robust
  Rigid Body Assembly via Contact-Implicit Optimal Control with Exact Second-Order Derivatives*,
  arXiv:2601.22849 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace LinearProgramming

/-! ### 1. Central Path Definitions, Duality Gap, and Row Rescaling -/

section CentralPathDefs

variable {m n R : Type*}

/-- Strict primal interior `{z | ∀ i, (A *ᵥ z) i < b i}` for inequality constraints
`A *ᵥ z ≤ b`. -/
@[expose] def IneqPrimalStrictSet [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) : Set (n → R) :=
  {z | ∀ i, (A *ᵥ z) i < b i}

lemma ineqPrimalStrictSet_def [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) :
    IneqPrimalStrictSet A b = {z | ∀ i, (A *ᵥ z) i < b i} := rfl

@[simp, grind =] lemma mem_ineqPrimalStrictSet_iff [Fintype n] [CommSemiring R] [PartialOrder R]
    {A : Matrix m n R} {b : m → R} {z : n → R} :
    z ∈ IneqPrimalStrictSet A b ↔ ∀ i, (A *ᵥ z) i < b i := .rfl

/-- Strict primal-dual central path point `(z, lam)` at barrier parameter `μ` for
`min {c ⬝ᵥ z | A *ᵥ z ≤ b}`: `c + Aᵀ *ᵥ lam = 0`, `lam > 0`, `A *ᵥ z < b`, and
`lam i * (b i - (A *ᵥ z) i) = μ`. -/
@[expose] def IsIneqCentralPathPoint [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R) (z : n → R) (lam : m → R) : Prop :=
  c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 < lam i) ∧ (∀ i, (A *ᵥ z) i < b i) ∧
    ∀ i, lam i * (b i - (A *ᵥ z) i) = μ

lemma isIneqCentralPathPoint_def [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R) (z : n → R) (lam : m → R) :
    IsIneqCentralPathPoint A b c μ z lam =
      (c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 < lam i) ∧ (∀ i, (A *ᵥ z) i < b i) ∧
        ∀ i, lam i * (b i - (A *ᵥ z) i) = μ) := rfl

@[simp, grind =] lemma isIneqCentralPathPoint_iff [Fintype m] [Fintype n] [CommRing R]
    [PartialOrder R] {A : Matrix m n R} {b : m → R} {c : n → R} {μ : R}
    {z : n → R} {lam : m → R} :
    IsIneqCentralPathPoint A b c μ z lam ↔
      c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 < lam i) ∧ (∀ i, (A *ᵥ z) i < b i) ∧
        ∀ i, lam i * (b i - (A *ᵥ z) i) = μ := .rfl

/-- Perturbed KKT system with weak inequalities `0 ≤ lam i` and `(A *ᵥ z) i ≤ b i`. -/
@[expose] def IsIneqCentralPathKKT [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R) (z : n → R) (lam : m → R) : Prop :=
  c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, (A *ᵥ z) i ≤ b i) ∧
    ∀ i, lam i * (b i - (A *ᵥ z) i) = μ

lemma isIneqCentralPathKKT_def [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (μ : R) (z : n → R) (lam : m → R) :
    IsIneqCentralPathKKT A b c μ z lam =
      (c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, (A *ᵥ z) i ≤ b i) ∧
        ∀ i, lam i * (b i - (A *ᵥ z) i) = μ) := rfl

@[simp, grind =] lemma isIneqCentralPathKKT_iff [Fintype m] [Fintype n] [CommRing R]
    [PartialOrder R] {A : Matrix m n R} {b : m → R} {c : n → R} {μ : R}
    {z : n → R} {lam : m → R} :
    IsIneqCentralPathKKT A b c μ z lam ↔
      c + Aᵀ *ᵥ lam = 0 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, (A *ᵥ z) i ≤ b i) ∧
        ∀ i, lam i * (b i - (A *ᵥ z) i) = μ := .rfl

section Projections
variable [Fintype m] [Fintype n] [CommRing R] [PartialOrder R]
  {A : Matrix m n R} {b : m → R} {c : n → R} {μ : R} {z : n → R} {lam : m → R}

theorem IsIneqCentralPathPoint.stat (h : IsIneqCentralPathPoint A b c μ z lam) :
    c + Aᵀ *ᵥ lam = 0 := h.1

theorem IsIneqCentralPathPoint.lam_pos (h : IsIneqCentralPathPoint A b c μ z lam) (i : m) :
    0 < lam i := h.2.1 i

theorem IsIneqCentralPathPoint.mulVec_lt (h : IsIneqCentralPathPoint A b c μ z lam) (i : m) :
    (A *ᵥ z) i < b i := h.2.2.1 i

theorem IsIneqCentralPathPoint.compSlack (h : IsIneqCentralPathPoint A b c μ z lam) (i : m) :
    lam i * (b i - (A *ᵥ z) i) = μ := h.2.2.2 i

theorem IsIneqCentralPathPoint.to_isIneqCentralPathKKT
    (h : IsIneqCentralPathPoint A b c μ z lam) :
    IsIneqCentralPathKKT A b c μ z lam :=
  ⟨h.stat, fun i ↦ (h.lam_pos i).le, fun i ↦ (h.mulVec_lt i).le, h.compSlack⟩

/-- Primal feasibility in `UnrestrictedDual` conventions (`(-A) *ᵥ z ≥ -b`). -/
theorem IsIneqCentralPathPoint.to_isUnrestrictedIneqPrimalFeasible
    [IsOrderedAddMonoid R] (h : IsIneqCentralPathPoint A b c μ z lam) :
    IsUnrestrictedIneqPrimalFeasible (-A) (-b) z := fun i ↦ by
  simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using (h.mulVec_lt i).le

/-- Dual feasibility in `UnrestrictedDual` conventions (`(-A)ᵀ *ᵥ lam = c`, `lam ≥ 0`). -/
theorem IsIneqCentralPathPoint.to_isUnrestrictedIneqDualFeasible
    (h : IsIneqCentralPathPoint A b c μ z lam) :
    IsUnrestrictedIneqDualFeasible (-A) c lam := by
  refine ⟨?_, fun i ↦ (h.lam_pos i).le⟩
  have hst := h.stat
  rw [Matrix.transpose_neg, Matrix.neg_mulVec]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hst)

end Projections

section DualityAndRescaling
variable [Fintype m] [Fintype n] [CommRing R]
  {A : Matrix m n R} {b : m → R} {c : n → R} {μ : R} {z : n → R} {lam : m → R}

/-- Exact central-path duality gap: `c ⬝ᵥ z - (-b) ⬝ᵥ lam = (Fintype.card m : R) * μ`. -/
theorem IsIneqCentralPathPoint.dualityGap_eq [PartialOrder R]
    (h : IsIneqCentralPathPoint A b c μ z lam) :
    c ⬝ᵥ z - (-b) ⬝ᵥ lam = (Fintype.card m : R) * μ := by
  have hst : (-A)ᵀ *ᵥ lam = c := by
    rw [Matrix.transpose_neg, Matrix.neg_mulVec]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h.stat)
  have hsub := unrestrictedIneq_primalObj_sub_dualObj_eq_of_transpose_mulVec_eq hst (-b) z
  rw [hsub]
  have heq : ((-A) *ᵥ z - -b) ⬝ᵥ lam = ∑ i : m, lam i * (b i - (A *ᵥ z) i) := by
    simp only [dotProduct, Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  simp [h.compSlack]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- For `0 < μ`, nonnegative KKT conditions force strict positivity `0 < lam i` and
`(A *ᵥ z) i < b i`. -/
theorem isIneqCentralPathKKT_iff_isIneqCentralPathPoint (hμ : 0 < μ) :
    IsIneqCentralPathKKT A b c μ z lam ↔ IsIneqCentralPathPoint A b c μ z lam := by
  refine ⟨fun h ↦ ⟨h.1, fun i ↦ ?_, fun i ↦ ?_, h.2.2.2⟩,
    IsIneqCentralPathPoint.to_isIneqCentralPathKKT⟩
  · have hm : lam i * (b i - (A *ᵥ z) i) = μ := h.2.2.2 i
    have hne : lam i ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hm; linarith
    exact lt_of_le_of_ne (h.2.1 i) hne.symm
  · have hm : lam i * (b i - (A *ᵥ z) i) = μ := h.2.2.2 i
    have hne : b i - (A *ᵥ z) i ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hm; linarith
    exact lt_of_le_of_ne (h.2.2.1 i) (sub_ne_zero.mp hne).symm

/-- Suboptimality bound against any feasible `z'`: `c ⬝ᵥ z - c ⬝ᵥ z' ≤ m * μ`. -/
theorem IsIneqCentralPathPoint.suboptimality_le (h : IsIneqCentralPathPoint A b c μ z lam)
    {z' : n → R} (hz' : ∀ i, (A *ᵥ z') i ≤ b i) :
    c ⬝ᵥ z - c ⬝ᵥ z' ≤ (Fintype.card m : R) * μ := by
  have hz'F : IsUnrestrictedIneqPrimalFeasible (-A) (-b) z' := fun i ↦ by
    simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz' i
  have hweak := unrestrictedIneq_weak_duality hz'F h.to_isUnrestrictedIneqDualFeasible
  rw [← h.dualityGap_eq]
  exact sub_le_sub_left hweak (c ⬝ᵥ z)

/-- **Row-rescaling invariance**: for positive row scales `ζ : m → R`, `(z, lam)` satisfies the
central-path system for `(diag(ζ) * A, ζ * b)` iff `(z, ζ * lam)` satisfies the central-path
system for `(A, b)`. -/
theorem isIneqCentralPathPoint_diagonal_mul_iff [DecidableEq m]
    {ζ : m → R} (hζ : ∀ i, 0 < ζ i) :
    IsIneqCentralPathPoint (Matrix.diagonal ζ * A) (fun i ↦ ζ i * b i) c μ z lam ↔
      IsIneqCentralPathPoint A b c μ z (fun i ↦ ζ i * lam i) := by
  have hT : (Matrix.diagonal ζ * A)ᵀ *ᵥ lam = Aᵀ *ᵥ fun i ↦ ζ i * lam i := by
    have hdiag : Matrix.diagonal ζ *ᵥ lam = fun i ↦ ζ i * lam i :=
      funext (Matrix.mulVec_diagonal ζ lam)
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, hdiag]
  have hP : ∀ i, ((Matrix.diagonal ζ * A) *ᵥ z) i < ζ i * b i ↔ (A *ᵥ z) i < b i := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    exact mul_lt_mul_iff_of_pos_left (hζ i)
  have hC : ∀ i, lam i * (ζ i * b i - ((Matrix.diagonal ζ * A) *ᵥ z) i) =
      (ζ i * lam i) * (b i - (A *ᵥ z) i) := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    ring
  simp only [isIneqCentralPathPoint_iff, hT, hP, hC]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  exact (mul_pos_iff_of_pos_left (hζ i)).symm

/-- Weak-KKT variant of row-rescaling invariance for `IsIneqCentralPathKKT`. -/
theorem isIneqCentralPathKKT_diagonal_mul_iff [DecidableEq m]
    {ζ : m → R} (hζ : ∀ i, 0 < ζ i) :
    IsIneqCentralPathKKT (Matrix.diagonal ζ * A) (fun i ↦ ζ i * b i) c μ z lam ↔
      IsIneqCentralPathKKT A b c μ z (fun i ↦ ζ i * lam i) := by
  have hT : (Matrix.diagonal ζ * A)ᵀ *ᵥ lam = Aᵀ *ᵥ fun i ↦ ζ i * lam i := by
    have hdiag : Matrix.diagonal ζ *ᵥ lam = fun i ↦ ζ i * lam i :=
      funext (Matrix.mulVec_diagonal ζ lam)
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, hdiag]
  have hP : ∀ i, ((Matrix.diagonal ζ * A) *ᵥ z) i ≤ ζ i * b i ↔ (A *ᵥ z) i ≤ b i := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    exact mul_le_mul_iff_of_pos_left (hζ i)
  have hC : ∀ i, lam i * (ζ i * b i - ((Matrix.diagonal ζ * A) *ᵥ z) i) =
      (ζ i * lam i) * (b i - (A *ᵥ z) i) := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    ring
  simp only [isIneqCentralPathKKT_iff, hT, hP, hC]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  exact (mul_nonneg_iff_of_pos_left (hζ i)).symm

end DualityAndRescaling

end CentralPathDefs

/-! ### 2. Logarithmic Barrier Calculus, Convexity, and Optimality -/

section LogBarrierCalculus

variable {m n : Type*}

/-- Continuous linear functional `dz ↦ v ⬝ᵥ dz` on `n → ℝ` built from coordinate projections. -/
@[expose] noncomputable def dotContinuousLinearMap [Fintype n] (v : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  ∑ j : n, v j • ContinuousLinearMap.proj (R := ℝ) j

@[simp, grind =] lemma dotContinuousLinearMap_apply [Fintype n] (v dz : n → ℝ) :
    dotContinuousLinearMap v dz = v ⬝ᵥ dz := by
  simp [dotContinuousLinearMap, dotProduct]

/-- Logarithmic barrier objective `B_τ(z) = c ⬝ᵥ z - τ * ∑ i, log (b i - (A *ᵥ z) i)`. -/
@[expose] noncomputable def logBarrierObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (τ : ℝ) (z : n → ℝ) : ℝ :=
  c ⬝ᵥ z - τ * ∑ i : m, Real.log (b i - (A *ᵥ z) i)

lemma logBarrierObj_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (τ : ℝ) (z : n → ℝ) :
    logBarrierObj A b c τ z = c ⬝ᵥ z - τ * ∑ i : m, Real.log (b i - (A *ᵥ z) i) := rfl

private lemma hasFDerivAt_rowMulVec [Fintype n] (A : Matrix m n ℝ) (i : m) (z : n → ℝ) :
    HasFDerivAt (fun x ↦ (A *ᵥ x) i) (dotContinuousLinearMap (A i)) z := by
  have heq : (fun x ↦ (A *ᵥ x) i) = fun x ↦ dotContinuousLinearMap (A i) x := by
    ext x; simp [Matrix.mulVec]
  rw [heq]
  exact (dotContinuousLinearMap (A i)).hasFDerivAt

private lemma continuous_mulVec [Fintype n] (A : Matrix m n ℝ) :
    Continuous (A *ᵥ ·) :=
  continuous_pi fun i ↦
    (dotContinuousLinearMap (A i)).continuous.congr fun x ↦ by simp [Matrix.mulVec]

/-- The strict interior `{z | ∀ i, (A *ᵥ z) i < b i}` is open in `n → ℝ`. -/
theorem isOpen_ineqPrimalStrictSet [Finite m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsOpen (IneqPrimalStrictSet A b) := by
  have heq : IneqPrimalStrictSet A b =
      ⋂ i : m, (fun z ↦ (A *ᵥ z) i - b i) ⁻¹' Set.Iio 0 := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Iio.preimage (((continuous_apply i).comp (continuous_mulVec A)).sub continuous_const)

/-- The strict interior `{z | ∀ i, (A *ᵥ z) i < b i}` is convex. -/
theorem convex_ineqPrimalStrictSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (IneqPrimalStrictSet A b) := by
  intro x hx y hy a b0 ha hb hab i
  have hx' := hx i
  have hy' := hy i
  have hlin : (A *ᵥ (a • x + b0 • y)) i = a * (A *ᵥ x) i + b0 * (A *ᵥ y) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_all
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp_all
    · calc a * (A *ᵥ x) i + b0 * (A *ᵥ y) i
          < a * b i + b0 * b i :=
            add_lt_add (mul_lt_mul_of_pos_left hx' ha_pos) (mul_lt_mul_of_pos_left hy' hb_pos)
        _ = b i := by rw [← add_mul, hab, one_mul]

/-- Smoothness ($C^k$) of `logBarrierObj A b c τ` on `IneqPrimalStrictSet A b`. -/
theorem contDiffOn_logBarrierObj [Fintype m] [Fintype n] {k : ℕ∞ω} (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (τ : ℝ) :
    ContDiffOn ℝ k (logBarrierObj A b c τ) (IneqPrimalStrictSet A b) := by
  have hlin_eq : (fun z : n → ℝ ↦ c ⬝ᵥ z) = fun z ↦ dotContinuousLinearMap c z := by
    ext x; simp
  have hlin : ContDiff ℝ k (fun z : n → ℝ ↦ c ⬝ᵥ z) := by
    rw [hlin_eq]; exact (dotContinuousLinearMap c).contDiff
  refine hlin.contDiffOn.sub (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ?_))
  refine ContDiffOn.log ?_ fun z hz ↦ sub_ne_zero.mpr (hz i).ne'
  have hrow_eq : (fun z : n → ℝ ↦ (A *ᵥ z) i) = fun z ↦ dotContinuousLinearMap (A i) z := by
    ext x; simp [Matrix.mulVec]
  exact contDiffOn_const.sub
    (by rw [hrow_eq]; exact (dotContinuousLinearMap (A i)).contDiff.contDiffOn)

/-- Exact Fréchet derivative of `logBarrierObj A b c τ` at any point in the strict interior. -/
theorem hasFDerivAt_logBarrierObj [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    (c : n → ℝ) (τ : ℝ) {z : n → ℝ} (hz : z ∈ IneqPrimalStrictSet A b) :
    HasFDerivAt (logBarrierObj A b c τ)
      (dotContinuousLinearMap (c + Aᵀ *ᵥ fun i ↦ τ / (b i - (A *ᵥ z) i))) z := by
  have hterm : ∀ i : m, HasFDerivAt (fun x ↦ Real.log (b i - (A *ᵥ x) i))
      (-(b i - (A *ᵥ z) i)⁻¹ • dotContinuousLinearMap (A i)) z := fun i ↦ by
    have hs : HasFDerivAt (fun x ↦ b i - (A *ᵥ x) i) (-dotContinuousLinearMap (A i)) z := by
      simpa only [zero_sub] using
        (hasFDerivAt_const (b i) z).fun_sub (hasFDerivAt_rowMulVec A i z)
    have hlog : HasDerivAt Real.log (b i - (A *ᵥ z) i)⁻¹ (b i - (A *ᵥ z) i) :=
      Real.hasDerivAt_log (sub_ne_zero.mpr (hz i).ne')
    refine (hlog.comp_hasFDerivAt z hs).congr_fderiv ?_
    ext dz; simp
  have hsum : HasFDerivAt (fun x ↦ ∑ i : m, Real.log (b i - (A *ᵥ x) i))
      (∑ i : m, -(b i - (A *ᵥ z) i)⁻¹ • dotContinuousLinearMap (A i)) z :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hlin_c : HasFDerivAt (fun x : n → ℝ ↦ c ⬝ᵥ x) (dotContinuousLinearMap c) z := by
    refine (dotContinuousLinearMap c).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall ?_)
    intro x; exact (dotContinuousLinearMap_apply c x).symm
  have hfull : HasFDerivAt (logBarrierObj A b c τ)
      (dotContinuousLinearMap c - τ • ∑ i : m, -(b i -
        (A *ᵥ z) i)⁻¹ • dotContinuousLinearMap (A i)) z :=
    (hlin_c.fun_sub (hsum.const_mul τ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hfull.congr_fderiv ?_
  ext dz
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, dotContinuousLinearMap_apply, smul_eq_mul]
  rw [add_dotProduct, dotProduct_comm (Aᵀ *ᵥ _), Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [div_eq_mul_inv, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
    sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : (A *ᵥ dz) i = ∑ j : n, A i j * dz j := rfl
  rw [hvec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Convexity of `logBarrierObj A b c τ` on `IneqPrimalStrictSet A b` for `0 ≤ τ`. -/
theorem convexOn_logBarrierObj [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (IneqPrimalStrictSet A b) (logBarrierObj A b c τ) := by
  have hconv := convex_ineqPrimalStrictSet A b
  have hlin : ConvexOn ℝ (IneqPrimalStrictSet A b) (fun z ↦ c ⬝ᵥ z) := by
    refine ⟨hconv, fun x _ y _ a b0 _ _ _ ↦ ?_⟩
    dsimp only
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  have hlog : ∀ i : m, ConvexOn ℝ (IneqPrimalStrictSet A b)
      (fun z ↦ -(Real.log (b i - (A *ᵥ z) i))) := fun i ↦ by
    refine ⟨hconv, fun x hx y hy a b0 ha hb hab ↦ ?_⟩
    have h1 := strictConcaveOn_log_Ioi.concaveOn.neg.2
      (show b i - (A *ᵥ x) i ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr (hx i))
      (show b i - (A *ᵥ y) i ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr (hy i)) ha hb hab
    have heq : b i - (A *ᵥ (a • x + b0 • y)) i =
        a * (b i - (A *ᵥ x) i) + b0 * (b i - (A *ᵥ y) i) := by
      have hlinA : (A *ᵥ (a • x + b0 • y)) i = a * (A *ᵥ x) i + b0 * (A *ᵥ y) i := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      calc b i - (A *ᵥ (a • x + b0 • y)) i
          = (a + b0) * b i - (a * (A *ᵥ x) i + b0 * (A *ᵥ y) i) := by rw [hab, one_mul, hlinA]
        _ = a * (b i - (A *ᵥ x) i) + b0 * (b i - (A *ᵥ y) i) := by ring
    simpa only [smul_eq_mul, Pi.neg_apply, heq] using h1
  have hsum : ConvexOn ℝ (IneqPrimalStrictSet A b)
      (fun z ↦ τ * ∑ i : m, -(Real.log (b i - (A *ᵥ z) i))) := by
    have hsum0 : ConvexOn ℝ (IneqPrimalStrictSet A b)
        (fun z ↦ ∑ i : m, -(Real.log (b i - (A *ᵥ z) i))) := by
      refine ⟨hconv, fun x hx y hy a b0 ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul] at hlog ⊢
      calc ∑ i : m, -(Real.log (b i - (A *ᵥ (a • x + b0 • y)) i))
          ≤ ∑ i : m, (a * -(Real.log (b i - (A *ᵥ x) i)) +
              b0 * -(Real.log (b i - (A *ᵥ y) i))) :=
            Finset.sum_le_sum fun i _ ↦ (hlog i).2 hx hy ha hb hab
        _ = a * (∑ i : m, -(Real.log (b i - (A *ᵥ x) i))) +
              b0 * (∑ i : m, -(Real.log (b i - (A *ᵥ y) i))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [smul_eq_mul] using hsum0.smul hτ
  have heq : logBarrierObj A b c τ =
      fun z ↦ c ⬝ᵥ z + τ * ∑ i : m, -(Real.log (b i - (A *ᵥ z) i)) := by
    ext z
    simp only [logBarrierObj_def, Finset.sum_neg_distrib, mul_neg, sub_eq_add_neg]
  rw [heq]
  exact hlin.add hsum

/-- Strict convexity of `logBarrierObj A b c τ` on `IneqPrimalStrictSet A b` when `0 < τ` and `A`
has full column rank (`Function.Injective (A *ᵥ ·)`). -/
theorem strictConvexOn_logBarrierObj [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hInj : Function.Injective (A *ᵥ ·)) (b : m → ℝ) (c : n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    StrictConvexOn ℝ (IneqPrimalStrictSet A b) (logBarrierObj A b c τ) := by
  refine ⟨convex_ineqPrimalStrictSet A b, fun x hx y hy hxy a b0 ha hb hab ↦ ?_⟩
  have hne : A *ᵥ x ≠ A *ᵥ y := fun h ↦ hxy (hInj h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, b i₀ - (A *ᵥ x) i₀ ≠ b i₀ - (A *ᵥ y) i₀ := by
    by_contra h; push Not at h
    apply hne; ext i; linarith [h i]
  have heq_row : ∀ i z₁ z₂,
      b i - (A *ᵥ (a • z₁ + b0 • z₂)) i =
        a * (b i - (A *ᵥ z₁) i) + b0 * (b i - (A *ᵥ z₂) i) := fun i z₁ z₂ ↦ by
    have hlinA : (A *ᵥ (a • z₁ + b0 • z₂)) i = a * (A *ᵥ z₁) i + b0 * (A *ᵥ z₂) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc b i - (A *ᵥ (a • z₁ + b0 • z₂)) i
        = (a + b0) * b i - (a * (A *ᵥ z₁) i + b0 * (A *ᵥ z₂) i) := by rw [hab, one_mul, hlinA]
      _ = a * (b i - (A *ᵥ z₁) i) + b0 * (b i - (A *ᵥ z₂) i) := by ring
  have hstrict : -(Real.log (b i₀ - (A *ᵥ (a • x + b0 • y)) i₀)) <
      a * -(Real.log (b i₀ - (A *ᵥ x) i₀)) + b0 * -(Real.log (b i₀ - (A *ᵥ y) i₀)) := by
    rw [heq_row i₀ x y]
    simpa only [smul_eq_mul, Pi.neg_apply] using strictConcaveOn_log_Ioi.neg.2
      (sub_pos.mpr (hx i₀)) (sub_pos.mpr (hy i₀)) hi₀ ha hb hab
  have hle : ∀ i : m, -(Real.log (b i - (A *ᵥ (a • x + b0 • y)) i)) ≤
      a * -(Real.log (b i - (A *ᵥ x) i)) + b0 * -(Real.log (b i - (A *ᵥ y) i)) := fun i ↦ by
    rw [heq_row i x y]
    simpa only [smul_eq_mul, Pi.neg_apply] using strictConcaveOn_log_Ioi.concaveOn.neg.2
      (sub_pos.mpr (hx i)) (sub_pos.mpr (hy i)) ha.le hb.le hab
  have hsum_lt : ∑ i : m, -(Real.log (b i - (A *ᵥ (a • x + b0 • y)) i)) <
      ∑ i : m, (a * -(Real.log (b i - (A *ᵥ x) i)) + b0 * -(Real.log (b i - (A *ᵥ y) i))) :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hstrict⟩
  have hlin_c : c ⬝ᵥ (a • x + b0 • y) = a * (c ⬝ᵥ x) + b0 * (c ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [logBarrierObj_def, smul_eq_mul]
  have hsum_neg : -(∑ i : m, Real.log (b i - (A *ᵥ (a • x + b0 • y)) i)) =
      ∑ i : m, -(Real.log (b i - (A *ᵥ (a • x + b0 • y)) i)) := by rw [Finset.sum_neg_distrib]
  have hsum_split : ∑ i : m, (a * -(Real.log (b i - (A *ᵥ x) i)) +
      b0 * -(Real.log (b i - (A *ᵥ y) i))) =
      a * (-(∑ i : m, Real.log (b i - (A *ᵥ x) i))) +
        b0 * (-(∑ i : m, Real.log (b i - (A *ᵥ y) i))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib]
  rw [hsum_split] at hsum_lt
  rw [← hsum_neg] at hsum_lt
  linarith [mul_lt_mul_of_pos_left hsum_lt hτ]

/-- On the strict interior, `z` minimizes `logBarrierObj A b c τ` (for `0 ≤ τ`) iff its barrier
gradient `c + Aᵀ *ᵥ (fun i ↦ τ / (b i - (A *ᵥ z) i))` vanishes. -/
theorem isMinOn_logBarrierObj_iff_grad_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {z : n → ℝ}
    (hz : z ∈ IneqPrimalStrictSet A b) :
    IsMinOn (logBarrierObj A b c τ) (IneqPrimalStrictSet A b) z ↔
      c + Aᵀ *ᵥ (fun i ↦ τ / (b i - (A *ᵥ z) i)) = 0 := by
  classical
  have hfd := hasFDerivAt_logBarrierObj c τ hz
  constructor
  · intro hmin
    have hloc : IsLocalMin (logBarrierObj A b c τ) z :=
      hmin.isLocalMin ((isOpen_ineqPrimalStrictSet A b).mem_nhds hz)
    have hfz : fderiv ℝ (logBarrierObj A b c τ) z = 0 := hloc.fderiv_eq_zero
    rw [hfd.fderiv] at hfz
    ext j
    have hval := DFunLike.congr_fun hfz (Pi.single j 1)
    simpa [dotContinuousLinearMap_apply] using hval
  · intro hgrad y hy
    have hconv := convexOn_logBarrierObj A b c hτ
    have hcurve : HasDerivAt (fun t : ℝ ↦ logBarrierObj A b c τ (z + t • (y - z))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
      have hfd0 : HasFDerivAt (logBarrierObj A b c τ)
          (dotContinuousLinearMap (c + Aᵀ *ᵥ fun i ↦ τ / (b i - (A *ᵥ z) i))) (z +
            (0 : ℝ) • (y - z)) := by
        simpa using hfd
      have hc := hfd0.comp_hasDerivAt (0 : ℝ) hline
      refine hc.congr_deriv ?_
      simp [dotContinuousLinearMap_apply, hgrad]
    have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (logBarrierObj A b c τ (z + t • (y - z)) - logBarrierObj A b c τ z) / t ≤
          logBarrierObj A b c τ y - logBarrierObj A b c τ z := fun t ht ↦ by
      have hcv := hconv.2 hz hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have hpt : (1 - t) • z + t • y = z + t • (y - z) := by ext j; simp; ring
      rw [hpt] at hcv
      simp only [smul_eq_mul] at hcv
      rw [div_le_iff₀ ht.1]
      linarith
    have htend : Tendsto
        (fun t : ℝ ↦ (logBarrierObj A b c τ (z + t • (y - z)) - logBarrierObj A b c τ z) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have ht := hasDerivAt_iff_tendsto_slope.mp hcurve
      have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht
      have hts := ht.mono_left hsub
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field, div_eq_inv_mul]
    have hle : (0 : ℝ) ≤ logBarrierObj A b c τ y - logBarrierObj A b c τ z :=
      le_of_tendsto htend <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact hslope t ht
    exact sub_nonneg.mp hle

/-- On the strict interior, for `0 < τ`, `z` minimizes `logBarrierObj A b c τ` iff there exists a
multiplier vector `lam` making `(z, lam)` a strict central-path point. -/
theorem isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {z : n → ℝ} (hz : z ∈ IneqPrimalStrictSet A b) :
    IsMinOn (logBarrierObj A b c τ) (IneqPrimalStrictSet A b) z ↔
      ∃ lam : m → ℝ, IsIneqCentralPathPoint A b c τ z lam := by
  rw [isMinOn_logBarrierObj_iff_grad_eq_zero hτ.le hz]
  refine ⟨fun hgrad ↦ ⟨fun i ↦ τ / (b i - (A *ᵥ z) i), hgrad,
    fun i ↦ div_pos hτ (sub_pos.mpr (hz i)), hz, fun i ↦ ?_⟩, ?_⟩
  · exact div_mul_cancel₀ τ (sub_pos.mpr (hz i)).ne'
  · rintro ⟨lam, hst, -, -, hcomp⟩
    have hlam : lam = fun i ↦ τ / (b i - (A *ᵥ z) i) := funext fun i ↦
      eq_div_of_mul_eq (sub_pos.mpr (hz i)).ne' (hcomp i)
    rwa [← hlam]

end LogBarrierCalculus

/-! ### 3. Existence, Uniqueness, and Convergence of the Central Path -/

section CentralPathExistenceConvergence

variable {m n : Type*}

private lemma scalar_barrier_lower_bound {a τ t : ℝ} (ha : 0 < a) (hτ : 0 < τ) (ht : 0 < t) :
    τ * (1 - Real.log (τ / a)) ≤ a * t - τ * Real.log t := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha ht) hτ)
  have hdiv : Real.log (a * t / τ) = Real.log t - Real.log (τ / a) := by
    rw [show a * t / τ = t / (τ / a) by field_simp [ha.ne', hτ.ne']]
    exact Real.log_div ht.ne' (div_pos hτ ha).ne'
  rw [hdiv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hτ.ne'] at hmul
  linarith

private lemma scalar_barrier_upper_coercive {a τ t : ℝ} (ha : 0 < a) (hτ : 0 < τ) (ht : 0 < t) :
    (a / 2) * t + τ * (1 + Real.log (a / (2 * τ))) ≤ a * t - τ * Real.log t := by
  have hpos : 0 < a / (2 * τ) * t := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (div_pos ha (by positivity)).ne' ht.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have hcancel : τ * (a / (2 * τ) * t - 1) = (a / 2) * t - τ := by
    field_simp [hτ.ne']
  rw [hcancel] at hmul
  linarith

private lemma posDef_transpose_mul_self [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hInj : Function.Injective (A *ᵥ ·)) : (Aᵀ * A).PosDef := by
  classical
  have hsymm : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm) ?_
  intro x hx
  have hAx : A *ᵥ x ≠ 0 := fun h ↦ hx (hInj (h.trans (Matrix.mulVec_zero A).symm))
  have hdot : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : m, (A *ᵥ x) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  simp only [star_trivial, hdot]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, (A *ᵥ x) i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hAx (funext h)
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma isBounded_of_mulVec_bounded [Finite m] [Fintype n] {A : Matrix m n ℝ}
    (hInj : Function.Injective (A *ᵥ ·)) (C : ℝ) :
    Bornology.IsBounded {z : n → ℝ | ∀ i, |(A *ᵥ z) i| ≤ C} := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rcases isEmpty_or_nonempty n with hn | hn
  · refine isBounded_iff_forall_norm_le.mpr ⟨0, fun z _ ↦ ?_⟩
    have hz0 : z = 0 := Subsingleton.elim z 0
    simp [hz0]
  have hPD := posDef_transpose_mul_self hInj
  have hdet : IsUnit (Aᵀ * A).det := hPD.det_pos.ne'.isUnit
  let L : Matrix n m ℝ := (Aᵀ * A)⁻¹ * Aᵀ
  have hL : ∀ z : n → ℝ, z = L *ᵥ (A *ᵥ z) := fun z ↦ by
    have hinv : L * A = 1 := by
      dsimp [L]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j : n ↦ ∑ i : m, |L j i| * max C 0)
  have hB0 : 0 ≤ B := by
    obtain ⟨j₀⟩ := hn
    exact le_trans (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (le_max_right C 0))
      (Finset.le_sup' (fun j : n ↦ ∑ i : m, |L j i| * max C 0) (Finset.mem_univ j₀))
  refine isBounded_iff_forall_norm_le.mpr ⟨B, fun z hz ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hB0]
  intro j
  rw [Real.norm_eq_abs, hL z]
  calc |(L *ᵥ (A *ᵥ z)) j|
      = |∑ i : m, L j i * (A *ᵥ z) i| := rfl
    _ ≤ ∑ i : m, |L j i * (A *ᵥ z) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : m, |L j i| * |(A *ᵥ z) i| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : m, |L j i| * max C 0 := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hz i).trans (le_max_left C 0)) (abs_nonneg _)
    _ ≤ B := Finset.le_sup' (fun j : n ↦ ∑ i : m, |L j i| * max C 0) (Finset.mem_univ j)

variable [Fintype m] [Fintype n]

private lemma logBarrierObj_eq_sum_slack {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {lam₀ : m → ℝ} (hst : c + Aᵀ *ᵥ lam₀ = 0) (τ : ℝ) (z : n → ℝ) :
    logBarrierObj A b c τ z =
      ∑ i : m, (lam₀ i * (b i - (A *ᵥ z) i) - τ * Real.log (b i - (A *ᵥ z) i)) - b ⬝ᵥ lam₀ := by
  have hc : c = -(Aᵀ *ᵥ lam₀) := eq_neg_of_add_eq_zero_left hst
  have hcz : c ⬝ᵥ z = ∑ i : m, lam₀ i * (b i - (A *ᵥ z) i) - b ⬝ᵥ lam₀ := by
    rw [hc, neg_dotProduct, dotProduct_comm _ z, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hb : ∑ i : m, lam₀ i * b i = ∑ i : m, b i * lam₀ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have ha : ∑ i : m, lam₀ i * (A *ᵥ z) i = ∑ i : m, (A *ᵥ z) i * lam₀ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  rw [logBarrierObj_def, hcz, Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  ring

private lemma exists_isMinOn_logBarrierObj {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) :
    ∃ z : n → ℝ, z ∈ IneqPrimalStrictSet A b ∧
      IsMinOn (logBarrierObj A b c τ) (IneqPrimalStrictSet A b) z := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · obtain ⟨z₀, hz₀_mem⟩ := hz₀
    refine ⟨z₀, hz₀_mem, fun z _ ↦ ?_⟩
    have hAx : A *ᵥ z = A *ᵥ z₀ := funext fun i ↦ (hm.false i).elim
    rw [hInj hAx]
    exact le_rfl
  obtain ⟨z₀, hz₀_mem⟩ := hz₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := hlam₀
  let M : m → ℝ := fun j ↦ τ * (1 - Real.log (τ / lam₀ j))
  let K : ℝ := logBarrierObj A b c τ z₀ + b ⬝ᵥ lam₀
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : m ↦ Real.exp (-(K - (∑ j : m, M j - M i)) / τ))
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : m ↦ (2 / lam₀ i) * ((K - (∑ j : m, M j - M i)) -
      τ * (1 + Real.log (lam₀ i / (2 * τ)))))
  have hε : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact Real.exp_pos _
  have hbound : ∀ z ∈ IneqPrimalStrictSet A b,
      logBarrierObj A b c τ z ≤ logBarrierObj A b c τ z₀ →
        ∀ i : m, ε ≤ b i - (A *ᵥ z) i ∧ b i - (A *ᵥ z) i ≤ R := by
    intro z hz hle i
    have hs_pos : ∀ j : m, 0 < b j - (A *ᵥ z) j := fun j ↦ sub_pos.mpr (hz j)
    have hsum_le :
        ∑ j : m, (lam₀ j * (b j - (A *ᵥ z) j) - τ * Real.log (b j - (A *ᵥ z) j)) ≤ K := by
      have h1 := logBarrierObj_eq_sum_slack (b := b) hlam₀_st τ z
      linarith
    have hM_sum : ∑ j ∈ Finset.univ.erase i, M j ≤
        ∑ j ∈ Finset.univ.erase i,
          (lam₀ j * (b j - (A *ᵥ z) j) - τ * Real.log (b j - (A *ᵥ z) j)) :=
      Finset.sum_le_sum fun j _ ↦ scalar_barrier_lower_bound (hlam₀_pos j) hτ (hs_pos j)
    have hsum_split : ∑ j : m, (lam₀ j * (b j - (A *ᵥ z) j) - τ * Real.log (b j - (A *ᵥ z) j)) =
        (lam₀ i * (b i - (A *ᵥ z) i) - τ * Real.log (b i - (A *ᵥ z) i)) +
          ∑ j ∈ Finset.univ.erase i,
            (lam₀ j * (b j - (A *ᵥ z) j) - τ * Real.log (b j - (A *ᵥ z) j)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hM_split : ∑ j : m, M j - M i = ∑ j ∈ Finset.univ.erase i, M j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    have hi_le : lam₀ i * (b i - (A *ᵥ z) i) - τ * Real.log (b i - (A *ᵥ z) i) ≤
        K - (∑ j : m, M j - M i) := by
      rw [hM_split]; linarith
    have hlo : ε ≤ b i - (A *ᵥ z) i := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_
      have hlog_ge : -(K - (∑ j : m, M j - M i)) / τ ≤ Real.log (b i - (A *ᵥ z) i) := by
        have hpos_mul : 0 ≤ lam₀ i * (b i - (A *ᵥ z) i) :=
          mul_nonneg (hlam₀_pos i).le (hs_pos i).le
        rw [div_le_iff₀ hτ]
        linarith
      exact (Real.le_log_iff_exp_le (hs_pos i)).mp hlog_ge
    have hhi : b i - (A *ᵥ z) i ≤ R := by
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
      have huc := scalar_barrier_upper_coercive (hlam₀_pos i) hτ (hs_pos i)
      have hdiv : (lam₀ i / 2) * (b i - (A *ᵥ z) i) ≤
          (K - (∑ j : m, M j - M i)) - τ * (1 + Real.log (lam₀ i / (2 * τ))) := by
        linarith
      have hhalf : 0 < lam₀ i / 2 := half_pos (hlam₀_pos i)
      have hdiv2 : b i - (A *ᵥ z) i ≤
          ((K - (∑ j : m, M j - M i)) - τ * (1 + Real.log (lam₀ i / (2 * τ)))) / (lam₀ i / 2) :=
        (le_div_iff₀ hhalf).mpr (by rwa [mul_comm])
      rw [show (2 / lam₀ i) * ((K - (∑ j : m, M j - M i)) -
          τ * (1 + Real.log (lam₀ i / (2 * τ)))) =
          ((K - (∑ j : m, M j - M i)) - τ * (1 + Real.log (lam₀ i / (2 * τ)))) / (lam₀ i / 2) by
        field_simp [(hlam₀_pos i).ne']]
      exact hdiv2
    exact ⟨hlo, hhi⟩
  let Kset : Set (n → ℝ) := {z | ∀ i : m, ε ≤ b i - (A *ᵥ z) i ∧ b i - (A *ᵥ z) i ≤ R}
  have hKset_sub : Kset ⊆ IneqPrimalStrictSet A b := fun z hz i ↦ by
    have := (hz i).1
    linarith
  have hKset_closed : IsClosed Kset := by
    have heq : Kset = ⋂ i : m, (fun z : n → ℝ ↦ b i - (A *ᵥ z) i) ⁻¹' Set.Icc ε R := by
      ext z; simp [Kset]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
      (continuous_const.sub ((continuous_apply i).comp (continuous_mulVec A)))
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ |b i| + max |ε| |R|)
  have hKset_bdd : Bornology.IsBounded Kset := by
    refine (isBounded_of_mulVec_bounded hInj C).subset fun z hz i ↦ ?_
    have hbd := hz i
    have hab : |b i - (A *ᵥ z) i| ≤ max |ε| |R| :=
      abs_le.mpr ⟨by linarith [neg_le_abs ε, le_max_left |ε| |R|],
        by linarith [le_abs_self R, le_max_right |ε| |R|]⟩
    calc |(A *ᵥ z) i| = |b i - (b i - (A *ᵥ z) i)| := by ring_nf
      _ ≤ |b i| + |b i - (A *ᵥ z) i| := abs_sub _ _
      _ ≤ |b i| + max |ε| |R| := add_le_add le_rfl hab
      _ ≤ C := Finset.le_sup' (fun i : m ↦ |b i| + max |ε| |R|) (Finset.mem_univ i)
  have hKset_compact : IsCompact Kset :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKset_closed, hKset_bdd⟩
  have hz₀_K : z₀ ∈ Kset := hbound z₀ hz₀_mem (le_refl _)
  have hcont : ContinuousOn (logBarrierObj A b c τ) Kset :=
    (contDiffOn_logBarrierObj (k := 1) A b c τ).continuousOn.mono hKset_sub
  obtain ⟨zStar, hzStar_K, hzStar_min⟩ := hKset_compact.exists_isMinOn ⟨z₀, hz₀_K⟩ hcont
  refine ⟨zStar, hKset_sub hzStar_K, fun z hz ↦ ?_⟩
  by_cases hle : logBarrierObj A b c τ z ≤ logBarrierObj A b c τ z₀
  · exact hzStar_min (hbound z hz hle)
  · exact le_trans (hzStar_min hz₀_K) (lt_of_not_ge hle).le

/-- **Existence and uniqueness of the inequality LP central path**: under injectivity of `A`,
strict primal feasibility, and dual strict feasibility, for every `τ > 0` there exists a unique
strict central-path pair `(z, lam)`. -/
theorem existsUnique_isIneqCentralPathPoint {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) :
    ∃! p : (n → ℝ) × (m → ℝ), IsIneqCentralPathPoint A b c τ p.1 p.2 := by
  obtain ⟨zStar, hzStar, hmin⟩ := exists_isMinOn_logBarrierObj hInj hz₀ hlam₀ hτ
  obtain ⟨lamStar, hcp⟩ :=
    (isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint hτ hzStar).mp hmin
  refine ⟨(zStar, lamStar), hcp, ?_⟩
  rintro ⟨z, lam⟩ hp
  have hz_min : IsMinOn (logBarrierObj A b c τ) (IneqPrimalStrictSet A b) z :=
    (isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint hτ hp.mulVec_lt).mpr ⟨lam, hp⟩
  have hz_eq : z = zStar := by
    by_contra hne
    have hsc := strictConvexOn_logBarrierObj hInj b c hτ
    have hmid_mem : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar ∈ IneqPrimalStrictSet A b :=
      (convex_ineqPrimalStrictSet A b) hp.mulVec_lt hzStar (by norm_num) (by norm_num) (by norm_num)
    have hlt := hsc.2 hp.mulVec_lt hzStar hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle_min : logBarrierObj A b c τ zStar ≤
        logBarrierObj A b c τ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar) := hmin hmid_mem
    have hle_z : logBarrierObj A b c τ z = logBarrierObj A b c τ zStar :=
      le_antisymm (hz_min hzStar) (hmin hp.mulVec_lt)
    simp only [smul_eq_mul] at hlt
    linarith
  subst hz_eq
  ext
  · rfl
  · rename_i i
    have h1 : lam i = τ / (b i - (A *ᵥ z) i) :=
      eq_div_of_mul_eq (sub_pos.mpr (hp.mulVec_lt i)).ne' (hp.compSlack i)
    have h2 : lamStar i = τ / (b i - (A *ᵥ z) i) :=
      eq_div_of_mul_eq (sub_pos.mpr (hcp.mulVec_lt i)).ne' (hcp.compSlack i)
    exact h1.trans h2.symm

/-- Canonical central-path primal solution `z_τ` (`0` if no central-path point exists). -/
noncomputable def centralPathPrimal (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (τ : ℝ) : n → ℝ :=
  by
    classical
    exact if h : ∃ p : (n → ℝ) × (m → ℝ), IsIneqCentralPathPoint A b c τ p.1 p.2 then h.choose.1
    else 0

/-- Canonical central-path dual multiplier `lam_τ` (`0` if no central-path point exists). -/
noncomputable def centralPathDual (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (τ : ℝ) : m → ℝ :=
  by
    classical
    exact if h : ∃ p : (n → ℝ) × (m → ℝ), IsIneqCentralPathPoint A b c τ p.1 p.2 then h.choose.2
    else 0

/-- Verification that `(centralPathPrimal, centralPathDual)` is a strict central-path point under
injectivity of `A`, strict primal feasibility, dual strict feasibility, and `0 < τ`. -/
theorem isIneqCentralPathPoint_centralPath {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) :
    IsIneqCentralPathPoint A b c τ (centralPathPrimal A b c τ) (centralPathDual A b c τ) := by
  classical
  have hex : ∃ p : (n → ℝ) × (m → ℝ), IsIneqCentralPathPoint A b c τ p.1 p.2 :=
    let ⟨p, hp, _⟩ := existsUnique_isIneqCentralPathPoint hInj hz₀ hlam₀ hτ
    ⟨p, hp⟩
  simpa only [centralPathPrimal, centralPathDual, dite_eq_left_of_eq_true (eq_true hex)] using
    hex.choose_spec

/-- Any strict central-path point equals `(centralPathPrimal, centralPathDual)` when `A` is
injective and `0 < τ`. -/
theorem eq_centralPath_of_isIneqCentralPathPoint {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    {z : n → ℝ} {lam : m → ℝ}
    (hInj : Function.Injective (A *ᵥ ·)) (hτ : 0 < τ)
    (hcp : IsIneqCentralPathPoint A b c τ z lam) :
    z = centralPathPrimal A b c τ ∧ lam = centralPathDual A b c τ := by
  have huniq := existsUnique_isIneqCentralPathPoint hInj ⟨z, hcp.mulVec_lt⟩
    ⟨lam, hcp.lam_pos, hcp.stat⟩ hτ
  have hcp0 := isIneqCentralPathPoint_centralPath hInj ⟨z, hcp.mulVec_lt⟩
    ⟨lam, hcp.lam_pos, hcp.stat⟩ hτ
  have heq : (z, lam) = (centralPathPrimal A b c τ, centralPathDual A b c τ) :=
    huniq.unique hcp hcp0
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Optimal LP primal-dual attainment under strict primal and dual feasibility. -/
theorem exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_strictFeas
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0) :
    ∃ zStar lamStar,
      IsUnrestrictedIneqPrimalOptimal (-A) (-b) c zStar ∧
        IsUnrestrictedIneqDualOptimal (-A) (-b) c lamStar ∧
        c ⬝ᵥ zStar = (-b) ⬝ᵥ lamStar := by
  obtain ⟨z₀, hz₀_mem⟩ := hz₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := hlam₀
  refine exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
    ⟨z₀, fun i ↦ ?_⟩ ⟨lam₀, ?_, fun i ↦ (hlam₀_pos i).le⟩
  · simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using (hz₀_mem i).le
  · rw [Matrix.transpose_neg, Matrix.neg_mulVec]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hlam₀_st)

/-- Lower bound `c ⬝ᵥ zStar ≤ c ⬝ᵥ centralPathPrimal A b c τ`. -/
theorem optVal_le_dotProduct_centralPathPrimal {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) {zStar : n → ℝ} (hzStar : IsUnrestrictedIneqPrimalOptimal (-A) (-b) c zStar) :
    c ⬝ᵥ zStar ≤ c ⬝ᵥ centralPathPrimal A b c τ :=
  hzStar.le_dotProduct
    (isIneqCentralPathPoint_centralPath hInj hz₀ hlam₀ hτ).to_isUnrestrictedIneqPrimalFeasible

/-- Upper suboptimality bound `c ⬝ᵥ centralPathPrimal A b c τ - c ⬝ᵥ zStar ≤ m * τ`. -/
theorem dotProduct_centralPathPrimal_sub_le {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ : ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) {zStar : n → ℝ} (hzStar : IsUnrestrictedIneqPrimalOptimal (-A) (-b) c zStar) :
    c ⬝ᵥ centralPathPrimal A b c τ - c ⬝ᵥ zStar ≤ (Fintype.card m : ℝ) * τ := by
  have hfeas : ∀ i, (A *ᵥ zStar) i ≤ b i := fun i ↦ by
    have hi := hzStar.isUnrestrictedIneqPrimalFeasible i
    simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hi
  exact (isIneqCentralPathPoint_centralPath hInj hz₀ hlam₀ hτ).suboptimality_le hfeas

/-- Convergence of the central-path primal objective value `c ⬝ᵥ z_τ → c ⬝ᵥ zStar` as
`τ → 0⁺`. -/
theorem tendsto_dotProduct_centralPathPrimal {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    {zStar : n → ℝ} (hzStar : IsUnrestrictedIneqPrimalOptimal (-A) (-b) c zStar) :
    Tendsto (fun τ ↦ c ⬝ᵥ centralPathPrimal A b c τ) (𝓝[>] 0) (𝓝 (c ⬝ᵥ zStar)) := by
  have hup : Tendsto (fun τ : ℝ ↦ c ⬝ᵥ zStar + (Fintype.card m : ℝ) * τ) (𝓝[>] 0)
      (𝓝 (c ⬝ᵥ zStar)) := by
    have h0 : Tendsto (fun τ : ℝ ↦ c ⬝ᵥ zStar + (Fintype.card m : ℝ) * τ) (𝓝 0)
        (𝓝 (c ⬝ᵥ zStar + (Fintype.card m : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    simpa only [mul_zero, add_zero] using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact optVal_le_dotProduct_centralPathPrimal hInj hz₀ hlam₀ hτ hzStar
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    linarith [dotProduct_centralPathPrimal_sub_le hInj hz₀ hlam₀ hτ hzStar]

/-- Uniform L1 bound on the central-path dual multipliers from a strictly interior point `z₀` with
margin `δ ≤ b i - (A *ᵥ z₀) i`. -/
theorem sum_centralPathDual_le {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {τ δ : ℝ} {z₀ : n → ℝ}
    (hInj : Function.Injective (A *ᵥ ·)) (hδ : 0 < δ)
    (hz₀ : ∀ i, δ ≤ b i - (A *ᵥ z₀) i)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) {zStar : n → ℝ} (hzStar : IsUnrestrictedIneqPrimalOptimal (-A) (-b) c zStar) :
    ∑ i : m, centralPathDual A b c τ i ≤
      ((Fintype.card m : ℝ) * τ + c ⬝ᵥ z₀ - c ⬝ᵥ zStar) / δ := by
  have hz₀_str : z₀ ∈ IneqPrimalStrictSet A b := fun i ↦ by linarith [hz₀ i]
  have hcp := isIneqCentralPathPoint_centralPath hInj ⟨z₀, hz₀_str⟩ hlam₀ hτ
  have hsum_le : δ * ∑ i : m, centralPathDual A b c τ i ≤
      ∑ i : m, centralPathDual A b c τ i * (b i - (A *ᵥ z₀) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hz₀ i) (hcp.lam_pos i).le
  have hid : ∑ i : m, centralPathDual A b c τ i * (b i - (A *ᵥ z₀) i) =
      b ⬝ᵥ centralPathDual A b c τ + c ⬝ᵥ z₀ := by
    have hc : c = -(Aᵀ *ᵥ centralPathDual A b c τ) := eq_neg_of_add_eq_zero_left hcp.stat
    have hcz : c ⬝ᵥ z₀ = -(centralPathDual A b c τ ⬝ᵥ (A *ᵥ z₀)) := by
      calc c ⬝ᵥ z₀ = -(Aᵀ *ᵥ centralPathDual A b c τ) ⬝ᵥ z₀ := by conv_lhs => rw [hc]
        _ = -(centralPathDual A b c τ ⬝ᵥ (A *ᵥ z₀)) := by
          rw [neg_dotProduct, dotProduct_comm _ z₀, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_comm]
    rw [hcz]
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hsw : ∑ i : m, centralPathDual A b c τ i * b i =
        ∑ i : m, b i * centralPathDual A b c τ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  have hgap : b ⬝ᵥ centralPathDual A b c τ =
      (Fintype.card m : ℝ) * τ - c ⬝ᵥ centralPathPrimal A b c τ := by
    have hg := hcp.dualityGap_eq
    rw [neg_dotProduct] at hg
    linarith
  have hopt := optVal_le_dotProduct_centralPathPrimal hInj ⟨z₀, hz₀_str⟩ hlam₀ hτ hzStar
  rw [le_div_iff₀ hδ, mul_comm _ δ]
  linarith

/-- If the dual optimal set is a singleton `{lamStar}`, then `centralPathDual A b c τ → lamStar`
as `τ → 0⁺`. -/
theorem tendsto_centralPathDual_of_unique_dualOptimal {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hInj : Function.Injective (A *ᵥ ·))
    (hz₀ : ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet A b)
    (hlam₀ : ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + Aᵀ *ᵥ lam₀ = 0)
    {lamStar : m → ℝ} (hlamStar : IsUnrestrictedIneqDualOptimal (-A) (-b) c lamStar)
    (huniq : ∀ lam' : m → ℝ, IsUnrestrictedIneqDualOptimal (-A) (-b) c lam' → lam' = lamStar) :
    Tendsto (centralPathDual A b c) (𝓝[>] 0) (𝓝 lamStar) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact tendsto_const_nhds.congr fun τ ↦ Subsingleton.elim _ _
  obtain ⟨z₀, hz₀_mem⟩ := hz₀
  obtain ⟨zStar, hzStar, hval⟩ :=
    exists_isUnrestrictedIneqPrimalOptimal_of_isUnrestrictedIneqDualOptimal hlamStar
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : m ↦ b i - (A *ᵥ z₀) i)
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact sub_pos.mpr (hz₀_mem i)
  have hz₀_δ : ∀ i : m, δ ≤ b i - (A *ᵥ z₀) i := fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)
  let M : ℝ := ((Fintype.card m : ℝ) * 1 + c ⬝ᵥ z₀ - c ⬝ᵥ zStar) / δ
  let K : Set (m → ℝ) := Set.pi Set.univ fun _ : m ↦ Set.Icc 0 M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ), centralPathDual A b c τ ∈ K := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ i _
    have hcp := isIneqCentralPathPoint_centralPath hInj ⟨z₀, hz₀_mem⟩ hlam₀ hτ.1
    have hsum := sum_centralPathDual_le hInj hδ hz₀_δ hlam₀ hτ.1 hzStar
    have hle_sum : centralPathDual A b c τ i ≤ ∑ j : m, centralPathDual A b c τ j :=
      Finset.single_le_sum (fun j _ ↦ (hcp.lam_pos j).le) (Finset.mem_univ i)
    have hM_le : ((Fintype.card m : ℝ) * τ + c ⬝ᵥ z₀ - c ⬝ᵥ zStar) / δ ≤ M :=
      div_le_div_of_nonneg_right (by
        have hc : (Fintype.card m : ℝ) * τ ≤ (Fintype.card m : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hτ.2.le (Nat.cast_nonneg _)
        linarith) hδ.le
    exact ⟨(hcp.lam_pos i).le, le_trans hle_sum (le_trans hsum hM_le)⟩
  refine Tendsto.mono_right ?_ le_rfl
  change Filter.map (centralPathDual A b c) (𝓝[>] 0) ≤ 𝓝 lamStar
  refine hK_compact.le_nhds_of_unique_clusterPt (Filter.mem_map.mpr hmem) ?_
  intro lam hlamK hclust
  have hne : (𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0)).NeBot := hclust.neBot
  have hnn : ∀ i : m, 0 ≤ lam i := fun i ↦ (hlamK i trivial).1
  have hst : (-A)ᵀ *ᵥ lam = c := by
    have hcont : Continuous (fun y : m → ℝ ↦ (-A)ᵀ *ᵥ y) := continuous_mulVec (-A)ᵀ
    have ht1 : Tendsto (fun y : m → ℝ ↦ (-A)ᵀ *ᵥ y)
        (𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0)) (𝓝 ((-A)ᵀ *ᵥ lam)) :=
      hcont.continuousAt.tendsto.mono_left inf_le_left
    have hev : ∀ᶠ y in 𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0), (-A)ᵀ *ᵥ y = c := by
      refine Filter.mem_inf_of_right (Filter.mem_map.mpr ?_)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      exact (isIneqCentralPathPoint_centralPath hInj ⟨z₀, hz₀_mem⟩ hlam₀ hτ
        ).to_isUnrestrictedIneqDualFeasible.1
    have ht2 : Tendsto (fun y : m → ℝ ↦ (-A)ᵀ *ᵥ y)
        (𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0)) (𝓝 c) :=
      tendsto_const_nhds.congr' (hev.mono fun y hy ↦ hy.symm)
    exact tendsto_nhds_unique ht1 ht2
  have hobj : (-b) ⬝ᵥ lam = (-b) ⬝ᵥ lamStar := by
    have hcont : Continuous (fun y : m → ℝ ↦ (-b) ⬝ᵥ y) :=
      (dotContinuousLinearMap (-b)).continuous.congr fun y ↦ dotContinuousLinearMap_apply (-b) y
    have ht1 : Tendsto (fun y : m → ℝ ↦ (-b) ⬝ᵥ y)
        (𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0)) (𝓝 ((-b) ⬝ᵥ lam)) :=
      hcont.continuousAt.tendsto.mono_left inf_le_left
    have hpr : Tendsto (fun τ : ℝ ↦ c ⬝ᵥ centralPathPrimal A b c τ - (Fintype.card m : ℝ) * τ)
        (𝓝[>] 0) (𝓝 ((-b) ⬝ᵥ lamStar)) := by
      have hsub : Tendsto (fun τ : ℝ ↦ c ⬝ᵥ centralPathPrimal A b c τ - (Fintype.card m : ℝ) * τ)
          (𝓝[>] 0) (𝓝 (c ⬝ᵥ zStar - (Fintype.card m : ℝ) * 0)) :=
        (tendsto_dotProduct_centralPathPrimal hInj ⟨z₀, hz₀_mem⟩ hlam₀ hzStar).sub
          ((tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds)
      simpa only [mul_zero, sub_zero, hval] using hsub
    have hcom : Tendsto (fun τ ↦ (-b) ⬝ᵥ centralPathDual A b c τ)
        (𝓝[>] 0) (𝓝 ((-b) ⬝ᵥ lamStar)) := by
      refine hpr.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      have hgap := (isIneqCentralPathPoint_centralPath hInj ⟨z₀, hz₀_mem⟩ hlam₀ hτ).dualityGap_eq
      linarith
    have ht2 : Tendsto (fun y : m → ℝ ↦ (-b) ⬝ᵥ y)
        (𝓝 lam ⊓ Filter.map (centralPathDual A b c) (𝓝[>] 0)) (𝓝 ((-b) ⬝ᵥ lamStar)) :=
      (show Tendsto (fun y : m → ℝ ↦ (-b) ⬝ᵥ y)
        (Filter.map (centralPathDual A b c) (𝓝[>] 0)) (𝓝 ((-b) ⬝ᵥ lamStar)) from
          hcom).mono_left inf_le_right
    exact tendsto_nhds_unique ht1 ht2
  have hopt_lam : IsUnrestrictedIneqDualOptimal (-A) (-b) c lam :=
    ⟨⟨hst, hnn⟩, fun y hy ↦ by rw [hobj]; exact hlamStar.dotProduct_le hy⟩
  exact huniq lam hopt_lam

end CentralPathExistenceConvergence

/-! ### 4. KKT Jacobian Invertibility and Parametric Smoothness -/

section CentralPathSmoothness

variable {m n : Type*}

/-- Central-path KKT Jacobian block matrix
`[[0, Aᵀ], [-diag(lam) * A, diag(s)]] : Matrix (n ⊕ m) (n ⊕ m) ℝ`. -/
@[expose] def centralPathKKTMatrix [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (lam s : m → ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks 0 Aᵀ (-Matrix.diagonal lam * A) (Matrix.diagonal s)

lemma centralPathKKTMatrix_def [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (lam s : m → ℝ) :
    centralPathKKTMatrix A lam s =
      Matrix.fromBlocks 0 Aᵀ (-Matrix.diagonal lam * A) (Matrix.diagonal s) := rfl

@[simp, grind =] lemma centralPathKKTMatrix_apply [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (lam s : m → ℝ) (r t : n ⊕ m) :
    centralPathKKTMatrix A lam s r t =
      Matrix.fromBlocks 0 Aᵀ (-Matrix.diagonal lam * A) (Matrix.diagonal s) r t := rfl

private lemma centralPathKKTMatrix_mulVec_inl [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) (lam s : m → ℝ)
    (dx : n ⊕ m → ℝ) (j : n) :
    (centralPathKKTMatrix A lam s *ᵥ dx) (Sum.inl j) =
      (Aᵀ *ᵥ (dx ∘ Sum.inr)) j := by
  simp only [centralPathKKTMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl,
    Matrix.zero_mulVec, zero_add]

private lemma centralPathKKTMatrix_mulVec_inr [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) (lam s : m → ℝ)
    (dx : n ⊕ m → ℝ) (i : m) :
    (centralPathKKTMatrix A lam s *ᵥ dx) (Sum.inr i) =
      -lam i * (A *ᵥ (dx ∘ Sum.inl)) i + s i * dx (Sum.inr i) := by
  simp only [centralPathKKTMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply,
    Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Pi.neg_apply, neg_mul, Function.comp_apply]

/-- Nonsingularity of `centralPathKKTMatrix A lam s` whenever `A` has full column rank and
`lam > 0`, `s > 0`. -/
theorem isUnit_centralPathKKTMatrix [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hInj : Function.Injective (A *ᵥ ·))
    {lam s : m → ℝ} (hlam : ∀ i, 0 < lam i) (hs : ∀ i, 0 < s i) :
    IsUnit (centralPathKKTMatrix A lam s) := by
  have hMv : ∀ x : n ⊕ m → ℝ, centralPathKKTMatrix A lam s *ᵥ x = 0 → x = 0 := by
    intro x hx
    let dz : n → ℝ := fun j ↦ x (Sum.inl j)
    let dlam : m → ℝ := fun i ↦ x (Sum.inr i)
    have htop : Aᵀ *ᵥ dlam = 0 := by
      ext j
      have hj := congr_fun hx (Sum.inl j)
      rwa [centralPathKKTMatrix_mulVec_inl] at hj
    have hbot : ∀ i : m, -lam i * (A *ᵥ dz) i + s i * dlam i = 0 := by
      intro i
      have hi := congr_fun hx (Sum.inr i)
      rwa [centralPathKKTMatrix_mulVec_inr] at hi
    have hdlam : ∀ i : m, dlam i = (lam i / s i) * (A *ᵥ dz) i := fun i ↦ by
      have hb := hbot i
      have hne : s i ≠ 0 := (hs i).ne'
      field_simp [hne]
      linarith
    have hdot : ∑ i : m, (lam i / s i) * (A *ᵥ dz) i ^ 2 = 0 := by
      have h0 : (Aᵀ *ᵥ dlam) ⬝ᵥ dz = 0 := by rw [htop, zero_dotProduct]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
      rw [← h0]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdlam i]
      ring
    have hAz : A *ᵥ dz = 0 := by
      ext i
      have hnonneg : ∀ j ∈ (Finset.univ : Finset m), 0 ≤ (lam j / s j) * (A *ᵥ dz) j ^ 2 :=
        fun j _ ↦ mul_nonneg (div_pos (hlam j) (hs j)).le (sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
      have hpos : lam i / s i ≠ 0 := (div_pos (hlam i) (hs i)).ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hpos)
    have hdz0 : dz = 0 := hInj (hAz.trans (Matrix.mulVec_zero A).symm)
    ext (j | i)
    · exact congr_fun hdz0 j
    · change dlam i = 0
      rw [hdlam i, hAz, Pi.zero_apply, mul_zero]
  let T : (n ⊕ m → ℝ) →ₗ[ℝ] (n ⊕ m → ℝ) := Matrix.toLin' (centralPathKKTMatrix A lam s)
  have hker : LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx ↦ hMv x (by simpa [T] using hx)
  have hunitT : IsUnit T := (LinearMap.isUnit_iff_ker_eq_bot T).mpr hker
  have hunitM : IsUnit ((Matrix.toLinAlgEquiv' (R := ℝ) (n := n ⊕ m)).symm T) :=
    IsUnit.map (Matrix.toLinAlgEquiv' (R := ℝ) (n := n ⊕ m)).symm hunitT
  simpa [T] using hunitM

/-- Perturbed KKT residual map `γ = (z, lam) ↦ (c + Aᵀ *ᵥ lam, lam * (b - A *ᵥ z) - τ)`. -/
@[expose] def centralPathKKTMap [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (τ : ℝ) (γ : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  Sum.elim (c + Aᵀ *ᵥ fun i ↦ γ (Sum.inr i))
    (fun i ↦ γ (Sum.inr i) * (b i - (A *ᵥ fun j ↦ γ (Sum.inl j)) i) - τ)

lemma centralPathKKTMap_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (τ : ℝ) (γ : n ⊕ m → ℝ) :
    centralPathKKTMap A b c τ γ =
      Sum.elim (c + Aᵀ *ᵥ fun i ↦ γ (Sum.inr i))
        (fun i ↦ γ (Sum.inr i) * (b i - (A *ᵥ fun j ↦ γ (Sum.inl j)) i) - τ) := rfl

@[simp, grind =] lemma centralPathKKTMap_inl [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (τ : ℝ) (γ : n ⊕ m → ℝ) (j : n) :
    centralPathKKTMap A b c τ γ (Sum.inl j) = c j + (Aᵀ *ᵥ fun i ↦ γ (Sum.inr i)) j := rfl

@[simp, grind =] lemma centralPathKKTMap_inr [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (τ : ℝ) (γ : n ⊕ m → ℝ) (i : m) :
    centralPathKKTMap A b c τ γ (Sum.inr i) =
      γ (Sum.inr i) * (b i - (A *ᵥ fun j ↦ γ (Sum.inl j)) i) - τ := rfl

/-- Exact Fréchet derivative of `centralPathKKTMap A b c τ` wrt `γ`, given by the linear map
induced by `centralPathKKTMatrix`. -/
theorem hasFDerivAt_centralPathKKTMap [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (τ : ℝ) (γ : n ⊕ m → ℝ) :
    HasFDerivAt (centralPathKKTMap A b c τ)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (centralPathKKTMatrix A (fun i ↦ γ (Sum.inr i))
          (fun i ↦ b i - (A *ᵥ fun j ↦ γ (Sum.inl j)) i)))) γ := by
  let proj : (r : n ⊕ m) → (n ⊕ m → ℝ) →L[ℝ] ℝ :=
    fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ m ↦ ℝ) r
  let L := LinearMap.toContinuousLinearMap
    (Matrix.mulVecLin (centralPathKKTMatrix A (fun i ↦ γ (Sum.inr i))
      (fun i ↦ b i - (A *ᵥ fun j ↦ γ (Sum.inl j)) i)))
  have hpi : ∀ r : n ⊕ m,
      HasFDerivAt (fun x : n ⊕ m → ℝ ↦ centralPathKKTMap A b c τ x r) ((proj r).comp L) γ := by
    rintro (j | i)
    · let Lj : (n ⊕ m → ℝ) →L[ℝ] ℝ := ∑ i : m, A i j • proj (Sum.inr i)
      have hsum : HasFDerivAt (fun x : n ⊕ m → ℝ ↦ c j + Lj x) (0 + Lj) γ :=
        (hasFDerivAt_const (𝕜 := ℝ) (c j) γ).fun_add Lj.hasFDerivAt
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
      · simp [Lj, proj, Matrix.mulVec, dotProduct]
      · ext dγ
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          centralPathKKTMatrix_mulVec_inl]
        simp [Lj, proj, Matrix.mulVec, dotProduct]
    · let rowL : (n ⊕ m → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • proj (Sum.inl j)
      have hAz : HasFDerivAt (fun x : n ⊕ m → ℝ ↦ b i - rowL x) (-rowL) γ :=
        ((hasFDerivAt_const (𝕜 := ℝ) (b i) γ).fun_sub rowL.hasFDerivAt).congr_fderiv
          (zero_sub rowL)
      have hmul : HasFDerivAt
          (fun x : n ⊕ m → ℝ ↦ proj (Sum.inr i) x * (b i - rowL x) - τ)
          (proj (Sum.inr i) γ • (-rowL) + (b i - rowL γ) • proj (Sum.inr i)) γ :=
        (((proj (Sum.inr i)).hasFDerivAt.fun_mul hAz).fun_sub
          (hasFDerivAt_const (𝕜 := ℝ) τ γ)).congr_fderiv (sub_zero _)
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
      · simp [rowL, proj, Matrix.mulVec, dotProduct]
      · ext dγ
        simp only [L, proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
        rw [centralPathKKTMatrix_mulVec_inr]
        simp [rowL, proj, Matrix.mulVec, dotProduct]
  exact hasFDerivAt_pi.mpr hpi

private noncomputable def matrixToCLE {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : IsUnit M) :
    (κ → ℝ) ≃L[ℝ] (κ → ℝ) :=
  let hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  LinearEquiv.toContinuousLinearEquiv <|
    LinearEquiv.ofLinearMap (Matrix.mulVecLin M) (Matrix.mulVecLin M⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mulVecLin_one])

/-- **Parametric $C^k$ smoothness of the central path**: if `q ↦ A q` and `q ↦ b q` are
entrywise $C^k$ (`1 ≤ k`) on an open set `U` in a real Banach space `Q` and each `A q` is
injective with strict primal and dual feasibility on `U`, then for any `τ > 0` the central-path
pair `q ↦ (centralPathPrimal (A q) (b q) c τ, centralPathDual (A q) (b q) c τ)` is $C^k$ on
`U`. -/
theorem contDiffOn_centralPath [Fintype m] [Fintype n]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {U : Set Q} (hU : IsOpen U) {k : ℕ∞ω} (hk : 1 ≤ k)
    {A : Q → Matrix m n ℝ} {b : Q → m → ℝ} (c : n → ℝ) {τ : ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun q ↦ A q i j) U)
    (hb : ∀ i, ContDiffOn ℝ k (fun q ↦ b q i) U)
    (hInj : ∀ q ∈ U, Function.Injective (A q *ᵥ ·))
    (hP : ∀ q ∈ U, ∃ z₀ : n → ℝ, z₀ ∈ IneqPrimalStrictSet (A q) (b q))
    (hD : ∀ q ∈ U, ∃ lam₀ : m → ℝ, (∀ i, 0 < lam₀ i) ∧ c + (A q)ᵀ *ᵥ lam₀ = 0)
    (hτ : 0 < τ) :
    ContDiffOn ℝ k
      (fun q ↦ (centralPathPrimal (A q) (b q) c τ, centralPathDual (A q) (b q) c τ)) U := by
  classical
  let proj : (r : n ⊕ m) → (n ⊕ m → ℝ) →L[ℝ] ℝ :=
    fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ m ↦ ℝ) r
  let G : Q × (n ⊕ m → ℝ) → (n ⊕ m → ℝ) :=
    fun p ↦ centralPathKKTMap (A p.1) (b p.1) c τ p.2
  have hfst : ContDiffOn ℝ k (Prod.fst : Q × (n ⊕ m → ℝ) → Q) (U ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ k (Prod.snd : Q × (n ⊕ m → ℝ) → (n ⊕ m → ℝ)) (U ×ˢ Set.univ) :=
    contDiff_snd.contDiffOn
  have hA_prod : ∀ i j, ContDiffOn ℝ k (fun p : Q × (n ⊕ m → ℝ) ↦ A p.1 i j) (U ×ˢ Set.univ) :=
    fun i j ↦ (hA i j).comp hfst fun _ hp ↦ hp.1
  have hb_prod : ∀ i, ContDiffOn ℝ k (fun p : Q × (n ⊕ m → ℝ) ↦ b p.1 i) (U ×ˢ Set.univ) :=
    fun i ↦ (hb i).comp hfst fun _ hp ↦ hp.1
  have hcoord : ∀ r : n ⊕ m, ContDiffOn ℝ k (fun p : Q × (n ⊕ m → ℝ) ↦ p.2 r) (U ×ˢ Set.univ) :=
    fun r ↦ (proj r).contDiff.comp_contDiffOn hsnd
  have hG : ContDiffOn ℝ k G (U ×ˢ Set.univ) := by
    rw [contDiffOn_pi]
    rintro (j | i)
    · have h1 : ContDiffOn ℝ k
          (fun p : Q × (n ⊕ m → ℝ) ↦ c j + ∑ i : m, A p.1 i j * p.2 (Sum.inr i))
          (U ×ˢ Set.univ) :=
        contDiffOn_const.add (ContDiffOn.sum fun i _ ↦ (hA_prod i j).mul (hcoord (Sum.inr i)))
      exact h1
    · have h2 : ContDiffOn ℝ k
          (fun p : Q × (n ⊕ m → ℝ) ↦ p.2 (Sum.inr i) *
            (b p.1 i - ∑ j : n, A p.1 i j * p.2 (Sum.inl j)) - τ) (U ×ˢ Set.univ) :=
        ((hcoord (Sum.inr i)).mul
          ((hb_prod i).sub (ContDiffOn.sum fun j _ ↦
            (hA_prod i j).mul (hcoord (Sum.inl j))))).sub contDiffOn_const
      exact h2
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  refine contDiffOn_of_locally_contDiffOn fun q₀ hq₀ ↦ ?_
  have hcp₀ := isIneqCentralPathPoint_centralPath (hInj q₀ hq₀) (hP q₀ hq₀) (hD q₀ hq₀) hτ
  let z₀ := centralPathPrimal (A q₀) (b q₀) c τ
  let lam₀ := centralPathDual (A q₀) (b q₀) c τ
  let γ₀ : n ⊕ m → ℝ := Sum.elim z₀ lam₀
  have hG0 : G (q₀, γ₀) = 0 := by
    ext (j | i)
    · exact congr_fun hcp₀.stat j
    · exact sub_eq_zero.mpr (hcp₀.compSlack i)
  have hG_at : ContDiffAt ℝ k G (q₀, γ₀) :=
    hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq₀, trivial⟩)
  have hK_unit : IsUnit (centralPathKKTMatrix (A q₀) lam₀ (fun i ↦ b q₀ i - (A q₀ *ᵥ z₀) i)) :=
    isUnit_centralPathKKTMatrix (hInj q₀ hq₀) hcp₀.lam_pos fun i ↦ sub_pos.mpr (hcp₀.mulVec_lt i)
  have hslice_eq : fderiv ℝ G (q₀, γ₀) ∘L ContinuousLinearMap.inr ℝ Q (n ⊕ m → ℝ) =
      LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin
          (centralPathKKTMatrix (A q₀) lam₀ (fun i ↦ b q₀ i - (A q₀ *ᵥ z₀) i))) := by
    have hG_diff : DifferentiableAt ℝ G (q₀, γ₀) := hG_at.differentiableAt hk0
    have hmk : HasFDerivAt (fun γ : n ⊕ m → ℝ ↦ (q₀, γ))
        (ContinuousLinearMap.inr ℝ Q (n ⊕ m → ℝ)) γ₀ := by
      have hm := (hasFDerivAt_const (𝕜 := ℝ) q₀ γ₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) γ₀)
      refine hm.congr_fderiv ?_
      ext x <;> rfl
    have h1 : HasFDerivAt (fun γ ↦ G (q₀, γ))
        (fderiv ℝ G (q₀, γ₀) ∘L ContinuousLinearMap.inr ℝ Q (n ⊕ m → ℝ)) γ₀ :=
      hG_diff.hasFDerivAt.comp γ₀ hmk
    have h2 := hasFDerivAt_centralPathKKTMap (A q₀) (b q₀) c τ γ₀
    simp only [γ₀, Sum.elim_inl, Sum.elim_inr] at h2
    exact h1.unique h2
  have hi : (fderiv ℝ G (q₀, γ₀) ∘SL ContinuousLinearMap.inr ℝ Q (n ⊕ m → ℝ)).IsInvertible := by
    refine ⟨matrixToCLE hK_unit, ?_⟩
    rw [hslice_eq]
    ext dγ r
    simp [matrixToCLE]
  obtain ⟨W₀, hW₀_open, hq₀W₀, hcdW₀⟩ :=
    hG.exists_isOpen_contDiffOn_implicitFunction (hU.prod isOpen_univ) ⟨hq₀, trivial⟩ hk0 hi
  let γLoc : Q → (n ⊕ m → ℝ) := hG_at.implicitFunction hk0 hi
  have hγ₀ : γLoc q₀ = γ₀ := hG_at.implicitFunction_apply_self hk0 hi
  have hev_iff := hG_at.eventually_apply_eq_iff_implicitFunction hk0 hi
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_iff
  obtain ⟨Pu, hPu, Pγ, hPγ, hProd⟩ := hev_iff
  have hγLoc_cont : ContinuousAt γLoc q₀ :=
    hcdW₀.continuousOn.continuousAt (hW₀_open.mem_nhds hq₀W₀)
  have hA_cont : ∀ i j, ContinuousAt (fun q ↦ A q i j) q₀ := fun i j ↦
    (hA i j).continuousOn.continuousAt (hU.mem_nhds hq₀)
  have hb_cont : ∀ i, ContinuousAt (fun q ↦ b q i) q₀ := fun i ↦
    (hb i).continuousOn.continuousAt (hU.mem_nhds hq₀)
  have hgood_ev : ∀ᶠ q in 𝓝 q₀,
      q ∈ U ∧ q ∈ W₀ ∧ Pu q ∧ Pγ (γLoc q) ∧
        (∀ i : m, 0 < γLoc q (Sum.inr i)) ∧
        (∀ i : m, (A q *ᵥ fun j ↦ γLoc q (Sum.inl j)) i < b q i) := by
    refine (hU.eventually_mem hq₀).and <| (hW₀_open.eventually_mem hq₀W₀).and <| hPu.and <|
      (hγLoc_cont.tendsto.eventually (by simpa only [hγ₀] using hPγ)).and ?_
    refine (eventually_all.mpr fun i ↦ ?_).and (eventually_all.mpr fun i ↦ ?_)
    · exact ((continuous_apply (Sum.inr i)).continuousAt.comp hγLoc_cont).tendsto
        (isOpen_Ioi.mem_nhds (by simpa [hγ₀, γ₀] using hcp₀.lam_pos i))
    · have hsum_cont : ∀ s : Finset n,
          ContinuousAt (fun q ↦ ∑ j ∈ s, A q i j * γLoc q (Sum.inl j)) q₀ := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp [continuousAt_const]
        | @insert j s hj ih =>
          have hcoord_cont : ContinuousAt (fun q ↦ γLoc q (Sum.inl j)) q₀ :=
            (continuous_apply (Sum.inl j)).continuousAt.comp hγLoc_cont
          have hprod : ContinuousAt (fun q ↦ A q i j * γLoc q (Sum.inl j)) q₀ :=
            (hA_cont i j).fun_mul hcoord_cont
          simpa only [Finset.sum_insert hj] using hprod.fun_add ih
      have hdiff_cont :
          ContinuousAt (fun q ↦ (A q *ᵥ fun j ↦ γLoc q (Sum.inl j)) i - b q i) q₀ :=
        (hsum_cont Finset.univ).sub (hb_cont i)
      have hmem : ∀ᶠ q in 𝓝 q₀, (A q *ᵥ fun j ↦ γLoc q (Sum.inl j)) i - b q i < 0 :=
        hdiff_cont.tendsto (isOpen_Iio.mem_nhds (sub_neg.mpr (by
          simpa [hγ₀, γ₀] using hcp₀.mulVec_lt i)))
      exact hmem.mono fun q hq ↦ sub_neg.mp hq
  obtain ⟨W, hW_sub, hW_open, hq₀W⟩ := mem_nhds_iff.mp hgood_ev
  refine ⟨W, hW_open, hq₀W, ?_⟩
  have hcdW : ContDiffOn ℝ k (fun q ↦ ((fun j ↦ γLoc q (Sum.inl j)),
      (fun i ↦ γLoc q (Sum.inr i)))) (U ∩ W) := by
    refine ContDiffOn.prodMk ?_ ?_
    · rw [contDiffOn_pi]
      intro j
      exact (proj (Sum.inl j)).contDiff.comp_contDiffOn
        (hcdW₀.mono fun q hq ↦ (hW_sub hq.2).2.1)
    · rw [contDiffOn_pi]
      intro i
      exact (proj (Sum.inr i)).contDiff.comp_contDiffOn
        (hcdW₀.mono fun q hq ↦ (hW_sub hq.2).2.1)
  refine hcdW.congr fun q hq ↦ ?_
  have hg := hW_sub hq.2
  have hG0q : G (q, γLoc q) = 0 := by
    rw [(hProd hg.2.2.1 hg.2.2.2.1).mpr rfl, hG0]
  have hcp_q : IsIneqCentralPathPoint (A q) (b q) c τ
      (fun j ↦ γLoc q (Sum.inl j)) (fun i ↦ γLoc q (Sum.inr i)) := by
    refine ⟨?_, hg.2.2.2.2.1, hg.2.2.2.2.2, fun i ↦ ?_⟩
    · ext j; exact congr_fun hG0q (Sum.inl j)
    · exact sub_eq_zero.mp (congr_fun hG0q (Sum.inr i))
  have heq := eq_centralPath_of_isIneqCentralPathPoint (hInj q hq.1) hτ hcp_q
  exact Prod.ext heq.1.symm heq.2.symm

end CentralPathSmoothness

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section CentralPathWitnesses

/-- Concrete strictly interior `Fin 2 × Fin 1` central-path witness with `A = !![1; -1]`,
`b = ![1, 2]`, `c = ![-1]`, `μ = 2`, `z = ![0]`, `lam = ![2, 1]`, matching exact duality gap
`c ⬝ᵥ z - (-b) ⬝ᵥ lam = 4`. -/
theorem exists_isIneqCentralPathPoint_fin2 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let b : Fin 2 → ℝ := ![1, 2]
    let c : Fin 1 → ℝ := ![-1]
    let z : Fin 1 → ℝ := ![0]
    let lam : Fin 2 → ℝ := ![2, 1]
    Function.Injective (A *ᵥ ·) ∧ IsIneqCentralPathPoint A b c 2 z lam ∧
      c ⬝ᵥ z - (-b) ⬝ᵥ lam = 4 ∧ IsUnit (centralPathKKTMatrix A lam (b - A *ᵥ z)) := by
  intro A b c z lam
  have hInj : Function.Injective (A *ᵥ ·) := fun x y h ↦ by
    ext j; fin_cases j
    have h0 := congr_fun h 0
    simpa [A, Matrix.mulVec, dotProduct] using h0
  have hcp : IsIneqCentralPathPoint A b c 2 z lam := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [lam],
      fun i ↦ by fin_cases i <;> norm_num [A, b, z, Matrix.mulVec, dotProduct],
      fun i ↦ by fin_cases i <;> norm_num [A, b, z, lam, Matrix.mulVec, dotProduct]⟩
    ext j; fin_cases j
    norm_num [A, c, lam, Matrix.mulVec, dotProduct]
  refine ⟨hInj, hcp, ?_, isUnit_centralPathKKTMatrix hInj hcp.lam_pos fun i ↦
    sub_pos.mpr (hcp.mulVec_lt i)⟩
  norm_num [b, c, z, lam, dotProduct]

/-- Sharpness witness: dropping dual strict feasibility (`c = ![-1]`, `A = 0`) leaves strict primal
feasibility intact (`z = ![0]`), yet no central-path point exists for any `μ`. -/
theorem exists_not_isIneqCentralPathPoint_of_no_dualFeas_fin2 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := 0
    let b : Fin 2 → ℝ := ![1, 1]
    let c : Fin 1 → ℝ := ![-1]
    (∃ z₀ : Fin 1 → ℝ, z₀ ∈ IneqPrimalStrictSet A b) ∧
      ∀ μ : ℝ, ¬ ∃ z lam, IsIneqCentralPathPoint A b c μ z lam := by
  intro A b c
  refine ⟨⟨0, fun i ↦ by fin_cases i <;> norm_num [A, b]⟩, fun μ ⟨z, lam, hst, _⟩ ↦ ?_⟩
  have h0 := congr_fun hst 0
  simp [A, c] at h0

end CentralPathWitnesses

end LinearProgramming
