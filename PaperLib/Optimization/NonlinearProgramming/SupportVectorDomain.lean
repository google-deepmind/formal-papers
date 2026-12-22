module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support Vector Domain Description and Support Vector Clustering

Coordinate-free, dimension-free theory of soft-margin and hard-margin Support Vector Domain
Description (SVDD; Tax and Duin 2004) and Support Vector Clustering (SVC; Ben-Hur, Horn,
Siegelmann, and Vapnik 2001) on arbitrary real inner product spaces:

1. **Core primal, dual, KKT, and support-set APIs**: soft-margin and hard-margin primal objectives,
   primal/dual feasibility, dual objective `svddDualObj`, dual center `svddDualCenter`, KKT
   conditions (`IsSVDDKKT`, `IsHardSVDDKKT`), support set `svddSupportSet`, boundary support set
   `svddBoundarySupportSet`, outlier set `svddOutlierSet`, and inlier set `svddInlierSet`.
2. **Duality, exact gap identity, KKT optimality, and dimension-free existence**:
   `svddDualObj_eq_weighted_dist_sq`, the exact primal-dual gap decomposition
   `svddPrimalObj_sub_svddDualObj_eq`, weak duality, zero-gap KKT equivalence, KKT primal/dual
   optimality, and dimension-free strong duality and KKT existence (`exists_isSVDDKKT_of_nonempty`,
   `exists_isHardSVDDKKT_of_nonempty`) proved by Weierstrass compactness of the dual simplex slice
   and polyhedral QP KKT theory (`Optimization.exists_isQPKKT_of_isQPPrimalOpt`) with no
   finite-dimensionality hypothesis on `H`.
3. **Geometric KKT consequences, outlier/support bounds, and kernel sphere equivalence**: interior,
   boundary support vector, and outlier characterizations; exact kernel radius formula; outlier
   fraction bounds (`n_out * C ≤ 1`, strict when boundary support vectors exist, and `≤ ε * N` /
   `(1 - ε) * N ≤ n_in` for `C = (ε * N)⁻¹`); support vector count lower bounds (`1 ≤ n_sv * C`
   and `Nat.ceil (ε * N) ≤ n_sv`); and constant-diagonal kernel membership equivalence.
4. **Concrete `Fin 3` / `EuclideanSpace ℝ (Fin 2)` witnesses**: non-vacuity of soft-margin KKT with
   simultaneous boundary support vectors and an outlier, boundary-empty sharpness with
   `n_out * C = 1`, and hard-margin KKT non-vacuity.

## Main declarations

- **Core definitions**: `Optimization.svddPrimalObj`, `Optimization.IsSVDDPrimalFeasible`,
  `Optimization.svddPrimalFeasibleSet`, `Optimization.IsSVDDDualFeasible`,
  `Optimization.svddDualFeasibleSet`, `Optimization.svddDualObj`, `Optimization.svddDualCenter`,
  `Optimization.IsSVDDKKT`, `Optimization.svddSupportSet`, `Optimization.svddBoundarySupportSet`,
  `Optimization.svddOutlierSet`, `Optimization.svddInlierSet`,
  `Optimization.IsHardSVDDPrimalFeasible`, `Optimization.hardSVDDPrimalFeasibleSet`,
  `Optimization.IsHardSVDDDualFeasible`, `Optimization.hardSVDDDualFeasibleSet`,
  `Optimization.IsHardSVDDKKT`.
- **Duality and dimension-free KKT existence**: `Optimization.svddDualObj_eq_weighted_dist_sq_sub`,
  `Optimization.svddDualObj_eq_weighted_dist_sq`, `Optimization.svddPrimalObj_sub_svddDualObj_eq`,
  `Optimization.svddDualObj_le_svddPrimalObj`,
  `Optimization.svddPrimalObj_eq_svddDualObj_iff_isSVDDKKT`,
  `Optimization.IsSVDDKKT.isMinOn_svddPrimalObj`, `Optimization.IsSVDDKKT.isMaxOn_svddDualObj`,
  `Optimization.isCompact_svddDualFeasibleSet`, `Optimization.svddDualFeasibleSet_nonempty`,
  `Optimization.exists_isSVDDKKT_of_nonempty`, `Optimization.exists_nonneg_isSVDDKKT_of_nonempty`,
  `Optimization.exists_isHardSVDDKKT_of_nonempty`.
- **Geometric KKT consequences and bounds**: `Optimization.IsSVDDKKT.eq_zero_of_sq_norm_lt`,
  `Optimization.IsSVDDKKT.boundary_eq_of_mem_svddBoundarySupportSet`,
  `Optimization.IsSVDDKKT.radius_sq_eq_of_mem_svddBoundarySupportSet`,
  `Optimization.IsSVDDKKT.pos_and_eq_of_mem_svddOutlierSet`,
  `Optimization.IsSVDDKKT.card_svddOutlierSet_mul_le_one`,
  `Optimization.IsSVDDKKT.card_svddOutlierSet_mul_lt_one_of_boundary_nonempty`,
  `Optimization.IsSVDDKKT.card_svddOutlierSet_le_mul`,
  `Optimization.IsSVDDKKT.one_sub_mul_le_card_svddInlierSet`,
  `Optimization.IsSVDDDualFeasible.one_le_card_svddSupportSet_mul`,
  `Optimization.IsSVDDDualFeasible.ceil_le_card_svddSupportSet`,
  `Optimization.IsSVDDDualFeasible.ceil_two_mul_le_two_mul_card_svddSupportSet`,
  `Optimization.IsSVDDKKT.sq_norm_sub_le_iff_kernel_of_const_diag`.
- **Concrete witnesses**: `Optimization.exists_svdd_kkt_outlier_boundary_witness_fin3`,
  `Optimization.exists_svdd_kkt_boundary_empty_sharpness_witness_fin3`,
  `Optimization.exists_hard_svdd_kkt_witness_fin3`.

## References

* Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q. S. Quek, *Learning-Based Robust Resource
  allocation for D2D Underlaying Cellular Network*, arXiv:2105.08324 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Matrix Set
open scoped BigOperators InnerProductSpace Topology

namespace Optimization

/-! ### 1. Core Definitions, APIs, and Support Sets -/

section CoreDefs

variable {X H ι : Type*}

/-- Soft-margin SVDD primal objective $R^2 + C \sum_{i \in \iota} \xi_i$. -/
def svddPrimalObj [Fintype ι] (C R2 : ℝ) (ξ : ι → ℝ) : ℝ := R2 + C * ∑ i, ξ i

theorem svddPrimalObj_def [Fintype ι] (C R2 : ℝ) (ξ : ι → ℝ) :
    svddPrimalObj C R2 ξ = R2 + C * ∑ i, ξ i := by rfl

@[simp, grind =]
theorem svddPrimalObj_apply [Fintype ι] (C R2 : ℝ) (ξ : ι → ℝ) :
    svddPrimalObj C R2 ξ = R2 + C * ∑ i, ξ i := by rfl

theorem svddPrimalObj_zero [Fintype ι] (C R2 : ℝ) : svddPrimalObj C R2 (0 : ι → ℝ) = R2 := by
  simp

/-- Primal feasibility predicate for soft-margin SVDD:
$\|\varphi(z_i) - a\|^2 \le R^2 + \xi_i$ and $\xi_i \ge 0$ for every $i \in \iota$. -/
def IsSVDDPrimalFeasible [NormedAddCommGroup H] (φ : X → H) (z : ι → X)
    (R2 : ℝ) (a : H) (ξ : ι → ℝ) : Prop :=
  (∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2 + ξ i) ∧ (∀ i, 0 ≤ ξ i)

theorem isSVDDPrimalFeasible_def [NormedAddCommGroup H] (φ : X → H) (z : ι → X)
    (R2 : ℝ) (a : H) (ξ : ι → ℝ) :
    IsSVDDPrimalFeasible φ z R2 a ξ =
      ((∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2 + ξ i) ∧ (∀ i, 0 ≤ ξ i)) := by rfl

@[simp, grind =]
theorem isSVDDPrimalFeasible_iff [NormedAddCommGroup H] {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {ξ : ι → ℝ} :
    IsSVDDPrimalFeasible φ z R2 a ξ ↔
      (∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2 + ξ i) ∧ (∀ i, 0 ≤ ξ i) := by rfl

theorem IsSVDDPrimalFeasible.sq_norm_le [NormedAddCommGroup H] {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {ξ : ι → ℝ} (h : IsSVDDPrimalFeasible φ z R2 a ξ) (i : ι) :
    ‖φ (z i) - a‖ ^ 2 ≤ R2 + ξ i := h.1 i

theorem IsSVDDPrimalFeasible.slack_nonneg [NormedAddCommGroup H] {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {ξ : ι → ℝ} (h : IsSVDDPrimalFeasible φ z R2 a ξ) (i : ι) :
    0 ≤ ξ i := h.2 i

/-- The primal feasible set of soft-margin SVDD in `ℝ × H × (ι → ℝ)`. -/
def svddPrimalFeasibleSet [NormedAddCommGroup H] (φ : X → H) (z : ι → X) :
    Set (ℝ × H × (ι → ℝ)) :=
  {p | IsSVDDPrimalFeasible φ z p.1 p.2.1 p.2.2}

theorem svddPrimalFeasibleSet_def [NormedAddCommGroup H] (φ : X → H) (z : ι → X) :
    svddPrimalFeasibleSet φ z = {p | IsSVDDPrimalFeasible φ z p.1 p.2.1 p.2.2} := by rfl

@[simp, grind =]
theorem mem_svddPrimalFeasibleSet_iff [NormedAddCommGroup H] {φ : X → H} {z : ι → X}
    {p : ℝ × H × (ι → ℝ)} :
    p ∈ svddPrimalFeasibleSet φ z ↔ IsSVDDPrimalFeasible φ z p.1 p.2.1 p.2.2 := by rfl

/-- Dual feasibility predicate for soft-margin SVDD:
$0 \le \lambda_i \le C$ for every $i \in \iota$ and $\sum_{i \in \iota} \lambda_i = 1$. -/
def IsSVDDDualFeasible [Fintype ι] (C : ℝ) (lam : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1

theorem isSVDDDualFeasible_def [Fintype ι] (C : ℝ) (lam : ι → ℝ) :
    IsSVDDDualFeasible C lam = ((∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1) := by rfl

@[simp, grind =]
theorem isSVDDDualFeasible_iff [Fintype ι] {C : ℝ} {lam : ι → ℝ} :
    IsSVDDDualFeasible C lam ↔ (∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1 := by rfl

theorem IsSVDDDualFeasible.nonneg [Fintype ι] {C : ℝ} {lam : ι → ℝ}
    (h : IsSVDDDualFeasible C lam) (i : ι) : 0 ≤ lam i := (h.1 i).1

theorem IsSVDDDualFeasible.le [Fintype ι] {C : ℝ} {lam : ι → ℝ}
    (h : IsSVDDDualFeasible C lam) (i : ι) : lam i ≤ C := (h.1 i).2

theorem IsSVDDDualFeasible.sum_eq_one [Fintype ι] {C : ℝ} {lam : ι → ℝ}
    (h : IsSVDDDualFeasible C lam) : ∑ i, lam i = 1 := h.2

theorem IsSVDDDualFeasible.nonempty [Fintype ι] {C : ℝ} {lam : ι → ℝ}
    (h : IsSVDDDualFeasible C lam) : Nonempty ι := by
  by_contra hempty
  have : IsEmpty ι := not_nonempty_iff.mp hempty
  have hs := h.sum_eq_one
  simp at hs

theorem IsSVDDDualFeasible.pos [Fintype ι] {C : ℝ} {lam : ι → ℝ}
    (h : IsSVDDDualFeasible C lam) : 0 < C := by
  by_contra hC
  push Not at hC
  have hzero : ∀ i, lam i = 0 := fun i ↦ le_antisymm ((h.le i).trans hC) (h.nonneg i)
  have hs := h.sum_eq_one
  simp [hzero] at hs

/-- The dual feasible box-simplex slice $\{\lambda \in \mathbb{R}^\iota : 0 \le \lambda \le C,\;
\sum_i \lambda_i = 1\}$. -/
def svddDualFeasibleSet [Fintype ι] (C : ℝ) : Set (ι → ℝ) := {lam | IsSVDDDualFeasible C lam}

theorem svddDualFeasibleSet_def [Fintype ι] (C : ℝ) :
    svddDualFeasibleSet (ι := ι) C = {lam | IsSVDDDualFeasible C lam} := by rfl

@[simp, grind =]
theorem mem_svddDualFeasibleSet_iff [Fintype ι] {C : ℝ} {lam : ι → ℝ} :
    lam ∈ svddDualFeasibleSet C ↔ IsSVDDDualFeasible C lam := by rfl

/-- SVDD dual quadratic objective $\sum_i \lambda_i K_{ii} - \sum_{i,j} \lambda_i \lambda_j
K_{ij}$. -/
def svddDualObj [Fintype ι] (K : Matrix ι ι ℝ) (lam : ι → ℝ) : ℝ :=
  ∑ i, lam i * K i i - ∑ i, ∑ j, lam i * lam j * K i j

theorem svddDualObj_def [Fintype ι] (K : Matrix ι ι ℝ) (lam : ι → ℝ) :
    svddDualObj K lam = ∑ i, lam i * K i i - ∑ i, ∑ j, lam i * lam j * K i j := by rfl

@[simp, grind =]
theorem svddDualObj_apply [Fintype ι] (K : Matrix ι ι ℝ) (lam : ι → ℝ) :
    svddDualObj K lam = ∑ i, lam i * K i i - ∑ i, ∑ j, lam i * lam j * K i j := by rfl

theorem svddDualObj_zero [Fintype ι] (K : Matrix ι ι ℝ) : svddDualObj K 0 = 0 := by simp

/-- Dual sphere center reconstruction $\sum_{i \in \iota} \lambda_i \varphi(z_i)$. -/
def svddDualCenter [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (φ : X → H) (z : ι → X) (lam : ι → ℝ) : H :=
  ∑ i, lam i • φ (z i)

theorem svddDualCenter_def [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (φ : X → H) (z : ι → X) (lam : ι → ℝ) :
    svddDualCenter φ z lam = ∑ i, lam i • φ (z i) := by rfl

@[simp, grind =]
theorem svddDualCenter_apply [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (φ : X → H) (z : ι → X) (lam : ι → ℝ) :
    svddDualCenter φ z lam = ∑ i, lam i • φ (z i) := by rfl

/-- First-order Karush–Kuhn–Tucker conditions for soft-margin SVDD. -/
def IsSVDDKKT [Fintype ι] [NormedAddCommGroup H] [Module ℝ H] (φ : X → H) (z : ι → X)
    (C R2 : ℝ) (a : H) (ξ lam : ι → ℝ) : Prop :=
  IsSVDDPrimalFeasible φ z R2 a ξ ∧
    IsSVDDDualFeasible C lam ∧
    a = svddDualCenter φ z lam ∧
    (∀ i, (C - lam i) * ξ i = 0) ∧
    (∀ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0)

theorem isSVDDKKT_def [Fintype ι] [NormedAddCommGroup H] [Module ℝ H] (φ : X → H) (z : ι → X)
    (C R2 : ℝ) (a : H) (ξ lam : ι → ℝ) :
    IsSVDDKKT φ z C R2 a ξ lam =
      (IsSVDDPrimalFeasible φ z R2 a ξ ∧
        IsSVDDDualFeasible C lam ∧
        a = svddDualCenter φ z lam ∧
        (∀ i, (C - lam i) * ξ i = 0) ∧
        (∀ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0)) := by rfl

@[simp, grind =]
theorem isSVDDKKT_iff [Fintype ι] [NormedAddCommGroup H] [Module ℝ H] {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} :
    IsSVDDKKT φ z C R2 a ξ lam ↔
      IsSVDDPrimalFeasible φ z R2 a ξ ∧
        IsSVDDDualFeasible C lam ∧
        a = svddDualCenter φ z lam ∧
        (∀ i, (C - lam i) * ξ i = 0) ∧
        (∀ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0) := by rfl

section KKTProjections

variable [Fintype ι] [NormedAddCommGroup H] [Module ℝ H]
  {φ : X → H} {z : ι → X} {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ}

theorem IsSVDDKKT.primalFeasible (h : IsSVDDKKT φ z C R2 a ξ lam) :
    IsSVDDPrimalFeasible φ z R2 a ξ := h.1

theorem IsSVDDKKT.dualFeasible (h : IsSVDDKKT φ z C R2 a ξ lam) :
    IsSVDDDualFeasible C lam := h.2.1

theorem IsSVDDKKT.center_eq (h : IsSVDDKKT φ z C R2 a ξ lam) :
    a = svddDualCenter φ z lam := h.2.2.1

theorem IsSVDDKKT.comp_slack_upper (h : IsSVDDKKT φ z C R2 a ξ lam) (i : ι) :
    (C - lam i) * ξ i = 0 := h.2.2.2.1 i

theorem IsSVDDKKT.comp_slack_sphere (h : IsSVDDKKT φ z C R2 a ξ lam) (i : ι) :
    lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0 := h.2.2.2.2 i

end KKTProjections

/-- Support vector index set $\{i \in \iota : \lambda_i > 0\}$. -/
noncomputable def svddSupportSet [Fintype ι] (lam : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < lam i

theorem svddSupportSet_def [Fintype ι] (lam : ι → ℝ) :
    svddSupportSet lam = Finset.univ.filter fun i ↦ 0 < lam i := by rfl

@[simp, grind =]
theorem mem_svddSupportSet_iff [Fintype ι] {lam : ι → ℝ} {i : ι} :
    i ∈ svddSupportSet lam ↔ 0 < lam i := by
  simp [svddSupportSet_def]

/-- Boundary support vector index set $\{i \in \iota : 0 < \lambda_i < C\}$. -/
noncomputable def svddBoundarySupportSet [Fintype ι] (C : ℝ) (lam : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < lam i ∧ lam i < C

theorem svddBoundarySupportSet_def [Fintype ι] (C : ℝ) (lam : ι → ℝ) :
    svddBoundarySupportSet C lam = Finset.univ.filter fun i ↦ 0 < lam i ∧ lam i < C := by rfl

@[simp, grind =]
theorem mem_svddBoundarySupportSet_iff [Fintype ι] {C : ℝ} {lam : ι → ℝ} {i : ι} :
    i ∈ svddBoundarySupportSet C lam ↔ 0 < lam i ∧ lam i < C := by
  simp [svddBoundarySupportSet_def]

/-- Outlier index set $\{i \in \iota : \|\varphi(z_i) - a\|^2 > R^2\}$. -/
noncomputable def svddOutlierSet [Fintype ι] [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) : Finset ι :=
  Finset.univ.filter fun i ↦ R2 < ‖φ (z i) - a‖ ^ 2

theorem svddOutlierSet_def [Fintype ι] [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) :
    svddOutlierSet φ z R2 a = Finset.univ.filter fun i ↦ R2 < ‖φ (z i) - a‖ ^ 2 := by rfl

@[simp, grind =]
theorem mem_svddOutlierSet_iff [Fintype ι] [NormedAddCommGroup H]
    {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H} {i : ι} :
    i ∈ svddOutlierSet φ z R2 a ↔ R2 < ‖φ (z i) - a‖ ^ 2 := by
  simp [svddOutlierSet_def]

/-- Inlier index set $\{i \in \iota : \|\varphi(z_i) - a\|^2 \le R^2\}$. -/
noncomputable def svddInlierSet [Fintype ι] [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) : Finset ι :=
  Finset.univ.filter fun i ↦ ‖φ (z i) - a‖ ^ 2 ≤ R2

theorem svddInlierSet_def [Fintype ι] [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) :
    svddInlierSet φ z R2 a = Finset.univ.filter fun i ↦ ‖φ (z i) - a‖ ^ 2 ≤ R2 := by rfl

@[simp, grind =]
theorem mem_svddInlierSet_iff [Fintype ι] [NormedAddCommGroup H]
    {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H} {i : ι} :
    i ∈ svddInlierSet φ z R2 a ↔ ‖φ (z i) - a‖ ^ 2 ≤ R2 := by
  simp [svddInlierSet_def]

theorem card_svddInlierSet_add_card_svddOutlierSet [Fintype ι] [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) :
    (svddInlierSet φ z R2 a).card + (svddOutlierSet φ z R2 a).card = Fintype.card ι := by
  have hpart :
      (Finset.univ.filter fun i ↦ ‖φ (z i) - a‖ ^ 2 ≤ R2).card +
        (Finset.univ.filter fun i ↦ ¬ ‖φ (z i) - a‖ ^ 2 ≤ R2).card =
      (Finset.univ : Finset ι).card :=
    Finset.card_filter_add_card_filter_not _
  have hnot :
      (Finset.univ.filter fun i ↦ ¬ ‖φ (z i) - a‖ ^ 2 ≤ R2) = svddOutlierSet φ z R2 a := by
    ext i
    simp [not_le]
  rw [hnot, Finset.card_univ] at hpart
  rw [svddInlierSet_def]
  exact hpart

/-- Hard-margin SVDD primal feasibility predicate:
$\|\varphi(z_i) - a\|^2 \le R^2$ for every $i \in \iota$. -/
def IsHardSVDDPrimalFeasible [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) : Prop :=
  ∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2

theorem isHardSVDDPrimalFeasible_def [NormedAddCommGroup H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) :
    IsHardSVDDPrimalFeasible φ z R2 a = (∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2) := by rfl

@[simp, grind =]
theorem isHardSVDDPrimalFeasible_iff [NormedAddCommGroup H]
    {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H} :
    IsHardSVDDPrimalFeasible φ z R2 a ↔ ∀ i, ‖φ (z i) - a‖ ^ 2 ≤ R2 := by rfl

theorem IsHardSVDDPrimalFeasible.sq_norm_le [NormedAddCommGroup H]
    {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H}
    (h : IsHardSVDDPrimalFeasible φ z R2 a) (i : ι) :
    ‖φ (z i) - a‖ ^ 2 ≤ R2 := h i

/-- Primal feasible set of hard-margin SVDD in `ℝ × H`. -/
def hardSVDDPrimalFeasibleSet [NormedAddCommGroup H] (φ : X → H) (z : ι → X) : Set (ℝ × H) :=
  {p | IsHardSVDDPrimalFeasible φ z p.1 p.2}

theorem hardSVDDPrimalFeasibleSet_def [NormedAddCommGroup H] (φ : X → H) (z : ι → X) :
    hardSVDDPrimalFeasibleSet φ z = {p | IsHardSVDDPrimalFeasible φ z p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_hardSVDDPrimalFeasibleSet_iff [NormedAddCommGroup H] {φ : X → H} {z : ι → X}
    {p : ℝ × H} :
    p ∈ hardSVDDPrimalFeasibleSet φ z ↔ IsHardSVDDPrimalFeasible φ z p.1 p.2 := by rfl

/-- Hard-margin SVDD dual feasibility predicate:
$\lambda_i \ge 0$ for every $i \in \iota$ and $\sum_{i \in \iota} \lambda_i = 1$. -/
def IsHardSVDDDualFeasible [Fintype ι] (lam : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1

theorem isHardSVDDDualFeasible_def [Fintype ι] (lam : ι → ℝ) :
    IsHardSVDDDualFeasible lam = ((∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1) := by rfl

@[simp, grind =]
theorem isHardSVDDDualFeasible_iff [Fintype ι] {lam : ι → ℝ} :
    IsHardSVDDDualFeasible lam ↔ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 := by rfl

theorem IsHardSVDDDualFeasible.nonneg [Fintype ι] {lam : ι → ℝ}
    (h : IsHardSVDDDualFeasible lam) (i : ι) : 0 ≤ lam i := h.1 i

theorem IsHardSVDDDualFeasible.sum_eq_one [Fintype ι] {lam : ι → ℝ}
    (h : IsHardSVDDDualFeasible lam) : ∑ i, lam i = 1 := h.2

theorem IsHardSVDDDualFeasible.le_one [Fintype ι] {lam : ι → ℝ}
    (h : IsHardSVDDDualFeasible lam) (i : ι) : lam i ≤ 1 := by
  calc lam i ≤ ∑ j, lam j :=
        Finset.single_le_sum (fun j _ ↦ h.nonneg j) (Finset.mem_univ i)
    _ = 1 := h.sum_eq_one

theorem IsHardSVDDDualFeasible.nonempty [Fintype ι] {lam : ι → ℝ}
    (h : IsHardSVDDDualFeasible lam) : Nonempty ι := by
  by_contra hempty
  have : IsEmpty ι := not_nonempty_iff.mp hempty
  have hs := h.sum_eq_one
  simp at hs

/-- Hard-margin SVDD dual simplex $\{\lambda \in \mathbb{R}^\iota : \lambda \ge 0,\;
\sum_i \lambda_i = 1\}$. -/
def hardSVDDDualFeasibleSet [Fintype ι] : Set (ι → ℝ) :=
  {lam | IsHardSVDDDualFeasible lam}

theorem hardSVDDDualFeasibleSet_def [Fintype ι] :
    (hardSVDDDualFeasibleSet : Set (ι → ℝ)) = {lam | IsHardSVDDDualFeasible lam} := by rfl

@[simp, grind =]
theorem mem_hardSVDDDualFeasibleSet_iff [Fintype ι] {lam : ι → ℝ} :
    lam ∈ hardSVDDDualFeasibleSet ↔ IsHardSVDDDualFeasible lam := by rfl

/-- First-order KKT conditions for hard-margin SVDD. -/
def IsHardSVDDKKT [Fintype ι] [NormedAddCommGroup H] [Module ℝ H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) (lam : ι → ℝ) : Prop :=
  IsHardSVDDPrimalFeasible φ z R2 a ∧
    IsHardSVDDDualFeasible lam ∧
    a = svddDualCenter φ z lam ∧
    ∀ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) = 0

theorem isHardSVDDKKT_def [Fintype ι] [NormedAddCommGroup H] [Module ℝ H]
    (φ : X → H) (z : ι → X) (R2 : ℝ) (a : H) (lam : ι → ℝ) :
    IsHardSVDDKKT φ z R2 a lam =
      (IsHardSVDDPrimalFeasible φ z R2 a ∧
        IsHardSVDDDualFeasible lam ∧
        a = svddDualCenter φ z lam ∧
        ∀ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) = 0) := by rfl

@[simp, grind =]
theorem isHardSVDDKKT_iff [Fintype ι] [NormedAddCommGroup H] [Module ℝ H]
    {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H} {lam : ι → ℝ} :
    IsHardSVDDKKT φ z R2 a lam ↔
      IsHardSVDDPrimalFeasible φ z R2 a ∧
        IsHardSVDDDualFeasible lam ∧
        a = svddDualCenter φ z lam ∧
        ∀ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) = 0 := by rfl

section HardKKTProjections

variable [Fintype ι] [NormedAddCommGroup H] [Module ℝ H]
  {φ : X → H} {z : ι → X} {R2 : ℝ} {a : H} {lam : ι → ℝ}

theorem IsHardSVDDKKT.primalFeasible (h : IsHardSVDDKKT φ z R2 a lam) :
    IsHardSVDDPrimalFeasible φ z R2 a := h.1

theorem IsHardSVDDKKT.dualFeasible (h : IsHardSVDDKKT φ z R2 a lam) :
    IsHardSVDDDualFeasible lam := h.2.1

theorem IsHardSVDDKKT.center_eq (h : IsHardSVDDKKT φ z R2 a lam) :
    a = svddDualCenter φ z lam := h.2.2.1

theorem IsHardSVDDKKT.comp_slack (h : IsHardSVDDKKT φ z R2 a lam) (i : ι) :
    lam i * (R2 - ‖φ (z i) - a‖ ^ 2) = 0 := h.2.2.2 i

theorem IsHardSVDDKKT.isSVDDKKT_of_one_le (h : IsHardSVDDKKT φ z R2 a lam)
    {C : ℝ} (hC : 1 ≤ C) :
    IsSVDDKKT φ z C R2 a 0 lam := by
  refine ⟨⟨fun i ↦ by simpa using h.primalFeasible.sq_norm_le i, fun _ ↦ le_rfl⟩,
    ⟨fun i ↦ ⟨h.dualFeasible.nonneg i, (h.dualFeasible.le_one i).trans hC⟩,
      h.dualFeasible.sum_eq_one⟩,
    h.center_eq, fun _ ↦ by simp, fun i ↦ by simpa using h.comp_slack i⟩

end HardKKTProjections

end CoreDefs

/-! ### 2. Exact Gap Identity, Duality, Optimality, and Dimension-Free Existence -/

section DualityAndExistence

variable {X H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_svddDualCenter_left (φ : X → H) (z : ι → X) (lam : ι → ℝ) (y : H) :
    ⟪svddDualCenter φ z lam, y⟫_ℝ = ∑ i, lam i * ⟪φ (z i), y⟫_ℝ := by
  rw [svddDualCenter_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]

private lemma norm_sq_svddDualCenter (φ : X → H) (z : ι → X) (lam : ι → ℝ) :
    ‖svddDualCenter φ z lam‖ ^ 2 = ∑ i, ∑ j, lam i * lam j * ⟪φ (z i), φ (z j)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_svddDualCenter_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [svddDualCenter_apply, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]; ring

private lemma norm_sq_sub_dualCenter_expand (φ : X → H) (z : ι → X) (lam : ι → ℝ) (w : H) :
    ‖w - svddDualCenter φ z lam‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * ∑ i, lam i * ⟪w, φ (z i)⟫_ℝ +
        ∑ i, ∑ j, lam i * lam j * ⟪φ (z i), φ (z j)⟫_ℝ := by
  rw [norm_sub_sq_real, norm_sq_svddDualCenter, real_inner_comm (svddDualCenter φ z lam) w,
    inner_svddDualCenter_left]
  have hsum : ∑ i, lam i * ⟪φ (z i), w⟫_ℝ = ∑ i, lam i * ⟪w, φ (z i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm w (φ (z i))]
  rw [hsum]

/-- Exact expansion of the SVDD dual objective in terms of squared distances to any center `a`,
modulo `‖a - svddDualCenter φ z lam‖ ^ 2`, whenever `∑ i, lam i = 1`. -/
theorem svddDualObj_eq_weighted_dist_sq_sub {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) (a : H) :
    svddDualObj K lam =
      (∑ i, lam i * ‖φ (z i) - a‖ ^ 2) - ‖a - svddDualCenter φ z lam‖ ^ 2 := by
  have h1 : ∀ i, lam i * ‖φ (z i) - a‖ ^ 2 =
      lam i * K i i - 2 * (lam i * ⟪φ (z i), a⟫_ℝ) + lam i * ‖a‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hK i i]
    ring
  have hdist :
      ∑ i, lam i * ‖φ (z i) - a‖ ^ 2 =
        (∑ i, lam i * K i i) - 2 * ∑ i, lam i * ⟪φ (z i), a⟫_ℝ + ‖a‖ ^ 2 := by
    calc ∑ i, lam i * ‖φ (z i) - a‖ ^ 2
        = ∑ i, (lam i * K i i - 2 * (lam i * ⟪φ (z i), a⟫_ℝ) + lam i * ‖a‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (∑ i, lam i * K i i) - 2 * ∑ i, lam i * ⟪φ (z i), a⟫_ℝ +
            (∑ i, lam i) * ‖a‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i, lam i * K i i) - 2 * ∑ i, lam i * ⟪φ (z i), a⟫_ℝ + ‖a‖ ^ 2 := by
          rw [hsum, one_mul]
  have hcen :
      ‖a - svddDualCenter φ z lam‖ ^ 2 =
        ‖a‖ ^ 2 - 2 * ∑ i, lam i * ⟪φ (z i), a⟫_ℝ + ∑ i, ∑ j, lam i * lam j * K i j := by
    rw [norm_sub_sq_real, norm_sq_svddDualCenter, real_inner_comm (svddDualCenter φ z lam) a,
      inner_svddDualCenter_left]
    have hsumK : ∑ i, ∑ j, lam i * lam j * ⟪φ (z i), φ (z j)⟫_ℝ =
        ∑ i, ∑ j, lam i * lam j * K i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hK i j]
    rw [hsumK]
  rw [svddDualObj_apply, hdist, hcen]
  ring

/-- Weighted squared-distance representation of the SVDD dual objective around its dual center
`svddDualCenter φ z lam` whenever `∑ i, lam i = 1`. -/
theorem svddDualObj_eq_weighted_dist_sq {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    svddDualObj K lam = ∑ i, lam i * ‖φ (z i) - svddDualCenter φ z lam‖ ^ 2 := by
  simpa using svddDualObj_eq_weighted_dist_sq_sub hK hsum (svddDualCenter φ z lam)

/-- Exact soft-margin SVDD primal-dual gap decomposition as a sum of center mismatch and
complementary slackness residuals. -/
theorem svddPrimalObj_sub_svddDualObj_eq {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    (C R2 : ℝ) (a : H) (ξ : ι → ℝ) {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    svddPrimalObj C R2 ξ - svddDualObj K lam =
      ‖a - svddDualCenter φ z lam‖ ^ 2 +
        ∑ i, (C - lam i) * ξ i +
        ∑ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) := by
  rw [svddPrimalObj_apply, svddDualObj_eq_weighted_dist_sq_sub hK hsum a]
  have hR2 : R2 = ∑ i, lam i * R2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hC : C * ∑ i, ξ i = ∑ i, C * ξ i := Finset.mul_sum _ _ _
  have hs1 : ∑ i, (C - lam i) * ξ i = ∑ i, C * ξ i - ∑ i, lam i * ξ i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hs2 : ∑ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) =
      (∑ i, lam i * R2) + ∑ i, lam i * ξ i - ∑ i, lam i * ‖φ (z i) - a‖ ^ 2 := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs1, hs2, ← hR2, hC]
  ring

/-- Soft-margin SVDD weak duality: every dual feasible objective value is bounded above by every
primal feasible objective value. -/
theorem svddDualObj_le_svddPrimalObj {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ}
    (hp : IsSVDDPrimalFeasible φ z R2 a ξ) (hd : IsSVDDDualFeasible C lam) :
    svddDualObj K lam ≤ svddPrimalObj C R2 ξ := by
  rw [← sub_nonneg, svddPrimalObj_sub_svddDualObj_eq hK C R2 a ξ hd.sum_eq_one]
  refine add_nonneg (add_nonneg (sq_nonneg _) ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hd.le i)) (hp.slack_nonneg i)
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd.nonneg i) (sub_nonneg.mpr (hp.sq_norm_le i))

/-- Zero duality gap holds for a primal-feasible and dual-feasible pair if and only if the pair
satisfies the soft-margin SVDD KKT conditions. -/
theorem svddPrimalObj_eq_svddDualObj_iff_isSVDDKKT {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ}
    (hp : IsSVDDPrimalFeasible φ z R2 a ξ) (hd : IsSVDDDualFeasible C lam) :
    svddPrimalObj C R2 ξ = svddDualObj K lam ↔ IsSVDDKKT φ z C R2 a ξ lam := by
  rw [← sub_eq_zero, svddPrimalObj_sub_svddDualObj_eq hK C R2 a ξ hd.sum_eq_one]
  have h1_nn : 0 ≤ ‖a - svddDualCenter φ z lam‖ ^ 2 := sq_nonneg _
  have h2_term : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (C - lam i) * ξ i := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hd.le i)) (hp.slack_nonneg i)
  have h2_nn : 0 ≤ ∑ i, (C - lam i) * ξ i := Finset.sum_nonneg h2_term
  have h3_term : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) :=
    fun i _ ↦ mul_nonneg (hd.nonneg i) (sub_nonneg.mpr (hp.sq_norm_le i))
  have h3_nn : 0 ≤ ∑ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) := Finset.sum_nonneg h3_term
  constructor
  · intro hzero
    have h12 : ‖a - svddDualCenter φ z lam‖ ^ 2 + ∑ i, (C - lam i) * ξ i = 0 ∧
        ∑ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg h1_nn h2_nn) h3_nn).mp hzero
    have h1_2 : ‖a - svddDualCenter φ z lam‖ ^ 2 = 0 ∧ ∑ i, (C - lam i) * ξ i = 0 :=
      (add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp h12.1
    refine ⟨hp, hd, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1_2.1)), ?_, ?_⟩
    · intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg h2_term).mp h1_2.2 i (Finset.mem_univ i)
    · intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg h3_term).mp h12.2 i (Finset.mem_univ i)
  · intro hkkt
    have ha : ‖a - svddDualCenter φ z lam‖ ^ 2 = 0 := by
      rw [hkkt.center_eq, sub_self, norm_zero]
      norm_num
    have hs1 : ∑ i, (C - lam i) * ξ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_slack_upper i
    have hs2 : ∑ i, lam i * (R2 + ξ i - ‖φ (z i) - a‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_slack_sphere i
    rw [ha, hs1, hs2, add_zero, add_zero]

/-- Strong duality identity at any soft-margin SVDD KKT tuple. -/
theorem IsSVDDKKT.svddPrimalObj_eq_svddDualObj {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ) :
    svddPrimalObj C R2 ξ = svddDualObj K lam :=
  (svddPrimalObj_eq_svddDualObj_iff_isSVDDKKT hK hkkt.primalFeasible hkkt.dualFeasible).mpr hkkt

/-- Global primal optimality inequality from soft-margin SVDD KKT conditions. -/
theorem IsSVDDKKT.svddPrimalObj_le {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {R2' : ℝ} {a' : H} {ξ' : ι → ℝ} (hp' : IsSVDDPrimalFeasible φ z R2' a' ξ') :
    svddPrimalObj C R2 ξ ≤ svddPrimalObj C R2' ξ' := by
  let K : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪φ (z i), φ (z j)⟫_ℝ
  have hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ := fun _ _ ↦ rfl
  rw [hkkt.svddPrimalObj_eq_svddDualObj hK]
  exact svddDualObj_le_svddPrimalObj hK hp' hkkt.dualFeasible

/-- Soft-margin SVDD KKT sufficiency for global primal minimization over `svddPrimalFeasibleSet`. -/
theorem IsSVDDKKT.isMinOn_svddPrimalObj {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) :
    IsMinOn (fun p : ℝ × H × (ι → ℝ) ↦ svddPrimalObj C p.1 p.2.2)
      (svddPrimalFeasibleSet φ z) (R2, a, ξ) :=
  fun _ hp ↦ hkkt.svddPrimalObj_le hp

/-- Soft-margin SVDD KKT sufficiency for global dual maximization over `svddDualFeasibleSet`. -/
theorem IsSVDDKKT.isMaxOn_svddDualObj {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ) :
    IsMaxOn (svddDualObj K) (svddDualFeasibleSet C) lam := by
  intro lam' hlam'
  change svddDualObj K lam' ≤ svddDualObj K lam
  rw [← hkkt.svddPrimalObj_eq_svddDualObj hK]
  exact svddDualObj_le_svddPrimalObj hK hkkt.primalFeasible hlam'

/-- Exact hard-margin SVDD primal-dual gap identity. -/
theorem hardSVDD_primalObj_sub_svddDualObj_eq {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    (R2 : ℝ) (a : H) {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    R2 - svddDualObj K lam =
      ‖a - svddDualCenter φ z lam‖ ^ 2 + ∑ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) := by
  simpa [svddPrimalObj_zero] using svddPrimalObj_sub_svddDualObj_eq hK 1 R2 a 0 hsum

/-- Hard-margin SVDD weak duality. -/
theorem svddDualObj_le_of_isHardSVDD {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {R2 : ℝ} {a : H} {lam : ι → ℝ}
    (hp : IsHardSVDDPrimalFeasible φ z R2 a) (hd : IsHardSVDDDualFeasible lam) :
    svddDualObj K lam ≤ R2 := by
  rw [← sub_nonneg, hardSVDD_primalObj_sub_svddDualObj_eq hK R2 a hd.sum_eq_one]
  exact add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.nonneg i) (sub_nonneg.mpr (hp.sq_norm_le i)))

/-- Zero duality gap holds for a hard-margin primal-feasible and dual-feasible pair if and only if
the pair satisfies `IsHardSVDDKKT`. -/
theorem hardSVDD_primalObj_eq_svddDualObj_iff_isHardSVDDKKT {φ : X → H} {z : ι → X}
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {R2 : ℝ} {a : H} {lam : ι → ℝ}
    (hp : IsHardSVDDPrimalFeasible φ z R2 a) (hd : IsHardSVDDDualFeasible lam) :
    R2 = svddDualObj K lam ↔ IsHardSVDDKKT φ z R2 a lam := by
  rw [← sub_eq_zero, hardSVDD_primalObj_sub_svddDualObj_eq hK R2 a hd.sum_eq_one]
  have h1_nn : 0 ≤ ‖a - svddDualCenter φ z lam‖ ^ 2 := sq_nonneg _
  have h2_term : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ lam i * (R2 - ‖φ (z i) - a‖ ^ 2) :=
    fun i _ ↦ mul_nonneg (hd.nonneg i) (sub_nonneg.mpr (hp.sq_norm_le i))
  have h2_nn : 0 ≤ ∑ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) := Finset.sum_nonneg h2_term
  constructor
  · intro hzero
    have h12 := (add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp hzero
    refine ⟨hp, hd, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h12.1)), fun i ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg h2_term).mp h12.2 i (Finset.mem_univ i)
  · intro hkkt
    have ha : ‖a - svddDualCenter φ z lam‖ ^ 2 = 0 := by
      rw [hkkt.center_eq, sub_self, norm_zero]; norm_num
    have hs : ∑ i, lam i * (R2 - ‖φ (z i) - a‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_slack i
    rw [ha, hs, add_zero]

/-- Strong duality identity at any hard-margin SVDD KKT tuple. -/
theorem IsHardSVDDKKT.radius_sq_eq_svddDualObj {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {lam : ι → ℝ} (hkkt : IsHardSVDDKKT φ z R2 a lam)
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ) :
    R2 = svddDualObj K lam :=
  (hardSVDD_primalObj_eq_svddDualObj_iff_isHardSVDDKKT hK
    hkkt.primalFeasible hkkt.dualFeasible).mpr hkkt

/-- Hard-margin SVDD KKT sufficiency for global primal minimization of the squared radius. -/
theorem IsHardSVDDKKT.isMinOn_radius_sq {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {lam : ι → ℝ} (hkkt : IsHardSVDDKKT φ z R2 a lam) :
    IsMinOn Prod.fst (hardSVDDPrimalFeasibleSet φ z) (R2, a) := by
  intro p hp
  let K : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪φ (z i), φ (z j)⟫_ℝ
  have hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ := fun _ _ ↦ rfl
  change R2 ≤ p.1
  rw [hkkt.radius_sq_eq_svddDualObj hK]
  exact svddDualObj_le_of_isHardSVDD hK hp hkkt.dualFeasible

/-- Hard-margin SVDD KKT sufficiency for global dual maximization over
`hardSVDDDualFeasibleSet`. -/
theorem IsHardSVDDKKT.isMaxOn_svddDualObj {φ : X → H} {z : ι → X}
    {R2 : ℝ} {a : H} {lam : ι → ℝ} (hkkt : IsHardSVDDKKT φ z R2 a lam)
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ) :
    IsMaxOn (svddDualObj K) hardSVDDDualFeasibleSet lam := by
  intro lam' hlam'
  change svddDualObj K lam' ≤ svddDualObj K lam
  rw [← hkkt.radius_sq_eq_svddDualObj hK]
  exact svddDualObj_le_of_isHardSVDD hK hkkt.primalFeasible hlam'

/-- Continuity of `Optimization.svddDualObj K` on `ι → ℝ`. -/
theorem continuous_svddDualObj (K : Matrix ι ι ℝ) : Continuous (svddDualObj K) := by
  have hfun : svddDualObj K = fun lam : ι → ℝ ↦
      ∑ i, lam i * K i i - ∑ i, ∑ j, lam i * lam j * K i j := by
    ext lam; exact svddDualObj_apply K lam
  rw [hfun]
  refine (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const).sub ?_
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

/-- Compactness of the soft-margin SVDD dual feasible set `Optimization.svddDualFeasibleSet C`
in `ι → ℝ`. -/
theorem isCompact_svddDualFeasibleSet (C : ℝ) : IsCompact (svddDualFeasibleSet (ι := ι) C) := by
  have heq : svddDualFeasibleSet (ι := ι) C =
      (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) C) ∩ {lam : ι → ℝ | ∑ i, lam i = 1} := by
    ext lam
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq,
      mem_svddDualFeasibleSet_iff, isSVDDDualFeasible_iff]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- Nonemptiness of `Optimization.svddDualFeasibleSet C` when `ι` is nonempty and
`1 ≤ (Fintype.card ι : ℝ) * C`. -/
theorem svddDualFeasibleSet_nonempty [Nonempty ι] {C : ℝ}
    (hNC : 1 ≤ (Fintype.card ι : ℝ) * C) :
    (svddDualFeasibleSet (ι := ι) C).Nonempty := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ ((Fintype.card ι : ℝ))⁻¹, ?_⟩
  rw [mem_svddDualFeasibleSet_iff, isSVDDDualFeasible_iff]
  refine ⟨fun _ ↦ ⟨inv_nonneg.mpr hN_pos.le, ?_⟩, ?_⟩
  · rw [← one_div, div_le_iff₀ hN_pos]
    linarith
  · simp [Fintype.card_ne_zero]

/-- Compactness of the hard-margin SVDD dual simplex `Optimization.hardSVDDDualFeasibleSet`. -/
theorem isCompact_hardSVDDDualFeasibleSet :
    IsCompact (hardSVDDDualFeasibleSet (ι := ι)) := by
  have heq : (hardSVDDDualFeasibleSet (ι := ι)) =
      (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩ {lam : ι → ℝ | ∑ i, lam i = 1} := by
    ext lam
    rw [mem_hardSVDDDualFeasibleSet_iff]
    refine ⟨fun (h : IsHardSVDDDualFeasible lam) ↦
      ⟨fun i _ ↦ ⟨h.nonneg i, h.le_one i⟩, h.sum_eq_one⟩, fun h ↦ ?_⟩
    rw [isHardSVDDDualFeasible_iff]
    exact ⟨fun i ↦ (h.1 i (Set.mem_univ i)).1, h.2⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- Nonemptiness of `Optimization.hardSVDDDualFeasibleSet` whenever `ι` is nonempty. -/
theorem hardSVDDDualFeasibleSet_nonempty [Nonempty ι] :
    (hardSVDDDualFeasibleSet (ι := ι)).Nonempty := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ ((Fintype.card ι : ℝ))⁻¹, ?_⟩
  rw [mem_hardSVDDDualFeasibleSet_iff, isHardSVDDDualFeasible_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr hN_pos.le, ?_⟩
  simp [Fintype.card_ne_zero]

/-- **Dimension-free strong duality and KKT existence for soft-margin SVDD**: for any nonempty
finite sample `z : ι → X`, any feature map `φ : X → H` into an arbitrary real inner product space
`H` (with no finite-dimensionality assumption), and any `C` satisfying
`1 ≤ (Fintype.card ι : ℝ) * C`, there exists a primal-dual tuple `(R2, a, ξ, lam)` satisfying
`Optimization.IsSVDDKKT φ z C R2 a ξ lam`. -/
theorem exists_isSVDDKKT_of_nonempty [Nonempty ι] (φ : X → H) (z : ι → X)
    {C : ℝ} (hNC : 1 ≤ (Fintype.card ι : ℝ) * C) :
    ∃ (R2 : ℝ) (a : H) (ξ lam : ι → ℝ), IsSVDDKKT φ z C R2 a ξ lam := by
  classical
  let K : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪φ (z i), φ (z j)⟫_ℝ
  have hK : ∀ p q, K p q = ⟪φ (z p), φ (z q)⟫_ℝ := fun _ _ ↦ rfl
  let Hmat : Matrix ι ι ℝ := (2 : ℝ) • K
  let g : ι → ℝ := fun i ↦ -(K i i)
  let A : Matrix (ι ⊕ ι ⊕ Bool) ι ℝ := Matrix.of fun r j ↦ match r with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr (Sum.inl i) => if j = i then 1 else 0
    | Sum.inr (Sum.inr false) => 1
    | Sum.inr (Sum.inr true) => -1
  let b : (ι ⊕ ι ⊕ Bool) → ℝ := fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => C
    | Sum.inr (Sum.inr false) => 1
    | Sum.inr (Sum.inr true) => -1
  have hH_symm : Hmat.IsSymm := by
    ext i j
    simp [Hmat, hK, real_inner_comm]
  have hfeas_iff : ∀ lam : ι → ℝ, IsQPFeasible A b lam ↔ IsSVDDDualFeasible C lam := fun lam ↦ by
    rw [isQPFeasible_iff, isSVDDDualFeasible_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, le_antisymm ?_ ?_⟩
      · have hlo : 0 ≤ lam i := by
          simpa [A, b, mulVec, dotProduct] using h (Sum.inl i)
        have hhi : lam i ≤ C := by
          simpa [A, b, mulVec, dotProduct] using h (Sum.inr (Sum.inl i))
        exact ⟨hlo, hhi⟩
      · simpa [A, b, mulVec, dotProduct] using h (Sum.inr (Sum.inr false))
      · have hneg : -∑ j, lam j ≤ -1 := by
          simpa [A, b, mulVec, dotProduct] using h (Sum.inr (Sum.inr true))
        linarith
    · rintro ⟨hbox, hsum⟩ r
      rcases r with i | (i | (_ | _))
      · simp [A, b, mulVec, dotProduct, (hbox i).1]
      · simp [A, b, mulVec, dotProduct, (hbox i).2]
      · simp [A, b, mulVec, dotProduct, hsum]
      · simp [A, b, mulVec, dotProduct, hsum]
  obtain ⟨lamStar, hlamStar_mem, hlamStar_min⟩ :=
    (isCompact_svddDualFeasibleSet C).exists_isMinOn (svddDualFeasibleSet_nonempty hNC)
      (continuous_qpObj Hmat g).continuousOn
  have hqp_opt : IsQPPrimalOpt Hmat g A b lamStar := by
    rw [isQPPrimalOpt_iff]
    refine ⟨(hfeas_iff lamStar).mpr hlamStar_mem, fun q hq ↦ ?_⟩
    exact hlamStar_min ((hfeas_iff q).mp hq)
  obtain ⟨mu, hmu_kkt⟩ := exists_isQPKKT_of_isQPPrimalOpt hH_symm hqp_opt
  let a : H := svddDualCenter φ z lamStar
  let alpha : ι → ℝ := fun i ↦ mu (Sum.inl i)
  let xi : ι → ℝ := fun i ↦ mu (Sum.inr (Sum.inl i))
  let rhoPos : ℝ := mu (Sum.inr (Sum.inr false))
  let rhoNeg : ℝ := mu (Sum.inr (Sum.inr true))
  let R2 : ℝ := ‖a‖ ^ 2 + rhoPos - rhoNeg
  have hmu_stat : ∀ i, ‖a‖ ^ 2 - ‖φ (z i) - a‖ ^ 2 - alpha i + xi i + rhoPos - rhoNeg = 0 := by
    intro i
    have hi := congr_fun hmu_kkt.stationarity i
    have hgrad : (g + Hmat *ᵥ lamStar) i = ‖a‖ ^ 2 - ‖φ (z i) - a‖ ^ 2 := by
      have ha_inner : ⟪φ (z i), a⟫_ℝ = ∑ j, lamStar j * K i j := by
        rw [real_inner_comm a (φ (z i)), inner_svddDualCenter_left]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm (φ (z i)) (φ (z j)), hK i j]
      have hKii : K i i = ‖φ (z i)‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hnorm : ‖φ (z i) - a‖ ^ 2 = K i i - 2 * ⟪φ (z i), a⟫_ℝ + ‖a‖ ^ 2 := by
        rw [hKii]
        exact norm_sub_sq_real _ _
      have hmul : (Hmat *ᵥ lamStar) i = 2 * ∑ j, lamStar j * K i j := by
        simp only [mulVec, dotProduct, Hmat, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      change g i + (Hmat *ᵥ lamStar) i = _
      rw [hmul, ← ha_inner, hnorm]
      dsimp only [g]
      ring
    have hAt : (Aᵀ *ᵥ mu) i = -alpha i + xi i + rhoPos - rhoNeg := by
      rw [mulVec_transpose]
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
      have hs1 : (∑ r : ι, mu (Sum.inl r) * A (Sum.inl r) i) = -alpha i := by
        simp [A, alpha]
      have hs2 : (∑ r : ι, mu (Sum.inr (Sum.inl r)) * A (Sum.inr (Sum.inl r)) i) = xi i := by
        simp [A, xi]
      rw [hs1, hs2]
      simp [A, rhoPos, rhoNeg]
      ring
    change (g + Hmat *ᵥ lamStar) i + (Aᵀ *ᵥ mu) i = 0 at hi
    rw [hgrad, hAt] at hi
    linarith
  have halpha_eq : ∀ i, alpha i = R2 + xi i - ‖φ (z i) - a‖ ^ 2 := fun i ↦ by
    have := hmu_stat i
    dsimp only [R2]
    linarith
  refine ⟨R2, a, xi, lamStar, ⟨fun i ↦ ?_, fun i ↦ hmu_kkt.lam_nonneg (Sum.inr (Sum.inl i))⟩,
    hlamStar_mem, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hnn : 0 ≤ alpha i := hmu_kkt.lam_nonneg (Sum.inl i)
    linarith [halpha_eq i]
  · have hc := hmu_kkt.comp_slack (Sum.inr (Sum.inl i))
    have hrow : (A *ᵥ lamStar) (Sum.inr (Sum.inl i)) - b (Sum.inr (Sum.inl i)) =
        lamStar i - C := by
      simp [A, b, mulVec, dotProduct]
    change xi i * ((A *ᵥ lamStar) (Sum.inr (Sum.inl i)) - b (Sum.inr (Sum.inl i))) = 0 at hc
    rw [hrow] at hc
    linarith
  · have hc := hmu_kkt.comp_slack (Sum.inl i)
    have hrow : (A *ᵥ lamStar) (Sum.inl i) - b (Sum.inl i) = -lamStar i := by
      simp [A, b, mulVec, dotProduct]
    change alpha i * ((A *ᵥ lamStar) (Sum.inl i) - b (Sum.inl i)) = 0 at hc
    rw [hrow, halpha_eq i] at hc
    linarith

/-- Any soft-margin SVDD KKT tuple admits a KKT tuple with the same center `a` and dual variables
`lam` and a nonnegative squared radius `0 ≤ R2'`. -/
theorem IsSVDDKKT.exists_nonneg_radius_sq {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) :
    ∃ (R2' : ℝ) (ξ' : ι → ℝ), 0 ≤ R2' ∧ IsSVDDKKT φ z C R2' a ξ' lam := by
  by_cases hR2 : 0 ≤ R2
  · exact ⟨R2, ξ, hR2, hkkt⟩
  · push Not at hR2
    have hξ_pos : ∀ i, 0 < ξ i := fun i ↦ by
      have hsq : 0 ≤ ‖φ (z i) - a‖ ^ 2 := sq_nonneg _
      linarith [hkkt.primalFeasible.sq_norm_le i]
    have hlam_eq : ∀ i, lam i = C := fun i ↦ by
      have hc := hkkt.comp_slack_upper i
      rcases mul_eq_zero.mp hc with h0 | h0
      · linarith
      · exact absurd h0 (hξ_pos i).ne'
    refine ⟨0, fun i ↦ ‖φ (z i) - a‖ ^ 2, le_rfl, ?_⟩
    refine ⟨⟨fun i ↦ by simp, fun i ↦ sq_nonneg _⟩, hkkt.dualFeasible, hkkt.center_eq,
      fun i ↦ by rw [hlam_eq i, sub_self, zero_mul], fun i ↦ by simp⟩

/-- Dimension-free strong duality and KKT existence for soft-margin SVDD with nonnegative squared
radius `0 ≤ R2`. -/
theorem exists_nonneg_isSVDDKKT_of_nonempty [Nonempty ι] (φ : X → H) (z : ι → X)
    {C : ℝ} (hNC : 1 ≤ (Fintype.card ι : ℝ) * C) :
    ∃ (R2 : ℝ) (a : H) (ξ lam : ι → ℝ), 0 ≤ R2 ∧ IsSVDDKKT φ z C R2 a ξ lam := by
  obtain ⟨R2, a, ξ, lam, hkkt⟩ := exists_isSVDDKKT_of_nonempty φ z hNC
  obtain ⟨R2', ξ', hR2', hkkt'⟩ := hkkt.exists_nonneg_radius_sq
  exact ⟨R2', a, ξ', lam, hR2', hkkt'⟩

/-- **Dimension-free strong duality and KKT existence for hard-margin SVDD**: for any nonempty
finite sample `z : ι → X` and any feature map `φ : X → H` into an arbitrary real inner product
space `H`, there exists a tuple `(R2, a, lam)` satisfying `Optimization.IsHardSVDDKKT φ z R2 a lam`.
-/
theorem exists_isHardSVDDKKT_of_nonempty [Nonempty ι] (φ : X → H) (z : ι → X) :
    ∃ (R2 : ℝ) (a : H) (lam : ι → ℝ), IsHardSVDDKKT φ z R2 a lam := by
  classical
  let K : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪φ (z i), φ (z j)⟫_ℝ
  have hK : ∀ p q, K p q = ⟪φ (z p), φ (z q)⟫_ℝ := fun _ _ ↦ rfl
  let Hmat : Matrix ι ι ℝ := (2 : ℝ) • K
  let g : ι → ℝ := fun i ↦ -(K i i)
  let A : Matrix (ι ⊕ Bool) ι ℝ := Matrix.of fun r j ↦ match r with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr false => 1
    | Sum.inr true => -1
  let b : (ι ⊕ Bool) → ℝ := fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr false => 1
    | Sum.inr true => -1
  have hH_symm : Hmat.IsSymm := by
    ext i j
    simp [Hmat, hK, real_inner_comm]
  have hfeas_iff : ∀ lam : ι → ℝ, IsQPFeasible A b lam ↔ IsHardSVDDDualFeasible lam := fun lam ↦ by
    rw [isQPFeasible_iff, isHardSVDDDualFeasible_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, le_antisymm ?_ ?_⟩
      · simpa [A, b, mulVec, dotProduct] using h (Sum.inl i)
      · simpa [A, b, mulVec, dotProduct] using h (Sum.inr false)
      · have hneg : -∑ j, lam j ≤ -1 := by
          simpa [A, b, mulVec, dotProduct] using h (Sum.inr true)
        linarith
    · rintro ⟨hnn, hsum⟩ r
      rcases r with i | (_ | _)
      · simp [A, b, mulVec, dotProduct, hnn i]
      · simp [A, b, mulVec, dotProduct, hsum]
      · simp [A, b, mulVec, dotProduct, hsum]
  obtain ⟨lamStar, hlamStar_mem, hlamStar_min⟩ :=
    isCompact_hardSVDDDualFeasibleSet.exists_isMinOn hardSVDDDualFeasibleSet_nonempty
      (continuous_qpObj Hmat g).continuousOn
  have hqp_opt : IsQPPrimalOpt Hmat g A b lamStar := by
    rw [isQPPrimalOpt_iff]
    refine ⟨(hfeas_iff lamStar).mpr hlamStar_mem, fun q hq ↦ ?_⟩
    exact hlamStar_min ((hfeas_iff q).mp hq)
  obtain ⟨mu, hmu_kkt⟩ := exists_isQPKKT_of_isQPPrimalOpt hH_symm hqp_opt
  let a : H := svddDualCenter φ z lamStar
  let alpha : ι → ℝ := fun i ↦ mu (Sum.inl i)
  let rhoPos : ℝ := mu (Sum.inr false)
  let rhoNeg : ℝ := mu (Sum.inr true)
  let R2 : ℝ := ‖a‖ ^ 2 + rhoPos - rhoNeg
  have hmu_stat : ∀ i, ‖a‖ ^ 2 - ‖φ (z i) - a‖ ^ 2 - alpha i + rhoPos - rhoNeg = 0 := by
    intro i
    have hi := congr_fun hmu_kkt.stationarity i
    have hgrad : (g + Hmat *ᵥ lamStar) i = ‖a‖ ^ 2 - ‖φ (z i) - a‖ ^ 2 := by
      have ha_inner : ⟪φ (z i), a⟫_ℝ = ∑ j, lamStar j * K i j := by
        rw [real_inner_comm a (φ (z i)), inner_svddDualCenter_left]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm (φ (z i)) (φ (z j)), hK i j]
      have hKii : K i i = ‖φ (z i)‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hnorm : ‖φ (z i) - a‖ ^ 2 = K i i - 2 * ⟪φ (z i), a⟫_ℝ + ‖a‖ ^ 2 := by
        rw [hKii]
        exact norm_sub_sq_real _ _
      have hmul : (Hmat *ᵥ lamStar) i = 2 * ∑ j, lamStar j * K i j := by
        simp only [mulVec, dotProduct, Hmat, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      change g i + (Hmat *ᵥ lamStar) i = _
      rw [hmul, ← ha_inner, hnorm]
      dsimp only [g]
      ring
    have hAt : (Aᵀ *ᵥ mu) i = -alpha i + rhoPos - rhoNeg := by
      rw [mulVec_transpose]
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
      have hs1 : (∑ r : ι, mu (Sum.inl r) * A (Sum.inl r) i) = -alpha i := by
        simp [A, alpha]
      rw [hs1]
      simp [A, rhoPos, rhoNeg]
      ring
    change (g + Hmat *ᵥ lamStar) i + (Aᵀ *ᵥ mu) i = 0 at hi
    rw [hgrad, hAt] at hi
    linarith
  have halpha_eq : ∀ i, alpha i = R2 - ‖φ (z i) - a‖ ^ 2 := fun i ↦ by
    have := hmu_stat i
    dsimp only [R2]
    linarith
  refine ⟨R2, a, lamStar, fun i ↦ ?_, hlamStar_mem, rfl, fun i ↦ ?_⟩
  · have hnn : 0 ≤ alpha i := hmu_kkt.lam_nonneg (Sum.inl i)
    linarith [halpha_eq i]
  · have hc := hmu_kkt.comp_slack (Sum.inl i)
    have hrow : (A *ᵥ lamStar) (Sum.inl i) - b (Sum.inl i) = -lamStar i := by
      simp [A, b, mulVec, dotProduct]
    change alpha i * ((A *ᵥ lamStar) (Sum.inl i) - b (Sum.inl i)) = 0 at hc
    rw [hrow, halpha_eq i] at hc
    linarith

end DualityAndExistence

/-! ### 3. Geometric KKT Consequences, Bounds, and Kernel Sphere Equivalence -/

section GeometryAndBounds

variable {X H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Interior point characterization at KKT: strict containment `‖φ (z i) - a‖ ^ 2 < R2` forces
`lam i = 0` and `ξ i = 0`. -/
theorem IsSVDDKKT.eq_zero_of_sq_norm_lt {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {i : ι} (hlt : ‖φ (z i) - a‖ ^ 2 < R2) :
    lam i = 0 ∧ ξ i = 0 := by
  have hslack_pos : 0 < R2 + ξ i - ‖φ (z i) - a‖ ^ 2 := by
    linarith [hkkt.primalFeasible.slack_nonneg i]
  have hlam : lam i = 0 :=
    (mul_eq_zero.mp (hkkt.comp_slack_sphere i)).resolve_right hslack_pos.ne'
  have hC : 0 < C := hkkt.dualFeasible.pos
  have hc := hkkt.comp_slack_upper i
  rw [hlam, sub_zero] at hc
  exact ⟨hlam, (mul_eq_zero.mp hc).resolve_left hC.ne'⟩

/-- Boundary support vector characterization at KKT: `0 < lam l ∧ lam l < C` implies `ξ l = 0`
and `‖φ (z l) - a‖ ^ 2 = R2`. -/
theorem IsSVDDKKT.boundary_eq_of_mem_svddBoundarySupportSet {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {l : ι} (hl : l ∈ svddBoundarySupportSet C lam) :
    ξ l = 0 ∧ ‖φ (z l) - a‖ ^ 2 = R2 := by
  rw [mem_svddBoundarySupportSet_iff] at hl
  have hC_sub : C - lam l ≠ 0 := sub_ne_zero.mpr hl.2.ne'
  have hξ : ξ l = 0 := (mul_eq_zero.mp (hkkt.comp_slack_upper l)).resolve_left hC_sub
  have hs := hkkt.comp_slack_sphere l
  rw [hξ, add_zero] at hs
  have hdiff : R2 - ‖φ (z l) - a‖ ^ 2 = 0 := (mul_eq_zero.mp hs).resolve_left hl.1.ne'
  exact ⟨hξ, (sub_eq_zero.mp hdiff).symm⟩

/-- Exact kernel formula for `R2` at any boundary support vector `l`. -/
theorem IsSVDDKKT.radius_sq_eq_of_mem_svddBoundarySupportSet {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = ⟪φ (z i), φ (z j)⟫_ℝ)
    {l : ι} (hl : l ∈ svddBoundarySupportSet C lam) :
    R2 = K l l - 2 * ∑ i, lam i * K l i + ∑ i, ∑ j, lam i * lam j * K i j := by
  rw [← (hkkt.boundary_eq_of_mem_svddBoundarySupportSet hl).2, hkkt.center_eq,
    norm_sq_sub_dualCenter_expand, ← real_inner_self_eq_norm_sq]
  simp_rw [hK]

/-- Outlier characterization at KKT: `R2 < ‖φ (z i) - a‖ ^ 2` forces `0 < ξ i` and `lam i = C`.
-/
theorem IsSVDDKKT.pos_and_eq_of_mem_svddOutlierSet {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {i : ι} (hi : i ∈ svddOutlierSet φ z R2 a) :
    0 < ξ i ∧ lam i = C := by
  rw [mem_svddOutlierSet_iff] at hi
  have hξ : 0 < ξ i := by linarith [hkkt.primalFeasible.sq_norm_le i]
  have hc := hkkt.comp_slack_upper i
  have hsub : C - lam i = 0 := (mul_eq_zero.mp hc).resolve_right hξ.ne'
  exact ⟨hξ, (sub_eq_zero.mp hsub).symm⟩

/-- At KKT, the outlier set coincides with the positive-slack indices `{i | 0 < ξ i}`. -/
theorem IsSVDDKKT.mem_svddOutlierSet_iff_slack_pos {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) {i : ι} :
    i ∈ svddOutlierSet φ z R2 a ↔ 0 < ξ i := by
  constructor
  · intro hi
    exact (hkkt.pos_and_eq_of_mem_svddOutlierSet hi).1
  · intro hξ
    rw [mem_svddOutlierSet_iff]
    have hlam : lam i = C := by
      have hc := hkkt.comp_slack_upper i
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hξ.ne')).symm
    have hs := hkkt.comp_slack_sphere i
    rw [hlam] at hs
    have heq : R2 + ξ i - ‖φ (z i) - a‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hs).resolve_left hkkt.dualFeasible.pos.ne'
    linarith

private lemma sum_eq_sum_svddSupportSet {C : ℝ} {lam : ι → ℝ}
    (hd : IsSVDDDualFeasible C lam) {M : Type*} [AddCommMonoid M] (f : ι → ℝ → M)
    (hf0 : ∀ i, f i 0 = 0) :
    ∑ i, f i (lam i) = ∑ i ∈ svddSupportSet lam, f i (lam i) := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [mem_svddSupportSet_iff] at hi
  have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hd.nonneg i)
  rw [h0, hf0 i]

/-- At KKT, the dual center `a` is supported strictly on `svddSupportSet lam`. -/
theorem IsSVDDKKT.svddDualCenter_eq_sum_supportSet {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) :
    a = ∑ i ∈ svddSupportSet lam, lam i • φ (z i) := by
  rw [hkkt.center_eq, svddDualCenter_apply]
  exact sum_eq_sum_svddSupportSet hkkt.dualFeasible (fun i r ↦ r • φ (z i)) (fun _ ↦ zero_smul ℝ _)

/-- Outlier fraction upper bound: `(svddOutlierSet φ z R2 a).card * C ≤ 1`. -/
theorem IsSVDDKKT.card_svddOutlierSet_mul_le_one {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) :
    ((svddOutlierSet φ z R2 a).card : ℝ) * C ≤ 1 := by
  have hsum_out :
      ∑ i ∈ svddOutlierSet φ z R2 a, lam i = ((svddOutlierSet φ z R2 a).card : ℝ) * C := by
    calc ∑ i ∈ svddOutlierSet φ z R2 a, lam i
        = ∑ _i ∈ svddOutlierSet φ z R2 a, C :=
          Finset.sum_congr rfl fun i hi ↦ (hkkt.pos_and_eq_of_mem_svddOutlierSet hi).2
      _ = ((svddOutlierSet φ z R2 a).card : ℝ) * C := by simp
  calc ((svddOutlierSet φ z R2 a).card : ℝ) * C
      = ∑ i ∈ svddOutlierSet φ z R2 a, lam i := hsum_out.symm
    _ ≤ ∑ i, lam i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ hkkt.dualFeasible.nonneg i
    _ = 1 := hkkt.dualFeasible.sum_eq_one

/-- Strict outlier fraction upper bound when at least one boundary support vector exists:
`(svddOutlierSet φ z R2 a).card * C < 1`. -/
theorem IsSVDDKKT.card_svddOutlierSet_mul_lt_one_of_boundary_nonempty {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    (hne : (svddBoundarySupportSet C lam).Nonempty) :
    ((svddOutlierSet φ z R2 a).card : ℝ) * C < 1 := by
  classical
  obtain ⟨l, hl⟩ := hne
  have hl_bd := mem_svddBoundarySupportSet_iff.mp hl
  have hl_not_out : l ∉ svddOutlierSet φ z R2 a := fun hl_out ↦ by
    have hlam := (hkkt.pos_and_eq_of_mem_svddOutlierSet hl_out).2
    linarith [hl_bd.2]
  have hsum_out :
      ∑ i ∈ svddOutlierSet φ z R2 a, lam i = ((svddOutlierSet φ z R2 a).card : ℝ) * C := by
    calc ∑ i ∈ svddOutlierSet φ z R2 a, lam i
        = ∑ _i ∈ svddOutlierSet φ z R2 a, C :=
          Finset.sum_congr rfl fun i hi ↦ (hkkt.pos_and_eq_of_mem_svddOutlierSet hi).2
      _ = ((svddOutlierSet φ z R2 a).card : ℝ) * C := by simp
  have hsplit := Finset.add_sum_erase (a := l) (s := Finset.univ \ svddOutlierSet φ z R2 a)
    (f := lam) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl_not_out⟩)
  have hrem_nn : 0 ≤ ∑ i ∈ (Finset.univ \ svddOutlierSet φ z R2 a).erase l, lam i :=
    Finset.sum_nonneg fun i _ ↦ hkkt.dualFeasible.nonneg i
  have hsdiff_pos : 0 < ∑ i ∈ Finset.univ \ svddOutlierSet φ z R2 a, lam i := by linarith [hl_bd.1]
  have htotal : (∑ i ∈ Finset.univ \ svddOutlierSet φ z R2 a, lam i) +
      (∑ i ∈ svddOutlierSet φ z R2 a, lam i) = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ _)]
    exact hkkt.dualFeasible.sum_eq_one
  linarith

/-- Under `C = (ε * N)⁻¹`, the number of SVDD outliers is at most `ε * N`. -/
theorem IsSVDDKKT.card_svddOutlierSet_le_mul {φ : X → H} {z : ι → X}
    {C R2 ε : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    (hC : C = (ε * (Fintype.card ι : ℝ))⁻¹) :
    ((svddOutlierSet φ z R2 a).card : ℝ) ≤ ε * (Fintype.card ι : ℝ) := by
  have hC_pos : 0 < C := hkkt.dualFeasible.pos
  have hεN_pos : 0 < ε * (Fintype.card ι : ℝ) := by rwa [hC, inv_pos] at hC_pos
  have hmul := hkkt.card_svddOutlierSet_mul_le_one
  rw [hC, ← div_eq_mul_inv, div_le_iff₀ hεN_pos, one_mul] at hmul
  exact hmul

/-- Under `C = (ε * N)⁻¹`, at least `(1 - ε) * N` sample points are SVDD inliers. -/
theorem IsSVDDKKT.one_sub_mul_le_card_svddInlierSet {φ : X → H} {z : ι → X}
    {C R2 ε : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    (hC : C = (ε * (Fintype.card ι : ℝ))⁻¹) :
    (1 - ε) * (Fintype.card ι : ℝ) ≤ ((svddInlierSet φ z R2 a).card : ℝ) := by
  have hcard :
      ((svddInlierSet φ z R2 a).card : ℝ) + ((svddOutlierSet φ z R2 a).card : ℝ) =
        (Fintype.card ι : ℝ) := by
    exact_mod_cast card_svddInlierSet_add_card_svddOutlierSet φ z R2 a
  linarith [hkkt.card_svddOutlierSet_le_mul hC]

/-- Support vector count lower bound for any dual feasible vector:
`1 ≤ (svddSupportSet lam).card * C`. -/
theorem IsSVDDDualFeasible.one_le_card_svddSupportSet_mul {C : ℝ} {lam : ι → ℝ}
    (hd : IsSVDDDualFeasible C lam) :
    1 ≤ ((svddSupportSet lam).card : ℝ) * C := by
  calc (1 : ℝ) = ∑ i, lam i := hd.sum_eq_one.symm
    _ = ∑ i ∈ svddSupportSet lam, lam i := sum_eq_sum_svddSupportSet hd (fun _ r ↦ r) (fun _ ↦ rfl)
    _ ≤ ∑ _i ∈ svddSupportSet lam, C := Finset.sum_le_sum fun i _ ↦ hd.le i
    _ = ((svddSupportSet lam).card : ℝ) * C := by simp

/-- Support vector count lower bound at any SVDD KKT tuple. -/
theorem IsSVDDKKT.one_le_card_svddSupportSet_mul {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam) :
    1 ≤ ((svddSupportSet lam).card : ℝ) * C :=
  hkkt.dualFeasible.one_le_card_svddSupportSet_mul

/-- Under `C = (ε * N)⁻¹`, at least `⌈ε * N⌉₊` points are support vectors. -/
theorem IsSVDDDualFeasible.ceil_le_card_svddSupportSet {C ε : ℝ} {lam : ι → ℝ}
    (hd : IsSVDDDualFeasible C lam) (hC : C = (ε * (Fintype.card ι : ℝ))⁻¹) :
    Nat.ceil (ε * (Fintype.card ι : ℝ)) ≤ (svddSupportSet lam).card := by
  have hC_pos : 0 < C := hd.pos
  have hεN_pos : 0 < ε * (Fintype.card ι : ℝ) := by rwa [hC, inv_pos] at hC_pos
  have hmul := hd.one_le_card_svddSupportSet_mul
  rw [hC, ← div_eq_mul_inv, le_div_iff₀ hεN_pos, one_mul] at hmul
  exact Nat.ceil_le.mpr hmul

/-- Under `C = (ε * N)⁻¹`, `⌈2 * ε * N⌉₊ ≤ 2 * (svddSupportSet lam).card`. -/
theorem IsSVDDDualFeasible.ceil_two_mul_le_two_mul_card_svddSupportSet {C ε : ℝ} {lam : ι → ℝ}
    (hd : IsSVDDDualFeasible C lam) (hC : C = (ε * (Fintype.card ι : ℝ))⁻¹) :
    Nat.ceil (2 * ε * (Fintype.card ι : ℝ)) ≤ 2 * (svddSupportSet lam).card := by
  have hC_pos : 0 < C := hd.pos
  have hεN_pos : 0 < ε * (Fintype.card ι : ℝ) := by rwa [hC, inv_pos] at hC_pos
  have hmul := hd.one_le_card_svddSupportSet_mul
  rw [hC, ← div_eq_mul_inv, le_div_iff₀ hεN_pos, one_mul] at hmul
  refine Nat.ceil_le.mpr ?_
  push_cast
  linarith

/-- General kernel membership characterization relative to any boundary support vector `l`. -/
theorem IsSVDDKKT.sq_norm_sub_le_iff_kernel {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {k : X → X → ℝ} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    {l : ι} (hl : l ∈ svddBoundarySupportSet C lam) (w : X) :
    ‖φ w - a‖ ^ 2 ≤ R2 ↔
      k w w - 2 * ∑ i ∈ svddSupportSet lam, lam i * k w (z i) ≤
        k (z l) (z l) - 2 * ∑ i ∈ svddSupportSet lam, lam i * k (z l) (z i) := by
  have hR2 : R2 = ‖φ (z l) - a‖ ^ 2 :=
    (hkkt.boundary_eq_of_mem_svddBoundarySupportSet hl).2.symm
  have hexp : ∀ u : X, ‖φ u - a‖ ^ 2 =
      k u u - 2 * (∑ i ∈ svddSupportSet lam, lam i * k u (z i)) +
        ∑ i, ∑ j, lam i * lam j * ⟪φ (z i), φ (z j)⟫_ℝ := fun u ↦ by
    rw [hkkt.center_eq, norm_sq_sub_dualCenter_expand, ← real_inner_self_eq_norm_sq, hk u u]
    have hsum : ∑ i, lam i * ⟪φ u, φ (z i)⟫_ℝ =
        ∑ i ∈ svddSupportSet lam, lam i * k u (z i) := by
      simp_rw [← hk u (z _)]
      exact sum_eq_sum_svddSupportSet hkkt.dualFeasible (fun i r ↦ r * k u (z i))
        (fun _ ↦ zero_mul _)
    rw [hsum]
  rw [hR2, hexp w, hexp (z l)]
  constructor <;> intro h <;> linarith

/-- Constant-diagonal kernel sphere equivalence: if `k u v = ⟪φ u, φ v⟫_ℝ` and `k w w = κ₀` for
all `w`, then at any boundary support vector `l`, membership `‖φ w - a‖ ^ 2 ≤ R2` holds if and only
if the weighted kernel similarity `∑ i ∈ svddSupportSet lam, lam i * k w (z i)` is at least the
boundary threshold `∑ i ∈ svddSupportSet lam, lam i * k (z l) (z i)`. -/
theorem IsSVDDKKT.sq_norm_sub_le_iff_kernel_of_const_diag {φ : X → H} {z : ι → X}
    {C R2 : ℝ} {a : H} {ξ lam : ι → ℝ} (hkkt : IsSVDDKKT φ z C R2 a ξ lam)
    {k : X → X → ℝ} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ) {κ₀ : ℝ} (hdiag : ∀ w, k w w = κ₀)
    {l : ι} (hl : l ∈ svddBoundarySupportSet C lam) (w : X) :
    ‖φ w - a‖ ^ 2 ≤ R2 ↔
      ∑ i ∈ svddSupportSet lam, lam i * k (z l) (z i) ≤
        ∑ i ∈ svddSupportSet lam, lam i * k w (z i) := by
  rw [hkkt.sq_norm_sub_le_iff_kernel hk hl w, hdiag w, hdiag (z l)]
  constructor <;> intro h <;> linarith

end GeometryAndBounds

/-! ### 4. Concrete `Fin 3` / `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private noncomputable def vecFin2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma norm_sq_vecFin2 (x y : ℝ) : ‖vecFin2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [vecFin2]

private lemma sub_vecFin2 (x₁ y₁ x₂ y₂ : ℝ) :
    vecFin2 x₁ y₁ - vecFin2 x₂ y₂ = vecFin2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp [vecFin2]

private lemma norm_sq_sub_vecFin2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖vecFin2 x₁ y₁ - vecFin2 x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [sub_vecFin2, norm_sq_vecFin2]

/-- Concrete soft-margin SVDD witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` exhibiting
simultaneous boundary support vectors (`0` and `1`), an outlier (`2`) with positive slack `ξ 2 > 0`
and saturated multiplier `lam 2 = C`, and strict outlier fraction `n_out * C < 1`. -/
theorem exists_svdd_kkt_outlier_boundary_witness_fin3 :
    ∃ (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (ξ lam : Fin 3 → ℝ),
      0 < C ∧ 0 < R2 ∧ IsSVDDKKT id z C R2 a ξ lam ∧
      0 ∈ svddBoundarySupportSet C lam ∧ 1 ∈ svddBoundarySupportSet C lam ∧
      2 ∈ svddOutlierSet id z R2 a ∧ svddOutlierSet id z R2 a = {2} ∧
      0 < ξ 2 ∧ lam 2 = C ∧ ((svddOutlierSet id z R2 a).card : ℝ) * C < 1 := by
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | ⟨0, _⟩ => vecFin2 (-1) 0
    | ⟨1, _⟩ => vecFin2 1 0
    | ⟨2, _⟩ => vecFin2 0 5
  let C : ℝ := 2 / 5
  let R2 : ℝ := 5
  let a : EuclideanSpace ℝ (Fin 2) := vecFin2 0 2
  let ξ : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 4
  let lam : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 3 / 10
    | ⟨1, _⟩ => 3 / 10
    | ⟨2, _⟩ => 2 / 5
  have hd : ∀ i : Fin 3, ‖id (z i) - a‖ ^ 2 = match i with
      | ⟨0, _⟩ => 5
      | ⟨1, _⟩ => 5
      | ⟨2, _⟩ => 9 := fun i ↦ by
    fin_cases i <;> dsimp only [z, a, id_eq] <;> rw [norm_sq_sub_vecFin2] <;> norm_num
  have ha : a = svddDualCenter id z lam := by
    rw [svddDualCenter_apply, Fin.sum_univ_three]
    ext k
    fin_cases k <;> simp [a, z, lam, vecFin2]
  have hkkt : IsSVDDKKT id z C R2 a ξ lam := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, ha, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp only [hd, R2, ξ] <;> norm_num
    · fin_cases i <;> norm_num [ξ]
    · fin_cases i <;> norm_num [lam, C]
    · rw [Fin.sum_univ_three]; norm_num [lam]
    · fin_cases i <;> norm_num [C, lam, ξ]
    · fin_cases i <;> simp only [hd, lam, R2, ξ] <;> norm_num
  have hout : svddOutlierSet id z R2 a = {2} := by
    ext i
    rw [mem_svddOutlierSet_iff, Finset.mem_singleton]
    fin_cases i <;> simp only [hd, R2] <;> norm_num
  refine ⟨z, C, R2, a, ξ, lam, by norm_num [C], by norm_num [R2], hkkt,
    ?_, ?_, ?_, hout, by norm_num [ξ], by norm_num [lam, C], ?_⟩
  · rw [mem_svddBoundarySupportSet_iff]; norm_num [lam, C]
  · rw [mem_svddBoundarySupportSet_iff]; norm_num [lam, C]
  · rw [hout]; simp
  · rw [hout]; norm_num [C]

/-- Sharpness witness for the outlier fraction bound on `Fin 3` in `EuclideanSpace ℝ (Fin 2)`:
when `svddBoundarySupportSet C lam` is empty and all three points are outliers with `C = 1 / 3`,
the inequality `n_out * C ≤ 1` holds with equality `3 * (1 / 3) = 1`. -/
theorem exists_svdd_kkt_boundary_empty_sharpness_witness_fin3 :
    ∃ (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (ξ lam : Fin 3 → ℝ),
      0 < C ∧ 0 < R2 ∧ IsSVDDKKT id z C R2 a ξ lam ∧
      svddBoundarySupportSet C lam = ∅ ∧
      svddOutlierSet id z R2 a = Finset.univ ∧
      ((svddOutlierSet id z R2 a).card : ℝ) * C = 1 := by
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | ⟨0, _⟩ => vecFin2 3 0
    | ⟨1, _⟩ => vecFin2 (-3) 0
    | ⟨2, _⟩ => vecFin2 0 3
  let C : ℝ := 1 / 3
  let R2 : ℝ := 1
  let a : EuclideanSpace ℝ (Fin 2) := vecFin2 0 1
  let ξ : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 9
    | ⟨1, _⟩ => 9
    | ⟨2, _⟩ => 3
  let lam : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hd : ∀ i : Fin 3, ‖id (z i) - a‖ ^ 2 = match i with
      | ⟨0, _⟩ => 10
      | ⟨1, _⟩ => 10
      | ⟨2, _⟩ => 4 := fun i ↦ by
    fin_cases i <;> dsimp only [z, a, id_eq] <;> rw [norm_sq_sub_vecFin2] <;> norm_num
  have ha : a = svddDualCenter id z lam := by
    rw [svddDualCenter_apply, Fin.sum_univ_three]
    ext k
    fin_cases k <;> simp [a, z, lam, vecFin2]
  have hkkt : IsSVDDKKT id z C R2 a ξ lam := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun _ ↦ ?_, ?_⟩, ha, fun _ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp only [hd, R2, ξ] <;> norm_num
    · fin_cases i <;> norm_num [ξ]
    · norm_num [lam, C]
    · rw [Fin.sum_univ_three]; norm_num [lam]
    · norm_num [C, lam]
    · fin_cases i <;> simp only [hd, lam, R2, ξ] <;> norm_num
  have hbd : svddBoundarySupportSet C lam = ∅ := by
    ext i
    simp [lam, C]
  have hout : svddOutlierSet id z R2 a = Finset.univ := by
    ext i
    rw [mem_svddOutlierSet_iff]
    fin_cases i <;> simp only [hd, R2] <;> norm_num
  refine ⟨z, C, R2, a, ξ, lam, by norm_num [C], by norm_num [R2], hkkt, hbd, hout, ?_⟩
  rw [hout, Finset.card_univ, Fintype.card_fin]
  norm_num [C]

/-- Concrete hard-margin SVDD witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` with two active
boundary vectors (`0` and `1`) and one strict interior point (`2`). -/
theorem exists_hard_svdd_kkt_witness_fin3 :
    ∃ (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (lam : Fin 3 → ℝ),
      IsHardSVDDKKT id z R2 a lam ∧
      ‖z 0 - a‖ ^ 2 = R2 ∧ ‖z 1 - a‖ ^ 2 = R2 ∧ ‖z 2 - a‖ ^ 2 < R2 ∧
      svddSupportSet lam = {0, 1} := by
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | ⟨0, _⟩ => vecFin2 (-1) 0
    | ⟨1, _⟩ => vecFin2 1 0
    | ⟨2, _⟩ => vecFin2 0 (1 / 2)
  let R2 : ℝ := 1
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let lam : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => 0
  have hd : ∀ i : Fin 3, ‖id (z i) - a‖ ^ 2 = match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 1 / 4 := fun i ↦ by
    fin_cases i <;> dsimp only [z, a, id_eq] <;> rw [sub_zero, norm_sq_vecFin2] <;> norm_num
  have ha : a = svddDualCenter id z lam := by
    rw [svddDualCenter_apply, Fin.sum_univ_three]
    ext k
    fin_cases k <;> simp [a, z, lam, vecFin2]
  have hkkt : IsHardSVDDKKT id z R2 a lam := by
    refine ⟨fun i ↦ ?_, ⟨fun i ↦ ?_, ?_⟩, ha, fun i ↦ ?_⟩
    · fin_cases i <;> simp only [hd, R2] <;> norm_num
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_three]; norm_num [lam]
    · fin_cases i <;> simp only [hd, lam, R2] <;> norm_num
  have hsupp : svddSupportSet lam = {0, 1} := by
    ext i
    rw [mem_svddSupportSet_iff]
    fin_cases i <;> simp [lam]
  refine ⟨z, R2, a, lam, hkkt, ?_, ?_, ?_, hsupp⟩
  · exact hd 0
  · exact hd 1
  · exact (hd 2).trans_lt (by norm_num [R2])

end Witnesses

end Optimization
