module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LocalExtr

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex and Strictly Convex Quadratic Programming

Finite-dimensional inequality-constrained quadratic programming (QP) over finite index types
`ι` and `κ`:
$$\min_{p \in \mathbb{R}^\iota} \; g^\top p + \tfrac{1}{2} p^\top H p
\qquad \text{subject to} \qquad A p \le b,$$
together with the sign-flipped SQP convention $c + J p \ge 0$ (`A = -J`, `b = c`):

1. **Core definitions & bridges**: objective, feasibility, polyhedron, primal/dual optimality,
   first-order KKT, unconstrained minimizer candidate, `_def`/`@[simp, grind =]` APIs, and
   `A = -J, b = c` sign-conversion bridges.
2. **Taylor algebra, convexity & coercivity**: exact increment and affine-combination identities,
   continuity, closedness/convexity of the feasible set, convexity (`PosSemidef`), strict
   convexity (`PosDef`), unit-sphere Rayleigh lower bound (no `[DecidableEq ι]`), quadratic
   coercivity, and sublevel compactness.
3. **Unconstrained minimization & Goldfarb–Idnani dual feasibility**: global optimality and
   uniqueness of `-H⁻¹ *ᵥ g` on `Set.univ`, dual feasibility at `(p_u, 0)`, and primal recovery.
4. **Existence, uniqueness, KKT & SQP merit identities**: existence/uniqueness (`PosDef`), KKT
   sufficiency (`PosSemidef`), KKT necessity (`IsSymm`, reusing
   `VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron` on `EuclideanSpace ℝ ι`
   with `X = Set.univ`), directional derivative identities, and the $\ell^1$-merit descent bound.
5. **Concrete `Fin 2` witnesses**: strictly convex active-constraint witness, infeasible QP,
   feasible non-KKT / non-dual-feasible witness, and `H = 0` non-unique minimizer witness.

## Main declarations

- `Optimization.qpObj`, `IsQPFeasible`, `qpFeasibleSet`, `IsQPPrimalOpt`, `IsQPDualFeasible`,
  `IsQPKKT`, `qpUnconstrainedMin`, `isQPFeasible_neg_iff`, `isQPDualFeasible_neg_iff`,
  `isQPKKT_neg_iff`.
- `qpObj_add`, `qpObj_sub_eq`, `qpObj_combo_eq`, `continuous_qpObj`, `isClosed_qpFeasibleSet`,
  `convex_qpFeasibleSet`, `convexOn_qpObj_of_posSemidef`, `strictConvexOn_qpObj_of_posDef`,
  `exists_pos_le_dotProduct_mulVec_of_posDef`, `exists_quadratic_lower_bound_qpObj_of_posDef`,
  `isCompact_qpSublevel_of_posDef`, `isCompact_inter_qpSublevel_of_posDef`.
- `mulVec_qpUnconstrainedMin`, `add_mulVec_qpUnconstrainedMin`, `qpObj_sub_qpUnconstrainedMin`,
  `qpObj_qpUnconstrainedMin`, `isMin_qpUnconstrainedMin`, `qpObj_qpUnconstrainedMin_le`,
  `eq_qpUnconstrainedMin_of_isMin`, `existsUnique_isMinOn_qpObj_univ_of_posDef`,
  `isQPDualFeasible_qpUnconstrainedMin`, `isQPDualFeasible_iff_eq_primal_of_posDef`.
- `eq_of_isQPPrimalOpt_of_posDef`, `qpObj_lt_of_isQPPrimalOpt_of_posDef`,
  `exists_isQPPrimalOpt_of_posDef`, `existsUnique_isQPPrimalOpt_of_posDef`,
  `isQPPrimalOpt_of_isQPKKT`, `exists_isQPKKT_of_isLocalMinOn`, `exists_isQPKKT_of_isQPPrimalOpt`,
  `isQPPrimalOpt_iff_exists_isQPKKT`, `exists_isQPKKT_of_posDef`.
- `dotProduct_lam_sub_eq_zero_of_isQPKKT`, `dotProduct_grad_eq_of_isQPKKT`,
  `dotProduct_grad_eq_of_isQPKKT_neg`, `dotProduct_lam_add_mulVec_eq_zero_of_isQPKKT_neg`,
  `dotProduct_grad_eq_neg_quad_sub_lam_of_isQPKKT_neg`, `dotProduct_grad_le_of_isQPKKT_neg`.
- `exists_strictlyConvex_qp_witness_fin2`, `exists_infeasible_qp_witness_fin2`,
  `exists_feasible_not_kkt_witness_fin2`, `exists_nonunique_posSemidef_qp_witness_fin2`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators InnerProductSpace

namespace Optimization

/-! ### Core Definitions, APIs, and Sign-Conversion Bridges -/

section CoreDefs

variable {ι κ : Type*} [Fintype ι]

/-- Quadratic objective $q(p) = g^\top p + \tfrac{1}{2} p^\top H p$ of a quadratic program. -/
noncomputable def qpObj (H : Matrix ι ι ℝ) (g p : ι → ℝ) : ℝ :=
  g ⬝ᵥ p + (1 / 2 : ℝ) * (p ⬝ᵥ (H *ᵥ p))

lemma qpObj_def (H : Matrix ι ι ℝ) (g p : ι → ℝ) :
    qpObj H g p = g ⬝ᵥ p + (1 / 2 : ℝ) * (p ⬝ᵥ (H *ᵥ p)) := rfl

@[simp, grind =] lemma qpObj_zero (H : Matrix ι ι ℝ) (g : ι → ℝ) : qpObj H g 0 = 0 := by
  simp [qpObj_def]

@[simp, grind =] lemma qpObj_zero_hessian (g p : ι → ℝ) : qpObj (0 : Matrix ι ι ℝ) g p = g ⬝ᵥ p :=
  by simp [qpObj_def]

@[simp, grind =] lemma qpObj_zero_grad (H : Matrix ι ι ℝ) (p : ι → ℝ) :
    qpObj H 0 p = (1 / 2 : ℝ) * (p ⬝ᵥ (H *ᵥ p)) := by simp [qpObj_def]

/-- Scaling identity for `Optimization.qpObj` along a ray `t • p`. -/
theorem qpObj_smul (H : Matrix ι ι ℝ) (g p : ι → ℝ) (t : ℝ) :
    qpObj H g (t • p) = t * (g ⬝ᵥ p) + (1 / 2 : ℝ) * t ^ 2 * (p ⬝ᵥ (H *ᵥ p)) := by
  rw [qpObj_def, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- Negation identity for `Optimization.qpObj`. -/
theorem qpObj_neg (H : Matrix ι ι ℝ) (g p : ι → ℝ) :
    qpObj H g (-p) = -(g ⬝ᵥ p) + (1 / 2 : ℝ) * (p ⬝ᵥ (H *ᵥ p)) := by
  simpa using qpObj_smul H g p (-1)

/-- Primal feasibility predicate for a linear inequality system $A p \le b$. -/
def IsQPFeasible (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) : Prop := ∀ i, (A *ᵥ p) i ≤ b i

lemma isQPFeasible_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    IsQPFeasible A b p = (∀ i, (A *ᵥ p) i ≤ b i) := rfl

@[simp, grind =] lemma isQPFeasible_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} :
    IsQPFeasible A b p ↔ ∀ i, (A *ᵥ p) i ≤ b i := Iff.rfl

/-- The primal feasible polyhedron $\{p \in \mathbb{R}^\iota \mid A p \le b\}$. -/
def qpFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) : Set (ι → ℝ) := {p | IsQPFeasible A b p}

lemma qpFeasibleSet_def (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    qpFeasibleSet A b = {p | IsQPFeasible A b p} := rfl

@[simp, grind =] lemma mem_qpFeasibleSet_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} :
    p ∈ qpFeasibleSet A b ↔ IsQPFeasible A b p := Iff.rfl

/-- With an empty constraint index type, every point is feasible. -/
theorem isQPFeasible_of_isEmpty [IsEmpty κ] (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    IsQPFeasible A b p := fun i ↦ isEmptyElim i

/-- With an empty constraint index type, the feasible set is `Set.univ`. -/
theorem qpFeasibleSet_eq_univ_of_isEmpty [IsEmpty κ] (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    qpFeasibleSet A b = Set.univ := by ext p; simp

/-- Sign-conversion equivalence for `IsQPFeasible` under $c + J p \ge 0$ (`A = -J`, `b = c`). -/
theorem isQPFeasible_neg_iff (J : Matrix κ ι ℝ) (c : κ → ℝ) (p : ι → ℝ) :
    IsQPFeasible (-J) c p ↔ ∀ i, 0 ≤ c i + (J *ᵥ p) i := by
  rw [isQPFeasible_iff]
  exact forall_congr' fun i ↦ by simp only [neg_mulVec, Pi.neg_apply, neg_le_iff_add_nonneg]

/-- Global primal optimality predicate for a quadratic program over $A p \le b$. -/
def IsQPPrimalOpt (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) : Prop :=
  IsQPFeasible A b p ∧ ∀ q, IsQPFeasible A b q → qpObj H g p ≤ qpObj H g q

lemma isQPPrimalOpt_def (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) : IsQPPrimalOpt H g A b p =
      (IsQPFeasible A b p ∧ ∀ q, IsQPFeasible A b q → qpObj H g p ≤ qpObj H g q) := rfl
section PrimalOptAPI
variable {H : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ} {p q : ι → ℝ}
@[simp, grind =] lemma isQPPrimalOpt_iff :
    IsQPPrimalOpt H g A b p ↔
      IsQPFeasible A b p ∧ ∀ q, IsQPFeasible A b q → qpObj H g p ≤ qpObj H g q := Iff.rfl

/-- Primal feasibility projection from `Optimization.IsQPPrimalOpt`. -/
theorem IsQPPrimalOpt.feasible (h : IsQPPrimalOpt H g A b p) : IsQPFeasible A b p := h.1

/-- Optimality inequality projection from `Optimization.IsQPPrimalOpt`. -/
theorem IsQPPrimalOpt.le_of_feasible (h : IsQPPrimalOpt H g A b p) (hq : IsQPFeasible A b q) :
    qpObj H g p ≤ qpObj H g q := h.2 q hq

/-- Characterization of `Optimization.IsQPPrimalOpt` in terms of `IsMinOn`. -/
theorem isQPPrimalOpt_iff_isMinOn :
    IsQPPrimalOpt H g A b p ↔
      p ∈ qpFeasibleSet A b ∧ IsMinOn (qpObj H g) (qpFeasibleSet A b) p :=
  ⟨fun h ↦ ⟨h.1, fun _ hq ↦ h.2 _ hq⟩, fun h ↦ ⟨h.1, fun _ hq ↦ h.2 hq⟩⟩
end PrimalOptAPI

/-- Dual feasibility predicate for Goldfarb–Idnani initialization: `lam ≥ 0` and stationarity
`g + H *ᵥ p + Aᵀ *ᵥ lam = 0`. -/
def IsQPDualFeasible [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ g + H *ᵥ p + Aᵀ *ᵥ lam = 0

lemma isQPDualFeasible_def [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) :
    IsQPDualFeasible H g A p lam = ((∀ i, 0 ≤ lam i) ∧ g + H *ᵥ p + Aᵀ *ᵥ lam = 0) := rfl

/-- First-order Karush–Kuhn–Tucker optimality conditions for a quadratic program. -/
def IsQPKKT [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) : Prop :=
  IsQPFeasible A b p ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * ((A *ᵥ p) i - b i) = 0) ∧
    g + H *ᵥ p + Aᵀ *ᵥ lam = 0

lemma isQPKKT_def [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) : IsQPKKT H g A b p lam =
      (IsQPFeasible A b p ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * ((A *ᵥ p) i - b i) = 0) ∧ g + H *ᵥ p + Aᵀ *ᵥ lam = 0) := rfl
section DualAndKKTAPI
variable [Fintype κ] {H : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
  {p : ι → ℝ} {lam : κ → ℝ}
@[simp, grind =] lemma isQPDualFeasible_iff :
    IsQPDualFeasible H g A p lam ↔ (∀ i, 0 ≤ lam i) ∧ g + H *ᵥ p + Aᵀ *ᵥ lam = 0 := Iff.rfl

/-- Nonnegativity of multipliers from `Optimization.IsQPDualFeasible`. -/
theorem IsQPDualFeasible.lam_nonneg (h : IsQPDualFeasible H g A p lam) (i : κ) : 0 ≤ lam i := h.1 i

/-- Stationarity equation from `Optimization.IsQPDualFeasible`. -/
theorem IsQPDualFeasible.stationarity (h : IsQPDualFeasible H g A p lam) :
    g + H *ᵥ p + Aᵀ *ᵥ lam = 0 := h.2

@[simp, grind =] lemma isQPKKT_iff :
    IsQPKKT H g A b p lam ↔ IsQPFeasible A b p ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i * ((A *ᵥ p) i - b i) = 0) ∧ g + H *ᵥ p + Aᵀ *ᵥ lam = 0 := Iff.rfl

/-- Primal feasibility projection from `Optimization.IsQPKKT`. -/
theorem IsQPKKT.feasible (h : IsQPKKT H g A b p lam) : IsQPFeasible A b p := h.1

/-- Nonnegativity of multipliers from `Optimization.IsQPKKT`. -/
theorem IsQPKKT.lam_nonneg (h : IsQPKKT H g A b p lam) (i : κ) : 0 ≤ lam i := h.2.1 i

/-- Complementary slackness projection from `Optimization.IsQPKKT`. -/
theorem IsQPKKT.comp_slack (h : IsQPKKT H g A b p lam) (i : κ) :
    lam i * ((A *ᵥ p) i - b i) = 0 := h.2.2.1 i

/-- Stationarity equation projection from `Optimization.IsQPKKT`. -/
theorem IsQPKKT.stationarity (h : IsQPKKT H g A b p lam) : g + H *ᵥ p + Aᵀ *ᵥ lam = 0 := h.2.2.2

/-- Every KKT pair `(p, lam)` is dual feasible. -/
theorem IsQPKKT.dualFeasible (h : IsQPKKT H g A b p lam) : IsQPDualFeasible H g A p lam :=
  ⟨h.2.1, h.2.2.2⟩

/-- Decomposition of `IsQPKKT` into dual feasibility, primal feasibility, and complementarity. -/
theorem isQPKKT_iff_dualFeasible :
    IsQPKKT H g A b p lam ↔ IsQPDualFeasible H g A p lam ∧ IsQPFeasible A b p ∧
      ∀ i, lam i * ((A *ᵥ p) i - b i) = 0 := by rw [isQPKKT_iff, isQPDualFeasible_iff]; tauto
end DualAndKKTAPI
/-- Sign-conversion equivalence for `Optimization.IsQPDualFeasible` under `A = -J`. -/
theorem isQPDualFeasible_neg_iff [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (J : Matrix κ ι ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) :
    IsQPDualFeasible H g (-J) p lam ↔ (∀ i, 0 ≤ lam i) ∧ g + H *ᵥ p - Jᵀ *ᵥ lam = 0 := by
  rw [isQPDualFeasible_iff, transpose_neg, neg_mulVec, ← sub_eq_add_neg]

/-- Sign-conversion equivalence for `IsQPKKT` under $c + J p \ge 0$ (`A = -J`, `b = c`). -/
theorem isQPKKT_neg_iff [Fintype κ] (H : Matrix ι ι ℝ) (g : ι → ℝ) (J : Matrix κ ι ℝ)
    (c : κ → ℝ) (p : ι → ℝ) (lam : κ → ℝ) :
    IsQPKKT H g (-J) c p lam ↔
      (∀ i, 0 ≤ c i + (J *ᵥ p) i) ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * (c i + (J *ᵥ p) i) = 0) ∧ g + H *ᵥ p - Jᵀ *ᵥ lam = 0 := by
  have hstat : g + H *ᵥ p + (-J)ᵀ *ᵥ lam = g + H *ᵥ p - Jᵀ *ᵥ lam := by
    rw [transpose_neg, neg_mulVec, ← sub_eq_add_neg]
  rw [isQPKKT_iff, isQPFeasible_neg_iff, hstat]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun i ↦ ?_
  have hterm : (-J *ᵥ p) i - c i = -(c i + (J *ᵥ p) i) := by
    simp only [neg_mulVec, Pi.neg_apply]; ring
  rw [hterm, mul_neg, neg_eq_zero]

/-- Unconstrained minimizer candidate $p_u = -H^{-1} g$ for a quadratic objective. -/
noncomputable def qpUnconstrainedMin [DecidableEq ι] (H : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ :=
  -(H⁻¹ *ᵥ g)

lemma qpUnconstrainedMin_def [DecidableEq ι] (H : Matrix ι ι ℝ) (g : ι → ℝ) :
    qpUnconstrainedMin H g = -(H⁻¹ *ᵥ g) := rfl

@[simp, grind =] lemma qpUnconstrainedMin_zero [DecidableEq ι] (H : Matrix ι ι ℝ) :
    qpUnconstrainedMin H 0 = 0 := by simp [qpUnconstrainedMin_def]

@[simp, grind =] lemma qpUnconstrainedMin_apply [DecidableEq ι] (H : Matrix ι ι ℝ) (g : ι → ℝ)
    (i : ι) : qpUnconstrainedMin H g i = -(H⁻¹ *ᵥ g) i := rfl

end CoreDefs

/-! ### Algebraic Identities, Continuity, Convexity, and Coercivity -/

section AlgebraAndConvexity

private lemma isSymm_of_posSemidef {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    H.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.isHermitian.eq i) j

variable {ι κ : Type*} [Fintype ι]

private lemma dotProduct_mulVec_comm_of_isSymm {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : ι → ℝ) : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
  calc x ⬝ᵥ (H *ᵥ y) = (x ᵥ* H) ⬝ᵥ y := dotProduct_mulVec x H y
    _ = (Hᵀ *ᵥ x) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = (H *ᵥ x) ⬝ᵥ y := by rw [hH.eq]
    _ = y ⬝ᵥ (H *ᵥ x) := dotProduct_comm _ _

/-- Exact second-order Taylor increment identity for `Optimization.qpObj` with symmetric `H`. -/
theorem qpObj_add {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g p d : ι → ℝ) :
    qpObj H g (p + d) =
      qpObj H g p + (g + H *ᵥ p) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (H *ᵥ d)) := by
  rw [qpObj_def, qpObj_def, dotProduct_add, mulVec_add, dotProduct_add, add_dotProduct,
    add_dotProduct, add_dotProduct, dotProduct_mulVec_comm_of_isSymm hH d p,
    dotProduct_comm (H *ᵥ p) d, dotProduct_mulVec_comm_of_isSymm hH d p]; ring

/-- Exact second-order difference identity for `Optimization.qpObj` with symmetric `H`. -/
theorem qpObj_sub_eq {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g p q : ι → ℝ) :
    qpObj H g q - qpObj H g p =
      (g + H *ᵥ p) ⬝ᵥ (q - p) + (1 / 2 : ℝ) * ((q - p) ⬝ᵥ (H *ᵥ (q - p))) := by
  have hq := qpObj_add hH g p (q - p); rw [add_sub_cancel] at hq; linarith

/-- Exact affine-combination curvature identity for `Optimization.qpObj` with symmetric `H`. -/
theorem qpObj_combo_eq {H : Matrix ι ι ℝ} (hH : H.IsSymm) (g p q : ι → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    qpObj H g (a • p + b • q) =
      a * qpObj H g p + b * qpObj H g q - (1 / 2 : ℝ) * a * b * ((p - q) ⬝ᵥ (H *ᵥ (p - q))) := by
  have hb : b = 1 - a := by linarith
  subst hb
  have hsym := dotProduct_mulVec_comm_of_isSymm hH q p
  rw [qpObj_def, qpObj_def, qpObj_def, dotProduct_add, dotProduct_smul, dotProduct_smul,
    mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, hsym]
  simp only [smul_eq_mul]; ring

private lemma continuous_mulVec_apply (A : Matrix κ ι ℝ) (i : κ) :
    Continuous fun p : ι → ℝ ↦ (A *ᵥ p) i :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- `Optimization.qpObj H g` is continuous on `ι → ℝ`. -/
theorem continuous_qpObj (H : Matrix ι ι ℝ) (g : ι → ℝ) : Continuous (qpObj H g) :=
  (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).add
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_mulVec_apply H i)))

/-- The QP feasible set `Optimization.qpFeasibleSet A b` is closed. -/
theorem isClosed_qpFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    IsClosed (qpFeasibleSet A b) := by
  have heq : qpFeasibleSet A b = ⋂ i : κ, {p : ι → ℝ | (A *ᵥ p) i ≤ b i} := by ext p; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le (continuous_mulVec_apply A i) continuous_const

/-- The QP feasible set `Optimization.qpFeasibleSet A b` is convex. -/
theorem convex_qpFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) : Convex ℝ (qpFeasibleSet A b) := by
  intro p hp q hq a b' ha hb' hab i
  calc (A *ᵥ (a • p + b' • q)) i
      = a * (A *ᵥ p) i + b' * (A *ᵥ q) i := by simp [mulVec_add, mulVec_smul]
    _ ≤ a * b i + b' * b i := add_le_add (mul_le_mul_of_nonneg_left (hp i) ha)
        (mul_le_mul_of_nonneg_left (hq i) hb')
    _ = b i := by rw [← add_mul, hab, one_mul]

/-- A quadratic objective with positive semidefinite Hessian is convex on `Set.univ`. -/
theorem convexOn_qpObj_of_posSemidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (g : ι → ℝ) :
    ConvexOn ℝ Set.univ (qpObj H g) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  rw [qpObj_combo_eq (isSymm_of_posSemidef hH) g p q hab]
  have hq : 0 ≤ (p - q) ⬝ᵥ (H *ᵥ (p - q)) := by simpa using hH.dotProduct_mulVec_nonneg (p - q)
  have hterm : 0 ≤ (1 / 2 : ℝ) * a * b * ((p - q) ⬝ᵥ (H *ᵥ (p - q))) := by positivity
  simp only [smul_eq_mul]; linarith

/-- A quadratic objective with positive definite Hessian is strictly convex on `Set.univ`. -/
theorem strictConvexOn_qpObj_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) :
    StrictConvexOn ℝ Set.univ (qpObj H g) := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  rw [qpObj_combo_eq (isSymm_of_posSemidef hH.posSemidef) g p q hab]
  have hq : 0 < (p - q) ⬝ᵥ (H *ᵥ (p - q)) := by
    simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hpq)
  have hterm : 0 < (1 / 2 : ℝ) * a * b * ((p - q) ⬝ᵥ (H *ᵥ (p - q))) := by positivity
  simp only [smul_eq_mul]; linarith

private lemma sq_le_dotProduct_self (x : ι → ℝ) (i : ι) : (x i) ^ 2 ≤ x ⬝ᵥ x := by
  simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : ι ↦ x j * x j)
    (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)

/-- Uniform positive Rayleigh lower bound for a real positive definite matrix `H`, proved by
compactness of the Euclidean unit sphere (requiring no `[DecidableEq ι]`). -/
theorem exists_pos_le_dotProduct_mulVec_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
  classical
  by_cases hne : Nonempty ι
  · let S : Set (ι → ℝ) := {x | x ⬝ᵥ x = 1}
    have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_eq_abs]
      nlinarith [show x ⬝ᵥ x = 1 from hx, sq_le_dotProduct_self x i, sq_abs (x i)]
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i))
        continuous_const) hS_sub
    obtain ⟨i₀⟩ := hne
    have hS_ne : S.Nonempty := ⟨Pi.single (M := fun _ : ι ↦ ℝ) i₀ 1, by
      change ∑ i : ι, (Pi.single (M := fun _ : ι ↦ ℝ) i₀ 1 i) *
        (Pi.single (M := fun _ : ι ↦ ℝ) i₀ 1 i) = 1
      simp [Pi.single_apply]⟩
    have hcont_q : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (H *ᵥ x) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_mulVec_apply H i)
    obtain ⟨u, huS, humin⟩ := hS_compact.exists_isMinOn hS_ne hcont_q.continuousOn
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h1 : u ⬝ᵥ u = 1 := huS; rw [h0, zero_dotProduct] at h1; norm_num at h1
    refine ⟨u ⬝ᵥ (H *ᵥ u), by simpa using hH.dotProduct_mulVec_pos hu_ne, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      have hx_pos : 0 < x ⬝ᵥ x := by linarith [sq_le_dotProduct_self x i, sq_pos_of_ne_zero hi]
      let r : ℝ := Real.sqrt (x ⬝ᵥ x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_pos
      have hr_sq : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hx_pos.le
      have hvS : r⁻¹ • x ∈ S := by
        change (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1
        rw [smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]
        field_simp [hr_pos.ne']; linarith [hr_sq]
      have hle : u ⬝ᵥ (H *ᵥ u) ≤ (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) := by
        have h : u ⬝ᵥ (H *ᵥ u) ≤ (r⁻¹ • x) ⬝ᵥ (H *ᵥ (r⁻¹ • x)) := humin hvS
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at h; simp only [smul_eq_mul] at h
        have hv_eq : r⁻¹ * (r⁻¹ * (x ⬝ᵥ (H *ᵥ x))) = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) := by
          rw [← hr_sq]; field_simp [hr_pos.ne']
        rwa [hv_eq] at h
      have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_comm] at hmul
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne; simp [dotProduct]

/-- Quadratic coercivity lower bound for `Optimization.qpObj` when `H` is positive definite. -/
theorem exists_quadratic_lower_bound_qpObj_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (g : ι → ℝ) :
    ∃ μ > 0, ∀ x : ι → ℝ, -(g ⬝ᵥ g) / μ + (μ / 4) * (x ⬝ᵥ x) ≤ qpObj H g x := by
  obtain ⟨μ, hμ, hray⟩ := exists_pos_le_dotProduct_mulVec_of_posDef hH
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (div_le_iff₀' hμ).mpr (by nlinarith [sq_nonneg (μ / 2 * x i + g i)] :
      -(g i * g i) ≤ μ * (g i * x i + (μ / 4) * (x i * x i)))
  have hlhs : ∑ i : ι, -(g i * g i) / μ = -(g ⬝ᵥ g) / μ := by
    simp [dotProduct, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hrhs : ∑ i : ι, (g i * x i + (μ / 4) * (x i * x i)) =
      g ⬝ᵥ x + (μ / 4) * (x ⬝ᵥ x) := by simp [dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
  rw [qpObj_def]; linarith [hray x]

/-- Every sublevel set `{p | qpObj H g p ≤ α}` is compact when `H` is positive definite. -/
theorem isCompact_qpSublevel_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) (α : ℝ) :
    IsCompact {p : ι → ℝ | qpObj H g p ≤ α} := by
  obtain ⟨μ, hμ, hlb⟩ := exists_quadratic_lower_bound_qpObj_of_posDef hH g
  let B : ℝ := max 0 (4 / μ * (α + (g ⬝ᵥ g) / μ))
  refine (isCompact_closedBall (0 : ι → ℝ) (Real.sqrt B)).of_isClosed_subset
    (isClosed_le (continuous_qpObj H g) continuous_const) fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]
  have hdot : p ⬝ᵥ p ≤ B := by
    have h1 : (μ / 4) * (p ⬝ᵥ p) ≤ α + (g ⬝ᵥ g) / μ := by
      linarith [hlb p, show qpObj H g p ≤ α from hp, show -(g ⬝ᵥ g) / μ = -((g ⬝ᵥ g) / μ) from
        neg_div _ _]
    have hpos : 0 < μ / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    have hcoeff : (μ / 4)⁻¹ = 4 / μ := by field_simp [hμ.ne']
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hcoeff] at hmul
    exact hmul.trans (le_max_right _ _)
  intro i; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((sq_le_dotProduct_self p i).trans hdot)

/-- The intersection of `qpFeasibleSet A b` with any sublevel set of `qpObj H g` is compact when
`H` is positive definite. -/
theorem isCompact_inter_qpSublevel_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (α : ℝ) :
    IsCompact (qpFeasibleSet A b ∩ {p : ι → ℝ | qpObj H g p ≤ α}) :=
  (isCompact_qpSublevel_of_posDef hH g α).inter_left (isClosed_qpFeasibleSet A b)

end AlgebraAndConvexity

/-! ### Unconstrained Minimizer and Goldfarb–Idnani Dual Feasibility -/

section UnconstrainedAndDual

variable {ι κ : Type*} [Fintype ι] {H : Matrix ι ι ℝ}

section WithDecidableEq
variable [DecidableEq ι]

/-- For positive definite `H`, `H *ᵥ qpUnconstrainedMin H g = -g`. -/
theorem mulVec_qpUnconstrainedMin (hH : H.PosDef) (g : ι → ℝ) :
    H *ᵥ qpUnconstrainedMin H g = -g := by
  rw [qpUnconstrainedMin_def, mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit), one_mulVec]

/-- Stationarity at the unconstrained minimizer: `g + H *ᵥ qpUnconstrainedMin H g = 0`. -/
theorem add_mulVec_qpUnconstrainedMin (hH : H.PosDef) (g : ι → ℝ) :
    g + H *ᵥ qpUnconstrainedMin H g = 0 := by rw [mulVec_qpUnconstrainedMin hH g, add_neg_cancel]

/-- Exact excess quadratic cost above the unconstrained minimizer. -/
theorem qpObj_sub_qpUnconstrainedMin (hH : H.PosDef) (g p : ι → ℝ) :
    qpObj H g p - qpObj H g (qpUnconstrainedMin H g) =
      (1 / 2 : ℝ) * ((p - qpUnconstrainedMin H g) ⬝ᵥ (H *ᵥ (p - qpUnconstrainedMin H g))) := by
  rw [qpObj_sub_eq (isSymm_of_posSemidef hH.posSemidef) g (qpUnconstrainedMin H g) p,
    add_mulVec_qpUnconstrainedMin hH g, zero_dotProduct, zero_add]

/-- Closed-form minimum value of `qpObj H g` at `qpUnconstrainedMin H g`. -/
theorem qpObj_qpUnconstrainedMin (hH : H.PosDef) (g : ι → ℝ) :
    qpObj H g (qpUnconstrainedMin H g) = -(1 / 2 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) := by
  rw [qpObj_def, mulVec_qpUnconstrainedMin hH g, qpUnconstrainedMin_def, dotProduct_neg,
    neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm (H⁻¹ *ᵥ g) g]; ring

/-- For positive definite `H`, `qpUnconstrainedMin H g` is a global minimizer on `Set.univ`. -/
theorem isMin_qpUnconstrainedMin (hH : H.PosDef) (g : ι → ℝ) :
    IsMinOn (qpObj H g) Set.univ (qpUnconstrainedMin H g) := by
  intro p _; change qpObj H g (qpUnconstrainedMin H g) ≤ qpObj H g p
  have hnn : 0 ≤ (p - qpUnconstrainedMin H g) ⬝ᵥ (H *ᵥ (p - qpUnconstrainedMin H g)) := by
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (p - qpUnconstrainedMin H g)
  linarith [qpObj_sub_qpUnconstrainedMin hH g p]

/-- Pointwise optimality inequality at `qpUnconstrainedMin H g`. -/
theorem qpObj_qpUnconstrainedMin_le (hH : H.PosDef) (g p : ι → ℝ) :
    qpObj H g (qpUnconstrainedMin H g) ≤ qpObj H g p :=
  isMin_qpUnconstrainedMin hH g (Set.mem_univ p)

/-- Uniqueness of the unconstrained global minimizer for positive definite `H`. -/
theorem eq_qpUnconstrainedMin_of_isMin (hH : H.PosDef) {g p : ι → ℝ}
    (hp : IsMinOn (qpObj H g) Set.univ p) : p = qpUnconstrainedMin H g := by
  by_contra hne
  have hpos : 0 < (p - qpUnconstrainedMin H g) ⬝ᵥ (H *ᵥ (p - qpUnconstrainedMin H g)) := by
    simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith [qpObj_sub_qpUnconstrainedMin hH g p,
    show qpObj H g p ≤ qpObj H g (qpUnconstrainedMin H g) from hp (Set.mem_univ _)]

/-- Goldfarb–Idnani dual initialization: `(qpUnconstrainedMin H g, 0)` is always dual feasible
for positive definite `H`. -/
theorem isQPDualFeasible_qpUnconstrainedMin [Fintype κ] (hH : H.PosDef) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) : IsQPDualFeasible H g A (qpUnconstrainedMin H g) 0 :=
  ⟨fun _ ↦ le_rfl, by rw [add_mulVec_qpUnconstrainedMin hH g, mulVec_zero, add_zero]⟩

/-- For positive definite `H`, dual feasibility uniquely expresses `p` from `lam` as
`p = -(H⁻¹ *ᵥ (g + Aᵀ *ᵥ lam))`. -/
theorem isQPDualFeasible_iff_eq_primal_of_posDef [Fintype κ] (hH : H.PosDef) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (p : ι → ℝ) (lam : κ → ℝ) :
    IsQPDualFeasible H g A p lam ↔ (∀ i, 0 ≤ lam i) ∧ p = -(H⁻¹ *ᵥ (g + Aᵀ *ᵥ lam)) := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  rw [isQPDualFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun hstat ↦ ?_, fun hp ↦ ?_⟩
  · have hHp : H *ᵥ p = -(g + Aᵀ *ᵥ lam) :=
      eq_neg_of_add_eq_zero_right (by rw [add_right_comm]; exact hstat)
    have hmul := congrArg (H⁻¹ *ᵥ ·) hHp
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, one_mulVec, mulVec_neg] at hmul
  · rw [hp, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, one_mulVec]
    abel
end WithDecidableEq

/-- Existence and uniqueness of the unconstrained global minimizer of `qpObj H g` for positive
definite `H`. -/
theorem existsUnique_isMinOn_qpObj_univ_of_posDef (hH : H.PosDef) (g : ι → ℝ) :
    ∃! p : ι → ℝ, IsMinOn (qpObj H g) Set.univ p := by
  classical
  exact ⟨qpUnconstrainedMin H g, isMin_qpUnconstrainedMin hH g,
    fun _ hp ↦ eq_qpUnconstrainedMin_of_isMin hH hp⟩

end UnconstrainedAndDual

/-! ### Existence and Uniqueness for Strictly Convex QPs -/

section ExistenceAndUniqueness

variable {ι κ : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ ι ℝ}
  {b : κ → ℝ} {p q : ι → ℝ}

/-- Uniqueness of the optimal primal solution for a strictly convex QP (`H.PosDef`). -/
theorem eq_of_isQPPrimalOpt_of_posDef (hH : H.PosDef) (hp : IsQPPrimalOpt H g A b p)
    (hq : IsQPPrimalOpt H g A b q) : p = q := by
  by_contra hne
  have hm_feas : IsQPFeasible A b ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) :=
    convex_qpFeasibleSet A b hp.feasible hq.feasible (by norm_num) (by norm_num) (by norm_num)
  have hlt : qpObj H g ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) <
      (1 / 2 : ℝ) * qpObj H g p + (1 / 2 : ℝ) * qpObj H g q := by
    simpa [smul_eq_mul] using
      (strictConvexOn_qpObj_of_posDef hH g).2 (Set.mem_univ p) (Set.mem_univ q) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpq : qpObj H g p = qpObj H g q :=
    le_antisymm (hp.le_of_feasible hq.feasible) (hq.le_of_feasible hp.feasible)
  linarith [hp.le_of_feasible hm_feas]

/-- Strict objective increase away from the unique primal minimizer of a strictly convex QP. -/
theorem qpObj_lt_of_isQPPrimalOpt_of_posDef (hH : H.PosDef) (hp : IsQPPrimalOpt H g A b p)
    (hq : IsQPFeasible A b q) (hne : p ≠ q) : qpObj H g p < qpObj H g q :=
  lt_of_le_of_ne (hp.le_of_feasible hq) fun heq ↦ hne <|
    eq_of_isQPPrimalOpt_of_posDef hH hp ⟨hq, fun _ hr ↦ heq ▸ hp.le_of_feasible hr⟩

/-- Existence of a global primal minimizer for a strictly convex QP (`H.PosDef`) with a nonempty
feasible set. -/
theorem exists_isQPPrimalOpt_of_posDef (hH : H.PosDef) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) :
    ∃ p : ι → ℝ, IsQPPrimalOpt H g A b p := by
  obtain ⟨p₀, hp₀⟩ := hfeas
  let S : Set (ι → ℝ) := qpFeasibleSet A b ∩ {p : ι → ℝ | qpObj H g p ≤ qpObj H g p₀}
  have hS_ne : S.Nonempty := ⟨p₀, hp₀, show qpObj H g p₀ ≤ qpObj H g p₀ from le_rfl⟩
  obtain ⟨pStar, hpStarS, hmin⟩ :=
    (isCompact_inter_qpSublevel_of_posDef hH g A b (qpObj H g p₀)).exists_isMinOn
      hS_ne (continuous_qpObj H g).continuousOn
  refine ⟨pStar, hpStarS.1, fun q hq ↦ ?_⟩
  by_cases hle : qpObj H g q ≤ qpObj H g p₀
  · exact hmin ⟨hq, hle⟩
  · push Not at hle
    exact (show qpObj H g pStar ≤ qpObj H g p₀ from hpStarS.2).trans hle.le

/-- Existence and uniqueness of the primal minimizer for a strictly convex QP (`H.PosDef`) with a
nonempty feasible set. -/
theorem existsUnique_isQPPrimalOpt_of_posDef (hH : H.PosDef) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) :
    ∃! p : ι → ℝ, IsQPPrimalOpt H g A b p := by
  obtain ⟨pStar, hpStar⟩ := exists_isQPPrimalOpt_of_posDef hH g A b hfeas
  exact ⟨pStar, hpStar, fun _ hq ↦ eq_of_isQPPrimalOpt_of_posDef hH hq hpStar⟩

end ExistenceAndUniqueness

/-! ### KKT Characterization and SQP Merit Directional Derivative Identities -/

section KKTCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H : Matrix ι ι ℝ} {g : ι → ℝ}
  {A J : Matrix κ ι ℝ} {b c : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}

private lemma transpose_mulVec_dotProduct (A : Matrix κ ι ℝ) (lam : κ → ℝ) (v : ι → ℝ) :
    (Aᵀ *ᵥ lam) ⬝ᵥ v = lam ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- Sufficiency of the KKT conditions for global primal optimality when `H` is positive
semidefinite. -/
theorem isQPPrimalOpt_of_isQPKKT (hH : H.PosSemidef) (hkkt : IsQPKKT H g A b p lam) :
    IsQPPrimalOpt H g A b p := by
  refine ⟨hkkt.feasible, fun q hq ↦ ?_⟩
  have hstat : g + H *ᵥ p = -(Aᵀ *ᵥ lam) := eq_neg_of_add_eq_zero_left hkkt.stationarity
  have hdiff := qpObj_sub_eq (isSymm_of_posSemidef hH) g p q
  rw [hstat, neg_dotProduct, transpose_mulVec_dotProduct] at hdiff
  have hlin : 0 ≤ -(lam ⬝ᵥ (A *ᵥ (q - p))) := by
    have hsum : -(lam ⬝ᵥ (A *ᵥ (q - p))) =
        ∑ i : κ, lam i * (b i - (A *ᵥ q) i) + ∑ i : κ, lam i * ((A *ᵥ p) i - b i) := by
      rw [← Finset.sum_add_distrib]
      simp only [dotProduct, mulVec_sub, Pi.sub_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Finset.sum_eq_zero fun i _ ↦ hkkt.comp_slack i, add_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hkkt.lam_nonneg i) (sub_nonneg.mpr (hq i))
  have hquad : 0 ≤ (q - p) ⬝ᵥ (H *ᵥ (q - p)) := by
    simpa using hH.dotProduct_mulVec_nonneg (q - p)
  linarith

private lemma euclidean_inner_eq_dotProduct (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasGradientAt_qpObj_ofLp (hH : H.IsSymm) (g p : ι → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ qpObj H g x.ofLp)
      (WithLp.toLp 2 (g + H *ᵥ p)) (WithLp.toLp 2 p) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, |H i j|
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
    (div_pos hε hC1)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem : qpObj H g (WithLp.toLp 2 p + h).ofLp - qpObj H g p -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (g + H *ᵥ p))) h =
      (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)) := by
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (g + H *ᵥ p))) h = (g + H *ᵥ p) ⬝ᵥ h.ofLp := by
      rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct]
    change qpObj H g (p + h.ofLp) - qpObj H g p - _ = _
    rw [hdual, qpObj_add hH g p h.ofLp]; ring
  have hcoord : ∀ i : ι, |h.ofLp i| ≤ ‖h‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
  have hbound : |h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)| ≤ (∑ i : ι, ∑ j : ι, |H i j|) * ‖h‖ ^ 2 := by
    have heq : h.ofLp ⬝ᵥ (H *ᵥ h.ofLp) = ∑ i : ι, ∑ j : ι, H i j * (h.ofLp i * h.ofLp j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; simp only [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg h)) (abs_nonneg _)
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    simpa [mul_div_assoc] using (div_le_iff₀ hC1).mpr (by nlinarith : C * ε ≤ ε * (C + 1))
  change ‖qpObj H g (WithLp.toLp 2 p + h).ofLp - qpObj H g p -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (g + H *ᵥ p))) h‖ ≤ ε * ‖h‖
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)|
      ≤ C * ‖h‖ ^ 2 := by
        simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = C * ‖h‖ * ‖h‖ := by ring
    _ ≤ C * (ε / (C + 1)) * ‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh_lt.le hC_nn) (norm_nonneg h)
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg h)

/-- First-order KKT necessity for any local minimizer of a quadratic objective with symmetric
Hessian `H` over `qpFeasibleSet A b`, proved by reusing
`VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron`. -/
theorem exists_isQPKKT_of_isLocalMinOn (hH : H.IsSymm) (hp : IsQPFeasible A b p)
    (hmin : IsLocalMinOn (qpObj H g) (qpFeasibleSet A b) p) :
    ∃ lam : κ → ℝ, IsQPKKT H g A b p lam := by
  let cf : κ → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (A i)
  have hc_inner : ∀ (i : κ) (x : EuclideanSpace ℝ ι), ⟪cf i, x⟫_ℝ = (A *ᵥ x.ofLp) i :=
    fun i x ↦ by rw [euclidean_inner_eq_dotProduct]; rfl
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 p
  let S : Set (EuclideanSpace ℝ ι) :=
    Set.univ ∩ {x : EuclideanSpace ℝ ι | ∀ i : κ, ⟪cf i, x⟫_ℝ ≤ b i}
  have hx₀ : x₀ ∈ S := ⟨Set.mem_univ _, fun i ↦ by rw [hc_inner]; exact hp i⟩
  have hS_pre : S = (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ⁻¹' qpFeasibleSet A b := by
    ext x; simp [S, hc_inner]
  have hminE : IsLocalMinOn (fun x : EuclideanSpace ℝ ι ↦ qpObj H g x.ofLp) S x₀ := by
    change ∀ᶠ y in 𝓝[qpFeasibleSet A b] p, qpObj H g p ≤ qpObj H g y at hmin
    change ∀ᶠ x in 𝓝[S] x₀, qpObj H g x₀.ofLp ≤ qpObj H g x.ofLp
    rw [nhdsWithin, Filter.eventually_inf_principal] at hmin ⊢
    have htend : Filter.Tendsto (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) (𝓝 x₀) (𝓝 p) :=
      (EuclideanSpace.equiv ι ℝ).continuous.continuousAt
    filter_upwards [htend.eventually hmin] with x hx hxS
    rw [hS_pre] at hxS; exact hx hxS
  obtain ⟨lam, hnonneg, hcomp, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      (X := (Set.univ : Set (EuclideanSpace ℝ ι))) TauCeti.isConvexPolyhedron_univ
      cf b hx₀ hminE (hasGradientAt_qpObj_ofLp hH g p)
  refine ⟨lam, hp, hnonneg, fun i ↦ by simpa [hc_inner, x₀] using hcomp i, ?_⟩
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (g + H *ᵥ p) + ∑ i : κ, lam i • cf i
  have hv_nn : 0 ≤ ⟪v, -v⟫_ℝ := by
    simpa [v, sub_sub_cancel_left] using hvi (x₀ - v) (Set.mem_univ _)
  have hv_zero : v = 0 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hv_nn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_nn (sq_nonneg _)))
  ext j
  have hvj : v.ofLp j = 0 := by rw [hv_zero]; rfl
  have hsum_j : (∑ i : κ, lam i • cf i).ofLp j = (Aᵀ *ᵥ lam) j := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv_apply : v.ofLp j = (g + H *ᵥ p) j + (Aᵀ *ᵥ lam) j := by
    change (g + H *ᵥ p) j + (∑ i : κ, lam i • cf i).ofLp j = _; rw [hsum_j]
  simpa [hv_apply] using hvj

/-- First-order KKT necessity for any global primal minimizer of a quadratic program with symmetric
Hessian `H`. -/
theorem exists_isQPKKT_of_isQPPrimalOpt (hH : H.IsSymm) (hp : IsQPPrimalOpt H g A b p) :
    ∃ lam : κ → ℝ, IsQPKKT H g A b p lam :=
  exists_isQPKKT_of_isLocalMinOn hH hp.feasible (isQPPrimalOpt_iff_isMinOn.mp hp).2.isLocalMinOn

/-- Exact KKT characterization of global primal optimality for convex quadratic programs
(`H.PosSemidef`). -/
theorem isQPPrimalOpt_iff_exists_isQPKKT (hH : H.PosSemidef) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (p : ι → ℝ) :
    IsQPPrimalOpt H g A b p ↔ ∃ lam : κ → ℝ, IsQPKKT H g A b p lam :=
  ⟨exists_isQPKKT_of_isQPPrimalOpt (isSymm_of_posSemidef hH),
    fun ⟨_, hkkt⟩ ↦ isQPPrimalOpt_of_isQPKKT hH hkkt⟩

/-- For a strictly convex QP (`H.PosDef`) with nonempty feasible set, there exists a primal-dual
pair `(p, lam)` satisfying both `IsQPKKT` and `IsQPPrimalOpt`. -/
theorem exists_isQPKKT_of_posDef (hH : H.PosDef) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) :
    ∃ (p : ι → ℝ) (lam : κ → ℝ), IsQPKKT H g A b p lam ∧ IsQPPrimalOpt H g A b p := by
  obtain ⟨p, hp⟩ := exists_isQPPrimalOpt_of_posDef hH g A b hfeas
  obtain ⟨lam, hlam⟩ := exists_isQPKKT_of_isQPPrimalOpt (isSymm_of_posSemidef hH.posSemidef) hp
  exact ⟨p, lam, hlam, hp⟩

/-- Summed complementary slackness identity `lam ⬝ᵥ (A *ᵥ p - b) = 0` at a KKT point. -/
theorem dotProduct_lam_sub_eq_zero_of_isQPKKT (hkkt : IsQPKKT H g A b p lam) :
    lam ⬝ᵥ (A *ᵥ p - b) = 0 := Finset.sum_eq_zero fun i _ ↦ hkkt.comp_slack i

/-- Directional derivative identity `g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) - lam ⬝ᵥ b` at a KKT point. -/
theorem dotProduct_grad_eq_of_isQPKKT (hkkt : IsQPKKT H g A b p lam) :
    g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) - lam ⬝ᵥ b := by
  have hstat := congrArg (· ⬝ᵥ p) (eq_neg_of_add_eq_zero_left hkkt.stationarity)
  have hcomp := dotProduct_lam_sub_eq_zero_of_isQPKKT hkkt
  rw [add_dotProduct, neg_dotProduct, dotProduct_comm (H *ᵥ p) p,
    transpose_mulVec_dotProduct] at hstat
  rw [dotProduct_sub] at hcomp; linarith

/-- SQP-sign directional derivative identity: if `IsQPKKT H g (-J) c p lam`, then
`g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) + lam ⬝ᵥ (J *ᵥ p)`. -/
theorem dotProduct_grad_eq_of_isQPKKT_neg (hkkt : IsQPKKT H g (-J) c p lam) :
    g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) + lam ⬝ᵥ (J *ᵥ p) := by
  have hstat := congrArg (· ⬝ᵥ p) (eq_neg_of_add_eq_zero_left hkkt.stationarity)
  rw [add_dotProduct, neg_dotProduct, dotProduct_comm (H *ᵥ p) p, transpose_neg, neg_mulVec,
    neg_dotProduct, neg_neg, transpose_mulVec_dotProduct] at hstat; linarith

/-- Summed complementary slackness identity `lam ⬝ᵥ (c + J *ᵥ p) = 0` under `A = -J`, `b = c`. -/
theorem dotProduct_lam_add_mulVec_eq_zero_of_isQPKKT_neg (hkkt : IsQPKKT H g (-J) c p lam) :
    lam ⬝ᵥ (c + J *ᵥ p) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ((isQPKKT_neg_iff H g J c p lam).mp hkkt).2.2.1 i

/-- SQP merit directional derivative identity: if `IsQPKKT H g (-J) c p lam`, then
`g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) - lam ⬝ᵥ c`. -/
theorem dotProduct_grad_eq_neg_quad_sub_lam_of_isQPKKT_neg (hkkt : IsQPKKT H g (-J) c p lam) :
    g ⬝ᵥ p = -(p ⬝ᵥ (H *ᵥ p)) - lam ⬝ᵥ c := dotProduct_grad_eq_of_isQPKKT hkkt

/-- Exact $\ell^1$-merit descent bound at an SQP KKT step: if `IsQPKKT H g (-J) c p lam` and
`∀ i, lam i ≤ ρ`, then `g ⬝ᵥ p ≤ -(p ⬝ᵥ (H *ᵥ p)) + ρ * ∑ i, max 0 (-c i)`. -/
theorem dotProduct_grad_le_of_isQPKKT_neg {ρ : ℝ} (hkkt : IsQPKKT H g (-J) c p lam)
    (hρ : ∀ i, lam i ≤ ρ) : g ⬝ᵥ p ≤ -(p ⬝ᵥ (H *ᵥ p)) + ρ * ∑ i : κ, max 0 (-c i) := by
  rw [dotProduct_grad_eq_neg_quad_sub_lam_of_isQPKKT_neg hkkt, sub_eq_add_neg]
  gcongr
  have hneg : -(lam ⬝ᵥ c) = ∑ i : κ, lam i * (-c i) := by simp [dotProduct, Finset.sum_neg_distrib]
  rw [hneg, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (hkkt.lam_nonneg i)).trans (mul_le_mul_of_nonneg_right (hρ i) (le_max_left _ _))

end KKTCharacterization

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

private def coupledHessianFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def witnessConstraintFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0

private lemma coupledHessianFin2_posDef : coupledHessianFin2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledHessianFin2, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (coupledHessianFin2 *ᵥ x) =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [coupledHessianFin2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Strictly convex `Fin 2` QP witness with coupled positive definite Hessian, active constraint
$p_0 + p_1 \le 2$, inactive constraint $p_0 \le 5$, unique primal minimizer $p^* = (1, 1)$,
nonzero KKT multiplier $\lambda^* = (3, 0)$, and dual-feasible infeasible unconstrained step
$p_u = (2, 2)$. -/
theorem exists_strictlyConvex_qp_witness_fin2 :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℝ) (g b pStar lam : Fin 2 → ℝ),
      H.PosDef ∧ IsQPKKT H g A b pStar lam ∧ (∀ q, IsQPPrimalOpt H g A b q ↔ q = pStar) ∧
      (A *ᵥ pStar) 0 = b 0 ∧ (A *ᵥ pStar) 1 < b 1 ∧ 0 < lam 0 ∧ lam 1 = 0 ∧
      IsQPDualFeasible H g A (qpUnconstrainedMin H g) 0 ∧
      ¬ IsQPFeasible A b (qpUnconstrainedMin H g) := by
  let H := coupledHessianFin2; let A := witnessConstraintFin2
  let g : Fin 2 → ℝ := fun _ ↦ -6; let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
  let pStar : Fin 2 → ℝ := fun _ ↦ 1; let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  have hH : H.PosDef := coupledHessianFin2_posDef
  have hfeas : IsQPFeasible A b pStar := fun i ↦ by
    fin_cases i <;> simp [A, witnessConstraintFin2, b, pStar, mulVec, dotProduct]
  have hkkt : IsQPKKT H g A b pStar lam := by
    refine ⟨hfeas, fun i ↦ by fin_cases i <;> simp [lam], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A, witnessConstraintFin2, b, pStar, lam, mulVec, dotProduct]
    · ext i; fin_cases i <;>
        simp [H, coupledHessianFin2, A, witnessConstraintFin2, g, pStar, lam, mulVec,
          dotProduct] <;> norm_num
  have hopt : IsQPPrimalOpt H g A b pStar := isQPPrimalOpt_of_isQPKKT hH.posSemidef hkkt
  have hpu : qpUnconstrainedMin H g = fun _ ↦ 2 := by
    have hstat : H *ᵥ (fun _ : Fin 2 ↦ (2 : ℝ)) = -g := by
      ext i; fin_cases i <;> simp [H, coupledHessianFin2, g, mulVec, dotProduct] <;> norm_num
    have hmul := congrArg (H⁻¹ *ᵥ ·) hstat
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH.isUnit),
      one_mulVec, mulVec_neg] at hmul
    exact hmul.symm
  refine ⟨H, A, g, b, pStar, lam, hH, hkkt, fun q ↦ ⟨fun hq ↦
      eq_of_isQPPrimalOpt_of_posDef hH hq hopt, fun hq ↦ hq ▸ hopt⟩,
    by simp [A, witnessConstraintFin2, b, pStar, mulVec, dotProduct],
    by simp [A, witnessConstraintFin2, b, pStar, mulVec, dotProduct],
    by simp [lam], by simp [lam], isQPDualFeasible_qpUnconstrainedMin hH g A, fun hf ↦ by
      have h0 := hf 0; rw [hpu] at h0
      simp [A, witnessConstraintFin2, b, mulVec, dotProduct] at h0⟩

/-- Negative witness: an infeasible quadratic program on `Fin 2` ($p_0 \le 0$ and $-p_0 \le -1$). -/
theorem exists_infeasible_qp_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), ¬ ∃ p : Fin 2 → ℝ, IsQPFeasible A b p := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  refine ⟨A, b, fun ⟨p, hp⟩ ↦ ?_⟩
  have h0 := hp 0; have h1 := hp 1
  simp [A, b, mulVec, dotProduct] at h0 h1; linarith

/-- Negative witness: on `Fin 2`, a strictly feasible point (`p = 0`) can fail both `IsQPKKT` and
`IsQPPrimalOpt`, and `(0, 0)` can fail `IsQPDualFeasible`. -/
theorem exists_feasible_not_kkt_witness_fin2 :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℝ) (g b p : Fin 2 → ℝ),
      H.PosDef ∧ IsQPFeasible A b p ∧ (¬ ∃ lam : Fin 2 → ℝ, IsQPKKT H g A b p lam) ∧
      ¬ IsQPPrimalOpt H g A b p ∧ ¬ IsQPDualFeasible H g A p 0 := by
  let H := coupledHessianFin2; let A := witnessConstraintFin2
  let g : Fin 2 → ℝ := fun _ ↦ -6; let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
  have hH : H.PosDef := coupledHessianFin2_posDef
  have hnot_kkt : ¬ ∃ lam : Fin 2 → ℝ, IsQPKKT H g A b 0 lam := by
    rintro ⟨lam, hkkt⟩
    have hc0 := hkkt.comp_slack 0; have hc1 := hkkt.comp_slack 1; simp [b] at hc0 hc1
    have hs0 := congr_fun hkkt.stationarity 0
    simp [g, A, witnessConstraintFin2, mulVec, dotProduct, hc0, hc1] at hs0
  exact ⟨H, A, g, b, 0, hH, fun i ↦ by fin_cases i <;> simp [b], hnot_kkt, fun hopt ↦
      hnot_kkt (exists_isQPKKT_of_isQPPrimalOpt (isSymm_of_posSemidef hH.posSemidef) hopt),
    fun hd ↦ by have hs0 := congr_fun hd.stationarity 0; simp [g] at hs0⟩

/-- Sharpness witness for uniqueness: when `H = 0` (`PosSemidef` but not `PosDef`), a feasible
convex QP on `Fin 2` can have distinct global primal minimizers (`p₁ ≠ p₂`). -/
theorem exists_nonunique_posSemidef_qp_witness_fin2 :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℝ) (g b p₁ p₂ : Fin 2 → ℝ),
      H.PosSemidef ∧ ¬ H.PosDef ∧
      IsQPPrimalOpt H g A b p₁ ∧ IsQPPrimalOpt H g A b p₂ ∧ p₁ ≠ p₂ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
  let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0; let b : Fin 2 → ℝ := 0
  let p₁ : Fin 2 → ℝ := fun _ ↦ 0; let p₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hH_not_pd : ¬ H.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
      (fun h0 ↦ by have h := congr_fun h0 0; simp at h)
    simp [H] at hpos
  have hfeas_iff : ∀ q : Fin 2 → ℝ, IsQPFeasible A b q ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 := fun q ↦ by
    rw [isQPFeasible_iff, Fin.forall_fin_two]; simp [A, b, mulVec, dotProduct]
  have hobj : ∀ q : Fin 2 → ℝ, qpObj H g q = q 0 := fun q ↦ by simp [H, g, dotProduct]
  exact ⟨H, A, g, b, p₁, p₂, Matrix.PosSemidef.zero, hH_not_pd,
    ⟨(hfeas_iff p₁).mpr (by simp [p₁]), fun q hq ↦ by
      rw [hobj, hobj]; simpa [p₁] using ((hfeas_iff q).mp hq).1⟩,
    ⟨(hfeas_iff p₂).mpr (by simp [p₂]), fun q hq ↦ by
      rw [hobj, hobj]; simpa [p₂] using ((hfeas_iff q).mp hq).1⟩,
    fun heq ↦ by have h1 := congr_fun heq 1; simp [p₁, p₂] at h1⟩

end Witnesses

end Optimization
