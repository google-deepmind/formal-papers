module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Parametric Sensitivity of Nondegenerate Strictly Convex Quadratic Programs

Parametric sensitivity, active-set persistence, and implicit Fréchet / $C^1$ differentiation for
finite-dimensional strictly convex inequality-constrained quadratic programs
$$\min_{p \in \mathbb{R}^\iota} \; g^\top p + \tfrac{1}{2} p^\top H p
\qquad \text{subject to} \qquad A p \le b$$
following Boot (1963), Robinson (1980), and Amos & Kolter (2017, OptNet):

1. **Canonical primal minimizer selector**: `Optimization.qpMinimizer` selecting the unique primal
   minimizer when `H.PosDef` and the feasible polyhedron is nonempty (`0` otherwise), with
   optimality, feasibility, uniqueness recovery from `IsQPPrimalOpt` and `IsQPKKT`, and
   unconstrained recovery (`qpUnconstrainedMin`).
2. **Active constraints, active LICQ, strict complementarity & Boot nondegeneracy**:
   `qpActiveSet`, `HasQPActiveLICQ` (empty-set base case, transpose-kernel characterization, and
   KKT multiplier uniqueness), `HasQPStrictComplementarity`, and `IsNondegenerateQPKKT`.
3. **OptNet block KKT matrix invertibility**: `qpKKTMatrix`, `qpKKTRhs`, block `mulVec` rules, and
   nonsingularity (`mulVec` injectivity, `IsUnit` determinant, and `IsUnit` matrix) under
   `IsNondegenerateQPKKT`.
4. **Banach-space implicit function theorem & exact differentiability of `qpMinimizer`**: openness
   of `Matrix.PosDef` along symmetric perturbations and openness of row linear independence over a
   fixed index set, local persistence of `qpActiveSet` and `IsNondegenerateQPKKT`, strict and
   ordinary Fréchet differentiability of `qpMinimizer` via `qpPrimalFDeriv`, and $C^1$ regularity
   over arbitrary complete real normed parameter spaces `Θ`.
5. **Explicit partial sensitivity matrices & strictly-inactive closed form**: `qpSensB`, `qpSensC`,
   `qpSensA`, and `qpSensG` decomposing the primal differential in `(db, dg, dA.vec, dH.vec)`
   (following standard QP cost-vector `c` and Gram/Hessian `G` sensitivity naming for `dg` and
   `dH` respectively), with closed-form reduction `qpSensB = 0`, `qpSensA = 0`, `qpSensC = -H⁻¹`,
   and `dw = -(H⁻¹ *ᵥ (dH *ᵥ p + dg))` when `lam = 0`.
6. **Concrete positive and sharpness witnesses**: coupled `Fin 2` active nondegenerate
   sensitivity witness, weakly active `Fin 1` non-differentiability witness (`min θ 0` at `θ = 0`
   without strict complementarity), and duplicate-active-constraint singular KKT witness failing
   `HasQPActiveLICQ`.

## Main declarations

- `Optimization.qpMinimizer`, `isQPPrimalOpt_qpMinimizer`, `isQPFeasible_qpMinimizer`,
  `qpObj_qpMinimizer_le`, `eq_qpMinimizer_of_isQPPrimalOpt`, `eq_qpMinimizer_of_isQPKKT`,
  `qpMinimizer_of_not_posDef`, `qpMinimizer_of_infeasible`, `qpMinimizer_eq_qpUnconstrainedMin`.
- `Optimization.qpActiveSet`, `lt_of_isQPFeasible_of_notMem_qpActiveSet`,
  `IsQPKKT.lam_eq_zero_of_notMem_qpActiveSet`, `Optimization.HasQPActiveLICQ`,
  `hasQPActiveLICQ_of_empty`, `hasQPActiveLICQ_iff_forall_transpose_mulVec`,
  `IsQPKKT.unique_lam_of_hasQPActiveLICQ`, `Optimization.HasQPStrictComplementarity`,
  `hasQPStrictComplementarity_of_empty`, `Optimization.IsNondegenerateQPKKT`.
- `Optimization.qpKKTMatrix`, `Optimization.qpKKTRhs`, `mulVec_qpKKTMatrix_inl`,
  `mulVec_qpKKTMatrix_inr`, `qpKKTRhs_eq_sum_elim_diagonal`,
  `mulVec_qpKKTMatrix_injective_of_isNondegenerateQPKKT`,
  `isUnit_det_qpKKTMatrix_of_isNondegenerateQPKKT`, `isUnit_qpKKTMatrix_of_isNondegenerateQPKKT`.
- `Optimization.eventually_posDef_of_isSymm`, `Optimization.eventually_linearIndependent_rows`,
  `Optimization.qpPrimalFDeriv`,
  `Optimization.exists_eventually_isNondegenerateQPKKT_and_hasStrictFDerivAt`,
  `Optimization.hasStrictFDerivAt_qpMinimizer_of_isNondegenerateQPKKT`,
  `Optimization.hasFDerivAt_qpMinimizer_of_isNondegenerateQPKKT`,
  `Optimization.contDiffAt_one_qpMinimizer_of_isNondegenerateQPKKT`.
- `Optimization.qpSensB`, `Optimization.qpSensC`, `Optimization.qpSensA`, `Optimization.qpSensG`,
  `Optimization.primal_qpKKTSolution_eq_sum_sens`, `Optimization.qpSensB_zero_lam`,
  `Optimization.qpSensA_zero_lam`,
  `Optimization.qpActiveSet_eq_empty_of_hasQPStrictComplementarity_zero`,
  `Optimization.isNondegenerateQPKKT_zero_iff`,
  `Optimization.qpSensC_eq_neg_inv_of_isNondegenerateQPKKT_zero`,
  `Optimization.primal_qpKKTSolution_eq_of_isNondegenerateQPKKT_zero`.
- `Optimization.exists_active_nondegenerate_qp_sensitivity_fin2`,
  `Optimization.not_differentiableAt_qpMinimizer_weakly_active`,
  `Optimization.det_qpKKTMatrix_eq_zero_of_duplicate_active`.

## References

* Marta Zagorowska, Lars Imsland, *Sensitivity of Online Feedback Optimization to time-varying
  parameters*, arXiv:2503.07030 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise

namespace Optimization

/-! ### 1. Canonical Primal Minimizer Selector -/

section MinimizerSelector
variable {ι κ : Type*} [Fintype ι]

/-- Canonical primal minimizer selector for $\min \{ g^\top p + \tfrac{1}{2} p^\top H p \mid
A p \le b \}$: returns the unique global primal minimizer when `H.PosDef` and the feasible set is
nonempty, and `0` otherwise. -/
noncomputable def qpMinimizer (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    ι → ℝ :=
  @dite _ (H.PosDef ∧ ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) (Classical.dec _)
    (fun h ↦ (existsUnique_isQPPrimalOpt_of_posDef h.1 g A b h.2).choose) (fun _ ↦ 0)

theorem qpMinimizer_def (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    qpMinimizer H g A b = @dite _ (H.PosDef ∧ ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) (Classical.dec _)
      (fun h ↦ (existsUnique_isQPPrimalOpt_of_posDef h.1 g A b h.2).choose) (fun _ ↦ 0) := rfl

/-- When `H` is positive definite and the feasible set is nonempty, `qpMinimizer` is optimal. -/
theorem isQPPrimalOpt_qpMinimizer {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) :
    IsQPPrimalOpt H g A b (qpMinimizer H g A b) := by
  have h : H.PosDef ∧ ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀ := ⟨hH, hfeas⟩
  simpa only [qpMinimizer_def, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_isQPPrimalOpt_of_posDef h.1 g A b h.2).choose_spec.1

/-- When `H` is positive definite and the feasible set is nonempty, `qpMinimizer` is feasible. -/
theorem isQPFeasible_qpMinimizer {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} (hfeas : ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) :
    IsQPFeasible A b (qpMinimizer H g A b) := (isQPPrimalOpt_qpMinimizer hH g hfeas).feasible

/-- For positive definite `H`, `qpObj H g (qpMinimizer H g A b) ≤ qpObj H g q` on feasible `q`. -/
theorem qpObj_qpMinimizer_le {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ)
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {q : ι → ℝ} (hq : IsQPFeasible A b q) :
    qpObj H g (qpMinimizer H g A b) ≤ qpObj H g q :=
  (isQPPrimalOpt_qpMinimizer hH g ⟨q, hq⟩).le_of_feasible hq

/-- Uniqueness identification: for positive definite `H`, any globally primal optimal `p` equals
`qpMinimizer H g A b`. -/
theorem eq_qpMinimizer_of_isQPPrimalOpt {H : Matrix ι ι ℝ} (hH : H.PosDef) {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} (hp : IsQPPrimalOpt H g A b p) :
    p = qpMinimizer H g A b :=
  eq_of_isQPPrimalOpt_of_posDef hH hp (isQPPrimalOpt_qpMinimizer hH g ⟨p, hp.feasible⟩)

/-- KKT identification: for positive definite `H` and finite `κ`, any `p` admitting a KKT
multiplier `lam` equals `qpMinimizer H g A b`. -/
theorem eq_qpMinimizer_of_isQPKKT [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosDef) {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ} (hkkt : IsQPKKT H g A b p lam) :
    p = qpMinimizer H g A b :=
  eq_qpMinimizer_of_isQPPrimalOpt hH (isQPPrimalOpt_of_isQPKKT hH.posSemidef hkkt)

/-- Fallback value of `qpMinimizer` when `H` is not positive definite. -/
theorem qpMinimizer_of_not_posDef {H : Matrix ι ι ℝ} (hH : ¬ H.PosDef) (g : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) : qpMinimizer H g A b = 0 :=
  dite_eq_right_of_eq_false (eq_false fun h ↦ hH h.1)

/-- Fallback value of `qpMinimizer` when `A p ≤ b` is infeasible. -/
theorem qpMinimizer_of_infeasible (H : Matrix ι ι ℝ) (g : ι → ℝ) {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hinf : ¬ ∃ p₀ : ι → ℝ, IsQPFeasible A b p₀) : qpMinimizer H g A b = 0 :=
  dite_eq_right_of_eq_false (eq_false fun h ↦ hinf h.2)

/-- Unconstrained recovery: if `H` is positive definite and `qpUnconstrainedMin H g` is feasible,
then `qpMinimizer H g A b = qpUnconstrainedMin H g`. -/
theorem qpMinimizer_eq_qpUnconstrainedMin [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (g : ι → ℝ) {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hfeas : IsQPFeasible A b (qpUnconstrainedMin H g)) :
    qpMinimizer H g A b = qpUnconstrainedMin H g :=
  (eq_qpMinimizer_of_isQPPrimalOpt hH
    (isQPPrimalOpt_iff.mpr ⟨hfeas, fun q _ ↦ qpObj_qpUnconstrainedMin_le hH g q⟩)).symm
end MinimizerSelector

/-! ### 2. Active Constraints, Active LICQ, Strict Complementarity, and Boot Nondegeneracy -/

section ActiveAndNondegeneracy
variable {ι κ : Type*} [Fintype ι]

/-- Active inequality constraint index set $\{i \in \kappa \mid (A p)_i = b_i\}$ at `p`. -/
def qpActiveSet (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) : Set κ := {i | (A *ᵥ p) i = b i}

theorem qpActiveSet_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    qpActiveSet A b p = {i | (A *ᵥ p) i = b i} := rfl

@[simp, grind =] theorem mem_qpActiveSet_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {i : κ} :
    i ∈ qpActiveSet A b p ↔ (A *ᵥ p) i = b i := Iff.rfl

/-- At a feasible point `p`, every inactive constraint satisfies `(A *ᵥ p) i < b i`. -/
theorem lt_of_isQPFeasible_of_notMem_qpActiveSet {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ}
    (hp : IsQPFeasible A b p) {i : κ} (hi : i ∉ qpActiveSet A b p) : (A *ᵥ p) i < b i :=
  lt_of_le_of_ne (isQPFeasible_iff.mp hp i) hi

/-- Linear independence constraint qualification (LICQ) for the active rows of `A` at `p`. -/
def HasQPActiveLICQ (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) : Prop :=
  LinearIndependent ℝ (fun i : qpActiveSet A b p ↦ A i.val)

theorem hasQPActiveLICQ_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    HasQPActiveLICQ A b p = LinearIndependent ℝ (fun i : qpActiveSet A b p ↦ A i.val) := rfl

@[simp, grind =] theorem hasQPActiveLICQ_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} :
    HasQPActiveLICQ A b p ↔ LinearIndependent ℝ (fun i : qpActiveSet A b p ↦ A i.val) := Iff.rfl

/-- When no inequality constraints are active at `p`, active LICQ holds vacuously. -/
theorem hasQPActiveLICQ_of_empty {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ}
    (hemp : qpActiveSet A b p = ∅) : HasQPActiveLICQ A b p := by
  have : IsEmpty (qpActiveSet A b p) := hemp ▸ Set.isEmpty_coe_sort.mpr rfl
  exact linearIndependent_empty_type

/-- Strict complementarity at `(p, lam)`: every active constraint at `p` has `0 < lam i`. -/
def HasQPStrictComplementarity (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) (lam : κ → ℝ) : Prop :=
  ∀ i ∈ qpActiveSet A b p, 0 < lam i

theorem hasQPStrictComplementarity_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) :
    HasQPStrictComplementarity A b p lam = (∀ i ∈ qpActiveSet A b p, 0 < lam i) := rfl

theorem hasQPStrictComplementarity_iff {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {p : ι → ℝ} {lam : κ → ℝ} :
    HasQPStrictComplementarity A b p lam ↔ ∀ i ∈ qpActiveSet A b p, 0 < lam i := Iff.rfl

/-- When no inequality constraints are active at `p`, strict complementarity holds vacuously. -/
theorem hasQPStrictComplementarity_of_empty {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ}
    (hemp : qpActiveSet A b p = ∅) (lam : κ → ℝ) : HasQPStrictComplementarity A b p lam := by
  simp [hasQPStrictComplementarity_iff, hemp]

/-- Strict complementarity with zero dual multiplier `lam = 0` forces `qpActiveSet A b p = ∅`. -/
theorem qpActiveSet_eq_empty_of_hasQPStrictComplementarity_zero {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {p : ι → ℝ} (hsc : HasQPStrictComplementarity A b p 0) : qpActiveSet A b p = ∅ := by
  ext i; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hi ↦ lt_irrefl 0 (hsc i hi)

section FiniteConstraints
variable [Fintype κ]

/-- At any QP KKT point, multipliers of inactive constraints vanish. -/
theorem IsQPKKT.lam_eq_zero_of_notMem_qpActiveSet {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}
    (hkkt : IsQPKKT H g A b p lam) {i : κ} (hi : i ∉ qpActiveSet A b p) : lam i = 0 :=
  (mul_eq_zero.mp (hkkt.comp_slack i)).resolve_right (sub_ne_zero.mpr hi)

/-- Transpose-kernel characterization of `HasQPActiveLICQ` for finite `κ`: active rows of `A` are
linearly independent iff any `v : κ → ℝ` vanishing off `qpActiveSet A b p` with `Aᵀ *ᵥ v = 0` is
zero. -/
theorem hasQPActiveLICQ_iff_forall_transpose_mulVec (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    HasQPActiveLICQ A b p ↔
      ∀ v : κ → ℝ, (∀ i, i ∉ qpActiveSet A b p → v i = 0) → Aᵀ *ᵥ v = 0 → v = 0 := by
  classical
  let S := qpActiveSet A b p
  have hmul : ∀ v : κ → ℝ, Aᵀ *ᵥ v = ∑ i : κ, v i • A i := fun v ↦ by
    ext j; simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsub : ∀ v : κ → ℝ, (∀ i, i ∉ S → v i = 0) →
      ∑ i : κ, v i • A i = ∑ i : S, v i.val • A i.val := fun v hzero ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : κ ↦ i ∈ S)]
    have hinact : ∑ i ∈ Finset.univ.filter (fun i : κ ↦ i ∉ S), v i • A i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_filter.mp hi).2, zero_smul]
    rw [hinact, add_zero]
    exact Finset.sum_subtype (Finset.univ.filter (fun i : κ ↦ i ∈ S))
      (p := fun i : κ ↦ i ∈ S) (fun _ ↦ by simp) (fun i ↦ v i • A i)
  rw [hasQPActiveLICQ_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hli v hzero hv ↦ ?_, fun hall c hc i ↦ ?_⟩
  · have hc : ∀ i : S, v i.val = 0 :=
      hli (fun i : S ↦ v i.val) (by rw [← hsub v hzero, ← hmul v, hv])
    ext i; exact if hi : i ∈ S then hc ⟨i, hi⟩ else hzero i hi
  · let v : κ → ℝ := fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0
    have hzero : ∀ k, k ∉ S → v k = 0 := fun k hk ↦ by simp [v, hk]
    have hv0 : v = 0 := hall v hzero (by
      rw [hmul, hsub v hzero, ← hc]; exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.property])
    simpa [v, i.property] using congr_fun hv0 i.val

/-- Under `HasQPActiveLICQ`, the dual KKT multiplier vector `lam` at `p` is unique. -/
theorem IsQPKKT.unique_lam_of_hasQPActiveLICQ {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam₁ lam₂ : κ → ℝ}
    (hkkt₁ : IsQPKKT H g A b p lam₁) (hkkt₂ : IsQPKKT H g A b p lam₂)
    (hlicq : HasQPActiveLICQ A b p) : lam₁ = lam₂ := by
  have hzero : ∀ i, i ∉ qpActiveSet A b p → (lam₁ - lam₂) i = 0 := fun i hi ↦ by
    simp [hkkt₁.lam_eq_zero_of_notMem_qpActiveSet hi, hkkt₂.lam_eq_zero_of_notMem_qpActiveSet hi]
  have hstat : Aᵀ *ᵥ (lam₁ - lam₂) = 0 := by
    have hdiff := congr_arg₂ (· - ·) hkkt₁.stationarity hkkt₂.stationarity
    rw [mulVec_sub]; ext j; have hj := congr_fun hdiff j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢; linarith
  exact sub_eq_zero.mp
    ((hasQPActiveLICQ_iff_forall_transpose_mulVec A b p).mp hlicq (lam₁ - lam₂) hzero hstat)

/-- Boot–Robinson–OptNet nondegeneracy of a QP KKT pair `(p, lam)`: positive definiteness of `H`,
first-order KKT optimality, active-constraint LICQ, and strict complementarity. -/
def IsNondegenerateQPKKT (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) : Prop :=
  H.PosDef ∧ IsQPKKT H g A b p lam ∧ HasQPActiveLICQ A b p ∧ HasQPStrictComplementarity A b p lam

theorem isNondegenerateQPKKT_def (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) : IsNondegenerateQPKKT H g A b p lam =
      (H.PosDef ∧ IsQPKKT H g A b p lam ∧ HasQPActiveLICQ A b p ∧
        HasQPStrictComplementarity A b p lam) := rfl

section NondegenerateAPI
variable {H : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}
@[simp, grind =] theorem isNondegenerateQPKKT_iff :
    IsNondegenerateQPKKT H g A b p lam ↔ H.PosDef ∧ IsQPKKT H g A b p lam ∧
      HasQPActiveLICQ A b p ∧ HasQPStrictComplementarity A b p lam := Iff.rfl

/-- Positive-definiteness projection from `IsNondegenerateQPKKT`. -/
theorem IsNondegenerateQPKKT.posDef (h : IsNondegenerateQPKKT H g A b p lam) : H.PosDef := h.1

/-- First-order KKT projection from `IsNondegenerateQPKKT`. -/
theorem IsNondegenerateQPKKT.isQPKKT (h : IsNondegenerateQPKKT H g A b p lam) :
    IsQPKKT H g A b p lam := h.2.1

/-- Active-constraint LICQ projection from `IsNondegenerateQPKKT`. -/
theorem IsNondegenerateQPKKT.hasQPActiveLICQ (h : IsNondegenerateQPKKT H g A b p lam) :
    HasQPActiveLICQ A b p := h.2.2.1

/-- Strict complementarity projection from `IsNondegenerateQPKKT`. -/
theorem IsNondegenerateQPKKT.hasQPStrictComplementarity (h : IsNondegenerateQPKKT H g A b p lam) :
    HasQPStrictComplementarity A b p lam := h.2.2.2

/-- Every nondegenerate QP KKT point is globally primal optimal. -/
theorem IsNondegenerateQPKKT.isQPPrimalOpt (h : IsNondegenerateQPKKT H g A b p lam) :
    IsQPPrimalOpt H g A b p := isQPPrimalOpt_of_isQPKKT h.posDef.posSemidef h.isQPKKT

/-- Every nondegenerate QP KKT point coincides with `qpMinimizer H g A b`. -/
theorem IsNondegenerateQPKKT.eq_qpMinimizer (h : IsNondegenerateQPKKT H g A b p lam) :
    p = qpMinimizer H g A b := eq_qpMinimizer_of_isQPKKT h.posDef h.isQPKKT
end NondegenerateAPI

/-- Characterization of `IsNondegenerateQPKKT` at `lam = 0`: `H.PosDef`, `IsQPFeasible A b p`,
`qpActiveSet A b p = ∅`, and `g + H *ᵥ p = 0`. -/
theorem isNondegenerateQPKKT_zero_iff (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (p : ι → ℝ) : IsNondegenerateQPKKT H g A b p 0 ↔
      H.PosDef ∧ IsQPFeasible A b p ∧ qpActiveSet A b p = ∅ ∧ g + H *ᵥ p = 0 :=
  ⟨fun hnd ↦ ⟨hnd.posDef, hnd.isQPKKT.feasible,
    qpActiveSet_eq_empty_of_hasQPStrictComplementarity_zero hnd.hasQPStrictComplementarity,
    by simpa using hnd.isQPKKT.stationarity⟩,
   fun ⟨hH, hfeas, hemp, hstat⟩ ↦ isNondegenerateQPKKT_iff.mpr
    ⟨hH, isQPKKT_iff.mpr ⟨hfeas, fun _ ↦ le_rfl, fun _ ↦ by simp, by simpa using hstat⟩,
      hasQPActiveLICQ_of_empty hemp, hasQPStrictComplementarity_of_empty hemp 0⟩⟩
end FiniteConstraints
end ActiveAndNondegeneracy

/-! ### 3. OptNet Block KKT Matrix and Nonsingularity -/

section KKTMatrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Right-hand side vector of the linearized KKT system (Amos & Kolter 2017, Eq. (6)) for
parameter differentials `(dH, dg, dA, db)` at `(p, lam)`. -/
def qpKKTRhs (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ) (dA : Matrix κ ι ℝ)
    (db : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (-(dH *ᵥ p + dg + dAᵀ *ᵥ lam)) (-(lam * (dA *ᵥ p - db)))

theorem qpKKTRhs_def (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ)
    (dA : Matrix κ ι ℝ) (db : κ → ℝ) : qpKKTRhs p lam dH dg dA db =
      Sum.elim (-(dH *ᵥ p + dg + dAᵀ *ᵥ lam)) (-(lam * (dA *ᵥ p - db))) := rfl

@[simp, grind =] theorem qpKKTRhs_inl (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ)
    (dA : Matrix κ ι ℝ) (db : κ → ℝ) (i : ι) :
    qpKKTRhs p lam dH dg dA db (Sum.inl i) = -((dH *ᵥ p) i + dg i + (dAᵀ *ᵥ lam) i) := rfl

@[simp, grind =] theorem qpKKTRhs_inr (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ)
    (dA : Matrix κ ι ℝ) (db : κ → ℝ) (j : κ) :
    qpKKTRhs p lam dH dg dA db (Sum.inr j) = -(lam j * ((dA *ᵥ p) j - db j)) := rfl

section WithDecidableEqKappa
variable [DecidableEq κ]

/-- Diagonal-matrix form of `qpKKTRhs` matching
`Sum.elim (-(dH *ᵥ p + dg + dAᵀ *ᵥ lam)) (-(Matrix.diagonal lam *ᵥ (dA *ᵥ p - db)))`. -/
theorem qpKKTRhs_eq_sum_elim_diagonal (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ)
    (dA : Matrix κ ι ℝ) (db : κ → ℝ) : qpKKTRhs p lam dH dg dA db =
      Sum.elim (-(dH *ᵥ p + dg + dAᵀ *ᵥ lam)) (-(Matrix.diagonal lam *ᵥ (dA *ᵥ p - db))) := by
  ext (i | j) <;> simp [mulVec_diagonal]

/-- Block KKT linearization matrix (Amos & Kolter 2017, Eq. (6)) with blocks `H`, `Aᵀ`,
`Matrix.diagonal lam * A`, and `Matrix.diagonal (A *ᵥ p - b)`. -/
def qpKKTMatrix (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks H Aᵀ (Matrix.diagonal lam * A) (Matrix.diagonal (A *ᵥ p - b))

theorem qpKKTMatrix_def (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : qpKKTMatrix H A b p lam =
      Matrix.fromBlocks H Aᵀ (Matrix.diagonal lam * A) (Matrix.diagonal (A *ᵥ p - b)) := rfl

@[simp, grind =] theorem mulVec_qpKKTMatrix_inl (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (v : ι ⊕ κ → ℝ) (i : ι) :
    (qpKKTMatrix H A b p lam *ᵥ v) (Sum.inl i) =
      (H *ᵥ (v ∘ Sum.inl)) i + (Aᵀ *ᵥ (v ∘ Sum.inr)) i := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr v, qpKKTMatrix_def, fromBlocks_mulVec]
  rfl

@[simp, grind =] theorem mulVec_qpKKTMatrix_inr (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (v : ι ⊕ κ → ℝ) (j : κ) :
    (qpKKTMatrix H A b p lam *ᵥ v) (Sum.inr j) =
      lam j * (A *ᵥ (v ∘ Sum.inl)) j + ((A *ᵥ p) j - b j) * v (Sum.inr j) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr v, qpKKTMatrix_def, fromBlocks_mulVec]
  simp [← mulVec_mulVec, mulVec_diagonal]

/-- Under `IsNondegenerateQPKKT`, left multiplication by `qpKKTMatrix H A b p lam` is injective. -/
theorem mulVec_qpKKTMatrix_injective_of_isNondegenerateQPKKT {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}
    (hnd : IsNondegenerateQPKKT H g A b p lam) :
    Function.Injective (qpKKTMatrix H A b p lam).mulVec := by
  classical
  intro v₁ v₂ hv
  have hz : qpKKTMatrix H A b p lam *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  let dz : ι → ℝ := (v₁ - v₂) ∘ Sum.inl; let dμ : κ → ℝ := (v₁ - v₂) ∘ Sum.inr
  have htop : H *ᵥ dz + Aᵀ *ᵥ dμ = 0 := funext fun i ↦ by
    simpa [dz, dμ] using congr_fun hz (Sum.inl i)
  have hbot : ∀ j : κ, lam j * (A *ᵥ dz) j + ((A *ᵥ p) j - b j) * dμ j = 0 := fun j ↦ by
    simpa [dz, dμ] using congr_fun hz (Sum.inr j)
  have hdμ_inact : ∀ j : κ, j ∉ qpActiveSet A b p → dμ j = 0 := fun j hj ↦ by
    have hb := hbot j
    rw [hnd.isQPKKT.lam_eq_zero_of_notMem_qpActiveSet hj, zero_mul, zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hj)
  have hAdz_act : ∀ j ∈ qpActiveSet A b p, (A *ᵥ dz) j = 0 := fun j hj ↦ by
    have hb := hbot j; rw [sub_eq_zero.mpr hj, zero_mul, add_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left (hnd.hasQPStrictComplementarity j hj).ne'
  have hcross : dz ⬝ᵥ (Aᵀ *ᵥ dμ) = 0 := by
    have htr : dz ⬝ᵥ (Aᵀ *ᵥ dμ) = dμ ⬝ᵥ (A *ᵥ dz) := by
      rw [dotProduct_comm, ← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec]
    rw [htr]
    exact Finset.sum_eq_zero fun j _ ↦
      if hj : j ∈ qpActiveSet A b p then by simp [hAdz_act j hj] else by simp [hdμ_inact j hj]
  have hquad0 : dz ⬝ᵥ (H *ᵥ dz) = 0 := by
    have hdot := congrArg (dz ⬝ᵥ ·) htop
    rwa [dotProduct_add, hcross, add_zero, dotProduct_zero] at hdot
  have hdz0 : dz = 0 := by
    by_contra hne
    linarith [show 0 < dz ⬝ᵥ (H *ᵥ dz) by simpa using hnd.posDef.dotProduct_mulVec_pos hne]
  have hAtdμ : Aᵀ *ᵥ dμ = 0 := by rwa [hdz0, mulVec_zero, zero_add] at htop
  have hdμ0 :=
    (hasQPActiveLICQ_iff_forall_transpose_mulVec A b p).mp hnd.hasQPActiveLICQ dμ hdμ_inact hAtdμ
  ext (i | j)
  · exact sub_eq_zero.mp (congr_fun hdz0 i)
  · exact sub_eq_zero.mp (congr_fun hdμ0 j)
end WithDecidableEqKappa

section WithDecidableEqBoth
variable [DecidableEq ι] [DecidableEq κ]

/-- Under `IsNondegenerateQPKKT`, `qpKKTMatrix H A b p lam` is invertible in the matrix ring. -/
theorem isUnit_qpKKTMatrix_of_isNondegenerateQPKKT {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}
    (hnd : IsNondegenerateQPKKT H g A b p lam) : IsUnit (qpKKTMatrix H A b p lam) :=
  (qpKKTMatrix H A b p lam).mulVec_injective_iff_isUnit.mp
    (mulVec_qpKKTMatrix_injective_of_isNondegenerateQPKKT hnd)

/-- Under `IsNondegenerateQPKKT`, `(qpKKTMatrix H A b p lam).det` is a unit (nonzero in `ℝ`). -/
theorem isUnit_det_qpKKTMatrix_of_isNondegenerateQPKKT {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} {lam : κ → ℝ}
    (hnd : IsNondegenerateQPKKT H g A b p lam) : IsUnit (qpKKTMatrix H A b p lam).det :=
  (qpKKTMatrix H A b p lam).isUnit_iff_isUnit_det.mp
    (isUnit_qpKKTMatrix_of_isNondegenerateQPKKT hnd)
end WithDecidableEqBoth
end KKTMatrix

/-! ### 4. Openness Helpers, Implicit Function Theorem, and Differentiability of `qpMinimizer` -/

section OpennessHelpers

/-- **Local openness of `Matrix.PosDef` along symmetric perturbations**: if `(H θ₀).PosDef`, `H`
is continuous at `θ₀`, and `H θ` is symmetric near `θ₀`, then `(H θ).PosDef` holds near `θ₀`. -/
theorem eventually_posDef_of_isSymm {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {H : X → Matrix ι ι ℝ} {θ₀ : X} (hH₀ : (H θ₀).PosDef) (hcont : ContinuousAt H θ₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsSymm) : ∀ᶠ θ in 𝓝 θ₀, (H θ).PosDef := by
  cases nonempty_fintype ι
  by_cases hne : Nonempty ι
  · obtain ⟨μ, hμ, hray⟩ := exists_pos_le_dotProduct_mulVec_of_posDef hH₀
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let δ : ℝ := μ / (2 * Fintype.card ι)
    have hδ : 0 < δ := div_pos hμ (by positivity)
    have hentry : ∀ᶠ θ in 𝓝 θ₀, ∀ i j : ι, |H θ i j - H θ₀ i j| < δ :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        let ev : Matrix ι ι ℝ → ℝ := fun M ↦ M i j
        have hev : Continuous ev := (continuous_apply j).comp (continuous_apply i)
        have hc_diff : ContinuousAt (fun θ ↦ |H θ i j - H θ₀ i j|) θ₀ :=
          ((hev.continuousAt.comp hcont).sub continuousAt_const).abs
        exact hc_diff.eventually (gt_mem_nhds (by simpa using hδ))
    filter_upwards [hsym, hentry] with θ hsymθ hδθ
    have hherm : (H θ).IsHermitian := by
      ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hsymθ.eq i) j
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < v ⬝ᵥ v := by
      have hle : (v i₀) ^ 2 ≤ v ⬝ᵥ v := by
        simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : ι ↦ v j * v j)
          (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i₀)
      simp only [Pi.zero_apply] at hi₀; linarith [sq_pos_of_ne_zero hi₀]
    have hpert : |v ⬝ᵥ ((H θ - H θ₀) *ᵥ v)| ≤ (μ / 2) * (v ⬝ᵥ v) := by
      have hexp : v ⬝ᵥ ((H θ - H θ₀) *ᵥ v) =
          ∑ i : ι, ∑ j : ι, (H θ i j - H θ₀ i j) * (v i * v j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : |v ⬝ᵥ ((H θ - H θ₀) *ᵥ v)| ≤
          ∑ i : ι, ∑ j : ι, (δ / 2) * ((v i) ^ 2 + (v j) ^ 2) := by
        rw [hexp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        rw [abs_mul, abs_mul]
        nlinarith [(hδθ i j).le, sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j),
          mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j))]
      have hsum_sq : (∑ i : ι, ∑ j : ι, (δ / 2) * ((v i) ^ 2 + (v j) ^ 2)) =
          (μ / 2) * (v ⬝ᵥ v) := by
        have hvv_dot : ∑ k : ι, (v k) ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hvv_dot]; dsimp [δ]; field_simp [hcard_pos.ne']; ring
      exact h1.trans_eq hsum_sq
    have hsplit : v ⬝ᵥ (H θ *ᵥ v) = v ⬝ᵥ (H θ₀ *ᵥ v) + v ⬝ᵥ ((H θ - H θ₀) *ᵥ v) := by
      rw [sub_mulVec, dotProduct_sub]; ring
    change 0 < star v ⬝ᵥ (H θ *ᵥ v); simp only [star_trivial]
    nlinarith [hray v, (abs_le.mp hpert).1, mul_pos hμ hv_pos]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine Eventually.of_forall fun θ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i; exact isEmptyElim i
    · exact absurd (Subsingleton.elim v 0) hv

/-- **Local openness of row linear independence over a fixed subset `S : Set κ`**: if the rows of
`A θ₀` indexed by `S` are linearly independent over `ℝ` and `A` is continuous at `θ₀`, then the
rows of `A θ` indexed by `S` remain linearly independent near `θ₀`. -/
theorem eventually_linearIndependent_rows {X ι κ : Type*} [TopologicalSpace X] [Finite ι]
    {A : X → Matrix κ ι ℝ} {θ₀ : X} {S : Set κ}
    (hli : LinearIndependent ℝ (fun i : S ↦ A θ₀ i.val)) (hcont : ContinuousAt A θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, LinearIndependent ℝ (fun i : S ↦ A θ i.val) := by
  cases nonempty_fintype ι; have : Finite S := hli.finite
  let Φ : X → S → (ι → ℝ) := fun θ i ↦ A θ i.val
  have hΦ : ContinuousAt Φ θ₀ := continuousAt_pi.mpr fun i : S ↦ by
    let row : Matrix κ ι ℝ → (ι → ℝ) := fun M ↦ M i.val
    exact (continuous_apply i.val : Continuous row).continuousAt.comp hcont
  exact hΦ.eventually hli.eventually
end OpennessHelpers

section PrimalFDerivOp
variable {Θ ι κ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Bundled continuous linear map representing the OptNet primal sensitivity operator mapping
`v : Θ` to the top `ι`-block of `(qpKKTMatrix H₀ A₀ b₀ p₀ lam₀)⁻¹ *ᵥ qpKKTRhs ...`. -/
noncomputable def qpPrimalFDeriv (H₀ : Matrix ι ι ℝ) (A₀ : Matrix κ ι ℝ) (b₀ : κ → ℝ)
    (p₀ : ι → ℝ) (lam₀ : κ → ℝ) (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) : Θ →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.pi fun i : ι ↦ ∑ s : ι ⊕ κ,
    (qpKKTMatrix H₀ A₀ b₀ p₀ lam₀)⁻¹ (Sum.inl i) s • ContinuousLinearMap.proj s).comp
    (ContinuousLinearMap.pi fun s : ι ⊕ κ ↦ match s with
    | Sum.inl i => -(∑ j : ι, p₀ j • ((ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.proj i).comp dH)) + (ContinuousLinearMap.proj i).comp dg +
        ∑ k : κ, lam₀ k • ((ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.proj k).comp dA)))
    | Sum.inr k => -(lam₀ k • ((∑ j : ι, p₀ j • ((ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.proj k).comp dA))) - (ContinuousLinearMap.proj k).comp db)))

theorem qpPrimalFDeriv_def (H₀ : Matrix ι ι ℝ) (A₀ : Matrix κ ι ℝ) (b₀ : κ → ℝ)
    (p₀ : ι → ℝ) (lam₀ : κ → ℝ) (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) :
    qpPrimalFDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db =
      (ContinuousLinearMap.pi fun i : ι ↦ ∑ s : ι ⊕ κ,
        (qpKKTMatrix H₀ A₀ b₀ p₀ lam₀)⁻¹ (Sum.inl i) s • ContinuousLinearMap.proj s).comp
        (ContinuousLinearMap.pi fun s : ι ⊕ κ ↦ match s with
        | Sum.inl i => -(∑ j : ι, p₀ j • ((ContinuousLinearMap.proj j).comp
              ((ContinuousLinearMap.proj i).comp dH)) + (ContinuousLinearMap.proj i).comp dg +
            ∑ k : κ, lam₀ k • ((ContinuousLinearMap.proj i).comp
              ((ContinuousLinearMap.proj k).comp dA)))
        | Sum.inr k => -(lam₀ k • ((∑ j : ι, p₀ j • ((ContinuousLinearMap.proj j).comp
              ((ContinuousLinearMap.proj k).comp dA))) - (ContinuousLinearMap.proj k).comp db))) :=
  rfl

@[simp, grind =] theorem qpPrimalFDeriv_apply (H₀ : Matrix ι ι ℝ) (A₀ : Matrix κ ι ℝ) (b₀ : κ → ℝ)
    (p₀ : ι → ℝ) (lam₀ : κ → ℝ) (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) (v : Θ) :
    qpPrimalFDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db v =
      fun i ↦ ((qpKKTMatrix H₀ A₀ b₀ p₀ lam₀)⁻¹ *ᵥ
        qpKKTRhs p₀ lam₀ (dH v) (dg v) (dA v) (db v)) (Sum.inl i) := by
  ext i
  simp only [qpPrimalFDeriv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul]; congr 1
  cases s with
  | inl r =>
      simp only [neg_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, qpKKTRhs_inl, mulVec, dotProduct,
        transpose_apply]
      exact congrArg Neg.neg (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl)
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
  | inr k =>
      simp only [neg_apply, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, qpKKTRhs_inr, mulVec, dotProduct]
      congr 1; congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
end PrimalFDerivOp

section KKTMapCalculus
variable {Θ ι κ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι] [Fintype κ]

private def matrixEntryCLM {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

@[simp] private lemma matrixEntryCLM_apply {m n : Type*}
    (i : m) (j : n) (M : Matrix m n ℝ) : matrixEntryCLM i j M = M i j := rfl

private def qpKKTMap (H : Θ → Matrix ι ι ℝ) (g : Θ → (ι → ℝ)) (A : Θ → Matrix κ ι ℝ)
    (b : Θ → (κ → ℝ)) (u : Θ × ((ι → ℝ) × (κ → ℝ))) : (ι → ℝ) × (κ → ℝ) :=
  (g u.1 + H u.1 *ᵥ u.2.1 + (A u.1)ᵀ *ᵥ u.2.2,
    fun j ↦ u.2.2 j * ((A u.1 *ᵥ u.2.1) j - b u.1 j))

private noncomputable def qpKKTMapDeriv (H₀ : Matrix ι ι ℝ) (A₀ : Matrix κ ι ℝ) (b₀ : κ → ℝ)
    (p₀ : ι → ℝ) (lam₀ : κ → ℝ) (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) :
    Θ × ((ι → ℝ) × (κ → ℝ)) →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
  let πθ := ContinuousLinearMap.fst ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let πz := ContinuousLinearMap.snd ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let πp := (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).comp πz
  let πlam := (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)).comp πz
  (ContinuousLinearMap.pi fun i ↦ ((ContinuousLinearMap.proj i).comp dg).comp πθ +
    (∑ j : ι, (H₀ i j • ((ContinuousLinearMap.proj j).comp πp) +
      p₀ j • (((matrixEntryCLM i j).comp dH).comp πθ))) +
    (∑ k : κ, (A₀ k i • ((ContinuousLinearMap.proj k).comp πlam) +
      lam₀ k • (((matrixEntryCLM k i).comp dA).comp πθ)))).prod
  (ContinuousLinearMap.pi fun k ↦
    lam₀ k • ((∑ j : ι, (A₀ k j • ((ContinuousLinearMap.proj j).comp πp) +
      p₀ j • (((matrixEntryCLM k j).comp dA).comp πθ))) -
      ((ContinuousLinearMap.proj k).comp db).comp πθ) +
    ((A₀ *ᵥ p₀) k - b₀ k) • ((ContinuousLinearMap.proj k).comp πlam))

private lemma qpKKTMapDeriv_apply (H₀ : Matrix ι ι ℝ) (A₀ : Matrix κ ι ℝ) (b₀ : κ → ℝ)
    (p₀ : ι → ℝ) (lam₀ : κ → ℝ) (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) (w : Θ × ((ι → ℝ) × (κ → ℝ))) :
    qpKKTMapDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db w =
      (dg w.1 + dH w.1 *ᵥ p₀ + H₀ *ᵥ w.2.1 + (dA w.1)ᵀ *ᵥ lam₀ + A₀ᵀ *ᵥ w.2.2,
        fun k ↦ ((A₀ *ᵥ p₀) k - b₀ k) * w.2.2 k +
          lam₀ k * ((dA w.1 *ᵥ p₀) k + (A₀ *ᵥ w.2.1) k - db w.1 k)) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
  · simp only [qpKKTMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      matrixEntryCLM_apply, Pi.add_apply, mulVec, dotProduct, transpose_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    have hH_comm : ∑ j : ι, p₀ j * dH w.1 i j = ∑ j : ι, dH w.1 i j * p₀ j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hA_comm : ∑ k : κ, lam₀ k * dA w.1 k i = ∑ k : κ, dA w.1 k i * lam₀ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hH_comm, hA_comm]; ring
  · simp only [qpKKTMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      add_apply, sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      matrixEntryCLM_apply, mulVec, dotProduct, smul_eq_mul, Finset.sum_add_distrib]
    have hA_comm : ∑ j : ι, p₀ j * dA w.1 k j = ∑ j : ι, dA w.1 k j * p₀ j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hA_comm]; ring

private lemma hasStrictFDerivAt_qpKKTMap {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)}
    {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)} {θ₀ : Θ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    {dH : Θ →L[ℝ] Matrix ι ι ℝ} {dg : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix κ ι ℝ} {db : Θ →L[ℝ] (κ → ℝ)}
    (hH : HasStrictFDerivAt H dH θ₀) (hg : HasStrictFDerivAt g dg θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀) :
    HasStrictFDerivAt (qpKKTMap H g A b)
      (qpKKTMapDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db) (θ₀, (p₀, lam₀)) := by
  let u₀ : Θ × ((ι → ℝ) × (κ → ℝ)) := (θ₀, (p₀, lam₀))
  let πθ := ContinuousLinearMap.fst ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let πz := ContinuousLinearMap.snd ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let πp := (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).comp πz
  let πlam := (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)).comp πz
  have hfst : HasStrictFDerivAt Prod.fst πθ u₀ := πθ.hasStrictFDerivAt
  have hπp : ∀ j : ι, HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ u.2.1 j)
      ((ContinuousLinearMap.proj j).comp πp) u₀ :=
    fun j ↦ ((ContinuousLinearMap.proj j).comp πp).hasStrictFDerivAt
  have hπlam : ∀ k : κ, HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ u.2.2 k)
      ((ContinuousLinearMap.proj k).comp πlam) u₀ :=
    fun k ↦ ((ContinuousLinearMap.proj k).comp πlam).hasStrictFDerivAt
  have hHij : ∀ i j : ι, HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ H u.1 i j)
      (((matrixEntryCLM i j).comp dH).comp πθ) u₀ :=
    fun i j ↦ HasStrictFDerivAt.comp u₀ ((matrixEntryCLM i j).hasStrictFDerivAt.comp θ₀ hH) hfst
  have hAkj : ∀ (k : κ) (j : ι), HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ A u.1 k j)
      (((matrixEntryCLM k j).comp dA).comp πθ) u₀ :=
    fun k j ↦ HasStrictFDerivAt.comp u₀ ((matrixEntryCLM k j).hasStrictFDerivAt.comp θ₀ hA) hfst
  have hgi : ∀ i : ι, HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ g u.1 i)
      (((ContinuousLinearMap.proj i).comp dg).comp πθ) u₀ := fun i ↦
    HasStrictFDerivAt.comp u₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasStrictFDerivAt.comp θ₀ hg) hfst
  have hbk : ∀ k : κ, HasStrictFDerivAt (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ b u.1 k)
      (((ContinuousLinearMap.proj k).comp db).comp πθ) u₀ := fun k ↦
    HasStrictFDerivAt.comp u₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).hasStrictFDerivAt.comp θ₀ hb) hfst
  refine HasStrictFDerivAt.prodMk (hasStrictFDerivAt_pi.mpr fun i ↦ ?_)
    (hasStrictFDerivAt_pi.mpr fun k ↦ ?_)
  · have htop := ((hgi i).add (HasStrictFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hHij i j).mul (hπp j))).add (HasStrictFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hAkj k i).mul (hπlam k))
    have hfun : (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦
        g u.1 i + (∑ j : ι, H u.1 i j * u.2.1 j) + ∑ k : κ, A u.1 k i * u.2.2 k) =
        fun u ↦ (qpKKTMap H g A b u).1 i := by ext u; simp [qpKKTMap, mulVec, dotProduct]
    change HasStrictFDerivAt (fun u ↦ (qpKKTMap H g A b u).1 i) _ u₀
    rw [← hfun]; exact htop
  · have hbot := (hπlam k).mul ((HasStrictFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hAkj k j).mul (hπp j)).sub (hbk k))
    have hfun : (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦
        u.2.2 k * ((∑ j : ι, A u.1 k j * u.2.1 j) - b u.1 k)) =
        fun u ↦ (qpKKTMap H g A b u).2 k := by ext u; simp [qpKKTMap, mulVec, dotProduct]
    have hval : ((fun a : Θ × ((ι → ℝ) × (κ → ℝ)) ↦
        ∑ c : ι, ((fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ A u.1 k c) *
          fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ u.2.1 c) a) -
        fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ b u.1 k) u₀ = (A θ₀ *ᵥ p₀) k - b θ₀ k := rfl
    rw [hval] at hbot
    change HasStrictFDerivAt (fun u ↦ (qpKKTMap H g A b u).2 k) _ u₀
    rw [← hfun]; exact hbot

private lemma contDiffAt_qpKKTMap {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)}
    {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)} {θ₀ : Θ} (p₀ : ι → ℝ) (lam₀ : κ → ℝ)
    (hH : ContDiffAt ℝ 1 H θ₀) (hg : ContDiffAt ℝ 1 g θ₀)
    (hA : ContDiffAt ℝ 1 A θ₀) (hb : ContDiffAt ℝ 1 b θ₀) :
    ContDiffAt ℝ 1 (qpKKTMap H g A b) (θ₀, (p₀, lam₀)) := by
  let u₀ : Θ × ((ι → ℝ) × (κ → ℝ)) := (θ₀, (p₀, lam₀))
  let πz := ContinuousLinearMap.snd ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let πp := (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).comp πz
  let πlam := (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)).comp πz
  have hHij : ∀ i j : ι, ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ H u.1 i j) u₀ :=
    fun i j ↦ ((matrixEntryCLM i j).contDiff.contDiffAt.comp θ₀ hH).comp u₀ contDiffAt_fst
  have hAkj : ∀ (k : κ) (j : ι),
      ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ A u.1 k j) u₀ :=
    fun k j ↦ ((matrixEntryCLM k j).contDiff.contDiffAt.comp θ₀ hA).comp u₀ contDiffAt_fst
  have hgi : ∀ i : ι, ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ g u.1 i) u₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt.comp θ₀ hg).comp
      u₀ contDiffAt_fst
  have hbk : ∀ k : κ, ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ b u.1 k) u₀ := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).contDiff.contDiffAt.comp θ₀ hb).comp
      u₀ contDiffAt_fst
  have hπp : ∀ j : ι, ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ u.2.1 j) u₀ :=
    fun j ↦ ((ContinuousLinearMap.proj j).comp πp).contDiff.contDiffAt
  have hπlam : ∀ k : κ, ContDiffAt ℝ 1 (fun u : Θ × ((ι → ℝ) × (κ → ℝ)) ↦ u.2.2 k) u₀ :=
    fun k ↦ ((ContinuousLinearMap.proj k).comp πlam).contDiff.contDiffAt
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i ↦ ?_) (contDiffAt_pi.mpr fun k ↦ ?_)
  · exact ((hgi i).add (ContDiffAt.sum fun j _ ↦ (hHij i j).mul (hπp j))).add
      (ContDiffAt.sum fun k _ ↦ (hAkj k i).mul (hπlam k))
  · exact (hπlam k).mul ((ContDiffAt.sum fun j _ ↦ (hAkj k j).mul (hπp j)).sub (hbk k))

private lemma isInvertible_qpKKTMapDeriv_inr {H₀ : Matrix ι ι ℝ} {g₀ : ι → ℝ}
    {A₀ : Matrix κ ι ℝ} {b₀ : κ → ℝ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    (hnd : IsNondegenerateQPKKT H₀ g₀ A₀ b₀ p₀ lam₀)
    (dH : Θ →L[ℝ] Matrix ι ι ℝ) (dg : Θ →L[ℝ] (ι → ℝ))
    (dA : Θ →L[ℝ] Matrix κ ι ℝ) (db : Θ →L[ℝ] (κ → ℝ)) :
    (qpKKTMapDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db ∘L
      ContinuousLinearMap.inr ℝ Θ ((ι → ℝ) × (κ → ℝ))).IsInvertible := by
  classical
  let L₂ := qpKKTMapDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db ∘L
    ContinuousLinearMap.inr ℝ Θ ((ι → ℝ) × (κ → ℝ))
  have hL₂_eval : ∀ z : (ι → ℝ) × (κ → ℝ),
      Sum.elim (L₂ z).1 (L₂ z).2 = qpKKTMatrix H₀ A₀ b₀ p₀ lam₀ *ᵥ Sum.elim z.1 z.2 := fun z ↦ by
    have hz : L₂ z = qpKKTMapDeriv H₀ A₀ b₀ p₀ lam₀ dH dg dA db (0, z) := rfl
    rw [hz, qpKKTMapDeriv_apply]
    ext (i | k)
    · simp
    · simp [add_comm]
  have hinj : Function.Injective L₂ := fun z₁ z₂ hz ↦ by
    have hmul_eq : qpKKTMatrix H₀ A₀ b₀ p₀ lam₀ *ᵥ Sum.elim z₁.1 z₁.2 =
        qpKKTMatrix H₀ A₀ b₀ p₀ lam₀ *ᵥ Sum.elim z₂.1 z₂.2 := by
      rw [← hL₂_eval z₁, ← hL₂_eval z₂, hz]
    have hsum := mulVec_qpKKTMatrix_injective_of_isNondegenerateQPKKT hnd hmul_eq
    exact Prod.ext (funext fun i ↦ congr_fun hsum (Sum.inl i))
      (funext fun k ↦ congr_fun hsum (Sum.inr k))
  exact ⟨ContinuousLinearEquiv.ofBijective L₂ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), rfl⟩
end KKTMapCalculus

section ParametricSensitivity
variable {Θ ι κ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  [Fintype ι] [Fintype κ]

/-- **Parametric sensitivity and active-set persistence for nondegenerate strictly convex QPs**:
around a nondegenerate KKT point `(p₀, lam₀)` at `θ₀` on any complete real normed parameter space
`Θ`, if `H, g, A, b` are strictly Fréchet differentiable at `θ₀` and `H θ` is symmetric near `θ₀`,
there exist primal-dual solution maps `(pStar, lamStar)` through `(p₀, lam₀)` strictly Fréchet
differentiable at `θ₀` that preserve `qpActiveSet`, remain nondegenerate KKT solutions with
`pStar θ = qpMinimizer (H θ) (g θ) (A θ) (b θ)` near `θ₀`, and satisfy the linearized KKT system. -/
theorem exists_eventually_isNondegenerateQPKKT_and_hasStrictFDerivAt [DecidableEq ι] [DecidableEq κ]
    {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)} {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)}
    {θ₀ : Θ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    {dH : Θ →L[ℝ] Matrix ι ι ℝ} {dg : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix κ ι ℝ} {db : Θ →L[ℝ] (κ → ℝ)}
    (hnd : IsNondegenerateQPKKT (H θ₀) (g θ₀) (A θ₀) (b θ₀) p₀ lam₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsSymm)
    (hH : HasStrictFDerivAt H dH θ₀) (hg : HasStrictFDerivAt g dg θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀) :
    ∃ (pStar : Θ → (ι → ℝ)) (lamStar : Θ → (κ → ℝ))
      (dp : Θ →L[ℝ] (ι → ℝ)) (dlam : Θ →L[ℝ] (κ → ℝ)),
      pStar θ₀ = p₀ ∧ lamStar θ₀ = lam₀ ∧
      HasStrictFDerivAt pStar dp θ₀ ∧ HasStrictFDerivAt lamStar dlam θ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, qpActiveSet (A θ) (b θ) (pStar θ) = qpActiveSet (A θ₀) (b θ₀) p₀ ∧
        IsNondegenerateQPKKT (H θ) (g θ) (A θ) (b θ) (pStar θ) (lamStar θ) ∧
        pStar θ = qpMinimizer (H θ) (g θ) (A θ) (b θ)) ∧
      (∀ v : Θ, qpKKTMatrix (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ *ᵥ Sum.elim (dp v) (dlam v) =
          qpKKTRhs p₀ lam₀ (dH v) (dg v) (dA v) (db v) ∧
        Sum.elim (dp v) (dlam v) =
          (qpKKTMatrix (H θ₀) (A θ₀) (b θ₀) p₀ lam₀)⁻¹ *ᵥ
            qpKKTRhs p₀ lam₀ (dH v) (dg v) (dA v) (db v)) := by
  have hdf := hasStrictFDerivAt_qpKKTMap (p₀ := p₀) (lam₀ := lam₀) hH hg hA hb
  have hif₂ := isInvertible_qpKKTMapDeriv_inr hnd dH dg dA db
  let L₂ := qpKKTMapDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db ∘L
    ContinuousLinearMap.inr ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let L₁ := qpKKTMapDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db ∘L
    ContinuousLinearMap.inl ℝ Θ ((ι → ℝ) × (κ → ℝ))
  let ψ : Θ → (ι → ℝ) × (κ → ℝ) := hdf.implicitFunctionOfProdDomain hif₂
  let Dψ : Θ →L[ℝ] (ι → ℝ) × (κ → ℝ) := -L₂.inverse ∘L L₁
  have hψ_strict : HasStrictFDerivAt ψ Dψ θ₀ :=
    hdf.hasStrictFDerivAt_implicitFunctionOfProdDomain hif₂
  have hψ₀ : ψ θ₀ = (p₀, lam₀) :=
    (hdf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂).self_of_nhds.mp rfl
  have hfu₀ : qpKKTMap H g A b (θ₀, (p₀, lam₀)) = (0, 0) :=
    Prod.ext hnd.isQPKKT.stationarity (funext hnd.isQPKKT.comp_slack)
  have heq_zero : ∀ᶠ θ in 𝓝 θ₀, qpKKTMap H g A b (θ, ψ θ) = (0, 0) :=
    (hdf.eventually_apply_implicitFunctionOfProdDomain hif₂).mono fun _ hθ ↦ hθ.trans hfu₀
  let pStar : Θ → (ι → ℝ) := fun θ ↦ (ψ θ).1
  let lamStar : Θ → (κ → ℝ) := fun θ ↦ (ψ θ).2
  let dp : Θ →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).comp Dψ
  let dlam : Θ →L[ℝ] (κ → ℝ) := (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)).comp Dψ
  have hp₀ : pStar θ₀ = p₀ := congrArg Prod.fst hψ₀
  have hlam₀ : lamStar θ₀ = lam₀ := congrArg Prod.snd hψ₀
  have hdp : HasStrictFDerivAt pStar dp θ₀ := hψ_strict.fst
  have hdlam : HasStrictFDerivAt lamStar dlam θ₀ := hψ_strict.snd
  have hpos_lam : ∀ᶠ θ in 𝓝 θ₀, ∀ j ∈ qpActiveSet (A θ₀) (b θ₀) p₀, 0 < lamStar θ j :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ qpActiveSet (A θ₀) (b θ₀) p₀
      · have hc : ContinuousAt (fun θ ↦ lamStar θ j) θ₀ :=
          (continuous_apply j).continuousAt.comp hdlam.continuousAt
        have hpos₀ : 0 < lamStar θ₀ j := by
          rw [hlam₀]; exact hnd.hasQPStrictComplementarity j hj
        filter_upwards [hc.eventually (Ioi_mem_nhds hpos₀)] with θ hθ _ using hθ
      · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hj
  have hneg_slack : ∀ᶠ θ in 𝓝 θ₀, ∀ j : κ, j ∉ qpActiveSet (A θ₀) (b θ₀) p₀ →
      (A θ *ᵥ pStar θ) j < b θ j :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ qpActiveSet (A θ₀) (b θ₀) p₀
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hdA : DifferentiableAt ℝ (fun θ ↦ (A θ *ᵥ pStar θ) j) θ₀ := by
          have h1 : ∀ i : ι, HasFDerivAt (fun θ ↦ A θ j i) ((matrixEntryCLM j i).comp dA) θ₀ :=
            fun i ↦ (matrixEntryCLM j i).hasFDerivAt.comp θ₀ hA.hasFDerivAt
          have h2 : ∀ i : ι, HasFDerivAt (fun θ ↦ pStar θ i)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp dp) θ₀ :=
            fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp
              θ₀ hdp.hasFDerivAt
          exact ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
            (h1 i).mul (h2 i)).congr_of_eventuallyEq
            (Eventually.of_forall fun θ ↦ rfl)).differentiableAt
        have hc : ContinuousAt (fun θ ↦ (A θ *ᵥ pStar θ) j - b θ j) θ₀ :=
          hdA.continuousAt.sub ((continuous_apply j).continuousAt.comp hb.continuousAt)
        have hlt₀ : (A θ₀ *ᵥ pStar θ₀) j - b θ₀ j < 0 := by
          rw [hp₀]
          exact sub_neg.mpr (lt_of_isQPFeasible_of_notMem_qpActiveSet hnd.isQPKKT.feasible hj)
        filter_upwards [hc.eventually (Iio_mem_nhds hlt₀)] with θ hθ _
        exact sub_neg.mp hθ
  have hposDef_ev := eventually_posDef_of_isSymm hnd.posDef hH.continuousAt hsym
  have hli_ev := eventually_linearIndependent_rows hnd.hasQPActiveLICQ hA.continuousAt
  have hloc : ∀ᶠ θ in 𝓝 θ₀, qpActiveSet (A θ) (b θ) (pStar θ) = qpActiveSet (A θ₀) (b θ₀) p₀ ∧
      IsNondegenerateQPKKT (H θ) (g θ) (A θ) (b θ) (pStar θ) (lamStar θ) ∧
      pStar θ = qpMinimizer (H θ) (g θ) (A θ) (b θ) := by
    filter_upwards [heq_zero, hpos_lam, hneg_slack, hposDef_ev, hli_ev] with θ hzero hpl hns hpd hli
    have hstat : g θ + H θ *ᵥ pStar θ + (A θ)ᵀ *ᵥ lamStar θ = 0 := congrArg Prod.fst hzero
    have hcomp : ∀ j : κ, lamStar θ j * ((A θ *ᵥ pStar θ) j - b θ j) = 0 :=
      fun j ↦ congr_fun (congrArg Prod.snd hzero) j
    have hact_eq : qpActiveSet (A θ) (b θ) (pStar θ) = qpActiveSet (A θ₀) (b θ₀) p₀ := by
      ext j
      refine ⟨fun hj ↦ by_contra fun hj₀ ↦ (hns j hj₀).ne hj, fun hj₀ ↦ ?_⟩
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hcomp j)).resolve_left (hpl j hj₀).ne')
    have hfeas : IsQPFeasible (A θ) (b θ) (pStar θ) := isQPFeasible_iff.mpr fun j ↦ by
      by_cases hj₀ : j ∈ qpActiveSet (A θ₀) (b θ₀) p₀
      · have hj : j ∈ qpActiveSet (A θ) (b θ) (pStar θ) := by rwa [hact_eq]
        exact le_of_eq hj
      · exact (hns j hj₀).le
    have hlam_nn : ∀ j : κ, 0 ≤ lamStar θ j := fun j ↦ by
      by_cases hj₀ : j ∈ qpActiveSet (A θ₀) (b θ₀) p₀
      · exact (hpl j hj₀).le
      · exact le_of_eq ((mul_eq_zero.mp (hcomp j)).resolve_right
          (sub_ne_zero.mpr (hns j hj₀).ne)).symm
    have hkkt : IsQPKKT (H θ) (g θ) (A θ) (b θ) (pStar θ) (lamStar θ) :=
      isQPKKT_iff.mpr ⟨hfeas, hlam_nn, hcomp, hstat⟩
    have hndθ : IsNondegenerateQPKKT (H θ) (g θ) (A θ) (b θ) (pStar θ) (lamStar θ) :=
      isNondegenerateQPKKT_iff.mpr ⟨hpd, hkkt, by rwa [hasQPActiveLICQ_iff, hact_eq],
        by rwa [hasQPStrictComplementarity_iff, hact_eq]⟩
    exact ⟨hact_eq, hndθ, hndθ.eq_qpMinimizer⟩
  refine ⟨pStar, lamStar, dp, dlam, hp₀, hlam₀, hdp, hdlam, hloc, fun v ↦ ?_⟩
  have hlin : L₂ (Dψ v) = -(L₁ v) := by
    have hd : Dψ v = -(L₂.inverse (L₁ v)) := rfl
    rw [hd, map_neg]
    exact neg_inj.mpr ((hif₂.inverse_apply_eq).mp rfl).symm
  have hL₂_v : L₂ (Dψ v) = qpKKTMapDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db
      (0, (dp v, dlam v)) := rfl
  have hL₁_v : L₁ v = qpKKTMapDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db (v, (0, 0)) := rfl
  rw [hL₂_v, hL₁_v, qpKKTMapDeriv_apply, qpKKTMapDeriv_apply] at hlin
  have hmat : qpKKTMatrix (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ *ᵥ Sum.elim (dp v) (dlam v) =
      qpKKTRhs p₀ lam₀ (dH v) (dg v) (dA v) (db v) := by
    ext (i | k)
    · have hi := congr_fun (congrArg Prod.fst hlin) i
      change _ = (-(dg v + dH v *ᵥ p₀ + H θ₀ *ᵥ 0 + (dA v)ᵀ *ᵥ lam₀ + (A θ₀)ᵀ *ᵥ 0)) i at hi
      simp only [map_zero, zero_mulVec, mulVec_zero, transpose_zero, add_zero, zero_add,
        Pi.add_apply, Pi.neg_apply] at hi
      simp only [mulVec_qpKKTMatrix_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, qpKKTRhs_inl, hi]
      ring
    · have hk := congr_fun (congrArg Prod.snd hlin) k
      change ((A θ₀ *ᵥ p₀) k - b θ₀ k) * dlam v k +
          lam₀ k * ((dA 0 *ᵥ p₀) k + (A θ₀ *ᵥ dp v) k - db 0 k) =
        -(((A θ₀ *ᵥ p₀) k - b θ₀ k) * (0 : κ → ℝ) k +
          lam₀ k * ((dA v *ᵥ p₀) k + (A θ₀ *ᵥ 0) k - db v k)) at hk
      simp only [map_zero, zero_mulVec, mulVec_zero, Pi.zero_apply, mul_zero, zero_add, add_zero,
        sub_zero] at hk
      simp only [mulVec_qpKKTMatrix_inr, Sum.elim_comp_inl, Sum.elim_inr, qpKKTRhs_inr]
      linarith
  have hinv : Sum.elim (dp v) (dlam v) =
      (qpKKTMatrix (H θ₀) (A θ₀) (b θ₀) p₀ lam₀)⁻¹ *ᵥ
        qpKKTRhs p₀ lam₀ (dH v) (dg v) (dA v) (db v) := by
    have hmul := congrArg ((qpKKTMatrix (H θ₀) (A θ₀) (b θ₀) p₀ lam₀)⁻¹ *ᵥ ·) hmat
    rwa [mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_qpKKTMatrix_of_isNondegenerateQPKKT hnd),
      one_mulVec] at hmul
  exact ⟨hmat, hinv⟩

/-- **Strict Fréchet differentiability of `qpMinimizer` at a nondegenerate QP KKT point**:
under strict Fréchet differentiability of `(H, g, A, b)` at `θ₀` and local symmetry of `H`,
`θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ)` has strict Fréchet derivative `qpPrimalFDeriv ...`. -/
theorem hasStrictFDerivAt_qpMinimizer_of_isNondegenerateQPKKT [DecidableEq ι] [DecidableEq κ]
    {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)} {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)}
    {θ₀ : Θ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    {dH : Θ →L[ℝ] Matrix ι ι ℝ} {dg : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix κ ι ℝ} {db : Θ →L[ℝ] (κ → ℝ)}
    (hnd : IsNondegenerateQPKKT (H θ₀) (g θ₀) (A θ₀) (b θ₀) p₀ lam₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsSymm)
    (hH : HasStrictFDerivAt H dH θ₀) (hg : HasStrictFDerivAt g dg θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀) :
    HasStrictFDerivAt (fun θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ))
      (qpPrimalFDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db) θ₀ := by
  obtain ⟨pStar, _, dp, dlam, _, _, hdp, _, hloc, hsol⟩ :=
    exists_eventually_isNondegenerateQPKKT_and_hasStrictFDerivAt hnd hsym hH hg hA hb
  have hdp_eq : dp = qpPrimalFDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db := by
    ext v i; change (Sum.elim (dp v) (dlam v)) (Sum.inl i) = _
    rw [(hsol v).2, qpPrimalFDeriv_apply]
  exact hdp_eq ▸ hdp.congr_of_eventuallyEq (hloc.mono fun _ hθ ↦ hθ.2.2)

/-- **Fréchet differentiability of `qpMinimizer` at a nondegenerate QP KKT point**:
under strict Fréchet differentiability of `(H, g, A, b)` at `θ₀` and local symmetry of `H`,
`θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ)` has Fréchet derivative `qpPrimalFDeriv ...`. -/
theorem hasFDerivAt_qpMinimizer_of_isNondegenerateQPKKT [DecidableEq ι] [DecidableEq κ]
    {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)} {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)}
    {θ₀ : Θ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    {dH : Θ →L[ℝ] Matrix ι ι ℝ} {dg : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix κ ι ℝ} {db : Θ →L[ℝ] (κ → ℝ)}
    (hnd : IsNondegenerateQPKKT (H θ₀) (g θ₀) (A θ₀) (b θ₀) p₀ lam₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsSymm)
    (hH : HasStrictFDerivAt H dH θ₀) (hg : HasStrictFDerivAt g dg θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀) :
    HasFDerivAt (fun θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ))
      (qpPrimalFDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀ dH dg dA db) θ₀ :=
  (hasStrictFDerivAt_qpMinimizer_of_isNondegenerateQPKKT hnd hsym hH hg hA hb).hasFDerivAt

/-- **$C^1$ regularity and strict Fréchet derivative of `qpMinimizer` at a nondegenerate KKT
point**: if `H, g, A, b` are `ContDiffAt ℝ 1` at `θ₀`, `H θ` is symmetric near `θ₀`, and
`IsNondegenerateQPKKT (H θ₀) (g θ₀) (A θ₀) (b θ₀) p₀ lam₀` holds, then `qpMinimizer` is
`ContDiffAt ℝ 1` at `θ₀` with strict Fréchet derivative given by `qpPrimalFDeriv`. -/
theorem contDiffAt_one_qpMinimizer_of_isNondegenerateQPKKT [DecidableEq ι] [DecidableEq κ]
    {H : Θ → Matrix ι ι ℝ} {g : Θ → (ι → ℝ)} {A : Θ → Matrix κ ι ℝ} {b : Θ → (κ → ℝ)}
    {θ₀ : Θ} {p₀ : ι → ℝ} {lam₀ : κ → ℝ}
    (hnd : IsNondegenerateQPKKT (H θ₀) (g θ₀) (A θ₀) (b θ₀) p₀ lam₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsSymm)
    (hH : ContDiffAt ℝ 1 H θ₀) (hg : ContDiffAt ℝ 1 g θ₀)
    (hA : ContDiffAt ℝ 1 A θ₀) (hb : ContDiffAt ℝ 1 b θ₀) :
    ContDiffAt ℝ 1 (fun θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ)) θ₀ ∧
      HasStrictFDerivAt (fun θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ))
        (qpPrimalFDeriv (H θ₀) (A θ₀) (b θ₀) p₀ lam₀
          (fderiv ℝ H θ₀) (fderiv ℝ g θ₀) (fderiv ℝ A θ₀) (fderiv ℝ b θ₀)) θ₀ := by
  have hsH := hH.hasStrictFDerivAt_fderiv one_ne_zero
  have hsg := hg.hasStrictFDerivAt_fderiv one_ne_zero
  have hsA := hA.hasStrictFDerivAt_fderiv one_ne_zero
  have hsb := hb.hasStrictFDerivAt_fderiv one_ne_zero
  have hstrict := hasStrictFDerivAt_qpMinimizer_of_isNondegenerateQPKKT hnd hsym hsH hsg hsA hsb
  have hcdf_map := contDiffAt_qpKKTMap p₀ lam₀ hH hg hA hb
  have hdf := hasStrictFDerivAt_qpKKTMap (p₀ := p₀) (lam₀ := lam₀) hsH hsg hsA hsb
  have hif₂ : (fderiv ℝ (qpKKTMap H g A b) (θ₀, (p₀, lam₀)) ∘L
      ContinuousLinearMap.inr ℝ Θ ((ι → ℝ) × (κ → ℝ))).IsInvertible := by
    rw [hdf.hasFDerivAt.fderiv]
    exact isInvertible_qpKKTMapDeriv_inr hnd
      (fderiv ℝ H θ₀) (fderiv ℝ g θ₀) (fderiv ℝ A θ₀) (fderiv ℝ b θ₀)
  have hcdf_imp : ContDiffAt ℝ 1 (hcdf_map.implicitFunction one_ne_zero hif₂) θ₀ :=
    hcdf_map.contDiffAt_implicitFunction one_ne_zero hif₂
  obtain ⟨pStar, lamStar, _, _, hp₀, hlam₀, hdp, hdlam, hloc, _⟩ :=
    exists_eventually_isNondegenerateQPKKT_and_hasStrictFDerivAt hnd hsym hsH hsg hsA hsb
  have hfu₀ : qpKKTMap H g A b (θ₀, (p₀, lam₀)) = (0, 0) :=
    Prod.ext hnd.isQPKKT.stationarity (funext hnd.isQPKKT.comp_slack)
  have htend : Tendsto (fun θ ↦ (θ, (pStar θ, lamStar θ))) (𝓝 θ₀) (𝓝 (θ₀, (p₀, lam₀))) := by
    refine continuousAt_id.tendsto.prodMk_nhds ?_
    rw [← hp₀, ← hlam₀]
    exact hdp.continuousAt.tendsto.prodMk_nhds hdlam.continuousAt.tendsto
  have himp_eq : (fun θ ↦ qpMinimizer (H θ) (g θ) (A θ) (b θ)) =ᶠ[𝓝 θ₀]
      fun θ ↦ (hcdf_map.implicitFunction one_ne_zero hif₂ θ).1 := by
    filter_upwards [htend.eventually
      (hcdf_map.eventually_apply_eq_iff_implicitFunction one_ne_zero hif₂), hloc] with θ hiff hθ
    have hzero : qpKKTMap H g A b (θ, (pStar θ, lamStar θ)) =
        qpKKTMap H g A b (θ₀, (p₀, lam₀)) := by
      rw [hfu₀]; exact Prod.ext hθ.2.1.isQPKKT.stationarity (funext hθ.2.1.isQPKKT.comp_slack)
    exact ((congrArg Prod.fst (hiff.mp hzero)).trans hθ.2.2).symm
  exact ⟨hcdf_imp.fst.congr_of_eventuallyEq himp_eq, hstrict⟩
end ParametricSensitivity

/-! ### 5. Explicit Partial Sensitivity Matrices and Unconstrained Closed Form -/

section PartialSensitivities
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Partial primal sensitivity matrix $S_b \in \mathbb{R}^{\iota \times \kappa}$ with respect to
constraint right-hand side perturbations `db`. -/
noncomputable def qpSensB (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr k) * lam k

theorem qpSensB_def (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : qpSensB H A b p lam =
      Matrix.of fun i k ↦ (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr k) * lam k := rfl

@[simp, grind =] theorem qpSensB_apply (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (i : ι) (k : κ) :
    qpSensB H A b p lam i k = (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr k) * lam k := rfl

/-- Partial primal sensitivity matrix $S_c \in \mathbb{R}^{\iota \times \iota}$ with respect to
linear objective gradient perturbations `dg`. -/
noncomputable def qpSensC (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i r ↦ -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl r))

theorem qpSensC_def (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : qpSensC H A b p lam =
      Matrix.of fun i r ↦ -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl r)) := rfl

@[simp, grind =] theorem qpSensC_apply (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (i r : ι) :
    qpSensC H A b p lam i r = -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl r)) := rfl

/-- Partial primal sensitivity matrix $S_A \in \mathbb{R}^{\iota \times (\iota \times \kappa)}$
with respect to column-stacked constraint matrix perturbations `dA.vec`. -/
noncomputable def qpSensA (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : Matrix ι (ι × κ) ℝ :=
  Matrix.of fun i jk ↦
    -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jk.1) * lam jk.2 +
      (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr jk.2) * lam jk.2 * p jk.1)

theorem qpSensA_def (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : qpSensA H A b p lam = Matrix.of fun i jk ↦
      -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jk.1) * lam jk.2 +
        (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr jk.2) * lam jk.2 * p jk.1) := rfl

@[simp, grind =] theorem qpSensA_apply (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (i : ι) (jk : ι × κ) :
    qpSensA H A b p lam i jk =
      -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jk.1) * lam jk.2 +
        (qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inr jk.2) * lam jk.2 * p jk.1) := rfl

/-- Partial primal sensitivity matrix $S_G \in \mathbb{R}^{\iota \times (\iota \times \iota)}$
with respect to column-stacked Hessian perturbations `dH.vec`. -/
noncomputable def qpSensG (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : Matrix ι (ι × ι) ℝ :=
  Matrix.of fun i jr ↦ -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jr.2) * p jr.1)

theorem qpSensG_def (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ)
    (lam : κ → ℝ) : qpSensG H A b p lam = Matrix.of fun i jr ↦
      -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jr.2) * p jr.1) := rfl

@[simp, grind =] theorem qpSensG_apply (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (i : ι) (jr : ι × ι) :
    qpSensG H A b p lam i jr =
      -((qpKKTMatrix H A b p lam)⁻¹ (Sum.inl i) (Sum.inl jr.2) * p jr.1) := rfl

/-- **Exact additive decomposition of the primal KKT differential**: for any perturbations
`(dH, dg, dA, db)`, the top `ι`-block of `(qpKKTMatrix H A b p lam)⁻¹ *ᵥ qpKKTRhs p lam dH dg dA db`
equals `qpSensB *ᵥ db + qpSensC *ᵥ dg + qpSensA *ᵥ dA.vec + qpSensG *ᵥ dH.vec`. -/
theorem primal_qpKKTSolution_eq_sum_sens (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (lam : κ → ℝ) (dH : Matrix ι ι ℝ) (dg : ι → ℝ) (dA : Matrix κ ι ℝ)
    (db : κ → ℝ) :
    (fun i ↦ ((qpKKTMatrix H A b p lam)⁻¹ *ᵥ qpKKTRhs p lam dH dg dA db) (Sum.inl i)) =
      qpSensB H A b p lam *ᵥ db + qpSensC H A b p lam *ᵥ dg +
        qpSensA H A b p lam *ᵥ dA.vec + qpSensG H A b p lam *ᵥ dH.vec := by
  let M := (qpKKTMatrix H A b p lam)⁻¹
  ext i
  simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    qpKKTRhs_inl, qpKKTRhs_inr, qpSensB_apply, qpSensC_apply, qpSensA_apply, qpSensG_apply,
    Matrix.vec, transpose_apply]
  have h1 : (∑ r : ι, M (Sum.inl i) (Sum.inl r) *
      -((∑ j : ι, dH r j * p j) + dg r + ∑ k : κ, dA k r * lam k)) =
      (∑ r : ι, -(M (Sum.inl i) (Sum.inl r)) * dg r) +
      (∑ j : ι, ∑ k : κ, -(M (Sum.inl i) (Sum.inl j) * lam k) * dA k j) +
      (∑ j : ι, ∑ r : ι, -(M (Sum.inl i) (Sum.inl r) * p j) * dH r j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j r ↦ -(M (Sum.inl i) (Sum.inl r) * p j) * dH r j),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr1 : M (Sum.inl i) (Sum.inl r) *
        -((∑ j : ι, dH r j * p j) + dg r + ∑ k : κ, dA k r * lam k) =
        -(M (Sum.inl i) (Sum.inl r)) * dg r -
          M (Sum.inl i) (Sum.inl r) * (∑ k : κ, dA k r * lam k) -
          M (Sum.inl i) (Sum.inl r) * (∑ j : ι, dH r j * p j) := by ring
    rw [hr1, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun _ _ ↦ by ring)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : (∑ k : κ, M (Sum.inl i) (Sum.inr k) *
      -(lam k * ((∑ j : ι, dA k j * p j) - db k))) =
      (∑ k : κ, M (Sum.inl i) (Sum.inr k) * lam k * db k) +
      (∑ j : ι, ∑ k : κ, -(M (Sum.inl i) (Sum.inr k) * lam k * p j) * dA k j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ -(M (Sum.inl i) (Sum.inr k) * lam k * p j) * dA k j),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : M (Sum.inl i) (Sum.inr k) * -(lam k * ((∑ j : ι, dA k j * p j) - db k)) =
        M (Sum.inl i) (Sum.inr k) * lam k * db k -
          (M (Sum.inl i) (Sum.inr k) * lam k) * ∑ j : ι, dA k j * p j := by ring
    rw [hk1, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ j : ι, ∑ k : κ,
      -(M (Sum.inl i) (Sum.inl j) * lam k + M (Sum.inl i) (Sum.inr k) * lam k * p j) * dA k j) =
      (∑ j : ι, ∑ k : κ, -(M (Sum.inl i) (Sum.inl j) * lam k) * dA k j) +
      (∑ j : ι, ∑ k : κ, -(M (Sum.inl i) (Sum.inr k) * lam k * p j) * dA k j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ r : ι, M (Sum.inl i) (Sum.inl r) *
      -((∑ j : ι, dH r j * p j) + dg r + ∑ k : κ, dA k r * lam k)) +
    (∑ k : κ, M (Sum.inl i) (Sum.inr k) *
      -(lam k * ((∑ j : ι, dA k j * p j) - db k))) = _
  rw [h1, h2, h3]; ring

@[simp, grind =] theorem qpSensB_zero_lam (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) : qpSensB H A b p 0 = 0 := by ext i k; simp

@[simp, grind =] theorem qpSensA_zero_lam (H : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (p : ι → ℝ) : qpSensA H A b p 0 = 0 := by ext i jk; simp

/-- In the strictly-inactive / unconstrained regime (`IsNondegenerateQPKKT H g A b p 0`),
`qpSensC H A b p 0 = -H⁻¹`. -/
theorem qpSensC_eq_neg_inv_of_isNondegenerateQPKKT_zero {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} (hnd : IsNondegenerateQPKKT H g A b p 0) :
    qpSensC H A b p 0 = -H⁻¹ := by
  have hemp :=
    qpActiveSet_eq_empty_of_hasQPStrictComplementarity_zero hnd.hasQPStrictComplementarity
  have hH_det : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hnd.posDef.isUnit
  let D : Matrix κ κ ℝ := Matrix.diagonal (A *ᵥ p - b)
  let Dinv : Matrix κ κ ℝ := Matrix.diagonal fun k ↦ ((A *ᵥ p) k - b k)⁻¹
  have hDDinv : D * Dinv = 1 := by
    dsimp only [D, Dinv]; rw [diagonal_mul_diagonal]
    ext k j
    by_cases hkj : k = j
    · subst hkj
      have hk : k ∉ qpActiveSet A b p := by simp [hemp]
      simp [diagonal_apply_eq, mul_inv_cancel₀ (sub_ne_zero.mpr hk)]
    · simp [diagonal_apply_ne _ hkj, Matrix.one_apply_ne hkj]
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks H⁻¹ (-(H⁻¹ * Aᵀ * Dinv)) 0 Dinv
  have hmul : qpKKTMatrix H A b p 0 * P = 1 := by
    have hd0 : Matrix.diagonal (0 : κ → ℝ) = 0 := diagonal_zero
    have hK0 : qpKKTMatrix H A b p 0 = Matrix.fromBlocks H Aᵀ 0 D := by
      rw [qpKKTMatrix_def, hd0, Matrix.zero_mul]
    rw [hK0]; dsimp only [P]; rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have htr : H * -(H⁻¹ * Aᵀ * Dinv) + Aᵀ * Dinv = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv H hH_det, Matrix.one_mul, neg_add_cancel]
    rw [Matrix.mul_nonsing_inv H hH_det, htr, hDDinv, fromBlocks_one]
  have hinv_eq : (qpKKTMatrix H A b p 0)⁻¹ = P := by
    have h := congrArg ((qpKKTMatrix H A b p 0)⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_det_qpKKTMatrix_of_isNondegenerateQPKKT hnd),
      Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  ext i r; simp [qpSensC_apply, hinv_eq, P]

/-- In the strictly-inactive / unconstrained regime (`IsNondegenerateQPKKT H g A b p 0`), the
primal KKT differential reduces to `-(H⁻¹ *ᵥ (dH *ᵥ p + dg))`. -/
theorem primal_qpKKTSolution_eq_of_isNondegenerateQPKKT_zero {H : Matrix ι ι ℝ} {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {p : ι → ℝ} (hnd : IsNondegenerateQPKKT H g A b p 0)
    (dH : Matrix ι ι ℝ) (dg : ι → ℝ) (dA : Matrix κ ι ℝ) (db : κ → ℝ) :
    (fun i ↦ ((qpKKTMatrix H A b p 0)⁻¹ *ᵥ qpKKTRhs p 0 dH dg dA db) (Sum.inl i)) =
      -(H⁻¹ *ᵥ (dH *ᵥ p + dg)) := by
  rw [primal_qpKKTSolution_eq_sum_sens, qpSensB_zero_lam, qpSensA_zero_lam,
    qpSensC_eq_neg_inv_of_isNondegenerateQPKKT_zero hnd]
  simp only [zero_mulVec, zero_add, add_zero]
  ext i
  have hC := congr_fun (congr_fun (qpSensC_eq_neg_inv_of_isNondegenerateQPKKT_zero hnd) i)
  simp only [Pi.add_apply, Pi.neg_apply, neg_mulVec, mulVec_add, mulVec, dotProduct,
    Fintype.sum_prod_type, qpSensG_apply, Matrix.vec]
  have hG : (∑ j : ι, ∑ r : ι,
      -((qpKKTMatrix H A b p 0)⁻¹ (Sum.inl i) (Sum.inl r) * p j) * dH r j) =
      -(∑ r : ι, H⁻¹ i r * ∑ j : ι, dH r j * p j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : (qpKKTMatrix H A b p 0)⁻¹ (Sum.inl i) (Sum.inl r) = H⁻¹ i r := by
      have := hC r; simp only [qpSensC_apply, Matrix.neg_apply, neg_inj] at this; exact this
    rw [hr, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hG]; ring
end PartialSensitivities

/-! ### 6. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

private def sensHessianFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def sensConstraintFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0

private lemma sensHessianFin2_posDef : sensHessianFin2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sensHessianFin2, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (sensHessianFin2 *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [sensHessianFin2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simpa [dotProduct, Fin.sum_univ_one] using mul_self_pos.mpr hx0

/-- **Positive witness (`Fin 2` coupled active nondegenerate QP sensitivity)**: for
$H = \begin{psmallmatrix} 2 & 1 \\ 1 & 2 \end{psmallmatrix}$, $g = (-6, -6)$, constraints
$w_0 + w_1 \le \theta$ and $w_0 \le 5$, at $\theta_0 = 2$ the KKT pair $p_0 = (1, 1)$,
$\lambda_0 = (3, 0)$ satisfies `IsNondegenerateQPKKT`, `qpKKTMatrix` is a unit, and
`θ ↦ qpMinimizer H g A (b θ)` has Fréchet derivative `d ↦ (d / 2, d / 2)` at $\theta_0 = 2$. -/
theorem exists_active_nondegenerate_qp_sensitivity_fin2 :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (b : ℝ → Fin 2 → ℝ)
      (p₀ lam₀ : Fin 2 → ℝ) (dp : ℝ →L[ℝ] (Fin 2 → ℝ)),
      (0 : Fin 2) ∈ qpActiveSet A (b 2) p₀ ∧ (1 : Fin 2) ∉ qpActiveSet A (b 2) p₀ ∧
      IsNondegenerateQPKKT H g A (b 2) p₀ lam₀ ∧ IsUnit (qpKKTMatrix H A (b 2) p₀ lam₀) ∧
      HasFDerivAt (fun θ : ℝ ↦ qpMinimizer H g A (b θ)) dp 2 ∧ dp 1 = fun _ ↦ (1 / 2 : ℝ) := by
  let H := sensHessianFin2; let A := sensConstraintFin2
  let g : Fin 2 → ℝ := fun _ ↦ -6; let b : ℝ → Fin 2 → ℝ := fun θ i ↦ if i = 0 then θ else 5
  let p₀ : Fin 2 → ℝ := fun _ ↦ 1; let lam₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  have hH : H.PosDef := sensHessianFin2_posDef
  have hfeas : IsQPFeasible A (b 2) p₀ := isQPFeasible_iff.mpr fun i ↦ by
    fin_cases i <;> simp [A, sensConstraintFin2, b, p₀, mulVec, dotProduct]
  have hkkt : IsQPKKT H g A (b 2) p₀ lam₀ := isQPKKT_iff.mpr
    ⟨hfeas, fun i ↦ by fin_cases i <;> simp [lam₀],
      fun i ↦ by fin_cases i <;> simp [A, sensConstraintFin2, b, p₀, lam₀, mulVec, dotProduct],
      by ext i; fin_cases i <;>
          simp [H, sensHessianFin2, A, sensConstraintFin2, g, p₀, lam₀, mulVec, dotProduct] <;>
          norm_num⟩
  have hact0 : (0 : Fin 2) ∈ qpActiveSet A (b 2) p₀ := by
    simp [A, sensConstraintFin2, b, p₀, mulVec, dotProduct]
  have hnact1 : (1 : Fin 2) ∉ qpActiveSet A (b 2) p₀ := by
    simp [A, sensConstraintFin2, b, p₀, mulVec, dotProduct]
  have hlicq : HasQPActiveLICQ A (b 2) p₀ := by
    rw [hasQPActiveLICQ_iff_forall_transpose_mulVec]; intro v hzero hv
    have hv1 : v 1 = 0 := hzero 1 hnact1
    have hv0 : v 0 = 0 := by
      simpa [A, sensConstraintFin2, mulVec, dotProduct, Fin.sum_univ_two, hv1] using congr_fun hv 0
    ext i; fin_cases i <;> simp [hv0, hv1]
  have hsc : HasQPStrictComplementarity A (b 2) p₀ lam₀ := fun i hi ↦ by
    fin_cases i
    · simp [lam₀]
    · exact absurd hi hnact1
  have hnd : IsNondegenerateQPKKT H g A (b 2) p₀ lam₀ :=
    isNondegenerateQPKKT_iff.mpr ⟨hH, hkkt, hlicq, hsc⟩
  let db : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
  have hb_strict : HasStrictFDerivAt b db 2 := hasStrictFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hasStrictFDerivAt_id 2
    · exact hasStrictFDerivAt_const (5 : ℝ) (2 : ℝ)
  have hsym : ∀ᶠ _ : ℝ in 𝓝 (2 : ℝ), H.IsSymm := Eventually.of_forall fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, sensHessianFin2]
  let dp := qpPrimalFDeriv H A (b 2) p₀ lam₀ 0 0 0 db
  have hfderiv : HasFDerivAt (fun θ : ℝ ↦ qpMinimizer H g A (b θ)) dp 2 :=
    hasFDerivAt_qpMinimizer_of_isNondegenerateQPKKT hnd hsym
      (hasStrictFDerivAt_const H 2) (hasStrictFDerivAt_const g 2)
      (hasStrictFDerivAt_const A 2) hb_strict
  have hdp1 : dp 1 = fun _ ↦ (1 / 2 : ℝ) := by
    have hsol_eq : qpKKTMatrix H A (b 2) p₀ lam₀ *ᵥ
        Sum.elim (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-(3 / 2 : ℝ), 0] =
        qpKKTRhs p₀ lam₀ 0 0 0 (db 1) := by
      ext (i | j)
      · rw [mulVec_qpKKTMatrix_inl, qpKKTRhs_inl]
        fin_cases i <;>
          simp [H, sensHessianFin2, A, sensConstraintFin2, p₀, lam₀, mulVec, dotProduct,
            Fin.sum_univ_two] <;> norm_num
      · rw [mulVec_qpKKTMatrix_inr, qpKKTRhs_inr]
        fin_cases j <;> simp [A, sensConstraintFin2, b, p₀, lam₀, db, mulVec, dotProduct]
    have hinv_eq : Sum.elim (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-(3 / 2 : ℝ), 0] =
        (qpKKTMatrix H A (b 2) p₀ lam₀)⁻¹ *ᵥ qpKKTRhs p₀ lam₀ 0 0 0 (db 1) := by
      have hmul := congrArg ((qpKKTMatrix H A (b 2) p₀ lam₀)⁻¹ *ᵥ ·) hsol_eq
      rwa [mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_det_qpKKTMatrix_of_isNondegenerateQPKKT hnd),
        one_mulVec] at hmul
    ext i; rw [qpPrimalFDeriv_apply]; simpa using (congr_fun hinv_eq (Sum.inl i)).symm
  exact ⟨H, A, g, b, p₀, lam₀, dp, hact0, hnact1, hnd,
    isUnit_qpKKTMatrix_of_isNondegenerateQPKKT hnd, hfderiv, hdp1⟩

/-- **Sharpness witness for strict complementarity (`Fin 1` weakly active kink)**: for
$\min \tfrac{1}{2} w_0^2$ subject to $w_0 \le \theta$, at $\theta = 0$ the primal-dual pair
$(0, 0)$ satisfies `H.PosDef`, `IsQPKKT`, and `HasQPActiveLICQ` while failing
`HasQPStrictComplementarity`, and $\theta \mapsto \mathrm{qpMinimizer}(\theta)_0 = \min(\theta, 0)$
is not differentiable at $\theta = 0$. -/
theorem not_differentiableAt_qpMinimizer_weakly_active :
    ∃ (H A : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ) (b : ℝ → Fin 1 → ℝ),
      H.PosDef ∧ IsQPKKT H g A (b 0) 0 0 ∧ HasQPActiveLICQ A (b 0) 0 ∧
      ¬ HasQPStrictComplementarity A (b 0) 0 0 ∧
      (∀ θ : ℝ, qpMinimizer H g A (b θ) 0 = min θ 0) ∧
      ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ qpMinimizer H g A (b θ) 0) 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let g : Fin 1 → ℝ := 0; let b : ℝ → Fin 1 → ℝ := fun θ _ ↦ θ
  have hH : H.PosDef := posDef_one_fin1
  have hkkt0 : IsQPKKT H g A (b 0) 0 0 := isQPKKT_iff.mpr
    ⟨isQPFeasible_iff.mpr fun _ ↦ by simp [A, b], fun _ ↦ le_rfl,
      fun _ ↦ by simp, by simp [g]⟩
  have hlicq : HasQPActiveLICQ A (b 0) 0 := by
    rw [hasQPActiveLICQ_iff_forall_transpose_mulVec]; intro v _ hv
    ext i; fin_cases i; simpa [A] using congr_fun hv 0
  have hnsc : ¬ HasQPStrictComplementarity A (b 0) 0 0 := fun hsc ↦
    lt_irrefl (0 : ℝ) (hsc 0 (by simp [A, b]))
  have hmin_val : ∀ θ : ℝ, qpMinimizer H g A (b θ) 0 = min θ 0 := fun θ ↦ by
    let pθ : Fin 1 → ℝ := fun _ ↦ min θ 0
    have hpθ_opt : IsQPPrimalOpt H g A (b θ) pθ := isQPPrimalOpt_iff.mpr
      ⟨isQPFeasible_iff.mpr fun i ↦ by fin_cases i; simp [A, b, pθ],
        fun q hq ↦ by
          have hq0 : q 0 ≤ θ := by simpa [A, b] using isQPFeasible_iff.mp hq 0
          have hp_val : qpObj H g pθ = (1 / 2 : ℝ) * (min θ 0 * min θ 0) := by
            simp [H, g, pθ, qpObj_zero_grad, dotProduct]
          have hq_val : qpObj H g q = (1 / 2 : ℝ) * (q 0 * q 0) := by
            simp [H, g, qpObj_zero_grad, dotProduct]
          rw [hp_val, hq_val]
          rcases le_total θ 0 with hθ | hθ
          · rw [min_eq_left hθ]; nlinarith [hq0]
          · rw [min_eq_right hθ]; nlinarith [mul_self_nonneg (q 0)]⟩
    exact (congr_fun (eq_qpMinimizer_of_isQPPrimalOpt hH hpθ_opt) 0).symm
  have hndiff : ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ qpMinimizer H g A (b θ) 0) 0 := by
    simp only [hmin_val]; intro hd
    have hderiv := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ inv_pos.mpr (by positivity)
    have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds), Eventually.of_forall fun n ↦ (hu_pos n).ne'⟩
    have hnu_tend : Tendsto (fun n ↦ -u n) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hu_tend).1.neg,
        Eventually.of_forall fun n ↦ neg_ne_zero.mpr (hu_pos n).ne'⟩
    have hlim_pos : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (deriv (fun θ : ℝ ↦ min θ 0) 0)) :=
      (hderiv.comp hu_tend).congr fun n ↦ by
        change (u n)⁻¹ • (min (0 + u n) 0 - min 0 0) = 0; simp [min_eq_right (hu_pos n).le]
    have hlim_neg : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (deriv (fun θ : ℝ ↦ min θ 0) 0)) :=
      (hderiv.comp hnu_tend).congr fun n ↦ by
        change (-u n)⁻¹ • (min (0 + -u n) 0 - min 0 0) = 1
        rw [zero_add, min_self, sub_zero, min_eq_left (neg_nonpos.mpr (hu_pos n).le), smul_eq_mul]
        exact inv_mul_cancel₀ (neg_ne_zero.mpr (hu_pos n).ne')
    linarith [tendsto_nhds_unique hlim_pos tendsto_const_nhds,
      tendsto_nhds_unique hlim_neg tendsto_const_nhds]
  exact ⟨H, A, g, b, hH, hkkt0, hlicq, hnsc, hmin_val, hndiff⟩

/-- **Sharpness witness for active LICQ (duplicate active constraint)**: for
$\min (-2 w_0 + \tfrac{1}{2} w_0^2)$ subject to duplicate inequalities $w_0 \le 0$ and $w_0 \le 0$,
at $p = 0$ and $\lambda = (1, 1)$ both `H.PosDef`, `IsQPKKT`, and `HasQPStrictComplementarity`
hold, while `HasQPActiveLICQ` fails, KKT multipliers are non-unique (`(2, 0)` is also a KKT
multiplier), and `(qpKKTMatrix H A b p lam).det = 0`. -/
theorem det_qpKKTMatrix_eq_zero_of_duplicate_active :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (b : Fin 2 → ℝ) (p : Fin 1 → ℝ) (lam lam' : Fin 2 → ℝ),
      H.PosDef ∧ IsQPKKT H g A b p lam ∧ IsQPKKT H g A b p lam' ∧ lam ≠ lam' ∧
      HasQPStrictComplementarity A b p lam ∧ ¬ HasQPActiveLICQ A b p ∧
      (qpKKTMatrix H A b p lam).det = 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let g : Fin 1 → ℝ := fun _ ↦ -2
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 2 → ℝ := 0; let p : Fin 1 → ℝ := 0
  let lam : Fin 2 → ℝ := fun _ ↦ 1; let lam' : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hH : H.PosDef := posDef_one_fin1
  have hkkt : IsQPKKT H g A b p lam := isQPKKT_iff.mpr
    ⟨isQPFeasible_iff.mpr fun _ ↦ by simp [p, b], fun _ ↦ zero_le_one,
      fun _ ↦ by simp [p, b], by ext i; fin_cases i; simp [H, g, A, p, lam, mulVec, dotProduct]⟩
  have hkkt' : IsQPKKT H g A b p lam' := isQPKKT_iff.mpr
    ⟨isQPFeasible_iff.mpr fun _ ↦ by simp [p, b], fun i ↦ by fin_cases i <;> simp [lam'],
      fun _ ↦ by simp [p, b], by ext i; fin_cases i; simp [H, g, A, p, lam', mulVec, dotProduct]⟩
  have hne_lam : lam ≠ lam' := fun h ↦ by have h0 := congr_fun h 0; simp [lam, lam'] at h0
  have hsc : HasQPStrictComplementarity A b p lam := fun _ _ ↦ zero_lt_one
  have hnlicq : ¬ HasQPActiveLICQ A b p := fun hlicq ↦
    hne_lam (hkkt.unique_lam_of_hasQPActiveLICQ hkkt' hlicq)
  have hdet0 : (qpKKTMatrix H A b p lam).det = 0 := by
    by_contra hne0
    have hinj := (qpKKTMatrix H A b p lam).mulVec_injective_iff_isUnit.mpr
      ((qpKKTMatrix H A b p lam).isUnit_iff_isUnit_det.mpr (IsUnit.mk0 _ hne0))
    let z : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, -1]
    have hz_mul : qpKKTMatrix H A b p lam *ᵥ z = qpKKTMatrix H A b p lam *ᵥ 0 := by
      rw [mulVec_zero]; ext (i | j)
      · rw [mulVec_qpKKTMatrix_inl]; fin_cases i; simp [z, A, mulVec, dotProduct]
      · rw [mulVec_qpKKTMatrix_inr]; fin_cases j <;> simp [z, p, b]
    have h1 : z (Sum.inr 0) = 0 := congr_fun (hinj hz_mul) (Sum.inr 0)
    simp [z] at h1
  exact ⟨H, g, A, b, p, lam, lam', hH, hkkt, hkkt', hne_lam, hsc, hnlicq, hdet0⟩

end Witnesses

end Optimization
