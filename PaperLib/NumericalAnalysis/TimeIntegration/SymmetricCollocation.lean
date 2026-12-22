module

public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Topology.Algebra.Polynomial

/-!
# Symmetric Gauss–Legendre Collocation and Forward–Backward Reversibility

Reflection symmetry of shifted Legendre polynomials, Gauss–Legendre unit nodes, Lagrange basis
polynomials, and Gauss–Legendre collocation Butcher tableaus under stage reversal `Fin.rev`;
reflection-symmetric and backward collocation tableaus; forward and backward collocation steps
on real normed and Banach spaces; exact forward–backward reversibility; Banach contraction
solvability; and single-cell stage and superconvergent endpoint error bounds (standard Lean axioms).

## References

* Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, *High-order fully well-balanced
  numerical methods for one-dimensional blood flow with discontinuous properties, friction and
  gravity*, arXiv:2508.20638 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Topology Pointwise

/-! ### Reflection Symmetry of Shifted Legendre Polynomials and Gauss–Legendre Nodes -/

namespace Quadrature

/-- Reflection symmetry `P_n(1 - x) = (-1)^n * P_n(x)` for shifted Legendre polynomials. -/
theorem shiftedLegendreReal_eval_one_sub (n : ℕ) (x : ℝ) :
    (shiftedLegendreReal n).eval (1 - x) = (-1 : ℝ) ^ n * (shiftedLegendreReal n).eval x := by
  have hsym := Polynomial.shiftedLegendre_eval_symm (R := ℝ) n (1 - x)
  have hcast : ∀ y : ℝ,
      Polynomial.aeval y (Polynomial.shiftedLegendre n) = (shiftedLegendreReal n).eval y :=
    fun y ↦ by rw [shiftedLegendreReal_def, Polynomial.aeval_def, Polynomial.eval_map]; congr 1
  rw [hcast (1 - x), sub_sub_cancel, hcast x] at hsym; simpa using hsym

/-- Reflection symmetry of `(M + 1)`-point Gauss–Legendre unit nodes: `ξ_{rev j} = 1 - ξ_j`. -/
@[simp, grind =]
theorem gaussLegendreUnitNodes_rev_eq (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreUnitNodes M (Fin.rev j) = 1 - gaussLegendreUnitNodes M j := by
  let ξ := gaussLegendreUnitNodes M; let η : Fin (M + 1) → ℝ := fun k ↦ 1 - ξ (Fin.rev k)
  have hmono : StrictMono η := fun _ _ hab ↦
    sub_lt_sub_left ((strictMono_gaussLegendreUnitNodes M) (Fin.rev_lt_rev.mpr hab)) 1
  have hroot : ∀ k : Fin (M + 1), (shiftedLegendreReal (M + 1)).eval (η k) = 0 := fun k ↦ by
    dsimp only [η]
    rw [shiftedLegendreReal_eval_one_sub, eval_shiftedLegendreReal_gaussLegendreUnitNodes, mul_zero]
  have hrev := congrFun (eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot) (Fin.rev j)
  dsimp only [η, ξ] at hrev; rw [Fin.rev_rev] at hrev; exact hrev.symm

private lemma lagrangeBasis_eval_one_sub_of_rev {s : ℕ} {ξ : Fin s → ℝ}
    (hrev : ∀ j : Fin s, ξ (Fin.rev j) = 1 - ξ j) (r : Fin s) (τ : ℝ) :
    (Lagrange.basis Finset.univ ξ (Fin.rev r)).eval (1 - τ) =
      (Lagrange.basis Finset.univ ξ r).eval τ := by
  simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine (Finset.prod_bij (fun k _ ↦ Fin.rev k)
    (fun k hk ↦ Finset.mem_erase.mpr
      ⟨Fin.rev_inj.ne.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩)
    (fun _ _ _ _ hab ↦ Fin.rev_inj.mp hab)
    (fun j hj ↦ ⟨Fin.rev j, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (by rw [← Fin.rev_rev j, h]),
        Finset.mem_univ _⟩, Fin.rev_rev j⟩)
    (fun k _ ↦ ?_)).symm
  rw [hrev r, hrev k]
  have h1 : (1 - ξ r) - (1 - ξ k) = -(ξ r - ξ k) := by ring
  have h2 : (1 - τ) - (1 - ξ k) = -(τ - ξ k) := by ring
  rw [h1, h2, inv_neg, neg_mul_neg]

/-- Reflection symmetry of Gauss–Legendre Lagrange basis: `ℓ_{Fin.rev r}(1 - τ) = ℓ_r(τ)`. -/
theorem lagrangeBasis_gaussLegendreUnitNodes_eval_one_sub (M : ℕ) (r : Fin (M + 1)) (τ : ℝ) :
    (Lagrange.basis Finset.univ (gaussLegendreUnitNodes M) (Fin.rev r)).eval (1 - τ) =
      (Lagrange.basis Finset.univ (gaussLegendreUnitNodes M) r).eval τ :=
  lagrangeBasis_eval_one_sub_of_rev (gaussLegendreUnitNodes_rev_eq M) r τ

end Quadrature

/-! ### Reflection-Symmetric Butcher Tableaus and Backward Collocation Tableaus -/

namespace ButcherTableau

/-- Symmetry of Gauss–Legendre collocation quadrature weights: `b_{rev r} = b_r`. -/
@[grind =]
theorem gaussCollocation_weights_rev (M : ℕ) (r : Fin (M + 1)) :
    (gaussCollocation M).weights (Fin.rev r) = (gaussCollocation M).weights r := by
  rw [gaussCollocation_weights_apply, gaussCollocation_weights_apply]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun τ ↦ (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes M)
      (Fin.rev r)).eval τ) 1
  simp only [sub_self, sub_zero] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun τ _ ↦
    Quadrature.lagrangeBasis_gaussLegendreUnitNodes_eval_one_sub M r τ

/-- Reversibility Butcher identity: `a_{mr} + a_{Fin.rev m, Fin.rev r} = b_r`. -/
theorem gaussCollocation_matrix_add_rev (M : ℕ) (m r : Fin (M + 1)) :
    (gaussCollocation M).matrix m r +
        (gaussCollocation M).matrix (Fin.rev m) (Fin.rev r) =
      (gaussCollocation M).weights r := by
  let ξ := Quadrature.gaussLegendreUnitNodes M; let ℓ := Lagrange.basis Finset.univ ξ
  have hrev_int : (gaussCollocation M).matrix (Fin.rev m) (Fin.rev r) =
      ∫ u in ξ m..1, (ℓ r).eval u := by
    rw [gaussCollocation_matrix_apply, Quadrature.gaussLegendreUnitNodes_rev_eq M m]
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 - ξ m)
      (fun u ↦ (ℓ r).eval u) 1
    simp only [sub_sub_cancel, sub_zero] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simpa [sub_sub_cancel] using
        Quadrature.lagrangeBasis_gaussLegendreUnitNodes_eval_one_sub M r (1 - u)
  rw [gaussCollocation_matrix_apply, hrev_int, gaussCollocation_weights_apply]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((ℓ r).continuous.intervalIntegrable 0 (ξ m)) ((ℓ r).continuous.intervalIntegrable (ξ m) 1)

/-- Reflection symmetry of a Butcher tableau under stage reversal `Fin.rev`. -/
@[expose] def IsReflectionSymmetric {s : ℕ} (T : ButcherTableau s) : Prop :=
  (∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) ∧
    (∀ m : Fin s, T.weights (Fin.rev m) = T.weights m) ∧
    (∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)

lemma isReflectionSymmetric_def {s : ℕ} (T : ButcherTableau s) : T.IsReflectionSymmetric =
    ((∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) ∧
      (∀ m : Fin s, T.weights (Fin.rev m) = T.weights m) ∧
      (∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)) := rfl

@[simp, grind =] lemma isReflectionSymmetric_iff {s : ℕ} {T : ButcherTableau s} :
    T.IsReflectionSymmetric ↔
      (∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) ∧
        (∀ m : Fin s, T.weights (Fin.rev m) = T.weights m) ∧
        (∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j) := Iff.rfl

/-- Every `(M + 1)`-stage Gauss–Legendre collocation tableau is reflection-symmetric. -/
theorem gaussCollocation_isReflectionSymmetric (M : ℕ) :
    (gaussCollocation M).IsReflectionSymmetric :=
  ⟨Quadrature.gaussLegendreUnitNodes_rev_eq M, gaussCollocation_weights_rev M,
    gaussCollocation_matrix_add_rev M⟩

/-- The `1`-stage Implicit Midpoint Butcher tableau is reflection-symmetric. -/
theorem implicitMidpointTableau_isReflectionSymmetric :
    implicitMidpointTableau.IsReflectionSymmetric :=
  ⟨fun m ↦ by simp; norm_num, fun m ↦ by simp, fun m j ↦ by simp; norm_num⟩

/-- The `2`-stage Gauss–Legendre Butcher tableau is reflection-symmetric. -/
theorem gaussLegendreTwoTableau_isReflectionSymmetric :
    gaussLegendreTwoTableau.IsReflectionSymmetric := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m j ↦ ?_⟩
  · fin_cases m <;> simp <;> ring
  · fin_cases m <;> simp
  · fin_cases m <;> fin_cases j <;> simp <;> ring

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The `2`-stage Gauss–Legendre collocation tableau (`M = 1`) equals `gaussLegendreTwoTableau`. -/
theorem gaussCollocation_one_eq_gaussLegendreTwoTableau :
    gaussCollocation 1 = gaussLegendreTwoTableau := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hweights : (gaussCollocation 1).weights = gaussLegendreTwoTableau.weights := by
    ext j; rw [gaussCollocation_weights_eq_gaussLegendreUnitRule]; fin_cases j
    · exact Quadrature.gaussLegendreUnitRule_one_weights_zero
    · exact Quadrature.gaussLegendreUnitRule_one_weights_one
  have hnodes : (gaussCollocation 1).nodes = gaussLegendreTwoTableau.nodes := by
    ext j; rw [gaussCollocation_nodes_apply]; fin_cases j
    · change Quadrature.gaussLegendreUnitNodes 1 0 = gaussLegendreTwoTableau.nodes 0
      rw [Quadrature.gaussLegendreUnitNodes_one_zero, gaussLegendreTwoTableau_nodes_zero]
      field_simp [hpos.ne']; nlinarith [sq_sqrt_three]
    · change Quadrature.gaussLegendreUnitNodes 1 1 = gaussLegendreTwoTableau.nodes 1
      rw [Quadrature.gaussLegendreUnitNodes_one_one, gaussLegendreTwoTableau_nodes_one]
      field_simp [hpos.ne']; nlinarith [sq_sqrt_three]
  have hnc := (isNodeConsistent_iff).mp (gaussCollocation_isNodeConsistent 1)
  have hso := (hasStageOrder_iff).mp (gaussCollocation_hasStageOrder 1)
  ext m j
  · have eq1 : (gaussCollocation 1).matrix m 0 + (gaussCollocation 1).matrix m 1 =
        gaussLegendreTwoTableau.nodes m := by
      have hm := hnc m; rw [Fin.sum_univ_two, hnodes] at hm; exact hm.symm
    have eq2 : (gaussCollocation 1).matrix m 0 * gaussLegendreTwoTableau.nodes 0 +
        (gaussCollocation 1).matrix m 1 * gaussLegendreTwoTableau.nodes 1 =
        gaussLegendreTwoTableau.nodes m ^ 2 / 2 := by
      have hm := hso m 2 (by omega) le_rfl; rw [Fin.sum_univ_two, hnodes] at hm; simpa using hm
    have eq1' : gaussLegendreTwoTableau.matrix m 0 + gaussLegendreTwoTableau.matrix m 1 =
        gaussLegendreTwoTableau.nodes m := by fin_cases m <;> simp <;> ring
    have eq2' : gaussLegendreTwoTableau.matrix m 0 * gaussLegendreTwoTableau.nodes 0 +
        gaussLegendreTwoTableau.matrix m 1 * gaussLegendreTwoTableau.nodes 1 =
        gaussLegendreTwoTableau.nodes m ^ 2 / 2 := by
      fin_cases m <;> simp <;> nlinarith [sq_sqrt_three]
    have hdiff : gaussLegendreTwoTableau.nodes 1 - gaussLegendreTwoTableau.nodes 0 ≠ 0 := by
      simp only [gaussLegendreTwoTableau_nodes_zero, gaussLegendreTwoTableau_nodes_one]; linarith
    have hm1 : (gaussCollocation 1).matrix m 1 = gaussLegendreTwoTableau.matrix m 1 := by
      have hcomb : ((gaussCollocation 1).matrix m 1 - gaussLegendreTwoTableau.matrix m 1) *
          (gaussLegendreTwoTableau.nodes 1 - gaussLegendreTwoTableau.nodes 0) = 0 := by
        linear_combination (eq2 - eq2') - gaussLegendreTwoTableau.nodes 0 * (eq1 - eq1')
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hdiff)
    have hm0 : (gaussCollocation 1).matrix m 0 = gaussLegendreTwoTableau.matrix m 0 := by linarith
    fin_cases j <;> assumption
  · exact congrFun hweights m
  · exact congrFun hnodes m

/-- Lower bound `1 / 2 ≤ (gaussCollocation M).rowSumNorm`. -/
theorem half_le_rowSumNorm_gaussCollocation (M : ℕ) :
    1 / 2 ≤ (gaussCollocation M).rowSumNorm := by
  let T := gaussCollocation M; let m : Fin (M + 1) := Fin.last M
  have hrev_le : T.nodes 0 ≤ T.nodes m := by
    by_cases hM : M = 0
    · subst hM; simp [m]
    · exact ((Quadrature.strictMono_gaussLegendreUnitNodes M)
        (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hM))).le
  have hsum_rev : T.nodes 0 + T.nodes m = 1 := by
    have hr := Quadrature.gaussLegendreUnitNodes_rev_eq M 0
    rw [Fin.rev_zero M] at hr; change T.nodes m = 1 - T.nodes 0 at hr; linarith
  calc 1 / 2 ≤ T.nodes m := by linarith
    _ = ∑ j : Fin (M + 1), T.matrix m j := gaussCollocation_isNodeConsistent M m
    _ ≤ ∑ j : Fin (M + 1), |T.matrix m j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ ≤ T.rowSumNorm := T.sum_abs_matrix_le_rowSumNorm m

/-- Backward collocation Butcher tableau: negated reversed matrix, negated weights, same nodes. -/
@[expose] def backwardCollocation {s : ℕ} (T : ButcherTableau s) : ButcherTableau s where
  matrix m j := -T.matrix (Fin.rev m) (Fin.rev j)
  weights j := -T.weights j
  nodes := T.nodes

lemma backwardCollocation_def {s : ℕ} (T : ButcherTableau s) : T.backwardCollocation =
    ⟨Matrix.of fun m j ↦ -T.matrix (Fin.rev m) (Fin.rev j),
      fun j ↦ -T.weights j, T.nodes⟩ := rfl

@[simp, grind =] lemma backwardCollocation_matrix_apply {s : ℕ} (T : ButcherTableau s)
    (m j : Fin s) : T.backwardCollocation.matrix m j = -T.matrix (Fin.rev m) (Fin.rev j) := rfl

@[simp, grind =] lemma backwardCollocation_weights_apply {s : ℕ} (T : ButcherTableau s)
    (j : Fin s) : T.backwardCollocation.weights j = -T.weights j := rfl

@[simp, grind =] lemma backwardCollocation_nodes_apply {s : ℕ} (T : ButcherTableau s)
    (m : Fin s) : T.backwardCollocation.nodes m = T.nodes m := rfl

/-- The row-sum norm of `T.backwardCollocation` equals `T.rowSumNorm`. -/
@[simp, grind =]
theorem rowSumNorm_backwardCollocation {s : ℕ} (T : ButcherTableau s) :
    T.backwardCollocation.rowSumNorm = T.rowSumNorm := by
  rw [rowSumNorm_def, rowSumNorm_def]; congr 1
  have hrow : ∀ m : Fin s, (∑ j : Fin s, ‖T.backwardCollocation.matrix m j‖₊) =
      ∑ j : Fin s, ‖T.matrix (Fin.rev m) j‖₊ := fun m ↦ by
    simp_rw [backwardCollocation_matrix_apply, nnNorm_neg]
    exact Equiv.sum_comp Fin.revPerm (fun k : Fin s ↦ ‖T.matrix (Fin.rev m) k‖₊)
  simp_rw [hrow]
  refine le_antisymm (Finset.sup_le fun m _ ↦ Finset.le_sup
      (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.matrix k j‖₊) (Finset.mem_univ (Fin.rev m)))
    (Finset.sup_le fun m _ ↦ ?_)
  simpa [Fin.rev_rev] using Finset.le_sup
    (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.matrix (Fin.rev k) j‖₊) (Finset.mem_univ (Fin.rev m))

end ButcherTableau

/-! ### Forward and Backward Collocation Steps on Banach Spaces -/

namespace NumericalAnalysis

section CellNodes

/-- Physical quadrature abscissa `xL + c_m * dx` inside cell `[xL, xL + dx]`. -/
@[expose] def cellQuadNode {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ) (m : Fin s) : ℝ :=
  xL + T.nodes m * dx

lemma cellQuadNode_def {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ) (m : Fin s) :
    cellQuadNode T xL dx m = xL + T.nodes m * dx := rfl

@[simp, grind =] lemma cellQuadNode_apply {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ)
    (m : Fin s) : cellQuadNode T xL dx m = xL + T.nodes m * dx := rfl

/-- Reflection of cell quadrature nodes under node symmetry `c_{rev m} = 1 - c_m`. -/
theorem cellQuadNode_rev {s : ℕ} {T : ButcherTableau s}
    (hrev : ∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) (xL dx : ℝ) (m : Fin s) :
    cellQuadNode T xL dx (Fin.rev m) = 2 * xL + dx - cellQuadNode T xL dx m := by
  simp only [cellQuadNode_apply, hrev m]; ring

end CellNodes

section NormedCollocationSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward collocation step from `aLeft` across `[xL, xL + dx]` giving `(aStage, aRight)`. -/
@[expose] def IsForwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → E → E)
    (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) : Prop :=
  (∀ m : Fin s, aStage m =
      aLeft + dx • ∑ j : Fin s, T.matrix m j • G (cellQuadNode T xL dx j) (aStage j)) ∧
    aRight = aLeft + dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m)

lemma isForwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → E → E) (xL dx : ℝ)
    (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aLeft + dx • ∑ j : Fin s,
          T.matrix m j • G (cellQuadNode T xL dx j) (aStage j)) ∧
        aRight = aLeft + dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m)) :=
  rfl

@[simp, grind =] lemma isForwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → E → E} {xL dx : ℝ} {aLeft : E} {aStage : Fin s → E} {aRight : E} :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aLeft + dx • ∑ j : Fin s,
          T.matrix m j • G (cellQuadNode T xL dx j) (aStage j)) ∧
        aRight = aLeft + dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m) :=
  Iff.rfl

/-- Backward collocation step from `aRight` across `[xL, xL + dx]` giving `(aLeft, aStage)`. -/
@[expose] def IsBackwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → E → E)
    (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) : Prop :=
  (∀ m : Fin s, aStage m = aRight - dx • ∑ j : Fin s,
      T.matrix (Fin.rev m) (Fin.rev j) • G (cellQuadNode T xL dx j) (aStage j)) ∧
    aLeft = aRight - dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m)

lemma isBackwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → E → E) (xL dx : ℝ)
    (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aRight - dx • ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) • G (cellQuadNode T xL dx j) (aStage j)) ∧
        aLeft = aRight - dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m)) :=
  rfl

@[simp, grind =] lemma isBackwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → E → E} {xL dx : ℝ} {aLeft : E} {aStage : Fin s → E} {aRight : E} :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aRight - dx • ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) • G (cellQuadNode T xL dx j) (aStage j)) ∧
        aLeft = aRight - dx • ∑ m : Fin s, T.weights m • G (cellQuadNode T xL dx m) (aStage m) :=
  Iff.rfl

/-- Equivalence of `IsForwardCollocationStep` with `IsStageSolutionNonauto`/`stageOutNonauto`. -/
theorem isForwardCollocationStep_iff_stageSolutionNonauto {s : ℕ} (T : ButcherTableau s)
    (G : ℝ → E → E) (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      T.IsStageSolutionNonauto G xL dx aLeft aStage ∧
        aRight = T.stageOutNonauto G xL dx aLeft aStage := by
  rw [isForwardCollocationStep_iff, ButcherTableau.isStageSolutionNonauto_iff_forall,
    ButcherTableau.stageOutNonauto_apply]
  have hsum : ∀ w : Fin s → ℝ, (∑ j : Fin s, w j • G (cellQuadNode T xL dx j) (aStage j)) =
      ∑ j : Fin s, w j • G (xL + dx * T.nodes j) (aStage j) := fun w ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [cellQuadNode_apply, mul_comm (T.nodes j) dx]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun m ↦ ?_, ?_⟩
  · rw [← hsum (T.matrix m)]; exact (h1 m).symm
  · rw [← hsum T.weights]; exact h2
  · rw [hsum (T.matrix m)]; exact (h1 m).symm
  · rw [hsum T.weights]; exact h2

/-- **Forward–Backward Reversibility**: `a_{mj} + a_{rev m, rev j} = b_j` gives step equivalence. -/
theorem isForwardCollocationStep_iff_isBackwardCollocationStep {s : ℕ} {T : ButcherTableau s}
    (hrev : ∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)
    (G : ℝ → E → E) (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep T G xL dx aLeft aStage aRight := by
  let S : Fin s → E := fun j ↦ G (cellQuadNode T xL dx j) (aStage j)
  have hsum_rev : ∀ m : Fin s, dx • (∑ j : Fin s, T.matrix m j • S j) +
        dx • (∑ j : Fin s, T.matrix (Fin.rev m) (Fin.rev j) • S j) =
      dx • (∑ j : Fin s, T.weights j • S j) := fun m ↦ by
    rw [← smul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, hrev m j]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun m ↦ ?_, ?_⟩
  · have hm := h1 m; have hW := hsum_rev m; dsimp only [S] at hm hW; rw [hm, h2, ← hW]; abel
  · rw [h2, add_sub_cancel_right]
  · have hm := h1 m; have hW := hsum_rev m; dsimp only [S] at hm hW; rw [hm, h2, ← hW]; abel
  · rw [h2, sub_add_cancel]

/-- Reflection-symmetric Butcher tableaus enjoy exact forward–backward collocation reversibility. -/
theorem isForwardCollocationStep_iff_isBackwardCollocationStep_of_isReflectionSymmetric
    {s : ℕ} {T : ButcherTableau s} (hT : T.IsReflectionSymmetric)
    (G : ℝ → E → E) (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep T G xL dx aLeft aStage aRight :=
  isForwardCollocationStep_iff_isBackwardCollocationStep hT.2.2 G xL dx aLeft aStage aRight

/-- Characterization of `IsBackwardCollocationStep` via `ButcherTableau.backwardCollocation`. -/
theorem isBackwardCollocationStep_iff_stageSolutionNonauto {s : ℕ} (T : ButcherTableau s)
    (G : ℝ → E → E) (xL dx : ℝ) (aLeft : E) (aStage : Fin s → E) (aRight : E) :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight ↔
      T.backwardCollocation.IsStageSolutionNonauto G xL dx aRight aStage ∧
        aLeft = T.backwardCollocation.stageOutNonauto G xL dx aRight aStage := by
  rw [isBackwardCollocationStep_iff, ButcherTableau.isStageSolutionNonauto_iff_forall,
    ButcherTableau.stageOutNonauto_apply]
  have hneg : ∀ w₁ w₂ : Fin s → ℝ, (∀ j, w₂ j = -w₁ j) →
      -(dx • ∑ j : Fin s, w₁ j • G (cellQuadNode T xL dx j) (aStage j)) =
        dx • ∑ j : Fin s, w₂ j • G (xL + dx * T.backwardCollocation.nodes j) (aStage j) := by
    intro w₁ w₂ hw; rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hw j, ButcherTableau.backwardCollocation_nodes_apply, cellQuadNode_apply, neg_smul,
        mul_comm (T.nodes j) dx]
  have hsum := fun m ↦ hneg _ _ (ButcherTableau.backwardCollocation_matrix_apply T m)
  have hout := hneg _ _ (ButcherTableau.backwardCollocation_weights_apply T)
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun m ↦ ?_, ?_⟩
  · rw [← hsum m, ← sub_eq_add_neg]; exact (h1 m).symm
  · rw [← hout, ← sub_eq_add_neg]; exact h2
  · rw [sub_eq_add_neg, hsum m]; exact (h1 m).symm
  · rw [sub_eq_add_neg, hout]; exact h2

end NormedCollocationSteps

section BanachCollocation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma norm_stage_lip_of_cellQuadNode {s : ℕ} (T : ButcherTableau s) {G : ℝ → E → E}
    {xL dx L : ℝ} (hG : ∀ j : Fin s, ∀ u v : E,
      ‖G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v‖ ≤ L * ‖u - v‖) :
    ∀ j : Fin s, ∀ u v : E,
      ‖G (xL + dx * T.nodes j) u - G (xL + dx * T.nodes j) v‖ ≤ L * ‖u - v‖ := fun j u v ↦ by
  simpa only [cellQuadNode_apply, mul_comm dx (T.nodes j)] using hG j u v

section Solvability

variable [CompleteSpace E] {s : ℕ} (T : ButcherTableau s) {G : ℝ → E → E} {xL dx L θ : ℝ}
  (hG : ∀ j : Fin s, ∀ u v : E,
    ‖G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v‖ ≤ L * ‖u - v‖)
  (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdx : |dx| * T.rowSumNorm * L ≤ θ)

/-- Unique forward collocation stage vector under `|dx| * T.rowSumNorm * L ≤ θ < 1`. -/
@[expose] noncomputable def forwardCollocationStages (aLeft : E) : Fin s → E :=
  (T.contractingWith_stageMapNonauto
    (fun j u v ↦ by simpa only [cellQuadNode_apply, mul_comm dx (T.nodes j)] using hG j u v)
    hL hθ hdx aLeft).fixedPoint (T.stageMapNonauto G xL dx aLeft)

/-- Unique forward collocation right interface value induced by `forwardCollocationStages`. -/
@[expose] noncomputable def forwardCollocationRight (aLeft : E) : E :=
  T.stageOutNonauto G xL dx aLeft (forwardCollocationStages T hG hL hθ hdx aLeft)

/-- Witness correctness for `(forwardCollocationStages, forwardCollocationRight)`. -/
theorem isForwardCollocationStep_forwardCollocation (aLeft : E) :
    IsForwardCollocationStep T G xL dx aLeft (forwardCollocationStages T hG hL hθ hdx aLeft)
      (forwardCollocationRight T hG hL hθ hdx aLeft) :=
  (isForwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).2
    ⟨(T.contractingWith_stageMapNonauto (norm_stage_lip_of_cellQuadNode T hG) hL hθ hdx
      aLeft).fixedPoint_isFixedPt, rfl⟩

/-- Uniqueness of solutions to `IsForwardCollocationStep` under the contraction bound. -/
theorem eq_forwardCollocation_of_isForwardCollocationStep {aLeft : E} {aStage : Fin s → E}
    {aRight : E} (hfwd : IsForwardCollocationStep T G xL dx aLeft aStage aRight) :
    aStage = forwardCollocationStages T hG hL hθ hdx aLeft ∧
      aRight = forwardCollocationRight T hG hL hθ hdx aLeft := by
  have h := (isForwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).1 hfwd
  have hst : aStage = forwardCollocationStages T hG hL hθ hdx aLeft :=
    (T.contractingWith_stageMapNonauto (norm_stage_lip_of_cellQuadNode T hG) hL hθ hdx
      aLeft).fixedPoint_unique h.1
  exact ⟨hst, by rw [forwardCollocationRight, ← hst]; exact h.2⟩

include hG hL hθ hdx in
/-- **Existence and uniqueness (`∃!`) of forward collocation steps** under contraction bound. -/
theorem existsUnique_isForwardCollocationStep (aLeft : E) :
    ∃! p : (Fin s → E) × E, IsForwardCollocationStep T G xL dx aLeft p.1 p.2 :=
  ⟨⟨forwardCollocationStages T hG hL hθ hdx aLeft, forwardCollocationRight T hG hL hθ hdx aLeft⟩,
    isForwardCollocationStep_forwardCollocation T hG hL hθ hdx aLeft, fun ⟨_, _⟩ hp ↦
    Prod.ext (eq_forwardCollocation_of_isForwardCollocationStep T hG hL hθ hdx hp).1
      (eq_forwardCollocation_of_isForwardCollocationStep T hG hL hθ hdx hp).2⟩

/-- Unique backward collocation stage vector under `|dx| * T.rowSumNorm * L ≤ θ < 1`. -/
@[expose] noncomputable def backwardCollocationStages (aRight : E) : Fin s → E :=
  (T.backwardCollocation.contractingWith_stageMapNonauto
    (fun j u v ↦ by
      simpa only [ButcherTableau.backwardCollocation_nodes_apply, cellQuadNode_apply,
        mul_comm dx (T.nodes j)] using hG j u v)
    hL hθ (by rwa [ButcherTableau.rowSumNorm_backwardCollocation]) aRight).fixedPoint
    (T.backwardCollocation.stageMapNonauto G xL dx aRight)

/-- Unique backward collocation left interface value induced by `backwardCollocationStages`. -/
@[expose] noncomputable def backwardCollocationLeft (aRight : E) : E :=
  T.backwardCollocation.stageOutNonauto G xL dx aRight
    (backwardCollocationStages T hG hL hθ hdx aRight)

/-- Witness correctness for `(backwardCollocationLeft, backwardCollocationStages)`. -/
theorem isBackwardCollocationStep_backwardCollocation (aRight : E) :
    IsBackwardCollocationStep T G xL dx (backwardCollocationLeft T hG hL hθ hdx aRight)
      (backwardCollocationStages T hG hL hθ hdx aRight) aRight :=
  (isBackwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).2
    ⟨(T.backwardCollocation.contractingWith_stageMapNonauto (norm_stage_lip_of_cellQuadNode T hG)
      hL hθ (by rwa [ButcherTableau.rowSumNorm_backwardCollocation]) aRight).fixedPoint_isFixedPt,
      rfl⟩

/-- Uniqueness of solutions to `IsBackwardCollocationStep` under the contraction bound. -/
theorem eq_backwardCollocation_of_isBackwardCollocationStep {aLeft : E} {aStage : Fin s → E}
    {aRight : E} (hbwd : IsBackwardCollocationStep T G xL dx aLeft aStage aRight) :
    aLeft = backwardCollocationLeft T hG hL hθ hdx aRight ∧
      aStage = backwardCollocationStages T hG hL hθ hdx aRight := by
  have h := (isBackwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).1 hbwd
  have hst : aStage = backwardCollocationStages T hG hL hθ hdx aRight :=
    (T.backwardCollocation.contractingWith_stageMapNonauto (norm_stage_lip_of_cellQuadNode T hG)
      hL hθ (by rwa [ButcherTableau.rowSumNorm_backwardCollocation]) aRight).fixedPoint_unique h.1
  exact ⟨by rw [backwardCollocationLeft, ← hst]; exact h.2, hst⟩

include hG hL hθ hdx in
/-- **Existence and uniqueness (`∃!`) of backward collocation steps** under contraction bound. -/
theorem existsUnique_isBackwardCollocationStep (aRight : E) :
    ∃! p : E × (Fin s → E), IsBackwardCollocationStep T G xL dx p.1 p.2 aRight :=
  ⟨⟨backwardCollocationLeft T hG hL hθ hdx aRight, backwardCollocationStages T hG hL hθ hdx aRight⟩,
    isBackwardCollocationStep_backwardCollocation T hG hL hθ hdx aRight, fun ⟨_, _⟩ hp ↦
    Prod.ext (eq_backwardCollocation_of_isBackwardCollocationStep T hG hL hθ hdx hp).1
      (eq_backwardCollocation_of_isBackwardCollocationStep T hG hL hθ hdx hp).2⟩

end Solvability

section ReflectionHelpers

private lemma norm_iteratedDerivWithin_reflect_Icc_le {y : ℝ → E} {xL dx B : ℝ} (k : ℕ)
    (hB : ∀ s ∈ Set.Icc xL (xL + dx), ‖iteratedDerivWithin k y (Set.Icc xL (xL + dx)) s‖ ≤ B) :
    ∀ s ∈ Set.Icc xL (xL + dx),
      ‖iteratedDerivWithin k (fun t ↦ y (2 * xL + dx - t)) (Set.Icc xL (xL + dx)) s‖ ≤ B := by
  have hvadd : ((2 * xL + dx) +ᵥ -Set.Icc xL (xL + dx)) = Set.Icc xL (xL + dx) := by
    ext t; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨u, ⟨h1, h2⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨-(2 * xL + dx - t), ⟨by linarith, by linarith⟩, by ring⟩⟩
  intro s hs
  rw [iteratedDerivWithin_comp_const_sub (2 * xL + dx), hvadd, norm_smul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  exact hB _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma sum_rev_neg_smul {n : ℕ} (c : Fin n → ℝ) (v : Fin n → E) :
    -(∑ j : Fin n, c j • v j) = ∑ j : Fin n, c (Fin.rev j) • (-v (Fin.rev j)) := by
  rw [← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_neg]

private lemma backwardCollocation_timeReverse_forward {M : ℕ} {G : ℝ → E → E} {xL dx : ℝ}
    {aLeft aRight : E} {aStage : Fin (M + 1) → E}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      aLeft aStage aRight) :
    IsForwardCollocationStep (ButcherTableau.gaussCollocation M)
      (fun x u ↦ -G (2 * xL + dx - x) u) xL dx aRight (fun m ↦ aStage (Fin.rev m)) aLeft := by
  rw [isForwardCollocationStep_iff]; rw [isBackwardCollocationStep_iff] at hbwd
  have hrev := cellQuadNode_rev (T := ButcherTableau.gaussCollocation M)
    (Quadrature.gaussLegendreUnitNodes_rev_eq M) xL dx
  refine ⟨fun m ↦ ?_, ?_⟩
  · have hm := hbwd.1 (Fin.rev m); rw [Fin.rev_rev] at hm
    rw [hm, sub_eq_add_neg, ← smul_neg, sum_rev_neg_smul]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.rev_rev, ← hrev]
  · rw [hbwd.2, sub_eq_add_neg, ← smul_neg, sum_rev_neg_smul]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ButcherTableau.gaussCollocation_weights_rev, ← hrev]

private lemma contDiffOn_reflect_Icc {n : WithTop ℕ∞} {y : ℝ → E} {xL dx : ℝ}
    (hy : ContDiffOn ℝ n y (Set.Icc xL (xL + dx))) :
    ContDiffOn ℝ n (fun t ↦ y (2 * xL + dx - t)) (Set.Icc xL (xL + dx)) :=
  hy.comp (contDiffOn_const.sub contDiffOn_id) fun _ ht ↦
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

private lemma hasDerivAt_reflect_Icc {G : ℝ → E → E} {y : ℝ → E} {xL dx : ℝ}
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x) :
    ∀ x ∈ Set.Icc xL (xL + dx),
      HasDerivAt (fun t ↦ y (2 * xL + dx - t)) (-G (2 * xL + dx - x) (y (2 * xL + dx - x))) x :=
  fun x hx ↦ ((hode _ ⟨by linarith [hx.2], by linarith [hx.1]⟩).scomp x
    ((hasDerivAt_id' x).const_sub (2 * xL + dx))).congr_deriv (by simp)

omit [NormedSpace ℝ E] in
private lemma lip_reflect_gaussCollocation {M : ℕ} {G : ℝ → E → E} {xL dx L : ℝ}
    (hG : ∀ j : Fin (M + 1), ∀ u v : E,
      ‖G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) v‖ ≤ L * ‖u - v‖) :
    ∀ j : Fin (M + 1), ∀ u v : E,
      ‖(-G (2 * xL + dx - cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) u) -
        (-G (2 * xL + dx - cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) v)‖ ≤
        L * ‖u - v‖ := fun j u v ↦ by
  rw [← cellQuadNode_rev (Quadrature.gaussLegendreUnitNodes_rev_eq M) xL dx j,
    neg_sub_neg, norm_sub_rev]
  exact hG (Fin.rev j) u v

end ReflectionHelpers

section SingleCellErrorBounds

variable [CompleteSpace E] {M : ℕ} {G : ℝ → E → E} {y : ℝ → E} {xL dx B_stage L θ : ℝ}
  (hdx : 0 < dx) (hy : ContDiffOn ℝ (M + 2) y (Set.Icc xL (xL + dx)))
  (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
  (hB : ∀ s ∈ Set.Icc xL (xL + dx),
    ‖iteratedDerivWithin (M + 2) y (Set.Icc xL (xL + dx)) s‖ ≤ B_stage)
  (hG : ∀ j : Fin (M + 1), ∀ u v : E,
    ‖G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) u -
      G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) v‖ ≤ L * ‖u - v‖)
  (hL : 0 ≤ L) (hθ : θ < 1)

include hdx hy hode hB hG hL hθ in
/-- **Forward collocation stage accuracy bound**: stages approximate `y (x_m)` to `O(dx^(M+2))`. -/
theorem norm_forwardCollocation_stage_sub_exact_le
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aStage : Fin (M + 1) → E} {aRight : E}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (y xL) aStage aRight) (m : Fin (M + 1)) :
    ‖aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)‖ ≤
      (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) := by
  have hst := (isForwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).mp hfwd
  rw [ButcherTableau.gaussCollocation_def] at hst hstep
  simpa only [Pi.sub_apply, cellQuadNode_apply, ButcherTableau.gaussCollocation_nodes_apply,
    mul_comm (Quadrature.gaussLegendreUnitNodes M m) dx] using
    (norm_le_pi_norm (aStage - fun j ↦ y (xL + dx * Quadrature.gaussLegendreUnitNodes M j))
      m).trans (ButcherTableau.norm_collocation_stage_sub_exact_le
      (Quadrature.injective_gaussLegendreUnitNodes M) (Quadrature.gaussLegendreUnitNodes_mem_Icc M)
      hdx hy hode hB (norm_stage_lip_of_cellQuadNode _ hG) hL hθ hstep hst.1)

include hdx hy hode hB hG hL hθ in
/-- **Forward collocation right-endpoint superconvergence bound**: local error `O(dx^(M+3))`. -/
theorem norm_forwardCollocation_right_sub_exact_le {B_quad : ℝ} (hdx1 : dx ≤ 1)
    (hy_quad : ContDiffOn ℝ (2 * M + 3) y (Set.Icc xL (xL + dx)))
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      ‖iteratedDerivWithin (2 * M + 3) y (Set.Icc xL (xL + dx)) s‖ ≤ B_quad)
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aStage : Fin (M + 1) → E} {aRight : E}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (y xL) aStage aRight) :
    ‖aRight - y (xL + dx)‖ ≤
      (2 * B_quad / ((2 * M + 2).factorial : ℝ) +
        L * (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ))) * dx ^ (M + 3) := by
  have hst := (isForwardCollocationStep_iff_stageSolutionNonauto _ _ _ _ _ _ _).mp hfwd
  have hy_quad' : ContDiffOn ℝ (↑(2 * M + 1) + 2) y (Set.Icc xL (xL + dx)) := by
    rw [show (↑(2 * M + 1) + 2 : WithTop ℕ∞) = 2 * ↑M + 3 by push_cast; ring]; exact hy_quad
  have hsup := ButcherTableau.norm_collocation_superconvergence_le
    (Quadrature.injective_gaussLegendreUnitNodes M) (Quadrature.gaussLegendreUnitNodes_mem_Icc M)
    (Quadrature.gaussLegendreUnitRule_def M ▸ Quadrature.isExactOfDegree_gaussLegendreUnitRule M)
    hdx hdx1 hy hy_quad' hode hB hB_quad (norm_stage_lip_of_cellQuadNode _ hG) hL hθ
    (by rwa [← ButcherTableau.gaussCollocation_def])
    (by rw [ButcherTableau.gaussCollocation_def] at hst; exact hst.1)
  rw [← ButcherTableau.gaussCollocation_def, ← hst.2, ← Quadrature.gaussLegendreUnitRule_def,
    Quadrature.weightNorm_gaussLegendreUnitRule M, ButcherTableau.gaussCollocation_weightNorm M,
    show min (M + 2) (2 * M + 1 + 1) + 1 = M + 3 by omega] at hsup
  simpa [one_add_one_eq_two, one_mul, Nat.add_assoc] using hsup

include hdx hy hode hB hG hL hθ in
/-- **Backward collocation stage accuracy bound**: stages approximate `y (x_m)` to `O(dx^(M+2))`. -/
theorem norm_backwardCollocation_stage_sub_exact_le
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aLeft : E} {aStage : Fin (M + 1) → E}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      aLeft aStage (y (xL + dx))) (m : Fin (M + 1)) :
    ‖aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)‖ ≤
      (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) := by
  have hfwd := backwardCollocation_timeReverse_forward hbwd
  rw [show y (xL + dx) = y (2 * xL + dx - xL) by ring_nf] at hfwd
  have hbound := norm_forwardCollocation_stage_sub_exact_le hdx (contDiffOn_reflect_Icc hy)
    (hasDerivAt_reflect_Icc hode) (norm_iteratedDerivWithin_reflect_Icc_le (M + 2) hB)
    (lip_reflect_gaussCollocation hG) hL hθ hstep hfwd (Fin.rev m)
  rw [cellQuadNode_rev (Quadrature.gaussLegendreUnitNodes_rev_eq M) xL dx m] at hbound
  simpa [sub_sub_cancel] using hbound

include hdx hy hode hB hG hL hθ in
/-- **Backward collocation left-endpoint superconvergence bound**: local error `O(dx^(M+3))`. -/
theorem norm_backwardCollocation_left_sub_exact_le {B_quad : ℝ} (hdx1 : dx ≤ 1)
    (hy_quad : ContDiffOn ℝ (2 * M + 3) y (Set.Icc xL (xL + dx)))
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      ‖iteratedDerivWithin (2 * M + 3) y (Set.Icc xL (xL + dx)) s‖ ≤ B_quad)
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aLeft : E} {aStage : Fin (M + 1) → E}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      aLeft aStage (y (xL + dx))) :
    ‖aLeft - y xL‖ ≤
      (2 * B_quad / ((2 * M + 2).factorial : ℝ) +
        L * (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ))) * dx ^ (M + 3) := by
  have hfwd := backwardCollocation_timeReverse_forward hbwd
  rw [show y (xL + dx) = y (2 * xL + dx - xL) by ring_nf] at hfwd
  have hbound := norm_forwardCollocation_right_sub_exact_le hdx (contDiffOn_reflect_Icc hy)
    (hasDerivAt_reflect_Icc hode) (norm_iteratedDerivWithin_reflect_Icc_le (M + 2) hB)
    (lip_reflect_gaussCollocation hG) hL hθ hdx1 (contDiffOn_reflect_Icc hy_quad)
    (norm_iteratedDerivWithin_reflect_Icc_le (2 * M + 3) hB_quad) hstep hfwd
  simpa [show 2 * xL + dx - (xL + dx) = xL by ring] using hbound

end SingleCellErrorBounds

end BanachCollocation

end NumericalAnalysis
