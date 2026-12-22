/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# High-Dimensional Graphical Lasso: KKT Theory, Mutual Incoherence, and Primal-Dual Witness

Deterministic variational and primal-dual witness theory of $\ell_1$-penalized Gaussian
log-determinant precision estimation (Graphical Lasso) on `Matrix V V ℝ` over an arbitrary finite
index type `V` under standard Lean axioms, following Ravikumar, Wainwright, Raskutti, and Yu,
*Electronic Journal of Statistics* 5 (2011), 935–980.

## Main declarations
- **Norms**: `Matrix.maxEntryNorm`, `Matrix.maxEntryNorm_le_iff`,
  `Matrix.maxEntryNorm_mul_le_maxRowL1Norm_mul`,
  `Matrix.offDiagL1Norm`, `Matrix.convexOn_offDiagL1Norm`, `Matrix.continuous_offDiagL1Norm`.
- **Objective, KKT & coercivity**: `Matrix.glassoLoss`, `Matrix.IsOffDiagSubgrad`,
  `Matrix.strictConvexOn_glassoLoss_posDef`, `Matrix.glassoLoss_lt_of_kkt_on_support`,
  `Matrix.glassoLoss_lt_of_kkt`, `Matrix.exists_kkt_of_isMinOn_support`,
  `Matrix.isMinOn_glassoLoss_posDef_iff_kkt`, `Matrix.existsUnique_isMinOn_glassoLoss_support`,
  `Matrix.existsUnique_isMinOn_glassoLoss_posDef`.
- **Support, Hessian, incoherence & witness**: `Matrix.glassoSupport`, `Matrix.offDiagSupportCard`,
  `Matrix.card_glassoSupport`, `Matrix.maxSupportRowCard`, `Matrix.kroneckerHessianOnSupport`,
  `Matrix.posDef_kroneckerHessianOnSupport`, `Matrix.IsGlassoIncoherent`,
  `Matrix.IsGlassoIncoherent.params_pos_and_inv_diag_ge`, `Matrix.glassoRemainder`,
  `Matrix.posDef_and_maxEntryNorm_glassoRemainder_le`, `Matrix.glasso_primal_dual_witness`,
  `Matrix.isGlassoIncoherent_one_finTwo`, `Matrix.glassoChainBlockWitness`,
  `Matrix.isGlassoIncoherent_glassoChainBlockWitness`,
  `Matrix.exists_glasso_primal_dual_witness_finThree`.

## Source correspondence
Ravikumar, Wainwright, Raskutti, and Yu, *Electron. J. Stat.* 5 (2011), 935–980
:



.

## References

* Lennie Wells, Kumar Thurimella, Sergio Bacallado, *Regularised Canonical Correlation Analysis:
  graphical lasso, biplots and beyond*, arXiv:2403.02979 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix NNReal
namespace Matrix
private lemma real_isSymm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsHermitian) : A.IsSymm := by
  simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
private lemma real_isHerm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq
private lemma sym_apply {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) (i j : V) :
    A j i = A i j := congrFun (congrFun hA.eq i) j
private lemma abs_sub_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

/-! ### 1. Entrywise $\ell_\infty$ Norm and Off-Diagonal $\ell_1$ Penalty -/
section MaxEntryNorm
variable {ι κ μ α : Type*}
section NormOnly
variable [Fintype ι] [Fintype κ] [Norm α]
/-- The entrywise $\ell_\infty$ norm $\max_{i, j} \|A_{ij}\|$ of `A : Matrix ι κ α`. -/
noncomputable def maxEntryNorm (A : Matrix ι κ α) : ℝ :=
  ↑(Finset.univ.sup fun p : ι × κ ↦ (‖A p.1 p.2‖).toNNReal)
/-- Definitional expansion of `Matrix.maxEntryNorm`. -/
theorem maxEntryNorm_def (A : Matrix ι κ α) :
    maxEntryNorm A = ↑(Finset.univ.sup fun p : ι × κ ↦ (‖A p.1 p.2‖).toNNReal) := rfl
@[simp] theorem maxEntryNorm_of_isEmpty_left [IsEmpty ι] (A : Matrix ι κ α) :
    maxEntryNorm A = 0 := by simp [maxEntryNorm_def]
@[simp] theorem maxEntryNorm_of_isEmpty_right [IsEmpty κ] (A : Matrix ι κ α) :
    maxEntryNorm A = 0 := by simp [maxEntryNorm_def]
@[simp] theorem maxEntryNorm_nonneg (A : Matrix ι κ α) : 0 ≤ maxEntryNorm A :=
  maxEntryNorm_def A ▸ NNReal.coe_nonneg _
/-- Every entry norm `‖A i j‖` is bounded above by `Matrix.maxEntryNorm A`. -/
theorem norm_apply_le_maxEntryNorm (A : Matrix ι κ α) (i : ι) (j : κ) :
    ‖A i j‖ ≤ maxEntryNorm A :=
  (Real.le_coe_toNNReal _).trans <| NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun p : ι × κ ↦ (‖A p.1 p.2‖).toNNReal) (Finset.mem_univ (i, j))
/-- Universal upper-bound characterization of `Matrix.maxEntryNorm`. -/
theorem maxEntryNorm_le_iff (A : Matrix ι κ α) {R : ℝ} :
    maxEntryNorm A ≤ R ↔ 0 ≤ R ∧ ∀ i j, ‖A i j‖ ≤ R := by
  refine ⟨fun h ↦ ⟨(maxEntryNorm_nonneg A).trans h,
    fun i j ↦ (norm_apply_le_maxEntryNorm A i j).trans h⟩, fun ⟨hR, hij⟩ ↦ ?_⟩
  rw [maxEntryNorm_def, ← Real.coe_toNNReal R hR, NNReal.coe_le_coe]
  exact Finset.sup_le fun p _ ↦ Real.toNNReal_le_toNNReal (hij p.1 p.2)
@[simp, grind =] theorem maxEntryNorm_transpose (A : Matrix ι κ α) :
    maxEntryNorm Aᵀ = maxEntryNorm A :=
  le_antisymm ((maxEntryNorm_le_iff _).mpr ⟨maxEntryNorm_nonneg _,
      fun j i ↦ norm_apply_le_maxEntryNorm A i j⟩)
    ((maxEntryNorm_le_iff _).mpr ⟨maxEntryNorm_nonneg _,
      fun i j ↦ norm_apply_le_maxEntryNorm Aᵀ j i⟩)
end NormOnly
private lemma abs_apply_le_maxEntryNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (i : ι)
    (j : κ) : |A i j| ≤ maxEntryNorm A := by
  simpa only [Real.norm_eq_abs] using norm_apply_le_maxEntryNorm A i j
section SeminormedGroup
variable [Fintype ι] [Fintype κ] [SeminormedAddCommGroup α]
@[simp, grind =] theorem maxEntryNorm_zero : maxEntryNorm (0 : Matrix ι κ α) = 0 :=
  le_antisymm ((maxEntryNorm_le_iff _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩) (maxEntryNorm_nonneg _)
@[simp, grind =] theorem maxEntryNorm_neg (A : Matrix ι κ α) :
    maxEntryNorm (-A) = maxEntryNorm A :=
  le_antisymm ((maxEntryNorm_le_iff _).mpr
      ⟨maxEntryNorm_nonneg A, fun i j ↦ by simpa using norm_apply_le_maxEntryNorm A i j⟩)
    ((maxEntryNorm_le_iff _).mpr
      ⟨maxEntryNorm_nonneg (-A), fun i j ↦ by simpa using norm_apply_le_maxEntryNorm (-A) i j⟩)
@[simp, grind =] theorem maxEntryNorm_smul {R : Type*} [SeminormedRing R] [Module R α]
    [NormSMulClass R α] (c : R) (A : Matrix ι κ α) :
    maxEntryNorm (c • A) = ‖c‖ * maxEntryNorm A := by
  refine le_antisymm ((maxEntryNorm_le_iff _).mpr
      ⟨mul_nonneg (norm_nonneg c) (maxEntryNorm_nonneg A), fun i j ↦ by
        rw [Matrix.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_maxEntryNorm A i j) (norm_nonneg c)⟩) ?_
  by_cases hc : ‖c‖ = 0
  · rw [hc, zero_mul]; exact maxEntryNorm_nonneg _
  · have hpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    rw [← le_div_iff₀' hpos]
    refine (maxEntryNorm_le_iff A).mpr ⟨div_nonneg (maxEntryNorm_nonneg _) hpos.le, fun i j ↦ ?_⟩
    rw [le_div_iff₀' hpos, ← norm_smul]; exact norm_apply_le_maxEntryNorm (c • A) i j
/-- Triangle inequality for `Matrix.maxEntryNorm`. -/
theorem maxEntryNorm_add_le (A B : Matrix ι κ α) :
    maxEntryNorm (A + B) ≤ maxEntryNorm A + maxEntryNorm B :=
  (maxEntryNorm_le_iff _).mpr ⟨add_nonneg (maxEntryNorm_nonneg A) (maxEntryNorm_nonneg B),
    fun i j ↦ (norm_add_le _ _).trans
      (add_le_add (norm_apply_le_maxEntryNorm A i j) (norm_apply_le_maxEntryNorm B i j))⟩
/-- Subtraction triangle inequality for `Matrix.maxEntryNorm`. -/
theorem maxEntryNorm_sub_le (A B : Matrix ι κ α) :
    maxEntryNorm (A - B) ≤ maxEntryNorm A + maxEntryNorm B := by
  rw [sub_eq_add_neg]; exact (maxEntryNorm_add_le A (-B)).trans_eq (by rw [maxEntryNorm_neg])
/-- Symmetry of `Matrix.maxEntryNorm` under subtraction. -/
theorem maxEntryNorm_sub_comm (A B : Matrix ι κ α) :
    maxEntryNorm (A - B) = maxEntryNorm (B - A) := by rw [← maxEntryNorm_neg, neg_sub]
end SeminormedGroup
section SeminormedRing
variable [Fintype ι] [Fintype κ] [Fintype μ] [SeminormedRing α]
/-- Mixed submultiplicativity `maxEntryNorm (A * B) ≤ maxRowL1Norm A * maxEntryNorm B`. -/
theorem maxEntryNorm_mul_le_maxRowL1Norm_mul (A : Matrix ι κ α) (B : Matrix κ μ α) :
    maxEntryNorm (A * B) ≤ maxRowL1Norm A * maxEntryNorm B :=
  (maxEntryNorm_le_iff _).mpr ⟨mul_nonneg (maxRowL1Norm_nonneg A) (maxEntryNorm_nonneg B),
    fun i k ↦ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mul_le _ _)).trans <|
      (by rw [rowL1Norm_def, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_apply_le_maxEntryNorm B j k) (norm_nonneg _) :
        _ ≤ rowL1Norm A i * maxEntryNorm B).trans
        (mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm A i) (maxEntryNorm_nonneg B))⟩
/-- Submultiplicativity of the induced $\ell_\infty$ norm `Matrix.maxRowL1Norm`. -/
private theorem maxRowL1Norm_mul_le (A : Matrix ι κ α) (B : Matrix κ μ α) :
    maxRowL1Norm (A * B) ≤ maxRowL1Norm A * maxRowL1Norm B :=
  (maxRowL1Norm_le_iff _).mpr ⟨mul_nonneg (maxRowL1Norm_nonneg A) (maxRowL1Norm_nonneg B),
    fun i ↦ calc
      rowL1Norm (A * B) i ≤ ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ := Finset.sum_le_sum fun _ _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mul_le _ _)
      _ = ∑ j, ‖A i j‖ * rowL1Norm B j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [rowL1Norm_def, Finset.mul_sum]
      _ ≤ rowL1Norm A i * maxRowL1Norm B := by
          rw [rowL1Norm_def, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (rowL1Norm_le_maxRowL1Norm B j) (norm_nonneg _)
      _ ≤ maxRowL1Norm A * maxRowL1Norm B :=
          mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm A i) (maxRowL1Norm_nonneg B)⟩
end SeminormedRing
end MaxEntryNorm
section OffDiagL1Norm
variable {V : Type*} [Fintype V]
/-- Off-diagonal entrywise $\ell_1$ penalty $\sum_{i \ne j} |\Theta_{ij}|$ on `Matrix V V ℝ`. -/
noncomputable def offDiagL1Norm (Θ : Matrix V V ℝ) : ℝ := by
  classical exact ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Θ i j|
/-- Definitional expansion of `Matrix.offDiagL1Norm` under any `[DecidableEq V]`. -/
theorem offDiagL1Norm_def [DecidableEq V] (Θ : Matrix V V ℝ) :
    offDiagL1Norm Θ = ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Θ i j| := by
  dsimp [offDiagL1Norm]; congr!
/-- Decomposition of `Matrix.offDiagL1Norm` as total entrywise $\ell_1$ sum minus diagonal sum. -/
theorem offDiagL1Norm_eq_sum_sub_diag (Θ : Matrix V V ℝ) :
    offDiagL1Norm Θ = (∑ i : V, ∑ j : V, |Θ i j|) - ∑ i : V, |Θ i i| := by
  classical
  rw [offDiagL1Norm_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun j ↦ |Θ i j|) (Finset.mem_univ i)]
@[simp] theorem offDiagL1Norm_nonneg (Θ : Matrix V V ℝ) : 0 ≤ offDiagL1Norm Θ := by
  classical
  rw [offDiagL1Norm_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] theorem offDiagL1Norm_zero : offDiagL1Norm (0 : Matrix V V ℝ) = 0 := by
  simp [offDiagL1Norm_eq_sum_sub_diag]
@[simp, grind =] theorem offDiagL1Norm_neg (Θ : Matrix V V ℝ) :
    offDiagL1Norm (-Θ) = offDiagL1Norm Θ := by simp [offDiagL1Norm_eq_sum_sub_diag]
@[simp, grind =] theorem offDiagL1Norm_smul (c : ℝ) (Θ : Matrix V V ℝ) :
    offDiagL1Norm (c • Θ) = |c| * offDiagL1Norm Θ := by
  classical
  rw [offDiagL1Norm_def, offDiagL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [abs_mul]
/-- Triangle inequality for `Matrix.offDiagL1Norm`. -/
theorem offDiagL1Norm_add_le (Θ₁ Θ₂ : Matrix V V ℝ) :
    offDiagL1Norm (Θ₁ + Θ₂) ≤ offDiagL1Norm Θ₁ + offDiagL1Norm Θ₂ := by
  classical
  rw [offDiagL1Norm_def, offDiagL1Norm_def, offDiagL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
@[simp, grind =] theorem offDiagL1Norm_transpose (Θ : Matrix V V ℝ) :
    offDiagL1Norm Θᵀ = offDiagL1Norm Θ := by
  rw [offDiagL1Norm_eq_sum_sub_diag, offDiagL1Norm_eq_sum_sub_diag]; congr 1
  rw [Finset.sum_comm]; rfl
@[simp, grind =] theorem offDiagL1Norm_diagonal_eq_zero [DecidableEq V] (d : V → ℝ) :
    offDiagL1Norm (diagonal d) = 0 := by
  rw [offDiagL1Norm_def]; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
    rw [diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, abs_zero]
/-- `Matrix.offDiagL1Norm` is globally convex on `Matrix V V ℝ`. -/
theorem convexOn_offDiagL1Norm : ConvexOn ℝ (Set.univ : Set (Matrix V V ℝ)) offDiagL1Norm :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (offDiagL1Norm_add_le _ _).trans_eq <| by
    rw [offDiagL1Norm_smul, offDiagL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb,
      smul_eq_mul, smul_eq_mul]⟩
/-- `Matrix.offDiagL1Norm` is continuous on `Matrix V V ℝ`. -/
theorem continuous_offDiagL1Norm : Continuous (offDiagL1Norm : Matrix V V ℝ → ℝ) := by
  rw [show (offDiagL1Norm : Matrix V V ℝ → ℝ) = fun Θ ↦ (∑ i, ∑ j, |Θ i j|) - ∑ i, |Θ i i| from
    funext offDiagL1Norm_eq_sum_sub_diag]; fun_prop
end OffDiagL1Norm

/-! ### 2. Graphical Lasso Objective, KKT Optimality, and Coercivity -/
section OffDiagSubgrad
variable {V : Type*}
/-- Subgradient predicate for `Matrix.offDiagL1Norm`: zero diagonal, `|Z i j| ≤ 1`, and
`Z i j * Θ i j = |Θ i j|` off the diagonal. -/
def IsOffDiagSubgrad (Θ Z : Matrix V V ℝ) : Prop :=
  (∀ i : V, Z i i = 0) ∧ ∀ i j : V, i ≠ j → |Z i j| ≤ 1 ∧ Z i j * Θ i j = |Θ i j|
/-- Definitional unfolding of `Matrix.IsOffDiagSubgrad`. -/
theorem isOffDiagSubgrad_def (Θ Z : Matrix V V ℝ) :
    IsOffDiagSubgrad Θ Z =
      ((∀ i : V, Z i i = 0) ∧ ∀ i j : V, i ≠ j → |Z i j| ≤ 1 ∧ Z i j * Θ i j = |Θ i j|) := rfl
@[simp, grind =] theorem isOffDiagSubgrad_iff (Θ Z : Matrix V V ℝ) :
    IsOffDiagSubgrad Θ Z ↔
      (∀ i : V, Z i i = 0) ∧ ∀ i j : V, i ≠ j → |Z i j| ≤ 1 ∧ Z i j * Θ i j = |Θ i j| := Iff.rfl
/-- Every entry of an off-diagonal subgradient has absolute value at most `1`. -/
theorem IsOffDiagSubgrad.norm_apply_le_one {Θ Z : Matrix V V ℝ} (hZ : IsOffDiagSubgrad Θ Z)
    (i j : V) : |Z i j| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; rw [hZ.1 i, abs_zero]; exact zero_le_one
  · exact (hZ.2 i j hij).1
end OffDiagSubgrad
section GlassoObjective
variable {V : Type*} [Fintype V]
/-- The $\ell_1$-penalized Gaussian negative log-likelihood (Graphical Lasso) objective. -/
noncomputable def glassoLoss [DecidableEq V] (C : Matrix V V ℝ) (lam : ℝ) (Θ : Matrix V V ℝ) : ℝ :=
  -Real.log Θ.det + (C * Θ).trace + lam * offDiagL1Norm Θ
/-- Definitional expansion of `Matrix.glassoLoss`. -/
theorem glassoLoss_def [DecidableEq V] (C : Matrix V V ℝ) (lam : ℝ) (Θ : Matrix V V ℝ) :
    glassoLoss C lam Θ = -Real.log Θ.det + (C * Θ).trace + lam * offDiagL1Norm Θ := rfl
@[simp] theorem glassoLoss_one [DecidableEq V] (C : Matrix V V ℝ) (lam : ℝ) :
    glassoLoss C lam 1 = C.trace := by
  rw [glassoLoss_def, det_one, Real.log_one, neg_zero, zero_add, mul_one,
    show (1 : Matrix V V ℝ) = diagonal (fun _ ↦ (1 : ℝ)) from diagonal_one.symm,
    offDiagL1Norm_diagonal_eq_zero, mul_zero, add_zero]
/-- Strict convexity of `Matrix.glassoLoss C lam` on `{Θ | Θ.PosDef}` whenever `0 ≤ lam`. -/
theorem strictConvexOn_glassoLoss_posDef [DecidableEq V] (C : Matrix V V ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : StrictConvexOn ℝ {Θ : Matrix V V ℝ | Θ.PosDef} (glassoLoss C lam) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne a b ha hb hab ↦ ?_⟩
  have hlog := neg_log_det_convex_combination_lt hΘ₁ hΘ₂ hne ha hb hab
  have hpen : offDiagL1Norm (a • Θ₁ + b • Θ₂) ≤ a * offDiagL1Norm Θ₁ + b * offDiagL1Norm Θ₂ := by
    simpa only [smul_eq_mul] using
      convexOn_offDiagL1Norm.2 (Set.mem_univ Θ₁) (Set.mem_univ Θ₂) ha.le hb.le hab
  simp only [glassoLoss_def, mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
  nlinarith
/-- Subgradient variational inequality for `Matrix.offDiagL1Norm`. -/
theorem IsOffDiagSubgrad.offDiagL1Norm_add_trace_le {Θ Z : Matrix V V ℝ}
    (hZ : IsOffDiagSubgrad Θ Z) (Θ' : Matrix V V ℝ) :
    offDiagL1Norm Θ + (Zᵀ * (Θ' - Θ)).trace ≤ offDiagL1Norm Θ' := by
  classical
  have htr : (Zᵀ * (Θ' - Θ)).trace =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, Z i j * (Θ' i j - Θ i j) := by
    rw [show (Zᵀ * (Θ' - Θ)).trace = ∑ j : V, ∑ i : V, Z i j * (Θ' i j - Θ i j) by
      simp [trace, diag_apply, Matrix.mul_apply], Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hZ.1 i, zero_mul, zero_add]
  rw [htr, offDiagL1Norm_def, offDiagL1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨habs, hmul⟩ := hZ.2 i j (Finset.ne_of_mem_erase hj).symm
  have hle : Z i j * Θ' i j ≤ |Θ' i j| := (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans_eq (one_mul _)
  linarith
/-- Symmetric form of the subgradient inequality for `Matrix.offDiagL1Norm`. -/
theorem IsOffDiagSubgrad.offDiagL1Norm_add_trace_le_of_isSymm {Θ Z : Matrix V V ℝ}
    (hZ : IsOffDiagSubgrad Θ Z) (hZsym : Z.IsSymm) (Θ' : Matrix V V ℝ) :
    offDiagL1Norm Θ + (Z * (Θ' - Θ)).trace ≤ offDiagL1Norm Θ' := by
  simpa only [hZsym.eq] using hZ.offDiagL1Norm_add_trace_le Θ'
/-- **Strict KKT sufficiency on a support subspace**. -/
theorem glassoLoss_lt_of_kkt_on_support [DecidableEq V] {C Θ Z : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hΘ : Θ.PosDef) (hZ : IsOffDiagSubgrad Θ Z) (hZsym : Z.IsSymm)
    {S : Set (V × V)} (hΘS : ∀ i j, (i, j) ∉ S → Θ i j = 0)
    (hkkt : ∀ i j, (i, j) ∈ S → (-Θ⁻¹ + C + lam • Z) i j = 0)
    {Θ' : Matrix V V ℝ} (hΘ' : Θ'.PosDef) (hΘ'S : ∀ i j, (i, j) ∉ S → Θ' i j = 0)
    (hne : Θ' ≠ Θ) : glassoLoss C lam Θ < glassoLoss C lam Θ' := by
  have hlog := log_det_lt_add_trace_mul_sub hΘ hΘ' hne.symm
  have hpen := hZ.offDiagL1Norm_add_trace_le_of_isSymm hZsym Θ'
  have htr_eq : ((-Θ⁻¹ + C + lam • Z) * (Θ' - Θ)).trace =
      -(Θ⁻¹ * (Θ' - Θ)).trace + (C * (Θ' - Θ)).trace + lam * (Z * (Θ' - Θ)).trace := by
    simp [add_mul, neg_mul, trace_add, trace_neg, trace_smul]
  have htr_zero : ((-Θ⁻¹ + C + lam • Z) * (Θ' - Θ)).trace = 0 := by
    simp only [trace, diag_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : (i, j) ∈ S
      · rw [hkkt i j hij, zero_mul]
      · rw [Matrix.sub_apply, sym_apply (real_isSymm hΘ'.isHermitian),
          sym_apply (real_isSymm hΘ.isHermitian), hΘ'S i j hij, hΘS i j hij, sub_self, mul_zero]
  simp only [glassoLoss_def]
  nlinarith [show (C * (Θ' - Θ)).trace = (C * Θ').trace - (C * Θ).trace by rw [mul_sub, trace_sub]]
/-- **Strict KKT sufficiency on the full positive-definite cone**. -/
theorem glassoLoss_lt_of_kkt [DecidableEq V] {C Θ Z : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hΘ : Θ.PosDef) (hZ : IsOffDiagSubgrad Θ Z) (hZsym : Z.IsSymm)
    (hkkt : -Θ⁻¹ + C + lam • Z = 0) {Θ' : Matrix V V ℝ} (hΘ' : Θ'.PosDef) (hne : Θ' ≠ Θ) :
    glassoLoss C lam Θ < glassoLoss C lam Θ' :=
  glassoLoss_lt_of_kkt_on_support hlam hΘ hZ hZsym (S := Set.univ)
    (fun _ _ h ↦ False.elim (h (Set.mem_univ _))) (fun i j _ ↦ congrFun (congrFun hkkt i) j)
    hΘ' (fun _ _ h ↦ False.elim (h (Set.mem_univ _))) hne
/-- Non-strict `IsMinOn` version of KKT sufficiency on `{Θ' | Θ'.PosDef}`. -/
theorem isMinOn_glassoLoss_of_kkt [DecidableEq V] {C Θ Z : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hΘ : Θ.PosDef) (hZ : IsOffDiagSubgrad Θ Z) (hZsym : Z.IsSymm)
    (hkkt : -Θ⁻¹ + C + lam • Z = 0) :
    IsMinOn (glassoLoss C lam) {Θ' : Matrix V V ℝ | Θ'.PosDef} Θ := fun Θ' hΘ' ↦
  if hne : Θ' = Θ then hne ▸ le_rfl else (glassoLoss_lt_of_kkt hlam hΘ hZ hZsym hkkt hΘ' hne).le

omit [Fintype V] in
private lemma eventually_posDef_add_smul [Finite V] {Θ E : Matrix V V ℝ}
    (hΘ : Θ.PosDef) (hE : E.IsSymm) : ∀ᶠ t : ℝ in 𝓝 0, (Θ + t • E).PosDef := by
  have _ := Fintype.ofFinite V
  exact ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := V) (𝕜 := ℝ)).preimage
    (continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ Θ + t • E) by fun_prop) :
      Continuous fun t : ℝ ↦
        (⟨Θ, isHermitian_iff_isSelfAdjoint.mp hΘ.isHermitian⟩ : selfAdjoint (Matrix V V ℝ)) +
        t • ⟨E, isHermitian_iff_isSelfAdjoint.mp (real_isHerm hE)⟩)).mem_nhds (by simpa using hΘ)
private lemma trace_mul_single_one [DecidableEq V] (A : Matrix V V ℝ) (a b : V) :
    (A * single a b (1 : ℝ)).trace = A b a := by
  rw [trace, Finset.sum_eq_single b
    (fun i _ hi ↦ by simp [Matrix.mul_apply, single, hi.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp [Matrix.mul_apply, single]
private lemma offDiagL1Norm_add_smul_symBasis_ne [DecidableEq V] {Θ : Matrix V V ℝ}
    (hΘ : Θ.IsSymm) {i j : V} (hij : i ≠ j) (t : ℝ) :
    offDiagL1Norm (Θ + t • (single i j (1 : ℝ) + single j i 1)) =
      offDiagL1Norm Θ + 2 * (|Θ i j + t| - |Θ i j|) := by
  set E : Matrix V V ℝ := single i j (1 : ℝ) + single j i 1
  have hE : ∀ a b : V, E a b = (if i = a ∧ j = b then 1 else 0) +
      (if j = a ∧ i = b then 1 else 0) := fun a b ↦ by simp [E, single]
  rw [eq_add_of_sub_eq' (show offDiagL1Norm (Θ + t • E) - offDiagL1Norm Θ =
    ∑ a : V, ∑ b ∈ Finset.univ.erase a, (|(Θ + t • E) a b| - |Θ a b|) by
      rw [offDiagL1Norm_def, offDiagL1Norm_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm)]
  have hval : ∀ a : V, ∑ b ∈ Finset.univ.erase a, (|(Θ + t • E) a b| - |Θ a b|) =
      (if a = i then |Θ i j + t| - |Θ i j| else 0) +
      (if a = j then |Θ i j + t| - |Θ i j| else 0) := fun a ↦ by
    by_cases hai : a = i
    · subst hai; simp only [↓reduceIte, hij, add_zero]
      rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hE, hbj.symm, hij.symm])
        (fun hj ↦ absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj)]; simp [hE, hij]
    · by_cases haj : a = j
      · subst haj; simp only [hai, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hE, hbi.symm, hij])
          (fun hi ↦ absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi)]
        simp [hE, hij.symm, sym_apply hΘ]
      · simp only [hai, haj, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hE, Ne.symm hai, Ne.symm haj]
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
private lemma hasDerivAt_smooth_glasso [DecidableEq V] {C Θ E : Matrix V V ℝ} (hΘ : Θ.PosDef) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (Θ + t • E).det + (C * (Θ + t • E)).trace)
      ((-Θ⁻¹ + C) * E).trace 0 := by
  have htr : HasDerivAt (fun t : ℝ ↦ (C * (Θ + t • E)).trace) (C * E).trace 0 := by
    rw [show (fun t : ℝ ↦ (C * (Θ + t • E)).trace) =
        fun t ↦ (C * Θ).trace + t * (C * E).trace from
      funext fun t ↦ by rw [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (C * E).trace).const_add (C * Θ).trace
  convert (hasDerivAt_log_det_add_smul hΘ E).neg.add htr using 1
  rw [add_mul, neg_mul, trace_add, trace_neg]
/-- **KKT necessity on a symmetric support subspace**. -/
theorem exists_kkt_of_isMinOn_support [DecidableEq V] {C Θ : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hC : C.IsSymm) {S : Set (V × V)}
    (hSdiag : ∀ i : V, (i, i) ∈ S) (hSsym : ∀ i j : V, (i, j) ∈ S → (j, i) ∈ S)
    (hΘ : Θ.PosDef) (hΘS : ∀ i j, (i, j) ∉ S → Θ i j = 0)
    (hmin : IsMinOn (glassoLoss C lam)
      {Θ' : Matrix V V ℝ | Θ'.PosDef ∧ ∀ i j, (i, j) ∉ S → Θ' i j = 0} Θ) :
    ∃ Z : Matrix V V ℝ, Z.IsSymm ∧ IsOffDiagSubgrad Θ Z ∧
      ∀ i j : V, (i, j) ∈ S → (-Θ⁻¹ + C + lam • Z) i j = 0 := by
  have hΘsym := real_isSymm hΘ.isHermitian; have hΘinv_sym := real_isSymm hΘ.isHermitian.inv
  have hdiag : ∀ i : V, (-Θ⁻¹ + C) i i = 0 := fun i ↦ by
    let E : Matrix V V ℝ := single i i (1 : ℝ)
    let g : ℝ → ℝ := fun t ↦ glassoLoss C lam (Θ + t • E)
    have hoff_eq : ∀ t : ℝ, offDiagL1Norm (Θ + t • E) = offDiagL1Norm Θ := fun t ↦ by
      rw [offDiagL1Norm_def, offDiagL1Norm_def]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
        simp [E, single, show ¬ (i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦
          (Finset.ne_of_mem_erase hb) (h2.symm.trans h1)]
    have hderiv : HasDerivAt g ((-Θ⁻¹ + C) i i) 0 := by
      rw [show g = fun t ↦ (-Real.log (Θ + t • E).det + (C * (Θ + t • E)).trace) +
        lam * offDiagL1Norm Θ from funext fun t ↦ by simp only [g, glassoLoss_def, hoff_eq]]
      simpa [E, trace_mul_single_one] using
        (hasDerivAt_smooth_glasso (C := C) (E := E) hΘ).add_const (lam * offDiagL1Norm Θ)
    have hloc : IsLocalMin g 0 := by
      have hEs : E.IsSymm := by rw [IsSymm, transpose_single]
      filter_upwards [eventually_posDef_add_smul hΘ hEs] with t ht
      have hle : glassoLoss C lam Θ ≤ glassoLoss C lam (Θ + t • E) := hmin ⟨ht, fun a b hab ↦ by
        simp [E, single, hΘS a b hab, show ¬ (i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦
          hab (h1 ▸ h2 ▸ hSdiag i)]⟩
      simpa [g] using hle
    exact hderiv.deriv ▸ hloc.deriv_eq_zero
  have hoff : ∀ i j : V, i ≠ j → (i, j) ∈ S →
      (Θ i j ≠ 0 → (-Θ⁻¹ + C) i j + lam * (if 0 < Θ i j then 1 else -1) = 0) ∧
      (Θ i j = 0 → |(-Θ⁻¹ + C) i j| ≤ lam) := fun i j hij hijS ↦ by
    let E : Matrix V V ℝ := single i j (1 : ℝ) + single j i 1
    let f : ℝ → ℝ := fun t ↦ -Real.log (Θ + t • E).det + (C * (Θ + t • E)).trace
    have hf_d : HasDerivAt f (2 * (-Θ⁻¹ + C) i j) 0 := by
      convert hasDerivAt_smooth_glasso (C := C) (E := E) hΘ using 1
      rw [mul_add, trace_add, trace_mul_single_one, trace_mul_single_one, Matrix.add_apply,
        Matrix.neg_apply, Matrix.add_apply, Matrix.neg_apply, sym_apply hΘinv_sym, sym_apply hC]
      ring
    have hmin_t : ∀ᶠ t : ℝ in 𝓝 0, f 0 ≤ f t + 2 * lam * (|Θ i j + t| - |Θ i j|) := by
      have hEs : E.IsSymm := by
        rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm]
      filter_upwards [eventually_posDef_add_smul hΘ hEs] with t ht
      have hle : glassoLoss C lam Θ ≤ glassoLoss C lam (Θ + t • E) := hmin ⟨ht, fun a b hab ↦ by
        simp [E, single, hΘS a b hab, show ¬ (i = a ∧ j = b) from fun ⟨h1, h2⟩ ↦
          hab (h1 ▸ h2 ▸ hijS), show ¬ (j = a ∧ i = b) from fun ⟨h1, h2⟩ ↦
          hab (h1 ▸ h2 ▸ hSsym i j hijS)]⟩
      rw [glassoLoss_def, glassoLoss_def, offDiagL1Norm_add_smul_symBasis_ne hΘsym hij t] at hle
      have hf0 : f 0 = -Real.log Θ.det + (C * Θ).trace := by simp [f]
      dsimp only [f] at hle ⊢; linarith
    refine ⟨fun hne0 ↦ ?_, fun h0 ↦ abs_le.mpr ?_⟩
    · let sgn : ℝ := if 0 < Θ i j then 1 else -1
      have habs_ev : ∀ᶠ t : ℝ in 𝓝 0, |Θ i j + t| - |Θ i j| = sgn * t := by
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · filter_upwards [Iio_mem_nhds (neg_pos.mpr hlt)] with t (ht : t < -Θ i j)
          rw [show sgn = -1 by simp [sgn, not_lt.mpr hlt.le], abs_of_neg hlt,
            abs_of_neg (by linarith)]; ring
        · filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hgt)] with t (ht : -Θ i j < t)
          rw [show sgn = 1 by simp [sgn, hgt], abs_of_pos hgt, abs_of_pos (by linarith)]; ring
      have hloc : IsLocalMin (fun t ↦ f t + 2 * lam * (sgn * t)) 0 := by
        filter_upwards [hmin_t, habs_ev] with t ht habs
        change f 0 + 2 * lam * (sgn * 0) ≤ f t + 2 * lam * (sgn * t); rw [habs] at ht; linarith
      have hd : HasDerivAt (fun t ↦ f t + 2 * lam * (sgn * t))
          (2 * (-Θ⁻¹ + C) i j + 2 * lam * sgn) 0 :=
        hf_d.add (by simpa [mul_assoc] using (hasDerivAt_id (0 : ℝ)).const_mul (2 * lam * sgn))
      linarith [hd.deriv ▸ hloc.deriv_eq_zero]
    · have hright : 0 ≤ 2 * (-Θ⁻¹ + C) i j + 2 * lam := ge_of_tendsto
        (by simpa [slope_def_field, div_eq_inv_mul] using
          hf_d.tendsto_slope_zero_right.add_const (2 * lam)) <| by
        filter_upwards [nhdsWithin_le_nhds hmin_t, self_mem_nhdsWithin] with t ht (hp : 0 < t)
        rw [h0, zero_add, abs_zero, sub_zero, abs_of_pos hp] at ht
        exact (show t⁻¹ * (f t - f 0 + 2 * lam * t) = t⁻¹ * (f t - f 0) + 2 * lam by
          field_simp [hp.ne']) ▸ mul_nonneg (inv_nonneg.mpr hp.le) (by linarith)
      have hleft : 2 * (-Θ⁻¹ + C) i j - 2 * lam ≤ 0 := le_of_tendsto
        (by simpa [slope_def_field, div_eq_inv_mul] using
          hf_d.tendsto_slope_zero_left.sub_const (2 * lam)) <| by
        filter_upwards [nhdsWithin_le_nhds hmin_t, self_mem_nhdsWithin] with t ht (hn : t < 0)
        rw [h0, zero_add, abs_zero, sub_zero, abs_of_neg hn] at ht
        exact (show t⁻¹ * (f t - f 0 - 2 * lam * t) = t⁻¹ * (f t - f 0) - 2 * lam by
          field_simp [hn.ne]) ▸ mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hn.le)
            (by linarith)
      exact ⟨by linarith, by linarith⟩
  classical
  let Z : Matrix V V ℝ := Matrix.of fun i j ↦
    if i = j then 0 else if (i, j) ∈ S then
      if Θ i j = 0 then (Θ⁻¹ - C) i j / lam else if 0 < Θ i j then 1 else -1 else 0
  have hZsym : Z.IsSymm := by
    ext i j; simp only [transpose_apply, Z, of_apply]; by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]; by_cases hS : (i, j) ∈ S
      · simp only [hS, hSsym i j hS, ↓reduceIte, Matrix.sub_apply, sym_apply hΘsym,
          sym_apply hΘinv_sym, sym_apply hC]
      · simp [hS, show (j, i) ∉ S from fun h ↦ hS (hSsym j i h)]
  have hZsub : IsOffDiagSubgrad Θ Z := ⟨fun i ↦ by simp [Z], fun i j hij ↦ by
    simp only [Z, of_apply, hij, ↓reduceIte]; by_cases hS : (i, j) ∈ S
    · simp only [hS, ↓reduceIte]; by_cases h0 : Θ i j = 0
      · simp only [h0, ↓reduceIte, mul_zero, abs_zero, and_true]
        rw [abs_div, abs_of_pos hlam, div_le_one hlam,
          show (Θ⁻¹ - C) i j = -((-Θ⁻¹ + C) i j) by simp; ring, abs_neg]
        exact (hoff i j hij hS).2 h0
      · simp only [h0, ↓reduceIte]; by_cases hpos : 0 < Θ i j
        · simp [hpos, abs_of_pos hpos]
        · simp [hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) h0)]
    · simp [hS, hΘS i j hS]⟩
  refine ⟨Z, hZsym, hZsub, fun i j hijS ↦ ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; by_cases hij : i = j
  · subst hij; rw [hZsub.1 i, mul_zero, add_zero]; exact hdiag i
  · rw [show Z i j = if Θ i j = 0 then (Θ⁻¹ - C) i j / lam else if 0 < Θ i j then 1 else -1 by
      simp [Z, hij, hijS]]
    by_cases h0 : Θ i j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, mul_div_cancel₀ _ hlam.ne']; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; exact (hoff i j hij hijS).1 h0
/-- **KKT necessity on the full positive-definite cone**. -/
theorem exists_kkt_of_isMinOn [DecidableEq V] {C Θ : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hC : C.IsSymm) (hΘ : Θ.PosDef)
    (hmin : IsMinOn (glassoLoss C lam) {Θ' : Matrix V V ℝ | Θ'.PosDef} Θ) :
    ∃ Z : Matrix V V ℝ, Z.IsSymm ∧ IsOffDiagSubgrad Θ Z ∧ -Θ⁻¹ + C + lam • Z = 0 := by
  obtain ⟨Z, hZsym, hZsub, hkkt⟩ := exists_kkt_of_isMinOn_support hlam hC (S := Set.univ)
    (fun _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _) hΘ
    (fun _ _ h ↦ False.elim (h (Set.mem_univ _))) (fun Θ' hΘ' ↦ hmin hΘ'.1)
  exact ⟨Z, hZsym, hZsub, by ext i j; exact hkkt i j (Set.mem_univ _)⟩
/-- **Complete KKT characterization** of Graphical Lasso minimizers on `{Θ' | Θ'.PosDef}`. -/
theorem isMinOn_glassoLoss_posDef_iff_kkt [DecidableEq V] {C Θ : Matrix V V ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hC : C.IsSymm) (hΘ : Θ.PosDef) :
    IsMinOn (glassoLoss C lam) {Θ' : Matrix V V ℝ | Θ'.PosDef} Θ ↔
      ∃ Z : Matrix V V ℝ, Z.IsSymm ∧ IsOffDiagSubgrad Θ Z ∧ -Θ⁻¹ + C + lam • Z = 0 :=
  ⟨exists_kkt_of_isMinOn hlam hC hΘ, fun ⟨_, hZsym, hZsub, hkkt⟩ ↦
    isMinOn_glassoLoss_of_kkt hlam.le hΘ hZsub hZsym hkkt⟩
private lemma trace_mul_nonneg {C Θ : Matrix V V ℝ} (hC : C.PosSemidef) (hΘ : Θ.PosDef) :
    0 ≤ (C * Θ).trace := by
  classical
  obtain ⟨B, hB⟩ := hΘ.exists_generalLinearGroup_mul_transpose_eq
  rw [show (C * Θ).trace = ((B : Matrix V V ℝ)ᵀ * C * (B : Matrix V V ℝ)).trace by
    rw [← hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]]
  exact (by simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hC.mul_mul_conjTranspose_same (B : Matrix V V ℝ)ᵀ : PosSemidef _).trace_nonneg
omit [Fintype V] in
private lemma posDef_quad_two {Θ : Matrix V V ℝ} (hΘ : Θ.PosSemidef) (i j : V) (a b : ℝ) :
    0 ≤ a ^ 2 * Θ i i + 2 * a * b * Θ i j + b ^ 2 * Θ j j := by
  classical
  have hnn := hΘ.2 (Finsupp.single i a + Finsupp.single j b)
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      simp [Finsupp.sum, add_mul, Finset.sum_add_distrib]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add]),
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])] at hnn
  simp only [Finsupp.sum_single_index, mul_zero, star_trivial,
    sym_apply (real_isSymm hΘ.isHermitian) i j] at hnn; linarith
omit [Fintype V] in
private lemma posDef_diag_and_abs {Θ : Matrix V V ℝ} (hΘ : Θ.PosDef) :
    (∀ i : V, 0 < Θ i i) ∧ ∀ i j : V, |Θ i j| ≤ (Θ i i + Θ j j) / 2 := by
  classical
  refine ⟨fun i ↦ ?_, fun i j ↦ abs_le.mpr ⟨by linarith [posDef_quad_two hΘ.posSemidef i j 1 1],
    by linarith [posDef_quad_two hΘ.posSemidef i j 1 (-1)]⟩⟩
  have h1 : Finsupp.single i (1 : ℝ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  simpa [Finsupp.sum_single_index] using hΘ.2 h1
/-- **Coercivity, existence, and uniqueness on a support subspace**. -/
theorem existsUnique_isMinOn_glassoLoss_support [Nonempty V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef) (hCdiag : ∀ i : V, 0 < C i i)
    {lam : ℝ} (hlam : 0 < lam) {S : Set (V × V)} (hSdiag : ∀ i : V, (i, i) ∈ S) :
    ∃! Θ : Matrix V V ℝ, (Θ.PosDef ∧ ∀ i j, (i, j) ∉ S → Θ i j = 0) ∧
      IsMinOn (glassoLoss C lam) {Θ' : Matrix V V ℝ | Θ'.PosDef ∧ ∀ i j, (i, j) ∉ S → Θ' i j = 0}
        Θ := by
  let Dset : Set (Matrix V V ℝ) := {Θ' | Θ'.PosDef ∧ ∀ i j, (i, j) ∉ S → Θ' i j = 0}
  have h1mem : (1 : Matrix V V ℝ) ∈ Dset :=
    ⟨PosDef.one, fun i j hij ↦ one_apply_ne fun h ↦ by subst h; exact hij (hSdiag i)⟩
  let cMin := Finset.univ.inf' Finset.univ_nonempty (fun i : V ↦ C i i)
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hCdiag i
  let θ := min 1 (lam / (2 * (1 + maxEntryNorm C)))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hlam (by linarith [maxEntryNorm_nonneg C]))
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_mul : θ * maxEntryNorm C ≤ lam / 2 := by
    have hle : θ ≤ lam / (2 * (1 + maxEntryNorm C)) := min_le_right _ _
    have := (le_div_iff₀ (show 0 < 2 * (1 + maxEntryNorm C) by
      linarith [maxEntryNorm_nonneg C])).mp hle
    nlinarith [maxEntryNorm_nonneg C, hθ_pos]
  let η := min (θ * cMin) (lam / 2)
  have hη_pos : 0 < η := lt_min (mul_pos hθ_pos hcMin_pos) (half_pos hlam)
  have hη1 : η ≤ θ * cMin := min_le_left _ _; have hη2 : η ≤ lam / 2 := min_le_right _ _
  let M := (2 / η) * (C.trace + (Fintype.card V : ℝ) * (-Real.log (η / 2) - 1)); let R := max 1 M
  have hbound : ∀ Θ ∈ Dset, glassoLoss C lam Θ ≤ C.trace →
      (∀ i j : V, |Θ i j| ≤ R) ∧ Real.exp (-C.trace) ≤ Θ.det := fun Θ ⟨hΘ, _⟩ hle ↦ by
    have hCΘ_nn := trace_mul_nonneg hC hΘ; have hdiag_pos := (posDef_diag_and_abs hΘ).1
    have hsplit : (C * Θ).trace =
        (∑ i : V, C i i * Θ i i) + ∑ i : V, ∑ j ∈ Finset.univ.erase i, C i j * Θ j i := by
      simp only [trace, diag_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_apply]
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ C i j * Θ j i) (Finset.mem_univ i)).symm
    have hoff_bd : -maxEntryNorm C * offDiagL1Norm Θ ≤
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, C i j * Θ j i := by
      rw [offDiagL1Norm_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le <| by
        rw [abs_mul, sym_apply (real_isSymm hΘ.isHermitian)]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_maxEntryNorm C i j) (abs_nonneg _)
    have hdiag_bd : cMin * ∑ i : V, Θ i i ≤ ∑ i : V, C i i * Θ i i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hdiag_pos i).le
    have hco : η * (∑ i : V, Θ i i + offDiagL1Norm Θ) ≤
        (C * Θ).trace + lam * offDiagL1Norm Θ := by
      have h1 : θ * (C * Θ).trace ≤ (C * Θ).trace := by nlinarith
      have h2 : θ * (cMin * ∑ i : V, Θ i i) - (θ * maxEntryNorm C) * offDiagL1Norm Θ ≤
          θ * (C * Θ).trace := by rw [hsplit]; nlinarith
      have hsum_nn : 0 ≤ ∑ i : V, Θ i i := Finset.sum_nonneg fun i _ ↦ (hdiag_pos i).le
      nlinarith [offDiagL1Norm_nonneg Θ]
    simp only [glassoLoss_def] at hle
    have hlg : Real.log Θ.det ≤
        (η / 2) * (∑ i : V, Θ i i) + (Fintype.card V : ℝ) * (-Real.log (η / 2) - 1) := by
      have hα : 0 < η / 2 := half_pos hη_pos; have htan := log_det_le_trace_sub_card (hΘ.smul hα)
      rw [det_smul, Real.log_mul (pow_pos hα _).ne' hΘ.det_pos.ne', Real.log_pow,
        trace_smul, smul_eq_mul] at htan
      change _ ≤ (η / 2) * (∑ i : V, Θ i i) - _ at htan; linarith
    have htr_M : ∑ i : V, Θ i i ≤ M := by
      dsimp [M]; rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos]; nlinarith [offDiagL1Norm_nonneg Θ]
    have hdiag_le : ∀ i : V, Θ i i ≤ R := fun i ↦
      (Finset.single_le_sum (fun k _ ↦ (hdiag_pos k).le) (Finset.mem_univ i)).trans
        (htr_M.trans (le_max_right 1 M))
    refine ⟨fun i j ↦ ((posDef_diag_and_abs hΘ).2 i j).trans
      (by linarith [hdiag_le i, hdiag_le j]), ?_⟩
    simpa only [Real.exp_log hΘ.det_pos] using
      Real.exp_le_exp.mpr (show -C.trace ≤ Real.log Θ.det by nlinarith [offDiagL1Norm_nonneg Θ])
  let eps := Real.exp (-C.trace)
  let K : Set (Matrix V V ℝ) :=
    {Θ | Θ.PosSemidef ∧ (∀ i j, (i, j) ∉ S → Θ i j = 0) ∧ (∀ i j, |Θ i j| ≤ R) ∧ eps ≤ Θ.det}
  have h1K : (1 : Matrix V V ℝ) ∈ K :=
    have h1bd := hbound 1 h1mem (by rw [glassoLoss_one])
    ⟨PosDef.one.posSemidef, h1mem.2, h1bd.1, h1bd.2⟩
  have hK_closed : IsClosed K := by
    rw [show K = {A : Matrix V V ℝ | A.PosSemidef} ∩
        ((⋂ i, ⋂ j, ⋂ (_ : (i, j) ∉ S), {Θ : Matrix V V ℝ | Θ i j = 0}) ∩
          ((⋂ i, ⋂ j, {Θ : Matrix V V ℝ | |Θ i j| ≤ R}) ∩ {Θ | eps ≤ Θ.det})) by
      ext; simp [K]]
    exact isClosed_setOfPred_posSemidef.inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
          continuous_const).inter (isClosed_le continuous_const continuous_id.matrix_det)))
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hK_closed fun Θ hΘ i _ j _ ↦ abs_le.mp (hΘ.2.2.1 i j)
  have hK_pd : ∀ Θ ∈ K, Θ.PosDef := fun Θ hΘ ↦
    hΘ.1.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le (Real.exp_pos _) hΘ.2.2.2).ne'
  have hcont : ContinuousOn (glassoLoss C lam) K :=
    ((ContinuousOn.neg (ContinuousOn.log continuous_id.matrix_det.continuousOn
      fun Θ hΘ ↦ (hK_pd Θ hΘ).det_pos.ne')).add
      ((continuous_const.matrix_mul continuous_id).matrix_trace).continuousOn).add
      (continuous_const.mul continuous_offDiagL1Norm).continuousOn
  obtain ⟨Θhat, hΘhat_K, hΘhat_min⟩ := hK_comp.exists_isMinOn ⟨1, h1K⟩ hcont
  have hΘhat_D : Θhat ∈ Dset := ⟨hK_pd Θhat hΘhat_K, hΘhat_K.2.1⟩
  have hΘhat_global : IsMinOn (glassoLoss C lam) Dset Θhat := fun Θ' hΘ' ↦ by
    by_cases hle : glassoLoss C lam Θ' ≤ C.trace
    · have hbd := hbound Θ' hΘ' hle; exact hΘhat_min ⟨hΘ'.1.posSemidef, hΘ'.2, hbd.1, hbd.2⟩
    · exact (hΘhat_min h1K).trans ((glassoLoss_one C lam).symm ▸ (not_le.mp hle).le)
  refine ⟨Θhat, ⟨hΘhat_D, hΘhat_global⟩, fun Θ' ⟨hΘ'D, hΘ'min⟩ ↦ ?_⟩; by_contra hne
  have hstrict := (strictConvexOn_glassoLoss_posDef C hlam.le).2 hΘ'D.1 hΘhat_D.1 hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmidD : (1 / 2 : ℝ) • Θ' + (1 / 2 : ℝ) • Θhat ∈ Dset :=
    ⟨(hΘ'D.1.smul (by norm_num)).add (hΘhat_D.1.smul (by norm_num)),
      fun i j hij ↦ by simp [hΘ'D.2 i j hij, hΘhat_D.2 i j hij]⟩
  have h1 : glassoLoss C lam Θ' ≤ glassoLoss C lam ((1 / 2 : ℝ) • Θ' + (1 / 2 : ℝ) • Θhat) :=
    hΘ'min hmidD
  have h2 : glassoLoss C lam Θ' ≤ glassoLoss C lam Θhat := hΘ'min hΘhat_D
  have h3 : glassoLoss C lam Θhat ≤ glassoLoss C lam Θ' := hΘhat_global hΘ'D
  simp only [smul_eq_mul] at hstrict; linarith
/-- **Global coercivity, existence, and uniqueness** on `{Θ | Θ.PosDef}`. -/
theorem existsUnique_isMinOn_glassoLoss_posDef [Nonempty V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef) (hCdiag : ∀ i : V, 0 < C i i)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! Θ : Matrix V V ℝ, Θ.PosDef ∧
      IsMinOn (glassoLoss C lam) {Θ' : Matrix V V ℝ | Θ'.PosDef} Θ := by
  obtain ⟨Θ, ⟨⟨hΘpd, _⟩, hmin⟩, huniq⟩ := existsUnique_isMinOn_glassoLoss_support
    (S := Set.univ) hC hCdiag hlam (fun _ ↦ Set.mem_univ _)
  have heq : {Θ' : Matrix V V ℝ | Θ'.PosDef ∧ ∀ i j, (i, j) ∉ (Set.univ : Set (V × V)) →
      Θ' i j = 0} = {Θ' : Matrix V V ℝ | Θ'.PosDef} := by ext Θ'; simp
  rw [heq] at hmin
  exact ⟨Θ, ⟨hΘpd, hmin⟩, fun Θ' ⟨hΘ'pd, hΘ'min⟩ ↦
    huniq Θ' ⟨⟨hΘ'pd, fun _ _ h ↦ False.elim (h (Set.mem_univ _))⟩, heq ▸ hΘ'min⟩⟩
end GlassoObjective
/-! ### 3. Support Geometry, Kronecker Hessian, Mutual Incoherence, and Primal-Dual Witness -/
section PrimalDualWitness
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Augmented graphical support of `Ω : Matrix V V ℝ`: diagonal pairs and nonzero entries. -/
noncomputable def glassoSupport (Ω : Matrix V V ℝ) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ p.1 = p.2 ∨ Ω p.1 p.2 ≠ 0
/-- Definitional expansion of `Matrix.glassoSupport`. -/
theorem glassoSupport_def (Ω : Matrix V V ℝ)
    [DecidablePred fun p : V × V ↦ p.1 = p.2 ∨ Ω p.1 p.2 ≠ 0] :
    glassoSupport Ω = Finset.univ.filter fun p : V × V ↦ p.1 = p.2 ∨ Ω p.1 p.2 ≠ 0 := by
  dsimp [glassoSupport]; congr!
@[simp, grind =] theorem mem_glassoSupport_iff (Ω : Matrix V V ℝ) (p : V × V) :
    p ∈ glassoSupport Ω ↔ p.1 = p.2 ∨ Ω p.1 p.2 ≠ 0 := by classical simp [glassoSupport]
/-- Every diagonal pair `(i, i)` belongs to `Matrix.glassoSupport Ω`. -/
theorem diag_mem_glassoSupport (Ω : Matrix V V ℝ) (i : V) : (i, i) ∈ glassoSupport Ω :=
  (mem_glassoSupport_iff Ω (i, i)).mpr (Or.inl rfl)
/-- For symmetric `Ω`, `Matrix.glassoSupport Ω` is closed under swapping coordinates. -/
theorem swap_mem_glassoSupport_of_isSymm {Ω : Matrix V V ℝ} (hΩ : Ω.IsSymm) {p : V × V}
    (hp : p ∈ glassoSupport Ω) : p.swap ∈ glassoSupport Ω := by
  rw [mem_glassoSupport_iff] at hp ⊢
  exact hp.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (by rwa [Prod.fst_swap, Prod.snd_swap,
    sym_apply hΩ])
/-- Number of nonzero off-diagonal entries of `Ω : Matrix V V ℝ`. -/
noncomputable def offDiagSupportCard (Ω : Matrix V V ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ Ω p.1 p.2 ≠ 0).card
/-- Definitional expansion of `Matrix.offDiagSupportCard`. -/
theorem offDiagSupportCard_def (Ω : Matrix V V ℝ)
    [DecidablePred fun p : V × V ↦ p.1 ≠ p.2 ∧ Ω p.1 p.2 ≠ 0] :
    offDiagSupportCard Ω =
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ Ω p.1 p.2 ≠ 0).card := by
  dsimp [offDiagSupportCard]; congr!
/-- Cardinality decomposition `(glassoSupport Ω).card = offDiagSupportCard Ω + Fintype.card V`. -/
theorem card_glassoSupport (Ω : Matrix V V ℝ) :
    (glassoSupport Ω).card = offDiagSupportCard Ω + Fintype.card V := by
  classical
  let offSet := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ Ω p.1 p.2 ≠ 0
  let diagSet := Finset.univ.image fun i : V ↦ (i, i)
  have hdisj : Disjoint offSet diagSet := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp2; exact (Finset.mem_filter.mp hp1).2.1 rfl
  have hunion : glassoSupport Ω = offSet ∪ diagSet := by
    ext ⟨a, b⟩; simp only [mem_glassoSupport_iff, Finset.mem_union, offSet, diagSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr ⟨a, Prod.ext rfl h⟩) fun h ↦
      if hab : a = b then Or.inr ⟨a, Prod.ext rfl hab⟩ else Or.inl ⟨hab, h⟩,
      fun h ↦ h.elim (fun ⟨_, h⟩ ↦ Or.inr h) fun ⟨i, hi⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi; exact Or.inl rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h, Finset.card_univ,
    offDiagSupportCard_def]
/-- Maximum row degree `d` of `Matrix.glassoSupport Ω` (including diagonal entries). -/
noncomputable def maxSupportRowCard (Ω : Matrix V V ℝ) : ℕ := by
  classical exact Finset.univ.sup fun i : V ↦ (Finset.univ.filter fun j ↦ i = j ∨ Ω i j ≠ 0).card
/-- Definitional expansion of `Matrix.maxSupportRowCard`. -/
theorem maxSupportRowCard_def (Ω : Matrix V V ℝ)
    [∀ i : V, DecidablePred fun j : V ↦ i = j ∨ Ω i j ≠ 0] :
    maxSupportRowCard Ω =
      Finset.univ.sup fun i : V ↦ (Finset.univ.filter fun j : V ↦ i = j ∨ Ω i j ≠ 0).card := by
  dsimp [maxSupportRowCard]; congr!
/-- On any nonempty `V`, `1 ≤ maxSupportRowCard Ω` because each row contains `(i, i)`. -/
theorem one_le_maxSupportRowCard [Nonempty V] (Ω : Matrix V V ℝ) : 1 ≤ maxSupportRowCard Ω := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  exact (Finset.one_le_card.mpr ⟨i, by simp⟩).trans (Finset.le_sup (f := fun k : V ↦
    (Finset.univ.filter fun j : V ↦ k = j ∨ Ω k j ≠ 0).card) (Finset.mem_univ i))
/-- Row-$\ell_1$ norm bound for matrices supported on `Matrix.glassoSupport Ω`. -/
theorem maxRowL1Norm_le_maxSupportRowCard_mul_maxEntryNorm {Ω Δ : Matrix V V ℝ}
    (hΔ : ∀ i j : V, (i, j) ∉ glassoSupport Ω → Δ i j = 0) :
    maxRowL1Norm Δ ≤ (maxSupportRowCard Ω : ℝ) * maxEntryNorm Δ := by
  classical
  refine (maxRowL1Norm_le_iff Δ).mpr ⟨mul_nonneg (Nat.cast_nonneg _) (maxEntryNorm_nonneg Δ),
    fun i ↦ ?_⟩
  let rowS := Finset.univ.filter fun j : V ↦ i = j ∨ Ω i j ≠ 0
  have hrow_eq : rowL1Norm Δ i = ∑ j ∈ rowS, ‖Δ i j‖ :=
    (rowL1Norm_def Δ i).trans <| (Finset.sum_subset (Finset.subset_univ rowS) fun j _ hj ↦ by
      rw [hΔ i j (by simpa [rowS, mem_glassoSupport_iff] using hj), norm_zero]).symm
  have hcard : rowS.card ≤ maxSupportRowCard Ω := Finset.le_sup
    (f := fun k : V ↦ (Finset.univ.filter fun j : V ↦ k = j ∨ Ω k j ≠ 0).card) (Finset.mem_univ i)
  exact hrow_eq ▸ ((Finset.sum_le_sum fun j _ ↦ norm_apply_le_maxEntryNorm Δ i j).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (maxEntryNorm_nonneg Δ))
open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound for matrices supported on `Matrix.glassoSupport Ω`. -/
theorem frobenius_norm_le_sqrt_card_glassoSupport_mul_maxEntryNorm {Ω Δ : Matrix V V ℝ}
    (hΔ : ∀ i j : V, (i, j) ∉ glassoSupport Ω → Δ i j = 0) :
    ‖Δ‖ ≤ Real.sqrt (glassoSupport Ω).card * maxEntryNorm Δ := by
  have hsq : ‖Δ‖ ^ 2 ≤ ((glassoSupport Ω).card : ℝ) * (maxEntryNorm Δ) ^ 2 := by
    rw [show ‖Δ‖ ^ 2 = ∑ p ∈ glassoSupport Ω, (Δ p.1 p.2) ^ 2 from by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        show (∑ i : V, ∑ j : V, Δ i j * Δ i j) = ∑ p : V × V, (Δ p.1 p.2) ^ 2 from by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm,
        ← Finset.sum_subset (Finset.subset_univ (glassoSupport Ω))]
      exact fun p _ hp ↦ by rw [hΔ p.1 p.2 hp, zero_pow two_ne_zero]]
    exact (Finset.sum_le_sum fun p _ ↦
      (sq_abs (Δ p.1 p.2)).symm ▸
        pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_maxEntryNorm Δ p.1 p.2) 2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
    (mul_nonneg (Real.sqrt_nonneg _) (maxEntryNorm_nonneg Δ))
/-- Restricted Kronecker Hessian $\Gamma_{SS} = [\Sigma \otimes \Sigma]_{SS}$ (with
$\Sigma = \Omega^{-1}$) indexed by `glassoSupport Ω`. -/
noncomputable def kroneckerHessianOnSupport (Ω : Matrix V V ℝ) :
    Matrix (glassoSupport Ω) (glassoSupport Ω) ℝ :=
  Matrix.of fun e₁ e₂ ↦ Ω⁻¹ e₁.val.1 e₂.val.1 * Ω⁻¹ e₁.val.2 e₂.val.2
/-- Definitional expansion of `Matrix.kroneckerHessianOnSupport`. -/
theorem kroneckerHessianOnSupport_def (Ω : Matrix V V ℝ) :
    kroneckerHessianOnSupport Ω =
      Matrix.of fun e₁ e₂ ↦ Ω⁻¹ e₁.val.1 e₂.val.1 * Ω⁻¹ e₁.val.2 e₂.val.2 := rfl
@[simp, grind =] theorem kroneckerHessianOnSupport_apply (Ω : Matrix V V ℝ)
    (e₁ e₂ : glassoSupport Ω) :
    kroneckerHessianOnSupport Ω e₁ e₂ = Ω⁻¹ e₁.val.1 e₂.val.1 * Ω⁻¹ e₁.val.2 e₂.val.2 := rfl
/-- Symmetry of `Matrix.kroneckerHessianOnSupport Ω` whenever `Ω` is symmetric. -/
theorem isSymm_kroneckerHessianOnSupport {Ω : Matrix V V ℝ} (hΩ : Ω.IsSymm) :
    (kroneckerHessianOnSupport Ω).IsSymm := by
  have hinv := real_isSymm (real_isHerm hΩ).inv
  ext e₁ e₂; simp only [transpose_apply, kroneckerHessianOnSupport_apply]
  rw [sym_apply hinv e₁.val.1 e₂.val.1, sym_apply hinv e₁.val.2 e₂.val.2]
private lemma sum_glassoSupport_eq_univ {Ω : Matrix V V ℝ} (f : V × V → ℝ)
    (hf : ∀ p : V × V, p ∉ glassoSupport Ω → f p = 0) :
    (∑ e : glassoSupport Ω, f e.val) = ∑ p : V × V, f p :=
  (Finset.sum_coe_sort (glassoSupport Ω) f).trans <|
    Finset.sum_subset (Finset.subset_univ (glassoSupport Ω)) fun p _ hp ↦ hf p hp
private lemma sum_kronecker_support_eq_sandwich {Ω Δ : Matrix V V ℝ} (hΩ : Ω.IsSymm)
    (hΔ : ∀ i j : V, (i, j) ∉ glassoSupport Ω → Δ i j = 0) (i j : V) :
    (∑ e' : glassoSupport Ω, (Ω⁻¹ i e'.val.1 * Ω⁻¹ j e'.val.2) * Δ e'.val.1 e'.val.2) =
      (Ω⁻¹ * Δ * Ω⁻¹) i j := by
  have hinv := real_isSymm (real_isHerm hΩ).inv
  rw [sum_glassoSupport_eq_univ (fun p : V × V ↦ (Ω⁻¹ i p.1 * Ω⁻¹ j p.2) * Δ p.1 p.2)
    (fun p hp ↦ by rw [hΔ p.1 p.2 hp, mul_zero]), Fintype.sum_prod_type, Matrix.mul_apply]
  trans ∑ a : V, ∑ b : V, Ω⁻¹ i a * Δ a b * Ω⁻¹ b j
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [sym_apply hinv j]; ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
/-- Action of `kroneckerHessianOnSupport Ω` on a matrix `Δ` supported on `glassoSupport Ω`. -/
theorem kroneckerHessianOnSupport_mulVec_of_support {Ω Δ : Matrix V V ℝ} (hΩ : Ω.IsSymm)
    (hΔ : ∀ i j : V, (i, j) ∉ glassoSupport Ω → Δ i j = 0) (e : glassoSupport Ω) :
    (kroneckerHessianOnSupport Ω *ᵥ fun e' : glassoSupport Ω ↦ Δ e'.val.1 e'.val.2) e =
      (Ω⁻¹ * Δ * Ω⁻¹) e.val.1 e.val.2 :=
  sum_kronecker_support_eq_sandwich hΩ hΔ e.val.1 e.val.2
/-- Positive definiteness of `Matrix.kroneckerHessianOnSupport Ω` whenever `Ω.PosDef`. -/
theorem posDef_kroneckerHessianOnSupport {Ω : Matrix V V ℝ} (hΩ : Ω.PosDef) :
    (kroneckerHessianOnSupport Ω).PosDef := by
  have hΩsym := real_isSymm hΩ.isHermitian
  obtain ⟨B, hB⟩ := hΩ.inv.exists_generalLinearGroup_mul_transpose_eq
  let Bm : Matrix V V ℝ := (B : Matrix V V ℝ)
  let Bi : Matrix V V ℝ := ((B⁻¹ : GeneralLinearGroup V ℝ) : Matrix V V ℝ)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨real_isHerm (isSymm_kroneckerHessianOnSupport hΩsym), fun v hv ↦ ?_⟩
  let M : Matrix V V ℝ := Matrix.of fun i j ↦
    if h : (i, j) ∈ glassoSupport Ω then v ⟨(i, j), h⟩ else 0
  have hM_supp : ∀ i j, (i, j) ∉ glassoSupport Ω → M i j = 0 := fun i j hij ↦ by
    dsimp [M]; rw [dite_eq_right_of_eq_false (eq_false hij)]
  have hM_mem : ∀ e : glassoSupport Ω, M e.val.1 e.val.2 = v e := fun e ↦ by
    dsimp [M]; rw [dite_eq_left_of_eq_true (eq_true e.property)]
  let W : Matrix V V ℝ := Bmᵀ * M * Bm
  have hW_ne : W ≠ 0 := fun h0 ↦ hv <| by
    have hM0 : M = 0 := calc
      M = (Biᵀ * Bmᵀ) * M * (Bm * Bi) := by
          rw [← transpose_mul, show Bm * Bi = 1 by simp [Bm, Bi], transpose_one, one_mul, mul_one]
      _ = Biᵀ * W * Bi := by simp only [W, Matrix.mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
    ext e; rw [← hM_mem e, congrFun (congrFun hM0 e.val.1) e.val.2]; rfl
  have htr : ∀ A C : Matrix V V ℝ,
      (Aᵀ * C).trace = ∑ i : V, ∑ j : V, A i j * C i j := fun A C ↦ by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]; rw [Finset.sum_comm]
  have hquad : star v ⬝ᵥ (kroneckerHessianOnSupport Ω *ᵥ v) = ∑ a : V, ∑ b : V, (W a b) ^ 2 := by
    have h1 : star v ⬝ᵥ (kroneckerHessianOnSupport Ω *ᵥ v) = (Mᵀ * (Ω⁻¹ * M * Ω⁻¹)).trace := by
      have hv_eq : v = fun e' : glassoSupport Ω ↦ M e'.val.1 e'.val.2 :=
        funext fun e' ↦ (hM_mem e').symm
      simp only [dotProduct, star_trivial]
      rw [show (∑ e : glassoSupport Ω, v e * (kroneckerHessianOnSupport Ω *ᵥ v) e) =
          ∑ e : glassoSupport Ω, M e.val.1 e.val.2 * (Ω⁻¹ * M * Ω⁻¹) e.val.1 e.val.2 from
        Finset.sum_congr rfl fun e _ ↦ by
          rw [hM_mem e, hv_eq, kroneckerHessianOnSupport_mulVec_of_support hΩsym hM_supp e],
        sum_glassoSupport_eq_univ (fun p : V × V ↦ M p.1 p.2 * (Ω⁻¹ * M * Ω⁻¹) p.1 p.2)
          (fun p hp ↦ by rw [hM_supp p.1 p.2 hp, zero_mul]),
        Fintype.sum_prod_type, htr]
    have h2 : (Mᵀ * (Ω⁻¹ * M * Ω⁻¹)).trace = (Wᵀ * W).trace := by
      rw [show Ω⁻¹ = Bm * Bmᵀ from hB.symm]
      calc (Mᵀ * (Bm * Bmᵀ * M * (Bm * Bmᵀ))).trace
          = ((Mᵀ * (Bm * Bmᵀ * M * Bm)) * Bmᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Bmᵀ * (Mᵀ * (Bm * Bmᵀ * M * Bm))).trace := Matrix.trace_mul_comm _ _
        _ = (Wᵀ * W).trace := by simp [W, transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, htr]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hquad]
  obtain ⟨a₀, b₀, hab⟩ : ∃ a b : V, W a b ≠ 0 := by
    by_contra h; push Not at h; exact hW_ne (by ext a b; exact h a b)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨a₀, Finset.mem_univ a₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨b₀, Finset.mem_univ b₀, sq_pos_of_ne_zero hab⟩⟩
/-- Invertibility of `Matrix.kroneckerHessianOnSupport Ω` whenever `Ω.PosDef`. -/
theorem isUnit_kroneckerHessianOnSupport {Ω : Matrix V V ℝ} (hΩ : Ω.PosDef) :
    IsUnit (kroneckerHessianOnSupport Ω) :=
  (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (posDef_kroneckerHessianOnSupport hΩ).det_pos.ne')
/-- **Mutual incoherence (irrepresentability) condition** of Ravikumar, Wainwright, Raskutti, and
Yu (2011) with parameters `kS`, `kG`, and incoherence margin `α ∈ (0, 1]`. -/
def IsGlassoIncoherent (Ω : Matrix V V ℝ) (kS kG α : ℝ) : Prop :=
  Ω.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ maxRowL1Norm Ω⁻¹ ≤ kS ∧
    maxRowL1Norm (kroneckerHessianOnSupport Ω)⁻¹ ≤ kG ∧
    ∀ e : V × V, e ∉ glassoSupport Ω → ∑ e' : glassoSupport Ω,
      |∑ e'' : glassoSupport Ω,
        (Ω⁻¹ e.1 e''.val.1 * Ω⁻¹ e.2 e''.val.2) * (kroneckerHessianOnSupport Ω)⁻¹ e'' e'| ≤ 1 - α
/-- Definitional unfolding of `Matrix.IsGlassoIncoherent`. -/
theorem isGlassoIncoherent_def (Ω : Matrix V V ℝ) (kS kG α : ℝ) :
    IsGlassoIncoherent Ω kS kG α = (Ω.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ maxRowL1Norm Ω⁻¹ ≤ kS ∧
      maxRowL1Norm (kroneckerHessianOnSupport Ω)⁻¹ ≤ kG ∧
      ∀ e : V × V, e ∉ glassoSupport Ω → ∑ e' : glassoSupport Ω,
        |∑ e'' : glassoSupport Ω,
          (Ω⁻¹ e.1 e''.val.1 * Ω⁻¹ e.2 e''.val.2) * (kroneckerHessianOnSupport Ω)⁻¹ e'' e'| ≤
        1 - α) := rfl
@[simp, grind =] theorem isGlassoIncoherent_iff (Ω : Matrix V V ℝ) (kS kG α : ℝ) :
    IsGlassoIncoherent Ω kS kG α ↔ Ω.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ maxRowL1Norm Ω⁻¹ ≤ kS ∧
      maxRowL1Norm (kroneckerHessianOnSupport Ω)⁻¹ ≤ kG ∧
      ∀ e : V × V, e ∉ glassoSupport Ω → ∑ e' : glassoSupport Ω,
        |∑ e'' : glassoSupport Ω,
          (Ω⁻¹ e.1 e''.val.1 * Ω⁻¹ e.2 e''.val.2) * (kroneckerHessianOnSupport Ω)⁻¹ e'' e'| ≤
        1 - α := Iff.rfl
/-- Under `IsGlassoIncoherent Ω kS kG α` on nonempty `V`, both norm bounds `kS` and `kG` are
strictly positive and every diagonal covariance entry satisfies `1 / (kS * kG) ≤ Ω⁻¹ i i`. -/
theorem IsGlassoIncoherent.params_pos_and_inv_diag_ge [Nonempty V] {Ω : Matrix V V ℝ}
    {kS kG α : ℝ} (hinc : IsGlassoIncoherent Ω kS kG α) :
    0 < kS ∧ 0 < kG ∧ ∀ i : V, 1 / (kS * kG) ≤ Ω⁻¹ i i := by
  obtain ⟨hΩ, _, _, hkS, hkG, _⟩ := hinc
  have hSdiag := (posDef_diag_and_abs hΩ.inv).1; have hG_pd := posDef_kroneckerHessianOnSupport hΩ
  have hGinv_diag := (posDef_diag_and_abs hG_pd.inv).1; obtain ⟨i₀⟩ := ‹Nonempty V›
  have hdiag_le_row : ∀ {ι : Type _} [Fintype ι] (A : Matrix ι ι ℝ) (k : ι),
      0 < A k k → A k k ≤ maxRowL1Norm A := fun A k hk ↦
    (by rw [Real.norm_eq_abs, abs_of_pos hk] : A k k = ‖A k k‖).le.trans <|
      (rowL1Norm_def A k ▸ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ k)).trans (rowL1Norm_le_maxRowL1Norm A k)
  have hSdiag_le : ∀ k : V, Ω⁻¹ k k ≤ kS := fun k ↦ (hdiag_le_row Ω⁻¹ k (hSdiag k)).trans hkS
  have hkS_pos : 0 < kS := (hSdiag i₀).trans_le (hSdiag_le i₀)
  have hkG_pos : 0 < kG :=
    let e₀ : glassoSupport Ω := ⟨(i₀, i₀), diag_mem_glassoSupport Ω i₀⟩
    (hGinv_diag e₀).trans_le ((hdiag_le_row _ e₀ (hGinv_diag e₀)).trans hkG)
  refine ⟨hkS_pos, hkG_pos, fun i ↦ ?_⟩
  let ei : glassoSupport Ω := ⟨(i, i), diag_mem_glassoSupport Ω i⟩
  have hcs : ∀ a : V, (Ω⁻¹ i a) ^ 2 ≤ Ω⁻¹ i i * kS := fun a ↦ by
    have hq := posDef_quad_two hΩ.inv.posSemidef i a (Ω⁻¹ a a) (-Ω⁻¹ i a)
    exact (show (Ω⁻¹ i a) ^ 2 ≤ Ω⁻¹ i i * Ω⁻¹ a a by
      linarith [nonneg_of_mul_nonneg_right
        (show 0 ≤ Ω⁻¹ a a * (Ω⁻¹ i i * Ω⁻¹ a a - (Ω⁻¹ i a) ^ 2) by nlinarith) (hSdiag a)]).trans
      (mul_le_mul_of_nonneg_left (hSdiag_le a) (hSdiag i).le)
  have hnn : 0 ≤ Ω⁻¹ i i * kS := mul_nonneg (hSdiag i).le hkS_pos.le
  have hentry_bd : ∀ a b : V, |Ω⁻¹ i a * Ω⁻¹ i b| ≤ Ω⁻¹ i i * kS := fun a b ↦
    le_of_sq_le_sq (by
      rw [sq_abs, mul_pow]
      exact (mul_le_mul (hcs a) (hcs b) (sq_nonneg _) hnn).trans_eq (by ring)) hnn
  have hone_le : 1 ≤ Ω⁻¹ i i * kS * kG := calc
    (1 : ℝ) = |(kroneckerHessianOnSupport Ω * (kroneckerHessianOnSupport Ω)⁻¹) ei ei| := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), one_apply_eq, abs_one]
    _ ≤ (Ω⁻¹ i i * kS) * colL1Norm (kroneckerHessianOnSupport Ω)⁻¹ ei := by
        rw [colL1Norm_def, Finset.mul_sum]; simp only [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun e _ ↦
          (abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_right (hentry_bd e.val.1 e.val.2) (abs_nonneg _))
    _ ≤ (Ω⁻¹ i i * kS) * kG := mul_le_mul_of_nonneg_left
        (by rw [colL1Norm_eq_rowL1Norm_transpose, (real_isSymm hG_pd.isHermitian.inv).eq]
            exact (rowL1Norm_le_maxRowL1Norm _ ei).trans hkG) hnn
  rw [div_le_iff₀ (mul_pos hkS_pos hkG_pos)]; linarith
/-- Second-order matrix inversion remainder $R(\Delta) := (\Omega + \Delta)^{-1} - \Omega^{-1} +
\Omega^{-1} \Delta \Omega^{-1}$. -/
noncomputable def glassoRemainder (Ω Δ : Matrix V V ℝ) : Matrix V V ℝ :=
  (Ω + Δ)⁻¹ - Ω⁻¹ + Ω⁻¹ * Δ * Ω⁻¹
/-- Definitional expansion of `Matrix.glassoRemainder`. -/
theorem glassoRemainder_def (Ω Δ : Matrix V V ℝ) :
    glassoRemainder Ω Δ = (Ω + Δ)⁻¹ - Ω⁻¹ + Ω⁻¹ * Δ * Ω⁻¹ := rfl
private lemma posDef_add_of_maxRowL1Norm_lt_one {Ω Δ : Matrix V V ℝ} (hΩ : Ω.PosDef)
    (hΔ : Δ.IsSymm) (hlt : maxRowL1Norm (Ω⁻¹ * Δ) < 1) : (Ω + Δ).PosDef := by
  have hdet_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Ω + t • Δ).det ≠ 0 := fun t ht hdet0 ↦ by
    have hfac : Ω * (1 + t • (Ω⁻¹ * Δ)) = Ω + t • Δ := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), one_mul]
    obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr
      ((mul_eq_zero.mp (by rw [← det_mul, hfac, hdet0])).resolve_left hΩ.det_pos.ne')
    have hbd : ‖v‖ ≤ maxRowL1Norm (t • (Ω⁻¹ * Δ)) * ‖v‖ :=
      (by conv_lhs => rw [show v = -((t • (Ω⁻¹ * Δ)) *ᵥ v) by
            rw [add_mulVec, one_mulVec] at hv0; exact eq_neg_of_add_eq_zero_left hv0]
          exact norm_neg _ : ‖v‖ = ‖(t • (Ω⁻¹ * Δ)) *ᵥ v‖).le.trans
        (norm_mulVec_le_maxRowL1Norm_mul _ _)
    have hlt_t : maxRowL1Norm (t • (Ω⁻¹ * Δ)) < 1 := by
      rw [maxRowL1Norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (maxRowL1Norm_nonneg _)).trans_lt (by linarith)
    nlinarith [norm_pos_iff.mpr hv_ne]
  let U : Set ℝ := {t : ℝ | (Ω + t • Δ).PosDef}; let T : Set ℝ := Set.Icc (0 : ℝ) 1
  have hclopen : IsClopen {x : T | (x : ℝ) ∈ U} :=
    ⟨isClosed_induced_iff.mpr ⟨T ∩ U, by
        rw [show T ∩ U = T ∩ {t : ℝ | (Ω + t • Δ).PosSemidef} by
          ext t; exact ⟨fun ⟨ht, hpd⟩ ↦ ⟨ht, hpd.posSemidef⟩,
            fun ⟨ht, hpsd⟩ ↦ ⟨ht, hpsd.posDef_iff_det_ne_zero.mpr (hdet_ne t ht)⟩⟩]
        exact isClosed_Icc.inter
          (isClosed_setOfPred_posSemidef.preimage (by fun_prop : Continuous fun t : ℝ ↦ Ω + t • Δ)),
        by ext; simp⟩,
      ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := V) (𝕜 := ℝ)).preimage
        (continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ Ω + t • Δ) by fun_prop) :
          Continuous fun t : ℝ ↦
            (⟨Ω, isHermitian_iff_isSelfAdjoint.mp hΩ.isHermitian⟩ : selfAdjoint (Matrix V V ℝ)) +
            t • ⟨Δ, isHermitian_iff_isSelfAdjoint.mp (real_isHerm hΔ)⟩)).preimage
        continuous_subtypeVal⟩
  have : ConnectedSpace T := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : T) ∈ ({x : T | (x : ℝ) ∈ U} : Set T) := by
    rw [hclopen.eq_univ ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, by simp [U, hΩ]⟩]; trivial
  simpa [U] using h1
/-- **Second-order remainder control** (Ravikumar et al., Lemma 5): if `Ω.PosDef`, `Δ.IsSymm` is
supported on `glassoSupport Ω`, `maxRowL1Norm Ω⁻¹ ≤ kS`, `maxEntryNorm Δ ≤ r`, and
`kS * (maxSupportRowCard Ω : ℝ) * r ≤ 1 / 3`, then `(Ω + Δ).PosDef` and
`maxEntryNorm (glassoRemainder Ω Δ) ≤ (3 / 2) * kS ^ 3 * (maxSupportRowCard Ω : ℝ) * r ^ 2`. -/
theorem posDef_and_maxEntryNorm_glassoRemainder_le {Ω Δ : Matrix V V ℝ} {kS r : ℝ}
    (hΩ : Ω.PosDef) (hΔsym : Δ.IsSymm)
    (hΔsupp : ∀ i j : V, (i, j) ∉ glassoSupport Ω → Δ i j = 0)
    (hkS : maxRowL1Norm Ω⁻¹ ≤ kS) (hr : maxEntryNorm Δ ≤ r)
    (hsmall : kS * (maxSupportRowCard Ω : ℝ) * r ≤ 1 / 3) :
    (Ω + Δ).PosDef ∧
      maxEntryNorm (glassoRemainder Ω Δ) ≤
        (3 / 2 : ℝ) * kS ^ 3 * (maxSupportRowCard Ω : ℝ) * r ^ 2 := by
  have hkS_nn : 0 ≤ kS := (maxRowL1Norm_nonneg Ω⁻¹).trans hkS
  have hr_nn : 0 ≤ r := (maxEntryNorm_nonneg Δ).trans hr
  have hΔ_row : maxRowL1Norm Δ ≤ (maxSupportRowCard Ω : ℝ) * r :=
    (maxRowL1Norm_le_maxSupportRowCard_mul_maxEntryNorm hΔsupp).trans
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  set A : Matrix V V ℝ := Ω⁻¹ * Δ
  have hA_le : maxRowL1Norm A ≤ kS * (maxSupportRowCard Ω : ℝ) * r :=
    (maxRowL1Norm_mul_le Ω⁻¹ Δ).trans <|
      (mul_le_mul hkS hΔ_row (maxRowL1Norm_nonneg Δ) hkS_nn).trans_eq (by ring)
  have hpd := posDef_add_of_maxRowL1Norm_lt_one hΩ hΔsym (hA_le.trans_lt (by linarith))
  refine ⟨hpd, ?_⟩
  have hΩinv_sym := real_isSymm hΩ.isHermitian.inv
  have hΩΔinv_sym := real_isSymm hpd.isHermitian.inv
  have hres1 : (Ω + Δ)⁻¹ - Ω⁻¹ = -(Ω⁻¹ * Δ * (Ω + Δ)⁻¹) := calc
    (Ω + Δ)⁻¹ - Ω⁻¹ = Ω⁻¹ * (Ω - (Ω + Δ)) * (Ω + Δ)⁻¹ := by
        rw [mul_sub, sub_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), one_mul,
          Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), mul_one]
    _ = -(Ω⁻¹ * Δ * (Ω + Δ)⁻¹) := by rw [show Ω - (Ω + Δ) = -Δ by abel]; simp
  have hR_eq : glassoRemainder Ω Δ = A * (A * (Ω + Δ)⁻¹) := by
    rw [glassoRemainder_def, hres1]
    calc -(Ω⁻¹ * Δ * (Ω + Δ)⁻¹) + Ω⁻¹ * Δ * Ω⁻¹
        = -(Ω⁻¹ * Δ * ((Ω + Δ)⁻¹ - Ω⁻¹)) := by rw [mul_sub]; abel
      _ = A * (A * (Ω + Δ)⁻¹) := by rw [hres1]; simp [A, Matrix.mul_assoc]
  have hinv_row : maxRowL1Norm (Ω + Δ)⁻¹ ≤ (3 / 2 : ℝ) * kS := by
    have heq : (Ω + Δ)⁻¹ = Ω⁻¹ + -(A * (Ω + Δ)⁻¹) := by
      simpa [A, Matrix.mul_assoc, add_comm] using eq_add_of_sub_eq hres1
    have htri : maxRowL1Norm (Ω + Δ)⁻¹ ≤
        maxRowL1Norm Ω⁻¹ + maxRowL1Norm A * maxRowL1Norm (Ω + Δ)⁻¹ :=
      (heq ▸ maxRowL1Norm_add_le _ _).trans <| by
        rw [maxRowL1Norm_neg]; exact add_le_add_right (maxRowL1Norm_mul_le _ _) _
    nlinarith [hA_le.trans hsmall, maxRowL1Norm_nonneg (Ω + Δ)⁻¹]
  have hAΩΔ_entry : maxEntryNorm (A * (Ω + Δ)⁻¹) ≤ kS * r * ((3 / 2 : ℝ) * kS) := by
    have hΔΩ_entry : maxEntryNorm (Δ * Ω⁻¹) ≤ kS * r := by
      rw [← maxEntryNorm_transpose,
        show (Δ * Ω⁻¹)ᵀ = A by rw [transpose_mul, hΩinv_sym.eq, hΔsym.eq]]
      exact (maxEntryNorm_mul_le_maxRowL1Norm_mul Ω⁻¹ Δ).trans
        (mul_le_mul hkS hr (maxEntryNorm_nonneg Δ) hkS_nn)
    rw [← maxEntryNorm_transpose, show (A * (Ω + Δ)⁻¹)ᵀ = (Ω + Δ)⁻¹ * (Δ * Ω⁻¹) by
      rw [transpose_mul, transpose_mul, hΩΔinv_sym.eq, hΔsym.eq, hΩinv_sym.eq]]
    exact ((maxEntryNorm_mul_le_maxRowL1Norm_mul _ _).trans
      (mul_le_mul hinv_row hΔΩ_entry (maxEntryNorm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [hR_eq]
  exact ((maxEntryNorm_mul_le_maxRowL1Norm_mul _ _).trans
    (mul_le_mul hA_le hAΩΔ_entry (maxEntryNorm_nonneg _) (by positivity))).trans_eq (by ring)
private lemma glasso_brouwer_step {Ω C Z_S : Matrix V V ℝ} {kS kG α lam r : ℝ}
    (hΩ : Ω.PosDef) (hC : C.IsSymm) (hZS_sym : Z_S.IsSymm) (hZS_sub : ∀ i j, |Z_S i j| ≤ 1)
    (hα_le : α ≤ 1) (hlam : 0 < lam) (hkS : maxRowL1Norm Ω⁻¹ ≤ kS)
    (hkG : maxRowL1Norm (kroneckerHessianOnSupport Ω)⁻¹ ≤ kG) (hkG_pos : 0 < kG)
    (hr_eq : r = 2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam))
    (hr_third : kS * (maxSupportRowCard Ω : ℝ) * r ≤ 1 / 3)
    (hrem_small : (3 / 2 : ℝ) * kS ^ 3 * (maxSupportRowCard Ω : ℝ) * r ^ 2 ≤ (α / 8) * lam) :
    ∃ Δ : Matrix V V ℝ,
      Δ.IsSymm ∧ (∀ i j, (i, j) ∉ glassoSupport Ω → Δ i j = 0) ∧ maxEntryNorm Δ ≤ r ∧
      (Ω + Δ).PosDef ∧ maxEntryNorm (glassoRemainder Ω Δ) ≤ (α / 8) * lam ∧
      (∀ i j, (i, j) ∈ glassoSupport Ω → (-(Ω + Δ)⁻¹ + C + lam • Z_S) i j = 0) ∧
      ∀ e : glassoSupport Ω, Δ e.val.1 e.val.2 =
        ((kroneckerHessianOnSupport Ω)⁻¹ *ᵥ fun e' : glassoSupport Ω ↦
          glassoRemainder Ω Δ e'.val.1 e'.val.2 - (C - Ω⁻¹) e'.val.1 e'.val.2 -
              lam * Z_S e'.val.1 e'.val.2)
          e := by
  have hΩsym := real_isSymm hΩ.isHermitian; have hΩinv_sym := real_isSymm hΩ.isHermitian.inv
  have hr_pos : 0 < r := hr_eq ▸ mul_pos (mul_pos zero_lt_two hkG_pos)
    (add_pos_of_nonneg_of_pos (maxEntryNorm_nonneg _) hlam)
  let swapIdx : glassoSupport Ω → glassoSupport Ω :=
    fun e ↦ ⟨e.val.swap, swap_mem_glassoSupport_of_isSymm hΩsym e.property⟩
  let lift : (glassoSupport Ω → ℝ) → Matrix V V ℝ := fun v ↦
    Matrix.of fun i j ↦ if h : (i, j) ∈ glassoSupport Ω then v ⟨(i, j), h⟩ else 0
  let K : Set (glassoSupport Ω → ℝ) :=
    {v | (∀ e : glassoSupport Ω, v (swapIdx e) = v e) ∧ ∀ e, |v e| ≤ r}
  have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦
    ⟨fun e ↦ by simp [hu.1 e, hv.1 e], fun e ↦
      ((abs_add_le _ _).trans_eq <| by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]).trans
        <| (add_le_add (mul_le_mul_of_nonneg_left (hu.2 e) ha)
          (mul_le_mul_of_nonneg_left (hv.2 e) hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩
  have hK_comp : IsCompact K := (isCompact_univ_pi fun _ : glassoSupport Ω ↦
      isCompact_Icc (a := -r) (b := r)).of_isClosed_subset
    (((show {v : glassoSupport Ω → ℝ | ∀ e, v (swapIdx e) = v e} =
        ⋂ e, {v : glassoSupport Ω → ℝ | v (swapIdx e) = v e} by ext; simp) ▸
      isClosed_iInter fun e ↦ isClosed_eq (continuous_apply (swapIdx e)) (continuous_apply e)).inter
      ((show {v : glassoSupport Ω → ℝ | ∀ e, |v e| ≤ r} =
        ⋂ e, {v : glassoSupport Ω → ℝ | |v e| ≤ r} by ext; simp) ▸
      isClosed_iInter fun e ↦
        isClosed_le (continuous_abs.comp (continuous_apply e)) continuous_const))
    fun v hv e _ ↦ abs_le.mp (hv.2 e)
  have hlift_sym : ∀ v ∈ K, (lift v).IsSymm := fun v hv ↦ by
    ext i j; simp only [transpose_apply, lift, of_apply]; by_cases hij : (i, j) ∈ glassoSupport Ω
    · have hji : (j, i) ∈ glassoSupport Ω := swap_mem_glassoSupport_of_isSymm hΩsym hij
      rw [dite_eq_left_of_eq_true (eq_true hji), dite_eq_left_of_eq_true (eq_true hij)]
      exact hv.1 ⟨(i, j), hij⟩
    · have hji : (j, i) ∉ glassoSupport Ω := fun h ↦
        hij (swap_mem_glassoSupport_of_isSymm hΩsym (p := (j, i)) h)
      rw [dite_eq_right_of_eq_false (eq_false hji), dite_eq_right_of_eq_false (eq_false hij)]
  have hlift_supp : ∀ v i j, (i, j) ∉ glassoSupport Ω → lift v i j = 0 := fun v i j hij ↦ by
    dsimp [lift]; rw [dite_eq_right_of_eq_false (eq_false hij)]
  have hlift_norm : ∀ v ∈ K, maxEntryNorm (lift v) ≤ r := fun v hv ↦
    (maxEntryNorm_le_iff _).mpr ⟨hr_pos.le, fun i j ↦ by
      simp only [lift, of_apply, Real.norm_eq_abs]; split_ifs with h
      · exact hv.2 ⟨(i, j), h⟩
      · simpa using hr_pos.le⟩
  have hlift_rem : ∀ v ∈ K, (Ω + lift v).PosDef ∧
      maxEntryNorm (glassoRemainder Ω (lift v)) ≤ (α / 8) * lam := fun v hv ↦
    have hbd := posDef_and_maxEntryNorm_glassoRemainder_le hΩ (hlift_sym v hv) (hlift_supp v)
      hkS (hlift_norm v hv) hr_third
    ⟨hbd.1, hbd.2.trans hrem_small⟩
  let G := kroneckerHessianOnSupport Ω
  have hG_u : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (posDef_kroneckerHessianOnSupport hΩ).det_pos.ne'
  have hGinv_swap : ∀ w : glassoSupport Ω → ℝ, (∀ e, w (swapIdx e) = w e) →
      ∀ e : glassoSupport Ω, (G⁻¹ *ᵥ w) (swapIdx e) = (G⁻¹ *ᵥ w) e := fun w hw ↦ by
    let u := G⁻¹ *ᵥ w; let u' := fun e ↦ u (swapIdx e)
    have hinv : ∀ e : glassoSupport Ω, swapIdx (swapIdx e) = e := fun e ↦ by ext <;> rfl
    have hGu : G *ᵥ u = w := by rw [mulVec_mulVec, mul_nonsing_inv _ hG_u, one_mulVec]
    have hGu' : G *ᵥ u' = w := by
      ext e; rw [show (G *ᵥ u') e = (G *ᵥ u) (swapIdx e) by
        simp only [mulVec, dotProduct, u']
        refine Fintype.sum_equiv ⟨swapIdx, swapIdx, hinv, hinv⟩ _ _ fun e' ↦ ?_
        simp only [Equiv.coe_fn_mk, G, kroneckerHessianOnSupport_apply, swapIdx,
          Prod.fst_swap, Prod.snd_swap]; ring, hGu, hw e]
    have hmul : (G⁻¹ * G) *ᵥ u' = G⁻¹ *ᵥ w := by rw [← mulVec_mulVec, hGu']
    rw [nonsing_inv_mul _ hG_u, one_mulVec] at hmul; exact fun e ↦ congrFun hmul e
  let F : (glassoSupport Ω → ℝ) → (glassoSupport Ω → ℝ) := fun v ↦
    G⁻¹ *ᵥ fun e : glassoSupport Ω ↦
      glassoRemainder Ω (lift v) e.val.1 e.val.2 - (C - Ω⁻¹) e.val.1 e.val.2 -
          lam * Z_S e.val.1 e.val.2
  have hF_maps : Set.MapsTo F K K := fun v hv ↦ by
    have hv_rem := hlift_rem v hv
    let rhs : glassoSupport Ω → ℝ := fun e ↦
      glassoRemainder Ω (lift v) e.val.1 e.val.2 - (C - Ω⁻¹) e.val.1 e.val.2 -
          lam * Z_S e.val.1 e.val.2
    have hrhs_sym : ∀ e, rhs (swapIdx e) = rhs e := fun e ↦ by
      have hR_sym : (glassoRemainder Ω (lift v)).IsSymm := by
        rw [glassoRemainder_def, IsSymm, transpose_add, transpose_sub, transpose_mul,
          transpose_mul, (real_isSymm hv_rem.1.isHermitian.inv).eq, hΩinv_sym.eq,
          (hlift_sym v hv).eq, Matrix.mul_assoc]
      simp only [rhs, swapIdx, Prod.fst_swap, Prod.snd_swap, Matrix.sub_apply]
      rw [sym_apply hR_sym, sym_apply hC, sym_apply hΩinv_sym, sym_apply hZS_sym]
    have hrhs_bd : ‖rhs‖ ≤ 2 * (maxEntryNorm (C - Ω⁻¹) + lam) :=
      (pi_norm_le_iff_of_nonneg (by nlinarith [maxEntryNorm_nonneg (C - Ω⁻¹)])).mpr fun e ↦ by
        rw [Real.norm_eq_abs]
        have h3 : |lam * Z_S e.val.1 e.val.2| ≤ lam := by
          rw [abs_mul, abs_of_pos hlam]
          exact (mul_le_mul_of_nonneg_left (hZS_sub _ _) hlam.le).trans_eq (mul_one lam)
        nlinarith [abs_sub_sub_le (glassoRemainder Ω (lift v) e.val.1 e.val.2)
            ((C - Ω⁻¹) e.val.1 e.val.2) (lam * Z_S e.val.1 e.val.2),
          (abs_apply_le_maxEntryNorm (glassoRemainder Ω (lift v)) e.val.1 e.val.2).trans hv_rem.2,
          abs_apply_le_maxEntryNorm (C - Ω⁻¹) e.val.1 e.val.2, maxEntryNorm_nonneg (C - Ω⁻¹)]
    exact ⟨hGinv_swap rhs hrhs_sym, fun e ↦
      ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F v) e : |F v e| ≤ ‖F v‖).trans
        ((norm_mulVec_le_maxRowL1Norm_mul G⁻¹ rhs).trans
          (mul_le_mul hkG hrhs_bd (norm_nonneg rhs) hkG_pos.le))).trans_eq (by rw [hr_eq]; ring)⟩
  have hF_cont : ContinuousOn F K := by
    have hlift_c : Continuous lift := continuous_pi fun i ↦ continuous_pi fun j ↦ by
      change Continuous fun v : glassoSupport Ω → ℝ ↦
        if h : (i, j) ∈ glassoSupport Ω then v ⟨(i, j), h⟩ else 0
      split_ifs with h
      · exact continuous_apply (⟨(i, j), h⟩ : glassoSupport Ω)
      · exact continuous_const
    have hinv_c : ContinuousOn (fun v ↦ (Ω + lift v)⁻¹) K := fun v hv ↦
      ((continuous_const.add hlift_c).continuousAt.matrix_inv
        (hlift_rem v hv).1.det_pos.ne').continuousWithinAt
    have hrem_c : ContinuousOn (fun v ↦ glassoRemainder Ω (lift v)) K :=
      (hinv_c.sub continuousOn_const).add
        ((continuous_const.matrix_mul hlift_c).matrix_mul continuous_const).continuousOn
    exact (continuous_const.matrix_mulVec continuous_id).comp_continuousOn <|
      continuousOn_pi.mpr fun e ↦
        ((((continuous_apply e.val.2).comp (continuous_apply e.val.1)).comp_continuousOn hrem_c).sub
          continuousOn_const).sub continuousOn_const
  obtain ⟨vStar, hvStar_K, hvStar_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hK_comp hK_conv ⟨0, fun _ ↦ rfl, fun _ ↦ by simpa using hr_pos.le⟩ hF_cont hF_maps
  let Δ := lift vStar
  have hΔ_mem : ∀ e : glassoSupport Ω, Δ e.val.1 e.val.2 = vStar e := fun e ↦ by
    dsimp [Δ, lift]; rw [dite_eq_left_of_eq_true (eq_true e.property)]
  refine ⟨Δ, hlift_sym vStar hvStar_K, hlift_supp vStar, hlift_norm vStar hvStar_K,
    (hlift_rem vStar hvStar_K).1, (hlift_rem vStar hvStar_K).2, fun i j hij ↦ ?_, fun e ↦ by
      rw [hΔ_mem e]; exact (congrFun hvStar_fix e).symm⟩
  have hmul := congrArg (G *ᵥ ·) hvStar_fix
  rw [mulVec_mulVec, mul_nonsing_inv _ hG_u, one_mulVec] at hmul
  have hact : (G *ᵥ vStar) ⟨(i, j), hij⟩ = (Ω⁻¹ * Δ * Ω⁻¹) i j := by
    rw [show vStar = fun e' : glassoSupport Ω ↦ Δ e'.val.1 e'.val.2 from
      funext fun e' ↦ (hΔ_mem e').symm]
    exact kroneckerHessianOnSupport_mulVec_of_support hΩsym (hlift_supp vStar) ⟨(i, j), hij⟩
  have h := hact.symm.trans (congrFun hmul ⟨(i, j), hij⟩).symm
  change (Ω⁻¹ * Δ * Ω⁻¹) i j = glassoRemainder Ω Δ i j - (C - Ω⁻¹) i j - lam * Z_S i j at h
  simp only [glassoRemainder_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
open scoped Matrix.Norms.Frobenius in
/-- **Primal-dual witness theorem for the Graphical Lasso** (Ravikumar, Wainwright, Raskutti, and
Yu, *Electron. J. Stat.* 5 (2011), Theorem 1 & Corollary 3): under mutual incoherence,
`C.PosSemidef`, `0 < lam`, `maxEntryNorm (C - Ω⁻¹) ≤ (α / 8) * lam`, and small-radius bounds for
`r = 2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam)`, every diagonal entry of `C` is positive and the
unique global minimizer `Θhat` on `{Θ | Θ.PosDef}` is supported on `glassoSupport Ω` with entrywise
$\ell_\infty$, Frobenius, and spectral norm bounds. -/
theorem glasso_primal_dual_witness [Nonempty V] {Ω C : Matrix V V ℝ} {kS kG α lam : ℝ}
    (hinc : IsGlassoIncoherent Ω kS kG α) (hC : C.PosSemidef) (hlam : 0 < lam)
    (herr : maxEntryNorm (C - Ω⁻¹) ≤ (α / 8) * lam)
    (hr_small : 2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam) ≤
      1 / (3 * kS * (maxSupportRowCard Ω : ℝ)))
    (hrem_small : (3 / 2 : ℝ) * kS ^ 3 * (maxSupportRowCard Ω : ℝ) *
      (2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam)) ^ 2 ≤ (α / 8) * lam) :
    (∀ i : V, 0 < C i i) ∧ ∃! Θhat : Matrix V V ℝ, Θhat.PosDef ∧
      IsMinOn (glassoLoss C lam) {Θ : Matrix V V ℝ | Θ.PosDef} Θhat ∧
      (∀ i j : V, (i, j) ∉ glassoSupport Ω → Θhat i j = 0) ∧
      maxEntryNorm (Θhat - Ω) ≤ 2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam) ∧
      ‖Θhat - Ω‖ ≤ Real.sqrt (offDiagSupportCard Ω + Fintype.card V) *
        (2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam)) ∧
      spectralNorm (Θhat - Ω) ≤
        min (Real.sqrt (offDiagSupportCard Ω + Fintype.card V)) (maxSupportRowCard Ω : ℝ) *
          (2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam)) := by
  obtain ⟨hkS_pos, hkG_pos, hSdiag_ge⟩ := hinc.params_pos_and_inv_diag_ge
  obtain ⟨hΩ, hα_pos, hα_le, hkS, hkG, hmut⟩ := hinc
  let d := maxSupportRowCard Ω; let r := 2 * kG * (maxEntryNorm (C - Ω⁻¹) + lam)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (one_le_maxSupportRowCard Ω)
  have hr_pos : 0 < r := mul_pos (mul_pos zero_lt_two hkG_pos)
    (add_pos_of_nonneg_of_pos (maxEntryNorm_nonneg _) hlam)
  have hr_le_third : kS * (d : ℝ) * r ≤ 1 / 3 := by
    have := (le_div_iff₀ (show 0 < 3 * kS * (d : ℝ) by positivity)).mp hr_small; linarith
  have hCdiag : ∀ i : V, 0 < C i i := fun i ↦ by
    have hlam_bound : lam ≤ 1 / (6 * kS * kG) := by
      have h1 : 2 * kG * lam ≤ 1 / (3 * kS) :=
        ((show 2 * kG * lam ≤ r by dsimp [r]; nlinarith [maxEntryNorm_nonneg (C - Ω⁻¹)]).trans
          hr_small).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      have := (le_div_iff₀ (show 0 < 3 * kS by positivity)).mp h1
      rw [le_div_iff₀ (by positivity)]; linarith
    have herr_lt : maxEntryNorm (C - Ω⁻¹) < 1 / (kS * kG) :=
      (herr.trans (mul_le_mul (show α / 8 ≤ 1 / 8 by linarith) hlam_bound hlam.le
        (by norm_num))).trans_lt <| by
        have : 0 < 1 / (kS * kG) := div_pos one_pos (mul_pos hkS_pos hkG_pos)
        rw [show (1 / 8 : ℝ) * (1 / (6 * kS * kG)) = (1 / 48) * (1 / (kS * kG)) by ring]; linarith
    have hdiff : -(C - Ω⁻¹).maxEntryNorm ≤ C i i - Ω⁻¹ i i :=
      (abs_le.mp (abs_apply_le_maxEntryNorm (C - Ω⁻¹) i i)).1
    linarith [hSdiag_ge i]
  have hΩsym := real_isSymm hΩ.isHermitian; have hCsym := real_isSymm hC.isHermitian
  let Sset : Set (V × V) := ↑(glassoSupport Ω)
  have hSdiag : ∀ i : V, (i, i) ∈ Sset := fun i ↦ diag_mem_glassoSupport Ω i
  have hSsym : ∀ i j : V, (i, j) ∈ Sset → (j, i) ∈ Sset := fun i j hij ↦
    swap_mem_glassoSupport_of_isSymm hΩsym hij
  obtain ⟨Θtilde, ⟨⟨hΘtilde_pd, hΘtilde_supp⟩, hΘtilde_min⟩, _⟩ :=
    existsUnique_isMinOn_glassoLoss_support hC hCdiag hlam hSdiag
  obtain ⟨Z_S, hZS_sym, hZS_sub, hZS_kkt⟩ :=
    exists_kkt_of_isMinOn_support hlam hCsym hSdiag hSsym hΘtilde_pd hΘtilde_supp hΘtilde_min
  obtain ⟨Δ, hΔ_sym, hΔ_supp, hΔ_norm, hΩΔ_pd, hΔ_rem, hΩΔ_kkt, hΔ_fix⟩ :=
    glasso_brouwer_step hΩ hCsym hZS_sym hZS_sub.norm_apply_le_one hα_le hlam hkS hkG
      hkG_pos rfl hr_le_third hrem_small
  have hΩΔ_eq_Θtilde : Ω + Δ = Θtilde := by
    by_contra hne
    have hΩΔ_supp : ∀ i j : V, (i, j) ∉ Sset → (Ω + Δ) i j = 0 := fun i j hij ↦ by
      have hΩ0 : Ω i j = 0 := by
        by_contra h0; exact hij ((mem_glassoSupport_iff Ω (i, j)).mpr (Or.inr h0))
      rw [Matrix.add_apply, hΩ0, hΔ_supp i j hij, add_zero]
    have hsub0 : (((Ω + Δ)⁻¹ - Θtilde⁻¹) * (Θtilde - (Ω + Δ))).trace = 0 := by
      simp only [trace, diag_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ if hij : (i, j) ∈ Sset then by
          have h1 := hΩΔ_kkt i j hij; have h2 := hZS_kkt i j hij
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
          rw [Matrix.sub_apply, show (Ω + Δ)⁻¹ i j - Θtilde⁻¹ i j = 0 by linarith, zero_mul]
        else by rw [Matrix.sub_apply, Matrix.sub_apply,
          sym_apply (real_isSymm hΘtilde_pd.isHermitian),
          sym_apply (real_isSymm hΩΔ_pd.isHermitian), hΘtilde_supp i j hij, hΩΔ_supp i j hij,
          sub_self, mul_zero]
    rw [sub_mul, trace_sub] at hsub0
    have hneg : (Θtilde⁻¹ * ((Ω + Δ) - Θtilde)).trace =
        -(Θtilde⁻¹ * (Θtilde - (Ω + Δ))).trace := by
      rw [show (Ω + Δ) - Θtilde = -(Θtilde - (Ω + Δ)) by abel, mul_neg, trace_neg]
    linarith [log_det_lt_add_trace_mul_sub hΩΔ_pd hΘtilde_pd hne,
      log_det_lt_add_trace_mul_sub hΘtilde_pd hΩΔ_pd (Ne.symm hne)]
  let Z : Matrix V V ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ glassoSupport Ω then Z_S i j else (Θtilde⁻¹ - C) i j / lam
  have hZ_sym : Z.IsSymm := by
    ext i j; simp only [transpose_apply, Z, of_apply]; by_cases hij : (i, j) ∈ glassoSupport Ω
    · have hji : (j, i) ∈ glassoSupport Ω := swap_mem_glassoSupport_of_isSymm hΩsym hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact sym_apply hZS_sym i j
    · have hji : (j, i) ∉ glassoSupport Ω := fun h ↦
        hij (swap_mem_glassoSupport_of_isSymm hΩsym (p := (j, i)) h)
      simp only [hij, hji, ↓reduceIte, Matrix.sub_apply,
        sym_apply (real_isSymm hΘtilde_pd.isHermitian.inv), sym_apply hCsym]
  have hZ_kkt : -Θtilde⁻¹ + C + lam • Z = 0 := by
    ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hij : (i, j) ∈ glassoSupport Ω
    · rw [show Z i j = Z_S i j by simp only [Z, of_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]]
      exact hZS_kkt i j hij
    · simp only [Z, of_apply, hij, ↓reduceIte, mul_div_cancel₀ _ hlam.ne']; simp
  have hZ_sub : IsOffDiagSubgrad Θtilde Z :=
    ⟨fun i ↦ by simp [Z, hZS_sub.1 i], fun i j hij ↦ by
      by_cases hmem : (i, j) ∈ glassoSupport Ω
      · rw [show Z i j = Z_S i j by
          simp only [Z, of_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]]
        exact hZS_sub.2 i j hij
      · refine ⟨?_, by rw [hΘtilde_supp i j hmem, mul_zero, abs_zero]⟩
        simp only [Z, of_apply, hmem, ↓reduceIte, abs_div, abs_of_pos hlam, div_le_one hlam]
        let G := kroneckerHessianOnSupport Ω
        let rhs : glassoSupport Ω → ℝ := fun e ↦
          glassoRemainder Ω Δ e.val.1 e.val.2 - (C - Ω⁻¹) e.val.1 e.val.2 -
              lam * Z_S e.val.1 e.val.2
        have hcross : (Ω⁻¹ * Δ * Ω⁻¹) i j = ∑ e' : glassoSupport Ω,
            (∑ e'' : glassoSupport Ω,
                (Ω⁻¹ i e''.val.1 * Ω⁻¹ j e''.val.2) * G⁻¹ e'' e') * rhs e' := by
          rw [← sum_kronecker_support_eq_sandwich hΩsym hΔ_supp i j]
          simp_rw [fun e'' ↦ (by simpa [G, mulVec, dotProduct, rhs] using hΔ_fix e'' :
            Δ e''.val.1 e''.val.2 = ∑ e' : glassoSupport Ω, G⁻¹ e'' e' * rhs e'), Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hcross_bd : |(Ω⁻¹ * Δ * Ω⁻¹) i j| ≤ (1 - α) * ((α / 4) * lam + lam) := by
          rw [hcross]
          have hrhs_le : ∀ e' : glassoSupport Ω, |rhs e'| ≤ (α / 4) * lam + lam := fun e' ↦ by
            have h3 : |lam * Z_S e'.val.1 e'.val.2| ≤ lam := by
              rw [abs_mul, abs_of_pos hlam]
              exact (mul_le_mul_of_nonneg_left (hZS_sub.norm_apply_le_one _ _) hlam.le).trans_eq
                (mul_one lam)
            linarith [abs_sub_sub_le (glassoRemainder Ω Δ e'.val.1 e'.val.2)
                ((C - Ω⁻¹) e'.val.1 e'.val.2) (lam * Z_S e'.val.1 e'.val.2),
              (abs_apply_le_maxEntryNorm (glassoRemainder Ω Δ) e'.val.1 e'.val.2).trans hΔ_rem,
              (abs_apply_le_maxEntryNorm (C - Ω⁻¹) e'.val.1 e'.val.2).trans herr]
          refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun e' _ ↦
            (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hrhs_le e') (abs_nonneg _))).trans ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hmut (i, j) hmem) (by positivity)
        have htri : |(Θtilde⁻¹ - C) i j| ≤ |glassoRemainder Ω Δ i j| + |(C - Ω⁻¹) i j| +
            |(Ω⁻¹ * Δ * Ω⁻¹) i j| :=
          (show (Θtilde⁻¹ - C) i j = glassoRemainder Ω Δ i j - (C - Ω⁻¹) i j -
              (Ω⁻¹ * Δ * Ω⁻¹) i j by
            rw [← hΩΔ_eq_Θtilde, glassoRemainder_def]
            simp only [Matrix.add_apply, Matrix.sub_apply]; ring) ▸ abs_sub_sub_le _ _ _
        nlinarith [(abs_apply_le_maxEntryNorm (glassoRemainder Ω Δ) i j).trans hΔ_rem,
          (abs_apply_le_maxEntryNorm (C - Ω⁻¹) i j).trans herr,
          mul_nonneg (mul_nonneg hα_pos.le hα_pos.le) hlam.le]⟩
  have hdiff_eq : Θtilde - Ω = Δ := by rw [← hΩΔ_eq_Θtilde]; abel
  have hdiff_frob : ‖Θtilde - Ω‖ ≤ Real.sqrt (offDiagSupportCard Ω + Fintype.card V) * r := by
    rw [show (offDiagSupportCard Ω : ℝ) + (Fintype.card V : ℝ) = ((glassoSupport Ω).card : ℝ) by
      exact_mod_cast (card_glassoSupport Ω).symm, hdiff_eq]
    exact (frobenius_norm_le_sqrt_card_glassoSupport_mul_maxEntryNorm hΔ_supp).trans
      (mul_le_mul_of_nonneg_left hΔ_norm (Real.sqrt_nonneg _))
  have hdiff_spec : spectralNorm (Θtilde - Ω) ≤
      min (Real.sqrt (offDiagSupportCard Ω + Fintype.card V)) (d : ℝ) * r := by
    rw [min_mul_of_nonneg _ _ hr_pos.le]
    refine le_min ((spectralNorm_le_frobenius_norm _).trans hdiff_frob) ?_
    rw [spectralNorm_eq_l2OpNorm, hdiff_eq]
    exact (l2_opNorm_le_maxRowL1_of_isSymm hΔ_sym).trans
      ((maxRowL1Norm_le_maxSupportRowCard_mul_maxEntryNorm hΔ_supp).trans
        (mul_le_mul_of_nonneg_left hΔ_norm (Nat.cast_nonneg _)))
  refine ⟨hCdiag, Θtilde, ⟨hΘtilde_pd,
    isMinOn_glassoLoss_of_kkt hlam.le hΘtilde_pd hZ_sub hZ_sym hZ_kkt,
    hΘtilde_supp, hdiff_eq ▸ hΔ_norm, hdiff_frob, hdiff_spec⟩, ?_⟩
  rintro Θ' ⟨hΘ'pd, hΘ'min, _, _, _, _⟩; by_contra hne
  exact not_lt_of_ge (hΘ'min hΘtilde_pd)
    (glassoLoss_lt_of_kkt hlam.le hΘtilde_pd hZ_sub hZ_sym hZ_kkt hΘ'pd hne)
end PrimalDualWitness
/-! ### 4. Concrete Non-Vacuity Witnesses -/
section Witnesses
/-- Concrete `Fin 2` diagonal witness: `IsGlassoIncoherent (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1`. -/
theorem isGlassoIncoherent_one_finTwo :
    IsGlassoIncoherent (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 := by
  have hsupp : ∀ p : Fin 2 × Fin 2,
      p ∈ glassoSupport (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔ p.1 = p.2 := fun p ↦
    ⟨fun h ↦ ((mem_glassoSupport_iff _ _).mp h).elim id fun h ↦ by
        by_contra hne; exact h (one_apply_ne hne),
      fun h ↦ (mem_glassoSupport_iff _ _).mpr (Or.inl h)⟩
  have hG_one : kroneckerHessianOnSupport (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext e₁ e₂; rw [kroneckerHessianOnSupport_apply, inv_one]
    have h1 := (hsupp e₁.val).mp e₁.property; have h2 := (hsupp e₂.val).mp e₂.property
    by_cases he : e₁ = e₂
    · subst he; simp [one_apply_eq]
    · simp [one_apply_ne he, one_apply_ne (show e₁.val.1 ≠ e₂.val.1 from
        fun h ↦ he (Subtype.ext (Prod.ext h (by rw [← h1, ← h2, h]))))]
  refine ⟨PosDef.one, zero_lt_one, le_rfl,
    by rw [inv_one]; exact (maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ by
      fin_cases i <;> simp [rowL1Norm_def, Fin.sum_univ_two]⟩,
    by rw [hG_one, inv_one]; exact (maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun e ↦ by
      rw [rowL1Norm_def, Finset.sum_eq_single e (fun _ _ hne ↦ by simp [one_apply_ne hne.symm])
        (fun he ↦ absurd (Finset.mem_univ e) he)]; simp [one_apply_eq]⟩,
    fun e he ↦ by
      have hne : e.1 ≠ e.2 := fun h ↦ he ((hsupp e).mpr h); rw [sub_self]
      refine le_of_eq (Finset.sum_eq_zero fun _ _ ↦ abs_eq_zero.mpr <|
        Finset.sum_eq_zero fun e'' _ ↦ ?_)
      rw [inv_one, (hsupp e''.val).mp e''.property]; by_cases h1 : e.1 = e''.val.2
      · simp [one_apply_ne (show e.2 ≠ e''.val.2 from fun h ↦ hne (h1.trans h.symm))]
      · simp [one_apply_ne h1]⟩
/-- Non-diagonal `3 × 3` block-chain precision matrix `diag([[2, 1/2], [1/2, 2]], 1)`. -/
noncomputable def glassoChainBlockWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => 2 | 0, 1 | 1, 0 => 1 / 2 | 2, 2 => 1 | _, _ => 0
/-- Definitional expansion of `Matrix.glassoChainBlockWitness`. -/
theorem glassoChainBlockWitness_def :
    glassoChainBlockWitness = Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 => (2 : ℝ) | 0, 1 | 1, 0 => 1 / 2 | 2, 2 => 1 | _, _ => 0 := rfl
@[simp, grind =] theorem glassoChainBlockWitness_apply (i j : Fin 3) :
    glassoChainBlockWitness i j = match i, j with
      | 0, 0 | 1, 1 => 2 | 0, 1 | 1, 0 => 1 / 2 | 2, 2 => 1 | _, _ => 0 := rfl
/-- Non-diagonal `Fin 3` mutual-incoherence witness: `glassoChainBlockWitness` satisfies
`IsGlassoIncoherent glassoChainBlockWitness 1 9 1`. -/
theorem isGlassoIncoherent_glassoChainBlockWitness :
    IsGlassoIncoherent glassoChainBlockWitness 1 9 1 := by
  let Ω := glassoChainBlockWitness
  have hΩ_pd : Ω.PosDef := posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Ω], fun x hx ↦ by
      rw [show star x ⬝ᵥ Ω *ᵥ x = (3 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 +
          (3 / 2 : ℝ) * (x 1) ^ 2 + (x 2) ^ 2 by
        simp [Ω, dotProduct, mulVec, Fin.sum_univ_three]; ring]
      rcases (show x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 by
        by_contra h; push Not at h
        exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])) with
          h | h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0),
          sq_nonneg (x 1), sq_nonneg (x 2)]⟩
  let Sm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => 8 / 15 | 0, 1 | 1, 0 => -2 / 15 | 2, 2 => 1 | _, _ => 0
  have hΩinv : Ω⁻¹ = Sm := inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω, Sm, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hsupp : ∀ p : Fin 3 × Fin 3, p ∈ glassoSupport Ω ↔ (p.1 = 2 ↔ p.2 = 2) := fun ⟨i, j⟩ ↦ by
    rw [mem_glassoSupport_iff]; fin_cases i <;> fin_cases j <;> simp [Ω]
  let Ginv : Matrix (glassoSupport Ω) (glassoSupport Ω) ℝ :=
    Matrix.of fun e₁ e₂ ↦ Ω e₁.val.1 e₂.val.1 * Ω e₁.val.2 e₂.val.2
  have hSm0 : ∀ u v : Fin 3, (u = 2 ↔ v ≠ 2) → Sm u v = 0 := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [Sm]
  have hcross0 : ∀ i j a b : Fin 3, (i = 2 ↔ j = 2) → (a = 2 ↔ b ≠ 2) →
      Sm i a * Sm j b = 0 := fun i j a b h1 h2 ↦ by
    by_cases hi : i = 2 <;> by_cases ha : a = 2
    · rw [hSm0 j b (by simp [h1.mp hi, h2.mp ha]), mul_zero]
    · rw [hSm0 i a (by simp [hi, ha]), zero_mul]
    · rw [hSm0 i a (by simp [hi, ha]), zero_mul]
    · rw [hSm0 j b (by exact ⟨fun hj ↦ absurd (h1.mpr hj) hi,
        fun hb ↦ absurd (h2.mpr hb) ha⟩), mul_zero]
  have hGinv_eq : (kroneckerHessianOnSupport Ω)⁻¹ = Ginv := inv_eq_right_inv <| by
    ext e₁ e₂
    rw [Matrix.mul_apply,
      show (∑ e : glassoSupport Ω, kroneckerHessianOnSupport Ω e₁ e * Ginv e e₂) =
        ∑ e : glassoSupport Ω,
          (Ω⁻¹ e₁.val.1 e.val.1 * Ω⁻¹ e₁.val.2 e.val.2) *
              (Ω e.val.1 e₂.val.1 * Ω e.val.2 e₂.val.2) from rfl,
      sum_glassoSupport_eq_univ
        (fun p : Fin 3 × Fin 3 ↦
          (Ω⁻¹ e₁.val.1 p.1 * Ω⁻¹ e₁.val.2 p.2) * (Ω p.1 e₂.val.1 * Ω p.2 e₂.val.2))
        fun ⟨a, b⟩ hab ↦ by
          rw [hΩinv, hcross0 _ _ a b ((hsupp e₁.val).mp e₁.property) (by
            have h := mt (hsupp (a, b)).mpr hab; by_cases ha : a = 2 <;> simp_all), zero_mul],
      Fintype.sum_prod_type]
    have hfac : (∑ a : Fin 3, ∑ b : Fin 3,
          (Ω⁻¹ e₁.val.1 a * Ω⁻¹ e₁.val.2 b) * (Ω a e₂.val.1 * Ω b e₂.val.2)) =
        (Ω⁻¹ * Ω) e₁.val.1 e₂.val.1 * (Ω⁻¹ * Ω) e₁.val.2 e₂.val.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩ_pd.det_pos.ne')]
    by_cases he : e₁ = e₂
    · subst he; simp [one_apply_eq]
    · rw [one_apply_ne he]
      rcases (show e₁.val.1 ≠ e₂.val.1 ∨ e₁.val.2 ≠ e₂.val.2 by
        by_contra h; push Not at h; exact he (Subtype.ext (Prod.ext h.1 h.2))) with h | h <;>
        simp [one_apply_ne h]
  refine ⟨hΩ_pd, zero_lt_one, le_rfl,
    hΩinv ▸ (maxRowL1Norm_le_iff Sm).mpr ⟨zero_le_one, fun i ↦ by
      fin_cases i <;> simp [rowL1Norm_def, Sm, Fin.sum_univ_three] <;> norm_num⟩,
    hGinv_eq ▸ (maxRowL1Norm_le_iff Ginv).mpr ⟨by norm_num, fun ⟨⟨i, j⟩, _⟩ ↦ by
      rw [rowL1Norm_def]
      calc ∑ e' : glassoSupport Ω, ‖Ginv ⟨(i, j), ‹_›⟩ e'‖
          ≤ ∑ p : Fin 3 × Fin 3, |Ω i p.1 * Ω j p.2| := by
            rw [show (∑ e' : glassoSupport Ω, ‖Ginv ⟨(i, j), ‹_›⟩ e'‖) =
                ∑ e' : glassoSupport Ω, |Ω i e'.val.1 * Ω j e'.val.2| from rfl,
              Finset.sum_coe_sort (glassoSupport Ω) (fun p : Fin 3 × Fin 3 ↦ |Ω i p.1 * Ω j p.2|)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
        _ = (∑ a : Fin 3, |Ω i a|) * (∑ b : Fin 3, |Ω j b|) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ (3 : ℝ) * 3 := mul_le_mul
            (by fin_cases i <;> simp [Ω, Fin.sum_univ_three] <;> norm_num)
            (by fin_cases j <;> simp [Ω, Fin.sum_univ_three] <;> norm_num)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
        _ = 9 := by norm_num⟩,
    fun ⟨i, j⟩ he ↦ by
      rw [sub_self]
      refine le_of_eq (Finset.sum_eq_zero fun _ _ ↦ abs_eq_zero.mpr <|
        Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_)
      have hSm_sym : ∀ u v : Fin 3, Sm u v = Sm v u := fun u v ↦ by
        fin_cases u <;> fin_cases v <;> simp [Sm]
      rw [hΩinv, hSm_sym i a, hSm_sym j b, hcross0 a b i j ((hsupp (a, b)).mp hab) (by
        have h := mt (hsupp (i, j)).mpr he; by_cases hi : i = 2 <;> simp_all), zero_mul]⟩
/-- End-to-end intended-domain non-vacuity witness for `Matrix.glasso_primal_dual_witness` on the
non-diagonal `3 × 3` precision matrix `glassoChainBlockWitness`. -/
theorem exists_glasso_primal_dual_witness_finThree :
    let Ω := glassoChainBlockWitness; let C := Ω⁻¹; let lam : ℝ := 1 / 10000
    ∃! Θhat : Matrix (Fin 3) (Fin 3) ℝ, Θhat.PosDef ∧
      IsMinOn (glassoLoss C lam) {Θ : Matrix (Fin 3) (Fin 3) ℝ | Θ.PosDef} Θhat ∧
      (∀ i j : Fin 3, (i, j) ∉ glassoSupport Ω → Θhat i j = 0) ∧
      maxEntryNorm (Θhat - Ω) ≤ 2 * 9 * (maxEntryNorm (C - Ω⁻¹) + lam) := by
  intro Ω C lam; have hinc := isGlassoIncoherent_glassoChainBlockWitness
  have hC : C.PosSemidef := hinc.1.inv.posSemidef; have hlam : 0 < lam := by norm_num [lam]
  have herr0 : maxEntryNorm (C - Ω⁻¹) = 0 := by simp [C]
  have hd_cast : (maxSupportRowCard Ω : ℝ) ≤ 2 := Nat.cast_le.mpr <| by
    classical
    rw [maxSupportRowCard_def]; refine Finset.sup_le fun i _ ↦ ?_
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦ i = j ∨ Ω i j ≠ 0) ⊆
        (if i = 2 then ({2} : Finset (Fin 3)) else {0, 1}) := fun j hj ↦ by
      have h := (Finset.mem_filter.mp hj).2; fin_cases i <;> fin_cases j <;> simp [Ω] at h ⊢
    exact (Finset.card_le_card hsub).trans (by fin_cases i <;> decide)
  have hd_pos : (0 : ℝ) < (maxSupportRowCard Ω : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_maxSupportRowCard Ω))
  obtain ⟨hCdiag, Θhat, hspec, _⟩ := glasso_primal_dual_witness hinc hC hlam
    (by rw [herr0]; norm_num [lam])
    (by rw [herr0, zero_add]
        exact le_trans (show (2 : ℝ) * 9 * lam ≤ 1 / 6 by norm_num [lam])
          (one_div_le_one_div_of_le (by positivity) (by linarith)))
    (by rw [herr0, zero_add]
        nlinarith [show (2 * 9 * lam) ^ 2 ≤ (1 / 8 : ℝ) * lam / 3 by norm_num [lam]])
  obtain ⟨Θ₀, _, huniq_pos⟩ := existsUnique_isMinOn_glassoLoss_posDef hC hCdiag hlam
  exact ⟨Θhat, ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩, fun Θ' hΘ' ↦
    (huniq_pos Θ' ⟨hΘ'.1, hΘ'.2.1⟩).trans (huniq_pos Θhat ⟨hspec.1, hspec.2.1⟩).symm⟩
end Witnesses
end Matrix
